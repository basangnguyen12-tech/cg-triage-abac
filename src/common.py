import sys; sys.dont_write_bytecode = True
"""Shared deterministic runtime, hashing, canonical JSON, and QSC mirror helpers for CG-Triage."""
import hashlib
import json
import os
import random
import subprocess
from pathlib import Path

SRC = Path(__file__).resolve().parent
REPO_ROOT = SRC.parent
WORK = Path(os.environ.get('CGTRIAGE_WORK_DIR', str(REPO_ROOT / 'work'))).resolve()
RESULTS = WORK / 'results'
MIRROR = WORK / 'qsc_mirror'

def resolve_qsc_repo() -> Path:
    env_p = os.environ.get('QSC_REPO_DIR')
    if env_p:
        return Path(env_p).resolve()
    for cand in (
        REPO_ROOT / 'external' / 'incremental-abac-qsc',
        REPO_ROOT.parent / 'incremental-abac-qsc',
    ):
        if cand.exists():
            return cand.resolve()
    return (REPO_ROOT.parent / 'incremental-abac-qsc').resolve()

QSC = resolve_qsc_repo()

DOMAINS = ('university', 'workforce', 'edocument')
STRATEGIES = ('tail', 'diverse', 'random')
DEV_SEEDS = (31001, 31002, 31003)
MAIN_SEEDS = tuple(range(31138, 31150))
CONFIRMATION_SEEDS = tuple(range(41001, 41013))
FLIP = 'symmetric_flip_5pct'
INF = 10 ** 12

CHILD_MARK = 'CGTRIAGE_DETERMINISTIC_CHILD'


def check_seed(seed):
    return int(seed)


def child_env(extra=None):
    keep = {k: v for k, v in os.environ.items() if not k.upper().startswith('PYTHON')}
    keep.update(
        PYTHONHASHSEED='0',
        PYTHONDONTWRITEBYTECODE='1',
        PYTHONUTF8='1',
        PYTHONIOENCODING='utf-8',
        OPENBLAS_NUM_THREADS='1',
        OMP_NUM_THREADS='1',
        MKL_NUM_THREADS='1',
        QSC_REPO_DIR=str(QSC),
        CGTRIAGE_WORK_DIR=str(WORK),
    )
    keep[CHILD_MARK] = '1'
    if extra:
        keep.update(extra)
    return keep


def child_cmd(script, *args):
    return [sys.executable, '-P', '-s', '-B', '-X', 'utf8', str(script), *map(str, args)]


def ensure_deterministic(script):
    """Relaunch `script` once as a deterministic child process (`PYTHONHASHSEED=0`, single-thread BLAS)."""
    if not sys.flags.hash_randomization and sys.flags.dont_write_bytecode and os.environ.get(CHILD_MARK):
        assert_child_flags()
        return
    if os.environ.get(CHILD_MARK):
        raise SystemExit('Deterministic child still randomizes hashes')
    proc = subprocess.run(child_cmd(script, *sys.argv[1:]), env=child_env())   # relative paths keep their meaning
    raise SystemExit(proc.returncode)


def assert_child_flags():
    assert not sys.flags.hash_randomization, 'Hash randomization must be off (PYTHONHASHSEED=0)'
    assert sys.flags.dont_write_bytecode, '-B required'
    for k in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
        assert os.environ.get(k) == '1', f'{k} must be 1'


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(path, chunk=1 << 20) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            block = f.read(chunk)
            if not block:
                break
            h.update(block)
    return h.hexdigest()


def _default(x):
    if isinstance(x, (set, frozenset)):
        return sorted(x, key=repr)
    if isinstance(x, tuple):
        return list(x)
    if hasattr(x, 'item'):
        return x.item()
    if isinstance(x, Path):
        return x.as_posix()
    raise TypeError(type(x).__name__)


def dumps(obj) -> str:
    return json.dumps(obj, indent=1, sort_keys=True, default=_default, ensure_ascii=False) + '\n'


def write_json(path, obj) -> str:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    data = dumps(obj).encode('utf-8')
    tmp = path.with_name(f'.{path.name}.{os.getpid()}.tmp')
    tmp.write_bytes(data)
    os.replace(tmp, path)
    return sha256_bytes(data)


def read_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def canon(obj) -> bytes:
    """Canonical compact JSON bytes (sets sorted, tuples serialized as lists)."""
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), default=_default, ensure_ascii=False).encode('utf-8')


def H(*parts) -> str:
    """Domain-separated SHA-256 over canonical JSON."""
    return hashlib.sha256(canon(list(parts))).hexdigest()


def rng(*key) -> random.Random:
    """Order-independent deterministic RNG: one SHA-256 seed per (purpose, key...)."""
    return random.Random(int(sha256_bytes(json.dumps(key).encode())[:16], 16))


def spec_key(spec) -> str:
    return sha256_bytes(json.dumps(spec, sort_keys=True).encode())[:16]


MIRROR_PARTS = (
    'vendor/qsc_v1',
    'src/qsc',
    'research/flow-noise-stress',
    'research/qsc-feedback-stress',
    'research/flow-end-to-end',
    'research/static-topk-baseline',
    'research/karimi-baseline',
    'datasets/abac-datasets',
    'experiments/qsc_profiles_v1.json',
    'experiments/qsc_profile_overrides_v1.json',
    'experiments/run_qsc.py',
)
TEXT_SUFFIXES = {'.py', '.json', '.md', '.txt', '.yaml', '.yml', '.cff', '.svg', '.csv', '.tsv'}


def ensure_qsc_mirror(qsc_dir: Path = None) -> Path:
    """Create an LF-normalized working mirror of `incremental-abac-qsc` (v1.0.0) so `contract.verify_runtime()`
    succeeds identically on Windows (`core.autocrlf=true`), Linux, and macOS."""
    global QSC
    if qsc_dir is not None:
        QSC = Path(qsc_dir).resolve()
        os.environ['QSC_REPO_DIR'] = str(QSC)
    if not (QSC / 'vendor' / 'qsc_v1' / 'manifest.json').exists():
        raise SystemExit(
            f'QSC repository not found at {QSC}. Clone https://github.com/Hi3PHan/incremental-abac-qsc (v1.0.0) '
            f'and pass `--qsc-dir <path>` or set `QSC_REPO_DIR`.'
        )
    for part in MIRROR_PARTS:
        src = QSC / part
        if not src.exists():
            continue
        files = [src] if src.is_file() else [p for p in sorted(src.rglob('*')) if p.is_file() and '__pycache__' not in p.parts]
        for f in files:
            rel = f.relative_to(QSC).as_posix()
            raw = f.read_bytes()
            data = raw.replace(b'\r\n', b'\n') if f.suffix.lower() in TEXT_SUFFIXES else raw
            dst = MIRROR / rel
            if not dst.exists() or dst.read_bytes() != data:
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)
    man = read_json(MIRROR / 'vendor/qsc_v1/manifest.json')
    for n, h in man['files'].items():
        if sha256_file(MIRROR / 'vendor/qsc_v1' / n) != h:
            raise SystemExit(f'QSC vendor hash mismatch on {n}')
    return MIRROR
