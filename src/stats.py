import sys; sys.dont_write_bytecode = True
"""Non-parametric paired evaluation statistics:
  * Seed-level mean over strategies/domains -> 10,000-replicate percentile bootstrap 95% confidence intervals
  * Exact two-sided paired sign-flip permutation tests over seed means with Holm-Bonferroni step-down adjustment
  * One-sided non-inferiority margin tests
"""
from collections import defaultdict
from math import sqrt

import numpy as np

REPS = 10000
RNG_SEED = 42
TOL = 1e-12
ALPHA = 0.05


def mean(xs):
    xs = list(xs)
    return sum(xs) / len(xs) if xs else None


def interval(values):
    a = np.asarray(values, dtype=float)
    rng = np.random.default_rng(RNG_SEED)
    v = a[rng.integers(0, len(a), size=(REPS, len(a)))].mean(axis=1)
    return dict(mean=float(a.mean()), ci_low=float(np.quantile(v, .025)), ci_high=float(np.quantile(v, .975)),
                positive=int((a > TOL).sum()), negative=int((a < -TOL).sum()), tie=int((abs(a) <= TOL).sum()),
                n=int(len(a)))


def t_interval(values):
    from scipy import stats as SS
    a = np.asarray(values, dtype=float)
    n = len(a)
    if n < 2:
        return None
    sd = float(a.std(ddof=1))
    h = float(SS.t.ppf(0.975, n - 1)) * sd / sqrt(n)
    return [float(a.mean()) - h, float(a.mean()) + h]


def sign_flip(values, shift=0.0):
    """exact two-sided sign-flip p of the mean of (values + shift)"""
    a = np.asarray(values, dtype=float) + shift
    n = len(a)
    if n == 0 or n > 20:
        return None
    signs = ((np.arange(2 ** n)[:, None] >> np.arange(n)[None, :]) & 1) * 2 - 1
    means = (signs * a[None, :]).mean(axis=1)
    obs = abs(float(a.mean()))
    return float((np.abs(means) >= obs - TOL).sum()) / 2 ** n


def holm(pvals):
    """{name: p} -> {name: Holm-adjusted p} (None stays None)"""
    items = sorted(((p, k) for k, p in pvals.items() if p is not None), key=lambda x: (x[0], x[1]))
    k = len(items)
    out, run = {}, 0.0
    for i, (p, name) in enumerate(items):
        run = max(run, min(1.0, (k - i) * p))
        out[name] = run
    for name, p in pvals.items():
        if p is None:
            out[name] = None
    return out


def direction(iv):
    return 'up' if iv['ci_low'] > TOL else ('down' if iv['ci_high'] < -TOL else 'n.s.')


def stream_key(c):
    return (c['domain'], c['seed'], c['strategy'], c['tape'], c.get('reviewer'))


def seed_level(cells, metric):
    """level of one arm: mean over the streams of a seed, then over the seeds (undefined values left out)"""
    by, undefined = defaultdict(list), 0
    for c in cells:
        v = c['m'].get(metric)
        if v is None:
            undefined += 1
        else:
            by[c['seed']].append(v)
    sm = [sum(v) / len(v) for s, v in sorted(by.items())]
    return dict(mean=mean(sm), seeds=len(sm), undefined_streams=undefined)


def paired(cx, cy, metric, shift=0.0):
    """Paired per-stream difference X - Y; `shift` (a fraction) is added for the non-inferiority sign-flip test."""
    bx = {stream_key(c): c for c in cx}
    by = {stream_key(c): c for c in cy}
    assert len(bx) == len(cx) and len(by) == len(cy), 'duplicate stream in a group'
    common = sorted(set(bx) & set(by))
    d, undefined, xs, ys = {}, 0, {}, {}
    for s in common:
        vx, vy = bx[s]['m'].get(metric), by[s]['m'].get(metric)
        if vx is None or vy is None:
            undefined += 1
            continue
        d[s], xs[s], ys[s] = vx - vy, vx, vy
    if not d:
        return dict(mean=None, n=0, streams=0, undefined_pairs=undefined, direction='undefined')
    per_seed = defaultdict(list)
    for k, v in d.items():
        per_seed[k[1]].append(v)
    seeds = sorted(per_seed)
    sm = [sum(per_seed[s]) / len(per_seed[s]) for s in seeds]
    iv = interval(sm)
    vals = list(d.values())

    def smean(src):
        out = []
        for sd in seeds:
            ks = [k for k in d if k[1] == sd]
            out.append(sum(src[k] for k in ks) / len(ks))
        return mean(out)
    iv.update(streams=len(vals), stream_up=sum(1 for v in vals if v > TOL), stream_down=sum(1 for v in vals if v < -TOL),
              stream_tie=sum(1 for v in vals if abs(v) <= TOL), undefined_pairs=undefined, seeds=len(seeds),
              x_mean=smean(xs), y_mean=smean(ys), seed_means=sm, t_interval=t_interval(sm),
              sign_flip_p=sign_flip(sm), sign_flip_p_shifted=(sign_flip(sm, shift) if shift else None),
              worst_streams=sorted(([list(k[:3]), v] for k, v in d.items()), key=lambda x: (x[1], x[0]))[:5])
    iv['direction'] = direction(iv)
    return iv


def sums(cells, metric):
    return sum(c['m'].get(metric) or 0 for c in cells)


def per_seed_sums(cx, cy, metric):
    """per seed: mean over its common streams of X - Y (for the FA_perm sign-flip test)"""
    bx = {stream_key(c): c for c in cx}
    by = {stream_key(c): c for c in cy}
    per = defaultdict(list)
    for s in sorted(set(bx) & set(by)):
        per[s[1]].append((bx[s]['m'].get(metric) or 0) - (by[s]['m'].get(metric) or 0))
    return [sum(v) / len(v) for k, v in sorted(per.items())], sorted(per)


def pooled_ratio(cells, num, den):
    n = sum(num(c['m']) for c in cells)
    d = sum(den(c['m']) for c in cells)
    return n / d if d else None
