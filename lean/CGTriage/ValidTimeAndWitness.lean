/-!
# Valid-time possibilistic guard, joint completions, structural support, and witness gate

This module mechanizes Theorem 4.3(d) and companion structural properties in Lean 4 (core library only):
* Two-sided possibilistic and joint guards guaranteeing zero valid-time denied-region breaches under (A1) and (A3).
* Separation between independent Kleene possibility and single-valued joint completions.
* Monotone decision transitions under added Permit rules and the bitemporal (A3) consistency monitor.
* Threshold-only structural support from certified-invalid requests and witness-gated review bounds.
-/
namespace CGTriage.ValidTimeAndWitness
variable {π : Type}

/-! ## Guard invariant restated -/

def step (S sem : π → Bool) (ans : Bool) : π → Bool := if ans then (fun p => S p || sem p) else S

def runPolicy : (π → Bool) → List ((π → Bool) × Bool) → (π → Bool)
  | S, [] => S
  | S, (sem, ans) :: rest => runPolicy (step S sem ans) rest

def Guarded (Bad : π → Bool) : (π → Bool) → List ((π → Bool) × Bool) → Prop
  | _, [] => True
  | S, (sem, ans) :: rest =>
    (∀ p, sem p = true → S p = false → Bad p = false) ∧ Guarded Bad (step S sem ans) rest

theorem theorem3 (Bad : π → Bool) :
    ∀ (qs : List ((π → Bool) × Bool)) (S : π → Bool), Guarded Bad S qs →
      ∀ p, runPolicy S qs p = true → Bad p = true → S p = true
  | [], S, _, p, h, _ => h
  | (sem, ans) :: rest, S, ⟨hg, hrest⟩, p, h, hb => by
    have ih := theorem3 Bad rest (step S sem ans) hrest p h hb
    cases ans with
    | false => exact ih
    | true =>
      simp only [step, ↓reduceIte, Bool.or_eq_true] at ih
      cases ih with
      | inl hs => exact hs
      | inr hsem =>
        cases hS : S p with
        | true => rfl
        | false => rw [hg p hsem hS] at hb; cases hb

/-! ## The possibilistic (two-sided) guard and the valid-time catalogue -/

/-- One candidate: `semVT` its extension on the valid-time catalogue, `poss` its possible extension on the
store (it ranks P or I), `badVT` the valid-time denied region, `badP` the possibly denied region, `sure` the
permissions the current policy grants for sure on the store, `curVT` the valid-time extension of the policy.
`hc`, `hd`, `hs` are what (A3) gives: definite atoms agree with the truth, so the truth refines the store. -/
theorem diamond_step (semVT poss badVT badP sure curVT : π → Bool)
    (hc : ∀ p, semVT p = true → poss p = true)
    (hd : ∀ p, badVT p = true → badP p = true)
    (hs : ∀ p, sure p = true → curVT p = true)
    (hguard : ∀ p, poss p = true → badP p = true → sure p = true) :
    ∀ p, semVT p = true → curVT p = false → badVT p = false := by
  intro p hsem hcur
  cases hb : badVT p with
  | false => rfl
  | true =>
    have h1 := hs p (hguard p (hc p hsem) (hd p hb))
    rw [hcur] at h1
    cases h1

/-- The guard evaluated in the experiments is the JOINT one: a permission of the possible extension
inside the possibly denied region counts only if `joint p` holds (one completion of the store satisfies
candidate and deny rule together). `hj` is the soundness of that test (`joint_sound` below): a real valid-time hit always passes it.
The valid-time conclusion is unchanged, so the refinement loses no safety. -/
theorem diamond_step_joint (semVT poss badVT badP sure curVT joint : π → Bool)
    (hc : ∀ p, semVT p = true → poss p = true)
    (hd : ∀ p, badVT p = true → badP p = true)
    (hs : ∀ p, sure p = true → curVT p = true)
    (hj : ∀ p, semVT p = true → badVT p = true → joint p = true)
    (hguard : ∀ p, poss p = true → badP p = true → joint p = true → sure p = true) :
    ∀ p, semVT p = true → curVT p = false → badVT p = false := by
  intro p hsem hcur
  cases hb : badVT p with
  | false => rfl
  | true =>
    have h1 := hs p (hguard p (hc p hsem) (hd p hb) (hj p hsem hb))
    rw [hcur] at h1
    cases h1

/-- the Kleene guard is the joint guard with a test that always holds: it is safe too, only coarser -/
theorem kleene_is_joint_with_trivial_test (semVT poss badVT badP sure curVT : π → Bool)
    (hc : ∀ p, semVT p = true → poss p = true)
    (hd : ∀ p, badVT p = true → badP p = true)
    (hs : ∀ p, sure p = true → curVT p = true)
    (hguard : ∀ p, poss p = true → badP p = true → sure p = true) :
    ∀ p, semVT p = true → curVT p = false → badVT p = false :=
  diamond_step_joint semVT poss badVT badP sure curVT (fun _ => true) hc hd hs (fun _ _ _ => rfl)
    (fun p h1 h2 _ => hguard p h1 h2)

/-- a query of the possibilistic guard: valid-time extension, possible extension, sure part, answer -/
structure DQuery (π : Type) where
  semVT : π → Bool
  poss : π → Bool
  sure : π → Bool
  ans : Bool

/-- every candidate shown passes the possibilistic guard against the policy of its moment, and the store is
truthful for the candidate (`semVT ⊆ poss`) and for the policy (`sure ⊆` valid-time policy) -/
def DGuarded (badP : π → Bool) : (π → Bool) → List (DQuery π) → Prop
  | _, [] => True
  | S, q :: rest =>
    (∀ p, q.semVT p = true → q.poss p = true) ∧ (∀ p, q.sure p = true → S p = true) ∧
    (∀ p, q.poss p = true → badP p = true → q.sure p = true) ∧ DGuarded badP (step S q.semVT q.ans) rest

def toQueries : List (DQuery π) → List ((π → Bool) × Bool)
  | [] => []
  | q :: rest => (q.semVT, q.ans) :: toQueries rest

theorem dguarded_guarded (badVT badP : π → Bool) (hd : ∀ p, badVT p = true → badP p = true) :
    ∀ (qs : List (DQuery π)) (S : π → Bool), DGuarded badP S qs → Guarded badVT S (toQueries qs)
  | [], _, _ => trivial
  | q :: rest, S, ⟨hc, hs, hg, hrest⟩ =>
    ⟨diamond_step q.semVT q.poss badVT badP q.sure S hc hd hs hg,
     dguarded_guarded badVT badP hd rest (step S q.semVT q.ans) hrest⟩

/-- **Valid-time guard.** With the possibilistic guard and a truthful store, for every answer sequence the
valid-time policy gains no permission of the valid-time denied region. -/
theorem diamond_guard_run (badVT badP : π → Bool) (hd : ∀ p, badVT p = true → badP p = true)
    (qs : List (DQuery π)) (S : π → Bool) (h : DGuarded badP S qs) :
    ∀ p, runPolicy S (toQueries qs) p = true → badVT p = true → S p = true :=
  theorem3 badVT (toQueries qs) S (dguarded_guarded badVT badP hd qs S h)

/-- … and with `Sem(P_0) ∩ N = ∅` on the valid-time catalogue there is no valid-time breach at all -/
theorem diamond_zero_breach (badVT badP : π → Bool) (hd : ∀ p, badVT p = true → badP p = true)
    (qs : List (DQuery π)) (S : π → Bool) (h0 : ∀ p, S p = true → badVT p = false) (h : DGuarded badP S qs) :
    ∀ p, runPolicy S (toQueries qs) p = true → badVT p = false := by
  intro p hp
  cases hb : badVT p with
  | false => rfl
  | true =>
    have h1 := h0 p (diamond_guard_run badVT badP hd qs S h p hp hb)
    rw [hb] at h1
    cases h1

/-- the served-catalog guard gives no such statement: a candidate whose SERVED extension avoids the
region can have a valid-time extension inside it (permission 0: its subject's record is late) -/
theorem served_guard_misses_valid_time :
    let semServed : Nat → Bool := fun _ => false
    let semVT : Nat → Bool := fun p => p == 0
    let bad : Nat → Bool := fun p => p == 0
    (∀ p, semServed p = true → bad p = false) ∧ (semVT 0 = true ∧ bad 0 = true) := by
  refine ⟨fun p h => ?_, by decide⟩
  simp at h

/-! ## Joint completions versus independent (Kleene) possibility -/

/-- One unknown single-valued attribute of an entity: `nf x` = "value x is not false on the store";
`a`, `d` = the values the candidate and the deny rule allow. If the truth `v` satisfies both rules and the
store is truthful (`nf v`), the joint test finds a common possible value: it never misses a real hit. -/
theorem joint_sound (nf a d : Nat → Bool) (v : Nat) (hnf : nf v = true) (ha : a v = true) (hd : d v = true) :
    ∃ x, a x = true ∧ d x = true ∧ nf x = true :=
  ⟨v, ha, hd, hnf⟩

/-- Kleene judges the two rules independently: both are "possible" although no value satisfies both -/
theorem kleene_overapproximates :
    let nf : Nat → Bool := fun _ => true
    let a : Nat → Bool := fun x => x == 1
    let d : Nat → Bool := fun x => x == 2
    (∃ x, a x = true ∧ nf x = true) ∧ (∃ x, d x = true ∧ nf x = true) ∧
      ¬ (∃ x, a x = true ∧ d x = true ∧ nf x = true) := by
  refine ⟨⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ?_⟩
  intro ⟨x, ha, hd, _⟩
  simp only [beq_iff_eq] at ha hd
  omega

/-! ## Decision changes caused by an added Permit rule -/

inductive Rank where
  | NA
  | P
  | I
  | D
  deriving DecidableEq, Repr

def Rank.toNat : Rank → Nat
  | .NA => 0
  | .P => 1
  | .I => 2
  | .D => 3

def Rank.max (a b : Rank) : Rank := if a.toNat ≤ b.toNat then b else a

/-- adding a Permit rule (its rank is NA, P or I) changes a decision only as NA→P, NA→I or P→I -/
theorem additive_permit_transitions : ∀ old rho : Rank, rho ≠ .D →
    Rank.max old rho = old ∨ (old = .NA ∧ Rank.max old rho = .P) ∨ (old = .NA ∧ Rank.max old rho = .I) ∨
      (old = .P ∧ Rank.max old rho = .I) := by
  intro old rho; cases old <;> cases rho <;> decide

/-- a Permit rule that is redundant in two-valued semantics can block: P and I combine to I -/
theorem redundant_rule_poisons : Rank.max .P .I = .I ∧ Rank.max .I .P = .I := by decide

/-- a Permit rule never weakens a Deny -/
theorem permit_never_weakens_deny : ∀ rho : Rank, Rank.max .D rho = .D := by
  intro rho; cases rho <;> decide

/-! ## Bitemporal monitor for (A3) -/

/-- two definite values of the same valid time read at two knowledge times: if they differ, one of the two
slices was not truthful — the monitor never raises a false alarm -/
theorem retro_flags_violation (v0 v1 truth : Nat) (h : v0 ≠ v1) : ¬ (v0 = truth ∧ v1 = truth) := by
  intro ⟨h0, h1⟩
  exact h (h0.trans h1.symm)

/-- if the later slice is the truth, the earlier definite value violated (A3) -/
theorem retro_blames_earlier (v0 v1 truth : Nat) (h : v0 ≠ v1) (hlate : v1 = truth) : v0 ≠ truth := by
  intro h0
  exact h (h0.trans hlate.symm)

/-- and a store that is truthful at both knowledge times is never flagged -/
theorem retro_no_flag_when_truthful (v0 v1 truth : Nat) (h0 : v0 = truth) (h1 : v1 = truth) : v0 = v1 :=
  h0.trans h1.symm

/-! ## Structural support from certified-invalid requests -/

/-- QSC's hard thresholds on a group (`Boundary.qual`): at least `m` records from two batches -/
def qual (m : Nat) (R : List (Nat × Nat)) : Bool :=
  decide (m ≤ R.length) && R.any (fun x => R.any (fun y => x.2 != y.2))

theorem any_append_left {α : Type} (f : α → Bool) (A B : List α) (h : A.any f = true) : (A ++ B).any f = true := by
  rw [List.any_append, h]; rfl

/-- support can only help: a group that qualifies on the admitted records still qualifies with support -/
theorem support_monotone (m : Nat) (R Sh : List (Nat × Nat)) (h : qual m R = true) : qual m (R ++ Sh) = true := by
  unfold qual at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hlen, hany⟩ := h
  refine ⟨?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [List.any_eq_true] at hany
    obtain ⟨x, hx, hxy⟩ := hany
    rw [List.any_eq_true] at hxy
    obtain ⟨y, hy, hne⟩ := hxy
    rw [List.any_eq_true]
    refine ⟨x, List.mem_append_left _ hx, ?_⟩
    rw [List.any_eq_true]
    exact ⟨y, List.mem_append_left _ hy, hne⟩

/-- `starvation_example` repaired: the true demand of batch 1 (requests 3, 4) fails alone, qualifies
with the two contract errors of batch 0 as support, and only the two admitted records are promoted -/
theorem starvation_repaired :
    qual 4 [(3, 1), (4, 1)] = false ∧ qual 4 ([(3, 1), (4, 1)] ++ [(1, 0), (2, 0)]) = true ∧
      ([(3, 1), (4, 1)] : List (Nat × Nat)).length = 2 := by decide

/-! ## Witness gate and two keys -/

/-- witness gate: the candidate counts as approved only if the rule-level answer is yes AND the reviewer
accepts the witness permission `w`; with a reviewer who is exact on single permissions (`T w`) -/
def gated (ruleAnswer : Bool) (T : π → Bool) (w : π) : Bool := ruleAnswer && T w

theorem witness_gate (ruleAnswer : Bool) (T : π → Bool) (w : π) (h : gated ruleAnswer T w = true) : T w = true := by
  unfold gated at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- if every permission of the witness pool is invalid, no answer of the reviewer approves the candidate -/
theorem witness_gate_blocks_all_invalid (T : π → Bool) (pool : List π) (hall : ∀ w ∈ pool, T w = false)
    (w : π) (hw : w ∈ pool) (ruleAnswer : Bool) : gated ruleAnswer T w = false := by
  unfold gated
  rw [hall w hw]
  cases ruleAnswer <;> rfl

/-- two keys: among candidates with (first answer wrong, second answer wrong), the false approvals are
those with both wrong, at most the number wrong on the first key -/
theorem two_keys_le (l : List (Bool × Bool)) :
    (l.filter (fun c => c.1 && c.2)).length ≤ (l.filter (fun c => c.1)).length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    cases a <;> cases b <;> simp [List.filter] <;> omega

/-! ## Demand shield -/

def shielded (out cover : π → Bool) : π → Bool := fun p => out p && !cover p

theorem shield_subset (out cover : π → Bool) : ∀ p, shielded out cover p = true → out p = true := by
  intro p h
  unfold shielded at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem shield_disjoint (out cover : π → Bool) : ∀ p, shielded out cover p = true → cover p = false := by
  intro p h
  unfold shielded at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

end CGTriage.ValidTimeAndWitness
