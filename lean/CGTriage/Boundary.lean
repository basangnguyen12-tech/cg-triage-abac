import CGTriage.Guard
/-!
# Structural boundaries of CG-Triage

* `starvation_example` — removing certified-invalid requests from QSC's frequency triage can make a group
  that holds true demand fail the support threshold: requests 1, 2 are contract errors of batch 0 (route
  `E`, dropped by the layer), requests 3, 4 are true demand of batch 1. With the errors the group
  qualifies (support 4, two batches); without them it fails at threshold 4 and even at threshold 2 (one
  batch only). Minimal model of QSC's hard thresholds (support and number of batches).
* `blast_radius_unbounded` — without a cap, one false approval can grant any number `n` of permissions.
* `blast_radius_unbounded_guarded` — the same holds under the certified guard of Theorem 3: for every `n`
  a candidate whose extension avoids the guarded region `Bad` (so `Guarded` holds and Theorem 3 applies),
  approved once by mistake, grants `n` permissions; with the truth `T = ∅` these are `n` over-granted
  permissions (OGP = n) while no guarded permission is granted. The guard bounds breaches of `Bad`, not
  over-granting outside it.
-/
namespace CGTriage

/-! ## Support starvation -/

/-- a frequency group qualifies with at least `m` records from at least two batches
(records are (request id, batch) pairs) -/
def qual (m : Nat) (R : List (Nat × Nat)) : Bool :=
  decide (m ≤ R.length) && R.any (fun x => R.any (fun y => x.2 != y.2))

theorem starvation_example :
    qual 4 [(1, 0), (2, 0), (3, 1), (4, 1)] = true ∧ qual 4 [(3, 1), (4, 1)] = false ∧
    qual 2 [(3, 1), (4, 1)] = false := by decide

/-! ## Blast radius outside the guarded region -/

/-- the new permissions granted by a sequence of (NewAllow, answer) pairs -/
def granted {π : Type} : List (List π × Bool) → List π
  | [] => []
  | (new, true) :: rest => new ++ granted rest
  | (_, false) :: rest => granted rest

/-- without a cap there is no bound: one false approval can grant any number of permissions -/
theorem blast_radius_unbounded (n : Nat) :
    (granted [(List.replicate n (0 : Nat), true)]).length = n := by
  show (List.replicate n 0 ++ []).length = n
  induction n with
  | zero => rfl
  | succ k ih =>
    show (List.replicate k 0 ++ []).length + 1 = k + 1
    rw [ih]

/-- the candidate of the witness: it grants the permissions `0 .. n-1` -/
def bigCand (n : Nat) : Nat → Bool := fun p => decide (p < n)

/-- the guarded region of the witness: every permission from `n` on -/
def bigBad (n : Nat) : Nat → Bool := fun p => decide (n ≤ p)

theorem bigRun (n p : Nat) : runPolicy (fun _ => false) [(bigCand n, true)] p = decide (p < n) := by
  simp [runPolicy, step, bigCand]

/-- under the certified guard (`Guarded` holds, so Theorem 3 applies and no guarded permission is ever
granted), one approved candidate grants `n` permissions for every `n`: with `P_0 = ∅` and the truth
`T = ∅` all `n` are over-granted -/
theorem blast_radius_unbounded_guarded (n : Nat) :
    Guarded (bigBad n) (fun _ => false) [(bigCand n, true)] ∧
    ((List.range n).filter (runPolicy (fun _ => false) [(bigCand n, true)])).length = n ∧
    (∀ p, runPolicy (fun _ => false) [(bigCand n, true)] p = true → bigBad n p = false) := by
  refine ⟨?_, ?_, ?_⟩
  · show (∀ p, bigCand n p = true → (fun _ => false) p = false → bigBad n p = false) ∧
      Guarded (bigBad n) (step (fun _ => false) (bigCand n) true) []
    refine ⟨fun p hs _ => ?_, trivial⟩
    simp only [bigCand, decide_eq_true_eq] at hs
    simp only [bigBad, decide_eq_false_iff_not, Nat.not_le]
    exact hs
  · have hf : (List.range n).filter (runPolicy (fun _ => false) [(bigCand n, true)]) = List.range n := by
      rw [List.filter_eq_self]
      intro a ha
      rw [bigRun]
      simpa using List.mem_range.mp ha
    rw [hf, List.length_range]
  · intro p hp
    rw [bigRun] at hp
    simp only [decide_eq_true_eq] at hp
    simp only [bigBad, decide_eq_false_iff_not, Nat.not_le]
    exact hp

end CGTriage
