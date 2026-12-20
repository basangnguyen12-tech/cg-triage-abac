import CGTriage.Basic
/-!
# Theorem 3 — zero certified-guard breach under arbitrary reviewer answers

The policy extension `S` grows by `Sem(c)` exactly when the reviewer answers yes. `Bad` is the
guarded region `N_t ∪ Ē` on the current catalogue. If every candidate shown to the reviewer
satisfies `NewAllow(c) ∩ Bad = ∅` (the certified guard C2), then whatever the answers are —
including a reviewer that flips every answer — the policy never gains a guarded permission.
-/
namespace CGTriage
variable {π : Type}

def step (S sem : π → Bool) (ans : Bool) : π → Bool := if ans then (fun p => S p || sem p) else S

def runPolicy : (π → Bool) → List ((π → Bool) × Bool) → (π → Bool)
  | S, [] => S
  | S, (sem, ans) :: rest => runPolicy (step S sem ans) rest

/-- every candidate presented passes the guard against the policy of its moment -/
def Guarded (Bad : π → Bool) : (π → Bool) → List ((π → Bool) × Bool) → Prop
  | _, [] => True
  | S, (sem, ans) :: rest =>
    (∀ p, sem p = true → S p = false → Bad p = false) ∧ Guarded Bad (step S sem ans) rest

/-- **Theorem 3**: `Sem(P_final) ∩ Bad ⊆ Sem(P_0) ∩ Bad` for every answer sequence -/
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

/-- with `Sem(P_0) ∩ N = ∅` (P_0 ⊆ T and A1), the mined policy never grants a guarded permission -/
theorem theorem3_zero_breach (Bad S0 : π → Bool) (h0 : ∀ p, S0 p = true → Bad p = false)
    (qs : List ((π → Bool) × Bool)) (hg : Guarded Bad S0 qs) :
    ∀ p, runPolicy S0 qs p = true → Bad p = false := by
  intro p hp
  cases hb : Bad p with
  | false => rfl
  | true =>
    have h1 := h0 p (theorem3 Bad qs S0 hg p hp hb)
    rw [hb] at h1
    cases h1

/-- QSC's compaction keeps the semantics, so it preserves the invariant -/
theorem theorem3_compaction (Bad S : π → Bool) (compress : (π → Bool) → (π → Bool))
    (hc : ∀ X p, compress X p = X p) (h : ∀ p, S p = true → Bad p = false) :
    ∀ p, compress S p = true → Bad p = false := by
  intro p hp; rw [hc] at hp; exact h p hp

/-- catalogue drift: accepted rules are intensional; on a new catalogue κ' the invariant holds
when every accepted rule is re-certified on κ' -/
theorem theorem3_recertify (S0' Bad' : π → Bool) (rules' : List (π → Bool))
    (h0 : ∀ p, S0' p = true → Bad' p = false)
    (hcert : ∀ c ∈ rules', ∀ p, c p = true → S0' p = false → Bad' p = false) :
    ∀ p, (S0' p || rules'.any (fun c => c p)) = true → Bad' p = false := by
  intro p hp
  simp only [Bool.or_eq_true, List.any_eq_true] at hp
  cases hp with
  | inl h => exact h0 p h
  | inr h =>
    obtain ⟨c, hc, hcp⟩ := h
    cases hs : S0' p with
    | true => exact h0 p hs
    | false => exact hcert c hc p hcp hs

/-- … and without re-certification the invariant can break: a rule certified on κ (its κ-extension
avoids Bad) gains a guarded permission on κ' after an attribute value moves -/
theorem theorem3_drift_counterexample :
    let semK : Nat → Bool := fun _ => false
    let semK' : Nat → Bool := fun p => p == 0
    let S0 : Nat → Bool := fun _ => false
    let Bad : Nat → Bool := fun p => p == 0
    (∀ p, semK p = true → S0 p = false → Bad p = false) ∧ (semK' 0 = true ∧ S0 0 = false ∧ Bad 0 = true) := by
  refine ⟨fun p h _ => ?_, by decide⟩
  simp at h

end CGTriage
