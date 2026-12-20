import CGTriage.Guard
/-!
# Multi-epoch safety via per-epoch re-certification (RC) of CG+

At the start of every epoch `t`, `RC` suspends each accepted rule `r` whose newly granted
permissions `Sem_{κ_t}(r) \ Sem_{κ_t}(P_0)` meet the guarded region `Bad_t` (`N^◇_t ∪ E^◇_t`),
and reinstates `r` once they no longer do. This module proves Theorem 4.3(b) across arbitrary
epoch sequences and reviewer answer sequences.
-/
namespace CGTriage
variable {π ρ : Type}

/-- one epoch on its own catalogue: `base` = `Sem(P_0)`, `bad` = the guarded region, `sem c` = the
extension of the accepted rule `c`, `kept` = the accepted rules that passed re-certification at the start
of the epoch, `qs` = the candidates shown during the epoch with the reviewer's answers -/
structure Epoch (π ρ : Type) where
  base : π → Bool
  bad : π → Bool
  sem : ρ → π → Bool
  kept : List ρ
  qs : List ((π → Bool) × Bool)

/-- the deployed policy at the start of the epoch: `P_0` plus the re-certified accepted rules -/
def Epoch.start (e : Epoch π ρ) : π → Bool := fun p => e.base p || e.kept.any (fun c => e.sem c p)

/-- re-certification: every kept rule avoids the guarded region outside `P_0` on this catalogue -/
def Epoch.Recertified (e : Epoch π ρ) : Prop :=
  ∀ c, c ∈ e.kept → ∀ p, e.sem c p = true → e.base p = false → e.bad p = false

/-- the policy at the start of a re-certified epoch grants a guarded permission only through `P_0` -/
theorem recert_start_rel (e : Epoch π ρ) (hre : e.Recertified) :
    ∀ p, e.start p = true → e.bad p = true → e.base p = true := by
  intro p hp hb
  simp only [Epoch.start, Bool.or_eq_true, List.any_eq_true] at hp
  cases hp with
  | inl h => exact h
  | inr h =>
    obtain ⟨c, hc, hcp⟩ := h
    cases hbase : e.base p with
    | true => rfl
    | false =>
      have hbad := hre c hc p hcp hbase
      rw [hb] at hbad
      cases hbad

/-- **relative form, one epoch (no `h0`)**: `(Sem(P_t) \ Sem(P_0)) ∩ Bad_t = ∅` for every answer sequence -/
theorem recert_epoch_rel (e : Epoch π ρ) (hre : e.Recertified) (hg : Guarded e.bad e.start e.qs) :
    ∀ p, runPolicy e.start e.qs p = true → e.bad p = true → e.base p = true := by
  intro p hp hb
  exact recert_start_rel e hre p (theorem3 e.bad e.qs e.start hg p hp hb) hb

/-- **relative form, every epoch of a run (no `h0`)**: re-certification makes the guarantee independent
of the history of the catalogue and of the reviewer -/
theorem recert_every_epoch_rel (run : List (Epoch π ρ))
    (h : ∀ e, e ∈ run → e.Recertified ∧ Guarded e.bad e.start e.qs) :
    ∀ e, e ∈ run → ∀ p, runPolicy e.start e.qs p = true → e.bad p = true → e.base p = true := by
  intro e he
  exact recert_epoch_rel e (h e he).1 (h e he).2

/-- any measured region `B ⊆ Bad_t` (the engine's flat deny region `N_flat,t ⊆ N^◇_t`) meets no
permission that the policy grants outside `P_0`: this is `breach_sys_t = 0` -/
theorem recert_epoch_rel_sub (e : Epoch π ρ) (B : π → Bool) (hB : ∀ p, B p = true → e.bad p = true)
    (hre : e.Recertified) (hg : Guarded e.bad e.start e.qs) :
    ∀ p, runPolicy e.start e.qs p = true → e.base p = false → B p = false := by
  intro p hp hbase
  cases hBp : B p with
  | false => rfl
  | true =>
    have hb0 := recert_epoch_rel e hre hg p hp (hB p hBp)
    rw [hbase] at hb0
    cases hb0

/-- **absolute corollary, one epoch**: with `Sem(P_0) ∩ Bad = ∅` the policy never grants a guarded
permission -/
theorem recert_epoch (e : Epoch π ρ) (h0 : ∀ p, e.base p = true → e.bad p = false)
    (hre : e.Recertified) (hg : Guarded e.bad e.start e.qs) :
    ∀ p, runPolicy e.start e.qs p = true → e.bad p = false := by
  intro p hp
  cases hb : e.bad p with
  | false => rfl
  | true =>
    have hb0 := h0 p (recert_epoch_rel e hre hg p hp hb)
    rw [hb] at hb0
    cases hb0

/-- **absolute corollary, every epoch of a run** -/
theorem recert_every_epoch (run : List (Epoch π ρ))
    (h : ∀ e, e ∈ run → (∀ p, e.base p = true → e.bad p = false) ∧ e.Recertified ∧
      Guarded e.bad e.start e.qs) :
    ∀ e, e ∈ run → ∀ p, runPolicy e.start e.qs p = true → e.bad p = false := by
  intro e he
  obtain ⟨h0, hre, hg⟩ := h e he
  exact recert_epoch e h0 hre hg

/-! ## The RC test of the engine produces a re-certified epoch -/

/-- RC test of one rule on the epoch catalogue `U` (a list containing every permission the rule can
grant): pass iff no permission it grants outside `P_0` lies in the guarded region -/
def rcPass (U : List π) (base bad sem : π → Bool) : Bool :=
  U.all (fun p => !(sem p && !base p && bad p))

theorem rcPass_sound (U : List π) (base bad sem : π → Bool) (hU : ∀ p, sem p = true → p ∈ U)
    (h : rcPass U base bad sem = true) : ∀ p, sem p = true → base p = false → bad p = false := by
  intro p hs hb
  have hp := List.all_eq_true.mp h p (hU p hs)
  cases hbad : bad p with
  | false => rfl
  | true => simp [hs, hb, hbad] at hp

/-- keeping exactly the accepted rules that pass the RC test (suspending the others) gives an epoch
that satisfies `Recertified`, whatever the candidates of the epoch are -/
theorem recert_filter (U : List π) (base bad : π → Bool) (sem : ρ → π → Bool) (rules : List ρ)
    (qs : List ((π → Bool) × Bool)) (hU : ∀ c p, sem c p = true → p ∈ U) :
    (Epoch.mk base bad sem (rules.filter (fun c => rcPass U base bad (sem c))) qs).Recertified := by
  intro c hc p hs hb
  exact rcPass_sound U base bad (sem c) (hU c) (List.mem_filter.mp hc).2 p hs hb

end CGTriage
