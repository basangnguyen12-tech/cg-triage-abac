import CGTriage.Basic
/-!
# Lemma 2 — contamination ⇒ certain rejection, residual-demand trap, Q distortion

Permissions are an arbitrary type `π`; sets are Boolean predicates. A candidate's
`NewAllow(c) = Sem(c) \ Sem(P)`; the exact reviewer approves iff NewAllow is non-empty and
inside the truth `T`. `Dm` is the demand admitted to the demand graph.
-/
namespace CGTriage
variable {π : Type}

def newAllow (sem cur : π → Bool) : π → Bool := fun p => sem p && !cur p

/-- exact reviewer: approve iff NewAllow is non-empty and contained in the truth -/
def ExactApproves (na T : π → Bool) : Prop := (∃ p, na p = true) ∧ ∀ p, na p = true → T p = true

/-- **Lemma 2(a)**: a candidate that covers one false demand point is rejected for certain -/
theorem lemma2a (na Dm T : π → Bool) (h : ∃ p, na p = true ∧ Dm p = true ∧ T p = false) :
    ¬ ExactApproves na T := by
  intro ⟨_, hsub⟩
  obtain ⟨p, hn, _, hT⟩ := h
  rw [hsub p hn] at hT
  cases hT

/-- **Lemma 2(b)**, residual-demand trap: once every true demand point is granted by P, every
candidate that covers outstanding demand (d > 0) covers a false demand point (d = d_false). -/
theorem lemma2b_trap (sem cur Dm T : π → Bool) (htrap : ∀ p, Dm p = true → T p = true → cur p = true)
    (hd : ∃ p, newAllow sem cur p = true ∧ Dm p = true) : ¬ ExactApproves (newAllow sem cur) T := by
  obtain ⟨p, hn, hD⟩ := hd
  apply lemma2a _ Dm T
  refine ⟨p, hn, hD, ?_⟩
  have hc : cur p = false := by
    simp only [newAllow, Bool.and_eq_true, Bool.not_eq_true'] at hn
    exact hn.2
  cases hT : T p with
  | false => rfl
  | true => rw [htrap p hD hT] at hc; cases hc

open Classical in
/-- exact-reviewer approvals along a queue of candidates (policy grows on every approval) -/
noncomputable def approvals (T : π → Bool) : (π → Bool) → List (π → Bool) → Nat
  | _, [] => 0
  | cur, c :: cs =>
    if ExactApproves (newAllow c cur) T then 1 + approvals T (fun p => cur p || c p) cs
    else approvals T cur cs

/-- **Lemma 2(b)**, QAR consequence: inside the trap, a queue of candidates that all cover
outstanding demand yields no approval at all (QAR = 0 on that segment) -/
theorem lemma2b_zero_approvals (T Dm : π → Bool) (cur : π → Bool)
    (htrap : ∀ p, Dm p = true → T p = true → cur p = true) :
    ∀ cs : List (π → Bool), (∀ c ∈ cs, ∃ p, newAllow c cur p = true ∧ Dm p = true) → approvals T cur cs = 0
  | [], _ => by simp [approvals]
  | c :: cs, h => by
    have hc := lemma2b_trap c cur Dm T htrap (h c (List.mem_cons_self ..))
    simp only [approvals, hc, ↓reduceIte]
    exact lemma2b_zero_approvals T Dm cur htrap cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- Q(c) = d² / (n (1 + WSC)), compared by cross-multiplication over Nat -/
def qGreater (d1 n1 w1 d2 n2 w2 : Nat) : Prop := d1 * d1 * (n2 * (1 + w2)) > d2 * d2 * (n1 * (1 + w1))

instance (d1 n1 w1 d2 n2 w2 : Nat) : Decidable (qGreater d1 n1 w1 d2 n2 w2) := by
  unfold qGreater; exact inferInstance

/-- **Lemma 2(b)**, Q distortion: adding k > 0 false demand points to d (n, WSC unchanged) raises Q -/
theorem lemma2b_Q_monotone (d k n w : Nat) (hk : 0 < k) (hn : 0 < n) :
    (d + k) * (d + k) * (n * (1 + w)) > d * d * (n * (1 + w)) := by
  have h1 : d * d < (d + k) * (d + k) := Nat.mul_self_lt_mul_self (by omega)
  have h2 : 0 < n * (1 + w) := Nat.mul_pos hn (by omega)
  exact Nat.mul_lt_mul_of_pos_right h1 h2

/-- the contaminated candidate (n = 3, d = 3 of which 2 false, WSC = 1) outranks the clean one
(n = 1, d = 1, WSC = 0): Q = 9/6 > 1/1 -/
theorem lemma2b_Q_example : qGreater 3 3 1 1 1 0 := by decide

end CGTriage
