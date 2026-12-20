import CGTriage.Basic
/-!
# Rule formulas over signed atoms, Kleene evaluation, refinement

Targets and conditions of ABAC rules are and/or/not formulas over ground atoms
`a(e, x)`; the finite ∃/∀ of relational constraints are finite disjunctions/conjunctions.
A store valuation `SV` is `val b` (exactly one signed literal), `gap` (none) or `conflict`
(both). A store is *truthful* for a valid-time truth `tv` when every definite atom agrees
with `tv` (unknown atoms may hide anything).
-/
namespace CGTriage

inductive Fm (α : Type) where
  | atom : α → Fm α
  | tt : Fm α
  | ff : Fm α
  | conj : Fm α → Fm α → Fm α
  | disj : Fm α → Fm α → Fm α
  | neg : Fm α → Fm α

namespace Fm
variable {α : Type}

def eval (v : α → K) : Fm α → K
  | atom a => v a
  | tt => .T
  | ff => .F
  | conj p q => K.and (eval v p) (eval v q)
  | disj p q => K.or (eval v p) (eval v q)
  | neg p => K.neg (eval v p)

def atoms : Fm α → List α
  | atom a => [a]
  | tt => []
  | ff => []
  | conj p q => atoms p ++ atoms q
  | disj p q => atoms p ++ atoms q
  | neg p => atoms p

/-- Kleene evaluation is monotone in the information order -/
theorem eval_mono (v w : α → K) (h : ∀ a, K.refines (v a) (w a) = true) :
    ∀ φ : Fm α, K.refines (eval v φ) (eval w φ) = true
  | atom a => h a
  | tt => rfl
  | ff => rfl
  | conj p q => K.and_mono _ _ _ _ (eval_mono v w h p) (eval_mono v w h q)
  | disj p q => K.or_mono _ _ _ _ (eval_mono v w h p) (eval_mono v w h q)
  | neg p => K.neg_mono _ _ (eval_mono v w h p)

/-- two valuations that agree on the atoms of a formula evaluate it identically -/
theorem eval_congr (v w : α → K) : ∀ φ : Fm α, (∀ a ∈ atoms φ, v a = w a) → eval v φ = eval w φ
  | atom a, h => h a (by simp [atoms])
  | tt, _ => rfl
  | ff, _ => rfl
  | conj p q, h => by
    simp only [eval]
    rw [eval_congr v w p (fun a ha => h a (by simp [atoms, ha])),
        eval_congr v w q (fun a ha => h a (by simp [atoms, ha]))]
  | disj p q, h => by
    simp only [eval]
    rw [eval_congr v w p (fun a ha => h a (by simp [atoms, ha])),
        eval_congr v w q (fun a ha => h a (by simp [atoms, ha]))]
  | neg p, h => by
    simp only [eval]
    rw [eval_congr v w p (fun a ha => h a (by simp [atoms, ha]))]

end Fm

/-- store value of one ground atom at an epoch slice -/
inductive SV where
  | val (b : Bool)
  | gap
  | conflict
  deriving DecidableEq, Repr

namespace SV
def toK : SV → K
  | val b => K.ofBool b
  | gap => .U
  | conflict => .U

/-- `agrees s b`: the store value is unknown or equal to the truth `b` -/
def agrees : SV → Bool → Bool
  | val b, b' => b == b'
  | _, _ => true

theorem toK_refines (s : SV) (b : Bool) (h : agrees s b = true) : K.refines (toK s) (K.ofBool b) = true := by
  cases s with
  | val c => cases c <;> cases b <;> simp_all [agrees, toK, K.ofBool, K.refines]
  | gap => rfl
  | conflict => rfl
end SV

/-- store valuation (unknown = U) and true valuation (two-valued) -/
def storeV {α : Type} (sv : α → SV) : α → K := fun a => (sv a).toK
def trueV {α : Type} (tv : α → Bool) : α → K := fun a => K.ofBool (tv a)

theorem trueV_ne_U {α : Type} (tv : α → Bool) : ∀ φ : Fm α, Fm.eval (trueV tv) φ ≠ .U := by
  intro φ
  induction φ with
  | atom a => exact K.ofBool_ne_U _
  | tt => simp [Fm.eval]
  | ff => simp [Fm.eval]
  | conj p q ihp ihq =>
    simp only [Fm.eval]
    revert ihp ihq
    cases Fm.eval (trueV tv) p <;> cases Fm.eval (trueV tv) q <;> decide
  | disj p q ihp ihq =>
    simp only [Fm.eval]
    revert ihp ihq
    cases Fm.eval (trueV tv) p <;> cases Fm.eval (trueV tv) q <;> decide
  | neg p ihp =>
    simp only [Fm.eval]
    revert ihp
    cases Fm.eval (trueV tv) p <;> decide

/-- a rule: target and condition formulas; its effect is given when ranked -/
structure Rule (α : Type) where
  target : Fm α
  cond : Fm α

namespace Rule
variable {α : Type}
def rank (v : α → K) (r : Rule α) (eff : Rank) : Rank := ruleRank (r.target.eval v) (r.cond.eval v) eff
def atoms (r : Rule α) : List α := r.target.atoms ++ r.cond.atoms

/-- definite store ranks are true ranks (truthful store) -/
theorem rank_definite (sv : α → SV) (tv : α → Bool) (ht : ∀ a, SV.agrees (sv a) (tv a) = true)
    (r : Rule α) (eff : Rank) (h : rank (storeV sv) r eff ≠ .I) :
    rank (trueV tv) r eff = rank (storeV sv) r eff := by
  have hm : ∀ a, K.refines (storeV sv a) (trueV tv a) = true := fun a => SV.toK_refines _ _ (ht a)
  exact ruleRank_definite _ _ _ _ eff (Fm.eval_mono _ _ hm r.target) (Fm.eval_mono _ _ hm r.cond) h

/-- on a footprint where the store is exact, store ranks equal true ranks -/
theorem rank_exact (sv : α → SV) (tv : α → Bool) (r : Rule α) (eff : Rank)
    (h : ∀ a ∈ r.atoms, sv a = .val (tv a)) :
    rank (storeV sv) r eff = rank (trueV tv) r eff := by
  unfold rank
  have ht : ∀ a ∈ r.target.atoms, storeV sv a = trueV tv a := by
    intro a ha; simp [storeV, trueV, h a (by simp [atoms, ha]), SV.toK]
  have hc : ∀ a ∈ r.cond.atoms, storeV sv a = trueV tv a := by
    intro a ha; simp [storeV, trueV, h a (by simp [atoms, ha]), SV.toK]
  rw [Fm.eval_congr _ _ r.target ht, Fm.eval_congr _ _ r.cond hc]

/-- a rule on a two-valued (true) catalogue ranks NA or its effect -/
theorem rank_bool (tv : α → Bool) (r : Rule α) (eff : Rank) :
    rank (trueV tv) r eff = .NA ∨ rank (trueV tv) r eff = eff := by
  unfold rank
  have a1 := trueV_ne_U tv r.target
  have a2 := trueV_ne_U tv r.cond
  revert a1 a2
  cases Fm.eval (trueV tv) r.target <;> cases Fm.eval (trueV tv) r.cond <;> simp [ruleRank]
end Rule

end CGTriage
