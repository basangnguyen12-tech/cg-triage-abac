/-!
# CG-Triage, basic algebra (pure `Init`)

* `K` : Kleene truth values `F < U < T`; `U` is "unknown" (a gap: no signed literal, or a
  conflict: both signed literals). `K.refines a b` is the information order: `b` refines `a`
  when `a = U` or `a = b`.
* `Rank` : the decision lattice `NA < P < I < D` (deny-overrides = maximum).
* `ruleRank` : Three-valued rule rank (`target`, `condition`, effect).
-/
namespace CGTriage

inductive K where
  | F
  | U
  | T
  deriving DecidableEq, Repr

namespace K

def and : K → K → K
  | F, _ => F
  | U, F => F
  | U, _ => U
  | T, b => b

def or : K → K → K
  | T, _ => T
  | U, T => T
  | U, _ => U
  | F, b => b

def neg : K → K
  | F => T
  | U => U
  | T => F

def ofBool : Bool → K
  | true => T
  | false => F

/-- information order: `refines a b = true` iff `b` refines `a` (`a = U` or `a = b`) -/
def refines : K → K → Bool
  | U, _ => true
  | F, F => true
  | T, T => true
  | _, _ => false

theorem refines_refl : ∀ a : K, refines a a = true := by
  intro a; cases a <;> rfl

theorem and_mono : ∀ a a' b b' : K, refines a a' = true → refines b b' = true →
    refines (and a b) (and a' b') = true := by
  intro a a' b b'; cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem or_mono : ∀ a a' b b' : K, refines a a' = true → refines b b' = true →
    refines (or a b) (or a' b') = true := by
  intro a a' b b'; cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem neg_mono : ∀ a a' : K, refines a a' = true → refines (neg a) (neg a') = true := by
  intro a a'; cases a <;> cases a' <;> decide

/-- a definite value is kept by every refinement -/
theorem refines_T : ∀ a b : K, refines a b = true → a = T → b = T := by
  intro a b; cases a <;> cases b <;> decide

theorem refines_F : ∀ a b : K, refines a b = true → a = F → b = F := by
  intro a b; cases a <;> cases b <;> decide

theorem ofBool_ne_U : ∀ b : Bool, ofBool b ≠ U := by
  intro b; cases b <;> decide

end K

inductive Rank where
  | NA
  | P
  | I
  | D
  deriving DecidableEq, Repr

namespace Rank

def toNat : Rank → Nat
  | NA => 0
  | P => 1
  | I => 2
  | D => 3

/-- deny-overrides combination = maximum in `NA < P < I < D` -/
def max (a b : Rank) : Rank := if a.toNat ≤ b.toNat then b else a

def maxList : List Rank → Rank
  | [] => NA
  | r :: rs => max r (maxList rs)

theorem max_comm_cases : ∀ a b : Rank, max a b = a ∨ max a b = b := by
  intro a b; cases a <;> cases b <;> decide

theorem max_eq_D : ∀ a b : Rank, max a b = D ↔ (a = D ∨ b = D) := by
  intro a b; cases a <;> cases b <;> decide

theorem max_eq_NA : ∀ a b : Rank, max a b = NA ↔ (a = NA ∧ b = NA) := by
  intro a b; cases a <;> cases b <;> decide

theorem maxList_eq_D (rs : List Rank) : maxList rs = D ↔ D ∈ rs := by
  induction rs with
  | nil => simp [maxList]
  | cons r rs ih =>
    simp only [maxList, max_eq_D, ih, List.mem_cons]
    constructor
    · intro h; cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr h
    · intro h; cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr h

theorem maxList_eq_NA (rs : List Rank) : maxList rs = NA ↔ ∀ r ∈ rs, r = NA := by
  induction rs with
  | nil => simp [maxList]
  | cons r rs ih =>
    simp only [maxList, max_eq_NA, ih, List.mem_cons, forall_eq_or_imp]

end Rank

/-- Three-valued rule rank: `F` target ⇒ NA; unknown target ⇒ I; true target ⇒ by the condition -/
def ruleRank (target cond : K) (eff : Rank) : Rank :=
  match target, cond with
  | .F, _ => .NA
  | .U, _ => .I
  | .T, .F => .NA
  | .T, .U => .I
  | .T, .T => eff

/-- a definite (non-I) rank on the store is the rank on every refinement (e.g. the truth) -/
theorem ruleRank_definite : ∀ (t t' c c' : K) (e : Rank),
    K.refines t t' = true → K.refines c c' = true → ruleRank t c e ≠ .I → ruleRank t' c' e = ruleRank t c e := by
  intro t t' c c' e; cases t <;> cases t' <;> cases c <;> cases c' <;> cases e <;> decide

/-- on two-valued inputs a rule never ranks I -/
theorem ruleRank_bool_ne_I : ∀ (b c : Bool) (e : Rank), e ≠ .I → ruleRank (K.ofBool b) (K.ofBool c) e ≠ .I := by
  intro b c e; cases b <;> cases c <;> cases e <;> decide

theorem ruleRank_cases : ∀ (t c : K) (e : Rank), ruleRank t c e = .NA ∨ ruleRank t c e = .I ∨ ruleRank t c e = e := by
  intro t c e; cases t <;> cases c <;> simp [ruleRank]

end CGTriage
