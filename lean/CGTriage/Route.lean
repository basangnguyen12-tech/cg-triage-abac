import CGTriage.Formula
/-!
# Theorem 1 — soundness, coverage-gap preservation and policy-only indistinguishability

`route` is the certified routing of one PEP-denied request, as a function of what the
certificate exposes (`Obs`): the contract check, the ranks of the explicit-deny and deployed
permit rules on the store, whether an unknown atom of an I-ranked rule is a conflict, and
the status of the mining footprint Φ(q). The executable `route` is the one the Python
engine computes (checked on generated vectors, `CGTriage.Vectors`).
-/
namespace CGTriage

inductive Status where
  | ok
  | gap
  | conflict
  deriving DecidableEq, Repr

inductive Route where
  | E
  | D
  | P
  | Iconf
  | Igap
  | NAstar
  deriving DecidableEq, Repr

structure Obs where
  eErr : Bool
  deny : List Rank
  permit : List Rank
  conflictBlocker : Bool
  foot : List Status
  deriving Repr

def footRoute (foot : List Status) : Route :=
  if foot.any (· == .conflict) then .Iconf else if foot.any (· == .gap) then .Igap else .NAstar

def decRoute (o : Obs) : Rank → Route
  | .P => .P
  | .I => if o.conflictBlocker then .Iconf else .Igap
  | _ => footRoute o.foot

/-- E → D → (P | I) → footprint → NA* -/
def route (o : Obs) : Route :=
  if o.eErr then .E
  else if o.deny.any (· == .D) then .D
  else decRoute o (Rank.max (Rank.maxList o.deny) (Rank.maxList o.permit))

theorem footRoute_cases (f : List Status) :
    footRoute f = .Iconf ∨ footRoute f = .Igap ∨ footRoute f = .NAstar := by
  unfold footRoute
  by_cases h1 : f.any (· == .conflict) = true
  · simp [h1]
  · by_cases h2 : f.any (· == .gap) = true
    · simp [h1, h2]
    · simp [h1, h2]

theorem decRoute_cases (o : Obs) (r : Rank) :
    decRoute o r = .P ∨ decRoute o r = .Iconf ∨ decRoute o r = .Igap ∨ decRoute o r = .NAstar := by
  cases r with
  | P => simp [decRoute]
  | I => by_cases h : o.conflictBlocker = true <;> simp [decRoute, h]
  | NA => rcases footRoute_cases o.foot with h | h | h <;> simp [decRoute, h]
  | D => rcases footRoute_cases o.foot with h | h | h <;> simp [decRoute, h]

theorem decRoute_ne_E (o : Obs) (r : Rank) : decRoute o r ≠ .E := by
  intro h; rcases decRoute_cases o r with h' | h' | h' | h' <;> rw [h'] at h <;> cases h

theorem decRoute_ne_D (o : Obs) (r : Rank) : decRoute o r ≠ .D := by
  intro h; rcases decRoute_cases o r with h' | h' | h' | h' <;> rw [h'] at h <;> cases h

/-- the request's certificate context: contract-error formula, deny / permit rules, footprint -/
structure Ctx (α : Type) where
  eFm : Fm α
  deny : List (Rule α)
  permit : List (Rule α)
  foot : List α

variable {α : Type}

def statusOf (sv : α → SV) (Φ : List α) : Status :=
  if Φ.any (fun a => sv a == .conflict) then .conflict
  else if Φ.any (fun a => sv a == .gap) then .gap else .ok

def obs (c : Ctx α) (sv : α → SV) : Obs where
  eErr := c.eFm.eval (storeV sv) == .T
  deny := c.deny.map (fun r => r.rank (storeV sv) .D)
  permit := c.permit.map (fun r => r.rank (storeV sv) .P)
  conflictBlocker := (c.deny ++ c.permit).any (fun r => r.atoms.any (fun a => sv a == .conflict))
  foot := [statusOf sv c.foot]

/-- valid-time membership predicates of the request (two-valued truth) -/
def inN (c : Ctx α) (tv : α → Bool) : Prop := ∃ r ∈ c.deny, r.rank (trueV tv) .D = .D
def inE (c : Ctx α) (tv : α → Bool) : Prop := c.eFm.eval (trueV tv) = .T
def inP (c : Ctx α) (tv : α → Bool) : Prop := ∃ r ∈ c.permit, r.rank (trueV tv) .P = .P

def Truthful (sv : α → SV) (tv : α → Bool) : Prop := ∀ a, SV.agrees (sv a) (tv a) = true

theorem refines_of_truthful {sv : α → SV} {tv : α → Bool} (h : Truthful sv tv) :
    ∀ a, K.refines (storeV sv a) (trueV tv a) = true := fun a => SV.toK_refines _ _ (h a)

theorem route_E_inE {c : Ctx α} {sv : α → SV} {tv : α → Bool} (ht : Truthful sv tv)
    (h : (obs c sv).eErr = true) : inE c tv := by
  simp only [obs, beq_iff_eq] at h
  exact K.refines_T _ _ (Fm.eval_mono _ _ (refines_of_truthful ht) c.eFm) h

theorem deny_D_inN {c : Ctx α} {sv : α → SV} {tv : α → Bool} (ht : Truthful sv tv)
    (h : (obs c sv).deny.any (· == .D) = true) : inN c tv := by
  simp only [obs, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at h
  obtain ⟨r, hr, hD⟩ := h
  refine ⟨r, hr, ?_⟩
  have hne : r.rank (storeV sv) .D ≠ .I := by rw [hD]; decide
  rw [Rule.rank_definite sv tv ht r .D hne]
  exact hD

/-- **Theorem 1(a)** (soundness of the drop branches): under A1 (N ∩ T = ∅), A2 (contract errors
are never in T) and a truthful store, a request routed to E or D is not in T. -/
theorem theorem1a (c : Ctx α) (sv : α → SV) (tv : α → Bool) (inT : Prop) (ht : Truthful sv tv)
    (A1 : inN c tv → ¬ inT) (A2 : inE c tv → ¬ inT)
    (hr : route (obs c sv) = .E ∨ route (obs c sv) = .D) : ¬ inT := by
  unfold route at hr
  by_cases he : (obs c sv).eErr = true
  · exact A2 (route_E_inE ht he)
  · by_cases hd : (obs c sv).deny.any (· == .D) = true
    · exact A1 (deny_D_inN ht hd)
    · simp only [he, hd] at hr
      cases hr with
      | inl h => exact absurd h (decRoute_ne_E _ _)
      | inr h => exact absurd h (decRoute_ne_D _ _)

theorem maxList_P_mem : ∀ rs : List Rank, Rank.maxList rs = .P → .P ∈ rs
  | [], h => by simp [Rank.maxList] at h
  | r :: rs, h => by
    simp only [Rank.maxList] at h
    have : r = .P ∨ Rank.maxList rs = .P := by
      revert h; cases r <;> cases Rank.maxList rs <;> decide
    cases this with
    | inl h1 => simp [h1]
    | inr h2 => exact List.mem_cons_of_mem _ (maxList_P_mem rs h2)

theorem max_P_cases : ∀ a b : Rank, Rank.max a b = .P → a = .P ∨ b = .P := by
  intro a b; cases a <;> cases b <;> decide

theorem deny_rank_ne_P (v : α → K) (r : Rule α) : r.rank v .D ≠ .P := by
  unfold Rule.rank; cases Fm.eval v r.target <;> cases Fm.eval v r.cond <;> decide

theorem decRoute_P {o : Obs} {r : Rank} (h : decRoute o r = .P) : r = .P := by
  cases r with
  | P => rfl
  | I => by_cases hc : o.conflictBlocker = true <;> simp [decRoute, hc] at h
  | NA => rcases footRoute_cases o.foot with h' | h' | h' <;> simp [decRoute, h'] at h
  | D => rcases footRoute_cases o.foot with h' | h' | h' <;> simp [decRoute, h'] at h

/-- route P needs a deployed permit rule ranked P on the store -/
theorem route_P_inP {c : Ctx α} {sv : α → SV} {tv : α → Bool} (ht : Truthful sv tv)
    (h : route (obs c sv) = .P) : inP c tv := by
  unfold route at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hm := max_P_cases _ _ (decRoute_P h)
      cases hm with
      | inl hd =>
        have := maxList_P_mem _ hd
        simp only [obs, List.mem_map] at this
        obtain ⟨r, _, hr⟩ := this
        exact absurd hr (deny_rank_ne_P _ r)
      | inr hp =>
        have := maxList_P_mem _ hp
        simp only [obs, List.mem_map] at this
        obtain ⟨r, hr, hP⟩ := this
        refine ⟨r, hr, ?_⟩
        have hne : r.rank (storeV sv) .P ≠ .I := by rw [hP]; decide
        rw [Rule.rank_definite sv tv ht r .P hne]
        exact hP

/-- **Theorem 1(b), never lost**: true unmet demand (q ∈ T, not granted by P_t on the true
catalogue) is never dropped (E/D) nor resolved (P): it is admitted (NA*) or held (I). -/
theorem theorem1b_never_lost (c : Ctx α) (sv : α → SV) (tv : α → Bool) (inT : Prop) (ht : Truthful sv tv)
    (A1 : inN c tv → ¬ inT) (A2 : inE c tv → ¬ inT) (hT : inT) (hP : ¬ inP c tv) :
    route (obs c sv) = .NAstar ∨ route (obs c sv) = .Igap ∨ route (obs c sv) = .Iconf := by
  have hnED : ¬ (route (obs c sv) = .E ∨ route (obs c sv) = .D) := fun h => theorem1a c sv tv inT ht A1 A2 h hT
  have hnP : route (obs c sv) ≠ .P := fun h => hP (route_P_inP ht h)
  cases hroute : route (obs c sv) with
  | E => exact absurd (Or.inl hroute) hnED
  | D => exact absurd (Or.inr hroute) hnED
  | P => exact absurd hroute hnP
  | Iconf => exact Or.inr (Or.inr rfl)
  | Igap => exact Or.inr (Or.inl rfl)
  | NAstar => exact Or.inl rfl

/-- footprint covers every atom the certificate reads -/
def Covers (c : Ctx α) : Prop :=
  (∀ a ∈ c.eFm.atoms, a ∈ c.foot) ∧ (∀ r ∈ c.deny, ∀ a ∈ r.atoms, a ∈ c.foot) ∧
  (∀ r ∈ c.permit, ∀ a ∈ r.atoms, a ∈ c.foot)

theorem statusOf_clean {sv : α → SV} {tv : α → Bool} {Φ : List α} (h : ∀ a ∈ Φ, sv a = .val (tv a)) :
    statusOf sv Φ = .ok := by
  unfold statusOf
  have h1 : Φ.any (fun a => sv a == .conflict) = false := by
    rw [List.any_eq_false]; intro a ha; rw [h a ha]; simp
  have h2 : Φ.any (fun a => sv a == .gap) = false := by
    rw [List.any_eq_false]; intro a ha; rw [h a ha]; simp
  simp [h1, h2]

/-- **Theorem 1(b), coverage-gap preservation**: if Φ(q) is clean (the store is exact on it) and
covers the certificate, every true unmet request is routed NA* (admitted to the demand graph). -/
theorem theorem1b_clean_NA (c : Ctx α) (sv : α → SV) (tv : α → Bool) (inT : Prop)
    (A1 : inN c tv → ¬ inT) (A2 : inE c tv → ¬ inT) (hT : inT) (hP : ¬ inP c tv)
    (hcov : Covers c) (hclean : ∀ a ∈ c.foot, sv a = .val (tv a)) : route (obs c sv) = .NAstar := by
  obtain ⟨hcE, hcD, hcP⟩ := hcov
  have hE : (obs c sv).eErr = false := by
    simp only [obs, beq_eq_false_iff_ne]
    have : c.eFm.eval (storeV sv) = c.eFm.eval (trueV tv) := by
      apply Fm.eval_congr; intro a ha; simp [storeV, trueV, hclean a (hcE a ha), SV.toK]
    rw [this]; intro h; exact A2 h hT
  have hden : ∀ r ∈ c.deny, r.rank (storeV sv) .D = .NA := by
    intro r hr
    have hx : r.rank (storeV sv) .D = r.rank (trueV tv) .D :=
      Rule.rank_exact sv tv r .D (fun a ha => hclean a (hcD r hr a ha))
    rw [hx]
    cases Rule.rank_bool tv r .D with
    | inl h => exact h
    | inr h => exact absurd ⟨r, hr, h⟩ (fun hn => A1 hn hT)
  have hper : ∀ r ∈ c.permit, r.rank (storeV sv) .P = .NA := by
    intro r hr
    have hx : r.rank (storeV sv) .P = r.rank (trueV tv) .P :=
      Rule.rank_exact sv tv r .P (fun a ha => hclean a (hcP r hr a ha))
    rw [hx]
    cases Rule.rank_bool tv r .P with
    | inl h => exact h
    | inr h => exact absurd ⟨r, hr, h⟩ hP
  have hD : (obs c sv).deny.any (· == .D) = false := by
    simp only [obs, List.any_map, List.any_eq_false, Function.comp]
    intro r hr; rw [hden r hr]; decide
  have hmd : Rank.maxList (obs c sv).deny = .NA := by
    rw [Rank.maxList_eq_NA]; simp only [obs, List.mem_map]
    intro x ⟨r, hr, hx⟩; rw [← hx]; exact hden r hr
  have hmp : Rank.maxList (obs c sv).permit = .NA := by
    rw [Rank.maxList_eq_NA]; simp only [obs, List.mem_map]
    intro x ⟨r, hr, hx⟩; rw [← hx]; exact hper r hr
  have hfoot : (obs c sv).foot = [.ok] := by simp only [obs, statusOf_clean hclean]
  unfold route
  simp only [hE, hD, hmd, hmp, Bool.false_eq_true, ↓reduceIte]
  simp [Rank.max, Rank.toNat, decRoute, footRoute, hfoot]

/-- **Theorem 1(c)**: a certificate that inspects only the atoms of P_t ∪ D misses the gap on
the attribute a held-out rule needs; the mining-footprint check exposes it. Atom 0 is read by
the deployed rule, atom 1 only by the held-out rule `h` (true for the request, unknown in store). -/
def fpDeployed : Rule Nat := { target := .atom 0, cond := .tt }
def fpHeldOut : Rule Nat := { target := .atom 1, cond := .tt }
def fpStore : Nat → SV := fun a => if a = 1 then .gap else .val false
def fpTruth : Nat → Bool := fun a => a == 1
def fpCtxDeployedOnly : Ctx Nat := { eFm := .ff, deny := [], permit := [fpDeployed], foot := [0] }
def fpCtxFootprint : Ctx Nat := { eFm := .ff, deny := [], permit := [fpDeployed], foot := [0, 1] }

theorem theorem1c_footprint :
    route (obs fpCtxDeployedOnly fpStore) = .NAstar ∧
    route (obs fpCtxFootprint fpStore) = .Igap ∧
    fpHeldOut.rank (trueV fpTruth) .P = .P ∧
    fpHeldOut.rank (storeV fpStore) .P = .I := by
  decide

/-- **Theorem 1(d)** (policy-only indistinguishability): a world is the store, the published policy
context and the (unobservable) truth. Any input filter `f : Obs → Bool` gives the same answer to a
world and to its twin that differs only in whether the request is true demand. -/
structure World (α : Type) where
  ctx : Ctx α
  sv : α → SV
  tv : α → Bool
  inT : Bool

def NAinvalid (W : World α) : Prop :=
  W.inT = false ∧ ¬ inN W.ctx W.tv ∧ ¬ inE W.ctx W.tv ∧ ¬ inP W.ctx W.tv

def Admissible (W : World α) : Prop :=
  Truthful W.sv W.tv ∧ (inN W.ctx W.tv → W.inT = false) ∧ (inE W.ctx W.tv → W.inT = false)

theorem theorem1d_twin (f : Obs → Bool) (W : World α) :
    f (obs W.ctx W.sv) = f (obs ({ W with inT := !W.inT } : World α).ctx ({ W with inT := !W.inT } : World α).sv) :=
  rfl

/-- no filter over certificates is complete on true demand and rejects NA-invalid requests:
the true-demand twin of an NA-invalid world is admissible and has the same observation -/
theorem theorem1d_no_separation (f : Obs → Bool) (W : World α) (hW : Admissible W) (hNA : NAinvalid W)
    (hcomplete : ∀ V : World α, Admissible V → V.inT = true → f (obs V.ctx V.sv) = true) :
    f (obs W.ctx W.sv) = true := by
  obtain ⟨_, hN, hE, _⟩ := hNA
  have hV : Admissible ({ W with inT := true } : World α) :=
    ⟨hW.1, fun h => absurd h hN, fun h => absurd h hE⟩
  exact hcomplete ({ W with inT := true } : World α) hV rfl

end CGTriage
