import CGTriage.Route
import CGTriage.Mining
/-!
# Proposition 4 — epoch buffer and cross-batch rejection memory

(a) a held request whose footprint has become clean and that the deployed policy grants on the
    valid-time catalogue is resolved as P (zero reviewer queries); a data-lag denial is never
    admitted to mining at all (no "workaround" rule);
(b) with a fixed truth and an exact reviewer, a rejection certificate stays sound in later
    batches (QSC's in-batch argument carries over);
(c) under a growing truth, the demand-triggered unlock C3u keeps soundness when every newly
    true permission of the residual shows up as new demand;
(d) counterexamples: attribute-epoch unlocking and a single false rejection under a noisy
    reviewer both produce false skips.
-/
namespace CGTriage
variable {α π : Type}

theorem maxList_le_P_of_mem_P : ∀ rs : List Rank, (∀ r ∈ rs, r = .NA ∨ r = .P) → .P ∈ rs → Rank.maxList rs = .P
  | [], _, h => by simp at h
  | r :: rs, hall, hmem => by
    simp only [Rank.maxList]
    have hr := hall r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x = .NA ∨ x = .P := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    cases List.mem_cons.mp hmem with
    | inl h =>
      subst h
      have hm : Rank.maxList rs = .NA ∨ Rank.maxList rs = .P := by
        by_cases hp : Rank.P ∈ rs
        · exact Or.inr (maxList_le_P_of_mem_P rs hrs hp)
        · left; rw [Rank.maxList_eq_NA]; intro x hx
          cases hrs x hx with
          | inl h => exact h
          | inr h => subst h; exact absurd hx hp
      cases hm with
      | inl h => rw [h]; decide
      | inr h => rw [h]; decide
    | inr h =>
      have hm := maxList_le_P_of_mem_P rs hrs h
      rw [hm]; cases hr with
      | inl h => rw [h]; decide
      | inr h => rw [h]; decide

/-- **Proposition 4(a)**: replay on a clean footprint resolves a valid-time-granted request as P -/
theorem prop4a_replay_P (c : Ctx α) (sv : α → SV) (tv : α → Bool)
    (hN : ¬ inN c tv) (hE : ¬ inE c tv) (hP : inP c tv)
    (hcov : Covers c) (hclean : ∀ a ∈ c.foot, sv a = .val (tv a)) : route (obs c sv) = .P := by
  obtain ⟨hcE, hcD, hcP⟩ := hcov
  have hEf : (obs c sv).eErr = false := by
    simp only [obs, beq_eq_false_iff_ne]
    have : c.eFm.eval (storeV sv) = c.eFm.eval (trueV tv) := by
      apply Fm.eval_congr; intro a ha; simp [storeV, trueV, hclean a (hcE a ha), SV.toK]
    rw [this]; exact hE
  have hden : ∀ r ∈ c.deny, r.rank (storeV sv) .D = .NA := by
    intro r hr
    rw [Rule.rank_exact sv tv r .D (fun a ha => hclean a (hcD r hr a ha))]
    cases Rule.rank_bool tv r .D with
    | inl h => exact h
    | inr h => exact absurd ⟨r, hr, h⟩ hN
  have hper : ∀ r ∈ c.permit, r.rank (storeV sv) .P = .NA ∨ r.rank (storeV sv) .P = .P := by
    intro r hr
    rw [Rule.rank_exact sv tv r .P (fun a ha => hclean a (hcP r hr a ha))]
    exact Rule.rank_bool tv r .P
  have hD : (obs c sv).deny.any (· == .D) = false := by
    simp only [obs, List.any_map, List.any_eq_false, Function.comp]
    intro r hr; rw [hden r hr]; decide
  have hmd : Rank.maxList (obs c sv).deny = .NA := by
    rw [Rank.maxList_eq_NA]; simp only [obs, List.mem_map]
    intro x ⟨r, hr, hx⟩; rw [← hx]; exact hden r hr
  have hmp : Rank.maxList (obs c sv).permit = .P := by
    apply maxList_le_P_of_mem_P
    · simp only [obs, List.mem_map]; intro x ⟨r, hr, hx⟩; rw [← hx]; exact hper r hr
    · obtain ⟨r, hr, hrP⟩ := hP
      simp only [obs, List.mem_map]
      refine ⟨r, hr, ?_⟩
      rw [Rule.rank_exact sv tv r .P (fun a ha => hclean a (hcP r hr a ha))]; exact hrP
  unfold route
  simp only [hEf, hD, hmd, hmp, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem permit_rank_ne_D (v : α → K) (r : Rule α) : r.rank v .P ≠ .D := by
  unfold Rule.rank; cases Fm.eval v r.target <;> cases Fm.eval v r.cond <;> decide

/-- **Proposition 4(a)**, no workaround rule: a request that the deployed policy already
grants on the valid-time catalogue (a pure data-lag or conflict denial) is never routed NA*,
whatever gaps and conflicts the store holds — it is resolved (P) or held (I), never mined. -/
theorem prop4a_no_workaround (c : Ctx α) (sv : α → SV) (tv : α → Bool) (ht : Truthful sv tv)
    (hN : ¬ inN c tv) (hE : ¬ inE c tv) (hP : inP c tv) : route (obs c sv) ≠ .NAstar := by
  intro hroute
  unfold route at hroute
  by_cases he : (obs c sv).eErr = true
  · exact hE (route_E_inE ht he)
  · by_cases hd : (obs c sv).deny.any (· == .D) = true
    · exact hN (deny_D_inN ht hd)
    · simp only [he, hd, Bool.false_eq_true, ↓reduceIte] at hroute
      obtain ⟨r, hr, hrP⟩ := hP
      -- the witness rule is not NA on the store (NA is definite and would be NA on the truth)
      have hne : r.rank (storeV sv) .P ≠ .NA := by
        intro h0
        have hx := Rule.rank_definite sv tv ht r .P (by rw [h0]; decide)
        rw [h0, hrP] at hx; cases hx
      have hmp : Rank.maxList (obs c sv).permit ≠ .NA := by
        rw [Ne, Rank.maxList_eq_NA]; intro hall
        exact hne (hall _ (by simp only [obs, List.mem_map]; exact ⟨r, hr, rfl⟩))
      -- the combined rank is P or I, so the route is P or an I-route
      have hmax : Rank.max (Rank.maxList (obs c sv).deny) (Rank.maxList (obs c sv).permit) = .P ∨
          Rank.max (Rank.maxList (obs c sv).deny) (Rank.maxList (obs c sv).permit) = .I := by
        have hpD : Rank.maxList (obs c sv).permit ≠ .D := by
          rw [Ne, Rank.maxList_eq_D]; simp only [obs, List.mem_map]
          intro ⟨r', _, h'⟩; exact permit_rank_ne_D _ r' h'
        have hdD : Rank.maxList (obs c sv).deny ≠ .D := by
          rw [Ne, Rank.maxList_eq_D]; intro hm
          apply hd; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨.D, hm, rfl⟩
        revert hmp hpD hdD
        cases Rank.maxList (obs c sv).deny <;> cases Rank.maxList (obs c sv).permit <;> decide
      cases hmax with
      | inl h => rw [h] at hroute; simp [decRoute] at hroute
      | inr h =>
        rw [h] at hroute
        by_cases hc : (obs c sv).conflictBlocker = true <;> simp [decRoute, hc] at hroute

/-- **Proposition 4(b)**: fixed truth, exact reviewer (Sem(P_b) ⊆ T): a certificate R rejected at
b0 still proves every later candidate whose NewAllow contains its residual R \ Sem(P_b) invalid -/
theorem prop4b (R cur T na : π → Bool) (hrej : ∃ p, R p = true ∧ T p = false)
    (hcur : ∀ p, cur p = true → T p = true) (hres : ∀ p, R p = true → cur p = false → na p = true) :
    ¬ ExactApproves na T := by
  intro ⟨_, hsub⟩
  obtain ⟨p, hR, hT⟩ := hrej
  have hc : cur p = false := by
    cases h : cur p with
    | false => rfl
    | true => rw [hcur p h] at hT; cases hT
  rw [hsub p (hres p hR hc)] at hT
  cases hT

/-- **Proposition 4(c)** (C3u): truth grows (T0 at the rejection, T now); if every newly true
permission of the residual has arrived as new outstanding demand (`newD`) and the unlock did not
fire (no new demand in the residual), skipping is still sound -/
theorem prop4c (R cur T0 T newD na : π → Bool)
    (hrej : ∃ p, R p = true ∧ T0 p = false ∧ cur p = false)
    (hwit : ∀ p, R p = true → cur p = false → T p = true → T0 p = false → newD p = true)
    (hnounlock : ∀ p, R p = true → cur p = false → newD p = false)
    (hres : ∀ p, R p = true → cur p = false → na p = true) :
    ¬ ExactApproves na T := by
  intro ⟨_, hsub⟩
  obtain ⟨p, hR, hT0, hc⟩ := hrej
  have hT : T p = true := hsub p (hres p hR hc)
  have h1 := hwit p hR hc hT hT0
  rw [hnounlock p hR hc] at h1
  cases h1

/-- **Proposition 4(d)**: unlocking on attribute epochs is the wrong signal. Truth grows by
a rule activation without any attribute change; the epoch-unlocked memory keeps the certificate
and blocks a valid candidate, while C3u's demand signal would retire it. -/
theorem prop4d_epoch_unlock :
    let R : Nat → Bool := fun p => p == 0
    let T0 : Nat → Bool := fun _ => false
    let T : Nat → Bool := fun p => p == 0
    let cur : Nat → Bool := fun _ => false
    let na : Nat → Bool := fun p => p == 0
    let newD : Nat → Bool := fun p => p == 0
    let attributeChanged : Bool := false
    ¬ ExactApproves R T0 ∧ ExactApproves na T ∧ (∀ p, R p = true → cur p = false → na p = true) ∧
      attributeChanged = false ∧ (∃ p, R p = true ∧ cur p = false ∧ newD p = true) := by
  refine ⟨?_, ⟨⟨0, rfl⟩, fun p h => h⟩, fun p h _ => h, rfl, ⟨0, rfl, rfl, rfl⟩⟩
  intro ⟨_, hsub⟩
  have := hsub 0 rfl
  cases this

/-- **Proposition 4(d)**: under a noisy reviewer a valid candidate can be rejected; its demand
existed already, so no new demand ever falls into the residual: C3u never unlocks and every later
valid candidate covering the residual is skipped (a persistent false skip). -/
theorem prop4d_noisy_skip :
    let R : Nat → Bool := fun p => p == 0
    let T : Nat → Bool := fun p => p == 0
    let cur : Nat → Bool := fun _ => false
    let na : Nat → Bool := fun p => p == 0 || p == 1
    let T' : Nat → Bool := fun p => p == 0 || p == 1
    let newD : Nat → Bool := fun _ => false
    ExactApproves R T ∧ (∀ p, R p = true → cur p = false → newD p = false) ∧
      (∀ p, R p = true → cur p = false → na p = true) ∧ ExactApproves na T' := by
  refine ⟨⟨⟨0, rfl⟩, fun p h => h⟩, fun _ _ _ => rfl, fun p h _ => ?_, ⟨⟨0, rfl⟩, fun p h => h⟩⟩
  simp only [beq_iff_eq] at h; subst h; rfl

/-- **Proposition 4(e)**, the re-verification trade-off is structural: with an exact reviewer a re-verification
query on a candidate blocked by a sound certificate (its invalid witness still in the residual) is
a certain rejection — the same argument as 4(b) -/
theorem prop4e_reverify_exact_rejects (R cur T na : π → Bool) (hrej : ∃ p, R p = true ∧ T p = false)
    (hcur : ∀ p, cur p = true → T p = true) (hres : ∀ p, R p = true → cur p = false → na p = true) :
    ¬ ExactApproves na T :=
  prop4b R cur T na hrej hcur hres

/-- … so `k` re-verification queries without approvals can only lower QAR: A/(F+k) ≤ A/F
(stated by cross-multiplication) -/
theorem prop4e_reverify_cost (A F k : Nat) : A * F ≤ A * (F + k) :=
  Nat.mul_le_mul_left A (Nat.le_add_right F k)

/-- … and with a noisy reviewer one re-query answered "yes" retires the false certificate: the
engine deletes every certificate carrying the re-verified identity, so none of them blocks again -/
theorem prop4e_reverify_retires (certs : List (Nat × (π → Bool))) (rid : Nat) :
    ∀ c ∈ certs.filter (fun c => c.1 != rid), c.1 ≠ rid := by
  intro c hc
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hc
  exact hc.2

end CGTriage
