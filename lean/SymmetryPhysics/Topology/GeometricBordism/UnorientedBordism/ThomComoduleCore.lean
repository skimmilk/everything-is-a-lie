/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.MilnorDualPairing

/-!
# Dual Thom Comodule Core: Series Coefficients and Coaction `ψ : A →ₐ 𝒜_* ⊗ A`

Constructs the dual Thom polynomial algebra `ThomDualAlg = 𝔽₂[b₁, b₂, …]` (`deg b_n = n`,
`b₀ = 1`) and its left `MilnorDualSteenrod`-comodule algebra structure `thomCoact`:

1. `thomSeriesPow k m ∈ (𝒜_*)_{m-k}`: coefficients of `(∑_{r ≥ 0} ξ_r t^{2^r})^k`, verified
   against `sqPolyAction 1 a (x^k)` (`coeff_sqPolyAction_X_pow`) and shown to satisfy
   `milnorCoprod_thomSeriesPow`.
2. `mvMonoBasis` and `milnorPairingTensor_right_eq_zero_iff`: non-degeneracy of the Milnor
   tensor pairing on `𝒜_* ⊗ 𝒜_*`.
3. `ThomDualAlg`, `thomDualDeg`, `thomDualBasis`, and `thomCoact`: proved coassociative
   (`thomCoact_coassoc`), counital (`thomCoact_counit`), and degree-compatible
   (`thomCoact_mem_graded`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Thom Power-Series Coefficients in `𝒜_*` -/

/-- `m`-th coefficient of `Ξ(t) = ∑_{r ≥ 0} ξ_r t^{2^r}` in `MilnorDualSteenrod`. -/
noncomputable def xiSeriesCoeff (m : ℕ) : MilnorDualSteenrod :=
  if m ≠ 0 ∧ 2 ^ Nat.log 2 m = m then xiGen (Nat.log 2 m) else 0

lemma xiSeriesCoeff_zero : xiSeriesCoeff 0 = 0 := by simp [xiSeriesCoeff]

lemma xiSeriesCoeff_two_pow (r : ℕ) : xiSeriesCoeff (2 ^ r) = xiGen r := by
  have hlog : Nat.log 2 (2 ^ r) = r := Nat.log_pow (by omega : 1 < 2) r
  simp [xiSeriesCoeff, hlog]

lemma xiSeriesCoeff_one : xiSeriesCoeff 1 = 1 := by
  simpa [pow_zero, xiGen_zero] using xiSeriesCoeff_two_pow 0

lemma xiSeriesCoeff_eq_zero_of_not_pow2 {m : ℕ} (h : ∀ r : ℕ, m ≠ 2 ^ r) :
    xiSeriesCoeff m = 0 := by
  simp only [xiSeriesCoeff]; rw [if_neg]; rintro ⟨_, heq⟩; exact h (Nat.log 2 m) heq.symm

lemma mul_mem_milnorDeg {d₁ d₂ : ℕ} {x y : MilnorDualSteenrod}
    (hx : x ∈ milnorDeg d₁) (hy : y ∈ milnorDeg d₂) : x * y ∈ milnorDeg (d₁ + d₂) := fun e he => by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul x y he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [milnorMonoDeg_add, hx e₁ he₁, hy e₂ he₂]

lemma one_mem_milnorDeg : (1 : MilnorDualSteenrod) ∈ milnorDeg 0 := by
  simpa [milnorMonoDeg_zero, MvPolynomial.monomial_zero'] using monomial_mem_milnorDeg 0

lemma xiGen_mem_milnorDeg (r : ℕ) : xiGen r ∈ milnorDeg (xiDeg r) := by
  cases r with
  | zero => exact one_mem_milnorDeg
  | succ k =>
    have h := monomial_mem_milnorDeg (Finsupp.single k 1)
    have hd : milnorMonoDeg (Finsupp.single k 1) = xiDeg (k + 1) := by
      rw [milnorMonoDeg, Finsupp.sum_single_index (zero_mul _), one_mul]
    rw [hd] at h; simpa [xiGen, MvPolynomial.X] using h

lemma xiSeriesCoeff_mem_milnorDeg (m : ℕ) : xiSeriesCoeff m ∈ milnorDeg (m - 1) := by
  simp only [xiSeriesCoeff]; split_ifs with h
  · have hdeg : xiDeg (Nat.log 2 m) = m - 1 := by rw [xiDeg, h.2]
    rw [← hdeg]; exact xiGen_mem_milnorDeg _
  · exact Submodule.zero_mem _

/-- `m`-th coefficient of `(Ξ(t))^k = (∑_{r ≥ 0} ξ_r t^{2^r})^k` in `MilnorDualSteenrod`. -/
noncomputable def thomSeriesPow : ℕ → ℕ → MilnorDualSteenrod
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ p ∈ Finset.antidiagonal m, thomSeriesPow k p.1 * xiSeriesCoeff p.2

lemma thomSeriesPow_one (m : ℕ) : thomSeriesPow 1 m = xiSeriesCoeff m := by
  rw [thomSeriesPow, Finset.sum_eq_single (0, m)]
  · simp [thomSeriesPow]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
    simp [thomSeriesPow, hp1]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) hnot

lemma thomSeriesPow_eq_zero_of_lt : ∀ {k m : ℕ}, m < k → thomSeriesPow k m = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, hm => by
    rw [thomSeriesPow]; refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, xiSeriesCoeff_zero, mul_zero]
    · rw [thomSeriesPow_eq_zero_of_lt (by omega : p.1 < k), zero_mul]

lemma thomSeriesPow_self : ∀ k : ℕ, thomSeriesPow k k = 1
  | 0 => by simp [thomSeriesPow]
  | k + 1 => by
    rw [thomSeriesPow, Finset.sum_eq_single (k, 1)]
    · rw [thomSeriesPow_self k, xiSeriesCoeff_one, mul_one]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, xiSeriesCoeff_zero, mul_zero]
      · have hlt : p.1 < k := by have : p.2 ≠ 1 := fun h1 => hne (Prod.ext (by omega) h1); omega
        rw [thomSeriesPow_eq_zero_of_lt hlt, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hnot

lemma thomSeriesPow_mem_milnorDeg :
    ∀ {k m : ℕ}, k ≤ m → thomSeriesPow k m ∈ milnorDeg (m - k)
  | 0, m, _ => by
    simp only [thomSeriesPow, Nat.sub_zero]; split_ifs with hm
    · subst hm; exact one_mem_milnorDeg
    · exact Submodule.zero_mem _
  | k + 1, m, hkm => by
    rw [thomSeriesPow]; refine Submodule.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, xiSeriesCoeff_zero, mul_zero]; exact Submodule.zero_mem _
    · by_cases hlt : p.1 < k
      · rw [thomSeriesPow_eq_zero_of_lt hlt, zero_mul]; exact Submodule.zero_mem _
      · have h1 := mul_mem_milnorDeg (thomSeriesPow_mem_milnorDeg (by omega : k ≤ p.1))
          (xiSeriesCoeff_mem_milnorDeg p.2)
        rwa [show p.1 - k + (p.2 - 1) = m - (k + 1) by omega] at h1

lemma milnorCounit_xiSeriesCoeff (m : ℕ) :
    milnorCounit (xiSeriesCoeff m) = if m = 1 then 1 else 0 := by
  simp only [xiSeriesCoeff]; split_ifs with h h1 h1
  · subst h1; simp
  · have hlog : Nat.log 2 m ≠ 0 := fun h0 => by rw [h0, pow_zero] at h; exact h1 h.2.symm
    rw [milnorCounit_xiGen, if_neg hlog]
  · subst h1; exfalso; exact h ⟨Nat.one_ne_zero, by simp⟩
  · exact map_zero _

lemma milnorCounit_thomSeriesPow :
    ∀ k m : ℕ, milnorCounit (thomSeriesPow k m) = if m = k then 1 else 0
  | 0, m => by simp only [thomSeriesPow]; split_ifs <;> simp
  | k + 1, m => by
    rw [thomSeriesPow, map_sum]
    by_cases hm : m = k + 1
    · subst hm; rw [if_pos rfl, Finset.sum_eq_single (k, 1)]
      · rw [map_mul, milnorCounit_thomSeriesPow k k, milnorCounit_xiSeriesCoeff 1]; simp
      · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
        rw [map_mul, milnorCounit_thomSeriesPow, milnorCounit_xiSeriesCoeff]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1 h2) hne
        · simp
        · simp
        · simp
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hnot
    · rw [if_neg hm]; refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [map_mul, milnorCounit_thomSeriesPow, milnorCounit_xiSeriesCoeff]
      split_ifs with h1 h2 <;> [omega; simp; simp; simp]

private lemma coeff_sqPolyAction_X_eq_xiSeriesCoeff (m : ℕ) (a : SteenrodAlgebra) :
    MvPolynomial.coeff (Finsupp.single 0 m) (sqPolyAction 1 a (MvPolynomial.X 0)) =
      milnorPairing a (xiSeriesCoeff m) := by
  by_cases hp : m ≠ 0 ∧ 2 ^ Nat.log 2 m = m
  · have hxi : xiSeriesCoeff m = xiGen (Nat.log 2 m) := by simp [xiSeriesCoeff, hp]
    rw [hxi, milnorPairing_xiGen, hp.2]
  · have hxi : xiSeriesCoeff m = 0 := by simp [xiSeriesCoeff, hp]
    rw [hxi, map_zero]; by_contra hnz
    have hpow := (sqPolyAction_pow2_ge a 1 (MvPolynomial.X 0) (fun s hs => by
      rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with h
      · subst h; exact ⟨fun i => by fin_cases i; exact ⟨0, by simp⟩, fun i => by fin_cases i; simp⟩
      · exact absurd rfl hs) _ (MvPolynomial.mem_support_iff.mpr hnz)).1 0
    rcases hpow with ⟨r, hr⟩; simp only [Finsupp.single_eq_same] at hr
    exact hp ⟨by rw [hr]; exact Nat.ne_of_gt (Nat.two_pow_pos r),
      by rw [hr, Nat.log_pow (by omega : 1 < 2)]⟩

/-- Polynomial evaluation identity: `coeff (x^m) (a · x^k) = ⟨a, thomSeriesPow k m⟩`. -/
theorem coeff_sqPolyAction_X_pow :
    ∀ (k m : ℕ) (a : SteenrodAlgebra),
      MvPolynomial.coeff (Finsupp.single 0 m) (sqPolyAction 1 a (MvPolynomial.X 0 ^ k)) =
        milnorPairing a (thomSeriesPow k m)
  | 0, m, a => by
    rw [pow_zero]
    have hmon0 : ∀ I : List ℕ, I.sum = 0 → sqPolyAction 1 (sqMonomial I) (1 : PolyMod2 1) = 1 := by
      intro I; induction I with
      | nil => intro _; simp
      | cons b L ih =>
        intro h; simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
        rw [sqMonomial_cons, h.1, sqGen_zero, one_mul]; exact ih h.2
    have hmonPos : ∀ I : List ℕ, 0 < I.sum → sqPolyAction 1 (sqMonomial I) (1 : PolyMod2 1) = 0 := by
      intro I; induction I with
      | nil => intro h; simp at h
      | cons r L ih =>
        intro h; rw [sqMonomial_cons, map_mul, Module.End.mul_apply]
        by_cases hL : L.sum = 0
        · rw [hmon0 L hL, sqPolyAction_sqGen, sqPolyOp_one, if_neg (by simp at h; omega)]
        · rw [ih (Nat.pos_of_ne_zero hL), map_zero]
    have h1 : sqPolyAction 1 a (1 : PolyMod2 1) = steenrodCounit a • (1 : PolyMod2 1) := by
      have ha : a ∈ ⨆ d : ℕ, steenrodDeg d := by rw [iSup_steenrodDeg_eq_top]; trivial
      induction ha using Submodule.iSup_induction' with
      | mem d u hu =>
        cases d with
        | zero =>
          have hu0 : u = steenrodCounit u • (1 : SteenrodAlgebra) := by
            have h := degProj_of_mem_steenrodDeg (d := 0) hu
            rw [if_pos rfl, degProj_zero_eq_counit] at h; exact h.symm
          rw [hu0]; simp [map_smul]
        | succ d' =>
          rw [steenrodCounit_of_mem_steenrodDeg_pos (Nat.succ_pos d') hu, zero_smul]
          induction hu using Submodule.span_induction with
          | mem x hx => rcases hx with ⟨I, hI, rfl⟩; exact hmonPos I (by omega)
          | zero => simp
          | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
          | smul _ _ _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih1, ih2]
    rw [h1, MvPolynomial.coeff_smul, MvPolynomial.coeff_one, smul_eq_mul, thomSeriesPow]
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 m := fun h =>
        hm (by have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simpa using this.symm)
      rw [if_neg hne, if_neg hm, mul_zero, map_zero]
  | k + 1, m, a => by
    rw [pow_succ, sqPolyAction_mul_poly, thomSeriesPow, map_sum]
    have hlin : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        MvPolynomial.coeff (Finsupp.single 0 m) (mulEvalPoly 1 (MvPolynomial.X 0 ^ k) (MvPolynomial.X 0) z) =
        ∑ p ∈ Finset.antidiagonal m,
          milnorPairingTensor z (thomSeriesPow k p.1 ⊗ₜ[ZMod 2] xiSeriesCoeff p.2) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change MvPolynomial.coeff (Finsupp.single 0 m)
          (sqPolyAction 1 u (MvPolynomial.X 0 ^ k) * sqPolyAction 1 v (MvPolynomial.X 0)) = _
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_bij (fun q _ => (q.1 0, q.2 0)) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_antidiagonal] at hq ⊢
          simpa using congrArg (fun e : Fin 1 →₀ ℕ => e 0) hq
        · intro q₁ _ q₂ _ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext (Finsupp.ext fun i => by fin_cases i; exact h1)
            (Finsupp.ext fun i => by fin_cases i; exact h2)
        · intro p hp; rw [Finset.mem_antidiagonal] at hp
          exact ⟨(Finsupp.single 0 p.1, Finsupp.single 0 p.2),
            by rw [Finset.mem_antidiagonal, ← Finsupp.single_add, hp], by simp⟩
        · intro q _
          have hq1 : q.1 = Finsupp.single 0 (q.1 0) := Finsupp.ext fun i => by fin_cases i; simp
          have hq2 : q.2 = Finsupp.single 0 (q.2 0) := Finsupp.ext fun i => by fin_cases i; simp
          conv_lhs => rw [hq1, hq2]
          rw [coeff_sqPolyAction_X_pow k (q.1 0) u, coeff_sqPolyAction_X_eq_xiSeriesCoeff (q.2 0) v,
            milnorPairingTensor_tmul]
      | add _ _ ih1 ih2 =>
        simp only [map_add, MvPolynomial.coeff_add, LinearMap.add_apply, ih1, ih2, Finset.sum_add_distrib]
    rw [hlin (steenrodCoprod a)]
    exact Finset.sum_congr rfl fun p _ => (milnorPairing_mul_right a _ _).symm

/-! ### Part 2: Non-Degeneracy of the Milnor Pairing and Coproduct of `thomSeriesPow` -/

/-- Monomial basis of `MvPolynomial σ (ZMod 2)`. -/
noncomputable def mvMonoBasis (σ : Type*) :
    Module.Basis (σ →₀ ℕ) (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  Module.Basis.mk (v := fun e => MvPolynomial.monomial e 1)
    (by
      classical
      rw [linearIndependent_iff']; intro s g hsum e he
      have hc := congrArg (MvPolynomial.coeff e) hsum
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul, MvPolynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single e] at hc
      · simpa using hc
      · intro e' _ hne; rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd he hnot)
    (by
      intro p _
      have hp : p = ∑ e ∈ p.support, MvPolynomial.coeff e p • MvPolynomial.monomial e 1 := by
        conv_lhs => rw [MvPolynomial.as_sum p]
        exact Finset.sum_congr rfl fun e _ => by simp [MvPolynomial.smul_monomial]
      rw [hp]; exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))

@[simp] lemma mvMonoBasis_apply {σ : Type*} (e : σ →₀ ℕ) :
    mvMonoBasis σ e = MvPolynomial.monomial e 1 := by simp [mvMonoBasis]

lemma mvMonoBasis_repr_apply {σ : Type*} (p : MvPolynomial σ (ZMod 2)) (e : σ →₀ ℕ) :
    (mvMonoBasis σ).repr p e = MvPolynomial.coeff e p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]; rw [map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ s ∈ p.support,
      (mvMonoBasis σ).repr (MvPolynomial.monomial s (MvPolynomial.coeff s p)) e =
        if s = e then MvPolynomial.coeff e p else 0 := fun s _ => by
    rw [show MvPolynomial.monomial s (MvPolynomial.coeff s p) =
        MvPolynomial.coeff s p • mvMonoBasis σ s by simp [MvPolynomial.smul_monomial],
      map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with he <;> [rfl; exact (MvPolynomial.notMem_support_iff.mp he).symm]

private lemma exists_dual_milnor_mono (e : ℕ →₀ ℕ) :
    ∃ a : SteenrodAlgebra, ∀ s : ℕ →₀ ℕ,
      milnorPairing a (MvPolynomial.monomial s 1) = if s = e then 1 else 0 := by
  let d := milnorMonoDeg e
  let φ : Module.Dual (ZMod 2) (milnorDeg d) :=
    { toFun := fun x => MvPolynomial.coeff e x.1
      map_add' := fun _ _ => MvPolynomial.coeff_add _ _ _
      map_smul' := fun _ _ => MvPolynomial.coeff_smul _ _ _ }
  rcases (milnorDual_hopf_pairing d).1.2 φ with ⟨a, ha⟩
  refine ⟨a.1, fun s => ?_⟩
  by_cases hs : milnorMonoDeg s = d
  · have hmem : MvPolynomial.monomial s (1 : ZMod 2) ∈ milnorDeg d :=
      Eq.mp (congrArg (fun k => MvPolynomial.monomial s (1 : ZMod 2) ∈ milnorDeg k) hs)
        (monomial_mem_milnorDeg s)
    simpa [milnorPairingMap, φ, MvPolynomial.coeff_monomial] using
      LinearMap.congr_fun ha ⟨MvPolynomial.monomial s 1, hmem⟩
  · rw [if_neg (fun (h : s = e) => hs (h ▸ rfl))]
    exact milnorPairing_deg_ne (Ne.symm hs) a.2 (monomial_mem_milnorDeg s)

/-- Right non-degeneracy of the tensor Milnor pairing on `𝒜_* ⊗ 𝒜_*`. -/
theorem milnorPairingTensor_right_eq_zero_iff (w : MilnorDualSteenrod ⊗[ZMod 2] MilnorDualSteenrod) :
    (∀ a b : SteenrodAlgebra, milnorPairingTensor (a ⊗ₜ[ZMod 2] b) w = 0) ↔ w = 0 := by
  constructor
  · intro hw
    let B := (mvMonoBasis ℕ).tensorProduct (mvMonoBasis ℕ)
    have hB : ∀ q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ),
        B q = MvPolynomial.monomial q.1 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial q.2 1 := fun ⟨q₁, q₂⟩ => by
      simp [B, Module.Basis.tensorProduct_apply]
    apply B.repr.injective; ext p; rcases p with ⟨e₁, e₂⟩
    rcases exists_dual_milnor_mono e₁ with ⟨a, ha⟩
    rcases exists_dual_milnor_mono e₂ with ⟨b, hb⟩
    have hw_exp : w = ∑ q ∈ (B.repr w).support, B.repr w q •
        (MvPolynomial.monomial q.1 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial q.2 1) := by
      conv_lhs => rw [← B.linearCombination_repr w]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, hB]
    have h0 := hw a b; conv_lhs at h0 => rw [hw_exp]
    rw [map_sum] at h0
    have hterm : ∀ q ∈ (B.repr w).support,
        milnorPairingTensor (a ⊗ₜ[ZMod 2] b)
          (B.repr w q • (MvPolynomial.monomial q.1 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial q.2 1)) =
          if q = (e₁, e₂) then B.repr w (e₁, e₂) else 0 := fun q _ => by
      rw [map_smul, milnorPairingTensor_tmul, ha q.1, hb q.2, smul_eq_mul]
      by_cases hq : q = (e₁, e₂)
      · subst hq; simp
      · rw [if_neg hq]; by_cases h1 : q.1 = e₁
        · simp [h1, show q.2 ≠ e₂ from fun h => hq (Prod.ext h1 h)]
        · simp [h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs at h0 with hmem <;> [exact h0; exact Finsupp.notMem_support_iff.mp hmem]
  · rintro rfl _ _; simp

/-- Milnor coproduct formula for `thomSeriesPow k m`. -/
theorem milnorCoprod_thomSeriesPow (k m : ℕ) :
    milnorCoprod (thomSeriesPow k m) =
      ∑ j ∈ Finset.range (m + 1), thomSeriesPow j m ⊗ₜ[ZMod 2] thomSeriesPow k j := by
  rw [← sub_eq_zero, ← milnorPairingTensor_right_eq_zero_iff]; intro a b
  rw [map_sub, sub_eq_zero, ← milnorPairing_mul_left, ← coeff_sqPolyAction_X_pow k m (a * b),
    map_mul, Module.End.mul_apply, map_sum]
  set f := sqPolyAction 1 b (MvPolynomial.X 0 ^ k)
  have hf_exp : f = ∑ e ∈ f.support, MvPolynomial.coeff e f • (MvPolynomial.X 0 ^ e 0) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : e = Finsupp.single 0 (e 0) := Finsupp.ext fun i => by fin_cases i; simp
    have hX : (MvPolynomial.X (0 : Fin 1) : PolyMod2 1) ^ e 0 = MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one, ← he]
    rw [hX, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hf_exp]; rw [map_sum, MvPolynomial.coeff_sum]
  have hLHS : ∑ e ∈ f.support, MvPolynomial.coeff (Finsupp.single 0 m)
      (sqPolyAction 1 a (MvPolynomial.coeff e f • MvPolynomial.X 0 ^ e 0)) =
      ∑ e ∈ f.support.filter (fun e => e 0 < m + 1),
        milnorPairing a (thomSeriesPow (e 0) m) * MvPolynomial.coeff e f := by
    rw [Finset.sum_congr rfl fun e _ => by
      rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_sqPolyAction_X_pow, mul_comm]]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    rw [thomSeriesPow_eq_zero_of_lt (by have := hnot he; omega), map_zero, zero_mul]
  rw [hLHS]; symm
  have hRHS : ∑ j ∈ Finset.range (m + 1),
      milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (thomSeriesPow j m ⊗ₜ[ZMod 2] thomSeriesPow k j) =
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j => Finsupp.single (0 : Fin 1) j ∈ f.support),
        milnorPairing a (thomSeriesPow j m) * MvPolynomial.coeff (Finsupp.single 0 j) f := by
    rw [Finset.sum_congr rfl fun j _ => by rw [milnorPairingTensor_tmul, ← coeff_sqPolyAction_X_pow k j b]]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    simp only [Finset.mem_filter, not_and] at hnot
    rw [MvPolynomial.notMem_support_iff.mp (hnot hj), mul_zero]
  rw [hRHS]
  refine Finset.sum_bij (fun j _ => Finsupp.single (0 : Fin 1) j)
    (fun j hj => by simp only [Finset.mem_filter, Finset.mem_range, Finsupp.single_eq_same] at hj ⊢; exact ⟨hj.2, hj.1⟩)
    (fun j₁ _ j₂ _ h => by simpa using congrArg (fun e : Fin 1 →₀ ℕ => e 0) h)
    (fun e he => by
      simp only [Finset.mem_filter] at he
      have heq : Finsupp.single (0 : Fin 1) (e 0) = e := Finsupp.ext fun i => by fin_cases i; simp
      exact ⟨e 0, by simp only [Finset.mem_filter, Finset.mem_range, heq]; exact ⟨he.2, he.1⟩, heq⟩)
    (fun _ _ => by simp)

/-! ### Part 3: The Dual Thom Comodule Algebra `ThomDualAlg = 𝔽₂[b₁, b₂, …]` -/

/-- Dual Thom polynomial algebra `A = 𝔽₂[b₁, b₂, …]`, where `X k` represents `b_{k+1}`. -/
abbrev ThomDualAlg := MvPolynomial ℕ (ZMod 2)

/-- Generators `bₙ ∈ ThomDualAlg`, with `b₀ = 1` and `b_{k+1} = X k`. -/
noncomputable def bGen : ℕ → ThomDualAlg
  | 0 => 1
  | k + 1 => MvPolynomial.X k

lemma bGen_zero : bGen 0 = 1 := rfl
lemma bGen_succ (k : ℕ) : bGen (k + 1) = MvPolynomial.X k := rfl

/-- Weighted degree `∑ c_k (k + 1)` of a monomial exponent in `ThomDualAlg`. -/
def thomMonoDeg (e : ℕ →₀ ℕ) : ℕ := e.sum fun k c => c * (k + 1)

lemma thomMonoDeg_zero : thomMonoDeg 0 = 0 := by simp [thomMonoDeg]
lemma thomMonoDeg_add (e₁ e₂ : ℕ →₀ ℕ) : thomMonoDeg (e₁ + e₂) = thomMonoDeg e₁ + thomMonoDeg e₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
lemma thomMonoDeg_single (k c : ℕ) : thomMonoDeg (Finsupp.single k c) = c * (k + 1) :=
  Finsupp.sum_single_index (zero_mul _)

/-- Homogeneous degree-`d` subspace `A_d ⊆ ThomDualAlg`. -/
def thomDualDeg (d : ℕ) : Submodule (ZMod 2) ThomDualAlg where
  carrier := { p | ∀ e ∈ p.support, thomMonoDeg e = d }
  zero_mem' := by simp
  add_mem' := fun hp hq e he => (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (hp e) (hq e)
  smul_mem' := fun _ _ hp e he => hp e (MvPolynomial.support_smul he)

abbrev ThomMonoOfDeg (d : ℕ) := { e : ℕ →₀ ℕ // thomMonoDeg e = d }

lemma monomial_mem_thomDualDeg (e : ℕ →₀ ℕ) :
    MvPolynomial.monomial e (1 : ZMod 2) ∈ thomDualDeg (thomMonoDeg e) := fun s hs => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with h <;> [exact h ▸ rfl; exact absurd rfl hs]

lemma one_mem_thomDualDeg : (1 : ThomDualAlg) ∈ thomDualDeg 0 := by
  simpa [thomMonoDeg_zero, MvPolynomial.monomial_zero'] using monomial_mem_thomDualDeg 0

lemma mul_mem_thomDualDeg {d₁ d₂ : ℕ} {x y : ThomDualAlg}
    (hx : x ∈ thomDualDeg d₁) (hy : y ∈ thomDualDeg d₂) : x * y ∈ thomDualDeg (d₁ + d₂) := fun e he => by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul x y he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [thomMonoDeg_add, hx e₁ he₁, hy e₂ he₂]

lemma bGen_mem_thomDualDeg (n : ℕ) : bGen n ∈ thomDualDeg n := by
  cases n with
  | zero => exact one_mem_thomDualDeg
  | succ k =>
    have h := monomial_mem_thomDualDeg (Finsupp.single k 1)
    rw [thomMonoDeg_single, one_mul] at h; simpa [bGen, MvPolynomial.X] using h

/-- Monomial basis of `thomDualDeg d`. -/
noncomputable def thomDualBasis (d : ℕ) :
    Module.Basis (ThomMonoOfDeg d) (ZMod 2) (thomDualDeg d) :=
  Module.Basis.mk
    (v := fun e => ⟨MvPolynomial.monomial e.1 1,
      Eq.mp (congrArg (fun k => MvPolynomial.monomial e.1 (1 : ZMod 2) ∈ thomDualDeg k) e.2)
        (monomial_mem_thomDualDeg e.1)⟩)
    (by
      rw [linearIndependent_iff']; intro s g hsum e he
      have hc := congrArg (fun x : thomDualDeg d => MvPolynomial.coeff e.1 x.1) hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul, Submodule.coe_zero, MvPolynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single e] at hc
      · simpa using hc
      · intro e' _ hne; rw [if_neg (fun h => hne (Subtype.ext h)), mul_zero]
      · intro hnot; exact absurd he hnot)
    (by
      intro ⟨p, hp⟩ _
      have hp_eq : (⟨p, hp⟩ : thomDualDeg d) = ∑ e ∈ p.support.attach, MvPolynomial.coeff e.1 p •
          (⟨MvPolynomial.monomial e.1 1,
            Eq.mp (congrArg (fun k => MvPolynomial.monomial e.1 (1 : ZMod 2) ∈ thomDualDeg k) (hp e.1 e.2))
              (monomial_mem_thomDualDeg e.1)⟩ : thomDualDeg d) := by
        apply Subtype.ext; change p = _; conv_lhs => rw [MvPolynomial.as_sum p]
        simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact (Finset.sum_attach p.support fun e => MvPolynomial.monomial e (MvPolynomial.coeff e p)).symm
      rw [hp_eq]
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e.1, hp e.1 e.2⟩, rfl⟩))

/-- Left `MilnorDualSteenrod`-comodule algebra map `ψ : A →ₐ[ZMod 2] 𝒜_* ⊗ A`. -/
noncomputable def thomCoact :
    ThomDualAlg →ₐ[ZMod 2] (MilnorDualSteenrod ⊗[ZMod 2] ThomDualAlg) :=
  MvPolynomial.aeval fun k =>
    ∑ j ∈ Finset.range (k + 2), thomSeriesPow (j + 1) (k + 2) ⊗ₜ[ZMod 2] bGen j

theorem thomCoact_bGen (n : ℕ) :
    thomCoact (bGen n) =
      ∑ j ∈ Finset.range (n + 1), thomSeriesPow (j + 1) (n + 1) ⊗ₜ[ZMod 2] bGen j := by
  cases n with
  | zero => simp [bGen, thomSeriesPow_self, Algebra.TensorProduct.one_def]
  | succ k => simp [thomCoact, bGen]

/-- Coassociativity of the left `𝒜_*`-comodule structure `thomCoact` on `ThomDualAlg`. -/
theorem thomCoact_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        MilnorDualSteenrod MilnorDualSteenrod ThomDualAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) ThomDualAlg)).comp
        thomCoact) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomCoact).comp
      thomCoact := by
  apply MvPolynomial.algHom_ext; intro k; set n := k + 1
  change (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
      MilnorDualSteenrod MilnorDualSteenrod ThomDualAlg).toAlgHom
    ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) ThomDualAlg)) (thomCoact (bGen n))) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomCoact) (thomCoact (bGen n))
  rw [thomCoact_bGen n, map_sum, map_sum, map_sum]
  have hLHS : ∀ j ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        MilnorDualSteenrod MilnorDualSteenrod ThomDualAlg).toAlgHom
        ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) ThomDualAlg))
          (thomSeriesPow (j + 1) (n + 1) ⊗ₜ[ZMod 2] bGen j)) =
      ∑ i ∈ Finset.range (n + 1),
        thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2] (thomSeriesPow (j + 1) (i + 1) ⊗ₜ[ZMod 2] bGen j) := by
    intro j _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCoprod_thomSeriesPow (j + 1) (n + 1),
      Finset.sum_range_succ', thomSeriesPow_eq_zero_of_lt (Nat.succ_pos j), TensorProduct.tmul_zero,
      add_zero, TensorProduct.sum_tmul, map_sum]; rfl
  have hRHS : ∀ i ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomCoact)
        (thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2] bGen i) =
      ∑ j ∈ Finset.range (n + 1),
        thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2] (thomSeriesPow (j + 1) (i + 1) ⊗ₜ[ZMod 2] bGen j) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, thomCoact_bGen i, TensorProduct.tmul_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [thomSeriesPow_eq_zero_of_lt (by omega : i + 1 < j + 1), TensorProduct.zero_tmul,
      TensorProduct.tmul_zero]
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS, Finset.sum_comm]

/-- Counit law for the left `𝒜_*`-comodule structure `thomCoact` on `ThomDualAlg`. -/
theorem thomCoact_counit :
    (Algebra.TensorProduct.lid (ZMod 2) ThomDualAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) ThomDualAlg)).comp
        thomCoact) = AlgHom.id (ZMod 2) ThomDualAlg := by
  apply MvPolynomial.algHom_ext; intro k
  change (Algebra.TensorProduct.lid (ZMod 2) ThomDualAlg).toAlgHom
    ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) ThomDualAlg))
      (thomCoact (bGen (k + 1)))) = bGen (k + 1)
  rw [thomCoact_bGen, map_sum, map_sum, Finset.sum_eq_single (k + 1)]
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCounit_thomSeriesPow, if_pos rfl]
    exact one_smul (ZMod 2) (bGen (k + 1))
  · intro j _ hne; rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCounit_thomSeriesPow,
      if_neg (by omega), TensorProduct.zero_tmul, map_zero]
  · intro hnot; rw [Finset.mem_range] at hnot; omega

/-- Degree compatibility of `thomCoact`: `A_d` maps into `∑_{p+q=d} (𝒜_*)_p ⊗ A_q`. -/
theorem thomCoact_mem_graded {d : ℕ} {y : ThomDualAlg} (hy : y ∈ thomDualDeg d) :
    thomCoact y ∈ Submodule.span (ZMod 2)
      { z | ∃ p q u v, p + q = d ∧ u ∈ milnorDeg p ∧ v ∈ thomDualDeg q ∧ z = u ⊗ₜ[ZMod 2] v } := by
  have hmono : ∀ e : ℕ →₀ ℕ,
      thomCoact (MvPolynomial.monomial e 1) ∈ Submodule.span (ZMod 2)
        { z | ∃ p q u v, p + q = thomMonoDeg e ∧ u ∈ milnorDeg p ∧ v ∈ thomDualDeg q ∧
          z = u ⊗ₜ[ZMod 2] v } := by
    intro e; induction e using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', map_one, map_one, Algebra.TensorProduct.one_def, thomMonoDeg_zero]
      exact Submodule.subset_span ⟨0, 0, 1, 1, rfl, one_mem_milnorDeg, one_mem_thomDualDeg, rfl⟩
    | single_add k c e hk hc ih =>
      clear hk hc; induction c with
      | zero => simpa using ih
      | succ c' ihc =>
        have hmul : MvPolynomial.monomial (Finsupp.single k (c' + 1) + e) (1 : ZMod 2) =
            bGen (k + 1) * MvPolynomial.monomial (Finsupp.single k c' + e) 1 := by
          rw [bGen_succ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← add_assoc,
            ← Finsupp.single_add, add_comm 1 c']
        have hdeg : thomMonoDeg (Finsupp.single k (c' + 1) + e) =
            (k + 1) + thomMonoDeg (Finsupp.single k c' + e) := by
          rw [thomMonoDeg_add, thomMonoDeg_add, thomMonoDeg_single, thomMonoDeg_single]; ring
        rw [hmul, map_mul, thomCoact_bGen (k + 1), Finset.sum_mul, hdeg]
        refine Submodule.sum_mem _ fun j hj => ?_; rw [Finset.mem_range] at hj
        generalize thomCoact (MvPolynomial.monomial (Finsupp.single k c' + e) 1) = w at ihc ⊢
        induction ihc using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨p, q, u, v, hsum, hu, hv, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact Submodule.subset_span ⟨(k + 1 - j) + p, j + q,
            thomSeriesPow (j + 1) (k + 2) * u, bGen j * v, by omega,
            mul_mem_milnorDeg (by simpa [Nat.succ_sub_succ_eq_sub] using
              thomSeriesPow_mem_milnorDeg (by omega : j + 1 ≤ k + 2)) hu,
            mul_mem_thomDualDeg (bGen_mem_thomDualDeg j) hv, rfl⟩
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact add_mem ih1 ih2
        | smul _ _ _ ihs => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihs
  rw [MvPolynomial.as_sum y, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [show MvPolynomial.monomial e (MvPolynomial.coeff e y) =
      MvPolynomial.coeff e y • MvPolynomial.monomial e 1 by simp [MvPolynomial.smul_monomial], map_smul]
  exact Submodule.smul_mem _ _ (hy e he ▸ hmono e)

end SymmetryPhysics.Topology.GeometricBordism
