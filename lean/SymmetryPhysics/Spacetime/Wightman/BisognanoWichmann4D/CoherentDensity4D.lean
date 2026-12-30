/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.CoherentVectors4D

/-!
# Real-Subspace Coherent-Vector Density on `BosonicFockHilbert m`

Proves that for any real subspace `K ≤ L²(H_m⁺)` whose complex span `K + i K` is dense in
`L²(H_m⁺)`, the complex linear span of `{ cohVec m (I • h) | h ∈ K }` is dense in
`BosonicFockHilbert m` (`cohVec_dense_of_real_subspace`), and in particular `span_ℂ (range cohVec)`
is dense (`cohVec_range_dense`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma power_series_zero_of_unit_zero {a : ℕ → ℂ} (hsum : Summable fun n : ℕ => ‖a n‖)
    (h0 : ∀ t : ℝ, |t| ≤ 1 → ∑' n : ℕ, (t : ℂ) ^ n * a n = 0) : ∀ n : ℕ, a n = 0 := by
  have hsum_t (t : ℝ) (ht : |t| ≤ 1) : Summable fun n : ℕ => (t : ℂ) ^ n * a n := Summable.of_norm (
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht) (norm_nonneg _)).trans (one_mul _).le)
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail (t : ℝ) (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
        a n + ∑' k : ℕ, (t : ℂ) ^ (k + 1) * a (k + n + 1) = 0 := by
      have hsplit := (hsum_t t ht1).sum_add_tsum_nat_add (n + 1)
      rw [h0 t ht1, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun k hk => by rw [ih k (Finset.mem_range.mp hk), mul_zero]), zero_add] at hsplit
      have hfac : ∑' k : ℕ, (t : ℂ) ^ (k + (n + 1)) * a (k + (n + 1)) =
          (t : ℂ) ^ n * ∑' k : ℕ, (t : ℂ) ^ (k + 1) * a (k + n + 1) := by
        rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
        rw [show k + (n + 1) = k + n + 1 by omega, show (t : ℂ) ^ (k + n + 1) = (t : ℂ) ^ n * (t : ℂ) ^ (k + 1) by
          rw [← pow_add]; congr 1; omega]; ring
      rw [hfac, ← mul_add] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht0))
    have hlim : Tendsto (fun t : ℝ => ∑' k : ℕ, (t : ℂ) ^ (k + 1) * a (k + n + 1)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => |t| * ∑' k : ℕ, ‖a k‖) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t _ ht1
        have htabs : |t| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht1).le
        have hinj : Function.Injective (fun k : ℕ => k + n + 1) := fun x y h => by dsimp only at h; omega
        have hts : Summable fun k : ℕ => |t| * ‖a (k + n + 1)‖ := (hsum.comp_injective hinj).mul_left |t|
        have hle_k (k : ℕ) : ‖(t : ℂ) ^ (k + 1) * a (k + n + 1)‖ ≤ |t| * ‖a (k + n + 1)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ']
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) htabs) (abs_nonneg t)).trans (mul_one _).le)
            (norm_nonneg _)
        have hns : Summable fun k : ℕ => ‖(t : ℂ) ^ (k + 1) * a (k + n + 1)‖ :=
          hts.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k
        have hle1 := (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hle_k hns hts)
        refine hle1.trans ?_
        rw [tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        have hsp := hsum.sum_add_tsum_nat_add (n + 1)
        have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ‖a k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
        have hsh : (∑' k : ℕ, ‖a (k + n + 1)‖) = ∑' k : ℕ, ‖a (k + (n + 1))‖ :=
          tsum_congr fun k => by rw [show k + n + 1 = k + (n + 1) by omega]
        rw [hsh]; linarith
      · have hc : Continuous fun t : ℝ => |t| * ∑' k : ℕ, ‖a k‖ := continuous_abs.mul continuous_const
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hadd : Tendsto (fun t : ℝ => a n + ∑' k : ℕ, (t : ℂ) ^ (k + 1) * a (k + n + 1)) (𝓝[≠] 0) (𝓝 (a n)) := by
      simpa using tendsto_const_nhds.add hlim
    have h0lim : Tendsto (fun t : ℝ => a n + ∑' k : ℕ, (t : ℂ) ^ (k + 1) * a (k + n + 1)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht0 ht1
        exact (htail t ht0 (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht1).le)).symm)
    exact tendsto_nhds_unique hadd h0lim

private lemma polarization_coeff_sum {n : ℕ} (f : Fin n → Fin n) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Finset.univ.image f ⊆ S), (-1 : ℂ) ^ (n - S.card)) =
      if Function.Bijective f then 1 else 0 := by
  let A : Finset (Fin n) := Finset.univ.image f
  have hbij_iff : Function.Bijective f ↔ A = Finset.univ := by
    constructor
    · intro h; rw [Finset.eq_univ_iff_forall]; intro y
      obtain ⟨x, rfl⟩ := h.2 y; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
    · intro h
      have hsurj : Function.Surjective f := fun y => by
        have hy : y ∈ A := h ▸ Finset.mem_univ y
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, rfl⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  simp only [hbij_iff]
  by_cases hA : A = Finset.univ
  · rw [if_pos hA]
    have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S) = {Finset.univ} := by
      ext S; simp [hA, Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
  · rw [if_neg hA]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n, x₀ ∉ A := by
      by_contra hall; push Not at hall; exact hA (Finset.eq_univ_iff_forall.mpr hall)
    let T := Finset.univ.filter (fun S : Finset (Fin n) => A ⊆ S)
    let T₀ := T.filter (fun S => x₀ ∉ S)
    let T₁ := T.filter (fun S => x₀ ∈ S)
    have hdisj : Disjoint T₀ T₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : T₀ ∪ T₁ = T := by rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq _ _
    change (∑ S ∈ T, (-1 : ℂ) ^ (n - S.card)) = 0
    rw [← hunion, Finset.sum_union hdisj]
    have hpair : (∑ S ∈ T₁, (-1 : ℂ) ^ (n - S.card)) = -∑ S ∈ T₀, (-1 : ℂ) ^ (n - S.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ => S.erase x₀)
        (fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hST, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha =>
            Finset.mem_erase.mpr ⟨fun h => hx₀ (h ▸ ha), (Finset.mem_filter.mp hST).2 ha⟩⟩,
            Finset.notMem_erase x₀ S⟩)
        (fun S₁ hS₁ S₂ hS₂ heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq])
        (fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hST, hxS⟩
          exact ⟨insert x₀ S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hST).2.trans (Finset.subset_insert x₀ S)⟩, Finset.mem_insert_self x₀ S⟩,
            Finset.erase_insert hxS⟩)
        (fun S hS => by
          have hcard : (S.erase x₀).card + 1 = S.card := Finset.card_erase_add_one (Finset.mem_filter.mp hS).2
          have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          rw [show n - (S.erase x₀).card = (n - S.card) + 1 by omega, pow_succ]; ring)
    rw [hpair, add_neg_cancel]

private lemma polarization_cohSector_inner (m : ℝ) {n : ℕ}
    (Ψn : SectorLp (onShellMeasure m) true n) (u : Fin n → Lp ℂ 2 (onShellMeasure m)) :
    (∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card)) * ⟪Ψn, cohSector m (∑ j ∈ S, u j) n⟫_ℂ) =
      ⟪Ψn, createSectorProd (onShellMeasure m) u⟫_ℂ := by
  have hsum_ae (S : Finset (Fin n)) : ((∑ j ∈ S, u j : Lp ℂ 2 (onShellMeasure m)) : (Fin 3 → ℝ) → ℂ) =ᵐ[onShellMeasure m]
      fun p => ∑ j ∈ S, u j p := by
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with p h0
      simp only [Finset.sum_empty]; exact h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j), ih] with p hadd hs
      rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]
  have hterm (S : Finset (Fin n)) : ⟪Ψn, cohSector m (∑ j ∈ S, u j) n⟫_ℂ =
      (((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) *
        ∫ q : Fin n → (Fin 3 → ℝ), star (Ψn.1 q) * ∏ k : Fin n, (∑ j ∈ S, u j (q k)) ∂(prodMeasure (onShellMeasure m) n) := by
    change ⟪Ψn.1, (cohSector m (∑ j ∈ S, u j) n).1⟫_ℂ = _
    rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [cohSector_coeFn m (∑ j ∈ S, u j) n,
      ae_all_iff.mpr fun k : Fin n => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae (hsum_ae S)] with
      q hc hq
    rw [hc, RCLike.inner_apply, ← Complex.star_def, Finset.prod_congr rfl fun k _ => hq k]; ring
  simp_rw [hterm, ← mul_assoc, ← integral_const_mul]
  have hint_S (S : Finset (Fin n)) : Integrable (fun q : Fin n → (Fin 3 → ℝ) =>
      ((-1 : ℂ) ^ (n - S.card) * ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) *
        (star (Ψn.1 q) * ∏ k : Fin n, ∑ j ∈ S, u j (q k))) (prodMeasure (onShellMeasure m) n) := by
    refine (((L2.integrable_inner (𝕜 := ℂ) Ψn.1 (cohSector m (∑ j ∈ S, u j) n).1).const_mul ((-1 : ℂ) ^ (n - S.card))).congr ?_)
    filter_upwards [cohSector_coeFn m (∑ j ∈ S, u j) n,
      ae_all_iff.mpr fun k : Fin n => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae (hsum_ae S)] with
      q hc hq
    rw [hc, RCLike.inner_apply, ← Complex.star_def, Finset.prod_congr rfl fun k _ => hq k]; ring
  rw [← integral_finsetSum _ fun S _ => hint_S S]
  have hpt (q : Fin n → (Fin 3 → ℝ)) :
      (∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card) * ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) *
        (star (Ψn.1 q) * ∏ k : Fin n, ∑ j ∈ S, u j (q k))) =
      ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), (star (Ψn.1 q) * ∏ k : Fin n, u (σ k) (q k)) := by
    have hexp (S : Finset (Fin n)) : (∏ k : Fin n, ∑ j ∈ S, u j (q k)) =
        ∑ f : Fin n → Fin n, if (∀ k, f k ∈ S) then (∏ k : Fin n, u (f k) (q k)) else 0 := by
      have h1 : (∏ k : Fin n, ∑ j ∈ S, u j (q k)) = ∏ k : Fin n, ∑ j : ↥S, u j.1 (q k) :=
        Finset.prod_congr rfl fun k _ => (Finset.sum_coe_sort S fun j => u j (q k)).symm
      rw [h1, Fintype.prod_sum, ← Finset.sum_filter]
      exact Finset.sum_bij (fun (x : Fin n → ↥S) _ => fun k => (x k).1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (x k).2⟩)
        (fun x _ y _ hxy => funext fun k => Subtype.ext (congr_fun hxy k))
        (fun f hf => ⟨fun k => ⟨f k, (Finset.mem_filter.mp hf).2 k⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    have hcoeff (f : Fin n → Fin n) :
        (∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card) * ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) *
          (star (Ψn.1 q) * if ∀ k, f k ∈ S then ∏ k : Fin n, u (f k) (q k) else 0)) =
        if Function.Bijective f then
          ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹ * (star (Ψn.1 q) * ∏ k : Fin n, u (f k) (q k))
        else 0 := by
      have hfactor : (∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card) * ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) *
          (star (Ψn.1 q) * if ∀ k, f k ∈ S then ∏ k : Fin n, u (f k) (q k) else 0)) =
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Finset.univ.image f ⊆ S), (-1 : ℂ) ^ (n - S.card)) *
            (((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹ * (star (Ψn.1 q) * ∏ k : Fin n, u (f k) (q k))) := by
        rw [Finset.sum_mul, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
        have hiff : (∀ k, f k ∈ S) ↔ Finset.univ.image f ⊆ S := by simp [Finset.subset_iff]
        by_cases hS : Finset.univ.image f ⊆ S
        · rw [if_pos (hiff.mpr hS), if_pos hS]; ring
        · rw [if_neg (mt hiff.mp hS), if_neg hS]; ring
      rw [hfactor, polarization_coeff_sum f]; split_ifs <;> simp
    simp_rw [hcoeff]; rw [← Finset.sum_filter]
    exact (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.ext (congr_fun h))
      (fun f hf => ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  simp_rw [hpt, integral_const_mul]
  have hint_perm (σ : Equiv.Perm (Fin n)) : Integrable (fun q : Fin n → (Fin 3 → ℝ) =>
      star (Ψn.1 q) * ∏ k : Fin n, u (σ k) (q k)) (prodMeasure (onShellMeasure m) n) :=
    (Lp.memLp Ψn.1).star.integrable_mul (memLp_fin_prod (onShellMeasure m) (fun k => u (σ k)))
  rw [integral_finsetSum _ fun σ _ => hint_perm σ]
  have hperm_eq (σ : Equiv.Perm (Fin n)) :
      (∫ q : Fin n → (Fin 3 → ℝ), star (Ψn.1 q) * ∏ k : Fin n, u (σ k) (q k) ∂(prodMeasure (onShellMeasure m) n)) =
      ∫ q : Fin n → (Fin 3 → ℝ), star (Ψn.1 q) * ∏ k : Fin n, u k (q k) ∂(prodMeasure (onShellMeasure m) n) := by
    rw [← (measurePreserving_perm (onShellMeasure m) σ).integral_comp (permEquiv σ).measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [permComp_coeFn (onShellMeasure m) σ Ψn.1, Lp.ext_iff.mp (Ψn.2 σ),
      Lp.coeFn_smul (permSign true σ) Ψn.1] with q h1 h2 h3
    simp only [permEquiv_apply, Function.comp_apply]
    change star (Ψn.1 (q ∘ σ)) * (∏ k : Fin n, u (σ k) (q (σ k))) = star (Ψn.1 q) * ∏ k : Fin n, u k (q k)
    rw [← h1, h2, h3, Pi.smul_apply]; simp only [permSign, ↓reduceIte, one_smul]
    congr 1; exact Equiv.prod_comp σ (fun k => u k (q k))
  simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  change _ = ⟪Ψn.1, (createSectorProd (onShellMeasure m) u).1⟫_ℂ
  rw [inner_sector_createSectorProd (onShellMeasure m) Ψn u, ← mul_assoc]
  congr 1
  have hpos : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  have hsq : (Nat.factorial n : ℂ) = (Real.sqrt (Nat.factorial n : ℝ) : ℂ) * (Real.sqrt (Nat.factorial n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hsq]; field_simp [hpos]

private lemma sector_orth_createSectorProd_of_real_subspace (m : ℝ) {n : ℕ}
    (K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)))
    (hK : Dense (Submodule.span ℂ (K : Set (Lp ℂ 2 (onShellMeasure m))) : Set (Lp ℂ 2 (onShellMeasure m))))
    (Ψn : SectorLp (onShellMeasure m) true n)
    (hprod_K : ∀ u : Fin n → Lp ℂ 2 (onShellMeasure m), (∀ k, u k ∈ K) →
      ⟪Ψn, createSectorProd (onShellMeasure m) u⟫_ℂ = 0) :
    ∀ u : Fin n → Lp ℂ 2 (onShellMeasure m), ⟪Ψn, createSectorProd (onShellMeasure m) u⟫_ℂ = 0 := by
  have hstep : ∀ (k : ℕ), k ≤ n → ∀ (u : Fin n → Lp ℂ 2 (onShellMeasure m)),
      (∀ j : Fin n, k ≤ j.val → u j ∈ K) → ⟪Ψn, createSectorProd (onShellMeasure m) u⟫_ℂ = 0 := by
    intro k; induction k with
    | zero => intro _ u hu; exact hprod_K u fun j => hu j (Nat.zero_le _)
    | succ k ih =>
      intro hk u hu
      let j₀ : Fin n := ⟨k, hk⟩
      have hlin (v : Lp ℂ 2 (onShellMeasure m)) :
          ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v)⟫_ℂ =
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
              ∫ q : Fin n → (Fin 3 → ℝ), star (Ψn.1 q) *
                (v (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j)) ∂(prodMeasure (onShellMeasure m) n) := by
        change ⟪Ψn.1, (createSectorProd (onShellMeasure m) (Function.update u j₀ v)).1⟫_ℂ = _
        rw [inner_sector_createSectorProd]
        congr 1; refine integral_congr_ae (ae_of_all _ fun q => ?_)
        dsimp only; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hint_v (w : Lp ℂ 2 (onShellMeasure m)) : Integrable (fun q : Fin n → (Fin 3 → ℝ) =>
          star (Ψn.1 q) * (w (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j))) (prodMeasure (onShellMeasure m) n) :=
        ((Lp.memLp Ψn.1).star.integrable_mul (memLp_fin_prod (onShellMeasure m) (Function.update u j₀ w))).congr
          (ae_of_all _ fun q => by
            change star (Ψn.1 q) * (∏ t : Fin n, Function.update u j₀ w t (q t)) = _
            congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
            congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      have hK0 (v : Lp ℂ 2 (onShellMeasure m)) (hv : v ∈ K) :
          ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v)⟫_ℂ = 0 :=
        ih (Nat.le_of_succ_le hk) (Function.update u j₀ v) fun j hj => by
          by_cases hjj : j = j₀
          · subst hjj; rw [Function.update_self]; exact hv
          · rw [Function.update_of_ne hjj]; exact hu j (by have : j.val ≠ k := fun h => hjj (Fin.ext h); omega)
      have hne : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
      have hspan0 : ∀ v ∈ Submodule.span ℂ (K : Set (Lp ℂ 2 (onShellMeasure m))),
          ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v)⟫_ℂ = 0 := by
        intro v hv; refine Submodule.span_induction (fun x hx => hK0 x hx) ?_ ?_ ?_ hv
        · rw [hlin 0]
          have h0 : (∫ q : Fin n → (Fin 3 → ℝ), star (Ψn.1 q) *
              ((0 : Lp ℂ 2 (onShellMeasure m)) (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j)) ∂(prodMeasure (onShellMeasure m) n)) = 0 :=
            integral_eq_zero_of_ae ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) j₀).ae
              (Lp.coeFn_zero ℂ 2 (onShellMeasure m)) |>.mono fun q hq => by
                change star (Ψn.1 q) * ((0 : Lp ℂ 2 (onShellMeasure m)) (q j₀) * _) = 0
                rw [hq]; simp)
          rw [h0, mul_zero]
        · intro x y _ _ hx hy
          rw [hlin (x + y)]; rw [hlin x] at hx; rw [hlin y] at hy
          have hx' := (mul_eq_zero.mp hx).resolve_left hne; have hy' := (mul_eq_zero.mp hy).resolve_left hne
          have hadd_ae : (fun q : Fin n → (Fin 3 → ℝ) =>
              star (Ψn.1 q) * ((x + y) (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j))) =ᵐ[prodMeasure (onShellMeasure m) n]
              fun q => star (Ψn.1 q) * (x (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j)) +
                star (Ψn.1 q) * (y (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j)) :=
            ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) j₀).ae (Lp.coeFn_add x y)).mono fun q hq => by
              change star (Ψn.1 q) * ((x + y) (q j₀) * _) = _
              rw [show (x + y) (q j₀) = x (q j₀) + y (q j₀) from hq]; ring
          rw [integral_congr_ae hadd_ae, integral_add (hint_v x) (hint_v y), hx', hy', add_zero, mul_zero]
        · intro c x _ hx
          rw [hlin (c • x)]; rw [hlin x] at hx
          have hx' := (mul_eq_zero.mp hx).resolve_left hne
          have hsm_ae : (fun q : Fin n → (Fin 3 → ℝ) =>
              star (Ψn.1 q) * ((c • x) (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j))) =ᵐ[prodMeasure (onShellMeasure m) n]
              fun q => c * (star (Ψn.1 q) * (x (q j₀) * ∏ j ∈ Finset.univ.erase j₀, u j (q j))) :=
            ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) j₀).ae (Lp.coeFn_smul c x)).mono fun q hq => by
              change star (Ψn.1 q) * ((c • x) (q j₀) * _) = _
              rw [show (c • x) (q j₀) = c * x (q j₀) from hq]; ring
          rw [integral_congr_ae hsm_ae, integral_const_mul, hx', mul_zero, mul_zero]
      have hcont : Continuous fun v : Lp ℂ 2 (onShellMeasure m) =>
          ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v)⟫_ℂ := by
        refine Metric.continuous_iff.mpr fun v ε hε => ?_
        set C : ℝ := Real.sqrt (Nat.factorial n : ℝ) * ‖Ψn.1‖ * ∏ j ∈ Finset.univ.erase j₀, ‖u j‖
        have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (Finset.prod_nonneg fun j _ => norm_nonneg _)
        refine ⟨ε / (C + 1), div_pos hε (by linarith), fun v' hv' => ?_⟩
        rw [dist_eq_norm] at hv' ⊢
        have hdiff : ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v')⟫_ℂ -
            ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ v)⟫_ℂ =
            ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ (v' - v))⟫_ℂ := by
          rw [hlin v', hlin v, hlin (v' - v), ← mul_sub]; congr 1
          rw [← integral_sub (hint_v v') (hint_v v)]
          exact integral_congr_ae (((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) j₀).ae
            (Lp.coeFn_sub v' v)).mono fun q hq => by
              change star (Ψn.1 q) * _ - star (Ψn.1 q) * _ = star (Ψn.1 q) * ((v' - v) (q j₀) * _)
              rw [show (v' - v) (q j₀) = v' (q j₀) - v (q j₀) from hq]; ring)
        rw [hdiff]
        let w := v' - v
        let P : Lp ℂ 2 (prodMeasure (onShellMeasure m) n) :=
          (memLp_fin_prod (onShellMeasure m) (Function.update u j₀ w)).toLp _
        have hP_norm : ‖P‖ = ‖w‖ * ∏ j ∈ Finset.univ.erase j₀, ‖u j‖ := by
          have hsq : ‖P‖ ^ 2 = (‖w‖ * ∏ j ∈ Finset.univ.erase j₀, ‖u j‖) ^ 2 := by
            rw [lp_norm_sq_eq_integral']
            have hae : (fun q : Fin n → (Fin 3 → ℝ) => ‖P q‖ ^ 2) =ᵐ[prodMeasure (onShellMeasure m) n]
                fun q => ∏ j : Fin n, ‖Function.update u j₀ w j (q j)‖ ^ 2 :=
              (memLp_fin_prod (onShellMeasure m) (Function.update u j₀ w)).coeFn_toLp.mono fun q hq => by
                change ‖P q‖ ^ 2 = ∏ j : Fin n, ‖Function.update u j₀ w j (q j)‖ ^ 2
                rw [hq, norm_prod, Finset.prod_pow]
            rw [integral_congr_ae hae, integral_fin_prod_norm_sq,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self,
              mul_pow, Finset.prod_pow]
            congr 1; congr 1
            exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hnn : 0 ≤ ‖w‖ * ∏ j ∈ Finset.univ.erase j₀, ‖u j‖ :=
            mul_nonneg (norm_nonneg w) (Finset.prod_nonneg fun j _ => norm_nonneg (u j))
          nlinarith [norm_nonneg P, hnn]
        have hinner_eq : ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ w)⟫_ℂ =
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ) * ⟪Ψn.1, P⟫_ℂ := by
          change ⟪Ψn.1, (createSectorProd (onShellMeasure m) (Function.update u j₀ w)).1⟫_ℂ = _
          rw [inner_sector_createSectorProd, L2.inner_def]; congr 1
          refine integral_congr_ae ((memLp_fin_prod (onShellMeasure m) (Function.update u j₀ w)).coeFn_toLp.mono fun q hq => ?_)
          change star (Ψn.1 q) * (∏ t : Fin n, Function.update u j₀ w t (q t)) = ⟪Ψn.1 q, P q⟫_ℂ
          rw [hq, RCLike.inner_apply, ← Complex.star_def, mul_comm]
        have hbd : ‖⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ w)⟫_ℂ‖ ≤ C * ‖w‖ := by
          rw [hinner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hcs : ‖⟪Ψn.1, P⟫_ℂ‖ ≤ ‖Ψn.1‖ * ‖P‖ := norm_inner_le_norm (𝕜 := ℂ) Ψn.1 P
          have h1 : Real.sqrt (Nat.factorial n : ℝ) * ‖⟪Ψn.1, P⟫_ℂ‖ ≤
              Real.sqrt (Nat.factorial n : ℝ) * (‖Ψn.1‖ * ‖P‖) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
          have h2 : Real.sqrt (Nat.factorial n : ℝ) * (‖Ψn.1‖ * ‖P‖) = C * ‖w‖ := by
            rw [hP_norm]; ring
          exact h1.trans_eq h2
        calc ‖⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ w)⟫_ℂ‖
            ≤ C * ‖w‖ := hbd
          _ ≤ (C + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
          _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hv' (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      have hcl : ⟪Ψn, createSectorProd (onShellMeasure m) (Function.update u j₀ (u j₀))⟫_ℂ = 0 :=
        (isClosed_eq hcont continuous_const).closure_subset_iff.mpr (fun x hx => hspan0 x hx) (hK (u j₀))
      simpa [Function.update_eq_self] using hcl
  exact fun u => hstep n le_rfl u fun j hj => absurd hj (not_le.mpr j.isLt)

private lemma dense_span_of_orth_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : Set E) (horth : ∀ w : E, (∀ x ∈ S, ⟪w, x⟫_ℂ = 0) → w = 0) :
    Dense (Submodule.span ℂ S : Set E) := by
  let M := (Submodule.span ℂ S).topologicalClosure
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]; intro Ψ _
    have : CompleteSpace M := (Submodule.span ℂ S).isClosed_topologicalClosure.completeSpace_coe
    obtain ⟨u, hu, v, hv, hΨ⟩ := M.exists_add_mem_mem_orthogonal Ψ
    have hv0 : v = 0 := horth v fun x hx => by
      have h0 := (Submodule.mem_orthogonal M v).mp hv x ((Submodule.span ℂ S).le_topologicalClosure (Submodule.subset_span hx))
      rw [← inner_conj_symm, h0, map_zero]
    rw [hΨ, hv0, add_zero]; exact hu
  intro Ψ; change Ψ ∈ M; rw [hM_top]; trivial

private lemma sector_inner_cohSector_smul (m : ℝ) (n : ℕ) (c : ℂ)
    (u : SectorLp (onShellMeasure m) true n) (g : Lp ℂ 2 (onShellMeasure m)) :
    ⟪u, cohSector m (c • g) n⟫_ℂ = c ^ n * ⟪u, cohSector m g n⟫_ℂ := by
  rw [cohSector_smul]
  exact inner_smul_right u.1 (cohSector m g n).1 (c ^ n)

/-- **Coherent-Vector Density Theorem:**
For any real subspace `K ≤ L²(H_m⁺)` whose complex span `K + i K` is dense in `L²(H_m⁺)`,
`span_ℂ { cohVec m (I • h) | h ∈ K }` is dense in `BosonicFockHilbert m`. -/
theorem cohVec_dense_of_real_subspace {m : ℝ} (hm : 0 < m)
    (K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)))
    (hK : Dense (Submodule.span ℂ (K : Set (Lp ℂ 2 (onShellMeasure m))) : Set (Lp ℂ 2 (onShellMeasure m)))) :
    Dense (Submodule.span ℂ { Ψ : BosonicFockHilbert m | ∃ h ∈ K, cohVec m (I • h) = Ψ } :
      Set (BosonicFockHilbert m)) := by
  refine dense_span_of_orth_zero _ fun Ψ horth => ?_
  have horth' (h : Lp ℂ 2 (onShellMeasure m)) (hh : h ∈ K) : ⟪Ψ, cohVec m (I • h)⟫_ℂ = 0 :=
    horth _ ⟨h, hh, rfl⟩
  have hsec_coh (n : ℕ) (h : Lp ℂ 2 (onShellMeasure m)) (hh : h ∈ K) :
      ⟪Ψ n, cohSector m h n⟫_ℂ = 0 := by
    have hreal (t : ℝ) (_ : |t| ≤ 1) : ∑' k : ℕ, (t : ℂ) ^ k * ⟪Ψ k, cohSector m (I • h) k⟫_ℂ = 0 := by
      have h0 := horth' (t • h) (K.smul_mem t hh)
      rw [lp.inner_eq_tsum (𝕜 := ℂ) Ψ (cohVec m (I • (t • h)))] at h0
      rw [← h0]; refine tsum_congr fun k => ?_
      have hsm : I • (t • h) = (t : ℂ) • (I • h) := by change I • ((t : ℂ) • h) = (t : ℂ) • (I • h); rw [smul_comm]
      rw [cohVec_apply, hsm, sector_inner_cohSector_smul m k (t : ℂ) (Ψ k) (I • h)]
    have hsum_n : Summable fun k : ℕ => ‖⟪Ψ k, cohSector m (I • h) k⟫_ℂ‖ :=
      ((bosonicFockHilbert_summable_norm_sq m Ψ).add
        (cohVec_summable m (I • h))).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun k => by
          have hcs := norm_inner_le_norm (𝕜 := ℂ) (Ψ k) (cohSector m (I • h) k)
          nlinarith [sq_nonneg (‖Ψ k‖ - ‖cohSector m (I • h) k‖)]
    have h0n := power_series_zero_of_unit_zero hsum_n hreal n
    rw [sector_inner_cohSector_smul m n I (Ψ n) h] at h0n
    exact (mul_eq_zero.mp h0n).resolve_left (pow_ne_zero n Complex.I_ne_zero)
  refine lp.ext (funext fun n => ?_)
  have hprod_K (u : Fin n → Lp ℂ 2 (onShellMeasure m)) (hu : ∀ k, u k ∈ K) :
      ⟪Ψ n, createSectorProd (onShellMeasure m) u⟫_ℂ = 0 := by
    rw [← polarization_cohSector_inner]
    exact Finset.sum_eq_zero fun S _ => by rw [hsec_coh n _ (Submodule.sum_mem K fun j _ => hu j), mul_zero]
  have hprod_all := sector_orth_createSectorProd_of_real_subspace m K hK (Ψ n) hprod_K
  exact sector_eq_zero_of_orth_local_shifted_prod hm (x₀ := 0) zero_lt_one (Ψ n) fun f a _ =>
    hprod_all (fun k => shiftedPos hm (a k) (f k))

theorem cohVec_range_dense {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ (Set.range (cohVec m)) : Set (BosonicFockHilbert m)) := by
  refine (cohVec_dense_of_real_subspace hm (⊤ : Submodule ℝ (Lp ℂ 2 (onShellMeasure m))) ?_).mono
    (Submodule.span_mono ?_)
  · intro x; exact subset_closure (Submodule.subset_span trivial)
  · rintro _ ⟨h, _, rfl⟩; exact ⟨I • h, rfl⟩

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
