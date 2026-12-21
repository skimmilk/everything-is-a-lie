/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SUNHaarWeylIntegration
import EverythingIsALie.CompactLie.Classical.U3PSU3HaarWeylIntegration

/-!
# All-`N` Haar-Measure Weyl Integration and Schur Orthogonality for `CompactPSU N` and `CompactU N`

Pushes forward `CompactSUNHaarWeylIntegration` along the exact continuous surjective compact Lie
group homomorphisms `suNToPSUN N : CompactSU N →* CompactPSU N` (`CompactSU N ⧸ suNCenter N`) and
`u1MulSUN N : Circle × CompactSU N →* CompactU N` to prove all-`N` (`N ≥ 2`) Haar measure
uniqueness, Weyl integration formulas (including the symmetric `N`-angle torus relation),
`N`-ality-0 Schur orthogonality for `CompactPSU N`, unrestricted all-`(k, lam)` Schur orthogonality
for `CompactU N`, and concrete `N = 2, 3, 4, 5` sanity checks.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators Real ENNReal
open MeasureTheory Set
noncomputable section

/-! ### 1. Shared Pushforward Helpers and Center Scaling of `suNSchurClassFn` -/

private lemma haar_map_hom' {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [MeasurableSpace G] [MeasurableSpace H]
    [BorelSpace G] [BorelSpace H] (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    [Measure.IsMulRightInvariant μ] (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) :
    IsProbabilityMeasure (μ.map φ) ∧ Measure.IsMulLeftInvariant (μ.map φ) ∧ Measure.IsMulRightInvariant (μ.map φ) ∧ Measure.IsHaarMeasure (μ.map φ) := by
  have hprob : IsProbabilityMeasure (μ.map φ) := ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_const_mul (φ g)).measurable hφ.measurable,
      show (fun x => φ g * x) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => g * x) from funext fun x => (map_mul φ g x).symm, ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_mul_const (φ g)).measurable hφ.measurable,
      show (fun x => x * φ g) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => x * g) from funext fun x => (map_mul φ x g).symm, ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (μ.map φ) Set.univ isCompact_univ (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩
private lemma continuous_of_comp_compact_surj' {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] {φ : X → Y} (hφ : Continuous φ) (hsurj : Function.Surjective φ) {f : Y → Z} (hf : Continuous (f ∘ φ)) : Continuous f :=
  (hφ.isClosedMap.isQuotientMap hφ hsurj).continuous_iff.mpr hf
private lemma continuous_circle_coe_zpow' (k : ℤ) : Continuous fun z : Circle => (z : ℂ) ^ k :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) k)).congr fun z => Circle.coe_zpow z k
private lemma integral_circleHaarMeasure_zpow' (k : ℤ) : ∫ z : Circle, (z : ℂ) ^ k ∂circleHaarMeasure = if k = 0 then (1 : ℂ) else 0 := by
  rw [integral_circleHaarMeasure (continuous_circle_coe_zpow' k)]; by_cases hk : k = 0
  · subst hk; simp only [zpow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ite_true]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]
  · rw [if_neg hk]; simp_rw [show ∀ φ : ℝ, (Circle.exp φ : ℂ) ^ k = Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ)) from fun φ => by rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; ring]
    have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hprim (φ : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I)) (Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ))) φ := by
      simpa [mul_div_cancel_right₀ _ hki] using (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((k : ℂ) * Complex.I) :
        HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ)) ((k : ℂ) * Complex.I) φ).cexp).div_const ((k : ℂ) * Complex.I))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hprim φ) ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hexp2pi : Complex.exp (((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show ((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp2pi, sub_self, mul_zero]
private lemma norm_eq_one_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ} (hζ : ζ ^ N = 1) : ‖ζ‖ = 1 := by
  have hp : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  exacts [absurd hp (ne_of_lt (pow_lt_one₀ (norm_nonneg ζ) hlt (by omega))), absurd hp (ne_of_gt (one_lt_pow₀ hgt (by omega)))]

/-- Exact center scaling law for all-`N` Jacobi–Trudi Schur class functions on `CompactSU N`:
if `ζ^N = 1` and `V.1 = ζ • U.1`, then `suNSchurClassFn N hN lam V = ζ ^ (∑ i, lam i) * suNSchurClassFn N hN lam U`. -/
theorem suNSchurClassFn_center_smul {N : ℕ} (hN : 2 ≤ N) {ζ : ℂ} (hζ : ζ ^ N = 1) (lam : Fin N → ℕ) {U V : CompactSU N} (hV : V.1 = ζ • U.1) :
    suNSchurClassFn N hN lam V = ζ ^ (∑ i : Fin N, lam i) * suNSchurClassFn N hN lam U := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one (by omega) hζ
  have hζ_ne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hζ_mul : ζ * star ζ = 1 := by rw [Complex.star_def, Complex.mul_conj', hnorm]; simp
  let Z : CompactSU N := ⟨ζ • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by rw [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hζ_mul, one_smul], by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hζ]⟩⟩
  have hZ_comm (W : CompactSU N) : Z * W = W * Z := Subtype.ext <| by change (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) * W.1 = W.1 * (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)); rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  let α : ℝ := Complex.arg ζ; have hexpα : Complex.exp ((α : ℂ) * Complex.I) = ζ := by simpa [α, hnorm] using Complex.norm_mul_exp_arg_mul_I ζ
  have hdiag_shift (θ : Fin (N - 1) → ℝ) (i : Fin N) : suNTorusDiag N (fun j => θ j + α) i = ζ * suNTorusDiag N θ i := by
    change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N (fun j => θ j + α) i : ℂ) * Complex.I) = ζ * Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
    simp only [Int.cast_one, one_mul]; unfold suNAngle; split_ifs with hi
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexpα, mul_comm]
    · have hsum : -∑ j : Fin (N - 1), (θ j + α) = (-∑ j : Fin (N - 1), θ j) + α - (N : ℝ) * α := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
      have hNα : Complex.exp (((N : ℝ) * α : ℂ) * Complex.I) = 1 := by rw [show ((N : ℝ) * α : ℂ) * Complex.I = (N : ℕ) * ((α : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul, hexpα, hζ]
      rw [hsum, Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, Complex.ofReal_mul, hNα, div_one, hexpα, mul_comm]
  have htorus_shift (θ : Fin (N - 1) → ℝ) : suNTorus N (fun j => θ j + α) = Z * suNTorus N θ := by
    ext i j; change Matrix.diagonal (suNTorusDiag N (fun j => θ j + α)) i j = ((ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) * Matrix.diagonal (suNTorusDiag N θ)) i j
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hdiag_shift]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, mul_zero]
  have halt_shift (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N s (fun j => θ j + α) = ζ ^ (∑ i : Fin N, s i) * suNWeylAlt N s θ := by
    unfold suNWeylAlt; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
    have hf (φ : Fin (N - 1) → ℝ) (i : Fin N) : Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N φ i : ℂ) * Complex.I) = (suNTorusDiag N φ i) ^ (s (σ i)) := by
      change _ = (Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N φ i : ℂ) * Complex.I)) ^ (s (σ i)); rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hprod : ∏ i : Fin N, Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N (fun j => θ j + α) i : ℂ) * Complex.I) =
        ζ ^ (∑ i : Fin N, s i) * ∏ i : Fin N, Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) := by
      simp_rw [hf, hdiag_shift, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp σ s]
    rw [hprod]; ring
  let G : CompactSU N → ℂ := fun W => suNSchurClassFn N hN lam (Z * W) - ζ ^ (∑ i : Fin N, lam i) * suNSchurClassFn N hN lam W
  have hG_cont : Continuous G := ((continuous_suNSchurClassFn hN lam).comp (continuous_const.mul continuous_id)).sub (continuous_const.mul (continuous_suNSchurClassFn hN lam))
  have hG_class (Q W : CompactSU N) : G (Q * W * Q⁻¹) = G W := by
    simp only [G, show Z * (Q * W * Q⁻¹) = Q * (Z * W) * Q⁻¹ by calc Z * (Q * W * Q⁻¹) = (Z * Q) * W * Q⁻¹ := by simp [mul_assoc]
      _ = (Q * Z) * W * Q⁻¹ := by rw [hZ_comm Q]
      _ = Q * (Z * W) * Q⁻¹ := by simp [mul_assoc], suNSchurClassFn_conj]
  have hG_torus (θ : Fin (N - 1) → ℝ) : suNWeylDenom N θ * G (suNTorus N θ) = 0 := by
    have hmul : ζ ^ (∑ i : Fin N, suNRho N i) * (suNWeylDenom N θ * G (suNTorus N θ)) = 0 := by
      have h1 : ζ ^ (∑ i : Fin N, suNRho N i) * suNWeylDenom N θ = suNWeylDenom N (fun j => θ j + α) := (halt_shift (suNRho N) θ).symm
      have hsum : ∑ i : Fin N, (lam i + (N - 1 - i.1)) = (∑ i : Fin N, lam i) + ∑ i : Fin N, suNRho N i := by rw [← Finset.sum_add_distrib]; rfl
      calc ζ ^ (∑ i : Fin N, suNRho N i) * (suNWeylDenom N θ * G (suNTorus N θ))
          = suNWeylDenom N (fun j => θ j + α) * suNSchurClassFn N hN lam (suNTorus N (fun j => θ j + α)) -
              ζ ^ (∑ i : Fin N, suNRho N i) * ζ ^ (∑ i : Fin N, lam i) * (suNWeylDenom N θ * suNSchurClassFn N hN lam (suNTorus N θ)) := by rw [← h1, htorus_shift]; simp only [G]; ring
        _ = suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) (fun j => θ j + α) -
              ζ ^ (∑ i : Fin N, suNRho N i) * ζ ^ (∑ i : Fin N, lam i) * suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ := by rw [suNWeylDenom_mul_suNSchurClassFn hN lam, suNWeylDenom_mul_suNSchurClassFn hN lam]
        _ = 0 := by rw [halt_shift, hsum, pow_add]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hζ_ne)
  have hnorm_cont : Continuous (fun W : CompactSU N => ‖G W‖ ^ 2) := (continuous_norm.comp hG_cont).pow 2
  have hintC : ∫ W : CompactSU N, ((‖G W‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 0 := by
    rw [compactSUN_haar_weyl_integration hN (fun W => ((‖G W‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hnorm_cont) (fun Q W => by rw [hG_class])]
    unfold suNWeylIntegral suNWeylDensity
    rw [show (fun θ : Fin (N - 1) → ℝ => ((‖G (suNTorus N θ)‖ ^ 2 : ℝ) : ℂ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ)) = fun _ => 0 from
      funext fun θ => by rw [← Complex.ofReal_mul, ← mul_pow, mul_comm, ← norm_mul, hG_torus θ, norm_zero, zero_pow (by norm_num), Complex.ofReal_zero], torusIntegral_zero_fun, mul_zero]
  have hintR : ∫ W : CompactSU N, ‖G W‖ ^ 2 ∂(suNHaarMeasure N) = 0 := by
    have hre := Complex.reCLM.integral_comp_comm (μ := suNHaarMeasure N) ((Complex.continuous_ofReal.comp hnorm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re, hintC] using hre
  have hae : (fun W : CompactSU N => ‖G W‖ ^ 2) =ᵐ[suNHaarMeasure N] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun W => sq_nonneg _) (hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hintR
  have hGU : G U = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun ((Continuous.ae_eq_iff_eq (suNHaarMeasure N) hnorm_cont continuous_const).mp hae) U))
  have hVU : V = Z * U := Subtype.ext <| by change V.1 = (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) * U.1; rw [Matrix.smul_mul, Matrix.one_mul, hV]
  rw [hVU]; exact sub_eq_zero.mp hGU

/-! ### 2. All-`N` (`N ≥ 2`) Adjoint Group `CompactPSU N = SU(N) / Z(SU(N))` -/

/-- The finite cyclic center `Z(SU(N)) = {ζ • I_N | ζ^N = 1}` as a normal subgroup of `CompactSU N`. -/
def suNCenter (N : ℕ) : Subgroup (CompactSU N) where
  carrier := {U : CompactSU N | ∃ ζ : ℂ, ζ ^ N = 1 ∧ U.1 = ζ • (1 : Matrix (Fin N) (Fin N) ℂ)}
  one_mem' := ⟨1, one_pow N, (one_smul _ _).symm⟩
  mul_mem' := fun ⟨ζ₁, h₁, ha⟩ ⟨ζ₂, h₂, hb⟩ => ⟨ζ₁ * ζ₂, by rw [mul_pow, h₁, h₂, mul_one], by
    change _ * _ = _; rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]⟩
  inv_mem' := fun ⟨ζ, hζ, ha⟩ => ⟨star ζ, by rw [← star_pow, hζ, star_one], by change star _ = _; rw [ha, star_smul, star_one]⟩

instance suNCenter_normal (N : ℕ) : (suNCenter N).Normal := ⟨fun n ⟨ζ, hζ, hn⟩ g =>
  ⟨ζ, hζ, by change g.1 * n.1 * g⁻¹.1 = _; rw [hn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, show g.1 * g⁻¹.1 = 1 from Matrix.mem_unitaryGroup_iff.mp g.2.1]⟩⟩

lemma suNCenter_isClosed (N : ℕ) : IsClosed (suNCenter N : Set (CompactSU N)) := by
  cases N with
  | zero => convert isClosed_univ (X := CompactSU 0); ext U; simp only [SetLike.mem_coe, mem_univ, iff_true]; exact ⟨1, by simp, by ext i; exact i.elim0⟩
  | succ n =>
      let i₀ : Fin (n + 1) := 0
      have hset : (suNCenter (n + 1) : Set (CompactSU (n + 1))) =
          (fun U : CompactSU (n + 1) => U.1 - U.1 i₀ i₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ⁻¹' {0} := by
        ext U; simp only [SetLike.mem_coe, mem_preimage, mem_singleton_iff, sub_eq_zero]
        refine ⟨fun ⟨ζ, _, hU⟩ => ?_, fun hU => ⟨U.1 i₀ i₀, ?_, hU⟩⟩
        · have h0 : U.1 i₀ i₀ = ζ := by rw [hU]; simp
          rw [h0, hU]
        · have hd : U.1.det = 1 := U.2.2; rw [hU, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd; exact hd
      rw [hset]
      have h00 : Continuous (fun U : CompactSU (n + 1) => U.1 i₀ i₀) :=
        (continuous_apply i₀ : Continuous fun f : Fin (n + 1) → ℂ => f i₀).comp
          ((continuous_apply i₀ : Continuous fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => M i₀).comp continuous_subtype_val)
      exact isClosed_singleton.preimage (continuous_subtype_val.sub (h00.smul continuous_const))

/-- Exact identification `suNCenter N = Subgroup.center (CompactSU N)` for all `N ≥ 2`. -/
theorem suNCenter_eq_center {N : ℕ} (hN : 2 ≤ N) : suNCenter N = Subgroup.center (CompactSU N) := by
  ext U; constructor
  · rintro ⟨ζ, _, hU⟩; rw [Subgroup.mem_center_iff]; intro g
    exact Subtype.ext <| by change g.1 * U.1 = U.1 * g.1; rw [hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro hU; rw [Subgroup.mem_center_iff] at hU
    let diag2 (a b : Fin N) (hab : a ≠ b) : CompactSU N :=
      ⟨Matrix.diagonal (fun k => if k = a then Complex.I else if k = b then -Complex.I else 1), by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
        refine ⟨?_, by rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1], mul_one]; simp [hab.symm, Complex.I_mul_I]⟩
        rw [show star (Matrix.diagonal fun k : Fin N => if k = a then Complex.I else if k = b then -Complex.I else 1) =
            Matrix.diagonal fun k => star (if k = a then Complex.I else if k = b then -Complex.I else 1) by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm],
          Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; by_cases hia : i = a; · simp [hia, Complex.I_mul_I]
          · by_cases hib : i = b; · simp [hib, hab.symm, Complex.I_mul_I]
            · simp [hia, hib]
        · simp [hij]⟩
    let swap2 (a b : Fin N) (hab : a ≠ b) : CompactSU N :=
      ⟨Matrix.of (fun i j => if i = a ∧ j = b then (1 : ℂ) else if i = b ∧ j = a then -1 else if i = j ∧ i ≠ a ∧ i ≠ b then 1 else 0), by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; refine ⟨by
          ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases hia : i = a
          · rw [Finset.sum_eq_single b (fun k _ hkb => by simp [hia, hab, hkb]) (fun h => absurd (Finset.mem_univ b) h)]; by_cases hja : j = a <;> simp [Matrix.star_apply, hia, hja, hab.symm, Ne.symm]
          · by_cases hib : i = b
            · rw [Finset.sum_eq_single a (fun k _ hka => by simp [hib, hab.symm, hka]) (fun h => absurd (Finset.mem_univ a) h)]; by_cases hjb : j = b <;> simp [Matrix.star_apply, hib, hjb, hab, hab.symm, Ne.symm]
            · rw [Finset.sum_eq_single i (fun k _ hki => by simp [hia, hib, hki.symm]) (fun h => absurd (Finset.mem_univ i) h)]; by_cases hij : i = j
              · subst hij; simp [Matrix.star_apply, hia, hib]
              · simp [Matrix.star_apply, hia, hib, hij, Ne.symm hij], ?_⟩
        · let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => if i = a ∧ j = b then (1 : ℂ) else if i = b ∧ j = a then -1 else if i = j ∧ i ≠ a ∧ i ≠ b then 1 else 0)
          have hMp : M.submatrix id (Equiv.swap a b) = Matrix.diagonal (fun k : Fin N => if k = b then (-1 : ℂ) else 1) := by
            ext i j; simp only [Matrix.submatrix_apply, id_eq, M, Matrix.of_apply, Matrix.diagonal]
            by_cases hja : j = a; · rw [hja, Equiv.swap_apply_left]; by_cases hi : i = a <;> simp [hi, hab, hab.symm]
            · by_cases hjb : j = b; · rw [hjb, Equiv.swap_apply_right]; by_cases hi : i = b <;> simp [hi, hab, hab.symm]
              · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]; by_cases hij : i = j; · subst hij; simp [hja, hjb]
                · simp [hij, hja, hjb]
          have hdet_sub := Matrix.det_permute' (Equiv.swap a b) M
          rw [show Equiv.Perm.sign (Equiv.swap a b) = -1 from Equiv.Perm.sign_swap hab, hMp, Matrix.det_diagonal,
            Finset.prod_eq_single b (fun k _ hkb => if_neg hkb) (fun h => absurd (Finset.mem_univ b) h), if_pos rfl] at hdet_sub
          simpa using congrArg Neg.neg hdet_sub.symm⟩
    have hoff (i j : Fin N) (hij : i ≠ j) : U.1 i j = 0 := by
      have hc := congrFun (congrFun (congrArg Subtype.val (hU (diag2 i j hij))) i) j; change ((diag2 i j hij).1 * U.1) i j = (U.1 * (diag2 i j hij).1) i j at hc
      simp only [diag2, Matrix.diagonal_mul, Matrix.mul_diagonal, ↓reduceIte, hij.symm] at hc
      exact (mul_eq_zero.mp (by linear_combination hc : (2 * Complex.I) * U.1 i j = 0)).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    let i₀ : Fin N := ⟨0, by omega⟩
    have hdiag (i : Fin N) : U.1 i i = U.1 i₀ i₀ := by
      by_cases hi : i = i₀; · rw [hi]
      · have hne : i₀ ≠ i := Ne.symm hi; have hc := congrFun (congrFun (congrArg Subtype.val (hU (swap2 i₀ i hne))) i₀) i
        change ((swap2 i₀ i hne).1 * U.1) i₀ i = (U.1 * (swap2 i₀ i hne).1) i₀ i at hc
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki => by simp [swap2, hne, hki]) (fun h => absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single i₀ (fun k _ hki => by simp [swap2, hne.symm, hki]) (fun h => absurd (Finset.mem_univ i₀) h)] at hc; simpa [swap2, hne] using hc
    have hU_scalar : U.1 = U.1 i₀ i₀ • (1 : Matrix (Fin N) (Fin N) ℂ) := by ext i j; by_cases hij : i = j; · subst hij; simp [hdiag i]
                                                                            · simp [hoff i j hij, hij]
    refine ⟨U.1 i₀ i₀, ?_, hU_scalar⟩; have hd : U.1.det = 1 := U.2.2; rw [hU_scalar, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd; exact hd

/-- All-`N` compact adjoint Lie group `PSU(N) = SU(N) / Z(SU(N))`. -/
abbrev CompactPSU (N : ℕ) := CompactSU N ⧸ suNCenter N
instance instT2SpaceCompactPSU (N : ℕ) : T2Space (CompactPSU N) := by
  have : T3Space (CompactPSU N) := @QuotientGroup.instT3Space (CompactSU N) _ _ _ (suNCenter N) _ (suNCenter_isClosed N); infer_instance
instance instMeasurableSpaceCompactPSU (N : ℕ) : MeasurableSpace (CompactPSU N) := borel (CompactPSU N)
instance instBorelSpaceCompactPSU (N : ℕ) : BorelSpace (CompactPSU N) := ⟨rfl⟩

/-- Surjective quotient Lie group homomorphism `SU(N) → PSU(N)` and its pushforward Haar measure. -/
def suNToPSUN (N : ℕ) : CompactSU N →* CompactPSU N := QuotientGroup.mk' (suNCenter N)
lemma continuous_suNToPSUN (N : ℕ) : Continuous (suNToPSUN N) := QuotientGroup.continuous_mk
lemma suNToPSUN_surjective (N : ℕ) : Function.Surjective (suNToPSUN N) := QuotientGroup.mk'_surjective _
def psuNHaarMeasure (N : ℕ) : Measure (CompactPSU N) := (suNHaarMeasure N).map (suNToPSUN N)
instance psuNHaarMeasure_isProbability (N : ℕ) : IsProbabilityMeasure (psuNHaarMeasure N) := (haar_map_hom' _ (suNToPSUN N) (continuous_suNToPSUN N) (suNToPSUN_surjective N)).1
instance psuNHaarMeasure_isMulLeftInvariant (N : ℕ) : Measure.IsMulLeftInvariant (psuNHaarMeasure N) := (haar_map_hom' _ (suNToPSUN N) (continuous_suNToPSUN N) (suNToPSUN_surjective N)).2.1
instance psuNHaarMeasure_isMulRightInvariant (N : ℕ) : Measure.IsMulRightInvariant (psuNHaarMeasure N) := (haar_map_hom' _ (suNToPSUN N) (continuous_suNToPSUN N) (suNToPSUN_surjective N)).2.2.1
instance psuNHaarMeasure_isHaarMeasure (N : ℕ) : Measure.IsHaarMeasure (psuNHaarMeasure N) := (haar_map_hom' _ (suNToPSUN N) (continuous_suNToPSUN N) (suNToPSUN_surjective N)).2.2.2

/-- Uniqueness of the normalized Haar probability measure on `CompactPSU N`. -/
theorem psuNHaarMeasure_unique (N : ℕ) (μ : Measure (CompactPSU N)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = psuNHaarMeasure N := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (psuNHaarMeasure N)

/-- **All-`N` (`N ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactPSU N`.** -/
theorem compactPSUN_haar_weyl_integration {N : ℕ} (hN : 2 ≤ N)
    (f : CompactPSU N → ℂ) (hcont : Continuous f) (hclass : ∀ g x : CompactPSU N, f (g * x * g⁻¹) = f x) :
    ∫ x : CompactPSU N, f x ∂(psuNHaarMeasure N) = suNWeylIntegral N (fun θ => f (QuotientGroup.mk (suNTorus N θ))) := by
  rw [psuNHaarMeasure, integral_map (continuous_suNToPSUN N).measurable.aemeasurable hcont.aestronglyMeasurable]
  exact compactSUN_haar_weyl_integration hN (fun U => f (suNToPSUN N U)) (hcont.comp (continuous_suNToPSUN N))
    (fun V U => by simp only [map_mul, map_inv, hclass])

private lemma suN_center_leftRel_smul {N : ℕ} {U V : CompactSU N}
    (hrel : (QuotientGroup.leftRel (suNCenter N)) U V) : ∃ ζ : ℂ, ζ ^ N = 1 ∧ V.1 = ζ • U.1 := by
  obtain ⟨ζ, hζ, hUV⟩ : U⁻¹ * V ∈ suNCenter N := (QuotientGroup.leftRel_apply).mp hrel; refine ⟨ζ, hζ, ?_⟩
  have hmul := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => U.1 * M) hUV
  change U.1 * (U⁻¹.1 * V.1) = U.1 * (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)) at hmul
  rw [← Matrix.mul_assoc, show U.1 * U⁻¹.1 = 1 from Matrix.mem_unitaryGroup_iff.mp U.2.1, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hmul; exact hmul

/-- Descended `N`-ality-0 Schur class function on `CompactPSU N` (`(∑ i, lam i) % N = 0`). -/
def psuNSchurClassFn (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℕ) (hNality : (∑ i : Fin N, lam i) % N = 0) (x : CompactPSU N) : ℂ :=
  Quotient.liftOn' x (suNSchurClassFn N hN lam) fun U V hrel => by
    obtain ⟨ζ, hζ, hV⟩ := suN_center_leftRel_smul hrel
    have hpow : ζ ^ (∑ i : Fin N, lam i) = 1 := by rw [← Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hNality), mul_comm, pow_mul, hζ, one_pow]
    rw [suNSchurClassFn_center_smul hN hζ lam hV, hpow, one_mul]
lemma psuNSchurClassFn_mk {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) (hNality : (∑ i : Fin N, lam i) % N = 0) (U : CompactSU N) :
    psuNSchurClassFn N hN lam hNality (QuotientGroup.mk U) = suNSchurClassFn N hN lam U := rfl
lemma continuous_psuNSchurClassFn {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) (hNality : (∑ i : Fin N, lam i) % N = 0) :
    Continuous (psuNSchurClassFn N hN lam hNality) :=
  continuous_of_comp_compact_surj' (continuous_suNToPSUN N) (suNToPSUN_surjective N) (continuous_suNSchurClassFn hN lam)

/-- **All-`N` (`N ≥ 2`) Haar-Measure Schur Character Orthogonality for `CompactPSU N`.** -/
theorem compactPSUN_haar_schur_orthogonality {N : ℕ} (hN : 2 ≤ N)
    (lam mu : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (hmu : Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0)
    (hlamN : (∑ i : Fin N, lam i) % N = 0) (hmuN : (∑ i : Fin N, mu i) % N = 0) :
    ∫ x : CompactPSU N, star (psuNSchurClassFn N hN lam hlamN x) * psuNSchurClassFn N hN mu hmuN x ∂(psuNHaarMeasure N) =
      if lam = mu then (1 : ℂ) else 0 := by
  rw [psuNHaarMeasure, integral_map (f := fun x => star (psuNSchurClassFn N hN lam hlamN x) * psuNSchurClassFn N hN mu hmuN x)
    (continuous_suNToPSUN N).measurable.aemeasurable
    ((continuous_star.comp (continuous_psuNSchurClassFn hN lam hlamN)).mul (continuous_psuNSchurClassFn hN mu hmuN)).aestronglyMeasurable]
  exact compactSUN_haar_schur_orthogonality hN lam mu hlam hmu

/-- Adjoint character `x ↦ |Tr U|² - 1` descended from `CompactSU N` to `CompactPSU N`. -/
def psuNAdjChar (N : ℕ) (x : CompactPSU N) : ℂ :=
  Quotient.liftOn' x (fun U : CompactSU N => ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) fun U V hrel => by
    obtain ⟨ζ, hζ, hV⟩ := suN_center_leftRel_smul hrel
    by_cases hN0 : N = 0
    · subst hN0; simp [Matrix.trace]
    · rw [hV, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_eq_one_of_pow_eq_one (by omega) hζ, one_mul]
lemma psuNAdjChar_mk (N : ℕ) (U : CompactSU N) : psuNAdjChar N (QuotientGroup.mk U) = ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1 := rfl
lemma continuous_psuNAdjChar (N : ℕ) : Continuous (psuNAdjChar N) :=
  continuous_of_comp_compact_surj' (continuous_suNToPSUN N) (suNToPSUN_surjective N) <| by
    show Continuous fun U : CompactSU N => ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1
    exact (Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i : Continuous fun f : Fin N → ℂ => f i).comp
        ((continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i).comp
          (continuous_subtype_val : Continuous fun U : CompactSU N => U.1)))).pow 2)).sub continuous_const

/-- Concrete all-`N` (`N ≥ 2`) `CompactPSU N` adjoint sanity check: Haar integral `0` and `L²`-norm `1`. -/
theorem compactPSUN_adjoint_char_sanity {N : ℕ} (hN : 2 ≤ N) :
    (∫ x : CompactPSU N, psuNAdjChar N x ∂(psuNHaarMeasure N) = 0) ∧
    (∫ x : CompactPSU N, star (psuNAdjChar N x) * psuNAdjChar N x ∂(psuNHaarMeasure N) = 1) := by
  refine ⟨by rw [psuNHaarMeasure, integral_map (continuous_suNToPSUN N).measurable.aemeasurable (continuous_psuNAdjChar N).aestronglyMeasurable]; exact suN_haar_integral_adjoint_char hN, ?_⟩
  rw [psuNHaarMeasure, integral_map (f := fun x => star (psuNAdjChar N x) * psuNAdjChar N x)
    (continuous_suNToPSUN N).measurable.aemeasurable ((continuous_star.comp (continuous_psuNAdjChar N)).mul (continuous_psuNAdjChar N)).aestronglyMeasurable]
  have hclass (V U : CompactSU N) : star (psuNAdjChar N (suNToPSUN N (V * U * V⁻¹))) * psuNAdjChar N (suNToPSUN N (V * U * V⁻¹)) =
      star (psuNAdjChar N (suNToPSUN N U)) * psuNAdjChar N (suNToPSUN N U) := by
    have htr : (V * U * V⁻¹).1.trace = U.1.trace := by change (V.1 * U.1 * V⁻¹.1).trace = U.1.trace; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
    simp only [suNToPSUN, QuotientGroup.mk'_apply, psuNAdjChar_mk, htr]
  rw [compactSUN_haar_weyl_integration hN (fun U => star (psuNAdjChar N (suNToPSUN N U)) * psuNAdjChar N (suNToPSUN N U))
    (((continuous_star.comp (continuous_psuNAdjChar N)).mul (continuous_psuNAdjChar N)).comp (continuous_suNToPSUN N)) hclass]
  rw [show suNWeylIntegral N (fun θ => star (psuNAdjChar N (suNToPSUN N (suNTorus N θ))) * psuNAdjChar N (suNToPSUN N (suNTorus N θ))) =
      suNWeylInner N (fun θ => psuNAdjChar N (suNToPSUN N (suNTorus N θ))) (fun θ => psuNAdjChar N (suNToPSUN N (suNTorus N θ))) by unfold suNWeylIntegral suNWeylInner suNWeylDensity; congr 1; congr 1; funext θ; ring]
  by_cases hN3 : 3 ≤ N
  · have heq (θ : Fin (N - 1) → ℝ) : psuNAdjChar N (suNToPSUN N (suNTorus N θ)) = suNConcreteGroupChar N 5 (suNTorus N θ) := by
      have hcg := char_suFund_mul_antifund (by omega : N ≠ 0) (suNTorus N θ); rw [char_suFundGroupRep, char_suAntifundGroupRep] at hcg
      have htr : (suNTorus N θ).1.trace * star (suNTorus N θ).1.trace = ((‖(suNTorus N θ).1.trace‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      change ((‖(suNTorus N θ).1.trace‖ ^ 2 : ℝ) : ℂ) - 1 = groupChar (suAdjGroupRep N) (suNTorus N θ); linear_combination hcg - htr
    simp_rw [heq]; simpa using suN_concrete_groupChar_weylInner hN3 5 5
  · have hN2 : N = 2 := by omega
    subst hN2
    have hweyl (θ : Fin 1 → ℝ) : suNWeylDenom 2 θ * psuNAdjChar 2 (suNToPSUN 2 (suNTorus 2 θ)) = suNWeylAlt 2 ![3, 0] θ := by
      set e := Complex.exp ((θ 0 : ℂ) * Complex.I); set e' := Complex.exp (-(θ 0 : ℂ) * Complex.I)
      have hprod : e * e' = 1 := by simp [e, e', ← Complex.exp_add]
      have hd0 : suNTorusDiag 2 θ 0 = e := by change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle 2 θ 0 : ℂ) * Complex.I) = _; simp [suNAngle, e]
      have hd1 : suNTorusDiag 2 θ 1 = e' := by change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle 2 θ 1 : ℂ) * Complex.I) = _; simp [suNAngle, e']
      have htr : (suNTorus 2 θ).1.trace = e + e' := by simp [suNTorus, Matrix.trace, Fin.sum_univ_two, hd0, hd1]
      have hnorm : ((‖(suNTorus 2 θ).1.trace‖ ^ 2 : ℝ) : ℂ) = e ^ 2 + 2 + e' ^ 2 := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', htr, map_add, show (starRingEnd ℂ) e = e' by rw [← Complex.exp_conj]; simp [e', Complex.conj_I],
          show (starRingEnd ℂ) e' = e by rw [← Complex.exp_conj]; simp [e, Complex.conj_I]]; linear_combination 2 * hprod
      have hden : suNWeylDenom 2 θ = e - e' := by
        rw [suNWeylDenom_eq_vandermonde, Fin.prod_univ_two, show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide, show Finset.univ.filter ((1 : Fin 2) < ·) = ∅ by decide]; simp [hd0, hd1]
      have halt : suNWeylAlt 2 ![3, 0] θ = e ^ 3 - e' ^ 3 := by
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
        unfold suNWeylAlt; rw [huniv, Finset.sum_pair (by decide)]
        simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Int.cast_zero, zero_mul,
          Complex.exp_zero, mul_one, one_mul, suNAngle, Fin.val_zero, Fin.val_one, Nat.reduceSub, lt_self_iff_false, Nat.zero_lt_one, ↓reduceDIte, Fin.sum_univ_one]
        push_cast
        rw [show Complex.exp ((3 : ℂ) * (θ 0 : ℂ) * Complex.I) = e ^ 3 by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
          show Complex.exp ((3 : ℂ) * -(θ 0 : ℂ) * Complex.I) = e' ^ 3 by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]; ring
      change suNWeylDenom 2 θ * (((‖(suNTorus 2 θ).1.trace‖ ^ 2 : ℝ) : ℂ) - 1) = _; rw [hden, hnorm, halt]; linear_combination (e' - e) * hprod
    have hs : StrictAnti (![3, 0] : Fin 2 → ℕ) := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
    simpa using suN_weylInner_of_weylAlt (by norm_num) hs hs rfl rfl hweyl hweyl

/-! ### 3. All-`N` (`N ≥ 2`) Unitary Group `CompactU N` -/

instance instContinuousInvCompactU (n : ℕ) : ContinuousInv (CompactU n) := ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactU (n : ℕ) : IsTopologicalGroup (CompactU n) where
instance instMeasurableSpaceCompactU (n : ℕ) : MeasurableSpace (CompactU n) := borel (CompactU n)
instance instBorelSpaceCompactU (n : ℕ) : BorelSpace (CompactU n) := ⟨rfl⟩

/-- Surjective `N`-to-1 Lie group homomorphism `U(1) × SU(N) → U(N)` sending `(z, U) ↦ z • U`. -/
def u1MulSUN (N : ℕ) : Circle × CompactSU N →* CompactU N where
  toFun p := ⟨(p.1 : ℂ) • p.2.1, by rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, p.2.2.1.2,
    Complex.star_def, mul_comm (p.1 : ℂ), Complex.conj_mul', Circle.norm_coe]; simp⟩
  map_one' := Subtype.ext <| by simp
  map_mul' p q := Subtype.ext <| by change ((p.1 * q.1 : Circle) : ℂ) • (p.2.1 * q.2.1) = ((p.1 : ℂ) • p.2.1) * ((q.1 : ℂ) • q.2.1); rw [Circle.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
lemma continuous_u1MulSUN (N : ℕ) : Continuous (u1MulSUN N) := ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
lemma u1MulSUN_surjective {N : ℕ} (hN : 1 ≤ N) : Function.Surjective (u1MulSUN N) := fun W => by
  have hdet_mul : W.1.det * star W.1.det = 1 := by rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp W.2, Matrix.det_one]
  have hdet_norm : ‖W.1.det‖ = 1 := by have hsq : ‖W.1.det‖ ^ 2 = 1 := by have h := congrArg Complex.re hdet_mul; rw [Complex.star_def, mul_comm, Complex.conj_mul'] at h; simpa [sq] using h
                                       nlinarith [norm_nonneg W.1.det]
  let φ : ℝ := Complex.arg W.1.det / (N : ℝ); let z : Circle := Circle.exp φ; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzN : (z : ℂ) ^ N = W.1.det := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (N : ℂ) * ((φ : ℂ) * Complex.I) = (Complex.arg W.1.det : ℂ) * Complex.I by simp [φ]; field_simp [hN0]]
    simpa [hdet_norm] using Complex.norm_mul_exp_arg_mul_I W.1.det
  let U : CompactSU N := ⟨((z⁻¹ : Circle) : ℂ) • W.1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mem_unitaryGroup_iff.mp W.2, Complex.star_def, mul_comm, Complex.conj_mul', Circle.norm_coe]; simp,
      by rw [Matrix.det_smul, Fintype.card_fin, Circle.coe_inv, inv_pow, hzN, inv_mul_cancel₀ (fun h => by rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm)]⟩⟩
  exact ⟨(z, U), Subtype.ext <| by change (z : ℂ) • (((z⁻¹ : Circle) : ℂ) • W.1) = W.1; rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩

/-- Normalized bi-invariant Haar probability measure on `CompactU N` pushed forward from `U(1) × SU(N)`. -/
def uNHaarMeasure (N : ℕ) : Measure (CompactU N) := (circleHaarMeasure.prod (suNHaarMeasure N)).map (u1MulSUN N)
instance uNHaarMeasure_isProbability (N : ℕ) [NeZero N] : IsProbabilityMeasure (uNHaarMeasure N) := (haar_map_hom' _ (u1MulSUN N) (continuous_u1MulSUN N) (u1MulSUN_surjective NeZero.one_le)).1
instance uNHaarMeasure_isMulLeftInvariant (N : ℕ) [NeZero N] : Measure.IsMulLeftInvariant (uNHaarMeasure N) := (haar_map_hom' _ (u1MulSUN N) (continuous_u1MulSUN N) (u1MulSUN_surjective NeZero.one_le)).2.1
instance uNHaarMeasure_isMulRightInvariant (N : ℕ) [NeZero N] : Measure.IsMulRightInvariant (uNHaarMeasure N) := (haar_map_hom' _ (u1MulSUN N) (continuous_u1MulSUN N) (u1MulSUN_surjective NeZero.one_le)).2.2.1
instance uNHaarMeasure_isHaarMeasure (N : ℕ) [NeZero N] : Measure.IsHaarMeasure (uNHaarMeasure N) := (haar_map_hom' _ (u1MulSUN N) (continuous_u1MulSUN N) (u1MulSUN_surjective NeZero.one_le)).2.2.2
theorem uNHaarMeasure_unique (N : ℕ) [NeZero N] (μ : Measure (CompactU N)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = uNHaarMeasure N := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (uNHaarMeasure N)

/-- Product-torus element `e^{iφ} • suNTorus N θ`, symmetric `N`-angle torus `diag(e^{iα₁}, …, e^{iα_N})`, and Weyl denominator `Δ_{U(N)}(α)`. -/
def uNTorus (N : ℕ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) : CompactU N := u1MulSUN N (Circle.exp φ, suNTorus N θ)
def uNSymTorus (N : ℕ) (α : Fin N → ℝ) : CompactU N :=
  ⟨Matrix.diagonal (fun i => Complex.exp ((α i : ℂ) * Complex.I)), by
    rw [Matrix.mem_unitaryGroup_iff, show star (Matrix.diagonal fun i : Fin N => Complex.exp ((α i : ℂ) * Complex.I)) =
      Matrix.diagonal fun i => star (Complex.exp ((α i : ℂ) * Complex.I)) by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm], Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_I]
    · simp [Matrix.diagonal, hij]⟩
def uNWeylDenom (N : ℕ) (α : Fin N → ℝ) : ℂ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (Complex.exp ((α i : ℂ) * Complex.I) - Complex.exp ((α j : ℂ) * Complex.I))
theorem uNTorus_eq_symTorus (N : ℕ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) : uNTorus N φ θ = uNSymTorus N (fun i => φ + suNAngle N θ i) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [uNTorus, u1MulSUN, uNSymTorus, suNTorus, suNTorusDiag, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.diagonal_apply_eq, Circle.coe_exp, smul_eq_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  · simp [uNTorus, u1MulSUN, uNSymTorus, suNTorus, hij]
theorem suNWeylDensity_eq_uNWeylDenom_norm_sq (N : ℕ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
    suNWeylDensity N θ = ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2 := by
  unfold suNWeylDensity uNWeylDenom; rw [suNWeylDenom_eq_vandermonde]; congr 1; simp only [norm_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hfac (a b : ℝ) : Complex.exp (((φ + a : ℝ) : ℂ) * Complex.I) - Complex.exp (((φ + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; congr 1; simp only [suNTorusDiag]
  change Complex.exp (((1 : ℤ) : ℂ) * _ * Complex.I) - Complex.exp (((1 : ℤ) : ℂ) * _ * Complex.I) = _; simp
theorem uN_exists_conj_symTorus {N : ℕ} (hN : 2 ≤ N) (W : CompactU N) : ∃ (V : CompactU N) (α : Fin N → ℝ), V * W * V⁻¹ = uNSymTorus N α := by
  obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) W; obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U; refine ⟨u1MulSUN N (1, V), fun i => φ + suNAngle N θ i, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]; change u1MulSUN N (1 * Circle.exp φ * 1⁻¹, V * U * V⁻¹) = _; rw [one_mul, inv_one, mul_one, hV]; exact uNTorus_eq_symTorus N φ θ

/-- **All-`N` (`N ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactU N`.** -/
theorem compactUN_haar_weyl_integration {N : ℕ} (hN : 2 ≤ N) (f : CompactU N → ℂ) (hcont : Continuous f) (hclass : ∀ V W : CompactU N, f (V * W * V⁻¹) = f W) :
    ∫ W : CompactU N, f W ∂(uNHaarMeasure N) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), suNWeylIntegral N (fun θ => f (uNTorus N φ θ)) := by
  rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_prod (fun p : Circle × CompactSU N => f (u1MulSUN N p)) ((hcont.comp (continuous_u1MulSUN N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner (z : Circle) : ∫ U : CompactSU N, f (u1MulSUN N (z, U)) ∂(suNHaarMeasure N) = suNWeylIntegral N (fun θ => f (u1MulSUN N (z, suNTorus N θ))) :=
    compactSUN_haar_weyl_integration hN (fun U => f (u1MulSUN N (z, U))) (hcont.comp ((continuous_u1MulSUN N).comp (continuous_const.prodMk continuous_id)))
      (fun V U => by rw [show u1MulSUN N (z, V * U * V⁻¹) = u1MulSUN N (1, V) * u1MulSUN N (z, U) * (u1MulSUN N (1, V))⁻¹ by rw [← map_inv, ← map_mul, ← map_mul]; simp, hclass])
  simp_rw [hinner]
  have hW_cont : Continuous (fun θ : Fin (N - 1) → ℝ => ((suNWeylDensity N θ : ℝ) : ℂ)) := by
    have hdiag (i : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNTorusDiag N θ i) := by
      have heq (θ : Fin (N - 1) → ℝ) : suNTorusDiag N θ i = Complex.exp ((suNAngle N θ i : ℂ) * Complex.I) := by change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) = _; simp
      simp_rw [heq]; refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const); unfold suNAngle; split_ifs with h
      exacts [continuous_apply (⟨i.1, h⟩ : Fin (N - 1)), (continuous_finsetSum _ fun j _ => continuous_apply j).neg]
    refine Complex.continuous_ofReal.comp ((continuous_norm.comp ?_).pow 2)
    rw [show suNWeylDenom N = fun θ => ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (suNTorusDiag N θ i - suNTorusDiag N θ j) from funext (suNWeylDenom_eq_vandermonde N)]
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => (hdiag i).sub (hdiag j)
  exact integral_circleHaarMeasure (continuous_const.mul (continuous_torusIntegral (N - 1) <|
    (hcont.comp ((continuous_u1MulSUN N).comp (continuous_fst.prodMk ((continuous_suNTorus N).comp continuous_snd)))).mul (hW_cont.comp continuous_snd)))

/-- All-`(k, lam)` Schur class function on `CompactU N` (unrestricted `k : ℤ` and `lam : Fin N → ℕ`). -/
def uNSchurClassFn (N : ℕ) (hN : 2 ≤ N) (k : ℤ) (lam : Fin N → ℕ) (W : CompactU N) : ℂ :=
  ((u1MulSUN_surjective (by omega : 1 ≤ N) W).choose.1 : ℂ) ^ ((N : ℤ) * k + ((∑ i : Fin N, lam i : ℕ) : ℤ)) *
    suNSchurClassFn N hN lam (u1MulSUN_surjective (by omega : 1 ≤ N) W).choose.2
lemma uNSchurClassFn_u1MulSUN {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (lam : Fin N → ℕ) (z : Circle) (U : CompactSU N) :
    uNSchurClassFn N hN k lam (u1MulSUN N (z, U)) = ((z : ℂ) ^ ((N : ℤ) * k + ((∑ i : Fin N, lam i : ℕ) : ℤ))) * suNSchurClassFn N hN lam U := by
  unfold uNSchurClassFn; set p := (u1MulSUN_surjective (by omega : 1 ≤ N) (u1MulSUN N (z, U))).choose
  have hmat : (p.1 : ℂ) • p.2.1 = (z : ℂ) • U.1 := congrArg Subtype.val (u1MulSUN_surjective (by omega : 1 ≤ N) (u1MulSUN N (z, U))).choose_spec
  let ζ : ℂ := (p.1 : ℂ)⁻¹ * (z : ℂ)
  have hp2 : p.2.1 = ζ • U.1 := by have hm := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (p.1 : ℂ)⁻¹ • M) hmat; rwa [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero p.1), one_smul, smul_smul] at hm
  have hζN : ζ ^ N = 1 := by have hd1 : p.2.1.det = 1 := p.2.2.2; have hd2 : U.1.det = 1 := U.2.2; rw [hp2, Matrix.det_smul, Fintype.card_fin, hd2, mul_one] at hd1; exact hd1
  have hpzNk : (p.1 : ℂ) ^ ((N : ℤ) * k) = (z : ℂ) ^ ((N : ℤ) * k) := by
    have hpzN : (p.1 : ℂ) ^ N = (z : ℂ) ^ N := by rw [← mul_inv_cancel_left₀ (Circle.coe_ne_zero p.1) (z : ℂ), mul_pow, show ((p.1 : ℂ)⁻¹ * (z : ℂ)) ^ N = 1 from hζN, mul_one]
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hpzN]
  rw [suNSchurClassFn_center_smul hN hζN lam hp2, zpow_add₀ (Circle.coe_ne_zero p.1), zpow_add₀ (Circle.coe_ne_zero z),
    zpow_natCast, zpow_natCast, hpzNk, mul_assoc, ← mul_assoc ((p.1 : ℂ) ^ (∑ i : Fin N, lam i)), ← mul_pow, mul_inv_cancel_left₀ (Circle.coe_ne_zero p.1), mul_assoc]
lemma uNSchurClassFn_conj {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (lam : Fin N → ℕ) (V W : CompactU N) : uNSchurClassFn N hN k lam (V * W * V⁻¹) = uNSchurClassFn N hN k lam W := by
  obtain ⟨⟨z₁, U₁⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) V; obtain ⟨⟨z₂, U₂⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) W
  rw [← map_inv, ← map_mul, ← map_mul]; change uNSchurClassFn N hN k lam (u1MulSUN N (z₁ * z₂ * z₁⁻¹, U₁ * U₂ * U₁⁻¹)) = _
  rw [mul_right_comm, mul_inv_cancel, one_mul, uNSchurClassFn_u1MulSUN, uNSchurClassFn_u1MulSUN, suNSchurClassFn_conj]
lemma continuous_uNSchurClassFn {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (lam : Fin N → ℕ) : Continuous (uNSchurClassFn N hN k lam) :=
  continuous_of_comp_compact_surj' (continuous_u1MulSUN N) (u1MulSUN_surjective (by omega)) <| by
    rw [show uNSchurClassFn N hN k lam ∘ u1MulSUN N = fun p : Circle × CompactSU N =>
        ((p.1 : ℂ) ^ ((N : ℤ) * k + ((∑ i : Fin N, lam i : ℕ) : ℤ))) * suNSchurClassFn N hN lam p.2 from funext fun p => uNSchurClassFn_u1MulSUN hN k lam p.1 p.2]
    exact ((continuous_circle_coe_zpow' _).comp continuous_fst).mul ((continuous_suNSchurClassFn hN lam).comp continuous_snd)

/-- **All-`N` (`N ≥ 2`) Haar-Measure Schur Character Orthogonality for `CompactU N`**
(every `(k₁, lam₁), (k₂, lam₂) ∈ ℤ × DominantSU(N)` with zero congruence restrictions). -/
theorem compactUN_haar_schur_orthogonality {N : ℕ} (hN : 2 ≤ N) (k₁ k₂ : ℤ) (lam₁ lam₂ : Fin N → ℕ)
    (hlam₁ : Antitone lam₁ ∧ lam₁ ⟨N - 1, by omega⟩ = 0) (hlam₂ : Antitone lam₂ ∧ lam₂ ⟨N - 1, by omega⟩ = 0) :
    ∫ W : CompactU N, star (uNSchurClassFn N hN k₁ lam₁ W) * uNSchurClassFn N hN k₂ lam₂ W ∂(uNHaarMeasure N) = if k₁ = k₂ ∧ lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [uNHaarMeasure, integral_map (f := fun W => star (uNSchurClassFn N hN k₁ lam₁ W) * uNSchurClassFn N hN k₂ lam₂ W)
    (continuous_u1MulSUN N).measurable.aemeasurable ((continuous_star.comp (continuous_uNSchurClassFn hN k₁ lam₁)).mul (continuous_uNSchurClassFn hN k₂ lam₂)).aestronglyMeasurable]
  let m₁ : ℤ := (N : ℤ) * k₁ + ((∑ i : Fin N, lam₁ i : ℕ) : ℤ); let m₂ : ℤ := (N : ℤ) * k₂ + ((∑ i : Fin N, lam₂ i : ℕ) : ℤ)
  have hsep (p : Circle × CompactSU N) :
      star (uNSchurClassFn N hN k₁ lam₁ (u1MulSUN N p)) * uNSchurClassFn N hN k₂ lam₂ (u1MulSUN N p) =
        ((p.1 : ℂ) ^ (m₂ - m₁)) * (star (suNSchurClassFn N hN lam₁ p.2) * suNSchurClassFn N hN lam₂ p.2) := by
    rw [uNSchurClassFn_u1MulSUN hN k₁ lam₁ p.1 p.2, uNSchurClassFn_u1MulSUN hN k₂ lam₂ p.1 p.2, star_mul,
      show star ((p.1 : ℂ) ^ m₁) = (p.1 : ℂ) ^ (-m₁) by rw [star_zpow₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]]
    have hmul : (p.1 : ℂ) ^ (-m₁) * (p.1 : ℂ) ^ m₂ = (p.1 : ℂ) ^ (m₂ - m₁) := by rw [← zpow_add₀ (Circle.coe_ne_zero p.1), neg_add_eq_sub]
    calc (star (suNSchurClassFn N hN lam₁ p.2) * (p.1 : ℂ) ^ (-m₁)) * ((p.1 : ℂ) ^ m₂ * suNSchurClassFn N hN lam₂ p.2)
        = ((p.1 : ℂ) ^ (-m₁) * (p.1 : ℂ) ^ m₂) * (star (suNSchurClassFn N hN lam₁ p.2) * suNSchurClassFn N hN lam₂ p.2) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hsep]; rw [integral_prod_mul (fun z : Circle => (z : ℂ) ^ (m₂ - m₁)) (fun U : CompactSU N => star (suNSchurClassFn N hN lam₁ U) * suNSchurClassFn N hN lam₂ U),
    integral_circleHaarMeasure_zpow', compactSUN_haar_schur_orthogonality hN lam₁ lam₂ hlam₁ hlam₂]
  by_cases hlam : lam₁ = lam₂
  · subst hlam
    have hiff : m₂ - m₁ = 0 ↔ k₁ = k₂ := by
      rw [show m₂ - m₁ = (N : ℤ) * (k₂ - k₁) by simp only [m₁, m₂]; ring, mul_eq_zero, Int.natCast_eq_zero, sub_eq_zero]
      exact ⟨fun h => h.elim (fun h0 => absurd h0 (by omega)) Eq.symm, fun hk => Or.inr hk.symm⟩
    by_cases hk : k₁ = k₂ <;> simp [hk, hiff]
  · simp [hlam]

/-- Concrete all-`N` (`N ≥ 2`) `CompactU N` sanity checks: `∫ |Tr W|² = 1`, `∫ Tr W = 0`, and `∫ (det W)^k = δ_{k, 0}`. -/
theorem compactUN_haar_sanity {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    (∫ W : CompactU N, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure N) = 1) ∧
    (∫ W : CompactU N, W.1.trace ∂(uNHaarMeasure N) = 0) ∧
    (∫ W : CompactU N, (W.1.det) ^ k ∂(uNHaarMeasure N) = if k = 0 then (1 : ℂ) else 0) := by
  have htr_eq (W : CompactU N) : uNSchurClassFn N hN 0 (suNFundPartition N) W = W.1.trace := by
    obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) W
    have hsum : ∑ i : Fin N, suNFundPartition N i = 1 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N) (fun i _ hi => by have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp [suNFundPartition, hi0])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [suNFundPartition]
    rw [uNSchurClassFn_u1MulSUN hN 0 (suNFundPartition N) z U, hsum, suNSchurClassFn_fund hN U]
    change (z : ℂ) ^ ((N : ℤ) * 0 + (1 : ℤ)) * U.1.trace = ((z : ℂ) • U.1).trace; rw [mul_zero, zero_add, zpow_one, Matrix.trace_smul, smul_eq_mul]
  have hdet_eq (m : ℤ) (W : CompactU N) : uNSchurClassFn N hN m 0 W = (W.1.det) ^ m := by
    obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) W; have hdetU : U.1.det = 1 := U.2.2
    rw [uNSchurClassFn_u1MulSUN hN m 0 z U, suNSchurClassFn_zero hN U, mul_one]
    change (z : ℂ) ^ ((N : ℤ) * m + ((∑ _ : Fin N, (0 : ℕ) : ℕ) : ℤ)) = ((z : ℂ) • U.1).det ^ m
    rw [Finset.sum_const_zero, Nat.cast_zero, add_zero, Matrix.det_smul, Fintype.card_fin, hdetU, mul_one, ← zpow_natCast (z : ℂ) N, ← zpow_mul]
  refine ⟨by rw [show (fun W : CompactU N => ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ)) = fun W =>
      star (uNSchurClassFn N hN 0 (suNFundPartition N) W) * uNSchurClassFn N hN 0 (suNFundPartition N) W from
      funext fun W => by rw [htr_eq W, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
    compactUN_haar_schur_orthogonality hN 0 0 _ _ (suNFundPartition_dom hN) (suNFundPartition_dom hN)]; simp,
    by rw [show (fun W : CompactU N => W.1.trace) = fun W => star (uNSchurClassFn N hN 0 0 W) * uNSchurClassFn N hN 0 (suNFundPartition N) W from
      funext fun W => by rw [hdet_eq 0 W, zpow_zero, star_one, one_mul, htr_eq W],
    compactUN_haar_schur_orthogonality hN 0 0 _ _ (suNZeroPartition_dom hN) (suNFundPartition_dom hN), if_neg (fun h => suNFundPartition_ne_zero hN h.2.symm)],
    by rw [show (fun W : CompactU N => (W.1.det) ^ k) = fun W => star (uNSchurClassFn N hN 0 0 W) * uNSchurClassFn N hN k 0 W from
      funext fun W => by rw [hdet_eq 0 W, zpow_zero, star_one, one_mul, hdet_eq k W],
    compactUN_haar_schur_orthogonality hN 0 k 0 0 (suNZeroPartition_dom hN) (suNZeroPartition_dom hN)]; by_cases hk : k = 0 <;> simp [hk, eq_comm]⟩

/-! ### 4. Master Theorem and Concrete `N = 2, 3, 4, 5` Sanity Checks -/

/-- **Master Theorem for All-`N` (`N ≥ 2`) `CompactPSU N` and `CompactU N` Mathlib Haar-Measure
Weyl Integration and Schur Character Orthogonality.** -/
theorem compact_uN_psuN_haar_weyl_integration_master {N : ℕ} (hN : 2 ≤ N) :
    (suNCenter N = Subgroup.center (CompactSU N) ∧
     (∀ μ : Measure (CompactPSU N), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = psuNHaarMeasure N) ∧
     (∀ f : CompactPSU N → ℂ, Continuous f → (∀ g x : CompactPSU N, f (g * x * g⁻¹) = f x) →
       ∫ x : CompactPSU N, f x ∂(psuNHaarMeasure N) = suNWeylIntegral N (fun θ => f (QuotientGroup.mk (suNTorus N θ)))) ∧
     (∀ (lam mu : Fin N → ℕ), (Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) → (Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0) →
       ∀ (hlamN : (∑ i : Fin N, lam i) % N = 0) (hmuN : (∑ i : Fin N, mu i) % N = 0),
       ∫ x : CompactPSU N, star (psuNSchurClassFn N hN lam hlamN x) * psuNSchurClassFn N hN mu hmuN x ∂(psuNHaarMeasure N) = if lam = mu then (1 : ℂ) else 0) ∧
     (∫ x : CompactPSU N, psuNAdjChar N x ∂(psuNHaarMeasure N) = 0) ∧
     (∫ x : CompactPSU N, star (psuNAdjChar N x) * psuNAdjChar N x ∂(psuNHaarMeasure N) = 1)) ∧
    ((∀ μ : Measure (CompactU N), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = uNHaarMeasure N) ∧
     (∀ f : CompactU N → ℂ, Continuous f → (∀ V W : CompactU N, f (V * W * V⁻¹) = f W) →
       ∫ W : CompactU N, f W ∂(uNHaarMeasure N) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), suNWeylIntegral N (fun θ => f (uNTorus N φ θ))) ∧
     (∀ (k₁ k₂ : ℤ) (lam₁ lam₂ : Fin N → ℕ), (Antitone lam₁ ∧ lam₁ ⟨N - 1, by omega⟩ = 0) → (Antitone lam₂ ∧ lam₂ ⟨N - 1, by omega⟩ = 0) →
       ∫ W : CompactU N, star (uNSchurClassFn N hN k₁ lam₁ W) * uNSchurClassFn N hN k₂ lam₂ W ∂(uNHaarMeasure N) = if k₁ = k₂ ∧ lam₁ = lam₂ then (1 : ℂ) else 0) ∧
     (∫ W : CompactU N, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure N) = 1) ∧
     (∀ k : ℤ, ∫ W : CompactU N, (W.1.det) ^ k ∂(uNHaarMeasure N) = if k = 0 then (1 : ℂ) else 0)) := by
  have : NeZero N := ⟨by omega⟩
  exact ⟨⟨suNCenter_eq_center hN, fun μ _ _ => psuNHaarMeasure_unique N μ, compactPSUN_haar_weyl_integration hN,
      fun lam mu hlam hmu hlamN hmuN => compactPSUN_haar_schur_orthogonality hN lam mu hlam hmu hlamN hmuN,
      (compactPSUN_adjoint_char_sanity hN).1, (compactPSUN_adjoint_char_sanity hN).2⟩,
    ⟨fun μ _ _ => uNHaarMeasure_unique N μ, compactUN_haar_weyl_integration hN, compactUN_haar_schur_orthogonality hN,
      (compactUN_haar_sanity hN 0).1, fun k => (compactUN_haar_sanity hN k).2.2⟩⟩

/-- Concrete `N = 2, 3, 4, 5` sanity checks for `CompactPSU N` and `CompactU N`. -/
theorem compact_uN_psuN_sanity_2_3_4_5 :
    ((∫ x : CompactPSU 2, psuNAdjChar 2 x ∂(psuNHaarMeasure 2) = 0) ∧ (∫ x : CompactPSU 2, star (psuNAdjChar 2 x) * psuNAdjChar 2 x ∂(psuNHaarMeasure 2) = 1) ∧
     (∫ W : CompactU 2, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure 2) = 1) ∧ (∫ W : CompactU 2, (W.1.det) ^ (1 : ℤ) ∂(uNHaarMeasure 2) = 0)) ∧
    ((∫ x : CompactPSU 3, psuNAdjChar 3 x ∂(psuNHaarMeasure 3) = 0) ∧ (∫ x : CompactPSU 3, star (psuNAdjChar 3 x) * psuNAdjChar 3 x ∂(psuNHaarMeasure 3) = 1) ∧
     (∫ W : CompactU 3, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure 3) = 1) ∧ (∫ W : CompactU 3, (W.1.det) ^ (1 : ℤ) ∂(uNHaarMeasure 3) = 0)) ∧
    ((∫ x : CompactPSU 4, psuNAdjChar 4 x ∂(psuNHaarMeasure 4) = 0) ∧ (∫ x : CompactPSU 4, star (psuNAdjChar 4 x) * psuNAdjChar 4 x ∂(psuNHaarMeasure 4) = 1) ∧
     (∫ W : CompactU 4, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure 4) = 1) ∧ (∫ W : CompactU 4, (W.1.det) ^ (1 : ℤ) ∂(uNHaarMeasure 4) = 0)) ∧
    ((∫ x : CompactPSU 5, psuNAdjChar 5 x ∂(psuNHaarMeasure 5) = 0) ∧ (∫ x : CompactPSU 5, star (psuNAdjChar 5 x) * psuNAdjChar 5 x ∂(psuNHaarMeasure 5) = 1) ∧
     (∫ W : CompactU 5, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(uNHaarMeasure 5) = 1) ∧ (∫ W : CompactU 5, (W.1.det) ^ (1 : ℤ) ∂(uNHaarMeasure 5) = 0)) :=
  ⟨⟨(compactPSUN_adjoint_char_sanity (by norm_num)).1, (compactPSUN_adjoint_char_sanity (by norm_num)).2, (compactUN_haar_sanity (by norm_num) 0).1, by simpa using (compactUN_haar_sanity (by norm_num) 1).2.2⟩,
   ⟨(compactPSUN_adjoint_char_sanity (by norm_num)).1, (compactPSUN_adjoint_char_sanity (by norm_num)).2, (compactUN_haar_sanity (by norm_num) 0).1, by simpa using (compactUN_haar_sanity (by norm_num) 1).2.2⟩,
   ⟨(compactPSUN_adjoint_char_sanity (by norm_num)).1, (compactPSUN_adjoint_char_sanity (by norm_num)).2, (compactUN_haar_sanity (by norm_num) 0).1, by simpa using (compactUN_haar_sanity (by norm_num) 1).2.2⟩,
   ⟨(compactPSUN_adjoint_char_sanity (by norm_num)).1, (compactPSUN_adjoint_char_sanity (by norm_num)).2, (compactUN_haar_sanity (by norm_num) 0).1, by simpa using (compactUN_haar_sanity (by norm_num) 1).2.2⟩⟩

end
end EverythingIsALie.CompactLie