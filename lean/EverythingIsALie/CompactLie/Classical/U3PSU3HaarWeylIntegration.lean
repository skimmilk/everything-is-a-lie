/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU3HaarWeylIntegration
import EverythingIsALie.CompactLie.Classical.U2SO3HaarWeylIntegration
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Haar-Measure Weyl Integration and Character Orthogonality for `U(3)` and `PSU(3)`

Constructs normalized bi-invariant Haar probability measures on compact rank-3 `U(3)` and
non-simply-connected simple rank-2 `PSU(3) = SU(3) / Z(SU(3))` via the surjective 3-to-1 Lie group
homomorphisms `U(1) × SU(3) → U(3)` and `SU(3) → PSU(3)`, proves `Measure.IsHaarMeasure`,
right-invariance, and Haar uniqueness, establishes maximal-torus conjugacy, proves exact
Haar-measure Weyl integration formulas (3D on `[0, 2π]³` for `U(3)` and 2D in simple-root
coordinates on `[0, 2π]²` for `PSU(3)`), and deduces Haar-measure Schur character orthogonality
for all `(p, q, k)` representations of `U(3)` (`k ≡ p - q (mod 3)`) and all triality-zero
(`3 ∣ p - q`) representations of `PSU(3)`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators Real ENNReal
open MeasureTheory Set EverythingIsALie.Lie.SL3AllIrredsBridge
noncomputable section

private abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ
private abbrev pC (c : ℂ) : Poly6 := MvPolynomial.C c
private abbrev pX (v : Var6) : Poly6 := MvPolynomial.X v
/-- Compact rank-`n` unitary group `U(n)`. -/
abbrev CompactU (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-! ### 1. Topological/Borel Instances, Pushforward Haar Measure, and Periodic Integral Helpers -/

instance instSecondCountableTopologyCompactU (n : ℕ) : SecondCountableTopology (CompactU n) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := (inferInstance : SecondCountableTopology (Fin n → Fin n → ℂ))
  Topology.IsInducing.subtypeVal.secondCountableTopology
instance instContinuousInvCompactU3 : ContinuousInv (CompactU 3) := ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactU3 : IsTopologicalGroup (CompactU 3) where
instance instMeasurableSpaceCompactU3 : MeasurableSpace (CompactU 3) := borel (CompactU 3)
instance instBorelSpaceCompactU3 : BorelSpace (CompactU 3) := ⟨rfl⟩

private lemma haar_map_hom {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [MeasurableSpace G]
    [MeasurableSpace H] [BorelSpace G] [BorelSpace H] (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) :
    IsProbabilityMeasure (μ.map φ) ∧ Measure.IsMulLeftInvariant (μ.map φ) ∧
      Measure.IsMulRightInvariant (μ.map φ) ∧ Measure.IsHaarMeasure (μ.map φ) := by
  have hprob : IsProbabilityMeasure (μ.map φ) := ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_const_mul (φ g)).measurable hφ.measurable,
      show (fun x => φ g * x) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => g * x) from funext fun x => (map_mul φ g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_mul_const (φ g)).measurable hφ.measurable,
      show (fun x => x * φ g) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => x * g) from funext fun x => (map_mul φ x g).symm,
      ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (μ.map φ) Set.univ
    isCompact_univ (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩
private lemma continuous_of_comp_compact_surj {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] {φ : X → Y} (hφ : Continuous φ) (hsurj : Function.Surjective φ) {f : Y → Z} (hf : Continuous (f ∘ φ)) :
    Continuous f := (hφ.isClosedMap.isQuotientMap hφ hsurj).continuous_iff.mpr hf
private lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun z : Circle => (z : ℂ) ^ k :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) k)).congr fun z => Circle.coe_zpow z k
private lemma integral_circleHaarMeasure_zpow (k : ℤ) : ∫ z : Circle, (z : ℂ) ^ k ∂circleHaarMeasure = if k = 0 then (1 : ℂ) else 0 := by
  rw [integral_circleHaarMeasure (continuous_circle_coe_zpow k)]
  by_cases hk : k = 0
  · subst hk; simp only [zpow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ite_true]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]
  · rw [if_neg hk]; simp_rw [show ∀ φ : ℝ, (Circle.exp φ : ℂ) ^ k = Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ)) from
      fun φ => by rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; ring]
    have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hprim (φ : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I))
        (Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ))) φ := by
      simpa [mul_div_cancel_right₀ _ hki] using (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((k : ℂ) * Complex.I) :
        HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ)) ((k : ℂ) * Complex.I) φ).cexp).div_const ((k : ℂ) * Complex.I))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hprim φ)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hexp2pi : Complex.exp (((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show ((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp2pi, sub_self, mul_zero]

private lemma cube_root_of_unity_iff (z : ℂ) : z ^ 3 = 1 ↔ z = 1 ∨ z = su3Omega ∨ z = su3Omega ^ 2 := by
  have hsum : su3Omega ^ 2 + su3Omega + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination su3Omega_cube : (su3Omega - 1) * (su3Omega ^ 2 + su3Omega + 1) = 0)).resolve_left (sub_ne_zero.mpr su3Omega_ne_one)
  constructor
  · intro hz; have hfac : (z - 1) * (z - su3Omega) * (z - su3Omega ^ 2) = 0 := by linear_combination hz - z ^ 2 * hsum + z * su3Omega * hsum - su3Omega_cube
    rcases mul_eq_zero.mp hfac with h01 | h2
    · exact (mul_eq_zero.mp h01).elim (fun h => Or.inl (sub_eq_zero.mp h)) (fun h => Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
  · rintro (rfl | rfl | rfl); exacts [by norm_num, su3Omega_cube, by rw [← pow_mul, mul_comm, pow_mul, su3Omega_cube, one_pow]]

private lemma exp_add_two_pi (t : ℝ) : Complex.exp (((t : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
private lemma exp_ofReal_add_two_pi (t : ℝ) : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
  push_cast; exact exp_add_two_pi t
private lemma norm_exp_sub_shift (a b c : ℝ) :
    ‖Complex.exp (((a + c : ℝ) : ℂ) * Complex.I) - Complex.exp (((b + c : ℝ) : ℂ) * Complex.I)‖ =
      ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ := by
  rw [show Complex.exp (((a + c : ℝ) : ℂ) * Complex.I) - Complex.exp (((b + c : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((c : ℂ) * Complex.I) * (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)) by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> congr 1 <;> push_cast <;> ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma swap2D (K : ℝ → ℝ → ℂ) (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), K x y = ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), K x y := by
  simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine MeasureTheory.integral_integral_swap ?_; rw [Measure.prod_restrict]
  exact (hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
private lemma integral_periodic_add_right {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + a) = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [intervalIntegral.integral_comp_add_right f a, zero_add, add_comm (2 * Real.pi) a]; simpa using hper.intervalIntegral_add_eq a 0
private lemma integral_periodic_three_mul {h : ℝ → ℂ} (hcont : Continuous h) (hper : Function.Periodic h (2 * Real.pi)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h (3 * t) = ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
  have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (3 : ℝ)) (f := h) (by norm_num)
  simp only [mul_zero, Complex.real_smul] at hmul
  have h24 : ∫ u in (2 * Real.pi)..(4 * Real.pi), h u = ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by simpa [show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] using hper.intervalIntegral_add_eq (2 * Real.pi) 0
  have h46 : ∫ u in (4 * Real.pi)..(6 * Real.pi), h u = ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by simpa [show 4 * Real.pi + 2 * Real.pi = 6 * Real.pi by ring] using hper.intervalIntegral_add_eq (4 * Real.pi) 0
  have h6pi : ∫ u in (0 : ℝ)..(3 * (2 * Real.pi)), h u = 3 * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
    rw [show 3 * (2 * Real.pi) = 6 * Real.pi by ring, ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (4 * Real.pi)) (hcont.intervalIntegrable (4 * Real.pi) (6 * Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (2 * Real.pi)) (hcont.intervalIntegrable (2 * Real.pi) (4 * Real.pi)), h24, h46]; ring
  rw [hmul, h6pi]; push_cast; ring

/-! ### 2. The 3-to-1 Cover `U(1) × SU(3) → U(3)`, Maximal Torus, and Haar Weyl Integration -/

/-- Primitive cube root of unity `ω = e^{2πi/3}` as an element of `Circle`. -/
def su3OmegaCircle : Circle := Circle.exp (2 * Real.pi / 3)
lemma su3OmegaCircle_coe : (su3OmegaCircle : ℂ) = su3Omega := by simp [su3OmegaCircle, su3Omega, Circle.coe_exp]
lemma su3OmegaCircle_cube : su3OmegaCircle ^ 3 = 1 := Subtype.ext <| by rw [Circle.coe_pow, su3OmegaCircle_coe, su3Omega_cube, Circle.coe_one]

/-- Surjective 3-to-1 Lie group homomorphism `U(1) × SU(3) → U(3)` sending `(z, U) ↦ z • U`. -/
def u1Su3ToU3 : Circle × CompactSU 3 →* CompactU 3 where
  toFun p := ⟨(p.1 : ℂ) • p.2.1, by rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, p.2.2.1.2, Complex.star_def, mul_comm (p.1 : ℂ), Complex.conj_mul', Circle.norm_coe]; simp⟩
  map_one' := Subtype.ext <| by simp
  map_mul' p q := Subtype.ext <| by change ((p.1 * q.1 : Circle) : ℂ) • (p.2.1 * q.2.1) = ((p.1 : ℂ) • p.2.1) * ((q.1 : ℂ) • q.2.1); rw [Circle.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
lemma continuous_u1Su3ToU3 : Continuous u1Su3ToU3 := ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
lemma u1Su3ToU3_surjective : Function.Surjective u1Su3ToU3 := fun u => by
  have hdet_mul : u.1.det * star u.1.det = 1 := by rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp u.2, Matrix.det_one]
  have hdet_norm : ‖u.1.det‖ = 1 := by
    have hsq : ‖u.1.det‖ ^ 2 = 1 := by have h := congrArg Complex.re hdet_mul; rw [Complex.star_def, mul_comm, Complex.conj_mul'] at h; simpa [sq] using h
    nlinarith [norm_nonneg u.1.det]
  set φ := Complex.arg u.1.det / 3; let z : Circle := Circle.exp φ
  have hz3 : (z : ℂ) ^ 3 = u.1.det := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (3 : ℕ) * ((φ : ℂ) * Complex.I) = (Complex.arg u.1.det : ℂ) * Complex.I by simp [φ]; ring]
    simpa [hdet_norm] using Complex.norm_mul_exp_arg_mul_I u.1.det
  let g : CompactSU 3 := ⟨((z⁻¹ : Circle) : ℂ) • u.1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_smul, Fintype.card_fin, Circle.coe_inv, inv_pow, hz3, inv_mul_cancel₀ (fun h => by rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm)]⟩
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mem_unitaryGroup_iff.mp u.2, Complex.star_def, mul_comm, Complex.conj_mul', Circle.norm_coe]; simp⟩
  exact ⟨(z, g), Subtype.ext <| by change (z : ℂ) • (((z⁻¹ : Circle) : ℂ) • u.1) = u.1; rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩

/-- Exact 3-element kernel of `u1Su3ToU3`: `{(ω⁻ᵏ, ωᵏ I₃) | k = 0, 1, 2}`. -/
theorem u1Su3ToU3_ker_iff (p : Circle × CompactSU 3) :
    u1Su3ToU3 p = 1 ↔ p = (1, 1) ∨ p = (su3OmegaCircle⁻¹, su3CenterOmega) ∨ p = (su3OmegaCircle⁻¹ ^ 2, su3CenterOmega ^ 2) := by
  have hinv : ((su3OmegaCircle⁻¹ : Circle) : ℂ) = su3Omega ^ 2 := by
    rw [Circle.coe_inv, su3OmegaCircle_coe]; apply mul_left_cancel₀ su3Omega_ne_zero; rw [mul_inv_cancel₀ su3Omega_ne_zero]; linear_combination -su3Omega_cube
  have hinv2 : ((su3OmegaCircle⁻¹ ^ 2 : Circle) : ℂ) = su3Omega := by rw [Circle.coe_pow, hinv]; linear_combination su3Omega * su3Omega_cube
  have hC2 : (su3CenterOmega ^ 2).1 = (su3Omega ^ 2) • (1 : Mat3C) := by change su3CenterOmega.1 ^ 2 = _; rw [su3CenterOmega_val, smul_pow, one_pow]
  have hw3 : su3Omega ^ 2 * su3Omega = 1 := by linear_combination su3Omega_cube
  constructor
  · intro h; have hmat : (p.1 : ℂ) • p.2.1 = 1 := congrArg Subtype.val h; have hgdet : p.2.1.det = 1 := p.2.2.2
    have hdet : (p.1 : ℂ) ^ 3 = 1 := by have hd := congrArg Matrix.det hmat; rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one, Matrix.det_one] at hd; exact hd
    rcases (cube_root_of_unity_iff (p.1 : ℂ)).mp hdet with hz | hz | hz
    · exact Or.inl (Prod.ext (Subtype.ext hz) (Subtype.ext (by simpa [hz] using hmat)))
    · refine Or.inr (Or.inr (Prod.ext (Subtype.ext (by rw [hz, hinv2])) (Subtype.ext ?_)))
      rw [hC2]; have hm := congrArg (fun M : Mat3C => (su3Omega ^ 2) • M) hmat; rwa [hz, smul_smul, hw3, one_smul] at hm
    · refine Or.inr (Or.inl (Prod.ext (Subtype.ext (by rw [hz, hinv])) (Subtype.ext ?_)))
      rw [su3CenterOmega_val]; have hm := congrArg (fun M : Mat3C => su3Omega • M) hmat; rwa [hz, smul_smul, mul_comm, hw3, one_smul] at hm
  · rintro (rfl | rfl | rfl)
    · exact map_one u1Su3ToU3
    · apply Subtype.ext; change ((su3OmegaCircle⁻¹ : Circle) : ℂ) • su3CenterOmega.1 = 1; rw [hinv, su3CenterOmega_val, smul_smul, hw3, one_smul]
    · apply Subtype.ext; change ((su3OmegaCircle⁻¹ ^ 2 : Circle) : ℂ) • (su3CenterOmega ^ 2).1 = 1; rw [hinv2, hC2, smul_smul, mul_comm, hw3, one_smul]

/-- Diagonal eigenvalues `(e^{iφ₁}, e^{iφ₂}, e^{iφ₃})` of a maximal torus element of `U(3)`. -/
def u3TorusDiag (φ₁ φ₂ φ₃ : ℝ) : Fin 3 → ℂ := ![Complex.exp ((φ₁ : ℂ) * Complex.I), Complex.exp ((φ₂ : ℂ) * Complex.I), Complex.exp ((φ₃ : ℂ) * Complex.I)]
/-- Maximal torus element `diag(e^{iφ₁}, e^{iφ₂}, e^{iφ₃}) ∈ U(3)`. -/
def u3Torus (φ₁ φ₂ φ₃ : ℝ) : CompactU 3 :=
  ⟨Matrix.diagonal (u3TorusDiag φ₁ φ₂ φ₃), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hst (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by rw [← Complex.exp_conj]; simp [Complex.conj_I, ← Complex.exp_add]
    have hstar : star (Matrix.diagonal (u3TorusDiag φ₁ φ₂ φ₃)) = Matrix.diagonal (fun i => star (u3TorusDiag φ₁ φ₂ φ₃ i)) := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hstar, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [u3TorusDiag, hst]⟩
/-- The `U(3)` Weyl denominator `Δ_{U(3)}(φ₁, φ₂, φ₃) = ∏_{i < j} (e^{iφᵢ} - e^{iφⱼ})`. -/
def u3WeylDenom (φ₁ φ₂ φ₃ : ℝ) : ℂ :=
  (u3TorusDiag φ₁ φ₂ φ₃ 0 - u3TorusDiag φ₁ φ₂ φ₃ 1) * (u3TorusDiag φ₁ φ₂ φ₃ 0 - u3TorusDiag φ₁ φ₂ φ₃ 2) * (u3TorusDiag φ₁ φ₂ φ₃ 1 - u3TorusDiag φ₁ φ₂ φ₃ 2)

private lemma continuous_u3Torus : Continuous fun p : ℝ × ℝ × ℝ => u3Torus p.1 p.2.1 p.2.2 :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp [u3TorusDiag] <;> fun_prop) _
private lemma continuous_u3WeylWeight : Continuous fun p : ℝ × ℝ × ℝ => ((‖u3WeylDenom p.1 p.2.1 p.2.2‖ ^ 2 : ℝ) : ℂ) := by
  have he (i : Fin 3) : Continuous fun p : ℝ × ℝ × ℝ => u3TorusDiag p.1 p.2.1 p.2.2 i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> (simp only [u3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop)
  exact Complex.continuous_ofReal.comp ((continuous_norm.comp ((((he 0).sub (he 1)).mul ((he 0).sub (he 2))).mul ((he 1).sub (he 2)))).pow 2)
lemma u1Su3ToU3_torus (ψ θ₁ θ₂ : ℝ) : u1Su3ToU3 (Circle.exp ψ, su3Torus θ₁ θ₂) = u3Torus (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [u1Su3ToU3, su3Torus, su3TorusDiag, u3Torus, u3TorusDiag, Circle.coe_exp, ← Complex.exp_add] <;> congr 1 <;> ring

/-- Maximal-torus conjugacy on `CompactU 3`: every `u ∈ U(3)` is conjugate to `u3Torus φ₁ φ₂ φ₃`. -/
theorem u3_exists_conj_torus (u : CompactU 3) : ∃ (h : CompactU 3) (φ₁ φ₂ φ₃ : ℝ), h * u * h⁻¹ = u3Torus φ₁ φ₂ φ₃ := by
  obtain ⟨⟨z, g⟩, rfl⟩ := u1Su3ToU3_surjective u; obtain ⟨ψ, rfl⟩ := Circle.exp_surjective z; obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus g
  refine ⟨u1Su3ToU3 (1, V), ψ + θ₁, ψ + θ₂, ψ - (θ₁ + θ₂), ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]; change u1Su3ToU3 (1 * Circle.exp ψ * 1⁻¹, V * g * V⁻¹) = _; rw [one_mul, inv_one, mul_one, hV, u1Su3ToU3_torus]

/-- Normalized bi-invariant Haar probability measure on `CompactU 3` pushed forward from `U(1) × SU(3)`. -/
def u3HaarMeasure : Measure (CompactU 3) := (circleHaarMeasure.prod su3HaarMeasure).map u1Su3ToU3
instance u3HaarMeasure_isProbability : IsProbabilityMeasure u3HaarMeasure := (haar_map_hom _ u1Su3ToU3 continuous_u1Su3ToU3 u1Su3ToU3_surjective).1
instance u3HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant u3HaarMeasure := (haar_map_hom _ u1Su3ToU3 continuous_u1Su3ToU3 u1Su3ToU3_surjective).2.1
instance u3HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant u3HaarMeasure := (haar_map_hom _ u1Su3ToU3 continuous_u1Su3ToU3 u1Su3ToU3_surjective).2.2.1
instance u3HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure u3HaarMeasure := (haar_map_hom _ u1Su3ToU3 continuous_u1Su3ToU3 u1Su3ToU3_surjective).2.2.2
/-- Every normalized Haar probability measure on `CompactU 3` equals `u3HaarMeasure`. -/
theorem u3HaarMeasure_unique (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = u3HaarMeasure :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ u3HaarMeasure

private lemma triple_periodic_u3_change {G : ℝ → ℝ → ℝ → ℂ} (hcont : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hper1 : ∀ x y z, G (x + 2 * Real.pi) y z = G x y z) (hper2 : ∀ x y z, G x (y + 2 * Real.pi) z = G x y z)
    (hper3 : ∀ x y z, G x y (z + 2 * Real.pi) = G x y z) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂)) =
      ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₃ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ φ₃ := by
  have hper3_sub (x y z : ℝ) : G x y (z - 2 * Real.pi) = G x y z := by have := hper3 x y (z - 2 * Real.pi); rw [sub_add_cancel] at this; exact this.symm
  have hstep1 (ψ θ₁ : ℝ) : ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂)) = ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), G (ψ + θ₁) φ₂ (2 * ψ - θ₁ - φ₂) := by
    let q : ℝ → ℂ := fun φ₂ => G (ψ + θ₁) φ₂ (2 * ψ - θ₁ - φ₂)
    have hq : Function.Periodic q (2 * Real.pi) := fun φ₂ => by simp only [q, show 2 * ψ - θ₁ - (φ₂ + 2 * Real.pi) = (2 * ψ - θ₁ - φ₂) - 2 * Real.pi by ring, hper2, hper3_sub]
    rw [intervalIntegral.integral_congr (fun θ₂ _ => show G (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂)) = q (θ₂ + ψ) by simp only [q]; congr 1 <;> ring), integral_periodic_add_right hq ψ]
  have hstep2 (ψ φ₂ : ℝ) : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), G (ψ + θ₁) φ₂ (2 * ψ - θ₁ - φ₂) = ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ (3 * ψ - φ₁ - φ₂) := by
    let q : ℝ → ℂ := fun φ₁ => G φ₁ φ₂ (3 * ψ - φ₁ - φ₂)
    have hq : Function.Periodic q (2 * Real.pi) := fun φ₁ => by simp only [q, show 3 * ψ - (φ₁ + 2 * Real.pi) - φ₂ = (3 * ψ - φ₁ - φ₂) - 2 * Real.pi by ring, hper1, hper3_sub]
    rw [intervalIntegral.integral_congr (fun θ₁ _ => show G (ψ + θ₁) φ₂ (2 * ψ - θ₁ - φ₂) = q (θ₁ + ψ) by simp only [q]; congr 1 <;> ring), integral_periodic_add_right hq ψ]
  have hstep3 (φ₁ φ₂ : ℝ) : ∫ ψ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ (3 * ψ - φ₁ - φ₂) = ∫ φ₃ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ φ₃ := by
    let h : ℝ → ℂ := fun u => G φ₁ φ₂ (u + (-(φ₁ + φ₂)))
    have hh_c : Continuous h := hcont.comp (f := fun u => (φ₁, φ₂, u + -(φ₁ + φ₂))) (by fun_prop)
    have hh_p : Function.Periodic h (2 * Real.pi) := fun u => by simp only [h, show u + 2 * Real.pi + -(φ₁ + φ₂) = (u + -(φ₁ + φ₂)) + 2 * Real.pi by ring, hper3]
    rw [intervalIntegral.integral_congr (fun ψ _ => show G φ₁ φ₂ (3 * ψ - φ₁ - φ₂) = h (3 * ψ) by simp only [h]; congr 1; ring), integral_periodic_three_mul hh_c hh_p]
    exact integral_periodic_add_right (hper3 φ₁ φ₂) (-(φ₁ + φ₂))
  have hc2 : Continuous fun p : (ℝ × ℝ) × ℝ => G p.2 p.1.2 (3 * p.1.1 - p.2 - p.1.2) := hcont.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2, 3 * p.1.1 - p.2 - p.1.2)) (by fun_prop)
  have hc4 : Continuous fun p : (ℝ × ℝ) × ℝ => G p.1.2 p.1.1 p.2 := hcont.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1, p.2)) (by fun_prop)
  simp_rw [hstep1]
  rw [intervalIntegral.integral_congr fun ψ _ => (swap2D _ (hcont.comp (f := fun p : ℝ × ℝ => (ψ + p.1, p.2, 2 * ψ - p.1 - p.2)) (by fun_prop))).trans (intervalIntegral.integral_congr fun φ₂ _ => hstep2 ψ φ₂),
    swap2D _ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 (2 * Real.pi)),
    intervalIntegral.integral_congr fun φ₂ _ => (swap2D _ (hcont.comp (f := fun p : ℝ × ℝ => (p.2, φ₂, 3 * p.1 - p.2 - φ₂)) (by fun_prop))).trans (intervalIntegral.integral_congr fun φ₁ _ => hstep3 φ₁ φ₂),
    swap2D _ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc4 0 (2 * Real.pi))]

private lemma su3WeylDenom_norm_eq_u3 (ψ θ₁ θ₂ : ℝ) : ‖su3WeylDenom θ₁ θ₂‖ ^ 2 = ‖u3WeylDenom (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂))‖ ^ 2 := by
  have h01 := norm_exp_sub_shift θ₁ θ₂ ψ; have h02 := norm_exp_sub_shift θ₁ (-(θ₁ + θ₂)) ψ; have h12 := norm_exp_sub_shift θ₂ (-(θ₁ + θ₂)) ψ
  have h3 : (-(θ₁ + θ₂) : ℝ) + ψ = ψ - (θ₁ + θ₂) := by ring
  have hneg : Complex.exp (((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I) = Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by congr 1; push_cast; ring
  unfold su3WeylDenom u3WeylDenom su3TorusDiag u3TorusDiag
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_mul, add_comm ψ θ₁, add_comm ψ θ₂, ← h3, ← hneg, h01, h02, h12]

private lemma continuous_u3_weyl_circle_param (f : CompactU 3 → ℂ) (hcont : Continuous f) :
    Continuous fun z : Circle => ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      f (u1Su3ToU3 (z, su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) := by
  have hdiag (i : Fin 3) : Continuous fun t : ℝ × ℝ => su3TorusDiag t.1 t.2 i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> (simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop)
  have hW : Continuous fun t : ℝ × ℝ => ((‖su3WeylDenom t.1 t.2‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp ((((hdiag 0).sub (hdiag 1)).mul ((hdiag 0).sub (hdiag 2))).mul ((hdiag 1).sub (hdiag 2)))).pow 2)
  have hA : Continuous fun p : (Circle × ℝ) × ℝ => f (u1Su3ToU3 (p.1.1, su3Torus p.1.2 p.2)) :=
    hcont.comp (continuous_u1Su3ToU3.comp (f := fun p : (Circle × ℝ) × ℝ => (p.1.1, su3Torus p.1.2 p.2))
      ((continuous_fst.comp continuous_fst).prodMk (continuous_su3Torus.comp (f := fun p : (Circle × ℝ) × ℝ => (p.1.2, p.2)) (by fun_prop))))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (hA.mul (hW.comp (f := fun p : (Circle × ℝ) × ℝ => (p.1.2, p.2)) (by fun_prop))) 0 (2 * Real.pi)) 0 (2 * Real.pi)

/-- **Exact Rank-3 `U(3)` Haar-Measure Weyl Integration Formula on `[0, 2π]³`.** -/
theorem u3_haar_weyl_integration_formula (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : CompactU 3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ u : CompactU 3, f u ∂μ = ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 3)) *
      ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₃ in (0 : ℝ)..(2 * Real.pi),
        f (u3Torus φ₁ φ₂ φ₃) * ((‖u3WeylDenom φ₁ φ₂ φ₃‖ ^ 2 : ℝ) : ℂ) := by
  rw [u3HaarMeasure_unique μ, u3HaarMeasure, integral_map continuous_u1Su3ToU3.measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_prod (fun p : Circle × CompactSU 3 => f (u1Su3ToU3 p)) ((hcont.comp continuous_u1Su3ToU3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner (z : Circle) : ∫ g : CompactSU 3, f (u1Su3ToU3 (z, g)) ∂su3HaarMeasure = ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) *
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f (u1Su3ToU3 (z, su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) :=
    su3_haar_weyl_integration_formula su3HaarMeasure (fun g => f (u1Su3ToU3 (z, g))) (hcont.comp (continuous_u1Su3ToU3.comp (continuous_const.prodMk continuous_id)))
      (fun g h => by rw [show u1Su3ToU3 (z, h * g * h⁻¹) = u1Su3ToU3 (1, h) * u1Su3ToU3 (z, g) * (u1Su3ToU3 (1, h))⁻¹ by rw [← map_inv, ← map_mul, ← map_mul]; simp, hclass])
  simp_rw [hinner]; rw [integral_const_mul, integral_circleHaarMeasure (continuous_u3_weyl_circle_param f hcont)]
  let G : ℝ → ℝ → ℝ → ℂ := fun φ₁ φ₂ φ₃ => f (u3Torus φ₁ φ₂ φ₃) * ((‖u3WeylDenom φ₁ φ₂ φ₃‖ ^ 2 : ℝ) : ℂ)
  have hG_eq : (∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        f (u1Su3ToU3 (Circle.exp ψ, su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G (ψ + θ₁) (ψ + θ₂) (ψ - (θ₁ + θ₂)) :=
    intervalIntegral.integral_congr fun ψ _ => intervalIntegral.integral_congr fun θ₁ _ =>
      intervalIntegral.integral_congr fun θ₂ _ => by simp only [G, u1Su3ToU3_torus, su3WeylDenom_norm_eq_u3 ψ θ₁ θ₂]
  have hper (x y z : ℝ) : G (x + 2 * Real.pi) y z = G x y z ∧ G x (y + 2 * Real.pi) z = G x y z ∧ G x y (z + 2 * Real.pi) = G x y z := by
    have ht1 : u3Torus (x + 2 * Real.pi) y z = u3Torus x y z := by ext i j; fin_cases i <;> fin_cases j <;> simp [u3Torus, u3TorusDiag, exp_add_two_pi]
    have ht2 : u3Torus x (y + 2 * Real.pi) z = u3Torus x y z := by ext i j; fin_cases i <;> fin_cases j <;> simp [u3Torus, u3TorusDiag, exp_add_two_pi]
    have ht3 : u3Torus x y (z + 2 * Real.pi) = u3Torus x y z := by ext i j; fin_cases i <;> fin_cases j <;> simp [u3Torus, u3TorusDiag, exp_add_two_pi]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [G, ht1, ht2, ht3, u3WeylDenom, u3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, exp_ofReal_add_two_pi]
  rw [hG_eq, triple_periodic_u3_change ((hcont.comp continuous_u3Torus).mul continuous_u3WeylWeight) (fun x y z => (hper x y z).1) (fun x y z => (hper x y z).2.1) (fun x y z => (hper x y z).2.2), ← mul_assoc]
  congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]

/-- Normalization sanity check: the rank-3 `U(3)` Weyl weight integrates to `1` on `[0, 2π]³`. -/
theorem u3_haar_weyl_norm_one : ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 3)) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₃ in (0 : ℝ)..(2 * Real.pi), ((‖u3WeylDenom φ₁ φ₂ φ₃‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have h := u3_haar_weyl_integration_formula u3HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-! ### 3. Irreducible `U(3)` Representations `(p, q, k)` and Haar-Measure Schur Orthogonality -/

private lemma su3PolyAut_smul_one_biPoly (z : Circle) {p q : ℕ} {P : Poly6} (hP : P ∈ BiPolySub p q) :
    su3PolyAut ((z : ℂ) • (1 : Mat3C)) P = ((z : ℂ) ^ ((p : ℤ) - q)) • P := by
  have hXinl (j : Fin 3) : su3PolyAut ((z : ℂ) • (1 : Mat3C)) (pX (Sum.inl j)) = pC (z : ℂ) * pX (Sum.inl j) := by fin_cases j <;> simp [su3PolyAut, pC, pX, Fin.sum_univ_three]
  have hXinr (j : Fin 3) : su3PolyAut ((z : ℂ) • (1 : Mat3C)) (pX (Sum.inr j)) = pC (star (z : ℂ)) * pX (Sum.inr j) := by fin_cases j <;> simp [su3PolyAut, pC, pX, Fin.sum_univ_three]
  have hstar : star (z : ℂ) = (z : ℂ)⁻¹ := by rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hmon6 (m : Var6 →₀ ℕ) : MvPolynomial.monomial m (1 : ℂ) = pX (Sum.inl 0) ^ m (Sum.inl 0) * pX (Sum.inl 1) ^ m (Sum.inl 1) *
      pX (Sum.inl 2) ^ m (Sum.inl 2) * pX (Sum.inr 0) ^ m (Sum.inr 0) * pX (Sum.inr 1) ^ m (Sum.inr 1) * pX (Sum.inr 2) ^ m (Sum.inr 2) := by
    simp only [pX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    exact congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> simp)
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m hm => ?_; have hdeg := hP m hm
  rw [show MvPolynomial.monomial m (MvPolynomial.coeff m P) = MvPolynomial.coeff m P • MvPolynomial.monomial m (1 : ℂ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, smul_comm, hmon6]
  congr 1; simp only [map_mul, map_pow, hXinl, hXinr, mul_pow, hstar]; simp only [← map_pow]
  have hpow : (z : ℂ) ^ m (Sum.inl 0) * (z : ℂ) ^ m (Sum.inl 1) * (z : ℂ) ^ m (Sum.inl 2) * ((z : ℂ)⁻¹ ^ m (Sum.inr 0) * (z : ℂ)⁻¹ ^ m (Sum.inr 1) * (z : ℂ)⁻¹ ^ m (Sum.inr 2)) = (z : ℂ) ^ ((p : ℤ) - q) := by
    rw [← pow_add, ← pow_add, hdeg.1, ← pow_add, ← pow_add, hdeg.2, inv_pow, zpow_sub₀ (Circle.coe_ne_zero z), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [MvPolynomial.smul_eq_C_mul, ← hpow]; simp only [map_mul]; ring

private lemma su3PolyAut_u3_mem_harmonic (p q : ℕ) (u : CompactU 3) {P : Poly6} (hP : P ∈ SL3Harmonic p q) : su3PolyAut u.1 P ∈ SL3Harmonic p q := by
  obtain ⟨⟨z, g⟩, rfl⟩ := u1Su3ToU3_surjective u; have hgP : su3PolyAut g.1 P ∈ SL3Harmonic p q := (su3GroupHarmonicRep p q g ⟨P, hP⟩).2
  have hgBi : su3PolyAut g.1 P ∈ BiPolySub p q := by cases p with | zero => exact hgP | succ _ => cases q with | zero => exact hgP | succ _ => exact hgP.1
  change su3PolyAut ((z : ℂ) • g.1) P ∈ SL3Harmonic p q
  rw [show (z : ℂ) • g.1 = ((z : ℂ) • (1 : Mat3C)) * g.1 by simp, su3PolyAut_mul, AlgHom.comp_apply, su3PolyAut_smul_one_biPoly z hgBi]; exact Submodule.smul_mem _ _ hgP

/-- Irreducible representation of `CompactU 3` indexed by `SU(3)` Dynkin labels `(p, q)` and `U(1)` charge `k` (`k ≡ p - q (mod 3)`). -/
def u3IrrepGroupRep (p q : ℕ) (k : ℤ) : CompactU 3 →* Module.End ℂ (SL3Harmonic p q) where
  toFun u := (u.1.det ^ ((k - ((p : ℤ) - q)) / 3)) • ((su3PolyAut u.1).toLinearMap.restrict fun _ hP => su3PolyAut_u3_mem_harmonic p q u hP)
  map_one' := LinearMap.ext fun P => Subtype.ext <| by simp [Matrix.det_one, one_zpow, AlgHom.congr_fun su3PolyAut_one P.1]
  map_mul' u v := LinearMap.ext fun P => Subtype.ext <| by
    change (u.1 * v.1).det ^ ((k - ((p : ℤ) - q)) / 3) • su3PolyAut (u.1 * v.1) P.1 = u.1.det ^ ((k - ((p : ℤ) - q)) / 3) • su3PolyAut u.1 (v.1.det ^ ((k - ((p : ℤ) - q)) / 3) • su3PolyAut v.1 P.1)
    rw [Matrix.det_mul, mul_zpow, su3PolyAut_mul, AlgHom.comp_apply, map_smul, smul_smul]
/-- Complex character of the irreducible `(p, q, k)` representation of `CompactU 3`. -/
def u3Char (p q : ℕ) (k : ℤ) (u : CompactU 3) : ℂ := groupChar (u3IrrepGroupRep p q k) u
lemma u3Char_one (p q : ℕ) (k : ℤ) : u3Char p q k 1 = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 2 := by
  rw [u3Char, groupChar_one, ← groupChar_one (su3GroupHarmonicRep p q), su3GroupHarmonicRep_char_one]
lemma u3Char_u1Su3ToU3 {p q : ℕ} {k : ℤ} (hk : (3 : ℤ) ∣ k - ((p : ℤ) - q)) (z : Circle) (g : CompactSU 3) :
    u3Char p q k (u1Su3ToU3 (z, g)) = ((z : ℂ) ^ k) * groupChar (su3GroupHarmonicRep p q) g := by
  have hrep : u3IrrepGroupRep p q k (u1Su3ToU3 (z, g)) = ((z : ℂ) ^ k) • su3GroupHarmonicRep p q g := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    have hgBi : su3PolyAut g.1 P.1 ∈ BiPolySub p q := by have hgP := (su3GroupHarmonicRep p q g P).2; cases p with | zero => exact hgP | succ _ => cases q with | zero => exact hgP | succ _ => exact hgP.1
    change (((z : ℂ) • g.1).det ^ ((k - ((p : ℤ) - q)) / 3)) • su3PolyAut ((z : ℂ) • g.1) P.1 = ((z : ℂ) ^ k) • su3PolyAut g.1 P.1
    have hgdet : g.1.det = 1 := g.2.2; have hdet : ((z : ℂ) • g.1).det = (z : ℂ) ^ 3 := by rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one]
    have hact : su3PolyAut ((z : ℂ) • g.1) P.1 = ((z : ℂ) ^ ((p : ℤ) - q)) • su3PolyAut g.1 P.1 := by rw [show (z : ℂ) • g.1 = ((z : ℂ) • (1 : Mat3C)) * g.1 by simp, su3PolyAut_mul, AlgHom.comp_apply, su3PolyAut_smul_one_biPoly z hgBi]
    have hexp : ((3 : ℕ) : ℤ) * ((k - ((p : ℤ) - q)) / 3) + ((p : ℤ) - q) = k := by have h3 := Int.mul_ediv_cancel' hk; omega
    rw [hdet, hact, smul_smul, ← zpow_natCast (z : ℂ) 3, ← zpow_mul, ← zpow_add₀ (Circle.coe_ne_zero z), hexp]
  simp only [u3Char, groupChar, hrep, map_smul, smul_eq_mul]
lemma continuous_u3Char {p q : ℕ} {k : ℤ} (hk : (3 : ℤ) ∣ k - ((p : ℤ) - q)) : Continuous (u3Char p q k) :=
  continuous_of_comp_compact_surj continuous_u1Su3ToU3 u1Su3ToU3_surjective <| by
    rw [show u3Char p q k ∘ u1Su3ToU3 = fun p' : Circle × CompactSU 3 => ((p'.1 : ℂ) ^ k) * groupChar (su3GroupHarmonicRep p q) p'.2 from funext fun p' => u3Char_u1Su3ToU3 hk p'.1 p'.2]
    exact ((continuous_circle_coe_zpow k).comp continuous_fst).mul ((continuous_su3GroupChar p q).comp continuous_snd)

/-- **Haar-Measure Schur Character Orthogonality for Rank-3 `U(3)`** (`kᵢ ≡ pᵢ - qᵢ (mod 3)`). -/
theorem u3_haar_character_orthogonality (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {p₁ q₁ p₂ q₂ : ℕ} {k₁ k₂ : ℤ} (hk₁ : (3 : ℤ) ∣ k₁ - ((p₁ : ℤ) - q₁)) (hk₂ : (3 : ℤ) ∣ k₂ - ((p₂ : ℤ) - q₂)) :
    ∫ u : CompactU 3, u3Char p₁ q₁ k₁ u * star (u3Char p₂ q₂ k₂ u) ∂μ = if p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ then 1 else 0 := by
  rw [u3HaarMeasure_unique μ, u3HaarMeasure, integral_map (f := fun u => u3Char p₁ q₁ k₁ u * star (u3Char p₂ q₂ k₂ u))
    continuous_u1Su3ToU3.measurable.aemeasurable ((continuous_u3Char hk₁).mul (continuous_star.comp (continuous_u3Char hk₂))).aestronglyMeasurable]
  have hsep : ∀ p : Circle × CompactSU 3, u3Char p₁ q₁ k₁ (u1Su3ToU3 p) * star (u3Char p₂ q₂ k₂ (u1Su3ToU3 p)) =
      ((p.1 : ℂ) ^ (k₁ - k₂)) * (groupChar (su3GroupHarmonicRep p₁ q₁) p.2 * star (groupChar (su3GroupHarmonicRep p₂ q₂) p.2)) := fun ⟨z, g⟩ => by
    rw [u3Char_u1Su3ToU3 hk₁ z g, u3Char_u1Su3ToU3 hk₂ z g, star_mul,
      show star ((z : ℂ) ^ k₂) = (z : ℂ) ^ (-k₂) by rw [star_zpow₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg],
      show ((z : ℂ) ^ k₁ * groupChar (su3GroupHarmonicRep p₁ q₁) g) * (star (groupChar (su3GroupHarmonicRep p₂ q₂) g) * (z : ℂ) ^ (-k₂)) =
        ((z : ℂ) ^ k₁ * (z : ℂ) ^ (-k₂)) * (groupChar (su3GroupHarmonicRep p₁ q₁) g * star (groupChar (su3GroupHarmonicRep p₂ q₂) g)) by ring,
      ← zpow_add₀ (Circle.coe_ne_zero z), ← sub_eq_add_neg]
  simp_rw [hsep]; rw [integral_prod_mul (fun z : Circle => (z : ℂ) ^ (k₁ - k₂))
    (fun g : CompactSU 3 => groupChar (su3GroupHarmonicRep p₁ q₁) g * star (groupChar (su3GroupHarmonicRep p₂ q₂) g)),
    integral_circleHaarMeasure_zpow, su3_haar_character_orthogonality su3HaarMeasure p₁ q₁ p₂ q₂]
  by_cases hk : k₁ = k₂
  · subst hk; by_cases hpq : p₁ = p₂ ∧ q₁ = q₂ <;> simp [hpq]
  · rw [if_neg (sub_ne_zero.mpr hk), zero_mul, if_neg (fun h => hk h.2.2)]

/-! ### 4. The Adjoint Group `PSU(3) = SU(3) / Z(SU(3))` and Haar-Measure Weyl Integration -/

/-- The 3-element center subgroup `Z(SU(3)) = {1, ω I₃, ω² I₃}` of `CompactSU 3`. -/
def su3CenterSubgroup : Subgroup (CompactSU 3) where
  carrier := {1, su3CenterOmega, su3CenterOmega ^ 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    exacts [Or.inl (one_mul 1), Or.inr (Or.inl (one_mul _)), Or.inr (Or.inr (one_mul _)), Or.inr (Or.inl (mul_one _)), Or.inr (Or.inr (sq _).symm),
      Or.inl (by rw [← pow_succ']; exact su3CenterOmega_cube), Or.inr (Or.inr (mul_one _)), Or.inl (by rw [← pow_succ]; exact su3CenterOmega_cube),
      Or.inr (Or.inl (by rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_add, su3CenterOmega_cube, one_mul, pow_one]))]
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl
    exacts [Or.inl inv_one, Or.inr (Or.inr (inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact su3CenterOmega_cube))),
      Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact su3CenterOmega_cube)))]
instance su3CenterSubgroup_normal : su3CenterSubgroup.Normal := ⟨fun n hn g => by
  rcases hn with rfl | rfl | rfl
  exacts [by simp [su3CenterSubgroup], by rw [← su3CenterOmega_center, mul_inv_cancel_right]; exact Or.inr (Or.inl rfl),
    by rw [show g * su3CenterOmega ^ 2 = su3CenterOmega ^ 2 * g by rw [sq, ← mul_assoc, ← su3CenterOmega_center, mul_assoc, ← su3CenterOmega_center, ← mul_assoc], mul_inv_cancel_right]; exact Or.inr (Or.inr rfl)]⟩
lemma su3CenterSubgroup_isClosed : IsClosed (su3CenterSubgroup : Set (CompactSU 3)) := ((Set.finite_singleton _).insert _).insert _ |>.isClosed
/-- `su3CenterSubgroup` is literally the full center `Subgroup.center (CompactSU 3)`. -/
theorem su3CenterSubgroup_eq_center : su3CenterSubgroup = Subgroup.center (CompactSU 3) := by
  ext U; constructor
  · intro hU; rw [Subgroup.mem_center_iff]; intro g; rcases hU with rfl | rfl | rfl
    exacts [by simp, (su3CenterOmega_center g).symm, by rw [sq, ← mul_assoc, ← su3CenterOmega_center, mul_assoc, ← su3CenterOmega_center, ← mul_assoc]]
  · intro hU; rw [Subgroup.mem_center_iff] at hU
    have hdiag (i j : Fin 3) (hij : i ≠ j) : U.1 i j = 0 := by
      let D : CompactSU 3 := su3Torus (Real.pi / 2) 0
      have hcomm := congrFun (congrFun (congrArg Subtype.val (hU D)) i) j; change (D.1 * U.1) i j = (U.1 * D.1) i j at hcomm
      rw [show D.1 = Matrix.diagonal (su3TorusDiag (Real.pi / 2) 0) from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
      have hne : su3TorusDiag (Real.pi / 2) 0 i ≠ su3TorusDiag (Real.pi / 2) 0 j := by
        have h0 : su3TorusDiag (Real.pi / 2) 0 0 = Complex.I := by simp [su3TorusDiag, Complex.exp_pi_div_two_mul_I]
        have h1 : su3TorusDiag (Real.pi / 2) 0 1 = 1 := by simp [su3TorusDiag]
        have h2 : su3TorusDiag (Real.pi / 2) 0 2 = -Complex.I := by simp [su3TorusDiag, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
        fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] at hij ⊢ <;> (intro h; have := congrArg Complex.im h; simp only [Complex.I_im, Complex.one_im, Complex.neg_im] at this; norm_num at this)
      exact (mul_eq_zero.mp (by linear_combination hcomm : (su3TorusDiag (Real.pi / 2) 0 i - su3TorusDiag (Real.pi / 2) 0 j) * U.1 i j = 0)).resolve_left (sub_ne_zero.mpr hne)
    let P01 : CompactSU 3 := ⟨Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], by rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three], by rw [Matrix.det_fin_three]; simp⟩⟩
    let P12 : CompactSU 3 := ⟨Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], by rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three], by rw [Matrix.det_fin_three]; simp⟩⟩
    have h01 : U.1 0 0 = U.1 1 1 := by have h := congrFun (congrFun (congrArg Subtype.val (hU P01)) 0) 1; change (P01.1 * U.1) 0 1 = (U.1 * P01.1) 0 1 at h; simp [P01, Matrix.mul_apply, Fin.sum_univ_three] at h; exact h.symm
    have h12 : U.1 1 1 = U.1 2 2 := by have h := congrFun (congrFun (congrArg Subtype.val (hU P12)) 1) 2; change (P12.1 * U.1) 1 2 = (U.1 * P12.1) 1 2 at h; simp [P12, Matrix.mul_apply, Fin.sum_univ_three] at h; exact h.symm
    have hU_scalar : U.1 = U.1 0 0 • (1 : Mat3C) := by
      ext i j; exact if hij : i = j then by subst hij; fin_cases i <;> simp [h01, h12] else by simp [hdiag i j hij, hij]
    have hcube : U.1 0 0 ^ 3 = 1 := by have hd : U.1.det = 1 := U.2.2; rw [hU_scalar, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd; exact hd
    rcases (cube_root_of_unity_iff (U.1 0 0)).mp hcube with h | h | h
    exacts [Or.inl (Subtype.ext (by rw [hU_scalar, h, one_smul]; rfl)), Or.inr (Or.inl (Subtype.ext (by rw [hU_scalar, h, su3CenterOmega_val]))),
      Or.inr (Or.inr (Subtype.ext (by rw [hU_scalar, h]; change _ = su3CenterOmega.1 ^ 2; rw [su3CenterOmega_val, smul_pow, one_pow])))]

/-- Non-simply-connected compact simple rank-2 Lie group `PSU(3) = SU(3) / Z(SU(3))`. -/
abbrev CompactPSU3 := CompactSU 3 ⧸ su3CenterSubgroup
instance instT2SpaceCompactPSU3 : T2Space CompactPSU3 := by have : T3Space CompactPSU3 := @QuotientGroup.instT3Space (CompactSU 3) _ _ _ su3CenterSubgroup _ su3CenterSubgroup_isClosed; infer_instance
instance instMeasurableSpaceCompactPSU3 : MeasurableSpace CompactPSU3 := borel CompactPSU3
instance instBorelSpaceCompactPSU3 : BorelSpace CompactPSU3 := ⟨rfl⟩
/-- Surjective 3-to-1 Lie group quotient homomorphism `SU(3) → PSU(3)`. -/
def su3ToPSU3 : CompactSU 3 →* CompactPSU3 := QuotientGroup.mk' su3CenterSubgroup
lemma continuous_su3ToPSU3 : Continuous su3ToPSU3 := QuotientGroup.continuous_mk
lemma su3ToPSU3_surjective : Function.Surjective su3ToPSU3 := QuotientGroup.mk'_surjective _
lemma su3ToPSU3_ker_iff (U : CompactSU 3) : su3ToPSU3 U = 1 ↔ U = 1 ∨ U = su3CenterOmega ∨ U = su3CenterOmega ^ 2 := QuotientGroup.eq_one_iff U
/-- Normalized bi-invariant Haar probability measure on `CompactPSU3` pushed forward from `SU(3)`. -/
def psu3HaarMeasure : Measure CompactPSU3 := su3HaarMeasure.map su3ToPSU3
instance psu3HaarMeasure_isProbability : IsProbabilityMeasure psu3HaarMeasure := (haar_map_hom _ su3ToPSU3 continuous_su3ToPSU3 su3ToPSU3_surjective).1
instance psu3HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant psu3HaarMeasure := (haar_map_hom _ su3ToPSU3 continuous_su3ToPSU3 su3ToPSU3_surjective).2.1
instance psu3HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant psu3HaarMeasure := (haar_map_hom _ su3ToPSU3 continuous_su3ToPSU3 su3ToPSU3_surjective).2.2.1
instance psu3HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure psu3HaarMeasure := (haar_map_hom _ su3ToPSU3 continuous_su3ToPSU3 su3ToPSU3_surjective).2.2.2
/-- Every normalized Haar probability measure on `CompactPSU3` equals `psu3HaarMeasure`. -/
theorem psu3HaarMeasure_unique (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = psu3HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ psu3HaarMeasure
/-- Intrinsic simple-root maximal torus parameterization of `PSU(3)`, genuinely `2π`-periodic in `(α₁, α₂)`. -/
def psu3RootTorus (α₁ α₂ : ℝ) : CompactPSU3 := su3ToPSU3 (su3Torus ((2 * α₁ + α₂) / 3) ((-α₁ + α₂) / 3))
/-- The `PSU(3)` Weyl denominator `Δ_{PSU(3)}(α₁, α₂) = (e^{iα₁} - 1)(e^{iα₂} - 1)(e^{i(α₁ + α₂)} - 1)`. -/
def psu3WeylDenom (α₁ α₂ : ℝ) : ℂ := (Complex.exp ((α₁ : ℂ) * Complex.I) - 1) * (Complex.exp ((α₂ : ℂ) * Complex.I) - 1) * (Complex.exp (((α₁ + α₂ : ℝ) : ℂ) * Complex.I) - 1)
lemma psu3RootTorus_eq_su3Torus (θ₁ θ₂ : ℝ) : psu3RootTorus (θ₁ - θ₂) (θ₁ + 2 * θ₂) = su3ToPSU3 (su3Torus θ₁ θ₂) := by unfold psu3RootTorus; congr 2 <;> ring
/-- Maximal-torus conjugacy on `PSU(3)`: every `g ∈ PSU(3)` is conjugate to `psu3RootTorus α₁ α₂`. -/
theorem psu3_exists_conj_torus (g : CompactPSU3) : ∃ (h : CompactPSU3) (α₁ α₂ : ℝ), h * g * h⁻¹ = psu3RootTorus α₁ α₂ := by
  obtain ⟨U, rfl⟩ := su3ToPSU3_surjective g; obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  exact ⟨su3ToPSU3 V, θ₁ - θ₂, θ₁ + 2 * θ₂, by rw [← map_inv, ← map_mul, ← map_mul, hV, psu3RootTorus_eq_su3Torus]⟩

private lemma psu3RootTorus_periodic (α₁ α₂ : ℝ) :
    psu3RootTorus (α₁ + 2 * Real.pi) α₂ = psu3RootTorus α₁ α₂ ∧ psu3RootTorus α₁ (α₂ + 2 * Real.pi) = psu3RootTorus α₁ α₂ := by
  have h1 : su3Torus ((2 * (α₁ + 2 * Real.pi) + α₂) / 3) ((-(α₁ + 2 * Real.pi) + α₂) / 3) = su3Torus ((2 * α₁ + α₂) / 3) ((-α₁ + α₂) / 3) * su3CenterOmega ^ 2 := by
    have hshift : su3Torus (4 * Real.pi / 3) (-(2 * Real.pi / 3)) = su3CenterOmega ^ 2 := by
      rw [sq, su3CenterOmega, ← su3Torus_add]
      have hsub (z : ℂ) : Complex.exp (z - 2 * Real.pi * Complex.I) = Complex.exp z := by rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      have hadd (z : ℂ) : Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [su3Torus, su3TorusDiag]
      · congr 1; ring
      · rw [← hadd]; congr 1; ring
      · rw [← hsub]; congr 1; ring
    rw [← hshift, ← su3Torus_add]; congr 1 <;> ring
  have h2 : su3Torus ((2 * α₁ + (α₂ + 2 * Real.pi)) / 3) ((-α₁ + (α₂ + 2 * Real.pi)) / 3) = su3Torus ((2 * α₁ + α₂) / 3) ((-α₁ + α₂) / 3) * su3CenterOmega := by rw [su3CenterOmega, ← su3Torus_add]; congr 1 <;> ring
  exact ⟨by unfold psu3RootTorus; rw [h1, map_mul, (su3ToPSU3_ker_iff _).mpr (Or.inr (Or.inr rfl)), mul_one],
         by unfold psu3RootTorus; rw [h2, map_mul, (su3ToPSU3_ker_iff _).mpr (Or.inr (Or.inl rfl)), mul_one]⟩

private lemma double_periodic_psu3_change {H : ℝ → ℝ → ℂ} (hcont : Continuous fun p : ℝ × ℝ => H p.1 p.2)
    (hper1 : ∀ x y, H (x + 2 * Real.pi) y = H x y) (hper2 : ∀ x y, H x (y + 2 * Real.pi) = H x y) :
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), H (θ₁ - θ₂) (θ₁ + 2 * θ₂) =
      ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), H α₁ α₂ := by
  have hshift1 (θ₂ : ℝ) : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), H (θ₁ - θ₂) (θ₁ + 2 * θ₂) = ∫ α₁ in (0 : ℝ)..(2 * Real.pi), H α₁ (α₁ + 3 * θ₂) := by
    let ψ : ℝ → ℂ := fun α₁ => H α₁ (α₁ + 3 * θ₂)
    have hψ : Function.Periodic ψ (2 * Real.pi) := fun α₁ => by simp only [ψ, show α₁ + 2 * Real.pi + 3 * θ₂ = (α₁ + 3 * θ₂) + 2 * Real.pi by ring, hper1, hper2]
    rw [intervalIntegral.integral_congr (fun θ₁ _ => show H (θ₁ - θ₂) (θ₁ + 2 * θ₂) = ψ (θ₁ + (-θ₂)) by simp only [ψ]; congr 1; ring), integral_periodic_add_right hψ (-θ₂)]
  have hinner2 (α₁ : ℝ) : ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), H α₁ (α₁ + 3 * θ₂) = ∫ α₂ in (0 : ℝ)..(2 * Real.pi), H α₁ α₂ := by
    let h : ℝ → ℂ := fun u => H α₁ (u + α₁)
    have hh_c : Continuous h := hcont.comp (f := fun u => (α₁, u + α₁)) (by fun_prop)
    have hh_p : Function.Periodic h (2 * Real.pi) := fun u => by simp only [h, show u + 2 * Real.pi + α₁ = (u + α₁) + 2 * Real.pi by ring, hper2]
    rw [intervalIntegral.integral_congr (fun θ₂ _ => show H α₁ (α₁ + 3 * θ₂) = h (3 * θ₂) by simp only [h]; congr 1; ring), integral_periodic_three_mul hh_c hh_p]
    exact integral_periodic_add_right (hper2 α₁) α₁
  rw [swap2D (fun θ₁ θ₂ => H (θ₁ - θ₂) (θ₁ + 2 * θ₂)) (hcont.comp (f := fun p : ℝ × ℝ => (p.1 - p.2, p.1 + 2 * p.2)) (by fun_prop))]
  simp_rw [hshift1]
  rw [swap2D (fun θ₂ α₁ => H α₁ (α₁ + 3 * θ₂)) (hcont.comp (f := fun p : ℝ × ℝ => (p.2, p.2 + 3 * p.1)) (by fun_prop))]
  exact intervalIntegral.integral_congr fun α₁ _ => hinner2 α₁

/-- **Exact `PSU(3)` Haar-Measure Weyl Integration Formula in Simple-Root Coordinates on `[0, 2π]²`.** -/
theorem psu3_haar_weyl_integration_formula (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : CompactPSU3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactPSU3, f g ∂μ = ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) *
      ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), f (psu3RootTorus α₁ α₂) * ((‖psu3WeylDenom α₁ α₂‖ ^ 2 : ℝ) : ℂ) := by
  rw [psu3HaarMeasure_unique μ, psu3HaarMeasure, integral_map continuous_su3ToPSU3.measurable.aemeasurable hcont.aestronglyMeasurable,
    su3_haar_weyl_integration_formula su3HaarMeasure (fun U => f (su3ToPSU3 U)) (hcont.comp continuous_su3ToPSU3) (fun g h => by simp [map_mul, map_inv, hclass])]
  unfold su3WeylIntegral; congr 1
  let H : ℝ → ℝ → ℂ := fun α₁ α₂ => f (psu3RootTorus α₁ α₂) * ((‖psu3WeylDenom α₁ α₂‖ ^ 2 : ℝ) : ℂ)
  have hnorm_eq (θ₁ θ₂ : ℝ) : ‖su3WeylDenom θ₁ θ₂‖ ^ 2 = ‖psu3WeylDenom (θ₁ - θ₂) (θ₁ + 2 * θ₂)‖ ^ 2 := by
    have h1 := norm_exp_sub_shift (θ₁ - θ₂) 0 θ₂; have h2 := norm_exp_sub_shift ((θ₁ - θ₂) + (θ₁ + 2 * θ₂)) 0 (-(θ₁ + θ₂)); have h3 := norm_exp_sub_shift (θ₁ + 2 * θ₂) 0 (-(θ₁ + θ₂))
    simp only [sub_add_cancel, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, show (θ₁ - θ₂) + (θ₁ + 2 * θ₂) + -(θ₁ + θ₂) = θ₁ by ring,
      show θ₁ + 2 * θ₂ + -(θ₁ + θ₂) = θ₂ by ring, show Complex.exp (((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I) = Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) by congr 1; push_cast; ring] at h1 h2 h3
    unfold su3WeylDenom psu3WeylDenom su3TorusDiag; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_mul, h1, h2, h3]; ring
  have hH_eq : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f (su3ToPSU3 (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), H (θ₁ - θ₂) (θ₁ + 2 * θ₂) :=
    intervalIntegral.integral_congr fun θ₁ _ => intervalIntegral.integral_congr fun θ₂ _ => by simp only [H, psu3RootTorus_eq_su3Torus, hnorm_eq]
  have hH_cont : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    (hcont.comp (continuous_su3ToPSU3.comp (continuous_su3Torus.comp (f := fun p : ℝ × ℝ => ((2 * p.1 + p.2) / 3, (-p.1 + p.2) / 3)) (by fun_prop)))).mul (by unfold psu3WeylDenom; fun_prop)
  have hper1 (x y : ℝ) : H (x + 2 * Real.pi) y = H x y := by simp only [H, (psu3RootTorus_periodic x y).1, psu3WeylDenom, exp_ofReal_add_two_pi, show x + 2 * Real.pi + y = (x + y) + 2 * Real.pi by ring]
  have hper2 (x y : ℝ) : H x (y + 2 * Real.pi) = H x y := by simp only [H, (psu3RootTorus_periodic x y).2, psu3WeylDenom, exp_ofReal_add_two_pi, show x + (y + 2 * Real.pi) = (x + y) + 2 * Real.pi by ring]
  rw [hH_eq, double_periodic_psu3_change hH_cont hper1 hper2]

/-- Normalization sanity check: the `PSU(3)` Weyl weight integrates to `1` on `[0, 2π]²`. -/
theorem psu3_haar_weyl_norm_one : ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), ((‖psu3WeylDenom α₁ α₂‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have h := psu3_haar_weyl_integration_formula psu3HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-! ### 5. Triality-Zero `PSU(3)` Representations and Haar-Measure Schur Orthogonality -/

/-- Irreducible representation of `PSU(3) = SU(3) / Z(SU(3))` descended from `SL3Harmonic p q` when `3 ∣ (p - q)`. -/
def psu3IrrepGroupRep (p q : ℕ) (h : (3 : ℤ) ∣ (p : ℤ) - q) : CompactPSU3 →* Module.End ℂ (SL3Harmonic p q) :=
  QuotientGroup.lift su3CenterSubgroup (su3GroupHarmonicRep p q) fun x hx => by
    change su3GroupHarmonicRep p q x = 1; have hω : su3GroupHarmonicRep p q su3CenterOmega = 1 := (su3GroupHarmonicRep_center_eq_id_iff p q).mpr h
    rcases hx with rfl | rfl | rfl; exacts [map_one _, hω, by rw [map_pow, hω, one_pow]]
/-- Complex character of the irreducible triality-zero `(p, q)` representation of `PSU(3)`. -/
def psu3Char (p q : ℕ) (h : (3 : ℤ) ∣ (p : ℤ) - q) (g : CompactPSU3) : ℂ := groupChar (psu3IrrepGroupRep p q h) g
lemma psu3Char_su3ToPSU3 {p q : ℕ} (h : (3 : ℤ) ∣ (p : ℤ) - q) (U : CompactSU 3) : psu3Char p q h (su3ToPSU3 U) = groupChar (su3GroupHarmonicRep p q) U := rfl
lemma psu3Char_one {p q : ℕ} (h : (3 : ℤ) ∣ (p : ℤ) - q) : psu3Char p q h 1 = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 2 := by rw [← map_one su3ToPSU3, psu3Char_su3ToPSU3, su3GroupHarmonicRep_char_one]
lemma continuous_psu3Char {p q : ℕ} (h : (3 : ℤ) ∣ (p : ℤ) - q) : Continuous (psu3Char p q h) := continuous_of_comp_compact_surj continuous_su3ToPSU3 su3ToPSU3_surjective <| by simpa only [Function.comp_def, psu3Char_su3ToPSU3] using continuous_su3GroupChar p q
/-- **Haar-Measure Schur Character Orthogonality for `PSU(3)`** (all triality-zero irreps `3 ∣ pᵢ - qᵢ`). -/
theorem psu3_haar_character_orthogonality (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {p₁ q₁ p₂ q₂ : ℕ} (h₁ : (3 : ℤ) ∣ (p₁ : ℤ) - q₁) (h₂ : (3 : ℤ) ∣ (p₂ : ℤ) - q₂) :
    ∫ g : CompactPSU3, psu3Char p₁ q₁ h₁ g * star (psu3Char p₂ q₂ h₂ g) ∂μ = if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0 := by
  rw [psu3HaarMeasure_unique μ, psu3HaarMeasure, integral_map (f := fun g => psu3Char p₁ q₁ h₁ g * star (psu3Char p₂ q₂ h₂ g))
    continuous_su3ToPSU3.measurable.aemeasurable ((continuous_psu3Char h₁).mul (continuous_star.comp (continuous_psu3Char h₂))).aestronglyMeasurable]
  simp_rw [psu3Char_su3ToPSU3]; exact su3_haar_character_orthogonality su3HaarMeasure p₁ q₁ p₂ q₂

/-! ### 6. Concrete Sanity Checks and Master Summary Theorem -/

private lemma u3Char_fund_eq_trace (u : CompactU 3) : u3Char 1 0 1 u = u.1.trace := by obtain ⟨⟨z, g⟩, rfl⟩ := u1Su3ToU3_surjective u; rw [u3Char_u1Su3ToU3 (by norm_num), zpow_one, su3_char_fund_group]; change (z : ℂ) * g.1.trace = ((z : ℂ) • g.1).trace; rw [Matrix.trace_smul, smul_eq_mul]
private lemma u3Char_triv_eq_one (u : CompactU 3) : u3Char 0 0 0 u = 1 := by obtain ⟨⟨z, g⟩, rfl⟩ := u1Su3ToU3_surjective u; rw [u3Char_u1Su3ToU3 (by norm_num), zpow_zero, one_mul, su3_char_triv_group]
private lemma u3Char_det_eq_det (u : CompactU 3) : u3Char 0 0 3 u = u.1.det := by obtain ⟨⟨z, g⟩, rfl⟩ := u1Su3ToU3_surjective u; rw [u3Char_u1Su3ToU3 (by norm_num), su3_char_triv_group, mul_one]; have hgdet : g.1.det = 1 := g.2.2; change (z : ℂ) ^ (3 : ℤ) = ((z : ℂ) • g.1).det; rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one]; norm_cast
/-- Concrete sanity checks for `U(3)` and `PSU(3)` Haar integration and characters. -/
theorem u3_psu3_haar_sanity (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (ν : Measure CompactPSU3) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    (∫ u : CompactU 3, ((‖u.1.trace‖ ^ 2 : ℝ) : ℂ) ∂μ = 1) ∧ (∫ u : CompactU 3, u.1.trace ∂μ = 0) ∧ (∫ u : CompactU 3, u.1.det ∂μ = 0) ∧
    (∫ g : CompactPSU3, ((‖psu3Char 1 1 (by norm_num) g‖ ^ 2 : ℝ) : ℂ) ∂ν = 1) ∧
    (∫ g : CompactPSU3, psu3Char 1 1 (by norm_num) g * star (psu3Char 2 2 (by norm_num) g) ∂ν = 0) ∧
    psu3Char 1 1 (by norm_num) 1 = 8 ∧ psu3Char 3 0 (by norm_num) 1 = 10 ∧ psu3Char 0 3 (by norm_num) 1 = 10 ∧ psu3Char 2 2 (by norm_num) 1 = 27 := by
  refine ⟨by rw [show (fun u : CompactU 3 => ((‖u.1.trace‖ ^ 2 : ℝ) : ℂ)) = fun u => u3Char 1 0 1 u * star (u3Char 1 0 1 u) from funext fun u => by rw [u3Char_fund_eq_trace, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], u3_haar_character_orthogonality μ (by norm_num) (by norm_num)]; simp,
    by rw [show (fun u : CompactU 3 => u.1.trace) = fun u => u3Char 1 0 1 u * star (u3Char 0 0 0 u) from funext fun u => by rw [u3Char_fund_eq_trace, u3Char_triv_eq_one, star_one, mul_one], u3_haar_character_orthogonality μ (by norm_num) (by norm_num)]; simp,
    by rw [show (fun u : CompactU 3 => u.1.det) = fun u => u3Char 0 0 3 u * star (u3Char 0 0 0 u) from funext fun u => by rw [u3Char_det_eq_det, u3Char_triv_eq_one, star_one, mul_one], u3_haar_character_orthogonality μ (by norm_num) (by norm_num)]; simp,
    by rw [show (fun g : CompactPSU3 => ((‖psu3Char 1 1 (by norm_num) g‖ ^ 2 : ℝ) : ℂ)) = fun g => psu3Char 1 1 (by norm_num) g * star (psu3Char 1 1 (by norm_num) g) from funext fun g => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], psu3_haar_character_orthogonality ν (by norm_num) (by norm_num)]; simp,
    by rw [psu3_haar_character_orthogonality ν (by norm_num) (by norm_num)]; simp,
    by rw [psu3Char_one]; norm_num, by rw [psu3Char_one]; norm_num, by rw [psu3Char_one]; norm_num, by rw [psu3Char_one]; norm_num⟩

/-- Master summary theorem bundling Haar measures, uniqueness, maximal-torus conjugacy, exact Weyl integration,
normalization checks, and Schur character orthogonality for rank-3 `U(3)` and adjoint `PSU(3)`. -/
theorem compact_u3_psu3_haar_weyl_master :
    (Measure.IsHaarMeasure u3HaarMeasure ∧ Measure.IsMulRightInvariant u3HaarMeasure ∧ IsProbabilityMeasure u3HaarMeasure ∧
      (∀ (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = u3HaarMeasure) ∧
      (∀ u : CompactU 3, ∃ (h : CompactU 3) (φ₁ φ₂ φ₃ : ℝ), h * u * h⁻¹ = u3Torus φ₁ φ₂ φ₃) ∧
      (∀ (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactU 3 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ u : CompactU 3, f u ∂μ = ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 3)) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₃ in (0 : ℝ)..(2 * Real.pi), f (u3Torus φ₁ φ₂ φ₃) * ((‖u3WeylDenom φ₁ φ₂ φ₃‖ ^ 2 : ℝ) : ℂ)) ∧
      (((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 3)) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ₃ in (0 : ℝ)..(2 * Real.pi), ((‖u3WeylDenom φ₁ φ₂ φ₃‖ ^ 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure (CompactU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (p₁ q₁ p₂ q₂ : ℕ) (k₁ k₂ : ℤ),
        (3 : ℤ) ∣ k₁ - ((p₁ : ℤ) - q₁) → (3 : ℤ) ∣ k₂ - ((p₂ : ℤ) - q₂) →
        ∫ u : CompactU 3, u3Char p₁ q₁ k₁ u * star (u3Char p₂ q₂ k₂ u) ∂μ = if p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ then 1 else 0)) ∧
    (su3CenterSubgroup = Subgroup.center (CompactSU 3) ∧ Measure.IsHaarMeasure psu3HaarMeasure ∧
      Measure.IsMulRightInvariant psu3HaarMeasure ∧ IsProbabilityMeasure psu3HaarMeasure ∧
      (∀ (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = psu3HaarMeasure) ∧
      (∀ g : CompactPSU3, ∃ (h : CompactPSU3) (α₁ α₂ : ℝ), h * g * h⁻¹ = psu3RootTorus α₁ α₂) ∧
      (∀ (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactPSU3 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ g : CompactPSU3, f g ∂μ = ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ α₁ in (0 : ℝ)..(2 * Real.pi),
          ∫ α₂ in (0 : ℝ)..(2 * Real.pi), f (psu3RootTorus α₁ α₂) * ((‖psu3WeylDenom α₁ α₂‖ ^ 2 : ℝ) : ℂ)) ∧
      (((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi),
        ((‖psu3WeylDenom α₁ α₂‖ ^ 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure CompactPSU3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (p₁ q₁ p₂ q₂ : ℕ)
        (h₁ : (3 : ℤ) ∣ (p₁ : ℤ) - q₁) (h₂ : (3 : ℤ) ∣ (p₂ : ℤ) - q₂),
        ∫ g : CompactPSU3, psu3Char p₁ q₁ h₁ g * star (psu3Char p₂ q₂ h₂ g) ∂μ = if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0)) :=
  ⟨⟨u3HaarMeasure_isHaarMeasure, u3HaarMeasure_isMulRightInvariant, u3HaarMeasure_isProbability, fun μ _ _ => u3HaarMeasure_unique μ, u3_exists_conj_torus,
      fun μ _ _ f hc hcl => u3_haar_weyl_integration_formula μ f hc hcl, u3_haar_weyl_norm_one, fun μ _ _ _ _ _ _ _ _ hk₁ hk₂ => u3_haar_character_orthogonality μ hk₁ hk₂⟩,
   ⟨su3CenterSubgroup_eq_center, psu3HaarMeasure_isHaarMeasure, psu3HaarMeasure_isMulRightInvariant, psu3HaarMeasure_isProbability, fun μ _ _ => psu3HaarMeasure_unique μ, psu3_exists_conj_torus,
      fun μ _ _ f hc hcl => psu3_haar_weyl_integration_formula μ f hc hcl, psu3_haar_weyl_norm_one, fun μ _ _ _ _ _ _ h₁ h₂ => psu3_haar_character_orthogonality μ h₁ h₂⟩⟩

end
end EverythingIsALie.CompactLie