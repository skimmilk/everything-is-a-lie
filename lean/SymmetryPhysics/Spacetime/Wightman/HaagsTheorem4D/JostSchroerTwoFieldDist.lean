/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.JostSchroerKG
import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.EqualTimeField4D

/-!
# 4D Jost–Schroer 2-Field Kernel Distribution and Mass-Shell Kinematics

Supporting analytical infrastructure for the 4D Jost–Schroer vacuum-projection step:

1. **Translation-Invariant Vacuum Uniqueness (`HasUniqueTranslationVacuum`,
   `hasUniqueTranslationVacuum_of_spatial`).**
2. **Mass-Shell Kinematic Rigidity (`eq_zero_of_neg_pos_shell_add_mem_cone`):**
   If `p ∈ H_m⁻` (`p² = m², p₀ < 0`) and `q ∈ H_m⁺` (`q² = m², q₀ > 0`), then
   `p + q ∈ ClosedForwardCone` forces `p + q = 0`.
3. **2-Field Kernel Distribution (`twoFieldDist`, `twoFieldDistHat`):**
   Constructed via `schwartzKernelDist` for `(f₁, f₂) ↦ ⟪v, φ(f₁) φ(f₂) Ω⟫_ℂ` (`v : F.domain`),
   together with:
   - Klein–Gordon annihilation in both momentum slots (`twoFieldDistHat_mul_kg`),
   - Total-momentum forward-cone support (`twoFieldDistHat_eq_zero_of_totalMom_vanish`),
   - Smooth radial annulus cutoffs (`annulusBumpSchwartz`) avoiding the origin.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Translation-Invariant Vacuum Uniqueness and Mass-Shell Kinematics -/

/-- Full 4D spacetime-translation vacuum uniqueness: every vector invariant under all
4D translations `poincareTrans a` is a scalar multiple of `F.Ω`. -/
def HasUniqueTranslationVacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ ψ : H, (∀ a : Momentum, F.U (poincareTrans a) ψ = ψ) → ∃ c : ℂ, ψ = c • F.Ω

lemma hasUniqueTranslationVacuum_of_spatial {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D ρ H} (h : HasUniqueSpatialTranslationVacuum F) :
    HasUniqueTranslationVacuum F :=
  fun ψ hψ => h ψ fun a => hψ (embedT0 a)

/-- Mass-shell kinematic rigidity: if `p ∈ H_m⁻` (`p² = m², p₀ < 0`) and `q ∈ H_m⁺`
(`q² = m², q₀ > 0`), then `p + q ∈ ClosedForwardCone` forces `p + q = 0`. -/
lemma eq_zero_of_neg_pos_shell_add_mem_cone {m : ℝ} (hm : 0 < m) {p q : Momentum}
    (hp_sq : minkNormSq p = m ^ 2) (hp0 : p 0 < 0)
    (hq_sq : minkNormSq q = m ^ 2) (hq0 : 0 < q 0)
    (hcone : (p + q) ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    p + q = 0 := by
  have hp_e : p 0 ^ 2 = m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by rw [minkNormSq_eq] at hp_sq; linarith
  have hq_e : q 0 ^ 2 = m ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by rw [minkNormSq_eq] at hq_sq; linarith
  have hlag : (-p 0 * q 0) ^ 2 - (m ^ 2 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)) ^ 2 =
      m ^ 2 * ((p 1 + q 1) ^ 2 + (p 2 + q 2) ^ 2 + (p 3 + q 3) ^ 2) +
        (p 1 * q 2 - p 2 * q 1) ^ 2 + (p 1 * q 3 - p 3 * q 1) ^ 2 +
        (p 2 * q 3 - p 3 * q 2) ^ 2 := by
    have hmul : (-p 0 * q 0) ^ 2 =
        (m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (m ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
      rw [← hp_e, ← hq_e]; ring
    rw [hmul]; ring
  have hadd_nn : 0 ≤ minkNormSq (p + q) := by
    have := hcone.2; rwa [minkNormSq_eq, ← minkowskiQuad]
  have hdot : -p 0 * q 0 ≤ m ^ 2 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
    rw [minkNormSq_eq] at hadd_nn; simp only [Pi.add_apply] at hadd_nn; linarith
  have hprod_pos : 0 < -p 0 * q 0 := mul_pos (neg_pos.mpr hp0) hq0
  have hsq_le : (-p 0 * q 0) ^ 2 ≤ (m ^ 2 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)) ^ 2 := by nlinarith
  have hspatial : m ^ 2 * ((p 1 + q 1) ^ 2 + (p 2 + q 2) ^ 2 + (p 3 + q 3) ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (p 1 * q 2 - p 2 * q 1), sq_nonneg (p 1 * q 3 - p 3 * q 1),
      sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hsum0 : (p 1 + q 1) ^ 2 + (p 2 + q 2) ^ 2 + (p 3 + q 3) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hspatial (pow_pos hm 2)) (by positivity)
  have h1 : p 1 + q 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 2 + q 2), sq_nonneg (p 3 + q 3)]) (sq_nonneg _))
  have h2 : p 2 + q 2 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 1 + q 1), sq_nonneg (p 3 + q 3)]) (sq_nonneg _))
  have h3 : p 3 + q 3 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 1 + q 1), sq_nonneg (p 2 + q 2)]) (sq_nonneg _))
  have h0sq : p 0 ^ 2 = q 0 ^ 2 := by
    rw [hp_e, hq_e, show p 1 = -q 1 by linarith, show p 2 = -q 2 by linarith, show p 3 = -q 3 by linarith]; ring
  have h0 : p 0 + q 0 = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with h | h <;> linarith
  funext μ; fin_cases μ <;> simp [h0, h1, h2, h3]

/-! ### Section 2: 2-Field Kernel Distribution, KG Annihilation, and Total-Momentum Support -/

/-- Total-momentum change of variables `![p, q] ↦ ![p + q, q]` on `Fin 2 → Momentum`. -/
def totalMomEquiv : (Fin 2 → Momentum) ≃L[ℝ] (Fin 2 → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun pq => ![pq 0 + pq 1, pq 1]
      invFun := fun Pq => ![Pq 0 - Pq 1, Pq 1]
      map_add' := fun x y => by
        funext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]; abel
      map_smul' := fun r x => by
        funext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add]
      left_inv := fun pq => by funext i; fin_cases i <;> simp
      right_inv := fun Pq => by funext i; fin_cases i <;> simp }

@[simp] lemma totalMomEquiv_apply (pq : Fin 2 → Momentum) :
    totalMomEquiv pq = ![pq 0 + pq 1, pq 1] := rfl

@[simp] lemma totalMomEquiv_symm_apply (Pq : Fin 2 → Momentum) :
    totalMomEquiv.symm Pq = ![Pq 0 - Pq 1, Pq 1] := rfl

lemma hasTemperateGrowth_kgMult (m : ℝ) (k : Fin 2) :
    Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq k) : ℝ) : ℂ)) := by
  have hcoord (μ : Fin 4) : Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => pq k μ ^ 2) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Momentum) k)).hasTemperateGrowth).pow 2
  have hmink : Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => minkNormSq (pq k)) := by
    rw [show (fun pq : Fin 2 → Momentum => minkNormSq (pq k)) =
      fun pq => pq k 0 ^ 2 - pq k 1 ^ 2 - pq k 2 ^ 2 - pq k 3 ^ 2 from funext fun pq => minkNormSq_eq (pq k)]
    exact (((hcoord 0).sub (hcoord 1)).sub (hcoord 2)).sub (hcoord 3)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const (m ^ 2)).sub hmink)

lemma apply_modulate_poly_bound {m : ℕ} (S : SchwartzConfig m →L[ℂ] ℂ) (B : SchwartzConfig m) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ ξ : Fin m → Momentum, ‖S (modulateSchwartz B ξ)‖ ≤ C * (1 + ‖ξ‖) ^ N := by
  obtain ⟨s, C_S, -, hS_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp S.toLinearMap) (continuous_norm.comp S.continuous)
  have hS_sum (χ : SchwartzConfig m) : ‖S χ‖ ≤ (C_S : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 χ := by
    refine (hS_bd χ).trans (mul_le_mul_of_nonneg_left ?_ C_S.coe_nonneg)
    clear hS_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  let N : ℕ := s.sup Prod.snd
  choose Bkn hBkn_nn hBkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le B kn.1 kn.2
  refine ⟨(C_S : ℝ) * ∑ kn ∈ s, Bkn kn, N, mul_nonneg C_S.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn),
    fun ξ => (hS_sum _).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn hkn => (hBkn kn ξ).trans ?_) C_S.coe_nonneg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg ξ])
    (Finset.le_sup (f := Prod.snd) hkn)) (hBkn_nn kn)

section TwoFieldDist
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (F : StandardWightmanField4D scalarSpinorRep H)

/-- Bilinear functional `![f₁, f₂] ↦ ⟪(v : H), φ(f₁) φ(f₂) Ω⟫_ℂ` for `v : F.domain`. -/
def twoFieldBilinear (v : F.domain) : MultilinearMap ℂ (fun _ : Fin 2 => TestFn4D) ℂ :=
  (innerSL ℂ (v : H)).toLinearMap.compMultilinearMap
    (evalPureStarWordMLM F.toPureWightmanField4D (fun _ : Fin 2 => false) (fun _ => 0))

lemma twoFieldBilinear_apply (v : F.domain) (f : Fin 2 → TestFn4D) :
    twoFieldBilinear F v f =
      ⟪(v : H), (F.field 0 (f 0) (F.field 0 (f 1) ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := rfl

lemma twoFieldBilinear_sep_cont (v : F.domain) (k : Fin 2) (f : Fin 2 → TestFn4D) :
    Continuous fun g : TestFn4D => twoFieldBilinear F v (Function.update f k g) := by
  fin_cases k
  · have heq : (fun g : TestFn4D => twoFieldBilinear F v (Function.update f ⟨0, by decide⟩ g)) =
        fun g => ⟪(v : H), (F.field 0 g (F.field 0 (f 1) ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := by
      funext g; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]; simp [twoFieldBilinear_apply]
    simpa only [heq] using F.field_weak_continuous 0 v (F.field 0 (f 1) ⟨F.Ω, F.Ω_mem_domain⟩)
  · have heq : (fun g : TestFn4D => twoFieldBilinear F v (Function.update f ⟨1, by decide⟩ g)) =
        fun g => ⟪(F.fieldAdj 0 (conjTestFn (f 0)) v : H), (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
      funext g; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      simp only [twoFieldBilinear_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [← inner_conj_symm, F.field_adj_inner 0 (f 0), inner_conj_symm]
    simpa only [heq] using F.field_weak_continuous 0 (F.fieldAdj 0 (conjTestFn (f 0)) v) ⟨F.Ω, F.Ω_mem_domain⟩

/-- 2-field tempered distribution `twoFieldDist F v : SchwartzConfig 2 →L[ℂ] ℂ`. -/
def twoFieldDist (v : F.domain) : SchwartzConfig 2 →L[ℂ] ℂ :=
  schwartzKernelDist (twoFieldBilinear F v) (twoFieldBilinear_sep_cont F v)

lemma twoFieldDist_prodSchwartz (v : F.domain) (f₀ f₁ : TestFn4D) :
    twoFieldDist F v (prodSchwartz ![f₀, f₁]) =
      ⟪(v : H), (F.field 0 f₀ (F.field 0 f₁ ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ :=
  schwartzKernelDist_prodSchwartz (twoFieldBilinear F v) (twoFieldBilinear_sep_cont F v) ![f₀, f₁]

/-- Momentum-space 2-field distribution `twoFieldDistHat F v = twoFieldDist F v ∘ F₂⁻¹`. -/
def twoFieldDistHat (v : F.domain) : SchwartzConfig 2 →L[ℂ] ℂ :=
  (twoFieldDist F v).comp (nPointMinkFourierPosCLE 2).symm.toContinuousLinearMap

lemma twoFieldDistHat_apply (v : F.domain) (Ψ : SchwartzConfig 2) :
    twoFieldDistHat F v Ψ = twoFieldDist F v ((nPointMinkFourierPosCLE 2).symm Ψ) := rfl

lemma twoFieldDistHat_mul_kg {m : ℝ} (hm : 0 < m)
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (v : F.domain) (k : Fin 2) (Ψ : SchwartzConfig 2) :
    twoFieldDistHat F v (SchwartzMap.smulLeftCLM ℂ
      (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq k) : ℝ) : ℂ)) Ψ) = 0 := by
  let M : SchwartzConfig 2 →L[ℂ] SchwartzConfig 2 :=
    (nPointMinkFourierPosCLE 2).symm.toContinuousLinearMap.comp
      ((SchwartzMap.smulLeftCLM ℂ
        (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq k) : ℝ) : ℂ))).comp
        (nPointMinkFourierPosCLE 2).toContinuousLinearMap)
  have hzero : (twoFieldDist F v).comp M = 0 := by
    refine temperedDist_ext_prodSchwartz fun f => ?_
    have hM_prod : M (prodSchwartz f) = prodSchwartz (Function.update f k (kgSchwartz m (f k))) := by
      apply (nPointMinkFourierPosCLE 2).injective; ext pq
      change (nPointMinkFourierPosCLE 2 ((nPointMinkFourierPosCLE 2).symm
        (SchwartzMap.smulLeftCLM ℂ (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq k) : ℝ) : ℂ))
          (nPointMinkFourierPosCLE 2 (prodSchwartz f))))) pq = _
      rw [ContinuousLinearEquiv.apply_symm_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kgMult m k), smul_eq_mul,
        nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz,
        nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]
      fin_cases k
      · simp only [Fin.prod_univ_two, Fin.zero_eta, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          minkFourierPos_eq_fourier4D, fourier4D_kgSchwartz]; ring
      · simp only [Fin.prod_univ_two, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          minkFourierPos_eq_fourier4D, fourier4D_kgSchwartz]; ring
    change twoFieldDist F v (M (prodSchwartz f)) = 0
    rw [hM_prod]
    have hprod_eq : prodSchwartz (Function.update f k (kgSchwartz m (f k))) =
        prodSchwartz ![Function.update f k (kgSchwartz m (f k)) 0,
          Function.update f k (kgSchwartz m (f k)) 1] := by
      congr 1; funext i; fin_cases i <;> rfl
    rw [hprod_eq, twoFieldDist_prodSchwartz]
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [jost_schroer_kg_domain hm hHerm hloc hW2 (f 0)]; simp
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [jost_schroer_kg_domain hm hHerm hloc hW2 (f 1)]; simp
  have hval := congr_arg (fun T : SchwartzConfig 2 →L[ℂ] ℂ => T ((nPointMinkFourierPosCLE 2).symm Ψ)) hzero
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply, M,
    ContinuousLinearEquiv.apply_symm_apply] at hval
  rw [twoFieldDistHat_apply]; exact hval

lemma twoFieldDistHat_modulate_prod (v : F.domain) (f₀ f₁ : TestFn4D) (a b : Momentum) :
    twoFieldDistHat F v (schwartzCompCLE totalMomEquiv
      (modulateSchwartz (schwartzCompCLE totalMomEquiv.symm
        (nPointMinkFourierPosCLE 2 (prodSchwartz ![f₀, f₁]))) ![a, b])) =
      ⟪(v : H), F.U (poincareTrans a)
        (F.field 0 f₀ (F.field 0 (poincareTestAct (poincareTrans b) f₁) ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := by
  have hmod : schwartzCompCLE totalMomEquiv
      (modulateSchwartz (schwartzCompCLE totalMomEquiv.symm
        (nPointMinkFourierPosCLE 2 (prodSchwartz ![f₀, f₁]))) ![a, b]) =
      nPointMinkFourierPosCLE 2 (prodSchwartz ![poincareTestAct (poincareTrans a) f₀,
        poincareTestAct (poincareTrans (a + b)) f₁]) := by
    ext pq
    rw [schwartzCompCLE_apply, modulateSchwartz_apply, schwartzCompCLE_apply,
      ContinuousLinearEquiv.symm_apply_apply, totalMomEquiv_apply,
      nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz,
      nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      minkFourierPos_eq_fourier4D, ← minkF1_apply, minkF1_poincareTrans]
    have hphase : phaseCLM (ofRealConfig ![a, b]) ![pq 0 + pq 1, pq 1] =
        I * (minkDot a (pq 0) : ℂ) + I * (minkDot (a + b) (pq 1) : ℂ) := by
      change I * ∑ k : Fin 2, minkowskiBilinC (ofRealVec ((![pq 0 + pq 1, pq 1] : Fin 2 → Momentum) k))
          (ofRealVec ((![a, b] : Fin 2 → Momentum) k)) = _
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, minkowskiBilinC, ofRealVec, minkDot,
        Pi.add_apply]
      push_cast; ring
    rw [hphase, Complex.exp_add]; ring
  rw [twoFieldDistHat_apply, hmod, ContinuousLinearEquiv.symm_apply_apply, twoFieldDist_prodSchwartz]
  have htr1 : domTrans F.toPureWightmanField4D a
      (F.field 0 f₀ (F.field 0 (poincareTestAct (poincareTrans b) f₁) ⟨F.Ω, F.Ω_mem_domain⟩)) =
      F.field 0 (poincareTestAct (poincareTrans a) f₀)
        (domTrans F.toPureWightmanField4D a
          (F.field 0 (poincareTestAct (poincareTrans b) f₁) ⟨F.Ω, F.Ω_mem_domain⟩)) := by
    apply Subtype.ext
    change F.U (poincareTrans a) (F.field 0 f₀ _ : H) = _
    rw [F.poincare_covariant (poincareTrans a) 0 f₀]
    simp [poincareTrans, scalarSpinorRep, domTrans]
  have htr2 : domTrans F.toPureWightmanField4D a
      (F.field 0 (poincareTestAct (poincareTrans b) f₁) ⟨F.Ω, F.Ω_mem_domain⟩) =
      F.field 0 (poincareTestAct (poincareTrans (a + b)) f₁) ⟨F.Ω, F.Ω_mem_domain⟩ := by
    apply Subtype.ext
    change F.U (poincareTrans a) (F.field 0 (poincareTestAct (poincareTrans b) f₁) _ : H) = _
    rw [F.poincare_covariant (poincareTrans a) 0 (poincareTestAct (poincareTrans b) f₁)]
    have hΩ : (⟨F.U (poincareTrans a) F.Ω, F.domain_poincare_inv (poincareTrans a) F.Ω_mem_domain⟩ : F.domain) =
        ⟨F.Ω, F.Ω_mem_domain⟩ := Subtype.ext (F.Ω_inv (poincareTrans a))
    have hact : poincareTestAct (poincareTrans a) (poincareTestAct (poincareTrans b) f₁) =
        poincareTestAct (poincareTrans (a + b)) f₁ := by
      ext x; simp [poincareTestAct_apply, poincareTrans, sl2Act_one, sub_sub]
    have hrot : scalarSpinorRep.toRealRep (poincareTrans a).rot⁻¹ 0 0 = 1 := rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrot, one_smul]
    rw [hΩ, hact]
  have hcov : F.U (poincareTrans a)
      (F.field 0 f₀ (F.field 0 (poincareTestAct (poincareTrans b) f₁) ⟨F.Ω, F.Ω_mem_domain⟩) : H) =
      (F.field 0 (poincareTestAct (poincareTrans a) f₀)
        (F.field 0 (poincareTestAct (poincareTrans (a + b)) f₁) ⟨F.Ω, F.Ω_mem_domain⟩) : H) :=
    congr_arg Subtype.val (htr1.trans (by rw [htr2]))
  rw [hcov]

/-- Total-momentum forward-cone support of `twoFieldDistHat F v`: any compactly supported
`Φ : SchwartzConfig 2` vanishing whenever `pq 0 + pq 1 ∈ ClosedForwardCone` is annihilated by
`twoFieldDistHat F v`. -/
theorem twoFieldDistHat_eq_zero_of_totalMom_vanish (v : F.domain)
    {Φ : SchwartzConfig 2} (hΦ_comp : HasCompactSupport (⇑Φ))
    (hΦ_van : ∀ pq : Fin 2 → Momentum, pq 0 + pq 1 ∈ Spacetime.WightmanTube.ClosedForwardCone → Φ pq = 0) :
    twoFieldDistHat F v Φ = 0 := by
  let S_hat : SchwartzConfig 2 →L[ℂ] ℂ :=
    (twoFieldDistHat F v).comp (schwartzCompCLE totalMomEquiv).toContinuousLinearMap
  let η : SchwartzConfig 2 := schwartzCompCLE totalMomEquiv.symm Φ
  have hη_comp : HasCompactSupport (⇑η) := hΦ_comp.comp_homeomorph totalMomEquiv.symm.toHomeomorph
  have hη_van : ∀ Pq : Fin 2 → Momentum, Pq 0 ∈ Spacetime.WightmanTube.ClosedForwardCone → η Pq = 0 := by
    intro Pq hPq; change Φ ![Pq 0 - Pq 1, Pq 1] = 0
    exact hΦ_van ![Pq 0 - Pq 1, Pq 1] (by simpa using hPq)
  let B₀ : SchwartzConfig 2 :=
    schwartzCompCLE totalMomEquiv.symm (nPointMinkFourierPosCLE 2 (prodSchwartz ![gaussChi0, gaussChi0]))
  have hB₀_ne : ∀ Pq : Fin 2 → Momentum, B₀ Pq ≠ 0 := fun Pq => by
    change nPointMinkFourierPosCLE 2 (prodSchwartz ![gaussChi0, gaussChi0]) ![Pq 0 - Pq 1, Pq 1] ≠ 0
    rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz, Fin.prod_univ_two]
    exact mul_ne_zero (norm_ne_zero_iff.mp (norm_minkFourierPos_gaussChi0_pos _).ne')
      (norm_ne_zero_iff.mp (norm_minkFourierPos_gaussChi0_pos _).ne')
  let ψ : SchwartzConfig 2 := divCompactSchwartzOnSupport η hη_comp (⇑B₀) (B₀.smooth ⊤) fun p _ => hB₀_ne p
  have hψ_mul : SchwartzMap.smulLeftCLM ℂ (⇑ψ) B₀ = η := by
    ext Pq; rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul, mul_comm]
    exact mul_divCompactSchwartzOnSupport η hη_comp (⇑B₀) (B₀.smooth ⊤) (fun p _ => hB₀_ne p) Pq
  have hψ_van : ∀ Pq : Fin 2 → Momentum, Pq 0 ∈ Spacetime.WightmanTube.ClosedForwardCone → ψ Pq = 0 :=
    fun Pq hPq => by change η Pq / B₀ Pq = 0; rw [hη_van Pq hPq, zero_div]
  have hΦ_eq : twoFieldDistHat F v Φ = S_hat η := by
    simp only [S_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, η]
    congr 1; ext pq; rw [schwartzCompCLE_apply, schwartzCompCLE_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hΦ_eq, ← hψ_mul]
  set φ : SchwartzConfig 2 := (nPointMinkFourierPosCLE 2).symm ψ
  rw [← ContinuousLinearEquiv.apply_symm_apply (nPointMinkFourierPosCLE 2) ψ,
    ← integral_schwartz_mul_apply_modulateSchwartz S_hat B₀ φ]
  obtain ⟨C, N, hC_nn, hC_bd⟩ := apply_modulate_poly_bound S_hat B₀
  have hF_int : Integrable (fun ab : Fin 2 → Momentum => φ ab * S_hat (modulateSchwartz B₀ ab)) volume := by
    have h1 : Integrable (fun ab : Fin 2 → Momentum =>
        (C * (2 : ℝ) ^ N) * (‖φ ab‖ + ‖ab‖ ^ N * ‖φ ab‖)) volume :=
      ((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ N)).const_mul _
    refine h1.mono' (φ.continuous.mul (continuous_apply_modulateSchwartz S_hat B₀)).aestronglyMeasurable
      (ae_of_all _ fun ab => ?_)
    rw [norm_mul]
    have h2 : (1 + ‖ab‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖ab‖ ^ N) := by
      rcases le_total 1 ‖ab‖ with h | h
      · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ab‖ ≤ 2 * ‖ab‖) N).trans_eq (mul_pow 2 _ N)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
      · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ab‖ ≤ 2) N
        nlinarith [pow_nonneg (norm_nonneg ab) N, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
    calc ‖φ ab‖ * ‖S_hat (modulateSchwartz B₀ ab)‖
        ≤ ‖φ ab‖ * (C * (1 + ‖ab‖) ^ N) := mul_le_mul_of_nonneg_left (hC_bd ab) (norm_nonneg _)
      _ ≤ ‖φ ab‖ * (C * ((2 : ℝ) ^ N * (1 + ‖ab‖ ^ N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC_nn) (norm_nonneg _)
      _ = (C * (2 : ℝ) ^ N) * (‖φ ab‖ + ‖ab‖ ^ N * ‖φ ab‖) := by ring
  let e : (Fin 2 → Momentum) ≃ᵐ Momentum × (Fin 1 → Momentum) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Momentum) 0
  have hmp : MeasurePreserving e.symm
      ((volume : Measure Momentum).prod (volume : Measure (Fin 1 → Momentum)))
      (volume : Measure (Fin 2 → Momentum)) := by
    rw [volume_pi, volume_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure Momentum)) 0).symm
  have hprod_int : Integrable (fun z : Momentum × (Fin 1 → Momentum) =>
      φ (e.symm z) * S_hat (modulateSchwartz B₀ (e.symm z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  rw [← hmp.integral_comp' (g := fun ab => φ ab * S_hat (modulateSchwartz B₀ ab)),
    MeasureTheory.integral_prod_symm _ hprod_int]
  refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
  let x₀ : Fin 2 → Momentum := e.symm (0, r)
  have hupd (u : Momentum) : e.symm (u, r) = ![u, r 0] := by
    funext i; fin_cases i <;> simp [e]
  have hvan_slice : ∀ q ∈ Spacetime.WightmanTube.ClosedForwardCone,
      minkFourierPos (sliceSchwartz 0 x₀ φ) q = 0 :=
    fun q hq => minkFourierPos_slice_nPointMinkFourierInv_eq_zero 0 ψ x₀ q (fun Pq hPq => hψ_van Pq (hPq ▸ hq))
  have hslice_eq (u : Momentum) : φ (e.symm (u, r)) = sliceSchwartz 0 x₀ φ u := by
    change φ (e.symm (u, r)) = φ (Function.update x₀ 0 u)
    congr 1; funext i; fin_cases i <;> simp [e, x₀]
  have hmod_eq (u : Momentum) : S_hat (modulateSchwartz B₀ (e.symm (u, r))) =
      ⟪(v : H), F.U (poincareTrans u)
        (F.field 0 gaussChi0 (F.field 0 (poincareTestAct (poincareTrans (r 0)) gaussChi0)
          ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := by
    rw [hupd u]; exact twoFieldDistHat_modulate_prod F v gaussChi0 gaussChi0 u (r 0)
  change ∫ u : Momentum, φ (e.symm (u, r)) * S_hat (modulateSchwartz B₀ (e.symm (u, r))) = 0
  simp_rw [hslice_eq, hmod_eq]
  exact snag_integral_inner_eq_zero F.U F.U_trans_cont F.spectral_condition (v : H) _ hvan_slice

end TwoFieldDist

/-! ### Section 3: Smooth Radial Annulus Cutoffs Avoiding the Origin -/

private def annulusBump (n : ℕ) (p : Momentum) : ℂ :=
  let R : ℝ := (n : ℝ) + 1
  let s : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2
  ((Real.smoothTransition (2 * R ^ 2 * s - 1) * Real.smoothTransition (2 - s / R ^ 2) : ℝ) : ℂ)

private lemma hasCompactSupport_annulusBump (n : ℕ) : HasCompactSupport (annulusBump n) :=
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (2 * R)) fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
    have hsq_le : ‖p‖ ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
      have hμ (μ : Fin 4) : ‖p μ‖ ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs] <;>
          nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      have hle : ‖p‖ ≤ Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => Real.le_sqrt_of_sq_le (hμ μ)
      calc ‖p‖ ^ 2 ≤ (Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg p) hle 2
        _ = _ := Real.sq_sqrt (by positivity)
    have hge2 : 2 ≤ (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / R ^ 2 :=
      (le_div_iff₀ (pow_pos hR_pos 2)).mpr (by nlinarith [norm_nonneg p])
    exact hp (by
      unfold annulusBump; dsimp only [R]
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / R ^ 2) (by linarith)]
      simp)

/-- Compactly supported smooth nonnegative real radial bump equal to `1` on the annulus
`((n + 1)²)⁻¹ ≤ ‖p‖₂² ≤ (n + 1)²` and vanishing identically in a neighborhood of `0`. -/
def annulusBumpSchwartz (n : ℕ) : TestFn4D :=
  let R : ℝ := (n : ℝ) + 1
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
    have hsq (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => p μ ^ 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
    exact (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (annulusBump n) :=
    Complex.ofRealCLM.contDiff.comp
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_const.mul hs_cd).sub contDiff_const)).mul
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          (contDiff_const.sub (hs_cd.div_const (R ^ 2)))))
  HasCompactSupport.toSchwartzMap (hasCompactSupport_annulusBump n) hcd

lemma hasCompactSupport_annulusBumpSchwartz (n : ℕ) :
    HasCompactSupport (⇑(annulusBumpSchwartz n)) :=
  hasCompactSupport_annulusBump n

lemma zero_notMem_tsupport_annulusBumpSchwartz (n : ℕ) :
    (0 : Momentum) ∉ tsupport (⇑(annulusBumpSchwartz n)) := by
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  rw [notMem_tsupport_iff_eventuallyEq]
  refine Filter.eventually_of_mem
    ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : Momentum)‖ < (4 * R)⁻¹ by rw [norm_zero]; positivity)) fun p (hp : ‖p‖ < (4 * R)⁻¹) => ?_
  have hμ (μ : Fin 4) : p μ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs (p μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p μ) 2
  have hs_le : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 4 * ‖p‖ ^ 2 := by linarith [hμ 0, hμ 1, hμ 2, hμ 3]
  have hR_mul : 4 * R * ‖p‖ < 1 := by
    have := mul_lt_mul_of_pos_left hp (show (0 : ℝ) < 4 * R by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hR_sq : (4 * R * ‖p‖) ^ 2 < 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 * R by positivity) (norm_nonneg p)]
  have hsmall : 2 * R ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) - 1 ≤ 0 := by
    nlinarith [hs_le, hR_sq, sq_nonneg R]
  change annulusBump n p = 0
  unfold annulusBump; dsimp only [R]; rw [Real.smoothTransition.zero_of_nonpos hsmall]; simp

lemma annulusBump_re_nonneg (n : ℕ) (p : Momentum) : 0 ≤ (annulusBumpSchwartz n p).re :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma annulusBump_eq_one_on_shell (n : ℕ) {p : Momentum}
    (hlo : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)
    (hhi : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ ((n : ℝ) + 1) ^ 2) :
    annulusBumpSchwartz n p = 1 := by
  let R : ℝ := (n : ℝ) + 1
  have hR2 : 0 < R ^ 2 := by positivity
  have h1 : 1 ≤ 2 * R ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) - 1 := by
    have := mul_le_mul_of_nonneg_left hlo hR2.le
    rw [mul_inv_cancel₀ hR2.ne'] at this; linarith
  have h2 : 1 ≤ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / R ^ 2 := by
    have := (div_le_one hR2).mpr hhi; linarith
  change annulusBump n p = 1
  unfold annulusBump; dsimp only [R]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]; simp

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
