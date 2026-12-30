/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.CP2AtlasAndConn

/-!
# Full 3-Chart Bundle Lifting Equivalence on `ℂℙ²`

Upgrades the `ℂℙ¹`-restriction non-lifting obstruction to a **full 3-chart cocycle lifting
equivalence (`↔`)** across all 9 chart overlaps `(β, α) ∈ Fin 3 × Fin 3` and all 27 triple
overlaps `(γ, β, α)` of `ℂℙ²`:

1. **`cp2_full_three_chart_pu_lifts_to_SU_iff` (`N ≥ 2`):**
   The full 3-chart `PU(N)` transition cocycle `puCP2Transition N m` on `ℂℙ²` admits a continuous
   3-chart `SU(N)` cocycle lift `g β α` satisfying `g γ β (φ_{βα}(z)) * g β α z = g γ α z` on
   every triple overlap **if and only if `N ∣ m`**.
2. **`cp2_full_three_chart_so_lifts_to_Spin_iff` (`M ≥ 3`):**
   The full 3-chart `SO(M)` transition cocycle `soCP2Transition h2M m` on `ℂℙ²` admits a
   continuous 3-chart `CompactSpin M` cocycle lift `s β α` satisfying
   `s γ β (φ_{βα}(z)) * s β α z = s γ α z` on every triple overlap **if and only if `2 ∣ m`**.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real Filter Set SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real

noncomputable section

/-- Full 3-chart `U(N)` representative of the `PU(N)` transition cocycle on `ℂℙ²`. -/
def puCP2Transition (N : ℕ) (m : ℤ) (β α : Fin 3) (z : ℂ × ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N => if i.1 + 1 = N then (cp2U1Transition β α z) ^ (-m) else 1)

/-- Full 3-chart `SO(M)` transition cocycle (`2 ≤ M`) on `ℂℙ²`. -/
def soCP2Transition {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (β α : Fin 3) (z : ℂ × ℂ) :
    Matrix (Fin M) (Fin M) ℝ :=
  mkBlockDiag hM 1 fun _ =>
    !![((cp2U1Transition β α z) ^ m).re, -((cp2U1Transition β α z) ^ m).im;
       ((cp2U1Transition β α z) ^ m).im,  ((cp2U1Transition β α z) ^ m).re]

lemma cp2U1Transition_norm (β α : Fin 3) {z : ℂ × ℂ} (h : cp2HomLift α z β ≠ 0) :
    ‖cp2U1Transition β α z‖ = 1 := by
  unfold cp2U1Transition
  have hn : 0 < ‖cp2HomLift α z β‖ := norm_pos_iff.mpr h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']

lemma cp2U1Transition_ne_zero (β α : Fin 3) {z : ℂ × ℂ} (h : cp2HomLift α z β ≠ 0) :
    cp2U1Transition β α z ≠ 0 := by
  intro h0; have := cp2U1Transition_norm β α h; rw [h0, norm_zero] at this; norm_num at this

lemma star_cp2U1Transition_zpow (β α : Fin 3) (k : ℤ) {z : ℂ × ℂ} (h : cp2HomLift α z β ≠ 0) :
    star ((cp2U1Transition β α z) ^ k) = (cp2U1Transition β α z) ^ (-k) := by
  have hne : (cp2U1Transition β α z) ^ k ≠ 0 := zpow_ne_zero k (cp2U1Transition_ne_zero β α h)
  have h1 : star ((cp2U1Transition β α z) ^ k) * (cp2U1Transition β α z) ^ k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_zpow, cp2U1Transition_norm β α h, _root_.one_zpow]
    norm_num
  rw [_root_.zpow_neg]
  exact mul_right_cancel₀ hne (by rw [h1, inv_mul_cancel₀ hne])

lemma continuousOn_cp2U1Transition (β α : Fin 3) :
    ContinuousOn (cp2U1Transition β α) {z | cp2HomLift α z β ≠ 0} := by
  have hcont : Continuous (fun z : ℂ × ℂ => cp2HomLift α z β) := by
    fin_cases α <;> fin_cases β <;>
      first | exact continuous_const | exact continuous_fst | exact continuous_snd
  unfold cp2U1Transition
  exact hcont.continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_norm.comp hcont)).continuousOn
    fun _ hz => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

lemma puCP2Transition_restrict_cp1 (N : ℕ) (m : ℤ) (x y : ℝ) (h : (x, y) ≠ (0, 0)) :
    puCP2Transition N m 1 0 ((x : ℂ) + (y : ℂ) * I, 0) = puSphereTransition N m x y := by
  unfold puCP2Transition puSphereTransition unitCirclePow
  rw [(cp2_nonlifting_obstruction (M := 3) (N := 2) (by omega) (by omega) m).1 x y h]

lemma soCP2Transition_restrict_cp1 {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (x y : ℝ)
    (h : (x, y) ≠ (0, 0)) :
    soCP2Transition hM m 1 0 ((x : ℂ) + (y : ℂ) * I, 0) = soSphereTransition hM m x y := by
  unfold soCP2Transition soSphereTransition so2RotPow unitCirclePow
  rw [(cp2_nonlifting_obstruction (M := 3) (N := 2) (by omega) (by omega) m).1 x y h]

/-- **Full 3-Chart `PSU(N) → SU(N)` Bundle Lifting Equivalence on `ℂℙ²` (`N ≥ 2`, Exact `↔`):**
The full 3-chart `PU(N)` transition cocycle on `ℂℙ²` admits a continuous 3-chart `SU(N)` cocycle
lift satisfying the exact triple-overlap cocycle identity on `U₀ ∩ U₁ ∩ U₂` **iff `N ∣ m`**. -/
theorem cp2_full_three_chart_pu_lifts_to_SU_iff {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    (∃ g : Fin 3 → Fin 3 → ℂ × ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∀ β α, ContinuousOn (g β α) {z | cp2HomLift α z β ≠ 0}) ∧
      (∀ β α z, cp2HomLift α z β ≠ 0 → g β α z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ β α z, cp2HomLift α z β ≠ 0 → ∀ X : Matrix (Fin N) (Fin N) ℂ,
        g β α z * X * (g β α z)ᴴ =
          puCP2Transition N m β α z * X * (puCP2Transition N m β α z)ᴴ) ∧
      (∀ γ β α z, cp2HomLift α z β ≠ 0 → cp2HomLift α z γ ≠ 0 →
        g γ β (cp2ChartTransitionC β α z) * g β α z = g γ α z)) ↔
    (N : ℤ) ∣ m := by
  constructor
  · rintro ⟨g, hg_cont, hg_su, hg_ad, _⟩
    rw [← puSphereTransition_lifts_to_SU_iff hN m]
    let emb : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ) + (p.2 : ℂ) * I, 0)
    have hemb_cont : Continuous emb :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).prodMk continuous_const
    have hemb_ne : ∀ p : ℝ × ℝ, p ≠ 0 → cp2HomLift 0 (emb p) 1 ≠ 0 := fun p hp h0 => by
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp [emb, cp2HomLift] at hre him
      exact hp (Prod.ext hre him)
    refine ⟨fun p => g 1 0 (emb p), (hg_cont 1 0).comp hemb_cont.continuousOn hemb_ne,
      fun p hp => hg_su 1 0 (emb p) (hemb_ne p hp), fun p hp X => ?_⟩
    rw [hg_ad 1 0 (emb p) (hemb_ne p hp) X, puCP2Transition_restrict_cp1 N m p.1 p.2 hp]
  · rintro ⟨k, hk⟩
    let g : Fin 3 → Fin 3 → ℂ × ℂ → Matrix (Fin N) (Fin N) ℂ :=
      fun β α z => (cp2U1Transition β α z) ^ k • puCP2Transition N m β α z
    refine ⟨g, fun β α => ?_, fun β α z hz => ?_, fun β α z hz X => ?_, fun γ β α z hβ hγ => ?_⟩
    · refine ((continuousOn_cp2U1Transition β α).zpow₀ k fun _ hz =>
        Or.inl (cp2U1Transition_ne_zero β α hz)).smul ?_
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      unfold puCP2Transition
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        split_ifs
        · exact (continuousOn_cp2U1Transition β α).zpow₀ (-m) fun _ hz =>
            Or.inl (cp2U1Transition_ne_zero β α hz)
        · exact continuousOn_const
      · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuousOn_const
    · have hu_ne := cp2U1Transition_ne_zero β α hz
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff]
        change g β α z * (g β α z)ᴴ = 1
        dsimp only [g]
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          star_cp2U1Transition_zpow β α k hz, ← zpow_add₀ hu_ne, add_neg_cancel, zpow_zero,
          one_smul]
        unfold puCP2Transition
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        have h1 : (fun i : Fin N =>
            (if i.1 + 1 = N then cp2U1Transition β α z ^ (-m) else 1) *
            star (if i.1 + 1 = N then cp2U1Transition β α z ^ (-m) else 1)) = fun _ => (1 : ℂ) := by
          funext i; split_ifs
          · rw [star_cp2U1Transition_zpow β α (-m) hz, neg_neg, ← zpow_add₀ hu_ne,
              neg_add_cancel, zpow_zero]
          · simp
        simp only [Pi.star_apply]
        rw [h1, Matrix.diagonal_one]
      · dsimp only [g]
        have hdet_pu : (puCP2Transition N m β α z).det = (cp2U1Transition β α z) ^ (-m) := by
          unfold puCP2Transition; rw [Matrix.det_diagonal]
          let iLast : Fin N := ⟨N - 1, by omega⟩
          rw [Finset.prod_eq_single iLast]
          · simp [iLast, Nat.sub_add_cancel (by omega : 1 ≤ N)]
          · intro b _ hb
            have hne : b.1 + 1 ≠ N := fun heq => hb (Fin.ext (by dsimp [iLast]; omega))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ iLast) h
        rw [Matrix.det_smul, Fintype.card_fin, hdet_pu,
          show (cp2U1Transition β α z ^ k) ^ N = cp2U1Transition β α z ^ m by
            rw [← zpow_natCast, ← _root_.zpow_mul, hk, mul_comm],
          ← zpow_add₀ hu_ne, add_neg_cancel, zpow_zero]
    · have hu_ne := cp2U1Transition_ne_zero β α hz
      dsimp only [g]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        star_cp2U1Transition_zpow β α k hz, ← zpow_add₀ hu_ne, add_neg_cancel, zpow_zero, one_smul]
    · have hcoc := cp2U1Transition_cocycle γ β α z hβ hγ
      dsimp only [g]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_zpow, hcoc]
      congr 1
      unfold puCP2Transition
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; split_ifs
      · rw [← mul_zpow, hcoc]
      · simp

/-- **Full 3-Chart `SO(M) → Spin(M)` Bundle Lifting Equivalence on `ℂℙ²` (`M ≥ 3`, Exact `↔`):**
The full 3-chart `SO(M)` transition cocycle on `ℂℙ²` admits a continuous 3-chart `CompactSpin M`
cocycle lift satisfying the exact triple-overlap cocycle identity on `U₀ ∩ U₁ ∩ U₂` **iff `2 ∣ m`**. -/
theorem cp2_full_three_chart_so_lifts_to_Spin_iff {M : ℕ} (hM : 3 ≤ M) (m : ℤ) :
    let h2M : 2 * 1 ≤ M := by omega
    (∃ s : Fin 3 → Fin 3 → ℂ × ℂ → CompactSpin M,
      (∀ β α (φ : Cl M →ₗ[ℝ] ℝ),
        ContinuousOn (fun z => φ (s β α z).1.val) {z | cp2HomLift α z β ≠ 0}) ∧
      (∀ β α z, cp2HomLift α z β ≠ 0 →
        (spinCoverHom M (s β α z)).1.1 = soCP2Transition h2M m β α z) ∧
      (∀ γ β α z, cp2HomLift α z β ≠ 0 → cp2HomLift α z γ ≠ 0 →
        s γ β (cp2ChartTransitionC β α z) * s β α z = s γ α z)) ↔
    (2 : ℤ) ∣ m := by
  intro h2M
  constructor
  · rintro ⟨s, hs_cont, hs_cov, _⟩
    rw [← soSphereTransition_lifts_to_Spin_iff hM m]
    let emb : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ) + (p.2 : ℂ) * I, 0)
    have hemb_cont : Continuous emb :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).prodMk continuous_const
    have hemb_ne : ∀ p : ℝ × ℝ, p ≠ 0 → cp2HomLift 0 (emb p) 1 ≠ 0 := fun p hp h0 => by
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp [emb, cp2HomLift] at hre him
      exact hp (Prod.ext hre him)
    refine ⟨fun p => s 1 0 (emb p), fun φ => (hs_cont 1 0 φ).comp hemb_cont.continuousOn hemb_ne,
      fun p hp => ?_⟩
    rw [hs_cov 1 0 (emb p) (hemb_ne p hp), soCP2Transition_restrict_cp1 h2M m p.1 p.2 hp]
  · rintro ⟨k, hk⟩
    let B : Cl M := clι M (basisVec ⟨0, by omega⟩) * clι M (basisVec ⟨1, by omega⟩)
    have hB2 : B * B = -1 := by
      have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      calc B * B = clι M (basisVec ⟨0, by omega⟩) *
            (clι M (basisVec ⟨1, by omega⟩) * clι M (basisVec ⟨0, by omega⟩)) *
            clι M (basisVec ⟨1, by omega⟩) := by simp only [B, mul_assoc]
        _ = -((clι M (basisVec ⟨0, by omega⟩) * clι M (basisVec ⟨0, by omega⟩)) *
            (clι M (basisVec ⟨1, by omega⟩) * clι M (basisVec ⟨1, by omega⟩))) := by
              rw [ι_basisVec_anticomm hne.symm, mul_neg, neg_mul]; simp only [mul_assoc]
        _ = -1 := by
              rw [ι_mul_ι_unit (dot_basisVec_self _), ι_mul_ι_unit (dot_basisVec_self _)]; norm_num
    let s : Fin 3 → Fin 3 → ℂ × ℂ → CompactSpin M := fun β α z =>
      if cp2HomLift α z β ≠ 0 then
        spinBlockGivens h2M 0 (2 * Complex.arg ((cp2U1Transition β α z) ^ k))
      else 1
    have hs_val : ∀ β α z, cp2HomLift α z β ≠ 0 →
        (s β α z).1.val = ((cp2U1Transition β α z) ^ k).re • (1 : Cl M) +
          ((cp2U1Transition β α z) ^ k).im • B := fun β α z hz => by
      have hu_ne : (cp2U1Transition β α z) ^ k ≠ 0 := zpow_ne_zero k (cp2U1Transition_ne_zero β α hz)
      have hu_norm : ‖(cp2U1Transition β α z) ^ k‖ = 1 := by
        rw [norm_zpow, cp2U1Transition_norm β α hz, _root_.one_zpow]
      dsimp only [s]; rw [if_pos hz, spinBlockGivens_val]
      have harg : 2 * Complex.arg ((cp2U1Transition β α z) ^ k) / 2 =
          Complex.arg ((cp2U1Transition β α z) ^ k) := by ring
      rw [harg, Complex.cos_arg hu_ne, Complex.sin_arg ((cp2U1Transition β α z) ^ k),
        hu_norm, div_one, div_one]; rfl
    refine ⟨s, fun β α φ => ?_, fun β α z hz => ?_, fun γ β α z hβ hγ => ?_⟩
    · have hpow_cont : ContinuousOn (fun z => (cp2U1Transition β α z) ^ k)
          {z | cp2HomLift α z β ≠ 0} :=
        (continuousOn_cp2U1Transition β α).zpow₀ k fun _ hz =>
          Or.inl (cp2U1Transition_ne_zero β α hz)
      have heq : Set.EqOn (fun z => φ (s β α z).1.val)
          (fun z => ((cp2U1Transition β α z) ^ k).re * φ 1 +
            ((cp2U1Transition β α z) ^ k).im * φ B) {z | cp2HomLift α z β ≠ 0} := fun z hz => by
        dsimp only; rw [hs_val β α z hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact ContinuousOn.congr
        (((Complex.continuous_re.comp_continuousOn hpow_cont).mul continuousOn_const).add
         ((Complex.continuous_im.comp_continuousOn hpow_cont).mul continuousOn_const)) heq
    · have hu_ne : (cp2U1Transition β α z) ^ k ≠ 0 := zpow_ne_zero k (cp2U1Transition_ne_zero β α hz)
      have hu_norm : ‖(cp2U1Transition β α z) ^ k‖ = 1 := by
        rw [norm_zpow, cp2U1Transition_norm β α hz, _root_.one_zpow]
      have hnorm_sq : ((cp2U1Transition β α z) ^ k).re ^ 2 +
          ((cp2U1Transition β α z) ^ k).im ^ 2 = 1 := by
        have hn := congrArg (· ^ 2) hu_norm
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at hn
      dsimp only [s]; rw [if_pos hz]
      have hcov : (spinCoverHom M (spinBlockGivens h2M 0
          (2 * Complex.arg ((cp2U1Transition β α z) ^ k)))).1.1 =
          soBlockRot h2M (fun _ => 2 * Complex.arg ((cp2U1Transition β α z) ^ k)) := by
        have h1 := spinCoverHom_spinBlockRot h2M
          (fun _ => 2 * Complex.arg ((cp2U1Transition β α z) ^ k))
        unfold spinBlockRot at h1
        rw [show List.finRange 1 = [0] by decide] at h1
        simpa using h1
      rw [hcov]; unfold soBlockRot soCP2Transition
      congr 1; funext _
      have hcos : Real.cos (Complex.arg ((cp2U1Transition β α z) ^ k)) =
          ((cp2U1Transition β α z) ^ k).re := by
        rw [Complex.cos_arg hu_ne, hu_norm, div_one]
      have hsin : Real.sin (Complex.arg ((cp2U1Transition β α z) ^ k)) =
          ((cp2U1Transition β α z) ^ k).im := by
        rw [Complex.sin_arg ((cp2U1Transition β α z) ^ k), hu_norm, div_one]
      have hsq_u : (cp2U1Transition β α z) ^ m =
          (cp2U1Transition β α z) ^ k * (cp2U1Transition β α z) ^ k := by
        rw [show m = k + k by omega, zpow_add₀ (cp2U1Transition_ne_zero β α hz)]
      have hre2 : ((cp2U1Transition β α z) ^ m).re =
          ((cp2U1Transition β α z) ^ k).re ^ 2 - ((cp2U1Transition β α z) ^ k).im ^ 2 := by
        rw [hsq_u, Complex.mul_re]; ring
      have him2 : ((cp2U1Transition β α z) ^ m).im =
          2 * ((cp2U1Transition β α z) ^ k).im * ((cp2U1Transition β α z) ^ k).re := by
        rw [hsq_u, Complex.mul_im]; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so2Rot, Real.cos_two_mul, Real.sin_two_mul, hcos, hsin, hre2, him2] <;>
        nlinarith [hnorm_sq]
    · have hγ' : cp2HomLift β (cp2ChartTransitionC β α z) γ ≠ 0 := by
        rw [cp2HomLift_transition β α z hβ]; simp [inv_ne_zero hβ, hγ]
      have hcoc := cp2U1Transition_cocycle γ β α z hβ hγ
      have hpow_mul : (cp2U1Transition γ β (cp2ChartTransitionC β α z)) ^ k *
          (cp2U1Transition β α z) ^ k = (cp2U1Transition γ α z) ^ k := by
        rw [← mul_zpow, hcoc]
      apply Subtype.ext; apply Units.ext
      change (s γ β (cp2ChartTransitionC β α z)).1.val * (s β α z).1.val = (s γ α z).1.val
      rw [hs_val γ β _ hγ', hs_val β α z hβ, hs_val γ α z hγ]
      set u1 := (cp2U1Transition γ β (cp2ChartTransitionC β α z)) ^ k
      set u2 := (cp2U1Transition β α z) ^ k
      have hre : ((cp2U1Transition γ α z) ^ k).re = u1.re * u2.re - u1.im * u2.im := by
        rw [← hpow_mul, Complex.mul_re]
      have him : ((cp2U1Transition γ α z) ^ k).im = u1.re * u2.im + u1.im * u2.re := by
        rw [← hpow_mul, Complex.mul_im]
      rw [hre, him]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul,
        mul_one, hB2, smul_neg, sub_smul, add_smul]
      module

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
