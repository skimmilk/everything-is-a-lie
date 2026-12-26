/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ThetaSpinToGeometric2D
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleLiftClassification
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.CompactOneManifoldClassification
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomIsomorphism

/-!
# Isomorphism `Ω₁^Spin ≃+ Ω₁^{Spin(k, N, m)}(pt) ≃+ ZMod 2` and `π_{1+k}(MSpin) ≃+ ZMod 2`

Completes the bridge between the geometric 1-dimensional Spin bordism group `SpinBordismGroup1`
and the unified tangential bordism group `ThetaBordismGroup 1 k N ... (spinStructure k N m) PUnit`
in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`:

1. **Single-circle classification (`thetaBordismGroup_s1_eq_zero_or_s1Lie`):**
   aligning the normal frame orientation at `(1, 0)` (`thetaBordismGroup_s1_exists_det_pos`),
   lifting the circle path into `SpinPrincipal k N m` and `SpinGroup k`, and deforming the
   resulting spinor path on the simply connected sphere `RealSpinorSphere k (m + 1)`
   (`sphere_antipodal_rotate`, `sphere_homotopic_rel_endpoints`) shows every `Spin`-structure on
   `(SmoothSphere 1, s1Embed k)` is `Spin`-bordant to either `0` (`s1SpinThetaManifold`) or
   `s1LieSpinThetaManifoldK`.
2. **Global classification (`thetaBordismGroup_spin1_eq_zero_or_s1Lie`):**
   combining 2-torsion of `[s1LieSpinThetaManifoldK]` (via stable re-embedding of its negation),
   `compact_closed_oneManifold_diffeo_fin_spheres`, and `thetaBordismGroup_sum_split` shows
   `ThetaBordismGroup 1 k N ... (spinStructure k N m) PUnit` has at most two elements `{0, [s1Lie]}`.
3. **Bijectivity & homotopy group corollaries:**
   proves `thetaToSpinBordism1Hom_bijective`, constructs the inverse isomorphism
   `spinBordism1ToThetaHom` with `spinBordism1ToThetaHom_bijective`, and derives
   `thetaBordismSpin1EquivZMod2 : Ω₁^{Spin(k, N, m)}(pt) ≃+ ZMod 2` and
   `piSpin1EquivZMod2 : π_{1+k}(MSpin(k, N, m)) ≃+ ZMod 2`.
-/

noncomputable section

open Matrix Set Metric Topology TopologicalSpace Manifold ContDiff Function Filter
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Circle Parametrization, Quotient Descent, and Single-Circle Classification -/

section SingleCircleClassification

private lemma spin1_h2 {k : ℕ} (hk : 2 < k) : 2 ≤ 1 + k := by omega
private lemma spin1_hN2 {k N : ℕ} (hN : k + 3 ≤ N) : 1 + k + 2 ≤ N := by omega

/-- Standard unit-interval parametrization `t ↦ (cos(2πt), sin(2πt))` of `S¹`. -/
private def s1Param : C(unitInterval, SmoothSphere 1) where
  toFun t := ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]⟩
  continuous_toFun := Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
    continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    (fun t => by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq])

private lemma s1Param_zero : s1Param 0 = s1BasePt := Subtype.ext <| by
  ext i; fin_cases i <;> [exact (by change Real.cos (2 * Real.pi * 0) = 1; simp); exact (by change Real.sin (2 * Real.pi * 0) = 0; simp)]

private lemma s1Param_one : s1Param 1 = s1BasePt := Subtype.ext <| by
  ext i; fin_cases i <;> [exact (by change Real.cos (2 * Real.pi * 1) = 1; simp); exact (by change Real.sin (2 * Real.pi * 1) = 0; simp)]

private lemma s1Param_surj : Surjective s1Param := fun x => by
  have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) (norm_eq_of_mem_sphere x); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [sq] using this
  have hx : x.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  let θ : ℝ := if 0 ≤ x.1 1 then Real.arccos (x.1 0) else 2 * Real.pi - Real.arccos (x.1 0)
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; split_ifs; exact Real.arccos_nonneg _; linarith [Real.arccos_le_pi (x.1 0), Real.pi_pos]
  have hθ1 : θ ≤ 2 * Real.pi := by dsimp only [θ]; split_ifs; linarith [Real.arccos_le_pi (x.1 0), Real.pi_pos]; linarith [Real.arccos_nonneg (x.1 0)]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⟨θ / (2 * Real.pi), div_nonneg hθ0 h2pi.le, (div_le_one h2pi).mpr hθ1⟩, Subtype.ext <| by
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (θ / (2 * Real.pi))) = x.1 0
      rw [mul_div_cancel₀ _ h2pi.ne']; dsimp only [θ]; split_ifs
      · exact Real.cos_arccos hx.1 hx.2
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hx.1 hx.2]
    · change Real.sin (2 * Real.pi * (θ / (2 * Real.pi))) = x.1 1
      rw [mul_div_cancel₀ _ h2pi.ne']; dsimp only [θ]; split_ifs with hy
      · rw [Real.sin_arccos, show 1 - x.1 0 ^ 2 = x.1 1 ^ 2 by linarith, Real.sqrt_sq hy]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - x.1 0 ^ 2 = x.1 1 ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hy), neg_neg]⟩

private lemma s1Param_eq_iff {t₁ t₂ : unitInterval} (h : s1Param t₁ = s1Param t₂) :
    t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  have hc : Real.cos (2 * Real.pi * t₁.1) = Real.cos (2 * Real.pi * t₂.1) :=
    congrArg (fun x : SmoothSphere 1 => x.1 0) h
  have hs : Real.sin (2 * Real.pi * t₁.1) = Real.sin (2 * Real.pi * t₂.1) :=
    congrArg (fun x : SmoothSphere 1 => x.1 1) h
  have hexp : Complex.exp (↑(2 * Real.pi * (t₁.1 - t₂.1)) * Complex.I) = 1 := by
    have h1 : Complex.exp (↑(2 * Real.pi * t₁.1) * Complex.I) = Complex.exp (↑(2 * Real.pi * t₂.1) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
      · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
    rw [show (↑(2 * Real.pi * (t₁.1 - t₂.1)) : ℂ) * Complex.I =
        ↑(2 * Real.pi * t₁.1) * Complex.I - ↑(2 * Real.pi * t₂.1) * Complex.I by push_cast; ring,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hre : 2 * Real.pi * (t₁.1 - t₂.1) = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn; simpa using this
  have hdiff : t₁.1 - t₂.1 = (n : ℝ) := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
  have hn_ge : (-1 : ℤ) ≤ n := by have : (-1 : ℝ) ≤ (n : ℝ) := (by linarith [t₁.2.1, t₂.2.2]); exact_mod_cast this
  have hn_le : n ≤ (1 : ℤ) := by have : (n : ℝ) ≤ (1 : ℝ) := (by linarith [t₁.2.2, t₂.2.1]); exact_mod_cast this
  have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · push_cast at hdiff; right; left; exact ⟨Subtype.ext (by change t₁.1 = 0; linarith [t₁.2.1, t₂.2.2]), Subtype.ext (by change t₂.1 = 1; linarith [t₁.2.1, t₂.2.2])⟩
  · push_cast at hdiff; left; exact Subtype.ext (by linarith)
  · push_cast at hdiff; right; right; exact ⟨Subtype.ext (by change t₁.1 = 1; linarith [t₁.2.2, t₂.2.1]), Subtype.ext (by change t₂.1 = 0; linarith [t₁.2.2, t₂.2.1])⟩

private lemma descend_unitInterval_prod_s1 {B : Type*} [TopologicalSpace B]
    (H : C(unitInterval × unitInterval, B)) (hper : ∀ u, H (u, 0) = H (u, 1)) :
    ∃ Hbar : C(unitInterval × SmoothSphere 1, B), ∀ u t, Hbar (u, s1Param t) = H (u, t) := by
  let Hbar_fun : unitInterval × SmoothSphere 1 → B := fun q => H (q.1, (s1Param_surj q.2).choose)
  have hcomp : ∀ u t, Hbar_fun (u, s1Param t) = H (u, t) := fun u t => by
    dsimp only [Hbar_fun]
    rcases s1Param_eq_iff (s1Param_surj (s1Param t)).choose_spec with h | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h]
    · rw [h0, h1]; exact hper u
    · rw [h1, h0]; exact (hper u).symm
  have hq : Topology.IsQuotientMap (Prod.map id s1Param : unitInterval × unitInterval → unitInterval × SmoothSphere 1) :=
    (continuous_id.prodMap s1Param.continuous).isClosedMap.isQuotientMap
      (continuous_id.prodMap s1Param.continuous) (surjective_id.prodMap s1Param_surj)
  refine ⟨⟨Hbar_fun, hq.continuous_iff.mpr <| H.continuous.congr fun q => (hcomp q.1 q.2).symm⟩, hcomp⟩

private lemma continuous_unitInterval_det_one (f : unitInterval → ℝ) (hf : Continuous f)
    (hsq : ∀ t, (f t) ^ 2 = 1) (h0 : f 0 = 1) : ∀ t, f t = 1 := fun t => by
  by_contra hne
  have hft : f t = -1 := (sq_eq_one_iff.mp (hsq t)).resolve_left hne
  have h0_mem : (0 : ℝ) ∈ Set.range f := (isConnected_range hf).Icc_subset ⟨t, rfl⟩ ⟨0, rfl⟩ ⟨by linarith, by linarith⟩
  obtain ⟨u, hu⟩ := h0_mem
  have := hsq u; rw [hu] at this; norm_num at this

private lemma spinPrincipal_ext {k N m : ℕ} {p₁ p₂ : SpinPrincipal k N m}
    (h1 : p₁.frame = p₂.frame) (h2 : p₁.fiber = p₂.fiber) : p₁ = p₂ := by cases p₁; cases p₂; congr

private lemma neg_one_smul_realSpinorSphere {k m : ℕ} (x : RealSpinorSphere k (m + 1)) :
    ((-1 : SpinGroup k) • x : RealSpinorSphere k (m + 1)) = -x :=
  Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change cliffordRep false k (-1) ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => x.1 (j, T)) S = -(x.1 (j, S))
    simp

private lemma finrank_realSpinor_ge_three (k m : ℕ) (hm : 2 ≤ m) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k))) := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  have hpos : 1 ≤ Fintype.card (Finset (Fin k)) := Fintype.card_pos
  nlinarith

/-- Concatenates an odd-rotation homotopy `Q` (first half) with a rel-endpoints homotopy `H2`
(second half) on a unit sphere. -/
private lemma concat_sphere_homotopy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : C(unitInterval, Metric.sphere (0 : E) 1))
    (Q : C(unitInterval × Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1))
    (hQ0 : ∀ x, Q (0, x) = x) (hQodd : ∀ u x, Q (u, -x) = -Q (u, x))
    (H2 : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1))
    (hH2_0 : ∀ t, H2 (0, t) = Q (1, v t)) (hH2_1 : ∀ t, H2 (1, t) = w t)
    (hH2_L : ∀ u, H2 (u, 0) = Q (1, v 0)) (hH2_R : ∀ u, H2 (u, 1) = Q (1, v 1)) :
    ∃ Hv : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1),
      (∀ t, Hv (0, t) = v t) ∧ (∀ t, Hv (1, t) = w t) ∧
      ((v 1 = v 0 → ∀ u, Hv (u, 1) = Hv (u, 0)) ∧ (v 1 = -v 0 → ∀ u, Hv (u, 1) = -Hv (u, 0))) := by
  let p1 : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => Q (clampUnit (2 * q.1.1), v q.2)
  let p2 : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => H2 (clampUnit (2 * q.1.1 - 1), q.2)
  let F : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => if q.1.1 ≤ 1 / 2 then p1 q else p2 q
  have hp1_c : Continuous p1 := Q.continuous.comp ((continuous_clampUnit.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk (v.continuous.comp continuous_snd))
  have hp2_c : Continuous p2 := H2.continuous.comp ((continuous_clampUnit.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd)
  have hF_c : Continuous F := hp1_c.if_le hp2_c (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => by
    dsimp only [p1, p2]
    rw [show 2 * q.1.1 = 1 by linarith, sub_self, clampUnit_of_one_le le_rfl, clampUnit_of_nonpos le_rfl, hH2_0]
  refine ⟨⟨F, hF_c⟩,
    fun t => by change (if (0 : ℝ) ≤ 1 / 2 then Q (clampUnit (2 * 0), v t) else _) = v t
                rw [if_pos (by norm_num), clampUnit_of_nonpos (by norm_num), hQ0],
    fun t => by change (if (1 : ℝ) ≤ 1 / 2 then _ else H2 (clampUnit (2 * 1 - 1), t)) = w t
                rw [if_neg (by norm_num), clampUnit_of_one_le (by norm_num), hH2_1],
    ⟨fun hper u => by change F (u, 1) = F (u, 0); dsimp only [F, p1, p2]; split_ifs
                      · rw [hper]
                      · rw [hH2_R, hH2_L, hper],
     fun hanti u => by change F (u, 1) = -F (u, 0); dsimp only [F, p1, p2]; split_ifs
                       · rw [hanti, hQodd]
                       · rw [hH2_R, hH2_L, hanti, hQodd]⟩⟩

private lemma planarRotMat_eq_rotK_entries {k : ℕ} (hk : 2 ≤ k) (t : unitInterval) (i j : Fin k) :
    planarRotMat ⟨0, by omega⟩ ⟨1, by omega⟩ (2 * Real.pi * t.1) i j =
      if i.1 = 0 ∧ j.1 = 0 then (s1Param t).1 0 else if i.1 = 0 ∧ j.1 = 1 then -((s1Param t).1 1)
      else if i.1 = 1 ∧ j.1 = 0 then (s1Param t).1 1 else if i.1 = 1 ∧ j.1 = 1 then (s1Param t).1 0
      else if i = j then 1 else 0 := by
  have hc : (s1Param t).1 0 = Real.cos (2 * Real.pi * t.1) := rfl
  have hs : (s1Param t).1 1 = Real.sin (2 * Real.pi * t.1) := rfl
  rw [hc, hs]; dsimp only [planarRotMat]
  by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hi1 : i = ⟨1, by omega⟩ <;>
    by_cases hj0 : j = ⟨0, by omega⟩ <;> by_cases hj1 : j = ⟨1, by omega⟩
  all_goals simp_all [Fin.ext_iff]

/-- Every `Spin`-structure on `(SmoothSphere 1, s1Embed k)` (`2 < k`, `1 + k + 2 ≤ N`, `2 ≤ m`)
is `Spin`-bordant to either `0` (`s1SpinThetaManifold`) or `s1LieSpinThetaManifoldK`. -/
theorem thetaBordismGroup_s1_eq_zero_or_s1Lie.{u} {k N m : ℕ} (hk : 2 < k) (hN2 : 1 + k + 2 ≤ N)
    (hm : 2 ≤ m)
    (lift0 : NormalThetaStructure (spinStructure k N m)
      ⟨normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega),
        continuous_normalGaussMap (contMDiff_s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega)⟩) :
    (ThetaBordismGroup.mk
        { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
          e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
          f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift0 } :
        ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) = 0 ∨
      (ThetaBordismGroup.mk
        { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
          e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
          f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift0 } :
        ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) =
      ThetaBordismGroup.mk (s1LieSpinThetaManifoldK.{u} k N m (by omega) (by omega)) := by
  have hN : 1 + k ≤ N := by omega
  have hN1 : 1 + k + 1 ≤ N := by omega
  obtain ⟨lift', hmk_eq, hdet1⟩ := thetaBordismGroup_s1_exists_det_pos.{u} hk hN2 lift0
  rw [hmk_eq]
  let s' : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit.{u + 1} :=
    { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
      e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
      f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift' }
  obtain ⟨p, hp⟩ := exists_path_lift_spinPrincipal k N m (lift'.lift.comp s1Param)
  let F₀ : unitInterval → Stiefel k N := fun t => padStiefel hN (s1NormalFrame k (by omega) (s1Param t))
  have hF₀_c : Continuous F₀ := (continuous_padStiefel hN).comp ((s1NormalFrame k (by omega)).continuous.comp s1Param.continuous)
  have hgr_t : ∀ t, (p t).frame.1 * (p t).frame.1ᵀ = (F₀ t).1 * (F₀ t).1ᵀ := fun t => congrArg Subtype.val <|
    (spinLift_stiefelToGr lift' (hp t)).trans (s1NormalFrame_toGr (by omega) hN (s1Param t)).symm
  let Amat : unitInterval → Matrix (Fin k) (Fin k) ℝ := fun t => (p t).frame.1ᵀ * (F₀ t).1
  have hAmat_c : Continuous Amat := by
    have hpF : Continuous (fun t : unitInterval => (p t).frame.1) :=
      continuous_subtype_val.comp (continuous_fst.comp (principalTotalHomeoProd.continuous.comp p.continuous))
    have hF0m : Continuous (fun t : unitInterval => (F₀ t).1) := continuous_subtype_val.comp hF₀_c
    exact continuous_matrix fun a b => continuous_finsetSum Finset.univ fun r _ =>
      ((continuous_apply a).comp ((continuous_apply r).comp hpF)).mul
        ((continuous_apply b).comp ((continuous_apply r).comp hF0m))
  have hAmat_orth : ∀ t, Amat t ∈ Matrix.orthogonalGroup (Fin k) ℝ := fun t =>
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
      dsimp only [Amat]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (p t).frame.1,
        hgr_t t, Matrix.mul_assoc, ← Matrix.mul_assoc (F₀ t).1ᵀ, (F₀ t).2, Matrix.one_mul]
  have hAmat_det1 : ∀ t, (Amat t).det = 1 :=
    continuous_unitInterval_det_one (fun t => (Amat t).det) (continuous_id.matrix_det.comp hAmat_c)
      (fun t => by
        have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp (hAmat_orth t))
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; rw [sq]; exact h)
      (by
        have hp0 : Quotient.mk _ (p 0) = lift'.lift s1BasePt := by rw [← s1Param_zero]; exact hp 0
        have := hdet1 (p 0) hp0; dsimp only [Amat, F₀]; rwa [s1Param_zero])
  let A : C(unitInterval, Matrix.specialOrthogonalGroup (Fin k) ℝ) :=
    ⟨fun t => ⟨Amat t, hAmat_orth t, hAmat_det1 t⟩, hAmat_c.subtype_mk _⟩
  obtain ⟨h, hh⟩ := exists_path_lift_spinToSO k A
  have hframe_eq : ∀ t, (soToOrthogonal k (spinToSO k (h t))) • F₀ t = (p t).frame := fun t => Subtype.ext <| by
    change (F₀ t).1 * (spinToSO k (h t)).1ᵀ = (p t).frame.1
    rw [hh t]; change (F₀ t).1 * ((p t).frame.1ᵀ * (F₀ t).1)ᵀ = (p t).frame.1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← hgr_t t, Matrix.mul_assoc, (p t).frame.2, Matrix.mul_one]
  let v : C(unitInterval, RealSpinorSphere k (m + 1)) :=
    ⟨fun t => (h t)⁻¹ • (p t).fiber,
      (continuous_inv.comp h.continuous).smul (continuous_snd.comp (principalTotalHomeoProd.continuous.comp p.continuous))⟩
  have hq_v : ∀ t, Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ t, v t⟩ = lift'.lift (s1Param t) := fun t => by
    have hact : h t • (⟨F₀ t, v t⟩ : SpinPrincipal k N m) = p t :=
      spinPrincipal_ext (hframe_eq t) (by change h t • ((h t)⁻¹ • (p t).fiber) = (p t).fiber; rw [smul_inv_smul])
    exact (Quotient.sound (s := MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨h t, hact⟩).symm.trans (hp t)
  have hF₀_01 : F₀ 1 = F₀ 0 := by dsimp only [F₀]; rw [s1Param_zero, s1Param_one]
  have hv_end : v 1 = v 0 ∨ v 1 = -v 0 := by
    have hq01 : Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ 1, v 1⟩ =
        Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ 0, v 0⟩ := by
      rw [hq_v 1, hq_v 0, s1Param_zero, s1Param_one]
    obtain ⟨ε, hε⟩ := Quotient.exact hq01
    have hFε : (F₀ 0).1 * (spinToSO k ε).1ᵀ = (F₀ 0).1 := by
      have h1 := congrArg (fun q : SpinPrincipal k N m => q.frame.1) hε; rwa [hF₀_01] at h1
    have hSO1 : spinToSO k ε = 1 := Subtype.ext <| by
      have h2 := congrArg ((F₀ 0).1ᵀ * ·) hFε
      rw [← Matrix.mul_assoc, (F₀ 0).2, Matrix.one_mul] at h2
      have h3 := congrArg Matrix.transpose h2; simpa using h3
    have hfib : ε • v 0 = v 1 := congrArg (fun q : SpinPrincipal k N m => q.fiber) hε
    rcases (spinToSO_eq_one_iff ε).mp hSO1 with rfl | rfl
    · left; rw [← hfib, one_smul]
    · right; rw [← hfib, neg_one_smul_realSpinorSphere]
  have hD : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k))) := finrank_realSpinor_ge_three k m hm
  have hmk_desc : ∀ (lift₂ : NormalThetaStructure (spinStructure k N m)
      ⟨normalGaussMap 1 s'.e s'.e_imm hN, continuous_normalGaussMap s'.e_smooth s'.e_imm hN⟩)
      (Hv : C(unitInterval × unitInterval, RealSpinorSphere k (m + 1))),
      (∀ t, Hv (0, t) = v t) →
      (∀ t, Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ t, Hv (1, t)⟩ = lift₂.lift (s1Param t)) →
      (∀ u, Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ 0, Hv (u, 0)⟩ =
            Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨F₀ 1, Hv (u, 1)⟩) →
      (ThetaBordismGroup.mk s' : ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) =
        ThetaBordismGroup.mk { s' with lift := lift₂ } := fun lift₂ Hv hHv0 hHv1 hper => by
    let HB : C(unitInterval × unitInterval, (spinStructure k N m).B) :=
      ⟨fun q => Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) (⟨F₀ q.2, Hv q⟩ : SpinPrincipal k N m),
        continuous_quotient_mk'.comp <| principalTotalHomeoProd.symm.continuous.comp <|
          (hF₀_c.comp continuous_snd).prodMk Hv.continuous⟩
    obtain ⟨Hbar, hHbar⟩ := descend_unitInterval_prod_s1 HB hper
    refine ThetaBordismGroup.sound ⟨thetaBordism_of_verticalHomotopy hN1 s' lift₂ Hbar
      (fun x => by obtain ⟨t, rfl⟩ := s1Param_surj x; rw [hHbar 0 t]
                   change Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) (⟨F₀ t, Hv (0, t)⟩ : SpinPrincipal k N m) = _
                   rw [hHv0 t]; exact hq_v t)
      (fun x => by obtain ⟨t, rfl⟩ := s1Param_surj x; rw [hHbar 1 t]; exact hHv1 t)
      (fun u x => by obtain ⟨t, rfl⟩ := s1Param_surj x; rw [hHbar u t]; exact s1NormalFrame_toGr (by omega) hN (s1Param t))⟩
  rcases hv_end with hper | hanti
  · left
    let s₀ : RealSpinorSphere k (m + 1) := Classical.arbitrary _
    obtain ⟨Q, hQ0, hQ1, hQodd⟩ := sphere_antipodal_rotate (by omega : 2 ≤ _) (v 0) s₀
    let w : C(unitInterval, RealSpinorSphere k (m + 1)) := ContinuousMap.const unitInterval s₀
    let vQ : C(unitInterval, RealSpinorSphere k (m + 1)) := ⟨fun t => Q (1, v t), Q.continuous.comp (continuous_const.prodMk v.continuous)⟩
    obtain ⟨H2, hH2_0, hH2_1, hH2_L, hH2_R⟩ := sphere_homotopic_rel_endpoints hD vQ w hQ1 (by change Q (1, v 1) = s₀; rw [hper]; exact hQ1)
    obtain ⟨Hv, hHv0, hHv1, hHv_per, _⟩ := concat_sphere_homotopy v w Q hQ0 hQodd H2 hH2_0 hH2_1 hH2_L hH2_R
    have h1 := hmk_desc (s1SpinThetaManifold.{u} k N m (by omega) hN).lift Hv hHv0
      (fun t => by rw [hHv1 t]; rfl)
      (fun u => by rw [hF₀_01, hHv_per hper u])
    exact h1.trans (thetaBordismGroup_s1Spin_eq_zero.{u} k N m (by omega) hN2)
  · right
    let s₀ : RealSpinorSphere k (m + 1) :=
      ⟨WithLp.toLp 2 (fun p => if p = (⟨0, Nat.succ_pos m⟩, (∅ : Finset (Fin k))) then (1 : ℝ) else 0), by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
          Finset.sum_eq_single (⟨0, Nat.succ_pos m⟩, (∅ : Finset (Fin k)))] <;> simp⟩
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    let gRot : C(unitInterval, SpinGroup k) :=
      ⟨fun t => spinPlanarRot k ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (2 * Real.pi * t.1),
        (continuous_spinPlanarRot k ⟨0, by omega⟩ ⟨1, by omega⟩ h01).comp (continuous_const.mul continuous_subtype_val)⟩
    let w : C(unitInterval, RealSpinorSphere k (m + 1)) :=
      ⟨fun t => (gRot t)⁻¹ • s₀, (continuous_inv.comp gRot.continuous).smul continuous_const⟩
    have hw0 : w 0 = s₀ := by
      change (spinPlanarRot k _ _ h01 (2 * Real.pi * 0))⁻¹ • s₀ = s₀
      rw [mul_zero, spinPlanarRot_zero, inv_one, one_smul]
    have hinv_m1 : (-1 : SpinGroup k)⁻¹ = -1 :=
      inv_eq_of_mul_eq_one_right (Subtype.ext (Subtype.ext (by change (-1 : RealClifford false k) * (-1) = 1; simp)))
    have hw1 : w 1 = -s₀ := by
      change (spinPlanarRot k _ _ h01 (2 * Real.pi * 1))⁻¹ • s₀ = -s₀
      rw [mul_one, spinPlanarRot_two_pi, hinv_m1, neg_one_smul_realSpinorSphere]
    obtain ⟨Q, hQ0, hQ1, hQodd⟩ := sphere_antipodal_rotate (by omega : 2 ≤ _) (v 0) s₀
    let vQ : C(unitInterval, RealSpinorSphere k (m + 1)) := ⟨fun t => Q (1, v t), Q.continuous.comp (continuous_const.prodMk v.continuous)⟩
    obtain ⟨H2, hH2_0, hH2_1, hH2_L, hH2_R⟩ := sphere_homotopic_rel_endpoints hD vQ w (hQ1.trans hw0.symm)
      (by change Q (1, v 1) = w 1; rw [hanti, hQodd, hQ1, hw1])
    obtain ⟨Hv, hHv0, hHv1, _, hHv_anti⟩ := concat_sphere_homotopy v w Q hQ0 hQodd H2 hH2_0 hH2_1 hH2_L hH2_R
    refine hmk_desc (s1LieSpinThetaManifoldK.{u} k N m (by omega) hN).lift Hv hHv0 (fun t => ?_) (fun u => ?_)
    · rw [hHv1 t]
      have hact : gRot t • (⟨F₀ t, w t⟩ : SpinPrincipal k N m) =
          ⟨padStiefel hN (soToOrthogonal k (planarRot ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (2 * Real.pi * t.1)) •
            s1NormalFrame k (by omega) (s1Param t)), s₀⟩ :=
        spinPrincipal_ext
          (by change (soToOrthogonal k (spinToSO k (gRot t))) • padStiefel hN (s1NormalFrame k (by omega) (s1Param t)) = _
              rw [padStiefel_smul]; congr 1; exact congrArg (soToOrthogonal k) (spinToSO_spinPlanarRot k _ _ h01 _))
          (by change gRot t • ((gRot t)⁻¹ • s₀) = s₀; rw [smul_inv_smul])
      refine (Quotient.sound (s := MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨gRot t, hact⟩).symm.trans ?_
      refine congrArg (Quotient.mk _) (congrArg (fun F => (⟨F, s₀⟩ : SpinPrincipal k N m))
        (congrArg (padStiefel hN) (congrArg (· • _) (Subtype.ext (Matrix.ext fun i j => planarRotMat_eq_rotK_entries (by omega) t i j)))))
    · refine Quotient.sound (s := MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)) ⟨-1, ?_⟩
      exact spinPrincipal_ext
        (by change (soToOrthogonal k (spinToSO k (-1 : SpinGroup k))) • F₀ 1 = F₀ 0
            rw [(spinToSO_eq_one_iff (-1 : SpinGroup k)).mpr (Or.inr rfl), map_one, one_smul, hF₀_01])
        (by change (-1 : SpinGroup k) • Hv (u, 1) = Hv (u, 0)
            rw [neg_one_smul_realSpinorSphere, hHv_anti hanti u, neg_neg])

end SingleCircleClassification

/-! ### 2. 2-Torsion and Global Classification of `Ω₁^{Spin(k, N, m)}(pt)` -/

section GlobalClassification

/-- The twisted Lie-framed circle has order dividing `2` in `Ω₁^{Spin(k, N, m)}(pt)`. -/
theorem thetaBordismGroup_s1Lie_add_self.{u} (k N m : ℕ) (hk : 2 < k) (hN2 : 1 + k + 2 ≤ N) (hm : 2 ≤ m) :
    (ThetaBordismGroup.mk (s1LieSpinThetaManifoldK.{u} k N m (by omega) (by omega)) :
      ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) +
    ThetaBordismGroup.mk (s1LieSpinThetaManifoldK.{u} k N m (by omega) (by omega)) = 0 := by
  have hN : 1 + k ≤ N := by omega
  let sL := s1LieSpinThetaManifoldK.{u} k N m (by omega) hN
  obtain ⟨lift', ⟨B⟩⟩ := ThetaBordism.exists_reembed (by omega : 1 + 1 < k) (by omega : 1 + k + 1 ≤ N)
    (sL.neg (by omega) (by omega))
    (s1Embed k (by omega)) (contMDiff_s1Embed k (by omega)) (injective_s1Embed k (by omega)) (s1Embed_imm k (by omega))
  have hneg_eq : -(ThetaBordismGroup.mk sL : ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) =
      ThetaBordismGroup.mk
        { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
          e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
          f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift' } :=
    ThetaBordismGroup.sound ⟨B⟩
  rcases thetaBordismGroup_s1_eq_zero_or_s1Lie.{u} hk hN2 hm lift' with h0 | hself
  · exfalso
    have hneg0 : -(ThetaBordismGroup.mk sL : ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) = 0 :=
      hneg_eq.trans h0
    exact s1LieSpinThetaManifoldK_ne_zero k N m (by omega) hN2 (neg_eq_zero.mp hneg0)
  · have hneg_self : -(ThetaBordismGroup.mk sL : ThetaBordismGroup 1 k N (spin1_h2 hk) hN2 (spinStructure k N m) PUnit.{u + 1}) =
        ThetaBordismGroup.mk sL := hneg_eq.trans hself
    exact (congrArg (· + ThetaBordismGroup.mk sL) hneg_self.symm).trans (neg_add_cancel _)

/-- Smooth splitting diffeomorphism `Fin (r + 1) × S¹ ≃ₘ^∞ S¹ ⊕ (Fin r × S¹)`. -/
private def finSphereDiffeoSplit (r : ℕ) :
    Diffeomorph (𝓡 1) (𝓡 1) (Fin (r + 1) × SmoothSphere 1) (SmoothSphere 1 ⊕ (Fin r × SmoothSphere 1)) ∞ where
  toFun p := Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j, p.2)) p.1
  invFun := Sum.elim (fun x => (0, x)) (fun q => (q.1.succ, q.2))
  left_inv p := by rcases p with ⟨i, x⟩; exact Fin.cases rfl (fun _ => rfl) i
  right_inv q := by cases q <;> rfl
  contMDiff_toFun := contMDiff_finProd_elim fun i => by
    refine Fin.cases (ContMDiff.inl (I := 𝓡 1)) (fun j => ContMDiff.inr.comp (contMDiff_finProd_mk j)) i
  contMDiff_invFun := (contMDiff_finProd_mk (0 : Fin (r + 1))).sumElim
    (contMDiff_finProd_elim fun j => contMDiff_finProd_mk j.succ)

/-- Disjoint smooth embedding of `Fin r × S¹` into `ℝ^{1 + k}` by shifting along `e₀`. -/
private def finSphereEmbed (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    Fin r × SmoothSphere 1 → EuclideanSpace ℝ (Fin (1 + k)) :=
  fun p => s1Embed k hk p.2 + (3 * (p.1.1 : ℝ)) • EuclideanSpace.single (0 : Fin (1 + k)) 1

private lemma finSphereEmbed_smooth (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    ContMDiff (𝓡 1) (𝓡 (1 + k)) ∞ (finSphereEmbed k hk r) :=
  contMDiff_finProd_elim fun i => (contMDiff_s1Embed k hk).add
    (contMDiff_const (c := (3 * (i.1 : ℝ)) • EuclideanSpace.single (0 : Fin (1 + k)) 1))

private lemma finSphereEmbed_inj (k : ℕ) (hk : 1 ≤ k) (r : ℕ) : Injective (finSphereEmbed k hk r) := by
  intro ⟨i, x⟩ ⟨j, y⟩ h
  have h0 : x.1 0 + 3 * (i.1 : ℝ) = y.1 0 + 3 * (j.1 : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + k)) => v 0) h
    have hlt0 : (0 : Fin (1 + k)).1 < 2 := by dsimp; omega
    simpa [finSphereEmbed, s1Embed, padVec_apply_lt (by omega : 2 ≤ 1 + k) _ hlt0] using this
  have hbd : ∀ z : SmoothSphere 1, |z.1 0| ≤ 1 := fun z => by
    have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (norm_eq_of_mem_sphere z); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [sq] using this
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hij : i = j := by
    apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      linarith [(abs_le.mp (hbd x)).2, (abs_le.mp (hbd y)).1]
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      linarith [(abs_le.mp (hbd x)).1, (abs_le.mp (hbd y)).2]
  subst hij
  exact Prod.ext rfl (injective_s1Embed k hk (add_right_cancel h))

private lemma finSphereEmbed_imm (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (p : Fin r × SmoothSphere 1) :
    Injective (mfderiv (𝓡 1) (𝓡 (1 + k)) (finSphereEmbed k hk r) p) := by
  have hmk : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x : SmoothSphere 1 => (p.1, x)) := contMDiff_finProd_mk p.1
  have hcomp := mfderiv_comp p.2 ((finSphereEmbed_smooth k hk r (p.1, p.2)).mdifferentiableAt (by simp))
    ((hmk p.2).mdifferentiableAt (by simp))
  have hsh : mfderiv (𝓡 1) (𝓡 (1 + k)) (finSphereEmbed k hk r ∘ fun x => (p.1, x)) p.2 =
      mfderiv (𝓡 1) (𝓡 (1 + k)) (s1Embed k hk) p.2 := by
    have h1 := ((contMDiff_s1Embed k hk p.2).mdifferentiableAt (by simp)).hasMFDerivAt
    have hadd := ((hasFDerivAt_id (s1Embed k hk p.2)).add_const
      ((3 * (p.1.1 : ℝ)) • EuclideanSpace.single (0 : Fin (1 + k)) 1)).hasMFDerivAt.comp p.2 h1
    ext v; exact congrArg (fun L => L v) hadd.mfderiv
  have hsnd : ContMDiff (𝓡 1) (𝓡 1) ∞ (Prod.snd : Fin r × SmoothSphere 1 → SmoothSphere 1) := contMDiff_finProd_snd
  have hinv := mfderiv_comp p ((hmk p.2).mdifferentiableAt (by simp)) ((hsnd p).mdifferentiableAt (by simp))
  have hev : ((fun x => (p.1, x)) ∘ (Prod.snd : Fin r × SmoothSphere 1 → SmoothSphere 1)) =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_discrete ({p.1} : Set (Fin r))).prod isOpen_univ |>.mem_nhds ⟨rfl, trivial⟩] with q hq
    exact Prod.ext hq.1.symm rfl
  rw [hev.mfderiv_eq, mfderiv_id] at hinv
  intro w₁ w₂ hw
  have h1 : ∀ w : TangentSpace (𝓡 1) p,
      (mfderiv (𝓡 1) (𝓡 (1 + k)) (s1Embed k hk) p.2 (mfderiv (𝓡 1) (𝓡 1) Prod.snd p w) : EuclideanSpace ℝ (Fin (1 + k))) =
        mfderiv (𝓡 1) (𝓡 (1 + k)) (finSphereEmbed k hk r) p w := fun w => by
    have ha := congrArg (fun L => L (mfderiv (𝓡 1) (𝓡 1) Prod.snd p w)) (hsh.symm.trans hcomp)
    have hb := congrArg (fun L : TangentSpace (𝓡 1) p →L[ℝ] TangentSpace (𝓡 1) p => L w) hinv
    exact ha.trans (congrArg (mfderiv (𝓡 1) (𝓡 (1 + k)) (finSphereEmbed k hk r) p) hb.symm)
  have h2 := s1Embed_imm k hk p.2 ((h1 w₁).trans (hw.trans (h1 w₂).symm))
  exact (congrArg (fun L : TangentSpace (𝓡 1) p →L[ℝ] TangentSpace (𝓡 1) p => L w₁) hinv).trans
    ((congrArg _ h2).trans (congrArg (fun L : TangentSpace (𝓡 1) p →L[ℝ] TangentSpace (𝓡 1) p => L w₂) hinv).symm)

/-- Every element of `Ω₁^{Spin(k, N, m)}(pt)` (`2 < k`, `k + 3 ≤ N`, `2 ≤ m`) equals either `0`
or `[s1LieSpinThetaManifoldK]`. -/
theorem thetaBordismGroup_spin1_eq_zero_or_s1Lie (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m)
    (x : ThetaBordismGroup 1 k N (spin1_h2 hk) (spin1_hN2 hN) (spinStructure k N m) PUnit) :
    x = 0 ∨ x = ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m (by omega) (by omega)) := by
  have hN2 : 1 + k + 2 ≤ N := spin1_hN2 hN
  have h2 : 2 ≤ 1 + k := spin1_h2 hk
  have hind : ∀ (r : ℕ) (s : ThetaSingularManifold 1 k N (by omega) (spinStructure k N m) PUnit),
      Nonempty (Diffeomorph (𝓡 1) (𝓡 1) s.M (Fin r × SmoothSphere 1) ∞) →
      (ThetaBordismGroup.mk s : ThetaBordismGroup 1 k N h2 hN2 (spinStructure k N m) PUnit) = 0 ∨
        (ThetaBordismGroup.mk s : ThetaBordismGroup 1 k N h2 hN2 (spinStructure k N m) PUnit) =
        ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m (by omega) (by omega)) := by
    intro r; induction r with
    | zero =>
      intro s ⟨d⟩
      left
      have he : IsEmpty s.M := ⟨fun z => (d z).1.elim0⟩
      let d0 : Diffeomorph (𝓡 1) (𝓡 1) s.M PEmpty ∞ :=
        { toFun := fun z => (he.false z).elim
          invFun := fun z => z.elim
          left_inv := fun z => (he.false z).elim
          right_inv := fun z => z.elim
          contMDiff_toFun := fun z => (he.false z).elim
          contMDiff_invFun := fun z => z.elim }
      exact ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega) d0
        (fun z => (he.false z).elim) (fun z => (he.false z).elim) (fun z => (he.false z).elim)⟩
    | succ r ih =>
      intro s ⟨d⟩
      obtain ⟨lift₁, lift₂, hsplit⟩ := thetaBordismGroup_sum_split (by omega : 1 + 1 < k) (h2 := h2) (hN2 := hN2) s
        (d.trans (finSphereDiffeoSplit r))
        (s1Embed k (by omega)) (contMDiff_s1Embed k (by omega)) (injective_s1Embed k (by omega)) (s1Embed_imm k (by omega))
        (finSphereEmbed k (by omega) r) (finSphereEmbed_smooth k (by omega) r) (finSphereEmbed_inj k (by omega) r) (finSphereEmbed_imm k (by omega) r)
      have h1 := thetaBordismGroup_s1_eq_zero_or_s1Lie hk hN2 hm lift₁
      have h2' := ih
        { M := Fin r × SmoothSphere 1, e := finSphereEmbed k (by omega) r,
          e_smooth := finSphereEmbed_smooth k (by omega) r, e_inj := finSphereEmbed_inj k (by omega) r,
          e_imm := finSphereEmbed_imm k (by omega) r,
          f := s.f.comp ⟨fun y => (d.trans (finSphereDiffeoSplit r)).symm (Sum.inr y),
            (d.trans (finSphereDiffeoSplit r)).symm.continuous.comp continuous_inr⟩,
          lift := lift₂ }
        ⟨Diffeomorph.refl (𝓡 1) (Fin r × SmoothSphere 1) ∞⟩
      have hf1 : s.f.comp ⟨fun x => (d.trans (finSphereDiffeoSplit r)).symm (Sum.inl x),
          (d.trans (finSphereDiffeoSplit r)).symm.continuous.comp continuous_inl⟩ = ContinuousMap.const (SmoothSphere 1) PUnit.unit := by ext
      rw [hsplit, hf1]
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
      · left; rw [h1, h2', add_zero]
      · right; rw [h1, h2', zero_add]
      · right; rw [h1, h2', add_zero]
      · left; rw [h1, h2']; exact thetaBordismGroup_s1Lie_add_self k N m hk hN2 hm
  exact Quotient.inductionOn' x fun s => hind _ s (compact_closed_oneManifold_diffeo_fin_spheres s.M).choose_spec

end GlobalClassification

/-! ### 3. Bijectivity, `Ω₁^{Spin(k, N, m)}(pt) ≃+ ZMod 2`, and `π_{1+k}(MSpin) ≃+ ZMod 2` -/

section MainTheorems

/-- `thetaToSpinBordism1Hom` is bijective in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`. -/
theorem thetaToSpinBordism1Hom_bijective (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    Function.Bijective (thetaToSpinBordism1Hom k N m (spin1_h2 hk) (spin1_hN2 hN)) := by
  refine ⟨fun x y hxy => ?_, thetaToSpinBordism1Hom_surjective k N m (by omega) (spin1_hN2 hN)⟩
  rcases thetaBordismGroup_spin1_eq_zero_or_s1Lie k N m hk hN hm x with rfl | rfl <;>
    rcases thetaBordismGroup_spin1_eq_zero_or_s1Lie k N m hk hN hm y with rfl | rfl
  · rfl
  · exfalso; rw [map_zero, thetaToSpinBordism1Hom_s1Lie] at hxy; exact spinBordism1Class_lie_ne_zero hxy.symm
  · exfalso; rw [map_zero, thetaToSpinBordism1Hom_s1Lie] at hxy; exact spinBordism1Class_lie_ne_zero hxy
  · rfl

/-- Canonical group isomorphism `SpinBordismGroup1 ≃+ Ω₁^{Spin(k, N, m)}(pt)`. -/
def spinBordism1ToThetaEquiv (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    SpinBordismGroup1 ≃+ ThetaBordismGroup 1 k N (spin1_h2 hk) (spin1_hN2 hN) (spinStructure k N m) PUnit :=
  (AddEquiv.ofBijective (thetaToSpinBordism1Hom k N m (spin1_h2 hk) (spin1_hN2 hN))
    (thetaToSpinBordism1Hom_bijective k N m hk hN hm)).symm

/-- Canonical comparison homomorphism `SpinBordismGroup1 →+ Ω₁^{Spin(k, N, m)}(pt)`. -/
def spinBordism1ToThetaHom (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    SpinBordismGroup1 →+ ThetaBordismGroup 1 k N (spin1_h2 hk) (spin1_hN2 hN) (spinStructure k N m) PUnit :=
  (spinBordism1ToThetaEquiv k N m hk hN hm).toAddMonoidHom

/-- The geometric-to-tangential comparison homomorphism `Ω₁^Spin →+ Ω₁^{Spin(k, N, m)}(pt)` is
bijective in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`. -/
theorem spinBordism1ToThetaHom_bijective (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    Function.Bijective (spinBordism1ToThetaHom k N m hk hN hm) :=
  (spinBordism1ToThetaEquiv k N m hk hN hm).bijective

/-- `Ω₁^{Spin(k, N, m)}(pt) ≃+ ZMod 2` in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`. -/
def thetaBordismSpin1EquivZMod2 (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    ThetaBordismGroup 1 k N (spin1_h2 hk) (spin1_hN2 hN) (spinStructure k N m) PUnit ≃+ ZMod 2 :=
  (spinBordism1ToThetaEquiv k N m hk hN hm).symm.trans
    (AddEquiv.ofBijective spinBordism1ParityHom omegaSpin1_iso_zmod2.1)

/-- `π_{1+k}(MSpin(k, N, m)) ≃+ ZMod 2` in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`,
combining `thetaBordismSpin1EquivZMod2` with the Pontryagin–Thom isomorphism
`thetaPontryaginThomPointEquiv`. -/
def piSpin1EquivZMod2 (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (spin1_h2 hk)
    PointedHomotopyGroup (1 + k) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)) ≃+ ZMod 2 :=
  letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (spin1_h2 hk)
  (thetaPontryaginThomPointEquiv.{0} 1 k N (spin1_h2 hk) (spin1_hN2 hN) (spinStructure k N m)).symm.trans
    (thetaBordismSpin1EquivZMod2 k N m hk hN hm)

end MainTheorems

/-! ### 4. Concrete Non-Vacuous Sanity Checks -/

section SanityChecks

theorem spinBordism1ToThetaHom_bounding_eq_zero (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    spinBordism1ToThetaHom k N m hk hN hm (spinBordism1Class SpinManifold1.boundingSpinCircleManifold) = 0 := by
  rw [spinBordism1_boundingSpinCircle_eq_zero, map_zero]

theorem spinBordism1ToThetaHom_lie_eq_s1Lie (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    spinBordism1ToThetaHom k N m hk hN hm (spinBordism1Class SpinManifold1.lieSpinCircleManifold) =
      ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m (by omega) (by omega)) := by
  apply (thetaToSpinBordism1Hom_bijective k N m hk hN hm).1
  unfold spinBordism1ToThetaHom spinBordism1ToThetaEquiv
  change (AddEquiv.ofBijective (thetaToSpinBordism1Hom k N m (spin1_h2 hk) (spin1_hN2 hN))
      (thetaToSpinBordism1Hom_bijective k N m hk hN hm))
      ((AddEquiv.ofBijective (thetaToSpinBordism1Hom k N m (spin1_h2 hk) (spin1_hN2 hN))
        (thetaToSpinBordism1Hom_bijective k N m hk hN hm)).symm
        (spinBordism1Class SpinManifold1.lieSpinCircleManifold)) = _
  rw [AddEquiv.apply_symm_apply, thetaToSpinBordism1Hom_s1Lie]

theorem spinBordism1ToThetaHom_lie_ne_zero (k N m : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    spinBordism1ToThetaHom k N m hk hN hm (spinBordism1Class SpinManifold1.lieSpinCircleManifold) ≠ 0 := by
  rw [spinBordism1ToThetaHom_lie_eq_s1Lie]
  exact s1LieSpinThetaManifoldK_ne_zero k N m (by omega) (by omega)

/-- Concrete witness at `(k, N, m) = (3, 6, 2)`: `π₄(MSpin(3, 6, 2)) ≃+ ZMod 2` and is nontrivial. -/
theorem piSpin1_three_six_two_nontrivial :
    letI : Nontrivial (Fin (1 + 3)) := fin_nontrivial_of_two_le (by omega)
    Nontrivial (PointedHomotopyGroup (1 + 3)
      (Mθ (spinStructure 3 6 2)) (mthetaBase (spinStructure 3 6 2))) := by
  let _ : Nontrivial (Fin (1 + 3)) := fin_nontrivial_of_two_le (by omega)
  let e := piSpin1EquivZMod2 3 6 2 (by omega) (by omega) (by omega)
  exact ⟨e.symm 0, e.symm 1, fun h => by have := e.symm.injective h; exact zero_ne_one this⟩

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.Theta
