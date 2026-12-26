/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenSU2Spin4Map
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum

/-!
# 4-Sphere Suspension into `(ℍℙ¹)_+ ∧ Y` and `ℍℙ¹ ↪ ℍℙ^n` Disk-Bundle Compatibility

Constructs the `ℍℙ¹` cell-compatibility and 4-sphere suspension machinery for `(ℍℙ^n)_+ ∧ MSpin`:

1. **Disk-bundle compatibility (`hpDiskPt`, `thomTautQuatLineHomeomorphQuatProj_hpDiskPt`,
   `hpOneIncl_hpBasepoint`, `hpOneIncl_thomTautQuatLine`):** identifies the canonical cell of
   `ℍℙ^{k0+1} ≃ Th(γ_ℍ)` along `hpOneIncl : ℍℙ¹ ↪ ℍℙ^{k0+1}`.
2. **4-sphere suspension (`hpCubeMap`, `hpOneSusp4GenLoop`, `hpOneSusp4Hom`):** constructs the
   homomorphism `π_{1+k}(Y) →+ π_{5+k}((ℍℙ¹)_+ ∧ Y)` for `1 ≤ k`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology Topology.Homotopy
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### 1. `ℍℙ¹ ↪ ℍℙ^n` Disk-Bundle Compatibility -/

section DiskCompat

/-- Point in the unit disk bundle of `TautQuatLineFiber k0` over `hpBasepoint k0` with coordinate `c ∈ ℍ`. -/
def hpDiskPt (k0 : ℕ) (c : ℍ) (hc : ‖c‖ ≤ 1) :
    DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) :=
  ⟨Bundle.TotalSpace.mk (hpBasepoint k0)
    ⟨quatRightMul (quatSphereBasepoint k0).1 c, rightMul_mem_tautQuatSubmodule k0 (quatSphereBasepoint k0) c⟩,
    by change ‖quatRightMul (quatSphereBasepoint k0).1 c‖ ≤ 1
       rw [norm_quatRightMul, norm_eq_of_mem_sphere (quatSphereBasepoint k0), one_mul]; exact hc⟩

lemma thomTautQuatLineHomeomorphQuatProj_base (k0 : ℕ) :
    thomTautQuatLineHomeomorphQuatProj k0
      (thomBasepoint (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) = hpBasepoint (k0 + 1) := rfl

lemma thomTautQuatLineHomeomorphQuatProj_hpDiskPt (k0 : ℕ) (c : ℍ) (hc : ‖c‖ ≤ 1) :
    thomTautQuatLineHomeomorphQuatProj k0 (thomMk (hpDiskPt k0 c hc)) =
      hpProj (k0 + 1) ⟨WithLp.toLp 2 (Fin.cons (α := fun _ => ℍ) (star c) fun j : Fin (k0 + 1) =>
          Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j), by
        have hsq1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(WithLp.toLp 2 (Fin.cons (α := fun _ => ℍ) (star c) fun j : Fin (k0 + 1) =>
            Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j) : QuatSpace (k0 + 2))‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin (k0 + 1), ‖Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
            have hn := congrArg (· ^ 2) (norm_eq_of_mem_sphere (quatSphereBasepoint k0))
            rw [PiLp.norm_sq_eq_of_L2] at hn
            calc ∑ j : Fin (k0 + 1), ‖Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j‖ ^ 2
                = ∑ j : Fin (k0 + 1), (1 - ‖c‖ ^ 2) * ‖(quatSphereBasepoint k0).1 j‖ ^ 2 :=
                  Finset.sum_congr rfl fun j _ => by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq1)]
              _ = (1 - ‖c‖ ^ 2) * ∑ j : Fin (k0 + 1), ‖(quatSphereBasepoint k0).1 j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = 1 - ‖c‖ ^ 2 := by rw [hn]; ring
          simp only [Fin.cons_zero, Fin.cons_succ, Quaternion.norm_star]; rw [hrest]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => ℍ) (star c) fun j : Fin (k0 + 1) =>
          Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j) : QuatSpace (k0 + 2))]⟩ := by
  unfold thomTautQuatLineHomeomorphQuatProj
  dsimp only [Continuous.homeoOfEquivCompactToT2, Homeomorph.homeomorph_mk_coe, Equiv.ofBijective_apply,
    thomLift, thomMk, Quotient.lift_mk]
  have hp_spec : ∃ a : QuatSphere k0 × Metric.closedBall (0 : ℍ) 1,
      (⟨Bundle.TotalSpace.mk (hpProj k0 a.1) ⟨quatRightMul a.1.1 a.2.1, rightMul_mem_tautQuatSubmodule k0 a.1 a.2.1⟩,
        by change ‖quatRightMul a.1.1 a.2.1‖ ≤ 1
           rw [norm_quatRightMul, norm_eq_of_mem_sphere a.1, one_mul]
           have h2 := a.2.2; rwa [Metric.mem_closedBall, dist_zero_right] at h2⟩ :
        DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) = hpDiskPt k0 c hc :=
    ⟨(quatSphereBasepoint k0, ⟨c, by rwa [Metric.mem_closedBall, dist_zero_right]⟩), rfl⟩
  set p := Classical.choose hp_spec
  have hp := Classical.choose_spec hp_spec
  obtain ⟨u, hu⟩ := hpProj_eq_iff.mp (congrArg (fun d => d.1.1) hp)
  have hv : quatRightMul p.1.1 p.2.1 = quatRightMul (quatSphereBasepoint k0).1 c := congrArg (fun d => d.1.2.1) hp
  have hc_eq : p.2.1 = u.1 * c := by
    rw [← hu, quatRightMul_mul] at hv; exact quatRightMul_injective_right (ne_zero_of_mem_unit_sphere p.1) hv
  have hc_norm : ‖p.2.1‖ = ‖c‖ := by rw [hc_eq, norm_mul, norm_eq_of_mem_sphere u, one_mul]
  refine hpProj_eq_iff.mpr ⟨u, PiLp.ext fun k => Fin.cases ?_ (fun j => ?_) k⟩
  · change star p.2.1 * u.1 = star c; rw [hc_eq, star_mul, mul_assoc, unitQuat_star_mul, mul_one]
  · change (Real.sqrt (1 - ‖p.2.1‖ ^ 2) • p.1.1 j) * u.1 = Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j
    rw [hc_norm, smul_mul_assoc]; exact congrArg (Real.sqrt (1 - ‖c‖ ^ 2) • ·) (congrArg (fun v : QuatSpace (k0 + 1) => v j) hu)

lemma hpOneIncl_hpBasepoint (k0 : ℕ) :
    hpOneIncl (k0 + 1) (Nat.succ_pos k0) (hpBasepoint 1) = hpBasepoint (k0 + 1) := by
  change hpProj (k0 + 1) (hpOneSphereIncl (k0 + 1) _ (quatSphereBasepoint 1)) = hpProj (k0 + 1) (quatSphereBasepoint (k0 + 1))
  congr 1; apply Subtype.ext; apply PiLp.ext; intro i
  change (if hi : i.1 < 2 then (Pi.single (M := fun _ : Fin 2 => ℍ) 0 (1 : ℍ)) ⟨i.1, hi⟩ else 0) =
    (Pi.single (M := fun _ : Fin (k0 + 2) => ℍ) 0 (1 : ℍ)) i
  by_cases h0 : i = 0
  · subst h0; simp
  · have hne : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (k0 + 2) => ℍ) h0]; split_ifs with hi
    · exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℍ) (fun h : (⟨i.1, hi⟩ : Fin 2) = 0 => hne (congrArg Fin.val h)) 1
    · rfl

lemma hpOneIncl_thomTautQuatLine (k0 : ℕ) (c : ℍ) (hc : ‖c‖ ≤ 1) :
    hpOneIncl (k0 + 1) (Nat.succ_pos k0) (thomTautQuatLineHomeomorphQuatProj 0 (thomMk (hpDiskPt 0 c hc))) =
      thomTautQuatLineHomeomorphQuatProj k0 (thomMk (hpDiskPt k0 c hc)) := by
  rw [thomTautQuatLineHomeomorphQuatProj_hpDiskPt 0 c hc, thomTautQuatLineHomeomorphQuatProj_hpDiskPt k0 c hc,
    hpOneIncl_mk]
  congr 1; apply Subtype.ext; apply PiLp.ext; intro i
  change (if hi : i.1 < 2 then (Fin.cons (α := fun _ => ℍ) (star c) (fun j : Fin 1 => Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint 0).1 j)) ⟨i.1, hi⟩ else 0) =
    (Fin.cons (α := fun _ => ℍ) (star c) (fun j : Fin (k0 + 1) => Real.sqrt (1 - ‖c‖ ^ 2) • (quatSphereBasepoint k0).1 j)) i
  refine Fin.cases (by simp) (fun j => ?_) i
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp [quatSphereBasepoint]
  · rw [dif_neg (by dsimp; omega)]; simp [quatSphereBasepoint]

end DiskCompat

/-! ### 2. The 4-Sphere Suspension Homomorphism `hpOneSusp4Hom` -/

section HPOneSusp4

/-- Max-norm radius `max_j |2 u_j - 1| ∈ [0, 1]` on the 4-cube `I^4`. -/
def cube4Radius (u : Fin 4 → I) : ℝ :=
  max (max |2 * (u 0).1 - 1| |2 * (u 1).1 - 1|) (max |2 * (u 2).1 - 1| |2 * (u 3).1 - 1|)

lemma continuous_cube4Radius : Continuous cube4Radius :=
  (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub continuous_const).abs.max
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 1))).sub continuous_const).abs).max
  (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 2))).sub continuous_const).abs.max
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 3))).sub continuous_const).abs)

lemma cube4Radius_nonneg (u : Fin 4 → I) : 0 ≤ cube4Radius u :=
  le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (le_max_left _ _)

lemma cube4Radius_le_one (u : Fin 4 → I) : cube4Radius u ≤ 1 := by
  have hb : ∀ j : Fin 4, |2 * (u j).1 - 1| ≤ 1 := fun j => abs_le.mpr ⟨by linarith [(u j).2.1], by linarith [(u j).2.2]⟩
  exact max_le (max_le (hb 0) (hb 1)) (max_le (hb 2) (hb 3))

lemma cube4Radius_eq_one_of_bdry {u : Fin 4 → I} (hu : u ∈ Cube.boundary (Fin 4)) : cube4Radius u = 1 := by
  rcases hu with ⟨j, hj⟩
  have hj1 : |2 * (u j).1 - 1| = 1 := hj.elim (fun h => by simp [h]) (fun h => by simp [h]; norm_num)
  refine le_antisymm (cube4Radius_le_one u) ?_
  fin_cases j
  · exact hj1 ▸ (le_max_left _ _).trans (le_max_left _ _)
  · exact hj1 ▸ (le_max_right _ _).trans (le_max_left _ _)
  · exact hj1 ▸ (le_max_left _ _).trans (le_max_right _ _)
  · exact hj1 ▸ (le_max_right _ _).trans (le_max_right _ _)

/-- Quaternion clamped to the closed unit ball `‖c‖ ≤ 1`. -/
def clampQuat (q : ℍ) : ℍ := if ‖q‖ ≤ 1 then q else ‖q‖⁻¹ • q

lemma norm_clampQuat_le (q : ℍ) : ‖clampQuat q‖ ≤ 1 := by
  unfold clampQuat; split_ifs with h
  · exact h
  · have hpos : 0 < ‖q‖ := by linarith [not_le.mp h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

lemma norm_clampQuat_eq_one_of_ge {q : ℍ} (hq : 1 ≤ ‖q‖) : ‖clampQuat q‖ = 1 := by
  unfold clampQuat; split_ifs with h
  · exact le_antisymm h hq
  · have hpos : 0 < ‖q‖ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

lemma clampQuat_eq_self_of_le {q : ℍ} (hq : ‖q‖ ≤ 1) : clampQuat q = q := if_pos hq

lemma continuous_clampQuat : Continuous clampQuat := by
  have h1 : Continuous (fun q : ℍ => (1 / max 1 ‖q‖) • q) :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).smul continuous_id
  refine h1.congr fun q => ?_
  unfold clampQuat; split_ifs with h
  · rw [max_eq_left h, div_one, one_smul]
  · rw [max_eq_right (le_of_not_ge h), one_div]

/-- Raw quaternion from `u : Fin 4 → I` with scale factor `scale`: `scale · (2 u_0 - 1, ..., 2 u_3 - 1)`. -/
def cube4ToQuat (scale : ℝ) (u : Fin 4 → I) : ℍ :=
  ⟨scale * (2 * (u 0).1 - 1), scale * (2 * (u 1).1 - 1), scale * (2 * (u 2).1 - 1), scale * (2 * (u 3).1 - 1)⟩

lemma continuous_cube4ToQuat : Continuous (fun p : ℝ × (Fin 4 → I) => cube4ToQuat p.1 p.2) := by
  have h : Continuous (fun p : ℝ × (Fin 4 → I) => Quaternion.linearIsometryEquivTuple.symm
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm fun j : Fin 4 => p.1 * (2 * (p.2 j).1 - 1))) :=
    Quaternion.linearIsometryEquivTuple.symm.continuous.comp <|
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun j : Fin 4 =>
        continuous_fst.mul ((continuous_const.mul (continuous_subtype_val.comp
          ((continuous_apply j).comp continuous_snd))).sub continuous_const)
  exact h.congr fun p => by
    apply Quaternion.linearIsometryEquivTuple.injective; rw [LinearIsometryEquiv.apply_symm_apply]
    ext j; fin_cases j <;> rfl

lemma norm_cube4ToQuat_ge (scale : ℝ) (u : Fin 4 → I) :
    scale * cube4Radius u ≤ ‖cube4ToQuat scale u‖ := by
  have hcoord : ∀ j : Fin 4, scale * |2 * (u j).1 - 1| ≤ ‖cube4ToQuat scale u‖ := fun j => by
    have hsq : ‖cube4ToQuat scale u‖ ^ 2 = ∑ i : Fin 4, (scale * (2 * (u i).1 - 1)) ^ 2 := by
      rw [← Quaternion.linearIsometryEquivTuple.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [cube4ToQuat, Real.norm_eq_abs, sq_abs]; rfl
    have hle : (scale * |2 * (u j).1 - 1|) ^ 2 ≤ ‖cube4ToQuat scale u‖ ^ 2 := by
      rw [hsq, mul_pow, sq_abs, ← mul_pow]
      exact Finset.single_le_sum (f := fun i : Fin 4 => (scale * (2 * (u i).1 - 1)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [norm_nonneg (cube4ToQuat scale u)]
  have hm : ∀ a b c : ℝ, scale * a ≤ c → scale * b ≤ c → scale * max a b ≤ c := fun a b c ha hb => by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha
  exact hm _ _ _ (hm _ _ _ (hcoord 0) (hcoord 1)) (hm _ _ _ (hcoord 2) (hcoord 3))

/-- Continuous map `I^4 → ℍℙ^{k0+1}` via `Th(γ_ℍ)` sending `scale · cube4Radius u ≥ 1` to `hpBasepoint (k0 + 1)`. -/
def hpCubeMap (k0 : ℕ) (scale : ℝ) : C(Fin 4 → I, QuatProjManifold (k0 + 1)) where
  toFun u := thomTautQuatLineHomeomorphQuatProj k0 (thomMk (hpDiskPt k0 (clampQuat (cube4ToQuat scale u)) (norm_clampQuat_le _)))
  continuous_toFun := (thomTautQuatLineHomeomorphQuatProj k0).continuous.comp <| continuous_thomMk.comp <| by
    have hbase : Continuous (fun u : Fin 4 → I => (hpDiskPt k0 (clampQuat (cube4ToQuat scale u)) (norm_clampQuat_le _)).1) :=
      (isInducing_hpTautEmbed k0).continuous_iff.mpr <| continuous_const.prodMk <|
        continuous_quatRightMul continuous_const (continuous_clampQuat.comp
          (continuous_cube4ToQuat.comp (continuous_const.prodMk continuous_id)))
    exact hbase.subtype_mk _

lemma hpCubeMap_of_ge_one {k0 : ℕ} {scale : ℝ} {u : Fin 4 → I}
    (hge : 1 ≤ scale * cube4Radius u) : hpCubeMap k0 scale u = hpBasepoint (k0 + 1) := by
  dsimp only [hpCubeMap, ContinuousMap.coe_mk]
  rw [thomMk_eq_basepoint_of_norm_eq_one _ (by
    change ‖quatRightMul (quatSphereBasepoint k0).1 (clampQuat (cube4ToQuat scale u))‖ = 1
    rw [norm_quatRightMul, norm_eq_of_mem_sphere (quatSphereBasepoint k0), one_mul]
    exact norm_clampQuat_eq_one_of_ge (hge.trans (norm_cube4ToQuat_ge scale u)))]
  rfl

lemma hpOneIncl_hpCubeMap (k0 : ℕ) (scale : ℝ) (u : Fin 4 → I) :
    hpOneIncl (k0 + 1) (Nat.succ_pos k0) (hpCubeMap 0 scale u) = hpCubeMap k0 scale u :=
  hpOneIncl_thomTautQuatLine k0 (clampQuat (cube4ToQuat scale u)) (norm_clampQuat_le _)

/-- Split `t : Fin (5 + k) → I` into its `Fin (1 + k)` prefix and `Fin 4` suffix. -/
def splitPrefix {k : ℕ} (t : Fin (5 + k) → I) : Fin (1 + k) → I := fun i => t ⟨i.1, by omega⟩
def splitSuffix {k : ℕ} (t : Fin (5 + k) → I) : Fin 4 → I := fun j => t ⟨1 + k + j.1, by omega⟩

/-- Folded `s`-coordinate in `I` for `hpOneSusp4GenLoop`. -/
def susp4FoldS (s : I) (u : Fin 4 → I) : I :=
  Set.projIcc 0 1 zero_le_one (min 1 (2 - 2 * cube4Radius u) * (if s.1 ≤ 1 / 2 then 2 * s.1 else 2 - 2 * s.1))

lemma continuous_susp4FoldS : Continuous (fun p : I × (Fin 4 → I) => susp4FoldS p.1 p.2) :=
  continuous_projIcc.comp <| (continuous_const.min (continuous_const.sub (continuous_const.mul
    (continuous_cube4Radius.comp continuous_snd)))).mul <|
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).if_le
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by dsimp at hp ⊢; linarith)

/-- Folded prefix coordinate `Fin (1 + k) → I` from `t : Fin (5 + k) → I`. -/
def susp4FoldPrefix {k : ℕ} (t : Fin (5 + k) → I) : Fin (1 + k) → I :=
  fun i => if i.1 = 0 then susp4FoldS (t (0 : Fin (5 + k))) (splitSuffix t) else t ⟨i.1, by omega⟩

lemma continuous_splitSuffix {k : ℕ} : Continuous (splitSuffix (k := k)) :=
  continuous_pi fun j => continuous_apply (⟨1 + k + j.1, by omega⟩ : Fin (5 + k))

lemma continuous_susp4FoldPrefix {k : ℕ} : Continuous (susp4FoldPrefix (k := k)) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i.1 = 0
  · refine (Continuous.comp (f := fun t : Fin (5 + k) → I => (t (0 : Fin (5 + k)), splitSuffix t))
      (g := fun p : I × (Fin 4 → I) => susp4FoldS p.1 p.2)
      continuous_susp4FoldS ((continuous_apply (0 : Fin (5 + k))).prodMk continuous_splitSuffix)).congr fun t => ?_
    exact (if_pos hi).symm
  · refine (continuous_apply (⟨i.1, by omega⟩ : Fin (5 + k))).congr fun t => (if_neg hi).symm

lemma susp4FoldPrefix_bdry {k : ℕ} {t : Fin (5 + k) → I} (ht : t ∈ Cube.boundary (Fin (5 + k))) :
    susp4FoldPrefix t ∈ Cube.boundary (Fin (1 + k)) := by
  have hfold_zero : ∀ {s : I} {u : Fin 4 → I}, (s = 0 ∨ s = 1 ∨ u ∈ Cube.boundary (Fin 4)) →
      susp4FoldS s u = 0 := fun {s u} h => by
    refine Set.projIcc_of_le_left zero_le_one ?_
    rcases h with rfl | rfl | hu
    · simp
    · simp only [Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; norm_num
    · rw [cube4Radius_eq_one_of_bdry hu]; simp
  rcases ht with ⟨j, hj⟩
  by_cases hj0 : j.1 = 0
  · have hs : t (0 : Fin (5 + k)) = 0 ∨ t (0 : Fin (5 + k)) = 1 := by
      have : j = (0 : Fin (5 + k)) := Fin.ext hj0; rwa [← this]
    exact ⟨(0 : Fin (1 + k)), Or.inl (by
      simp only [susp4FoldPrefix, Fin.val_zero, ↓reduceIte]
      exact hfold_zero (hs.elim Or.inl (Or.inr ∘ Or.inl)))⟩
  · by_cases hjk : j.1 < 1 + k
    · exact ⟨⟨j.1, hjk⟩, by simpa [susp4FoldPrefix, hj0] using hj⟩
    · have hu : splitSuffix t ∈ Cube.boundary (Fin 4) :=
        ⟨⟨j.1 - (1 + k), by omega⟩, by
          have heq : (⟨1 + k + (j.1 - (1 + k)), by omega⟩ : Fin (5 + k)) = j := Fin.ext (by dsimp; omega)
          simpa [splitSuffix, heq] using hj⟩
      exact ⟨(0 : Fin (1 + k)), Or.inl (by
        simp only [susp4FoldPrefix, Fin.val_zero, ↓reduceIte]
        exact hfold_zero (Or.inr (Or.inr hu)))⟩

/-- 4-sphere suspension of a generalized loop `p : Ω^(Fin (1 + k)) Y y₀` into `(ℍℙ¹)_+ ∧ Y`. -/
def hpOneSusp4GenLoop {k : ℕ} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (p : Ω^ (Fin (1 + k)) Y y₀) :
    Ω^ (Fin (5 + k)) (HalfSmash (QuatProjManifold 1) Y y₀) (halfSmashBasepoint (QuatProjManifold 1) Y y₀) where
  val :=
    ⟨fun t => if (t (0 : Fin (5 + k))).1 ≤ 1 / 2 then
        halfSmashMk (hpCubeMap 0 2 (splitSuffix t)) (p (susp4FoldPrefix t))
      else halfSmashMk (hpBasepoint 1) (p (susp4FoldPrefix t)),
      (continuous_halfSmashMk.comp (((hpCubeMap 0 2).continuous.comp
          (continuous_pi fun j : Fin 4 => continuous_apply (⟨1 + k + j.1, by omega⟩ : Fin (5 + k)))).prodMk
          (p.1.continuous.comp continuous_susp4FoldPrefix))).if_le
        (continuous_halfSmashMk.comp (continuous_const.prodMk (p.1.continuous.comp continuous_susp4FoldPrefix)))
        (continuous_subtype_val.comp (continuous_apply (0 : Fin (5 + k)))) continuous_const fun t ht => by
        dsimp only [Function.comp_apply] at ht ⊢
        by_cases hr : cube4Radius (splitSuffix t) ≤ 1 / 2
        · have hs1 : susp4FoldS (t (0 : Fin (5 + k))) (splitSuffix t) = 1 :=
            Set.projIcc_of_right_le zero_le_one (by rw [min_eq_left (by linarith), if_pos (le_of_eq ht), ht]; norm_num)
          have hbd : p (susp4FoldPrefix t) = y₀ := p.2 _ ⟨(0 : Fin (1 + k)), Or.inr (by
            simp only [susp4FoldPrefix, Fin.val_zero, ↓reduceIte]; exact hs1)⟩
          change halfSmashMk _ (p (susp4FoldPrefix t)) = halfSmashMk _ (p (susp4FoldPrefix t))
          rw [hbd, halfSmashMk_base, halfSmashMk_base]
        · rw [hpCubeMap_of_ge_one (by linarith [not_le.mp hr])]; rfl⟩
  property := fun t ht => by
    have hpy : p (susp4FoldPrefix t) = y₀ := p.2 _ (susp4FoldPrefix_bdry ht)
    change (if _ then halfSmashMk _ (p (susp4FoldPrefix t)) else halfSmashMk _ (p (susp4FoldPrefix t))) = _
    rw [hpy, halfSmashMk_base, halfSmashMk_base, ite_self]

/-- Induced homomorphism `π_{1+k}(Y) →+ π_{5+k}((ℍℙ¹)_+ ∧ Y)` (`1 ≤ k`). -/
def hpOneSusp4Hom (k : ℕ) (hk : 1 ≤ k) {Y : Type*} [TopologicalSpace Y] (y₀ : Y) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega)
    letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
    PointedHomotopyGroup (1 + k) Y y₀ →+
      PointedHomotopyGroup (5 + k) (HalfSmash (QuatProjManifold 1) Y y₀) (halfSmashBasepoint (QuatProjManifold 1) Y y₀) :=
  letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega)
  letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
  MonoidHom.toAdditive
    { toFun := Quotient.lift (fun p => Quotient.mk _ (hpOneSusp4GenLoop p)) fun p q ⟨H⟩ => Quotient.sound
        ⟨{ toFun := fun st => if (st.2 (0 : Fin (5 + k))).1 ≤ 1 / 2 then
              halfSmashMk (hpCubeMap 0 2 (splitSuffix st.2)) (H (st.1, susp4FoldPrefix st.2))
            else halfSmashMk (hpBasepoint 1) (H (st.1, susp4FoldPrefix st.2))
           continuous_toFun := by
             have hH : Continuous (fun st : I × (Fin (5 + k) → I) => H (st.1, susp4FoldPrefix st.2)) :=
               H.continuous.comp (continuous_fst.prodMk (continuous_susp4FoldPrefix.comp continuous_snd))
             exact (continuous_halfSmashMk.comp (((hpCubeMap 0 2).continuous.comp
                 (continuous_pi fun j : Fin 4 => (continuous_apply (⟨1 + k + j.1, by omega⟩ : Fin (5 + k))).comp continuous_snd)).prodMk hH)).if_le
               (continuous_halfSmashMk.comp (continuous_const.prodMk hH))
               (continuous_subtype_val.comp ((continuous_apply (0 : Fin (5 + k))).comp continuous_snd))
               continuous_const fun st hst => by
               dsimp only [Function.comp_apply] at hst ⊢
               by_cases hr : cube4Radius (splitSuffix st.2) ≤ 1 / 2
               · have hs1 : susp4FoldS (st.2 (0 : Fin (5 + k))) (splitSuffix st.2) = 1 :=
                   Set.projIcc_of_right_le zero_le_one (by rw [min_eq_left (by linarith), if_pos (le_of_eq hst), hst]; norm_num)
                 have hbd0 : susp4FoldPrefix st.2 ∈ Cube.boundary (Fin (1 + k)) :=
                   ⟨(0 : Fin (1 + k)), Or.inr (by simp only [susp4FoldPrefix, Fin.val_zero, ↓reduceIte]; exact hs1)⟩
                 have hbd : H (st.1, susp4FoldPrefix st.2) = y₀ := (H.eq_fst st.1 hbd0).trans (p.2 _ hbd0)
                 rw [hbd, halfSmashMk_base, halfSmashMk_base]
               · rw [hpCubeMap_of_ge_one (by linarith [not_le.mp hr])]
           map_zero_left := fun t => by simp [H.apply_zero, hpOneSusp4GenLoop]
           map_one_left := fun t => by simp [H.apply_one, hpOneSusp4GenLoop]
           prop' := fun τ t ht => by
             have hbd := susp4FoldPrefix_bdry ht
             have h1 : H (τ, susp4FoldPrefix t) = y₀ := (H.eq_fst τ hbd).trans (p.2 _ hbd)
             have h2 : p (susp4FoldPrefix t) = y₀ := p.2 _ hbd
             change (if _ then halfSmashMk _ (H (τ, susp4FoldPrefix t)) else halfSmashMk _ (H (τ, susp4FoldPrefix t))) =
               (if _ then halfSmashMk _ (p (susp4FoldPrefix t)) else halfSmashMk _ (p (susp4FoldPrefix t)))
             rw [h1, h2] }⟩
      map_one' := by
        change Quotient.mk _ (hpOneSusp4GenLoop (GenLoop.const : Ω^ (Fin (1 + k)) Y y₀)) = Quotient.mk _ GenLoop.const
        congr 1; apply Subtype.ext; ext t
        change (if _ then halfSmashMk _ y₀ else halfSmashMk _ y₀) = _
        rw [halfSmashMk_base, halfSmashMk_base, ite_self]; rfl
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun p q => by
        let i1 : Fin (1 + k) := ⟨1, by omega⟩; let j1 : Fin (5 + k) := ⟨1, by omega⟩
        change Quotient.lift _ _ (((· * ·) : π_ (1 + k) Y y₀ → _ → _) ⟦p⟧ ⟦q⟧) =
          ((· * ·) : π_ (5 + k) _ _ → _ → _) ⟦hpOneSusp4GenLoop p⟧ ⟦hpOneSusp4GenLoop q⟧
        rw [HomotopyGroup.mul_spec (i := i1), HomotopyGroup.mul_spec (i := j1)]
        refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
        have hupd_s : ∀ c : I, Function.update t j1 c (0 : Fin (5 + k)) = t (0 : Fin (5 + k)) := fun c =>
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [j1] at this) _ _
        have hupd_suf : ∀ c : I, splitSuffix (Function.update t j1 c) = splitSuffix t := fun c => funext fun a =>
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega) _ _
        have hupd_pre : ∀ c : I, susp4FoldPrefix (Function.update t j1 c) = Function.update (susp4FoldPrefix t) i1 c :=
          fun c => funext fun r => by
            by_cases hr0 : r.1 = 0
            · have hne : r ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
              simp only [susp4FoldPrefix, hr0, ↓reduceIte, Function.update_of_ne hne, hupd_s, hupd_suf]
            · by_cases hr1 : r = i1
              · subst hr1; simp [susp4FoldPrefix, i1, j1]
              · have hne : (⟨r.1, by omega⟩ : Fin (5 + k)) ≠ j1 := fun h => hr1 (Fin.ext (by have := congrArg Fin.val h; simp [i1, j1] at this ⊢; exact this))
                simp only [susp4FoldPrefix, hr0, ↓reduceIte, Function.update_of_ne hne, Function.update_of_ne hr1]
        have hcond : (susp4FoldPrefix t i1).1 = (t j1).1 := by simp [susp4FoldPrefix, i1, j1]
        change (if (t (0 : Fin (5 + k))).1 ≤ 1 / 2 then
            halfSmashMk (hpCubeMap 0 2 (splitSuffix t))
              (if (susp4FoldPrefix t i1).1 ≤ 1 / 2 then q (Function.update (susp4FoldPrefix t) i1 (Set.projIcc 0 1 zero_le_one (2 * (susp4FoldPrefix t i1).1)))
               else p (Function.update (susp4FoldPrefix t) i1 (Set.projIcc 0 1 zero_le_one (2 * (susp4FoldPrefix t i1).1 - 1))))
          else halfSmashMk (hpBasepoint 1)
              (if (susp4FoldPrefix t i1).1 ≤ 1 / 2 then q (Function.update (susp4FoldPrefix t) i1 (Set.projIcc 0 1 zero_le_one (2 * (susp4FoldPrefix t i1).1)))
               else p (Function.update (susp4FoldPrefix t) i1 (Set.projIcc 0 1 zero_le_one (2 * (susp4FoldPrefix t i1).1 - 1))))) =
          if (t j1).1 ≤ 1 / 2 then
            hpOneSusp4GenLoop q (Function.update t j1 (Set.projIcc 0 1 zero_le_one (2 * (t j1).1)))
          else hpOneSusp4GenLoop p (Function.update t j1 (Set.projIcc 0 1 zero_le_one (2 * (t j1).1 - 1)))
        rw [hcond]
        split_ifs with h1 h2
        · change halfSmashMk _ _ = if (Function.update t j1 _ (0 : Fin (5 + k))).1 ≤ 1 / 2 then _ else _
          rw [hupd_s, if_pos h1, hupd_suf, hupd_pre]
        · change halfSmashMk _ _ = if (Function.update t j1 _ (0 : Fin (5 + k))).1 ≤ 1 / 2 then _ else _
          rw [hupd_s, if_pos h1, hupd_suf, hupd_pre]
        · change halfSmashMk _ _ = if (Function.update t j1 _ (0 : Fin (5 + k))).1 ≤ 1 / 2 then _ else _
          rw [hupd_s, if_neg h1, hupd_pre]
        · change halfSmashMk _ _ = if (Function.update t j1 _ (0 : Fin (5 + k))).1 ≤ 1 / 2 then _ else _
          rw [hupd_s, if_neg h1, hupd_pre] }

lemma cube4ToQuat_one_coords (u : Fin 4 → I) (i : Fin 4) :
    Quaternion.linearIsometryEquivTuple (cube4ToQuat 1 u) i = 2 * (u i).1 - 1 := by
  fin_cases i <;> (change 1 * _ = _; rw [one_mul]; rfl)

lemma cube4ToQuat_one_norm_sq (u : Fin 4 → I) :
    ‖cube4ToQuat 1 u‖ ^ 2 =
      (2 * (u 0).1 - 1) ^ 2 + (2 * (u 1).1 - 1) ^ 2 + (2 * (u 2).1 - 1) ^ 2 + (2 * (u 3).1 - 1) ^ 2 := by
  rw [← Quaternion.linearIsometryEquivTuple.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    cube4ToQuat_one_coords u 0, cube4ToQuat_one_coords u 1, cube4ToQuat_one_coords u 2, cube4ToQuat_one_coords u 3]
  simp only [Real.norm_eq_abs, sq_abs]

def wittenCBall (k : ℕ) (st : I × (Fin (1 + (k + 4)) → I)) : Metric.closedBall (0 : ℍ) 1 :=
  ⟨clampQuat (cube4ToQuat (2 - st.1.1) (fun j : Fin 4 => st.2 ⟨1 + k + j.1, by omega⟩)),
    by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampQuat_le _⟩

lemma continuous_wittenCBall (k : ℕ) : Continuous (wittenCBall k) := by
  have h1 : Continuous (fun st : I × (Fin (1 + (k + 4)) → I) => (2 : ℝ) - st.1.1) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun st : I × (Fin (1 + (k + 4)) → I) => fun j : Fin 4 => st.2 ⟨1 + k + j.1, by omega⟩) :=
    continuous_pi fun j => (continuous_apply (⟨1 + k + j.1, by omega⟩ : Fin (1 + (k + 4)))).comp continuous_snd
  exact Continuous.subtype_mk (continuous_clampQuat.comp (continuous_cube4ToQuat.comp (h1.prodMk h2))) _

lemma inducedAddHom_mk (n : ℕ) [Nontrivial (Fin n)] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (p : Ω^ (Fin n) X x₀) :
    inducedAddHom n f hf (Additive.ofMul (Quotient.mk _ p) : PointedHomotopyGroup n X x₀) =
      (Additive.ofMul (Quotient.mk _ ⟨f.comp p.1, fun t ht => by change f (p.1 t) = y₀; rw [p.2 t ht, hf]⟩) : PointedHomotopyGroup n Y y₀) := rfl

/-- Concrete sanity check: `hpOneIncl` intertwines `hpCubeMap 0 1` with `hpCubeMap 1 1` and
`hpCubeMap 0 1` maps the center of `I^4` away from `hpBasepoint 1`. -/
theorem hpOneSusp4_sanity :
    hpOneIncl 2 (by omega) (hpCubeMap 0 1 (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩)) =
      hpCubeMap 1 1 (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    hpCubeMap 0 1 (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) ≠ hpBasepoint 1 := by
  refine ⟨hpOneIncl_hpCubeMap 1 1 _, fun h => ?_⟩
  let u0 : Fin 4 → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have hc0 : cube4ToQuat 1 u0 = 0 := by apply Quaternion.ext <;> simp [cube4ToQuat, u0]
  have hcl : clampQuat (cube4ToQuat 1 u0) = 0 := by rw [hc0, clampQuat_eq_self_of_le (by simp)]
  have h1 := thomTautQuatLineHomeomorphQuatProj_hpDiskPt 0 0 (by simp)
  have h2 : hpCubeMap 0 1 u0 = thomTautQuatLineHomeomorphQuatProj 0 (thomMk (hpDiskPt 0 0 (by simp))) := by
    dsimp only [hpCubeMap, ContinuousMap.coe_mk]; congr 2; apply Subtype.ext
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
    change quatRightMul (quatSphereBasepoint 0).1 (clampQuat (cube4ToQuat 1 u0)) = quatRightMul (quatSphereBasepoint 0).1 0
    rw [hcl]
  change hpCubeMap 0 1 u0 = hpBasepoint 1 at h
  rw [h2, h1] at h
  obtain ⟨u, hu⟩ := hpProj_eq_iff.mp h
  have h0 := congrArg (fun v : QuatSpace 2 => v 0) hu
  change (star (0 : ℍ)) * u.1 = (1 : ℍ) at h0
  simp at h0

end HPOneSusp4

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
