/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomTubeHomotopy
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismUnoriented
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.RP2NonBounding

/-!
# The Generalized Pontryagin–Thom Isomorphism for Embedded `θ`-Bordism

Completes the generalized Pontryagin–Thom theorem identifying the embedded codimension-`k`
`θ`-bordism group `ThetaBordismGroup n k N h2 hN2 θ X` with `π_{n+k}(X_+ ∧ Mθ(k, N))` for any
`[SOEquivariantStructure θ]` and any topological space `X` (`2 ≤ n + k`, `n + k + 2 ≤ N`). In the
stable Whitney range `n + 1 < k` this is the usual abstract bordism group `Ωₙ^θ(X)`, whereas for
small `k` it captures unstable embedded bordism (e.g. framed `n = 1, k = 2` gives `π₃(S²) = ℤ`).

1. **Kato-lifted fiber homotopy:** homotoping the linearized tube map through `X_+ ∧ Mθ` along
   `matrixNormalHomotopy` and the `SO(N)`-lift `exists_soLift_of_homotopy` onto `thetaCollapseMapAt`.
2. **Right inverse, bijectivity, and `AddEquiv`s:**
   - `thetaPontryaginThomHom_comp_inv`, `thetaPontryaginThomHom_surjective`,
     `thetaPontryaginThom_isomorphism`;
   - `thetaPontryaginThomEquiv : Ωₙ^θ(X) ≃+ π_{n+k}(X_+ ∧ Mθ(k, N))`;
   - `thetaPontryaginThomPointEquiv : Ωₙ^θ(PUnit) ≃+ π_{n+k}(Mθ(k, N))`.
3. **Concrete non-vacuous witnesses:**
   - `nontrivial_pi_6_MTheta_unoriented_of_RP2` (`θ = O(4, 8)`, `X = PUnit`, from `[ℝℙ²]`);
   - `nontrivial_pi_2_MSO_2_4` (`θ = SO(2, 4)`, `X = PUnit`, from `[pointSOThetaManifold]`);
   - `bool_halfSmash_MSO_two_distinct_nonzero` (`θ = SO(2, 4)`, `X = Bool`, two distinct nonzero
     homotopy classes in `π_2(Bool_+ ∧ MSO(2, 4))`).
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Kato-Lifted Fiber Homotopy to `thetaCollapseMapAt` -/

section KatoFiberHomotopy

private lemma homotopyClass_eq_thetaPtHomotopyClass_of_matrix {n k N : ℕ}
    (hN0 : n + k ≤ N) {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X)
    (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec) :
    letI := chartedSpaceZeroPreimage h.toMO T_h
    haveI := isManifold_zeroPreimage h.toMO T_h
    ∀ (T_M : TubularNeighborhood (Nat.le_add_right n k)
        (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h))
      {ε c_scale : ℝ} (_hε0 : 0 < ε) (_hε_lt : ε < T_M.radius) (_hc1 : 1 ≤ c_scale)
      {f_lin : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ))}
      (hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
        f_lin y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)),
      (∀ y, f_lin y = thetaLinearTubeFun T_M ε (zeroPreimageX h) (zeroPreimageB h)
        (fun x : ZeroPreimage h.toMO => c_scale • fderiv ℝ T_h.fiberVec x.1) y) →
      homotopyGroupClassOfBallSupport f_lin (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
          (ptSupportRadius T_M) hf_supp =
        thetaPtHomotopyClass (zeroPreimageThetaManifoldWithMatrix h T_h hN0 P_vec hP) T_M := by
  let _ := chartedSpaceZeroPreimage h.toMO T_h; have _ := isManifold_zeroPreimage h.toMO T_h
  intro T_M ε c_scale hε0 hε_lt hc1 f_lin hf_supp hflin_eq
  let e : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)) := Subtype.val
  have he := contMDiff_zeroPreimage_val h.toMO T_h
  have himm := mfderiv_zeroPreimage_val_injective h.toMO T_h
  let L_raw := matrixNormalHomotopy hN0 (fun x : ZeroPreimage h.toMO => fderiv ℝ T_h.fiberVec x.1) P_vec
  have hL_cont : Continuous L_raw :=
    (continuous_matrixNormalHomotopy hN0 (contMDiff_fderiv_zeroPreimage h.toMO T_h).continuous
      (continuous_const (X := PUnit.{1}) (y := P_vec))).comp
      ((continuous_const (y := PUnit.unit)).prodMk continuous_id)
  have hL_inj : ∀ s x, ∀ v ∈ normalSubspace n e x, L_raw (s, x) v = 0 → v = 0 := fun s x v hv =>
    matrixNormalHomotopy_injective hN0 (fun x' _ v' hv' => fderiv_fiberVec_injOn_normal x' v' hv')
      hP (s := s) (mem_univ x) hv
  -- Uniform lower bound `m_L > 0` for `‖L_raw (s, x) v‖` on the compact unit normal sphere bundle:
  let SN : Set (unitInterval × ZeroPreimage h.toMO × EuclideanSpace ℝ (Fin (n + k))) :=
    {q | q.2.2 ∈ normalSubspace n e q.2.1 ∧ ‖q.2.2‖ = 1}
  have hSN_compact : IsCompact SN := by
    have h1 : IsClosed {q : unitInterval × ZeroPreimage h.toMO × EuclideanSpace ℝ (Fin (n + k)) |
        q.2.2 ∈ normalSubspace n e q.2.1} := by
      simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n e _)).symm]
      exact isClosed_eq (((contMDiff_normalProj he himm).continuous.comp
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))
        (continuous_snd.comp continuous_snd)
    exact (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall 0 1))).of_isClosed_subset
      (h1.inter (isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
      fun q hq => ⟨mem_univ _, mem_univ _, by simp [Metric.mem_closedBall, dist_zero_right, hq.2]⟩
  obtain ⟨m_L, hm_L_pos, hm_L⟩ : ∃ m_L > 0, ∀ (s : unitInterval) (x : ZeroPreimage h.toMO),
      ∀ v ∈ normalSubspace n e x, m_L * ‖v‖ ≤ ‖L_raw (s, x) v‖ := by
    rcases SN.eq_empty_or_nonempty with hSN_emp | hSN_ne
    · refine ⟨1, zero_lt_one, fun s x v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · exfalso; have hmem : ((0 : unitInterval), x, ‖v‖⁻¹ • v) ∈ SN := ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
        exact (hSN_emp ▸ hmem : _ ∈ (∅ : Set _))
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hSN_compact.exists_isMinOn hSN_ne
        (continuous_norm.comp ((hL_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
          (continuous_snd.comp continuous_snd))).continuousOn
      have hm_pos : 0 < ‖L_raw (q₀.1, q₀.2.1) q₀.2.2‖ := norm_pos_iff.mpr fun h0 => by
        have hq0 := hL_inj q₀.1 q₀.2.1 q₀.2.2 hq₀_mem.1 h0
        have : (0 : ℝ) = 1 := by simpa [hq0] using hq₀_mem.2
        norm_num at this
      refine ⟨‖L_raw (q₀.1, q₀.2.1) q₀.2.2‖, hm_pos, fun s x v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmin := hq₀_min (show (s, x, ‖v‖⁻¹ • v) ∈ SN from ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']⟩)
        change ‖L_raw (q₀.1, q₀.2.1) q₀.2.2‖ ≤ ‖L_raw (s, x) (‖v‖⁻¹ • v)‖ at hmin
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv)] at hmin
        have := mul_le_mul_of_nonneg_right hmin hnv.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnv.ne'] at this
  let R_sc : ℝ := max (max 1 (2 / ε)) (2 / (m_L * (ε / 2)))
  have hR1 : 1 ≤ R_sc := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R_sc := lt_of_lt_of_le zero_lt_one hR1
  have hr_col_pos : 0 < R_sc⁻¹ := inv_pos.mpr hR_pos
  have hr_col_le_half : R_sc⁻¹ ≤ ε / 2 := by
    have h1 : 2 / ε ≤ R_sc := (le_max_right _ _).trans (le_max_left _ _)
    rw [inv_le_comm₀ hR_pos (by positivity : 0 < ε / 2)]
    simpa [div_eq_mul_inv] using h1
  have hr_col_le : R_sc⁻¹ ≤ T_M.radius := hr_col_le_half.trans (by linarith)
  -- Step C1: scale `f_lin` by `R_sc ≥ 1` via `halfSmashThomScale`:
  let H_sc : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => halfSmashThomScale X θ R_sc hR1 (p.1, f_lin p.2),
      (halfSmashThomScale X θ R_sc hR1).continuous.comp
        (continuous_fst.prodMk (f_lin.continuous.comp continuous_snd))⟩
  let f_sc : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => H_sc (1, y), H_sc.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf_sc_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
      f_sc y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun y hy => by
    change halfSmashThomScale X θ R_sc hR1 (1, f_lin y) = _
    rw [hf_supp y hy, halfSmashThomScale_base]
  have hflin_eq_fsc : homotopyGroupClassOfBallSupport f_lin _ (ptSupportRadius T_M) hf_supp =
      homotopyGroupClassOfBallSupport f_sc _ (ptSupportRadius T_M) hf_sc_supp :=
    homotopyGroupClassOfBallSupport_eq_of_homotopy hf_supp hf_sc_supp H_sc
      (fun _ => halfSmashThomScale_zero X θ R_sc hR1 _) (fun _ => rfl) (R := ptSupportRadius T_M)
      (fun s y hy => by change halfSmashThomScale X θ R_sc hR1 (s, f_lin y) = _; rw [hf_supp y hy, halfSmashThomScale_base])
  -- Step C2: Kato-lifted linear tube homotopy from `f_sc` to `thetaCollapseMapAt ... R_sc⁻¹`:
  let hLift := exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 P_vec hP)
  let A_so := hLift.choose
  have hA_zero : ∀ x, A_so (0, x) = 1 := hLift.choose_spec.1
  have hA_act : ∀ s x, A_so (s, x) • zeroPreimagePlanePath h T_h hN0 P_vec hP (0, x) =
      zeroPreimagePlanePath h T_h hN0 P_vec hP (s, x) := hLift.choose_spec.2.1
  let gX : unitInterval × ZeroPreimage h.toMO → X := fun p => zeroPreimageX h p.2
  let gB : unitInterval × ZeroPreimage h.toMO → θ.B := fun p =>
    SOEquivariantStructure.act (A_so p) (zeroPreimageB h p.2)
  let A_fam : unitInterval × ZeroPreimage h.toMO →
      (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun p =>
    (R_sc * (1 + (1 - (p.1 : ℝ)) * (c_scale - 1))) • L_raw p
  have hgX_c : Continuous gX := (zeroPreimageX h).continuous.comp continuous_snd
  have hgB_c : Continuous gB :=
    (SOEquivariantStructure.continuous_act (θ := θ)).comp
      (A_so.continuous.prodMk ((zeroPreimageB h).continuous.comp continuous_snd))
  have hA_fam_c : Continuous A_fam :=
    (continuous_const.mul (continuous_const.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const))).smul hL_cont
  have hA_mem : ∀ s x, ∀ v ∈ normalSubspace n e x,
      (θ.map (gB (s, x))).1 *ᵥ (A_fam (s, x) v) = (A_fam (s, x) v : Fin N → ℝ) := fun s x v hv => by
    have hmap : θ.map (gB (s, x)) = zeroPreimagePlanePath h T_h hN0 P_vec hP (s, x) := by
      dsimp only [gB]
      rw [SOEquivariantStructure.map_act, ← zeroPreimagePlanePath_zero h T_h hN0 P_vec hP x]
      exact hA_act s x
    rw [hmap]
    dsimp only [zeroPreimagePlanePath, ContinuousMap.coe_mk]
    change submoduleProjMatrix (Submodule.map (L_raw (s, x)).toLinearMap (normalSubspace n e x)) *ᵥ
      ((R_sc * (1 + (1 - (s : ℝ)) * (c_scale - 1))) • (L_raw (s, x) v : Fin N → ℝ)) = _
    rw [Matrix.mulVec_smul, submoduleProjMatrix_mulVec]
    have hmem_sub : L_raw (s, x) v ∈ Submodule.map (L_raw (s, x)).toLinearMap (normalSubspace n e x) :=
      ⟨v, hv, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hmem_sub]; rfl
  have hA_bdy : ∀ s x, ∀ v ∈ normalSubspace n e x, ε / 2 ≤ ‖v‖ → 1 ≤ ‖A_fam (s, x) v‖ := fun s x v hv hge => by
    have hfac : 1 ≤ 1 + (1 - (s : ℝ)) * (c_scale - 1) := by nlinarith [s.2.1, s.2.2, hc1]
    have hR_m : 1 ≤ R_sc * (m_L * (ε / 2)) := by
      have hpos : 0 < m_L * (ε / 2) := by positivity
      have hle : 2 / (m_L * (ε / 2)) ≤ R_sc := le_max_right (max 1 (2 / ε)) _
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ 2 hpos.ne'] at this; linarith
    change 1 ≤ ‖(R_sc * (1 + (1 - (s : ℝ)) * (c_scale - 1))) • L_raw (s, x) v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : m_L * (ε / 2) ≤ ‖L_raw (s, x) v‖ :=
      (mul_le_mul_of_nonneg_left hge hm_L_pos.le).trans (hm_L s x v hv)
    nlinarith [mul_le_mul_of_nonneg_left h1 hR_pos.le,
      mul_le_mul_of_nonneg_left hfac hR_pos.le, norm_nonneg (L_raw (s, x) v)]
  let H_fib : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun p => thetaLinearTubeFun T_M ε (fun x => gX (p.1, x)) (fun x => gB (p.1, x)) (fun x => A_fam (p.1, x)) p.2,
      continuous_thetaLinearTubeFamily T_M hε0 hε_lt hgX_c hgB_c hA_fam_c hA_mem hA_bdy⟩
  let s_M := zeroPreimageThetaManifoldWithMatrix h T_h hN0 P_vec hP
  have hH_0 : ∀ y, H_fib (0, y) = f_sc y := fun y => by
    change thetaLinearTubeFun T_M ε (fun x => gX (0, x)) (fun x => gB (0, x)) (fun x => A_fam (0, x)) y =
      halfSmashThomScale X θ R_sc hR1 (1, f_lin y)
    rw [hflin_eq y]; unfold thetaLinearTubeFun; split_ifs with hy hlt
    · have hgB0 : gB (0, T_M.retract ⟨y, hy⟩) = zeroPreimageB h (T_M.retract ⟨y, hy⟩) := by
        dsimp only [gB]; rw [hA_zero, SOEquivariantStructure.one_act]
      have hA0 : A_fam (0, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) =
          R_sc • (c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)) := by
        change (R_sc * (1 + (1 - (0 : ℝ)) * (c_scale - 1))) • L_raw (0, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) = _
        have hL0 : L_raw (0, T_M.retract ⟨y, hy⟩) = fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 :=
          matrixNormalHomotopy_zero hN0 _ P_vec _
        rw [hL0, show (1 : ℝ) + (1 - 0) * (c_scale - 1) = c_scale by ring, mul_smul]
      dsimp only; rw [hgB0, hA0]
      have hmem_v : (θ.map (zeroPreimageB h (T_M.retract ⟨y, hy⟩))).1 *ᵥ
          (c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)) =
          ((c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)) : Fin N → ℝ) := by
        rw [zeroPreimageB_map h T_h, Matrix.mulVec_smul, fderiv_fiberVec_mem_taut T_h.toSmoothNearZeroData
          (T_h.zero_subset ⟨mem_univ _, (T_M.retract ⟨y, hy⟩).2⟩)
          ((T_h.mem_zeroSection_iff (T_h.zero_subset ⟨mem_univ _, (T_M.retract ⟨y, hy⟩).2⟩)).mp
            (T_M.retract ⟨y, hy⟩).2)]
      have hgv_c : grProjVec (θ.map (zeroPreimageB h (T_M.retract ⟨y, hy⟩)))
          (c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)) =
          c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩) :=
        grProjVec_eq_self hmem_v
      by_cases hlt1 : ‖c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)‖ < 1
      · exact (halfSmashThomScale_one_mkMTheta hR1 (zeroPreimageX h (T_M.retract ⟨y, hy⟩)) hmem_v hlt1).symm
      · have hge1 : 1 ≤ ‖c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩)‖ :=
          not_lt.mp hlt1
        have hRge1 : 1 ≤ ‖R_sc • (c_scale • fderiv ℝ T_h.fiberVec (T_M.retract ⟨y, hy⟩).1 (T_M.fiberVec ⟨y, hy⟩))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith
        rw [mkMTheta_of_one_le_norm (by rw [grProjVec_smul, hgv_c]; exact hRge1),
          mkMTheta_of_one_le_norm (by
            change 1 ≤ ‖grProjVec _ (c_scale • fderiv ℝ T_h.fiberVec _ _)‖
            rw [hgv_c]; exact hge1),
          halfSmashMk_base]
        exact (halfSmashThomScale_base X θ R_sc hR1 1).symm
    · exact (halfSmashThomScale_base X θ R_sc hR1 1).symm
    · exact (halfSmashThomScale_base X θ R_sc hR1 1).symm
  have hH_1 : ∀ y, H_fib (1, y) = thetaCollapseMapAt s_M T_M R_sc⁻¹ hr_col_pos hr_col_le y := fun y => by
    change thetaLinearTubeFun T_M ε (fun x => gX (1, x)) (fun x => gB (1, x)) (fun x => A_fam (1, x)) y =
      thetaCollapseFunAt s_M T_M R_sc⁻¹ hr_col_pos y
    by_cases hy : y ∈ T_M.nbhd
    · by_cases hlt : ‖T_M.fiberVec ⟨y, hy⟩‖ < ε
      · by_cases hlt_r : ‖T_M.fiberVec ⟨y, hy⟩‖ < R_sc⁻¹
        · rw [thetaCollapseFunAt_of_mem s_M T_M hr_col_pos hy hlt_r]
          unfold thetaLinearTubeFun; rw [dif_pos hy, if_pos hlt]
          have hA1 : A_fam (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) =
              R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
            change (R_sc * (1 + (1 - (1 : ℝ)) * (c_scale - 1))) • L_raw (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) = _
            have hL1 : L_raw (1, T_M.retract ⟨y, hy⟩) = padVec hN0 := matrixNormalHomotopy_one hN0 _ P_vec _
            rw [hL1]; simp
          have hgv : grProjVec (θ.map (s_M.lift.lift (T_M.retract ⟨y, hy⟩)))
              (R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩)) = R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
            apply grProjVec_eq_self
            have hmap_sM : θ.map (s_M.lift.lift (T_M.retract ⟨y, hy⟩)) =
                normalGaussMap n e himm hN0 (T_M.retract ⟨y, hy⟩) := s_M.lift.map_lift (T_M.retract ⟨y, hy⟩)
            rw [hmap_sM]
            change _ *ᵥ (R_sc • (padVec hN0 (T_M.fiberVec ⟨y, hy⟩) : Fin N → ℝ)) = _
            rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec himm hN0 (T_M.fiberVec_mem_normal ⟨y, hy⟩)]; rfl
          have hle1 : ‖grProjVec (θ.map (s_M.lift.lift (T_M.retract ⟨y, hy⟩)))
              (R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩))‖ ≤ 1 := by
            rw [hgv, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_padVec]
            have := mul_le_mul_of_nonneg_left hlt_r.le hR_pos.le
            rwa [mul_inv_cancel₀ hR_pos.ne'] at this
          dsimp only; rw [hA1]; change halfSmashMk (s_M.f (T_M.retract ⟨y, hy⟩))
            (mkMTheta (s_M.lift.lift (T_M.retract ⟨y, hy⟩)) (R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩))) = _
          rw [mkMTheta_of_norm_le_one hle1]
          refine congrArg (halfSmashMk _) (congrArg thomMk (Subtype.ext
            (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_)))))
          change grProjVec (θ.map (s_M.lift.lift (T_M.retract ⟨y, hy⟩)))
            (R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩)) = (R_sc⁻¹)⁻¹ • padVec hN0 (T_M.fiberVec ⟨y, hy⟩)
          rw [hgv, inv_inv]
        · rw [thetaCollapseFunAt_of_ge s_M T_M hr_col_pos hy (not_lt.mp hlt_r)]
          unfold thetaLinearTubeFun; rw [dif_pos hy, if_pos hlt]
          have hA1 : A_fam (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) =
              R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
            change (R_sc * (1 + (1 - (1 : ℝ)) * (c_scale - 1))) • L_raw (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) = _
            dsimp only [L_raw]; rw [matrixNormalHomotopy_one]; simp
          have hgv : grProjVec (θ.map (gB (1, T_M.retract ⟨y, hy⟩)))
              (R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩)) = R_sc • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
            apply grProjVec_eq_self
            have hmap_sM : θ.map (gB (1, T_M.retract ⟨y, hy⟩)) =
                normalGaussMap n e himm hN0 (T_M.retract ⟨y, hy⟩) := s_M.lift.map_lift (T_M.retract ⟨y, hy⟩)
            rw [hmap_sM]
            change _ *ᵥ (R_sc • (padVec hN0 (T_M.fiberVec ⟨y, hy⟩) : Fin N → ℝ)) = _
            rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec himm hN0 (T_M.fiberVec_mem_normal ⟨y, hy⟩)]; rfl
          dsimp only; rw [hA1, mkMTheta_of_one_le_norm, halfSmashMk_base]
          rw [hgv, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_padVec]
          have hge_r : R_sc⁻¹ ≤ ‖T_M.fiberVec ⟨y, hy⟩‖ := not_lt.mp hlt_r
          have := mul_le_mul_of_nonneg_left hge_r hR_pos.le
          rwa [mul_inv_cancel₀ hR_pos.ne'] at this
      · have hge_r : R_sc⁻¹ ≤ ‖T_M.fiberVec ⟨y, hy⟩‖ :=
          (hr_col_le_half.trans (by linarith)).trans (not_lt.mp hlt)
        rw [thetaCollapseFunAt_of_ge s_M T_M hr_col_pos hy hge_r]
        unfold thetaLinearTubeFun; rw [dif_pos hy, if_neg hlt]
    · rw [thetaCollapseFunAt_of_not_mem s_M T_M hr_col_pos hy]
      unfold thetaLinearTubeFun; rw [dif_neg hy]
  have hH_R : ∀ (s : unitInterval) (y : EuclideanSpace ℝ (Fin (n + k))),
      y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M) →
      H_fib (s, y) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun s y hy =>
    thetaLinearTubeFun_eq_base_outside_ball T_M ε (fun x => gX (s, x)) (fun x => gB (s, x)) (fun x => A_fam (s, x)) hy
  exact hflin_eq_fsc.trans
    ((homotopyGroupClassOfBallSupport_eq_of_homotopy hf_sc_supp _ H_fib hH_0 hH_1 hH_R).trans
      (thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass s_M T_M R_sc⁻¹ hr_col_pos hr_col_le))

end KatoFiberHomotopy

/-! ### 2. Right Inverse, Bijectivity, and Explicit `AddEquiv`s -/

section MainTheorem

/-- **Right inverse of the generalized Pontryagin–Thom homomorphism** (`2 ≤ n + k`,
`n + k + 2 ≤ N`). -/
theorem thetaPontryaginThomHom_comp_inv (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X]
    (α : PointedHomotopyGroup (n + k)
      (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) :
    thetaPontryaginThomHom n k N h2 hN2 θ X (thetaPontryaginThomInv n k N h2 hN2 θ X α) = α := by
  by_cases hk : 1 ≤ k
  · have hN0 : n + k ≤ N := by omega
    have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨f, hf_eq⟩ := exists_ballSupportedTheta_of_homotopyClass (n + k) k N θ X α
    obtain ⟨h, hh_eq, ⟨T_h⟩⟩ := exists_theta_transverse_approx f
    have hα : h.homotopyClass = α := hh_eq.trans hf_eq
    let _ := chartedSpaceZeroPreimage h.toMO T_h
    have _ := isManifold_zeroPreimage h.toMO T_h
    obtain ⟨P_vec, hP⟩ := exists_goodMatrix_on_compact hk (by omega : n + k + 1 ≤ N)
      (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h)
      isCompact_univ (contMDiff_fderiv_zeroPreimage h.toMO T_h)
    rw [← hα, thetaPontryaginThomInv_eq_mk_of_transverse hk h2 hN2 h T_h P_vec hP]
    change thetaPontryaginThomClass (zeroPreimageThetaManifoldWithMatrix h T_h hN0 P_vec hP) = h.homotopyClass
    obtain ⟨T_M⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k)
      (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h)
      Subtype.val_injective
    rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) _ T_M]
    rcases isEmpty_or_nonempty (ZeroPreimage h.toMO) with hEmpty | hNe
    · rw [homotopyClass_eq_zero_of_isEmpty_zeroPreimage_theta h hEmpty]
      have : IsEmpty (zeroPreimageThetaManifoldWithMatrix h T_h hN0 P_vec hP).M := hEmpty
      exact thetaPtHomotopyClass_of_isEmpty (zeroPreimageThetaManifoldWithMatrix h T_h hN0 P_vec hP) (by omega) T_M
    · obtain ⟨ε, c_scale, hε0, hε_lt, hc1, _, f_lin, hf_supp, hflin_eq, hh_eq_flin⟩ :=
        exists_theta_linearized_tube_homotopy h T_h hNe T_M
      exact (hh_eq_flin.trans
        (homotopyClass_eq_thetaPtHomotopyClass_of_matrix hN0 h T_h P_vec hP T_M
          hε0 hε_lt hc1 hf_supp hflin_eq)).symm
  · have hk0 : k = 0 := by omega
    subst hk0
    exact (subsingleton_pointedHomotopyGroup_halfSmash_of_k_zero h2 θ X).elim _ _

/-- **Surjectivity of the generalized Pontryagin–Thom homomorphism** (`2 ≤ n + k`, `n + k + 2 ≤ N`). -/
theorem thetaPontryaginThomHom_surjective (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    Function.Surjective (thetaPontryaginThomHom n k N h2 hN2 θ X) :=
  Function.RightInverse.surjective (thetaPontryaginThomHom_comp_inv n k N h2 hN2 θ X)

/-- **Generalized Pontryagin–Thom Isomorphism:**
For any `[SOEquivariantStructure θ]` and any topological space `X` (`2 ≤ n + k`, `n + k + 2 ≤ N`),
the generalized Pontryagin–Thom collapse homomorphism
`Ωₙ^θ(X) →+ π_{n+k}(X_+ ∧ Mθ(k, N))` is bijective. -/
theorem thetaPontryaginThom_isomorphism (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    Function.Bijective (thetaPontryaginThomHom n k N h2 hN2 θ X) :=
  ⟨thetaPontryaginThomHom_injective n k N h2 hN2 θ X,
    thetaPontryaginThomHom_surjective n k N h2 hN2 θ X⟩

/-- Explicit additive group isomorphism `Ωₙ^θ(X) ≃+ π_{n+k}(X_+ ∧ Mθ(k, N))` with two-sided inverse
`thetaPontryaginThomInv n k N h2 hN2 θ X`. -/
def thetaPontryaginThomEquiv (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    ThetaBordismGroup n k N h2 hN2 θ X ≃+
      PointedHomotopyGroup (n + k)
        (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  { toFun := thetaPontryaginThomHom n k N h2 hN2 θ X
    invFun := thetaPontryaginThomInv n k N h2 hN2 θ X
    left_inv := thetaPontryaginThomInv_comp_hom n k N h2 hN2 θ X
    right_inv := thetaPontryaginThomHom_comp_inv n k N h2 hN2 θ X
    map_add' := (thetaPontryaginThomHom n k N h2 hN2 θ X).map_add }

/-- Pointed homeomorphism `HalfSmash PUnit (Mθ θ) ≃ₜ Mθ θ` induces an additive equivalence
`π_{n+k}(PUnit_+ ∧ Mθ) ≃+ π_{n+k}(Mθ)`. -/
def halfSmashPUnitPiEquiv (m : ℕ) [Nontrivial (Fin m)] {k N : ℕ} (θ : TangentialStructure k N) :
    PointedHomotopyGroup m (HalfSmash PUnit (Mθ θ) (mthetaBase θ))
        (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ)) ≃+
      PointedHomotopyGroup m (Mθ θ) (mthetaBase θ) := by
  let e := halfSmashPUnitHomeomorph (Mθ θ) (mthetaBase θ)
  let ef : C(HalfSmash PUnit (Mθ θ) (mthetaBase θ), Mθ θ) := ⟨e, e.continuous⟩
  let eg : C(Mθ θ, HalfSmash PUnit (Mθ θ) (mthetaBase θ)) := ⟨e.symm, e.symm.continuous⟩
  have he_base : ef (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ)) = mthetaBase θ :=
    halfSmashPUnitHomeomorph_basepoint (Mθ θ) (mthetaBase θ)
  have he_symm_base : eg (mthetaBase θ) = halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ) :=
    halfSmashMk_base PUnit.unit
  refine
    { toFun := inducedAddHom m ef he_base
      invFun := inducedAddHom m eg he_symm_base
      left_inv := fun α => ?_
      right_inv := fun β => ?_
      map_add' := (inducedAddHom m ef he_base).map_add }
  · rw [← (spherePointedHomotopyClassEquivPointedHomotopyGroup m
        (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ))).apply_symm_apply α]
    set α' := (spherePointedHomotopyClassEquivPointedHomotopyGroup m
        (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ))).symm α
    refine Quotient.inductionOn α' fun F => ?_
    change Additive.ofMul (inducedMap m eg he_symm_base (inducedMap m ef he_base
      (spherePointedHomotopyClassEquivPi m _ (PointedHomotopyClass.mk F)))) = _
    rw [← spherePointedHomotopyClassEquivPi_postcomp m ⟨ef, he_base⟩,
        ← spherePointedHomotopyClassEquivPi_postcomp m ⟨eg, he_symm_base⟩]
    exact congrArg Additive.ofMul (congrArg (spherePointedHomotopyClassEquivPi m _)
      (congrArg PointedHomotopyClass.mk (by ext z; exact e.left_inv (F z))))
  · rw [← (spherePointedHomotopyClassEquivPointedHomotopyGroup m (mthetaBase θ)).apply_symm_apply β]
    set β' := (spherePointedHomotopyClassEquivPointedHomotopyGroup m (mthetaBase θ)).symm β
    refine Quotient.inductionOn β' fun F => ?_
    change Additive.ofMul (inducedMap m ef he_base (inducedMap m eg he_symm_base
      (spherePointedHomotopyClassEquivPi m _ (PointedHomotopyClass.mk F)))) = _
    rw [← spherePointedHomotopyClassEquivPi_postcomp m ⟨eg, he_symm_base⟩,
        ← spherePointedHomotopyClassEquivPi_postcomp m ⟨ef, he_base⟩]
    exact congrArg Additive.ofMul (congrArg (spherePointedHomotopyClassEquivPi m _)
      (congrArg PointedHomotopyClass.mk (by ext z; exact e.right_inv (F z))))

/-- Explicit additive group isomorphism over a point:
`Ωₙ^θ(PUnit) ≃+ π_{n+k}(Mθ(k, N))` (`2 ≤ n + k`, `n + k + 2 ≤ N`). -/
def thetaPontryaginThomPointEquiv (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    ThetaBordismGroup n k N h2 hN2 θ PUnit ≃+
      PointedHomotopyGroup (n + k) (Mθ θ) (mthetaBase θ) :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  (thetaPontryaginThomEquiv n k N h2 hN2 θ PUnit).trans (halfSmashPUnitPiEquiv (n + k) θ)

end MainTheorem

/-! ### 3. Concrete Non-Vacuous Witnesses -/

section SanityChecks

/-- Witness 1 (`θ = O(4, 8)`, `X = PUnit`, `n = 2`): transporting `[ℝℙ²] ≠ 0 ∈ 𝔑_2(pt)` across
`thetaBordismUnorientedEquiv` and `thetaPontryaginThomPointEquiv` proves `π_6(Mθ(O(4, 8)))` is
nontrivial. -/
theorem nontrivial_pi_6_MTheta_unoriented_of_RP2 :
    letI : Nontrivial (Fin (2 + 4)) := fin_nontrivial_of_two_le (by omega)
    Nontrivial (PointedHomotopyGroup (2 + 4)
      (Mθ (unorientedStructure 4 8)) (mthetaBase (unorientedStructure 4 8))) := by
  let _ : Nontrivial (Fin (2 + 4)) := fin_nontrivial_of_two_le (by omega)
  let eqO := thetaBordismUnorientedEquiv.{0} (n := 2) (k := 4) (N := 8) (by omega) (by omega) (by omega)
  let eqPT := thetaPontryaginThomPointEquiv.{0} 2 4 8 (by omega) (by omega) (unorientedStructure 4 8)
  let c_rp2 : UnorientedBordismGroup 2 PUnit.{1} :=
    UnorientedBordismGroupK.mk (HausdorffSingularManifold.ofSingular (rpSingularManifold 2))
  refine ⟨eqPT (eqO.symm c_rp2), 0, fun h0 => rp2_class_ne_zero ?_⟩
  have h1 : eqO.symm c_rp2 = 0 := eqPT.injective (h0.trans (AddEquiv.map_zero eqPT).symm)
  exact eqO.symm.injective (h1.trans (AddEquiv.map_zero eqO.symm).symm)

/-- Witness 2 (`θ = SO(2, 4)`, `X = PUnit`, `n = 0`): transporting `[pointSOThetaManifold] ≠ 0`
across `thetaPontryaginThomPointEquiv` proves `π_2(MSO(2, 4))` is nontrivial. -/
theorem nontrivial_pi_2_MSO_2_4 :
    letI : Nontrivial (Fin (0 + 2)) := fin_nontrivial_of_two_le (by omega)
    Nontrivial (PointedHomotopyGroup (0 + 2)
      (Mθ (orientedStructure 2 4)) (mthetaBase (orientedStructure 2 4))) := by
  let _ : Nontrivial (Fin (0 + 2)) := fin_nontrivial_of_two_le (by omega)
  let eqPT := thetaPontryaginThomPointEquiv.{0} 0 2 4 (by omega) (by omega) (orientedStructure 2 4)
  refine ⟨eqPT (ThetaBordismGroup.mk pointSOThetaManifold.{0}), 0, fun h0 => pointSOThetaManifold_ne_zero.{0} ?_⟩
  exact eqPT.injective (h0.trans (AddEquiv.map_zero eqPT).symm)

/-- Pointed projection `Bool_+ ∧ Mθ → PUnit_+ ∧ Mθ` selecting a single `Bool` summand `b₀`. -/
private def selectBoolHalfSmash {k N : ℕ} (θ : TangentialStructure k N) (b₀ : Bool) :
    C(HalfSmash Bool (Mθ θ) (mthetaBase θ), HalfSmash PUnit.{1} (Mθ θ) (mthetaBase θ)) :=
  ⟨halfSmashLift (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ))
    (fun p => if p.1 = b₀ then halfSmashMk PUnit.unit p.2 else halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ))
    (fun b => by split_ifs <;> simp [halfSmashMk_base]),
    continuous_halfSmashLift (continuous_prod_of_discrete_left.mpr fun b => by
      dsimp only; split_ifs
      · exact continuous_halfSmashMk.comp (continuous_const.prodMk continuous_id)
      · exact continuous_const) _⟩

private lemma selectBoolHalfSmash_basepoint {k N : ℕ} (θ : TangentialStructure k N) (b₀ : Bool) :
    selectBoolHalfSmash θ b₀ (halfSmashBasepoint Bool (Mθ θ) (mthetaBase θ)) =
      halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ) := rfl

/-- Witness 3 (non-point space `X = Bool`, `θ = SO(2, 4)`, `n = 0`):
`π_2(Bool_+ ∧ MSO(2, 4))` contains two distinct nonzero classes, arising from the two inclusions
`PUnit → Bool` applied to `[pointSOThetaManifold]`. -/
theorem bool_halfSmash_MSO_two_distinct_nonzero :
    letI : Nontrivial (Fin (0 + 2)) := fin_nontrivial_of_two_le (by omega)
    ∃ α β : PointedHomotopyGroup (0 + 2)
      (HalfSmash Bool (Mθ (orientedStructure 2 4)) (mthetaBase (orientedStructure 2 4)))
      (halfSmashBasepoint Bool (Mθ (orientedStructure 2 4)) (mthetaBase (orientedStructure 2 4))),
      α ≠ 0 ∧ β ≠ 0 ∧ α ≠ β := by
  let _ : Nontrivial (Fin (0 + 2)) := fin_nontrivial_of_two_le (by omega)
  let θ := orientedStructure 2 4
  let pt : ThetaSingularManifold 0 2 4 (by omega) θ PUnit.{1} := pointSOThetaManifold.{0}
  let cT := thetaPontryaginThomHom 0 2 4 (by omega) (by omega) θ Bool
    (ThetaBordismGroup.mk (pt.map (ContinuousMap.const PUnit.{1} true)))
  let cF := thetaPontryaginThomHom 0 2 4 (by omega) (by omega) θ Bool
    (ThetaBordismGroup.mk (pt.map (ContinuousMap.const PUnit.{1} false)))
  let c0 := thetaPontryaginThomHom 0 2 4 (by omega) (by omega) θ PUnit.{1} (ThetaBordismGroup.mk pt)
  have hc0_ne : c0 ≠ 0 := fun h0 => pointSOThetaManifold_ne_zero.{0}
    ((thetaPontryaginThomHom_injective 0 2 4 (by omega) (by omega) θ PUnit.{1})
      (h0.trans (map_zero (thetaPontryaginThomHom 0 2 4 (by omega) (by omega) θ PUnit.{1})).symm))
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right 0 2) pt.e_smooth pt.e_imm pt.e_inj
  have hsel_eq : ∀ b : Bool,
      inducedAddHom (0 + 2) (selectBoolHalfSmash θ b) (selectBoolHalfSmash_basepoint θ b)
        (thetaPontryaginThomHom 0 2 4 (by omega) (by omega) θ Bool
          (ThetaBordismGroup.mk (pt.map (ContinuousMap.const PUnit.{1} b)))) = c0 := fun b => by
    dsimp only [c0]
    rw [thetaPontryaginThomHom_mk, thetaPontryaginThomHom_mk,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) (pt.map (ContinuousMap.const PUnit.{1} b)) T,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) pt T]
    unfold thetaPtHomotopyClass thetaPtHomotopyClassAt
    rw [inducedAddHom_homotopyGroupClassOfBallSupport]
    have hfun : (selectBoolHalfSmash θ b).comp (thetaCollapseMapAt (pt.map (ContinuousMap.const PUnit.{1} b)) T
        T.radius T.radius_pos le_rfl) = thetaCollapseMapAt pt T T.radius T.radius_pos le_rfl := by
      ext y; change selectBoolHalfSmash θ b
          (thetaCollapseFunAt (pt.map (ContinuousMap.const PUnit.{1} b)) T T.radius T.radius_pos y) =
        thetaCollapseFunAt pt T T.radius T.radius_pos y
      by_cases hy : y ∈ T.nbhd
      · by_cases hlt : ‖T.fiberVec ⟨y, hy⟩‖ < T.radius
        · rw [thetaCollapseFunAt_of_mem (pt.map (ContinuousMap.const PUnit.{1} b)) T T.radius_pos hy hlt,
            thetaCollapseFunAt_of_mem pt T T.radius_pos hy hlt]
          change (if b = b then _ else _) = _
          rw [if_pos rfl, Subsingleton.elim (pt.f _) PUnit.unit]; rfl
        · rw [thetaCollapseFunAt_of_ge (pt.map (ContinuousMap.const PUnit.{1} b)) T T.radius_pos hy (not_lt.mp hlt),
            thetaCollapseFunAt_of_ge pt T T.radius_pos hy (not_lt.mp hlt)]
          exact selectBoolHalfSmash_basepoint θ b
      · rw [thetaCollapseFunAt_of_not_mem (pt.map (ContinuousMap.const PUnit.{1} b)) T T.radius_pos hy,
          thetaCollapseFunAt_of_not_mem pt T T.radius_pos hy]
        exact selectBoolHalfSmash_basepoint θ b
    exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _
      (ContinuousMap.comp (thetaCollapseMapAt pt T T.radius T.radius_pos le_rfl) ContinuousMap.snd)
      (fun y => congrArg (fun g : C(_, _) => g y) hfun.symm) (fun _ => rfl)
      (fun _ y hy => thetaCollapseMapAt_eq_basepoint_outside_ball pt T T.radius T.radius_pos le_rfl hy)
  have hsel_ne : inducedAddHom (0 + 2) (selectBoolHalfSmash θ true) (selectBoolHalfSmash_basepoint θ true) cF = 0 := by
    dsimp only [cF]
    rw [thetaPontryaginThomHom_mk,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) (pt.map (ContinuousMap.const PUnit.{1} false)) T]
    unfold thetaPtHomotopyClass thetaPtHomotopyClassAt
    rw [inducedAddHom_homotopyGroupClassOfBallSupport]
    have hfun : (selectBoolHalfSmash θ true).comp (thetaCollapseMapAt (pt.map (ContinuousMap.const PUnit.{1} false)) T
        T.radius T.radius_pos le_rfl) =
        ContinuousMap.const _ (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)) := by
      ext y; change selectBoolHalfSmash θ true (thetaCollapseFunAt (pt.map _) T T.radius T.radius_pos y) = _
      unfold thetaCollapseFunAt; split_ifs with hy hlt
      · rfl
      · rfl
      · rfl
    exact (homotopyGroupClassOfBallSupport_eq_of_homotopy (R := ptSupportRadius T) _ _
      (ContinuousMap.const _ (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)))
      (fun y => congrArg (fun g : C(_, _) => g y) hfun.symm) (fun _ => rfl)
      (fun _ _ _ => rfl)).trans
      (homotopyGroupClassOfBallSupport_const_eq_zero (0 + 2) _ (ptSupportRadius T))
  refine ⟨cT, cF, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (inducedAddHom (0 + 2) (selectBoolHalfSmash θ true) (selectBoolHalfSmash_basepoint θ true)) h0
    rw [hsel_eq true, map_zero] at this; exact hc0_ne this
  · intro h0
    have := congrArg (inducedAddHom (0 + 2) (selectBoolHalfSmash θ false) (selectBoolHalfSmash_basepoint θ false)) h0
    rw [hsel_eq false, map_zero] at this; exact hc0_ne this
  · intro hEq
    have := congrArg (inducedAddHom (0 + 2) (selectBoolHalfSmash θ true) (selectBoolHalfSmash_basepoint θ true)) hEq
    rw [hsel_eq true, hsel_ne] at this; exact hc0_ne this

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.Theta
