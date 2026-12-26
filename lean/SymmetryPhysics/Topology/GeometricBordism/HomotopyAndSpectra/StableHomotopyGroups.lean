/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.MOStabilizationHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.RP2NonBounding

/-!
# Stable Pontryagin–Thom Isomorphism `𝔑_n ≃+ π_n^s(MO)`

Proves that the Pontryagin–Thom homomorphism commutes with the structure maps of the unoriented
Thom spectrum `moSpectrum` (`E_k = MO k (2k + 2)`), so the directed system computing
`stableHomotopyGroup moSpectrum n` stabilizes for `j ≥ n + 2`, yielding:
- `suspCollapseSmoothNearZero`, `suspCollapseTransverseZeroData`, `suspZeroPreimageDiffeomorph`:
  zero-section smoothness, transversality, and diffeomorphic preimage `M ≃ₘ ZeroPreimage`;
- `moStructMap_susp_pontryaginThomHom`: stabilization compatibility of `pontryaginThomHom`;
- `stablePontryaginThomHom`, `stablePontryaginThomHom_bijective`,
  `unorientedBordismGroup_equiv_stableHomotopy_MO`: `𝔑_n(pt) ≃+ π_n^s(MO)`;
- `nontrivial_stableHomotopy_MO_zero`, `nontrivial_stableHomotopy_MO_two`: non-vacuous witnesses.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

/-! ### 1. Zero-Section Transversality and Stabilization Compatibility -/

section StabilizationCompatibility

variable {n k N N' : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

private lemma moBase_not_mem_zeroSection_sg {k' N'' : ℕ} : moBase k' N'' ∉ zeroSection k' N'' := by
  rintro ⟨P, hP⟩; have h0 : ‖(0 : TautFiber k' N'' P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm; simp at h0

private def normalProjToStabLinear (hN : n + k ≤ N) (_hNN' : N + 1 ≤ N') :
    (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k))) →L[ℝ]
      EuclideanSpace ℝ (Fin (N' * N')) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => matToEuclid fun i j =>
        if hi : i.1 < N then if hj : j.1 < N then
          (padVec hN (A (projVec hN (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ))))) ⟨i.1, hi⟩
        else 0 else 0
      map_add' := fun A B => PiLp.ext fun idx => by
        set i := (finProdFinEquiv.symm idx).2; set j := (finProdFinEquiv.symm idx).1
        let ej : j.1 < N → EuclideanSpace ℝ (Fin (n + k)) := fun hj => projVec hN (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ))
        change (if hi : i.1 < N then if hj : j.1 < N then (padVec hN ((A + B) (ej hj))) ⟨i.1, hi⟩ else 0 else 0) =
          (if hi : i.1 < N then if hj : j.1 < N then (padVec hN (A (ej hj))) ⟨i.1, hi⟩ else 0 else 0) +
          (if hi : i.1 < N then if hj : j.1 < N then (padVec hN (B (ej hj))) ⟨i.1, hi⟩ else 0 else 0)
        split_ifs <;> simp
      map_smul' := fun c A => PiLp.ext fun idx => by
        set i := (finProdFinEquiv.symm idx).2; set j := (finProdFinEquiv.symm idx).1
        let ej : j.1 < N → EuclideanSpace ℝ (Fin (n + k)) := fun hj => projVec hN (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ))
        change (if hi : i.1 < N then if hj : j.1 < N then (padVec hN ((c • A) (ej hj))) ⟨i.1, hi⟩ else 0 else 0) =
          c * (if hi : i.1 < N then if hj : j.1 < N then (padVec hN (A (ej hj))) ⟨i.1, hi⟩ else 0 else 0)
        split_ifs <;> simp }

private def snocPadLeftCLM (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') (c : ℝ) :
    EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N') :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => c • snocPad hNN' (padVec hN v) 0
      map_add' := fun v w => PiLp.ext fun i => by
        simp only [snocPad, padEuclid_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, map_add]
        split_ifs with hi
        · exact Fin.lastCases (by simp) (fun _ => by simp [mul_add]) (⟨i.1, hi⟩ : Fin (N + 1))
        · simp
      map_smul' := fun r v => PiLp.ext fun i => by
        simp only [snocPad, padEuclid_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, map_smul]
        split_ifs with hi
        · exact Fin.lastCases (by simp) (fun _ => by simp; ring) (⟨i.1, hi⟩ : Fin (N + 1))
        · simp }

private lemma snocPad_add_split (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + k))) (u : ℝ) :
    c • snocPad hNN' (padVec hN v) u = snocPadLeftCLM hN hNN' c v + u • (c • snocPad hNN' 0 1) := by
  change c • snocPad hNN' (padVec hN v) u = c • snocPad hNN' (padVec hN v) 0 + u • (c • snocPad hNN' 0 1)
  refine PiLp.ext fun i => ?_
  simp only [snocPad, padEuclid_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]
  split_ifs with hi
  · exact Fin.lastCases (by simp; ring) (fun _ => by simp) (⟨i.1, hi⟩ : Fin (N + 1))
  · simp

private def stabCornerVec (N N' : ℕ) : EuclideanSpace ℝ (Fin (N' * N')) :=
  matToEuclid fun (i j : Fin N') => if i.1 = N ∧ j.1 = N then (1 : ℝ) else 0

private lemma stabilizeGr_cc (P : Grassmannian k N) (i j : Fin N) : (stabilizeGr P).1 i.castSucc j.castSucc = P.1 i j := by simp [stabilizeGr]
private lemma stabilizeGr_cl (P : Grassmannian k N) (i : Fin N) : (stabilizeGr P).1 i.castSucc (Fin.last N) = 0 := by simp [stabilizeGr]
private lemma stabilizeGr_lc (P : Grassmannian k N) (j : Fin N) : (stabilizeGr P).1 (Fin.last N) j.castSucc = 0 := by simp [stabilizeGr]
private lemma stabilizeGr_ll (P : Grassmannian k N) : (stabilizeGr P).1 (Fin.last N) (Fin.last N) = 1 := by simp [stabilizeGr]

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
private lemma grEmbed_padStab_eq (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') (x : M) :
    grEmbed (k + 1) N' (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))) =
      normalProjToStabLinear hN hNN' (normalProj n e x) + stabCornerVec N N' := by
  apply PiLp.ext; intro idx
  set i : Fin N' := (finProdFinEquiv.symm idx).2; set j : Fin N' := (finProdFinEquiv.symm idx).1
  change (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))).1 i j =
    (if hi : i.1 < N then if hj : j.1 < N then
      (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ))))) ⟨i.1, hi⟩
    else 0 else 0) + (if i.1 = N ∧ j.1 = N then 1 else 0)
  simp only [padGr_apply]
  by_cases hi : i.1 < N + 1 <;> by_cases hj : j.1 < N + 1
  · simp only [dif_pos hi, dif_pos hj]
    by_cases hiN : i.1 < N <;> by_cases hjN : j.1 < N
    · rw [show (⟨i.1, hi⟩ : Fin (N + 1)) = (⟨i.1, hiN⟩ : Fin N).castSucc from rfl,
          show (⟨j.1, hj⟩ : Fin (N + 1)) = (⟨j.1, hjN⟩ : Fin N).castSucc from rfl, stabilizeGr_cc]
      simp [hiN, hjN, hiN.ne, normalGaussMap, normalProjMatrix, normalProjOp]
    · rw [show (⟨i.1, hi⟩ : Fin (N + 1)) = (⟨i.1, hiN⟩ : Fin N).castSucc from rfl,
          show (⟨j.1, hj⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega), stabilizeGr_cl]; simp [hiN, hjN, hiN.ne]
    · rw [show (⟨i.1, hi⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega),
          show (⟨j.1, hj⟩ : Fin (N + 1)) = (⟨j.1, hjN⟩ : Fin N).castSucc from rfl, stabilizeGr_lc]; simp [hiN, hjN.ne]
    · rw [show (⟨i.1, hi⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega),
          show (⟨j.1, hj⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega), stabilizeGr_ll]
      simp [show i.1 = N by omega, show j.1 = N by omega]
  · by_cases hiN : i.1 < N <;> simp [hi, hj, hiN, show ¬ j.1 < N by omega, show j.1 ≠ N by omega]
  · simp [hi, show ¬ i.1 < N by omega, show i.1 ≠ N by omega]
  · simp [hi, show ¬ i.1 < N by omega, show i.1 ≠ N by omega]

private lemma scaledSnocPad_eq_zero_iff (hN : n + k ≤ N) (hNN' : N + 1 ≤ N')
    {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin (n + k))) (u : ℝ) :
    c • snocPad hNN' (padVec hN v) u = 0 ↔ v = 0 ∧ u = 0 := by
  constructor
  · intro h0
    have hsn0 := (smul_eq_zero.mp h0).resolve_left hc
    have hsq : ‖v‖ ^ 2 + u ^ 2 = 0 := by
      have := congrArg norm hsn0
      rwa [norm_snocPad, norm_padVec, norm_zero, Real.sqrt_eq_zero (by positivity)] at this
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg u, norm_nonneg v]),
      by nlinarith [sq_nonneg ‖v‖, sq_nonneg u]⟩
  · rintro ⟨rfl, rfl⟩
    rw [map_zero]; ext i
    simp only [snocPad, padEuclid_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    split_ifs with hi
    · exact Fin.lastCases (by simp) (fun _ => by simp) (⟨i.1, hi⟩ : Fin (N + 1))
    · simp

private def suspCollapseNbhd (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) :
    Set (EuclideanSpace ℝ (Fin (n + k + 1))) :=
  {z | ∃ hy : splitInit z ∈ T.nbhd, ‖T.fiberVec ⟨splitInit z, hy⟩‖ ^ 2 + (splitLast z) ^ 2 < T.radius ^ 2}

omit [CompactSpace M] [T2Space M] in
private lemma isOpen_suspCollapseNbhd (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) :
    IsOpen (suspCollapseNbhd T) := by
  have hpre : IsOpen (splitInit ⁻¹' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))) := T.nbhd.isOpen.preimage splitInit.continuous
  let g : splitInit ⁻¹' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k)))) → ℝ := fun z =>
    ‖T.fiberVec ⟨splitInit z.1, z.2⟩‖ ^ 2 + (splitLast z.1) ^ 2
  have hg : Continuous g := ((T.contMDiff_fiberVec.continuous.comp
    (Continuous.subtype_mk (splitInit.continuous.comp continuous_subtype_val) _)).norm.pow 2).add
    ((splitLast.continuous.comp continuous_subtype_val).pow 2)
  rw [show suspCollapseNbhd T = Subtype.val '' {z : splitInit ⁻¹' (T.nbhd : Set _) | g z < T.radius ^ 2} from
    Set.ext fun z => ⟨fun ⟨hy, hlt⟩ => ⟨⟨z, hy⟩, hlt, rfl⟩, fun ⟨⟨_, hy⟩, hlt, h⟩ => h ▸ ⟨hy, hlt⟩⟩]
  exact hpre.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_lt hg continuous_const)

private lemma suspCollapseMap_eq_base_of_not_mem (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') {z : EuclideanSpace ℝ (Fin (n + k + 1))}
    (hnot : z ∉ suspCollapseNbhd T) : suspCollapseMap T hN hNN' z = moBase (k + 1) N' := by
  change clampStructMap k N N' hNN' (suspMk (moBase k N) (ptCollapseMap T hN (splitInit z))
    (Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2))) = moBase (k + 1) N'
  by_cases hy : splitInit z ∈ T.nbhd
  · have hge : T.radius ^ 2 ≤ ‖T.fiberVec ⟨splitInit z, hy⟩‖ ^ 2 + (splitLast z) ^ 2 :=
      not_lt.mp fun hlt => hnot ⟨hy, hlt⟩
    by_cases hlt1 : ‖T.fiberVec ⟨splitInit z, hy⟩‖ < T.radius
    · rw [show ptCollapseMap T hN (splitInit z) = _ from ptCollapseFunAt_of_mem T hN T.radius_pos hy hlt1]
      by_cases hu : |splitLast z| < T.radius
      · have habs := abs_lt.mp hu
        have huI : (splitLast z / T.radius + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by have : -1 < splitLast z / T.radius := (lt_div_iff₀ T.radius_pos).mpr (by linarith); linarith,
           by have : splitLast z / T.radius < 1 := (div_lt_iff₀ T.radius_pos).mpr (by linarith); linarith⟩
        refine clampStructMap_mk_ge hNN' _ _ ?_
        change 1 ≤ ‖T.radius⁻¹ • padVec hN (T.fiberVec ⟨splitInit z, hy⟩)‖ ^ 2 +
          (2 * (Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) : ℝ) - 1) ^ 2
        rw [Set.projIcc_of_mem zero_le_one huI, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr T.radius_pos), norm_padVec,
          show 2 * ((splitLast z / T.radius + 1) / 2) - 1 = T.radius⁻¹ * splitLast z by
            field_simp [T.radius_pos.ne']; ring,
          mul_pow, mul_pow, ← mul_add, inv_pow, mul_comm, le_mul_inv_iff₀ (pow_pos T.radius_pos 2), one_mul]
        exact hge
      · rcases le_abs.mp (not_lt.mp hu) with hpos | hneg
        · have h1 : Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) = (1 : I) :=
            Set.projIcc_of_right_le zero_le_one (by
              have : 1 ≤ splitLast z / T.radius := (le_div_iff₀ T.radius_pos).mpr (by linarith); linarith)
          rw [h1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl
        · have h0 : Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) = (0 : I) :=
            Set.projIcc_of_le_left zero_le_one (by
              have : splitLast z / T.radius ≤ -1 := (div_le_iff₀ T.radius_pos).mpr (by linarith); linarith)
          rw [h0, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl
    · rw [show ptCollapseMap T hN (splitInit z) = _ from ptCollapseFunAt_of_ge T hN T.radius_pos hy (not_lt.mp hlt1),
        suspMk_eq_basepoint (Or.inl rfl)]; rfl
  · rw [show ptCollapseMap T hN (splitInit z) = _ from ptCollapseFunAt_of_not_mem T hN T.radius_pos hy,
      suspMk_eq_basepoint (Or.inl rfl)]; rfl

private lemma clampStructMap_mk_eq_mkMO {k' N₁ N₂ : ℕ} (hNN' : N₁ + 1 ≤ N₂)
    (P : Grassmannian k' N₁) (v : TautFiber k' N₁ P) (hv : ‖v.1‖ ≤ 1) (s : I)
    (w : EuclideanSpace ℝ (Fin N₂)) (hw : snocPad hNN' v.1 (2 * s.1 - 1) = w)
    (hlt : ‖v.1‖ ^ 2 + (2 * s.1 - 1) ^ 2 < 1) :
    clampStructMap k' N₁ N₂ hNN' (suspMk (moBase k' N₁) (thomMk ⟨Bundle.TotalSpace.mk P v, hv⟩) s) =
      mkMO (padGr hNN' (stabilizeGr P)) w := by
  have hmem : (padGr hNN' (stabilizeGr P)).1 *ᵥ w = (w : Fin N₂ → ℝ) := by
    rw [← hw]; exact padStabGr_mulVec_snocPad hNN' P v.1 (2 * s.1 - 1) v.2
  have hle : ‖grProjVec (padGr hNN' (stabilizeGr P)) w‖ ≤ 1 := by
    rw [grProjVec_eq_self hmem, ← hw, norm_snocPad]; exact Real.sqrt_le_one.mpr hlt.le
  rw [clampStructMap_mk_lt hNN' ⟨Bundle.TotalSpace.mk P v, hv⟩ s hlt, mkMO_of_norm_le_one hle]
  apply congrArg thomMk; apply Subtype.ext; refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
  change snocPad hNN' v.1 (2 * s.1 - 1) = grProjVec (padGr hNN' (stabilizeGr P)) w; rw [grProjVec_eq_self hmem, hw]

private lemma suspCollapseMap_eq_mkMO (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') {z : EuclideanSpace ℝ (Fin (n + k + 1))}
    (hz : z ∈ suspCollapseNbhd T) :
    suspCollapseMap T hN hNN' z =
      mkMO (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN (T.retract ⟨splitInit z, hz.1⟩))))
        (T.radius⁻¹ • snocPad hNN' (padVec hN (T.fiberVec ⟨splitInit z, hz.1⟩)) (splitLast z)) := by
  have hsub_t : |splitLast z| < T.radius := by
    have hsq : |splitLast z| ^ 2 < T.radius ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖T.fiberVec ⟨splitInit z, hz.1⟩‖, hz.2]
    nlinarith [abs_nonneg (splitLast z), T.radius_pos]
  have hlt1 : ‖T.fiberVec ⟨splitInit z, hz.1⟩‖ < T.radius := T.fiberVec_norm_lt ⟨splitInit z, hz.1⟩
  have habs := abs_lt.mp hsub_t
  have huI : (splitLast z / T.radius + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by have : -1 < splitLast z / T.radius := (lt_div_iff₀ T.radius_pos).mpr (by linarith); linarith,
     by have : splitLast z / T.radius < 1 := (div_lt_iff₀ T.radius_pos).mpr (by linarith); linarith⟩
  set s : I := Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2)
  have h2s : 2 * (s : ℝ) - 1 = T.radius⁻¹ * splitLast z := by
    change 2 * (Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) : ℝ) - 1 = _
    rw [Set.projIcc_of_mem zero_le_one huI]; field_simp [T.radius_pos.ne']; ring
  have hlt_sq : ‖T.radius⁻¹ • padVec hN (T.fiberVec ⟨splitInit z, hz.1⟩)‖ ^ 2 + (2 * (s : ℝ) - 1) ^ 2 < 1 := by
    rw [h2s, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.radius_pos), norm_padVec,
      mul_pow, mul_pow, ← mul_add, inv_pow, mul_comm, mul_inv_lt_iff₀ (pow_pos T.radius_pos 2), one_mul]
    exact hz.2
  change clampStructMap k N N' hNN' (suspMk (moBase k N) (ptCollapseMap T hN (splitInit z)) s) = _
  rw [show ptCollapseMap T hN (splitInit z) = _ from ptCollapseFunAt_of_mem T hN T.radius_pos hz.1 hlt1]
  exact clampStructMap_mk_eq_mkMO hNN' _ _ _ s _ (by rw [h2s, snocPad_smul]) hlt_sq

/-- Smooth-near-zero data for `suspCollapseMap T hN hNN'`. -/
def suspCollapseSmoothNearZero (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    SmoothNearZeroData (suspCollapseMap T hN hNN') Set.univ := by
  let Uo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + k + 1))) :=
    ⟨suspCollapseNbhd T, isOpen_suspCollapseNbhd T⟩
  let baseP : ∀ z, z ∈ suspCollapseNbhd T → Grassmannian (k + 1) N' := fun z hz =>
    padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN (T.retract ⟨splitInit z, hz.1⟩)))
  let fibV : EuclideanSpace ℝ (Fin (n + k + 1)) → EuclideanSpace ℝ (Fin N') := fun z =>
    if hz : z ∈ suspCollapseNbhd T then
      T.radius⁻¹ • snocPad hNN' (padVec hN (T.fiberVec ⟨splitInit z, hz.1⟩)) (splitLast z)
    else 0
  let incl : Uo → T.nbhd := fun w => ⟨splitInit w.1, w.2.1⟩
  have hincl : ContMDiff (𝓡 (n + k + 1)) (𝓡 (n + k)) ∞ incl :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (splitInit.contDiff.contMDiff.comp (contMDiff_subtype_val (U := Uo)))
  refine
    { nbhd := suspCollapseNbhd T, isOpen_nbhd := isOpen_suspCollapseNbhd T
      zero_subset := fun z ⟨_, hzz⟩ => by
        by_contra hnot
        exact moBase_not_mem_zeroSection_sg (by
          change suspCollapseMap T hN hNN' z ∈ zeroSection (k + 1) N' at hzz
          rwa [suspCollapseMap_eq_base_of_not_mem T hN hNN' hnot] at hzz)
      baseProj := baseP
      baseEmb := fun z => if hz : z ∈ suspCollapseNbhd T then grEmbed (k + 1) N' (baseP z hz) else 0
      fiberVec := fibV, baseEmb_eq := fun _ hz => dif_pos hz
      eq_mkMO := fun z hz => by simp only [fibV, dif_pos hz]; exact suspCollapseMap_eq_mkMO T hN hNN' hz
      fiberVec_mem := fun z hz => by
        simp only [fibV, dif_pos hz, baseP]
        change (padGr hNN' (stabilizeGr _)).1 *ᵥ (T.radius⁻¹ • (snocPad hNN' _ _ : Fin N' → ℝ)) = _
        rw [Matrix.mulVec_smul, padStabGr_mulVec_snocPad hNN' _ _ _
          (normalGaussMap_mulVec_padVec he_imm hN (T.fiberVec_mem_normal ⟨splitInit z, hz.1⟩))]; rfl
      fiberVec_norm_lt := fun z hz => by
        simp only [fibV, dif_pos hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.radius_pos),
          norm_snocPad, norm_padVec]
        rw [inv_mul_lt_iff₀ T.radius_pos, mul_one]; exact Real.sqrt_lt' T.radius_pos |>.mpr hz.2
      contDiffOn_base := fun z hz => by
        have hmd : ContMDiff (𝓡 (n + k + 1)) (𝓡 (N' * N')) ∞
            (fun w : Uo => normalProjToStabLinear hN hNN' (normalProj n e (T.retract (incl w))) + stabCornerVec N N') :=
          ((normalProjToStabLinear hN hNN').contDiff.contMDiff.comp
            ((contMDiff_normalProj he he_imm).comp (T.contMDiff_retract.comp hincl))).add contMDiff_const
        rw [← contMDiffWithinAt_iff_contDiffWithinAt]
        exact ((contMDiffAt_subtype_iff (U := Uo) (x := ⟨z, hz⟩)).mp
          ((hmd ⟨z, hz⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
            dsimp only; rw [dif_pos (show w.1 ∈ suspCollapseNbhd T from w.2)]
            exact grEmbed_padStab_eq hN hNN' (T.retract (incl w))))).contMDiffWithinAt
      contDiffOn_fiber := fun z hz => by
        have hmd : ContMDiff (𝓡 (n + k + 1)) (𝓡 N') ∞
            (fun w : Uo => snocPadLeftCLM hN hNN' T.radius⁻¹ (T.fiberVec (incl w)) +
              splitLast w.1 • (T.radius⁻¹ • snocPad hNN' 0 1)) :=
          ((snocPadLeftCLM hN hNN' T.radius⁻¹).contDiff.contMDiff.comp (T.contMDiff_fiberVec.comp hincl)).add
            ((splitLast.contDiff.contMDiff.comp (contMDiff_subtype_val (U := Uo))).smul contMDiff_const)
        rw [← contMDiffWithinAt_iff_contDiffWithinAt]
        exact ((contMDiffAt_subtype_iff (U := Uo) (x := ⟨z, hz⟩)).mp
          ((hmd ⟨z, hz⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
            dsimp only [fibV]; rw [dif_pos (show w.1 ∈ suspCollapseNbhd T from w.2)]
            exact snocPad_add_split hN hNN' T.radius⁻¹ _ _))).contMDiffWithinAt }

/-- `suspCollapseMap T hN hNN'` is transverse to `zeroSection (k + 1) N'` on `Set.univ`. -/
def suspCollapseTransverseZeroData (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    TransverseZeroData (suspCollapseMap T hN hNN') Set.univ where
  toSmoothNearZeroData := suspCollapseSmoothNearZero T hN hNN'
  transverse := fun z _ hzz => by
    let D := suspCollapseSmoothNearZero T hN hNN'
    have hz : z ∈ D.nbhd := D.zero_subset ⟨mem_univ _, hzz⟩
    refine ⟨hz, fun hv0 e_gr hPe w => ?_⟩
    set x := T.retract ⟨splitInit z, hz.1⟩
    have hfv0 : T.fiberVec ⟨splitInit z, hz.1⟩ = 0 ∧ splitLast z = 0 :=
      (scaledSnocPad_eq_zero_iff hN hNN' (inv_ne_zero T.radius_pos.ne') _ _).mp <| by
        change (if h' : z ∈ D.nbhd then T.radius⁻¹ • snocPad hNN' (padVec hN (T.fiberVec ⟨splitInit z, h'.1⟩))
          (splitLast z) else 0) = 0 at hv0
        rwa [dif_pos hz] at hv0
    have hz_eq : z = snocCLM (e x, 0) := PiLp.ext fun i => Fin.lastCases
      (by simpa [snocCLM, splitLast] using hfv0.2)
      (fun j => by
        have hval := T.val_eq_emb_add_fiberVec ⟨splitInit z, hz.1⟩
        rw [hfv0.1, add_zero] at hval
        simpa [snocCLM, splitInit, x] using congrFun (congrArg WithLp.ofLp hval) j) i
    let zt : TautFiber (k + 1) N' (D.baseProj z hz) := tautLift e_gr (D.baseProj z hz) w
    let ztInit : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i => zt.1 ⟨i.1, by omega⟩
    let α : ℝ := zt.1 ⟨N, by omega⟩
    have hzt_eq : zt.1 = snocPad hNN' (padVec hN (normalProj n e x (projVec hN ztInit))) α := by
      ext i; have hmul := congrFun zt.2 i; rw [Matrix.mulVec, dotProduct] at hmul
      simp only [snocPad, padEuclid_apply]
      by_cases hi : i.1 < N + 1
      · simp only [dif_pos hi]
        by_cases hiN : i.1 < N
        · let i' : Fin N := ⟨i.1, hiN⟩
          have hi_eq : (⟨i.1, hi⟩ : Fin (N + 1)) = i'.castSucc := rfl
          rw [hi_eq, show (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc _ _) i'.castSucc =
            (padVec hN (normalProj n e x (projVec hN ztInit))) i' by simp]
          have hmul' : (normalProjMatrix n e hN x *ᵥ ztInit) i' = zt.1 i := by
            rw [← hmul]; simp only [Matrix.mulVec, dotProduct]
            let eqN : Fin (N + (N' - N)) ≃ Fin N' := finCongr (Nat.add_sub_of_le (by omega))
            rw [← eqN.sum_comp, Fin.sum_univ_add]
            have h1 : (∑ r : Fin N, (D.baseProj z hz).1 i (eqN (Fin.castAdd (N' - N) r)) *
                zt.1 (eqN (Fin.castAdd (N' - N) r))) = ∑ r : Fin N, normalProjMatrix n e hN x i' r * ztInit r :=
              Finset.sum_congr rfl fun r _ => by
                change (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))).1 i ⟨r.1, _⟩ * zt.1 ⟨r.1, _⟩ = _
                simp only [padGr_apply, dif_pos hi, dif_pos (show r.1 < N + 1 by omega)]
                rw [hi_eq, show (⟨r.1, show r.1 < N + 1 by omega⟩ : Fin (N + 1)) = r.castSucc from rfl, stabilizeGr_cc]; rfl
            have h2 : (∑ r : Fin (N' - N), (D.baseProj z hz).1 i (eqN (Fin.natAdd N r)) *
                zt.1 (eqN (Fin.natAdd N r))) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                change (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))).1 i (eqN (Fin.natAdd N r)) * _ = 0
                simp only [padGr_apply, dif_pos hi]
                by_cases hr1 : (eqN (Fin.natAdd N r)).1 < N + 1
                · simp only [dif_pos hr1]
                  have hval : (eqN (Fin.natAdd N r)).1 = N + r.1 := by simp [eqN]
                  rw [hi_eq, show (⟨(eqN (Fin.natAdd N r)).1, hr1⟩ : Fin (N + 1)) = Fin.last N from
                    Fin.ext (by dsimp; omega), stabilizeGr_cl, zero_mul]
                · simp [hr1]
            rw [h1, h2, add_zero]
          rw [normalProjMatrix_mulVec] at hmul'; exact hmul'.symm
        · rw [show (⟨i.1, hi⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega),
            show (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc _ _) (Fin.last N) = α by simp]
          exact congrArg zt.1 (Fin.ext (by dsimp; omega))
      · simp only [dif_neg hi]; rw [← hmul]
        exact Finset.sum_eq_zero fun r _ => by
          show (padGr hNN' (stabilizeGr (normalGaussMap n e he_imm hN x))).1 i r * zt.1 r = 0
          simp [padGr_apply, hi]
    let v_n : EuclideanSpace ℝ (Fin (n + k)) := T.radius • normalProj n e x (projVec hN ztInit)
    have hv_n : v_n ∈ normalSubspace n e x := Submodule.smul_mem _ _ (normalProj_mem e x _)
    let v_aug : EuclideanSpace ℝ (Fin (n + k + 1)) := snocCLM (v_n, T.radius * α)
    have hdiff : DifferentiableAt ℝ D.fiberVec z :=
      (D.contDiffOn_fiber.contDiffAt (D.isOpen_nbhd.mem_nhds hz)).differentiableAt (by simp)
    have hfd : fderiv ℝ D.fiberVec z v_aug = zt.1 := by
      let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he he_imm
      let γ : ℝ → EuclideanSpace ℝ (Fin (n + k + 1)) := fun t => z + t • v_aug
      have hγ : HasDerivAt γ v_aug 0 := by
        rw [show γ = fun t => z + t • v_aug from rfl, hasDerivAt_const_add_iff]
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v_aug
      have hdiff' : HasFDerivAt D.fiberVec (fderiv ℝ D.fiberVec z) (γ 0) := by
        rw [show γ 0 = z by simp [γ]]; exact hdiff.hasFDerivAt
      have hchain : HasDerivAt (D.fiberVec ∘ γ) (fderiv ℝ D.fiberVec z v_aug) 0 := hdiff'.comp_hasDerivAt 0 hγ
      have hg : HasDerivAt (fun t : ℝ => t • zt.1) zt.1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const zt.1
      let δ : ℝ := T.radius / (‖v_aug‖ + 1)
      have hev : (D.fiberVec ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => t • zt.1) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos T.radius_pos (by positivity) : 0 < δ)] with t ht
        have htv_aug : ‖t • v_aug‖ < T.radius := by
          have ht_lt : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |t| * (‖v_aug‖ + 1) < T.radius := (lt_div_iff₀ (by positivity : 0 < ‖v_aug‖ + 1)).mp ht_lt
          nlinarith [abs_nonneg t]
        have hsq_lt : ‖t • v_n‖ ^ 2 + (t * (T.radius * α)) ^ 2 < T.radius ^ 2 := by
          have hnorm_eq : ‖t • v_aug‖ ^ 2 = ‖t • v_n‖ ^ 2 + (t * (T.radius * α)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
            simp [v_aug, snocCLM, mul_pow, sq_abs]
          rw [← hnorm_eq]; nlinarith [norm_nonneg (t • v_aug), T.radius_pos]
        have htv_lt : ‖t • v_n‖ < T.radius := by nlinarith [norm_nonneg (t • v_n), sq_nonneg (t * (T.radius * α)), T.radius_pos]
        let p : NormalOpenDiskBundle n e T.radius := ⟨⟨(x, t • v_n), Submodule.smul_mem _ t hv_n⟩, htv_lt⟩
        have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = splitInit (γ t) := by
          rw [T.diffeo_val p]; simp [γ, hz_eq, v_aug, map_add, map_smul, normalExp, p]
        have hy : splitInit (γ t) ∈ T.nbhd := hdp ▸ (T.diffeo p).2
        have hfv : T.fiberVec ⟨splitInit (γ t), hy⟩ = t • v_n := by
          rw [show (⟨splitInit (γ t), hy⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm]
          simp [TubularNeighborhood.fiberVec, p]
        have hlast : splitLast (γ t) = t * (T.radius * α) := by simp [γ, hz_eq, v_aug, map_add, map_smul]
        have hU_mem : γ t ∈ D.nbhd := ⟨hy, by rw [hfv, hlast]; exact hsq_lt⟩
        change (if h : γ t ∈ D.nbhd then T.radius⁻¹ • snocPad hNN' (padVec hN (T.fiberVec ⟨splitInit (γ t), h.1⟩))
          (splitLast (γ t)) else 0) = t • zt.1
        rw [dif_pos hU_mem, hfv, hlast, hzt_eq,
          show padVec hN (t • v_n) = (t * T.radius) • padVec hN (normalProj n e x (projVec hN ztInit)) by
            simp only [v_n, map_smul, smul_smul],
          show t * (T.radius * α) = (t * T.radius) * α by ring, snocPad_smul, smul_smul,
          show T.radius⁻¹ * (t * T.radius) = t by field_simp [T.radius_pos.ne']]
      exact hchain.unique (hg.congr_of_eventuallyEq hev)
    refine ⟨v_aug, ?_⟩
    have hcomp_fd : fderiv ℝ (tautProjCLM e_gr ∘ D.fiberVec) z = (tautProjCLM e_gr).comp (fderiv ℝ D.fiberVec z) :=
      ((tautProjCLM e_gr).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    rw [hcomp_fd, ContinuousLinearMap.comp_apply, hfd]; exact tautProj_tautLift e_gr hPe w

private def snocInitCLM : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 1)) :=
  snocCLM.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + k))) ℝ)

/-- Smooth diffeomorphism `M ≃ₘ ZeroPreimage (suspCollapseBallSupported T hN hNN')`. -/
def suspZeroPreimageDiffeomorph (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    let h : BallSupportedMO (n + (k + 1)) (k + 1) N' := suspCollapseBallSupported T hN hNN'
    let Tz : TransverseZeroData h.toContinuousMap Set.univ := suspCollapseTransverseZeroData T hN hNN'
    letI := chartedSpaceZeroPreimage (n := n) (k := k + 1) h Tz
    Diffeomorph (𝓡 n) (𝓡 n) M (ZeroPreimage h) ∞ := by
  let h : BallSupportedMO (n + (k + 1)) (k + 1) N' := suspCollapseBallSupported T hN hNN'
  let Tz : TransverseZeroData h.toContinuousMap Set.univ := suspCollapseTransverseZeroData T hN hNN'
  let _ := chartedSpaceZeroPreimage (n := n) (k := k + 1) h Tz
  have _ := isManifold_zeroPreimage (n := n) (k := k + 1) h Tz
  let toF : M → ZeroPreimage h := fun x =>
    ⟨snocCLM (e x, 0), by
      have hy : splitInit (snocCLM (e x, 0)) ∈ T.nbhd := by simpa using T.mem_nbhd_of_mem_range x
      have hfv : T.fiberVec ⟨splitInit (snocCLM (e x, 0)), hy⟩ = 0 := by
        have h0 := T.val_eq_emb_add_fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩
        rw [T.retract_apply_emb x] at h0
        have : T.fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩ = 0 :=
          (add_left_cancel (show e x + 0 = e x + T.fiberVec ⟨e x, T.mem_nbhd_of_mem_range x⟩ by simpa using h0)).symm
        simpa [splitInit_snocCLM] using this
      have hU : snocCLM (e x, 0) ∈ Tz.nbhd := ⟨hy, by rw [hfv, splitLast_snocCLM]; simp [T.radius_pos]⟩
      exact (Tz.mem_zeroSection_iff hU).mpr (by
        change (if h' : snocCLM (e x, 0) ∈ Tz.nbhd then _ else 0) = 0
        rw [dif_pos hU]; exact (scaledSnocPad_eq_zero_iff hN hNN' (inv_ne_zero T.radius_pos.ne') _ _).mpr ⟨hfv, by simp⟩)⟩
  let invF : ZeroPreimage h → M := fun z => T.retract ⟨splitInit z.1, (Tz.zero_subset ⟨mem_univ _, z.2⟩).1⟩
  let e' : M → EuclideanSpace ℝ (Fin (n + k + 1)) := fun x => snocInitCLM (e x)
  have he' : ContMDiff (𝓡 n) (𝓡 (n + k + 1)) ∞ e' := snocInitCLM.contDiff.contMDiff.comp he
  refine
    { toEquiv :=
        { toFun := toF, invFun := invF
          left_inv := fun x => by simp [toF, invF, T.retract_apply_emb]
          right_inv := fun z => Subtype.ext <| by
            have hz := Tz.zero_subset ⟨mem_univ _, z.2⟩
            have hfv0 : T.fiberVec ⟨splitInit z.1, hz.1⟩ = 0 ∧ splitLast z.1 = 0 :=
              (scaledSnocPad_eq_zero_iff hN hNN' (inv_ne_zero T.radius_pos.ne') _ _).mp <| by
                have hv0 := (Tz.mem_zeroSection_iff hz).mp z.2
                change (if h' : z.1 ∈ Tz.nbhd then T.radius⁻¹ • snocPad hNN'
                  (padVec hN (T.fiberVec ⟨splitInit z.1, h'.1⟩)) (splitLast z.1) else 0) = 0 at hv0
                rwa [dif_pos hz] at hv0
            exact PiLp.ext fun i => Fin.lastCases (by simpa [toF, snocCLM, splitLast] using hfv0.2.symm)
              (fun j => by
                have hval := T.val_eq_emb_add_fiberVec ⟨splitInit z.1, hz.1⟩
                rw [hfv0.1, add_zero] at hval
                simpa [toF, invF, snocCLM, splitInit] using (congrFun (congrArg WithLp.ofLp hval) j).symm) i }
      contMDiff_toFun := fun x₀ => by
        rw [contMDiffAt_iff]; refine ⟨(he'.continuous.subtype_mk _).continuousAt, ?_⟩
        let y₀ : ZeroPreimage h := toF x₀
        let c := Classical.choice (exists_zeroPreimageChartData h Tz y₀)
        let L : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (euclidAddSubEquiv n (k + 1)).toContinuousLinearMap.comp c.d.π
        have he'_at : ContDiffAt ℝ ∞ (writtenInExtChartAt (𝓡 n) (𝓡 (n + k + 1)) x₀ e') (extChartAt (𝓡 n) x₀ x₀) := by
          simpa [modelWithCornersSelf_coe, range_id] using (contMDiffAt_iff.mp (he' x₀)).2.contDiffAt (by simp)
        have hmem_src : writtenInExtChartAt (𝓡 n) (𝓡 (n + k + 1)) x₀ e' (extChartAt (𝓡 n) x₀ x₀) ∈ c.d.ψ.source := by
          have h1 : writtenInExtChartAt (𝓡 n) (𝓡 (n + k + 1)) x₀ e' (extChartAt (𝓡 n) x₀ x₀) = y₀.1 := by
            simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
              OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
              id_eq, Function.comp_apply, (chartAt _ x₀).left_inv (mem_chart_source _ x₀), y₀, toF, e', snocInitCLM]; rfl
          rw [h1]; exact c.d.mem_source
        have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x₀ toF =ᶠ[𝓝 (extChartAt (𝓡 n) x₀ x₀)]
            (L ∘ writtenInExtChartAt (𝓡 n) (𝓡 (n + k + 1)) x₀ e') := by
          filter_upwards [he'_at.continuousAt.preimage_mem_nhds (c.d.ψ.open_source.mem_nhds hmem_src)] with u hu
          exact congrArg (euclidAddSubEquiv n (k + 1)) (congrArg Prod.fst (c.d.eq_pair _ hu))
        exact ((L.contDiff.contDiffAt.comp _ he'_at).congr_of_eventuallyEq hev).contDiffWithinAt
      contMDiff_invFun := T.contMDiff_retract.comp
        ((ContMDiff.subtypeVal_comp_iff _ _).mp (splitInit.contDiff.contMDiff.comp (contMDiff_zeroPreimage_val h Tz))) }

/-- **Stabilization compatibility of the Pontryagin–Thom homomorphism:**
applying `Σ` followed by `moStructMap k N N' hNN'` sends `pontryaginThomHom n k N hk hN x` to
`pontryaginThomHom n (k + 1) N' _ _ x`. -/
theorem moStructMap_susp_pontryaginThomHom (n k N N' : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (hNN' : N + 1 ≤ N') (x : UnorientedBordismGroup.{0} n PUnit) :
    letI : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le (by omega)
    letI : Nonempty (Fin (n + k + 1)) := fin_nonempty_of_one_le (by omega)
    inducedAddHom (n + k + 1) (moStructMap k N N' hNN') (moStructMap_base k N N' hNN')
        (suspHomotopyHom (n + k) (moBase k N) (pontryaginThomHom n k N hk hN x)) =
      pontryaginThomHom n (k + 1) N' (by omega) (by omega) x := by
  let _ : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le (by omega)
  let _ : Nonempty (Fin (n + k + 1)) := fin_nonempty_of_one_le (by omega)
  have hN0 : n + k ≤ N := by omega
  refine Quotient.inductionOn' x fun s => ?_
  change inducedAddHom (n + k + 1) (moStructMap k N N' hNN') (moStructMap_base k N N' hNN')
      (suspHomotopyHom (n + k) (moBase k N) (pontryaginThomClass n k N hk hN s)) =
    pontryaginThomHom n (k + 1) N' (by omega) (by omega) (UnorientedBordismGroupK.mk s)
  obtain ⟨e, he, he_inj, he_imm⟩ := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) he he_imm he_inj
  rw [pontryaginThomClass_eq_ptHomotopyClass hk hN he he_inj he_imm T,
    inducedAddHom_moStructMap_eq_clamp, inducedAddHom_clamp_susp_eq]
  let h : BallSupportedMO (n + (k + 1)) (k + 1) N' := suspCollapseBallSupported T hN0 hNN'
  let Tz : TransverseZeroData h.toContinuousMap Set.univ := suspCollapseTransverseZeroData T hN0 hNN'
  let _ := chartedSpaceZeroPreimage (n := n) (k := k + 1) h Tz
  have _ := isManifold_zeroPreimage (n := n) (k := k + 1) h Tz
  have hinv : pontryaginThomInv n (k + 1) N' h.homotopyClass = UnorientedBordismGroupK.mk s := by
    rw [pontryaginThomInv_eq_mk_of_transverse (n := n) (k := k + 1) h Tz]
    exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (suspZeroPreimageDiffeomorph T hN0 hNN').symm (fun _ => rfl)⟩
  rw [← hinv, pontryaginThomHom_comp_inv n (k + 1) N' (by omega) (by omega)]

end StabilizationCompatibility

/-! ### 2. Stable Pontryagin–Thom Isomorphism and Non-Vacuous Witnesses -/

section StablePontryaginThom

/-- Degree-cast isomorphism `PointedHomotopyGroup m₁ X x₀ ≃+ PointedHomotopyGroup m₂ X x₀`. -/
def pointedHomotopyGroupCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) [Nonempty (Fin m₁)] [Nonempty (Fin m₂)]
    {X : Type*} [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyGroup m₁ X x₀ ≃+ PointedHomotopyGroup m₂ X x₀ := by subst h; exact AddEquiv.refl _

private lemma pointedHomotopyGroupCongr_step {m₁ m₂ : ℕ} (h : m₁ = m₂) [Nonempty (Fin m₁)] [Nonempty (Fin m₂)]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(ReducedSuspension X x₀, Y)) (hf : f (suspBasepoint x₀) = y₀) (a : PointedHomotopyGroup m₁ X x₀) :
    pointedHomotopyGroupCongr (congrArg (· + 1) h) y₀ (inducedAddHom (m₁ + 1) f hf (suspHomotopyHom m₁ x₀ a)) =
      inducedAddHom (m₂ + 1) f hf (suspHomotopyHom m₂ x₀ (pointedHomotopyGroupCongr h x₀ a)) := by subst h; rfl

/-- Level-`r` Pontryagin–Thom isomorphism `𝔑_n(pt) ≃+ π_{deg + r}(MO(shift + r, 2(shift + r) + 2))` for `r ≥ n + 2`. -/
def moLevelPontryaginThomEquiv (n r : ℕ) (hr : n + 2 ≤ r) :
    UnorientedBordismGroup.{0} n PUnit ≃+ spectrumLevelGroup moSpectrum (n : ℤ) r :=
  let k := stableShift (n : ℤ) + r
  let hdeg : n + k = stableDeg (n : ℤ) + r := by have := stableDeg_nat_eq n; omega
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  letI : Nonempty (Fin (stableDeg (n : ℤ) + r)) := fin_nonempty_of_one_le (by omega)
  (pontryaginThomEquiv.{0} n k (2 * k + 2) (by omega) (by omega)).trans
    (pointedHomotopyGroupCongr hdeg (moSpectrum.base k))

/-- For `j ≥ n + 2`, `spectrumStepHom moSpectrum n j` commutes with `moLevelPontryaginThomEquiv`. -/
lemma spectrumStepHom_mo_compat (n j : ℕ) (hj : n + 2 ≤ j) (x : UnorientedBordismGroup.{0} n PUnit) :
    spectrumStepHom moSpectrum (n : ℤ) j (moLevelPontryaginThomEquiv n j hj x) =
      moLevelPontryaginThomEquiv n (j + 1) (by omega) x := by
  let k := stableShift (n : ℤ) + j
  have hdeg : n + k = stableDeg (n : ℤ) + j := by have := stableDeg_nat_eq n; omega
  have : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le (by omega)
  have : Nonempty (Fin (stableDeg (n : ℤ) + j)) := fin_nonempty_of_one_le (by omega)
  have hstep := pointedHomotopyGroupCongr_step hdeg (moSpectrum.structMap k) (moSpectrum.structMap_base k)
    (pontryaginThomHom.{0} n k (2 * k + 2) (by omega) (by omega) x)
  change inducedAddHom (stableDeg (n : ℤ) + j + 1) (moSpectrum.structMap k) (moSpectrum.structMap_base k)
      (suspHomotopyHom (stableDeg (n : ℤ) + j) (moSpectrum.base k)
        (pointedHomotopyGroupCongr hdeg (moSpectrum.base k) (pontryaginThomHom.{0} n k (2 * k + 2) (by omega) (by omega) x))) =
    pointedHomotopyGroupCongr (congrArg (· + 1) hdeg) (moSpectrum.base (k + 1))
      (pontryaginThomHom.{0} n (k + 1) (2 * (k + 1) + 2) (by omega) (by omega) x)
  rw [← hstep]
  exact congrArg (pointedHomotopyGroupCongr (congrArg (· + 1) hdeg) (moSpectrum.base (k + 1)))
    (moStructMap_susp_pontryaginThomHom n k (2 * k + 2) (2 * (k + 1) + 2) (by omega) (by omega) (by omega) x)

/-- For `j ≥ n + 2`, the spectrum transition homomorphism `spectrumStepHom moSpectrum n j` is bijective. -/
theorem spectrumStepHom_mo_bijective (n j : ℕ) (hj : n + 2 ≤ j) :
    Function.Bijective (spectrumStepHom moSpectrum (n : ℤ) j) := by
  have heq : (spectrumStepHom moSpectrum (n : ℤ) j :
      spectrumLevelGroup moSpectrum (n : ℤ) j → spectrumLevelGroup moSpectrum (n : ℤ) (j + 1)) =
      (moLevelPontryaginThomEquiv n (j + 1) (by omega)) ∘ (moLevelPontryaginThomEquiv n j hj).symm := by
    funext α; simpa using spectrumStepHom_mo_compat n j hj ((moLevelPontryaginThomEquiv n j hj).symm α)
  rw [heq]; exact (moLevelPontryaginThomEquiv n (j + 1) (by omega)).bijective.comp (moLevelPontryaginThomEquiv n j hj).symm.bijective

/-- **The stable Pontryagin–Thom homomorphism** `𝔑_n(pt) →+ π_n^s(MO)`. -/
def stablePontryaginThomHom (n : ℕ) :
    UnorientedBordismGroup.{0} n PUnit →+ stableHomotopyGroup moSpectrum (n : ℤ) :=
  (stableHomotopyGroupOf moSpectrum (n : ℤ) (n + 2)).comp (moLevelPontryaginThomEquiv n (n + 2) le_rfl).toAddMonoidHom

/-- **Stable Pontryagin–Thom Theorem (bijectivity):** `𝔑_n(pt) →+ π_n^s(MO)` is bijective for every `n : ℕ`. -/
theorem stablePontryaginThomHom_bijective (n : ℕ) : Function.Bijective (stablePontryaginThomHom n) :=
  (SeqColimit.of_bijective_of_eventually_bijective (spectrumStepHom moSpectrum (n : ℤ))
    (r₀ := n + 2) (r := n + 2) le_rfl (spectrumStepHom_mo_bijective n)).comp
    (moLevelPontryaginThomEquiv n (n + 2) le_rfl).bijective

/-- **Stable Pontryagin–Thom Isomorphism:** `𝔑_n(pt) ≃+ π_n^s(MO)` for every `n : ℕ`. -/
def unorientedBordismGroup_equiv_stableHomotopy_MO (n : ℕ) :
    UnorientedBordismGroup.{0} n PUnit ≃+ stableHomotopyGroup moSpectrum (n : ℤ) :=
  AddEquiv.ofBijective (stablePontryaginThomHom n) (stablePontryaginThomHom_bijective n)

/-- Non-vacuous witness (`n = 0`): `π_0^s(MO)` is nontrivial, witnessed by `[Unit] ≠ 0 ∈ 𝔑_0(pt)`. -/
theorem nontrivial_stableHomotopy_MO_zero : Nontrivial (stableHomotopyGroup moSpectrum 0) :=
  ⟨stablePontryaginThomHom 0 (UnorientedBordismGroupK.mk pointSingularManifold), 0,
    fun h => point_ne_zero <| (stablePontryaginThomHom_bijective 0).1 (by rw [h, map_zero])⟩

/-- Non-vacuous witness (`n = 2`): `π_2^s(MO)` is nontrivial, witnessed by `[ℝℙ²] ≠ 0 ∈ 𝔑_2(pt)`. -/
theorem nontrivial_stableHomotopy_MO_two : Nontrivial (stableHomotopyGroup moSpectrum 2) :=
  ⟨stablePontryaginThomHom 2 (UnorientedBordismGroupK.mk (HausdorffSingularManifold.ofSingular (rpSingularManifold.{0} 2))), 0,
    fun h => rp2_class_ne_zero.{0} <| (stablePontryaginThomHom_bijective 2).1 (by rw [h, map_zero])⟩

end StablePontryaginThom

end SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
