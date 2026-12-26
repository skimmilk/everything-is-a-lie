/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PointedHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TautologicalThom

/-!
# Disk Neighborhoods and Radial Expansion in `MO(k, N)`

This module sets up the point-set topology of the Thom space `MO k N` near its zero section:

1. **Orthogonal projection `grProjVec` and `mkMO`:** globally continuous map
   `Grassmannian k N × ℝ^N → MO k N` projecting `w` onto `range P` and collapsing norms `≥ 1` to
   the Thom basepoint `moBase k N`.
2. **Disk neighborhoods and open-disk lift:** `zeroSection k N`, `closedDiskMO k N r`,
   `openDiskMO k N r`, the open embedding `openDiskToMO : OpenDiskBundle k N → MO k N`, and
   `liftOpenDisk`.
3. **Radial Thom expansion and ball-supported reduction:** `thomExpand : I × MO k N → MO k N`,
   `BallSupportedMO m k N`, `exists_ballSupportedMO_of_homotopyClass`, and
   `exists_ballSupported_homotopy_of_eq`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Zero Section, Disk Neighborhoods, and Open Disk Bundle in `MO k N` -/

section MODiskStructure

/-- Basepoint `∞` of `MO k N`. -/
abbrev moBase (k N : ℕ) : MO k N :=
  thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)

/-- Orthogonal projection of `w ∈ ℝ^N` onto `range P` for `P ∈ Gr_k(ℝ^N)`. -/
def grProjVec {k N : ℕ} (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (P.1 *ᵥ w)

/-- Orthogonal projection of `w ∈ ℝ^N` packaged in `TautFiber k N P`. -/
def grProjFiber {k N : ℕ} (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin N)) :
    TautFiber k N P :=
  ⟨grProjVec P w, by
    change P.1 *ᵥ (P.1 *ᵥ (w : Fin N → ℝ)) = P.1 *ᵥ (w : Fin N → ℝ)
    rw [Matrix.mulVec_mulVec, P.2.2.1]⟩

@[simp] lemma norm_grProjFiber {k N : ℕ} (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin N)) :
    ‖grProjFiber P w‖ = ‖grProjVec P w‖ := rfl

lemma grProjVec_eq_self {k N : ℕ} {P : Grassmannian k N} {v : EuclideanSpace ℝ (Fin N)}
    (hv : P.1 *ᵥ v = (v : Fin N → ℝ)) : grProjVec P v = v := by
  ext i; exact congrFun hv i

lemma grProjVec_smul {k N : ℕ} (P : Grassmannian k N) (c : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    grProjVec P (c • w) = c • grProjVec P w := by
  ext i; change (P.1 *ᵥ (c • (w : Fin N → ℝ))) i = c * (P.1 *ᵥ w) i; rw [Matrix.mulVec_smul]; rfl

lemma norm_grProjVec_le {k N : ℕ} (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin N)) :
    ‖grProjVec P w‖ ≤ ‖w‖ := by
  have hdot : dotProduct (P.1 *ᵥ w) (P.1 *ᵥ w) = dotProduct (w : Fin N → ℝ) (P.1 *ᵥ w) := by
    rw [dotProduct_mulVec_left, P.2.1, Matrix.mulVec_mulVec, P.2.2.1]
  have h1 : ‖grProjVec P w‖ ^ 2 = dotProduct (w : Fin N → ℝ) (P.1 *ᵥ w) := by
    rw [EuclideanSpace.norm_sq_eq, ← hdot]; simp [dotProduct, grProjVec, sq]
  have h2 : ‖w - grProjVec P w‖ ^ 2 = ‖w‖ ^ 2 - ‖grProjVec P w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, h1]
    have hsq : ∑ i : Fin N, (w i - (P.1 *ᵥ w) i) ^ 2 =
        ∑ i : Fin N, (w i) ^ 2 - 2 * dotProduct (w : Fin N → ℝ) (P.1 *ᵥ w) +
          dotProduct (P.1 *ᵥ w) (P.1 *ᵥ w) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot] at hsq
    have hsq' : ∑ i : Fin N, ‖(w - grProjVec P w) i‖ ^ 2 = ∑ i : Fin N, (w i - (P.1 *ᵥ w) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [grProjVec, Real.norm_eq_abs, sq_abs]
    have hw' : ∑ i : Fin N, ‖w i‖ ^ 2 = ∑ i : Fin N, (w i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hsq', hw']; linarith
  have hle : ‖grProjVec P w‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w - grProjVec P w‖]
  nlinarith [norm_nonneg (grProjVec P w), norm_nonneg w]

lemma continuous_grProjVec (k N : ℕ) :
    Continuous (fun p : Grassmannian k N × EuclideanSpace ℝ (Fin N) => grProjVec p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp <|
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_grassmannian_val.comp continuous_fst))).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_snd)

/-- Closed `r`-disk neighborhood of the zero section in `MO k N`. -/
def closedDiskMO (k N : ℕ) (r : ℝ) : Set (MO k N) :=
  {z | ∃ p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N), ‖p.1.2‖ ≤ r ∧ z = thomMk p}

/-- Open `r`-disk neighborhood of the zero section in `MO k N`. -/
def openDiskMO (k N : ℕ) (r : ℝ) : Set (MO k N) :=
  {z | ∃ p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N), ‖p.1.2‖ < r ∧ z = thomMk p}

/-- The zero section `Gr_k(ℝ^N) ⊂ MO k N`. -/
def zeroSection (k N : ℕ) : Set (MO k N) :=
  {z | ∃ P : Grassmannian k N, z = thomMk ⟨Bundle.TotalSpace.mk P 0, by simp⟩}

lemma zeroSection_eq_closedDiskMO_zero (k N : ℕ) : zeroSection k N = closedDiskMO k N 0 := by
  ext z; constructor
  · rintro ⟨P, rfl⟩; exact ⟨⟨Bundle.TotalSpace.mk P 0, by simp⟩, by simp, rfl⟩
  · rintro ⟨p, hp0, rfl⟩
    have hv0 : p.1.2 = 0 := norm_eq_zero.mp (le_antisymm hp0 (norm_nonneg _))
    exact ⟨p.1.1, congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq hv0)))⟩

/-- Quotient projection `DiskBundle ⊕ PUnit → MO k N`. -/
private def thomQuot (k N : ℕ) :
    DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ⊕ PUnit.{1} → MO k N :=
  Quotient.mk (thomSetoid (EuclideanSpace ℝ (Fin k)) (TautFiber k N))

private lemma isQuotientMap_thomQuot (k N : ℕ) : IsQuotientMap (thomQuot k N) :=
  isQuotientMap_quotient_mk'

lemma isClosed_closedDiskMO {k N : ℕ} {r : ℝ} (hr : r < 1) : IsClosed (closedDiskMO k N r) := by
  rw [← (isQuotientMap_thomQuot k N).isClosed_preimage]
  have hpre : thomQuot k N ⁻¹' closedDiskMO k N r =
      Sum.inl '' {p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) | ‖p.1.2‖ ≤ r} := by
    ext o; cases o with
    | inr _ =>
      simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨p, hpr, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    | inl p =>
      simp only [mem_image, Sum.inl.injEq, exists_eq_right]
      refine ⟨fun ⟨q, hqr, h⟩ => ?_, fun hpr => ⟨p, hpr, rfl⟩⟩
      rcases (thomMk_eq_thomMk_iff p q).mp h with rfl | ⟨_, hq1⟩
      · exact hqr
      · linarith
  rw [hpre]
  exact isClosedMap_inl _ (isClosed_le ((continuous_tautFiber_norm k N).comp continuous_subtype_val)
    continuous_const)

lemma isClosed_zeroSection (k N : ℕ) : IsClosed (zeroSection k N) := by
  rw [zeroSection_eq_closedDiskMO_zero]; exact isClosed_closedDiskMO zero_lt_one

lemma isOpen_openDiskMO {k N : ℕ} {r : ℝ} (hr : r ≤ 1) : IsOpen (openDiskMO k N r) := by
  rw [← (isQuotientMap_thomQuot k N).isOpen_preimage]
  have hpre : thomQuot k N ⁻¹' openDiskMO k N r =
      Sum.inl '' {p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) | ‖p.1.2‖ < r} := by
    ext o; cases o with
    | inr _ =>
      simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨p, hpr, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    | inl p =>
      simp only [mem_image, Sum.inl.injEq, exists_eq_right]
      refine ⟨fun ⟨q, hqr, h⟩ => ?_, fun hpr => ⟨p, hpr, rfl⟩⟩
      rcases (thomMk_eq_thomMk_iff p q).mp h with rfl | ⟨_, hq1⟩
      · exact hqr
      · linarith
  rw [hpre]
  exact Topology.IsOpenEmbedding.inl.isOpenMap _
    (isOpen_lt ((continuous_tautFiber_norm k N).comp continuous_subtype_val) continuous_const)

lemma openDiskMO_one_eq_compl_base (k N : ℕ) : openDiskMO k N 1 = {moBase k N}ᶜ := by
  ext z; induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr u =>
      change (∃ p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N),
        ‖p.1.2‖ < 1 ∧ moBase k N = thomMk p) ↔ moBase k N ≠ moBase k N
      refine ⟨fun ⟨p, hp1, h⟩ => ?_, fun h => (h rfl).elim⟩
      linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    | inl p =>
      change (∃ q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N),
        ‖q.1.2‖ < 1 ∧ thomMk p = thomMk q) ↔ thomMk p ≠ moBase k N
      rw [ne_eq, thomMk_eq_basepoint_iff]
      refine ⟨fun ⟨q, hq, h⟩ h1 => ?_, fun hne => ⟨p, lt_of_le_of_ne p.2 hne, rfl⟩⟩
      rcases (thomMk_eq_thomMk_iff p q).mp h with rfl | ⟨_, hq1⟩ <;> linarith

lemma isClosed_singleton_moBase (k N : ℕ) : IsClosed ({moBase k N} : Set (MO k N)) := by
  rw [← isOpen_compl_iff, ← openDiskMO_one_eq_compl_base]; exact isOpen_openDiskMO le_rfl

lemma zeroSection_subset_openDiskMO {k N : ℕ} {r : ℝ} (hr : 0 < r) :
    zeroSection k N ⊆ openDiskMO k N r := by
  rintro _ ⟨P, rfl⟩; exact ⟨⟨Bundle.TotalSpace.mk P 0, by simp⟩, by simpa using hr, rfl⟩

lemma closedDiskMO_subset_openDiskMO {k N : ℕ} {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    closedDiskMO k N r₁ ⊆ openDiskMO k N r₂ := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp.trans_lt h, rfl⟩

/-- Open unit disk bundle of `TautFiber k N`. -/
abbrev OpenDiskBundle (k N : ℕ) : Type :=
  {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) // ‖p.2‖ < 1}

/-- Canonical open embedding `OpenDiskBundle k N → MO k N`. -/
def openDiskToMO (k N : ℕ) (p : OpenDiskBundle k N) : MO k N :=
  thomMk ⟨p.1, p.2.le⟩

lemma isOpenEmbedding_openDiskToMO (k N : ℕ) : IsOpenEmbedding (openDiskToMO k N) := by
  have hcont : Continuous (openDiskToMO k N) :=
    continuous_thomMk.comp (continuous_subtype_val.subtype_mk _)
  have hinj : Injective (openDiskToMO k N) := fun p q h => by
    rcases (thomMk_eq_thomMk_iff ⟨p.1, p.2.le⟩ ⟨q.1, q.2.le⟩).mp h with h' | ⟨hp1, _⟩
    · exact Subtype.ext (congrArg (Subtype.val : DiskBundle _ _ → _) h')
    · exact absurd hp1 p.2.ne
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj fun U hU => ?_
  rw [← (isQuotientMap_thomQuot k N).isOpen_preimage]
  let S : Set (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
    {d | ∃ h : ‖d.1.2‖ < 1, (⟨d.1, h⟩ : OpenDiskBundle k N) ∈ U}
  have hpre : thomQuot k N ⁻¹' (openDiskToMO k N '' U) = Sum.inl '' S := by
    ext o; cases o with
    | inr u =>
      simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨p, _, h⟩; exact p.2.ne ((thomMk_eq_basepoint_iff ⟨p.1, p.2.le⟩).mp h)
    | inl d =>
      simp only [mem_image, Sum.inl.injEq, exists_eq_right, S, mem_ofPred_eq]
      constructor
      · rintro ⟨p, hpU, h⟩
        rcases (thomMk_eq_thomMk_iff ⟨p.1, p.2.le⟩ d).mp h with h' | ⟨hp1, _⟩
        · have hd : d.1 = p.1 := (congrArg (Subtype.val : DiskBundle _ _ → _) h').symm
          exact ⟨by rw [hd]; exact p.2, by convert hpU⟩
        · exact absurd hp1 p.2.ne
      · rintro ⟨h, hmem⟩; exact ⟨⟨d.1, h⟩, hmem, rfl⟩
  rw [hpre]
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
  have hSeq : S = {d : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) | ‖d.1.2‖ < 1} ∩
      (Subtype.val ⁻¹' V) := by ext d; simp [S, ← hVU]
  rw [hSeq]
  exact Topology.IsOpenEmbedding.inl.isOpenMap _
    ((isOpen_lt ((continuous_tautFiber_norm k N).comp continuous_subtype_val) continuous_const).inter
      (hV_open.preimage continuous_subtype_val))

/-- Lift a point `z ∈ openDiskMO k N 1` uniquely to `OpenDiskBundle k N`. -/
def liftOpenDisk {k N : ℕ} {z : MO k N} (hz : z ∈ openDiskMO k N 1) : OpenDiskBundle k N :=
  ⟨(Classical.choose hz).1, (Classical.choose_spec hz).1⟩

lemma openDiskToMO_liftOpenDisk {k N : ℕ} {z : MO k N} (hz : z ∈ openDiskMO k N 1) :
    openDiskToMO k N (liftOpenDisk hz) = z :=
  (Classical.choose_spec hz).2.symm

lemma liftOpenDisk_openDiskToMO {k N : ℕ} (p : OpenDiskBundle k N) :
    liftOpenDisk (show openDiskToMO k N p ∈ openDiskMO k N 1 from ⟨⟨p.1, p.2.le⟩, p.2, rfl⟩) = p :=
  (isOpenEmbedding_openDiskToMO k N).injective (openDiskToMO_liftOpenDisk _)

/-- Globally continuous constructor `Grassmannian k N × ℝ^N → MO k N` projecting `w` orthogonally
into `TautFiber k N P` and collapsing norms `≥ 1` to `moBase k N`. -/
def mkMO {k N : ℕ} (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin N)) : MO k N :=
  if h : ‖grProjVec P w‖ ≤ 1 then thomMk ⟨Bundle.TotalSpace.mk P (grProjFiber P w), h⟩
  else moBase k N

lemma mkMO_of_norm_le_one {k N : ℕ} {P : Grassmannian k N} {w : EuclideanSpace ℝ (Fin N)}
    (h : ‖grProjVec P w‖ ≤ 1) :
    mkMO P w = thomMk ⟨Bundle.TotalSpace.mk P (grProjFiber P w), h⟩ := dif_pos h

lemma mkMO_of_one_le_norm {k N : ℕ} {P : Grassmannian k N} {w : EuclideanSpace ℝ (Fin N)}
    (h : 1 ≤ ‖grProjVec P w‖) : mkMO P w = moBase k N := by
  by_cases hle : ‖grProjVec P w‖ ≤ 1
  · rw [mkMO_of_norm_le_one hle]
    exact thomMk_eq_basepoint_of_norm_eq_one _ (le_antisymm hle h)
  · exact dif_neg hle

lemma mkMO_liftOpenDisk {k N : ℕ} {z : MO k N} (hz : z ∈ openDiskMO k N 1) :
    mkMO (liftOpenDisk hz).1.1 (liftOpenDisk hz).1.2.1 = z := by
  set p := liftOpenDisk hz
  have hv : grProjVec p.1.1 p.1.2.1 = p.1.2.1 := grProjVec_eq_self p.1.2.2
  have hle : ‖grProjVec p.1.1 p.1.2.1‖ ≤ 1 := by rw [hv]; exact p.2.le
  rw [mkMO_of_norm_le_one hle]
  calc thomMk ⟨Bundle.TotalSpace.mk p.1.1 (grProjFiber p.1.1 p.1.2.1), hle⟩
      = openDiskToMO k N p :=
        congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hv))))
    _ = z := openDiskToMO_liftOpenDisk hz

lemma continuous_mkMO (k N : ℕ) :
    Continuous (fun p : Grassmannian k N × EuclideanSpace ℝ (Fin N) => mkMO p.1 p.2) := by
  let S₁ : Set (Grassmannian k N × EuclideanSpace ℝ (Fin N)) := {p | ‖grProjVec p.1 p.2‖ ≤ 1}
  let S₂ : Set (Grassmannian k N × EuclideanSpace ℝ (Fin N)) := {p | 1 ≤ ‖grProjVec p.1 p.2‖}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_norm.comp (continuous_grProjVec k N)) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_norm.comp (continuous_grProjVec k N))
  have hunion : S₁ ∪ S₂ = univ := eq_univ_of_forall fun p => le_total ‖grProjVec p.1 p.2‖ 1
  rw [← continuousOn_univ, ← hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · have htot : Continuous (fun p : Grassmannian k N × EuclideanSpace ℝ (Fin N) =>
        (Bundle.TotalSpace.mk p.1 (grProjFiber p.1 p.2) :
          Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N))) := by
      rw [(isInducing_tautEmbed k N).continuous_iff]
      exact continuous_fst.prodMk (continuous_grProjVec k N)
    have hcontS₁ : Continuous (fun p : S₁ =>
        thomMk (⟨Bundle.TotalSpace.mk p.1.1 (grProjFiber p.1.1 p.1.2), p.2⟩ :
          DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N))) :=
      continuous_thomMk.comp ((htot.comp continuous_subtype_val).subtype_mk fun p => p.2)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hcontS₁.congr fun p => (mkMO_of_norm_le_one p.2).symm)
  · exact continuousOn_const.congr fun p hp => mkMO_of_one_le_norm hp

lemma mkMO_mem_openDiskMO_iff {k N : ℕ} {P : Grassmannian k N} {w : EuclideanSpace ℝ (Fin N)}
    {r : ℝ} (hr : r ≤ 1) : mkMO P w ∈ openDiskMO k N r ↔ ‖grProjVec P w‖ < r := by
  constructor
  · rintro ⟨q, hqr, h⟩
    by_cases hle : ‖grProjVec P w‖ ≤ 1
    · rw [mkMO_of_norm_le_one hle] at h
      rcases (thomMk_eq_thomMk_iff _ q).mp h with h' | ⟨_, hq1⟩
      · have heq : ‖grProjVec P w‖ = ‖q.1.2‖ := congrArg (fun d : DiskBundle _ _ => ‖d.1.2‖) h'
        exact heq.trans_lt hqr
      · linarith
    · rw [mkMO_of_one_le_norm (le_of_not_ge hle)] at h
      linarith [(thomMk_eq_basepoint_iff q).mp h.symm]
  · intro hlt
    have hle : ‖grProjVec P w‖ ≤ 1 := (hlt.trans_le hr).le
    exact ⟨⟨Bundle.TotalSpace.mk P (grProjFiber P w), hle⟩, hlt, mkMO_of_norm_le_one hle⟩

lemma mkMO_mem_zeroSection_iff {k N : ℕ} {P : Grassmannian k N} {w : EuclideanSpace ℝ (Fin N)} :
    mkMO P w ∈ zeroSection k N ↔ grProjVec P w = 0 := by
  rw [zeroSection_eq_closedDiskMO_zero]; constructor
  · rintro ⟨q, hq0, h⟩
    have hlt : ‖grProjVec P w‖ < 1 :=
      (mkMO_mem_openDiskMO_iff le_rfl).mp ⟨q, hq0.trans_lt zero_lt_one, h⟩
    rw [mkMO_of_norm_le_one hlt.le] at h
    rcases (thomMk_eq_thomMk_iff _ q).mp h with h' | ⟨h1, _⟩
    · have h0 : ‖grProjVec P w‖ ≤ 0 :=
        (congrArg (fun d : DiskBundle _ _ => ‖d.1.2‖) h').le.trans hq0
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    · linarith
  · intro h0
    have hle : ‖grProjVec P w‖ ≤ 1 := by simp [h0]
    exact ⟨⟨Bundle.TotalSpace.mk P (grProjFiber P w), hle⟩,
      by change ‖grProjVec P w‖ ≤ 0; simp [h0], mkMO_of_norm_le_one hle⟩

lemma liftOpenDisk_mkMO {k N : ℕ} {P : Grassmannian k N} {w : EuclideanSpace ℝ (Fin N)}
    (hw : ‖grProjVec P w‖ < 1) :
    liftOpenDisk ((mkMO_mem_openDiskMO_iff le_rfl).mpr hw) =
      ⟨Bundle.TotalSpace.mk P (grProjFiber P w), hw⟩ := by
  apply (isOpenEmbedding_openDiskToMO k N).injective
  rw [openDiskToMO_liftOpenDisk, openDiskToMO, mkMO_of_norm_le_one hw.le]

end MODiskStructure

/-! ### 2. Radial Thom Expansion and Ball-Supported Homotopy Reduction -/

section ThomExpansion

private def thomExpandRaw (k N : ℕ) :
    (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ⊕ PUnit.{1}) × unitInterval → MO k N
  | (Sum.inr _, _) => moBase k N
  | (Sum.inl p, t) => mkMO (tautEmbed k N p.1).1 (((1 : ℝ) + (t : ℝ)) • (tautEmbed k N p.1).2)

private lemma continuous_thomExpandRaw (k N : ℕ) : Continuous (thomExpandRaw k N) := by
  let e : (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ⊕ PUnit.{1}) × unitInterval ≃ₜ
      (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval) ⊕
        (PUnit.{1} × unitInterval) :=
    Homeomorph.sumProdDistrib
  have hemb : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      tautEmbed k N q.1.1) :=
    (isInducing_tautEmbed k N).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hadd : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      (1 : ℝ) + (q.2 : ℝ)) :=
    continuous_const.add (continuous_subtype_val.comp continuous_snd)
  have h1 : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      thomExpandRaw k N (Sum.inl q.1, q.2)) :=
    ((continuous_mkMO k N).comp ((continuous_fst.comp hemb).prodMk (hadd.smul (continuous_snd.comp hemb)))).congr
      fun _ => rfl
  have h2 : Continuous (fun _ : PUnit.{1} × unitInterval => moBase k N) := continuous_const
  have hcomp : Continuous (thomExpandRaw k N ∘ e.symm) :=
    (h1.sumElim h2).congr fun x => by cases x <;> rfl
  exact (hcomp.comp e.continuous).congr fun x => by simp

/-- Radial expansion homotopy `(t, z) ↦ (1 + t) • z` on `MO k N`, collapsing `{‖v‖ ≥ 1 / (1 + t)}`
to `moBase k N`. -/
def thomExpand (k N : ℕ) : C(unitInterval × MO k N, MO k N) := by
  let flip : MO k N × unitInterval → MO k N := fun ⟨z, t⟩ =>
    Quotient.liftOn z (fun o => thomExpandRaw k N (o, t)) fun o₁ o₂ h => by
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have hbd : ∀ o, isThomBoundary o → thomExpandRaw k N (o, t) = moBase k N := fun o ho => by
          cases o with
          | inr _ => rfl
          | inl p =>
            apply mkMO_of_one_le_norm
            change 1 ≤ ‖grProjVec p.1.1 (((1 : ℝ) + (t : ℝ)) • p.1.2.1)‖
            rw [grProjVec_smul, grProjVec_eq_self p.1.2.2, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [t.2.1])]
            have hp1 : ‖p.1.2.1‖ = 1 := ho
            rw [hp1, mul_one]; linarith [t.2.1]
        rw [hbd o₁ h₁, hbd o₂ h₂]
  have hflip_cont : Continuous flip :=
    (isQuotientMap_thomQuot k N).continuous_lift_prod_left (continuous_thomExpandRaw k N)
  exact ⟨fun p => flip (p.2, p.1), hflip_cont.comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] lemma thomExpand_zero (k N : ℕ) (z : MO k N) : thomExpand k N (0, z) = z := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p =>
      change mkMO p.1.1 (((1 : ℝ) + (0 : ℝ)) • p.1.2.1) = thomMk p
      have hv : grProjVec p.1.1 (((1 : ℝ) + (0 : ℝ)) • p.1.2.1) = p.1.2.1 := by
        rw [grProjVec_smul, grProjVec_eq_self p.1.2.2]; simp
      have hle : ‖grProjVec p.1.1 (((1 : ℝ) + (0 : ℝ)) • p.1.2.1)‖ ≤ 1 := by rw [hv]; exact p.2
      rw [mkMO_of_norm_le_one hle]
      exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hv))))

@[simp] lemma thomExpand_base (k N : ℕ) (t : unitInterval) :
    thomExpand k N (t, moBase k N) = moBase k N := rfl

lemma thomExpand_one_of_notMem_openDisk_half {k N : ℕ} {z : MO k N}
    (hz : z ∉ openDiskMO k N (1 / 2)) : thomExpand k N (1, z) = moBase k N := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p =>
      change mkMO p.1.1 (((1 : ℝ) + (1 : ℝ)) • p.1.2.1) = moBase k N
      apply mkMO_of_one_le_norm
      rw [grProjVec_smul, grProjVec_eq_self p.1.2.2, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)]
      have hge : (1 / 2 : ℝ) ≤ ‖p.1.2.1‖ := not_lt.mp fun hlt => hz ⟨p, hlt, rfl⟩
      linarith

/-- A continuous map `ℝ^m → MO k N` equal to `moBase k N` outside `Metric.ball 0 radius`. -/
structure BallSupportedMO (m k N : ℕ) where
  toContinuousMap : C(EuclideanSpace ℝ (Fin m), MO k N)
  radius : ℝ
  radius_pos : 0 < radius
  support_ball : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) radius,
    toContinuousMap x = moBase k N

namespace BallSupportedMO

/-- Pointed homotopy class in `PointedHomotopyGroup m (MO k N) (moBase k N)`. -/
def homotopyClass {m k N : ℕ} (f : BallSupportedMO m k N) :
    PointedHomotopyGroup m (MO k N) (moBase k N) :=
  homotopyGroupClassOfBallSupport f.toContinuousMap (moBase k N) f.radius f.support_ball

/-- The constant basepoint map `ℝ^m → {moBase k N}`. -/
def constBase (m k N : ℕ) : BallSupportedMO m k N where
  toContinuousMap := ContinuousMap.const _ (moBase k N)
  radius := 1
  radius_pos := zero_lt_one
  support_ball _ _ := rfl

end BallSupportedMO

/-- Every class in `PointedHomotopyGroup m (MO k N) (moBase k N)` is represented by a
ball-supported continuous map `ℝ^m → MO k N`. -/
theorem exists_ballSupportedMO_of_homotopyClass (m k N : ℕ)
    (c : PointedHomotopyGroup m (MO k N) (moBase k N)) :
    ∃ f : BallSupportedMO m k N, f.homotopyClass = c := by
  let pc := (spherePointedHomotopyClassEquivPointedHomotopyGroup m (moBase k N)).symm c
  obtain ⟨F, hF⟩ := Quotient.exists_rep pc
  have hU_open : IsOpen (closedDiskMO k N (1 / 2))ᶜ :=
    (isClosed_closedDiskMO (by norm_num)).isOpen_compl
  have hU_mem : moBase k N ∈ (closedDiskMO k N (1 / 2))ᶜ := by
    rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
  have hinf : OnePoint.infty ∈ (F.toContinuousMap.comp
      ⟨onePointEuclideanHomeoSphere m, (onePointEuclideanHomeoSphere m).continuous⟩) ⁻¹'
      (closedDiskMO k N (1 / 2))ᶜ := by
    simpa [F.map_base] using hU_mem
  have hK := ((OnePoint.isOpen_iff_of_mem hinf).mp
    (hU_open.preimage (F.continuous.comp (onePointEuclideanHomeoSphere m).continuous))).2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : (((↑) : EuclideanSpace ℝ (Fin m) → OnePoint _) ⁻¹'
      ((F.toContinuousMap.comp ⟨onePointEuclideanHomeoSphere m,
        (onePointEuclideanHomeoSphere m).continuous⟩) ⁻¹' (closedDiskMO k N (1 / 2))ᶜ))ᶜ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R :=
    hr.trans (Metric.ball_subset_ball (le_max_left _ _))
  let g : C(EuclideanSpace ℝ (Fin m), MO k N) :=
    ⟨fun x => thomExpand k N (1, F (onePointEuclideanHomeoSphere m x)),
      (thomExpand k N).continuous.comp (continuous_const.prodMk
        (F.continuous.comp ((onePointEuclideanHomeoSphere m).continuous.comp OnePoint.continuous_coe)))⟩
  have hg_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, g x = moBase k N := by
    intro x hx
    apply thomExpand_one_of_notMem_openDisk_half
    intro hmem
    have hcl : F (onePointEuclideanHomeoSphere m x) ∈ closedDiskMO k N (1 / 2) := by
      rcases hmem with ⟨p, hp, h⟩; exact ⟨p, hp.le, h⟩
    exact hx (hK_sub (by simpa using hcl))
  let f : BallSupportedMO m k N := ⟨g, R, hR_pos, hg_supp⟩
  refine ⟨f, ?_⟩
  have hhom : PointedHomotopic F (extendOfBallSupport g (moBase k N) R hg_supp) := by
    refine ⟨⟨⟨⟨fun p => thomExpand k N (p.1, F p.2),
      (thomExpand k N).continuous.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))⟩,
      fun z => thomExpand_zero k N (F z), fun z => ?_⟩, ?_⟩⟩
    · cases hz : (onePointEuclideanHomeoSphere m).symm z using OnePoint.rec with
      | infty =>
        have hz' : z = smoothSphereBasepoint m := by
          simpa using congrArg (onePointEuclideanHomeoSphere m) hz
        subst hz'; simp
      | coe x =>
        have hz' : z = onePointEuclideanHomeoSphere m x := by
          simpa using congrArg (onePointEuclideanHomeoSphere m) hz
        subst hz'; simp [extendOfBallSupport, g]
    · intro t z hz; rcases mem_singleton_iff.mp hz with rfl; simp [F.map_base]
  change Additive.ofMul (spherePointedHomotopyClassEquivPi m (moBase k N)
    (PointedHomotopyClass.mk (extendOfBallSupport g (moBase k N) R hg_supp))) = c
  rw [← PointedHomotopyClass.sound hhom]
  change spherePointedHomotopyClassEquivPointedHomotopyGroup m (moBase k N)
    (PointedHomotopyClass.mk F) = c
  rw [show PointedHomotopyClass.mk F = pc from hF]
  exact Equiv.apply_symm_apply _ c

/-- Two ball-supported maps with the same homotopy class are joined by a ball-supported homotopy
on `unitInterval × ℝ^m`. -/
theorem exists_ballSupported_homotopy_of_eq {m k N : ℕ} {f₀ f₁ : BallSupportedMO m k N}
    (heq : f₀.homotopyClass = f₁.homotopyClass) :
    ∃ (R : ℝ) (H : C(unitInterval × EuclideanSpace ℝ (Fin m), MO k N)),
      0 < R ∧
      (∀ x, H (0, x) = f₀.toContinuousMap x) ∧
      (∀ x, H (1, x) = f₁.toContinuousMap x) ∧
      (∀ s x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → H (s, x) = moBase k N) := by
  have hpc : PointedHomotopic
      (extendOfBallSupport f₀.toContinuousMap (moBase k N) f₀.radius f₀.support_ball)
      (extendOfBallSupport f₁.toContinuousMap (moBase k N) f₁.radius f₁.support_ball) :=
    PointedHomotopyClass.exact
      ((spherePointedHomotopyClassEquivPointedHomotopyGroup m (moBase k N)).injective heq)
  rcases hpc with ⟨H⟩
  let U : Set (MO k N) := (closedDiskMO k N (1 / 2))ᶜ
  have hU_open : IsOpen U := (isClosed_closedDiskMO (by norm_num)).isOpen_compl
  have hU_mem : moBase k N ∈ U := by
    rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
  let S : Set (unitInterval × OnePoint (EuclideanSpace ℝ (Fin m))) :=
    (fun p : unitInterval × OnePoint (EuclideanSpace ℝ (Fin m)) =>
      H (p.1, onePointEuclideanHomeoSphere m p.2)) ⁻¹' U
  have hS_open : IsOpen S := hU_open.preimage
    (H.continuous.comp (continuous_fst.prodMk ((onePointEuclideanHomeoSphere m).continuous.comp continuous_snd)))
  have hS_inf : ∀ t : unitInterval, (t, OnePoint.infty) ∈ S := fun t => by
    change H (t, onePointEuclideanHomeoSphere m OnePoint.infty) ∈ U
    rw [onePointEuclideanHomeoSphere_infty, H.eq_fst t (mem_singleton _)]
    simpa [extendOfBallSupport] using hU_mem
  have htube : ∃ V : Set (OnePoint (EuclideanSpace ℝ (Fin m))),
      IsOpen V ∧ OnePoint.infty ∈ V ∧ (univ : Set unitInterval) ×ˢ V ⊆ S := by
    have h := generalized_tube_lemma isCompact_univ isCompact_singleton hS_open
      (by rintro ⟨t, z⟩ ⟨_, hz⟩; rcases mem_singleton_iff.mp hz with rfl; exact hS_inf t)
    rcases h with ⟨_, V, _, hV, hU1, hVinf, hsub⟩
    exact ⟨V, hV, hVinf rfl, fun p hp => hsub ⟨hU1 hp.1, hp.2⟩⟩
  rcases htube with ⟨V, hV_open, hV_inf, hV_sub⟩
  have hK := ((OnePoint.isOpen_iff_of_mem hV_inf).mp hV_open).2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max (max f₀.radius f₁.radius) (max r 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right r 1).trans (le_max_right _ _))
  have hR_f₀ : f₀.radius ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_f₁ : f₁.radius ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_r : r ≤ R := (le_max_left r 1).trans (le_max_right _ _)
  let pIcc : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  let H1 : C(unitInterval × EuclideanSpace ℝ (Fin m), MO k N) :=
    ⟨fun ⟨t, x⟩ => thomExpand k N
        (pIcc (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ)))),
          H (pIcc (3 * (t : ℝ) - 1), onePointEuclideanHomeoSphere m x)),
      (thomExpand k N).continuous.comp <|
        (continuous_projIcc.comp <|
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).min
            (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).prodMk <|
        H.continuous.comp <|
          (continuous_projIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            ((onePointEuclideanHomeoSphere m).continuous.comp (OnePoint.continuous_coe.comp continuous_snd))⟩
  refine ⟨R, H1, hR_pos, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · have h1 : pIcc (min (3 * ((0 : unitInterval) : ℝ)) (3 * (1 - ((0 : unitInterval) : ℝ)))) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    have h2 : pIcc (3 * ((0 : unitInterval) : ℝ) - 1) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    change thomExpand k N (_, H (_, onePointEuclideanHomeoSphere m x)) = f₀.toContinuousMap x
    rw [h1, h2, thomExpand_zero, H.apply_zero]; simp [extendOfBallSupport]
  · have h1 : pIcc (min (3 * ((1 : unitInterval) : ℝ)) (3 * (1 - ((1 : unitInterval) : ℝ)))) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    have h2 : pIcc (3 * ((1 : unitInterval) : ℝ) - 1) = 1 :=
      Set.projIcc_of_right_le zero_le_one (by norm_num)
    change thomExpand k N (_, H (_, onePointEuclideanHomeoSphere m x)) = f₁.toContinuousMap x
    rw [h1, h2, thomExpand_zero, H.apply_one]; simp [extendOfBallSupport]
  · change thomExpand k N (_, H (_, onePointEuclideanHomeoSphere m x)) = moBase k N
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · have h0 : pIcc (3 * (t : ℝ) - 1) = 0 := Set.projIcc_of_le_left zero_le_one (by linarith)
      rw [h0, H.apply_zero]
      simp [extendOfBallSupport, f₀.support_ball x (fun hb => hx (Metric.ball_subset_ball hR_f₀ hb))]
    · have h1' : (1 / 3 : ℝ) < (t : ℝ) := lt_of_not_ge h1
      by_cases h2 : (t : ℝ) ≤ 2 / 3
      · have h1m : pIcc (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ)))) = 1 :=
          Set.projIcc_of_right_le zero_le_one (le_min (by linarith) (by linarith))
        rw [h1m]
        apply thomExpand_one_of_notMem_openDisk_half; intro hmem
        have hcl : H (pIcc (3 * (t : ℝ) - 1), onePointEuclideanHomeoSphere m x) ∈ closedDiskMO k N (1 / 2) := by
          rcases hmem with ⟨p, hp, h⟩; exact ⟨p, hp.le, h⟩
        have hxV : (x : OnePoint _) ∈ V := by
          by_contra hnot; exact hx (Metric.ball_subset_ball hR_r (hr hnot))
        exact hV_sub (a := (pIcc (3 * (t : ℝ) - 1), (x : OnePoint _))) ⟨mem_univ _, hxV⟩ hcl
      · have h2' : (2 / 3 : ℝ) < (t : ℝ) := lt_of_not_ge h2
        have h1t : pIcc (3 * (t : ℝ) - 1) = 1 := Set.projIcc_of_right_le zero_le_one (by linarith)
        rw [h1t, H.apply_one]
        simp [extendOfBallSupport, f₁.support_ball x (fun hb => hx (Metric.ball_subset_ball hR_f₁ hb))]

end ThomExpansion

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
