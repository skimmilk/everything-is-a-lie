/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomDiskExpansion

/-!
# Radial Thom Scaling, Linear Tube Maps, and Secant Continuity

General topological and differential helpers for tubular-neighborhood homotopies into `MO(k, N)`:

1. **Generalized radial Thom scaling (`thomScale`, `exists_min_disk_radius_outside`):**
   scales fiber vectors by `1 + s * (a - 1)` for `1 ≤ a`, collapsing points outside a uniform
   disk neighborhood of the zero section onto `moBase k N`.
2. **Linear tube maps (`closedTubeSet`, `linearTubeFun`, `continuous_linearTubeFamily`):**
   continuous ball-supported maps and 1-parameter homotopies on `ℝ^{n+k}` supported inside an
   `ε`-tube around an embedded compact smooth `n`-manifold `M`.
3. **Secant linearization (`secantVec`, `mvi_secant_sub_bound`, `continuous_secantVec_on_tube`):**
   Mean Value Inequality error bound and continuity of `(t, x, v) ↦ t⁻¹ • φ(x + t • v)` down
   to `t = 0`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Generalized Radial Thom Scaling -/

section RadialScaling

private def thomScaleRaw (k N : ℕ) (a : ℝ) :
    (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ⊕ PUnit.{1}) × unitInterval → MO k N
  | (Sum.inr _, _) => moBase k N
  | (Sum.inl p, s) =>
      mkMO (tautEmbed k N p.1).1 (((1 : ℝ) + (s : ℝ) * (a - 1)) • (tautEmbed k N p.1).2)

private lemma continuous_thomScaleRaw (k N : ℕ) (a : ℝ) : Continuous (thomScaleRaw k N a) := by
  let e : (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ⊕ PUnit.{1}) × unitInterval ≃ₜ
      (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval) ⊕
        (PUnit.{1} × unitInterval) := Homeomorph.sumProdDistrib
  have hemb : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      tautEmbed k N q.1.1) :=
    (isInducing_tautEmbed k N).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hfac : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      (1 : ℝ) + (q.2 : ℝ) * (a - 1)) :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have h1 : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) × unitInterval =>
      thomScaleRaw k N a (Sum.inl q.1, q.2)) :=
    ((continuous_mkMO k N).comp ((continuous_fst.comp hemb).prodMk (hfac.smul (continuous_snd.comp hemb)))).congr
      fun _ => rfl
  have hcomp : Continuous (thomScaleRaw k N a ∘ e.symm) :=
    (h1.sumElim continuous_const).congr fun x => by cases x <;> rfl
  exact (hcomp.comp e.continuous).congr fun x => by simp

/-- Generalized radial Thom scaling `(s, z) ↦ (1 + s * (a - 1)) • z` on `MO k N` for `1 ≤ a`. -/
def thomScale (k N : ℕ) (a : ℝ) (ha : 1 ≤ a) : C(unitInterval × MO k N, MO k N) := by
  let flip : MO k N × unitInterval → MO k N := fun ⟨z, s⟩ =>
    Quotient.liftOn z (fun o => thomScaleRaw k N a (o, s)) fun o₁ o₂ h => by
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have hbd : ∀ o, isThomBoundary o → thomScaleRaw k N a (o, s) = moBase k N := fun o ho => by
          cases o with
          | inr _ => rfl
          | inl p =>
            apply mkMO_of_one_le_norm
            change 1 ≤ ‖grProjVec p.1.1 (((1 : ℝ) + (s : ℝ) * (a - 1)) • p.1.2.1)‖
            have hfac_ge : 1 ≤ (1 : ℝ) + (s : ℝ) * (a - 1) := by nlinarith [s.2.1, ha]
            rw [grProjVec_smul, grProjVec_eq_self p.1.2.2, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            have hp1 : ‖p.1.2.1‖ = 1 := ho
            rw [hp1, mul_one]; exact hfac_ge
        rw [hbd o₁ h₁, hbd o₂ h₂]
  have hflip_cont : Continuous flip :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left (continuous_thomScaleRaw k N a)
  exact ⟨fun p => flip (p.2, p.1), hflip_cont.comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] lemma thomScale_zero (k N : ℕ) (a : ℝ) (ha : 1 ≤ a) (z : MO k N) :
    thomScale k N a ha (0, z) = z := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p =>
      change mkMO p.1.1 (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1) = thomMk p
      have hv : grProjVec p.1.1 (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1) = p.1.2.1 := by
        rw [grProjVec_smul, grProjVec_eq_self p.1.2.2]; simp
      have hle : ‖grProjVec p.1.1 (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1)‖ ≤ 1 := by rw [hv]; exact p.2
      rw [mkMO_of_norm_le_one hle]
      exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hv))))

@[simp] lemma thomScale_base (k N : ℕ) (a : ℝ) (ha : 1 ≤ a) (s : unitInterval) :
    thomScale k N a ha (s, moBase k N) = moBase k N := rfl

lemma thomScale_one_of_notMem_openDisk {k N : ℕ} {a r : ℝ} (ha : 1 ≤ a)
    (har : 1 ≤ a * r) {z : MO k N} (hz : z ∉ openDiskMO k N r) :
    thomScale k N a ha (1, z) = moBase k N := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p =>
      change mkMO p.1.1 (((1 : ℝ) + (1 : ℝ) * (a - 1)) • p.1.2.1) = moBase k N
      apply mkMO_of_one_le_norm
      rw [show (1 : ℝ) + (1 : ℝ) * (a - 1) = a by ring, grProjVec_smul, grProjVec_eq_self p.1.2.2,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hge : r ≤ ‖p.1.2.1‖ := not_lt.mp fun hlt => hz ⟨p, hlt, rfl⟩
      nlinarith

lemma thomScale_one_mkMO {k N : ℕ} {a : ℝ} (ha : 1 ≤ a) {P : Grassmannian k N}
    {v : EuclideanSpace ℝ (Fin N)} (hv_mem : P.1 *ᵥ v = (v : Fin N → ℝ)) (hv_lt : ‖v‖ < 1) :
    thomScale k N a ha (1, mkMO P v) = mkMO P (a • v) := by
  have hle : ‖grProjVec P v‖ ≤ 1 := by rw [grProjVec_eq_self hv_mem]; exact hv_lt.le
  rw [mkMO_of_norm_le_one hle]
  change mkMO P (((1 : ℝ) + (1 : ℝ) * (a - 1)) • grProjVec P v) = mkMO P (a • v)
  rw [show (1 : ℝ) + (1 : ℝ) * (a - 1) = a by ring, grProjVec_eq_self hv_mem]

/-- A continuous map `f : E → MO k N` missing `zeroSection k N` on a compact set `K` misses a
uniform open disk `openDiskMO k N r` (`0 < r < 1`) on `K`. -/
theorem exists_min_disk_radius_outside {E : Type*} [TopologicalSpace E] {k N : ℕ}
    {f : C(E, MO k N)} {K : Set E} (hK : IsCompact K)
    (hmiss : ∀ x ∈ K, f x ∉ zeroSection k N) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ K, f x ∉ openDiskMO k N r := by
  let U : ℕ → Set E := fun j => f ⁻¹' (closedDiskMO k N (1 / ((j : ℝ) + 2)))ᶜ
  have hU_open : ∀ j : ℕ, IsOpen (U j) := fun j =>
    (isClosed_closedDiskMO (by rw [div_lt_one (by positivity)]; linarith)).isOpen_compl.preimage f.continuous
  have hcov : K ⊆ ⋃ j : ℕ, U j := fun x hx => by
    have hnz := hmiss x hx
    by_cases hbase : f x = moBase k N
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      change f x ∉ closedDiskMO k N (1 / (((0 : ℕ) : ℝ) + 2))
      rw [hbase]; rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    · have hop : f x ∈ openDiskMO k N 1 := by rw [openDiskMO_one_eq_compl_base]; exact hbase
      rcases hop with ⟨p, _, hp_eq⟩
      have hnorm_pos : 0 < ‖p.1.2‖ := by
        by_contra hle; push Not at hle
        have hv0 : p.1.2 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        exact hnz ⟨p.1.1, hp_eq.trans (congrArg thomMk
          (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq hv0))))⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hnorm_pos
      refine mem_iUnion.mpr ⟨j, ?_⟩
      change f x ∉ closedDiskMO k N (1 / ((j : ℝ) + 2))
      rintro ⟨q, hq_le, hq_eq⟩
      rcases (thomMk_eq_thomMk_iff p q).mp (hp_eq.symm.trans hq_eq) with rfl | ⟨_, hq1⟩
      · have hle2 : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · have hlt1 : 1 / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hcov
  let J : ℕ := s.sup id
  refine ⟨1 / ((J : ℝ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith,
    fun x hx ⟨p, hp_lt, hp_eq⟩ => ?_⟩
  obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hs hx)
  have hjJ : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hjs)
  have hle : 1 / ((J : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hxj ⟨p, (hp_lt.trans_le hle).le, hp_eq⟩

end RadialScaling

/-! ### 2. Linear Tube Maps and Homotopy Families -/

section LinearTubeMaps

variable {n k N : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-- Closed `r`-tube `{e x + v | x ∈ M, v ∈ (T_x M)ᗮ, ‖v‖ ≤ r}` in `ℝ^{n+k}`. -/
def closedTubeSet (n : ℕ) {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (n + k))) :=
  (fun q : M × EuclideanSpace ℝ (Fin (n + k)) => e q.1 + q.2) ''
    {q | q.2 ∈ normalSubspace n e q.1 ∧ ‖q.2‖ ≤ r}

lemma isCompact_closedTubeSet [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (r : ℝ) :
    IsCompact (closedTubeSet n e r) := by
  let _ := T
  have h1 : IsClosed {q : M × EuclideanSpace ℝ (Fin (n + k)) | q.2 ∈ normalSubspace n e q.1} := by
    simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n e _)).symm]
    exact isClosed_eq (((contMDiff_normalProj he himm).continuous.comp continuous_fst).clm_apply
      continuous_snd) continuous_snd
  exact ((isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) r)).of_isClosed_subset
    (h1.inter (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
    fun q hq => ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2⟩).image
    ((he.continuous.comp continuous_fst).add continuous_snd)

lemma closedTubeSet_eq_nbhd_le
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) {r : ℝ} (hr : r < T.radius) :
    closedTubeSet n e r = {y | ∃ hy : y ∈ T.nbhd, ‖T.fiberVec ⟨y, hy⟩‖ ≤ r} := by
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
  ext y; constructor
  · rintro ⟨⟨x, v⟩, ⟨hv_norm, hv_r⟩, rfl⟩
    let p : NormalOpenDiskBundle n e T.radius := ⟨⟨(x, v), hv_norm⟩, hv_r.trans_lt hr⟩
    have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = e x + v := T.diffeo_val p
    have hy : e x + v ∈ T.nbhd := hdp ▸ (T.diffeo p).2
    have hfv : T.fiberVec ⟨e x + v, hy⟩ = v := by
      rw [show (⟨e x + v, hy⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm,
        TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]
    exact ⟨hy, by change ‖T.fiberVec ⟨e x + v, hy⟩‖ ≤ r; rw [hfv]; exact hv_r⟩
  · rintro ⟨hy, hle⟩
    exact ⟨(T.retract ⟨y, hy⟩, T.fiberVec ⟨y, hy⟩), ⟨T.fiberVec_mem_normal ⟨y, hy⟩, hle⟩,
      (T.val_eq_emb_add_fiberVec ⟨y, hy⟩).symm⟩

/-- Pointwise value of a linear tube map on the open `ε`-tube around `M`. -/
def linearTubeFun (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (ε : ℝ)
    (P : M → Grassmannian k N)
    (A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin (n + k))) : MO k N :=
  if hy : y ∈ T.nbhd then
    if ‖T.fiberVec ⟨y, hy⟩‖ < ε then
      mkMO (P (T.retract ⟨y, hy⟩)) (A (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩))
    else moBase k N
  else moBase k N

/-- Continuity of a 1-parameter family of linear tube maps supported inside the `ε`-tube
(`ε < T.radius`) that collapse to `moBase k N` whenever `ε / 2 ≤ ‖v‖`. -/
theorem continuous_linearTubeFamily [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < T.radius)
    {P : unitInterval × M → Grassmannian k N} (hP_cont : Continuous P)
    {A : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hA_cont : Continuous A)
    (hA_mem : ∀ (s : unitInterval) (x : M), ∀ v ∈ normalSubspace n e x,
      (P (s, x)).1 *ᵥ (A (s, x) v) = (A (s, x) v : Fin N → ℝ))
    (hA_bdy : ∀ (s : unitInterval) (x : M), ∀ v ∈ normalSubspace n e x,
      ε / 2 ≤ ‖v‖ → 1 ≤ ‖A (s, x) v‖) :
    Continuous (fun p : unitInterval × EuclideanSpace ℝ (Fin (n + k)) =>
      linearTubeFun T ε (fun x => P (p.1, x)) (fun x => A (p.1, x)) p.2) := by
  let H : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → MO k N :=
    fun p => linearTubeFun T ε (fun x => P (p.1, x)) (fun x => A (p.1, x)) p.2
  let tubeSub := {q : T.nbhd // ‖T.fiberVec q‖ < ε}
  let emb : unitInterval × tubeSub → unitInterval × EuclideanSpace ℝ (Fin (n + k)) :=
    fun p => (p.1, p.2.1.1)
  have hemb : Topology.IsOpenEmbedding emb :=
    Topology.IsOpenEmbedding.id.prodMap (T.nbhd.isOpen.isOpenEmbedding_subtypeVal.comp
      (isOpen_lt (continuous_norm.comp T.contMDiff_fiberVec.continuous) continuous_const).isOpenEmbedding_subtypeVal)
  have hret_c : Continuous (fun p : unitInterval × tubeSub => (p.1, T.retract p.2.1)) :=
    continuous_fst.prodMk (T.contMDiff_retract.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hfv_c : Continuous (fun p : unitInterval × tubeSub => T.fiberVec p.2.1) :=
    T.contMDiff_fiberVec.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hraw_c : Continuous (H ∘ emb) := by
    refine ((continuous_mkMO k N).comp ((hP_cont.comp hret_c).prodMk ((hA_cont.comp hret_c).clm_apply hfv_c))).congr ?_
    rintro ⟨s, ⟨⟨y, hy⟩, hlt⟩⟩; symm; simp [H, emb, linearTubeFun, hy, hlt]
  have hK_closed : IsClosed (closedTubeSet n e (ε / 2)) := (isCompact_closedTubeSet T (ε / 2)).isClosed
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
  by_cases hmem : ∃ hy : y₀ ∈ T.nbhd, ‖T.fiberVec ⟨y₀, hy⟩‖ < ε
  · rcases hmem with ⟨hy₀, hlt₀⟩
    exact (hemb.continuousAt_iff (x := (s₀, ⟨⟨y₀, hy₀⟩, hlt₀⟩))).mp hraw_c.continuousAt
  · have hy₀K : y₀ ∉ closedTubeSet n e (ε / 2) := by
      rw [closedTubeSet_eq_nbhd_le T (by linarith)]; rintro ⟨hy, hle⟩; exact hmem ⟨hy, by linarith⟩
    refine (continuousAt_const (y := moBase k N)).congr ?_
    filter_upwards [(isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨mem_univ _, hy₀K⟩]
      with ⟨s, y⟩ ⟨_, hyK⟩
    symm; change linearTubeFun T ε (fun x => P (s, x)) (fun x => A (s, x)) y = moBase k N
    unfold linearTubeFun; split_ifs with hy hlt
    · apply mkMO_of_one_le_norm
      rw [grProjVec_eq_self (hA_mem s (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩)
        (T.fiberVec_mem_normal ⟨y, hy⟩))]
      apply hA_bdy s (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩) (T.fiberVec_mem_normal ⟨y, hy⟩)
      by_contra hlt2; push Not at hlt2
      rw [closedTubeSet_eq_nbhd_le T (by linarith)] at hyK
      exact hyK ⟨hy, hlt2.le⟩
    · rfl
    · rfl

lemma linearTubeFun_eq_base_outside_ball [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (ε : ℝ)
    (P : M → Grassmannian k N)
    (A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T)) :
    linearTubeFun T ε P A y = moBase k N := by
  have hnot : y ∉ T.nbhd := fun hmem =>
    hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem)
  simp [linearTubeFun, hnot]

end LinearTubeMaps

/-! ### 3. Mean Value Secant Estimate and Secant Continuity -/

section SecantHelpers

/-- Mean Value Inequality secant bound: if `φ(x₀) = 0` and `‖fderiv ℝ φ (x₀ + u • (t • v)) - L‖ ≤ C`
on `u ∈ [0, 1]`, then `‖t⁻¹ • φ(x₀ + t • v) - L v‖ ≤ C * ‖v‖` for `t > 0`. -/
lemma mvi_secant_sub_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {U : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x₀ v : E} {t C : ℝ} (ht : 0 < t) (L : E →L[ℝ] F)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, x₀ + u • (t • v) ∈ U) (hφ0 : φ x₀ = 0)
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ φ (x₀ + u • (t • v)) - L‖ ≤ C) :
    ‖t⁻¹ • φ (x₀ + t • v) - L v‖ ≤ C * ‖v‖ := by
  let g : ℝ → F := fun u => φ (x₀ + u • (t • v)) - u • L (t • v)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ φ (x₀ + u • (t • v)) - L) (t • v)) u := fun u hu => by
    have hdiff : DifferentiableAt ℝ φ (x₀ + u • (t • v)) :=
      (hφ.contDiffAt (hU.mem_nhds (hseg u hu))).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => x₀ + s • (t • v)) (t • v) u := by
      simpa using ((hasDerivAt_id u).smul_const (t • v)).const_add x₀
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hline).sub (by simpa using (hasDerivAt_id u).smul_const (L (t • v)))
  have hg_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ φ (x₀ + u • (t • v)) - L) (t • v)‖ ≤ C * (t * ‖v‖) := fun u hu => by
    calc ‖(fderiv ℝ φ (x₀ + u • (t • v)) - L) (t • v)‖
        ≤ ‖fderiv ℝ φ (x₀ + u • (t • v)) - L‖ * ‖t • v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ φ (x₀ + u • (t • v)) - L‖ * (t * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ C * (t * ‖v‖) := mul_le_mul_of_nonneg_right (hbound u hu) (by positivity)
  have hmvi := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hg_deriv u hu).hasDerivWithinAt) hg_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  have hg1 : g 1 = φ (x₀ + t • v) - t • L v := by simp [g, map_smul]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvi
  rw [show t⁻¹ • φ (x₀ + t • v) - L v = t⁻¹ • (φ (x₀ + t • v) - t • L v) by
    rw [smul_sub, inv_smul_smul₀ ht.ne'], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc t⁻¹ * ‖φ (x₀ + t • v) - t • L v‖ ≤ t⁻¹ * (C * (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hmvi (inv_pos.mpr ht).le
    _ = C * ‖v‖ := by field_simp [ht.ne']

/-- Secant linearization `(t, x, v) ↦ t⁻¹ • φ(x + t v)` extending to `Dφ(x) v` at `t = 0`. -/
def secantVec {m N : ℕ} (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin N) :=
  if t = 0 then fderiv ℝ φ x v else t⁻¹ • φ (x + t • v)

/-- Continuity of `secantVec φ (1 - s) (rx q) (fv q)` on `unitInterval × X`. -/
theorem continuous_secantVec_on_tube {m N : ℕ} {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {X : Type*} [TopologicalSpace X] {rx : X → EuclideanSpace ℝ (Fin m)} {fv : X → EuclideanSpace ℝ (Fin m)}
    (hrx_cont : Continuous rx) (hfv_cont : Continuous fv)
    (hseg : ∀ (q : X) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → rx q + s • fv q ∈ U)
    (hφ0 : ∀ q : X, φ (rx q) = 0) :
    Continuous (fun p : unitInterval × X => secantVec φ (1 - (p.1 : ℝ)) (rx p.2) (fv p.2)) := by
  have hfd_cont : ContinuousOn (fun z => fderiv ℝ φ z) U :=
    (hφ.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, q₀⟩
  by_cases hs1 : (s₀ : ℝ) = 1
  · change Tendsto _ (𝓝 (s₀, q₀)) (𝓝 _); rw [Metric.tendsto_nhds]; intro η hη
    have hrx₀ : rx q₀ ∈ U := by simpa using hseg q₀ 0 (Set.left_mem_Icc.mpr zero_le_one)
    let M_nrm : ℝ := max (‖fv q₀‖ + 1) 1
    have hMnrm_pos : 0 < M_nrm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let η₁ : ℝ := η / (2 * M_nrm); have hη₁ : 0 < η₁ := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
      (hfd_cont.continuousAt (hU.mem_nhds hrx₀)) η₁ hη₁
    let L₀ := fderiv ℝ φ (rx q₀)
    let η₂ : ℝ := min 1 (η / (2 * (‖L₀‖ + 1))); have hη₂ : 0 < η₂ := lt_min zero_lt_one (by positivity)
    let δt : ℝ := δ₁ / (2 * M_nrm); have hδt_pos : 0 < δt := by positivity
    have hnhds_s : {s : unitInterval | 1 - (s : ℝ) < δt} ∈ 𝓝 s₀ :=
      (isOpen_lt (continuous_const.sub continuous_subtype_val) continuous_const).mem_nhds
        (by simp [hs1, hδt_pos])
    have hnhds_q : {q : X | dist (rx q) (rx q₀) < δ₁ / 2 ∧ dist (fv q) (fv q₀) < η₂} ∈ 𝓝 q₀ :=
      Filter.inter_mem
        ((isOpen_lt (hrx_cont.dist continuous_const) continuous_const).mem_nhds (by simp [hδ₁_pos]))
        ((isOpen_lt (hfv_cont.dist continuous_const) continuous_const).mem_nhds (by simp [hη₂]))
    filter_upwards [prod_mem_nhds hnhds_s hnhds_q] with ⟨s, q⟩ ⟨ht_lt, hdx, hdv⟩
    set t := 1 - (s : ℝ); set x := rx q; set v := fv q
    have hv_le_M : ‖v‖ ≤ M_nrm := by
      have h1 : ‖v - fv q₀‖ < 1 := (dist_eq_norm v (fv q₀) ▸ hdv).trans_le (min_le_left _ _)
      linarith [norm_sub_norm_le v (fv q₀), le_max_left (‖fv q₀‖ + 1) 1]
    have hψ_at0 : secantVec φ (1 - (s₀ : ℝ)) (rx q₀) (fv q₀) = L₀ (fv q₀) := by simp [secantVec, hs1, L₀]
    rw [hψ_at0, dist_eq_norm]
    have hdiff_L : ‖secantVec φ t x v - L₀ v‖ ≤ η₁ * ‖v‖ := by
      by_cases ht0 : t = 0
      · simp only [secantVec, if_pos ht0, ← _root_.sub_apply]
        have h1 : ‖fderiv ℝ φ x - L₀‖ < η₁ := by simpa [dist_eq_norm, L₀] using hδ₁ (hdx.trans (by linarith))
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg v))
      · simp only [secantVec, if_neg ht0]
        have ht_pos : 0 < t := lt_of_le_of_ne (sub_nonneg.mpr s.2.2) (Ne.symm ht0)
        have hseg' : ∀ u ∈ Set.Icc (0 : ℝ) 1, x + u • (t • v) ∈ U := fun u hu => by
          rw [smul_smul]; exact hseg q (u * t) ⟨mul_nonneg hu.1 ht_pos.le, by nlinarith [hu.1, hu.2, s.2.1, s.2.2]⟩
        have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ φ (x + u • (t • v)) - L₀‖ ≤ η₁ := fun u hu => by
          have hdu : dist (x + u • (t • v)) (rx q₀) < δ₁ := by
            calc dist (x + u • (t • v)) (rx q₀)
                ≤ dist (x + u • (t • v)) x + dist x (rx q₀) := dist_triangle _ _ _
              _ = ‖u • (t • v)‖ + dist x (rx q₀) := by simp [dist_eq_norm]
              _ < δ₁ / 2 + δ₁ / 2 := by
                  refine add_lt_add ?_ hdx
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg hu.1, abs_of_nonneg ht_pos.le]
                  have h1 : u * (t * ‖v‖) ≤ t * M_nrm := by
                    calc u * (t * ‖v‖) ≤ 1 * (t * M_nrm) :=
                          mul_le_mul hu.2 (mul_le_mul_of_nonneg_left hv_le_M ht_pos.le) (by positivity) zero_le_one
                      _ = t * M_nrm := one_mul _
                  have h2 : t * M_nrm < δt * M_nrm := mul_lt_mul_of_pos_right ht_lt hMnrm_pos
                  have h3 : δt * M_nrm = δ₁ / 2 := by dsimp [δt]; field_simp [hMnrm_pos.ne']
                  linarith
              _ = δ₁ := by ring
          exact (show ‖fderiv ℝ φ (x + u • (t • v)) - L₀‖ < η₁ from
            by simpa [dist_eq_norm, L₀] using hδ₁ hdu).le
        exact mvi_secant_sub_bound hU hφ ht_pos L₀ hseg' (hφ0 q) hbd
    have hterm1 : η₁ * ‖v‖ ≤ η / 2 := by
      calc η₁ * ‖v‖ ≤ η₁ * M_nrm := mul_le_mul_of_nonneg_left hv_le_M hη₁.le
        _ = η / 2 := by dsimp [η₁]; field_simp [hMnrm_pos.ne']
    have hterm2 : ‖L₀ v - L₀ (fv q₀)‖ < η / 2 := by
      rw [← map_sub]
      have h1 : ‖L₀ (v - fv q₀)‖ ≤ ‖L₀‖ * ‖v - fv q₀‖ := ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖v - fv q₀‖ < η / (2 * (‖L₀‖ + 1)) := (dist_eq_norm v (fv q₀) ▸ hdv).trans_le (min_le_right _ _)
      have hpos : 0 < ‖L₀‖ + 1 := by positivity
      have h3 : ‖L₀‖ * (η / (2 * (‖L₀‖ + 1))) < (‖L₀‖ + 1) * (η / (2 * (‖L₀‖ + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h4 : (‖L₀‖ + 1) * (η / (2 * (‖L₀‖ + 1))) = η / 2 := by field_simp [hpos.ne']
      have h5 : ‖L₀‖ * ‖v - fv q₀‖ ≤ ‖L₀‖ * (η / (2 * (‖L₀‖ + 1))) :=
        mul_le_mul_of_nonneg_left h2.le (norm_nonneg L₀)
      linarith
    calc ‖secantVec φ t x v - L₀ (fv q₀)‖ = ‖(secantVec φ t x v - L₀ v) + (L₀ v - L₀ (fv q₀))‖ := by abel_nf
      _ ≤ ‖secantVec φ t x v - L₀ v‖ + ‖L₀ v - L₀ (fv q₀)‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt (hdiff_L.trans hterm1) hterm2
      _ = η := by ring
  · have ht0_pos : 0 < 1 - (s₀ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr s₀.2.2) (fun h0 => hs1 (by linarith))
    let arg : unitInterval × X → EuclideanSpace ℝ (Fin m) := fun p => rx p.2 + (1 - (p.1 : ℝ)) • fv p.2
    have harg_cont : Continuous arg :=
      (hrx_cont.comp continuous_snd).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hfv_cont.comp continuous_snd))
    have hmem0 : arg (s₀, q₀) ∈ U := hseg q₀ (1 - (s₀ : ℝ)) ⟨sub_nonneg.mpr s₀.2.2, by linarith [s₀.2.1]⟩
    have hφ_at : ContinuousAt φ (arg (s₀, q₀)) := hφ.continuousOn.continuousAt (hU.mem_nhds hmem0)
    have hcont_pos : ContinuousAt (fun p : unitInterval × X => (1 - (p.1 : ℝ))⁻¹ • φ (arg p)) (s₀, q₀) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.inv₀ ht0_pos.ne').smul
        (hφ_at.comp harg_cont.continuousAt)
    refine hcont_pos.congr ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mem_nhds ht0_pos] with p hp
    have hp' : 1 - (p.1 : ℝ) ≠ 0 := ne_of_gt hp
    change _ = secantVec φ (1 - (p.1 : ℝ)) _ _; simp [secantVec, arg, hp']

/-- Norm bound `‖t • v‖ ≤ r` for `t ∈ [0, 1]` and `‖v‖ ≤ r`. -/
lemma norm_smul_le_of_Icc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t r : ℝ} {v : E} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : ‖v‖ ≤ r) : ‖t • v‖ ≤ r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc t * ‖v‖ ≤ 1 * r := mul_le_mul ht1 hv (norm_nonneg v) zero_le_one
    _ = r := one_mul r

/-- Pointwise value of the secant linearization homotopy on `unitInterval × ℝ^{n+k}`. -/
def secantTubeFun {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    (ε c_scale : ℝ) {U : Set (EuclideanSpace ℝ (Fin (n + k)))}
    (baseProj : ∀ z, z ∈ U → Grassmannian k N)
    (φ : EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin N))
    (hball : ∀ (x : M) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε → e x + w ∈ U)
    (p : unitInterval × EuclideanSpace ℝ (Fin (n + k))) : MO k N :=
  if hy : p.2 ∈ T.nbhd then
    if hlt : ‖T.fiberVec ⟨p.2, hy⟩‖ < ε then
      mkMO (baseProj (e (T.retract ⟨p.2, hy⟩) + (1 - (p.1 : ℝ)) • T.fiberVec ⟨p.2, hy⟩)
        (hball _ _ (norm_smul_le_of_Icc (sub_nonneg.mpr p.1.2.2) (sub_le_self 1 p.1.2.1) hlt.le)))
        (c_scale • secantVec φ (1 - (p.1 : ℝ)) (e (T.retract ⟨p.2, hy⟩)) (T.fiberVec ⟨p.2, hy⟩))
    else moBase k N
  else moBase k N

/-- Continuity of the secant linearization homotopy on `unitInterval × ℝ^{n+k}` supported inside
the `ε`-tube around `M` when fiber norms exceed `1` on `ε / 2 ≤ ‖v‖`. -/
theorem continuous_secantTubeHomotopy {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    {ε c_scale : ℝ} (hε0 : 0 < ε) (hε_lt : ε < T.radius) (hc0 : 0 ≤ c_scale)
    {U : Set (EuclideanSpace ℝ (Fin (n + k)))} (hU : IsOpen U)
    {baseProj : ∀ z, z ∈ U → Grassmannian k N}
    {φ : EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin N)}
    (hbase_cont : Continuous (fun z : U => baseProj z.1 z.2))
    (hφ_cd : ContDiffOn ℝ ∞ φ U)
    (hball : ∀ (x : M) (w : EuclideanSpace ℝ (Fin (n + k))), ‖w‖ ≤ ε → e x + w ∈ U)
    (hφ0 : ∀ x : M, φ (e x) = 0)
    (hmem : ∀ (t : unitInterval) (x : M) (v : EuclideanSpace ℝ (Fin (n + k))) (hv : ‖v‖ ≤ ε),
      (baseProj (e x + (t : ℝ) • v) (hball x ((t : ℝ) • v) (norm_smul_le_of_Icc t.2.1 t.2.2 hv))).1 *ᵥ
          secantVec φ t (e x) v = (secantVec φ t (e x) v : Fin N → ℝ))
    (hbdy : ∀ (t : unitInterval) (x : M) (v : EuclideanSpace ℝ (Fin (n + k))),
      v ∈ normalSubspace n e x → ε / 2 ≤ ‖v‖ → ‖v‖ ≤ ε → 1 ≤ c_scale * ‖secantVec φ t (e x) v‖) :
    Continuous (secantTubeFun T ε c_scale baseProj φ hball) := by
  let tubeSub := {q : T.nbhd // ‖T.fiberVec q‖ < ε}
  let emb : unitInterval × tubeSub → unitInterval × EuclideanSpace ℝ (Fin (n + k)) := fun p => (p.1, p.2.1.1)
  let rx : tubeSub → EuclideanSpace ℝ (Fin (n + k)) := fun q => e (T.retract q.1)
  let fv : tubeSub → EuclideanSpace ℝ (Fin (n + k)) := fun q => T.fiberVec q.1
  have hrx_c : Continuous rx := he.continuous.comp (T.contMDiff_retract.continuous.comp continuous_subtype_val)
  have hfv_c : Continuous fv := T.contMDiff_fiberVec.continuous.comp continuous_subtype_val
  have hψ_c : Continuous (fun p : unitInterval × tubeSub => secantVec φ (1 - (p.1 : ℝ)) (rx p.2) (fv p.2)) :=
    continuous_secantVec_on_tube hU hφ_cd hrx_c hfv_c
      (fun q s hs => hball _ _ (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
                                   nlinarith [hs.2, q.2.le, norm_nonneg (T.fiberVec q.1)]))
      (fun q => hφ0 (T.retract q.1))
  have harg_c : Continuous (fun p : unitInterval × tubeSub => rx p.2 + (1 - (p.1 : ℝ)) • fv p.2) :=
    (hrx_c.comp continuous_snd).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hfv_c.comp continuous_snd))
  have harg_mem : ∀ p : unitInterval × tubeSub, rx p.2 + (1 - (p.1 : ℝ)) • fv p.2 ∈ U := fun p =>
    hball _ _ (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
                  nlinarith [p.1.2.1, p.2.2.le, norm_nonneg (T.fiberVec p.2.1)])
  have hbase_c : Continuous (fun p : unitInterval × tubeSub => baseProj _ (harg_mem p)) :=
    hbase_cont.comp (harg_c.subtype_mk harg_mem)
  have hraw_c : Continuous (secantTubeFun T ε c_scale baseProj φ hball ∘ emb) := by
    refine ((continuous_mkMO k N).comp (hbase_c.prodMk ((continuous_const (y := c_scale)).smul hψ_c))).congr ?_
    rintro ⟨s, ⟨⟨y, hy⟩, hlt⟩⟩; symm; simp [secantTubeFun, emb, rx, fv, hy, hlt]
  have hemb : Topology.IsOpenEmbedding emb :=
    Topology.IsOpenEmbedding.id.prodMap (T.nbhd.isOpen.isOpenEmbedding_subtypeVal.comp
      (isOpen_lt (continuous_norm.comp T.contMDiff_fiberVec.continuous) continuous_const).isOpenEmbedding_subtypeVal)
  have hK_closed : IsClosed (closedTubeSet n e (ε / 2)) := (isCompact_closedTubeSet T (ε / 2)).isClosed
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
  by_cases hmem₀ : ∃ hy : y₀ ∈ T.nbhd, ‖T.fiberVec ⟨y₀, hy⟩‖ < ε
  · rcases hmem₀ with ⟨hy₀, hlt₀⟩
    exact (hemb.continuousAt_iff (x := (s₀, ⟨⟨y₀, hy₀⟩, hlt₀⟩))).mp hraw_c.continuousAt
  · have hy₀K : y₀ ∉ closedTubeSet n e (ε / 2) := by
      rw [closedTubeSet_eq_nbhd_le T (by linarith)]; rintro ⟨hy, hle⟩; exact hmem₀ ⟨hy, by linarith⟩
    refine (continuousAt_const (y := moBase k N)).congr ?_
    filter_upwards [(isOpen_univ.prod hK_closed.isOpen_compl).mem_nhds ⟨mem_univ _, hy₀K⟩]
      with ⟨s, y⟩ ⟨_, hyK⟩
    symm; unfold secantTubeFun; split_ifs with hy hlt
    · let tI : unitInterval := ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2, by linarith [s.2.1]⟩
      apply mkMO_of_one_le_norm
      rw [grProjVec_smul, grProjVec_eq_self (hmem tI (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩) hlt.le),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      have hv_ge : ε / 2 ≤ ‖T.fiberVec ⟨y, hy⟩‖ := by
        by_contra hlt2; push Not at hlt2
        rw [closedTubeSet_eq_nbhd_le T (by linarith)] at hyK
        exact hyK ⟨hy, hlt2.le⟩
      exact hbdy tI (T.retract ⟨y, hy⟩) (T.fiberVec ⟨y, hy⟩) (T.fiberVec_mem_normal ⟨y, hy⟩) hv_ge hlt.le
    · rfl
    · rfl

end SecantHelpers

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
