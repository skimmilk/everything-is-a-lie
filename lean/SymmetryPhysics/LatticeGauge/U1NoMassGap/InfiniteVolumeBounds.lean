/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.HypercubicSymmetry

/-!
# Infinite-Volume Longitudinal Lower & Transverse Upper Bounds (`β ≥ 170`)

Passes the finite-box Ward–Hodge lower bound (`boxFieldQuadExpect_ge_long_sub_condVar`), the
sharp monopole transverse upper bound (`boxFieldQuadExpect_le_sharp`), and the universal `L²`
upper bound (`boxFieldQuadExpect_le_inv_beta`) to the **infinite-volume limit `N → ∞` FIRST**,
for every `β ≥ 170`:

1. **Infinite-Volume Longitudinal Lower Bound (`u1BulkFieldQuad_d1_dir0_ge`):**
   For every finitely supported `a : SiteZ4 →₀ ℝ` and every `β ≥ 170`,
   `(3 / (4 * β)) * l2Sq2Form (d1Z4_dir0 a) ≤ u1BulkFieldQuad β (d1Z4_dir0 a)`.
2. **Infinite-Volume Transverse Upper Bound (`u1BulkFieldQuad_d2Adj_012_le`):**
   For every finitely supported `ω : SiteZ4 →₀ ℝ` and every `β ≥ 170`,
   `u1BulkFieldQuad β (d2AdjZ4_012 ω) ≤ 2 * sharpMonopoleCoeff β * l2Sq2Form (d2AdjZ4_012 ω)`.
3. **Infinite-Volume Universal `L²` Upper Bound (`u1BulkFieldQuad_le_inv_beta`):**
   For every `f : PlaqZ4 →₀ ℝ` and every `β ≥ 170`,
   `u1BulkFieldQuad β f ≤ (1 / β) * l2Sq2Form f`.
4. **Non-Vanishing Diagonal Field-Strength Variance (`u1BulkFieldCorr_diag_pos`):**
   `0 < u1BulkFieldCorr β p p` for every `β ≥ 170` and every plaquette `p : PlaqZ4`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. Ambient `ℤ⁴` 2-Form `L²` Norm, `d₁` on `μ = 0` Links, and `d₂*` on `{0, 1, 2}` Cubes -/

section AmbientOperators

/-- Squared `ℓ²` norm of a finitely supported scalar function on `ℤ⁴`. -/
def l2SqSite (a : SiteZ4 →₀ ℝ) : ℝ := a.sum fun _ c => c ^ 2

/-- Squared `ℓ²` norm of a finitely supported real 2-form on `ℤ⁴`. -/
def l2Sq2Form (f : PlaqZ4 →₀ ℝ) : ℝ := f.sum fun _ c => c ^ 2

lemma l2SqSite_nonneg (a : SiteZ4 →₀ ℝ) : 0 ≤ l2SqSite a :=
  Finsupp.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Sq2Form_nonneg (f : PlaqZ4 →₀ ℝ) : 0 ≤ l2Sq2Form f :=
  Finsupp.sum_nonneg fun _ _ => sq_nonneg _

/-- Forward site-step equivalence `x ↦ x + e_μ` on `ℤ⁴`. -/
def stepZ4Equiv (μ : Fin 4) : SiteZ4 ≃ SiteZ4 where
  toFun x := stepZ4 x μ
  invFun x := unstepZ4 x μ
  left_inv x := unstepZ4_stepZ4 x μ
  right_inv x := stepZ4_unstepZ4 x μ

/-- Forward difference `(diffSiteZ4 μ a)(x) = a(x) - a(x + e_μ)` on `SiteZ4 →₀ ℝ`. -/
def diffSiteZ4 (μ : Fin 4) (a : SiteZ4 →₀ ℝ) : SiteZ4 →₀ ℝ :=
  a - Finsupp.mapDomain (stepZ4Equiv μ).symm a

@[simp] lemma diffSiteZ4_apply (μ : Fin 4) (a : SiteZ4 →₀ ℝ) (x : SiteZ4) :
    diffSiteZ4 μ a x = a x - a (stepZ4 x μ) := by
  unfold diffSiteZ4
  simp only [Finsupp.sub_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
  rfl

/-- Backward difference `(backDiffSiteZ4 μ ω)(x) = ω(x - e_μ) - ω(x)` on `SiteZ4 →₀ ℝ`. -/
def backDiffSiteZ4 (μ : Fin 4) (ω : SiteZ4 →₀ ℝ) : SiteZ4 →₀ ℝ :=
  Finsupp.mapDomain (stepZ4Equiv μ) ω - ω

@[simp] lemma backDiffSiteZ4_apply (μ : Fin 4) (ω : SiteZ4 →₀ ℝ) (x : SiteZ4) :
    backDiffSiteZ4 μ ω x = ω (unstepZ4 x μ) - ω x := by
  unfold backDiffSiteZ4
  simp only [Finsupp.sub_apply, Finsupp.mapDomain_equiv_apply]
  rfl

/-- Embed a scalar field `h : SiteZ4 →₀ ℝ` into `PlaqZ4 →₀ ℝ` on a single orientation `d`. -/
def plaqEmbedDir (d : DirPair4) (h : SiteZ4 →₀ ℝ) : PlaqZ4 →₀ ℝ :=
  Finsupp.mapDomain (fun x => (d, x)) h

@[simp] lemma plaqEmbedDir_apply (d : DirPair4) (h : SiteZ4 →₀ ℝ) (p : PlaqZ4) :
    plaqEmbedDir d h p = if p.1 = d then h p.2 else 0 := by
  rcases p with ⟨d', x⟩
  unfold plaqEmbedDir
  by_cases hd : d' = d
  · subst hd
    rw [if_pos rfl]
    exact Finsupp.mapDomain_apply (fun _ _ hEq => congrArg Prod.snd hEq) h x
  · rw [if_neg hd]
    exact Finsupp.mapDomain_of_notMem_range h (d', x) (by rintro ⟨y, hy⟩; exact hd (congrArg Prod.fst hy).symm)

lemma l2Sq2Form_plaqEmbedDir (d : DirPair4) (h : SiteZ4 →₀ ℝ) :
    l2Sq2Form (plaqEmbedDir d h) = l2SqSite h := by
  unfold l2Sq2Form l2SqSite plaqEmbedDir
  rw [Finsupp.sum_mapDomain_index_inj (fun _ _ hEq => congrArg Prod.snd hEq)]

lemma l2Sq2Form_add_disjoint {f g : PlaqZ4 →₀ ℝ} (hDisj : Disjoint f.support g.support) :
    l2Sq2Form (f + g) = l2Sq2Form f + l2Sq2Form g := by
  unfold l2Sq2Form Finsupp.sum
  have hSupp : (f + g).support = f.support ∪ g.support := by
    ext p; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
    constructor
    · intro h; by_contra hNot; push Not at hNot; rw [hNot.1, hNot.2, add_zero] at h; exact h rfl
    · rintro (hf | hg)
      · have hg0 : g p = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hDisj (Finsupp.mem_support_iff.mpr hf))
        rwa [hg0, add_zero]
      · have hf0 : f p = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDisj (Finsupp.mem_support_iff.mpr hg))
        rwa [hf0, zero_add]
  rw [hSupp, Finset.sum_union hDisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hg0 : g p = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hDisj hp)
    simp [hg0]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hf0 : f p = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDisj hp)
    simp [hf0]

lemma l2Sq2Form_neg (f : PlaqZ4 →₀ ℝ) : l2Sq2Form (-f) = l2Sq2Form f := by
  unfold l2Sq2Form Finsupp.sum
  rw [Finsupp.support_neg]; exact Finset.sum_congr rfl fun p _ => by simp

/-- Discrete exterior derivative `d₁` on `ℤ⁴` applied to a 1-form supported solely on `μ = 0`
links (`A(0, x) = a(x)`, `A(μ, x) = 0` for `μ ≠ 0`). -/
def d1Z4_dir0 (a : SiteZ4 →₀ ℝ) : PlaqZ4 →₀ ℝ :=
  plaqEmbedDir dirPair01 (diffSiteZ4 1 a) +
  plaqEmbedDir dirPair02 (diffSiteZ4 2 a) +
  plaqEmbedDir dirPair03 (diffSiteZ4 3 a)

/-- Discrete codifferential `d₂*` on `ℤ⁴` applied to a 3-form supported solely on `{0, 1, 2}`-cubes
(`Ω({0, 1, 2}, x) = ω(x)`, `0` on other 3-cells). -/
def d2AdjZ4_012 (ω : SiteZ4 →₀ ℝ) : PlaqZ4 →₀ ℝ :=
  plaqEmbedDir dirPair01 (backDiffSiteZ4 2 ω) -
  plaqEmbedDir dirPair02 (backDiffSiteZ4 1 ω) +
  plaqEmbedDir dirPair12 (backDiffSiteZ4 0 ω)

lemma l2Sq2Form_d1Z4_dir0 (a : SiteZ4 →₀ ℝ) :
    l2Sq2Form (d1Z4_dir0 a) =
      l2SqSite (diffSiteZ4 1 a) + l2SqSite (diffSiteZ4 2 a) + l2SqSite (diffSiteZ4 3 a) := by
  have hDisj : ∀ {d₁ d₂ : DirPair4} (h₁ h₂ : SiteZ4 →₀ ℝ), d₁ ≠ d₂ →
      Disjoint (plaqEmbedDir d₁ h₁).support (plaqEmbedDir d₂ h₂).support := fun h₁ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      have h1 := Finsupp.mem_support_iff.mp hp1
      have h2 := Finsupp.mem_support_iff.mp hp2
      rw [plaqEmbedDir_apply] at h1 h2
      split_ifs at h1 h2 with c1 c2
      · exact hne (c1.symm.trans c2)
      · exact h2 rfl
      · exact h1 rfl
      · exact h1 rfl
  unfold d1Z4_dir0
  have h12 : Disjoint (plaqEmbedDir dirPair01 (diffSiteZ4 1 a)).support
      (plaqEmbedDir dirPair02 (diffSiteZ4 2 a)).support := hDisj _ _ (by decide)
  have h123 : Disjoint (plaqEmbedDir dirPair01 (diffSiteZ4 1 a) + plaqEmbedDir dirPair02 (diffSiteZ4 2 a)).support
      (plaqEmbedDir dirPair03 (diffSiteZ4 3 a)).support :=
    Finset.disjoint_of_subset_left Finsupp.support_add
      (Finset.disjoint_union_left.mpr ⟨hDisj _ _ (by decide), hDisj _ _ (by decide)⟩)
  rw [l2Sq2Form_add_disjoint h123, l2Sq2Form_add_disjoint h12,
    l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir]

lemma l2Sq2Form_d2AdjZ4_012 (ω : SiteZ4 →₀ ℝ) :
    l2Sq2Form (d2AdjZ4_012 ω) =
      l2SqSite (backDiffSiteZ4 2 ω) + l2SqSite (backDiffSiteZ4 1 ω) + l2SqSite (backDiffSiteZ4 0 ω) := by
  have hDisj : ∀ {d₁ d₂ : DirPair4} (h₁ h₂ : SiteZ4 →₀ ℝ), d₁ ≠ d₂ →
      Disjoint (plaqEmbedDir d₁ h₁).support (plaqEmbedDir d₂ h₂).support := fun h₁ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      have h1 := Finsupp.mem_support_iff.mp hp1
      have h2 := Finsupp.mem_support_iff.mp hp2
      rw [plaqEmbedDir_apply] at h1 h2
      split_ifs at h1 h2 with c1 c2
      · exact hne (c1.symm.trans c2)
      · exact h2 rfl
      · exact h1 rfl
      · exact h1 rfl
  unfold d2AdjZ4_012; rw [sub_eq_add_neg]
  have h12 : Disjoint (plaqEmbedDir dirPair01 (backDiffSiteZ4 2 ω)).support
      (-plaqEmbedDir dirPair02 (backDiffSiteZ4 1 ω)).support := by
    rw [Finsupp.support_neg]; exact hDisj _ _ (by decide)
  have h123 : Disjoint (plaqEmbedDir dirPair01 (backDiffSiteZ4 2 ω) + -plaqEmbedDir dirPair02 (backDiffSiteZ4 1 ω)).support
      (plaqEmbedDir dirPair12 (backDiffSiteZ4 0 ω)).support :=
    Finset.disjoint_of_subset_left Finsupp.support_add
      (Finset.disjoint_union_left.mpr ⟨hDisj _ _ (by decide), by rw [Finsupp.support_neg]; exact hDisj _ _ (by decide)⟩)
  rw [l2Sq2Form_add_disjoint h123, l2Sq2Form_add_disjoint h12, l2Sq2Form_neg,
    l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir]

lemma bDot_restrict2FormToBox_eq (lo : SiteZ4) (L : Fin 4 → ℕ) (f : PlaqZ4 →₀ ℝ)
    (hIn : ∀ p ∈ f.support, PlaqInBoxU1 lo L p) :
    bDot ℝ (restrict2FormToBox lo L f) (restrict2FormToBox lo L f) = l2Sq2Form f := by
  unfold bDot restrict2FormToBox l2Sq2Form Finsupp.sum
  simp_rw [← sq]
  rw [← Finset.sum_image (f := fun p : PlaqZ4 => (f p) ^ 2) (g := embedBoxCell2 lo)
      (fun _ _ _ _ h => embedBoxCell2_injective lo h)]
  refine (Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl)).symm
  · obtain ⟨q, rfl⟩ := exists_boxCell2_of_plaqInBoxU1 (hIn p hp)
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2, zero_pow (by decide : 2 ≠ 0)]

end AmbientOperators

/-! ### 2. Matching `d1Z4_dir0` & `d2AdjZ4_012` with Box `bd 1` & `bdAdj 2` on Centered Cubes -/

section BoxMatching

private lemma exists_margin_centeredBox_plaq (f : PlaqZ4 →₀ ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ p ∈ f.support, PlaqInBoxU1 (centeredBoxLo n) (centeredBoxL n) p := by
  let M : ℕ := f.support.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-p.2 ρ).toNat (p.2 ρ + 2).toNat
  refine ⟨M + 1, fun n hn p hp ρ => ?_⟩
  have hLe : max (-p.2 ρ).toNat (p.2 ρ + 2).toNat ≤ M :=
    (Finset.le_sup (f := fun σ : Fin 4 => max (-p.2 σ).toNat (p.2 σ + 2).toNat) (Finset.mem_univ ρ)).trans
      (Finset.le_sup (f := fun q : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
        max (-q.2 σ).toNat (q.2 σ + 2).toNat) hp)
  simp only [centeredBoxLo, centeredBoxL, isoL]; split_ifs <;> omega

private lemma restrict_d1Z4_dir0_eq_bd1 (a : SiteZ4 →₀ ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∀ p ∈ (d1Z4_dir0 a).support, PlaqInBoxU1 (centeredBoxLo n) (centeredBoxL n) p) ∧
      ∃ A : BCochain ℝ (centeredBoxL n) 1,
        restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d1Z4_dir0 a) =
          bd ℝ (centeredBoxL n) 1 A := by
  let M : ℕ := a.support.sup fun x => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-x ρ + 2).toNat (x ρ + 3).toNat
  obtain ⟨N₁, hN₁⟩ := exists_margin_centeredBox_plaq (d1Z4_dir0 a)
  refine ⟨max (M + 2) N₁, fun n hn => ⟨hN₁ n ((le_max_right _ _).trans hn), ?_⟩⟩
  have hnM : M + 2 ≤ n := (le_max_left _ _).trans hn
  let A : BCochain ℝ (centeredBoxL n) 1 := fun e =>
    if e.1.1 = dir1 0 then a (embedBoxCell1 (centeredBoxLo n) e).2 else 0
  refine ⟨A, ?_⟩
  ext p
  let d := dir2EquivDirPair4 p.1.1
  let μ := d.1.1; let ν := d.1.2
  have hlt : μ < ν := d.2
  have hDirSet : p.1.1.1 = {μ, ν} := by
    ext x; exact (dir2EquivDirPair4_mem_iff p.1.1 x).trans (by simp [μ, ν, d])
  have hμMem : μ ∈ p.1.1.1 := by rw [hDirSet]; simp
  have hνMem : ν ∈ p.1.1.1 := by rw [hDirSet]; simp
  have hSignμ : orientSign μ p.1.1.1 = 1 := by
    unfold orientSign; rw [hDirSet]
    have hEmp : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < μ) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, not_lt]
      rintro (rfl | rfl); exact le_rfl; exact hlt.le
    rw [hEmp, Finset.card_empty, pow_zero]
  have hSignν : orientSign ν p.1.1.1 = -1 := by
    unfold orientSign; rw [hDirSet]
    have hSing : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < ν) = {μ} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩; rfl; exact absurd h (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
    rw [hSing, Finset.card_singleton, pow_one]
  have hBD : bd ℝ (centeredBoxL n) 1 A p =
      (A (boxFacePlus p μ hμMem) - A (boxFaceMinus p μ hμMem)) -
      (A (boxFacePlus p ν hνMem) - A (boxFaceMinus p ν hνMem)) := by
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_subset (Finset.subset_univ ({μ, ν} : Finset (Fin 4)))
        (fun ρ _ hρ => dif_neg (by rwa [hDirSet])),
      Finset.sum_pair hlt.ne, dif_pos hμMem, dif_pos hνMem, hSignμ, hSignν]
    push_cast; ring
  have hFaceDirμ : (boxFacePlus p μ hμMem).1.1 = dir1 ν ∧ (boxFaceMinus p μ hμMem).1.1 = dir1 ν := by
    have hErase : p.1.1.1.erase μ = {ν} := by rw [hDirSet, Finset.erase_insert (by simp [hlt.ne])]
    exact ⟨Subtype.ext hErase, Subtype.ext hErase⟩
  have hFaceDirν : (boxFacePlus p ν hνMem).1.1 = dir1 μ ∧ (boxFaceMinus p ν hνMem).1.1 = dir1 μ := by
    have hErase : p.1.1.1.erase ν = {μ} := by rw [hDirSet, Finset.erase_insert_of_ne hlt.ne, Finset.erase_singleton]; rfl
    exact ⟨Subtype.ext hErase, Subtype.ext hErase⟩
  have hνNe0 : dir1 ν ≠ dir1 0 := fun h => by
    have : ν = 0 := dir1Equiv.injective h; exact absurd (this ▸ hlt) (Fin.not_lt_zero μ)
  have hFacePosν : (embedBoxCell1 (centeredBoxLo n) (boxFacePlus p ν hνMem)).2 =
      stepZ4 (embedBoxCell2 (centeredBoxLo n) p).2 ν := by
    funext ρ; by_cases hρ : ρ = ν
    · subst hρ; simp [embedBoxCell1, embedBoxCell2, boxFacePlus, stepZ4]; ring
    · simp [embedBoxCell1, embedBoxCell2, boxFacePlus, stepZ4, hρ]
  have hFaceNegν : (embedBoxCell1 (centeredBoxLo n) (boxFaceMinus p ν hνMem)).2 =
      (embedBoxCell2 (centeredBoxLo n) p).2 := rfl
  rw [hBD]
  dsimp only [A]
  rw [if_neg (hFaceDirμ.1 ▸ hνNe0), if_neg (hFaceDirμ.2 ▸ hνNe0), hFaceDirν.1, hFaceDirν.2,
    hFacePosν, hFaceNegν]
  unfold restrict2FormToBox d1Z4_dir0
  simp only [Finsupp.add_apply, plaqEmbedDir_apply, diffSiteZ4_apply, embedBoxCell2]
  change (if d = dirPair01 then _ else 0) + (if d = dirPair02 then _ else 0) + (if d = dirPair03 then _ else 0) =
    0 - 0 - ((if dir1 μ = dir1 0 then a (stepZ4 (fun ρ => centeredBoxLo n ρ + ↑↑(p.1.2 ρ)) ν) else 0) -
      (if dir1 μ = dir1 0 then a (fun ρ => centeredBoxLo n ρ + ↑↑(p.1.2 ρ)) else 0))
  by_cases hμ0 : μ = 0
  · have hEqDir : dir1 μ = dir1 0 := congrArg dir1 hμ0
    rw [if_pos hEqDir, if_pos hEqDir]
    have hνPos : 0 < ν.val := by
      have : (0 : Fin 4) < ν := hμ0 ▸ hlt; exact this
    have hνCases : ν = 1 ∨ ν = 2 ∨ ν = 3 := by
      have hLt4 := ν.isLt
      have hNat : ν.val = 1 ∨ ν.val = 2 ∨ ν.val = 3 := by omega
      rcases hNat with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hνCases with hν1 | hν2 | hν3
    · have hdEq : d = dirPair01 := Subtype.ext (Prod.ext hμ0 hν1)
      rw [hdEq, if_pos rfl, if_neg (by decide), if_neg (by decide), hν1]; ring
    · have hdEq : d = dirPair02 := Subtype.ext (Prod.ext hμ0 hν2)
      rw [hdEq, if_neg (by decide), if_pos rfl, if_neg (by decide), hν2]; ring
    · have hdEq : d = dirPair03 := Subtype.ext (Prod.ext hμ0 hν3)
      rw [hdEq, if_neg (by decide), if_neg (by decide), if_pos rfl, hν3]; ring
  · have hNeDir : dir1 μ ≠ dir1 0 := fun h => hμ0 (dir1Equiv.injective h)
    rw [if_neg hNeDir, if_neg hNeDir]
    have hne1 : d ≠ dirPair01 := fun h => hμ0 (congrArg (fun q : DirPair4 => q.1.1) h)
    have hne2 : d ≠ dirPair02 := fun h => hμ0 (congrArg (fun q : DirPair4 => q.1.1) h)
    have hne3 : d ≠ dirPair03 := fun h => hμ0 (congrArg (fun q : DirPair4 => q.1.1) h)
    rw [if_neg hne1, if_neg hne2, if_neg hne3]; ring

private lemma restrict_d2AdjZ4_012_eq_bdAdj2 (ω : SiteZ4 →₀ ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∀ p ∈ (d2AdjZ4_012 ω).support, PlaqInBoxU1 (centeredBoxLo n) (centeredBoxL n) p) ∧
      ∃ Ω : BCochain ℝ (centeredBoxL n) 3,
        restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d2AdjZ4_012 ω) =
          bdAdj ℝ (centeredBoxL n) 2 Ω := by
  let M : ℕ := ω.support.sup fun x => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-x ρ + 2).toNat (x ρ + 3).toNat
  obtain ⟨N₁, hN₁⟩ := exists_margin_centeredBox_plaq (d2AdjZ4_012 ω)
  refine ⟨max (M + 2) N₁, fun n hn => ⟨hN₁ n ((le_max_right _ _).trans hn), ?_⟩⟩
  have hnM : M + 2 ≤ n := (le_max_left _ _).trans hn
  have hωZeroOut : ∀ (x : SiteZ4) (ρ : Fin 4), x ρ ≤ -(n : ℤ) - 1 ∨ (n : ℤ) ≤ x ρ → ω x = 0 := fun x ρ hOut => by
    by_contra hne
    have hxMem : x ∈ ω.support := Finsupp.mem_support_iff.mpr hne
    have hLe : max (-x ρ + 2).toNat (x ρ + 3).toNat ≤ M :=
      (Finset.le_sup (f := fun σ : Fin 4 => max (-x σ + 2).toNat (x σ + 3).toNat) (Finset.mem_univ ρ)).trans
        (Finset.le_sup (f := fun y : SiteZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
          max (-y σ + 2).toNat (y σ + 3).toNat) hxMem)
    omega
  let dir012 : Dir 3 := ⟨({0, 1, 2} : Finset (Fin 4)), by decide⟩
  let Ω : BCochain ℝ (centeredBoxL n) 3 := fun c =>
    if c.1.1 = dir012 then ω (fun ρ => centeredBoxLo n ρ + (c.1.2 ρ).val) else 0
  refine ⟨Ω, ?_⟩
  ext p
  let d := dir2EquivDirPair4 p.1.1
  let x : SiteZ4 := (embedBoxCell2 (centeredBoxLo n) p).2
  have hDirSet : p.1.1.1 = {d.1.1, d.1.2} := by
    ext σ; exact (dir2EquivDirPair4_mem_iff p.1.1 σ).trans (by simp [d])
  have hTerm : ∀ (μ : Fin 4) (hμ : μ ∉ p.1.1.1),
      insert μ p.1.1.1 = dir012.1 →
      ((if hpos : 0 < (p.1.2 μ).val then Ω (boxCofaceBack p μ hμ hpos) else 0) -
       (if hlt : (p.1.2 μ).val + 1 < centeredBoxL n μ then Ω (boxCofaceFwd p μ hμ hlt) else 0)) =
      ω (unstepZ4 x μ) - ω x := fun μ hμ hIns => by
    have hBack : (if hpos : 0 < (p.1.2 μ).val then Ω (boxCofaceBack p μ hμ hpos) else 0) = ω (unstepZ4 x μ) := by
      split_ifs with hpos
      · dsimp only [Ω]
        have hDirEq : (boxCofaceBack p μ hμ hpos).1.1 = dir012 := Subtype.ext hIns
        rw [if_pos hDirEq]; congr 1; funext ρ
        by_cases hρ : ρ = μ
        · subst hρ; simp [boxCofaceBack, x, embedBoxCell2, unstepZ4]; omega
        · simp [boxCofaceBack, x, embedBoxCell2, unstepZ4, hρ]
      · have h0 : (p.1.2 μ).val = 0 := by omega
        have hOut : unstepZ4 x μ μ ≤ -(n : ℤ) - 1 := by
          simp [unstepZ4, x, embedBoxCell2, centeredBoxLo, h0]
        exact (hωZeroOut (unstepZ4 x μ) μ (Or.inl hOut)).symm
    have hFwd : (if hlt : (p.1.2 μ).val + 1 < centeredBoxL n μ then Ω (boxCofaceFwd p μ hμ hlt) else 0) = ω x := by
      split_ifs with hlt
      · dsimp only [Ω]
        have hDirEq : (boxCofaceFwd p μ hμ hlt).1.1 = dir012 := Subtype.ext hIns
        rw [if_pos hDirEq]; rfl
      · have hMax : (p.1.2 μ).val = 2 * n := by
          have := (p.1.2 μ).isLt; simp [centeredBoxL, isoL] at hlt this; omega
        have hOut : (n : ℤ) ≤ x μ := by simp [x, embedBoxCell2, centeredBoxLo, hMax]; omega
        exact (hωZeroOut x μ (Or.inr hOut)).symm
    rw [hBack, hFwd]
  have hOtherZero : ∀ (μ : Fin 4) (hμ : μ ∉ p.1.1.1), insert μ p.1.1.1 ≠ dir012.1 →
      ((if hpos : 0 < (p.1.2 μ).val then Ω (boxCofaceBack p μ hμ hpos) else 0) -
       (if hlt : (p.1.2 μ).val + 1 < centeredBoxL n μ then Ω (boxCofaceFwd p μ hμ hlt) else 0)) = 0 :=
    fun μ hμ hNe => by
      dsimp only [Ω]
      have h1 : ∀ hpos, (boxCofaceBack p μ hμ hpos).1.1 ≠ dir012 := fun _ h => hNe (congrArg Subtype.val h)
      have h2 : ∀ hlt, (boxCofaceFwd p μ hμ hlt).1.1 ≠ dir012 := fun _ h => hNe (congrArg Subtype.val h)
      split_ifs <;> simp_all
  have hdCases : d = dirPair01 ∨ d = dirPair02 ∨ d = dirPair12 ∨
      (d ≠ dirPair01 ∧ d ≠ dirPair02 ∧ d ≠ dirPair12) := by
    by_cases h1 : d = dirPair01
    · exact Or.inl h1
    · by_cases h2 : d = dirPair02
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : d = dirPair12
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  unfold restrict2FormToBox d2AdjZ4_012
  simp only [Finsupp.add_apply, Finsupp.sub_apply, plaqEmbedDir_apply, backDiffSiteZ4_apply,
    bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  change (if d = dirPair01 then ω (unstepZ4 x 2) - ω x else 0) -
      (if d = dirPair02 then ω (unstepZ4 x 1) - ω x else 0) +
      (if d = dirPair12 then ω (unstepZ4 x 0) - ω x else 0) = _
  rcases hdCases with hd | hd | hd | ⟨hne1, hne2, hne3⟩
  · have hpSet : p.1.1.1 = {0, 1} := by rw [hDirSet, hd]; rfl
    rw [hd, if_pos rfl, if_neg (by decide), if_neg (by decide), sub_zero, add_zero]
    rw [Finset.sum_eq_single (2 : Fin 4)]
    · have h2 : (2 : Fin 4) ∉ p.1.1.1 := by rw [hpSet]; decide
      have hIns : insert (2 : Fin 4) p.1.1.1 = dir012.1 := by rw [hpSet]; decide
      rw [dif_pos h2, hTerm 2 h2 hIns, hIns]
      have hS : orientSign 2 dir012.1 = 1 := by decide
      rw [hS, Int.cast_one, one_mul]
    · intro μ _ hμ2
      by_cases hμ : μ ∉ p.1.1.1
      · have hNe : insert μ p.1.1.1 ≠ dir012.1 := by
          rw [hpSet]; change insert μ ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2}
          clear * - hμ2; fin_cases μ <;> first | exact absurd rfl hμ2 | decide
        rw [dif_pos hμ, hOtherZero μ hμ hNe, mul_zero]
      · rw [dif_neg hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hpSet : p.1.1.1 = {0, 2} := by rw [hDirSet, hd]; rfl
    rw [hd, if_neg (by decide), if_pos rfl, if_neg (by decide), zero_sub, add_zero]
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · have h1 : (1 : Fin 4) ∉ p.1.1.1 := by rw [hpSet]; decide
      have hIns : insert (1 : Fin 4) p.1.1.1 = dir012.1 := by rw [hpSet]; decide
      rw [dif_pos h1, hTerm 1 h1 hIns, hIns]
      have hS : orientSign 1 dir012.1 = -1 := by decide
      rw [hS, Int.cast_neg, Int.cast_one]; ring
    · intro μ _ hμ1
      by_cases hμ : μ ∉ p.1.1.1
      · have hNe : insert μ p.1.1.1 ≠ dir012.1 := by
          rw [hpSet]; change insert μ ({0, 2} : Finset (Fin 4)) ≠ {0, 1, 2}
          clear * - hμ1; fin_cases μ <;> first | exact absurd rfl hμ1 | decide
        rw [dif_pos hμ, hOtherZero μ hμ hNe, mul_zero]
      · rw [dif_neg hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hpSet : p.1.1.1 = {1, 2} := by rw [hDirSet, hd]; rfl
    rw [hd, if_neg (by decide), if_neg (by decide), if_pos rfl, sub_self, zero_add]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · have h0 : (0 : Fin 4) ∉ p.1.1.1 := by rw [hpSet]; decide
      have hIns : insert (0 : Fin 4) p.1.1.1 = dir012.1 := by rw [hpSet]
      rw [dif_pos h0, hTerm 0 h0 hIns, hIns]
      have hS : orientSign 0 dir012.1 = 1 := by decide
      rw [hS, Int.cast_one, one_mul]
    · intro μ _ hμ0
      by_cases hμ : μ ∉ p.1.1.1
      · have hNe : insert μ p.1.1.1 ≠ dir012.1 := by
          rw [hpSet]; change insert μ ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 2}
          clear * - hμ0; fin_cases μ <;> first | exact absurd rfl hμ0 | decide
        rw [dif_pos hμ, hOtherZero μ hμ hNe, mul_zero]
      · rw [dif_neg hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hne1, if_neg hne2, if_neg hne3, sub_self, add_zero]
    have h3Mem : (3 : Fin 4) ∈ p.1.1.1 := by
      rw [hDirSet]
      rcases hEqD : d with ⟨⟨a, b⟩, hab⟩
      rw [hEqD] at hne1 hne2 hne3
      change (3 : Fin 4) ∈ ({a, b} : Finset (Fin 4))
      clear * - hab hne1 hne2 hne3
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact absurd (Subtype.ext rfl) hne1 |
          exact absurd (Subtype.ext rfl) hne2 | exact absurd (Subtype.ext rfl) hne3 | decide
    symm; refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∉ p.1.1.1
    · have hNe : insert μ p.1.1.1 ≠ dir012.1 := fun h => by
        have h3In : (3 : Fin 4) ∈ dir012.1 := h ▸ Finset.mem_insert_of_mem h3Mem
        exact absurd h3In (by decide)
      rw [dif_pos hμ, hOtherZero μ hμ hNe, mul_zero]
    · rw [dif_neg hμ]

end BoxMatching

/-! ### 3. Infinite-Volume Longitudinal, Transverse & Universal Bounds (`β ≥ 170`) -/

section InfiniteVolumeBounds

/-- **Infinite-Volume Longitudinal Lower Bound (`β ≥ 170`, infinite volume taken FIRST):**
For every `β ≥ 170` and every finitely supported `a : SiteZ4 →₀ ℝ`,
`(3 / (4 * β)) * ‖d₁ a‖₂² ≤ u1BulkFieldQuad β (d1Z4_dir0 a)`. -/
theorem u1BulkFieldQuad_d1_dir0_ge {β : ℝ} (hβ : 170 ≤ β) (a : SiteZ4 →₀ ℝ) :
    (3 / (4 * β)) * l2Sq2Form (d1Z4_dir0 a) ≤ u1BulkFieldQuad β (d1Z4_dir0 a) := by
  have hβ1 : 1 ≤ β := by linarith
  have hβPos : 0 < β := by linarith
  have hCondLe : condVarExpectBound β ≤ 1 / (4 * β) := by
    have h := beta_mul_condVarExpectBound_le_quarter hβ
    rw [le_div_iff₀ (by positivity : 0 < 4 * β)]; linarith
  obtain ⟨N₀, hN₀⟩ := restrict_d1Z4_dir0_eq_bd1 a
  refine ge_of_tendsto (tendsto_boxFieldQuadExpect_centeredBox hβPos (d1Z4_dir0 a)) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  obtain ⟨hIn, A, hEq⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have : ∀ ν, NeZero (centeredBoxL n ν) := fun _ => ⟨by simp [centeredBoxL, isoL]⟩
  have hLow := boxFieldQuadExpect_ge_long_sub_condVar (centeredBoxL n) hβ1
    (restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d1Z4_dir0 a))
  have hLong : boxLongProj (centeredBoxL n)
      (restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d1Z4_dir0 a)) =
      restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d1Z4_dir0 a) := by
    rw [hEq, boxLongProj_bd1]
  rw [hLong, bDot_restrict2FormToBox_eq (centeredBoxLo n) (centeredBoxL n) _ hIn] at hLow
  have hCoeff : 3 / (4 * β) ≤ 1 / β - condVarExpectBound β := by
    have hDiff : 1 / β - 1 / (4 * β) = 3 / (4 * β) := by field_simp [hβPos.ne']; ring
    linarith
  have hMul := mul_le_mul_of_nonneg_right hCoeff (l2Sq2Form_nonneg (d1Z4_dir0 a))
  linarith

/-- **Infinite-Volume Transverse Upper Bound (`β ≥ 170`, infinite volume taken FIRST):**
For every `β ≥ 170` and every finitely supported `ω : SiteZ4 →₀ ℝ`,
`u1BulkFieldQuad β (d2AdjZ4_012 ω) ≤ 2 * sharpMonopoleCoeff β * ‖d₂* ω‖₂²`. -/
theorem u1BulkFieldQuad_d2Adj_012_le {β : ℝ} (hβ : 170 ≤ β) (ω : SiteZ4 →₀ ℝ) :
    u1BulkFieldQuad β (d2AdjZ4_012 ω) ≤
      2 * sharpMonopoleCoeff β * l2Sq2Form (d2AdjZ4_012 ω) := by
  have hβPos : 0 < β := by linarith
  obtain ⟨N₀, hN₀⟩ := restrict_d2AdjZ4_012_eq_bdAdj2 ω
  refine le_of_tendsto (tendsto_boxFieldQuadExpect_centeredBox hβPos (d2AdjZ4_012 ω)) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  obtain ⟨hIn, Ω, hEq⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hN2 : 2 ≤ 2 * n + 1 := by have : 1 ≤ n := (le_max_right _ _).trans hn; omega
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have : ∀ ν, NeZero (centeredBoxL n ν) := fun _ => ⟨by simp [centeredBoxL, isoL]⟩
  change boxFieldQuadExpect (isoL (2 * n + 1)) β
      (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) (d2AdjZ4_012 ω)) ≤ _
  have hUp := boxFieldQuadExpect_le_sharp hN2 hβ
    (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) (d2AdjZ4_012 ω))
  have hLong : boxLongProj (isoL (2 * n + 1))
      (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) (d2AdjZ4_012 ω)) = 0 := by
    change boxLongProj (centeredBoxL n) (restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d2AdjZ4_012 ω)) = 0
    rw [hEq, boxLongProj_bdAdj2]
  have hTrans : boxTransverseProj (isoL (2 * n + 1))
      (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) (d2AdjZ4_012 ω)) =
      restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) (d2AdjZ4_012 ω) := by
    change boxTransverseProj (centeredBoxL n) (restrict2FormToBox (centeredBoxLo n) (centeredBoxL n) (d2AdjZ4_012 ω)) = _
    rw [hEq, boxTransverseProj_bdAdj2, ← hEq]; rfl
  rw [hLong, hTrans, show bDot ℝ (0 : BCochain ℝ (isoL (2 * n + 1)) 2) 0 = 0 by simp [bDot],
    mul_zero, zero_add, bDot_restrict2FormToBox_eq (centeredBoxLo n) (isoL (2 * n + 1)) _ hIn] at hUp
  exact hUp

/-- **Infinite-Volume Universal `L²` Upper Bound (`β ≥ 170`):**
For every `β ≥ 170` and every `f : PlaqZ4 →₀ ℝ`, `u1BulkFieldQuad β f ≤ (1 / β) * ‖f‖₂²`. -/
theorem u1BulkFieldQuad_le_inv_beta {β : ℝ} (hβ : 170 ≤ β) (f : PlaqZ4 →₀ ℝ) :
    u1BulkFieldQuad β f ≤ (1 / β) * l2Sq2Form f := by
  have hβPos : 0 < β := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_margin_centeredBox_plaq f
  refine le_of_tendsto (tendsto_boxFieldQuadExpect_centeredBox hβPos f) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hIn := hN₀ n ((le_max_left _ _).trans hn)
  have hN2 : 2 ≤ 2 * n + 1 := by have : 1 ≤ n := (le_max_right _ _).trans hn; omega
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have : ∀ ν, NeZero (centeredBoxL n ν) := fun _ => ⟨by simp [centeredBoxL, isoL]⟩
  change boxFieldQuadExpect (isoL (2 * n + 1)) β
      (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) f) ≤ _
  have hUp := boxFieldQuadExpect_le_inv_beta hN2 hβ
    (restrict2FormToBox (centeredBoxLo n) (isoL (2 * n + 1)) f)
  rwa [bDot_restrict2FormToBox_eq (centeredBoxLo n) (isoL (2 * n + 1)) _ hIn] at hUp

/-- **Strict Positivity of Diagonal Field-Strength Variance (`∀ β ≥ 170`, `∀ p : PlaqZ4`):**
`0 < u1BulkFieldCorr β p p`. -/
theorem u1BulkFieldCorr_diag_pos {β : ℝ} (hβ : 170 ≤ β) (p : PlaqZ4) :
    0 < u1BulkFieldCorr β p p := by
  have hβPos : 0 < β := by linarith
  have hNonneg : 0 ≤ u1BulkFieldCorr β p p := by
    have := u1BulkFieldQuad_nonneg hβPos (Finsupp.single p 1)
    rwa [u1BulkFieldQuad_single, one_pow, one_mul] at this
  refine lt_of_le_of_ne hNonneg fun hZero => ?_
  have hAllZero : ∀ r s : PlaqZ4, u1BulkFieldCorr β r s = 0 := fun r s => by
    have hCS := abs_u1BulkFieldCorr_le_sqrt_mul hβPos r s
    rw [u1BulkFieldCorr_diag_eq hβPos r p, u1BulkFieldCorr_diag_eq hβPos s p, ← hZero,
      mul_zero, Real.sqrt_zero] at hCS
    exact abs_nonpos_iff.mp hCS
  let a : SiteZ4 →₀ ℝ := Finsupp.single 0 1
  have hQuad0 : u1BulkFieldQuad β (d1Z4_dir0 a) = 0 := by
    unfold u1BulkFieldQuad Finsupp.sum
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by dsimp only; rw [hAllZero r s, mul_zero]
  have hLow := u1BulkFieldQuad_d1_dir0_ge hβ a
  rw [hQuad0] at hLow
  have hNormPos : 0 < l2Sq2Form (d1Z4_dir0 a) := by
    rw [l2Sq2Form_d1Z4_dir0]
    have hTerm : (1 : ℝ) ≤ l2SqSite (diffSiteZ4 1 a) := by
      have hMem : (0 : SiteZ4) ∈ (diffSiteZ4 1 a).support := by
        rw [Finsupp.mem_support_iff, diffSiteZ4_apply]
        have hNe : (0 : SiteZ4) ≠ stepZ4 0 1 := (stepZ4_ne_self 0 1).symm
        simp [a, hNe]
      have h1 : (diffSiteZ4 1 a 0) ^ 2 ≤ l2SqSite (diffSiteZ4 1 a) :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) hMem
      have hVal : diffSiteZ4 1 a 0 = 1 := by
        rw [diffSiteZ4_apply]; simp [a, (stepZ4_ne_self 0 1).symm]
      rw [hVal, one_pow] at h1; exact h1
    linarith [l2SqSite_nonneg (diffSiteZ4 2 a), l2SqSite_nonneg (diffSiteZ4 3 a)]
  have hPos : 0 < (3 / (4 * β)) * l2Sq2Form (d1Z4_dir0 a) := mul_pos (by positivity) hNormPos
  linarith

end InfiniteVolumeBounds

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
