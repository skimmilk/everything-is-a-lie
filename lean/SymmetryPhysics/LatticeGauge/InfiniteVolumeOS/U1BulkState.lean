/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1LocalAlgebra

/-!
# Infinite-Volume Free-BC State for 4D Compact `U(1)` Villain LGT (`∀ β > 0`)

Constructs the unconditional, exhaustion-independent, `ℤ⁴`-translation-invariant, coupling-`β`-
monotone, normalized positive linear state `u1BulkState β : U1LocalObs →ₗ[ℂ] ℂ` on the full
local gauge-invariant Wilson-loop `*`-algebra `U1LocalObs` for 4D compact `U(1)` Villain lattice
gauge theory for **EVERY `β > 0`**:

1. **General-Current Box Monotonicity (`u1CurrentBoxExpect_mono_box`):**
   Extends Ginibre `G₂` box-volume monotonicity from `(0, 3)`-plane rectangles to EVERY finite
   1-current `J : CurrentZ4`, together with exact reality (`boxVillainWilsonExpect_im_eq_zero`),
   Ginibre `G₁` positivity `0 ≤ ⟨W_J⟩ ≤ 1`, charge-conjugation invariance `⟨W_{-J}⟩ = ⟨W_J⟩`, and
   exact coupling `β`-monotonicity (`u1CurrentBoxExpect_mono_beta`).
2. **Unconditional Bulk Limit & State Axioms (`u1BulkWilson`, `u1BulkState`):**
   For every `β > 0`: convergence along centered cubes `[-n, n]⁴`, exhaustion independence along
   ANY `IsExhaustionU1`, full `ℤ⁴` translation invariance, coupling monotonicity in `β > 0`,
   normalization `u1BulkState β 1 = 1`, Hermiticity `u1BulkState β (F^*) = conj(u1BulkState β F)`,
   and state positivity `0 ≤ (u1BulkState β (F^* * F)).re`, `(u1BulkState β (F^* * F)).im = 0`.
3. **Agreement with Rectangular Bulk Wilson Loops (`u1BulkWilson_rect_eq_u1VillainBulkWilson`):**
   Proves exact equality `u1BulkWilson β (rectCurrentZ4 v₀ q R T) = u1VillainBulkWilson β v₀ q R T`
   for every `β > 0`, `v₀ ∈ ℤ⁴`, `q : ℤ`, and `1 ≤ R, T`.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

/-! ### 1. Box Containment, Embedding & Exact Finite-Box Properties -/

section BoxEmbedding

/-- Link `e = (μ, v)` lies inside the free-boundary 4D cubical box `[lo, lo + L)`. -/
def LinkInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) : Prop :=
  ∀ ρ : Fin 4, lo ρ ≤ e.2 ρ ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) < lo ρ + (L ρ : ℤ)

instance instDecidableLinkInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) :
    Decidable (LinkInBoxU1 lo L e) := Fintype.decidableForallFintype

/-- Finitely supported 1-current `J` is supported inside the box `[lo, lo + L)`. -/
def CurrentInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) : Prop :=
  ∀ e ∈ J.support, LinkInBoxU1 lo L e

instance instDecidableCurrentInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) :
    Decidable (CurrentInBoxU1 lo L J) := Finset.decidableDforallFinset

lemma linkInBoxU1_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂)
    {e : LinkZ4} (he : LinkInBoxU1 lo₁ L₁ e) : LinkInBoxU1 lo₂ L₂ e := fun ρ => by
  have h1 := h12 ρ; have h2 := he ρ; omega

lemma currentInBoxU1_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂)
    {J : CurrentZ4} (hJ : CurrentInBoxU1 lo₁ L₁ J) : CurrentInBoxU1 lo₂ L₂ J :=
  fun e he => linkInBoxU1_mono h12 (hJ e he)

/-- Ambient `ℤ⁴` link associated to a box 1-cell `c : BoxCell L 1` in `[lo, lo + L)`. -/
def embedBoxCell1 (lo : SiteZ4) {L : Fin 4 → ℕ} (c : BoxCell L 1) : LinkZ4 :=
  (dir1Equiv.symm c.1.1, fun ρ => lo ρ + (c.1.2 ρ).val)

lemma dir1Equiv_symm_mem (d : Dir 1) : dir1Equiv.symm d ∈ d.1 := by
  have hEq : dir1 (dir1Equiv.symm d) = d := dir1Equiv.apply_symm_apply d
  have hSet : ({dir1Equiv.symm d} : Finset (Fin 4)) = d.1 := congrArg Subtype.val hEq
  rw [← hSet]; exact Finset.mem_singleton_self _

lemma embedBoxCell1_injective (lo : SiteZ4) {L : Fin 4 → ℕ} :
    Function.Injective (embedBoxCell1 lo (L := L)) := fun c₁ c₂ hEq => by
  have hDir : c₁.1.1 = c₂.1.1 := dir1Equiv.symm.injective (congrArg Prod.fst hEq)
  refine boxCell_ext (congrArg Subtype.val hDir) fun ρ => ?_
  have hv := congrFun (congrArg Prod.snd hEq) ρ
  dsimp only [embedBoxCell1] at hv; omega

lemma embedBoxCell1_mem_linkInBoxU1 (lo : SiteZ4) {L : Fin 4 → ℕ} (c : BoxCell L 1) :
    LinkInBoxU1 lo L (embedBoxCell1 lo c) := fun ρ => by
  dsimp only [embedBoxCell1]
  have hLt := (c.1.2 ρ).isLt
  split_ifs with hρ
  · subst hρ; have hB := c.2 _ (dir1Equiv_symm_mem c.1.1); omega
  · omega

lemma embedBoxCell1_embBoxCellShift {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (c : BoxCell L₁ 1) :
    let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
    have hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ := fun μ => by have := h12 μ; dsimp only [s]; omega
    embedBoxCell1 lo₂ (embBoxCellShift s hs c) = embedBoxCell1 lo₁ c := by
  intro s hs
  refine Prod.ext rfl (funext fun ρ => ?_)
  dsimp only [embedBoxCell1, embBoxCellShift, s]
  have h := h12 ρ; omega

lemma embedBoxCell1_not_linkInBox_of_not_range {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) {c₂ : BoxCell L₂ 1} :
    let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
    have hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ := fun μ => by have := h12 μ; dsimp only [s]; omega
    c₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) →
      ¬ LinkInBoxU1 lo₁ L₁ (embedBoxCell1 lo₂ c₂) := by
  intro s hs hNot hIn
  apply hNot
  have hLt : ∀ ρ : Fin 4, (c₂.1.2 ρ).val - s ρ < L₁ ρ := fun ρ => by
    have h1 := h12 ρ; have h2 := hIn ρ; dsimp only [embedBoxCell1, s] at h2 ⊢
    split_ifs at h2 <;> omega
  have hB : ∀ μ ∈ c₂.1.1.1, (c₂.1.2 μ).val - s μ + 1 < L₁ μ := fun μ hμ => by
    have hDir : μ = dir1Equiv.symm c₂.1.1 := by
      have hEq : dir1 (dir1Equiv.symm c₂.1.1) = c₂.1.1 := dir1Equiv.apply_symm_apply c₂.1.1
      have hSet : ({dir1Equiv.symm c₂.1.1} : Finset (Fin 4)) = c₂.1.1.1 := congrArg Subtype.val hEq
      rw [← hSet] at hμ; exact Finset.mem_singleton.mp hμ
    subst hDir
    have h1 := h12 (dir1Equiv.symm c₂.1.1); have h2 := hIn (dir1Equiv.symm c₂.1.1)
    dsimp only [embedBoxCell1, s, ↓reduceIte] at h2 ⊢; omega
  refine ⟨⟨(c₂.1.1, fun ρ => ⟨(c₂.1.2 ρ).val - s ρ, hLt ρ⟩), hB⟩, ?_⟩
  refine boxCell_ext rfl fun ρ => ?_
  have h1 := h12 ρ; have h2 := hIn ρ; dsimp only [embedBoxCell1, embBoxCellShift, s] at h2 ⊢; omega

/-- Restrict an ambient `CurrentZ4` to a box 1-cochain on `[lo, lo + L)`. -/
def restrictCurrentToBox (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) : BCochain ℤ L 1 :=
  fun c => J (embedBoxCell1 lo c)

/-- Every finite current `J` is contained in some finite box `[lo, lo + L)`. -/
lemma exists_box_containing_current (J : CurrentZ4) :
    ∃ (lo : SiteZ4) (L : Fin 4 → ℕ), CurrentInBoxU1 lo L J := by
  let M : ℕ := J.support.sup fun e => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-e.2 ρ).toNat (e.2 ρ + 2).toNat
  refine ⟨centeredBoxLo (M + 1), centeredBoxL (M + 1), fun e he ρ => ?_⟩
  have h1 : max (-e.2 ρ).toNat (e.2 ρ + 2).toNat ≤ M :=
    (Finset.le_sup (f := fun σ : Fin 4 => max (-e.2 σ).toNat (e.2 σ + 2).toNat) (Finset.mem_univ ρ)).trans
      (Finset.le_sup (f := fun f : LinkZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
        max (-f.2 σ).toNat (f.2 σ + 2).toNat) he)
  simp only [centeredBoxLo, centeredBoxL, isoL]
  split_ifs <;> omega

lemma villainWeightU1_neg (β : ℝ) (φ : U1) : villainWeightU1 β (-φ) = villainWeightU1 β φ := by
  induction φ using QuotientAddGroup.induction_on with | H t =>
  change villainWeightU1 β ((-t : ℝ) : U1) = villainWeightU1 β (t : U1)
  rw [villainWeightU1_coe, villainWeightU1_coe, villainWeight_neg]

lemma boxPlaqAngle_neg (L : Fin 4 → ℕ) (A : BoxConfig4D L) (p : BoxCell L 2) :
    boxPlaqAngle L (-A) p = -boxPlaqAngle L A p := by
  unfold boxPlaqAngle; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs
  · simp [sub_eq_add_neg, smul_add, add_comm]
  · simp

lemma boxVillainWeight_neg (L : Fin 4 → ℕ) (β : ℝ) (A : BoxConfig4D L) :
    boxVillainWeight L β (-A) = boxVillainWeight L β A := by
  unfold boxVillainWeight
  exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_neg, villainWeightU1_neg]

lemma boxWilsonLoop_neg_config (L : Fin 4 → ℕ) (q : ℤ) (J : BCochain ℤ L 1) (A : BoxConfig4D L) :
    boxWilsonLoop L q J (-A) = starRingEnd ℂ (boxWilsonLoop L q J A) := by
  unfold boxWilsonLoop; rw [map_prod]
  exact Finset.prod_congr rfl fun e _ => by
    simp only [Pi.neg_apply, u1Char_neg, ← star_u1Char, Complex.star_def]

lemma measurePreserving_neg_box (L : Fin 4 → ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (BoxConfig4D L)) (μBox4D L) (μBox4D L) := by
  unfold μBox4D
  have : ∀ _ : BoxCell L 1, SigmaFinite u1HaarMeasure := fun _ => inferInstance
  exact MeasureTheory.measurePreserving_pi (fun _ : BoxCell L 1 => u1HaarMeasure)
    (fun _ : BoxCell L 1 => u1HaarMeasure) (fun _ => measurePreserving_neg_u1)

/-- Exact reality of every finite-box `U(1)` Villain Wilson-loop expectation (`im = 0`). -/
theorem boxVillainWilsonExpect_im_eq_zero (L : Fin 4 → ℕ) (β : ℝ) (q : ℤ) (J : BCochain ℤ L 1) :
    (boxVillainWilsonExpect L β q J).im = 0 := by
  unfold boxVillainWilsonExpect
  rw [Complex.div_ofReal_im]
  have hConj : starRingEnd ℂ (∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)) =
      ∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L) := by
    rw [← integral_conj]
    have hMP := (measurePreserving_neg_box L).integral_comp'
      (g := fun A : BoxConfig4D L => boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ))
    rw [← hMP]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    change starRingEnd ℂ (boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)) =
      boxWilsonLoop L q J (-A) * (boxVillainWeight L β (-A) : ℂ)
    simp only [map_mul, Complex.conj_ofReal, boxWilsonLoop_neg_config, boxVillainWeight_neg]
  have hIm := congrArg Complex.im hConj
  simp only [Complex.conj_im] at hIm
  have h0 : (∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).im = 0 := by linarith
  rw [h0, zero_div]

theorem boxVillainWilsonExpect_eq_ofReal (L : Fin 4 → ℕ) (β : ℝ) (q : ℤ) (J : BCochain ℤ L 1) :
    boxVillainWilsonExpect L β q J = ((boxVillainWilsonExpect L β q J).re : ℂ) :=
  Complex.ext rfl (boxVillainWilsonExpect_im_eq_zero L β q J)

/-- Universal finite-box bounds `0 ≤ Re⟨W_{q, J}⟩ ≤ 1` for EVERY box `Λ_L`, `β > 0`, `q`, `J`
(nonnegativity via Ginibre `G₁`). -/
theorem boxVillainWilsonExpect_re_bounds (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (J : BCochain ℤ L 1) :
    0 ≤ (boxVillainWilsonExpect L β q J).re ∧ (boxVillainWilsonExpect L β q J).re ≤ 1 := by
  rw [← boxVillainSubsetExpectRe_univ L hβ q J]
  unfold boxVillainSubsetExpectRe
  have hZpos : 0 < boxVillainSubsetZ L Finset.univ β := boxVillainSubsetZ_pos L Finset.univ hβ
  have hWpos : IsPosCos (boxVillainSubsetWeight L Finset.univ β) := by
    refine isPosCos_finset_prod Finset.univ (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom, linearU1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      isPosCos_villainWeightU1_linear hβ (plaqInc L p)
  refine ⟨div_nonneg (ginibre_G1 (isPosCos_u1TorusCos (fun e => q * J e)) hWpos) hZpos.le, ?_⟩
  rw [div_le_one hZpos]; unfold boxVillainSubsetZ
  exact integral_mono
    (((continuous_u1TorusCos _).mul (continuous_boxVillainSubsetWeight L Finset.univ hβ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_boxVillainSubsetWeight L Finset.univ hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun A => mul_le_of_le_one_left (boxVillainSubsetWeight_pos L Finset.univ hβ A).le
      ((le_abs_self _).trans (abs_u1TorusCos_le_one _ A))

/-- Real part of the finite-box `U(1)` Villain expectation of an arbitrary finite 1-current `J`. -/
def u1CurrentBoxExpect (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) (β : ℝ) : ℝ :=
  if CurrentInBoxU1 lo L J then
    (boxVillainWilsonExpect L β 1 (restrictCurrentToBox lo L J)).re
  else 0

lemma u1CurrentBoxExpect_bounds (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) {β : ℝ} (hβ : 0 < β) :
    0 ≤ u1CurrentBoxExpect lo L J β ∧ u1CurrentBoxExpect lo L J β ≤ 1 := by
  unfold u1CurrentBoxExpect; split_ifs
  · exact boxVillainWilsonExpect_re_bounds L hβ 1 _
  · exact ⟨le_rfl, zero_le_one⟩

lemma u1CurrentBoxExpect_mono_beta (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    u1CurrentBoxExpect lo L J β₁ ≤ u1CurrentBoxExpect lo L J β₂ := by
  unfold u1CurrentBoxExpect; split_ifs
  · exact boxVillainWilsonExpect_mono_beta L hβ₁ hLe 1 _
  · exact le_rfl

lemma u1CurrentBoxExpect_zero (lo : SiteZ4) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo L 0 β = 1 := by
  have hIn : CurrentInBoxU1 lo L 0 := fun e he => by simp at he
  unfold u1CurrentBoxExpect; rw [if_pos hIn, ← boxVillainSubsetExpectRe_univ L hβ 1 _]
  unfold boxVillainSubsetExpectRe
  have hCos : (fun A : BoxConfig4D L => u1TorusCos (fun e => 1 * restrictCurrentToBox lo L 0 e) A) =
      fun _ => 1 := funext fun A => by
    change u1TorusCos 0 A = 1; exact u1TorusCos_zero A
  simp_rw [hCos, one_mul]
  exact div_self (boxVillainSubsetZ_pos L Finset.univ hβ).ne'

lemma u1CurrentBoxExpect_neg (lo : SiteZ4) (L : Fin 4 → ℕ) (J : CurrentZ4) {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo L (-J) β = u1CurrentBoxExpect lo L J β := by
  have hIff : CurrentInBoxU1 lo L (-J) ↔ CurrentInBoxU1 lo L J := by
    simp [CurrentInBoxU1]
  unfold u1CurrentBoxExpect
  by_cases hIn : CurrentInBoxU1 lo L J
  · rw [if_pos (hIff.mpr hIn), if_pos hIn,
      ← boxVillainSubsetExpectRe_univ L hβ 1 _, ← boxVillainSubsetExpectRe_univ L hβ 1 _]
    unfold boxVillainSubsetExpectRe
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_); dsimp only; congr 1
    have hNeg : ∀ θ : U1Torus (BoxCell L 1),
        u1TorusCos (fun e => 1 * restrictCurrentToBox lo L (-J) e) θ =
        u1TorusCos (fun e => 1 * restrictCurrentToBox lo L J e) θ := fun θ => by
      unfold u1TorusCos u1TorusChar
      have hProd : (∏ e : BoxCell L 1, u1Char (1 * restrictCurrentToBox lo L (-J) e) (θ e)) =
          starRingEnd ℂ (∏ e : BoxCell L 1, u1Char (1 * restrictCurrentToBox lo L J e) (θ e)) := by
        rw [map_prod]; refine Finset.prod_congr rfl fun e _ => ?_
        simp only [restrictCurrentToBox, Finsupp.neg_apply, mul_neg, ← star_u1Char, Complex.star_def]
      rw [hProd, Complex.conj_re]
    exact hNeg A
  · rw [if_neg (mt hIff.mp hIn), if_neg hIn]

lemma u1CurrentBoxExpect_translate (lo : SiteZ4) (L : Fin 4 → ℕ) (w : SiteZ4) (J : CurrentZ4) (β : ℝ) :
    u1CurrentBoxExpect (shiftSite w lo) L (transCurrentRaw w J) β =
      u1CurrentBoxExpect lo L J β := by
  have hInIff : CurrentInBoxU1 (shiftSite w lo) L (transCurrentRaw w J) ↔ CurrentInBoxU1 lo L J := by
    constructor
    · intro h e he
      have hMem : transLinkZ4Equiv w e ∈ (transCurrentRaw w J).support := by
        rw [Finsupp.mem_support_iff, transCurrentRaw_apply, Equiv.symm_apply_apply]
        exact Finsupp.mem_support_iff.mp he
      have hB := h _ hMem
      intro ρ; have := hB ρ; simp only [transLinkZ4Equiv_apply, transSiteZ4, shiftSite] at this; omega
    · intro h e he
      have hMem : (transLinkZ4Equiv w).symm e ∈ J.support := by
        rw [Finsupp.mem_support_iff] at he ⊢; rwa [transCurrentRaw_apply] at he
      have hB := h _ hMem
      intro ρ; have := hB ρ
      simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply, shiftSite] at this ⊢
      omega
  have hRest : restrictCurrentToBox (shiftSite w lo) L (transCurrentRaw w J) = restrictCurrentToBox lo L J := by
    funext c; unfold restrictCurrentToBox; rw [transCurrentRaw_apply]; congr 1
    refine Prod.ext rfl (funext fun ρ => ?_)
    simp [embedBoxCell1, transLinkZ4Equiv, transSiteZ4, shiftSite]; ring
  unfold u1CurrentBoxExpect
  by_cases hIn : CurrentInBoxU1 lo L J
  · rw [if_pos (hInIff.mpr hIn), if_pos hIn, hRest]
  · rw [if_neg (mt hInIff.mp hIn), if_neg hIn]

end BoxEmbedding

/-! ### 2. General-Current Ginibre `G₂` Box-Volume Monotonicity -/

section VolumeMonotonicity

private lemma integral_restrict_emb {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ)
    (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ) (F : BoxConfig4D L₁ → ℝ) (hF : Continuous F) :
    ∫ A : BoxConfig4D L₂, F (fun e => A (embBoxCellShift s hs e)) ∂(μBox4D L₂) =
      ∫ A₁ : BoxConfig4D L₁, F A₁ ∂(μBox4D L₁) := by
  let p : BoxCell L₂ 1 → Prop := fun e => e ∈ Set.range (embBoxCellShift s hs (k := 1))
  let _ : DecidablePred p := Classical.decPred p
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => U1) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => u1HaarMeasure) p
  let e1 : BoxCell L₁ 1 ≃ Subtype p := Equiv.ofInjective _ (embBoxCellShift_injective s hs (k := 1))
  let eqv1 : BoxConfig4D L₁ ≃ᵐ (Subtype p → U1) := MeasurableEquiv.piCongrLeft (fun _ => U1) e1
  have hmp1 : MeasurePreserving eqv1 (μBox4D L₁)
      (@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) := by
    convert measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) e1 using 1
    · rfl
    · congr 1; exact Subsingleton.elim _ _
  let G : (Subtype p → U1) → ℝ := fun u => F (fun e => u (e1 e))
  have hContG : Continuous G := hF.comp (continuous_pi fun e => continuous_apply (e1 e))
  have h1 := (hmp.symm.integral_comp' (g := fun A => G (eqv A).1)).symm
  have h2 : ∫ z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1), G (eqv (eqv.symm z)).1
      ∂((@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure).prod
        (Measure.pi fun _ : { e : BoxCell L₂ 1 // ¬ p e } => u1HaarMeasure)) =
      ∫ u : Subtype p → U1, G u ∂(@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) := by
    simp_rw [eqv.apply_symm_apply]
    rw [integral_prod (fun z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1) => G z.1)
      ((hContG.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const, probReal_univ, one_smul]
  have h3 : ∫ u : Subtype p → U1, G u ∂(@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) =
      ∫ A₁ : BoxConfig4D L₁, F A₁ ∂(μBox4D L₁) := by
    rw [← hmp1.integral_comp' (g := G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A₁ => ?_)
    dsimp only [G, eqv1, MeasurableEquiv.piCongrLeft]; congr 1; ext e
    simp [Equiv.piCongrLeft]
  exact h1.trans (h2.trans h3)

/-- **General-Current Ginibre-`G₂` Box-Volume Monotonicity (`∀ β > 0`):**
For EVERY finite 1-current `J : CurrentZ4` supported in `[lo₁, lo₁ + L₁) ⊆ [lo₂, lo₂ + L₂)`,
`u1CurrentBoxExpect lo₁ L₁ J β ≤ u1CurrentBoxExpect lo₂ L₂ J β`. -/
theorem u1CurrentBoxExpect_mono_box {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) {J : CurrentZ4} (hIn1 : CurrentInBoxU1 lo₁ L₁ J)
    {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo₁ L₁ J β ≤ u1CurrentBoxExpect lo₂ L₂ J β := by
  have hIn2 : CurrentInBoxU1 lo₂ L₂ J := currentInBoxU1_mono h12 hIn1
  let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
  have hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ := fun μ => by have := h12 μ; dsimp only [s]; omega
  let J₁ := restrictCurrentToBox lo₁ L₁ J
  let J₂ := restrictCurrentToBox lo₂ L₂ J
  have hJemb : ∀ c₁ : BoxCell L₁ 1, J₂ (embBoxCellShift s hs c₁) = J₁ c₁ := fun c₁ => by
    dsimp only [J₁, J₂, restrictCurrentToBox]; rw [embedBoxCell1_embBoxCellShift h12]
  have hJout : ∀ c₂ : BoxCell L₂ 1, c₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) → J₂ c₂ = 0 :=
    fun c₂ hOut => by
      dsimp only [J₂, restrictCurrentToBox]
      by_contra hne
      exact embedBoxCell1_not_linkInBox_of_not_range h12 hOut (hIn1 _ (Finsupp.mem_support_iff.mpr hne))
  let P₁ : Finset (BoxCell L₂ 2) := Finset.univ.image (embBoxCellShift s hs (k := 2))
  have hCosEq : ∀ A : BoxConfig4D L₂, u1TorusCos (fun e => 1 * J₂ e) A =
      u1TorusCos (fun e₁ => 1 * J₁ e₁) (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold u1TorusCos u1TorusChar; congr 1
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (embBoxCellShift s hs (k := 1))))
      (fun e₂ _ hNot => by
        have hOut : e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) := fun ⟨e₁, he⟩ =>
          hNot (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he⟩)
        dsimp only; rw [hJout e₂ hOut, mul_zero, u1Char_zero_charge]),
      Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun e₁ _ => by dsimp only; rw [hJemb e₁]
  have hWtEq : ∀ A : BoxConfig4D L₂, boxVillainSubsetWeight L₂ P₁ β A =
      boxVillainSubsetWeight L₁ Finset.univ β (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold boxVillainSubsetWeight
    rw [Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_embBoxCellShift]
  have hSubEq : boxVillainSubsetExpectRe L₂ P₁ β 1 J₂ = (boxVillainWilsonExpect L₁ β 1 J₁).re := by
    rw [← boxVillainSubsetExpectRe_univ L₁ hβ 1 J₁]
    unfold boxVillainSubsetExpectRe boxVillainSubsetZ
    simp_rw [hCosEq, hWtEq]
    rw [integral_restrict_emb s hs
        (fun A₁ => u1TorusCos (fun e₁ => 1 * J₁ e₁) A₁ * boxVillainSubsetWeight L₁ Finset.univ β A₁)
        ((continuous_u1TorusCos _).mul (continuous_boxVillainSubsetWeight L₁ Finset.univ hβ)),
      integral_restrict_emb s hs (boxVillainSubsetWeight L₁ Finset.univ β)
        (continuous_boxVillainSubsetWeight L₁ Finset.univ hβ)]
  unfold u1CurrentBoxExpect
  rw [if_pos hIn1, if_pos hIn2, ← hSubEq, ← boxVillainSubsetExpectRe_univ L₂ hβ 1 J₂]
  exact boxVillainSubsetExpectRe_mono L₂ (Finset.subset_univ P₁) hβ 1 J₂

end VolumeMonotonicity

/-! ### 3. Unconditional Infinite-Volume Free-BC State `u1BulkState β` (`∀ β > 0`) -/

section BulkState

/-- Infinite-volume free-BC 4D compact `U(1)` Villain Wilson-loop expectation for an arbitrary
closed integer 1-current `J : ClosedCurrentZ4`. -/
def u1BulkWilson (β : ℝ) (J : ClosedCurrentZ4) : ℝ :=
  limUnder atTop (fun n : ℕ => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β)

theorem tendsto_u1CurrentBoxExpect_centeredBox (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β) atTop
      (nhds (u1BulkWilson β J)) := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox lo₀ L₀)
  let f : ℕ → ℝ := fun k =>
    u1CurrentBoxExpect (centeredBoxLo (k + N₀)) (centeredBoxL (k + N₀)) J.1 β
  have hMono : Monotone f := fun a b hab => by
    have hBox : BoxLeU1 (centeredBoxLo (a + N₀)) (centeredBoxL (a + N₀))
        (centeredBoxLo (b + N₀)) (centeredBoxL (b + N₀)) := fun μ => by
      simp only [centeredBoxLo, centeredBoxL, isoL]; omega
    exact u1CurrentBoxExpect_mono_box hBox (currentInBoxU1_mono (hN₀ (a + N₀) (by omega)) hIn₀) hβ
  have hBdd : BddAbove (Set.range f) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (u1CurrentBoxExpect_bounds _ _ _ hβ).2⟩
  have hLimShift : Tendsto f atTop (nhds (⨆ k, f k)) := tendsto_atTop_ciSup hMono hBdd
  have hLim : Tendsto (fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β)
      atTop (nhds (⨆ k, f k)) := (tendsto_add_atTop_iff_nat N₀).mp hLimShift
  rw [u1BulkWilson, hLim.limUnder_eq]; exact hLim

theorem u1CurrentBoxExpect_le_bulk (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ClosedCurrentZ4)
    (hIn : CurrentInBoxU1 lo L J.1) {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo L J.1 β ≤ u1BulkWilson β J := by
  have hLim := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  have hEv : ∀ᶠ n in atTop, u1CurrentBoxExpect lo L J.1 β ≤
      u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β := by
    filter_upwards [isExhaustionU1_centeredBox lo L] with n hLe
    exact u1CurrentBoxExpect_mono_box hLe hIn hβ
  exact ge_of_tendsto hLim hEv

/-- **Unconditional General-Loop Exhaustion Independence (`∀ β > 0`):**
Along ANY growing finite-box exhaustion `IsExhaustionU1`, `u1CurrentBoxExpect` converges to
`u1BulkWilson β J` for every finite closed 1-current `J`. -/
theorem tendsto_u1CurrentBoxExpect_arbitrary_exhaustion
    (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => u1CurrentBoxExpect (loSeq k) (LSeq k) J.1 β) atTop
      (nhds (u1BulkWilson β J)) := by
  have hLimC := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox lo₀ L₀)
  set n := max N₁ N₀
  have hInN : CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) J.1 :=
    currentInBoxU1_mono (hN₀ n (le_max_right _ _)) hIn₀
  have hCloseN : |u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β - u1BulkWilson β J| < ε := by
    simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx (centeredBoxLo n) (centeredBoxL n))
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 := u1CurrentBoxExpect_mono_box (hK k hk) hInN hβ
  have hLe2 := u1CurrentBoxExpect_le_bulk (loSeq k) (LSeq k) J (currentInBoxU1_mono (hK k hk) hInN) hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem u1BulkWilson_bounds (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    0 ≤ u1BulkWilson β J ∧ u1BulkWilson β J ≤ 1 := by
  have hLim := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  exact ⟨ge_of_tendsto hLim (Eventually.of_forall fun _ => (u1CurrentBoxExpect_bounds _ _ _ hβ).1),
    le_of_tendsto hLim (Eventually.of_forall fun _ => (u1CurrentBoxExpect_bounds _ _ _ hβ).2)⟩

theorem u1BulkWilson_zero {β : ℝ} (hβ : 0 < β) : u1BulkWilson β 0 = 1 := by
  have hLim := tendsto_u1CurrentBoxExpect_centeredBox 0 hβ
  have hEq : (fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (0 : ClosedCurrentZ4).1 β) =
      fun _ => 1 := funext fun n => u1CurrentBoxExpect_zero _ _ hβ
  rw [hEq] at hLim; exact tendsto_nhds_unique hLim tendsto_const_nhds

theorem u1BulkWilson_neg (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    u1BulkWilson β (-J) = u1BulkWilson β J := by
  have h1 := tendsto_u1CurrentBoxExpect_centeredBox (-J) hβ
  have h2 := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  have hEq : (fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (-J).1 β) =
      fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β :=
    funext fun n => u1CurrentBoxExpect_neg _ _ J.1 hβ
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem u1BulkWilson_translate (w : SiteZ4) (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    u1BulkWilson β (translateCurrent w J) = u1BulkWilson β J := by
  have h1 := tendsto_u1CurrentBoxExpect_arbitrary_exhaustion
    (fun n => shiftSite w (centeredBoxLo n)) centeredBoxL
    (isExhaustionU1_shiftedCenteredBox w) (translateCurrent w J) hβ
  have h2 := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  have hEq : (fun n => u1CurrentBoxExpect (shiftSite w (centeredBoxLo n)) (centeredBoxL n)
      (translateCurrent w J).1 β) =
      fun n => u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β :=
    funext fun n => u1CurrentBoxExpect_translate (centeredBoxLo n) (centeredBoxL n) w J.1 β
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem u1BulkWilson_mono_beta (J : ClosedCurrentZ4) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    u1BulkWilson β₁ J ≤ u1BulkWilson β₂ J :=
  le_of_tendsto_of_tendsto (tendsto_u1CurrentBoxExpect_centeredBox J hβ₁)
    (tendsto_u1CurrentBoxExpect_centeredBox J (lt_of_lt_of_le hβ₁ hLe))
    (Eventually.of_forall fun _ => u1CurrentBoxExpect_mono_beta _ _ J.1 hβ₁ hLe)

/-- **Infinite-volume free-BC linear state `u1BulkState β : U1LocalObs →ₗ[ℂ] ℂ`** for 4D compact
`U(1)` Villain lattice gauge theory (`∀ β > 0`). -/
def u1BulkState (β : ℝ) : U1LocalObs →ₗ[ℂ] ℂ where
  toFun F := F.coeff.sum fun J c => c * (u1BulkWilson β J : ℂ)
  map_add' F₁ F₂ := by
    change (F₁ + F₂).coeff.sum _ = F₁.coeff.sum _ + F₂.coeff.sum _
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  map_smul' a F := by
    change (a • F).coeff.sum _ = a * F.coeff.sum _
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      rw [smul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), mul_add, ihx, ihy]
    | single J c =>
      rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), smul_eq_mul, mul_assoc]

@[simp] theorem u1BulkState_wilson (β : ℝ) (J : ClosedCurrentZ4) :
    u1BulkState β (u1WilsonObs J) = (u1BulkWilson β J : ℂ) := by
  change (AddMonoidAlgebra.single J (1 : ℂ)).coeff.sum (fun K c => c * (u1BulkWilson β K : ℂ)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), one_mul]

theorem u1BulkState_one {β : ℝ} (hβ : 0 < β) : u1BulkState β 1 = 1 := by
  rw [← u1WilsonObs_zero, u1BulkState_wilson, u1BulkWilson_zero hβ, Complex.ofReal_one]

theorem u1BulkState_translate {β : ℝ} (hβ : 0 < β) (w : SiteZ4) (F : U1LocalObs) :
    u1BulkState β (u1ObsTranslate w F) = u1BulkState β F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hS : AddMonoidAlgebra.single J c = c • u1WilsonObs J := by
      rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hS, map_smul, map_smul, map_smul, u1ObsTranslate_wilson, u1BulkState_wilson,
      u1BulkState_wilson, u1BulkWilson_translate w J hβ]

theorem u1BulkState_star {β : ℝ} (hβ : 0 < β) (F : U1LocalObs) :
    u1BulkState β (u1ObsStar F) = starRingEnd ℂ (u1BulkState β F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hS : AddMonoidAlgebra.single J c = c • u1WilsonObs J := by
      rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hS, map_smulₛₗ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, u1ObsStar_wilson,
      u1BulkState_wilson, u1BulkState_wilson, u1BulkWilson_neg J hβ, Complex.conj_ofReal]

end BulkState

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
