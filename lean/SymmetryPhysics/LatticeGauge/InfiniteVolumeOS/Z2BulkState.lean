/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2LocalAlgebra
import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4GKSMonotonicity

/-!
# Infinite-Volume Free-BC State for 4D Pure `ℤ₂` Wilson LGT (`∀ β ≥ 0`)

Constructs the unconditional, exhaustion-independent, `ℤ⁴`-translation-invariant, coupling-`β`-
monotone, normalized positive linear state `z2BulkState β : Z2LocalObs →ₗ[ℂ] ℂ` on the full
local gauge-invariant Wilson-loop `*`-algebra `Z2LocalObs` for 4D pure `ℤ₂` Wilson lattice gauge
theory for **EVERY `β ≥ 0`**:

1. **General-Chain GKS-I/II Monotonicity (`z2ChainBoxExpect_mono_box`, `z2ChainBoxExpect_mono_beta`):**
   Uses `gks_first_inequality` and `gks_mono` on arbitrary finite mod-2 1-chains `J : ChainZ2Z4`
   to prove `0 ≤ z2ChainBoxExpect lo L J β ≤ 1`, box-volume monotonicity for every `[lo₁, lo₁ + L₁]
   ⊆ [lo₂, lo₂ + L₂]`, and coupling `β`-monotonicity for all `0 ≤ β₁ ≤ β₂`.
2. **Unconditional Bulk Limit & State Axioms (`z2BulkWilson`, `z2BulkState`, `z2BulkState_pos`):**
   For every `β ≥ 0`: convergence along centered cubes `[-n, n]⁴`, exhaustion independence along
   ANY `IsExhaustionZ4`, full `ℤ⁴` translation invariance, coupling monotonicity in `β ≥ 0`,
   normalization `z2BulkState β 1 = 1`, Hermiticity `z2BulkState β (F^*) = conj(z2BulkState β F)`,
   and state positivity `0 ≤ (z2BulkState β (F^* * F)).re`, `(z2BulkState β (F^* * F)).im = 0`.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2 SymmetryPhysics.LatticeGauge.Z2Deconfinement

noncomputable section

/-! ### 1. Box Containment, Embedding & Finite-Box Expectation for Arbitrary Mod-2 1-Chains -/

section Z2BoxExpect

/-- Link `e = (μ, v)` lies inside the closed 4D integer box `[lo, lo + L]`. -/
def LinkInBoxZ2 (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) : Prop :=
  ∀ ρ : Fin 4, lo ρ ≤ e.2 ρ ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ)

instance instDecLinkInBoxZ2 (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) :
    Decidable (LinkInBoxZ2 lo L e) := Fintype.decidableForallFintype

/-- Finitely supported mod-2 1-chain `J` is supported inside `[lo, lo + L]`. -/
def ChainInBoxZ2 (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4) : Prop :=
  ∀ e ∈ J.support, LinkInBoxZ2 lo L e

instance instDecChainInBoxZ2 (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4) :
    Decidable (ChainInBoxZ2 lo L J) := Finset.decidableDforallFinset

lemma linkInBoxZ2_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    {e : LinkZ4} (he : LinkInBoxZ2 lo₁ L₁ e) : LinkInBoxZ2 lo₂ L₂ e := fun ρ => by
  have h1 := h12 ρ; have h2 := he ρ; omega

lemma chainInBoxZ2_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    {J : ChainZ2Z4} (hJ : ChainInBoxZ2 lo₁ L₁ J) : ChainInBoxZ2 lo₂ L₂ J :=
  fun e he => linkInBoxZ2_mono h12 (hJ e he)

lemma exists_box_containing_chain (J : ChainZ2Z4) :
    ∃ (lo : SiteZ4) (L : Fin 4 → ℕ), ChainInBoxZ2 lo L J := by
  let M : ℕ := J.support.sup fun e => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-e.2 ρ).toNat (e.2 ρ + 1).toNat
  refine ⟨(centeredBox (M + 1)).lo, (centeredBox (M + 1)).L, fun e he ρ => ?_⟩
  have h1 : max (-e.2 ρ).toNat (e.2 ρ + 1).toNat ≤ M :=
    (Finset.le_sup (f := fun σ : Fin 4 => max (-e.2 σ).toNat (e.2 σ + 1).toNat) (Finset.mem_univ ρ)).trans
      (Finset.le_sup (f := fun f : LinkZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
        max (-f.2 σ).toNat (f.2 σ + 1).toNat) he)
  simp only [centeredBox]; split_ifs <;> omega

/-- Support of `J : ChainZ2Z4` restricted to `Link4D L` in `[lo, lo + L]`. -/
def restrictChainZ2 (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4) : Finset (Link4D L) :=
  Finset.univ.filter fun e => J (shiftedEmbedLink4D lo e) = 1

lemma restrictChainZ2_zero (lo : SiteZ4) (L : Fin 4 → ℕ) : restrictChainZ2 lo L 0 = ∅ := by
  ext e; simp [restrictChainZ2]

lemma restrictChainZ2_add (lo : SiteZ4) (L : Fin 4 → ℕ) (J₁ J₂ : ChainZ2Z4) :
    restrictChainZ2 lo L (J₁ + J₂) = symmDiff (restrictChainZ2 lo L J₁) (restrictChainZ2 lo L J₂) := by
  ext e
  rw [Finset.mem_symmDiff, restrictChainZ2, restrictChainZ2, restrictChainZ2,
    Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finsupp.add_apply]
  rcases z2_cases (J₁ (shiftedEmbedLink4D lo e)) with h1 | h1 <;>
    rcases z2_cases (J₂ (shiftedEmbedLink4D lo e)) with h2 | h2 <;>
    simp [h1, h2]

/-- Finite-box 4D pure `ℤ₂` Wilson expectation of an arbitrary mod-2 1-chain `J` on `[lo, lo + L]`. -/
def z2ChainBoxExpect (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4) (β : ℝ) : ℝ :=
  if ChainInBoxZ2 lo L J then
    gksExpect (plaqCoupling4D (L := L) (fun _ => β)) (restrictChainZ2 lo L J)
  else 0

lemma gksExpect_const_eq_sum {L : Fin 4 → ℕ} (S : Finset (Link4D L)) (β : ℝ) :
    gksExpect (plaqCoupling4D (L := L) (fun _ => β)) S =
      (∑ U : Z2Config4D L, spinProd U S * boltzmannWeight4D β U) / partitionFn4D L β := by
  unfold gksExpect gksZ partitionFn4D
  have hW : ∀ U : Z2Config4D L, gksWeight (plaqCoupling4D (L := L) (fun _ => β)) U =
      boltzmannWeight4D β U := fun U => by
    rw [← boltzmannGen4D_eq_gksWeight, boltzmannGen4D_const]
  simp_rw [hW]

lemma z2ChainBoxExpect_bounds (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ z2ChainBoxExpect lo L J β ∧ z2ChainBoxExpect lo L J β ≤ 1 := by
  unfold z2ChainBoxExpect; split_ifs
  · refine ⟨gks_first_inequality (plaqCoupling4D_nonneg (fun _ => hβ)) _, ?_⟩
    rw [gksExpect_const_eq_sum, div_le_one (partitionFn4D_pos L β), partitionFn4D]
    refine Finset.sum_le_sum fun U _ => ?_
    have hPos : 0 < boltzmannWeight4D β U := Real.exp_pos _
    rcases spinProd_cases U (restrictChainZ2 lo L J) with h | h <;> nlinarith
  · exact ⟨le_rfl, zero_le_one⟩

lemma z2ChainBoxExpect_zero (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) :
    z2ChainBoxExpect lo L 0 β = 1 := by
  have hIn : ChainInBoxZ2 lo L 0 := fun e he => by simp at he
  unfold z2ChainBoxExpect; rw [if_pos hIn, restrictChainZ2_zero, gksExpect_const_eq_sum]
  have hSp : ∀ U : Z2Config4D L, spinProd U (∅ : Finset (Link4D L)) = 1 := fun U => by simp [spinProd]
  simp_rw [hSp, one_mul]
  exact div_self (partitionFn4D_pos L β).ne'

lemma z2ChainBoxExpect_mono_beta (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ChainZ2Z4)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hLe : β₁ ≤ β₂) :
    z2ChainBoxExpect lo L J β₁ ≤ z2ChainBoxExpect lo L J β₂ := by
  unfold z2ChainBoxExpect; split_ifs
  · exact gks_mono (plaqCoupling4D_nonneg (fun _ => hβ₁)) (plaqCoupling4D_mono (fun _ => hLe)) _
  · exact le_rfl

lemma z2ChainBoxExpect_translate (lo : SiteZ4) (L : Fin 4 → ℕ) (w : SiteZ4) (J : ChainZ2Z4) (β : ℝ) :
    z2ChainBoxExpect (shiftSiteZ4 w lo) L (transChainZ2Raw w J) β = z2ChainBoxExpect lo L J β := by
  have hShiftEq : ∀ v : SiteZ4, shiftSiteZ4 w v = transSiteZ4 w v := fun v =>
    funext fun ρ => by simp [shiftSiteZ4, transSiteZ4, add_comm]
  have hInIff : ChainInBoxZ2 (shiftSiteZ4 w lo) L (transChainZ2Raw w J) ↔ ChainInBoxZ2 lo L J := by
    constructor
    · intro h e he
      have hMem : transLinkZ4Equiv w e ∈ (transChainZ2Raw w J).support := by
        rw [Finsupp.mem_support_iff, transChainZ2Raw_apply, Equiv.symm_apply_apply]
        exact Finsupp.mem_support_iff.mp he
      intro ρ; have := h _ hMem ρ; simp only [transLinkZ4Equiv_apply, transSiteZ4, shiftSiteZ4] at this; omega
    · intro h e he
      have hMem : (transLinkZ4Equiv w).symm e ∈ J.support := by
        rw [Finsupp.mem_support_iff] at he ⊢; rwa [transChainZ2Raw_apply] at he
      intro ρ; have := h _ hMem ρ
      simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply, shiftSiteZ4] at this ⊢; omega
  have hRest : restrictChainZ2 (shiftSiteZ4 w lo) L (transChainZ2Raw w J) = restrictChainZ2 lo L J := by
    ext e; simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and, transChainZ2Raw_apply]
    have hE : (transLinkZ4Equiv w).symm (shiftedEmbedLink4D (shiftSiteZ4 w lo) e) = shiftedEmbedLink4D lo e := by
      refine Prod.ext rfl (funext fun ρ => ?_)
      simp only [shiftedEmbedLink4D_apply, transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4,
        Pi.neg_apply, shiftSiteZ4]; omega
    rw [hE]
  unfold z2ChainBoxExpect
  by_cases hIn : ChainInBoxZ2 lo L J
  · rw [if_pos (hInIff.mpr hIn), if_pos hIn, hRest]
  · rw [if_neg (mt hInIff.mp hIn), if_neg hIn]

/-! ### 2. General-Chain GKS-II Box-Volume Monotonicity (`∀ β ≥ 0`) -/

private def embSiteZ2 {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (v : Site4D L₁) : Site4D L₂ :=
  fun ρ => ⟨(lo₁ ρ - lo₂ ρ).toNat + (v ρ).1, by have := h12 ρ; have := (v ρ).2; omega⟩

private def embLinkZ2 {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (e : Link4D L₁) : Link4D L₂ :=
  ⟨e.1, ⟨embSiteZ2 h12 e.2.1, by have := h12 e.1; have := e.2.2; dsimp [embSiteZ2]; omega⟩⟩

private lemma embLinkZ2_embed {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (e : Link4D L₁) : shiftedEmbedLink4D lo₂ (embLinkZ2 h12 e) = shiftedEmbedLink4D lo₁ e := by
  refine Prod.ext rfl (funext fun ρ => ?_)
  have := h12 ρ; simp [shiftedEmbedLink4D_apply, embLinkZ2, embSiteZ2, shiftSiteZ4, embedSite4D]; omega

private lemma embLinkZ2_injective {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Function.Injective (embLinkZ2 h12) := fun e₁ e₂ h =>
  (shiftedEmbedLink4D lo₁).injective (by rw [← embLinkZ2_embed h12 e₁, ← embLinkZ2_embed h12 e₂, h])

private def embPlaqZ2 {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (p : Z2D4.Plaq4D L₁) : Z2D4.Plaq4D L₂ :=
  ⟨p.1, p.2.1, ⟨embSiteZ2 h12 p.2.2.1, p.2.2.2.1,
    by have := h12 p.1; have := p.2.2.2.2.1; dsimp [embSiteZ2]; omega,
    by have := h12 p.2.1; have := p.2.2.2.2.2; dsimp [embSiteZ2]; omega⟩⟩

private lemma embPlaqZ2_embed {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (p : Z2D4.Plaq4D L₁) : shiftedEmbedPlaq4D lo₂ (embPlaqZ2 h12 p) = shiftedEmbedPlaq4D lo₁ p := by
  refine Prod.ext rfl (funext fun ρ => ?_)
  have := h12 ρ; simp [shiftedEmbedPlaq4D_apply, embPlaqZ2, embSiteZ2, shiftSiteZ4, embedSite4D]; omega

private lemma embPlaqZ2_injective {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂) :
    Function.Injective (embPlaqZ2 h12) := fun p₁ p₂ h =>
  (shiftedEmbedPlaq4D lo₁).injective (by rw [← embPlaqZ2_embed h12 p₁, ← embPlaqZ2_embed h12 p₂, h])

private lemma plaqZ2_4D_embPlaqZ2 {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h12 : BoxLe lo₁ L₁ lo₂ L₂)
    (U : Z2Config4D L₂) (p : Z2D4.Plaq4D L₁) :
    plaqZ2_4D U (embPlaqZ2 h12 p) = plaqZ2_4D (fun e => U (embLinkZ2 h12 e)) p := by
  have hEdges : plaq4DEdges (embPlaqZ2 h12 p) = (plaq4DEdges p).image (embLinkZ2 h12) := by
    apply Finset.map_injective (shiftedEmbedLink4D lo₂)
    rw [← shiftedEmbedPlaq4D_edges lo₂, embPlaqZ2_embed h12, shiftedEmbedPlaq4D_edges lo₁]
    ext f; simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨embLinkZ2 h12 e, ⟨e, he, rfl⟩, embLinkZ2_embed h12 e⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, (embLinkZ2_embed h12 e).symm⟩
  unfold plaqZ2_4D
  rw [hEdges, Finset.sum_image (fun _ _ _ _ h => embLinkZ2_injective h12 h)]

/-- **General-Chain GKS-II Box-Volume Monotonicity (`∀ β ≥ 0`):**
For EVERY finite mod-2 1-chain `J : ChainZ2Z4` supported in `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`,
`z2ChainBoxExpect lo₁ L₁ J β ≤ z2ChainBoxExpect lo₂ L₂ J β`. -/
theorem z2ChainBoxExpect_mono_box {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) {J : ChainZ2Z4} (hIn1 : ChainInBoxZ2 lo₁ L₁ J)
    {β : ℝ} (hβ : 0 ≤ β) :
    z2ChainBoxExpect lo₁ L₁ J β ≤ z2ChainBoxExpect lo₂ L₂ J β := by
  classical
  have hIn2 : ChainInBoxZ2 lo₂ L₂ J := chainInBoxZ2_mono h12 hIn1
  let Jsub : Z2D4.Plaq4D L₂ → ℝ := fun p => if shiftedEmbedPlaq4D lo₂ p ∈ shiftedBoxPlaqs lo₁ L₁ then β else 0
  have hMono : gksExpect (plaqCoupling4D Jsub) (restrictChainZ2 lo₂ L₂ J) ≤
      gksExpect (plaqCoupling4D (fun _ => β)) (restrictChainZ2 lo₂ L₂ J) :=
    gks_mono (plaqCoupling4D_nonneg fun p => by dsimp [Jsub]; split_ifs <;> linarith)
      (plaqCoupling4D_mono fun p => by dsimp [Jsub]; split_ifs <;> linarith) _
  have hBoltzEq : ∀ U : Z2Config4D L₂, gksWeight (plaqCoupling4D Jsub) U =
      boltzmannWeight4D β (fun e => U (embLinkZ2 h12 e)) := fun U => by
    rw [← boltzmannGen4D_eq_gksWeight]; unfold boltzmannGen4D boltzmannWeight4D; congr 1
    rw [Finset.mul_sum]
    have hFilter : (∑ p : Z2D4.Plaq4D L₂, Jsub p * z2Spin (plaqZ2_4D U p)) =
        ∑ p ∈ Finset.univ.filter (fun p : Z2D4.Plaq4D L₂ => shiftedEmbedPlaq4D lo₂ p ∈ shiftedBoxPlaqs lo₁ L₁),
          β * z2Spin (plaqZ2_4D U p) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ => by dsimp [Jsub]; split_ifs <;> simp
    rw [hFilter]
    refine Finset.sum_bij (fun p _ => embPlaqZ2 h12 p)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [embPlaqZ2_embed h12, shiftedBoxPlaqs_eq_map]; exact Finset.mem_map_of_mem _ (Finset.mem_univ p)⟩)
      (fun p₁ _ p₂ _ h => embPlaqZ2_injective h12 h)
      (fun q hq => by
        have hMem := (Finset.mem_filter.mp hq).2; rw [shiftedBoxPlaqs_eq_map] at hMem
        rcases Finset.mem_map.mp hMem with ⟨p, _, hp⟩
        exact ⟨p, Finset.mem_univ p, (shiftedEmbedPlaq4D lo₂).injective (by rw [embPlaqZ2_embed h12, hp])⟩)
      (fun p _ => by rw [plaqZ2_4D_embPlaqZ2 h12]) |>.symm
  have hSpinEq : ∀ U : Z2Config4D L₂, spinProd U (restrictChainZ2 lo₂ L₂ J) =
      spinProd (fun e => U (embLinkZ2 h12 e)) (restrictChainZ2 lo₁ L₁ J) := fun U => by
    have hImg : restrictChainZ2 lo₂ L₂ J = (restrictChainZ2 lo₁ L₁ J).image (embLinkZ2 h12) := by
      ext e₂; simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        have hMem : shiftedEmbedLink4D lo₂ e₂ ∈ J.support := Finsupp.mem_support_iff.mpr (by rw [h1]; decide)
        have hIn := hIn1 _ hMem
        have hEx : ∃ e₁ : Link4D L₁, embLinkZ2 h12 e₁ = e₂ := by
          let v₁ : Site4D L₁ := fun ρ => ⟨((shiftedEmbedLink4D lo₂ e₂).2 ρ - lo₁ ρ).toNat, by
            have h1 := hIn ρ; split_ifs at h1 <;> omega⟩
          have hLt : (v₁ e₂.1).1 < L₁ e₂.1 := by
            have h1 := hIn e₂.1; simp only [shiftedEmbedLink4D_apply, ↓reduceIte] at h1
            dsimp [v₁]; simp only [shiftedEmbedLink4D_apply]; omega
          refine ⟨⟨e₂.1, ⟨v₁, hLt⟩⟩, (shiftedEmbedLink4D lo₂).injective ?_⟩
          rw [embLinkZ2_embed h12]; refine Prod.ext rfl (funext fun ρ => ?_)
          have h1 := hIn ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at h1
          simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, v₁]; omega
        rcases hEx with ⟨e₁, rfl⟩
        exact ⟨e₁, by rwa [embLinkZ2_embed h12] at h1, rfl⟩
      · rintro ⟨e₁, he₁, rfl⟩; rwa [embLinkZ2_embed h12]
    unfold spinProd; rw [hImg, Finset.prod_image (fun _ _ _ _ h => embLinkZ2_injective h12 h)]
  -- Integrate out links outside `range (embLinkZ2 h12)`
  let P : Link4D L₂ → Prop := fun e => e ∈ Set.range (embLinkZ2 h12)
  let eqv1 : Z2Config4D L₂ ≃ (Subtype P → ZMod 2) × ({ e : Link4D L₂ // ¬ P e } → ZMod 2) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => ZMod 2)
  let eLink : Link4D L₁ ≃ Subtype P := Equiv.ofInjective _ (embLinkZ2_injective h12)
  let eqv : Z2Config4D L₂ ≃ Z2Config4D L₁ × ({ e : Link4D L₂ // ¬ P e } → ZMod 2) :=
    eqv1.trans (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ => ZMod 2) eLink.symm) (Equiv.refl _))
  have hFactor : ∀ F : Z2Config4D L₁ → ℝ,
      (∑ U : Z2Config4D L₂, F (fun e => U (embLinkZ2 h12 e))) =
        (Fintype.card ({ e : Link4D L₂ // ¬ P e } → ZMod 2) : ℝ) * ∑ U₁ : Z2Config4D L₁, F U₁ := fun F => by
    have hBij : (∑ U : Z2Config4D L₂, F (fun e => U (embLinkZ2 h12 e))) =
        ∑ p ∈ (Finset.univ : Finset (Z2Config4D L₁)) ×ˢ
            (Finset.univ : Finset ({ e : Link4D L₂ // ¬ P e } → ZMod 2)),
          F (fun e => eqv.symm p (embLinkZ2 h12 e)) :=
      Finset.sum_bij (fun U _ => eqv U)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => eqv.injective h)
        (fun p _ => ⟨eqv.symm p, Finset.mem_univ _, eqv.apply_symm_apply p⟩)
        (fun U _ => by simp)
    rw [hBij, Finset.sum_product]
    have hFst : ∀ U : Z2Config4D L₂, (eqv U).1 = fun e => U (embLinkZ2 h12 e) := fun U =>
      funext fun e => rfl
    have hProj : ∀ (U₁ : Z2Config4D L₁) (Uext : { e : Link4D L₂ // ¬ P e } → ZMod 2),
        (fun e : Link4D L₁ => eqv.symm (U₁, Uext) (embLinkZ2 h12 e)) = U₁ := fun U₁ Uext => by
      rw [← hFst (eqv.symm (U₁, Uext)), eqv.apply_symm_apply]
    simp_rw [hProj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hEqSub : gksExpect (plaqCoupling4D Jsub) (restrictChainZ2 lo₂ L₂ J) = z2ChainBoxExpect lo₁ L₁ J β := by
    unfold z2ChainBoxExpect; rw [if_pos hIn1, gksExpect_const_eq_sum]
    unfold gksExpect gksZ partitionFn4D
    simp_rw [hBoltzEq, hSpinEq]
    rw [hFactor (fun U₁ => spinProd U₁ (restrictChainZ2 lo₁ L₁ J) * boltzmannWeight4D β U₁),
      hFactor (boltzmannWeight4D β)]
    have hCardPos : (Fintype.card ({ e : Link4D L₂ // ¬ P e } → ZMod 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩).ne'
    exact mul_div_mul_left _ _ hCardPos
  rw [← hEqSub]; unfold z2ChainBoxExpect; rw [if_pos hIn2]; exact hMono

end Z2BoxExpect

/-! ### 3. Unconditional Infinite-Volume Free-BC State `z2BulkState β` (`∀ β ≥ 0`) -/

section Z2BulkState

/-- Infinite-volume free-BC 4D pure `ℤ₂` Wilson expectation for an arbitrary closed mod-2 1-chain. -/
def z2BulkWilson (β : ℝ) (J : ClosedChainZ2) : ℝ :=
  limUnder atTop (fun n : ℕ => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β)

theorem tendsto_z2ChainBoxExpect_centeredBox (J : ClosedChainZ2) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β) atTop
      (nhds (z2BulkWilson β J)) := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀)
  let f : ℕ → ℝ := fun k => z2ChainBoxExpect (centeredBox (k + N₀)).lo (centeredBox (k + N₀)).L J.1 β
  have hMono : Monotone f := fun a b hab => by
    have hBox : BoxLe (centeredBox (a + N₀)).lo (centeredBox (a + N₀)).L
        (centeredBox (b + N₀)).lo (centeredBox (b + N₀)).L := fun ρ => by simp [centeredBox]; omega
    exact z2ChainBoxExpect_mono_box hBox (chainInBoxZ2_mono (hN₀ (a + N₀) (by omega)) hIn₀) hβ
  have hBdd : BddAbove (Set.range f) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (z2ChainBoxExpect_bounds _ _ _ hβ).2⟩
  have hLimShift : Tendsto f atTop (nhds (⨆ k, f k)) := tendsto_atTop_ciSup hMono hBdd
  have hLim : Tendsto (fun n => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β)
      atTop (nhds (⨆ k, f k)) := (tendsto_add_atTop_iff_nat N₀).mp hLimShift
  rw [z2BulkWilson, hLim.limUnder_eq]; exact hLim

theorem z2ChainBoxExpect_le_bulk (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ClosedChainZ2)
    (hIn : ChainInBoxZ2 lo L J.1) {β : ℝ} (hβ : 0 ≤ β) :
    z2ChainBoxExpect lo L J.1 β ≤ z2BulkWilson β J := by
  have hLim := tendsto_z2ChainBoxExpect_centeredBox J hβ
  have hEv : ∀ᶠ n in atTop, z2ChainBoxExpect lo L J.1 β ≤
      z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo L] with n hLe
    exact z2ChainBoxExpect_mono_box hLe hIn hβ
  exact ge_of_tendsto hLim hEv

/-- **Unconditional General-Loop Exhaustion Independence (`∀ β ≥ 0`):**
Along ANY growing finite-box exhaustion `IsExhaustionZ4`, `z2ChainBoxExpect` converges to
`z2BulkWilson β J` for every finite closed mod-2 1-chain `J`. -/
theorem tendsto_z2ChainBoxExpect_arbitrary_exhaustion
    (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionZ4 loSeq LSeq)
    (J : ClosedChainZ2) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun k => z2ChainBoxExpect (loSeq k) (LSeq k) J.1 β) atTop (nhds (z2BulkWilson β J)) := by
  have hLimC := tendsto_z2ChainBoxExpect_centeredBox J hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀)
  set n := max N₁ N₀
  have hInN : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L J.1 :=
    chainInBoxZ2_mono (hN₀ n (le_max_right _ _)) hIn₀
  have hCloseN : |z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β - z2BulkWilson β J| < ε := by
    simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx.eventually_boxLe (centeredBox n).lo (centeredBox n).L)
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 := z2ChainBoxExpect_mono_box (hK k hk) hInN hβ
  have hLe2 := z2ChainBoxExpect_le_bulk (loSeq k) (LSeq k) J (chainInBoxZ2_mono (hK k hk) hInN) hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem z2BulkWilson_bounds (J : ClosedChainZ2) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ z2BulkWilson β J ∧ z2BulkWilson β J ≤ 1 := by
  have hLim := tendsto_z2ChainBoxExpect_centeredBox J hβ
  exact ⟨ge_of_tendsto hLim (Eventually.of_forall fun _ => (z2ChainBoxExpect_bounds _ _ _ hβ).1),
    le_of_tendsto hLim (Eventually.of_forall fun _ => (z2ChainBoxExpect_bounds _ _ _ hβ).2)⟩

theorem z2BulkWilson_zero {β : ℝ} (hβ : 0 ≤ β) : z2BulkWilson β 0 = 1 := by
  have hLim := tendsto_z2ChainBoxExpect_centeredBox 0 hβ
  have hEq : (fun n => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L (0 : ClosedChainZ2).1 β) =
      fun _ => 1 := funext fun n => z2ChainBoxExpect_zero _ _ β
  rw [hEq] at hLim; exact tendsto_nhds_unique hLim tendsto_const_nhds

theorem z2BulkWilson_translate (w : SiteZ4) (J : ClosedChainZ2) {β : ℝ} (hβ : 0 ≤ β) :
    z2BulkWilson β (translateChainZ2 w J) = z2BulkWilson β J := by
  have h1 := tendsto_z2ChainBoxExpect_arbitrary_exhaustion
    (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L)
    (isExhaustionZ4_shiftedCenteredBox w) (translateChainZ2 w J) hβ
  have h2 := tendsto_z2ChainBoxExpect_centeredBox J hβ
  have hEq : (fun n => z2ChainBoxExpect (shiftSiteZ4 w (centeredBox n).lo) (centeredBox n).L
      (translateChainZ2 w J).1 β) =
      fun n => z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β :=
    funext fun n => z2ChainBoxExpect_translate (centeredBox n).lo (centeredBox n).L w J.1 β
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem z2BulkWilson_mono_beta (J : ClosedChainZ2) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hLe : β₁ ≤ β₂) :
    z2BulkWilson β₁ J ≤ z2BulkWilson β₂ J :=
  le_of_tendsto_of_tendsto (tendsto_z2ChainBoxExpect_centeredBox J hβ₁)
    (tendsto_z2ChainBoxExpect_centeredBox J (hβ₁.trans hLe))
    (Eventually.of_forall fun _ => z2ChainBoxExpect_mono_beta _ _ J.1 hβ₁ hLe)

/-- **Infinite-volume free-BC linear state `z2BulkState β : Z2LocalObs →ₗ[ℂ] ℂ`** for 4D pure
`ℤ₂` Wilson lattice gauge theory (`∀ β ≥ 0`). -/
def z2BulkState (β : ℝ) : Z2LocalObs →ₗ[ℂ] ℂ where
  toFun F := F.coeff.sum fun J c => c * (z2BulkWilson β J : ℂ)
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

@[simp] theorem z2BulkState_wilson (β : ℝ) (J : ClosedChainZ2) :
    z2BulkState β (z2WilsonObs J) = (z2BulkWilson β J : ℂ) := by
  change (AddMonoidAlgebra.single J (1 : ℂ)).coeff.sum (fun K c => c * (z2BulkWilson β K : ℂ)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), one_mul]

theorem z2BulkState_one {β : ℝ} (hβ : 0 ≤ β) : z2BulkState β 1 = 1 := by
  rw [← z2WilsonObs_zero, z2BulkState_wilson, z2BulkWilson_zero hβ, Complex.ofReal_one]

theorem z2BulkState_translate {β : ℝ} (hβ : 0 ≤ β) (w : SiteZ4) (F : Z2LocalObs) :
    z2BulkState β (z2ObsTranslate w F) = z2BulkState β F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hS : AddMonoidAlgebra.single J c = c • z2WilsonObs J := by
      rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hS, map_smul, map_smul, map_smul, z2ObsTranslate_wilson, z2BulkState_wilson,
      z2BulkState_wilson, z2BulkWilson_translate w J hβ]

theorem z2BulkState_star {β : ℝ} (F : Z2LocalObs) :
    z2BulkState β (z2ObsStar F) = starRingEnd ℂ (z2BulkState β F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hS : AddMonoidAlgebra.single J c = c • z2WilsonObs J := by
      rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hS, map_smulₛₗ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, z2ObsStar_wilson,
      z2BulkState_wilson, Complex.conj_ofReal]

/-- Evaluation of `F : Z2LocalObs` on a finite box `[lo, lo + L]`. -/
def evalZ2ObsBox (lo : SiteZ4) (L : Fin 4 → ℕ) (F : Z2LocalObs) (U : Z2Config4D L) : ℂ :=
  F.coeff.sum fun J c => c * (spinProd U (restrictChainZ2 lo L J.1) : ℂ)

lemma evalZ2ObsBox_zero (lo : SiteZ4) (L : Fin 4 → ℕ) (U : Z2Config4D L) :
    evalZ2ObsBox lo L 0 U = 0 := by simp [evalZ2ObsBox]

lemma evalZ2ObsBox_add (lo : SiteZ4) (L : Fin 4 → ℕ) (F₁ F₂ : Z2LocalObs) (U : Z2Config4D L) :
    evalZ2ObsBox lo L (F₁ + F₂) U = evalZ2ObsBox lo L F₁ U + evalZ2ObsBox lo L F₂ U := by
  unfold evalZ2ObsBox; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma evalZ2ObsBox_single (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ClosedChainZ2) (c : ℂ) (U : Z2Config4D L) :
    evalZ2ObsBox lo L (AddMonoidAlgebra.single J c) U =
      c * (spinProd U (restrictChainZ2 lo L J.1) : ℂ) := by
  unfold evalZ2ObsBox; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma evalZ2ObsBox_mul (lo : SiteZ4) (L : Fin 4 → ℕ) (F₁ F₂ : Z2LocalObs) (U : Z2Config4D L) :
    evalZ2ObsBox lo L (F₁ * F₂) U = evalZ2ObsBox lo L F₁ U * evalZ2ObsBox lo L F₂ U := by
  induction F₁ using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZ2ObsBox_zero]
  | add a b iha ihb => rw [add_mul, evalZ2ObsBox_add, evalZ2ObsBox_add, add_mul, iha, ihb]
  | single J₁ c₁ =>
    induction F₂ using AddMonoidAlgebra.induction_linear with
    | zero => simp [evalZ2ObsBox_zero]
    | add a b iha ihb => rw [mul_add, evalZ2ObsBox_add, evalZ2ObsBox_add, mul_add, iha, ihb]
    | single J₂ c₂ =>
      rw [AddMonoidAlgebra.single_mul_single, evalZ2ObsBox_single, evalZ2ObsBox_single,
        evalZ2ObsBox_single]
      have hSp : spinProd U (restrictChainZ2 lo L (J₁ + J₂).1) =
          spinProd U (restrictChainZ2 lo L J₁.1) * spinProd U (restrictChainZ2 lo L J₂.1) := by
        change spinProd U (restrictChainZ2 lo L (J₁.1 + J₂.1)) = _
        rw [restrictChainZ2_add, spinProd_mul_eq_symmDiff]
      rw [hSp, Complex.ofReal_mul]; ring

lemma evalZ2ObsBox_star (lo : SiteZ4) (L : Fin 4 → ℕ) (F : Z2LocalObs) (U : Z2Config4D L) :
    evalZ2ObsBox lo L (z2ObsStar F) U = starRingEnd ℂ (evalZ2ObsBox lo L F U) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZ2ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalZ2ObsBox_add, evalZ2ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [z2ObsStar, groupAlgAntiInvol_single, evalZ2ObsBox_single, evalZ2ObsBox_single,
      map_mul, Complex.conj_ofReal]; rfl

/-- Finite-box normalized Wilson expectation of `F : Z2LocalObs` on `[lo, lo + L]`. -/
def z2BoxState (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : Z2LocalObs) : ℂ :=
  (∑ U : Z2Config4D L, evalZ2ObsBox lo L F U * (boltzmannWeight4D β U : ℂ)) / (partitionFn4D L β : ℂ)

lemma z2BoxState_zero (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) : z2BoxState lo L β 0 = 0 := by
  unfold z2BoxState; simp [evalZ2ObsBox_zero]

lemma z2BoxState_add (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F₁ F₂ : Z2LocalObs) :
    z2BoxState lo L β (F₁ + F₂) = z2BoxState lo L β F₁ + z2BoxState lo L β F₂ := by
  unfold z2BoxState; rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun U _ => by rw [evalZ2ObsBox_add, add_mul]

lemma z2BoxState_single (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (J : ClosedChainZ2) (c : ℂ) :
    z2BoxState lo L β (AddMonoidAlgebra.single J c) =
      c * (gksExpect (plaqCoupling4D (L := L) (fun _ => β)) (restrictChainZ2 lo L J.1) : ℂ) := by
  unfold z2BoxState; rw [gksExpect_const_eq_sum, Complex.ofReal_div, Complex.ofReal_sum]
  simp_rw [evalZ2ObsBox_single, mul_assoc, ← Finset.mul_sum, mul_div_assoc, Complex.ofReal_mul]

/-- Convergence of the finite-box `ℤ₂` state on centered cubes `[-n, n]⁴` to `z2BulkState β F`
for EVERY `β ≥ 0` and EVERY `F : Z2LocalObs`. -/
theorem tendsto_z2BoxState_centeredBox {β : ℝ} (hβ : 0 ≤ β) (F : Z2LocalObs) :
    Tendsto (fun n => z2BoxState (centeredBox n).lo (centeredBox n).L β F) atTop
      (nhds (z2BulkState β F)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [z2BoxState_zero]
  | add a b iha ihb => simp_rw [z2BoxState_add, map_add]; exact iha.add ihb
  | single J c =>
    have hS : z2BulkState β (AddMonoidAlgebra.single J c) = c * (z2BulkWilson β J : ℂ) := by
      have hEq : AddMonoidAlgebra.single J c = c • z2WilsonObs J := by
        rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hEq, map_smul, z2BulkState_wilson, smul_eq_mul]
    rw [hS]
    obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
    have hLim : Tendsto (fun n => c * (z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β : ℂ))
        atTop (nhds (c * (z2BulkWilson β J : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_z2ChainBoxExpect_centeredBox J hβ)).const_mul c
    refine hLim.congr' ?_
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀] with n hLe
    rw [z2BoxState_single, z2ChainBoxExpect, if_pos (chainInBoxZ2_mono hLe hIn₀)]

/-- **State Positivity (`z2BulkState_pos`, `∀ β ≥ 0`):**
For every `F : Z2LocalObs`, `(z2BulkState β (F^* * F)).re ≥ 0` and `.im = 0`. -/
theorem z2BulkState_pos {β : ℝ} (hβ : 0 ≤ β) (F : Z2LocalObs) :
    0 ≤ (z2BulkState β (z2ObsStar F * F)).re ∧ (z2BulkState β (z2ObsStar F * F)).im = 0 := by
  have hIm : (z2BulkState β (z2ObsStar F * F)).im = 0 := by
    have h := z2BulkState_star (β := β) (z2ObsStar F * F)
    rw [z2ObsStar_mul, z2ObsStar_invol, mul_comm] at h
    have hI := congrArg Complex.im h; simp only [Complex.conj_im] at hI; linarith
  refine ⟨?_, hIm⟩
  have hLim := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_z2BoxState_centeredBox hβ (z2ObsStar F * F))
  refine ge_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply, z2BoxState]
  rw [Complex.div_ofReal_re]
  refine div_nonneg ?_ (partitionFn4D_pos _ β).le
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun U _ => ?_
  rw [evalZ2ObsBox_mul, evalZ2ObsBox_star, mul_comm, Complex.re_ofReal_mul]
  have hSq : (starRingEnd ℂ (evalZ2ObsBox (centeredBox n).lo (centeredBox n).L F U) *
      evalZ2ObsBox (centeredBox n).lo (centeredBox n).L F U).re =
      (evalZ2ObsBox (centeredBox n).lo (centeredBox n).L F U).re ^ 2 +
      (evalZ2ObsBox (centeredBox n).lo (centeredBox n).L F U).im ^ 2 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hSq]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Z2BulkState

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
