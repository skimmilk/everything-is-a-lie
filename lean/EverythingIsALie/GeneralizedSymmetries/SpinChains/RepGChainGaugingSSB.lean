/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.GroupTheory.ClassEquation
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepGChainDualityBase

/-!
# Exact Non-Invertible Gauging Intertwiner `𝒦` and `Rep(G)` SSB Degeneracy `|Conj(G)|`

Builds on `RepGChainDualityBase.lean` for an arbitrary finite group `G` and periodic chain length `L`:

1. **Exact Non-Invertible Gauging / Kramers–Wannier Intertwiner `𝒦`:** Pushforward `gaugingMap`
   along `coboundary s i = (s i)⁻¹ * s (i + 1)`, exact adjoint `(𝒦† φ) s = φ (coboundary s)`,
   non-invertible gauging algebra `𝒦† ∘ 𝒦 = ∑_h U(h)` and `𝒦 ∘ 𝒦† = |G| • Π_{hol=1} = mpoOp χ_reg`,
   strict non-invertibility for `|G| ≥ 2`, and exact Hamiltonian intertwining
   `𝒦 ∘ H_primal(λ) = H_dual(λ) ∘ 𝒦` and `H_primal(λ) ∘ 𝒦† = 𝒦† ∘ H_dual(λ)` for all `λ : ℝ`.
2. **1D Gauge Fixing & Exact `Rep(G)` SSB Ground-State Degeneracy `|Conj(G)|`:** For
   `H_SSB = -∑_v vertexProj v` with ground energy `E₀ = -L`, proves that
   `ψ ∈ ker(H_SSB - E₀) ↔ ∀ v, P_v ψ = ψ ↔ ψ(g)` depends only on `ConjClasses.mk (holonomy g)`,
   constructs the explicit linear isomorphism `groundSpaceSSB G L ≃ₗ[ℂ] (ConjClasses G → ℂ)`,
   proves `Module.finrank ℂ (groundSpaceSSB G L) = Fintype.card (ConjClasses G)`, and proves the
   eigenvalue action `mpoOp χ (gsVecSSB ⟦a⟧) = χ a • gsVecSSB ⟦a⟧`.

Unconditional spectral gap `Δ ≥ 1`, tight `E₀ + 1` non-Abelian excitations, and concrete `S₃`,
`D₈`, `Q₈`, and `ℤ_N` benchmarks live in `RepGChainNonInvertible.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepGChainDuality

/-! ### 1. Exact Non-Invertible Gauging / Kramers–Wannier Intertwiner `𝒦` -/

/-- Discrete coboundary map `coboundary s i = (s i)⁻¹ * s (i + 1)` from sites to links. -/
def coboundary {G : Type*} [Group G] {L : ℕ} (s : SiteCfg G L) : LinkCfg G L :=
  fun i => (s i)⁻¹ * s (i + 1)

lemma holPrefix_coboundary {G : Type*} [Group G] {L : ℕ} (s : SiteCfg G L) (n : ℕ) :
    holPrefix (coboundary s) n = (s 0)⁻¹ * s (n : ZMod L) := by
  induction n with
  | zero => simp [holPrefix, pathProd]
  | succ n ih => simp only [holPrefix, pathProd, Nat.cast_succ] at ih ⊢; rw [ih, coboundary]; group

theorem holonomy_coboundary {G : Type*} [Group G] {L : ℕ} (s : SiteCfg G L) :
    holonomy (coboundary s) = 1 := by
  simpa [holonomy, ZMod.natCast_self] using holPrefix_coboundary s L

lemma zmod_val_add_one_of_ne_neg_one {L : ℕ} [NeZero L] {x : ZMod L} (hx : x ≠ -1) :
    (x + 1).val = x.val + 1 := by
  have hlt : x.val + 1 < L := by
    have h1 := ZMod.val_lt x; by_contra hge
    have heq : x.val + 1 = L := by omega
    apply hx
    have h0 : x + 1 = 0 := by
      calc x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by push_cast; simp
        _ = (L : ZMod L) := by rw [heq]
        _ = 0 := ZMod.natCast_self L
    linear_combination h0
  have hc : ((x.val + 1 : ℕ) : ZMod L) = x + 1 := by push_cast; simp
  rw [← hc, ZMod.val_natCast_of_lt hlt]

lemma zmod_neg_one_val {L : ℕ} [NeZero L] : (-1 : ZMod L).val = L - 1 := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hc : ((L - 1 : ℕ) : ZMod L) = -1 := by
    have hadd : ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hpos, ZMod.natCast_self]
    simp only [Nat.cast_one] at hadd; linear_combination hadd
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

theorem coboundary_eq_iff {G : Type*} [Group G] {L : ℕ} [NeZero L] (s₁ s₂ : SiteCfg G L) :
    coboundary s₁ = coboundary s₂ ↔ ∃ h : G, s₂ = fun i => h * s₁ i := by
  refine ⟨fun h => ⟨s₂ 0 * (s₁ 0)⁻¹, funext fun i => ?_⟩, fun ⟨h, hs⟩ => funext fun i => ?_⟩
  · have h1 := holPrefix_coboundary s₁ i.val; have h2 := holPrefix_coboundary s₂ i.val
    rw [h, ZMod.natCast_zmod_val] at h1; rw [ZMod.natCast_zmod_val] at h2
    simpa [mul_assoc] using (congrArg (s₂ 0 * ·) (h1.symm.trans h2)).symm
  · subst hs; simp only [coboundary]; group

/-- Reconstruct a primal configuration with base spin `h` from a flat link configuration `g`. -/
def integrateLink {G : Type*} [Group G] {L : ℕ} [NeZero L] (g : LinkCfg G L) (h : G) : SiteCfg G L :=
  fun i => h * holPrefix g i.val

theorem coboundary_integrateLink {G : Type*} [Group G] {L : ℕ} [NeZero L]
    {g : LinkCfg G L} (hflat : holonomy g = 1) (h : G) :
    coboundary (integrateLink g h) = g := funext fun i => by
  by_cases hi : i = -1
  · subst hi
    have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hsplit : holPrefix g (L - 1) * g (-1) = 1 := by
      have hL : holPrefix g L = holPrefix g (L - 1) * g ((L - 1 : ℕ) : ZMod L) := by
        cases L with | zero => omega | succ _ => rfl
      have hcast : ((L - 1 : ℕ) : ZMod L) = -1 := by rw [← zmod_neg_one_val, ZMod.natCast_zmod_val]
      rw [hcast] at hL; rw [← hL]; exact hflat
    simp only [coboundary, integrateLink, neg_add_cancel, ZMod.val_zero, holPrefix, pathProd,
      mul_one, zmod_neg_one_val, mul_inv_rev]
    calc (holPrefix g (L - 1))⁻¹ * h⁻¹ * h = (holPrefix g (L - 1))⁻¹ * 1 := by group
      _ = (holPrefix g (L - 1))⁻¹ * (holPrefix g (L - 1) * g (-1)) := by rw [hsplit]
      _ = g (-1) := by group
  · simp only [coboundary, integrateLink, zmod_val_add_one_of_ne_neg_one hi]
    change (h * holPrefix g i.val)⁻¹ * (h * (holPrefix g i.val * g ((i.val : ℕ) : ZMod L))) = g i
    rw [ZMod.natCast_zmod_val]; group

theorem coboundary_flipSiteCfg {G : Type*} [Group G] {L : ℕ} (i : ZMod L) (k : G) (s : SiteCfg G L) :
    coboundary (flipSiteCfg i k s) = shiftCfg i k⁻¹ (coboundary s) := funext fun e => by
  have hflip : ∀ j, flipSiteCfg i k s j = s j * vertexGauge i k j := fun j => by
    by_cases hj : j = i <;> simp [flipSiteCfg, vertexGauge, hj]
  have hinv : ∀ j, (vertexGauge i k j)⁻¹ = vertexGauge i k⁻¹ j := fun j => by
    by_cases hj : j = i <;> simp [vertexGauge, hj]
  simp only [coboundary, hflip, shiftCfg, gaugeAct, ← hinv, mul_inv_rev, inv_inv, mul_assoc]

/-- Non-invertible gauging / Kramers–Wannier intertwiner `𝒦 : PrimalHilb G L →ₗ[ℂ] DualHilb G L`,
pushing forward amplitudes along `coboundary`: `(𝒦 ψ)(g) = ∑_{coboundary s = g} ψ(s)`. -/
def gaugingMap (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    PrimalHilb G L →ₗ[ℂ] DualHilb G L where
  toFun ψ g := ∑ s : SiteCfg G L, if coboundary s = g then ψ s else 0
  map_add' ψ₁ ψ₂ := funext fun g => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  map_smul' c ψ := funext fun g => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

lemma gaugingMap_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
    (ψ : PrimalHilb G L) (g : LinkCfg G L) :
    gaugingMap G L ψ g = ∑ s : SiteCfg G L, if coboundary s = g then ψ s else 0 := rfl

theorem gaugingMap_basisVec {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
    (s : SiteCfg G L) : gaugingMap G L (basisVec s) = basisVec (coboundary s) := funext fun g => by
  rw [gaugingMap_apply, Finset.sum_eq_single s (fun t _ ht => by simp [basisVec, Pi.single_eq_of_ne ht]) (by simp)]
  by_cases hg : coboundary s = g
  · subst hg; simp [basisVec]
  · simp [basisVec, hg]

/-- Exact adjoint `(𝒦† φ)(s) = φ(coboundary s)` pulling back along `coboundary`. -/
theorem linAdjoint_gaugingMap_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {L : ℕ} [NeZero L] (φ : DualHilb G L) (s : SiteCfg G L) :
    linAdjoint (gaugingMap G L) φ s = φ (coboundary s) := by
  let S : DualHilb G L →ₗ[ℂ] PrimalHilb G L :=
    { toFun := fun φ s => φ (coboundary s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hS : linAdjoint (gaugingMap G L) = S := linAdjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ g : LinkCfg G L, star (gaugingMap G L ψ g) * φ g
        = ∑ g : LinkCfg G L, ∑ s : SiteCfg G L, if coboundary s = g then star (ψ s) * φ g else 0 :=
            Finset.sum_congr rfl fun g _ => by
              rw [gaugingMap_apply, star_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      _ = ∑ s : SiteCfg G L, ∑ g : LinkCfg G L, if coboundary s = g then star (ψ s) * φ g else 0 := Finset.sum_comm
      _ = ∑ s : SiteCfg G L, star (ψ s) * φ (coboundary s) :=
            Finset.sum_congr rfl fun s _ => by
              rw [Finset.sum_eq_single (coboundary s) (fun g _ hg => by simp [Ne.symm hg]) (by simp)]; simp
  exact congrFun (LinearMap.congr_fun hS φ) s

/-- **Gauging Algebra I:** `𝒦† ∘ 𝒦 = ∑_{h ∈ G} U(h)`. -/
theorem gaugingMap_adj_comp_self (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    (linAdjoint (gaugingMap G L)).comp (gaugingMap G L) = ∑ h : G, globalSym G L h :=
  end_ext fun ψ s => by
    rw [LinearMap.comp_apply, linAdjoint_gaugingMap_apply, gaugingMap_apply, LinearMap.sum_apply, Finset.sum_apply]
    let f : G → SiteCfg G L := fun h i => h⁻¹ * s i
    have hfinj : Function.Injective f := fun _ _ heq => inv_injective (mul_right_cancel (congrFun heq 0))
    have hfilt : Finset.univ.filter (fun s' : SiteCfg G L => coboundary s' = coboundary s) =
        Finset.univ.image f := by
      ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [eq_comm, coboundary_eq_iff]
      exact ⟨fun ⟨h, hs'⟩ => ⟨h⁻¹, by funext i; simpa [f] using congrFun hs'.symm i⟩,
        fun ⟨h, hs'⟩ => ⟨h⁻¹, hs'.symm⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ heq => hfinj heq)]
    exact Finset.sum_congr rfl fun _ _ => rfl

/-- Regular character `χ_reg(g) = |G| · δ_{g, 1}` of `G`. -/
def regChar (G : Type*) [One G] [Fintype G] [DecidableEq G] (g : G) : ℂ :=
  if g = 1 then (Fintype.card G : ℂ) else 0
theorem isClassFun_regChar (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    IsClassFun (regChar G) := fun g k => by
  have hiff : k * g * k⁻¹ = 1 ↔ g = 1 :=
    ⟨fun h => by simpa [mul_assoc] using congrArg (fun x => k⁻¹ * x * k) h, fun h => by simp [h]⟩
  simp only [regChar]; by_cases hg : g = 1 <;> simp [hg, hiff]
/-- Flat-holonomy projector `(Π_{hol=1} φ)(g) = δ_{hol(g), 1} φ(g)`. -/
def flatHolProj (G : Type*) [Monoid G] [DecidableEq G] (L : ℕ) : DualOp G L where
  toFun φ g := if holonomy g = 1 then φ g else 0
  map_add' _ _ := funext fun _ => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
lemma flatHolProj_apply {G : Type*} [Monoid G] [DecidableEq G] {L : ℕ} (φ : DualHilb G L) (g : LinkCfg G L) :
    flatHolProj G L φ g = if holonomy g = 1 then φ g else 0 := rfl

/-- **Gauging Algebra II:** `𝒦 ∘ 𝒦† = |G| • Π_{hol = 1} = mpoOp χ_reg`. -/
theorem gaugingMap_comp_adj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    (gaugingMap G L).comp (linAdjoint (gaugingMap G L)) = (Fintype.card G : ℂ) • flatHolProj G L ∧
    (gaugingMap G L).comp (linAdjoint (gaugingMap G L)) = mpoOp G L (regChar G) := by
  have h1 : (gaugingMap G L).comp (linAdjoint (gaugingMap G L)) =
      (Fintype.card G : ℂ) • flatHolProj G L := end_ext fun φ g => by
    rw [LinearMap.comp_apply, gaugingMap_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, flatHolProj_apply]
    simp_rw [linAdjoint_gaugingMap_apply]
    have hpull : (∑ s : SiteCfg G L, if coboundary s = g then φ (coboundary s) else 0) =
        ((Finset.univ.filter (fun s : SiteCfg G L => coboundary s = g)).card : ℂ) * φ g := by
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hpull]
    by_cases hflat : holonomy g = 1
    · rw [if_pos hflat]
      have hinj : Function.Injective (integrateLink g) := fun _ _ heq => by
        simpa [integrateLink, holPrefix, pathProd] using congrFun heq 0
      have hfilt : Finset.univ.filter (fun s : SiteCfg G L => coboundary s = g) =
          Finset.univ.image (integrateLink g) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hs => ⟨s 0, funext fun i => ?_⟩, fun ⟨h, hs⟩ => hs ▸ coboundary_integrateLink hflat h⟩
        have hp := holPrefix_coboundary s i.val; rw [hs, ZMod.natCast_zmod_val] at hp
        simpa [integrateLink, mul_assoc] using congrArg (s 0 * ·) hp
      rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    · rw [if_neg hflat, mul_zero]
      have hemp : Finset.univ.filter (fun s : SiteCfg G L => coboundary s = g) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun s _ hs => hflat (hs ▸ holonomy_coboundary s)
      simp [hemp]
  have h2 : (Fintype.card G : ℂ) • flatHolProj G L = mpoOp G L (regChar G) := end_ext fun φ g => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, flatHolProj_apply, mpoOp_apply, regChar]
    split_ifs <;> simp
  exact ⟨h1, h1.trans h2⟩

/-- Strict non-invertibility of `𝒦` for every nontrivial finite group `G` (`2 ≤ |G|`). -/
theorem gaugingMap_not_injective {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (L : ℕ) [NeZero L] :
    ∃ ψ : PrimalHilb G L, ψ ≠ 0 ∧ gaugingMap G L ψ = 0 := by
  have hex : ∃ h : G, h ≠ 1 := by
    by_contra hall; push Not at hall
    have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  rcases hex with ⟨h, hh⟩
  let s₀ : SiteCfg G L := fun _ => 1; let s₁ : SiteCfg G L := fun _ => h
  have hsne : s₀ ≠ s₁ := fun heq => hh (congrFun heq 0).symm
  refine ⟨basisVec s₀ - basisVec s₁, fun hzero => ?_, ?_⟩
  · have h0 := congrFun hzero s₀; simp [basisVec, Pi.single_eq_of_ne hsne] at h0
  · rw [map_sub, gaugingMap_basisVec, gaugingMap_basisVec]
    rw [(coboundary_eq_iff s₀ s₁).mpr ⟨h, funext fun _ => by simp [s₀, s₁]⟩, sub_self]

theorem gaugingMap_comp_bondDiag (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (i : ZMod L) :
    (gaugingMap G L).comp (bondDiag G L i) = (linkDiag G L i).comp (gaugingMap G L) :=
  lin_ext fun ψ g => by
    simp only [LinearMap.comp_apply, gaugingMap_apply, bondDiag_apply, linkDiag_apply]
    by_cases hg : g i = 1
    · rw [if_pos hg]; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : coboundary s = g
      · have heq : s i = s (i + 1) := by
          have hi := congrFun hs i; rw [hg] at hi
          simpa [coboundary, mul_assoc] using congrArg (s i * ·) hi.symm
        simp [hs, heq]
      · simp [hs]
    · rw [if_neg hg]; refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : coboundary s = g
      · have hne : s i ≠ s (i + 1) := fun heq => hg (by rw [← congrFun hs i, coboundary, heq, inv_mul_cancel])
        simp [hs, hne]
      · simp [hs]

theorem gaugingMap_comp_siteFlip (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (i : ZMod L) (k : G) :
    (gaugingMap G L).comp (siteFlip G L i k) = (vertexShift G L i k⁻¹).comp (gaugingMap G L) :=
  lin_ext fun ψ g => by
    simp only [LinearMap.comp_apply, gaugingMap_apply, siteFlip_apply, vertexShift_apply, inv_inv]
    let e : SiteCfg G L ≃ SiteCfg G L :=
      { toFun := flipSiteCfg i k⁻¹, invFun := flipSiteCfg i k,
        left_inv := fun s => by rw [flipSiteCfg_mul, inv_mul_cancel, flipSiteCfg_one],
        right_inv := fun s => by rw [flipSiteCfg_mul, mul_inv_cancel, flipSiteCfg_one] }
    refine Fintype.sum_equiv e _ _ fun s => ?_
    have he : e s = flipSiteCfg i k⁻¹ s := rfl
    have hiff : coboundary s = g ↔ coboundary (flipSiteCfg i k⁻¹ s) = shiftCfg i k g := by
      rw [coboundary_flipSiteCfg, inv_inv]
      refine ⟨fun h => by rw [h], fun h => ?_⟩
      have := congrArg (shiftCfg i k⁻¹) h
      rwa [shiftCfg_mul, shiftCfg_mul, inv_mul_cancel, shiftCfg_one, shiftCfg_one] at this
    rw [he]
    by_cases hs : coboundary s = g
    · rw [if_pos hs, if_pos (hiff.mp hs)]
    · rw [if_neg hs, if_neg (mt hiff.mpr hs)]

theorem gaugingMap_comp_siteProj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (i : ZMod L) :
    (gaugingMap G L).comp (siteProj G L i) = (vertexProj G L i).comp (gaugingMap G L) := by
  unfold siteProj vertexProj
  rw [LinearMap.comp_smul, LinearMap.smul_comp, lin_comp_sum, lin_sum_comp]
  congr 1; simp_rw [gaugingMap_comp_siteFlip]; exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl

/-- **Exact Hamiltonian Intertwining:** `𝒦 ∘ H_primal(λ) = H_dual(λ) ∘ 𝒦` for all `λ : ℝ`. -/
theorem gaugingMap_comp_H_primal (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) :
    (gaugingMap G L).comp (H_primal G L lam) = (H_dual G L lam).comp (gaugingMap G L) := by
  unfold H_primal H_dual
  rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_neg, LinearMap.neg_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, lin_comp_sum, lin_sum_comp, lin_comp_sum, lin_sum_comp]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ => gaugingMap_comp_bondDiag G L i
  · congr 1; exact Finset.sum_congr rfl fun i _ => gaugingMap_comp_siteProj G L i

/-- **Adjoint Hamiltonian Intertwining:** `H_primal(λ) ∘ 𝒦† = 𝒦† ∘ H_dual(λ)` for all `λ : ℝ`. -/
theorem H_primal_comp_gaugingMap_adj (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) :
    (H_primal G L lam).comp (linAdjoint (gaugingMap G L)) =
      (linAdjoint (gaugingMap G L)).comp (H_dual G L lam) := by
  have h := congrArg linAdjoint (gaugingMap_comp_H_primal G L lam)
  rwa [linAdjoint_comp, linAdjoint_comp, linAdjoint_H_primal, linAdjoint_H_dual] at h

/-! ### 2. 1D Gauge Fixing, `H_SSB`, and Exact `Rep(G)` SSB Degeneracy `|Conj(G)|` -/

/-- Canonical link configuration placing `a : G` on seam link `-1` and `1` elsewhere. -/
def canonLink {G : Type*} [One G] {L : ℕ} (a : G) : LinkCfg G L :=
  fun e => if e = -1 then a else 1

private lemma holPrefix_canonLink_lt {G : Type*} [Monoid G] {L : ℕ} [NeZero L] (a : G) :
    ∀ n : ℕ, n < L → holPrefix (canonLink (L := L) a) n = 1
  | 0, _ => rfl
  | n + 1, hn => by
    have hne : (n : ZMod L) ≠ -1 := fun h => by
      have h0 : ((n + 1 : ℕ) : ZMod L) = 0 := by push_cast; rw [h]; ring
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hn, ZMod.val_zero] at hval; omega
    simp only [holPrefix, pathProd, canonLink, if_neg hne, mul_one]
    exact holPrefix_canonLink_lt a n (by omega)

theorem holonomy_canonLink {G : Type*} [Monoid G] {L : ℕ} [NeZero L] (a : G) :
    holonomy (canonLink (L := L) a) = a := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL : holPrefix (canonLink (L := L) a) L =
      holPrefix (canonLink (L := L) a) (L - 1) * canonLink (L := L) a ((L - 1 : ℕ) : ZMod L) := by
    cases L with | zero => omega | succ _ => rfl
  have hcast : ((L - 1 : ℕ) : ZMod L) = -1 := by rw [← zmod_neg_one_val, ZMod.natCast_zmod_val]
  rw [holonomy, hL, holPrefix_canonLink_lt a (L - 1) (by omega), hcast]
  simp [canonLink]

/-- Every link configuration `g` is gauge-equivalent to `canonLink (holonomy g)`. -/
theorem gaugeAct_canonLink_holonomy {G : Type*} [Group G] {L : ℕ} [NeZero L] (g : LinkCfg G L) :
    gaugeAct (fun v => (holPrefix g v.val)⁻¹) (canonLink (holonomy g)) = g := funext fun e => by
  by_cases he : e = -1
  · subst he
    have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hL : holonomy g = holPrefix g (L - 1) * g (-1) := by
      have h1 : holPrefix g L = holPrefix g (L - 1) * g ((L - 1 : ℕ) : ZMod L) := by
        cases L with | zero => omega | succ _ => rfl
      have hcast : ((L - 1 : ℕ) : ZMod L) = -1 := by rw [← zmod_neg_one_val, ZMod.natCast_zmod_val]
      rwa [hcast] at h1
    simp only [gaugeAct, canonLink, ite_true, neg_add_cancel, ZMod.val_zero, zmod_neg_one_val]
    have h0 : holPrefix g 0 = 1 := rfl
    rw [h0, inv_one, inv_one, mul_one, hL]; group
  · simp only [gaugeAct, canonLink, if_neg he, mul_one, zmod_val_add_one_of_ne_neg_one he, inv_inv]
    change (holPrefix g e.val)⁻¹ * (holPrefix g e.val * g ((e.val : ℕ) : ZMod L)) = g e
    rw [ZMod.natCast_zmod_val]; group

/-- Two 1D link configurations lie in the same gauge orbit iff their holonomies are conjugate. -/
theorem gaugeOrbit_iff_conjClasses {G : Type*} [Group G] {L : ℕ} [NeZero L] (g₁ g₂ : LinkCfg G L) :
    (∃ f : ZMod L → G, gaugeAct f g₁ = g₂) ↔
      ConjClasses.mk (holonomy g₁) = ConjClasses.mk (holonomy g₂) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨f 0, (holonomy_gaugeAct f g₁).symm⟩
  · rintro ⟨k, hk⟩
    let f₁ : ZMod L → G := fun v => (holPrefix g₁ v.val)⁻¹
    let f₂ : ZMod L → G := fun v => (holPrefix g₂ v.val)⁻¹
    have hconst : gaugeAct (fun _ : ZMod L => k) (canonLink (holonomy g₁)) = canonLink (holonomy g₂) := by
      funext e; simp only [gaugeAct, canonLink]; split_ifs <;> simp [hk]
    refine ⟨f₂ * (fun _ => k) * f₁⁻¹, ?_⟩
    rw [gaugeAct_mul, gaugeAct_mul]
    have hinv : gaugeAct f₁⁻¹ g₁ = canonLink (holonomy g₁) := by
      conv_lhs => rw [← gaugeAct_canonLink_holonomy g₁]
      rw [← gaugeAct_mul, inv_mul_cancel, gaugeAct_one]
    rw [hinv, hconst, gaugeAct_canonLink_holonomy]

/-- Dual `Rep(G)` spontaneous symmetry breaking Hamiltonian `H_SSB = -∑_v P_v`. -/
noncomputable def H_SSB (G : Type*) [Group G] [Fintype G] (L : ℕ) [NeZero L] : DualOp G L :=
  -(∑ v : ZMod L, vertexProj G L v)
/-- Exact ground-state energy `E₀ = -L` of `H_SSB`. -/
def groundEnergySSB (L : ℕ) : ℝ := -(L : ℝ)
/-- Ground-state subspace `{ψ | ∀ v, P_v ψ = ψ}` of `H_SSB`. -/
def groundSpaceSSB (G : Type*) [Group G] [Fintype G] (L : ℕ) : Submodule ℂ (DualHilb G L) where
  carrier := {ψ | ∀ v : ZMod L, vertexProj G L v ψ = ψ}
  add_mem' hψ hφ v := by rw [map_add, hψ v, hφ v]
  zero_mem' v := by simp
  smul_mem' _ _ hψ v := by rw [map_smul, hψ v]

theorem linAdjoint_H_SSB (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    linAdjoint (H_SSB G L) = H_SSB G L := by
  unfold H_SSB; rw [linAdjoint_neg, linAdjoint_sum]; simp only [linAdjoint_vertexProj]

lemma innerProd_self_proj {α : Type*} [Fintype α] [DecidableEq α]
    {P : Module.End ℂ (α → ℂ)} (hsq : P * P = P) (hadj : linAdjoint P = P) (ψ : α → ℂ) :
    innerProd ψ (P ψ) = innerProd (P ψ) (P ψ) := by
  have h1 : P (P ψ) = P ψ := by rw [← Module.End.mul_apply, hsq]
  calc innerProd ψ (P ψ) = innerProd ψ (linAdjoint P (P ψ)) := by rw [hadj, h1]
    _ = innerProd (P ψ) (P ψ) := (innerProd_linAdjoint P ψ (P ψ)).symm

lemma innerProd_one_sub_proj {α : Type*} [Fintype α] [DecidableEq α]
    {P : Module.End ℂ (α → ℂ)} (hsq : P * P = P) (hadj : linAdjoint P = P) (ψ : α → ℂ) :
    innerProd (ψ - P ψ) (ψ - P ψ) = innerProd ψ ((1 - P) ψ) ∧
    innerProd ψ ((1 - P) ψ) = innerProd ψ ψ - innerProd (P ψ) (P ψ) := by
  have h1 : P (P ψ) = P ψ := by rw [← Module.End.mul_apply, hsq]
  have h2 : innerProd (P ψ) (ψ - P ψ) = 0 := by
    rw [innerProd_linAdjoint, hadj, map_sub, h1, sub_self]; simp [innerProd]
  have h3 : innerProd ψ ((1 - P) ψ) = innerProd ψ (ψ - P ψ) := rfl
  rw [h3, innerProd_sub_left, h2, sub_zero, innerProd_sub_right, innerProd_self_proj hsq hadj]
  exact ⟨rfl, rfl⟩

lemma innerProd_proj_re_le {α : Type*} [Fintype α] [DecidableEq α]
    {P : Module.End ℂ (α → ℂ)} (hsq : P * P = P) (hadj : linAdjoint P = P) (ψ : α → ℂ) :
    (innerProd (P ψ) (P ψ)).re ≤ (innerProd ψ ψ).re := by
  have h := (innerProd_one_sub_proj hsq hadj ψ).1.trans (innerProd_one_sub_proj hsq hadj ψ).2
  have hnonneg := innerProd_self_re_nonneg (ψ - P ψ)
  rw [h, Complex.sub_re] at hnonneg; linarith

/-- Exact ground-state eigenvalue characterization: `ψ ∈ groundSpaceSSB ↔ H_SSB ψ = E₀ • ψ`. -/
theorem mem_groundSpaceSSB_iff_eigenvalue {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {L : ℕ} [NeZero L] (ψ : DualHilb G L) :
    ψ ∈ groundSpaceSSB G L ↔ H_SSB G L ψ = (groundEnergySSB L : ℂ) • ψ := by
  constructor
  · intro hψ
    have hv : ∀ v : ZMod L, vertexProj G L v ψ = ψ := hψ
    simp only [H_SSB, groundEnergySSB, LinearMap.neg_apply, LinearMap.sum_apply]
    simp_rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card]
    ext g; simp
  · intro heig v
    have hdiff : ∑ u : ZMod L, (innerProd (ψ - vertexProj G L u ψ) (ψ - vertexProj G L u ψ)).re = 0 := by
      have hterm : ∀ u : ZMod L, innerProd (ψ - vertexProj G L u ψ) (ψ - vertexProj G L u ψ) =
          innerProd ψ ψ - innerProd ψ (vertexProj G L u ψ) := fun u => by
        rw [(innerProd_one_sub_proj (vertexProj_sq G L u) (linAdjoint_vertexProj G L u) ψ).1,
          (innerProd_one_sub_proj (vertexProj_sq G L u) (linAdjoint_vertexProj G L u) ψ).2,
          innerProd_self_proj (vertexProj_sq G L u) (linAdjoint_vertexProj G L u) ψ]
      have hsumC : ∑ u : ZMod L, innerProd (ψ - vertexProj G L u ψ) (ψ - vertexProj G L u ψ) = 0 := by
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, ← innerProd_sum_right]
        have hH : ∑ u : ZMod L, vertexProj G L u ψ = (L : ℂ) • ψ := by
          have := congrArg (- ·) heig
          simpa [H_SSB, groundEnergySSB, LinearMap.sum_apply] using this
        rw [hH, innerProd_smul_right, sub_self]
      rw [← Complex.re_sum, hsumC, Complex.zero_re]
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => innerProd_self_re_nonneg _).mp hdiff v (Finset.mem_univ v)
    exact (sub_eq_zero.mp ((innerProd_self_re_eq_zero_iff _).mp hv0)).symm

/-- Every ground state of `H_SSB` is strictly invariant under all local gauge transformations. -/
theorem groundSpaceSSB_gauge_inv {G : Type*} [Group G] [Fintype G] {L : ℕ} [NeZero L]
    {ψ : DualHilb G L} (hψ : ψ ∈ groundSpaceSSB G L) (f : ZMod L → G) (g : LinkCfg G L) :
    ψ (gaugeAct f g) = ψ g := by
  have hv_inv : ∀ (v : ZMod L) (h : G) (g' : LinkCfg G L), ψ (shiftCfg v h g') = ψ g' := by
    intro v h g'; have h1 := congrFun (hψ v) (shiftCfg v h g'); have h2 := congrFun (hψ v) g'
    rw [← h1, ← h2, vertexProj_apply_eq_sum, vertexProj_apply_eq_sum]; congr 1; simp_rw [shiftCfg_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl
  let restrictF (S : Finset (ZMod L)) : ZMod L → G := fun w => if w ∈ S then f w else 1
  have hind : ∀ S : Finset (ZMod L), ∀ g', ψ (gaugeAct (restrictF S) g') = ψ g' := by
    intro S; induction S using Finset.induction_on with
    | empty => intro g'; have h1 : restrictF ∅ = (1 : ZMod L → G) := by funext w; simp [restrictF]
               rw [h1, gaugeAct_one]
    | insert v S hv ih =>
      intro g'
      have hmul : restrictF (insert v S) = vertexGauge v (f v) * restrictF S := by
        funext w; by_cases hw : w = v
        · subst hw; simp [restrictF, vertexGauge, hv]
        · simp [restrictF, vertexGauge, hw]
      rw [hmul, gaugeAct_mul]; exact (hv_inv v (f v) _).trans (ih g')
  have huniv : restrictF Finset.univ = f := by funext w; simp [restrictF]
  simpa [huniv] using hind Finset.univ g

/-- Exact class-function characterization: `ψ ∈ groundSpaceSSB G L` iff `ψ g` depends only on
the conjugacy class `ConjClasses.mk (holonomy g)`. -/
theorem mem_groundSpaceSSB_iff_classFun {G : Type*} [Group G] [Fintype G] {L : ℕ} [NeZero L]
    (ψ : DualHilb G L) :
    ψ ∈ groundSpaceSSB G L ↔
      ∀ g₁ g₂ : LinkCfg G L, ConjClasses.mk (holonomy g₁) = ConjClasses.mk (holonomy g₂) → ψ g₁ = ψ g₂ := by
  constructor
  · intro hψ g₁ g₂ hconj
    rcases (gaugeOrbit_iff_conjClasses g₁ g₂).mpr hconj with ⟨f, rfl⟩
    exact (groundSpaceSSB_gauge_inv hψ f g₁).symm
  · intro hclass v; funext g
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : ∀ h : G, ψ (shiftCfg v h g) = ψ g := fun h => hclass _ _ <| by
      rw [shiftCfg, holonomy_gaugeAct, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨(vertexGauge v h 0)⁻¹, by group⟩
    simp only [vertexProj_apply_eq_sum, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]

/-- Canonical ground-state basis vector supported on conjugacy class `C : ConjClasses G`. -/
noncomputable def gsVecSSB (G : Type*) [Group G] (L : ℕ) (C : ConjClasses G) : DualHilb G L := by
  classical
  exact fun g => if ConjClasses.mk (holonomy g) = C then 1 else 0

theorem gsVecSSB_mem_groundSpaceSSB {G : Type*} [Group G] [Fintype G] {L : ℕ} [NeZero L]
    (C : ConjClasses G) : gsVecSSB G L C ∈ groundSpaceSSB G L :=
  (mem_groundSpaceSSB_iff_classFun _).mpr fun g₁ g₂ hconj => by
    classical simp [gsVecSSB, hconj]

theorem gsVecSSB_ne_zero {G : Type*} [Group G] {L : ℕ} [NeZero L] (C : ConjClasses G) :
    gsVecSSB G L C ≠ 0 := by
  classical
  rcases ConjClasses.exists_rep C with ⟨a, rfl⟩
  intro hzero
  have h1 := congrFun hzero (canonLink (L := L) a)
  simp [gsVecSSB, holonomy_canonLink] at h1

/-- Eigenvalue action of any class-function MPO `W_χ` on the canonical ground state `|ψ_{⟦a⟧}⟩`. -/
theorem mpoOp_gsVecSSB {G : Type*} [Group G] {L : ℕ} [NeZero L] {χ : G → ℂ} (hχ : IsClassFun χ) (a : G) :
    mpoOp G L χ (gsVecSSB G L (ConjClasses.mk a)) = χ a • gsVecSSB G L (ConjClasses.mk a) := by
  classical
  funext g; simp only [mpoOp_apply, Pi.smul_apply, smul_eq_mul, gsVecSSB]
  split_ifs with h
  · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
    rcases h with ⟨k, hk⟩; rw [mul_one, mul_one, ← hk, hχ]
  · simp

/-- Explicit linear isomorphism `groundSpaceSSB G L ≃ₗ[ℂ] (ConjClasses G → ℂ)`. -/
noncomputable def groundSpaceEquivSSB (G : Type*) [Group G] [Fintype G] (L : ℕ) [NeZero L] :
    groundSpaceSSB G L ≃ₗ[ℂ] (ConjClasses G → ℂ) where
  toFun ψ C := Quotient.lift (fun a : G => ψ.1 (canonLink (L := L) a)) (fun a b hab => by
    have hmk : ConjClasses.mk (holonomy (canonLink (L := L) a)) =
        ConjClasses.mk (holonomy (canonLink (L := L) b)) := by
      rw [holonomy_canonLink, holonomy_canonLink, ConjClasses.mk_eq_mk_iff_isConj]; exact hab
    exact (mem_groundSpaceSSB_iff_classFun ψ.1).mp ψ.2 _ _ hmk) C
  map_add' _ _ := funext fun C => Quotient.inductionOn C fun _ => rfl
  map_smul' _ _ := funext fun C => Quotient.inductionOn C fun _ => rfl
  invFun c := ⟨fun g => c (ConjClasses.mk (holonomy g)),
    (mem_groundSpaceSSB_iff_classFun _).mpr fun _ _ h => by rw [h]⟩
  left_inv ψ := Subtype.ext <| funext fun g => by
    have hmk : ConjClasses.mk (holonomy (canonLink (L := L) (holonomy g))) = ConjClasses.mk (holonomy g) := by
      rw [holonomy_canonLink]
    exact (mem_groundSpaceSSB_iff_classFun ψ.1).mp ψ.2 _ _ hmk
  right_inv c := funext fun C => Quotient.inductionOn C fun a => by
    change c (ConjClasses.mk (holonomy (canonLink (L := L) a))) = c (ConjClasses.mk a)
    rw [holonomy_canonLink]

/-- **Exact `Rep(G)` SSB Ground-State Degeneracy:**
For every finite group `G` and chain length `L ≥ 1`, `finrank ℂ (groundSpaceSSB G L) = |Conj(G)|`. -/
theorem finrank_groundSpaceSSB (G : Type*) [Group G] [Fintype G] [Fintype (ConjClasses G)]
    (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB G L) = Fintype.card (ConjClasses G) := by
  rw [(groundSpaceEquivSSB G L).finrank_eq, Module.finrank_pi]

end EverythingIsALie.GeneralizedSymmetries.RepGChainDuality
