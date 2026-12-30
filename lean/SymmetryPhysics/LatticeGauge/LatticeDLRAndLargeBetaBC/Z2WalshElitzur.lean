/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaTorusBC

/-!
# Large-`β` 4D `ℤ₂` Zero-Frustration Boundary-Condition Independence for All Local Observables

Proves throughout the explicit deconfined polymer window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`
that for **EVERY** bounded local link observable `F : LocalLinkObsG (ZMod 2)` (both gauge-invariant
Wilson loops and non-gauge-invariant local observables), finite-volume expectations under the three
**zero-frustration boundary conditions**:

1. **Free boundary conditions** (`z2LocalBoxExpectFree`),
2. **Cold / fixed `+1` boundary conditions** (`z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β`),
3. **Periodic 4-torus `T⁴(L)` boundary conditions** (`z2LocalTorusExpect L β`), explicitly summing
   over **ALL** link configurations including **ALL** `2^4 = 16` flat holonomy sectors (`torusGaugeKer L`),

converge to the **EXACT SAME** infinite-volume expectation `z2LargeBetaInfExpect β F` (matching
`z2BulkWilson β J` on every closed `ℤ₂` 1-chain `J : ClosedChainZ2` and vanishing identically on
every non-gauge-invariant Walsh mode via exact single-site Elitzur gauge-flip symmetry).

### Critical Scope & Honesty Disclaimer
- This theorem covers **zero-frustration boundary conditions only** (free, cold `+1`, and periodic
  `T⁴(L)` summing over all flat holonomy sectors).
- It does **NOT** prove uniqueness of the infinite-volume Gibbs state at large `β`.
- Arbitrary frustrated fixed boundary configurations (for instance, boundary values forcing a vortex
  sheet or nonzero mod-2 boundary flux through the box) are **NOT** covered.

Includes concrete non-vacuous witnesses at `β = 20` (`2^34 * exp (-40) < 1`): single plaquette
(`1 × 1`), general `R × T` Wilson loop, non-planar 6-link `bentCornerChainZ2` (strictly positive
deconfined limit), and a non-gauge-invariant single-link observable (exact `0` across all three BCs).
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

local instance instTopZMod2LB : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2LB : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2LB : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Finite Walsh–Fourier Expansion on `(ZMod 2)^S` -/

/-- The mod-2 1-chain whose support is a given finite link set `A : Finset LinkZ4`. -/
def chainOfFinset (A : Finset LinkZ4) : ChainZ2Z4 :=
  ∑ e ∈ A, Finsupp.single e (1 : ZMod 2)

lemma chainOfFinset_apply (A : Finset LinkZ4) (e : LinkZ4) :
    chainOfFinset A e = if e ∈ A then 1 else 0 := by
  unfold chainOfFinset
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases he : e ∈ A
  · rw [if_pos he, Finset.sum_eq_single e (fun b _ hbe => if_neg hbe) (fun h => absurd he h), if_pos rfl]
  · rw [if_neg he]; exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = e) => he (h ▸ hb))

lemma support_chainOfFinset (A : Finset LinkZ4) : (chainOfFinset A).support = A := by
  ext e; rw [Finsupp.mem_support_iff, chainOfFinset_apply]; by_cases h : e ∈ A <;> simp [h]

lemma chainOfFinset_support_eq (J : ChainZ2Z4) : chainOfFinset J.support = J := by
  ext e; rw [chainOfFinset_apply]
  by_cases he : e ∈ J.support
  · rw [if_pos he]; exact ((z2_cases (J e)).resolve_left (Finsupp.mem_support_iff.mp he)).symm
  · rw [if_neg he]; exact (Finsupp.notMem_support_iff.mp he).symm

/-- Walsh–Fourier coefficient of `F : LocalLinkObsG (ZMod 2)` on `A ⊆ F.supp`. -/
def walshCoeff (F : LocalLinkObsG (ZMod 2)) (A : Finset LinkZ4) : ℝ :=
  ((1 / 2 : ℝ) ^ F.supp.card) *
    ∑ σ : F.supp → ZMod 2,
      F.fn (fun e => if h : e ∈ F.supp then σ ⟨e, h⟩ else 0) *
        ∏ e ∈ A, z2Spin (if h : e ∈ F.supp then σ ⟨e, h⟩ else 0)

lemma sum_powerset_prod_z2Spin (S : Finset LinkZ4) (x : LinkZ4 → ZMod 2) :
    (∑ A ∈ S.powerset, ∏ e ∈ A, z2Spin (x e)) =
      if ∀ e ∈ S, x e = 0 then (2 : ℝ) ^ S.card else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hPow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) :=
      Finset.powerset_insert s a
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun A hA1 hA2 => by
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))
    have hInj : Set.InjOn (insert a) (s.powerset : Set (Finset LinkZ4)) := fun A hA B hB hEq => by
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hA) h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hB) h)
      have := congrArg (fun T : Finset LinkZ4 => T.erase a) hEq
      rwa [Finset.erase_insert haA, Finset.erase_insert haB] at this
    rw [hPow, Finset.sum_union hDisj, Finset.sum_image hInj]
    have hImg : (∑ B ∈ s.powerset, ∏ e ∈ insert a B, z2Spin (x e)) =
        z2Spin (x a) * ∑ B ∈ s.powerset, ∏ e ∈ B, z2Spin (x e) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hB h))]
    rw [hImg, ← one_add_mul, ih, Finset.card_insert_of_notMem ha]
    rcases z2_cases (x a) with hxa | hxa
    · simp only [hxa, z2Spin_zero, Finset.mem_insert, forall_eq_or_imp, true_and]
      split_ifs <;> ring
    · simp only [hxa, z2Spin_one, Finset.mem_insert, forall_eq_or_imp, one_ne_zero, false_and, ↓reduceIte]
      ring

/-- Exact finite Walsh–Fourier expansion of any `F : LocalLinkObsG (ZMod 2)` as a finite linear
combination of Wilson-loop observables `z2WilsonLoopObs (chainOfFinset A)` over `A ⊆ F.supp`. -/
theorem walsh_fourier_expansion (F : LocalLinkObsG (ZMod 2)) (ω : LinkZ4 → ZMod 2) :
    F.fn ω = ∑ A ∈ F.supp.powerset, walshCoeff F A * (z2WilsonLoopObs (chainOfFinset A)).fn ω := by
  let extσ : (F.supp → ZMod 2) → LinkZ4 → ZMod 2 := fun σ e => if h : e ∈ F.supp then σ ⟨e, h⟩ else 0
  have hRHS : (∑ A ∈ F.supp.powerset, walshCoeff F A * (z2WilsonLoopObs (chainOfFinset A)).fn ω) =
      ((1 / 2 : ℝ) ^ F.supp.card) *
        ∑ σ : F.supp → ZMod 2, F.fn (extσ σ) *
          ∑ A ∈ F.supp.powerset, ∏ e ∈ A, z2Spin (extσ σ e + ω e) := by
    simp only [walshCoeff, z2WilsonLoopObs, support_chainOfFinset, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun e _ => (z2Spin_add (extσ σ e) (ω e)).symm
  rw [hRHS]
  have hSum : ∀ σ : F.supp → ZMod 2,
      (∑ A ∈ F.supp.powerset, ∏ e ∈ A, z2Spin (extσ σ e + ω e)) =
        if σ = fun e => ω e.1 then (2 : ℝ) ^ F.supp.card else 0 := fun σ => by
    rw [sum_powerset_prod_z2Spin]
    refine if_congr ⟨fun h => funext fun ⟨e, he⟩ => ?_, fun h e he => ?_⟩ rfl rfl
    · have h0 := h e he; dsimp only [extσ] at h0; rw [dif_pos he] at h0
      calc σ ⟨e, he⟩ = (σ ⟨e, he⟩ + ω e) + ω e := by rw [add_assoc, z2_add_self, add_zero]
        _ = ω e := by rw [h0, zero_add]
    · subst h; dsimp only [extσ]; rw [dif_pos he, z2_add_self]
  rw [Finset.sum_congr rfl fun σ _ => by rw [hSum σ, mul_ite, mul_zero], Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ← mul_assoc, mul_right_comm ((1 / 2 : ℝ) ^ F.supp.card), ← mul_pow]
  norm_num
  exact F.dep ω (extσ (fun e => ω e.1)) fun e he => by dsimp only [extσ]; rw [dif_pos he]

lemma walshCoeff_wilsonLoop (J : ChainZ2Z4) {A : Finset LinkZ4} (hA : A ⊆ J.support) :
    walshCoeff (z2WilsonLoopObs J) A = if A = J.support then 1 else 0 := by
  let extσ : (J.support → ZMod 2) → LinkZ4 → ZMod 2 := fun σ e => if h : e ∈ J.support then σ ⟨e, h⟩ else 0
  unfold walshCoeff
  by_cases hAJ : A = J.support
  · subst hAJ
    have hS : (∑ σ : J.support → ZMod 2,
        (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ J.support, z2Spin (extσ σ e)) = (2 : ℝ) ^ J.support.card := by
      have h1 : ∀ σ : J.support → ZMod 2,
          (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ J.support, z2Spin (extσ σ e) = 1 := fun σ => by
        dsimp only [z2WilsonLoopObs]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun e _ => by rcases z2_cases (extσ σ e) with h | h <;> simp [z2Spin, h]
      rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_coe]; simp
    rw [if_pos rfl]
    change ((1 / 2 : ℝ) ^ J.support.card) *
        (∑ σ : J.support → ZMod 2, (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ J.support, z2Spin (extσ σ e)) = 1
    rw [hS, ← mul_pow]; norm_num
  · rw [if_neg hAJ]
    obtain ⟨e₀, he₀⟩ : (J.support \ A).Nonempty := Finset.nonempty_of_ne_empty fun hE =>
      hAJ (Finset.Subset.antisymm hA (Finset.sdiff_eq_empty_iff_subset.mp hE))
    have he₀J : e₀ ∈ J.support := (Finset.mem_sdiff.mp he₀).1
    have he₀A : e₀ ∉ A := (Finset.mem_sdiff.mp he₀).2
    let flip : (J.support → ZMod 2) → (J.support → ZMod 2) := fun σ e =>
      if e = ⟨e₀, he₀J⟩ then σ e + 1 else σ e
    have hFlipInv : ∀ σ, flip (flip σ) = σ := fun σ => funext fun e => by
      dsimp only [flip]; split_ifs <;> simp [add_assoc, z2_add_self]
    have hFlipNeg : ∀ σ : J.support → ZMod 2,
        (z2WilsonLoopObs J).fn (extσ (flip σ)) * ∏ e ∈ A, z2Spin (extσ (flip σ) e) =
        -((z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ A, z2Spin (extσ σ e)) := fun σ => by
      have hAeq : ∏ e ∈ A, z2Spin (extσ (flip σ) e) = ∏ e ∈ A, z2Spin (extσ σ e) :=
        Finset.prod_congr rfl fun e he => by
          dsimp only [extσ, flip]; rw [dif_pos (hA he), dif_pos (hA he)]
          have hne : (⟨e, hA he⟩ : J.support) ≠ ⟨e₀, he₀J⟩ := fun h => he₀A (Subtype.mk.inj h ▸ he)
          rw [if_neg hne]
      have hJneg : (z2WilsonLoopObs J).fn (extσ (flip σ)) = -((z2WilsonLoopObs J).fn (extσ σ)) := by
        dsimp only [z2WilsonLoopObs]
        rw [← Finset.mul_prod_erase J.support _ he₀J, ← Finset.mul_prod_erase J.support _ he₀J]
        have hRest : ∏ e ∈ J.support.erase e₀, z2Spin (extσ (flip σ) e) =
            ∏ e ∈ J.support.erase e₀, z2Spin (extσ σ e) := Finset.prod_congr rfl fun e he => by
          rcases Finset.mem_erase.mp he with ⟨hne, heJ⟩
          dsimp only [extσ, flip]; rw [dif_pos heJ, dif_pos heJ, if_neg (fun h => hne (congrArg Subtype.val h))]
        have hHead : z2Spin (extσ (flip σ) e₀) = -z2Spin (extσ σ e₀) := by
          dsimp only [extσ, flip]; rw [dif_pos he₀J, dif_pos he₀J, if_pos rfl, z2Spin_add, z2Spin_one]; ring
        rw [hRest, hHead]; ring
      rw [hAeq, hJneg]; ring
    have hSumZero : (∑ σ : J.support → ZMod 2,
        (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ A, z2Spin (extσ σ e)) = 0 := by
      have hSwap : (∑ σ : J.support → ZMod 2,
          (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ A, z2Spin (extσ σ e)) =
          ∑ σ : J.support → ZMod 2,
            (z2WilsonLoopObs J).fn (extσ (flip σ)) * ∏ e ∈ A, z2Spin (extσ (flip σ) e) :=
        (Finset.sum_bij (fun σ _ => flip σ) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg flip h; rwa [hFlipInv, hFlipInv] at this)
          (fun b _ => ⟨flip b, Finset.mem_univ _, hFlipInv b⟩) (fun _ _ => rfl)).symm
      rw [Finset.sum_congr rfl fun σ _ => hFlipNeg σ, Finset.sum_neg_distrib] at hSwap
      linarith
    change ((1 / 2 : ℝ) ^ J.support.card) *
        (∑ σ : J.support → ZMod 2, (z2WilsonLoopObs J).fn (extσ σ) * ∏ e ∈ A, z2Spin (extσ σ e)) = 0
    rw [hSumZero, mul_zero]

/-! ### 2. Exact Single-Site Elitzur Gauge-Flip Vanishing Across Free, Cold-`+1`, and Torus `T⁴(L)` BCs -/

private lemma divChainZ2_chainOfFinset_eq (A : Finset LinkZ4) (v : SiteZ4) :
    divChainZ2 (chainOfFinset A) v =
      ∑ e ∈ A, if e.2 = v ∨ stepZ4 e.2 e.1 = v then (1 : ZMod 2) else 0 := by
  let inc : Finset LinkZ4 := Finset.univ.biUnion fun μ : Fin 4 => {(μ, unstepZ4 v μ), (μ, v)}
  have hIncIff : ∀ e : LinkZ4, e ∈ inc ↔ e.2 = v ∨ stepZ4 e.2 e.1 = v := fun e => by
    simp only [inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rcases e with ⟨μ, x⟩
    constructor
    · rintro ⟨ν, h | h⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr (stepZ4_unstepZ4 v μ)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inl rfl
    · rintro (rfl | h)
      · exact ⟨μ, Or.inr rfl⟩
      · exact ⟨μ, Or.inl (Prod.ext rfl (by rw [← h, unstepZ4_stepZ4]))⟩
  have hRHS : (∑ e ∈ A, if e.2 = v ∨ stepZ4 e.2 e.1 = v then (1 : ZMod 2) else 0) =
      ∑ e ∈ inc, if e ∈ A then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_congr rfl fun e _ => if_congr (hIncIff e).symm rfl rfl, ← Finset.sum_filter,
        ← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp only [Finset.mem_filter]; exact and_comm) fun _ _ => rfl
  rw [hRHS]
  unfold divChainZ2
  have hPairDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4))
      (fun μ : Fin 4 => ({(μ, unstepZ4 v μ), (μ, v)} : Finset LinkZ4)) := fun μ₁ _ μ₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hne (congrArg Prod.fst h)
  rw [Finset.sum_biUnion hPairDisj]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hNe : (μ, unstepZ4 v μ) ≠ (μ, v) := fun h =>
    (stepZ4_ne_self (unstepZ4 v μ) μ) (by rw [stepZ4_unstepZ4]; exact (congrArg Prod.snd h).symm)
  rw [Finset.sum_insert (by simp [hNe]), Finset.sum_singleton, chainOfFinset_apply, chainOfFinset_apply]

/-- Exact Elitzur vanishing of non-closed `A` under **free BC** and **cold-`+1` BC** whenever `A`
lies at margin `≥ 2` from `∂[lo, lo + L]`. -/
lemma z2_elitzur_vanishing_box {lo : SiteZ4} {L : Fin 4 → ℕ} {A : Finset LinkZ4}
    (hNotClosed : chainOfFinset A ∉ ClosedChainZ2)
    (hMarg : ∀ e ∈ A, ∀ ρ : Fin 4, lo ρ + 2 ≤ e.2 ρ ∧ e.2 ρ + 3 ≤ lo ρ + (L ρ : ℤ)) (β : ℝ) :
    z2LocalBoxExpectFree lo L β (z2WilsonLoopObs (chainOfFinset A)) = 0 ∧
    z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs (chainOfFinset A)) = 0 := by
  have hExV : ∃ v : SiteZ4, divChainZ2 (chainOfFinset A) v = 1 := by
    by_contra hAll; push Not at hAll
    exact hNotClosed fun v => (z2_cases _).resolve_right (hAll v)
  rcases hExV with ⟨v, hv⟩
  -- `v` must be an endpoint of some `e ∈ A`, hence `lo ρ + 2 ≤ v ρ ≤ lo ρ + L ρ - 2`
  have hVIn : ∀ ρ : Fin 4, lo ρ + 2 ≤ v ρ ∧ v ρ + 2 ≤ lo ρ + (L ρ : ℤ) := by
    have hHit : ∃ e ∈ A, e.2 = v ∨ stepZ4 e.2 e.1 = v := by
      by_contra hNo; push Not at hNo
      rw [divChainZ2_chainOfFinset_eq] at hv
      have h0 : (∑ e ∈ A, if e.2 = v ∨ stepZ4 e.2 e.1 = v then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => if_neg (by intro h; rcases h with h1 | h2; exact (hNo e he).1 h1; exact (hNo e he).2 h2)
      rw [h0] at hv; exact zero_ne_one hv
    rcases hHit with ⟨e, heA, heV | heV⟩ <;> intro ρ
    · have := hMarg e heA ρ; rw [← heV]; omega
    · have := hMarg e heA ρ; rw [← heV]; unfold stepZ4
      by_cases h : ρ = e.1
      · subst ρ; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne h]; omega
  let isIncBox (e : Link4D L) : Prop :=
    (shiftedEmbedLink4D lo e).2 = v ∨ stepZ4 (shiftedEmbedLink4D lo e).2 (shiftedEmbedLink4D lo e).1 = v
  let flipBox : Z2Config4D L → Z2Config4D L := fun U e =>
    U e + if isIncBox e then 1 else 0
  have hFlipInv : ∀ U, flipBox (flipBox U) = U := fun U => funext fun e => by
    dsimp only [flipBox]; split_ifs <;> simp [add_assoc, z2_add_self]
  -- No link flipped by `flipBox` belongs to `boxBoundaryLinks L`
  have hIncNotBdry : ∀ e : Link4D L, isIncBox e → e ∉ boxBoundaryLinks L := fun e he heB => by
    rcases (Finset.mem_filter.mp heB).2 with ⟨ρ, h0 | hL | ⟨hEq, hL1⟩⟩
    · have hV := hVIn ρ; rcases he with h1 | h2
      · have := congrFun h1 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, h0] at this; omega
      · have := congrFun h2 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, stepZ4] at this
        by_cases hρe : ρ = e.1
        · subst ρ; simp only [Function.update_self, h0] at this; omega
        · simp only [Function.update_of_ne hρe, shiftSiteZ4, embedSite4D, h0] at this; omega
    · have hV := hVIn ρ; rcases he with h1 | h2
      · have := congrFun h1 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, hL] at this; omega
      · have := congrFun h2 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, stepZ4] at this
        by_cases hρe : ρ = e.1
        · subst ρ; simp only [Function.update_self, hL] at this; omega
        · simp only [Function.update_of_ne hρe, shiftSiteZ4, embedSite4D, hL] at this; omega
    · have hV := hVIn ρ; rcases he with h1 | h2
      · have := congrFun h1 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at this; omega
      · have := congrFun h2 ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, stepZ4] at this
        subst ρ; simp only [Function.update_self] at this; omega
  -- `flipBox` preserves `plaqZ2_4D` (hence `glWeight`)
  have hFlipPlaq : ∀ U p, plaqZ2_4D (flipBox U) p = plaqZ2_4D U p := fun U p => by
    let ψ : SiteZ4 → ZMod 2 := fun x => if x = v then 1 else 0
    let U_ext : LinkZ4 → ZMod 2 := extendBoxG lo U 0
    let U_fl : LinkZ4 → ZMod 2 := fun e => U_ext e + ψ (stepZ4 e.2 e.1) + ψ e.2
    have hEqEmb : ∀ e : Link4D L, U_fl (shiftedEmbedLink4D lo e) = flipBox U e := fun e => by
      dsimp only [U_fl, U_ext, flipBox, isIncBox, ψ]
      rw [extendBoxG_apply_emb]
      have hNe : stepZ4 (shiftedEmbedLink4D lo e).2 (shiftedEmbedLink4D lo e).1 ≠ (shiftedEmbedLink4D lo e).2 :=
        stepZ4_ne_self _ _
      by_cases h1 : (shiftedEmbedLink4D lo e).2 = v
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg (h1 ▸ hNe)]; ring
      · by_cases h2 : stepZ4 (shiftedEmbedLink4D lo e).2 (shiftedEmbedLink4D lo e).1 = v
        · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1]; ring
        · rw [if_neg h2, if_neg h1, if_neg (by tauto)]; ring
    have hCurl : plaqZ2Z4 U_fl (shiftedEmbedPlaq4D lo p) = plaqZ2Z4 U_ext (shiftedEmbedPlaq4D lo p) := by
      rcases shiftedEmbedPlaq4D lo p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
      have hComm : stepZ4 (stepZ4 x μ) ν = stepZ4 (stepZ4 x ν) μ := funext fun ρ => by
        by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
        · subst h1; subst h2; rfl
        · subst h1; simp [stepZ4, Function.update_of_ne h2]
        · subst h2; simp [stepZ4, Function.update_of_ne h1]
        · simp [stepZ4, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [plaqZ2Z4_eq_four' U_fl μ ν hlt x, plaqZ2Z4_eq_four' U_ext μ ν hlt x]
      dsimp only [U_fl]; rw [hComm]
      linear_combination z2_add_self (ψ x) + z2_add_self (ψ (stepZ4 x μ)) +
        z2_add_self (ψ (stepZ4 x ν)) + z2_add_self (ψ (stepZ4 (stepZ4 x ν) μ))
    calc plaqZ2_4D (flipBox U) p
        = ∑ e ∈ (plaq4DEdges p).map (shiftedEmbedLink4D lo), U_fl e := by
          rw [Finset.sum_map]; exact Finset.sum_congr rfl fun e _ => (hEqEmb e).symm
      _ = plaqZ2Z4 U_fl (shiftedEmbedPlaq4D lo p) := by rw [← plaqEdgesZ4_shiftedEmbedPlaq4D]; rfl
      _ = plaqZ2Z4 U_ext (shiftedEmbedPlaq4D lo p) := hCurl
      _ = plaqZ2_4D U p := by
          unfold plaqZ2Z4 plaqZ2_4D; rw [plaqEdgesZ4_shiftedEmbedPlaq4D, Finset.sum_map]
          exact Finset.sum_congr rfl fun e _ => extendBoxG_apply_emb lo U 0 e
  have hFlipWt : ∀ U, glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (flipBox U) =
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U := fun U => by
    rw [glWeight_z2_eq_lowTemp β (flipBox U), glWeight_z2_eq_lowTemp β U]
    have hExc : excitedPlaqs4D (flipBox U) = excitedPlaqs4D U := by
      ext p; simp only [excitedPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and, hFlipPlaq]
    rw [hExc]
  -- `flipBox` negates `W_A (extendBoxG lo U 0)`
  have hFlipObs : ∀ U, (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo (flipBox U) 0) =
      -((z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo U 0)) := fun U => by
    dsimp only [z2WilsonLoopObs]; rw [support_chainOfFinset]
    have hPoint : ∀ e ∈ A, z2Spin (extendBoxG lo (flipBox U) 0 e) =
        z2Spin (if e.2 = v ∨ stepZ4 e.2 e.1 = v then 1 else 0) * z2Spin (extendBoxG lo U 0 e) := fun e heA => by
      rcases e with ⟨μ, w⟩
      have hM : ∀ ρ : Fin 4, lo ρ + 2 ≤ w ρ ∧ w ρ + 3 ≤ lo ρ + (L ρ : ℤ) := hMarg (μ, w) heA
      let vBox : Site4D L := fun ρ => ⟨(w ρ - lo ρ).toNat, by have := hM ρ; omega⟩
      have hLt : (vBox μ).val < L μ := by have := hM μ; dsimp only [vBox]; omega
      let eBox : Link4D L := ⟨μ, ⟨vBox, hLt⟩⟩
      have hEmb : shiftedEmbedLink4D lo eBox = (μ, w) := Prod.ext rfl (funext fun ρ => by
        simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, eBox, vBox]; have := hM ρ; omega)
      rw [← hEmb, extendBoxG_apply_emb, extendBoxG_apply_emb]
      dsimp only [flipBox, isIncBox]; rw [hEmb, z2Spin_add, mul_comm]
    rw [Finset.prod_congr rfl hPoint, Finset.prod_mul_distrib, ← z2Spin_sum, ← divChainZ2_chainOfFinset_eq,
        hv, z2Spin_one, neg_one_mul]
  -- Symmetry `∑ U, g (flipBox U) = ∑ U, g U` kills both free-BC and cold-`+1`-BC numerators!
  have hSwapSum : ∀ g : Z2Config4D L → ℝ, (∀ U, g (flipBox U) = -g U) → ∑ U : Z2Config4D L, g U = 0 := fun g hg => by
    have hEq : ∑ U : Z2Config4D L, g U = ∑ U : Z2Config4D L, g (flipBox U) :=
      (Finset.sum_bij (fun U _ => flipBox U) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg flipBox h; rwa [hFlipInv, hFlipInv] at this)
        (fun b _ => ⟨flipBox b, Finset.mem_univ _, hFlipInv b⟩) (fun _ _ => rfl)).symm
    rw [Finset.sum_congr rfl fun U _ => hg U, Finset.sum_neg_distrib] at hEq; linarith
  have hFree0 : z2LocalBoxExpectFree lo L β (z2WilsonLoopObs (chainOfFinset A)) = 0 := by
    unfold z2LocalBoxExpectFree localBoxExpectFree glExpect glZ μGLCfg
    have hNumInt := integral_pi_μZ2_eq_sum (fun U : Z2Config4D L =>
      (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo U 0) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U)
    have hZero : (∫ U : Z2Config4D L, (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo U 0) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U ∂(Measure.pi fun _ => μZ2)) = 0 := by
      rw [hNumInt, hSwapSum _ fun U => by rw [hFlipObs U, hFlipWt U]; ring, mul_zero]
    change (∫ U : Z2Config4D L, (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo U 0) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U ∂(Measure.pi fun _ => μZ2)) / _ = 0
    rw [hZero, zero_div]
  have hCold0 : z2LocalBoxExpectBC lo L (boxBoundaryLinks L) 0 0 β (z2WilsonLoopObs (chainOfFinset A)) = 0 := by
    let pin0 : Z2Config4D L → Z2Config4D L := fun U e => if e ∈ boxBoundaryLinks L then 0 else U e
    have hPinComm : ∀ U, pin0 (flipBox U) = flipBox (pin0 U) := fun U => funext fun e => by
      dsimp only [pin0, flipBox]
      by_cases heB : e ∈ boxBoundaryLinks L
      · rw [if_pos heB, if_pos heB, if_neg (fun h => hIncNotBdry e h heB), add_zero]
      · rw [if_neg heB, if_neg heB]
    have hPinDef : ∀ U : Z2Config4D L,
        pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (0 : Z2Config4D L) U = pin0 U := fun _ => rfl
    have hWtDef : ∀ U : Z2Config4D L,
        glWeight (boxPlaqLattice L) (pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L)
          (0 : Z2Config4D L) (boxPlaqPerturbOf (z2PlaqPhi β))) U =
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) :=
      fun _ => Finset.prod_congr rfl fun _ _ => rfl
    have hZero : (∫ U : Z2Config4D L, (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo (pin0 U) 0) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) (pin0 U) ∂(Measure.pi fun _ => μZ2)) = 0 := by
      rw [integral_pi_μZ2_eq_sum, hSwapSum _ fun U => by rw [hPinComm U, hFlipObs, hFlipWt]; ring, mul_zero]
    unfold z2LocalBoxExpectBC localBoxExpectBC glExpect glZ μGLCfg
    have hNum0 : (∫ U : GLCfg (boxPlaqLattice L) (ZMod 2),
        (fun U => (z2WilsonLoopObs (chainOfFinset A)).fn (extendBoxG lo (pinLinks (boxBoundaryLinks L) 0 U) 0)) U *
          glWeight (boxPlaqLattice L) (pinPerturb (boxBoundaryLinks L) 0 (boxPlaqPerturbOf (z2PlaqPhi β))) U
          ∂Measure.pi fun _ => μZ2) = 0 :=
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U =>
        congrArg₂ (· * ·) (congrArg (z2WilsonLoopObs (chainOfFinset A)).fn
          (congrArg (fun V => extendBoxG lo V 0) (hPinDef U))) (hWtDef U))).trans hZero
    exact (congrArg (· / _) hNum0).trans (zero_div _)
  exact ⟨hFree0, hCold0⟩

/-- Exact Elitzur vanishing of non-closed `A` on the periodic 4-torus `T⁴(L)` (`6 ≤ L`,
summing over all link configurations including all `2^4 = 16` flat holonomy sectors). -/
lemma z2_elitzur_vanishing_torus {L : ℕ} [NeZero L] (hL : 6 ≤ L) {A : Finset LinkZ4}
    (hNotClosed : chainOfFinset A ∉ ClosedChainZ2)
    (hMarg : ∀ e ∈ A, ∀ ρ : Fin 4, torusCenterLo L ρ + 2 ≤ e.2 ρ ∧ e.2 ρ + 3 ≤ torusCenterLo L ρ + (torusInnerBoxL L ρ : ℤ))
    (β : ℝ) :
    z2LocalTorusExpect L β (z2WilsonLoopObs (chainOfFinset A)) = 0 := by
  have hExV : ∃ v : SiteZ4, divChainZ2 (chainOfFinset A) v = 1 := by
    by_contra hAll; push Not at hAll; exact hNotClosed fun v => (z2_cases _).resolve_right (hAll v)
  rcases hExV with ⟨v, hv⟩
  have hVIn : ∀ ρ : Fin 4, torusCenterLo L ρ + 2 ≤ v ρ ∧ v ρ + 2 ≤ torusCenterLo L ρ + (torusInnerBoxL L ρ : ℤ) := by
    have hHit : ∃ e ∈ A, e.2 = v ∨ stepZ4 e.2 e.1 = v := by
      by_contra hNo; push Not at hNo; rw [divChainZ2_chainOfFinset_eq] at hv
      have h0 : (∑ e ∈ A, if e.2 = v ∨ stepZ4 e.2 e.1 = v then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => if_neg (by intro h; rcases h with h1 | h2; exact (hNo e he).1 h1; exact (hNo e he).2 h2)
      rw [h0] at hv; exact zero_ne_one hv
    rcases hHit with ⟨e, heA, heV | heV⟩ <;> intro ρ
    · have := hMarg e heA ρ; rw [← heV]; omega
    · have := hMarg e heA ρ; rw [← heV]; unfold stepZ4
      by_cases h : ρ = e.1
      · subst ρ; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne h]; omega
  let a : TorusSite4D L := fun _ => ((L / 2 : ℕ) : ZMod L)
  have hShift : z2LocalTorusExpect L β (z2WilsonLoopObs (chainOfFinset A)) =
      glExpect (torusPlaqLattice L) μZ2 (torusPlaqPerturbOf (z2PlaqPhi β))
        (fun U => (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a))) :=
    (glExpect_torus_translate (L := L) μZ2 a (torusPlaqPerturbOf_shift (z2PlaqPhi β) a)
      (fun U => (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L U))).symm
  let vT : TorusSite4D L := fun ρ => ((v ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)
  let ψT : TorusSite4D L → ZMod 2 := fun x => if x = vT then 1 else 0
  let flipT : (TorusLink4D L → ZMod 2) → (TorusLink4D L → ZMod 2) := fun U e =>
    U e + ψT (torusStep L e.2 e.1) + ψT e.2
  have hFlipInv : ∀ U, flipT (flipT U) = U := fun U => funext fun e => by
    dsimp only [flipT]; linear_combination z2_add_self (ψT (torusStep L e.2 e.1)) + z2_add_self (ψT e.2)
  have hFlipPlaq : ∀ U p, torusPlaqZ2 L (flipT U) p = torusPlaqZ2 L U p := fun U p => by
    rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
    have hComm : torusStep L (torusStep L x μ) ν = torusStep L (torusStep L x ν) μ := funext fun ρ => by
      unfold torusStep; split_ifs <;> ring
    unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4
    dsimp only [flipT]; rw [hComm]
    linear_combination z2_add_self (ψT x) + z2_add_self (ψT (torusStep L x μ)) +
      z2_add_self (ψT (torusStep L x ν)) + z2_add_self (ψT (torusStep L (torusStep L x ν) μ))
  have hFlipWt : ∀ U, glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) (flipT U) =
      glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U := fun U => by
    unfold glWeight torusPlaqPerturbOf z2PlaqPhi
    exact Finset.prod_congr rfl fun p _ => by
      change 1 + Real.tanh β * z2Spin (torusPlaqZ2 L (flipT U) p) =
        1 + Real.tanh β * z2Spin (torusPlaqZ2 L U p)
      rw [hFlipPlaq U p]
  have hCastInj : ∀ x y : SiteZ4, (∀ ρ, 0 ≤ x ρ + ((L / 2 : ℕ) : ℤ) ∧ x ρ + ((L / 2 : ℕ) : ℤ) < L) →
      (∀ ρ, 0 ≤ y ρ + ((L / 2 : ℕ) : ℤ) ∧ y ρ + ((L / 2 : ℕ) : ℤ) < L) →
      ((fun ρ => ((x ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) = fun ρ => ((y ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) →
      x = y := fun x y hx hy hEq => funext fun ρ => by
    have h1 := hx ρ; have h2 := hy ρ; have hE := congrFun hEq ρ
    have hc1 : x ρ + ((L / 2 : ℕ) : ℤ) = ((x ρ + ((L / 2 : ℕ) : ℤ)).toNat : ℤ) := by omega
    have hc2 : y ρ + ((L / 2 : ℕ) : ℤ) = ((y ρ + ((L / 2 : ℕ) : ℤ)).toNat : ℤ) := by omega
    rw [hc1, hc2, Int.cast_natCast, Int.cast_natCast] at hE; have hV := congrArg ZMod.val hE
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV; omega
  have hFlipObs : ∀ U, (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (flipT U ∘ torusShiftLinkEquiv L a)) =
      -((z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a))) := fun U => by
    dsimp only [z2WilsonLoopObs]; rw [support_chainOfFinset]
    have hPt : ∀ e ∈ A, z2Spin (pullbackTorusG L (flipT U ∘ torusShiftLinkEquiv L a) e) =
        z2Spin (if e.2 = v ∨ stepZ4 e.2 e.1 = v then 1 else 0) *
          z2Spin (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a) e) := fun e heA => by
      dsimp only [pullbackTorusG, Function.comp_apply, torusShiftLinkEquiv, Equiv.coe_fn_mk, a, flipT, ψT]
      have h0 : (fun ρ : Fin 4 => (e.2 ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) =
          fun ρ => ((e.2 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L) := funext fun ρ => by
        rw [Int.cast_add, Int.cast_natCast]
      have h1 : torusStep L (fun ρ : Fin 4 => (e.2 ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) e.1 =
          fun ρ => ((stepZ4 e.2 e.1 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L) := funext fun ρ => by
        unfold torusStep stepZ4; by_cases h : ρ = e.1
        · subst h; simp only [↓reduceIte, Function.update_self, Int.cast_add, Int.cast_one, Int.cast_natCast]; ring
        · simp only [if_neg h, add_zero, Function.update_of_ne h, Int.cast_add, Int.cast_natCast]
      have hB0 : ∀ ρ, 0 ≤ e.2 ρ + ((L / 2 : ℕ) : ℤ) ∧ e.2 ρ + ((L / 2 : ℕ) : ℤ) < L := fun ρ => by
        have := hMarg e heA ρ; dsimp only [torusCenterLo, torusInnerBoxL] at this; omega
      have hB1 : ∀ ρ, 0 ≤ stepZ4 e.2 e.1 ρ + ((L / 2 : ℕ) : ℤ) ∧ stepZ4 e.2 e.1 ρ + ((L / 2 : ℕ) : ℤ) < L := fun ρ => by
        have := hMarg e heA ρ; dsimp only [torusCenterLo, torusInnerBoxL] at this
        unfold stepZ4; by_cases h : ρ = e.1
        · subst ρ; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne h]; omega
      have hBV : ∀ ρ, 0 ≤ v ρ + ((L / 2 : ℕ) : ℤ) ∧ v ρ + ((L / 2 : ℕ) : ℤ) < L := fun ρ => by
        have := hVIn ρ; dsimp only [torusCenterLo, torusInnerBoxL] at this; omega
      have hIff0 : (fun ρ => (e.2 ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) = vT ↔ e.2 = v :=
        ⟨fun h => hCastInj e.2 v hB0 hBV (h0.symm.trans h), fun h => by rw [h0, h]⟩
      have hIff1 : torusStep L (fun ρ => (e.2 ρ : ZMod L) + ((L / 2 : ℕ) : ZMod L)) e.1 = vT ↔ stepZ4 e.2 e.1 = v :=
        ⟨fun h => hCastInj (stepZ4 e.2 e.1) v hB1 hBV (h1.symm.trans h), fun h => by rw [h1, h]⟩
      have hNe : stepZ4 e.2 e.1 ≠ e.2 := stepZ4_ne_self _ _
      rw [if_congr hIff1 rfl rfl, if_congr hIff0 rfl rfl, add_assoc, z2Spin_add, mul_comm]
      congr 1; by_cases he0 : e.2 = v
      · rw [if_pos (Or.inl he0), if_pos he0, if_neg (he0 ▸ hNe), zero_add]
      · by_cases he1 : stepZ4 e.2 e.1 = v
        · rw [if_pos he1, if_neg he0, if_pos (Or.inr he1), add_zero]
        · rw [if_neg he1, if_neg he0, if_neg (by tauto), add_zero]
    rw [Finset.prod_congr rfl hPt, Finset.prod_mul_distrib, ← z2Spin_sum, ← divChainZ2_chainOfFinset_eq,
        hv, z2Spin_one, neg_one_mul]
  have hNum0 : (∫ U : TorusLink4D L → ZMod 2,
      (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
        glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U ∂(Measure.pi fun _ => μZ2)) = 0 := by
    rw [integral_pi_μZ2_eq_sum]
    have hSwap : (∑ U : TorusLink4D L → ZMod 2,
        (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
          glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) =
        ∑ U : TorusLink4D L → ZMod 2,
          (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (flipT U ∘ torusShiftLinkEquiv L a)) *
            glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) (flipT U) :=
      (Finset.sum_bij (fun U _ => flipT U) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg flipT h; rwa [hFlipInv, hFlipInv] at this)
        (fun b _ => ⟨flipT b, Finset.mem_univ _, hFlipInv b⟩) (fun _ _ => rfl)).symm
    have hNeg : ∀ U, (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (flipT U ∘ torusShiftLinkEquiv L a)) *
        glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) (flipT U) =
        -((z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
          glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) := fun U => by
      rw [hFlipObs U, hFlipWt U]; ring
    rw [Finset.sum_congr rfl fun U _ => hNeg U, Finset.sum_neg_distrib] at hSwap
    have hS0 : (∑ U : TorusLink4D L → ZMod 2,
        (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
          glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U) = 0 := by linarith
    rw [hS0, mul_zero]
  rw [hShift]; unfold glExpect glZ μGLCfg
  change (∫ U : TorusLink4D L → ZMod 2,
      (z2WilsonLoopObs (chainOfFinset A)).fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a)) *
        glWeight (torusPlaqLattice L) (torusPlaqPerturbOf (z2PlaqPhi β)) U ∂(Measure.pi fun _ => μZ2)) / _ = 0
  rw [hNum0, zero_div]


end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
