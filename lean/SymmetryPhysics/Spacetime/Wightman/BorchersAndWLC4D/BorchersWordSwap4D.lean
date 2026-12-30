/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersSharedCPT4D

/-!
# Jost-Supported Word Reversal & Spacelike Field-Word Commutation Helpers

Provides the four algebraic and analytic word-reordering lemmas used in the proof of the 4D
Borchers mutual-locality theorem:

1. `wightmanDist_prodSchwartz_rev_of_wlc_jost`: for any `F` satisfying `WeakLocalCommutativity4D`,
   a product test function compactly supported in the real Jost set reverses the vacuum
   expectation value with the exact spin-statistics sign `(-1)^(ρ.parity * ((m + 1) * m / 2))`.
2. `applyFieldWord` & `applyFieldWord_vac`: evaluation of a `BorchersWord` on any `u : bg.domain`.
3. `applyFieldWord_swap_op`: moving a relatively local field operator `ψ.op` past a spacelike-separated
   `φ`-word picks up `((-1)^(ρ₁.parity * ρ₂.parity)) ^ w.length`.
4. `applyFieldWord_reverse_self`: reversing a pairwise spacelike-separated `φ`-word picks up
   `(-1)^(ρ.parity * (w.length * (w.length - 1) / 2))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

section WordSwap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

theorem wightmanDist_prodSchwartz_rev_of_wlc_jost {d : ℕ} {ρ : SpinorRep d}
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D)
    (hcomp : HasCompactSupport (prodSchwartz f : (Fin (m + 1) → Momentum) → ℂ))
    (hjost : tsupport (prodSchwartz f : (Fin (m + 1) → Momentum) → ℂ) ⊆
      { x : Fin (m + 1) → Momentum | IsJostPoint m (fun j : Fin m => x j.succ - x j.castSucc) }) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k => (b (Fin.rev k), α (Fin.rev k), f (Fin.rev k))) : H)⟫_ℂ := by
  let π₂ : (Fin (m + 1) → Momentum) → (Fin m → Momentum) := fun x j => x j.succ - x j.castSucc
  have hrev_diff (x : Fin (m + 1) → Momentum) : π₂ (revRealConfig x) = -revRealConfig (π₂ x) := by
    funext j
    have h1 : (Fin.rev j.succ : Fin (m + 1)) = (Fin.rev j).castSucc := by ext; simp [Fin.rev]
    have h2 : (Fin.rev j.castSucc : Fin (m + 1)) = (Fin.rev j).succ := by ext; simp [Fin.rev]; omega
    change x (Fin.rev j.succ) - x (Fin.rev j.castSucc) = -(x (Fin.rev j).succ - x (Fin.rev j).castSucc)
    rw [h1, h2]; abel
  have hrev_inv (x : Fin (m + 1) → Momentum) : revRealConfig (revRealConfig x) = x :=
    funext fun k => by simp [revRealConfig, Fin.rev_rev]
  have hprod_rev (x : Fin (m + 1) → Momentum) :
      prodSchwartz (fun k => f (Fin.rev k)) (revRealConfig x) = prodSchwartz f x :=
    Equiv.prod_comp Fin.revPerm fun k => f k (x k)
  have hcomp_rev : HasCompactSupport (prodSchwartz (fun k => f (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) := by
    have heq : (prodSchwartz (fun k => f (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) =
        (prodSchwartz f : (Fin (m + 1) → Momentum) → ℂ) ∘ revRealConfig := funext fun x => by
      have h := hprod_rev (revRealConfig x); rwa [hrev_inv x] at h
    rw [heq]
    exact hcomp.comp_homeomorph (revRealConfigCLE (m + 1)).toHomeomorph
  have hjost_rev : tsupport (prodSchwartz (fun k => f (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) ⊆
      { x : Fin (m + 1) → Momentum | IsJostPoint m (π₂ x) } := fun x hx => by
    have hx' : revRealConfig x ∈ tsupport (prodSchwartz f : (Fin (m + 1) → Momentum) → ℂ) := by
      have heq : (prodSchwartz (fun k => f (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) =
          (prodSchwartz f : (Fin (m + 1) → Momentum) → ℂ) ∘ (revRealConfigCLE (m + 1)).toHomeomorph := funext fun y => by
        have h := hprod_rev (revRealConfig y); rwa [hrev_inv y] at h
      rw [heq, tsupport_comp_eq_preimage _ (revRealConfigCLE (m + 1)).toHomeomorph] at hx
      exact hx
    have h1 := hjost hx'
    have h2 : π₂ x = -revRealConfig (π₂ (revRealConfig x)) := by
      have h := hrev_diff (revRealConfig x); rwa [hrev_inv x] at h
    change IsJostPoint m (π₂ x)
    rw [h2]
    refine (mem_extendedTube_iff_isJostPoint _).mp ?_
    rw [ofRealConfig_neg]
    exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube h1)
  rw [← wightmanDist_prodSchwartz, ← wightmanDist_prodSchwartz,
    wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ b α hcomp hjost,
    wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ _ _ hcomp_rev hjost_rev]
  have hemb : MeasurableEmbedding (revRealConfig (m := m + 1)) :=
    (revRealConfigCLE (m + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_revRealConfig (m + 1)).integral_comp hemb, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hpr : prodSchwartz (fun k => f (Fin.rev k)) x = prodSchwartz f (revRealConfig x) := by
    have h := hprod_rev (revRealConfig x); rwa [hrev_inv x] at h
  by_cases hfx : prodSchwartz f (revRealConfig x) = 0
  · rw [hpr, hfx]; simp
  · have hxj : IsJostPoint m (π₂ (revRealConfig x)) := hjost (subset_tsupport _ hfx)
    have hrev2 : -revRealConfig (π₂ (revRealConfig x)) = π₂ x := by
      have h := hrev_diff (revRealConfig x); rw [hrev_inv x] at h; exact h.symm
    change prodSchwartz f (revRealConfig x) * wightmanExt F b α (ofRealConfig (π₂ (revRealConfig x))) =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        (prodSchwartz (fun k => f (Fin.rev k)) x *
          wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k)) (ofRealConfig (π₂ x)))
    rw [hpr, hwlc b α (π₂ (revRealConfig x)) hxj, hrev2]; ring

def applyFieldWord {d : ℕ} {ρ : SpinorRep d} (φ : FieldOnBackground4D bg ρ) :
    BorchersWord d → bg.domain → bg.domain
  | [], u => u
  | (b, α, f) :: l, u => φ.op b α f (applyFieldWord φ l u)

lemma applyFieldWord_vac {d : ℕ} {ρ : SpinorRep d} (φ : FieldOnBackground4D bg ρ)
    (w : BorchersWord d) :
    applyFieldWord φ w ⟨bg.Ω, bg.Ω_mem_domain⟩ = evalPureStarWord φ.toPureWightmanField4D w := by
  induction w with
  | nil => rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [applyFieldWord, evalPureStarWord, ih]; cases b <;> rfl

lemma applyFieldWord_swap_op {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    {φ : FieldOnBackground4D bg ρ₁} {ψ : FieldOnBackground4D bg ρ₂}
    (hrel : RelativelyLocal4D φ ψ) (b₂ : Bool) (β : Fin d₂) (g : TestFn4D) :
    ∀ (w : BorchersWord d₁), (∀ p ∈ w, StrictSpacelikeSeparated p.2.2 g) →
      ∀ u : bg.domain,
        ψ.op b₂ β g (applyFieldWord φ w u) =
          (((-1 : ℂ) ^ (ρ₁.parity * ρ₂.parity)) ^ w.length) • applyFieldWord φ w (ψ.op b₂ β g u)
  | [], _, u => by simp [applyFieldWord]
  | p :: w', hsep, u => by
    rcases p with ⟨b₁, α, f⟩
    have h1 := relativelyLocal4D_symm hrel b₂ b₁ β α g f
      (strictSpacelikeSeparated_symm (hsep _ List.mem_cons_self)) (applyFieldWord φ w' u)
    rw [mul_comm ρ₂.parity ρ₁.parity] at h1
    simp only [applyFieldWord, List.length_cons]
    rw [h1, applyFieldWord_swap_op hrel b₂ β g w' (fun q hq => hsep q (List.mem_cons_of_mem _ hq)) u,
      map_smul, smul_smul, pow_succ']

lemma applyFieldWord_reverse_self {d : ℕ} {ρ : SpinorRep d}
    {φ : FieldOnBackground4D bg ρ} (hloc : RelativelyLocal4D φ φ) :
    ∀ (w : BorchersWord d),
      w.Pairwise (fun p q => StrictSpacelikeSeparated p.2.2 q.2.2) →
      ∀ u : bg.domain,
        applyFieldWord φ w u =
          ((-1 : ℂ) ^ (ρ.parity * (w.length * (w.length - 1) / 2))) • applyFieldWord φ w.reverse u
  | [], _, u => by simp [applyFieldWord]
  | p :: w', hw, u => by
    rw [List.pairwise_cons] at hw
    have hpar_sq : ((-1 : ℂ) ^ (ρ.parity * ρ.parity)) = (-1 : ℂ) ^ ρ.parity := by
      by_cases h : Even ρ.parity
      · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
      · have ho := Nat.not_even_iff_odd.mp h; rw [(ho.mul ho).neg_one_pow, ho.neg_one_pow]
    have hmove : ∀ (v : BorchersWord d),
        (∀ q ∈ v, StrictSpacelikeSeparated p.2.2 q.2.2) →
        ∀ w0 : bg.domain,
          applyFieldWord φ (p :: v) w0 =
            (((-1 : ℂ) ^ ρ.parity) ^ v.length) • applyFieldWord φ (v ++ [p]) w0 := by
      intro v; induction v with
      | nil => intro _ w0; simp [applyFieldWord]
      | cons q v' ihv =>
        intro hq w0
        simp only [applyFieldWord, List.length_cons, List.cons_append]
        have h1 := hloc p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2 (hq q List.mem_cons_self) (applyFieldWord φ v' w0)
        rw [hpar_sq] at h1; rw [h1]
        have ih' := ihv (fun r hr => hq r (List.mem_cons_of_mem _ hr)) w0
        simp only [applyFieldWord] at ih'
        rw [ih', map_smul, smul_smul, pow_succ']
    have h1 : applyFieldWord φ (p :: w') u = φ.op p.1 p.2.1 p.2.2 (applyFieldWord φ w' u) := rfl
    rw [h1, applyFieldWord_reverse_self hloc w' hw.2 u, map_smul]
    have h2 := hmove w'.reverse (fun q hq => hw.1 q (List.mem_reverse.mp hq)) u
    simp only [applyFieldWord, List.length_reverse] at h2
    rw [h2, smul_smul, List.reverse_cons, List.length_cons, Nat.add_sub_cancel, ← pow_mul, ← pow_add]
    congr 2
    have htri : w'.length * (w'.length - 1) / 2 + w'.length = (w'.length + 1) * w'.length / 2 := by
      cases hv : w'.length with
      | zero => simp
      | succ k =>
        rcases Nat.even_mul_pred_self (k + 1) with ⟨t, ht⟩
        simp only [Nat.add_sub_cancel] at ht
        have h1' : (k + 1) * k / 2 = t := by omega
        have h2' : (k + 1 + 1) * (k + 1) / 2 = t + (k + 1) := by
          have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          omega
        simp [h1', h2']
    rw [← mul_add, htri]

lemma parity_eq_same {p₁ p₂ : ℕ} (hpar : Even p₁ ↔ Even p₂) :
    ((-1 : ℂ) ^ (p₁ * p₂)) = (-1 : ℂ) ^ p₁ := by
  by_cases h : Even p₁
  · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
  · have h1 := Nat.not_even_iff_odd.mp h
    have h2 := Nat.not_even_iff_odd.mp (mt hpar.mpr h)
    rw [(h1.mul h2).neg_one_pow, h1.neg_one_pow]

end WordSwap
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
