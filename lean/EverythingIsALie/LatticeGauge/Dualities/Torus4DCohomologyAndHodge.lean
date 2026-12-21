/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Dualities.Torus4DComplexAndHodge
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# 4D Torus `ℤ₂` Cohomology, Exact Betti Numbers, and Hyperbolic Poincaré Pairing

Builds on `Torus4DComplexAndHodge.lean` to prove for every periodic 4-torus
`T⁴(L₀, L₁, L₂, L₃)` (`L : Fin 4 → ℕ`, `[∀ μ, NeZero (L μ)]`, in particular `∀ μ, 2 ≤ L μ`):

1. An explicit 4-fold tensor-product strong deformation retraction `d ∘ H + H ∘ d = id + P`
   onto canonical torus cocycles (`dTotal_hTotal_add_hTotal_dTotal`).
2. Explicit linear equivalences `H^k(T⁴; ℤ₂) ≃ₗ[ZMod 2] (Dir k → ZMod 2)` for `k = 0, 1, 2, 3, 4`.
3. Exact Betti numbers `(b₀, b₁, b₂, b₃, b₄) = (1, 4, 6, 4, 1)`, Euler characteristic `0`,
   `|H²(T⁴; ℤ₂)| = 64`, `finrank (ker d₁) = |V| + 3`, and `|ker d₁| = 2^(|V| + 3)`.
4. The exact symmetric, even (`⟨x, x⟩ = 0`), nondegenerate `6 × 6` hyperbolic Poincaré
   intersection pairing `h2Pairing` on `H²(T⁴; ℤ₂)` evaluated on the 6 canonical 2-torus
   cocycles `canonH2`.
-/

namespace EverythingIsALie.LatticeGauge.WegnerDuality4D

open scoped BigOperators

/-! ### 1. 4D Tensor-Product Strong Deformation Retraction -/

private lemma partialDir_projDir_comm (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] {μ ν : Fin 4}
    (h : μ ≠ ν) (ω : TotalCochain L) :
    partialDir L μ (projDir L ν ω) = projDir L ν (partialDir L μ ω) := by
  ext ⟨I, x⟩; simp only [partialDir, projDir, LinearMap.coe_mk, AddHom.coe_mk]
  have hmem : ν ∈ I.erase μ ↔ ν ∈ I := by simp [h.symm]
  have hx : (x + stepVec L μ) ν = x ν := by simp [stepVec, Pi.single_eq_of_ne h.symm]
  by_cases hμ : μ ∈ I <;> by_cases hν : ν ∈ I
  · simp only [hμ, hν, hmem, hx, ↓reduceIte]
    split_ifs <;> [rw [← Finset.sum_add_distrib]; simp]
    exact Finset.sum_congr rfl fun t _ => by rw [update_add_stepVec_ne L x h.symm t]
  · simp only [hμ, hν, hmem, ↓reduceIte, update_add_stepVec_ne L x h.symm 0]
  · simp [hμ, hν]
  · simp [hμ, hν]

private lemma partialDir_homotopyDir_comm (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] {μ ν : Fin 4}
    (h : μ ≠ ν) (ω : TotalCochain L) :
    partialDir L μ (homotopyDir L ν ω) = homotopyDir L ν (partialDir L μ ω) := by
  ext ⟨I, x⟩; simp only [partialDir, homotopyDir, LinearMap.coe_mk, AddHom.coe_mk]
  have hmem1 : ν ∈ I.erase μ ↔ ν ∈ I := by simp [h.symm]
  have hmem2 : μ ∈ insert ν I ↔ μ ∈ I := by simp [h]
  have hx : (x + stepVec L μ) ν = x ν := by simp [stepVec, Pi.single_eq_of_ne h.symm]
  by_cases hμ : μ ∈ I <;> by_cases hν : ν ∈ I
  · simp [hμ, hν, hmem1]
  · simp only [hμ, hν, hmem1, hmem2, hx, ↓reduceIte, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [(Finset.erase_insert_of_ne h.symm).symm, update_add_stepVec_ne L x h.symm]
  · simp [hμ, hν]
  · simp [hμ, hν, hmem2]

private def dTotal (L : Fin 4 → ℕ) : TotalCochain L →ₗ[ZMod 2] TotalCochain L :=
  ∑ μ : Fin 4, partialDir L μ

private def pTotal (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    TotalCochain L →ₗ[ZMod 2] TotalCochain L :=
  (projDir L 0).comp ((projDir L 1).comp ((projDir L 2).comp (projDir L 3)))

private def hTotal (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    TotalCochain L →ₗ[ZMod 2] TotalCochain L :=
  homotopyDir L 0 + (projDir L 0).comp (homotopyDir L 1) +
  ((projDir L 0).comp (projDir L 1)).comp (homotopyDir L 2) +
  (((projDir L 0).comp (projDir L 1)).comp (projDir L 2)).comp (homotopyDir L 3)

private lemma dTotal_homotopy_step (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (μ : Fin 4) (ω : TotalCochain L) :
    dTotal L (homotopyDir L μ ω) + homotopyDir L μ (dTotal L ω) = ω + projDir L μ ω := by
  simp only [dTotal, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single μ]
  · exact homotopy_1d L μ ω
  · intro ν _ hν; rw [partialDir_homotopyDir_comm L hν, z2fun_add_self]
  · intro h; exact absurd (Finset.mem_univ μ) h

private lemma dTotal_projDir_comm (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (μ : Fin 4) (ω : TotalCochain L) :
    dTotal L (projDir L μ ω) = projDir L μ (dTotal L ω) := by
  simp only [dTotal, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : ν = μ
  · subst h; rw [partialDir_projDir, projDir_partialDir]
  · exact partialDir_projDir_comm L h ω

private theorem dTotal_hTotal_add_hTotal_dTotal (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (ω : TotalCochain L) :
    dTotal L (hTotal L ω) + hTotal L (dTotal L ω) = ω + pTotal L ω := by
  have step : ∀ (P : TotalCochain L →ₗ[ZMod 2] TotalCochain L) (μ : Fin 4),
      (∀ η, dTotal L (P η) = P (dTotal L η)) →
      dTotal L (P (homotopyDir L μ ω)) + P (homotopyDir L μ (dTotal L ω)) =
        P ω + P (projDir L μ ω) := fun P μ hP => by
    rw [hP, ← map_add, dTotal_homotopy_step, map_add]
  have h0 := dTotal_homotopy_step L 0 ω
  have h1 := step (projDir L 0) 1 (dTotal_projDir_comm L 0)
  have h2 := step ((projDir L 0).comp (projDir L 1)) 2
    (fun η => by simp only [LinearMap.comp_apply, dTotal_projDir_comm])
  have h3 := step (((projDir L 0).comp (projDir L 1)).comp (projDir L 2)) 3
    (fun η => by simp only [LinearMap.comp_apply, dTotal_projDir_comm])
  have c1 : ∀ a b c : TotalCochain L, (a + b) + (b + c) = a + c := fun a b c => by
    calc (a + b) + (b + c) = (b + b) + (a + c) := by abel
      _ = a + c := by rw [z2fun_add_self, zero_add]
  have hsum : dTotal L (hTotal L ω) + hTotal L (dTotal L ω) =
      (dTotal L (homotopyDir L 0 ω) + homotopyDir L 0 (dTotal L ω)) +
      (dTotal L (projDir L 0 (homotopyDir L 1 ω)) + projDir L 0 (homotopyDir L 1 (dTotal L ω))) +
      (dTotal L (((projDir L 0).comp (projDir L 1)) (homotopyDir L 2 ω)) +
        ((projDir L 0).comp (projDir L 1)) (homotopyDir L 2 (dTotal L ω))) +
      (dTotal L ((((projDir L 0).comp (projDir L 1)).comp (projDir L 2)) (homotopyDir L 3 ω)) +
        (((projDir L 0).comp (projDir L 1)).comp (projDir L 2)) (homotopyDir L 3 (dTotal L ω))) := by
    simp only [hTotal, LinearMap.add_apply, LinearMap.comp_apply, map_add]; abel
  rw [hsum, h0, h1, h2, h3]; simp only [LinearMap.comp_apply]; rw [c1, c1, c1]; rfl

/-! ### 2. Period Map, Canonical Cocycles, and Explicit `H⁰..H⁴` Isomorphisms -/

/-- Degree-`k` holonomy / period map `π_k : C^k(T⁴) →ₗ[ZMod 2] (Dir k → ZMod 2)`, integrating
each `I`-component over the canonical `k`-subtorus `{y : ∀ μ ∉ I, y μ = 0}`. -/
def periodMap (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) :
    Cochain L k →ₗ[ZMod 2] (Dir k → ZMod 2) where
  toFun ω I := ∑ y : Vertex L, if ∀ μ ∉ I.1, y μ = 0 then ω (I, y) else 0
  map_add' _ _ := by
    ext I; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  map_smul' _ _ := by
    ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- Canonical `k`-cocycle embedding `ι_k : (Dir k → ZMod 2) →ₗ[ZMod 2] C^k(T⁴)`, supported
on the hyperplane `{x : ∀ μ ∈ I, x μ = -1}` for each direction `I`. -/
def canonEmb (L : Fin 4 → ℕ) (k : ℕ) : (Dir k → ZMod 2) →ₗ[ZMod 2] Cochain L k where
  toFun c p := if ∀ μ ∈ p.1.1, p.2 μ = -1 then c p.1 else 0
  map_add' _ _ := by ext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma periodMap_canonEmb (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (c : Dir k → ZMod 2) :
    periodMap L k (canonEmb L k c) = c := by
  ext I
  simp only [periodMap, canonEmb, LinearMap.coe_mk, AddHom.coe_mk]
  let y₀ : Vertex L := fun μ => if μ ∈ I.1 then -1 else 0
  rw [Finset.sum_eq_single y₀]
  · rw [if_pos (fun μ hμ => if_neg hμ), if_pos (fun μ hμ => if_pos hμ)]
  · intro y _ hne
    by_cases h1 : ∀ μ ∉ I.1, y μ = 0
    · rw [if_pos h1]
      by_cases h2 : ∀ μ ∈ I.1, y μ = -1
      · exfalso; apply hne; ext μ; by_cases hμ : μ ∈ I.1 <;> simp [y₀, hμ, h1, h2]
      · rw [if_neg h2]
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ y₀) h

lemma coboundary_canonEmb (L : Fin 4 → ℕ) (k : ℕ) (c : Dir k → ZMod 2) :
    coboundary L k (canonEmb L k c) = 0 := by
  ext ⟨⟨J, hJ⟩, x⟩
  simp only [coboundary, canonEmb, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∈ J
  · rw [dif_pos hμ]
    have hiff : (∀ ν ∈ J.erase μ, (x + stepVec L μ) ν = -1) ↔ (∀ ν ∈ J.erase μ, x ν = -1) :=
      forall₂_congr fun ν hν => by simp [stepVec, Pi.single_eq_of_ne (Finset.mem_erase.mp hν).1]
    simp only [hiff, CharTwo.add_self_eq_zero]
  · rw [dif_neg hμ]

private def embedTotal (L : Fin 4 → ℕ) (k : ℕ) : Cochain L k →ₗ[ZMod 2] TotalCochain L where
  toFun ω c := if h : c.1.card = k then ω (⟨c.1, h⟩, c.2) else 0
  map_add' _ _ := by ext c; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private def restrictTotal (L : Fin 4 → ℕ) (k : ℕ) : TotalCochain L →ₗ[ZMod 2] Cochain L k where
  toFun ω c := ω (c.1.1, c.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dTotal_embedTotal (L : Fin 4 → ℕ) (k : ℕ) (ω : Cochain L k) :
    dTotal L (embedTotal L k ω) = embedTotal L (k + 1) (coboundary L k ω) := by
  ext ⟨J, x⟩
  simp only [dTotal, LinearMap.sum_apply, Finset.sum_apply, partialDir, embedTotal, coboundary,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hJ : J.card = k + 1
  · rw [dif_pos hJ]; refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ J
    · have hc := card_erase_of_mem hJ hμ; rw [if_pos hμ, dif_pos hμ, dif_pos hc, dif_pos hc]
    · rw [if_neg hμ, dif_neg hμ]
  · rw [dif_neg hJ]; refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∈ J
    · have hne : (J.erase μ).card ≠ k := by
        rw [Finset.card_erase_of_mem hμ]; have := Finset.card_pos.mpr ⟨μ, hμ⟩; omega
      rw [if_pos hμ, dif_neg hne, dif_neg hne, add_zero]
    · rw [if_neg hμ]

private def projSet (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (S : Finset (Fin 4))
    (ω : TotalCochain L) (c : Finset (Fin 4) × Vertex L) : ZMod 2 :=
  if ∀ μ ∈ S, μ ∈ c.1 → c.2 μ = -1 then
    ∑ y : Vertex L,
      if (∀ μ ∉ S, y μ = c.2 μ) ∧ (∀ μ ∈ S, μ ∉ c.1 → y μ = 0) then ω (c.1, y) else 0
  else 0

private lemma projSet_empty (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (ω : TotalCochain L) :
    projSet L ∅ ω = ω := by
  ext ⟨I, x⟩
  simp only [projSet, Finset.notMem_empty, false_implies, implies_true, ↓reduceIte,
    not_false_eq_true, true_implies, and_true]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne; rw [if_neg (fun h => hne (funext h))]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma projSet_cond_iff {L : Fin 4 → ℕ} {S I : Finset (Fin 4)} {μ : Fin 4}
    (hμS : μ ∉ S) (x y : Vertex L) (t : ZMod (L μ)) :
    ((∀ ν ∉ S, y ν = Function.update x μ t ν) ∧ (∀ ν ∈ S, ν ∉ I → y ν = 0)) ↔
    ((∀ ν ∉ insert μ S, y ν = x ν) ∧ y μ = t ∧ (∀ ν ∈ S, ν ∉ I → y ν = 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ν hν => ?_, by simpa using h1 μ hμS, h2⟩
    have hne : ν ≠ μ := fun h => hν (by simp [h])
    simpa [hne] using h1 ν (fun h => hν (Finset.mem_insert_of_mem h))
  · rintro ⟨h1, hμt, h2⟩
    refine ⟨fun ν hνS => ?_, h2⟩
    by_cases hνμ : ν = μ
    · subst hνμ; simp [hμt]
    · simp [hνμ, h1 ν (by simp [hνμ, hνS])]

private lemma projDir_projSet (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (S : Finset (Fin 4))
    {μ : Fin 4} (hμS : μ ∉ S) (ω : TotalCochain L) :
    projDir L μ (projSet L S ω) = projSet L (insert μ S) ω := by
  ext ⟨I, x⟩; simp only [projDir, projSet, LinearMap.coe_mk, AddHom.coe_mk]
  have hguard : ∀ (t : ZMod (L μ)),
      (∀ ν ∈ S, ν ∈ I → Function.update x μ t ν = -1) ↔ (∀ ν ∈ S, ν ∈ I → x ν = -1) := fun _ =>
    forall₂_congr fun ν hνS => by simp [show ν ≠ μ from fun h => hμS (h ▸ hνS)]
  by_cases hμI : μ ∈ I
  · rw [if_pos hμI]
    have hall : (∀ ν ∈ insert μ S, ν ∈ I → x ν = -1) ↔ (x μ = -1 ∧ ∀ ν ∈ S, ν ∈ I → x ν = -1) := by
      simp [hμI]
    by_cases hxμ : x μ = -1
    · rw [if_pos hxμ]
      by_cases hS : ∀ ν ∈ S, ν ∈ I → x ν = -1
      · rw [if_pos (hall.mpr ⟨hxμ, hS⟩)]
        have hswap : (∑ t : ZMod (L μ),
            if ∀ ν ∈ S, ν ∈ I → Function.update x μ t ν = -1 then
              ∑ y : Vertex L, if (∀ ν ∉ S, y ν = Function.update x μ t ν) ∧
                  (∀ ν ∈ S, ν ∉ I → y ν = 0) then ω (I, y) else 0 else 0) =
          ∑ y : Vertex L, ∑ t : ZMod (L μ),
            if (∀ ν ∉ insert μ S, y ν = x ν) ∧ y μ = t ∧
                (∀ ν ∈ S, ν ∉ I → y ν = 0) then ω (I, y) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [if_pos ((hguard t).mpr hS)]
          exact Finset.sum_congr rfl fun _ _ => by simp only [projSet_cond_iff hμS]
        rw [hswap]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (y μ)]
        · simp [hμI]
        · intro _ _ ht; simp [Ne.symm ht]
        · intro hm; exact absurd (Finset.mem_univ (y μ)) hm
      · rw [if_neg (fun hc => hS (hall.mp hc).2)]
        exact Finset.sum_eq_zero fun t _ => if_neg (fun hc => hS ((hguard t).mp hc))
    · rw [if_neg hxμ, if_neg (fun hc => hxμ (hall.mp hc).1)]
  · rw [if_neg hμI]
    have hall : (∀ ν ∈ insert μ S, ν ∈ I → x ν = -1) ↔ (∀ ν ∈ S, ν ∈ I → x ν = -1) := by simp [hμI]
    simp only [hguard 0, hall]; split_ifs with hS
    · refine Finset.sum_congr rfl fun y _ => ?_
      have hc : (∀ ν ∈ insert μ S, ν ∉ I → y ν = 0) ↔ (y μ = 0 ∧ ∀ ν ∈ S, ν ∉ I → y ν = 0) := by simp [hμI]
      simp only [projSet_cond_iff hμS, hc]
    · rfl

private lemma pTotal_embedTotal (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (ω : Cochain L k) :
    pTotal L (embedTotal L k ω) = embedTotal L k (canonEmb L k (periodMap L k ω)) := by
  have hp : pTotal L (embedTotal L k ω) = projSet L Finset.univ (embedTotal L k ω) := by
    have huniv : insert (0 : Fin 4) (insert 1 (insert 2 (insert 3 ∅))) = (Finset.univ : Finset (Fin 4)) := by decide
    simp only [pTotal, LinearMap.comp_apply]
    rw [← projSet_empty L (embedTotal L k ω),
      projDir_projSet L ∅ (by decide : (3 : Fin 4) ∉ (∅ : Finset (Fin 4))),
      projDir_projSet L _ (by decide : (2 : Fin 4) ∉ (insert (3 : Fin 4) ∅ : Finset (Fin 4))),
      projDir_projSet L _ (by decide : (1 : Fin 4) ∉ (insert (2 : Fin 4) (insert 3 ∅) : Finset (Fin 4))),
      projDir_projSet L _ (by decide : (0 : Fin 4) ∉ (insert (1 : Fin 4) (insert 2 (insert 3 ∅)) : Finset (Fin 4))),
      huniv, projSet_empty]
  ext ⟨I, x⟩; rw [hp]
  simp only [projSet, Finset.mem_univ, not_true_eq_false, false_implies, true_implies]
  by_cases hI : I.card = k <;> simp [embedTotal, hI, canonEmb, periodMap]

private lemma restrict_embedTotal (L : Fin 4 → ℕ) (k : ℕ) (ω : Cochain L k) :
    restrictTotal L k (embedTotal L k ω) = ω := by ext ⟨I, x⟩; simp [restrictTotal, embedTotal, I.2]

private lemma periodMap_coboundary (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) (ω : Cochain L k) :
    periodMap L (k + 1) (coboundary L k ω) = 0 := by
  have hp : pTotal L (dTotal L (embedTotal L k ω)) = 0 := by
    have hcomm : pTotal L (dTotal L (embedTotal L k ω)) = dTotal L (pTotal L (embedTotal L k ω)) := by
      simp only [pTotal, LinearMap.comp_apply]
      rw [← dTotal_projDir_comm, ← dTotal_projDir_comm, ← dTotal_projDir_comm, ← dTotal_projDir_comm]
    rw [hcomm, pTotal_embedTotal, dTotal_embedTotal, coboundary_canonEmb, map_zero]
  rw [dTotal_embedTotal, pTotal_embedTotal] at hp
  have hr := congrArg (restrictTotal L (k + 1)) hp
  rw [restrict_embedTotal, map_zero] at hr
  have hpm := congrArg (periodMap L (k + 1)) hr; rwa [periodMap_canonEmb, map_zero] at hpm

private lemma hTotal_embedTotal_degree (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (k : ℕ) (ω : Cochain L (k + 1)) :
    hTotal L (embedTotal L (k + 1) ω) =
      embedTotal L k (restrictTotal L k (hTotal L (embedTotal L (k + 1) ω))) := by
  have hproj_card : ∀ (μ : Fin 4) (η : TotalCochain L),
      (∀ I x, I.card ≠ k → η (I, x) = 0) → ∀ I x, I.card ≠ k → projDir L μ η (I, x) = 0 := fun _ _ hη I _ hI => by
    simp only [projDir, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> [exact Finset.sum_eq_zero fun _ _ => hη I _ hI; rfl; exact hη I _ hI]
  have hhom_card : ∀ (μ : Fin 4) (I : Finset (Fin 4)) (x : Vertex L),
      I.card ≠ k → homotopyDir L μ (embedTotal L (k + 1) ω) (I, x) = 0 := fun μ I _ hI => by
    simp only [homotopyDir, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hμ
    · rfl
    · exact Finset.sum_eq_zero fun _ _ => by
        have hne : (insert μ I).card ≠ k + 1 := by rw [Finset.card_insert_of_notMem hμ]; omega
        simp [embedTotal, hne]
  ext ⟨I, x⟩; by_cases hI : I.card = k
  · simp [embedTotal, restrictTotal, hI]
  · change hTotal L (embedTotal L (k + 1) ω) (I, x) =
      if h : I.card = k then restrictTotal L k (hTotal L (embedTotal L (k + 1) ω)) (⟨I, h⟩, x) else 0
    rw [dif_neg hI]; simp only [hTotal, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply]
    rw [hhom_card 0 I x hI, hproj_card 0 _ (hhom_card 1) I x hI,
      hproj_card 0 _ (hproj_card 1 _ (hhom_card 2)) I x hI,
      hproj_card 0 _ (hproj_card 1 _ (hproj_card 2 _ (hhom_card 3))) I x hI]; simp

private lemma cocycle_add_canon_eq_coboundary (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (k : ℕ) (ω : Cochain L (k + 1)) (hω : coboundary L (k + 1) ω = 0) :
    ω + canonEmb L (k + 1) (periodMap L (k + 1) ω) =
      coboundary L k (restrictTotal L k (hTotal L (embedTotal L (k + 1) ω))) := by
  have h := dTotal_hTotal_add_hTotal_dTotal L (embedTotal L (k + 1) ω)
  rw [dTotal_embedTotal, hω, map_zero, map_zero, add_zero, hTotal_embedTotal_degree,
    dTotal_embedTotal, pTotal_embedTotal] at h
  have hr := congrArg (restrictTotal L (k + 1)) h
  rw [map_add, restrict_embedTotal, restrict_embedTotal, restrict_embedTotal] at hr; exact hr.symm

private lemma cocycle0_eq_canon (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (ω : C0 L) (hω : d0 L ω = 0) : ω = canonEmb L 0 (periodMap L 0 ω) := by
  have h := dTotal_hTotal_add_hTotal_dTotal L (embedTotal L 0 ω)
  rw [dTotal_embedTotal, hω, map_zero, map_zero, add_zero, pTotal_embedTotal] at h
  have hhom0 : ∀ (μ : Fin 4), homotopyDir L μ (embedTotal L 0 ω) = 0 := fun μ => by
    ext ⟨I, x⟩; simp only [homotopyDir, embedTotal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hμ : μ ∈ I <;> [rw [if_pos hμ]; rw [if_neg hμ]]
    exact Finset.sum_eq_zero fun _ _ => dif_neg (Finset.card_ne_zero.mpr ⟨μ, Finset.mem_insert_self μ I⟩)
  have hh0 : hTotal L (embedTotal L 0 ω) = 0 := by
    simp only [hTotal, LinearMap.add_apply, LinearMap.comp_apply, hhom0, map_zero, add_zero]
  rw [hh0, map_zero] at h
  have hr := congrArg (restrictTotal L 0) h
  rw [map_zero, map_add, restrict_embedTotal, restrict_embedTotal] at hr
  calc ω = ω + (ω + canonEmb L 0 (periodMap L 0 ω)) := by rw [← hr, add_zero]
    _ = canonEmb L 0 (periodMap L 0 ω) := by rw [← add_assoc, z2fun_add_self, zero_add]

/-- `0`-th cellular cohomology `H⁰(T⁴; ℤ₂) = ker d₀`. -/
abbrev H0 (L : Fin 4 → ℕ) := LinearMap.ker (d0 L)

/-- Coboundary image `im d_k` pulled back into `ker d_{k+1}`. -/
def coboundarySubmodule (L : Fin 4 → ℕ) (k : ℕ) :
    Submodule (ZMod 2) (LinearMap.ker (coboundary L (k + 1))) :=
  (LinearMap.range (coboundary L k)).comap (LinearMap.ker (coboundary L (k + 1))).subtype

/-- `k`-th cellular cohomology `H^{k+1}(T⁴; ℤ₂) = ker d_{k+1} / im d_k` for `k = 0, 1, 2`. -/
abbrev CohomSucc (L : Fin 4 → ℕ) (k : ℕ) :=
  LinearMap.ker (coboundary L (k + 1)) ⧸ coboundarySubmodule L k

abbrev H1 (L : Fin 4 → ℕ) := CohomSucc L 0
abbrev H2 (L : Fin 4 → ℕ) := CohomSucc L 1
abbrev H3 (L : Fin 4 → ℕ) := CohomSucc L 2
/-- Top cellular cohomology `H⁴(T⁴; ℤ₂) = C⁴ / im d₃`. -/
abbrev H4 (L : Fin 4 → ℕ) := C4 L ⧸ LinearMap.range (d3 L)

/-- Quotient projection `mkH2 : (B ∈ ker d₂) → H²(T⁴; ℤ₂)`. -/
def mkH2 (L : Fin 4 → ℕ) (B : C2 L) (hB : d2 L B = 0) : H2 L := Submodule.Quotient.mk ⟨B, hB⟩

/-- Explicit linear equivalence `H⁰(T⁴; ℤ₂) ≃ₗ (Dir 0 → ZMod 2)`. -/
def h0Equiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : H0 L ≃ₗ[ZMod 2] (Dir 0 → ZMod 2) where
  toFun ω := periodMap L 0 ω.1
  invFun c := ⟨canonEmb L 0 c, by rw [LinearMap.mem_ker, coboundary_canonEmb]⟩
  left_inv ω := Subtype.ext (cocycle0_eq_canon L ω.1 (LinearMap.mem_ker.mp ω.2)).symm
  right_inv c := periodMap_canonEmb L 0 c
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

/-- Explicit linear equivalence `H^{k+1}(T⁴; ℤ₂) ≃ₗ (Dir (k+1) → ZMod 2)`. -/
def cohomSuccEquiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ℕ) :
    CohomSucc L k ≃ₗ[ZMod 2] (Dir (k + 1) → ZMod 2) :=
  let toL : CohomSucc L k →ₗ[ZMod 2] (Dir (k + 1) → ZMod 2) :=
    Submodule.liftQ (coboundarySubmodule L k)
      ((periodMap L (k + 1)).comp (LinearMap.ker (coboundary L (k + 1))).subtype)
      (by rintro ⟨ω, _⟩ ⟨η, rfl⟩; exact periodMap_coboundary L k η)
  let invL : (Dir (k + 1) → ZMod 2) →ₗ[ZMod 2] CohomSucc L k :=
    { toFun := fun c => Submodule.Quotient.mk
        ⟨canonEmb L (k + 1) c, by rw [LinearMap.mem_ker, coboundary_canonEmb]⟩
      map_add' := fun _ _ => by rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
  LinearEquiv.ofLinearMap toL invL (LinearMap.ext fun c => periodMap_canonEmb L (k + 1) c)
    (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun ⟨ω, hω⟩ => by
      change Submodule.Quotient.mk (⟨canonEmb L (k + 1) (periodMap L (k + 1) ω),
          by rw [LinearMap.mem_ker, coboundary_canonEmb]⟩ : LinearMap.ker (coboundary L (k + 1))) =
        Submodule.Quotient.mk ⟨ω, hω⟩
      rw [Submodule.Quotient.eq]
      change canonEmb L (k + 1) (periodMap L (k + 1) ω) - ω ∈ LinearMap.range (coboundary L k)
      rw [z2fun_sub_eq_add, add_comm (canonEmb L (k + 1) _) ω,
        cocycle_add_canon_eq_coboundary L k ω (LinearMap.mem_ker.mp hω)]
      exact LinearMap.mem_range_self _ _)

abbrev h1Equiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : H1 L ≃ₗ[ZMod 2] (Dir 1 → ZMod 2) := cohomSuccEquiv L 0
abbrev h2Equiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : H2 L ≃ₗ[ZMod 2] (Dir 2 → ZMod 2) := cohomSuccEquiv L 1
abbrev h3Equiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : H3 L ≃ₗ[ZMod 2] (Dir 3 → ZMod 2) := cohomSuccEquiv L 2

/-- Explicit linear equivalence `H⁴(T⁴; ℤ₂) ≃ₗ (Dir 4 → ZMod 2)`. -/
def h4Equiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : H4 L ≃ₗ[ZMod 2] (Dir 4 → ZMod 2) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (LinearMap.range (d3 L)) (periodMap L 4)
      (by rintro _ ⟨η, rfl⟩; exact periodMap_coboundary L 3 η))
    ((Submodule.mkQ (LinearMap.range (d3 L))).comp (canonEmb L 4))
    (LinearMap.ext fun c => periodMap_canonEmb L 4 c)
    (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun ω => by
      change Submodule.Quotient.mk (canonEmb L 4 (periodMap L 4 ω)) = Submodule.Quotient.mk ω
      rw [Submodule.Quotient.eq, z2fun_sub_eq_add, add_comm (canonEmb L 4 _) ω]
      have hd4 : coboundary L 4 ω = 0 := by
        ext ⟨⟨J, hJ⟩, _⟩
        have hle : J.card ≤ 4 := by simpa using Finset.card_le_univ J
        omega
      exact ⟨_, (cocycle_add_canon_eq_coboundary L 3 ω hd4).symm⟩)

noncomputable instance instFintypeH2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Fintype (H2 L) :=
  Fintype.ofEquiv (Dir 2 → ZMod 2) (h2Equiv L).symm.toEquiv

lemma card_H2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Fintype.card (H2 L) = 64 := by
  rw [Fintype.card_congr (h2Equiv L).toEquiv, Fintype.card_fun, ZMod.card, card_dir_2]; norm_num

/-- **Exact Betti Numbers and Euler Characteristic of `T⁴(L₀, L₁, L₂, L₃)` over `ZMod 2`.** -/
theorem betti_T4 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank (ZMod 2) (H0 L) = 1 ∧ Module.finrank (ZMod 2) (H1 L) = 4 ∧
    Module.finrank (ZMod 2) (H2 L) = 6 ∧ Module.finrank (ZMod 2) (H3 L) = 4 ∧
    Module.finrank (ZMod 2) (H4 L) = 1 ∧
    ((Module.finrank (ZMod 2) (H0 L) : ℤ) - Module.finrank (ZMod 2) (H1 L) +
      Module.finrank (ZMod 2) (H2 L) - Module.finrank (ZMod 2) (H3 L) +
      Module.finrank (ZMod 2) (H4 L) = 0) := by
  have b0 : Module.finrank (ZMod 2) (H0 L) = 1 := by rw [(h0Equiv L).finrank_eq, Module.finrank_pi, card_dir_0]
  have b1 : Module.finrank (ZMod 2) (H1 L) = 4 := by rw [(h1Equiv L).finrank_eq, Module.finrank_pi, card_dir_1]
  have b2 : Module.finrank (ZMod 2) (H2 L) = 6 := by rw [(h2Equiv L).finrank_eq, Module.finrank_pi, card_dir_2]
  have b3 : Module.finrank (ZMod 2) (H3 L) = 4 := by rw [(h3Equiv L).finrank_eq, Module.finrank_pi, card_dir_3]
  have b4 : Module.finrank (ZMod 2) (H4 L) = 1 := by rw [(h4Equiv L).finrank_eq, Module.finrank_pi, card_dir_4]
  exact ⟨b0, b1, b2, b3, b4, by omega⟩

/-- Exact dimension of `ker(d₁)` on `T⁴(L)`: `finrank (ker d₁) = |V| + 3`. -/
theorem finrank_ker_d1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank (ZMod 2) (LinearMap.ker (d1 L)) = Fintype.card (Vertex L) + 3 := by
  have hbetti := betti_T4 L
  have hV : 1 ≤ Fintype.card (Vertex L) := Fintype.card_pos
  have hr0 : Module.finrank (ZMod 2) (LinearMap.range (d0 L)) +
      Module.finrank (ZMod 2) (LinearMap.ker (d0 L)) = Module.finrank (ZMod 2) (C0 L) :=
    LinearMap.finrank_range_add_finrank_ker (d0 L)
  have hC0 : Module.finrank (ZMod 2) (C0 L) = Fintype.card (Vertex L) := by
    rw [Module.finrank_pi, card_cell]; simp
  have hb0 : Module.finrank (ZMod 2) (LinearMap.ker (d0 L)) = 1 := hbetti.1
  have hle : LinearMap.range (d0 L) ≤ LinearMap.ker (d1 L) := by
    rintro _ ⟨f, rfl⟩; exact congrFun (congrArg DFunLike.coe (d1_comp_d0 L)) f
  have hsub_eq : Module.finrank (ZMod 2) (coboundarySubmodule L 0) =
      Module.finrank (ZMod 2) (LinearMap.range (d0 L)) :=
    LinearEquiv.finrank_eq ⟨⟨⟨fun x => ⟨x.1.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hq : Module.finrank (ZMod 2) (H1 L) + Module.finrank (ZMod 2) (coboundarySubmodule L 0) =
      Module.finrank (ZMod 2) (LinearMap.ker (d1 L)) :=
    Submodule.finrank_quotient_add_finrank (coboundarySubmodule L 0)
  have hb1 : Module.finrank (ZMod 2) (H1 L) = 4 := hbetti.2.1; omega

/-- Exact cardinality of `ker(d₁)` on `T⁴(L)`: `|ker d₁| = 2^(|V| + 3)`. -/
theorem card_ker_d1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Nat.card (LinearMap.ker (d1 L)) = 2 ^ (Fintype.card (Vertex L) + 3) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_ker_d1]

/-! ### 3. Canonical `H²` Basis and Exact Nondegenerate Hyperbolic Poincaré Pairing -/

/-- The 6 canonical `H²(T⁴; ℤ₂)` basis classes indexed by 2-planes `I : Dir 2`. -/
def canonH2 (L : Fin 4 → ℕ) (I : Dir 2) : H2 L :=
  mkH2 L (canonEmb L 2 (Pi.single I 1)) (coboundary_canonEmb L 2 _)

private lemma dot_d1_hodge22 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (a : C1 L) (B : C2 L) (hB : d2 L B = 0) : dot L 2 (d1 L a) (hodge22 L B) = 0 := by
  rw [dot_coboundary]
  have hd1T : d1T L (hodge22 L B) = 0 := by
    apply (hodge13 L).injective; rw [← d2_hodge22, hodge22_involutive, hB, map_zero]
  simp [dot, hd1T]

/-- Exact Poincaré intersection pairing `H²(T⁴; ℤ₂) × H²(T⁴; ℤ₂) → ZMod 2`,
induced by `⟨[B], [B']⟩_{T⁴} = ∑_p B(p) · (★B')(p)`. -/
def h2Pairing (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    H2 L →ₗ[ZMod 2] H2 L →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (coboundarySubmodule L 1)
    { toFun := fun B =>
        Submodule.liftQ (coboundarySubmodule L 1)
          { toFun := fun B' => dot L 2 B.1 (hodge22 L B'.1)
            map_add' := fun B₁ B₂ => by simp [map_add, dot_add_right]
            map_smul' := fun r B' => by
              simp only [Submodule.coe_smul_of_tower, map_smul, dot, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring }
          (by rintro ⟨B', _⟩ ⟨a, rfl⟩; change dot L 2 B.1 (hodge22 L (d1 L a)) = 0
              rw [hodge22_self_adjoint, dot_comm]
              exact dot_d1_hodge22 L a B.1 (LinearMap.mem_ker.mp B.2))
      map_add' := fun B₁ B₂ => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B' =>
        dot_add_left L 2 B₁.1 B₂.1 (hodge22 L B'.1)
      map_smul' := fun r B => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B' => by
        change dot L 2 (r • B.1) (hodge22 L B'.1) = r * dot L 2 B.1 (hodge22 L B'.1)
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
    (by rintro ⟨B, _⟩ ⟨a, rfl⟩
        exact LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B' =>
          dot_d1_hodge22 L a B'.1 (LinearMap.mem_ker.mp B'.2))

@[simp]
lemma h2Pairing_mk (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (B B' : C2 L) (hB : d2 L B = 0) (hB' : d2 L B' = 0) :
    h2Pairing L (mkH2 L B hB) (mkH2 L B' hB') = dot L 2 B (hodge22 L B') := rfl

lemma h2Pairing_symm (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (x y : H2 L) :
    h2Pairing L x y = h2Pairing L y x := by
  induction x using Submodule.Quotient.induction_on with | _ B =>
  induction y using Submodule.Quotient.induction_on with | _ B' =>
  change dot L 2 B.1 (hodge22 L B'.1) = dot L 2 B'.1 (hodge22 L B.1)
  rw [hodge22_self_adjoint, dot_comm]

lemma h2Pairing_self (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (x : H2 L) :
    h2Pairing L x x = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ B =>
  exact hodge22_dot_self_eq_zero L B.1

/-- On the 6 canonical 2-torus cocycles `canonH2 I`, the Poincaré pairing is the exact
`6 × 6` hyperbolic pairing `δ_{J, Iᶜ}` (`H ⊕ H ⊕ H`). -/
theorem h2Pairing_canonH2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (I J : Dir 2) :
    h2Pairing L (canonH2 L I) (canonH2 L J) = if J = dirCompl2 I then 1 else 0 := by
  rw [canonH2, canonH2, h2Pairing_mk]; unfold dot
  simp only [canonEmb, hodge22, hodgeEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  by_cases hJ : J = dirCompl2 I
  · subst hJ; rw [if_pos rfl]
    let x₀ : Vertex L := fun μ => if μ ∈ I.1 then -1 else 1
    rw [Finset.sum_eq_single I]
    · rw [Finset.sum_eq_single x₀]
      · have h1 : ∀ μ ∈ I.1, x₀ μ = -1 := fun _ hμ => if_pos hμ
        have h2 : ∀ μ ∈ (dirCompl2 I).1, (-x₀) μ = -1 := fun _ hμ => by simp [x₀, Finset.mem_compl.mp hμ]
        change (if ∀ μ ∈ I.1, x₀ μ = -1 then Pi.single (M := fun _ => ZMod 2) I (1 : ZMod 2) I else 0) *
            (if ∀ μ ∈ (dirCompl2 I).1, (-x₀) μ = -1 then
              Pi.single (M := fun _ => ZMod 2) (dirCompl2 I) (1 : ZMod 2) (dirCompl2 I) else 0) = 1
        rw [if_pos h1, if_pos h2]; simp
      · intro x _ hne
        change (if ∀ μ ∈ I.1, x μ = -1 then Pi.single (M := fun _ => ZMod 2) I (1 : ZMod 2) I else 0) *
            (if ∀ μ ∈ (dirCompl2 I).1, (-x) μ = -1 then
              Pi.single (M := fun _ => ZMod 2) (dirCompl2 I) (1 : ZMod 2) (dirCompl2 I) else 0) = 0
        split_ifs with h1 h2
        · exfalso; apply hne; ext μ; by_cases hμ : μ ∈ I.1
          · simp [x₀, hμ, h1 μ hμ]
          · simp [x₀, hμ, neg_inj.mp (h2 μ (Finset.mem_compl.mpr hμ))]
        · ring
        · ring
        · ring
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · intro K _ hKI
      exact Finset.sum_eq_zero fun _ _ => by
        have h0 : Pi.single (M := fun _ => ZMod 2) I (1 : ZMod 2) K = 0 := Pi.single_eq_of_ne hKI 1
        split_ifs <;> simp [h0]
    · intro h; exact absurd (Finset.mem_univ I) h
  · rw [if_neg hJ]
    refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases hKI : K = I
    · have h0 : Pi.single (M := fun _ => ZMod 2) J (1 : ZMod 2) (dirCompl (rfl : 2 + 2 = 4) K) = 0 :=
        Pi.single_eq_of_ne (by rw [hKI]; exact Ne.symm hJ) 1
      split_ifs <;> simp [h0]
    · have h0 : Pi.single (M := fun _ => ZMod 2) I (1 : ZMod 2) K = 0 := Pi.single_eq_of_ne hKI 1
      split_ifs <;> simp [h0]

/-- Exact formula for `h2Pairing` in period coordinates `h2Equiv : H² ≃ₗ (Dir 2 → ZMod 2)`. -/
theorem h2Pairing_eq_period_dot (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (x y : H2 L) :
    h2Pairing L x y = ∑ I : Dir 2, h2Equiv L x I * h2Equiv L y (dirCompl2 I) := by
  have hcan : ∀ J : Dir 2, h2Equiv L (canonH2 L J) = Pi.single J 1 := fun _ => periodMap_canonEmb L 2 _
  have hexpand : ∀ z : H2 L, z = ∑ I : Dir 2, (h2Equiv L z I) • canonH2 L I := fun z => by
    apply (h2Equiv L).injective; rw [map_sum]; ext J
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single J]
    · simp [hcan J]
    · intro I _ hIJ; simp [hcan I, Pi.single_eq_of_ne (Ne.symm hIJ)]
    · intro h; exact absurd (Finset.mem_univ J) h
  conv_lhs => rw [hexpand x, hexpand y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_eq_single (dirCompl2 I)]
  · rw [h2Pairing_canonH2, if_pos rfl, mul_one, mul_comm]
  · intro J _ hJ; rw [h2Pairing_canonH2, if_neg hJ, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Nondegeneracy of the Poincaré intersection pairing on `H²(T⁴; ℤ₂)`. -/
theorem h2Pairing_nondegenerate (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {x : H2 L}
    (hx : ∀ y : H2 L, h2Pairing L x y = 0) : x = 0 := by
  apply (h2Equiv L).injective; rw [map_zero]; ext I
  have h := hx (canonH2 L (dirCompl2 I)); rw [h2Pairing_eq_period_dot] at h
  have hcan : h2Equiv L (canonH2 L (dirCompl2 I)) = Pi.single (dirCompl2 I) 1 := periodMap_canonEmb L 2 _
  rw [Finset.sum_eq_single I] at h
  · simpa [hcan] using h
  · intro J _ hJI
    have hne : dirCompl2 J ≠ dirCompl2 I := fun hc => hJI (by simpa [dirCompl2_involutive] using congrArg dirCompl2 hc)
    simp [hcan, Pi.single_eq_of_ne hne]
  · intro hm; exact absurd (Finset.mem_univ I) hm

end EverythingIsALie.LatticeGauge.WegnerDuality4D
