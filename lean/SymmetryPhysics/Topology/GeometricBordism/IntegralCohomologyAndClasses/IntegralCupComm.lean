/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralRelativeCohomology

/-!
# Signed Steenrod `cup_1` and Graded Commutativity of Integral Cup Product

Constructs Steenrod's signed `cup_1` product `intCochainCup1` on integral simplicial cochains,
proves its exact coboundary formula for cocycles `intCoboundary_intCochainCup1_of_cocycles`,
and deduces graded commutativity of both relative and absolute integral cup products:
`intCupRelSup_comm` and `intCup_comm` (`x ⌣ y = (-1)^(p * q) • (y ⌣ x)`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open scoped BigOperators

private def cup1FaceA (p' q' : ℕ) (j : Fin (p' + 1)) : ⦋p' + 1⦌ ⟶ ⦋p' + q' + 1⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ j.1 then a.1 else a.1 + q', by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ j.1 then a.1 else a.1 + q') ≤ (if b.1 ≤ j.1 then b.1 else b.1 + q')
    split_ifs <;> omega⟩

private def cup1FaceB (p' q' : ℕ) (j : Fin (p' + 1)) : ⦋q' + 1⦌ ⟶ ⦋p' + q' + 1⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨j.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

private def cup1FPlus (p' q' : ℕ) (k : Fin (p' + 2)) : ⦋p' + 2⦌ ⟶ ⦋p' + q' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ k.1 then a.1 else a.1 + q', by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ k.1 then a.1 else a.1 + q') ≤ (if b.1 ≤ k.1 then b.1 else b.1 + q')
    split_ifs <;> omega⟩

private def cup1G (p' q' : ℕ) (k : Fin (p' + 2)) : ⦋q' + 1⦌ ⟶ ⦋p' + q' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨k.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

private def cup1H (p' q' : ℕ) (j : Fin (p' + 1)) : ⦋p' + 1⦌ ⟶ ⦋p' + q' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ j.1 then a.1 else a.1 + q' + 1, by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ j.1 then a.1 else a.1 + q' + 1) ≤ (if b.1 ≤ j.1 then b.1 else b.1 + q' + 1)
    split_ifs <;> omega⟩

private def cup1GPlus (p' q' : ℕ) (j : Fin (p' + 1)) : ⦋q' + 2⦌ ⟶ ⦋p' + q' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨j.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

/-- Signed Steenrod `cup_1` product on integral cochains for positive degrees. -/
def intCochainCup1 (S : SSet.{0}) {p' q' : ℕ} (α : IntCochain S (p' + 1)) (β : IntCochain S (q' + 1)) :
    IntCochain S (p' + q' + 1) :=
  fun σ => ∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q') *
    α (S.map (cup1FaceA p' q' j).op σ) * β (S.map (cup1FaceB p' q' j).op σ)

private lemma val_succAbove' {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

/-- Exact coboundary of `intCochainCup1` for cocycles `dα = 0, dβ = 0`. -/
theorem intCoboundary_intCochainCup1_of_cocycles (S : SSet.{0}) {p' q' : ℕ}
    {α : IntCochain S (p' + 1)} {β : IntCochain S (q' + 1)}
    (hα : intCoboundary S (p' + 1) α = 0) (hβ : intCoboundary S (q' + 1) β = 0) :
    intCoboundary S (p' + q' + 1) (intCochainCup1 S α β) =
      (-1 : ℤ) ^ (q' + 1) • intCochainCast S (by omega : (q' + 1) + (p' + 1) = p' + q' + 2) (intCochainCup S β α) -
      (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) •
        intCochainCast S (by omega : (p' + 1) + (q' + 1) = p' + q' + 2) (intCochainCup S α β) := by
  funext τ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (σ : S _⦋l⦌),
      S.map u.op (S.map v.op σ) = S.map (u ≫ v).op σ := fun u v σ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (σ : S _⦋m + 1⦌), S.δ i σ = S.map (SimplexCategory.δ i).op σ := fun _ _ => rfl
  have hZα : ∑ k : Fin (p' + 2), (-1 : ℤ) ^ (k.1 * q' + q') *
      (∑ r : Fin (p' + 3), (-1 : ℤ) ^ r.1 * α (S.δ r (S.map (cup1FPlus p' q' k).op τ))) *
      β (S.map (cup1G p' q' k).op τ) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hk := congrFun hα (S.map (cup1FPlus p' q' k).op τ)
      simp only [intCoboundary_apply, Pi.zero_apply] at hk; rw [hk]; ring
  have hZβ : ∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1) *
      α (S.map (cup1H p' q' j).op τ) *
      (∑ m : Fin (q' + 3), (-1 : ℤ) ^ m.1 * β (S.δ m (S.map (cup1GPlus p' q' j).op τ))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj := congrFun hβ (S.map (cup1GPlus p' q' j).op τ)
      simp only [intCoboundary_apply, Pi.zero_apply] at hj; rw [hj]; ring
  have hLHS : intCoboundary S (p' + q' + 1) (intCochainCup1 S α β) τ =
      ∑ j : Fin (p' + 1), ∑ i : Fin (p' + q' + 3), (-1 : ℤ) ^ (i.1 + j.1 * q') *
        α (S.map (cup1FaceA p' q' j ≫ SimplexCategory.δ i).op τ) *
        β (S.map (cup1FaceB p' q' j ≫ SimplexCategory.δ i).op τ) := by
    simp only [intCoboundary_apply, intCochainCup1, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hδ, hmap, hmap, pow_add]; ring
  have hsplit : ∀ j : Fin (p' + 1),
      (∑ i : Fin (p' + q' + 3), (-1 : ℤ) ^ (i.1 + j.1 * q') *
        α (S.map (cup1FaceA p' q' j ≫ SimplexCategory.δ i).op τ) *
        β (S.map (cup1FaceB p' q' j ≫ SimplexCategory.δ i).op τ)) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => r.1 ≤ j.1),
        (-1 : ℤ) ^ (j.1 * q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' j.succ).op τ)) *
          β (S.map (cup1G p' q' j.succ).op τ)) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (q' + 3) => 0 < m.1 ∧ m.1 < q' + 2),
        (-1 : ℤ) ^ (j.1 * q' + j.1 + m.1) * α (S.map (cup1H p' q' j).op τ) *
          β (S.δ m (S.map (cup1GPlus p' q' j).op τ))) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => j.1 + 2 ≤ r.1),
        (-1 : ℤ) ^ (j.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' j.castSucc).op τ)) *
          β (S.map (cup1G p' q' j.castSucc).op τ)) := by
    intro j
    let f : Fin (p' + q' + 3) → ℤ := fun i => (-1 : ℤ) ^ (i.1 + j.1 * q') *
      α (S.map (cup1FaceA p' q' j ≫ SimplexCategory.δ i).op τ) *
      β (S.map (cup1FaceB p' q' j ≫ SimplexCategory.δ i).op τ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p' + q' + 3) => i.1 ≤ j.1 + q' + 1) f,
      ← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (p' + q' + 3) => i.1 ≤ j.1) f]
    congr 1
    · congr 1
      · refine Finset.sum_nbij (fun i => ⟨min i.1 (p' + 2), by omega⟩)
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h => by
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
            have hm := congrArg Fin.val h; dsimp at hm; exact Fin.ext (by omega))
          (fun r hr => by
            rw [Finset.mem_coe, Finset.mem_filter] at hr
            exact ⟨⟨r.1, by omega⟩, by rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]; exact ⟨⟨Finset.mem_univ _, by dsimp; omega⟩, hr.2⟩,
              Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hA : cup1FaceA p' q' j ≫ SimplexCategory.δ i = SimplexCategory.δ ⟨min i.1 (p' + 2), by omega⟩ ≫ cup1FPlus p' q' j.succ := by
              ext a
              change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + q', _⟩ : ℕ) =
                if ((⟨min i.1 (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) ≤ j.1 + 1 then
                  ((⟨min i.1 (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) else
                  ((⟨min i.1 (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) + q'
              simp only [val_succAbove']; split_ifs <;> omega
            have hB : cup1FaceB p' q' j ≫ SimplexCategory.δ i = cup1G p' q' j.succ := by
              ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + 1 + b.1
              simp only [val_succAbove']; split_ifs <;> omega
            dsimp only [f]; rw [hA, hB, hδ, hmap]; have hm : min i.1 (p' + 2) = i.1 := by omega
            simp only [hm]; ring_nf)
      · refine Finset.sum_nbij (fun i => ⟨min (i.1 - j.1) (q' + 2), by omega⟩)
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h => by
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
            have hm := congrArg Fin.val h; dsimp at hm; exact Fin.ext (by omega))
          (fun m hm => by
            rw [Finset.mem_coe, Finset.mem_filter] at hm
            exact ⟨⟨j.1 + m.1, by omega⟩, by
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hA : cup1FaceA p' q' j ≫ SimplexCategory.δ i = cup1H p' q' j := by
              ext a; change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + q', _⟩ : ℕ) =
                if a.1 ≤ j.1 then a.1 else a.1 + q' + 1
              simp only [val_succAbove']; split_ifs <;> omega
            have hB : cup1FaceB p' q' j ≫ SimplexCategory.δ i =
                SimplexCategory.δ ⟨min (i.1 - j.1) (q' + 2), by omega⟩ ≫ cup1GPlus p' q' j := by
              ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + ((⟨min (i.1 - j.1) (q' + 2), _⟩ : Fin (q' + 3)).succAbove b : ℕ)
              simp only [val_succAbove']; split_ifs <;> omega
            dsimp only [f]; rw [hA, hB, hδ, hmap]
            have hexp : i.1 + j.1 * q' = j.1 * q' + j.1 + min (i.1 - j.1) (q' + 2) := by omega
            rw [hexp])
    · refine Finset.sum_nbij (fun i => ⟨min (i.1 - q') (p' + 2), by omega⟩)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h => by
          rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
          have hm := congrArg Fin.val h; dsimp at hm; exact Fin.ext (by omega))
        (fun r hr => by
          rw [Finset.mem_coe, Finset.mem_filter] at hr
          exact ⟨⟨r.1 + q', by omega⟩, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hA : cup1FaceA p' q' j ≫ SimplexCategory.δ i =
              SimplexCategory.δ ⟨min (i.1 - q') (p' + 2), by omega⟩ ≫ cup1FPlus p' q' j.castSucc := by
            ext a
            change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + q', _⟩ : ℕ) =
              if ((⟨min (i.1 - q') (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) ≤ j.1 then
                ((⟨min (i.1 - q') (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) else
                ((⟨min (i.1 - q') (p' + 2), by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) + q'
            simp only [val_succAbove']; split_ifs <;> omega
          have hB : cup1FaceB p' q' j ≫ SimplexCategory.δ i = cup1G p' q' j.castSucc := by
            ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + b.1
            simp only [val_succAbove']; split_ifs <;> omega
          dsimp only [f]; rw [hA, hB, hδ, hmap]
          have hexp : i.1 + j.1 * q' = j.1 * q' + q' + min (i.1 - q') (p' + 2) := by omega
          rw [hexp])
  have h1 : ∀ k : Fin (p' + 2),
      (-1 : ℤ) ^ (k.1 * q' + q') * (∑ r : Fin (p' + 3), (-1 : ℤ) ^ r.1 * α (S.δ r (S.map (cup1FPlus p' q' k).op τ))) *
        β (S.map (cup1G p' q' k).op τ) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => r.1 < k.1),
        (-1 : ℤ) ^ (k.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) +
      (-1 : ℤ) ^ (k.1 * q' + q' + k.1) * α (S.δ ⟨k.1, by omega⟩ (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ) +
      (-1 : ℤ) ^ (k.1 * q' + q' + (k.1 + 1)) * α (S.δ ⟨k.1 + 1, by omega⟩ (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => k.1 + 2 ≤ r.1),
        (-1 : ℤ) ^ (k.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) := by
    intro k
    let t : Fin (p' + 3) → ℤ := fun r => (-1 : ℤ) ^ (k.1 * q' + q' + r.1) *
      α (S.δ r (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)
    have hmul : (-1 : ℤ) ^ (k.1 * q' + q') * (∑ r : Fin (p' + 3), (-1 : ℤ) ^ r.1 * α (S.δ r (S.map (cup1FPlus p' q' k).op τ))) *
        β (S.map (cup1G p' q' k).op τ) = ∑ r : Fin (p' + 3), t r := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; dsimp only [t]; rw [pow_add]; ring
    rw [hmul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (p' + 3) => r.1 < k.1) t,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun r => ¬ r.1 < k.1) (fun r : Fin (p' + 3) => k.1 + 2 ≤ r.1) t]
    have hmid : Finset.filter (fun r : Fin (p' + 3) => ¬ k.1 + 2 ≤ r.1) (Finset.filter (fun r => ¬ r.1 < k.1) Finset.univ) =
        {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hhi : Finset.filter (fun r : Fin (p' + 3) => k.1 + 2 ≤ r.1) (Finset.filter (fun r => ¬ r.1 < k.1) Finset.univ) =
        Finset.univ.filter (fun r : Fin (p' + 3) => k.1 + 2 ≤ r.1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hmid, hhi, Finset.sum_pair (by simp [Fin.ext_iff])]; dsimp only [t]; ring
  have h2 : ∀ j : Fin (p' + 1),
      (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) *
        (∑ m : Fin (q' + 3), (-1 : ℤ) ^ m.1 * β (S.δ m (S.map (cup1GPlus p' q' j).op τ))) =
      (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (q' + 3) => 0 < m.1 ∧ m.1 < q' + 2),
        (-1 : ℤ) ^ (j.1 * q' + j.1 + m.1) * α (S.map (cup1H p' q' j).op τ) * β (S.δ m (S.map (cup1GPlus p' q' j).op τ))) +
      (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 2) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ) := by
    intro j
    have hG0 : SimplexCategory.δ (0 : Fin (q' + 3)) ≫ cup1GPlus p' q' j = cup1G p' q' j.succ := by
      ext b; change j.1 + ((0 : Fin (q' + 3)).succAbove b : ℕ) = j.1 + 1 + b.1; simp; omega
    have hGL : SimplexCategory.δ (Fin.last (q' + 2)) ≫ cup1GPlus p' q' j = cup1G p' q' j.castSucc := by
      ext b; change j.1 + ((Fin.last (q' + 2)).succAbove b : ℕ) = j.1 + b.1; simp
    let s : Fin (q' + 3) → ℤ := fun m => (-1 : ℤ) ^ (j.1 * q' + j.1 + m.1) *
      α (S.map (cup1H p' q' j).op τ) * β (S.δ m (S.map (cup1GPlus p' q' j).op τ))
    have hmul : (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) *
        (∑ m : Fin (q' + 3), (-1 : ℤ) ^ m.1 * β (S.δ m (S.map (cup1GPlus p' q' j).op τ))) = ∑ m : Fin (q' + 3), s m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [s]; rw [pow_add]; ring
    rw [hmul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (q' + 3) => 0 < m.1 ∧ m.1 < q' + 2) s]
    have hend : Finset.filter (fun m : Fin (q' + 3) => ¬ (0 < m.1 ∧ m.1 < q' + 2)) Finset.univ = {0, Fin.last (q' + 2)} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    rw [hend, Finset.sum_pair (by simp [Fin.ext_iff])]
    dsimp only [s]; rw [hδ, hδ, hmap, hmap, hG0, hGL, Fin.val_zero, Fin.val_last, add_zero, ← add_assoc]; ring
  have hH_succ : ∀ j : Fin (p' + 1), SimplexCategory.δ ⟨j.1 + 1, by omega⟩ ≫ cup1FPlus p' q' j.succ = cup1H p' q' j := by
    intro j; ext a
    change (if ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) ≤ j.1 + 1 then
      ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) else
      ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) + q') = if a.1 ≤ j.1 then a.1 else a.1 + q' + 1
    simp only [val_succAbove']; split_ifs <;> omega
  have hH_cast : ∀ j : Fin (p' + 1), SimplexCategory.δ ⟨j.1 + 1, by omega⟩ ≫ cup1FPlus p' q' j.castSucc = cup1H p' q' j := by
    intro j; ext a
    change (if ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) ≤ j.1 then
      ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) else
      ((⟨j.1 + 1, by omega⟩ : Fin (p' + 3)).succAbove a : ℕ) + q') = if a.1 ≤ j.1 then a.1 else a.1 + q' + 1
    simp only [val_succAbove']; split_ifs <;> omega
  have hEnd0A : SimplexCategory.δ (0 : Fin (p' + 3)) ≫ cup1FPlus p' q' 0 =
      backFace (q' + 1) (p' + 1) ≫ simplexCast (by omega : (q' + 1) + (p' + 1) = p' + q' + 2) := by
    ext a
    change (if ((0 : Fin (p' + 3)).succAbove a : ℕ) ≤ 0 then ((0 : Fin (p' + 3)).succAbove a : ℕ) else
      ((0 : Fin (p' + 3)).succAbove a : ℕ) + q') = q' + 1 + a.1
    simp only [val_succAbove', Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.le_zero]; omega
  have hEnd0B : cup1G p' q' 0 = frontFace (q' + 1) (p' + 1) ≫ simplexCast (by omega : (q' + 1) + (p' + 1) = p' + q' + 2) := by
    ext b; change 0 + b.1 = b.1; omega
  have hEndLA : SimplexCategory.δ (Fin.last (p' + 2)) ≫ cup1FPlus p' q' (Fin.last (p' + 1)) =
      frontFace (p' + 1) (q' + 1) ≫ simplexCast (by omega : (p' + 1) + (q' + 1) = p' + q' + 2) := by
    ext a
    change (if ((Fin.last (p' + 2)).succAbove a : ℕ) ≤ p' + 1 then
      ((Fin.last (p' + 2)).succAbove a : ℕ) else ((Fin.last (p' + 2)).succAbove a : ℕ) + q') = a.1
    simp only [val_succAbove', Fin.val_last]; split_ifs <;> omega
  have hEndLB : cup1G p' q' (Fin.last (p' + 1)) =
      backFace (p' + 1) (q' + 1) ≫ simplexCast (by omega : (p' + 1) + (q' + 1) = p' + q' + 2) := by
    ext b; change (p' + 1) + b.1 = (p' + 1) + b.1; rfl
  have hcomb : intCoboundary S (p' + q' + 1) (intCochainCup1 S α β) τ =
      intCoboundary S (p' + q' + 1) (intCochainCup1 S α β) τ -
      (∑ k : Fin (p' + 2), (-1 : ℤ) ^ (k.1 * q' + q') *
        (∑ r : Fin (p' + 3), (-1 : ℤ) ^ r.1 * α (S.δ r (S.map (cup1FPlus p' q' k).op τ))) * β (S.map (cup1G p' q' k).op τ)) -
      (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) *
        (∑ m : Fin (q' + 3), (-1 : ℤ) ^ m.1 * β (S.δ m (S.map (cup1GPlus p' q' j).op τ)))) := by
    rw [hZα, hZβ, sub_zero, sub_zero]
  rw [hcomb, hLHS]
  simp_rw [hsplit, h1, h2, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin (p' + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => r.1 < k.1),
        (-1 : ℤ) ^ (k.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) =
      ∑ j : Fin (p' + 1), ∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => r.1 ≤ j.1),
        (-1 : ℤ) ^ (j.1 * q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' j.succ).op τ)) * β (S.map (cup1G p' q' j.succ).op τ) := by
    rw [Fin.sum_univ_succ]
    have h0 : Finset.univ.filter (fun r : Fin (p' + 3) => r.1 < (0 : Fin (p' + 2)).1) = ∅ := by ext r; simp
    rw [h0, Finset.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : Finset.univ.filter (fun r : Fin (p' + 3) => r.1 < j.succ.1) = Finset.univ.filter (fun r : Fin (p' + 3) => r.1 ≤ j.1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
    rw [hf]; refine Finset.sum_congr rfl fun r _ => ?_
    have hpow : (-1 : ℤ) ^ (j.succ.1 * q' + q' + r.1) = (-1 : ℤ) ^ (j.1 * q' + r.1) := by
      rw [Fin.val_succ, show (j.1 + 1) * q' + q' + r.1 = (j.1 * q' + r.1) + 2 * q' by ring, pow_add, pow_mul]; norm_num
    rw [hpow]
  have hs4 : (∑ k : Fin (p' + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => k.1 + 2 ≤ r.1),
        (-1 : ℤ) ^ (k.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) =
      ∑ j : Fin (p' + 1), ∑ r ∈ Finset.univ.filter (fun r : Fin (p' + 3) => j.1 + 2 ≤ r.1),
        (-1 : ℤ) ^ (j.1 * q' + q' + r.1) * α (S.δ r (S.map (cup1FPlus p' q' j.castSucc).op τ)) * β (S.map (cup1G p' q' j.castSucc).op τ) := by
    rw [Fin.sum_univ_castSucc]
    have hL : Finset.univ.filter (fun r : Fin (p' + 3) => (Fin.last (p' + 1)).1 + 2 ≤ r.1) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.notMem_empty, iff_false]; omega
    rw [hL, Finset.sum_empty, add_zero]; simp only [Fin.val_castSucc]
  have hs2 : (∑ k : Fin (p' + 2), (-1 : ℤ) ^ (k.1 * q' + q' + k.1) *
        α (S.δ ⟨k.1, by omega⟩ (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) =
      (-1 : ℤ) ^ q' * α (S.map (backFace (q' + 1) (p' + 1)).op (S.map (simplexCast (by omega : (q' + 1) + (p' + 1) = p' + q' + 2)).op τ)) *
        β (S.map (frontFace (q' + 1) (p' + 1)).op (S.map (simplexCast (by omega : (q' + 1) + (p' + 1) = p' + q' + 2)).op τ)) +
      ∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ) := by
    rw [Fin.sum_univ_succ]; congr 1
    · rw [hδ, hmap, hmap, hmap, show (⟨(0 : Fin (p' + 2)).1, _⟩ : Fin (p' + 3)) = 0 from Fin.ext rfl, hEnd0A, hEnd0B]
      simp only [Fin.val_zero, zero_mul, zero_add, add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hδ, hmap, show (⟨j.succ.1, _⟩ : Fin (p' + 3)) = ⟨j.1 + 1, by omega⟩ from Fin.ext rfl, hH_succ]
      have hpow : (-1 : ℤ) ^ (j.succ.1 * q' + q' + j.succ.1) = (-1 : ℤ) ^ (j.1 * q' + j.1 + 1) := by
        rw [Fin.val_succ, show (j.1 + 1) * q' + q' + (j.1 + 1) = (j.1 * q' + j.1 + 1) + 2 * q' by ring, pow_add, pow_mul]; norm_num
      rw [hpow]
  have hs3 : (∑ k : Fin (p' + 2), (-1 : ℤ) ^ (k.1 * q' + q' + (k.1 + 1)) *
        α (S.δ ⟨k.1 + 1, by omega⟩ (S.map (cup1FPlus p' q' k).op τ)) * β (S.map (cup1G p' q' k).op τ)) =
      (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ)) +
      (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) *
        α (S.map (frontFace (p' + 1) (q' + 1)).op (S.map (simplexCast (by omega : (p' + 1) + (q' + 1) = p' + q' + 2)).op τ)) *
        β (S.map (backFace (p' + 1) (q' + 1)).op (S.map (simplexCast (by omega : (p' + 1) + (q' + 1) = p' + q' + 2)).op τ)) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc]; rw [hδ, hmap, hH_cast, show j.1 * q' + q' + (j.1 + 1) = j.1 * q' + j.1 + q' + 1 by ring]
    · rw [hδ, hmap, hmap, hmap, show (⟨(Fin.last (p' + 1)).1 + 1, _⟩ : Fin (p' + 3)) = Fin.last (p' + 2) from Fin.ext rfl, hEndLA, hEndLB]
      have hpow : (-1 : ℤ) ^ ((Fin.last (p' + 1)).1 * q' + q' + ((Fin.last (p' + 1)).1 + 1)) =
          (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) := by
        rw [Fin.val_last, show (p' + 1) * q' + q' + (p' + 1 + 1) = (p' + 1) * (q' + 1) + q' + 1 by ring]
      rw [hpow]
  rw [hs1, hs2, hs3, hs4]
  have hneg1 : (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ)) =
      -(∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
  have hneg2 : (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ)) =
      -(∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 2) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [show j.1 * q' + j.1 + q' + 2 = (j.1 * q' + j.1 + q' + 1) + 1 by omega, pow_succ]; ring
  have hneg2' : (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ)) +
      (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + q' + 2) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.castSucc).op τ)) = 0 := by
    rw [hneg2, neg_add_cancel]
  have hneg1' : (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1 + 1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ)) +
      (∑ j : Fin (p' + 1), (-1 : ℤ) ^ (j.1 * q' + j.1) * α (S.map (cup1H p' q' j).op τ) * β (S.map (cup1G p' q' j.succ).op τ)) = 0 := by
    rw [hneg1, neg_add_cancel]
  change _ = (-1 : ℤ) ^ (q' + 1) * (β _ * α _) - (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) * (α _ * β _)
  rw [pow_succ (-1 : ℤ) q']; linarith

private lemma intCocycle_zero_eq_verts (S : SSet.{0}) {α : IntCochain S 0} (hα : intCoboundary S 0 α = 0)
    {n : ℕ} (σ : S _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    α (S.map (SimplexCategory.mkHom ⟨fun _ => i, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ) =
    α (S.map (SimplexCategory.mkHom ⟨fun _ => j, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ) := by
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun a => if a = 0 then i else j, fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have h : ∑ x : Fin 2, (-1 : ℤ) ^ x.1 * α (S.δ x (S.map e.op σ)) = 0 := congrFun hα (S.map e.op σ)
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at h
  have h0 : S.δ 0 (S.map e.op σ) = S.map (SimplexCategory.mkHom ⟨fun _ => j, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ := by
    change (S.map e.op ≫ S.map (SimplexCategory.δ 0).op) σ = _; rw [← S.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ => S.map φ.op σ) (by ext a; fin_cases a; rfl)
  have h1 : S.δ 1 (S.map e.op σ) = S.map (SimplexCategory.mkHom ⟨fun _ => i, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ := by
    change (S.map e.op ≫ S.map (SimplexCategory.δ 1).op) σ = _; rw [← S.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ => S.map φ.op σ) (by ext a; fin_cases a; rfl)
  rw [h0, h1] at h; linarith

/-- **Graded Commutativity of Relative Integral Cup Product:**
`x ⌣ y = (-1)^(p * q) • (y ⌣ x)` on `H^*(S, A ⊔ B; ℤ)`. -/
theorem intCupRelSup_comm (S : SSet.{0}) (A B : S.Subcomplex) {p q : ℕ}
    (x : IntRelCohomology S A p) (y : IntRelCohomology S B q) :
    intCupRelSup S A B x y = (-1 : ℤ) ^ (p * q) •
      intRelCohomologySubCast (sup_comm B A) (p + q)
        (intRelCohomologyCast S (B ⊔ A) (Nat.add_comm q p) (intCupRelSup S B A y x)) := by
  refine Quotient.inductionOn₂' x y fun α β => ?_
  cases p with
  | zero =>
    have h0 : ∀ {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂) {m n : ℕ} (hm : m = n)
        (u : intRelCocycles S D₁ m) (v : intRelCocycles S D₂ n),
        u.1 = intCochainCast S hm.symm v.1 →
        intRelCohomologyMk S D₁ m u = intRelCohomologySubCast hD.symm m (intRelCohomologyCast S D₂ hm.symm (intRelCohomologyMk S D₂ n v)) := by
      rintro _ _ rfl _ _ rfl _ _ huv; exact congrArg (intRelCohomologyMk S _ _) (Subtype.ext (by simpa using huv))
    rw [zero_mul, pow_zero, one_smul]
    refine h0 (sup_comm A B) (Nat.add_comm 0 q) _ _ (funext fun σ => ?_)
    change α.1 (S.map (frontFace 0 q).op σ) * β.1 (S.map (backFace 0 q).op σ) =
      β.1 (S.map (frontFace q 0).op (S.map (simplexCast (Nat.add_comm q 0)).op σ)) *
      α.1 (S.map (backFace q 0).op (S.map (simplexCast (Nat.add_comm q 0)).op σ))
    have hB : S.map (backFace 0 q).op σ = S.map (frontFace q 0).op (S.map (simplexCast (Nat.add_comm q 0)).op σ) := by
      change _ = (S.map (simplexCast (Nat.add_comm q 0)).op ≫ S.map (frontFace q 0).op) σ
      rw [← S.map_comp, ← op_comp]
      exact congrArg (fun φ : ⦋q⦌ ⟶ ⦋0 + q⦌ => S.map φ.op σ) (by ext i; change 0 + i.1 = i.1; omega)
    have hA : α.1 (S.map (frontFace 0 q).op σ) =
        α.1 (S.map (backFace q 0).op (S.map (simplexCast (Nat.add_comm q 0)).op σ)) := by
      change _ = α.1 ((S.map (simplexCast (Nat.add_comm q 0)).op ≫ S.map (backFace q 0).op) σ)
      rw [← S.map_comp, ← op_comp,
        show frontFace 0 q = SimplexCategory.mkHom ⟨fun _ => (0 : Fin (0 + q + 1)), fun _ _ _ => le_rfl⟩ by ext i; fin_cases i; rfl,
        show backFace q 0 ≫ simplexCast (Nat.add_comm q 0) = SimplexCategory.mkHom ⟨fun _ => Fin.last (0 + q), fun _ _ _ => le_rfl⟩ by ext i; fin_cases i; change q + 0 = 0 + q; omega]
      exact intCocycle_zero_eq_verts S α.2.2 σ 0 (Fin.last (0 + q)) (Fin.zero_le _)
    rw [hB, hA, mul_comm]
  | succ p' =>
    cases q with
    | zero =>
      have h0 : ∀ {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂) {m n : ℕ} (hm : m = n)
          (u : intRelCocycles S D₁ m) (v : intRelCocycles S D₂ n),
          u.1 = intCochainCast S hm.symm v.1 →
          intRelCohomologyMk S D₁ m u = intRelCohomologySubCast hD.symm m (intRelCohomologyCast S D₂ hm.symm (intRelCohomologyMk S D₂ n v)) := by
        rintro _ _ rfl _ _ rfl _ _ huv; exact congrArg (intRelCohomologyMk S _ _) (Subtype.ext (by simpa using huv))
      rw [mul_zero, pow_zero, one_smul]
      refine h0 (sup_comm A B) (Nat.add_comm (p' + 1) 0) _ _ (funext fun σ => ?_)
      change α.1 (S.map (frontFace (p' + 1) 0).op σ) * β.1 (S.map (backFace (p' + 1) 0).op σ) =
        β.1 (S.map (frontFace 0 (p' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op σ)) *
        α.1 (S.map (backFace 0 (p' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op σ))
      have hA : S.map (frontFace (p' + 1) 0).op σ = S.map (backFace 0 (p' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op σ) := by
        change _ = (S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op ≫ S.map (backFace 0 (p' + 1)).op) σ
        rw [← S.map_comp, ← op_comp]
        exact congrArg (fun φ : ⦋p' + 1⦌ ⟶ ⦋p' + 1 + 0⦌ => S.map φ.op σ) (by ext i; change i.1 = 0 + i.1; omega)
      have hB : β.1 (S.map (backFace (p' + 1) 0).op σ) =
          β.1 (S.map (frontFace 0 (p' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op σ)) := by
        change _ = β.1 ((S.map (simplexCast (Nat.add_comm 0 (p' + 1))).op ≫ S.map (frontFace 0 (p' + 1)).op) σ)
        rw [← S.map_comp, ← op_comp,
          show backFace (p' + 1) 0 = SimplexCategory.mkHom ⟨fun _ => Fin.last (p' + 1 + 0), fun _ _ _ => le_rfl⟩ by ext i; fin_cases i; rfl,
          show frontFace 0 (p' + 1) ≫ simplexCast (Nat.add_comm 0 (p' + 1)) = SimplexCategory.mkHom ⟨fun _ => (0 : Fin (p' + 1 + 0 + 1)), fun _ _ _ => le_rfl⟩ by ext i; fin_cases i; rfl]
        exact (intCocycle_zero_eq_verts S β.2.2 σ 0 (Fin.last (p' + 1 + 0)) (Fin.zero_le _)).symm
      rw [hA, hB, mul_comm]
    | succ q' =>
      let hcast : (p' + 1) + (q' + 1) = p' + q' + 2 := by omega
      apply (intRelCohomologyCast S (A ⊔ B) hcast).injective
      rw [← sub_eq_zero, map_zsmul]
      change intRelCohomologyCast S (A ⊔ B) hcast (intCupRelSup S A B (intRelCohomologyMk S A (p' + 1) α) (intRelCohomologyMk S B (q' + 1) β)) -
        (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) • intRelCohomologyCast S (A ⊔ B) hcast
          (intRelCohomologySubCast (sup_comm B A) ((p' + 1) + (q' + 1))
            (intRelCohomologyCast S (B ⊔ A) (Nat.add_comm (q' + 1) (p' + 1))
              (intCupRelSup S B A (intRelCohomologyMk S B (q' + 1) β) (intRelCohomologyMk S A (p' + 1) α)))) = 0
      have hmk : ∀ {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂) {m n : ℕ} (hm : m = n) (z : intRelCocycles S D₁ m),
          intRelCohomologyCast S D₂ hm (intRelCohomologySubCast hD m (intRelCohomologyMk S D₁ m z)) =
            intRelCohomologyMk S D₂ n ⟨intCochainCast S hm z.1,
              by subst hD; subst hm; simpa using z.2.1, by subst hD; subst hm; simpa using z.2.2⟩ := by
        rintro _ _ rfl _ _ rfl z; exact congrArg (intRelCohomologyMk S _ _) (Subtype.ext (by simp))
      have hmemCast : ∀ {D : S.Subcomplex} {m n : ℕ} (hm : m = n) {γ : IntCochain S m},
          γ ∈ intRelCochains S D m → intCochainCast S hm γ ∈ intRelCochains S D n := by
        rintro _ _ _ rfl _ h; simpa using h
      have hcocCast : ∀ {m n : ℕ} (hm : m = n) {γ : IntCochain S m},
          γ ∈ intCocycles S m → intCochainCast S hm γ ∈ intCocycles S n := by
        rintro _ _ rfl _ h; simpa using h
      have hmk1 : intRelCohomologyCast S (A ⊔ B) hcast (intCupRelSup S A B (intRelCohomologyMk S A (p' + 1) α) (intRelCohomologyMk S B (q' + 1) β)) =
          intRelCohomologyMk S (A ⊔ B) (p' + q' + 2) ⟨intCochainCast S hcast (intCochainCup S α.1 β.1),
            hmemCast hcast (intCochainCup_mem_relCochains_sup S A B α.2.1 β.2.1),
            hcocCast hcast (show intCoboundary S ((p' + 1) + (q' + 1)) (intCochainCup S α.1 β.1) = 0 by
              rw [intCoboundary_intCochainCup, show intCoboundary S (p' + 1) α.1 = 0 from α.2.2,
                show intCoboundary S (q' + 1) β.1 = 0 from β.2.2]; simp)⟩ := hmk rfl hcast _
      have hmk2 : intRelCohomologyCast S (A ⊔ B) hcast (intRelCohomologySubCast (sup_comm B A) ((p' + 1) + (q' + 1))
            (intRelCohomologyCast S (B ⊔ A) (Nat.add_comm (q' + 1) (p' + 1))
              (intCupRelSup S B A (intRelCohomologyMk S B (q' + 1) β) (intRelCohomologyMk S A (p' + 1) α)))) =
          intRelCohomologyMk S (A ⊔ B) (p' + q' + 2)
            ⟨intCochainCast S (by omega : (q' + 1) + (p' + 1) = p' + q' + 2) (intCochainCup S β.1 α.1),
              hmemCast _ (by rw [sup_comm]; exact intCochainCup_mem_relCochains_sup S B A β.2.1 α.2.1),
              hcocCast _ (show intCoboundary S ((q' + 1) + (p' + 1)) (intCochainCup S β.1 α.1) = 0 by
                rw [intCoboundary_intCochainCup, show intCoboundary S (q' + 1) β.1 = 0 from β.2.2,
                  show intCoboundary S (p' + 1) α.1 = 0 from α.2.2]; simp)⟩ := by
        have : ∀ {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂) {k l m : ℕ} (h1 : k = l) (h2 : l = m) (z : intRelCocycles S D₁ k),
            intRelCohomologyCast S D₂ h2 (intRelCohomologySubCast hD l (intRelCohomologyCast S D₁ h1 (intRelCohomologyMk S D₁ k z))) =
              intRelCohomologyMk S D₂ m ⟨intCochainCast S (h1.trans h2) z.1,
                by subst hD; subst h1; subst h2; simpa using z.2.1,
                by subst hD; subst h1; subst h2; simpa using z.2.2⟩ := by
          rintro _ _ rfl _ _ _ rfl rfl z; exact congrArg (intRelCohomologyMk S _ _) (Subtype.ext (by simp))
        exact this (sup_comm B A) (Nat.add_comm (q' + 1) (p' + 1)) hcast _
      rw [hmk1, hmk2, ← map_zsmul (intRelCohomologyMk S (A ⊔ B) (p' + q' + 2)), ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      let γ := (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q') • intCochainCup1 S α.1 β.1
      have hγ : γ ∈ intRelCochains S (A ⊔ B) (p' + q' + 1) :=
        Submodule.smul_mem _ _ <| (intRelCochains_mem_iff S (A ⊔ B) _).mpr fun σ hσ =>
          Finset.sum_eq_zero fun j _ => hσ.elim
            (fun hA => by rw [(intRelCochains_mem_iff S A α.1).mp α.2.1 _ (A.map _ hA)]; ring)
            (fun hB => by rw [(intRelCochains_mem_iff S B β.1).mp β.2.1 _ (B.map _ hB)]; ring)
      refine ⟨⟨γ, hγ⟩, Subtype.ext ?_⟩
      change intCoboundary S (p' + q' + 1) γ = _
      dsimp only [γ]; rw [map_smul, intCoboundary_intCochainCup1_of_cocycles S α.2.2 β.2.2]
      funext τ
      change (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q') * ((-1 : ℤ) ^ (q' + 1) * _ - (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) * _) =
        _ - (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * _
      have h1 : (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q') * (-1 : ℤ) ^ (q' + 1) = -(-1 : ℤ) ^ ((p' + 1) * (q' + 1)) := by
        rw [← pow_add, show (p' + 1) * (q' + 1) + q' + (q' + 1) = (p' + 1) * (q' + 1) + 1 + 2 * q' by ring,
          pow_add, pow_mul, pow_succ]; norm_num
      have h2 : (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q') * (-1 : ℤ) ^ ((p' + 1) * (q' + 1) + q' + 1) = -1 := by
        rw [← pow_add, show (p' + 1) * (q' + 1) + q' + ((p' + 1) * (q' + 1) + q' + 1) = 2 * ((p' + 1) * (q' + 1) + q') + 1 by ring,
          pow_succ, pow_mul]; norm_num
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]; ring

/-- **Graded Commutativity of Absolute Integral Cup Product:** `x ⌣ y = (-1)^(p * q) • (y ⌣ x)`. -/
theorem intCup_comm (S : SSet.{0}) {p q : ℕ} (x : IntCohomology S p) (y : IntCohomology S q) :
    intCup S x y = (-1 : ℤ) ^ (p * q) • intCohomologyCast S (Nat.add_comm q p) (intCup S y x) := by
  change intRelCohomologyBotEquiv S (p + q) (intRelCohomologySubCast (bot_sup_eq ⊥) (p + q)
    (intCupRelSup S ⊥ ⊥ ((intRelCohomologyBotEquiv S p).symm x) ((intRelCohomologyBotEquiv S q).symm y))) =
    (-1 : ℤ) ^ (p * q) • intCohomologyCast S (Nat.add_comm q p) (intRelCohomologyBotEquiv S (q + p)
      (intRelCohomologySubCast (bot_sup_eq ⊥) (q + p)
        (intCupRelSup S ⊥ ⊥ ((intRelCohomologyBotEquiv S q).symm y) ((intRelCohomologyBotEquiv S p).symm x))))
  rw [intCupRelSup_comm S ⊥ ⊥, map_zsmul, map_zsmul]; congr 1
  generalize intCupRelSup S ⊥ ⊥ ((intRelCohomologyBotEquiv S q).symm y) ((intRelCohomologyBotEquiv S p).symm x) = w
  have : ∀ {m n : ℕ} (hm : m = n) (z : IntRelCohomology S (⊥ ⊔ ⊥) m),
      intRelCohomologyBotEquiv S n (intRelCohomologySubCast (bot_sup_eq ⊥) n
        (intRelCohomologySubCast (sup_comm ⊥ ⊥) n (intRelCohomologyCast S (⊥ ⊔ ⊥) hm z))) =
      intCohomologyCast S hm (intRelCohomologyBotEquiv S m (intRelCohomologySubCast (bot_sup_eq ⊥) m z)) := by
    rintro _ _ rfl z; rfl
  exact this (Nat.add_comm q p) w

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
