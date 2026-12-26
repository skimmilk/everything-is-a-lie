/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Ring
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPCohomology

/-!
# Signed Steenrod `cup_1` and Graded Commutativity of Mod-`p` Cup Product

Constructs Steenrod's signed `cup_1` product `modPCochainCup1` on mod-`p` simplicial cochains,
proves its exact coboundary formula `modPCoboundary_cup1_of_cocycles` for cocycles, proves
subcomplex preservation on the left (`modPCochainCup1_mem_rel_left`), and deduces graded
commutativity `modPCup_comm`: `x ⌣ y = (-1)^(m * n) • (y ⌣ x)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

private def pCup1FaceA (m' n' : ℕ) (j : Fin (m' + 1)) : ⦋m' + 1⦌ ⟶ ⦋m' + n' + 1⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ j.1 then a.1 else a.1 + n', by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ j.1 then a.1 else a.1 + n') ≤ (if b.1 ≤ j.1 then b.1 else b.1 + n')
    split_ifs <;> omega⟩

private def pCup1FaceB (m' n' : ℕ) (j : Fin (m' + 1)) : ⦋n' + 1⦌ ⟶ ⦋m' + n' + 1⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨j.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

private def pCup1FPlus (m' n' : ℕ) (k : Fin (m' + 2)) : ⦋m' + 2⦌ ⟶ ⦋m' + n' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ k.1 then a.1 else a.1 + n', by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ k.1 then a.1 else a.1 + n') ≤ (if b.1 ≤ k.1 then b.1 else b.1 + n')
    split_ifs <;> omega⟩

private def pCup1G (m' n' : ℕ) (k : Fin (m' + 2)) : ⦋n' + 1⦌ ⟶ ⦋m' + n' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨k.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

private def pCup1H (m' n' : ℕ) (j : Fin (m' + 1)) : ⦋m' + 1⦌ ⟶ ⦋m' + n' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun a => ⟨if a.1 ≤ j.1 then a.1 else a.1 + n' + 1, by split_ifs <;> omega⟩, fun a b hab => by
    change (if a.1 ≤ j.1 then a.1 else a.1 + n' + 1) ≤ (if b.1 ≤ j.1 then b.1 else b.1 + n' + 1)
    split_ifs <;> omega⟩

private def pCup1GPlus (m' n' : ℕ) (j : Fin (m' + 1)) : ⦋n' + 2⦌ ⟶ ⦋m' + n' + 2⦌ :=
  SimplexCategory.mkHom ⟨fun b => ⟨j.1 + b.1, by omega⟩, fun _ _ hab => Nat.add_le_add_left hab _⟩

/-- Signed Steenrod `cup_1` product on mod-`p` simplicial cochains for positive degrees. -/
def modPCochainCup1 (S : SSet.{0}) {m' n' : ℕ} (α : ModPCochain p S (m' + 1)) (β : ModPCochain p S (n' + 1)) :
    ModPCochain p S (m' + n' + 1) :=
  fun σ => ∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n') *
    α (S.map (pCup1FaceA m' n' j).op σ) * β (S.map (pCup1FaceB m' n' j).op σ)

/-- If `α` vanishes on a subcomplex `A`, then `modPCochainCup1 p S α β` also vanishes on `A`. -/
lemma modPCochainCup1_mem_rel_left (S : SSet.{0}) (A : S.Subcomplex) {m' n' : ℕ}
    {α : ModPCochain p S (m' + 1)} (hα : ∀ σ ∈ A.obj (op ⦋m' + 1⦌), α σ = 0)
    (β : ModPCochain p S (n' + 1)) {σ : S _⦋m' + n' + 1⦌} (hσ : σ ∈ A.obj (op ⦋m' + n' + 1⦌)) :
    modPCochainCup1 p S α β σ = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have hj : S.map (pCup1FaceA m' n' j).op σ ∈ A.obj (op ⦋m' + 1⦌) := A.map (pCup1FaceA m' n' j).op hσ
    rw [hα _ hj, mul_zero, zero_mul]

/-- If `β` vanishes on a subcomplex `A`, then `modPCochainCup1 p S α β` also vanishes on `A`. -/
lemma modPCochainCup1_mem_rel_right (S : SSet.{0}) (A : S.Subcomplex) {m' n' : ℕ}
    (α : ModPCochain p S (m' + 1)) {β : ModPCochain p S (n' + 1)}
    (hβ : ∀ σ ∈ A.obj (op ⦋n' + 1⦌), β σ = 0) {σ : S _⦋m' + n' + 1⦌} (hσ : σ ∈ A.obj (op ⦋m' + n' + 1⦌)) :
    modPCochainCup1 p S α β σ = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have hj : S.map (pCup1FaceB m' n' j).op σ ∈ A.obj (op ⦋n' + 1⦌) := A.map (pCup1FaceB m' n' j).op hσ
    rw [hβ _ hj, mul_zero]

private lemma pVal_succAbove {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma neg_one_pow_add_two_mul (p a b : ℕ) : (-1 : ZMod p) ^ (a + 2 * b) = (-1 : ZMod p) ^ a := by
  rw [pow_add, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow, mul_one]

/-- Exact coboundary of `modPCochainCup1` for cocycles `dα = 0, dβ = 0`. -/
theorem modPCoboundary_cup1_of_cocycles (S : SSet.{0}) {m' n' : ℕ}
    {α : ModPCochain p S (m' + 1)} {β : ModPCochain p S (n' + 1)}
    (hα : modPCoboundary p S (m' + 1) α = 0) (hβ : modPCoboundary p S (n' + 1) β = 0) :
    modPCoboundary p S (m' + n' + 1) (modPCochainCup1 p S α β) =
      (-1 : ZMod p) ^ (n' + 1) • modPCochainCast p S (by omega : (n' + 1) + (m' + 1) = m' + n' + 2) (modPCochainCup p S β α) -
      (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1) •
        modPCochainCast p S (by omega : (m' + 1) + (n' + 1) = m' + n' + 2) (modPCochainCup p S α β) := by
  funext τ
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (σ : S _⦋l⦌),
      S.map u.op (S.map v.op σ) = S.map (u ≫ v).op σ := fun u v σ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (σ : S _⦋m + 1⦌), S.δ i σ = S.map (SimplexCategory.δ i).op σ := fun _ _ => rfl
  have hZα : ∑ k : Fin (m' + 2), (-1 : ZMod p) ^ (k.1 * n' + n') *
      (∑ r : Fin (m' + 3), (-1 : ZMod p) ^ r.1 * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ))) *
      β (S.map (pCup1G m' n' k).op τ) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hk := congrFun hα (S.map (pCup1FPlus m' n' k).op τ)
      simp only [modPCoboundary_apply, Pi.zero_apply] at hk; rw [hk]; ring
  have hZβ : ∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1) *
      α (S.map (pCup1H m' n' j).op τ) *
      (∑ m : Fin (n' + 3), (-1 : ZMod p) ^ m.1 * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj := congrFun hβ (S.map (pCup1GPlus m' n' j).op τ)
      simp only [modPCoboundary_apply, Pi.zero_apply] at hj; rw [hj]; ring
  have hLHS : modPCoboundary p S (m' + n' + 1) (modPCochainCup1 p S α β) τ =
      ∑ j : Fin (m' + 1), ∑ i : Fin (m' + n' + 3), (-1 : ZMod p) ^ (i.1 + j.1 * n') *
        α (S.map (pCup1FaceA m' n' j ≫ SimplexCategory.δ i).op τ) *
        β (S.map (pCup1FaceB m' n' j ≫ SimplexCategory.δ i).op τ) := by
    simp only [modPCoboundary_apply, modPCochainCup1, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hδ, hmap, hmap, pow_add]; ring
  have hsplit : ∀ j : Fin (m' + 1),
      (∑ i : Fin (m' + n' + 3), (-1 : ZMod p) ^ (i.1 + j.1 * n') *
        α (S.map (pCup1FaceA m' n' j ≫ SimplexCategory.δ i).op τ) *
        β (S.map (pCup1FaceB m' n' j ≫ SimplexCategory.δ i).op τ)) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => r.1 ≤ j.1),
        (-1 : ZMod p) ^ (j.1 * n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' j.succ).op τ)) *
          β (S.map (pCup1G m' n' j.succ).op τ)) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (n' + 3) => 0 < m.1 ∧ m.1 < n' + 2),
        (-1 : ZMod p) ^ (j.1 * n' + j.1 + m.1) * α (S.map (pCup1H m' n' j).op τ) *
          β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => j.1 + 2 ≤ r.1),
        (-1 : ZMod p) ^ (j.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' j.castSucc).op τ)) *
          β (S.map (pCup1G m' n' j.castSucc).op τ)) := by
    intro j
    let f : Fin (m' + n' + 3) → ZMod p := fun i => (-1 : ZMod p) ^ (i.1 + j.1 * n') *
      α (S.map (pCup1FaceA m' n' j ≫ SimplexCategory.δ i).op τ) *
      β (S.map (pCup1FaceB m' n' j ≫ SimplexCategory.δ i).op τ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m' + n' + 3) => i.1 ≤ j.1 + n' + 1) f,
      ← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (m' + n' + 3) => i.1 ≤ j.1) f]
    congr 1
    · congr 1
      · refine Finset.sum_nbij (fun i => ⟨min i.1 (m' + 2), by omega⟩)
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
            have hA : pCup1FaceA m' n' j ≫ SimplexCategory.δ i = SimplexCategory.δ ⟨min i.1 (m' + 2), by omega⟩ ≫ pCup1FPlus m' n' j.succ := by
              ext a; change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + n', _⟩ : ℕ) =
                if ((⟨min i.1 (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) ≤ j.1 + 1 then
                  ((⟨min i.1 (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) else
                  ((⟨min i.1 (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) + n'
              simp only [pVal_succAbove]; split_ifs <;> omega
            have hB : pCup1FaceB m' n' j ≫ SimplexCategory.δ i = pCup1G m' n' j.succ := by
              ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + 1 + b.1; simp only [pVal_succAbove]; split_ifs <;> omega
            dsimp only [f]; rw [hA, hB, hδ, hmap]; have hm : min i.1 (m' + 2) = i.1 := by omega
            simp only [hm]; rw [add_comm i.1])
      · refine Finset.sum_nbij (fun i => ⟨min (i.1 - j.1) (n' + 2), by omega⟩)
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
            have hA : pCup1FaceA m' n' j ≫ SimplexCategory.δ i = pCup1H m' n' j := by
              ext a; change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + n', _⟩ : ℕ) = if a.1 ≤ j.1 then a.1 else a.1 + n' + 1
              simp only [pVal_succAbove]; split_ifs <;> omega
            have hB : pCup1FaceB m' n' j ≫ SimplexCategory.δ i = SimplexCategory.δ ⟨min (i.1 - j.1) (n' + 2), by omega⟩ ≫ pCup1GPlus m' n' j := by
              ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + ((⟨min (i.1 - j.1) (n' + 2), _⟩ : Fin (n' + 3)).succAbove b : ℕ)
              simp only [pVal_succAbove]; split_ifs <;> omega
            dsimp only [f]; rw [hA, hB, hδ, hmap, show i.1 + j.1 * n' = j.1 * n' + j.1 + min (i.1 - j.1) (n' + 2) by omega])
    · refine Finset.sum_nbij (fun i => ⟨min (i.1 - n') (m' + 2), by omega⟩)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h => by
          rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
          have hm := congrArg Fin.val h; dsimp at hm; exact Fin.ext (by omega))
        (fun r hr => by
          rw [Finset.mem_coe, Finset.mem_filter] at hr
          exact ⟨⟨r.1 + n', by omega⟩, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hA : pCup1FaceA m' n' j ≫ SimplexCategory.δ i = SimplexCategory.δ ⟨min (i.1 - n') (m' + 2), by omega⟩ ≫ pCup1FPlus m' n' j.castSucc := by
            ext a; change (i.succAbove ⟨if a.1 ≤ j.1 then a.1 else a.1 + n', _⟩ : ℕ) =
              if ((⟨min (i.1 - n') (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) ≤ j.1 then
                ((⟨min (i.1 - n') (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) else
                ((⟨min (i.1 - n') (m' + 2), by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) + n'
            simp only [pVal_succAbove]; split_ifs <;> omega
          have hB : pCup1FaceB m' n' j ≫ SimplexCategory.δ i = pCup1G m' n' j.castSucc := by
            ext b; change (i.succAbove ⟨j.1 + b.1, _⟩ : ℕ) = j.1 + b.1; simp only [pVal_succAbove]; split_ifs <;> omega
          dsimp only [f]; rw [hA, hB, hδ, hmap, show i.1 + j.1 * n' = j.1 * n' + n' + min (i.1 - n') (m' + 2) by omega])
  have h1 : ∀ k : Fin (m' + 2),
      (-1 : ZMod p) ^ (k.1 * n' + n') * (∑ r : Fin (m' + 3), (-1 : ZMod p) ^ r.1 * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ))) *
        β (S.map (pCup1G m' n' k).op τ) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => r.1 < k.1),
        (-1 : ZMod p) ^ (k.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) +
      (-1 : ZMod p) ^ (k.1 * n' + n' + k.1) * α (S.δ ⟨k.1, by omega⟩ (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ) +
      (-1 : ZMod p) ^ (k.1 * n' + n' + (k.1 + 1)) * α (S.δ ⟨k.1 + 1, by omega⟩ (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => k.1 + 2 ≤ r.1),
        (-1 : ZMod p) ^ (k.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) := by
    intro k
    let t : Fin (m' + 3) → ZMod p := fun r => (-1 : ZMod p) ^ (k.1 * n' + n' + r.1) *
      α (S.δ r (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)
    have hmul : (-1 : ZMod p) ^ (k.1 * n' + n') * (∑ r : Fin (m' + 3), (-1 : ZMod p) ^ r.1 * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ))) *
        β (S.map (pCup1G m' n' k).op τ) = ∑ r : Fin (m' + 3), t r := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; dsimp only [t]; rw [pow_add]; ring
    rw [hmul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (m' + 3) => r.1 < k.1) t,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun r => ¬ r.1 < k.1) (fun r : Fin (m' + 3) => k.1 + 2 ≤ r.1) t]
    have hmid : Finset.filter (fun r : Fin (m' + 3) => ¬ k.1 + 2 ≤ r.1) (Finset.filter (fun r => ¬ r.1 < k.1) Finset.univ) =
        {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hhi : Finset.filter (fun r : Fin (m' + 3) => k.1 + 2 ≤ r.1) (Finset.filter (fun r => ¬ r.1 < k.1) Finset.univ) =
        Finset.univ.filter (fun r : Fin (m' + 3) => k.1 + 2 ≤ r.1) := by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hmid, hhi, Finset.sum_pair (by simp [Fin.ext_iff])]; dsimp only [t]; ring
  have h2 : ∀ j : Fin (m' + 1),
      (-1 : ZMod p) ^ (j.1 * n' + j.1) * α (S.map (pCup1H m' n' j).op τ) *
        (∑ m : Fin (n' + 3), (-1 : ZMod p) ^ m.1 * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))) =
      (-1 : ZMod p) ^ (j.1 * n' + j.1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.succ).op τ) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin (n' + 3) => 0 < m.1 ∧ m.1 < n' + 2),
        (-1 : ZMod p) ^ (j.1 * n' + j.1 + m.1) * α (S.map (pCup1H m' n' j).op τ) * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))) +
      (-1 : ZMod p) ^ (j.1 * n' + j.1 + n' + 2) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.castSucc).op τ) := by
    intro j
    have hG0 : SimplexCategory.δ (0 : Fin (n' + 3)) ≫ pCup1GPlus m' n' j = pCup1G m' n' j.succ := by
      ext b; change j.1 + ((0 : Fin (n' + 3)).succAbove b : ℕ) = j.1 + 1 + b.1; simp; omega
    have hGL : SimplexCategory.δ (Fin.last (n' + 2)) ≫ pCup1GPlus m' n' j = pCup1G m' n' j.castSucc := by
      ext b; change j.1 + ((Fin.last (n' + 2)).succAbove b : ℕ) = j.1 + b.1; simp
    let s : Fin (n' + 3) → ZMod p := fun m => (-1 : ZMod p) ^ (j.1 * n' + j.1 + m.1) *
      α (S.map (pCup1H m' n' j).op τ) * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))
    have hmul : (-1 : ZMod p) ^ (j.1 * n' + j.1) * α (S.map (pCup1H m' n' j).op τ) *
        (∑ m : Fin (n' + 3), (-1 : ZMod p) ^ m.1 * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ))) = ∑ m : Fin (n' + 3), s m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [s]; rw [pow_add]; ring
    rw [hmul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (n' + 3) => 0 < m.1 ∧ m.1 < n' + 2) s]
    have hend : Finset.filter (fun m : Fin (n' + 3) => ¬ (0 < m.1 ∧ m.1 < n' + 2)) Finset.univ = {0, Fin.last (n' + 2)} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    rw [hend, Finset.sum_pair (by simp [Fin.ext_iff])]
    dsimp only [s]; rw [hδ, hδ, hmap, hmap, hG0, hGL, Fin.val_zero, Fin.val_last, add_zero, ← add_assoc]; ring
  have hH_succ : ∀ j : Fin (m' + 1), SimplexCategory.δ ⟨j.1 + 1, by omega⟩ ≫ pCup1FPlus m' n' j.succ = pCup1H m' n' j := fun j => by
    ext a; change (if ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) ≤ j.1 + 1 then
      ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) else ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) + n') =
      if a.1 ≤ j.1 then a.1 else a.1 + n' + 1; simp only [pVal_succAbove]; split_ifs <;> omega
  have hH_cast : ∀ j : Fin (m' + 1), SimplexCategory.δ ⟨j.1 + 1, by omega⟩ ≫ pCup1FPlus m' n' j.castSucc = pCup1H m' n' j := fun j => by
    ext a; change (if ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) ≤ j.1 then
      ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) else ((⟨j.1 + 1, by omega⟩ : Fin (m' + 3)).succAbove a : ℕ) + n') =
      if a.1 ≤ j.1 then a.1 else a.1 + n' + 1; simp only [pVal_succAbove]; split_ifs <;> omega
  have hEnd0A : SimplexCategory.δ (0 : Fin (m' + 3)) ≫ pCup1FPlus m' n' 0 =
      backFace (n' + 1) (m' + 1) ≫ simplexCast (by omega : (n' + 1) + (m' + 1) = m' + n' + 2) := by
    ext a; change (if ((0 : Fin (m' + 3)).succAbove a : ℕ) ≤ 0 then ((0 : Fin (m' + 3)).succAbove a : ℕ) else
      ((0 : Fin (m' + 3)).succAbove a : ℕ) + n') = n' + 1 + a.1
    simp only [pVal_succAbove, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.le_zero]; omega
  have hEnd0B : pCup1G m' n' 0 = frontFace (n' + 1) (m' + 1) ≫ simplexCast (by omega : (n' + 1) + (m' + 1) = m' + n' + 2) := by
    ext b; change 0 + b.1 = b.1; omega
  have hEndLA : SimplexCategory.δ (Fin.last (m' + 2)) ≫ pCup1FPlus m' n' (Fin.last (m' + 1)) =
      frontFace (m' + 1) (n' + 1) ≫ simplexCast (by omega : (m' + 1) + (n' + 1) = m' + n' + 2) := by
    ext a; change (if ((Fin.last (m' + 2)).succAbove a : ℕ) ≤ m' + 1 then
      ((Fin.last (m' + 2)).succAbove a : ℕ) else ((Fin.last (m' + 2)).succAbove a : ℕ) + n') = a.1
    simp only [pVal_succAbove, Fin.val_last]; split_ifs <;> omega
  have hEndLB : pCup1G m' n' (Fin.last (m' + 1)) = backFace (m' + 1) (n' + 1) ≫ simplexCast (by omega : (m' + 1) + (n' + 1) = m' + n' + 2) := by
    ext b; rfl
  have hcomb : modPCoboundary p S (m' + n' + 1) (modPCochainCup1 p S α β) τ =
      modPCoboundary p S (m' + n' + 1) (modPCochainCup1 p S α β) τ -
      (∑ k : Fin (m' + 2), (-1 : ZMod p) ^ (k.1 * n' + n') *
        (∑ r : Fin (m' + 3), (-1 : ZMod p) ^ r.1 * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ))) * β (S.map (pCup1G m' n' k).op τ)) -
      (∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1) * α (S.map (pCup1H m' n' j).op τ) *
        (∑ m : Fin (n' + 3), (-1 : ZMod p) ^ m.1 * β (S.δ m (S.map (pCup1GPlus m' n' j).op τ)))) := by
    rw [hZα, hZβ, sub_zero, sub_zero]
  rw [hcomb, hLHS]; simp_rw [hsplit, h1, h2, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin (m' + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => r.1 < k.1),
        (-1 : ZMod p) ^ (k.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) =
      ∑ j : Fin (m' + 1), ∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => r.1 ≤ j.1),
        (-1 : ZMod p) ^ (j.1 * n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' j.succ).op τ)) * β (S.map (pCup1G m' n' j.succ).op τ) := by
    rw [Fin.sum_univ_succ]
    have h0 : Finset.univ.filter (fun r : Fin (m' + 3) => r.1 < (0 : Fin (m' + 2)).1) = ∅ := by ext r; simp
    rw [h0, Finset.sum_empty, zero_add]; refine Finset.sum_congr rfl fun j _ => ?_
    have hf : Finset.univ.filter (fun r : Fin (m' + 3) => r.1 < j.succ.1) = Finset.univ.filter (fun r : Fin (m' + 3) => r.1 ≤ j.1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
    rw [hf]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.val_succ, show (j.1 + 1) * n' + n' + r.1 = (j.1 * n' + r.1) + 2 * n' by ring, neg_one_pow_add_two_mul]
  have hs4 : (∑ k : Fin (m' + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => k.1 + 2 ≤ r.1),
        (-1 : ZMod p) ^ (k.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) =
      ∑ j : Fin (m' + 1), ∑ r ∈ Finset.univ.filter (fun r : Fin (m' + 3) => j.1 + 2 ≤ r.1),
        (-1 : ZMod p) ^ (j.1 * n' + n' + r.1) * α (S.δ r (S.map (pCup1FPlus m' n' j.castSucc).op τ)) * β (S.map (pCup1G m' n' j.castSucc).op τ) := by
    rw [Fin.sum_univ_castSucc]
    have hL : Finset.univ.filter (fun r : Fin (m' + 3) => (Fin.last (m' + 1)).1 + 2 ≤ r.1) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.notMem_empty, iff_false]; omega
    rw [hL, Finset.sum_empty, add_zero]; simp only [Fin.val_castSucc]
  have hs2 : (∑ k : Fin (m' + 2), (-1 : ZMod p) ^ (k.1 * n' + n' + k.1) *
        α (S.δ ⟨k.1, by omega⟩ (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) =
      (-1 : ZMod p) ^ n' * α (S.map (backFace (n' + 1) (m' + 1)).op (S.map (simplexCast (by omega : (n' + 1) + (m' + 1) = m' + n' + 2)).op τ)) *
        β (S.map (frontFace (n' + 1) (m' + 1)).op (S.map (simplexCast (by omega : (n' + 1) + (m' + 1) = m' + n' + 2)).op τ)) +
      ∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1 + 1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.succ).op τ) := by
    rw [Fin.sum_univ_succ]; congr 1
    · rw [hδ, hmap, hmap, hmap, show (⟨(0 : Fin (m' + 2)).1, _⟩ : Fin (m' + 3)) = 0 from Fin.ext rfl, hEnd0A, hEnd0B]
      simp only [Fin.val_zero, zero_mul, zero_add, add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hδ, hmap, show (⟨j.succ.1, _⟩ : Fin (m' + 3)) = ⟨j.1 + 1, by omega⟩ from Fin.ext rfl, hH_succ,
        Fin.val_succ, show (j.1 + 1) * n' + n' + (j.1 + 1) = (j.1 * n' + j.1 + 1) + 2 * n' by ring, neg_one_pow_add_two_mul]
  have hs3 : (∑ k : Fin (m' + 2), (-1 : ZMod p) ^ (k.1 * n' + n' + (k.1 + 1)) *
        α (S.δ ⟨k.1 + 1, by omega⟩ (S.map (pCup1FPlus m' n' k).op τ)) * β (S.map (pCup1G m' n' k).op τ)) =
      (∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1 + n' + 1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.castSucc).op τ)) +
      (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1) *
        α (S.map (frontFace (m' + 1) (n' + 1)).op (S.map (simplexCast (by omega : (m' + 1) + (n' + 1) = m' + n' + 2)).op τ)) *
        β (S.map (backFace (m' + 1) (n' + 1)).op (S.map (simplexCast (by omega : (m' + 1) + (n' + 1) = m' + n' + 2)).op τ)) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc]; rw [hδ, hmap, hH_cast, show j.1 * n' + n' + (j.1 + 1) = j.1 * n' + j.1 + n' + 1 by ring]
    · rw [hδ, hmap, hmap, hmap, show (⟨(Fin.last (m' + 1)).1 + 1, _⟩ : Fin (m' + 3)) = Fin.last (m' + 2) from Fin.ext rfl, hEndLA, hEndLB,
        Fin.val_last, show (m' + 1) * n' + n' + (m' + 1 + 1) = (m' + 1) * (n' + 1) + n' + 1 by ring]
  rw [hs1, hs2, hs3, hs4]
  have hneg1 : (∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1 + 1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.succ).op τ)) =
      -(∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.succ).op τ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
  have hneg2 : (∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1 + n' + 1) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.castSucc).op τ)) =
      -(∑ j : Fin (m' + 1), (-1 : ZMod p) ^ (j.1 * n' + j.1 + n' + 2) * α (S.map (pCup1H m' n' j).op τ) * β (S.map (pCup1G m' n' j.castSucc).op τ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [show j.1 * n' + j.1 + n' + 2 = (j.1 * n' + j.1 + n' + 1) + 1 by omega, pow_succ]; ring
  rw [hneg1, hneg2]
  change _ = (-1 : ZMod p) ^ (n' + 1) * (β _ * α _) - (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1) * (α _ * β _)
  rw [pow_succ (-1 : ZMod p) n']; ring

/-- A mod-`p` `0`-cocycle takes the same value on every vertex of any `n`-simplex. -/
lemma modPCocycle_zero_eq_verts (S : SSet.{0}) {α : ModPCochain p S 0} (hα : modPCoboundary p S 0 α = 0)
    {n : ℕ} (σ : S _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    α (S.map (SimplexCategory.mkHom ⟨fun _ => i, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ) =
    α (S.map (SimplexCategory.mkHom ⟨fun _ => j, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ) := by
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun a => if a = 0 then i else j, fun a b hab => by
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb, hij]
    · exfalso; have ha1 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
      have hb0 : b.1 = 0 := congrArg Fin.val hb; have : a.1 ≤ b.1 := hab; omega
    · simp [ha, hb]⟩
  have h : ∑ x : Fin 2, (-1 : ZMod p) ^ x.1 * α (S.δ x (S.map e.op σ)) = 0 := congrFun hα (S.map e.op σ)
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at h
  have h0 : S.δ 0 (S.map e.op σ) = S.map (SimplexCategory.mkHom ⟨fun _ => j, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ := by
    change (S.map e.op ≫ S.map (SimplexCategory.δ 0).op) σ = _; rw [← S.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ => S.map φ.op σ) (by ext a; rw [show a = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2))]; rfl)
  have h1 : S.δ 1 (S.map e.op σ) = S.map (SimplexCategory.mkHom ⟨fun _ => i, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ ⦋n⦌).op σ := by
    change (S.map e.op ≫ S.map (SimplexCategory.δ 1).op) σ = _; rw [← S.map_comp, ← op_comp]
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ => S.map φ.op σ) (by ext a; rw [show a = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2))]; rfl)
  rw [h0, h1] at h; exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)).symm

/-- **Graded Commutativity of Mod-`p` Cup Product:** `x ⌣ y = (-1)^(m * n) • (y ⌣ x)`. -/
theorem modPCup_comm (S : SSet.{0}) {m n : ℕ} (x : ModPCohomology p S m) (y : ModPCohomology p S n) :
    modPCup p S x y = (-1 : ZMod p) ^ (m * n) • modPCohomologyCast p S (Nat.add_comm n m) (modPCup p S y x) := by
  refine Quotient.inductionOn₂' x y fun α β => ?_
  have hcast_mk : ∀ {a b : ℕ} (h : a = b) (z : modPCocycles p S a),
      modPCohomologyCast p S h (modPCohomologyMk p S a z) =
        modPCohomologyMk p S b ⟨modPCochainCast p S h z.1, by subst h; simp [modPCochainCast_refl, z.2]⟩ := by
    rintro _ _ rfl z; exact congrArg (modPCohomologyMk p S _) (Subtype.ext (modPCochainCast_refl p S _ z.1).symm)
  change modPCup p S (modPCohomologyMk p S m α) (modPCohomologyMk p S n β) =
    (-1 : ZMod p) ^ (m * n) • modPCohomologyCast p S (Nat.add_comm n m) (modPCup p S (modPCohomologyMk p S n β) (modPCohomologyMk p S m α))
  rw [modPCup_mk, modPCup_mk, hcast_mk, ← map_smul]
  cases m with
  | zero =>
    congr 1; apply Subtype.ext; funext σ
    have hst : modPCochainCup p S α.1 β.1 σ = modPCochainCast p S (Nat.add_comm n 0) (modPCochainCup p S β.1 α.1) σ := by
      have hv := modPCocycle_zero_eq_verts p S α.2 σ 0 (Fin.last (0 + n)) (Fin.zero_le _)
      change α.1 (S.map (frontFace 0 n).op σ) * β.1 (S.map (backFace 0 n).op σ) =
        β.1 (S.map (frontFace n 0).op (S.map (simplexCast (Nat.add_comm n 0)).op σ)) *
          α.1 (S.map (backFace n 0).op (S.map (simplexCast (Nat.add_comm n 0)).op σ))
      have hf1 : frontFace 0 n = SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
        ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; rfl
      have hb2 : backFace n 0 ≫ simplexCast (Nat.add_comm n 0) = SimplexCategory.mkHom ⟨fun _ => Fin.last (0 + n), fun _ _ _ => le_rfl⟩ := by
        ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; change n + 0 = 0 + n; omega
      have hmid : frontFace n 0 ≫ simplexCast (Nat.add_comm n 0) = backFace 0 n := by ext i; change i.1 = 0 + i.1; omega
      rw [hf1, ← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp,
          ← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp, hmid, hb2, hv, mul_comm]
    simpa [Nat.zero_mul] using hst
  | succ m' =>
    cases n with
    | zero =>
      congr 1; apply Subtype.ext; funext σ
      have hst : modPCochainCup p S α.1 β.1 σ = modPCochainCast p S (Nat.add_comm 0 (m' + 1)) (modPCochainCup p S β.1 α.1) σ := by
        have hv := modPCocycle_zero_eq_verts p S β.2 σ 0 (Fin.last (m' + 1)) (Fin.zero_le _)
        change α.1 (S.map (frontFace (m' + 1) 0).op σ) * β.1 (S.map (backFace (m' + 1) 0).op σ) =
          β.1 (S.map (frontFace 0 (m' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (m' + 1))).op σ)) *
            α.1 (S.map (backFace 0 (m' + 1)).op (S.map (simplexCast (Nat.add_comm 0 (m' + 1))).op σ))
        have hb1 : backFace (m' + 1) 0 = SimplexCategory.mkHom ⟨fun _ => Fin.last (m' + 1), fun _ _ _ => le_rfl⟩ := by
          ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; change (m' + 1) + 0 = m' + 1; omega
        have hf2 : frontFace 0 (m' + 1) ≫ simplexCast (Nat.add_comm 0 (m' + 1)) = SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
          ext i; rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))]; rfl
        have hmid : backFace 0 (m' + 1) ≫ simplexCast (Nat.add_comm 0 (m' + 1)) = frontFace (m' + 1) 0 := by ext i; change 0 + i.1 = i.1; omega
        rw [hb1, ← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp,
            ← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp, hmid, hf2, hv, mul_comm]
      simpa [Nat.mul_zero] using hst
    | succ n' =>
      have hd := modPCoboundary_cup1_of_cocycles p S α.2 β.2
      have hcast : (m' + 1) + (n' + 1) = m' + n' + 2 := by omega
      have hmem : ∀ (N : ℕ) (hN : m' + n' + 1 + 1 = N) (u v : modPCocycles p S N),
          modPCochainCast p S hN (modPCoboundary p S (m' + n' + 1) (((-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1 + 1)) • modPCochainCup1 p S α.1 β.1)) =
            u.1 - v.1 → modPCohomologyMk p S N u = modPCohomologyMk p S N v := by
        rintro _ rfl u v huv; rw [modPCochainCast_refl] at huv
        exact (Submodule.Quotient.eq _).mpr ⟨_, Subtype.ext huv⟩
      refine hmem ((m' + 1) + (n' + 1)) (by omega) _ _ ?_
      rw [map_smul, hd, smul_sub, smul_smul, smul_smul, map_sub, map_smul, map_smul]
      rw [modPCochainCast_trans, modPCochainCast_trans, modPCochainCast_refl]
      have h1 : (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1 + 1) * (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1) = -1 := by
        rw [← pow_add, show ((m' + 1) * (n' + 1) + n' + 1 + 1) + ((m' + 1) * (n' + 1) + n' + 1) = 1 + 2 * ((m' + 1) * (n' + 1) + n' + 1) by ring,
          neg_one_pow_add_two_mul, pow_one]
      have h2 : (-1 : ZMod p) ^ ((m' + 1) * (n' + 1) + n' + 1 + 1) * (-1 : ZMod p) ^ (n' + 1) = -((-1 : ZMod p) ^ ((m' + 1) * (n' + 1))) := by
        rw [← pow_add, show ((m' + 1) * (n' + 1) + n' + 1 + 1) + (n' + 1) = ((m' + 1) * (n' + 1) + 1) + 2 * (n' + 1) by ring,
          neg_one_pow_add_two_mul, pow_succ]; ring
      rw [h1, h2]; funext σ
      change (-((-1 : ZMod p) ^ ((m' + 1) * (n' + 1))) * _ - (-1 : ZMod p) * _) = _ - (-1 : ZMod p) ^ ((m' + 1) * (n' + 1)) * _
      ring

/-- Non-vacuous sanity check: `modPCup_comm` for `1 ⌣ 1` on `Δ[0]` mod `3`. -/
theorem modPCupComm_sanity :
    modPCup 3 Δ[0] (modPCohomologyOne 3 Δ[0]) (modPCohomologyOne 3 Δ[0]) =
      (-1 : ZMod 3) ^ (0 * 0) • modPCohomologyCast 3 Δ[0] (Nat.add_comm 0 0)
        (modPCup 3 Δ[0] (modPCohomologyOne 3 Δ[0]) (modPCohomologyOne 3 Δ[0])) :=
  modPCup_comm 3 Δ[0] (modPCohomologyOne 3 Δ[0]) (modPCohomologyOne 3 Δ[0])

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
