/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLaneCore

/-!
# Relative Simplicial Cohomology of `(Δ[k], ∂Δ[k])`

Using the horn contraction `hornCone` from `SimplicialEilenbergMacLaneCore` and the triple
`Λ[k + 1, 0] ⊆ ∂Δ[k + 1] ⊆ Δ[k + 1]`, this module computes `RelSimpCohomology G Δ[k] ∂Δ[k] m`
for any additive commutative group `G`:

1. `relSimpCohomology_deltaZero_zero`: `H^0(Δ[0], ∂Δ[0]; G) ≃+ G`.
2. `subsingleton_relSimpCohomology_deltaZero_succ`: `Subsingleton (H^{m+1}(Δ[0], ∂Δ[0]; G))`.
3. `subsingleton_relSimpCohomology_succ_zero`: `Subsingleton (H^0(Δ[k+1], ∂Δ[k+1]; G))`.
4. `relSimpCohomology_delta_shift`: `H^m(Δ[k], ∂Δ[k]; G) ≃+ H^{m+1}(Δ[k+1], ∂Δ[k+1]; G)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

section DeltaShift

variable (G : Type) [AddCommGroup G]

/-- Base case `k = 0`: `H^0(Δ[0], ∂Δ[0]; G) ≃+ G`. -/
def relSimpCohomology_deltaZero_zero : RelSimpCohomology G Δ[0] ∂Δ[0] 0 ≃+ G where
  toFun := Quotient.lift (fun α => α.1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) fun α β h => by
    have h0 : -α + β = 0 := QuotientAddGroup.leftRel_apply.mp h
    rw [neg_add_eq_zero.mp h0]
  invFun g := relSimpCohomologyMk G Δ[0] ∂Δ[0] 0
    ⟨fun _ => g, AddSubgroup.mem_inf.mpr ⟨by funext ⟨φ, hφ⟩; simp [SSet.boundary_zero] at hφ,
      by funext σ; simp [coboundary_apply, Fin.sum_univ_two]⟩⟩
  left_inv x := Quotient.inductionOn' x fun α => by
    apply congrArg (relSimpCohomologyMk G Δ[0] ∂Δ[0] 0); apply Subtype.ext; funext φ
    change α.1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = α.1 φ
    exact congrArg α.1 (SSet.stdSimplex.ext (n := 0) (d := 0) _ _ fun _ => Fin.ext (by omega))
  right_inv _ := rfl
  map_add' x y := Quotient.inductionOn₂' x y fun _ _ => rfl

/-- Base case `k = 0`, positive degree: `H^{m+1}(Δ[0], ∂Δ[0]; G) = 0`. -/
theorem subsingleton_relSimpCohomology_deltaZero_succ (m : ℕ) :
    Subsingleton (RelSimpCohomology G Δ[0] ∂Δ[0] (m + 1)) := by
  refine ⟨fun x y => Quotient.inductionOn₂' x y fun α β => ?_⟩
  have hzero : ∀ γ : RelCocycles G Δ[0] ∂Δ[0] (m + 1),
      relSimpCohomologyMk G Δ[0] ∂Δ[0] (m + 1) γ = 0 := fun γ => by
    rw [relSimpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨⟨hornCone G 0 0 m γ.1, by funext ⟨φ, hφ⟩; simp [SSet.boundary_zero] at hφ⟩, Subtype.ext ?_⟩
    have h := hornCone_homotopy G 0 0 m γ.1
    rw [show coboundary G Δ[0] (m + 1) γ.1 = 0 from (AddSubgroup.mem_inf.mp γ.2).2, map_zero, add_zero] at h
    exact h
  change relSimpCohomologyMk G Δ[0] ∂Δ[0] (m + 1) α = relSimpCohomologyMk G Δ[0] ∂Δ[0] (m + 1) β
  rw [hzero α, hzero β]

/-- Positive dimension, degree zero: `H^0(Δ[k+1], ∂Δ[k+1]; G) = 0`. -/
theorem subsingleton_relSimpCohomology_succ_zero (k : ℕ) :
    Subsingleton (RelSimpCohomology G Δ[k + 1] ∂Δ[k + 1] 0) := by
  refine ⟨fun x y => Quotient.inductionOn₂' x y fun α β => ?_⟩
  apply congrArg (relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] 0); apply Subtype.ext; funext φ
  have hmem : φ ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.boundary_obj_eq_univ 0 (k + 1) (Nat.zero_lt_succ k)]; trivial
  exact (congrFun (AddSubgroup.mem_inf.mp α.2).1 ⟨φ, hmem⟩).trans
    (congrFun (AddSubgroup.mem_inf.mp β.2).1 ⟨φ, hmem⟩).symm

private def predSimplex {k r : ℕ} (φ : (Δ[k + 1] : SSet.{0}) _⦋r⦌)
    (h : ∀ a : Fin (r + 1), φ a ≠ 0) : (Δ[k] : SSet.{0}) _⦋r⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋r⦌)
    ⟨fun a => (φ a).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩

private def extFace (k r : ℕ) (α : Cochain G Δ[k] r) : Cochain G Δ[k + 1] r := fun φ =>
  if h : ∀ a : Fin (r + 1), φ a ≠ 0 then α (predSimplex φ h) else 0

private lemma extFace_δ0 (k r : ℕ) (α : Cochain G Δ[k] r) (ψ : (Δ[k] : SSet.{0}) _⦋r⦌) :
    extFace G k r α ((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) = α ψ := by
  have hnz : ∀ a : Fin (r + 1), ((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) a ≠ 0 :=
    fun a => Fin.succ_ne_zero (ψ a)
  simp only [extFace, dif_pos hnz]
  refine congrArg α (SSet.stdSimplex.ext _ _ fun a => ?_)
  change (((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) a).pred (hnz a) = ψ a
  apply Fin.ext; simp [Fin.val_pred]; rfl

private lemma extFace_horn (k r : ℕ) (α : RelCochains G Δ[k] ∂Δ[k] r)
    {φ : (Δ[k + 1] : SSet.{0}) _⦋r⦌}
    (hφ : φ ∈ (Λ[k + 1, 0] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋r⦌)) :
    extFace G k r α.1 φ = 0 := by
  by_cases hnz : ∀ a : Fin (r + 1), φ a ≠ 0
  · rw [SSet.mem_horn_iff_notMem_range] at hφ; rcases hφ with ⟨j, hj0, hj⟩
    have hψ : predSimplex φ hnz ∈ (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋r⦌) :=
      (SSet.mem_boundary_iff_notMem_range _).mpr ⟨j.pred hj0, fun ⟨a, ha⟩ => by
        change (φ a).pred (hnz a) = j.pred hj0 at ha
        exact hj ⟨a, by simpa [Fin.succ_pred] using congrArg Fin.succ ha⟩⟩
    simp only [extFace, dif_pos hnz]; exact congrFun α.2 ⟨_, hψ⟩
  · simp [extFace, dif_neg hnz]

private lemma hornCone_zero_mem_bdy {k r : ℕ} {ψ : (Δ[k] : SSet.{0}) _⦋r⦌}
    (hψ : ψ ∈ (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋r⦌)) :
    hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) ∈
      (Λ[k + 1, 0] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋r + 1⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range] at hψ; rcases hψ with ⟨j, hj⟩
  exact hornConeSimplex_mem_horn 0 ((SSet.mem_horn_iff_notMem_range _ 0).mpr
    ⟨j.succ, Fin.succ_ne_zero j, fun ⟨a, ha⟩ => hj ⟨a, Fin.succ_injective _ ha⟩⟩)

private lemma mem_bdy_of_mem_horn {k r : ℕ} {φ : (Δ[k] : SSet.{0}) _⦋r⦌} {i : Fin (k + 1)}
    (h : φ ∈ (Λ[k, i] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋r⦌)) :
    φ ∈ (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋r⦌) := by
  rcases (SSet.mem_horn_iff_notMem_range _ i).mp h with ⟨l, _, hl⟩
  exact (SSet.mem_boundary_iff_notMem_range _).mpr ⟨l, hl⟩

private lemma bdy_eq_δ0_or_horn {k r : ℕ} {φ : (Δ[k + 1] : SSet.{0}) _⦋r⦌}
    (hφ : φ ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋r⦌)) :
    (∃ ψ : (Δ[k] : SSet.{0}) _⦋r⦌, φ = (SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) ∨
      ((∃ a₀, φ a₀ = 0) ∧ φ ∈ (Λ[k + 1, 0] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋r⦌)) := by
  by_cases hnz : ∀ a : Fin (r + 1), φ a ≠ 0
  · exact Or.inl ⟨predSimplex φ hnz, SSet.stdSimplex.ext _ _ fun a => (Fin.succ_pred (φ a) (hnz a)).symm⟩
  · push Not at hnz; rcases hnz with ⟨a₀, ha₀⟩
    rcases (SSet.mem_boundary_iff_notMem_range _).mp hφ with ⟨j, hj⟩
    exact Or.inr ⟨⟨a₀, ha₀⟩, (SSet.mem_horn_iff_notMem_range φ 0).mpr ⟨j, fun h => hj ⟨a₀, ha₀.trans h.symm⟩, hj⟩⟩

/-- Inductive suspension isomorphism `H^m(Δ[k], ∂Δ[k]; G) ≃+ H^{m+1}(Δ[k+1], ∂Δ[k+1]; G)`. -/
def relSimpCohomology_delta_shift (k m : ℕ) :
    RelSimpCohomology G Δ[k] ∂Δ[k] m ≃+ RelSimpCohomology G Δ[k + 1] ∂Δ[k + 1] (m + 1) := by
  have hd_ext_bdy : ∀ α : RelCocycles G Δ[k] ∂Δ[k] m,
      coboundary G Δ[k + 1] m (extFace G k m α.1) ∈ RelCocycles G Δ[k + 1] ∂Δ[k + 1] (m + 1) := fun α =>
    AddSubgroup.mem_inf.mpr ⟨funext fun ⟨φ, hφ⟩ => by
      rcases bdy_eq_δ0_or_horn hφ with ⟨ψ, rfl⟩ | ⟨_, hhorn⟩
      · have hnat := congrFun (cochainMap_coboundary G (SSet.stdSimplex.δ 0) m (extFace G k m α.1)) ψ
        rw [show cochainMap G (SSet.stdSimplex.δ 0) m (extFace G k m α.1) = α.1 from funext (extFace_δ0 G k m α.1),
          show coboundary G Δ[k] m α.1 = 0 from (AddSubgroup.mem_inf.mp α.2).2] at hnat; exact hnat
      · change (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • extFace G k m α.1 ((Δ[k + 1] : SSet.{0}).δ i φ)) = 0
        exact Finset.sum_eq_zero fun i _ => by
          have h0 : extFace G k m α.1 ((Δ[k + 1] : SSet.{0}).δ i φ) = 0 :=
            extFace_horn G k m ⟨α.1, (AddSubgroup.mem_inf.mp α.2).1⟩ (Λ[k + 1, 0].map (SimplexCategory.δ i).op hhorn)
          rw [h0, smul_zero],
      coboundary_coboundary G Δ[k + 1] m _⟩
  let fwd : RelCocycles G Δ[k] ∂Δ[k] m →+ RelSimpCohomology G Δ[k + 1] ∂Δ[k + 1] (m + 1) :=
    { toFun := fun α => relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m + 1) ⟨_, hd_ext_bdy α⟩
      map_zero' := by
        have h0 : extFace G k m 0 = 0 := funext fun φ => by simp [extFace]
        change relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m + 1) _ = 0
        rw [← map_zero (relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m + 1))]; congr 1
        apply Subtype.ext; change coboundary G Δ[k + 1] m (extFace G k m 0) = 0; rw [h0, map_zero]
      map_add' := fun α β => by
        rw [← map_add]; congr 1; apply Subtype.ext
        have hadd : extFace G k m (α.1 + β.1) = extFace G k m α.1 + extFace G k m β.1 :=
          funext fun φ => by simp only [extFace, Pi.add_apply]; split_ifs <;> simp
        change coboundary G Δ[k + 1] m (extFace G k m (α.1 + β.1)) = _; rw [hadd, map_add]; rfl }
  have hfwd_ker : RelCoboundaries G Δ[k] ∂Δ[k] m ≤ fwd.ker := by
    cases m with
    | zero => simp [RelCoboundaries]
    | succ m' =>
      rintro _ ⟨β, rfl⟩; rw [AddMonoidHom.mem_ker]
      change relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m' + 2) _ = 0
      rw [relSimpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      let δdiff := extFace G k (m' + 1) (coboundary G Δ[k] m' β.1) - coboundary G Δ[k + 1] m' (extFace G k m' β.1)
      have hdiff : δdiff ∈ RelCochains G Δ[k + 1] ∂Δ[k + 1] (m' + 1) := funext fun ⟨φ, hφ⟩ => by
        change extFace G k (m' + 1) (coboundary G Δ[k] m' β.1) φ - coboundary G Δ[k + 1] m' (extFace G k m' β.1) φ = 0
        rcases bdy_eq_δ0_or_horn hφ with ⟨ψ, rfl⟩ | ⟨⟨a₀, ha₀⟩, hhorn⟩
        · rw [extFace_δ0]
          have hnat := congrFun (cochainMap_coboundary G (SSet.stdSimplex.δ 0) m' (extFace G k m' β.1)) ψ
          rw [show cochainMap G (SSet.stdSimplex.δ 0) m' (extFace G k m' β.1) = β.1 from funext (extFace_δ0 G k m' β.1)] at hnat
          exact sub_eq_zero.mpr hnat.symm
        · rw [show extFace G k (m' + 1) (coboundary G Δ[k] m' β.1) φ = 0 from by
              simp only [extFace]; exact dif_neg fun h => h a₀ ha₀]
          have h2 : coboundary G Δ[k + 1] m' (extFace G k m' β.1) φ = 0 := by
            rw [coboundary_apply]
            exact Finset.sum_eq_zero fun i _ => by
              have h0 : extFace G k m' β.1 ((Δ[k + 1] : SSet.{0}).δ i φ) = 0 :=
                extFace_horn G k m' β (Λ[k + 1, 0].map (SimplexCategory.δ i).op hhorn)
              rw [h0, smul_zero]
          rw [h2, sub_zero]
      refine ⟨⟨δdiff, hdiff⟩, Subtype.ext ?_⟩
      change coboundary G Δ[k + 1] (m' + 1) δdiff = coboundary G Δ[k + 1] (m' + 1) (extFace G k (m' + 1) (coboundary G Δ[k] m' β.1))
      simp only [δdiff, map_sub, coboundary_coboundary, sub_zero]
  have hbwd_mem : ∀ γ : RelCocycles G Δ[k + 1] ∂Δ[k + 1] (m + 1),
      cochainMap G (SSet.stdSimplex.δ 0) m (hornCone G (k + 1) 0 m γ.1) ∈ RelCocycles G Δ[k] ∂Δ[k] m := fun γ =>
    AddSubgroup.mem_inf.mpr
      ⟨funext fun ⟨ψ, hψ⟩ => by
        change (-1 : ℤ) ^ (hornCutoff 0 _).val • γ.1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋m⦌) ψ)) = 0
        have h0 : γ.1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋m⦌) ψ)) = 0 :=
          congrFun (AddSubgroup.mem_inf.mp γ.2).1 ⟨_, mem_bdy_of_mem_horn (hornCone_zero_mem_bdy hψ)⟩
        rw [h0, smul_zero],
       by
        change coboundary G Δ[k] m (cochainMap G (SSet.stdSimplex.δ 0) m (hornCone G (k + 1) 0 m γ.1)) = 0
        rw [← cochainMap_coboundary]
        have h := hornCone_homotopy G (k + 1) 0 m γ.1
        rw [show coboundary G Δ[k + 1] (m + 1) γ.1 = 0 from (AddSubgroup.mem_inf.mp γ.2).2, map_zero, add_zero] at h
        rw [h]; funext ψ
        exact congrFun (AddSubgroup.mem_inf.mp γ.2).1 ⟨_, (SSet.mem_boundary_iff_notMem_range _).mpr
          ⟨0, fun ⟨a, ha⟩ => Fin.succ_ne_zero (ψ a) ha⟩⟩⟩
  let bwd : RelCocycles G Δ[k + 1] ∂Δ[k + 1] (m + 1) →+ RelSimpCohomology G Δ[k] ∂Δ[k] m :=
    { toFun := fun γ => relSimpCohomologyMk G Δ[k] ∂Δ[k] m ⟨_, hbwd_mem γ⟩
      map_zero' := by
        change relSimpCohomologyMk G Δ[k] ∂Δ[k] m _ = 0
        rw [← map_zero (relSimpCohomologyMk G Δ[k] ∂Δ[k] m)]; congr 1; apply Subtype.ext; simp
      map_add' := fun _ _ => by rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add] }
  have hbwd_ker : RelCoboundaries G Δ[k + 1] ∂Δ[k + 1] (m + 1) ≤ bwd.ker := by
    rintro _ ⟨θ, rfl⟩; rw [AddMonoidHom.mem_ker]
    cases m with
    | zero =>
      have hθ0 : θ.1 = 0 := funext fun φ => congrFun θ.2
        ⟨φ, by rw [SSet.boundary_obj_eq_univ 0 (k + 1) (Nat.zero_lt_succ k)]; trivial⟩
      change relSimpCohomologyMk G Δ[k] ∂Δ[k] 0 _ = 0
      rw [← map_zero (relSimpCohomologyMk G Δ[k] ∂Δ[k] 0)]; congr 1; apply Subtype.ext
      change cochainMap G (SSet.stdSimplex.δ 0) 0 (hornCone G (k + 1) 0 0 (coboundary G Δ[k + 1] 0 θ.1)) = 0
      rw [hθ0, map_zero, map_zero, map_zero]
    | succ m' =>
      change relSimpCohomologyMk G Δ[k] ∂Δ[k] (m' + 1) _ = 0
      rw [relSimpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      let η := -cochainMap G (SSet.stdSimplex.δ 0) m' (hornCone G (k + 1) 0 m' θ.1)
      have hη_bdy : η ∈ RelCochains G Δ[k] ∂Δ[k] m' := funext fun ⟨ψ, hψ⟩ => by
        change -((-1 : ℤ) ^ (hornCutoff 0 _).val • θ.1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋m'⦌) ψ))) = 0
        have h0 : θ.1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋m'⦌) ψ)) = 0 :=
          congrFun θ.2 ⟨_, mem_bdy_of_mem_horn (hornCone_zero_mem_bdy hψ)⟩
        rw [h0, smul_zero, neg_zero]
      refine ⟨⟨η, hη_bdy⟩, Subtype.ext ?_⟩
      have hθ0 : cochainMap G (SSet.stdSimplex.δ 0) (m' + 1) θ.1 = 0 := funext fun ψ =>
        congrFun θ.2 ⟨_, (SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨a, ha⟩ => Fin.succ_ne_zero (ψ a) ha⟩⟩
      have hmap := congrArg (cochainMap G (SSet.stdSimplex.δ 0) (m' + 1)) (hornCone_homotopy G (k + 1) 0 m' θ.1)
      rw [map_add, cochainMap_coboundary, hθ0] at hmap
      change coboundary G Δ[k] m' η =
        cochainMap G (SSet.stdSimplex.δ 0) (m' + 1) (hornCone G (k + 1) 0 (m' + 1) (coboundary G Δ[k + 1] (m' + 1) θ.1))
      simpa [η, map_neg] using (eq_neg_of_add_eq_zero_right hmap).symm
  let F := QuotientAddGroup.lift (RelCoboundaries G Δ[k] ∂Δ[k] m) fwd hfwd_ker
  let B := QuotientAddGroup.lift (RelCoboundaries G Δ[k + 1] ∂Δ[k + 1] (m + 1)) bwd hbwd_ker
  refine { toFun := F, invFun := B, map_add' := F.map_add, left_inv := fun x => ?_, right_inv := fun y => ?_ }
  · refine Quotient.inductionOn' x fun α => ?_
    change relSimpCohomologyMk G Δ[k] ∂Δ[k] m _ = relSimpCohomologyMk G Δ[k] ∂Δ[k] m α
    rw [relSimpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, neg_add_eq_sub]
    cases m with
    | zero =>
      have heq : cochainMap G (SSet.stdSimplex.δ 0) 0
          (hornCone G (k + 1) 0 0 (coboundary G Δ[k + 1] 0 (extFace G k 0 α.1))) = α.1 := funext fun ψ => by
        have hc0 : (hornCutoff 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ)).val = 0 := by
          simp only [hornCutoff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _; exact not_lt_of_ge (Fin.zero_le _)
        change (-1 : ℤ) ^ (hornCutoff 0 _).val •
          (coboundary G Δ[k + 1] 0 (extFace G k 0 α.1)) (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ)) = α.1 ψ
        rw [hc0, pow_zero, one_zsmul, coboundary_apply, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
        have hc0' : hornCutoff 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ) = 0 := Fin.ext hc0
        have hδ0 : (Δ[k + 1] : SSet.{0}).δ 0 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ)) =
            (SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ := by
          have := hornConeSimplex_δ_cutoff 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ)
          rwa [hc0'] at this
        have hδ1 : extFace G k 0 α.1 ((Δ[k + 1] : SSet.{0}).δ 1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ))) = 0 := by
          simp only [extFace]; refine dif_neg fun h => h 0 ?_
          change hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋0⦌) ψ) 0 = 0
          simp [hornConeSimplex, hc0']
        rw [hδ0, extFace_δ0, hδ1, neg_zero, add_zero]
      have hzero : α - (⟨cochainMap G (SSet.stdSimplex.δ 0) 0
          (hornCone G (k + 1) 0 0 (coboundary G Δ[k + 1] 0 (extFace G k 0 α.1))),
          hbwd_mem ⟨_, hd_ext_bdy α⟩⟩ : RelCocycles G Δ[k] ∂Δ[k] 0) = 0 :=
        Subtype.ext (by simp [heq])
      rw [hzero]; exact zero_mem _
    | succ m' =>
      let ζ := cochainMap G (SSet.stdSimplex.δ 0) m' (hornCone G (k + 1) 0 m' (extFace G k (m' + 1) α.1))
      have hζ_bdy : ζ ∈ RelCochains G Δ[k] ∂Δ[k] m' := funext fun ⟨ψ, hψ⟩ => by
        change (-1 : ℤ) ^ (hornCutoff 0 _).val •
          extFace G k (m' + 1) α.1 (hornConeSimplex 0 ((SSet.stdSimplex.δ 0).app (op ⦋m'⦌) ψ)) = 0
        rw [extFace_horn G k (m' + 1) ⟨α.1, (AddSubgroup.mem_inf.mp α.2).1⟩ (hornCone_zero_mem_bdy hψ), smul_zero]
      refine ⟨⟨ζ, hζ_bdy⟩, Subtype.ext ?_⟩
      have hmap := congrArg (cochainMap G (SSet.stdSimplex.δ 0) (m' + 1))
        (hornCone_homotopy G (k + 1) 0 m' (extFace G k (m' + 1) α.1))
      rw [map_add, cochainMap_coboundary, show cochainMap G (SSet.stdSimplex.δ 0) (m' + 1)
          (extFace G k (m' + 1) α.1) = α.1 from funext (extFace_δ0 G k (m' + 1) α.1)] at hmap
      exact eq_sub_of_add_eq hmap
  · refine Quotient.inductionOn' y fun γ => ?_
    change relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m + 1) _ = relSimpCohomologyMk G Δ[k + 1] ∂Δ[k + 1] (m + 1) γ
    rw [relSimpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, neg_add_eq_sub]
    let cγ := hornCone G (k + 1) 0 m γ.1
    let θ := cγ - extFace G k m (cochainMap G (SSet.stdSimplex.δ 0) m cγ)
    have hθ_bdy : θ ∈ RelCochains G Δ[k + 1] ∂Δ[k + 1] m := funext fun ⟨φ, hφ⟩ => by
      change cγ φ - extFace G k m (cochainMap G (SSet.stdSimplex.δ 0) m cγ) φ = 0
      rcases bdy_eq_δ0_or_horn hφ with ⟨ψ, rfl⟩ | ⟨⟨a₀, ha₀⟩, hhorn⟩
      · rw [extFace_δ0, cochainMap_apply, sub_self]
      · have h1 : cγ φ = 0 := by
          change (-1 : ℤ) ^ (hornCutoff 0 φ).val • γ.1 (hornConeSimplex 0 φ) = 0
          have h0 : γ.1 (hornConeSimplex 0 φ) = 0 :=
            congrFun (AddSubgroup.mem_inf.mp γ.2).1 ⟨_, mem_bdy_of_mem_horn (hornConeSimplex_mem_horn 0 hhorn)⟩
          rw [h0, smul_zero]
        have h2 : extFace G k m (cochainMap G (SSet.stdSimplex.δ 0) m cγ) φ = 0 := by
          simp only [extFace]; exact dif_neg fun h => h a₀ ha₀
        rw [h1, h2, sub_zero]
    refine ⟨⟨θ, hθ_bdy⟩, Subtype.ext ?_⟩
    have hcone := hornCone_homotopy G (k + 1) 0 m γ.1
    rw [show coboundary G Δ[k + 1] (m + 1) γ.1 = 0 from (AddSubgroup.mem_inf.mp γ.2).2, map_zero, add_zero] at hcone
    change coboundary G Δ[k + 1] m (cγ - extFace G k m (cochainMap G (SSet.stdSimplex.δ 0) m cγ)) =
      γ.1 - coboundary G Δ[k + 1] m (extFace G k m (cochainMap G (SSet.stdSimplex.δ 0) m cγ))
    rw [map_sub, hcone]

end DeltaShift

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
