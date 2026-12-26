/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Pi
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPFilteredDGASerre
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPRelKunneth
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBase

/-!
# Mod-`p` Simplicial Serre Filtration, `E_0`/`E_1` Pages, and `d_1` Differential

Constructs `modPSerreDGA p pMap` for any `pMap : E ⟶ B` in `SSet.{0}`, proves the exact simplex
decompositions `modPE0Equiv` and `modPE1PullbackEquiv`, and identifies `E_1^{r, q}` and signed
`d_1` (`modPE1FunEquiv`, `modPE1FunEquiv_d1`) under trivial mod-`p` monodromy.
-/
noncomputable section
open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical
namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre
variable (p : ℕ)
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

/-! ### 1. Base-Skeleton Filtration and `modPSerreDGA` -/

/-- Base-skeleton filtration `F^r N^n(E; ZMod p)` for `pMap : E ⟶ B`. -/
def modPBaseFilt {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) : Submodule (ZMod p) (ModPNormCochain p E n) where
  carrier := { α | ∀ σ : E _⦋n⦌, BaseDegLT B r n (pMap.app (op ⦋n⦌) σ) → α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]
lemma modPBaseFilt_zero {E B : SSet.{0}} (pMap : E ⟶ B) (n : ℕ) : modPBaseFilt p pMap 0 n = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim
lemma modPBaseFilt_antitone {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) :
    modPBaseFilt p pMap (r + 1) n ≤ modPBaseFilt p pMap r n := fun _ hα σ hσ => hα σ (hσ.mono (Nat.le_succ r))
lemma modPBaseFilt_d {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) (α : ModPNormCochain p E n)
    (hα : α ∈ modPBaseFilt p pMap r n) : modPNormCoboundary p E n α ∈ modPBaseFilt p pMap r (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α.1 (E.δ i σ) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnat : pMap.app (op ⦋n⦌) (E.δ i σ) = B.δ i (pMap.app (op ⦋n + 1⦌) σ) :=
    ConcreteCategory.congr_hom (pMap.naturality (SimplexCategory.δ i).op) σ
  rw [hα (E.δ i σ) (by rw [hnat]; exact hσ.map (SimplexCategory.δ i)), mul_zero]
private lemma pBaseDegLT_of_factor {E B : SSet.{0}} (pMap : E ⟶ B) {n k m v r : ℕ}
    (f : ⦋k⦌ ⟶ ⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋m⦌) (ψ : ⦋k⦌ ⟶ ⦋v⦌) (ι : ⦋v⦌ ⟶ ⦋m⦌) (hv : v < r) (hfac : f ≫ φ = ψ ≫ ι)
    {σ : E _⦋n⦌} {τ : B _⦋m⦌} (hτ : pMap.app (op ⦋n⦌) σ = B.map φ.op τ) :
    BaseDegLT B r k (pMap.app (op ⦋k⦌) (E.map f.op σ)) := by
  have h1 : pMap.app (op ⦋k⦌) (E.map f.op σ) = B.map f.op (pMap.app (op ⦋n⦌) σ) := ConcreteCategory.congr_hom (pMap.naturality f.op) σ
  refine ⟨v, hv, ψ, B.map ι.op τ, ?_⟩
  rw [h1, hτ, ← types_comp_apply (B.map φ.op) (B.map f.op), ← B.map_comp, ← op_comp, hfac, op_comp, B.map_comp]; rfl
lemma modPBaseFilt_mul {E B : SSet.{0}} (pMap : E ⟶ B) (r₁ r₂ : ℕ) {n₁ n₂ : ℕ}
    (α : ModPNormCochain p E n₁) (β : ModPNormCochain p E n₂) (hα : α ∈ modPBaseFilt p pMap r₁ n₁) (hβ : β ∈ modPBaseFilt p pMap r₂ n₂) :
    modPNormCup p E α β ∈ modPBaseFilt p pMap (r₁ + r₂) (n₁ + n₂) := by
  intro σ ⟨m, hm, φ, τ, hτ⟩
  change α.1 (E.map (frontFace n₁ n₂).op σ) * β.1 (E.map (backFace n₁ n₂).op σ) = 0
  let n₁F : Fin (⦋n₁ + n₂⦌.len + 1) := ⟨n₁, by show n₁ < n₁ + n₂ + 1; omega⟩
  let v : ℕ := (φ.toOrderHom n₁F : ℕ); have hv : v ≤ m := Nat.le_of_lt_succ (φ.toOrderHom n₁F).2
  by_cases hvp : v < r₁
  · let ι : ⦋v⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨fun i => ⟨i.1, by show i.1 < m + 1; omega⟩, fun _ _ h => h⟩
    let ψ : ⦋n₁⦌ ⟶ ⦋v⦌ := SimplexCategory.mkHom
      ⟨fun i => ⟨(φ.toOrderHom ⟨i.1, by show i.1 < n₁ + n₂ + 1; omega⟩).1,
        Nat.lt_succ_of_le (φ.toOrderHom.monotone (by change i.1 ≤ n₁; omega))⟩, fun _ _ h => φ.toOrderHom.monotone h⟩
    rw [hα _ (pBaseDegLT_of_factor pMap (frontFace n₁ n₂) φ ψ ι hvp (by ext i; rfl) hτ), zero_mul]
  · have hmv : m - v < r₂ := by omega
    let ι : ⦋m - v⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨v + j.1, by show v + j.1 < m + 1; have hj : j.1 < m - v + 1 := j.2; omega⟩, fun _ _ h => Nat.add_le_add_left h v⟩
    let ψ : ⦋n₂⦌ ⟶ ⦋m - v⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨(φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; have hj : j.1 < n₂ + 1 := j.2; omega⟩).1 - v,
        by show _ < m - v + 1
           have h1 : (φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; have hj : j.1 < n₂ + 1 := j.2; omega⟩).1 < m + 1 := (φ.toOrderHom _).2; omega⟩,
      fun _ _ h => Nat.sub_le_sub_right (φ.toOrderHom.monotone (Nat.add_le_add_left h n₁)) v⟩
    have hfac : backFace n₁ n₂ ≫ φ = ψ ≫ ι := by
      ext j; have hj : j.1 < n₂ + 1 := j.2
      have hge : v ≤ (φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; omega⟩).1 := φ.toOrderHom.monotone (by change n₁ ≤ n₁ + j.1; omega)
      change (φ.toOrderHom ⟨n₁ + j.1, _⟩).1 = v + ((φ.toOrderHom ⟨n₁ + j.1, _⟩).1 - v); omega
    rw [hβ _ (pBaseDegLT_of_factor pMap (backFace n₁ n₂) φ ψ ι hmv hfac hτ), mul_zero]
lemma modPBaseFilt_finite {E B : SSet.{0}} (pMap : E ⟶ B) (n : ℕ) : modPBaseFilt p pMap (n + 1) n = ⊥ :=
  eq_bot_iff.mpr fun _ hα => Subtype.ext <| funext fun σ =>
    hα σ ⟨n, Nat.lt_succ_self n, 𝟙 ⦋n⦌, pMap.app (op ⦋n⦌) σ, by rw [op_id, B.map_id]; rfl⟩

/-- The filtered mod-`p` normalized cochain DGA of any simplicial morphism `pMap : E ⟶ B`. -/
def modPSerreDGA {E B : SSet.{0}} (pMap : E ⟶ B) : FilteredModPDGA.{0} p where
  A n := ModPNormCochain p E n
  d := modPNormCoboundary p E; d_d := modPNormCoboundary_comp p E
  mul := modPNormCup p E; F := modPBaseFilt p pMap
  F_zero := modPBaseFilt_zero p pMap; F_antitone := modPBaseFilt_antitone p pMap
  F_d := modPBaseFilt_d p pMap; F_mul := modPBaseFilt_mul p pMap; F_finite := modPBaseFilt_finite p pMap
  leibniz {m n} x y := Subtype.ext <| by
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : ModPNormCochain p E a),
        (degCast (A := fun k => (ModPNormCochain p E k : Type)) h z).1 = modPCochainCast p E h z.1 := by
      intro _ _ h z; subst h; exact (modPCochainCast_refl p E _ z.1).symm
    change modPCoboundary p E (m + n) (modPCochainCup p E x.1 y.1) =
      (degCast (A := fun k => (ModPNormCochain p E k : Type)) (Nat.add_right_comm m 1 n)
        (modPNormCup p E (modPNormCoboundary p E m x) y)).1 +
        (-1 : ZMod p) ^ m • modPCochainCup p E x.1 (modPCoboundary p E n y.1)
    rw [hcast, modPCoboundary_modPCochainCup]; rfl

/-- Total cohomology of `modPSerreDGA p pMap` is canonically `ModPCohomology p E n`. -/
def modPSerreDGACohomologyEquiv {E B : SSet.{0}} (pMap : E ⟶ B) (n : ℕ) :
    (modPSerreDGA p pMap).Cohomology n ≃ₗ[ZMod p] ModPCohomology p E n := modPNormCohomologyEquiv p E n

/-! ### 2. General `E_0` and `E_1` Simplex Decompositions -/

lemma modPPullback_mem_rel {E B : SSet.{0}} (pMap : E ⟶ B) {r n : ℕ} (b : B _⦋r⦌)
    {α : ModPNormCochain p E n} (hα : α ∈ modPBaseFilt p pMap r n) :
    modPNormCochainMap p (simplexPullbackMap pMap b) n α ∈ ModPNormRelCochain p (simplexPullback pMap b) (pullbackBoundary pMap b) n := fun x hx => by
  rcases boundary_factors_lt hx with ⟨m, hm, φ, ι, hfac⟩
  exact hα x.1.1 ⟨m, hm, φ, B.map ι.op b, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩
def modPE0Map {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) :
    (modPSerreDGA p pMap).Page 0 r n →ₗ[ZMod p]
      ∀ b : B.nonDegenerate r, ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n :=
  Submodule.liftQ ((modPSerreDGA p pMap).denomInZ 0 r n)
    { toFun := fun α (b : B.nonDegenerate r) => ⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) n α.1, modPPullback_mem_rel p pMap b.1 α.2.1⟩
      map_add' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_smul _ _ _) }
    (fun _ hα => funext fun (b : B.nonDegenerate r) => Subtype.ext <| Subtype.ext <| funext fun x =>
      hα x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩)
private lemma mem_modPBaseFilt_succ_of_pullbacks {E B : SSet.{0}} (pMap : E ⟶ B) {r n : ℕ}
    {α : ModPNormCochain p E n} (hα : α ∈ modPBaseFilt p pMap r n)
    (hpb : ∀ b : B.nonDegenerate r, modPNormCochainMap p (simplexPullbackMap pMap b.1) n α = 0) :
    α ∈ modPBaseFilt p pMap (r + 1) n := by
  intro σ ⟨m, hm, φ, τ, hτ⟩; by_cases hmr : m < r
  · exact hα σ ⟨m, hmr, φ, τ, hτ⟩
  · obtain rfl : m = r := by omega
    obtain ⟨k, ψ, _, b, rfl⟩ := B.exists_nonDegenerate τ; have hkle : k ≤ m := SimplexCategory.len_le_of_epi ψ
    by_cases hkr : k < m
    · exact hα σ ⟨k, hkr, φ ≫ ψ, b.1, by rw [hτ, op_comp, B.map_comp]; rfl⟩
    · obtain rfl : k = m := by omega
      exact congrFun (congrArg Subtype.val (hpb b))
        ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm (φ ≫ ψ)), by rw [Equiv.apply_symm_apply, hτ, op_comp, B.map_comp]; rfl⟩
private def modPE0LiftVal {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n) :
    ModPCochain p E n := fun σ =>
  if h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ) (b : B.nonDegenerate r), pMap.app (op ⦋n⦌) σ = B.map ψ.op b.1 then
    (f h.choose_spec.choose_spec.choose).1.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm h.choose), h.choose_spec.choose_spec.choose_spec⟩
  else 0
private lemma modPE0LiftVal_eq {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n)
    (σ : E _⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] (b : B.nonDegenerate r) (hb : pMap.app (op ⦋n⦌) σ = B.map ψ.op b.1) :
    modPE0LiftVal p pMap r n f σ = (f b).1.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), hb⟩ := by
  have hex : ∃ (ψ' : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ') (b' : B.nonDegenerate r), pMap.app (op ⦋n⦌) σ = B.map ψ'.op b'.1 := ⟨ψ, ‹_›, b, hb⟩
  dsimp only [modPE0LiftVal]; rw [dif_pos hex]
  set ψ0 := hex.choose; have : Epi ψ0 := hex.choose_spec.choose
  set b0 := hex.choose_spec.choose_spec.choose; have hb0 := hex.choose_spec.choose_spec.choose_spec
  have hbeq : b0 = b := B.unique_nonDegenerate_simplex _ ψ0 b0 hb0 ψ b hb
  have hψeq : ψ0 = ψ := B.unique_nonDegenerate_map _ ψ0 b0 hb0 ψ b hb
  subst hbeq; subst hψeq; rfl
private lemma modPE0LiftVal_lt {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n)
    (σ : E _⦋n⦌) (hσ : BaseDegLT B r n (pMap.app (op ⦋n⦌) σ)) : modPE0LiftVal p pMap r n f σ = 0 := by
  dsimp only [modPE0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
  rcases hσ with ⟨m, hm, φ, τ, hτ⟩; obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi ψ
  exact b.2 ⟨m, hm, s.section_ ≫ φ, τ, by
    have h1 := congrArg (B.map s.section_.op) (hb.symm.trans hτ)
    have hL : B.map s.section_.op (B.map ψ.op b.1) = b.1 := by
      rw [← types_comp_apply (B.map ψ.op), ← B.map_comp, ← op_comp, s.id, op_id, B.map_id]; rfl
    rw [hL] at h1; rw [op_comp, B.map_comp]; exact h1.symm⟩

/-- Exact `E_0` simplex decomposition isomorphism. -/
def modPE0Equiv {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) :
    (modPSerreDGA p pMap).Page 0 r n ≃ₗ[ZMod p]
      ∀ b : B.nonDegenerate r, ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n :=
  LinearEquiv.ofBijective (modPE0Map p pMap r n) ⟨by
    intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub (modPE0Map p pMap r n)] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
    exact ((modPSerreDGA p pMap).pageMk_eq_zero_iff α).mpr (mem_modPBaseFilt_succ_of_pullbacks p pMap α.2.1 fun b =>
      congrArg Subtype.val (congrFun hα b)), fun f => by
    have hnorm : modPE0LiftVal p pMap r n f ∈ ModPNormCochain p E n := fun σ hσ => by
      rw [SSet.mem_degenerate_iff] at hσ; rcases hσ with ⟨m, hm, θ, hθ, σ', rfl⟩; have : Epi θ := hθ
      obtain ⟨k', ψ', hψ', b', hb'⟩ := B.exists_nonDegenerate (pMap.app (op ⦋m⦌) σ'); have : Epi ψ' := hψ'; have : Epi (θ ≫ ψ') := epi_comp θ ψ'
      have hcomp : pMap.app (op ⦋n⦌) (E.map θ.op σ') = B.map (θ ≫ ψ').op b'.1 := by
        have hnat := ConcreteCategory.congr_hom (pMap.naturality θ.op) σ'
        change pMap.app (op ⦋n⦌) (E.map θ.op σ') = B.map θ.op (pMap.app (op ⦋m⦌) σ') at hnat; rw [hnat, hb', op_comp, B.map_comp]; rfl
      by_cases hk : k' = r
      · subst k'; rw [modPE0LiftVal_eq p pMap r n f (E.map θ.op σ') (θ ≫ ψ') b' hcomp]
        exact (f b').1.2 _ ⟨m, hm, θ, ⟨(σ', SSet.stdSimplex.objEquiv.{0}.symm ψ'), hb'⟩, Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))⟩
      · dsimp only [modPE0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
        exact hk (B.unique_nonDegenerate_dim _ (θ ≫ ψ') b' hcomp ψ b hb)
    refine ⟨(modPSerreDGA p pMap).pageMk 0 r n ⟨⟨modPE0LiftVal p pMap r n f, hnorm⟩, ((modPSerreDGA p pMap).Z_zero r n).symm ▸ modPE0LiftVal_lt p pMap r n f⟩, funext fun b => ?_⟩
    refine Subtype.ext <| Subtype.ext <| funext fun x => ?_
    by_cases hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋n⦌)
    · rw [(f b).2 x hbd]; rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
      exact modPE0LiftVal_lt p pMap r n f x.1.1 ⟨m, hm, φ, B.map ι.op b.1, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩
    · have : Epi (SSet.stdSimplex.objEquiv.{0} x.1.2) := SimplexCategory.epi_iff_surjective.mpr fun j => by
        by_contra hnj; exact hbd ((SSet.mem_boundary_iff_notMem_range x.1.2).mpr ⟨j, fun ⟨i, hi⟩ => hnj ⟨i, hi⟩⟩)
      change modPE0LiftVal p pMap r n f x.1.1 = (f b).1.1 x
      rw [modPE0LiftVal_eq p pMap r n f x.1.1 (SSet.stdSimplex.objEquiv.{0} x.1.2) b x.2]
      exact congrArg (f b).1.1 (Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _)))⟩

lemma modPE1Pullback_cocycle {E B : SSet.{0}} (pMap : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r) (α : (modPSerreDGA p pMap).Z 1 r n) :
    modPNormRelCoboundary p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n
      ⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) n α.1, modPPullback_mem_rel p pMap b.1 α.2.1⟩ = 0 := Subtype.ext <| by
  let α' : ModPNormCochain p E n := α.1
  change modPNormCoboundary p _ n (modPNormCochainMap p (simplexPullbackMap pMap b.1) n α') = 0
  rw [← modPNormCochainMap_coboundary]
  exact Subtype.ext <| funext fun x => α.2.2 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
private lemma modPE1Pullback_ker {E B : SSet.{0}} (pMap : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (α : (modPSerreDGA p pMap).Z 1 r n) (hα : α.1 ∈ (modPSerreDGA p pMap).denom 1 r n) :
    modPNormRelCohomologyMk p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n
      ⟨⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) n α.1, modPPullback_mem_rel p pMap b.1 α.2.1⟩, modPE1Pullback_cocycle p pMap b α⟩ = 0 := by
  rcases Submodule.mem_sup.mp hα with ⟨z, hz, u, hu, hzu⟩
  have hpart : α.1 = z + u := hzu.symm; apply (Submodule.Quotient.mk_eq_zero _).mpr
  cases n with
  | zero =>
    rw [FilteredModPDGA.B, Submodule.mem_bot] at hu; rw [hu, add_zero] at hpart
    refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_
    change α.1.1 x.1.1 = 0; rw [hpart]; exact hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
  | succ m =>
    rcases hu with ⟨_, β, hβ, rfl⟩; let β' : ModPNormCochain p E m := β; have hβ' : β' ∈ modPBaseFilt p pMap r m := hβ
    refine ⟨⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) m β', modPPullback_mem_rel p pMap b.1 hβ'⟩,
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_⟩
    change (modPNormCoboundary p _ m (modPNormCochainMap p (simplexPullbackMap pMap b.1) m β')).1 x = α.1.1 x.1.1
    rw [← modPNormCochainMap_coboundary, hpart]
    have hz0 : z.1 x.1.1 = 0 := hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
    change (modPNormCoboundary p E m β').1 x.1.1 = z.1 x.1.1 + (modPNormCoboundary p E m β').1 x.1.1; rw [hz0, zero_add]
def modPE1PullbackMap {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) :
    (modPSerreDGA p pMap).Page 1 r n →ₗ[ZMod p]
      ∀ b : B.nonDegenerate r, ModPNormRelCohomology p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n :=
  Submodule.liftQ ((modPSerreDGA p pMap).denomInZ 1 r n)
    { toFun := fun α (b : B.nonDegenerate r) => modPNormRelCohomologyMk p _ _ n
        ⟨⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) n α.1, modPPullback_mem_rel p pMap b.1 α.2.1⟩, modPE1Pullback_cocycle p pMap b α⟩
      map_add' := fun α₁ α₂ => funext fun (b : B.nonDegenerate r) => by
        change modPNormRelCohomologyMk p _ _ n _ = modPNormRelCohomologyMk p _ _ n _ + modPNormRelCohomologyMk p _ _ n _
        rw [← map_add (modPNormRelCohomologyMk p _ _ n)]; exact congrArg (modPNormRelCohomologyMk p _ _ n) <|
          Subtype.ext <| Subtype.ext <| map_add (modPNormCochainMap p (simplexPullbackMap pMap b.1) n) (α₁.1 : ModPNormCochain p E n) α₂.1
      map_smul' := fun c α => funext fun (b : B.nonDegenerate r) => by
        change modPNormRelCohomologyMk p _ _ n _ = c • modPNormRelCohomologyMk p _ _ n _
        rw [← map_smul (modPNormRelCohomologyMk p _ _ n)]; exact congrArg (modPNormRelCohomologyMk p _ _ n) <|
          Subtype.ext <| Subtype.ext <| map_smul (modPNormCochainMap p (simplexPullbackMap pMap b.1) n) c (α.1 : ModPNormCochain p E n) }
    (fun α hα => funext fun (b : B.nonDegenerate r) => modPE1Pullback_ker p pMap b α hα)

/-- Exact `E_1` simplex decomposition isomorphism for any `pMap : E ⟶ B`. -/
def modPE1PullbackEquiv {E B : SSet.{0}} (pMap : E ⟶ B) (r n : ℕ) :
    (modPSerreDGA p pMap).Page 1 r n ≃ₗ[ZMod p]
      ∀ b : B.nonDegenerate r, ModPNormRelCohomology p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) n :=
  LinearEquiv.ofBijective (modPE1PullbackMap p pMap r n) ⟨by
    intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub (modPE1PullbackMap p pMap r n)] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
    apply ((modPSerreDGA p pMap).pageMk_eq_zero_iff α).mpr
    cases n with
    | zero =>
      have hsucc : (α.1 : ModPNormCochain p E 0) ∈ modPBaseFilt p pMap (r + 1) 0 := mem_modPBaseFilt_succ_of_pullbacks p pMap α.2.1 fun b => by
        have h0 := (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b)
        rw [modPNormRelCoboundaries, Submodule.mem_bot] at h0; exact congrArg (fun z => z.1.1) h0
      exact Submodule.mem_sup_left ⟨hsucc, modPBaseFilt_d p pMap (r + 1) 0 α.1 hsucc⟩
    | succ m =>
      have hbd : ∀ b : B.nonDegenerate r, ∃ β : ModPNormRelCochain p (simplexPullback pMap b.1) (pullbackBoundary pMap b.1) m,
          modPNormRelCoboundary p _ _ m β = ⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) (m + 1) α.1, modPPullback_mem_rel p pMap b.1 α.2.1⟩ :=
        fun b => by rcases (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b) with ⟨β, hβ⟩; exact ⟨β, congrArg Subtype.val hβ⟩
      choose βf hβf using hbd; obtain ⟨y, hy⟩ := (modPE0Equiv p pMap r m).surjective βf
      refine Quotient.inductionOn' y (fun β hβ => ?_) hy
      let α' : ModPNormCochain p E (m + 1) := α.1; let β' : ModPNormCochain p E m := β.1
      have hdiff : α' - modPNormCoboundary p E m β' ∈ modPBaseFilt p pMap (r + 1) (m + 1) :=
        mem_modPBaseFilt_succ_of_pullbacks p pMap (Submodule.sub_mem _ α.2.1 (modPBaseFilt_d p pMap r m β' β.2.1)) fun b => by
          have h1 : modPNormCochainMap p (simplexPullbackMap pMap b.1) (m + 1) (modPNormCoboundary p E m β') =
              modPNormCochainMap p (simplexPullbackMap pMap b.1) (m + 1) α' := by
            rw [modPNormCochainMap_coboundary]; have h2 := congrArg Subtype.val (hβf b); rw [← congrFun hβ b] at h2; exact h2
          rw [map_sub, h1, sub_self]
      rw [show α.1 = (α' - modPNormCoboundary p E m β') + modPNormCoboundary p E m β' from (sub_add_cancel α' _).symm]
      exact Submodule.add_mem_sup ⟨hdiff, modPBaseFilt_d p pMap (r + 1) (m + 1) _ hdiff⟩
        ⟨modPBaseFilt_d p pMap r m β' β.2.1, β', by simpa [modPSerreDGA] using β.2.1, rfl⟩,
    by
      intro f; choose cf hcf using fun b => Quotient.exists_rep (f b)
      obtain ⟨y, hy⟩ := (modPE0Equiv p pMap r n).surjective (fun b => (cf b).1)
      refine Quotient.inductionOn' y (fun α hα => ?_) hy; let α' : ModPNormCochain p E n := α.1
      have hdα : modPNormCoboundary p E n α' ∈ modPBaseFilt p pMap (r + 1) (n + 1) :=
        mem_modPBaseFilt_succ_of_pullbacks p pMap (modPBaseFilt_d p pMap r n α' α.2.1) fun b => by
          rw [modPNormCochainMap_coboundary]
          have h1 : (⟨modPNormCochainMap p (simplexPullbackMap pMap b.1) n α', modPPullback_mem_rel p pMap b.1 α.2.1⟩ :
              ModPNormRelCochain p _ _ n) = (cf b).1 := congrFun hα b
          exact congrArg Subtype.val (h1.symm ▸ (cf b).2 : modPNormRelCoboundary p _ _ n _ = 0)
      refine ⟨(modPSerreDGA p pMap).pageMk 1 r n ⟨α', α.2.1, hdα⟩, funext fun b => ?_⟩
      rw [← hcf b]; exact congrArg (modPNormRelCohomologyMk p _ _ n) (Subtype.ext (congrFun hα b))⟩

/-! ### 3. Trivialized `E_1` Page, Trivial Monodromy, and Signed `d_1` -/

def modPRelCohomologyIso {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex} (e : S₁ ≅ S₂)
    (h1 : ∀ m (σ : S₁ _⦋m⦌), σ ∈ A₁.obj (op ⦋m⦌) → e.hom.app (op ⦋m⦌) σ ∈ A₂.obj (op ⦋m⦌))
    (h2 : ∀ m (σ : S₂ _⦋m⦌), σ ∈ A₂.obj (op ⦋m⦌) → e.inv.app (op ⦋m⦌) σ ∈ A₁.obj (op ⦋m⦌)) (n : ℕ) :
    ModPNormRelCohomology p S₂ A₂ n ≃ₗ[ZMod p] ModPNormRelCohomology p S₁ A₁ n :=
  LinearEquiv.ofLinearMap (modPNormRelCohomologyMap p e.hom h1 n) (modPNormRelCohomologyMap p e.inv h2 n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (modPNormRelCohomologyMk p _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by change α.1.1.1 ((e.hom ≫ e.inv).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.hom_inv_id]; rfl)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (modPNormRelCohomologyMk p _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by change α.1.1.1 ((e.inv ≫ e.hom).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.inv_hom_id]; rfl)
def modPTrivRelCohomologyEquiv {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F) {r : ℕ} (b : B _⦋r⦌) (n : ℕ) :
    ModPNormRelCohomology p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n ≃ₗ[ZMod p]
      ModPNormRelCohomology p (simplexPullback pMap b) (pullbackBoundary pMap b) n :=
  modPRelCohomologyIso p (T.triv b)
    (fun m σ hσ => by change ((T.triv b).hom.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_hom_fst]; exact hσ)
    (fun m σ hσ => by change ((T.triv b).inv.app (op ⦋m⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_inv_fst]; exact hσ) n
def modPNormRelCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    ModPNormRelCohomology p S A m ≃ₗ[ZMod p] ModPNormRelCohomology p S A n := by subst h; exact LinearEquiv.refl (ZMod p) _
lemma modPTrivRel_cast_pullback_mk {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    {r m n : ℕ} (h : m = n) (b : B.nonDegenerate r) (α : (modPSerreDGA p pMap).Z 1 r m)
    (c : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n)
    (hc : c.1.1.1 = modPCochainCast p (Δ[r] ⊗ F) h (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) m α.1.1)) :
    (modPTrivRelCohomologyEquiv p T b.1 n).symm (modPNormRelCohomologyCast p _ _ h (modPE1PullbackEquiv p pMap r m ((modPSerreDGA p pMap).pageMk 1 r m α) b)) =
      modPNormRelCohomologyMk p _ _ n c := by
  subst h; rw [modPCochainCast_refl] at hc
  exact congrArg (modPNormRelCohomologyMk p _ _ m) (Subtype.ext <| Subtype.ext <| Subtype.ext hc.symm)
/-- Functional `E_1` identification `E_1^{r, q} ≃ₗ (B.nonDegenerate r → ModPNormCohomology p F q)`. -/
def modPE1FunEquiv {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F) (r q : ℕ) :
    (modPSerreDGA p pMap).E 1 r q ≃ₗ[ZMod p] (B.nonDegenerate r → ModPNormCohomology p F q) :=
  (modPE1PullbackEquiv p pMap r (r + q)).trans <| LinearEquiv.piCongrRight fun b =>
    (modPNormRelCohomologyCast p _ _ (Nat.add_comm r q)).trans <| (modPTrivRelCohomologyEquiv p T b.1 (q + r)).symm.trans (modPCrossOmegaEquiv p r q F).symm
lemma modPCrossOmegaEquiv_e1FunEquiv {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) (x : (modPSerreDGA p pMap).E 1 r q) (b : B.nonDegenerate r) :
    modPCrossOmegaEquiv p r q F (modPE1FunEquiv p T r q x b) =
      (modPTrivRelCohomologyEquiv p T b.1 (q + r)).symm (modPNormRelCohomologyCast p _ _ (Nat.add_comm r q) (modPE1PullbackEquiv p pMap r (r + q) x b)) :=
  (modPCrossOmegaEquiv p r q F).apply_symm_apply _

/-- Trivial mod-`p` monodromy in fiber degree `q`: every simplex-transition automorphism acts
as the identity on `ModPNormRelCohomology p (Δ[r] ⊗ F) (∂Δ[r] ⊗ F) (q + r)`. -/
def HasTrivialModPMonodromyAt {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F) (q : ℕ) : Prop :=
  ∀ (r m : ℕ) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌),
    let ψIso := (mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))
    modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F)
      (A₂ := modPProdSubcomplex (SSet.boundary r) F) ψIso.hom
      (fun _ σ hσ => by
        change ((T.triv (B.map ι.op b)).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
        rw [triv_hom_fst]; exact hσ) (q + r) = LinearMap.id

private lemma pFaceProd_pullback_omegaFace (p r q : ℕ) (i j : Fin (r + 2)) (F : SSet.{0}) (α : ModPNormCochain p F q) :
    modPNormCochainMap p (faceProd r j F) (q + r) (modPRelCrossCochain p (SSet.horn (r + 1) i) F α (modPOmegaFace p r i)).1 =
      if i = j then (modPRelCrossCochain p (SSet.boundary r) F α (modPOmegaCochain p r)).1 else 0 := by
  apply Subtype.ext; funext σ
  change α.1 (F.map (frontFace q r).op σ.2) *
      (modPOmegaFace p r i).1.1 (Δ[r + 1].map (backFace q r).op ((faceProd r j F).app (op ⦋q + r⦌) σ).1) = _
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    change α.1 (F.map (frontFace q r).op σ.2) * _ = α.1 (F.map (frontFace q r).op σ.2) * (modPOmegaCochain p r).1.1 (Δ[r].map (backFace q r).op σ.1)
    congr 1
    have hiff : Δ[r + 1].map (backFace q r).op ((faceProd r i F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) ↔
        Δ[r].map (backFace q r).op σ.1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r⦌) :=
      ⟨fun h => SSet.stdSimplex.ext _ _ fun k => Fin.succAbove_right_injective (congrArg (fun w => w k) h),
       fun h => SSet.stdSimplex.ext _ _ fun k => congrArg i.succAbove (congrArg (fun w => w k) h)⟩
    change (if _ then (1 : ZMod p) else 0) = (if _ then 1 else 0)
    by_cases h1 : Δ[r + 1].map (backFace q r).op ((faceProd r i F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i)
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  · rw [if_neg hij]; change _ * _ = 0
    rw [(modPOmegaFace p r i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, Ne.symm hij, fun ⟨_, hk⟩ => Fin.succAbove_ne j _ hk⟩), mul_zero]

private lemma pFaceProd_zero_ext (p r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) {n : ℕ}
    (β : ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n) :
    ∃ βExt : ModPNormCochain p (Δ[r + 1] ⊗ F) n, modPNormCochainMap p (faceProd r j F) n βExt = β.1 ∧
      ∀ (i : Fin (r + 2)), i ≠ j → modPNormCochainMap p (faceProd r i F) n βExt = 0 := by
  let f : ModPCochain p (Δ[r + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[r] ⊗ F) _⦋n⦌, (faceProd r j F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_j : ∀ x : (Δ[r] ⊗ F) _⦋n⦌, f ((faceProd r j F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x' : (Δ[r] ⊗ F) _⦋n⦌, (faceProd r j F).app (op ⦋n⦌) x' = (faceProd r j F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, faceProd_inj r j F n hx.choose_spec]
  have hf_norm : f ∈ ModPNormCochain p (Δ[r + 1] ⊗ F) n := fun y hydeg => by
    simp only [f]; split_ifs with hy
    · rw [SSet.mem_degenerate_iff] at hydeg; rcases hydeg with ⟨m, hm, ψ, hψ, z, hz⟩
      have hzj : ∀ k : Fin (m + 1), z.1 k ≠ j := fun k hk => by
        rcases (SimplexCategory.epi_iff_surjective (f := ψ)).mp hψ k with ⟨t, ht⟩
        have h3 : ((Δ[r + 1] ⊗ F).map ψ.op z).1 t = j := by change z.1 (ψ.toOrderHom t) = j; rw [ht, hk]
        exact Fin.succAbove_ne j (hy.choose.1 t) ((congrArg (fun w => w.1 t) hy.choose_spec).trans ((congrArg (fun w => w.1 t) hz.symm).trans h3))
      let z' : (Δ[r] ⊗ F) _⦋m⦌ := (simplexPredMap z.1 j hzj, z.2)
      have hz' : (faceProd r j F).app (op ⦋m⦌) z' = z := Prod.ext (simplexPredMap_δ z.1 j hzj) rfl
      have hchoose : (Δ[r] ⊗ F).map ψ.op z' = hy.choose := faceProd_inj r j F n <| by
        have hnat := ConcreteCategory.congr_hom ((faceProd r j F).naturality ψ.op) z'
        change (faceProd r j F).app (op ⦋n⦌) ((Δ[r] ⊗ F).map ψ.op z') = (Δ[r + 1] ⊗ F).map ψ.op ((faceProd r j F).app (op ⦋m⦌) z') at hnat
        rw [hnat, hz', hz, hy.choose_spec]
      exact β.1.2 hy.choose ⟨m, hm, ψ, z', hchoose⟩
    · rfl
  refine ⟨⟨f, hf_norm⟩, Subtype.ext (funext hf_j), fun i hij => Subtype.ext <| funext fun x => ?_⟩
  change f ((faceProd r i F).app (op ⦋n⦌) x) = 0; simp only [f]; split_ifs with hy
  · refine β.2 hy.choose ((SSet.mem_boundary_iff_notMem_range _).mpr ?_)
    rcases Fin.exists_succAbove_eq hij with ⟨k, hk⟩; refine ⟨k, fun ⟨t, ht⟩ => Fin.succAbove_ne i (x.1 t) ?_⟩
    have h1 := congrArg (fun w => w.1 t) hy.choose_spec
    change j.succAbove (hy.choose.1 t) = i.succAbove (x.1 t) at h1; rw [ht, hk] at h1; exact h1.symm
  · rfl

private lemma pD1_face_diff {p r n : ℕ} {F : SSet.{0}} (j : Fin (r + 2)) (η ξ : ModPNormCochain p (Δ[r + 1] ⊗ F) n)
    (c₁ c₂ : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n)
    (hc₁ : c₁.1.1 = modPNormCochainMap p (faceProd r j F) n η) (hc₂ : c₂.1.1 = modPNormCochainMap p (faceProd r j F) n ξ)
    (heq : modPNormRelCohomologyMk p _ _ n c₁ = modPNormRelCohomologyMk p _ _ n c₂) :
    ∃ β : ModPNormCochain p (Δ[r + 1] ⊗ F) n,
      (∀ i : Fin (r + 2), modPNormCochainMap p (faceProd r i F) n β = if i = j then modPNormCochainMap p (faceProd r j F) n (η - ξ) else 0) ∧
      modPNormCoboundary p (Δ[r + 1] ⊗ F) n β = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [modPNormRelCoboundaries, Submodule.mem_bot] at hdiff; refine ⟨0, fun i => ?_, map_zero _⟩; rw [map_zero]; split_ifs with hij
    · subst hij; rw [map_sub, ← hc₁, ← hc₂]; exact (congrArg (fun z => z.1.1) hdiff).symm
    · rfl
  | succ m =>
    rcases hdiff with ⟨γ, hγ⟩; rcases pFaceProd_zero_ext p r j F γ with ⟨γExt, hγj, hγne⟩
    refine ⟨modPNormCoboundary p (Δ[r + 1] ⊗ F) m γExt, fun i => ?_, modPNormCoboundary_comp p _ m γExt⟩
    rw [modPNormCochainMap_coboundary]; split_ifs with hij
    · subst hij; rw [hγj, map_sub, ← hc₁, ← hc₂]; exact congrArg (fun z => z.1.1) hγ
    · rw [hγne i hij, map_zero]

private lemma pD1_face_coh {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) (hT : HasTrivialModPMonodromyAt p T q) (α : (modPSerreDGA p pMap).Z 1 r (r + q))
    (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) :
    let η0 : ModPNormCochain p (Δ[r + 1] ⊗ F) (r + q) := modPNormCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + q) α.1
    let η : ModPNormCochain p (Δ[r + 1] ⊗ F) (q + r) := ⟨modPCochainCast p (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1, modPCochainCast_mem_norm p _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : modPNormCochainMap p (faceProd r i F) (q + r) η ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r))
      (hcoc : modPNormRelCoboundary p _ _ (q + r) ⟨_, hbd⟩ = 0),
      modPNormRelCohomologyMk p _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = modPCrossOmegaEquiv p r q F
        (if hi : B.δ i b.1 ∈ B.nonDegenerate r then modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩ else 0) := by
  intro η0 η; let faceIso := facePullbackIso T b.1 i
  have hbd : modPNormCochainMap p (faceProd r i F) (q + r) η ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) := fun z hz => by
    rcases boundary_factors_lt hz with ⟨m, hm, φ, ι, hφ⟩; have h2 := (faceIso.hom.app (op ⦋q + r⦌) z).2
    change pMap.app (op ⦋q + r⦌) ((faceIso.hom.app (op ⦋q + r⦌) z).1.1) = B.map (SSet.stdSimplex.objEquiv.{0} z.1).op (B.δ i b.1) at h2
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), BaseDegLT B r N (pMap.app (op ⦋N⦌) ((faceIso.hom.app (op ⦋N⦌) w).1.1)) →
      modPCochainCast p (Δ[r + 1] ⊗ F) hN η0.1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by rintro _ rfl w hw; rw [modPCochainCast_refl]; exact α.2.1 _ hw)
      (q + r) (Nat.add_comm r q) z ⟨m, hm, φ, B.map ι.op (B.δ i b.1), by rw [h2, ← hφ, op_comp, B.map_comp]; rfl⟩
  have hcoc : modPNormRelCoboundary p _ _ (q + r) ⟨modPNormCochainMap p (faceProd r i F) (q + r) η, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| funext fun z =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N + 1⦌),
        modPCoboundary p (Δ[r] ⊗ F) N (modPCochainMap p (faceProd r i F) N (modPCochainCast p (Δ[r + 1] ⊗ F) hN η0.1)) w = 0 by
      rintro _ rfl w; rw [modPCochainCast_refl, ← modPCochainMap_coboundary]
      change (modPCoboundary p (Δ[r + 1] ⊗ F) (r + q) (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + q) α.1.1))
        ((faceProd r i F).app (op ⦋r + q + 1⦌) w) = 0
      rw [← modPCochainMap_coboundary]
      exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} w.1, B.δ i b.1, (faceIso.hom.app (op ⦋r + q + 1⦌) w).2⟩) (q + r) (Nat.add_comm r q) z
  refine ⟨hbd, hcoc, ?_⟩
  by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
  · rw [dif_pos hi]
    let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := faceIso.trans (T.triv (B.δ i b.1))
    let hψ1 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (modPProdSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
        ψIso.hom.app (op ⦋k⦌) σ ∈ (modPProdSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun _ σ hσ => by
      change ((T.triv (B.δ i b.1)).hom.app _ (faceIso.hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ
    have hrel_id : modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F)
        (A₂ := modPProdSubcomplex (SSet.boundary r) F) ψIso.hom hψ1 (q + r)
        (modPCrossOmegaEquiv p r q F (modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩)) =
        modPCrossOmegaEquiv p r q F (modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) :=
      LinearMap.congr_fun (hT r (r + 1) b.1 (SimplexCategory.δ i)) _
    let cTriv : ModPNormCochain p (Δ[r] ⊗ F) (q + r) :=
      ⟨modPCochainCast p (Δ[r] ⊗ F) (Nat.add_comm r q) (modPCochainMap p ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap pMap (B.δ i b.1)) (r + q) α.1.1),
        modPCochainCast_mem_norm p _ (Nat.add_comm r q) (modPNormCochainMap p _ (r + q) α.1).2⟩
    have hcTriv_bd : cTriv ∈ ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) :=
      (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌), σ ∈ (modPProdSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
        modPCochainCast p (Δ[r] ⊗ F) hN (modPCochainMap p ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap pMap (B.δ i b.1)) (r + q) α.1.1) σ = 0 by
        rintro _ rfl σ hσ; rw [modPCochainCast_refl]; exact modPPullback_mem_rel p pMap (B.δ i b.1) α.2.1 _ (by
          change ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌); rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
    have hcTriv_coc : modPNormRelCoboundary p _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
      (show ∀ (N : ℕ) (hN : r + q = N), modPCoboundary p (Δ[r] ⊗ F) N
        (modPCochainCast p _ hN (modPCochainMap p ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap pMap (B.δ i b.1)) (r + q) α.1.1)) = 0 by
        rintro _ rfl; rw [modPCochainCast_refl, ← modPCochainMap_coboundary]
        funext σ; exact congrFun (congrArg (fun z => z.1.1) (modPE1Pullback_cocycle p pMap ⟨B.δ i b.1, hi⟩ α)) ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q + 1⦌) σ))
        (q + r) (Nat.add_comm r q)
    rw [← hrel_id, modPCrossOmegaEquiv_e1FunEquiv, modPTrivRel_cast_pullback_mk p T (Nat.add_comm r q) ⟨B.δ i b.1, hi⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
    refine congrArg (modPNormRelCohomologyMk p _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        modPCochainCast p (Δ[r + 1] ⊗ F) hN (modPNormCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) =
          modPCochainCast p (Δ[r] ⊗ F) hN (modPCochainMap p ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap pMap (B.δ i b.1)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
      rintro _ rfl w; simp only [modPCochainCast_refl]
      change α.1.1 ((faceIso.hom.app (op ⦋r + q⦌) w).1.1) = α.1.1 ((((T.triv (B.δ i b.1)).hom ≫ (T.triv (B.δ i b.1)).inv).app (op ⦋r + q⦌) (faceIso.hom.app (op ⦋r + q⦌) w)).1.1)
      rw [(T.triv (B.δ i b.1)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ
  · rw [dif_neg hi, map_zero]
    have hdeg : B.δ i b.1 ∈ B.degenerate r := by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hi
    rcases hdeg with ⟨m, hm, φ, τ, hτ⟩
    have h0 : modPNormCochainMap p (faceProd r i F) (q + r) η = 0 := Subtype.ext <| funext fun z =>
      (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
          modPCochainCast p (Δ[r + 1] ⊗ F) hN η0.1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by
        rintro _ rfl w; rw [modPCochainCast_refl]; have hw2 := (faceIso.hom.app (op ⦋r + q⦌) w).2
        change pMap.app (op ⦋r + q⦌) (((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1).app (op ⦋r + q⦌) ((faceProd r i F).app (op ⦋r + q⦌) w)) =
          B.map (SSet.stdSimplex.objEquiv.{0} w.1).op (B.δ i b.1) at hw2
        exact α.2.1 _ ⟨m, hm, SSet.stdSimplex.objEquiv.{0} w.1 ≫ φ, τ, by rw [hw2, ← hτ, op_comp, B.map_comp]; rfl⟩) (q + r) (Nat.add_comm r q) z
    rw [show (⟨⟨_, hbd⟩, hcoc⟩ : modPNormRelCocycles p _ _ (q + r)) = 0 from Subtype.ext (Subtype.ext h0), map_zero]

/-- **Signed `d_1` formula under trivial mod-`p` monodromy:** on `E_1^{r, q}`, `d_1` equals
`(-1)^q` times the signed simplicial coboundary on `B`. -/
theorem modPE1FunEquiv_d1 {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (r q : ℕ) (hT : HasTrivialModPMonodromyAt p T q) (x : (modPSerreDGA p pMap).E 1 r q) (b : B.nonDegenerate (r + 1)) :
    modPE1FunEquiv p T (r + 1) q ((modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q) x) b =
      (-1 : ZMod p) ^ q • ∑ i : Fin (r + 2), (-1 : ZMod p) ^ i.val •
        if hi : B.δ i b.1 ∈ B.nonDegenerate r then modPE1FunEquiv p T r q x ⟨B.δ i b.1, hi⟩ else 0 := by
  refine Quotient.inductionOn' x fun α => ?_
  let η0 : ModPNormCochain p (Δ[r + 1] ⊗ F) (r + q) := modPNormCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + q) α.1
  let η : ModPNormCochain p (Δ[r + 1] ⊗ F) (q + r) := ⟨modPCochainCast p (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1, modPCochainCast_mem_norm p _ (Nat.add_comm r q) η0.2⟩
  let u : Fin (r + 2) → ModPNormCohomology p F q := fun i =>
    if hi : B.δ i b.1 ∈ B.nonDegenerate r then modPE1FunEquiv p T r q ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩ else 0
  choose hbd hcoc hface using fun i => pD1_face_coh p T r q hT α b i
  choose ci hci using fun i => Quotient.exists_rep (u i)
  let ξ : ModPNormCochain p (Δ[r + 1] ⊗ F) (q + r) := ∑ i : Fin (r + 2), (modPRelCrossCochain p (SSet.horn (r + 1) i) F (ci i).1 (modPOmegaFace p r i)).1
  have hface_diff : ∀ j : Fin (r + 2), ∃ β : ModPNormCochain p (Δ[r + 1] ⊗ F) (q + r),
      (∀ i : Fin (r + 2), modPNormCochainMap p (faceProd r i F) (q + r) β = if i = j then modPNormCochainMap p (faceProd r j F) (q + r) (η - ξ) else 0) ∧
      modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r) β = 0 := fun j => by
    have hξj : (modPRelCrossCochain p (SSet.boundary r) F (ci j).1 (modPOmegaCochain p r)).1 = modPNormCochainMap p (faceProd r j F) (q + r) ξ := by
      rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by rw [pFaceProd_pullback_omegaFace, if_neg hij]) (fun h => absurd (Finset.mem_univ j) h),
        pFaceProd_pullback_omegaFace, if_pos rfl]
    have hcj_coc : modPNormRelCoboundary p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r)
        (modPRelCrossCochain p (SSet.boundary r) F (ci j).1 (modPOmegaCochain p r)) = 0 := Subtype.ext <| Subtype.ext <| by
      change modPCoboundary p (Δ[r] ⊗ F) (q + r)
        (modPCochainCup p (Δ[r] ⊗ F) (modPCochainMap p (snd Δ[r] F) q (ci j).1.1) (modPCochainMap p (fst Δ[r] F) r (modPOmegaCochain p r).1.1)) = 0
      rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary,
        show modPCoboundary p Δ[r] r (modPOmegaCochain p r).1.1 = 0 from congrArg (fun z => z.1.1) (modPOmegaCochain_cocycle p r),
        show modPCoboundary p F q (ci j).1.1 = 0 from congrArg Subtype.val (ci j).2]; simp
    exact pD1_face_diff j η ξ ⟨⟨modPNormCochainMap p (faceProd r j F) (q + r) η, hbd j⟩, hcoc j⟩
      ⟨modPRelCrossCochain p (SSet.boundary r) F (ci j).1 (modPOmegaCochain p r), hcj_coc⟩ rfl hξj ((hface j).trans (congrArg (modPCrossOmegaEquiv p r q F) (hci j).symm))
  choose βf hβface hdβ using hface_diff
  let μ : ModPNormCochain p (Δ[r + 1] ⊗ F) (q + r) := η - ξ - ∑ j : Fin (r + 2), βf j
  have hμ_bd : μ ∈ ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.boundary (r + 1)) F) (q + r) := fun y hy => by
    change y.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋q + r⦌) at hy
    rw [SSet.mem_boundary_iff_notMem_range] at hy; rcases hy with ⟨i, hi⟩; have hne : ∀ k, y.1 k ≠ i := fun k hk => hi ⟨k, hk⟩
    rw [← (Prod.ext (simplexPredMap_δ y.1 i hne) rfl : (faceProd r i F).app (op ⦋q + r⦌) (simplexPredMap y.1 i hne, y.2) = y)]
    have hμi : modPNormCochainMap p (faceProd r i F) (q + r) μ = 0 := by
      simp only [μ, map_sub, map_sum, hβface]
      rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, sub_self]
    exact congrFun (congrArg Subtype.val hμi) _
  let cSum : modPNormCocycles p F q := (-1 : ZMod p) ^ q • ∑ i : Fin (r + 2), (-1 : ZMod p) ^ i.val • ci i
  have hdξ : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) ξ.1 =
      (modPRelCrossCochain p (SSet.boundary (r + 1)) F cSum.1 (modPOmegaCochain p (r + 1))).1.1 := by
    rw [show ξ.1 = ∑ i : Fin (r + 2), (modPRelCrossCochain p (SSet.horn (r + 1) i) F (ci i).1 (modPOmegaFace p r i)).1.1 by simp [ξ], map_sum]
    have hterm : ∀ i : Fin (r + 2), modPCoboundary p (Δ[r + 1] ⊗ F) (q + r)
        (modPRelCrossCochain p (SSet.horn (r + 1) i) F (ci i).1 (modPOmegaFace p r i)).1.1 =
          ((-1 : ZMod p) ^ q * (-1 : ZMod p) ^ i.val) • (modPRelCrossCochain p (SSet.boundary (r + 1)) F (ci i).1 (modPOmegaCochain p (r + 1))).1.1 := fun i => by
      show modPCoboundary p (Δ[r + 1] ⊗ F) (q + r)
          (modPCochainCup p (Δ[r + 1] ⊗ F) (modPCochainMap p (snd Δ[r + 1] F) q (ci i).1.1) (modPCochainMap p (fst Δ[r + 1] F) r (modPOmegaFace p r i).1.1)) = _
      rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary,
        modPCoboundary_omegaFace p r i, show modPCoboundary p F q (ci i).1.1 = 0 from congrArg Subtype.val (ci i).2]
      simp [modPRelCrossCochain, modPNormCup, mul_smul]; rfl
    simp only [hterm]; funext σ; rw [Finset.sum_apply]
    have hcs : cSum.1.1 (F.map (frontFace q (r + 1)).op σ.2) =
        (-1 : ZMod p) ^ q * ∑ i : Fin (r + 2), (-1 : ZMod p) ^ i.val * (ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) := by
      simp [cSum, Finset.sum_apply]
    change ∑ i : Fin (r + 2), ((-1 : ZMod p) ^ q * (-1 : ZMod p) ^ i.val) *
        ((ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) * (modPOmegaCochain p (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1)) =
      cSum.1.1 (F.map (frontFace q (r + 1)).op σ.2) * (modPOmegaCochain p (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1)
    rw [hcs, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_assoc, mul_assoc]
  have hdμ : (modPNormRelCoboundary p _ _ (q + r) ⟨μ, hμ_bd⟩).1.1 =
      modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) η.1 - (modPRelCrossCochain p (SSet.boundary (r + 1)) F cSum.1 (modPOmegaCochain p (r + 1))).1.1 := by
    change modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) (η.1 - ξ.1 - (∑ j : Fin (r + 2), βf j).1) = _
    rw [map_sub, map_sub, hdξ]
    have hsum0 : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j).1 = 0 := by
      change (modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j)).1 = 0
      rw [map_sum, Finset.sum_eq_zero (fun j _ => hdβ j)]; rfl
    rw [hsum0, sub_zero]
  have hηd_bd : modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r) η ∈ ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)) := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r + 1] ⊗ F) _⦋N + 1⦌),
        w.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋N + 1⦌) → modPCoboundary p (Δ[r + 1] ⊗ F) N (modPCochainCast p (Δ[r + 1] ⊗ F) hN η0.1) w = 0 by
      rintro _ rfl w hw; rw [modPCochainCast_refl]
      change (modPCoboundary p (Δ[r + 1] ⊗ F) (r + q) (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + q) α.1.1)) w = 0
      rw [← modPCochainMap_coboundary]; rcases boundary_factors_lt hw with ⟨m, hm, φ, ι, hφ⟩
      have hw2 := ((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).2; rw [triv_inv_fst T b.1] at hw2
      exact α.2.2 _ ⟨m, hm, φ, B.map ι.op b.1, by change pMap.app (op ⦋r + q + 1⦌) (((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).1.1) = _; rw [hw2, ← hφ, op_comp, B.map_comp]; rfl⟩)
      (q + r) (Nat.add_comm r q) σ hσ
  apply (modPCrossOmegaEquiv p (r + 1) q F).injective
  have hd_mk : (modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q) ((modPSerreDGA p pMap).pageMk 1 r (r + q) α) =
      (modPSerreDGA p pMap).pageMk 1 (r + 1) (r + 1 + q)
        ⟨(modPSerreDGA p pMap).castA (by omega : r + q + 1 = r + 1 + q) ((modPSerreDGA p pMap).d (r + q) α.1),
          (modPSerreDGA p pMap).castA_mem_Z (by omega) ((modPSerreDGA p pMap).d_mem_Z α.2)⟩ := by
    change (modPSerreDGA p pMap).pageCast 1 rfl (by omega) ((modPSerreDGA p pMap).diff 1 r (r + q) ((modPSerreDGA p pMap).pageMk 1 r (r + q) α)) = _
    rw [(modPSerreDGA p pMap).diff_mk, (modPSerreDGA p pMap).pageCast_mk]; rfl
  have hηd_eq : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) η.1 =
      modPCochainCast p (Δ[r + 1] ⊗ F) (Nat.add_comm (r + 1) q)
        (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) (r + 1 + q)
          ((modPSerreDGA p pMap).castA (by omega : r + q + 1 = r + 1 + q) ((modPSerreDGA p pMap).d (r + q) α.1)).1) := by
    have hstep : ∀ (A1 A2 : ℕ) (e1 : r + q + 1 = A1) (e2 : A1 = A2) (e3 : r + q = A2 - 1) (hA : A2 = (A2 - 1) + 1),
        modPCoboundary p (Δ[r + 1] ⊗ F) (A2 - 1) (modPCochainCast p (Δ[r + 1] ⊗ F) e3 η0.1) =
          modPCochainCast p (Δ[r + 1] ⊗ F) hA (modPCochainCast p (Δ[r + 1] ⊗ F) e2
            (modPCochainMap p ((T.triv b.1).inv ≫ simplexPullbackMap pMap b.1) A1
              ((modPSerreDGA p pMap).castA e1 ((modPSerreDGA p pMap).d (r + q) α.1)).1)) := by
      rintro _ _ rfl rfl e3 hA; have : e3 = rfl := rfl; have : hA = rfl := rfl
      simp only [modPCochainCast_refl]; exact (modPCochainMap_coboundary p _ _ _).symm
    simpa [modPCochainCast_refl] using hstep (r + 1 + q) (q + (r + 1)) (by omega) (Nat.add_comm (r + 1) q) (Nat.add_comm r q) rfl
  have hlhs : modPCrossOmegaEquiv p (r + 1) q F (modPE1FunEquiv p T (r + 1) q ((modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q) ((modPSerreDGA p pMap).pageMk 1 r (r + q) α)) b) =
      modPNormRelCohomologyMk p _ _ (q + (r + 1)) ⟨⟨modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r) η, hηd_bd⟩, Subtype.ext (modPNormCoboundary_comp p _ (q + r) η)⟩ := by
    rw [modPCrossOmegaEquiv_e1FunEquiv, hd_mk]; exact modPTrivRel_cast_pullback_mk p T (Nat.add_comm (r + 1) q) b _ _ hηd_eq
  have hrhs : (-1 : ZMod p) ^ q • ∑ i : Fin (r + 2), (-1 : ZMod p) ^ i.val • u i = modPNormCohomologyMk p F q cSum := by
    simp only [cSum, map_smul, map_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => (-1 : ZMod p) ^ i.val • v) (hci i).symm
  have hmid : modPNormRelCohomologyMk p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1))
      ⟨⟨modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r) η, hηd_bd⟩, Subtype.ext (modPNormCoboundary_comp p _ (q + r) η)⟩ =
      modPCrossOmegaEquiv p (r + 1) q F (modPNormCohomologyMk p F q cSum) :=
    (Submodule.Quotient.eq (modPNormRelCoboundaries p _ _ (q + r + 1))).mpr ⟨⟨μ, hμ_bd⟩, Subtype.ext <| Subtype.ext <| Subtype.ext hdμ⟩
  change modPCrossOmegaEquiv p (r + 1) q F (modPE1FunEquiv p T (r + 1) q ((modPSerreDGA p pMap).dPage 1 r q (Nat.le_add_left 1 q)
      ((modPSerreDGA p pMap).pageMk 1 r (r + q) α)) b) = modPCrossOmegaEquiv p (r + 1) q F ((-1 : ZMod p) ^ q • ∑ i, (-1 : ZMod p) ^ i.val • u i)
  exact hlhs.trans (hmid.trans (congrArg (modPCrossOmegaEquiv p (r + 1) q F) hrhs.symm))

/-- Non-vacuous sanity check: `modPSerreDGACohomologyEquiv` on the identity map `𝟙 Δ[0]`. -/
def modPSerreCore_sanity : (modPSerreDGA 3 (𝟙 Δ[0])).Cohomology 0 ≃ₗ[ZMod 3] ModPCohomology 3 Δ[0] 0 :=
  modPSerreDGACohomologyEquiv 3 (𝟙 Δ[0]) 0

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
