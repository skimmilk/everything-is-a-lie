/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMPathSerre
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreMul

/-!
# Trivial Monodromy on the `E_1` Page of the Simplicial Serre Spectral Sequence

Generalizes `e1FunEquiv_d1` and `e1FunEquiv_mul` from fibers with `finrank H^q(F; 𝔽₂) ≤ 1` to
arbitrary fibers with trivial mod-2 monodromy (`HasTrivialMonodromyAt T q`):

1. `HasTrivialMonodromyAt T q`: every simplex-transition automorphism
   `(mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))` on `(Δ[r] ⊗ F, ∂Δ[r] ⊗ F)` acts as
   the identity on `NormRelCohomology (Δ[r] ⊗ F) (∂Δ[r] ⊗ F) (q + r)`.
2. Instances:
   - `hasTrivialMonodromyAt_of_finrank_le_one` (recovering the rank-`≤ 1` case),
   - `hasTrivialMonodromyAt_emPathFibration` (all path-loop fibrations `W K(G, n) ⟶ K(G, n + 1)`
     for every abelian group `G` and every `n ≥ 1`),
   - `prodTrivialFibration` and `hasTrivialMonodromyAt_prod` (trivial product fibrations
     `fst : B ⊗ F ⟶ B`).
3. `e1FunEquiv_d1_of_trivialMonodromy` and `e1FunEquiv_mul_of_trivialMonodromy`: full `d_1` and
   multiplicative `E_1` formulas for arbitrary trivial-monodromy fibers.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. Trivial Monodromy Predicate and Key Instances -/

/-- A `SimplexTrivialFibration` has trivial mod-2 monodromy in fiber degree `q` if every
simplex-transition automorphism `(mapPullbackIso T b ι) ≪≫ T.triv (B.map ι.op b)` induces
the identity on `NormRelCohomology (Δ[r] ⊗ F) (∂Δ[r] ⊗ F) (q + r)`. -/
def HasTrivialMonodromyAt {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (q : ℕ) : Prop :=
  ∀ (r m : ℕ) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌),
    let ψIso := (mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))
    normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
      (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom
      (fun _ σ hσ => by
        change ((T.triv (B.map ι.op b)).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
        rw [triv_hom_fst]; exact hσ) (q + r) = LinearMap.id

/-- Any fiber with `finrank H^q(F; 𝔽₂) ≤ 1` automatically has trivial mod-2 monodromy at `q`. -/
theorem hasTrivialMonodromyAt_of_finrank_le_one {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (q : ℕ)
    [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1) :
    HasTrivialMonodromyAt T q := fun r m b ι => by
  let ψIso := (mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))
  let hψ1 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.hom.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun _ σ hσ => by
    change ((T.triv (B.map ι.op b)).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
    rw [triv_hom_fst]; exact hσ
  let hψ2 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.inv.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun _ σ hσ => by
    change ((T.triv (B.map ι.op b)).inv.app _ σ).1.2 ∈ (SSet.boundary r).obj _
    rw [triv_inv_fst]; exact hσ
  let eψRel : NormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) ≃ₗ[ZMod 2]
      NormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    LinearEquiv.ofLinearMap
      (normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
        (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom hψ1 (q + r))
      (normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
        (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.inv hψ2 (q + r))
      (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (normRelCohomologyMk _ _ (q + r)) <|
        Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
          change α.1.1.1 ((ψIso.hom ≫ ψIso.inv).app (op ⦋q + r⦌) σ) = α.1.1.1 σ; rw [ψIso.hom_inv_id]; rfl)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (normRelCohomologyMk _ _ (q + r)) <|
        Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
          change α.1.1.1 ((ψIso.inv ≫ ψIso.hom).app (op ⦋q + r⦌) σ) = α.1.1.1 σ; rw [ψIso.inv_hom_id]; rfl)
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := (crossOmegaEquiv r q F).surjective x
  exact (LinearEquiv.symm_apply_eq (crossOmegaEquiv r q F)).mp
    (unique_aut_of_finrank_le_one hF ((crossOmegaEquiv r q F).trans (eψRel.trans (crossOmegaEquiv r q F).symm)) v)

/-- Every Eilenberg–MacLane path-loop fibration `W K(G, n) ⟶ K(G, n + 1)` (`n ≥ 1`) has trivial
mod-2 monodromy in every fiber degree `q : ℕ`. -/
theorem hasTrivialMonodromyAt_emPathFibration (G : Type) [AddCommGroup G] (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    HasTrivialMonodromyAt (emPathTrivialFibration G n) q := fun _ _ b ι =>
  emPath_transition_relCohomology_id G n hn b ι (q + _)

/-- The trivial product fibration `fst : B ⊗ F ⟶ B` has trivial mod-2 monodromy in every degree `q`. -/
theorem hasTrivialMonodromyAt_prod (B F : SSet.{0}) (q : ℕ) :
    HasTrivialMonodromyAt (prodTrivialFibration B F) q := fun r m b ι => by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  rfl

/-! ### 2. `d_1` and Multiplicativity on `E_1` under Trivial Monodromy -/

private lemma d1_face_coh_pos_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ) (hT : HasTrivialMonodromyAt T q)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2))
    (hi : B.δ i b.1 ∈ B.nonDegenerate r)
    (hbd : normCochainMap (faceProd r i F) (q + r) ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈
      NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) :
    normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ =
      crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) := by
  let faceIso := facePullbackIso T b.1 i
  let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := faceIso.trans (T.triv (B.δ i b.1))
  let hψ1 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.hom.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun _ σ hσ => by
    change ((T.triv (B.δ i b.1)).hom.app _ (faceIso.hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
    rw [triv_hom_fst]; exact hσ
  have hrel_id : normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
      (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom hψ1 (q + r)
      (crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩)) =
      crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) := by
    have h := LinearMap.congr_fun (hT r (r + 1) b.1 (SimplexCategory.δ i))
      (crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩))
    exact h
  let cTriv : NormCochain (Δ[r] ⊗ F) (q + r) :=
    ⟨cochainCast (Δ[r] ⊗ F) (Nat.add_comm r q)
      (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1),
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩
  have hcTriv_bd : cTriv ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌),
        σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
        cochainCast (Δ[r] ⊗ F) hN
          (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) σ = 0 by
      rintro _ rfl σ hσ; rw [cochainCast_refl]
      exact pullback_mem_rel p (B.δ i b.1) α.2.1 _ (by
        change ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌)
        rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
  have hcTriv_coc : normRelCoboundary _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
    (show ∀ (N : ℕ) (hN : r + q = N), Mod2CapProduct.coboundary (Δ[r] ⊗ F) N
      (cochainCast _ hN (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1)) = 0 by
      rintro _ rfl; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
      funext σ; exact congrFun (congrArg (fun z => z.1.1) (e1Pullback_cocycle p ⟨B.δ i b.1, hi⟩ α))
        ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q + 1⦌) σ)) (q + r) (Nat.add_comm r q)
  rw [← hrel_id, crossOmegaEquiv_e1FunEquiv,
    trivRel_cast_pullback_mk T (Nat.add_comm r q) ⟨B.δ i b.1, hi⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
  refine congrArg (normRelCohomologyMk _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
      cochainCast (Δ[r + 1] ⊗ F) hN (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) =
        cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [cochainCast_refl]
    change α.1.1 ((faceIso.hom.app (op ⦋r + q⦌) w).1.1) =
      α.1.1 ((((T.triv (B.δ i b.1)).hom ≫ (T.triv (B.δ i b.1)).inv).app (op ⦋r + q⦌) (faceIso.hom.app (op ⦋r + q⦌) w)).1.1)
    rw [(T.triv (B.δ i b.1)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ

/-- **`d_1` formula under trivial monodromy:** for any `T` with `HasTrivialMonodromyAt T q`,
`d_1` on `E_1^{r, q}` agrees with the simplicial coboundary on `B` under `e1FunEquiv`. -/
theorem e1FunEquiv_d1_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r q : ℕ) (hT : HasTrivialMonodromyAt T q)
    (x : (serreDGA p).E 1 r q) (b : B.nonDegenerate (r + 1)) :
    e1FunEquiv T (r + 1) q ((serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x) b =
      ∑ i : Fin (r + 2), if hi : B.δ i b.1 ∈ B.nonDegenerate r then e1FunEquiv T r q x ⟨B.δ i b.1, hi⟩ else 0 := by
  refine Quotient.inductionOn' x fun α => ?_
  let η0 : NormCochain (Δ[r + 1] ⊗ F) (r + q) := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
  let η : NormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
  let u : Fin (r + 2) → NormCohomology F q := fun i =>
    if hi : B.δ i b.1 ∈ B.nonDegenerate r then e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩ else 0
  change e1FunEquiv T (r + 1) q ((serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((serreDGA p).pageMk 1 r (r + q) α)) b = ∑ i, u i
  choose hbd hcoc using fun i => d1_face_coh_bd T r q α b i
  choose ci hci using fun i => Quotient.exists_rep (u i)
  have hface_eq : ∀ i : Fin (r + 2), normRelCohomologyMk _ _ (q + r) ⟨⟨normCochainMap (faceProd r i F) (q + r) η, hbd i⟩, hcoc i⟩ =
      crossOmegaEquiv r q F (normCohomologyMk F q (ci i)) := fun i => by
    change _ = crossOmegaEquiv r q F ⟦ci i⟧; rw [hci i]; dsimp only [u]
    by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
    · rw [dif_pos hi]; exact d1_face_coh_pos_of_trivialMonodromy T r q hT α b i hi (hbd i) (hcoc i)
    · rw [dif_neg hi, map_zero]; exact d1_face_coh_neg T r q α b i hi (hbd i) (hcoc i)
  obtain ⟨μ, hdμ⟩ := d1_coboundary_homotopy η ci hbd hcoc hface_eq
  obtain ⟨hηd_bd, hlhs⟩ := d1_target_eq T r q α b
  apply (crossOmegaEquiv (r + 1) q F).injective
  have hsum_coc : normCoboundary F q (∑ i : Fin (r + 2), (ci i).1) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => show normCoboundary F q (ci i).1 = 0 from (ci i).2
  have hsum_u : ∑ i : Fin (r + 2), u i = normCohomologyMk F q ⟨∑ i, (ci i).1, hsum_coc⟩ := by
    rw [show (⟨∑ i, (ci i).1, hsum_coc⟩ : normCocycles F q) = ∑ i, ci i from Subtype.ext (by simp), map_sum]
    exact Finset.sum_congr rfl fun i _ => (hci i).symm
  have hmid : normRelCohomologyMk (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r + 1)
      ⟨⟨normCoboundary (Δ[r + 1] ⊗ F) (q + r) η, hηd_bd⟩, Subtype.ext (normCoboundary_normCoboundary _ (q + r) η)⟩ =
      crossOmegaEquiv (r + 1) q F (normCohomologyMk F q ⟨∑ i, (ci i).1, hsum_coc⟩) := by
    rw [crossOmegaEquiv_mk]; exact normRelCohomologyMk_eq_of_sub μ hdμ
  exact hlhs.trans (hmid.trans (congrArg (crossOmegaEquiv (r + 1) q F) hsum_u.symm))

private lemma mapProd_rel_coh_pos_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) {r m q : ℕ} (hT : HasTrivialMonodromyAt T q)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) (hnd : B.map ι.op b ∈ B.nonDegenerate r)
    (hbd : normCochainMap (mapProd ι F) (q + r) ⟨cochainCast (Δ[m] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈
      NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) :
    normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ =
      crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩) := by
  let mIso := mapPullbackIso T b ι
  let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := mIso.trans (T.triv (B.map ι.op b))
  let hψ1 : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      ψIso.hom.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun _ σ hσ => by
    change ((T.triv (B.map ι.op b)).hom.app _ (mIso.hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
    rw [triv_hom_fst]; exact hσ
  have hrel_id : normRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
      (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom hψ1 (q + r)
      (crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩)) =
      crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, hnd⟩) :=
    LinearMap.congr_fun (hT r m b ι) _
  let cTriv : NormCochain (Δ[r] ⊗ F) (q + r) :=
    ⟨cochainCast (Δ[r] ⊗ F) (Nat.add_comm r q)
      (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1),
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩
  have hcTriv_bd : cTriv ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌),
        σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
        cochainCast (Δ[r] ⊗ F) hN
          (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1) σ = 0 by
      rintro _ rfl σ hσ; rw [cochainCast_refl]
      exact pullback_mem_rel p (B.map ι.op b) α.2.1 _ (by
        change ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌)
        rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
  have hcTriv_coc : normRelCoboundary _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
    (show ∀ (N : ℕ) (hN : r + q = N), Mod2CapProduct.coboundary (Δ[r] ⊗ F) N
      (cochainCast _ hN (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1)) = 0 by
      rintro _ rfl; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
      funext σ; change (Mod2CapProduct.coboundary E (r + q) α.1.1) (((T.triv (B.map ι.op b)).inv.app _ σ).1.1) = 0
      exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} σ.1, B.map ι.op b, by
        have := ((T.triv (B.map ι.op b)).inv.app (op ⦋r + q + 1⦌) σ).2; rwa [triv_inv_fst] at this⟩) (q + r) (Nat.add_comm r q)
  rw [← hrel_id, crossOmegaEquiv_e1FunEquiv,
    trivRel_cast_pullback_mk T (Nat.add_comm r q) ⟨B.map ι.op b, hnd⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
  refine congrArg (normRelCohomologyMk _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
      cochainCast (Δ[m] ⊗ F) hN (normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1).1 ((mapProd ι F).app (op ⦋N⦌) w) =
        cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.map ι.op b)).inv ≫ simplexPullbackMap p (B.map ι.op b)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [cochainCast_refl]
    change α.1.1 ((mIso.hom.app (op ⦋r + q⦌) w).1.1) =
      α.1.1 ((((T.triv (B.map ι.op b)).hom ≫ (T.triv (B.map ι.op b)).inv).app (op ⦋r + q⦌) (mIso.hom.app (op ⦋r + q⦌) w)).1.1)
    rw [(T.triv (B.map ι.op b)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ

private lemma mapProd_rel_coh_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) {r m q : ℕ} (hT : HasTrivialMonodromyAt T q)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    let η0 : NormCochain (Δ[m] ⊗ F) (r + q) := normCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (r + q) α.1
    let η : NormCochain (Δ[m] ⊗ F) (q + r) := ⟨cochainCast _ (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : normCochainMap (mapProd ι F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
      (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0),
      normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = crossOmegaEquiv r q F
        (if h : B.map ι.op b ∈ B.nonDegenerate r then e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.map ι.op b, h⟩ else 0) := by
  obtain ⟨hbd, hcoc⟩ := mapProd_rel_coh_bd T α b ι; refine ⟨hbd, hcoc, ?_⟩
  by_cases hnd : B.map ι.op b ∈ B.nonDegenerate r
  · rw [dif_pos hnd]; exact mapProd_rel_coh_pos_of_trivialMonodromy T hT α b ι hnd hbd hcoc
  · rw [dif_neg hnd, map_zero]; exact mapProd_rel_coh_neg T α b ι hnd hbd hcoc

/-- **Multiplicativity of `e1FunEquiv` under trivial monodromy:** for any `T` with
`HasTrivialMonodromyAt T q₁` and `HasTrivialMonodromyAt T q₂`, the `E_1` product equals the
Alexander–Whitney base cup product tensored with `normCohomologyCup F`. -/
theorem e1FunEquiv_mul_of_trivialMonodromy {E B F : SSet.{0}} {p : E ⟶ B}
    (T : SimplexTrivialFibration p F) (r₁ q₁ r₂ q₂ : ℕ)
    (hT₁ : HasTrivialMonodromyAt T q₁) (hT₂ : HasTrivialMonodromyAt T q₂)
    (x₁ : (serreDGA p).E 1 r₁ q₁) (x₂ : (serreDGA p).E 1 r₂ q₂) (b : B.nonDegenerate (r₁ + r₂)) :
    e1FunEquiv T (r₁ + r₂) (q₁ + q₂) ((serreDGA p).eMul 1 x₁ x₂) b =
      if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
        if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then
          normCohomologyCup F (e1FunEquiv T r₁ q₁ x₁ ⟨_, h₁⟩) (e1FunEquiv T r₂ q₂ x₂ ⟨_, h₂⟩)
        else 0
      else 0 := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  let v₁ := if h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ then
    e1FunEquiv T r₁ q₁ ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ⟨_, h₁⟩ else 0
  let v₂ := if h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ then
    e1FunEquiv T r₂ q₂ ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂) ⟨_, h₂⟩ else 0
  change e1FunEquiv T (r₁ + r₂) (q₁ + q₂) ((serreDGA p).eMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁)
    ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂)) b = _
  let X := Δ[r₁ + r₂] ⊗ F
  let η₁0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₁ + q₁) α₁.1
  let η₂0 := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r₂ + q₂) α₂.1
  let η₁ : NormCochain X (q₁ + r₁) := ⟨cochainCast X (Nat.add_comm r₁ q₁) η₁0.1, cochainCast_mem_norm X _ η₁0.2⟩
  let η₂ : NormCochain X (q₂ + r₂) := ⟨cochainCast X (Nat.add_comm r₂ q₂) η₂0.1, cochainCast_mem_norm X _ η₂0.2⟩
  obtain ⟨hbd₁, hcoc₁, hrel₁⟩ := mapProd_rel_coh_of_trivialMonodromy T hT₁ α₁ b.1 (frontFace r₁ r₂)
  obtain ⟨hbd₂, hcoc₂, hrel₂⟩ := mapProd_rel_coh_of_trivialMonodromy T hT₂ α₂ b.1 (backFace r₁ r₂)
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep v₁; obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep v₂
  obtain ⟨hbdW, hcocW, hcup_eq⟩ := cup_rel_homotopy
    ⟨normCochainMap (mapProd (frontFace r₁ r₂) F) (q₁ + r₁) η₁, hbd₁⟩
    ⟨normCochainMap (mapProd (backFace r₁ r₂) F) (q₂ + r₂) η₂, hbd₂⟩ c₁ c₂ hcoc₁ hcoc₂
    (hrel₁.trans (congrArg (crossOmegaEquiv r₁ q₁ F) hc₁.symm))
    (hrel₂.trans (congrArg (crossOmegaEquiv r₂ q₂ F) hc₂.symm))
  have hmul_mk : (serreDGA p).eMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂) =
      (serreDGA p).pageMk 1 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
        ⟨(serreDGA p).castA (by omega : (r₁ + q₁) + (r₂ + q₂) = (r₁ + r₂) + (q₁ + q₂)) ((serreDGA p).mul α₁.1 α₂.1),
          (serreDGA p).castA_mem_Z (by omega) ((serreDGA p).mul_mem_Z α₁.2 α₂.2)⟩ := by
    change (serreDGA p).pageCast 1 rfl (by omega) ((serreDGA p).pageMul 1 ((serreDGA p).pageMk 1 r₁ (r₁ + q₁) α₁) ((serreDGA p).pageMk 1 r₂ (r₂ + q₂) α₂)) = _
    rw [(serreDGA p).pageMul_mk, (serreDGA p).pageCast_mk]
  apply (crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F).injective
  have hlhs := (crossOmegaEquiv_e1FunEquiv T (r₁ + r₂) (q₁ + q₂) _ b).trans <|
    (congrArg (fun u => (trivRelCohomologyEquiv T b.1 _).symm (normRelCohomologyCast _ _ _ (e1PullbackEquiv p (r₁ + r₂) _ u b))) hmul_mk).trans <|
      trivRel_cast_pullback_mk T (Nat.add_comm (r₁ + r₂) (q₁ + q₂)) b _ ⟨⟨_, hbdW⟩, hcocW⟩ (e1_mul_val_eq T α₁ α₂ b hbd₁ hbd₂)
  refine hlhs.trans (hcup_eq.trans (congrArg (crossOmegaEquiv (r₁ + r₂) (q₁ + q₂) F) ?_))
  change normCohomologyCup F ⟦c₁⟧ ⟦c₂⟧ = _; rw [hc₁, hc₂]; dsimp only [v₁, v₂]
  by_cases h₁ : B.map (frontFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₁ <;>
    by_cases h₂ : B.map (backFace r₁ r₂).op b.1 ∈ B.nonDegenerate r₂ <;> simp [h₁, h₂]; rfl

/-- Concrete non-vacuous sanity check: `emPathTrivialFibration (ZMod 2) 2` has trivial mod-2
monodromy in fiber degree `2` (where `K(ℤ/2, 2)` is nontrivial). -/
theorem trivialMonodromy_emPath_sanity :
    HasTrivialMonodromyAt (emPathTrivialFibration (ZMod 2) 2) 2 ∧
    HasTrivialMonodromyAt (prodTrivialFibration (simplicialEM (ZMod 2) 1) (simplicialEM (ZMod 2) 1)) 1 :=
  ⟨hasTrivialMonodromyAt_emPathFibration (ZMod 2) 2 (by omega) 2,
   hasTrivialMonodromyAt_prod _ _ 1⟩

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
