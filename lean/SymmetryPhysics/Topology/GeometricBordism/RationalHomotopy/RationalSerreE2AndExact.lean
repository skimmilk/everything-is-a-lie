/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Pi
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalRelKunneth

/-!
# Rational Serre `E_1`/`E_2` Pages, Signed `d_1`, and Edge Products

Develops the rational `E_1` and `E_2` pages of `ratSerreDGA p` for any `SimplexTrivialFibration p F`
with trivial rational monodromy (`HasRatTrivialMonodromyAt T q`):

1. **Trivial rational monodromy (`HasRatTrivialMonodromyAt`, `hasRatTrivialMonodromyAt_emPathFibration`,
   `hasRatTrivialMonodromyAt_prod`)** and functional `E_1` equivalence (`ratE1FunEquiv`).
2. **Signed `d_1` formula (`ratE1FunEquiv_d1`):** under `ratE1FunEquiv`, `d_1` on `E_1^{r, q}` is
   `(-1)^q` times the rational simplicial coboundary on `B`.
3. **`E_2` identification (`ratSerreE2_subsingleton`, `ratSerreE2Equiv`, `ratBaseClassEr`):**
   identifies `E_2^{r, q} ≃ₗ[ℚ] H_N^r(B; ℚ)` whenever `H_N^q(F; ℚ) ≃ₗ[ℚ] ℚ` with trivial monodromy.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerre

/-! ### 1. Trivial Rational Monodromy and Functional `E_1` Identification -/

/-- Trivial rational monodromy in fiber degree `q` for a `SimplexTrivialFibration p F`. -/
def HasRatTrivialMonodromyAt {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (q : ℕ) : Prop :=
  ∀ (r m : ℕ) (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌),
    let ψIso := (mapPullbackIso T b ι).trans (T.triv (B.map ι.op b))
    ratNormRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
      (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom
      (fun _ σ hσ => by
        change ((T.triv (B.map ι.op b)).hom.app _ ((mapPullbackIso T b ι).hom.app _ σ)).1 ∈ (SSet.boundary r).obj _
        rw [triv_hom_fst]; exact hσ) (q + r) = LinearMap.id

/-- Every Eilenberg–MacLane path-loop fibration `W K(G, n) ⟶ K(G, n + 1)` (`n ≥ 1`) has trivial rational monodromy. -/
theorem hasRatTrivialMonodromyAt_emPathFibration (G : Type) [AddCommGroup G] (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    HasRatTrivialMonodromyAt (emPathTrivialFibration G n) q := fun _ _ b ι =>
  emPath_transition_ratRelCohomology_id G n hn b ι (q + _)

/-- Every trivial product fibration `fst : B ⊗ F ⟶ B` has trivial rational monodromy. -/
theorem hasRatTrivialMonodromyAt_prod (B F : SSet.{0}) (q : ℕ) :
    HasRatTrivialMonodromyAt (prodTrivialFibration B F) q := fun _ _ _ _ =>
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

private def ratRelCohomologyIso {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (e : S₁ ≅ S₂)
    (h1 : ∀ m (σ : S₁ _⦋m⦌), σ ∈ A₁.obj (op ⦋m⦌) → e.hom.app (op ⦋m⦌) σ ∈ A₂.obj (op ⦋m⦌))
    (h2 : ∀ m (σ : S₂ _⦋m⦌), σ ∈ A₂.obj (op ⦋m⦌) → e.inv.app (op ⦋m⦌) σ ∈ A₁.obj (op ⦋m⦌)) (n : ℕ) :
    RatNormRelCohomology S₂ A₂ n ≃ₗ[ℚ] RatNormRelCohomology S₁ A₁ n :=
  LinearEquiv.ofLinearMap (ratNormRelCohomologyMap e.hom h1 n) (ratNormRelCohomologyMap e.inv h2 n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (ratNormRelCohomologyMk _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change α.1.1.1 ((e.hom ≫ e.inv).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.hom_inv_id]; rfl)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (ratNormRelCohomologyMk _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change α.1.1.1 ((e.inv ≫ e.hom).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.inv_hom_id]; rfl)

/-- Rational relative cohomology equivalence induced by `T.triv b : simplexPullback p b ≅ Δ[r] ⊗ F`. -/
def ratTrivRelCohomologyEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) {r : ℕ} (b : B _⦋r⦌) (n : ℕ) :
    RatNormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n ≃ₗ[ℚ]
      RatNormRelCohomology (simplexPullback p b) (pullbackBoundary p b) n :=
  ratRelCohomologyIso (T.triv b)
    (fun m σ hσ => by change ((T.triv b).hom.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_hom_fst]; exact hσ)
    (fun m σ hσ => by change ((T.triv b).inv.app (op ⦋m⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_inv_fst]; exact hσ) n

lemma ratTrivRel_cast_pullback_mk {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m n : ℕ} (h : m = n) (b : B.nonDegenerate r) (α : (ratSerreDGA p).Z 1 r m)
    (c : ratNormRelCocycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n)
    (hc : c.1.1.1 = ratCochainCast (Δ[r] ⊗ F) h (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) m α.1.1)) :
    (ratTrivRelCohomologyEquiv T b.1 n).symm (ratNormRelCohomologyCast _ _ h (ratE1PullbackEquiv p r m ((ratSerreDGA p).pageMk 1 r m α) b)) =
      ratNormRelCohomologyMk _ _ n c := by
  subst h; rw [ratCochainCast_refl] at hc
  exact congrArg (ratNormRelCohomologyMk _ _ m) (Subtype.ext <| Subtype.ext <| Subtype.ext hc.symm)

/-- Functional rational `E_1` identification `E_1^{r, q} ≃ₗ[ℚ] (B.nonDegenerate r → H_N^q(F; ℚ))`. -/
def ratE1FunEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ) :
    (ratSerreDGA p).E 1 r q ≃ₗ[ℚ] (B.nonDegenerate r → RatNormCohomology F q) :=
  (ratE1PullbackEquiv p r (r + q)).trans <| LinearEquiv.piCongrRight fun b =>
    (ratNormRelCohomologyCast _ _ (Nat.add_comm r q)).trans <| (ratTrivRelCohomologyEquiv T b.1 (q + r)).symm.trans (ratCrossOmegaEquiv r q F).symm

lemma ratCrossOmegaEquiv_e1FunEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (x : (ratSerreDGA p).E 1 r q) (b : B.nonDegenerate r) :
    ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q x b) =
      (ratTrivRelCohomologyEquiv T b.1 (q + r)).symm (ratNormRelCohomologyCast _ _ (Nat.add_comm r q) (ratE1PullbackEquiv p r (r + q) x b)) :=
  (ratCrossOmegaEquiv r q F).apply_symm_apply _

/-! ### 2. Signed `d_1` Formula Under Trivial Rational Monodromy -/

private lemma ratFaceProd_zero_ext (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) {n : ℕ}
    (β : RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n) :
    ∃ βExt : RatNormCochain (Δ[r + 1] ⊗ F) n, ratNormCochainMap (faceProd r j F) n βExt = β.1 ∧
      ∀ (i : Fin (r + 2)), i ≠ j → ratNormCochainMap (faceProd r i F) n βExt = 0 := by
  let f : RatCochain (Δ[r + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[r] ⊗ F) _⦋n⦌, (faceProd r j F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_j : ∀ x, f ((faceProd r j F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x', (faceProd r j F).app (op ⦋n⦌) x' = (faceProd r j F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, faceProd_inj r j F n hx.choose_spec]
  have hf_norm : f ∈ RatNormCochain (Δ[r + 1] ⊗ F) n := fun y hydeg => by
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

private lemma ratD1_face_diff {r n : ℕ} {F : SSet.{0}} (j : Fin (r + 2)) (η ξ : RatNormCochain (Δ[r + 1] ⊗ F) n)
    (c₁ c₂ : ratNormRelCocycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n)
    (hc₁ : c₁.1.1 = ratNormCochainMap (faceProd r j F) n η) (hc₂ : c₂.1.1 = ratNormCochainMap (faceProd r j F) n ξ)
    (heq : ratNormRelCohomologyMk _ _ n c₁ = ratNormRelCohomologyMk _ _ n c₂) :
    ∃ β : RatNormCochain (Δ[r + 1] ⊗ F) n,
      (∀ i : Fin (r + 2), ratNormCochainMap (faceProd r i F) n β = if i = j then ratNormCochainMap (faceProd r j F) n (η - ξ) else 0) ∧
      ratNormCoboundary (Δ[r + 1] ⊗ F) n β = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [ratNormRelCoboundaries, Submodule.mem_bot] at hdiff; refine ⟨0, fun i => ?_, map_zero _⟩; rw [map_zero]; split_ifs with hij
    · subst hij; rw [map_sub, ← hc₁, ← hc₂]; exact (congrArg (fun z => z.1.1) hdiff).symm
    · rfl
  | succ m =>
    rcases hdiff with ⟨γ, hγ⟩; rcases ratFaceProd_zero_ext r j F γ with ⟨γExt, hγj, hγne⟩
    refine ⟨ratNormCoboundary (Δ[r + 1] ⊗ F) m γExt, fun i => ?_, ratNormCoboundary_sq _ m γExt⟩
    rw [ratNormCochainMap_coboundary]; split_ifs with hij
    · subst hij; rw [hγj, map_sub, ← hc₁, ← hc₂]; exact congrArg (fun z => z.1.1) hγ
    · rw [hγne i hij, map_zero]

private lemma ratD1_face_coh_bd {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (ratSerreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) :
    let η0 := ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
    let η : RatNormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨ratCochainCast _ (Nat.add_comm r q) η0.1, ratCochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : ratNormCochainMap (faceProd r i F) (q + r) η ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r)),
      ratNormRelCoboundary _ _ (q + r) ⟨ratNormCochainMap (faceProd r i F) (q + r) η, hbd⟩ = 0 := by
  intro η0 η; let faceIso := facePullbackIso T b.1 i
  have hbd : ratNormCochainMap (faceProd r i F) (q + r) η ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) := fun z hz => by
    rcases boundary_factors_lt hz with ⟨m, hm, φ, ι, hφ⟩; have h2 := (faceIso.hom.app (op ⦋q + r⦌) z).2
    change p.app (op ⦋q + r⦌) ((faceIso.hom.app (op ⦋q + r⦌) z).1.1) = B.map (SSet.stdSimplex.objEquiv.{0} z.1).op (B.δ i b.1) at h2
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), BaseDegLT B r N (p.app (op ⦋N⦌) ((faceIso.hom.app (op ⦋N⦌) w).1.1)) →
      ratCochainCast (Δ[r + 1] ⊗ F) hN η0.1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by rintro _ rfl w hw; rw [ratCochainCast_refl]; exact α.2.1 _ hw)
      (q + r) (Nat.add_comm r q) z ⟨m, hm, φ, B.map ι.op (B.δ i b.1), by rw [h2, ← hφ, op_comp, B.map_comp]; rfl⟩
  refine ⟨hbd, Subtype.ext <| Subtype.ext <| funext fun z => ?_⟩
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N + 1⦌),
      ratCoboundary (Δ[r] ⊗ F) N (ratCochainMap (faceProd r i F) N (ratCochainCast (Δ[r + 1] ⊗ F) hN η0.1)) w = 0 by
    rintro _ rfl w; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]
    change (ratCoboundary (Δ[r + 1] ⊗ F) (r + q) (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1.1))
      ((faceProd r i F).app (op ⦋r + q + 1⦌) w) = 0
    rw [← ratCochainMap_coboundary]
    exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} w.1, B.δ i b.1, (faceIso.hom.app (op ⦋r + q + 1⦌) w).2⟩) (q + r) (Nat.add_comm r q) z

private lemma ratD1_face_coh_pos {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (hT : HasRatTrivialMonodromyAt T q) (α : (ratSerreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1))
    (i : Fin (r + 2)) (hi : B.δ i b.1 ∈ B.nonDegenerate r)
    (hbd : ratNormCochainMap (faceProd r i F) (q + r) ⟨ratCochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      ratCochainCast_mem_norm _ (Nat.add_comm r q) (ratNormCochainMap _ (r + q) α.1).2⟩ ∈
      RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : ratNormRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) :
    ratNormRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ =
      ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) := by
  let faceIso := facePullbackIso T b.1 i; let ψIso := faceIso.trans (T.triv (B.δ i b.1))
  have hrel_id : ratNormRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) F)
      (A₂ := prodSubcomplex (SSet.boundary r) F) ψIso.hom
      (fun _ σ hσ => by change ((T.triv (B.δ i b.1)).hom.app _ (faceIso.hom.app _ σ)).1 ∈ (SSet.boundary r).obj _; rw [triv_hom_fst]; exact hσ) (q + r)
      (ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩)) =
      ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) :=
    LinearMap.congr_fun (hT r (r + 1) b.1 (SimplexCategory.δ i)) _
  let cTriv : RatNormCochain (Δ[r] ⊗ F) (q + r) :=
    ⟨ratCochainCast _ (Nat.add_comm r q) (ratCochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1),
      ratCochainCast_mem_norm _ (Nat.add_comm r q) (ratNormCochainMap _ (r + q) α.1).2⟩
  have hcTriv_bd : cTriv ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
      ratCochainCast (Δ[r] ⊗ F) hN (ratCochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) σ = 0 by
      rintro _ rfl σ hσ; rw [ratCochainCast_refl]; exact ratPullback_mem_rel p (B.δ i b.1) α.2.1 _ (by
        change ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌); rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
  have hcTriv_coc : ratNormRelCoboundary _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
    (show ∀ (N : ℕ) (hN : r + q = N), ratCoboundary (Δ[r] ⊗ F) N
      (ratCochainCast _ hN (ratCochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1)) = 0 by
      rintro _ rfl; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]
      funext σ; exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p ⟨B.δ i b.1, hi⟩ α)) ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q + 1⦌) σ))
      (q + r) (Nat.add_comm r q)
  rw [← hrel_id, ratCrossOmegaEquiv_e1FunEquiv, ratTrivRel_cast_pullback_mk T (Nat.add_comm r q) ⟨B.δ i b.1, hi⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl]
  refine congrArg (ratNormRelCohomologyMk _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
      ratCochainCast (Δ[r + 1] ⊗ F) hN (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) =
        ratCochainCast (Δ[r] ⊗ F) hN (ratCochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [ratCochainCast_refl]
    change α.1.1 ((faceIso.hom.app (op ⦋r + q⦌) w).1.1) = α.1.1 ((((T.triv (B.δ i b.1)).hom ≫ (T.triv (B.δ i b.1)).inv).app (op ⦋r + q⦌) (faceIso.hom.app (op ⦋r + q⦌) w)).1.1)
    rw [(T.triv (B.δ i b.1)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ

private lemma ratD1_face_coh_neg {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (ratSerreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) (hi : B.δ i b.1 ∉ B.nonDegenerate r)
    (hbd : ratNormCochainMap (faceProd r i F) (q + r) ⟨ratCochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      ratCochainCast_mem_norm _ (Nat.add_comm r q) (ratNormCochainMap _ (r + q) α.1).2⟩ ∈
      RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : ratNormRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) : ratNormRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = 0 := by
  have hdeg : B.δ i b.1 ∈ B.degenerate r := by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hi
  rcases hdeg with ⟨m, hm, φ, τ, hτ⟩; let faceIso := facePullbackIso T b.1 i
  have h0 : ratNormCochainMap (faceProd r i F) (q + r) ⟨ratCochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      ratCochainCast_mem_norm _ (Nat.add_comm r q) (ratNormCochainMap _ (r + q) α.1).2⟩ = 0 := Subtype.ext <| funext fun z =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        ratCochainCast (Δ[r + 1] ⊗ F) hN (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by
      rintro _ rfl w; rw [ratCochainCast_refl]; have hw2 := (faceIso.hom.app (op ⦋r + q⦌) w).2
      change p.app (op ⦋r + q⦌) (((T.triv b.1).inv ≫ simplexPullbackMap p b.1).app (op ⦋r + q⦌) ((faceProd r i F).app (op ⦋r + q⦌) w)) = B.map (SSet.stdSimplex.objEquiv.{0} w.1).op (B.δ i b.1) at hw2
      exact α.2.1 _ ⟨m, hm, SSet.stdSimplex.objEquiv.{0} w.1 ≫ φ, τ, by rw [hw2, ← hτ, op_comp, B.map_comp]; rfl⟩) (q + r) (Nat.add_comm r q) z
  rw [show (⟨⟨_, hbd⟩, hcoc⟩ : ratNormRelCocycles _ _ (q + r)) = 0 from Subtype.ext (Subtype.ext h0), map_zero]

lemma ratCochainCast_zero (S : SSet.{0}) {m n : ℕ} (h : m = n) : ratCochainCast S h (0 : RatCochain S m) = 0 := by
  subst h; exact ratCochainCast_refl S m 0

lemma ratCochainCast_sub (S : SSet.{0}) {m n : ℕ} (h : m = n) (x y : RatCochain S m) :
    ratCochainCast S h (x - y) = ratCochainCast S h x - ratCochainCast S h y := by
  subst h; simp [ratCochainCast_refl]

private lemma ratD1_coboundary_homotopy {r q : ℕ} {F : SSet.{0}} (η : RatNormCochain (Δ[r + 1] ⊗ F) (q + r))
    (ci : Fin (r + 2) → ratNormCocycles F q)
    (hbd : ∀ i : Fin (r + 2), ratNormCochainMap (faceProd r i F) (q + r) η ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : ∀ i : Fin (r + 2), ratNormRelCoboundary _ _ (q + r) ⟨ratNormCochainMap (faceProd r i F) (q + r) η, hbd i⟩ = 0)
    (heq : ∀ i : Fin (r + 2), ratNormRelCohomologyMk _ _ (q + r) ⟨⟨ratNormCochainMap (faceProd r i F) (q + r) η, hbd i⟩, hcoc i⟩ =
      ratCrossOmegaEquiv r q F (ratNormCohomologyMk F q (ci i))) :
    let cSum : ratNormCocycles F q := (-1 : ℚ) ^ q • ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val • ci i
    ∃ μ : RatNormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r),
      (ratNormRelCoboundary _ _ (q + r) μ).1.1 =
        ratCoboundary (Δ[r + 1] ⊗ F) (q + r) η.1 - (ratRelCrossCochain (SSet.boundary (r + 1)) F cSum.1 (ratOmegaCochain (r + 1))).1.1 := by
  intro cSum
  let ξ : RatNormCochain (Δ[r + 1] ⊗ F) (q + r) := ∑ i : Fin (r + 2), (ratRelCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (ratOmegaFace r i)).1
  have hface_diff : ∀ j : Fin (r + 2), ∃ β : RatNormCochain (Δ[r + 1] ⊗ F) (q + r),
      (∀ i, ratNormCochainMap (faceProd r i F) (q + r) β = if i = j then ratNormCochainMap (faceProd r j F) (q + r) (η - ξ) else 0) ∧
      ratNormCoboundary (Δ[r + 1] ⊗ F) (q + r) β = 0 := fun j => by
    have hξj : (ratRelCrossCochain (SSet.boundary r) F (ci j).1 (ratOmegaCochain r)).1 = ratNormCochainMap (faceProd r j F) (q + r) ξ := by
      rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by rw [ratFaceProd_pullback_omegaFace, if_neg hij])
        (fun h => absurd (Finset.mem_univ j) h), ratFaceProd_pullback_omegaFace, if_pos rfl]
    exact ratD1_face_diff j η ξ ⟨⟨_, hbd j⟩, hcoc j⟩ ⟨ratRelCrossCochain (SSet.boundary r) F (ci j).1 (ratOmegaCochain r), ratRelCross_cocycle r q F (ci j)⟩ rfl hξj (heq j)
  choose βf hβface hdβ using hface_diff
  let μ : RatNormCochain (Δ[r + 1] ⊗ F) (q + r) := η - ξ - ∑ j : Fin (r + 2), βf j
  have hμ_bd : μ ∈ RatNormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r) := fun y hy => by
    change y.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋q + r⦌) at hy; rw [SSet.mem_boundary_iff_notMem_range] at hy; rcases hy with ⟨i, hi⟩
    have hne : ∀ k, y.1 k ≠ i := fun k hk => hi ⟨k, hk⟩
    rw [← (Prod.ext (simplexPredMap_δ y.1 i hne) rfl : (faceProd r i F).app (op ⦋q + r⦌) (simplexPredMap y.1 i hne, y.2) = y)]
    have hμi : ratNormCochainMap (faceProd r i F) (q + r) μ = 0 := by
      simp only [μ, map_sub, map_sum, hβface]
      rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, sub_self]
    exact congrFun (congrArg Subtype.val hμi) _
  refine ⟨⟨μ, hμ_bd⟩, ?_⟩
  have hdξ : ratCoboundary (Δ[r + 1] ⊗ F) (q + r) ξ.1 = (ratRelCrossCochain (SSet.boundary (r + 1)) F cSum.1 (ratOmegaCochain (r + 1))).1.1 := by
    rw [show ξ.1 = ∑ i : Fin (r + 2), (ratRelCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (ratOmegaFace r i)).1.1 by simp [ξ], map_sum]
    have hterm : ∀ i : Fin (r + 2), ratCoboundary (Δ[r + 1] ⊗ F) (q + r) (ratRelCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (ratOmegaFace r i)).1.1 =
        ((-1 : ℚ) ^ q * (-1 : ℚ) ^ i.val) • (ratRelCrossCochain (SSet.boundary (r + 1)) F (ci i).1 (ratOmegaCochain (r + 1))).1.1 := fun i => by
      show ratCoboundary (Δ[r + 1] ⊗ F) (q + r) (ratCochainCup (Δ[r + 1] ⊗ F) (ratCochainMap (snd Δ[r + 1] F) q (ci i).1.1)
        (ratCochainMap (fst Δ[r + 1] F) r (ratOmegaFace r i).1.1)) = _
      rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary, ratCoboundary_omegaFace r i,
        show ratCoboundary F q (ci i).1.1 = 0 from congrArg Subtype.val (ci i).2, map_zero]
      have hz0 : ratCochainCup (Δ[r + 1] ⊗ F) (0 : RatCochain (Δ[r + 1] ⊗ F) (q + 1)) (ratCochainMap (fst Δ[r + 1] F) r (ratOmegaFace r i).1.1) = 0 :=
        funext fun _ => zero_mul _
      rw [hz0, ratCochainCast_zero, zero_add]
      funext σ
      change (-1 : ℚ) ^ q * ((ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) * ((-1 : ℚ) ^ i.val * (ratOmegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1))) =
        ((-1 : ℚ) ^ q * (-1 : ℚ) ^ i.val) * ((ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) * (ratOmegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1))
      ring
    simp only [hterm]; funext σ; rw [Finset.sum_apply]
    have hcSum_val : cSum.1.1 (F.map (frontFace q (r + 1)).op σ.2) =
        (-1 : ℚ) ^ q * ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val * (ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) := by
      simp only [cSum, Submodule.coe_smul, AddSubmonoidClass.coe_finsetSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    change ∑ i : Fin (r + 2), ((-1 : ℚ) ^ q * (-1 : ℚ) ^ i.val) * ((ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) *
        (ratOmegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1)) =
      cSum.1.1 (F.map (frontFace q (r + 1)).op σ.2) * (ratOmegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1)
    rw [hcSum_val, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  change ratCoboundary (Δ[r + 1] ⊗ F) (q + r) (η.1 - ξ.1 - (∑ j : Fin (r + 2), βf j).1) = _
  rw [map_sub, map_sub, hdξ]
  have hsum0 : ratCoboundary (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j).1 = 0 := by
    change (ratNormCoboundary (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j)).1 = 0; rw [map_sum, Finset.sum_eq_zero fun j _ => hdβ j]; rfl
  rw [hsum0, sub_zero]

private lemma ratD1_target_eq {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (ratSerreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) :
    let η0 := ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
    let η : RatNormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨ratCochainCast _ (Nat.add_comm r q) η0.1, ratCochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ hηd_bd : ratNormCoboundary (Δ[r + 1] ⊗ F) (q + r) η ∈ RatNormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)),
      ratCrossOmegaEquiv (r + 1) q F (ratE1FunEquiv T (r + 1) q ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((ratSerreDGA p).pageMk 1 r (r + q) α)) b) =
        ratNormRelCohomologyMk _ _ (q + (r + 1)) ⟨⟨ratNormCoboundary _ (q + r) η, hηd_bd⟩, Subtype.ext (ratNormCoboundary_sq _ (q + r) η)⟩ := by
  intro η0 η
  have hηd_bd : ratNormCoboundary (Δ[r + 1] ⊗ F) (q + r) η ∈ RatNormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)) := fun σ hσ =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r + 1] ⊗ F) _⦋N + 1⦌),
        w.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋N + 1⦌) → ratCoboundary (Δ[r + 1] ⊗ F) N (ratCochainCast _ hN η0.1) w = 0 by
      rintro _ rfl w hw; rw [ratCochainCast_refl]
      change (ratCoboundary (Δ[r + 1] ⊗ F) (r + q) (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1.1)) w = 0
      rw [← ratCochainMap_coboundary]; rcases boundary_factors_lt hw with ⟨m, hm, φ, ι, hφ⟩
      have hw2 := ((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).2; rw [triv_inv_fst T b.1] at hw2
      exact α.2.2 _ ⟨m, hm, φ, B.map ι.op b.1, by change p.app (op ⦋r + q + 1⦌) (((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).1.1) = _; rw [hw2, ← hφ, op_comp, B.map_comp]; rfl⟩)
      (q + r) (Nat.add_comm r q) σ hσ
  refine ⟨hηd_bd, ?_⟩
  rw [ratCrossOmegaEquiv_e1FunEquiv]
  have hd_mk : (ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((ratSerreDGA p).pageMk 1 r (r + q) α) =
      (ratSerreDGA p).pageMk 1 (r + 1) (r + 1 + q) ⟨(ratSerreDGA p).castA (by omega : r + q + 1 = r + 1 + q) ((ratSerreDGA p).d (r + q) α.1),
        (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).d_mem_Z α.2)⟩ := by
    change (ratSerreDGA p).pageCast 1 rfl (by omega) ((ratSerreDGA p).diff 1 r (r + q) ((ratSerreDGA p).pageMk 1 r (r + q) α)) = _
    rw [(ratSerreDGA p).diff_mk, (ratSerreDGA p).pageCast_mk]; rfl
  have hηd_eq : ratCoboundary (Δ[r + 1] ⊗ F) (q + r) η.1 =
      ratCochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm (r + 1) q)
        (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 1 + q)
          ((ratSerreDGA p).castA (by omega : r + q + 1 = r + 1 + q) ((ratSerreDGA p).d (r + q) α.1)).1) := by
    have hstep : ∀ (A1 A2 : ℕ) (e1 : r + q + 1 = A1) (e2 : A1 = A2) (e3 : r + q = A2 - 1) (hA : A2 = (A2 - 1) + 1),
        ratCoboundary (Δ[r + 1] ⊗ F) (A2 - 1) (ratCochainCast (Δ[r + 1] ⊗ F) e3 η0.1) =
          ratCochainCast (Δ[r + 1] ⊗ F) hA (ratCochainCast (Δ[r + 1] ⊗ F) e2
            (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) A1 ((ratSerreDGA p).castA e1 ((ratSerreDGA p).d (r + q) α.1)).1)) := by
      rintro _ _ rfl rfl e3 hA; simp only [ratCochainCast_refl]; exact (ratCochainMap_coboundary _ _ _).symm
    simpa [ratCochainCast_refl] using hstep (r + 1 + q) (q + (r + 1)) (by omega) (Nat.add_comm (r + 1) q) (Nat.add_comm r q) rfl
  rw [hd_mk]; exact ratTrivRel_cast_pullback_mk T (Nat.add_comm (r + 1) q) b _ _ hηd_eq

/-- **Signed `d_1` formula under trivial rational monodromy:** on `E_1^{r, q}`, `d_1` equals `(-1)^q`
times the rational simplicial coboundary on `B`. -/
theorem ratE1FunEquiv_d1 {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (hT : HasRatTrivialMonodromyAt T q) (x : (ratSerreDGA p).E 1 r q) (b : B.nonDegenerate (r + 1)) :
    ratE1FunEquiv T (r + 1) q ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x) b =
      (-1 : ℚ) ^ q • ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val •
        if hi : B.δ i b.1 ∈ B.nonDegenerate r then ratE1FunEquiv T r q x ⟨B.δ i b.1, hi⟩ else 0 := by
  refine Quotient.inductionOn' x fun α => ?_
  let η0 := ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
  let η : RatNormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨ratCochainCast _ (Nat.add_comm r q) η0.1, ratCochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
  let u : Fin (r + 2) → RatNormCohomology F q := fun i =>
    if hi : B.δ i b.1 ∈ B.nonDegenerate r then ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩ else 0
  choose hbd hcoc using fun i => ratD1_face_coh_bd T r q α b i
  choose ci hci using fun i => Quotient.exists_rep (u i)
  have hface_eq : ∀ i, ratNormRelCohomologyMk _ _ (q + r) ⟨⟨ratNormCochainMap (faceProd r i F) (q + r) η, hbd i⟩, hcoc i⟩ =
      ratCrossOmegaEquiv r q F (ratNormCohomologyMk F q (ci i)) := fun i => by
    change _ = ratCrossOmegaEquiv r q F ⟦ci i⟧; rw [hci i]; dsimp only [u]
    by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
    · rw [dif_pos hi]; exact ratD1_face_coh_pos T r q hT α b i hi (hbd i) (hcoc i)
    · rw [dif_neg hi, map_zero]; exact ratD1_face_coh_neg T r q α b i hi (hbd i) (hcoc i)
  obtain ⟨μ, hdμ⟩ := ratD1_coboundary_homotopy η ci hbd hcoc hface_eq
  obtain ⟨hηd_bd, hlhs⟩ := ratD1_target_eq T r q α b
  apply (ratCrossOmegaEquiv (r + 1) q F).injective
  let cSum : ratNormCocycles F q := (-1 : ℚ) ^ q • ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val • ci i
  have hsum_u : (-1 : ℚ) ^ q • ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val • u i = ratNormCohomologyMk F q cSum := by
    simp only [cSum, map_smul, map_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => congrArg _ (hci i).symm
  change ratCrossOmegaEquiv (r + 1) q F (ratE1FunEquiv T (r + 1) q ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((ratSerreDGA p).pageMk 1 r (r + q) α)) b) =
    ratCrossOmegaEquiv (r + 1) q F ((-1 : ℚ) ^ q • ∑ i : Fin (r + 2), (-1 : ℚ) ^ i.val • u i)
  rw [hlhs, hsum_u]
  exact (Submodule.Quotient.eq _).mpr ⟨μ, Subtype.ext <| Subtype.ext <| Subtype.ext hdμ⟩

/-! ### 3. `E_2` Page Identification and Base-Line Homomorphism -/

/-- If `H_N^q(F; ℚ) = 0`, then `(ratSerreDGA p).E 2 r q` vanishes for every `r`. -/
theorem ratSerreE2_subsingleton {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) [Subsingleton (RatNormCohomology F q)] : Subsingleton ((ratSerreDGA p).E 2 r q) := by
  have h1 : Subsingleton ((ratSerreDGA p).E 1 r q) := (ratE1FunEquiv T r q).toEquiv.subsingleton
  have hker : Subsingleton (LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q))) := ⟨fun a b => Subtype.ext (h1.elim a.1 b.1)⟩
  let S := Submodule.comap (LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q))).subtype ((ratSerreDGA p).incomingRange 1 r (r + q))
  have : Subsingleton (LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q)) ⧸ S) :=
    ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
      (Submodule.Quotient.eq S).mpr (by rw [hker.elim u v, sub_self]; exact S.zero_mem)⟩
  exact ((ratSerreDGA p).pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton

private def ratNormCochainND (B : SSet.{0}) (r : ℕ) : RatNormCochain B r ≃ₗ[ℚ] (B.nonDegenerate r → ℚ) where
  toFun α b := α.1 b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun σ => if h : σ ∈ B.nonDegenerate r then f ⟨σ, h⟩ else 0,
    fun σ hdeg => by dsimp only; rw [dif_neg fun hnd => hnd hdeg]⟩
  left_inv α := Subtype.ext <| funext fun σ => by
    dsimp only
    by_cases hnd : σ ∈ B.nonDegenerate r
    · exact dif_pos hnd
    · rw [dif_neg hnd]; exact (α.2 σ (by simpa [SSet.nonDegenerate] using hnd)).symm
  right_inv f := funext fun b => dif_pos b.2

private def ratE1ScalarEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    (eF : RatNormCohomology F q ≃ₗ[ℚ] ℚ) : (ratSerreDGA p).E 1 r q ≃ₗ[ℚ] RatNormCochain B r :=
  (ratE1FunEquiv T r q).trans ((LinearEquiv.piCongrRight fun _ => eF).trans (ratNormCochainND B r).symm)

private lemma ratE1ScalarEquiv_d1 {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    (hT : HasRatTrivialMonodromyAt T q) (eF : RatNormCohomology F q ≃ₗ[ℚ] ℚ) (x : (ratSerreDGA p).E 1 r q) :
    ratE1ScalarEquiv T (r + 1) q eF ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x) =
      (-1 : ℚ) ^ q • ratNormCoboundary B r (ratE1ScalarEquiv T r q eF x) := by
  apply (ratNormCochainND B (r + 1)).injective; funext b
  have hl : (ratNormCochainND B (r + 1)) (ratE1ScalarEquiv T (r + 1) q eF ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x)) b =
      eF (ratE1FunEquiv T (r + 1) q ((ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x) b) := by
    simp only [ratE1ScalarEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl
  rw [hl, ratE1FunEquiv_d1 T r q hT x b, map_smul, map_sum]
  change (-1 : ℚ) ^ q * _ = (-1 : ℚ) ^ q * ratCoboundary B r (ratE1ScalarEquiv T r q eF x).1 b.1
  rw [ratCoboundary_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_; rw [map_smul, smul_eq_mul]; congr 1
  by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
  · rw [dif_pos hi]
    change eF (ratE1FunEquiv T r q x ⟨B.δ i b.1, hi⟩) = if h : B.δ i b.1 ∈ B.nonDegenerate r then eF (ratE1FunEquiv T r q x ⟨B.δ i b.1, h⟩) else 0
    rw [dif_pos hi]
  · rw [dif_neg hi, map_zero]
    change 0 = if h : B.δ i b.1 ∈ B.nonDegenerate r then eF (ratE1FunEquiv T r q x ⟨B.δ i b.1, h⟩) else 0
    rw [dif_neg hi]

private lemma ratPageCast_diff {D : FilteredRatDGA} {r p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (x : D.Page r p₁ n₁) :
    D.diff r p₂ n₂ (D.pageCast r hp hn x) = D.pageCast r (congrArg (· + r) hp) (congrArg (· + 1) hn) (D.diff r p₁ n₁ x) := by
  subst hp; subst hn; rfl

private lemma ratPageCast_trans {D : FilteredRatDGA} {r p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hn₁ : n₁ = n₂) (hp₂ : p₂ = p₃) (hn₂ : n₂ = n₃) (x : D.Page r p₁ n₁) :
    D.pageCast r hp₂ hn₂ (D.pageCast r hp₁ hn₁ x) = D.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) x := by
  subst hp₁; subst hn₁; subst hp₂; subst hn₂; rfl

/-- **`E_2` identification for 1-dimensional fibers with trivial rational monodromy:**
`E_2^{r, q} ≃ₗ[ℚ] H_N^r(B; ℚ)`. -/
def ratSerreE2Equiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ)
    (hT : HasRatTrivialMonodromyAt T q) (eF : RatNormCohomology F q ≃ₗ[ℚ] ℚ) :
    (ratSerreDGA p).E 2 r q ≃ₗ[ℚ] RatNormCohomology B r := by
  have hsign : ((-1 : ℚ) ^ q) * ((-1 : ℚ) ^ q) = 1 := by rw [← mul_pow]; norm_num
  have hker_iff : ∀ x : (ratSerreDGA p).E 1 r q,
      x ∈ LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q)) ↔ ratNormCoboundary B r (ratE1ScalarEquiv T r q eF x) = 0 := fun x => by
    rw [LinearMap.mem_ker]
    have hd : (ratSerreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x = 0 ↔ (ratSerreDGA p).diff 1 r (r + q) x = 0 :=
      (ratSerreDGA p).pageCast 1 rfl (by omega) |>.map_eq_zero_iff
    rw [← hd, ← (ratE1ScalarEquiv T (r + 1) q eF).map_eq_zero_iff, ratE1ScalarEquiv_d1 T r q hT eF x]
    exact ⟨fun h => by have := congrArg (((-1 : ℚ) ^ q) • ·) h; rwa [smul_smul, hsign, one_smul, smul_zero] at this, fun h => by rw [h, smul_zero]⟩
  let eKer : LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q)) ≃ₗ[ℚ] ratNormCocycles B r :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨ratE1ScalarEquiv T r q eF x.1, (hker_iff x.1).mp x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      ⟨fun a b h => Subtype.ext ((ratE1ScalarEquiv T r q eF).injective (congrArg Subtype.val h)),
       fun c => ⟨⟨(ratE1ScalarEquiv T r q eF).symm c.1, (hker_iff _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact c.2)⟩,
         Subtype.ext (LinearEquiv.apply_symm_apply _ _)⟩⟩
  have hinc : ∀ x : LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q)),
      x.1 ∈ (ratSerreDGA p).incomingRange 1 r (r + q) ↔ eKer x ∈ ratNormCoboundaries B r := fun x => by
    cases r with
    | zero =>
      unfold FilteredRatDGA.incomingRange; rw [dif_neg (by omega), Submodule.mem_bot, ratNormCoboundaries, Submodule.mem_bot]
      exact ⟨fun h => Subtype.ext (by change ratE1ScalarEquiv T 0 q eF x.1 = 0; rw [h, map_zero]),
        fun h => (ratE1ScalarEquiv T 0 q eF).injective ((congrArg Subtype.val h).trans (map_zero _).symm)⟩
    | succ r' =>
      unfold FilteredRatDGA.incomingRange; rw [dif_pos (by omega)]
      constructor
      · rintro ⟨w, hw⟩
        let u : (ratSerreDGA p).E 1 r' q := (ratSerreDGA p).pageCast 1 (by omega : r' + 1 - 1 = r') (by omega : r' + 1 + q - 1 = r' + q) w
        have hdu : (ratSerreDGA p).dPage 1 r' q (Nat.le_add_left 1 q) u = x.1 := by
          change (ratSerreDGA p).pageCast 1 rfl (by omega) ((ratSerreDGA p).diff 1 r' (r' + q)
            ((ratSerreDGA p).pageCast 1 (by omega) (by omega) w)) = x.1
          rw [ratPageCast_diff, ratPageCast_trans]; exact hw
        refine ⟨(-1 : ℚ) ^ q • ratE1ScalarEquiv T r' q eF u, Subtype.ext ?_⟩
        change ratNormCoboundary B r' ((-1 : ℚ) ^ q • ratE1ScalarEquiv T r' q eF u) = ratE1ScalarEquiv T (r' + 1) q eF x.1
        rw [map_smul, ← ratE1ScalarEquiv_d1 T r' q hT eF u, hdu]
      · rintro ⟨β, hβ⟩
        let u : (ratSerreDGA p).E 1 r' q := (ratE1ScalarEquiv T r' q eF).symm ((-1 : ℚ) ^ q • β)
        refine ⟨(ratSerreDGA p).pageCast 1 (by omega : r' = r' + 1 - 1) (by omega : r' + q = r' + 1 + q - 1) u, ?_⟩
        have hdu : (ratSerreDGA p).dPage 1 r' q (Nat.le_add_left 1 q) u = x.1 := by
          apply (ratE1ScalarEquiv T (r' + 1) q eF).injective
          rw [ratE1ScalarEquiv_d1 T r' q hT eF u, LinearEquiv.apply_symm_apply, map_smul, smul_smul, hsign, one_smul]
          exact congrArg Subtype.val hβ
        have h1 : (ratSerreDGA p).pageCast 1 rfl (by omega : r' + q + 1 = r' + 1 + q) ((ratSerreDGA p).diff 1 r' (r' + q) u) = x.1 := hdu
        rw [← h1]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ratPageCast_diff, ratPageCast_trans]
  let S := Submodule.comap (LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q))).subtype ((ratSerreDGA p).incomingRange 1 r (r + q))
  let eQ : (↥(LinearMap.ker ((ratSerreDGA p).diff 1 r (r + q))) ⧸ S) ≃ₗ[ℚ] RatNormCohomology B r :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ S (ratNormCoboundaries B r) eKer.toLinearMap fun x hx => (hinc x).mp hx)
      (Submodule.mapQ (ratNormCoboundaries B r) S eKer.symm.toLinearMap fun c hc => by
        rw [Submodule.mem_comap, Submodule.mem_comap]; change (eKer.symm c).1 ∈ _; rw [hinc, LinearEquiv.apply_symm_apply]; exact hc)
      (LinearMap.ext fun y => Quotient.inductionOn' y fun c => congrArg (ratNormCohomologyMk B r) (eKer.apply_symm_apply c))
      (LinearMap.ext fun y => Quotient.inductionOn' y fun x => congrArg (Submodule.Quotient.mk (p := S)) (eKer.symm_apply_apply x))
  exact ((ratSerreDGA p).pageSuccEquiv 1 r (r + q)).trans eQ

lemma ratNormCochainMap_mem_baseFilt {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) (α : RatNormCochain B n) :
    ratNormCochainMap p n α ∈ ratBaseFilt p n n := fun σ ⟨m, hm, φ, τ, hτ⟩ => by
  change α.1 (p.app (op ⦋n⦌) σ) = 0; rw [hτ]; exact α.2 _ ⟨m, hm, φ, τ, rfl⟩

private lemma ratNormCup_cocycle (S : SSet.{0}) {p q : ℕ} (α : ratNormCocycles S p) (β : ratNormCocycles S q) :
    ratNormCoboundary S (p + q) (ratNormCup S α.1 β.1) = 0 := Subtype.ext <| by
  change ratCoboundary S (p + q) (ratCochainCup S α.1.1 β.1.1) = 0
  rw [ratCoboundary_ratCochainCup, show ratCoboundary S p α.1.1 = 0 from congrArg Subtype.val α.2,
    show ratCoboundary S q β.1.1 = 0 from congrArg Subtype.val β.2]; simp

private def ratNormCohomologyCupLeft (S : SSet.{0}) {p q : ℕ} (α : ratNormCocycles S p) :
    RatNormCohomology S q →ₗ[ℚ] RatNormCohomology S (p + q) :=
  Submodule.liftQ (ratNormCoboundaries S q)
    { toFun := fun β => ratNormCohomologyMk S (p + q) ⟨ratNormCup S α.1 β.1, ratNormCup_cocycle S α β⟩
      map_add' := fun β₁ β₂ => by
        change ratNormCohomologyMk S (p + q) _ = ratNormCohomologyMk S (p + q) _ + ratNormCohomologyMk S (p + q) _
        rw [← map_add]; exact congrArg (ratNormCohomologyMk S (p + q)) (Subtype.ext (Subtype.ext (funext fun _ => mul_add _ _ _)))
      map_smul' := fun c β => by
        change ratNormCohomologyMk S (p + q) _ = c • ratNormCohomologyMk S (p + q) _
        rw [← map_smul]; exact congrArg (ratNormCohomologyMk S (p + q)) (Subtype.ext (Subtype.ext (funext fun _ => by change _ * (c * _) = c * (_ * _); ring))) }
    (fun β hβ => by
      cases q with
      | zero =>
        rw [ratNormCoboundaries, Submodule.mem_bot] at hβ
        have h0 : β.1.1 = 0 := congrArg (fun z => z.1.1) hβ
        change ratNormCohomologyMk S (p + 0) _ = 0
        rw [show (⟨ratNormCup S α.1 β.1, ratNormCup_cocycle S α β⟩ : ratNormCocycles S (p + 0)) = 0 from Subtype.ext (Subtype.ext (by
          change ratCochainCup S α.1.1 β.1.1 = 0; rw [h0]; funext _; exact mul_zero _)), map_zero]
      | succ m =>
        rcases hβ with ⟨γ, hγ⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(-1 : ℚ) ^ p • ratNormCup S α.1 γ, Subtype.ext <| Subtype.ext <| ?_⟩
        change ratCoboundary S (p + m) ((-1 : ℚ) ^ p • ratCochainCup S α.1.1 γ.1) = ratCochainCup S α.1.1 β.1.1
        rw [map_smul, ratCoboundary_ratCochainCup, show ratCoboundary S p α.1.1 = 0 from congrArg Subtype.val α.2,
          map_zero, LinearMap.zero_apply, ratCochainCast_zero, zero_add, smul_smul,
          show (-1 : ℚ) ^ p * (-1 : ℚ) ^ p = 1 by rw [← mul_pow]; norm_num, one_smul,
          show ratCoboundary S m γ.1 = β.1.1 from congrArg (fun z => z.1.1) hγ])

/-- Cup product on normalized rational cohomology `H_N^p(S; ℚ) × H_N^q(S; ℚ) → H_N^{p+q}(S; ℚ)`. -/
def ratNormCohomologyCup (S : SSet.{0}) {p q : ℕ} :
    RatNormCohomology S p →ₗ[ℚ] RatNormCohomology S q →ₗ[ℚ] RatNormCohomology S (p + q) :=
  Submodule.liftQ (ratNormCoboundaries S p)
    { toFun := ratNormCohomologyCupLeft S
      map_add' := fun α₁ α₂ => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change ratNormCohomologyMk S (p + q) _ = ratNormCohomologyMk S (p + q) _ + ratNormCohomologyMk S (p + q) _
        rw [← map_add]; exact congrArg (ratNormCohomologyMk S (p + q)) (Subtype.ext (Subtype.ext (funext fun _ => add_mul _ _ _)))
      map_smul' := fun c α => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
        change ratNormCohomologyMk S (p + q) _ = c • ratNormCohomologyMk S (p + q) _
        rw [← map_smul]; exact congrArg (ratNormCohomologyMk S (p + q)) (Subtype.ext (Subtype.ext (funext fun _ => by change (c * _) * _ = c * (_ * _); ring))) }
    (fun α hα => LinearMap.ext fun y => Quotient.inductionOn' y fun β => by
      cases p with
      | zero =>
        rw [ratNormCoboundaries, Submodule.mem_bot] at hα
        have h0 : α.1.1 = 0 := congrArg (fun z => z.1.1) hα
        change ratNormCohomologyMk S (0 + q) _ = 0
        rw [show (⟨ratNormCup S α.1 β.1, ratNormCup_cocycle S α β⟩ : ratNormCocycles S (0 + q)) = 0 from Subtype.ext (Subtype.ext (by
          change ratCochainCup S α.1.1 β.1.1 = 0; rw [h0]; funext _; exact zero_mul _)), map_zero]
      | succ m =>
        rcases hα with ⟨γ, hγ⟩
        have hmem : ∀ (N : ℕ) (hN : m + q + 1 = N) (u : ratNormCocycles S N),
            ratCochainCast S hN (ratCoboundary S (m + q) (ratCochainCup S γ.1 β.1.1)) = u.1.1 → u ∈ ratNormCoboundaries S N := by
          rintro _ rfl u hu; rw [ratCochainCast_refl] at hu; exact ⟨ratNormCup S γ β.1, Subtype.ext (Subtype.ext hu)⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr (hmem (m + 1 + q) (Nat.add_right_comm m 1 q).symm _ ?_)
        rw [ratCoboundary_ratCochainCup, show ratCoboundary S q β.1.1 = 0 from congrArg Subtype.val β.2,
          map_zero, smul_zero, add_zero, ratCochainCast_trans, ratCochainCast_refl, show ratCoboundary S m γ.1 = α.1.1 from congrArg (fun z => z.1.1) hγ]; rfl)

/-- Canonical rational base-line map `H_N^n(B; ℚ) →ₗ[ℚ] (ratSerreDGA p).Page r n n` for `r ≥ 2`. -/
def ratBaseClassEr {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (hr : 2 ≤ r) :
    RatNormCohomology B n →ₗ[ℚ] (ratSerreDGA p).Page r n n :=
  Submodule.liftQ (ratNormCoboundaries B n)
    { toFun := fun α => (ratSerreDGA p).pageMk r n n ⟨ratNormCochainMap p n α.1, ratNormCochainMap_mem_baseFilt p n α.1, by
        change ratNormCoboundary E n (ratNormCochainMap p n α.1) ∈ ratBaseFilt p (n + r) (n + 1)
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B n α.1 = 0 from α.2, map_zero]; exact (ratBaseFilt p _ _).zero_mem⟩
      map_add' := fun _ _ => by rw [← map_add]; rfl
      map_smul' := fun c _ => by change _ = c • _; rw [← map_smul]; rfl }
    (fun α hα => by
      change (ratSerreDGA p).pageMk r n n _ = 0; rw [FilteredRatDGA.pageMk_eq_zero_iff]
      cases r with
      | zero => omega
      | succ r' =>
        cases n with
        | zero =>
          rw [ratNormCoboundaries, Submodule.mem_bot] at hα
          change ratNormCochainMap p 0 α.1 ∈ _; rw [hα, ZeroMemClass.coe_zero, map_zero]; exact ((ratSerreDGA p).denom _ _ _).zero_mem
        | succ m =>
          rcases hα with ⟨β, hβ⟩
          refine Submodule.mem_sup_right ⟨ratNormCochainMap_mem_baseFilt p (m + 1) α.1, ratNormCochainMap p m β, ?_, ?_⟩
          · intro σ ⟨k, hk, φ, τ, hτ⟩; change β.1 (p.app (op ⦋m⦌) σ) = 0; rw [hτ]; exact β.2 _ ⟨k, by omega, φ, τ, rfl⟩
          · change ratNormCoboundary E m (ratNormCochainMap p m β) = ratNormCochainMap p (m + 1) α.1
            rw [← ratNormCochainMap_coboundary]; exact congrArg (ratNormCochainMap p (m + 1)) (congrArg Subtype.val hβ))

/-- `ratBaseClassEr` is multiplicative: `ratBaseClassEr (x ⌣ y) = pageMul (ratBaseClassEr x) (ratBaseClassEr y)`. -/
lemma ratBaseClassEr_mul {E B : SSet.{0}} (p : E ⟶ B) (r n₁ n₂ : ℕ) (hr : 2 ≤ r)
    (x₁ : RatNormCohomology B n₁) (x₂ : RatNormCohomology B n₂) :
    ratBaseClassEr p r (n₁ + n₂) hr (ratNormCohomologyCup B x₁ x₂) =
      (ratSerreDGA p).pageMul r (ratBaseClassEr p r n₁ hr x₁) (ratBaseClassEr p r n₂ hr x₂) :=
  Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => by
    change (ratSerreDGA p).pageMk r (n₁ + n₂) (n₁ + n₂) _ =
      (ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMk r n₁ n₁ _) ((ratSerreDGA p).pageMk r n₂ n₂ _)
    rw [(ratSerreDGA p).pageMul_mk]; congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    change α₁.1.1 (B.map (frontFace n₁ n₂).op (p.app (op ⦋n₁ + n₂⦌) σ)) *
        α₂.1.1 (B.map (backFace n₁ n₂).op (p.app (op ⦋n₁ + n₂⦌) σ)) =
      α₁.1.1 (p.app (op ⦋n₁⦌) (E.map (frontFace n₁ n₂).op σ)) *
        α₂.1.1 (p.app (op ⦋n₂⦌) (E.map (backFace n₁ n₂).op σ))
    have h1 : p.app (op ⦋n₁⦌) (E.map (frontFace n₁ n₂).op σ) = B.map (frontFace n₁ n₂).op (p.app (op ⦋n₁ + n₂⦌) σ) :=
      ConcreteCategory.congr_hom (p.naturality (frontFace n₁ n₂).op) σ
    have h2 : p.app (op ⦋n₂⦌) (E.map (backFace n₁ n₂).op σ) = B.map (backFace n₁ n₂).op (p.app (op ⦋n₁ + n₂⦌) σ) :=
      ConcreteCategory.congr_hom (p.naturality (backFace n₁ n₂).op) σ
    rw [h1, h2]

/-- Non-vacuous sanity check: `HasRatTrivialMonodromyAt` holds for `prodTrivialFibration Δ[0] Δ[0]`. -/
theorem rationalSerreE2_sanity :
    HasRatTrivialMonodromyAt (prodTrivialFibration (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0 :=
  hasRatTrivialMonodromyAt_prod Δ[0] Δ[0] 0

end SymmetryPhysics.Topology.GeometricBordism.RationalSerre
