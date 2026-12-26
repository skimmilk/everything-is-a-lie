/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreE2AndExact

/-!
# Edge Products on the Rational Serre `E_1` Page

Proves the vertical × vertical, vertical × horizontal, and horizontal × vertical product formulas
on the `E_1` page of `ratSerreDGA p` under trivial rational monodromy, including the graded
Koszul sign `(-1)^(r * q)` from `ratCrossOmega_left_eq_right`:

1. `ratE1FunEquiv_mul_vert_vert`: `E_1^{0, q₁} × E_1^{0, q₂} → E_1^{0, q₁ + q₂}`.
2. `ratE1FunEquiv_mul_vert_horiz`: `E_1^{0, q} × E_1^{r, 0} → E_1^{r, q}`.
3. `ratE1FunEquiv_mul_horiz_vert`: `E_1^{r, 0} × E_1^{0, q} → E_1^{r, q}` with sign `(-1)^(r * q)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerre

/-- Transport `RatNormCohomology` along equal degrees. -/
def ratNormCohomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) :
    RatNormCohomology S m ≃ₗ[ℚ] RatNormCohomology S n := by subst h; exact LinearEquiv.refl ℚ _

private def ratNormRelCocycleCast {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n)
    (c : ratNormRelCocycles S A m) : ratNormRelCocycles S A n := by subst h; exact c
private lemma ratNormRelCohomologyCast_mk {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n) (c : ratNormRelCocycles S A m) :
    ratNormRelCohomologyCast S A h (ratNormRelCohomologyMk S A m c) = ratNormRelCohomologyMk S A n (ratNormRelCocycleCast h c) := by subst h; rfl
private lemma ratCochainCast_apply (S : SSet.{0}) {m n : ℕ} (h : m = n) (α : RatCochain S m) (σ : S _⦋n⦌) :
    ratCochainCast S h α σ = α (S.map (simplexCast h).op σ) := by
  subst h; exact (congrFun (ratCochainCast_refl S m α) σ).trans (by rw [show simplexCast (rfl : m = m) = 𝟙 ⦋m⦌ from by ext i; rfl, op_id, S.map_id]; rfl)
private lemma ratNormRelCocycleCast_apply {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n) (c : ratNormRelCocycles S A m) (σ : S _⦋n⦌) :
    (ratNormRelCocycleCast h c).1.1.1 σ = c.1.1.1 (S.map (simplexCast h).op σ) := by
  subst h; rw [show simplexCast (rfl : m = m) = 𝟙 ⦋m⦌ from by ext i; rfl, op_id, S.map_id]; rfl
private lemma ratNormRelCocycleCast_val {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n) (c : ratNormRelCocycles S A m) :
    (ratNormRelCocycleCast h c).1.1.1 = ratCochainCast S h c.1.1.1 := by subst h; exact (ratCochainCast_refl S m _).symm
private lemma prod_map_snd (X Y : SSet.{0}) {a b : SimplexCategory} (f : a ⟶ b) (σ : (X ⊗ Y).obj (op b)) : ((X ⊗ Y).map f.op σ).2 = Y.map f.op σ.2 := rfl
private lemma prod_snd_app (X Y : SSet.{0}) {a : SimplexCategory} (σ : (X ⊗ Y).obj (op a)) : (snd X Y).app (op a) σ = σ.2 := rfl
private lemma sset_map_comp_op (S : SSet.{0}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (σ : S.obj (op c)) :
    S.map f.op (S.map g.op σ) = S.map (f ≫ g).op σ := by rw [← types_comp_apply (S.map g.op), ← S.map_comp, ← op_comp]
private lemma sset_map_eq (S : SSet.{0}) {a b : SimplexCategory} {f g : a ⟶ b} (h : f = g) (σ : S.obj (op b)) : S.map f.op σ = S.map g.op σ := by subst h; rfl
private lemma ratCochainCup_zero_left (S : SSet.{0}) {p q : ℕ} (β : RatCochain S q) : ratCochainCup S (0 : RatCochain S p) β = 0 := funext fun _ => zero_mul _
private lemma ratCochainCup_zero_right (S : SSet.{0}) {p q : ℕ} (α : RatCochain S p) : ratCochainCup S α (0 : RatCochain S q) = 0 := funext fun _ => mul_zero _
private lemma ratNormRelCohomologyCast_trans {S : SSet.{0}} {A : S.Subcomplex} {a b c : ℕ} (h1 : a = b) (h2 : b = c) (u : RatNormRelCohomology S A a) :
    ratNormRelCohomologyCast S A h2 (ratNormRelCohomologyCast S A h1 u) = ratNormRelCohomologyCast S A (h1.trans h2) u := by subst h1; subst h2; rfl
private lemma ratNormCochainMap_cocycle {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (c : ratNormCocycles Y n) :
    ratCoboundary X n (ratNormCochainMap f n c.1).1 = 0 := by
  change ratCoboundary X n (ratCochainMap f n c.1.1) = 0; rw [← ratCochainMap_coboundary, show ratCoboundary Y n c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]
private lemma ratNormRel_mem_coboundaries {S : SSet.{0}} {A : S.Subcomplex} {m : ℕ} (z : ratNormRelCocycles S A (m + 1))
    (ν : RatNormRelCochain S A m) (h : ratCoboundary S m ν.1.1 = z.1.1.1) : z ∈ ratNormRelCoboundaries S A (m + 1) :=
  ⟨ν, Subtype.ext <| Subtype.ext <| Subtype.ext h⟩
private lemma ratNormRel_cup_cocycle {S : SSet.{0}} {A : S.Subcomplex} {a b : ℕ} (α : RatNormCochain S a) (β : RatNormCochain S b)
    (hα : ratCoboundary S a α.1 = 0) (hβ : ratCoboundary S b β.1 = 0) (hbd : ratNormCup S α β ∈ RatNormRelCochain S A (a + b)) :
    ratNormRelCoboundary S A (a + b) ⟨ratNormCup S α β, hbd⟩ = 0 :=
  Subtype.ext <| Subtype.ext <| by change ratCoboundary S (a + b) (ratCochainCup S α.1 β.1) = 0; rw [ratCoboundary_ratCochainCup, hα, hβ]; simp
private lemma nat_app {X Y : SSet.{0}} (φ : X ⟶ Y) {a b : SimplexCategory} (f : a ⟶ b) (σ : X.obj (op b)) :
    φ.app (op a) (X.map f.op σ) = Y.map f.op (φ.app (op b) σ) := ConcreteCategory.congr_hom (φ.naturality f.op) σ
private lemma ratNormRel_eq_of_val {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ} (z₁ z₂ : ratNormRelCocycles S A n) (h : z₁.1.1.1 = z₂.1.1.1) :
    ratNormRelCohomologyMk S A n z₁ = ratNormRelCohomologyMk S A n z₂ := congrArg (ratNormRelCohomologyMk S A n) (Subtype.ext <| Subtype.ext <| Subtype.ext h)
private lemma ratSerreDGA_castA_val {E B : SSet.{0}} (p : E ⟶ B) {a b : ℕ} (h : a = b) (x : (ratSerreDGA p).A a) (w : E _⦋b⦌) :
    ((ratSerreDGA p).castA h x).1 w = ratCochainCast E h x.1 w := by subst h; rw [ratCochainCast_refl]; rfl
private lemma ratSerreDGA_castA_trans {E B : SSet.{0}} (p : E ⟶ B) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : (ratSerreDGA p).A a) :
    (ratSerreDGA p).castA h2 ((ratSerreDGA p).castA h1 x) = (ratSerreDGA p).castA (h1.trans h2) x := by subst h1; subst h2; rfl
private lemma fin_monotone_surj_eq_id {n : ℕ} (f : Fin n → Fin n) (hm : Monotone f) (hs : Function.Surjective f) (i : Fin n) : f i = i := by
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hle : ∀ j : Fin n, j.1 ≤ (f j).1 := fun j => hm.strictMono_of_injective hbij.1 |>.id_le j
  have hsum : ∑ j : Fin n, j.1 = ∑ j : Fin n, (f j).1 := (Fintype.sum_equiv (Equiv.ofBijective f hbij) (fun j => (f j).1) (fun j => j.1) (fun _ => rfl)).symm
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp hsum i (Finset.mem_univ i)).symm

private lemma ratPullback_vertex_eq {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {m q : ℕ} (hT : HasRatTrivialMonodromyAt T q) (α : (ratSerreDGA p).Z 1 0 (0 + q)) (b : B _⦋m⦌) (ι : ⦋0⦌ ⟶ ⦋m⦌) :
    let η : RatNormCochain (Δ[m] ⊗ F) q := ⟨ratCochainCast _ (Nat.zero_add q) (ratNormCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (0 + q) α.1).1,
      ratCochainCast_mem_norm _ (Nat.zero_add q) (ratNormCochainMap _ (0 + q) α.1).2⟩
    let v : B.nonDegenerate 0 := ⟨B.map ι.op b, mem_nonDegenerate_zero B _⟩
    ∃ hcoc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd ι F) q η) = 0,
      ratNormCohomologyMk F q ⟨ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd ι F) q η, hcoc⟩ = ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α) v := by
  intro η v; let mIso := mapPullbackIso T b ι; let ψIso := mIso.trans (T.triv v.1)
  have hrel_id : ratNormRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary 0) F) (A₂ := prodSubcomplex (SSet.boundary 0) F) ψIso.hom
      (fun _ σ hσ => by change ((T.triv v.1).hom.app _ (mIso.hom.app _ σ)).1 ∈ (SSet.boundary 0).obj _; rw [triv_hom_fst]; exact hσ) (q + 0)
      (ratCrossOmegaEquiv 0 q F (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α) v)) =
      ratCrossOmegaEquiv 0 q F (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α) v) := LinearMap.congr_fun (hT 0 m b ι) _
  have hbd_empty : ∀ (k : ℕ) (x : (Δ[0] ⊗ F) _⦋k⦌), x ∉ (prodSubcomplex (SSet.boundary 0) F).obj (op ⦋k⦌) := fun _ x hx => by
    have hx' : x.1 ∈ (SSet.boundary 0).obj (op ⦋_⦌) := hx; rw [SSet.mem_boundary_iff_notMem_range] at hx'; rcases hx' with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩
  have hηι_coc : ratNormCoboundary (Δ[0] ⊗ F) q (ratNormCochainMap (mapProd ι F) q η) = 0 := Subtype.ext <| funext fun w =>
    (show ∀ (N : ℕ) (hN : 0 + q = N) (s : (Δ[0] ⊗ F) _⦋N + 1⦌), ratCoboundary (Δ[0] ⊗ F) N (ratCochainMap (mapProd ι F) N (ratCochainCast _ hN
        (ratNormCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (0 + q) α.1).1)) s = 0 by
      rintro _ rfl s; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]
      change (ratCoboundary (Δ[m] ⊗ F) (0 + q) (ratCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (0 + q) α.1.1)) ((mapProd ι F).app (op ⦋0 + q + 1⦌) s) = 0
      rw [← ratCochainMap_coboundary]; exact α.2.2 _ ⟨0, Nat.lt_succ_self 0, SSet.stdSimplex.objEquiv s.1, v.1, (mIso.hom.app (op ⦋0 + q + 1⦌) s).2⟩) q (Nat.zero_add q) w
  have hcoc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd ι F) q η) = 0 := by
    rw [show ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd ι F) q η = ratNormCochainMap (prodZeroIso F).inv q (ratNormCochainMap (mapProd ι F) q η) from rfl,
      ← ratNormCochainMap_coboundary, hηι_coc, map_zero]
  refine ⟨hcoc, (ratCrossOmegaEquiv 0 q F).injective ?_⟩
  let cTriv : RatNormCochain (Δ[0] ⊗ F) (q + 0) :=
    ⟨ratCochainCast _ (Nat.add_comm 0 q) (ratCochainMap ((T.triv v.1).inv ≫ simplexPullbackMap p v.1) (0 + q) α.1.1),
      ratCochainCast_mem_norm _ (Nat.add_comm 0 q) (ratNormCochainMap _ (0 + q) α.1).2⟩
  have hcTriv_coc : ratNormRelCoboundary (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) (q + 0) ⟨cTriv, fun _ h => absurd h (hbd_empty _ _)⟩ = 0 :=
    Subtype.ext <| Subtype.ext <| (show ∀ (N : ℕ) (hN : 0 + q = N), ratCoboundary (Δ[0] ⊗ F) N
      (ratCochainCast _ hN (ratCochainMap ((T.triv v.1).inv ≫ simplexPullbackMap p v.1) (0 + q) α.1.1)) = 0 by
      rintro _ rfl; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]
      funext σ; exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p v α)) ((T.triv v.1).inv.app (op ⦋0 + q + 1⦌) σ)) (q + 0) (Nat.add_comm 0 q)
  rw [← hrel_id, ratCrossOmegaEquiv_e1FunEquiv, ratTrivRel_cast_pullback_mk T (Nat.add_comm 0 q) v α ⟨⟨cTriv, fun _ h => absurd h (hbd_empty _ _)⟩, hcTriv_coc⟩ rfl]
  refine ratNormRel_eq_of_val _ _ (funext fun σ => ?_)
  have hω0 : (ratOmegaCochain 0).1.1 (Δ[0].map (backFace q 0).op σ.1) = 1 := if_pos (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega))
  change (ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd ι F) q η).1 (F.map (frontFace q 0).op σ.2) * (ratOmegaCochain 0).1.1 (Δ[0].map (backFace q 0).op σ.1) = cTriv.1 (ψIso.hom.app (op ⦋q⦌) σ)
  rw [hω0, mul_one, frontFace_zero_right, op_id, show F.map (𝟙 (op ⦋q⦌)) σ.2 = σ.2 by simp]
  have hσ0 : ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2 : (Δ[0] ⊗ F) _⦋q⦌) = σ := Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
  change η.1 ((mapProd ι F).app (op ⦋q⦌) ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2)) = cTriv.1 (ψIso.hom.app (op ⦋q⦌) σ); rw [hσ0]
  exact (show ∀ (N : ℕ) (hN : 0 + q = N) (w : (Δ[0] ⊗ F) _⦋N⦌),
      ratCochainCast (Δ[m] ⊗ F) hN (ratNormCochainMap ((T.triv b).inv ≫ simplexPullbackMap p b) (0 + q) α.1).1 ((mapProd ι F).app (op ⦋N⦌) w) =
        ratCochainCast (Δ[0] ⊗ F) hN (ratCochainMap ((T.triv v.1).inv ≫ simplexPullbackMap p v.1) (0 + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [ratCochainCast_refl]
    change α.1.1 ((mIso.hom.app (op ⦋0 + q⦌) w).1.1) = α.1.1 ((((T.triv v.1).hom ≫ (T.triv v.1).inv).app (op ⦋0 + q⦌) (mIso.hom.app (op ⦋0 + q⦌) w)).1.1)
    rw [(T.triv v.1).hom_inv_id]; rfl) q (Nat.zero_add q) σ

private lemma ratNormCup_vert_horiz_rel {p q : ℕ} {F : SSet.{0}} (η₁ : RatNormCochain (Δ[p] ⊗ F) q)
    (η₂ : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) p)
    (hη₂ : ratNormRelCoboundary _ _ p η₂ = 0) (c₁ : ratNormCocycles F q) (c₂ : ratNormCocycles F 0)
    (hη₁_coc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0) F) q η₁) = 0)
    (h₁ : ratNormCohomologyMk F q ⟨ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0) F) q η₁, hη₁_coc⟩ = ratNormCohomologyMk F q c₁)
    (h₂ : ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.zero_add p).symm
      (ratNormRelCohomologyMk _ _ p ⟨η₂, hη₂⟩) = ratCrossOmegaEquiv p 0 F (ratNormCohomologyMk F 0 c₂))
    (hbd : ratNormCup (Δ[p] ⊗ F) η₁ η₂.1 ∈ RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p))
    (hcoc : ratNormRelCoboundary _ _ (q + p) ⟨ratNormCup (Δ[p] ⊗ F) η₁ η₂.1, hbd⟩ = 0) :
    ratNormRelCohomologyMk _ _ (q + p) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁ η₂.1, hbd⟩, hcoc⟩ =
      ratCrossOmegaEquiv p q F (ratNormCohomologyCup F (ratNormCohomologyMk F q c₁) (ratNormCohomologyMk F 0 c₂)) := by
  have hfront0 : ∀ σ : (Δ[p] ⊗ F) _⦋q + p⦌, η₂.1.1 ((Δ[p] ⊗ F).map (backFace q p).op σ) ≠ 0 →
      (Δ[p] ⊗ F).map (frontFace q p).op σ = ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0) F).app (op ⦋q⦌) (F.map (frontFace q p).op σ.2) := by
    intro σ hne
    have hnb : ((Δ[p] ⊗ F).map (backFace q p).op σ).1 ∉ (SSet.boundary p).obj (op ⦋p⦌) := fun hb => hne (η₂.2 _ hb)
    rw [SSet.mem_boundary_iff_notMem_range] at hnb; push Not at hnb
    have hq0 : σ.1 ⟨q, by omega⟩ = 0 :=
      fin_monotone_surj_eq_id _ (SSet.stdSimplex.monotone_apply (Δ[p].map (backFace q p).op σ.1)) hnb 0
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
    have hle : σ.1 ⟨i.1, by omega⟩ ≤ σ.1 ⟨q, by omega⟩ := SSet.stdSimplex.monotone_apply σ.1 (show (⟨i.1, by omega⟩ : Fin (q + p + 1)) ≤ ⟨q, by omega⟩ by change i.1 ≤ q; omega)
    exact le_antisymm (hq0 ▸ hle) (Fin.zero_le _)
  have hbd_c1η2 : ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) q c₁.1) η₂.1 ∈
      RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) := fun σ hσ => by
    change _ * η₂.1.1 ((Δ[p] ⊗ F).map (backFace q p).op σ) = 0; rw [η₂.2 _ ((SSet.boundary p).map (backFace q p).op hσ), mul_zero]
  have hcoc_c1η2 : ratNormRelCoboundary _ _ (q + p) ⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) q c₁.1) η₂.1, hbd_c1η2⟩ = 0 :=
    ratNormRel_cup_cocycle _ _ (ratNormCochainMap_cocycle (snd Δ[p] F) c₁) (congrArg (fun z => z.1.1) hη₂) hbd_c1η2
  have hstep1 : ratNormRelCohomologyMk _ _ (q + p) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁ η₂.1, hbd⟩, hcoc⟩ =
      ratNormRelCohomologyMk _ _ (q + p) ⟨⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) q c₁.1) η₂.1, hbd_c1η2⟩, hcoc_c1η2⟩ := by
    have hdiff := (Submodule.Quotient.eq _).mp h₁
    cases q with
    | zero =>
      rw [ratNormCoboundaries, Submodule.mem_bot] at hdiff; refine ratNormRel_eq_of_val _ _ (funext fun σ => ?_)
      change η₁.1 _ * η₂.1.1 ((Δ[p] ⊗ F).map (backFace 0 p).op σ) = c₁.1.1 _ * η₂.1.1 ((Δ[p] ⊗ F).map (backFace 0 p).op σ)
      by_cases hne : η₂.1.1 ((Δ[p] ⊗ F).map (backFace 0 p).op σ) = 0
      · rw [hne, mul_zero, mul_zero]
      · rw [hfront0 σ hne]; congr 1; exact eq_of_sub_eq_zero (congrFun (congrArg (fun z => z.1.1) hdiff) _)
    | succ m =>
      rcases hdiff with ⟨β, hβ⟩
      let μ : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (m + p) :=
        ⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) m β) η₂.1, fun σ hσ => by
          change _ * η₂.1.1 ((Δ[p] ⊗ F).map (backFace m p).op σ) = 0; rw [η₂.2 _ ((SSet.boundary p).map (backFace m p).op hσ), mul_zero]⟩
      have hdμ : ratCochainCast _ (Nat.add_right_comm m 1 p).symm (ratCoboundary (Δ[p] ⊗ F) (m + p) μ.1.1) =
          (ratNormCup (Δ[p] ⊗ F) η₁ η₂.1).1 - (ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) (m + 1) c₁.1) η₂.1).1 := by
        change ratCochainCast _ _ (ratCoboundary (Δ[p] ⊗ F) (m + p) (ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) m β.1) η₂.1.1)) = _
        rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, show ratCoboundary (Δ[p] ⊗ F) p η₂.1.1 = 0 from congrArg (fun z => z.1.1) hη₂,
          map_zero, smul_zero, add_zero, ratCochainCast_trans, ratCochainCast_refl]
        funext σ; change (ratCoboundary F m β.1) _ * η₂.1.1 ((Δ[p] ⊗ F).map (backFace (m + 1) p).op σ) = η₁.1 _ * _ - c₁.1.1 _ * _
        by_cases hne : η₂.1.1 ((Δ[p] ⊗ F).map (backFace (m + 1) p).op σ) = 0
        · rw [hne, mul_zero, mul_zero, mul_zero, sub_self]
        · rw [hfront0 σ hne, ← sub_mul]; congr 1; exact congrFun (congrArg (fun z => z.1.1) hβ) _
      refine (Submodule.Quotient.eq _).mpr ((show ∀ (N : ℕ) (hN : m + p + 1 = N) (u : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N),
          ratCochainCast _ hN (ratCoboundary (Δ[p] ⊗ F) (m + p) μ.1.1) = u.1.1.1 → u ∈ ratNormRelCoboundaries _ _ N by
        rintro _ rfl u hu; rw [ratCochainCast_refl] at hu; exact ratNormRel_mem_coboundaries u μ hu) (m + 1 + p) (Nat.add_right_comm m 1 p).symm _ hdμ)
  rw [hstep1]
  let c2ω : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) p :=
    ratNormRelCocycleCast (Nat.zero_add p) ⟨ratRelCrossCochain (SSet.boundary p) F c₂.1 (ratOmegaCochain p), ratRelCross_cocycle p 0 F c₂⟩
  have h2' : ratNormRelCohomologyMk _ _ p ⟨η₂, hη₂⟩ = ratNormRelCohomologyMk _ _ p c2ω := by
    have := congrArg (ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.zero_add p)) h₂
    rw [ratNormRelCohomologyCast_trans] at this; exact this.trans (ratNormRelCohomologyCast_mk (Nat.zero_add p) _)
  have hassoc : ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) q c₁.1.1) c2ω.1.1.1 =
      (ratRelCrossCochain (SSet.boundary p) F (ratNormCup F c₁.1 c₂.1) (ratOmegaCochain p)).1.1 := by
    rw [ratNormRelCocycleCast_val]; funext σ
    change c₁.1.1 (F.map (frontFace q p).op σ.2) * (c₂.1.1 (F.map (frontFace 0 p).op (F.map (simplexCast (Nat.zero_add p)).op (F.map (backFace q p).op σ.2))) *
      (ratOmegaCochain p).1.1 (Δ[p].map (backFace 0 p).op (Δ[p].map (simplexCast (Nat.zero_add p)).op (Δ[p].map (backFace q p).op σ.1)))) =
      (c₁.1.1 (F.map (frontFace q 0).op (F.map (frontFace (q + 0) p).op σ.2)) * c₂.1.1 (F.map (backFace q 0).op (F.map (frontFace (q + 0) p).op σ.2))) *
        (ratOmegaCochain p).1.1 (Δ[p].map (backFace (q + 0) p).op σ.1)
    rw [← mul_assoc]; congr 1
    · congr 1
      · rw [sset_map_comp_op]; exact congrArg c₁.1.1 (sset_map_eq F (by ext i; rfl) σ.2)
      · simp only [sset_map_comp_op]; exact congrArg c₂.1.1 (sset_map_eq F (by ext i; fin_cases i; rfl) σ.2)
    · simp only [sset_map_comp_op]; exact congrArg (ratOmegaCochain p).1.1 (sset_map_eq Δ[p] (by ext i; change q + (0 + i.1) = q + i.1; omega) σ.1)
  have hdiff2 := (Submodule.Quotient.eq _).mp h2'
  cases p with
  | zero =>
    rw [ratNormRelCoboundaries, Submodule.mem_bot] at hdiff2
    exact ratNormRel_eq_of_val _ _ (by change ratCochainCup (Δ[0] ⊗ F) (ratCochainMap (snd Δ[0] F) q c₁.1.1) η₂.1.1 = _; rw [eq_of_sub_eq_zero (congrArg (fun z => z.1.1.1) hdiff2), hassoc]; rfl)
  | succ m =>
    rcases hdiff2 with ⟨ν, hν⟩
    let ν' : RatNormRelCochain (Δ[m + 1] ⊗ F) (prodSubcomplex (SSet.boundary (m + 1)) F) (q + m) :=
      ⟨(-1 : ℚ) ^ q • ratNormCup (Δ[m + 1] ⊗ F) (ratNormCochainMap (snd Δ[m + 1] F) q c₁.1) ν.1, fun σ hσ => by
        change (-1 : ℚ) ^ q * (_ * ν.1.1 ((Δ[m + 1] ⊗ F).map (backFace q m).op σ)) = 0; rw [ν.2 _ ((SSet.boundary (m + 1)).map (backFace q m).op hσ), mul_zero, mul_zero]⟩
    have hdν' : ratCoboundary (Δ[m + 1] ⊗ F) (q + m) ν'.1.1 = (ratNormCup (Δ[m + 1] ⊗ F) (ratNormCochainMap (snd Δ[m + 1] F) q c₁.1) η₂.1).1 -
        (ratRelCrossCochain (SSet.boundary (m + 1)) F (ratNormCup F c₁.1 c₂.1) (ratOmegaCochain (m + 1))).1.1 := by
      change ratCoboundary (Δ[m + 1] ⊗ F) (q + m) ((-1 : ℚ) ^ q • ratCochainCup (Δ[m + 1] ⊗ F) (ratCochainMap (snd Δ[m + 1] F) q c₁.1.1) ν.1.1) = _
      rw [map_smul, ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, show ratCoboundary F q c₁.1.1 = 0 from congrArg Subtype.val c₁.2,
        map_zero, ratCochainCup_zero_left, ratCochainCast_zero, zero_add, smul_smul, show (-1 : ℚ) ^ q * (-1 : ℚ) ^ q = 1 by rw [← mul_pow]; norm_num, one_smul]
      funext σ; change c₁.1.1 _ * (ratCoboundary (Δ[m + 1] ⊗ F) m ν.1.1 _) = c₁.1.1 _ * η₂.1.1 _ - (ratRelCrossCochain _ _ _ _).1.1 σ
      rw [show ratCoboundary (Δ[m + 1] ⊗ F) m ν.1.1 = η₂.1.1 - c2ω.1.1.1 from congrArg (fun z => z.1.1.1) hν]
      change c₁.1.1 _ * (η₂.1.1 _ - c2ω.1.1.1 _) = _; rw [mul_sub]; congr 1; exact congrFun hassoc σ
    exact (Submodule.Quotient.eq _).mpr (ratNormRel_mem_coboundaries _ ν' hdν')

private lemma ratNormRelCoboundaries_cup_left0 {p n : ℕ} {F : SSet.{0}} (c₁ : ratNormCocycles F 0)
    (z : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n) (hz : z ∈ ratNormRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n) :
    (⟨⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) 0 c₁.1) z.1.1, fun σ hσ => by
        change _ * z.1.1.1 ((Δ[p] ⊗ F).map (backFace 0 n).op σ) = 0; rw [z.1.2 _ ((SSet.boundary p).map (backFace 0 n).op hσ), mul_zero]⟩,
      ratNormRel_cup_cocycle _ _ (ratNormCochainMap_cocycle (snd Δ[p] F) c₁) (congrArg (fun u => u.1.1) z.2) _⟩ :
      ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + n)) ∈ ratNormRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + n) := by
  cases n with
  | zero =>
    rw [ratNormRelCoboundaries, Submodule.mem_bot] at hz ⊢
    exact Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by change _ * z.1.1.1 _ = 0; rw [show z.1.1.1 = 0 from congrArg (fun u => u.1.1.1) hz]; exact mul_zero _
  | succ m =>
    rcases hz with ⟨μ, hμ⟩
    let μ' : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + m) :=
      ⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) 0 c₁.1) μ.1, fun σ hσ => by
        change _ * μ.1.1 ((Δ[p] ⊗ F).map (backFace 0 m).op σ) = 0; rw [μ.2 _ ((SSet.boundary p).map (backFace 0 m).op hσ), mul_zero]⟩
    have hdμ' : ratCoboundary (Δ[p] ⊗ F) (0 + m) μ'.1.1 = (ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) 0 c₁.1) z.1.1).1 := by
      have h0 := ratCoboundary_ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) 0 c₁.1.1) μ.1.1
      change ratCoboundary (Δ[p] ⊗ F) (0 + m) (ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) 0 c₁.1.1) μ.1.1) = _
      rw [h0, ← ratCochainMap_coboundary, show ratCoboundary F 0 c₁.1.1 = 0 from congrArg Subtype.val c₁.2, map_zero, ratCochainCup_zero_left, ratCochainCast_zero, pow_zero, one_smul]
      funext σ; change 0 + c₁.1.1 _ * (ratCoboundary (Δ[p] ⊗ F) m μ.1.1 _) = c₁.1.1 _ * z.1.1.1 _
      rw [zero_add, show ratCoboundary (Δ[p] ⊗ F) m μ.1.1 = z.1.1.1 from congrArg (fun u => u.1.1.1) hμ]
    exact ratNormRel_mem_coboundaries _ μ' hdμ'

private lemma ratNormCup_horiz_vert_finish {p q : ℕ} {F : SSet.{0}}
    (c₁ : ratNormCocycles F 0) (c₂ : ratNormCocycles F q)
    (c1ω : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) p)
    (hc1ω : ∀ w : (Δ[p] ⊗ F) _⦋p⦌, c1ω.1.1.1 w =
        c₁.1.1 (F.map (frontFace 0 p).op (F.map (simplexCast (Nat.zero_add p)).op w.2)) *
        (ratOmegaCochain p).1.1 (Δ[p].map (backFace 0 p).op (Δ[p].map (simplexCast (Nat.zero_add p)).op w.1)))
    (hbd_c1ωc2 : ratNormCup (Δ[p] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1) ∈
      RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q))
    (hcoc_c1ωc2 : ratNormRelCoboundary _ _ (p + q) ⟨ratNormCup (Δ[p] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_c1ωc2⟩ = 0) :
    ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.add_comm p q)
      (ratNormRelCohomologyMk _ _ (p + q) ⟨⟨ratNormCup (Δ[p] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_c1ωc2⟩, hcoc_c1ωc2⟩) =
      (-1 : ℚ) ^ (p * q) • ratCrossOmegaEquiv p q F
        (ratNormCohomologyCast F (Nat.zero_add q) (ratNormCohomologyCup F (ratNormCohomologyMk F 0 c₁) (ratNormCohomologyMk F q c₂))) := by
  let zL₀ : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q) :=
    ⟨ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) c₂.1, ratLeftCross_cocycle p q F c₂⟩
  let zL := ratNormRelCocycleCast (Nat.add_comm p q) zL₀
  let zR : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
    ⟨ratRelCrossCochain (SSet.boundary p) F c₂.1 (ratOmegaCochain p), ratRelCross_cocycle p q F c₂⟩
  have hzL_eq : ratNormRelCohomologyMk _ _ (q + p) zL = ratNormRelCohomologyMk _ _ (q + p) ((-1 : ℚ) ^ (p * q) • zR) :=
    ((ratNormRelCohomologyCast_mk (Nat.add_comm p q) zL₀).symm.trans (ratCrossOmega_left_eq_right p q F c₂)).trans
      (map_smul (ratNormRelCohomologyMk _ _ (q + p)) ((-1 : ℚ) ^ (p * q)) zR).symm
  let zCup : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + (q + p)) :=
    ⟨⟨ratNormCup (Δ[p] ⊗ F) (ratNormCochainMap (snd Δ[p] F) 0 c₁.1) (zL - (-1 : ℚ) ^ (p * q) • zR).1.1, fun σ hσ => by
      change _ * (zL - (-1 : ℚ) ^ (p * q) • zR).1.1.1 ((Δ[p] ⊗ F).map (backFace 0 (q + p)).op σ) = 0
      rw [(zL - (-1 : ℚ) ^ (p * q) • zR).1.2 _ ((SSet.boundary p).map (backFace 0 (q + p)).op hσ), mul_zero]⟩,
    ratNormRel_cup_cocycle _ _ (ratNormCochainMap_cocycle (snd Δ[p] F) c₁) (congrArg (fun u => u.1.1) (zL - (-1 : ℚ) ^ (p * q) • zR).2) _⟩
  have hcup_mem : zCup ∈ ratNormRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + (q + p)) :=
    ratNormRelCoboundaries_cup_left0 c₁ (zL - (-1 : ℚ) ^ (p * q) • zR) ((Submodule.Quotient.eq _).mp hzL_eq)
  let c12 : ratNormCocycles F q := ⟨⟨ratCochainCast F (Nat.zero_add q) (ratNormCup F c₁.1 c₂.1).1, ratCochainCast_mem_norm F _ (ratNormCup F c₁.1 c₂.1).2⟩,
    Subtype.ext <| (show ∀ (N : ℕ) (h : 0 + q = N), ratCoboundary F N (ratCochainCast F h (ratNormCup F c₁.1 c₂.1).1) = 0 by
      rintro _ rfl; rw [ratCochainCast_refl]; change ratCoboundary F (0 + q) (ratCochainCup F c₁.1.1 c₂.1.1) = 0
      rw [ratCoboundary_ratCochainCup, show ratCoboundary F 0 c₁.1.1 = 0 from congrArg Subtype.val c₁.2,
        show ratCoboundary F q c₂.1.1 = 0 from congrArg Subtype.val c₂.2]; simp) q (Nat.zero_add q)⟩
  have hc12_eq : ratNormCohomologyCast F (Nat.zero_add q) (ratNormCohomologyCup F (ratNormCohomologyMk F 0 c₁) (ratNormCohomologyMk F q c₂)) = ratNormCohomologyMk F q c12 :=
    (show ∀ (N : ℕ) (hN : 0 + q = N) (u : ratNormCocycles F N), u.1.1 = ratCochainCast F hN (ratNormCup F c₁.1 c₂.1).1 →
        ratNormCohomologyCast F hN (ratNormCohomologyMk F (0 + q) ⟨ratNormCup F c₁.1 c₂.1, _⟩) = ratNormCohomologyMk F N u by
      rintro _ rfl u hu; rw [ratCochainCast_refl] at hu; exact congrArg (ratNormCohomologyMk F _) (Subtype.ext (Subtype.ext hu.symm))) q (Nat.zero_add q) c12 rfl
  rw [hc12_eq]
  apply (ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.zero_add (q + p)).symm).injective
  rw [ratNormRelCohomologyCast_trans, map_smul, ratNormRelCohomologyCast_mk]
  change ratNormRelCohomologyMk _ _ _ _ = (-1 : ℚ) ^ (p * q) • ratNormRelCohomologyCast _ _ _
    (ratNormRelCohomologyMk _ _ _ ⟨ratRelCrossCochain (SSet.boundary p) F c12.1 (ratOmegaCochain p), ratRelCross_cocycle p q F c12⟩)
  rw [ratNormRelCohomologyCast_mk, ← map_smul]
  let cA : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q) :=
    ⟨⟨ratNormCup (Δ[p] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_c1ωc2⟩, hcoc_c1ωc2⟩
  let cB : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
    ⟨ratRelCrossCochain (SSet.boundary p) F c12.1 (ratOmegaCochain p), ratRelCross_cocycle p q F c12⟩
  let zLHS1 := ratNormRelCocycleCast (by omega : p + q = 0 + (q + p)) cA
  let zLHS2 := ratNormRelCocycleCast (Nat.zero_add (q + p)).symm cB
  have heq_coc : zLHS1 - (-1 : ℚ) ^ (p * q) • zLHS2 = zCup := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext σ
    have h1 := ratNormRelCocycleCast_apply (by omega : p + q = 0 + (q + p)) cA σ
    have h2 := ratNormRelCocycleCast_apply (Nat.zero_add (q + p)).symm cB σ
    have hzLv : ∀ w : (Δ[p] ⊗ F) _⦋q + p⦌, zL.1.1.1 w =
        (ratOmegaCochain p).1.1 (Δ[p].map (frontFace p q).op (Δ[p].map (simplexCast (Nat.add_comm p q)).op w.1)) *
        c₂.1.1 (F.map (backFace p q).op (F.map (simplexCast (Nat.add_comm p q)).op w.2)) :=
      fun w => ratNormRelCocycleCast_apply (Nat.add_comm p q) zL₀ w
    have hc12v : ∀ s : F _⦋q⦌, c12.1.1 s = c₁.1.1 (F.map (frontFace 0 q).op (F.map (simplexCast (Nat.zero_add q)).op s)) *
        c₂.1.1 (F.map (backFace 0 q).op (F.map (simplexCast (Nat.zero_add q)).op s)) :=
      fun s => ratCochainCast_apply F (Nat.zero_add q) (ratNormCup F c₁.1 c₂.1).1 s
    have hT1 : cA.1.1.1 ((Δ[p] ⊗ F).map (simplexCast (by omega : p + q = 0 + (q + p))).op σ) =
        c₁.1.1 (F.map (frontFace 0 (q + p)).op σ.2) * zL.1.1.1 ((Δ[p] ⊗ F).map (backFace 0 (q + p)).op σ) := by
      change c1ω.1.1.1 _ * c₂.1.1 _ = _
      rw [hc1ω, hzLv, mul_assoc]; congr 1
      · simp only [prod_map_snd, sset_map_comp_op]; exact congrArg c₁.1.1 (sset_map_eq F (by ext i; fin_cases i; rfl) σ.2)
      · congr 1; simp only [prod_map_snd, prod_snd_app, sset_map_comp_op]; exact congrArg c₂.1.1 (sset_map_eq F (by ext i; change p + i.1 = 0 + (p + i.1); omega) σ.2)
    have hT2 : (-1 : ℚ) ^ (p * q) * cB.1.1.1 ((Δ[p] ⊗ F).map (simplexCast (Nat.zero_add (q + p)).symm).op σ) =
        c₁.1.1 (F.map (frontFace 0 (q + p)).op σ.2) * ((-1 : ℚ) ^ (p * q) * zR.1.1.1 ((Δ[p] ⊗ F).map (backFace 0 (q + p)).op σ)) := by
      change (-1 : ℚ) ^ (p * q) * (c12.1.1 _ * (ratOmegaCochain p).1.1 _) = c₁.1.1 _ * ((-1 : ℚ) ^ (p * q) * (c₂.1.1 _ * (ratOmegaCochain p).1.1 _))
      rw [hc12v, show ∀ a b c d : ℚ, a * (b * c * d) = b * (a * (c * d)) from fun _ _ _ _ => by ring]; congr 1
      · simp only [prod_map_snd, prod_snd_app, sset_map_comp_op]; exact congrArg c₁.1.1 (sset_map_eq F (by ext i; fin_cases i; rfl) σ.2)
      · congr 1; congr 1
        · simp only [prod_map_snd, prod_snd_app, sset_map_comp_op]; exact congrArg c₂.1.1 (sset_map_eq F (by ext i; change 0 + i.1 = 0 + i.1; rfl) σ.2)
        · simp only [sset_map_comp_op]; exact congrArg (ratOmegaCochain p).1.1 (sset_map_eq Δ[p] (by ext i; change q + i.1 = 0 + (q + i.1); omega) σ.1)
    calc (zLHS1 - (-1 : ℚ) ^ (p * q) • zLHS2).1.1.1 σ
        = zLHS1.1.1.1 σ - (-1 : ℚ) ^ (p * q) * zLHS2.1.1.1 σ := rfl
      _ = _ := congrArg₂ (fun a b => a - (-1 : ℚ) ^ (p * q) * b) h1 h2
      _ = _ := congrArg₂ (· - ·) hT1 hT2
      _ = zCup.1.1.1 σ := (mul_sub _ _ _).symm
  exact (Submodule.Quotient.eq _).mpr (heq_coc.symm ▸ hcup_mem)

private lemma ratNormCup_horiz_vert_rel {p q : ℕ} {F : SSet.{0}}
    (η₁ : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) p)
    (hη₁ : ratNormRelCoboundary _ _ p η₁ = 0) (η₂ : RatNormCochain (Δ[p] ⊗ F) q)
    (c₁ : ratNormCocycles F 0) (c₂ : ratNormCocycles F q)
    (h₁ : ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.zero_add p).symm
      (ratNormRelCohomologyMk _ _ p ⟨η₁, hη₁⟩) = ratCrossOmegaEquiv p 0 F (ratNormCohomologyMk F 0 c₁))
    (hη₂_coc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)) F) q η₂) = 0)
    (h₂ : ratNormCohomologyMk F q ⟨ratNormCochainMap ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)) F) q η₂, hη₂_coc⟩ = ratNormCohomologyMk F q c₂)
    (hbd : ratNormCup (Δ[p] ⊗ F) η₁.1 η₂ ∈ RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q))
    (hcoc : ratNormRelCoboundary _ _ (p + q) ⟨ratNormCup (Δ[p] ⊗ F) η₁.1 η₂, hbd⟩ = 0) :
    ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.add_comm p q)
      (ratNormRelCohomologyMk _ _ (p + q) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁.1 η₂, hbd⟩, hcoc⟩) =
      (-1 : ℚ) ^ (p * q) • ratCrossOmegaEquiv p q F
        (ratNormCohomologyCast F (Nat.zero_add q) (ratNormCohomologyCup F (ratNormCohomologyMk F 0 c₁) (ratNormCohomologyMk F q c₂))) := by
  have hback_last : ∀ σ : (Δ[p] ⊗ F) _⦋p + q⦌, η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p q).op σ) ≠ 0 →
      (Δ[p] ⊗ F).map (backFace p q).op σ = ((prodZeroIso F).inv ≫ mapProd (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)) F).app (op ⦋q⦌) (F.map (backFace p q).op σ.2) := by
    intro σ hne
    have hnb : ((Δ[p] ⊗ F).map (frontFace p q).op σ).1 ∉ (SSet.boundary p).obj (op ⦋p⦌) := fun hb => hne (η₁.2 _ hb)
    rw [SSet.mem_boundary_iff_notMem_range] at hnb; push Not at hnb
    have hp_last : σ.1 ⟨p, by omega⟩ = Fin.last p :=
      fin_monotone_surj_eq_id _ (SSet.stdSimplex.monotone_apply (Δ[p].map (frontFace p q).op σ.1)) hnb (Fin.last p)
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
    have hge : σ.1 ⟨p, by omega⟩ ≤ σ.1 ⟨p + i.1, by omega⟩ := SSet.stdSimplex.monotone_apply σ.1 (show (⟨p, by omega⟩ : Fin (p + q + 1)) ≤ ⟨p + i.1, by omega⟩ by change p ≤ p + i.1; omega)
    exact le_antisymm (Fin.le_last _) (hp_last ▸ hge)
  have hbd_η1c2 : ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1) ∈
      RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q) := fun σ hσ => by
    change η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p q).op σ) * _ = 0; rw [η₁.2 _ ((SSet.boundary p).map (frontFace p q).op hσ), zero_mul]
  have hcoc_η1c2 : ratNormRelCoboundary _ _ (p + q) ⟨ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_η1c2⟩ = 0 :=
    ratNormRel_cup_cocycle _ _ (congrArg (fun z => z.1.1) hη₁) (ratNormCochainMap_cocycle (snd Δ[p] F) c₂) hbd_η1c2
  have hstep1 : ratNormRelCohomologyMk _ _ (p + q) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁.1 η₂, hbd⟩, hcoc⟩ =
      ratNormRelCohomologyMk _ _ (p + q) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_η1c2⟩, hcoc_η1c2⟩ := by
    have hdiff := (Submodule.Quotient.eq _).mp h₂
    cases q with
    | zero =>
      rw [ratNormCoboundaries, Submodule.mem_bot] at hdiff; refine ratNormRel_eq_of_val _ _ (funext fun σ => ?_)
      change η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p 0).op σ) * η₂.1 _ = η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p 0).op σ) * c₂.1.1 _
      by_cases hne : η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p 0).op σ) = 0
      · rw [hne, zero_mul, zero_mul]
      · rw [hback_last σ hne]; congr 1; exact eq_of_sub_eq_zero (congrFun (congrArg (fun z => z.1.1) hdiff) _)
    | succ m =>
      rcases hdiff with ⟨β, hβ⟩
      let μ : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + m) :=
        ⟨(-1 : ℚ) ^ p • ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) m β), fun σ hσ => by
          change (-1 : ℚ) ^ p * (η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p m).op σ) * _) = 0; rw [η₁.2 _ ((SSet.boundary p).map (frontFace p m).op hσ), zero_mul, mul_zero]⟩
      have hdμ : ratCoboundary (Δ[p] ⊗ F) (p + m) μ.1.1 =
          (ratNormCup (Δ[p] ⊗ F) η₁.1 η₂).1 - (ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) (m + 1) c₂.1)).1 := by
        have hd0 : ratCoboundary (Δ[p] ⊗ F) (p + m) μ.1.1 = ratCochainCup (Δ[p] ⊗ F) η₁.1.1 (ratCochainMap (snd Δ[p] F) (m + 1) (ratCoboundary F m β.1)) := by
          change ratCoboundary (Δ[p] ⊗ F) (p + m) ((-1 : ℚ) ^ p • ratCochainCup (Δ[p] ⊗ F) η₁.1.1 (ratCochainMap (snd Δ[p] F) m β.1)) = _
          rw [map_smul, ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, show ratCoboundary (Δ[p] ⊗ F) p η₁.1.1 = 0 from congrArg (fun z => z.1.1) hη₁,
            ratCochainCup_zero_left, ratCochainCast_zero, zero_add, smul_smul, show (-1 : ℚ) ^ p * (-1 : ℚ) ^ p = 1 by rw [← mul_pow]; norm_num, one_smul]
        rw [hd0]; funext σ; change η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p (m + 1)).op σ) * (ratCoboundary F m β.1) _ = _ * _ - _ * _
        by_cases hne : η₁.1.1 ((Δ[p] ⊗ F).map (frontFace p (m + 1)).op σ) = 0
        · rw [hne, zero_mul, zero_mul, zero_mul, sub_self]
        · rw [hback_last σ hne, ← mul_sub]; congr 1; exact congrFun (congrArg (fun z => z.1.1) hβ) _
      exact (Submodule.Quotient.eq _).mpr (ratNormRel_mem_coboundaries _ μ hdμ)
  rw [hstep1]
  let c1ω₀ : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (0 + p) :=
    ⟨ratRelCrossCochain (SSet.boundary p) F c₁.1 (ratOmegaCochain p), ratRelCross_cocycle p 0 F c₁⟩
  let c1ω : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) p := ratNormRelCocycleCast (Nat.zero_add p) c1ω₀
  have h1' : ratNormRelCohomologyMk _ _ p ⟨η₁, hη₁⟩ = ratNormRelCohomologyMk _ _ p c1ω := by
    have := congrArg (ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.zero_add p)) h₁
    rw [ratNormRelCohomologyCast_trans] at this; exact this.trans (ratNormRelCohomologyCast_mk (Nat.zero_add p) _)
  have hbd_c1ωc2 : ratNormCup (Δ[p] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1) ∈
      RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q) := fun σ hσ => by
    change c1ω.1.1.1 ((Δ[p] ⊗ F).map (frontFace p q).op σ) * _ = 0; rw [c1ω.1.2 _ ((SSet.boundary p).map (frontFace p q).op hσ), zero_mul]
  have hcoc_c1ωc2 : ratNormRelCoboundary _ _ (p + q) ⟨_, hbd_c1ωc2⟩ = 0 :=
    ratNormRel_cup_cocycle _ _ (congrArg (fun z => z.1.1) c1ω.2) (ratNormCochainMap_cocycle (snd Δ[p] F) c₂) hbd_c1ωc2
  have hstep2 : ratNormRelCohomologyMk _ _ (p + q) ⟨⟨ratNormCup (Δ[p] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[p] F) q c₂.1), hbd_η1c2⟩, hcoc_η1c2⟩ =
      ratNormRelCohomologyMk _ _ (p + q) ⟨⟨_, hbd_c1ωc2⟩, hcoc_c1ωc2⟩ := by
    have hdiff1 := (Submodule.Quotient.eq _).mp h1'
    cases p with
    | zero =>
      rw [ratNormRelCoboundaries, Submodule.mem_bot] at hdiff1
      exact ratNormRel_eq_of_val _ _ (by change ratCochainCup (Δ[0] ⊗ F) η₁.1.1 _ = _; rw [eq_of_sub_eq_zero (congrArg (fun z => z.1.1.1) hdiff1)]; rfl)
    | succ m =>
      rcases hdiff1 with ⟨ν, hν⟩
      let ν' : RatNormRelCochain (Δ[m + 1] ⊗ F) (prodSubcomplex (SSet.boundary (m + 1)) F) (m + q) :=
        ⟨ratNormCup (Δ[m + 1] ⊗ F) ν.1 (ratNormCochainMap (snd Δ[m + 1] F) q c₂.1), fun σ hσ => by
          change ν.1.1 ((Δ[m + 1] ⊗ F).map (frontFace m q).op σ) * _ = 0; rw [ν.2 _ ((SSet.boundary (m + 1)).map (frontFace m q).op hσ), zero_mul]⟩
      have hdν' : ratCochainCast _ (Nat.add_right_comm m 1 q).symm (ratCoboundary (Δ[m + 1] ⊗ F) (m + q) ν'.1.1) =
          (ratNormCup (Δ[m + 1] ⊗ F) η₁.1 (ratNormCochainMap (snd Δ[m + 1] F) q c₂.1)).1 -
            (ratNormCup (Δ[m + 1] ⊗ F) c1ω.1.1 (ratNormCochainMap (snd Δ[m + 1] F) q c₂.1)).1 := by
        change ratCochainCast _ _ (ratCoboundary (Δ[m + 1] ⊗ F) (m + q) (ratCochainCup (Δ[m + 1] ⊗ F) ν.1.1 (ratCochainMap (snd Δ[m + 1] F) q c₂.1.1))) = _
        rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, show ratCoboundary F q c₂.1.1 = 0 from congrArg Subtype.val c₂.2,
          map_zero, ratCochainCup_zero_right, smul_zero, add_zero, ratCochainCast_trans, ratCochainCast_refl]
        funext σ; change (ratCoboundary (Δ[m + 1] ⊗ F) m ν.1.1 _) * c₂.1.1 _ = η₁.1.1 _ * c₂.1.1 _ - c1ω.1.1.1 _ * c₂.1.1 _
        rw [show ratCoboundary (Δ[m + 1] ⊗ F) m ν.1.1 = η₁.1.1 - c1ω.1.1.1 from congrArg (fun z => z.1.1.1) hν]; exact sub_mul _ _ _
      refine (Submodule.Quotient.eq _).mpr ((show ∀ (N : ℕ) (hN : m + q + 1 = N) (u : ratNormRelCocycles (Δ[m + 1] ⊗ F) (prodSubcomplex (SSet.boundary (m + 1)) F) N),
          ratCochainCast _ hN (ratCoboundary (Δ[m + 1] ⊗ F) (m + q) ν'.1.1) = u.1.1.1 → u ∈ ratNormRelCoboundaries _ _ N by
        rintro _ rfl u hu; rw [ratCochainCast_refl] at hu; exact ratNormRel_mem_coboundaries u ν' hu) (m + 1 + q) (Nat.add_right_comm m 1 q).symm _ hdν')
  rw [hstep2]; exact ratNormCup_horiz_vert_finish c₁ c₂ c1ω (fun w => ratNormRelCocycleCast_apply (Nat.zero_add p) c1ω₀ w) hbd_c1ωc2 hcoc_c1ωc2

/-- **Vertical × Vertical product on `E_1`:** on `E_1^{0, q₁} × E_1^{0, q₂} → E_1^{0, q₁ + q₂}`,
`ratE1FunEquiv` intertwines `eMul 1` with `ratNormCohomologyCup F`. -/
theorem ratE1FunEquiv_mul_vert_vert {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (q₁ q₂ : ℕ) (x₁ : (ratSerreDGA p).E 1 0 q₁) (x₂ : (ratSerreDGA p).E 1 0 q₂) (b : B.nonDegenerate 0) :
    ratE1FunEquiv T 0 (q₁ + q₂) ((ratSerreDGA p).eMul 1 x₁ x₂) b =
      ratNormCohomologyCup F (ratE1FunEquiv T 0 q₁ x₁ b) (ratE1FunEquiv T 0 q₂ x₂ b) := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  have hω0 : ∀ x : Δ[0] _⦋0⦌, (ratOmegaCochain 0).1.1 x = 1 := fun x => if_pos (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega))
  have hpull : ∀ (q : ℕ) (α : (ratSerreDGA p).Z 1 0 (0 + q)),
      ∃ hcoc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ (T.triv b.1).inv ≫ simplexPullbackMap p b.1) q
          ⟨ratCochainCast E (Nat.zero_add q) α.1.1, ratCochainCast_mem_norm E _ α.1.2⟩) = 0,
        ratNormCohomologyMk F q ⟨_, hcoc⟩ = ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α) b := fun q α => by
    have hcoc : ratNormCoboundary F q (ratNormCochainMap ((prodZeroIso F).inv ≫ (T.triv b.1).inv ≫ simplexPullbackMap p b.1) q
        ⟨ratCochainCast E (Nat.zero_add q) α.1.1, ratCochainCast_mem_norm E _ α.1.2⟩) = 0 := Subtype.ext <| funext fun s =>
      (show ∀ (N : ℕ) (hN : 0 + q = N) (w : F _⦋N + 1⦌),
          ratCoboundary F N (ratCochainMap ((prodZeroIso F).inv ≫ (T.triv b.1).inv ≫ simplexPullbackMap p b.1) N (ratCochainCast E hN α.1.1)) w = 0 by
        rintro _ rfl w; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]
        exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p b α)) ((T.triv b.1).inv.app _ ((prodZeroIso F).inv.app _ w))) q (Nat.zero_add q) s
    refine ⟨hcoc, (ratCrossOmegaEquiv 0 q F).injective ?_⟩; rw [ratCrossOmegaEquiv_e1FunEquiv]
    refine (ratTrivRel_cast_pullback_mk T (Nat.zero_add q) b α ⟨ratRelCrossCochain (SSet.boundary 0) F _ (ratOmegaCochain 0), ratRelCross_cocycle 0 q F ⟨_, hcoc⟩⟩ ?_).symm
    funext σ; change (ratCochainMap ((prodZeroIso F).inv ≫ (T.triv b.1).inv ≫ simplexPullbackMap p b.1) q (ratCochainCast E (Nat.zero_add q) α.1.1))
        (F.map (frontFace q 0).op σ.2) * (ratOmegaCochain 0).1.1 _ = _
    rw [hω0, mul_one, frontFace_zero_right, op_id, show F.map (𝟙 (op ⦋q⦌)) σ.2 = σ.2 by simp]
    have hσ0 : ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2 : (Δ[0] ⊗ F) _⦋q⦌) = σ := Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
    change ratCochainCast E (Nat.zero_add q) α.1.1 (((T.triv b.1).inv ≫ simplexPullbackMap p b.1).app (op ⦋q⦌) ((prodZeroIso F).inv.app (op ⦋q⦌) σ.2)) = _; rw [hσ0]
    exact (show ∀ (N : ℕ) (hN : 0 + q = N) (w : (Δ[0] ⊗ F) _⦋N⦌),
        ratCochainCast E hN α.1.1 (((T.triv b.1).inv ≫ simplexPullbackMap p b.1).app (op ⦋N⦌) w) =
          ratCochainCast (Δ[0] ⊗ F) hN (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (0 + q) α.1.1) w by
      rintro _ rfl w; rw [ratCochainCast_refl, ratCochainCast_refl]; rfl) q (Nat.zero_add q) σ
  obtain ⟨hc1, h1⟩ := hpull q₁ α₁; obtain ⟨hc2, h2⟩ := hpull q₂ α₂
  change ratE1FunEquiv T 0 (q₁ + q₂) ((ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 0 (0 + q₁) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q₂) α₂)) b =
    ratNormCohomologyCup F (ratE1FunEquiv T 0 q₁ ((ratSerreDGA p).pageMk 1 0 (0 + q₁) α₁) b) (ratE1FunEquiv T 0 q₂ ((ratSerreDGA p).pageMk 1 0 (0 + q₂) α₂) b)
  rw [← h1, ← h2]
  have hmul_mk : (ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 0 (0 + q₁) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q₂) α₂) =
      (ratSerreDGA p).pageMk 1 0 (0 + (q₁ + q₂)) ⟨(ratSerreDGA p).castA (by omega : (0 + q₁) + (0 + q₂) = 0 + (q₁ + q₂)) ((ratSerreDGA p).mul α₁.1 α₂.1),
        (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).mul_mem_Z α₁.2 α₂.2)⟩ := by
    change (ratSerreDGA p).pageCast 1 rfl (by omega) ((ratSerreDGA p).pageMul 1 ((ratSerreDGA p).pageMk 1 0 (0 + q₁) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q₂) α₂)) = _
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk]
  obtain ⟨hc12, h12⟩ := hpull (q₁ + q₂) ⟨(ratSerreDGA p).castA (by omega : (0 + q₁) + (0 + q₂) = 0 + (q₁ + q₂)) ((ratSerreDGA p).mul α₁.1 α₂.1),
    (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).mul_mem_Z α₁.2 α₂.2)⟩
  rw [hmul_mk, ← h12]; refine congrArg (ratNormCohomologyMk F (q₁ + q₂)) (Subtype.ext <| Subtype.ext <| funext fun s => ?_)
  let φ := (prodZeroIso F).inv ≫ (T.triv b.1).inv ≫ simplexPullbackMap p b.1; let t := φ.app (op ⦋q₁ + q₂⦌) s
  change ((ratSerreDGA p).castA (by omega : (0 + q₁) + (0 + q₂) = 0 + (q₁ + q₂)) ((ratSerreDGA p).mul α₁.1 α₂.1)).1 (E.map (simplexCast (Nat.zero_add _)).op t) =
    α₁.1.1 (E.map (simplexCast (Nat.zero_add q₁)).op (φ.app (op ⦋q₁⦌) (F.map (frontFace q₁ q₂).op s))) *
      α₂.1.1 (E.map (simplexCast (Nat.zero_add q₂)).op (φ.app (op ⦋q₂⦌) (F.map (backFace q₁ q₂).op s)))
  rw [ratSerreDGA_castA_val]; change α₁.1.1 _ * α₂.1.1 _ = _; rw [nat_app φ, nat_app φ]; congr 1
  · rw [sset_map_comp_op, sset_map_comp_op, sset_map_comp_op]; exact congrArg α₁.1.1 (sset_map_eq E (by ext i; rfl) t)
  · rw [sset_map_comp_op, sset_map_comp_op, sset_map_comp_op]; exact congrArg α₂.1.1 (sset_map_eq E (by ext i; change 0 + q₁ + i.1 = q₁ + i.1; omega) t)

private lemma ratTriv_horiz_cocycle {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r : ℕ} (α : (ratSerreDGA p).Z 1 r (r + 0)) (b : B.nonDegenerate r) (c : ratNormCocycles F 0)
    (hc : ⟦c⟧ = ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) α) b) :
    let η : RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) r :=
      ⟨ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) α.1, fun σ hσ =>
        ratPullback_mem_rel p b.1 α.2.1 _ (by change ((T.triv b.1).inv.app _ σ).1.2 ∈ (SSet.boundary r).obj _; rw [triv_inv_fst]; exact hσ)⟩
    ∃ hη : ratNormRelCoboundary _ _ r η = 0,
      ratNormRelCohomologyCast (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (Nat.zero_add r).symm
        (ratNormRelCohomologyMk _ _ r ⟨η, hη⟩) = ratCrossOmegaEquiv r 0 F (ratNormCohomologyMk F 0 c) := by
  intro η
  have hη : ratNormRelCoboundary _ _ r η = 0 := Subtype.ext <| Subtype.ext <| by
    change ratCoboundary (Δ[r] ⊗ F) r (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) r α.1.1) = 0
    rw [← ratCochainMap_coboundary]; funext σ; exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p b α)) ((T.triv b.1).inv.app _ σ)
  refine ⟨hη, ?_⟩
  change _ = ratCrossOmegaEquiv r 0 F ⟦c⟧; rw [hc, ratCrossOmegaEquiv_e1FunEquiv, ratNormRelCohomologyCast_mk]
  exact (ratTrivRel_cast_pullback_mk T (Nat.add_comm r 0) b α (ratNormRelCocycleCast (Nat.zero_add r).symm ⟨η, hη⟩) (ratNormRelCocycleCast_val _ _)).symm

/-- **Vertical × Horizontal product on `E_1`:** on `E_1^{0, q} × E_1^{r, 0} → E_1^{r, q}` (with trivial
rational monodromy in degree `q`), `ratE1FunEquiv` intertwines `eMul 1` with `ratNormCohomologyCup F`. -/
theorem ratE1FunEquiv_mul_vert_horiz {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (q r : ℕ) (hTq : HasRatTrivialMonodromyAt T q)
    (x₁ : (ratSerreDGA p).E 1 0 q) (x₂ : (ratSerreDGA p).E 1 r 0) (b : B.nonDegenerate r) :
    ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (Nat.zero_add r) (by omega) ((ratSerreDGA p).eMul 1 x₁ x₂)) b =
      ratNormCohomologyCup F (ratE1FunEquiv T 0 q x₁ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op b.1, mem_nonDegenerate_zero B _⟩)
        (ratE1FunEquiv T r 0 x₂ b) := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  let η₁ : RatNormCochain (Δ[r] ⊗ F) q := ⟨ratCochainCast _ (Nat.zero_add q) (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (0 + q) α₁.1).1,
    ratCochainCast_mem_norm _ _ (ratNormCochainMap _ (0 + q) α₁.1).2⟩
  let η₂ : RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) r :=
    ⟨ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) α₂.1, fun σ hσ =>
      ratPullback_mem_rel p b.1 α₂.2.1 _ (by change ((T.triv b.1).inv.app _ σ).1.2 ∈ (SSet.boundary r).obj _; rw [triv_inv_fst]; exact hσ)⟩
  obtain ⟨hη₁_coc, hη₁_eq⟩ := ratPullback_vertex_eq T hTq α₁ b.1 (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0)
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α₁) ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op b.1, mem_nonDegenerate_zero B _⟩)
  obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep (ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) α₂) b)
  obtain ⟨hη₂, h2⟩ := ratTriv_horiz_cocycle T α₂ b c₂ hc₂
  have hbd : ratNormCup (Δ[r] ⊗ F) η₁ η₂.1 ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) := fun σ hσ => by
    change _ * η₂.1.1 ((Δ[r] ⊗ F).map (backFace q r).op σ) = 0; rw [η₂.2 _ ((SSet.boundary r).map (backFace q r).op hσ), mul_zero]
  have hmul_Z : (ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1) ∈ (ratSerreDGA p).Z 1 r (r + q) :=
    (show ∀ (p' : ℕ) (hp : 0 + r = p'), (ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = p' + q) ((ratSerreDGA p).mul α₁.1 α₂.1) ∈ (ratSerreDGA p).Z 1 p' (p' + q) by
      rintro _ rfl; exact (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).mul_mem_Z α₁.2 α₂.2)) r (Nat.zero_add r)
  have hval : (ratNormCup (Δ[r] ⊗ F) η₁ η₂.1).1 = ratCochainCast (Δ[r] ⊗ F) (Nat.add_comm r q)
      (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q)
        ((ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1)).1) := by
    funext σ; let φ := (T.triv b.1).inv ≫ simplexPullbackMap p b.1; let α₁' : RatNormCochain E (0 + q) := α₁.1; let α₂' : RatNormCochain E (r + 0) := α₂.1
    change α₁'.1 (φ.app (op ⦋0 + q⦌) ((Δ[r] ⊗ F).map (simplexCast (Nat.zero_add q)).op ((Δ[r] ⊗ F).map (frontFace q r).op σ))) *
        α₂'.1 (φ.app (op ⦋r⦌) ((Δ[r] ⊗ F).map (backFace q r).op σ)) =
      ((ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1)).1 (φ.app (op ⦋r + q⦌) ((Δ[r] ⊗ F).map (simplexCast (Nat.add_comm r q)).op σ))
    rw [ratSerreDGA_castA_val]; change α₁'.1 _ * α₂'.1 _ = α₁'.1 _ * α₂'.1 _
    rw [nat_app φ, nat_app φ, nat_app φ, nat_app φ]; congr 1
    · simp only [sset_map_comp_op]; exact congrArg α₁'.1 (sset_map_eq E (by ext i; rfl) _)
    · simp only [sset_map_comp_op]; exact congrArg α₂'.1 (sset_map_eq E (by ext i; change q + i.1 = 0 + q + i.1; omega) _)
  have hcoc : ratNormRelCoboundary _ _ (q + r) ⟨ratNormCup (Δ[r] ⊗ F) η₁ η₂.1, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change ratCoboundary (Δ[r] ⊗ F) (q + r) (ratNormCup (Δ[r] ⊗ F) η₁ η₂.1).1 = 0; rw [hval]
    exact (show ∀ (N : ℕ) (hN : r + q = N), ratCoboundary (Δ[r] ⊗ F) N (ratCochainCast _ hN
        (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) ((ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1)).1)) = 0 by
      rintro _ rfl; rw [ratCochainCast_refl, ← ratCochainMap_coboundary]; funext σ
      exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p b ⟨_, hmul_Z⟩)) ((T.triv b.1).inv.app _ σ)) (q + r) (Nat.add_comm r q)
  have hmul_mk : (ratSerreDGA p).pageCast 1 (Nat.zero_add r) (by omega) ((ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 0 (0 + q) α₁) ((ratSerreDGA p).pageMk 1 r (r + 0) α₂)) =
      (ratSerreDGA p).pageMk 1 r (r + q) ⟨_, hmul_Z⟩ := by
    change (ratSerreDGA p).pageCast 1 (Nat.zero_add r) (by omega) ((ratSerreDGA p).pageCast 1 rfl (by omega) ((ratSerreDGA p).pageMul 1 _ _)) = _
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]; congr 1; exact Subtype.ext (ratSerreDGA_castA_trans p _ _ _)
  apply (ratCrossOmegaEquiv r q F).injective
  change ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (Nat.zero_add r) (by omega)
    ((ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 0 (0 + q) α₁) ((ratSerreDGA p).pageMk 1 r (r + 0) α₂))) b) =
    ratCrossOmegaEquiv r q F (ratNormCohomologyCup F (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α₁) _) (ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) α₂) b))
  rw [ratCrossOmegaEquiv_e1FunEquiv, hmul_mk, ratTrivRel_cast_pullback_mk T (Nat.add_comm r q) b ⟨_, hmul_Z⟩ ⟨⟨ratNormCup (Δ[r] ⊗ F) η₁ η₂.1, hbd⟩, hcoc⟩ hval,
    ratNormCup_vert_horiz_rel η₁ η₂ hη₂ c₁ c₂ hη₁_coc (hη₁_eq.trans hc₁.symm) h2 hbd hcoc]; change ratCrossOmegaEquiv r q F (ratNormCohomologyCup F ⟦c₁⟧ ⟦c₂⟧) = _; rw [hc₁, hc₂]

/-- **Horizontal × Vertical product on `E_1`:** on `E_1^{r, 0} × E_1^{0, q} → E_1^{r, q}` (with trivial
rational monodromy in degree `q`), `ratE1FunEquiv` picks up the Koszul sign `(-1)^(r * q)`. -/
theorem ratE1FunEquiv_mul_horiz_vert {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (hTq : HasRatTrivialMonodromyAt T q) (x₁ : (ratSerreDGA p).E 1 r 0) (x₂ : (ratSerreDGA p).E 1 0 q) (b : B.nonDegenerate r) :
    ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q) (Nat.add_zero r) (by omega) ((ratSerreDGA p).eMul 1 x₁ x₂)) b =
      (-1 : ℚ) ^ (r * q) • ratNormCohomologyCast F (Nat.zero_add q) (ratNormCohomologyCup F (ratE1FunEquiv T r 0 x₁ b)
        (ratE1FunEquiv T 0 q x₂ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op b.1, mem_nonDegenerate_zero B _⟩)) := by
  refine Quotient.inductionOn' x₁ fun α₁ => Quotient.inductionOn' x₂ fun α₂ => ?_
  let η₁ : RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) r :=
    ⟨ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) α₁.1, fun σ hσ =>
      ratPullback_mem_rel p b.1 α₁.2.1 _ (by change ((T.triv b.1).inv.app _ σ).1.2 ∈ (SSet.boundary r).obj _; rw [triv_inv_fst]; exact hσ)⟩
  let η₂ : RatNormCochain (Δ[r] ⊗ F) q := ⟨ratCochainCast _ (Nat.zero_add q) (ratNormCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (0 + q) α₂.1).1,
    ratCochainCast_mem_norm _ _ (ratNormCochainMap _ (0 + q) α₂.1).2⟩
  obtain ⟨hη₂_coc, hη₂_eq⟩ := ratPullback_vertex_eq T hTq α₂ b.1 (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r))
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep (ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) α₁) b)
  obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α₂) ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ (Fin.last r)).op b.1, mem_nonDegenerate_zero B _⟩)
  obtain ⟨hη₁, h1⟩ := ratTriv_horiz_cocycle T α₁ b c₁ hc₁
  have hbd : ratNormCup (Δ[r] ⊗ F) η₁.1 η₂ ∈ RatNormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (r + q) := fun σ hσ => by
    change η₁.1.1 ((Δ[r] ⊗ F).map (frontFace r q).op σ) * _ = 0; rw [η₁.2 _ ((SSet.boundary r).map (frontFace r q).op hσ), zero_mul]
  have hmul_Z : (ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1) ∈ (ratSerreDGA p).Z 1 r (r + q) :=
    (show ∀ (p' : ℕ) (_ : r + 0 = p'), (ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = p' + q) ((ratSerreDGA p).mul α₁.1 α₂.1) ∈ (ratSerreDGA p).Z 1 p' (p' + q) by
      rintro _ rfl; exact (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).mul_mem_Z α₁.2 α₂.2)) r (Nat.add_zero r)
  have hval : (ratNormCup (Δ[r] ⊗ F) η₁.1 η₂).1 = ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q)
      ((ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1)).1 := by
    funext σ; let φ := (T.triv b.1).inv ≫ simplexPullbackMap p b.1; let α₁' : RatNormCochain E (r + 0) := α₁.1; let α₂' : RatNormCochain E (0 + q) := α₂.1
    change α₁'.1 (φ.app (op ⦋r⦌) ((Δ[r] ⊗ F).map (frontFace r q).op σ)) * α₂'.1 (φ.app (op ⦋0 + q⦌) ((Δ[r] ⊗ F).map (simplexCast (Nat.zero_add q)).op ((Δ[r] ⊗ F).map (backFace r q).op σ))) =
      ((ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = r + q) ((ratSerreDGA p).mul α₁.1 α₂.1)).1 (φ.app (op ⦋r + q⦌) σ)
    rw [ratSerreDGA_castA_val]; change α₁'.1 _ * α₂'.1 _ = α₁'.1 _ * α₂'.1 _; rw [nat_app φ, nat_app φ, nat_app φ]; congr 1
    · simp only [sset_map_comp_op]; exact congrArg α₁'.1 (sset_map_eq E (by ext i; rfl) _)
    · simp only [sset_map_comp_op]; exact congrArg α₂'.1 (sset_map_eq E (by ext i; rfl) _)
  have hcoc : ratNormRelCoboundary _ _ (r + q) ⟨ratNormCup (Δ[r] ⊗ F) η₁.1 η₂, hbd⟩ = 0 := Subtype.ext <| Subtype.ext <| by
    change ratCoboundary (Δ[r] ⊗ F) (r + q) (ratNormCup (Δ[r] ⊗ F) η₁.1 η₂).1 = 0
    rw [hval, ← ratCochainMap_coboundary]; funext σ; exact congrFun (congrArg (fun z => z.1.1) (ratE1Pullback_cocycle p b ⟨_, hmul_Z⟩)) ((T.triv b.1).inv.app _ σ)
  have hmul_mk : (ratSerreDGA p).pageCast 1 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q) (Nat.add_zero r) (by omega)
      ((ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 r (r + 0) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q) α₂)) = (ratSerreDGA p).pageMk 1 r (r + q) ⟨_, hmul_Z⟩ := by
    change (ratSerreDGA p).pageCast 1 (Nat.add_zero r) (by omega) ((ratSerreDGA p).pageCast 1 rfl (by omega)
      ((ratSerreDGA p).pageMul 1 ((ratSerreDGA p).pageMk 1 r (r + 0) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q) α₂))) = _
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]
    exact congrArg ((ratSerreDGA p).pageMk 1 r (r + q)) (Subtype.ext (ratSerreDGA_castA_trans p _ _ _))
  apply (ratCrossOmegaEquiv r q F).injective
  change ratCrossOmegaEquiv r q F (ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (Nat.add_zero r) (by omega)
    ((ratSerreDGA p).eMul 1 ((ratSerreDGA p).pageMk 1 r (r + 0) α₁) ((ratSerreDGA p).pageMk 1 0 (0 + q) α₂))) b) =
    ratCrossOmegaEquiv r q F ((-1 : ℚ) ^ (r * q) • ratNormCohomologyCast F (Nat.zero_add q)
      (ratNormCohomologyCup F (ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) α₁) b) (ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) α₂) _)))
  rw [ratCrossOmegaEquiv_e1FunEquiv, hmul_mk, ratTrivRel_cast_pullback_mk T (Nat.add_comm r q) b ⟨_, hmul_Z⟩
      (ratNormRelCocycleCast (Nat.add_comm r q) ⟨⟨ratNormCup (Δ[r] ⊗ F) η₁.1 η₂, hbd⟩, hcoc⟩)
      ((ratNormRelCocycleCast_val _ _).trans (congrArg (ratCochainCast _ _) hval)),
    ← ratNormRelCohomologyCast_mk (Nat.add_comm r q), ratNormCup_horiz_vert_rel η₁ hη₁ η₂ c₁ c₂ h1 hη₂_coc (hη₂_eq.trans hc₂.symm) hbd hcoc, map_smul]
  congr 1; change ratCrossOmegaEquiv r q F (ratNormCohomologyCast F (Nat.zero_add q) (ratNormCohomologyCup F ⟦c₁⟧ ⟦c₂⟧)) = _; rw [hc₁, hc₂]

/-- Non-vacuous sanity check: `ratE1FunEquiv_mul_vert_vert` preserves products on `prodTrivialFibration Δ[0] Δ[0]`. -/
theorem rationalSerreEdgeMul_sanity (x₁ x₂ : (ratSerreDGA (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}))).E 1 0 0) (b : (Δ[0] : SSet.{0}).nonDegenerate 0) :
    ratE1FunEquiv (prodTrivialFibration (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0 (0 + 0)
        ((ratSerreDGA (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}))).eMul 1 x₁ x₂) b =
      ratNormCohomologyCup Δ[0] (ratE1FunEquiv (prodTrivialFibration (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0 0 x₁ b)
        (ratE1FunEquiv (prodTrivialFibration (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0 0 x₂ b) :=
  ratE1FunEquiv_mul_vert_vert (prodTrivialFibration (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0 0 x₁ x₂ b

end SymmetryPhysics.Topology.GeometricBordism.RationalSerre
