/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalKZ1Cohomology
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreEdgeMul
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreExact

/-!
# Multiplicative Rational Serre Helpers for `K(ℤ, m)`

Provides the `E_2` product identities, periodic-row page collapse `pageM1Equiv`, and the odd-to-even
inductive step `kzStepOdd` for the multiplicative rational Serre spectral sequence of
`K(ℤ, m) → W K(ℤ, m) → K(ℤ, m + 1)`:

1. `ratNormCohomologyOne`, `ratNormPow`, `em_Z_ratNormH0_equiv`: unit, iterated cup powers, and
   `H_N^0(K(ℤ, m); ℚ) ≃ₗ[ℚ] ℚ` for all `m ≥ 1`.
2. `ratSerreE2Equiv_baseClass`, `ratSerreE2Equiv_mul_vert_vert`, `ratSerreE2Equiv_mul_vert_horiz`,
   `ratSerreE2Equiv_mul_horiz_vert`: `E_2` base-line and edge-product formulas.
3. `pageM1Equiv`, `pageM1Equiv_eMul`, `emPath_E_subsingleton_of_large`: collapse from `E_2` to
   `E_{m+1}` when fiber rows vanish outside multiples of `m`.
4. `kzStepOdd`: propagates odd `m` (exterior generator) to even `m + 1` (polynomial algebra `ℚ[y]`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA
open SymmetryPhysics.Topology.GeometricBordism.RationalSerre
open SymmetryPhysics.Topology.GeometricBordism.RationalSerreExact
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalKZ

/-! ### 1. Unit, Powers, and `E_2` Product Identities -/

/-- Normalized unit class `1 ∈ H_N^0(S; ℚ)`. -/
def ratNormCohomologyOne (S : SSet.{0}) : RatNormCohomology S 0 :=
  ratNormCohomologyMk S 0
    ⟨⟨fun _ => 1, fun _ hdeg => by rcases hdeg with ⟨m, hm, _⟩; omega⟩,
     Subtype.ext <| funext fun _ => by change ∑ i : Fin 2, (-1 : ℚ) ^ i.val * (1 : ℚ) = 0; rw [Fin.sum_univ_two]; norm_num⟩

/-- Left-iterated cup power `x^r ∈ H_N^{r * m}(S; ℚ)`. -/
def ratNormPow (S : SSet.{0}) {m : ℕ} (x : RatNormCohomology S m) : ∀ r : ℕ, RatNormCohomology S (r * m) := fun r =>
  match r with
  | 0 => ratNormCohomologyCast S (by simp) (ratNormCohomologyOne S)
  | r + 1 => ratNormCohomologyCast S (by ring) (ratNormCohomologyCup S x (ratNormPow S x r))

lemma ratNormCohomologyCup_one_left (S : SSet.{0}) {q : ℕ} (y : RatNormCohomology S q) :
    ratNormCohomologyCast S (Nat.zero_add q) (ratNormCohomologyCup S (ratNormCohomologyOne S) y) = y :=
  Quotient.inductionOn' y fun β =>
    (show ∀ (N : ℕ) (hN : 0 + q = N) (u : ratNormCocycles S N),
        (∀ σ, (ratNormCup S _ β.1).1 (S.map (Mod2CapProduct.simplexCast hN).op σ) = u.1.1 σ) →
        ratNormCohomologyCast S hN (ratNormCohomologyMk S (0 + q) ⟨ratNormCup S _ β.1, _⟩) = ratNormCohomologyMk S N u by
      rintro _ rfl u hu; refine congrArg (ratNormCohomologyMk S _) (Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      have h1 := hu σ; rwa [show Mod2CapProduct.simplexCast (rfl : 0 + q = 0 + q) = 𝟙 ⦋0 + q⦌ from by ext i; rfl, op_id, S.map_id] at h1)
      q (Nat.zero_add q) β fun σ => by
        change (1 : ℚ) * β.1.1 (S.map (Mod2CapProduct.backFace 0 q).op (S.map (Mod2CapProduct.simplexCast (Nat.zero_add q)).op σ)) = β.1.1 σ
        rw [one_mul, ← types_comp_apply (S.map (Mod2CapProduct.simplexCast _).op), ← S.map_comp, ← op_comp,
          show Mod2CapProduct.backFace 0 q ≫ Mod2CapProduct.simplexCast (Nat.zero_add q) = 𝟙 ⦋q⦌ from by ext i; change 0 + i.1 = i.1; omega, op_id, S.map_id]; rfl

lemma ratNormCohomologyCup_one_right (S : SSet.{0}) {p : ℕ} (x : RatNormCohomology S p) :
    ratNormCohomologyCup S x (ratNormCohomologyOne S) = x :=
  Quotient.inductionOn' x fun α => congrArg (ratNormCohomologyMk S p) <| Subtype.ext <| Subtype.ext <| funext fun σ => by
    change α.1.1 (S.map (Mod2CapProduct.frontFace p 0).op σ) * (1 : ℚ) = α.1.1 σ
    rw [mul_one, show Mod2CapProduct.frontFace p 0 = 𝟙 ⦋p⦌ from by ext i; rfl, op_id]; simp

/-- `H_N^0(K(ℤ, m); ℚ) ≃ₗ[ℚ] ℚ` (`m ≥ 1`), sending `1 ↦ 1`. -/
def em_Z_ratNormH0_equiv (m : ℕ) (hm : 1 ≤ m) :
    RatNormCohomology (simplicialEM ℤ m) 0 ≃ₗ[ℚ] ℚ :=
  let S := simplicialEM ℤ m; let s₀ := simplicialEMBase ℤ m
  have hconn : Subsingleton (kanPi S s₀ 0) := kanPi_simplicialEM_ne ℤ (by omega)
  let ev : RatNormCohomology S 0 →ₗ[ℚ] ℚ :=
    Submodule.liftQ (ratNormCoboundaries S 0)
      { toFun := fun α => α.1.1 s₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun _ h => by rw [ratNormCoboundaries, Submodule.mem_bot] at h; simp [h])
  LinearEquiv.ofBijective ev
    ⟨fun x y h => by
      have hev : ∀ z : RatNormCohomology S 0, (ratNormCohomologyEquiv S 0 z) = ev z • ratCohomologyOne S := fun z =>
        Quotient.inductionOn' z fun α => ratH0_eq_smul_one_of_connected s₀ hconn (ratNormCohomologyEquiv S 0 (ratNormCohomologyMk S 0 α))
      exact (ratNormCohomologyEquiv S 0).injective (by rw [hev x, hev y, h]),
     fun c => ⟨c • ratNormCohomologyOne S, by rw [map_smul]; change c * 1 = c; ring⟩⟩

lemma em_Z_ratNormH0_equiv_one (m : ℕ) (hm : 1 ≤ m) :
    em_Z_ratNormH0_equiv m hm (ratNormCohomologyOne (simplicialEM ℤ m)) = 1 := rfl

private lemma ratE1FunEquiv_baseClass {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r : ℕ) (α : ratNormCocycles B r) (b : B.nonDegenerate r) :
    ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0)
      ⟨ratNormCochainMap p r α.1, ratNormCochainMap_mem_baseFilt p r α.1, by
        change ratNormCoboundary E r (ratNormCochainMap p r α.1) ∈ ratBaseFilt p (r + 1) (r + 1)
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B r α.1 = 0 from α.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩) b =
      (α.1.1 b.1) • ratNormCohomologyOne F := by
  apply (ratCrossOmegaEquiv r 0 F).injective; rw [ratCrossOmegaEquiv_e1FunEquiv, map_smul]
  let c1 : ratNormCocycles F 0 := ⟨⟨fun _ => 1, fun _ h => by rcases h with ⟨m, hm, _⟩; omega⟩,
    Subtype.ext <| funext fun _ => by change ∑ i : Fin 2, (-1 : ℚ) ^ i.val * (1 : ℚ) = 0; rw [Fin.sum_univ_two]; norm_num⟩
  change _ = (α.1.1 b.1) • ratNormRelCohomologyMk _ _ (0 + r) ⟨ratRelCrossCochain (SSet.boundary r) F c1.1 (ratOmegaCochain r), ratRelCross_cocycle r 0 F c1⟩
  rw [← map_smul]
  refine ratTrivRel_cast_pullback_mk T (Nat.add_comm r 0) b _ ((α.1.1 b.1) • ⟨ratRelCrossCochain (SSet.boundary r) F c1.1 (ratOmegaCochain r), ratRelCross_cocycle r 0 F c1⟩) ?_
  funext σ
  let σ' : (Δ[r] ⊗ F) _⦋r⦌ := (Δ[r] ⊗ F).map (Mod2CapProduct.simplexCast (Nat.add_comm r 0)).op σ
  have hcast : ratCochainCast (Δ[r] ⊗ F) (Nat.add_comm r 0)
      (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) (ratNormCochainMap p r α.1).1) σ =
      α.1.1 (B.map (SSet.stdSimplex.objEquiv.{0} σ'.1).op b.1) := by
    have h1 := (show ∀ (N : ℕ) (hN : r + 0 = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        ratCochainCast (Δ[r] ⊗ F) hN (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) (ratNormCochainMap p r α.1).1) w =
        (ratCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 0) (ratNormCochainMap p r α.1).1) ((Δ[r] ⊗ F).map (Mod2CapProduct.simplexCast hN).op w) by
      rintro _ rfl w; rw [ratCochainCast_refl, show Mod2CapProduct.simplexCast (rfl : r + 0 = r + 0) = 𝟙 _ from by ext i; rfl, op_id, (Δ[r] ⊗ F).map_id]; rfl) (0 + r) (Nat.add_comm r 0) σ
    rw [h1]; have hpb := ((T.triv b.1).inv.app (op ⦋r⦌) σ').2; rw [triv_inv_fst T b.1] at hpb
    exact congrArg α.1.1 hpb
  have hbf : Δ[r].map (Mod2CapProduct.backFace 0 r).op σ.1 = σ'.1 := by
    change Δ[r].map (Mod2CapProduct.backFace 0 r).op σ.1 = Δ[r].map (Mod2CapProduct.simplexCast (Nat.add_comm r 0)).op σ.1
    exact congrFun (congrArg (fun f : ⦋r⦌ ⟶ ⦋0 + r⦌ => (Δ[r].map f.op : Δ[r] _⦋0 + r⦌ → Δ[r] _⦋r⦌)) (by ext i; change 0 + i.1 = i.1; omega)) σ.1
  rw [hcast]
  change (α.1.1 b.1) * ((1 : ℚ) * (ratOmegaCochain r).1.1 (Δ[r].map (Mod2CapProduct.backFace 0 r).op σ.1)) = _
  rw [one_mul, hbf]
  change (α.1.1 b.1) * (if σ'.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) then (1 : ℚ) else 0) = α.1.1 (B.map (SSet.stdSimplex.objEquiv.{0} σ'.1).op b.1)
  symm
  by_cases hσ : σ'.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌)
  · rw [if_pos hσ, mul_one, hσ, Equiv.apply_symm_apply, op_id, B.map_id]; rfl
  · rw [if_neg hσ, mul_zero]
    have hbd : σ'.1 ∈ (SSet.boundary r).obj (op ⦋r⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]; by_contra hsurj; push Not at hsurj
      refine hσ (SSet.stdSimplex.ext _ _ fun i => ?_)
      have hbij : Function.Bijective (fun j : Fin (r + 1) => σ'.1 j) := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hle : ∀ j : Fin (r + 1), j.1 ≤ (σ'.1 j).1 := fun j => (SSet.stdSimplex.monotone_apply σ'.1).strictMono_of_injective hbij.1 |>.id_le j
      have hsum : ∑ j : Fin (r + 1), j.1 = ∑ j : Fin (r + 1), (σ'.1 j).1 :=
        (Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun j => (σ'.1 j).1) (fun j => j.1) (fun _ => rfl)).symm
      exact Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp hsum i (Finset.mem_univ i)).symm
    rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hφ⟩
    exact α.1.2 _ ⟨m, hm, φ, B.map ι.op b.1, by rw [← hφ, op_comp, B.map_comp]; rfl⟩

lemma ratSerreE2Equiv_baseClass {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r : ℕ) (hT0 : HasRatTrivialMonodromyAt T 0) (eF0 : RatNormCohomology F 0 ≃ₗ[ℚ] ℚ)
    (heF0 : eF0 (ratNormCohomologyOne F) = 1) (u : RatNormCohomology B r) :
    ratSerreE2Equiv T r 0 hT0 eF0 (ratBaseClassEr p 2 r le_rfl u) = u :=
  Quotient.inductionOn' u fun α => congrArg (ratNormCohomologyMk B r) <| Subtype.ext <| Subtype.ext <| funext fun σ => by
    change (if h : σ ∈ B.nonDegenerate r then eF0 (ratE1FunEquiv T r 0 ((ratSerreDGA p).pageMk 1 r (r + 0) _) ⟨σ, h⟩) else 0) = α.1.1 σ
    by_cases hnd : σ ∈ B.nonDegenerate r
    · rw [dif_pos hnd, ratE1FunEquiv_baseClass T r α ⟨σ, hnd⟩, map_smul, heF0, smul_eq_mul, mul_one]
    · rw [dif_neg hnd]; exact (α.1.2 σ (by simpa [SSet.nonDegenerate] using hnd)).symm

private lemma ratE1FunEquiv_of_e2_one {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (q : ℕ) (hTq : HasRatTrivialMonodromyAt T q) (eFq : RatNormCohomology F q ≃ₗ[ℚ] ℚ)
    (z : (ratSerreDGA p).Z 2 0 (0 + q))
    (hz : ratSerreE2Equiv T 0 q hTq eFq ((ratSerreDGA p).pageMk 2 0 (0 + q) z) = ratNormCohomologyOne B)
    (b : B.nonDegenerate 0) :
    ratE1FunEquiv T 0 q ((ratSerreDGA p).pageMk 1 0 (0 + q) ⟨z.1, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + q) z.2⟩) b = eFq.symm 1 := by
  have hd := (Submodule.Quotient.eq _).mp hz; rw [ratNormCoboundaries, Submodule.mem_bot] at hd
  have h1 := eq_of_sub_eq_zero (congrFun (congrArg (fun u => u.1.1) hd) b.1)
  change (if h : b.1 ∈ B.nonDegenerate 0 then eFq (ratE1FunEquiv T 0 q _ ⟨b.1, h⟩) else 0) = 1 at h1
  rw [dif_pos b.2] at h1; exact eFq.injective (h1.trans (eFq.apply_symm_apply 1).symm)

lemma ratSerreE2Equiv_mul_vert_vert {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {q₁ q₂ : ℕ} (hT1 : HasRatTrivialMonodromyAt T q₁) (hT2 : HasRatTrivialMonodromyAt T q₂) (hT12 : HasRatTrivialMonodromyAt T (q₁ + q₂))
    (eF1 : RatNormCohomology F q₁ ≃ₗ[ℚ] ℚ) (eF2 : RatNormCohomology F q₂ ≃ₗ[ℚ] ℚ) (eF12 : RatNormCohomology F (q₁ + q₂) ≃ₗ[ℚ] ℚ)
    (hcup : eF12 (ratNormCohomologyCup F (eF1.symm 1) (eF2.symm 1)) = 1)
    {x₁ : (ratSerreDGA p).E 2 0 q₁} {x₂ : (ratSerreDGA p).E 2 0 q₂}
    (hx₁ : ratSerreE2Equiv T 0 q₁ hT1 eF1 x₁ = ratNormCohomologyOne B)
    (hx₂ : ratSerreE2Equiv T 0 q₂ hT2 eF2 x₂ = ratNormCohomologyOne B) :
    ratSerreE2Equiv T 0 (q₁ + q₂) hT12 eF12 ((ratSerreDGA p).eMul 2 x₁ x₂) = ratNormCohomologyOne B := by
  refine Quotient.inductionOn' x₁ (fun z₁ hx₁ => Quotient.inductionOn' x₂ (fun z₂ hx₂ => ?_) hx₂) hx₁
  have hZ12 : (ratSerreDGA p).castA (by omega : (0 + q₁) + (0 + q₂) = 0 + (q₁ + q₂)) ((ratSerreDGA p).mul z₁.1 z₂.1) ∈ (ratSerreDGA p).Z 2 0 (0 + (q₁ + q₂)) :=
    (ratSerreDGA p).castA_mem_Z (by omega) ((ratSerreDGA p).mul_mem_Z z₁.2 z₂.2)
  have hmk : (ratSerreDGA p).eMul 2 ((ratSerreDGA p).pageMk 2 0 (0 + q₁) z₁) ((ratSerreDGA p).pageMk 2 0 (0 + q₂) z₂) =
      (ratSerreDGA p).pageMk 2 0 (0 + (q₁ + q₂)) ⟨_, hZ12⟩ := by
    dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk]
  change ratSerreE2Equiv T 0 (q₁ + q₂) hT12 eF12 ((ratSerreDGA p).eMul 2 ((ratSerreDGA p).pageMk 2 0 (0 + q₁) z₁) ((ratSerreDGA p).pageMk 2 0 (0 + q₂) z₂)) = ratNormCohomologyOne B
  rw [hmk]
  refine congrArg (ratNormCohomologyMk B 0) <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
  have hnd : σ ∈ B.nonDegenerate 0 := mem_nonDegenerate_zero B σ
  have hsame : ratE1FunEquiv T 0 (q₁ + q₂) ((ratSerreDGA p).pageMk 1 0 (0 + (q₁ + q₂))
      ⟨_, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + (q₁ + q₂)) hZ12⟩) ⟨σ, hnd⟩ =
      ratE1FunEquiv T 0 (q₁ + q₂) ((ratSerreDGA p).eMul 1
        ((ratSerreDGA p).pageMk 1 0 (0 + q₁) ⟨z₁.1, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + q₁) z₁.2⟩)
        ((ratSerreDGA p).pageMk 1 0 (0 + q₂) ⟨z₂.1, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + q₂) z₂.2⟩)) ⟨σ, hnd⟩ := by
    dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk]
  change (if h : σ ∈ B.nonDegenerate 0 then eF12 (ratE1FunEquiv T 0 (q₁ + q₂) ((ratSerreDGA p).pageMk 1 0 (0 + (q₁ + q₂)) _) ⟨σ, h⟩) else 0) = 1
  rw [dif_pos hnd, hsame, ratE1FunEquiv_mul_vert_vert T q₁ q₂,
    ratE1FunEquiv_of_e2_one T q₁ hT1 eF1 z₁ hx₁ ⟨σ, hnd⟩, ratE1FunEquiv_of_e2_one T q₂ hT2 eF2 z₂ hx₂ ⟨σ, hnd⟩, hcup]

lemma ratSerreE2Equiv_mul_vert_horiz {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (q r : ℕ) (hTq : HasRatTrivialMonodromyAt T q) (eFq : RatNormCohomology F q ≃ₗ[ℚ] ℚ)
    {x : (ratSerreDGA p).E 2 0 q} (hx : ratSerreE2Equiv T 0 q hTq eFq x = ratNormCohomologyOne B) (u : RatNormCohomology B r) :
    ratSerreE2Equiv T r q hTq eFq ((ratSerreDGA p).pageCast 2 (p₁ := 0 + r) (p₂ := r) (n₁ := (0 + r) + (q + 0)) (n₂ := r + q)
        (Nat.zero_add r) (by omega) ((ratSerreDGA p).eMul 2 (q₁ := q) (q₂ := 0) x (ratBaseClassEr p 2 r le_rfl u))) = u := by
  refine Quotient.inductionOn' x (fun z hx => Quotient.inductionOn' u fun α => ?_) hx
  have hZα : ratNormCochainMap p r α.1 ∈ (ratSerreDGA p).Z 2 r (r + 0) := ⟨ratNormCochainMap_mem_baseFilt p r α.1, by
    change ratNormCoboundary E r (ratNormCochainMap p r α.1) ∈ ratBaseFilt p (r + 2) (r + 1)
    rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B r α.1 = 0 from α.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩
  have hZm : (ratSerreDGA p).castA (by omega : (0 + r) + (q + 0) = r + q)
      ((ratSerreDGA p).castA (by omega : (0 + q) + (r + 0) = (0 + r) + (q + 0)) ((ratSerreDGA p).mul z.1 (ratNormCochainMap p r α.1))) ∈ (ratSerreDGA p).Z 2 r (r + q) := by
    have h1 := (ratSerreDGA p).castA_mem_Z (by omega : (0 + q) + (r + 0) = (0 + r) + (q + 0)) ((ratSerreDGA p).mul_mem_Z z.2 hZα)
    exact (show ∀ (p' : ℕ) (_ : 0 + r = p'), (ratSerreDGA p).castA (by omega : (0 + r) + (q + 0) = p' + q) _ ∈ (ratSerreDGA p).Z 2 p' (p' + q) by
      rintro _ rfl; exact (ratSerreDGA p).castA_mem_Z (by omega) h1) r (Nat.zero_add r)
  have hmk : (ratSerreDGA p).pageCast 2 (p₁ := 0 + r) (p₂ := r) (n₁ := (0 + r) + (q + 0)) (n₂ := r + q) (Nat.zero_add r) (by omega)
      ((ratSerreDGA p).eMul 2 (q₁ := q) (q₂ := 0) ((ratSerreDGA p).pageMk 2 0 (0 + q) z) (ratBaseClassEr p 2 r le_rfl (ratNormCohomologyMk B r α))) =
      (ratSerreDGA p).pageMk 2 r (r + q) ⟨_, hZm⟩ := by
    dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (ratSerreDGA p).pageCast 2 _ _ ((ratSerreDGA p).pageCast 2 _ _ ((ratSerreDGA p).pageMul 2 ((ratSerreDGA p).pageMk 2 0 (0 + q) z) ((ratSerreDGA p).pageMk 2 r r ⟨_, hZα⟩))) = _
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]
  change ratSerreE2Equiv T r q hTq eFq ((ratSerreDGA p).pageCast 2 (p₁ := 0 + r) (p₂ := r) (n₁ := (0 + r) + (q + 0)) (n₂ := r + q) (Nat.zero_add r) (by omega)
    ((ratSerreDGA p).eMul 2 (q₁ := q) (q₂ := 0) ((ratSerreDGA p).pageMk 2 0 (0 + q) z) (ratBaseClassEr p 2 r le_rfl (ratNormCohomologyMk B r α)))) = ratNormCohomologyMk B r α
  rw [hmk]; refine congrArg (ratNormCohomologyMk B r) <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
  change (if h : σ ∈ B.nonDegenerate r then eFq (ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) _) ⟨σ, h⟩) else 0) = α.1.1 σ
  by_cases hnd : σ ∈ B.nonDegenerate r
  · rw [dif_pos hnd]
    let x1 : (ratSerreDGA p).E 1 0 q := (ratSerreDGA p).pageMk 1 0 (0 + q) ⟨z.1, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + q) z.2⟩
    let y1 : (ratSerreDGA p).E 1 r 0 := (ratSerreDGA p).pageMk 1 r (r + 0) ⟨ratNormCochainMap p r α.1, (ratSerreDGA p).Z_antitone_r (by omega) r (r + 0) hZα⟩
    have hmul := ratE1FunEquiv_mul_vert_horiz T q r hTq x1 y1 ⟨σ, hnd⟩
    have hsame : ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) ⟨_, (ratSerreDGA p).Z_antitone_r (by omega) r (r + q) hZm⟩) ⟨σ, hnd⟩ =
        ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (Nat.zero_add r) (by omega) ((ratSerreDGA p).eMul 1 x1 y1)) ⟨σ, hnd⟩ := by
      dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, x1, y1]
      rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]
    rw [show ratE1FunEquiv T r q _ ⟨σ, hnd⟩ = _ from hsame, hmul]; dsimp only [x1, y1]
    rw [ratE1FunEquiv_of_e2_one T q hTq eFq z hx _, ratE1FunEquiv_baseClass T r α ⟨σ, hnd⟩, map_smul, ratNormCohomologyCup_one_right, map_smul, eFq.apply_symm_apply, smul_eq_mul, mul_one]
  · rw [dif_neg hnd]; exact (α.1.2 σ (by simpa [SSet.nonDegenerate] using hnd)).symm

lemma ratSerreE2Equiv_mul_horiz_vert {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (hTq : HasRatTrivialMonodromyAt T q) (eFq : RatNormCohomology F q ≃ₗ[ℚ] ℚ)
    {x : (ratSerreDGA p).E 2 0 q} (hx : ratSerreE2Equiv T 0 q hTq eFq x = ratNormCohomologyOne B) (u : RatNormCohomology B r) :
    ratSerreE2Equiv T r q hTq eFq ((ratSerreDGA p).pageCast 2 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q)
        (Nat.add_zero r) (by omega) ((ratSerreDGA p).eMul 2 (q₁ := 0) (q₂ := q) (ratBaseClassEr p 2 r le_rfl u) x)) = (-1 : ℚ) ^ (r * q) • u := by
  refine Quotient.inductionOn' x (fun z hx => Quotient.inductionOn' u fun α => ?_) hx
  have hZα : ratNormCochainMap p r α.1 ∈ (ratSerreDGA p).Z 2 r (r + 0) := ⟨ratNormCochainMap_mem_baseFilt p r α.1, by
    change ratNormCoboundary E r (ratNormCochainMap p r α.1) ∈ ratBaseFilt p (r + 2) (r + 1)
    rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B r α.1 = 0 from α.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩
  have hZm : (ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = r + q)
      ((ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = (r + 0) + (0 + q)) ((ratSerreDGA p).mul (ratNormCochainMap p r α.1) z.1)) ∈ (ratSerreDGA p).Z 2 r (r + q) := by
    have h1 := (ratSerreDGA p).castA_mem_Z (by omega : (r + 0) + (0 + q) = (r + 0) + (0 + q)) ((ratSerreDGA p).mul_mem_Z hZα z.2)
    exact (show ∀ (p' : ℕ) (_ : r + 0 = p'), (ratSerreDGA p).castA (by omega : (r + 0) + (0 + q) = p' + q) _ ∈ (ratSerreDGA p).Z 2 p' (p' + q) by
      rintro _ rfl; exact (ratSerreDGA p).castA_mem_Z (by omega) h1) r (Nat.add_zero r)
  have hmk : (ratSerreDGA p).pageCast 2 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q) (Nat.add_zero r) (by omega)
      ((ratSerreDGA p).eMul 2 (q₁ := 0) (q₂ := q) (ratBaseClassEr p 2 r le_rfl (ratNormCohomologyMk B r α)) ((ratSerreDGA p).pageMk 2 0 (0 + q) z)) =
      (ratSerreDGA p).pageMk 2 r (r + q) ⟨_, hZm⟩ := by
    dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (ratSerreDGA p).pageCast 2 _ _ ((ratSerreDGA p).pageCast 2 _ _ ((ratSerreDGA p).pageMul 2 ((ratSerreDGA p).pageMk 2 r r ⟨_, hZα⟩) ((ratSerreDGA p).pageMk 2 0 (0 + q) z))) = _
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]
  change ratSerreE2Equiv T r q hTq eFq ((ratSerreDGA p).pageCast 2 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q) (Nat.add_zero r) (by omega)
    ((ratSerreDGA p).eMul 2 (q₁ := 0) (q₂ := q) (ratBaseClassEr p 2 r le_rfl (ratNormCohomologyMk B r α)) ((ratSerreDGA p).pageMk 2 0 (0 + q) z))) = (-1 : ℚ) ^ (r * q) • ratNormCohomologyMk B r α
  rw [hmk, ← map_smul]; refine congrArg (ratNormCohomologyMk B r) <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
  change (if h : σ ∈ B.nonDegenerate r then eFq (ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) _) ⟨σ, h⟩) else 0) = (-1 : ℚ) ^ (r * q) * α.1.1 σ
  by_cases hnd : σ ∈ B.nonDegenerate r
  · rw [dif_pos hnd]
    let x1 : (ratSerreDGA p).E 1 r 0 := (ratSerreDGA p).pageMk 1 r (r + 0) ⟨ratNormCochainMap p r α.1, (ratSerreDGA p).Z_antitone_r (by omega) r (r + 0) hZα⟩
    let y1 : (ratSerreDGA p).E 1 0 q := (ratSerreDGA p).pageMk 1 0 (0 + q) ⟨z.1, (ratSerreDGA p).Z_antitone_r (by omega) 0 (0 + q) z.2⟩
    have hmul := ratE1FunEquiv_mul_horiz_vert T r q hTq x1 y1 ⟨σ, hnd⟩
    have hsame : ratE1FunEquiv T r q ((ratSerreDGA p).pageMk 1 r (r + q) ⟨_, (ratSerreDGA p).Z_antitone_r (by omega) r (r + q) hZm⟩) ⟨σ, hnd⟩ =
        ratE1FunEquiv T r q ((ratSerreDGA p).pageCast 1 (p₁ := r + 0) (p₂ := r) (n₁ := (r + 0) + (0 + q)) (n₂ := r + q) (Nat.add_zero r) (by omega) ((ratSerreDGA p).eMul 1 x1 y1)) ⟨σ, hnd⟩ := by
      dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, x1, y1]
      rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageCast_mk]
    rw [show ratE1FunEquiv T r q _ ⟨σ, hnd⟩ = _ from hsame, hmul]; dsimp only [x1, y1]
    rw [ratE1FunEquiv_of_e2_one T q hTq eFq z hx _, ratE1FunEquiv_baseClass T r α ⟨σ, hnd⟩,
      map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, ratNormCohomologyCup_one_left, eFq.apply_symm_apply]; simp [smul_eq_mul]
  · rw [dif_neg hnd, α.1.2 σ (by simpa [SSet.nonDegenerate] using hnd), mul_zero]

/-! ### 2. Page-Collapse Helpers for Periodic Fiber Rows `m ∣ q` -/

private def pageRCast {C : FilteredRatDGA} {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) : C.Page r₁ p n ≃ₗ[ℚ] C.Page r₂ p n := hr ▸ LinearEquiv.refl ℚ _
private lemma pageRCast_mk {C : FilteredRatDGA} {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p n : ℕ) (z : C.Z r₁ p n) :
    pageRCast hr p n (C.pageMk r₁ p n z) = C.pageMk r₂ p n ⟨z.1, hr ▸ z.2⟩ := by subst hr; rfl
lemma pageCast_diff {C : FilteredRatDGA} {r p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (x : C.Page r p₁ n₁) :
    C.diff r p₂ n₂ (C.pageCast r hp hn x) = C.pageCast r (congrArg (· + r) hp) (congrArg (· + 1) hn) (C.diff r p₁ n₁ x) := by subst hp; subst hn; rfl
lemma pageCast_pageMul_left {C : FilteredRatDGA} {r p₁ p₁' n₁ n₁' p₂ n₂ : ℕ} (hp : p₁ = p₁') (hn : n₁ = n₁') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r (C.pageCast r hp hn x) y = C.pageCast r (congrArg (· + p₂) hp) (congrArg (· + n₂) hn) (C.pageMul r x y) := by subst hp; subst hn; rfl
lemma pageCast_pageMul_right {C : FilteredRatDGA} {r p₁ n₁ p₂ p₂' n₂ n₂' : ℕ} (hp : p₂ = p₂') (hn : n₂ = n₂') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r x (C.pageCast r hp hn y) = C.pageCast r (congrArg (p₁ + ·) hp) (congrArg (n₁ + ·) hn) (C.pageMul r x y) := by subst hp; subst hn; rfl
lemma pageCast_trans {C : FilteredRatDGA} {r p₁ p₂ p₃ n₁ n₂ n₃ : ℕ} (hp₁ : p₁ = p₂) (hn₁ : n₁ = n₂) (hp₂ : p₂ = p₃) (hn₂ : n₂ = n₃) (x : C.Page r p₁ n₁) :
    C.pageCast r hp₂ hn₂ (C.pageCast r hp₁ hn₁ x) = C.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) x := by subst hp₁; subst hn₁; subst hp₂; subst hn₂; rfl

lemma ratSerreDGA_pageMul_assoc {E B : SSet.{0}} (p : E ⟶ B) {r p₁ n₁ p₂ n₂ p₃ n₃ : ℕ}
    (x : (ratSerreDGA p).Page r p₁ n₁) (y : (ratSerreDGA p).Page r p₂ n₂) (z : (ratSerreDGA p).Page r p₃ n₃) :
    (ratSerreDGA p).pageCast r (Nat.add_assoc p₁ p₂ p₃) (Nat.add_assoc n₁ n₂ n₃)
        ((ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMul r x y) z) =
      (ratSerreDGA p).pageMul r x ((ratSerreDGA p).pageMul r y z) :=
  Quotient.inductionOn' x fun a => Quotient.inductionOn' y fun b => Quotient.inductionOn' z fun c => by
    change (ratSerreDGA p).pageCast r _ _ ((ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMk r _ _ a) ((ratSerreDGA p).pageMk r _ _ b)) ((ratSerreDGA p).pageMk r _ _ c)) =
      (ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMk r _ _ a) ((ratSerreDGA p).pageMul r ((ratSerreDGA p).pageMk r _ _ b) ((ratSerreDGA p).pageMk r _ _ c))
    rw [(ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageCast_mk, (ratSerreDGA p).pageMul_mk, (ratSerreDGA p).pageMul_mk]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    have hcast : ((ratSerreDGA p).castA (Nat.add_assoc n₁ n₂ n₃) ((ratSerreDGA p).mul ((ratSerreDGA p).mul a.1 b.1) c.1)).1 σ =
        ((ratSerreDGA p).mul ((ratSerreDGA p).mul a.1 b.1) c.1).1 (E.map (Mod2CapProduct.simplexCast (Nat.add_assoc n₁ n₂ n₃)).op σ) :=
      (show ∀ (N : ℕ) (h : n₁ + n₂ + n₃ = N) (u : RatNormCochain E (n₁ + n₂ + n₃)) (w : E _⦋N⦌),
          ((ratSerreDGA p).castA h u).1 w = u.1 (E.map (Mod2CapProduct.simplexCast h).op w) by
        rintro _ rfl u w; rw [show Mod2CapProduct.simplexCast (rfl : _ = _) = 𝟙 _ from by ext i; rfl, op_id, E.map_id]; rfl) _ _ _ σ
    rw [hcast]
    change (a.1.1 (E.map _ (E.map _ (E.map _ σ))) * b.1.1 (E.map _ (E.map _ (E.map _ σ)))) * c.1.1 (E.map _ (E.map _ σ)) =
      a.1.1 (E.map _ σ) * (b.1.1 (E.map _ (E.map _ σ)) * c.1.1 (E.map _ (E.map _ σ)))
    rw [mul_assoc]; congr 1
    · simp only [← types_comp_apply (E.map _), ← E.map_comp, ← op_comp]
      exact congrArg a.1.1 (congrFun (congrArg (fun f : ⦋n₁⦌ ⟶ ⦋n₁ + (n₂ + n₃)⦌ => (E.map f.op : E _⦋_⦌ → E _⦋_⦌)) (by ext i; rfl)) σ)
    · congr 1
      · simp only [← types_comp_apply (E.map _), ← E.map_comp, ← op_comp]
        exact congrArg b.1.1 (congrFun (congrArg (fun f : ⦋n₂⦌ ⟶ ⦋n₁ + (n₂ + n₃)⦌ => (E.map f.op : E _⦋_⦌ → E _⦋_⦌)) (by ext i; rfl)) σ)
      · simp only [← types_comp_apply (E.map _), ← E.map_comp, ← op_comp]
        exact congrArg c.1.1 (congrFun (congrArg (fun f : ⦋n₃⦌ ⟶ ⦋n₁ + (n₂ + n₃)⦌ => (E.map f.op : E _⦋_⦌ → E _⦋_⦌)) (by ext i; change n₁ + n₂ + i.1 = n₁ + (n₂ + i.1); omega)) σ)

def pageStep_iso_of_E2_zero {C : FilteredRatDGA} (t p q : ℕ) (ht : 2 ≤ t)
    (hinc : t ≤ p → Subsingleton (C.E 2 (p - t) (q + t - 1)))
    (hout : t ≤ q + 1 → Subsingleton (C.E 2 (p + t) (q + 1 - t))) :
    C.Page (t + 1) p (p + q) ≃ₗ[ℚ] C.Page t p (p + q) :=
  C.pageSuccIsoOfZero t p (p + q)
    (fun x hx => by
      unfold FilteredRatDGA.incomingRange at hx
      by_cases hpt : t ≤ p ∧ 1 ≤ p + q
      · rw [dif_pos hpt] at hx; rcases hx with ⟨w, rfl⟩
        have hE := C.subsingleton_E_of_E2 (hinc hpt.1) t ht
        have hw0 : w = 0 := (C.pageCast t rfl (by omega : p + q - 1 = (p - t) + (q + t - 1))).injective
          (hE.elim _ (C.pageCast t rfl (by omega) 0))
        rw [hw0, map_zero]
      · rw [dif_neg hpt, Submodule.mem_bot] at hx; exact hx)
    (fun y => by
      by_cases hlt : q + 1 < t
      · refine Quotient.inductionOn' y fun z => ?_
        change C.diff t p (p + q) (C.pageMk t p (p + q) z) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
        change C.d (p + q) z.1 ∈ C.denom t (p + t) (p + q + 1)
        rw [C.eq_zero_of_mem_F_of_lt (by omega : p + q + 1 < p + t) z.2.2]; exact (C.denom _ _ _).zero_mem
      · have hE := C.subsingleton_E_of_E2 (hout (not_lt.mp hlt)) t ht
        exact (C.pageCast t rfl (by omega : p + q + 1 = (p + t) + (q + 1 - t))).injective
          (hE.elim _ (C.pageCast t rfl (by omega) 0)))

private def pageM1EquivAux {C : FilteredRatDGA} {m : ℕ}
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q')) (p q : ℕ) (hq : m ∣ q) (d : ℕ) (hd : 2 + d ≤ m + 1) :
    C.Page (2 + d) p (p + q) ≃ₗ[ℚ] C.Page 2 p (p + q) :=
  match d with
  | 0 => LinearEquiv.refl ℚ _
  | d + 1 =>
    let t := 2 + d
    have hndiv1 : ¬ m ∣ (q + t - 1) := by
      rcases hq with ⟨k, rfl⟩; intro ⟨c, hc⟩
      have h1 : t - 1 = m * c - m * k := by omega
      have h2 : t - 1 = m * (c - k) := by rw [h1, Nat.mul_sub]
      have hpos : 0 < c - k := by by_contra h0; push Not at h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h2; omega
      have : m ≤ m * (c - k) := Nat.le_mul_of_pos_right m hpos; omega
    have hout : t ≤ q + 1 → Subsingleton (C.E 2 (p + t) (q + 1 - t)) := fun hle => by
      apply hgap; rcases hq with ⟨k, rfl⟩; intro ⟨c, hc⟩
      have h1 : t - 1 = m * k - m * c := by omega
      have h2 : t - 1 = m * (k - c) := by rw [h1, Nat.mul_sub]
      have hpos : 0 < k - c := by by_contra h0; push Not at h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h2; omega
      have : m ≤ m * (k - c) := Nat.le_mul_of_pos_right m hpos; omega
    (pageStep_iso_of_E2_zero t p q (by omega) (fun _ => hgap _ _ hndiv1) hout).trans
      (pageM1EquivAux hgap p q hq d (by omega))

private lemma pageM1EquivAux_mk {C : FilteredRatDGA} {m : ℕ}
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q')) (p q : ℕ) (hq : m ∣ q)
    (d : ℕ) (hd : 2 + d ≤ m + 1) (z : C.Z (2 + d) p (p + q)) :
    pageM1EquivAux hgap p q hq d hd (C.pageMk (2 + d) p (p + q) z) =
      C.pageMk 2 p (p + q) ⟨z.1, C.Z_antitone_r (by omega) p (p + q) z.2⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (by omega) ⟨z.1, C.Z_antitone_r (Nat.le_succ _) p (p + q) z.2⟩

def pageM1Equiv {C : FilteredRatDGA} {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q')) (p q : ℕ) (hq : m ∣ q) :
    C.E (m + 1) p q ≃ₗ[ℚ] C.E 2 p q :=
  (pageRCast (by omega : m + 1 = 2 + (m - 1)) p (p + q)).trans (pageM1EquivAux hgap p q hq (m - 1) (by omega))

lemma pageM1Equiv_mk {C : FilteredRatDGA} {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q')) (p q : ℕ) (hq : m ∣ q) (z : C.Z (m + 1) p (p + q)) :
    pageM1Equiv hm hgap p q hq (C.pageMk (m + 1) p (p + q) z) =
      C.pageMk 2 p (p + q) ⟨z.1, C.Z_antitone_r (by omega) p (p + q) z.2⟩ := by
  change pageM1EquivAux hgap p q hq (m - 1) (by omega) (pageRCast (by omega) p (p + q) (C.pageMk (m + 1) p (p + q) z)) = _
  rw [pageRCast_mk, pageM1EquivAux_mk]

lemma pageM1Equiv_eMul {C : FilteredRatDGA} {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q')) {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : m ∣ q₁) (hq₂ : m ∣ q₂) (x : C.E (m + 1) p₁ q₁) (y : C.E (m + 1) p₂ q₂) :
    pageM1Equiv hm hgap (p₁ + p₂) (q₁ + q₂) (dvd_add hq₁ hq₂) (C.eMul (m + 1) x y) =
      C.eMul 2 (pageM1Equiv hm hgap p₁ q₁ hq₁ x) (pageM1Equiv hm hgap p₂ q₂ hq₂ y) :=
  Quotient.inductionOn' x fun z₁ => Quotient.inductionOn' y fun z₂ => by
    change pageM1Equiv hm hgap _ _ _ (C.pageCast (m + 1) rfl _ (C.pageMul (m + 1) (C.pageMk (m + 1) _ _ z₁) (C.pageMk (m + 1) _ _ z₂))) =
      C.pageCast 2 rfl _ (C.pageMul 2 (pageM1Equiv hm hgap _ _ _ (C.pageMk (m + 1) _ _ z₁)) (pageM1Equiv hm hgap _ _ _ (C.pageMk (m + 1) _ _ z₂)))
    rw [C.pageMul_mk, C.pageCast_mk, pageM1Equiv_mk, pageM1Equiv_mk, pageM1Equiv_mk, C.pageMul_mk, C.pageCast_mk]

lemma pageM1Equiv_baseClass {E B : SSet.{0}} (p : E ⟶ B) {m : ℕ} (hm : 1 ≤ m)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton ((ratSerreDGA p).E 2 p' q')) (r : ℕ) (u : RatNormCohomology B r) :
    pageM1Equiv hm hgap r 0 (dvd_zero m) (ratBaseClassEr p (m + 1) r (by omega) u) =
      ratBaseClassEr p 2 r le_rfl u :=
  Quotient.inductionOn' u fun _ => pageM1Equiv_mk hm hgap r 0 (dvd_zero m) _

lemma emPath_E_subsingleton_of_large (m : ℕ) {r p q : ℕ} (hpos : 0 < p + q) (hrp : p < r) (hrq : q + 1 < r) :
    Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E r p q) := by
  let C := ratSerreDGA (emPathFibration ℤ m)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hE0 : Subsingleton (RatCohomology (simplicialEMPath ℤ m) (p + q)) := hk ▸ emPath_ratContractible ℤ m k
  have hC0 : Subsingleton (C.Cohomology (p + q)) :=
    (ratNormCohomologyEquiv (simplicialEMPath ℤ m) (p + q)).toEquiv.subsingleton_congr.mpr hE0
  have hAG0 : Subsingleton (C.AssocGraded p q) := ⟨fun a b =>
    Submodule.Quotient.induction_on _ a fun x => Submodule.Quotient.induction_on _ b fun y =>
      (Submodule.Quotient.eq _).mpr (by rw [Subtype.ext (hC0.elim x.1 y.1), sub_self]; exact Submodule.zero_mem _)⟩
  exact (C.convergenceEquiv hrp hrq).toEquiv.subsingleton_congr.mpr hAG0

/-! ### 3. Odd-to-Even Serre Inductive Step -/

private lemma kzStepOdd_em2_vanish (m : ℕ) (hm : 1 ≤ m)
    (hvan : ∀ q, q ≠ 0 → q ≠ m → Subsingleton (RatNormCohomology (simplicialEM ℤ m) q))
    (p' q' : ℕ) (hpos : 0 < p' + q') :
    Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E (m + 2) p' q') := by
  let C := ratSerreDGA (emPathFibration ℤ m)
  have hE2_van : ∀ r s, s ≠ 0 → s ≠ m → Subsingleton (C.E 2 r s) := fun r s h0 hm' => by
    have := hvan s h0 hm'; exact ratSerreE2_subsingleton (emPathTrivialFibration ℤ m) r s
  have hstep : ∀ d : ℕ, C.E (m + 2 + d) p' q' ≃ₗ[ℚ] C.E (m + 2) p' q' := fun d => by
    induction d with
    | zero => exact LinearEquiv.refl ℚ _
    | succ d ih =>
      let t := m + 2 + d
      by_cases hq : q' = 0 ∨ q' = m
      · exact (pageStep_iso_of_E2_zero t p' q' (by omega) (fun _ => hE2_van _ _ (by omega) (by omega))
          (fun hle => by rcases hq with rfl | rfl <;> omega)).trans ih
      · push Not at hq
        haveI : Subsingleton (C.E (m + 2 + d + 1) p' q') := C.subsingleton_E_of_E2 (hE2_van p' q' hq.1 hq.2) _ (by omega)
        haveI : Subsingleton (C.E (m + 2) p' q') := C.subsingleton_E_of_E2 (hE2_van p' q' hq.1 hq.2) _ (by omega)
        exact LinearEquiv.ofBijective 0 ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  exact (hstep (p' + q')).toEquiv.subsingleton_congr.mp (emPath_E_subsingleton_of_large m hpos (by omega) (by omega))

private lemma kzStepOdd_diff_bijective (m : ℕ) (hm : 1 ≤ m)
    (hvan : ∀ q, q ≠ 0 → q ≠ m → Subsingleton (RatNormCohomology (simplicialEM ℤ m) q)) (p' : ℕ) :
    Function.Bijective ((ratSerreDGA (emPathFibration ℤ m)).diff (m + 1) p' (p' + m)) := by
  let C := ratSerreDGA (emPathFibration ℤ m)
  have hE2_van : ∀ r s, s ≠ 0 → s ≠ m → Subsingleton (C.E 2 r s) := fun r s h0 hm' => by
    have := hvan s h0 hm'; exact ratSerreE2_subsingleton (emPathTrivialFibration ℤ m) r s
  constructor
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_)
    have h0 := kzStepOdd_em2_vanish m hm hvan p' m (by omega)
    let S := Submodule.comap (LinearMap.ker (C.diff (m + 1) p' (p' + m))).subtype (C.incomingRange (m + 1) p' (p' + m))
    have hinc : x ∈ C.incomingRange (m + 1) p' (p' + m) :=
      Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero S).mp
        (((C.pageSuccEquiv (m + 1) p' (p' + m)).toEquiv.subsingleton_congr.mp h0).elim (Submodule.Quotient.mk (p := S) ⟨x, hx⟩) 0))
    unfold FilteredRatDGA.incomingRange at hinc
    by_cases hle : m + 1 ≤ p' ∧ 1 ≤ p' + m
    · rw [dif_pos hle] at hinc; rcases hinc with ⟨w, rfl⟩
      have hE := C.subsingleton_E_of_E2 (hE2_van (p' - (m + 1)) (m + m) (by omega) (by omega)) (m + 1) (by omega)
      have hw0 : w = 0 := (C.pageCast (m + 1) rfl (by omega : p' + m - 1 = (p' - (m + 1)) + (m + m))).injective
        (hE.elim _ (C.pageCast (m + 1) rfl (by omega) 0))
      rw [hw0, map_zero]; exact Submodule.zero_mem _
    · rw [dif_neg hle, Submodule.mem_bot] at hinc; exact hinc
  · intro y
    let y' : C.E (m + 1) (p' + (m + 1)) 0 := C.pageCast (m + 1) rfl (by omega : p' + m + 1 = (p' + (m + 1)) + 0) y
    have hdy' : C.diff (m + 1) (p' + (m + 1)) (p' + (m + 1)) y' = 0 := Quotient.inductionOn' y' fun z => by
      change C.diff (m + 1) _ _ (C.pageMk (m + 1) _ _ z) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
      change C.d _ z.1 ∈ C.denom _ _ _; rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem
    have h0 := kzStepOdd_em2_vanish m hm hvan (p' + (m + 1)) 0 (by omega)
    let S := Submodule.comap (LinearMap.ker (C.diff (m + 1) (p' + (m + 1)) (p' + (m + 1)))).subtype (C.incomingRange (m + 1) (p' + (m + 1)) (p' + (m + 1)))
    have hinc : y' ∈ C.incomingRange (m + 1) (p' + (m + 1)) (p' + (m + 1)) :=
      Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero S).mp
        (((C.pageSuccEquiv (m + 1) (p' + (m + 1)) (p' + (m + 1))).toEquiv.subsingleton_congr.mp h0).elim (Submodule.Quotient.mk (p := S) ⟨y', hdy'⟩) 0))
    unfold FilteredRatDGA.incomingRange at hinc; rw [dif_pos (by omega)] at hinc; rcases hinc with ⟨w, hw⟩
    refine ⟨C.pageCast (m + 1) (by omega) (by omega) w, (C.pageCast (m + 1) rfl (by omega : p' + m + 1 = (p' + (m + 1)) + 0)).injective ?_⟩
    change C.pageCast (m + 1) rfl (by omega) (C.diff (m + 1) p' (p' + m) (C.pageCast (m + 1) (by omega) (by omega) w)) = y'
    rw [pageCast_diff, pageCast_trans]; exact hw

private lemma kzStepOdd_cup_comm {E B : SSet.{0}} (p : E ⟶ B) (m : ℕ) (hm : 1 ≤ m)
    (X : (ratSerreDGA p).E (m + 1) 0 m) (y : RatNormCohomology B (m + 1))
    (hdX : (ratSerreDGA p).pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) ((ratSerreDGA p).diff (m + 1) 0 (0 + m) X) =
      ratBaseClassEr p (m + 1) (m + 1) (by omega) y)
    (p' : ℕ) (u : RatNormCohomology B p') :
    ratBaseClassEr p (m + 1) (m + 1 + p') (by omega) (ratNormCohomologyCup B y u) =
      (ratSerreDGA p).pageCast (m + 1) (by omega) (by omega)
        ((ratSerreDGA p).diff (m + 1) p' (p' + m)
          ((ratSerreDGA p).pageCast (m + 1) (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
            (Nat.zero_add p') (by omega) ((ratSerreDGA p).eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u)))) := by
  let C := ratSerreDGA p
  have hdu0 : C.diff (m + 1) p' p' (ratBaseClassEr p (m + 1) p' (by omega) u) = 0 := Quotient.inductionOn' u fun α => by
    change C.diff (m + 1) _ _ (C.pageMk (m + 1) _ _ _) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
    change C.d _ _ ∈ C.denom _ _ _; rw [show (ratSerreDGA p).d p' (ratNormCochainMap p p' α.1) = 0 from by
      change ratNormCoboundary _ p' (ratNormCochainMap p p' α.1) = 0; rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B p' α.1 = 0 from α.2, map_zero]]
    exact (C.denom _ _ _).zero_mem
  have hleib := C.diff_pageMul (m + 1) X (ratBaseClassEr p (m + 1) p' (by omega) u)
  rw [hdu0, map_zero, map_zero, smul_zero, add_zero] at hleib
  rw [ratBaseClassEr_mul p (m + 1) (m + 1) p' (by omega) y u, ← hdX, pageCast_pageMul_left]
  change C.pageCast (m + 1) _ _ (C.pageMul (m + 1) (C.diff (m + 1) 0 (0 + m) X) _) =
    C.pageCast (m + 1) _ _ (C.diff (m + 1) p' (p' + m) (C.pageCast (m + 1) (Nat.zero_add p') (by omega)
      (C.pageCast (m + 1) rfl (by omega) (C.pageMul (m + 1) X (ratBaseClassEr p (m + 1) p' (by omega) u)))))
  rw [pageCast_trans, pageCast_diff, pageCast_trans]
  change _ = C.pageCast (m + 1) _ _ (C.diff (m + 1) (0 + p') (0 + m + p') (C.pageMul (m + 1) X (ratBaseClassEr p (m + 1) p' (by omega) u)))
  rw [hleib, pageCast_trans]

/-- Odd-to-even step: if `H_N^*(K(ℤ, m); ℚ)` is concentrated in degrees `0` and `m` (1D each),
then `H_N^*(K(ℤ, m + 1); ℚ)` is a polynomial algebra `ℚ[y]` on a degree-`(m + 1)` generator `y`. -/
theorem kzStepOdd (m : ℕ) (hm : 1 ≤ m)
    (eF0 : RatNormCohomology (simplicialEM ℤ m) 0 ≃ₗ[ℚ] ℚ) (heF0 : eF0 (ratNormCohomologyOne _) = 1)
    (eFm : RatNormCohomology (simplicialEM ℤ m) m ≃ₗ[ℚ] ℚ)
    (hvan : ∀ q, q ≠ 0 → q ≠ m → Subsingleton (RatNormCohomology (simplicialEM ℤ m) q)) :
    ∃ y : RatNormCohomology (simplicialEM ℤ (m + 1)) (m + 1),
      (∀ r : ℕ, ∃ e : RatNormCohomology (simplicialEM ℤ (m + 1)) (r * (m + 1)) ≃ₗ[ℚ] ℚ, e (ratNormPow _ y r) = 1) ∧
      (∀ d : ℕ, ¬ (m + 1) ∣ d → Subsingleton (RatNormCohomology (simplicialEM ℤ (m + 1)) d)) := by
  let p := emPathFibration ℤ m; let T := emPathTrivialFibration ℤ m; let C := ratSerreDGA p
  let F := simplicialEM ℤ m; let B := simplicialEM ℤ (m + 1)
  have hT : ∀ q, HasRatTrivialMonodromyAt T q := fun q _ _ b ι => emPath_transition_ratRelCohomology_id ℤ m hm b ι _
  have hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q') := fun p' q' hnd => by
    have := hvan q' (fun h0 => hnd (h0 ▸ dvd_zero m)) (fun h1 => hnd (h1 ▸ dvd_refl m))
    exact ratSerreE2_subsingleton T p' q'
  let X : C.E (m + 1) 0 m := (pageM1Equiv hm hgap 0 m (dvd_refl m)).symm ((ratSerreE2Equiv T 0 m (hT m) eFm).symm (ratNormCohomologyOne B))
  let y : RatNormCohomology B (m + 1) :=
    ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0 (pageM1Equiv hm hgap (m + 1) 0 (dvd_zero m)
      (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) (C.diff (m + 1) 0 (0 + m) X)))
  have hdX : C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) (C.diff (m + 1) 0 (0 + m) X) = ratBaseClassEr p (m + 1) (m + 1) (by omega) y := by
    apply (pageM1Equiv hm hgap (m + 1) 0 (dvd_zero m)).injective
    apply (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0).injective
    rw [pageM1Equiv_baseClass p hm hgap (m + 1) y, ratSerreE2Equiv_baseClass T (m + 1) (hT 0) eF0 heF0 y]
  have hcup_bij : ∀ p' : ℕ, Function.Bijective (ratNormCohomologyCup B y : RatNormCohomology B p' →ₗ[ℚ] RatNormCohomology B (m + 1 + p')) := fun p' => by
    have hcomm := kzStepOdd_cup_comm p m hm X y hdX p'
    have hmulX_bij : Function.Bijective (fun u : RatNormCohomology B p' =>
        C.pageCast (m + 1) (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
          (Nat.zero_add p') (by omega) (C.eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u))) := by
      let eL : C.E (m + 1) p' m ≃ₗ[ℚ] RatNormCohomology B p' :=
        (pageM1Equiv hm hgap p' m (dvd_refl m)).trans (ratSerreE2Equiv T p' m (hT m) eFm)
      have hleft : ∀ u : RatNormCohomology B p',
          eL (C.pageCast (m + 1) (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
            (Nat.zero_add p') (by omega) (C.eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u))) = u := fun u => by
        dsimp only [eL, LinearEquiv.trans_apply]
        have hpm : pageM1Equiv hm hgap p' m (dvd_refl m)
            (C.pageCast (m + 1) (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
              (Nat.zero_add p') (by omega) (C.eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u))) =
            C.pageCast 2 (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
              (Nat.zero_add p') (by omega) (C.eMul 2 (q₁ := m) (q₂ := 0) (pageM1Equiv hm hgap 0 m (dvd_refl m) X) (ratBaseClassEr p 2 p' le_rfl u)) := by
          have := pageM1Equiv_eMul hm hgap (dvd_refl m) (dvd_zero m) X (ratBaseClassEr p (m + 1) p' (by omega) u)
          rw [pageM1Equiv_baseClass] at this; rw [← this]
          generalize C.eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u) = w
          refine Quotient.inductionOn' w fun z => by
            change pageM1Equiv hm hgap p' m _ (C.pageCast (m + 1) _ _ (C.pageMk (m + 1) _ _ z)) =
              C.pageCast 2 _ _ (pageM1Equiv hm hgap (0 + p') (m + 0) _ (C.pageMk (m + 1) _ _ z))
            rw [C.pageCast_mk, pageM1Equiv_mk, pageM1Equiv_mk, C.pageCast_mk]
        rw [hpm]; exact ratSerreE2Equiv_mul_vert_horiz T m p' (hT m) eFm (by simp [X]; rfl) u
      exact ⟨fun u₁ u₂ h => by rw [← hleft u₁, ← hleft u₂]; exact congrArg eL h, fun w => ⟨eL w, eL.injective (hleft (eL w))⟩⟩
    have hbase_bij : Function.Bijective (ratBaseClassEr p (m + 1) (m + 1 + p') (by omega)) := by
      let eR : C.E (m + 1) (m + 1 + p') 0 ≃ₗ[ℚ] RatNormCohomology B (m + 1 + p') :=
        (pageM1Equiv hm hgap (m + 1 + p') 0 (dvd_zero m)).trans (ratSerreE2Equiv T (m + 1 + p') 0 (hT 0) eF0)
      have hleft : ∀ u, eR (ratBaseClassEr p (m + 1) (m + 1 + p') (by omega) u) = u := fun u => by
        dsimp only [eR, LinearEquiv.trans_apply]; rw [pageM1Equiv_baseClass, ratSerreE2Equiv_baseClass T _ (hT 0) eF0 heF0]
      exact ⟨fun u₁ u₂ h => by rw [← hleft u₁, ← hleft u₂, h], fun w => ⟨eR w, eR.injective (hleft (eR w))⟩⟩
    have hcomp_bij : Function.Bijective (fun u : RatNormCohomology B p' => ratBaseClassEr p (m + 1) (m + 1 + p') (by omega) (ratNormCohomologyCup B y u)) := by
      have : (fun u : RatNormCohomology B p' => ratBaseClassEr p (m + 1) (m + 1 + p') (by omega) (ratNormCohomologyCup B y u)) =
          (C.pageCast (m + 1) (by omega) (by omega)) ∘ (C.diff (m + 1) p' (p' + m)) ∘
            (fun u => C.pageCast (m + 1) (p₁ := 0 + p') (p₂ := p') (n₁ := (0 + p') + (m + 0)) (n₂ := p' + m)
              (Nat.zero_add p') (by omega) (C.eMul (m + 1) (q₁ := m) (q₂ := 0) X (ratBaseClassEr p (m + 1) p' (by omega) u))) := funext hcomm
      rw [this]; exact (C.pageCast (m + 1) (by omega) (by omega)).bijective.comp ((kzStepOdd_diff_bijective m hm hvan p').comp hmulX_bij)
    exact ⟨fun u₁ u₂ h => hcomp_bij.1 (congrArg _ h), fun v => by
      obtain ⟨u, hu⟩ := hcomp_bij.2 (ratBaseClassEr p (m + 1) (m + 1 + p') (by omega) v); exact ⟨u, hbase_bij.1 hu⟩⟩
  refine ⟨y, ?_, ?_⟩
  · intro r; induction r with
    | zero => exact ⟨(ratNormCohomologyCast B (zero_mul (m + 1))).trans (em_Z_ratNormH0_equiv (m + 1) (by omega)), by
        have hcast : ∀ {a b : ℕ} (h : a = b) (z : RatNormCohomology B a),
            ratNormCohomologyCast B h.symm (ratNormCohomologyCast B h z) = z := by rintro _ _ rfl z; rfl
        dsimp only [LinearEquiv.trans_apply, ratNormPow]; rw [hcast]; exact em_Z_ratNormH0_equiv_one (m + 1) (by omega)⟩
    | succ r ih =>
      obtain ⟨e, he⟩ := ih
      let eCup : RatNormCohomology B (r * (m + 1)) ≃ₗ[ℚ] RatNormCohomology B ((r + 1) * (m + 1)) :=
        (LinearEquiv.ofBijective (ratNormCohomologyCup B y) (hcup_bij (r * (m + 1)))).trans (ratNormCohomologyCast B (by ring))
      exact ⟨eCup.symm.trans e, by change e (eCup.symm (eCup (ratNormPow B y r))) = 1; rw [eCup.symm_apply_apply]; exact he⟩
  · intro d hnd; induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hlt : d < m + 1
      · have hdpos : 0 < d := by by_contra h0; push Not at h0; rw [Nat.eq_zero_of_le_zero h0] at hnd; exact hnd (dvd_zero _)
        have hEm2 := kzStepOdd_em2_vanish m hm hvan d 0 (by omega)
        have hiso : C.E (m + 2) d 0 ≃ₗ[ℚ] C.E (m + 1) d 0 :=
          pageStep_iso_of_E2_zero (m + 1) d 0 (by omega) (fun hle => by omega) (fun hle => by omega)
        exact ((pageM1Equiv hm hgap d 0 (dvd_zero m)).trans (ratSerreE2Equiv T d 0 (hT 0) eF0)).toEquiv.subsingleton_congr.mp
          (hiso.toEquiv.subsingleton_congr.mp hEm2)
      · have hge : m + 1 ≤ d := not_lt.mp hlt
        have hnd' : ¬ (m + 1) ∣ (d - (m + 1)) := fun ⟨c, hc⟩ => hnd ⟨c + 1, by rw [← Nat.add_sub_of_le hge, hc]; ring⟩
        have hsub' := ih (d - (m + 1)) (by omega) hnd'
        exact ((LinearEquiv.ofBijective (ratNormCohomologyCup B y) (hcup_bij (d - (m + 1)))).trans
          (ratNormCohomologyCast B (by omega : m + 1 + (d - (m + 1)) = d))).toEquiv.subsingleton_congr.mp hsub'

/-- Non-vacuous sanity check: `H_N^0(K(ℤ, 2); ℚ) ≃ₗ[ℚ] ℚ` sends `1` to `1`. -/
theorem rationalKZSerreHelpers_sanity :
    em_Z_ratNormH0_equiv 2 (by omega) (ratNormCohomologyOne (simplicialEM ℤ 2)) = 1 :=
  em_Z_ratNormH0_equiv_one 2 (by omega)

end SymmetryPhysics.Topology.GeometricBordism.RationalKZ
