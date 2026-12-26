/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.AffineSimplexGeometry

/-!
# Barycentric Subdivision and Chain Homotopy on Mathlib's Mod-2 Singular Chains

This module constructs mod-2 affine chains `AffChain`, the cone operator `affCone`,
barycentric subdivision `affSd`, and the chain homotopy `affT`, and pushes them forward
to Mathlib's mod-2 singular chain complex
`((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Mod2).obj X`.

## Main Definitions and Theorems

1. **Mod-2 affine chains:** `AffChain`, `affD`, `affCone`, `affPush`, `affSd`, `affT`,
   satisfying `affD ∘ affD = 0`, `affD ∘ affSd = affSd ∘ affD`,
   `affD ∘ affT + affT ∘ affD = id + affSd`, naturality under `affPush`, and support
   containment in `sdSimplicesIter`.
2. **Singular chain complex operators:** `singularChainComplex`, `sdMap`, `sdNatTrans`,
   `sdHomotopy`, `sdHomotopy_naturality`, `sdPow`, and `sdPowHomotopy`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

open CategoryTheory Limits Simplicial
open scoped BigOperators

/-! ### 1. Mod-2 Morphism Arithmetic and Coproduct Desc Helper -/

/-- The coefficient object `𝔽₂` in `ModuleCat.{0} (ZMod 2)`. -/
abbrev Mod2 : ModuleCat.{0} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ZMod 2)

lemma mod2_add_self {A B : ModuleCat.{0} (ZMod 2)} (f : A ⟶ B) : f + f = 0 := by
  ext x; change f x + f x = 0; have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_ofNat, h2, zero_smul]

lemma mod2_neg_eq {A B : ModuleCat.{0} (ZMod 2)} (f : A ⟶ B) : -f = f :=
  add_eq_zero_iff_neg_eq.mp (mod2_add_self f)

lemma mod2_zsmul_neg_one_pow {A B : ModuleCat.{0} (ZMod 2)} (k : ℕ) (f : A ⟶ B) :
    ((-1 : ℤ) ^ k) • f = f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, neg_one_zsmul, mod2_neg_eq, ih]

/-- Universal coproduct map out of `(S.chainComplex Mod2).X n` determined on simplices. -/
noncomputable def descChain {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} (ZMod 2)}
    (f : S _⦋n⦌ → (Mod2 ⟶ T)) : (S.chainComplex Mod2).X n ⟶ T :=
  (S.isColimitChainComplexXCofan Mod2 n).desc (Cofan.mk T f)

@[simp] lemma ι_descChain {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} (ZMod 2)}
    (f : S _⦋n⦌ → (Mod2 ⟶ T)) (σ : S _⦋n⦌) : S.ιChainComplex σ ≫ descChain f = f σ :=
  (S.isColimitChainComplexXCofan Mod2 n).fac (Cofan.mk T f) ⟨σ⟩

/-! ### 2. Mod-2 Affine Chains, Cone, Subdivision, and Homotopy -/

/-- Formal mod-2 chains of affine `m`-simplices inside `Δ^n`. -/
abbrev AffChain (n m : ℕ) : Type := AffSimplex n m →₀ ZMod 2

lemma affChain_add_self {n m : ℕ} (c : AffChain n m) : c + c = 0 := by
  ext v; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_ofNat, h2, zero_smul]

private lemma affChain_linear_eq {n m : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f g : AffChain n m →ₗ[ZMod 2] M)
    (h : ∀ v : AffSimplex n m, f (Finsupp.single v (1 : ZMod 2)) = g (Finsupp.single v (1 : ZMod 2)))
    (c : AffChain n m) : f c = g c :=
  congrArg (fun L => L c) (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v))

/-- Boundary operator on affine chains over `ZMod 2`. -/
noncomputable def affD {n m : ℕ} : AffChain n (m + 1) →ₗ[ZMod 2] AffChain n m :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.toSpanSingleton (ZMod 2) (AffChain n m)
      (∑ i : Fin (m + 2), Finsupp.single (v ∘ i.succAbove) (1 : ZMod 2))

@[simp] lemma affD_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    affD (Finsupp.single v (1 : ZMod 2)) =
      ∑ i : Fin (m + 2), Finsupp.single (v ∘ i.succAbove) (1 : ZMod 2) := by simp [affD]

private lemma succAbove_comp_le {m : ℕ} {j i : Fin (m + 2)} (h : j.1 ≤ i.1) :
    j.castSucc.succAbove ∘ i.succAbove = i.succ.succAbove ∘ j.succAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp [Fin.lt_def] at * <;> omega

/-- `affD ∘ affD = 0` on mod-2 affine chains. -/
theorem affD_affD {n m : ℕ} (c : AffChain n (m + 2)) : affD (affD c) = 0 := by
  refine affChain_linear_eq (affD.comp affD) 0 (fun v => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, affD_single, map_sum]
  let g : Fin (m + 3) × Fin (m + 2) → AffChain n m :=
    fun p => Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ZMod 2)
  change ∑ j : Fin (m + 3), ∑ i : Fin (m + 2), g (j, i) = 0
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (m + 3) × Fin (m + 2) => p.1.1 ≤ p.2.1) g]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 2) => p.1.1 ≤ p.2.1), g p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 2) => ¬ p.1.1 ≤ p.2.1), g p := by
    refine Finset.sum_nbij
      (fun p => (p.2.succ, (⟨min p.1.1 (m + 1), by omega⟩ : Fin (m + 2)))) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := Fin.succ_injective _ (Prod.mk.inj heq).1
      have h1 : p₁.1.1 = p₂.1.1 := by have hm := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at hm; omega
      exact Prod.ext (Fin.ext h1) h2
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by change q.2.1 ≤ q.1.1 - 1; omega⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
    · intro p hp
      rw [Finset.mem_filter] at hp
      let j : Fin (m + 2) := ⟨min p.1.1 (m + 1), by omega⟩
      have hj : j.castSucc = p.1 := Fin.ext (by change min p.1.1 (m + 1) = p.1.1; omega)
      have hji : j.1 ≤ p.2.1 := by change min p.1.1 (m + 1) ≤ p.2.1; omega
      change Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ZMod 2) =
        Finsupp.single ((v ∘ p.2.succ.succAbove) ∘ j.succAbove) (1 : ZMod 2)
      rw [← hj, Function.comp_assoc, Function.comp_assoc, succAbove_comp_le hji]
  rw [hbij, affChain_add_self]

/-- Cone operator on affine chains from a point `p ∈ Δ^n`. -/
noncomputable def affCone {n m : ℕ} (p : StdSimp n) : AffChain n m →ₗ[ZMod 2] AffChain n (m + 1) :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.toSpanSingleton (ZMod 2) (AffChain n (m + 1))
      (Finsupp.single (coneVerts p v) (1 : ZMod 2))

@[simp] lemma affCone_single {n m : ℕ} (p : StdSimp n) (v : AffSimplex n m) :
    affCone p (Finsupp.single v (1 : ZMod 2)) = Finsupp.single (coneVerts p v) (1 : ZMod 2) := by
  simp [affCone]

lemma affD_affCone_zero {n : ℕ} (p : StdSimp n) (v : AffSimplex n 0) :
    affD (affCone p (Finsupp.single v (1 : ZMod 2))) =
      Finsupp.single v (1 : ZMod 2) + Finsupp.single (fun _ => p) (1 : ZMod 2) := by
  rw [affCone_single, affD_single, Fin.sum_univ_two, coneVerts_comp_succAbove_zero]
  congr 1; congr 1; funext a; fin_cases a; simp [coneVerts]

lemma affD_affCone_succ {n m : ℕ} (p : StdSimp n) (c : AffChain n (m + 1)) :
    affD (affCone p c) = c + affCone p (affD c) := by
  refine affChain_linear_eq (affD.comp (affCone p)) (LinearMap.id + (affCone p).comp affD)
    (fun v => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, affCone_single,
    affD_single]
  rw [Fin.sum_univ_succ, coneVerts_comp_succAbove_zero, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affCone_single, coneVerts_comp_succAbove_succ]

/-- Pushforward of affine chains along an affine map `w : Δ^n → Δ^k`. -/
noncomputable def affPush {k n m : ℕ} (w : AffSimplex k n) :
    AffChain n m →ₗ[ZMod 2] AffChain k m :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.toSpanSingleton (ZMod 2) (AffChain k m)
      (Finsupp.single (fun a => affineSimplex w (v a)) (1 : ZMod 2))

@[simp] lemma affPush_single {k n m : ℕ} (w : AffSimplex k n) (v : AffSimplex n m) :
    affPush w (Finsupp.single v (1 : ZMod 2)) =
      Finsupp.single (fun a => affineSimplex w (v a)) (1 : ZMod 2) := by simp [affPush]

lemma affPush_affD {k n m : ℕ} (w : AffSimplex k n) (c : AffChain n (m + 1)) :
    affPush w (affD c) = affD (affPush w c) := by
  refine affChain_linear_eq ((affPush w).comp affD) (affD.comp (affPush w)) (fun v => ?_) c
  simp only [LinearMap.comp_apply, affD_single, map_sum, affPush_single]; rfl

lemma affPush_affCone {k n m : ℕ} (w : AffSimplex k n) (p : StdSimp n) (c : AffChain n m) :
    affPush w (affCone p c) = affCone (affineSimplex w p) (affPush w c) := by
  refine affChain_linear_eq ((affPush w).comp (affCone p))
    ((affCone (affineSimplex w p)).comp (affPush w)) (fun v => ?_) c
  simp [affineSimplex_coneVerts]

/-- Barycentric subdivision operator on affine chains over `ZMod 2`. -/
noncomputable def affSd {n : ℕ} (m : ℕ) : AffChain n m →ₗ[ZMod 2] AffChain n m :=
  match m with
  | 0 => LinearMap.id
  | m + 1 =>
    Finsupp.lsum (ZMod 2) fun v =>
      LinearMap.toSpanSingleton (ZMod 2) (AffChain n (m + 1))
        (affCone (barycenter v) (affSd m (affD (Finsupp.single v (1 : ZMod 2)))))

@[simp] lemma affSd_zero {n : ℕ} (c : AffChain n 0) : affSd 0 c = c := rfl

@[simp] lemma affSd_succ_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    affSd (m + 1) (Finsupp.single v (1 : ZMod 2)) =
      affCone (barycenter v) (affSd m (affD (Finsupp.single v (1 : ZMod 2)))) := by simp [affSd]

/-- Barycentric subdivision commutes with the boundary operator on affine chains. -/
theorem affD_affSd {n : ℕ} (m : ℕ) (c : AffChain n (m + 1)) :
    affD (affSd (m + 1) c) = affSd m (affD c) := by
  induction m with
  | zero =>
    refine affChain_linear_eq (affD.comp (affSd 1)) ((affSd 0).comp affD) (fun v => ?_) c
    simp only [LinearMap.comp_apply, affSd_succ_single, affSd_zero, affD_single]
    rw [Fin.sum_univ_two, map_add, map_add, affD_affCone_zero, affD_affCone_zero]
    calc (Finsupp.single (v ∘ (0 : Fin 2).succAbove) (1 : ZMod 2) +
            Finsupp.single (fun _ => barycenter v) (1 : ZMod 2)) +
          (Finsupp.single (v ∘ (1 : Fin 2).succAbove) (1 : ZMod 2) +
            Finsupp.single (fun _ => barycenter v) (1 : ZMod 2))
        = (Finsupp.single (v ∘ (0 : Fin 2).succAbove) (1 : ZMod 2) +
            Finsupp.single (v ∘ (1 : Fin 2).succAbove) (1 : ZMod 2)) +
          (Finsupp.single (fun _ => barycenter v) (1 : ZMod 2) +
            Finsupp.single (fun _ => barycenter v) (1 : ZMod 2)) := by abel
      _ = _ := by rw [affChain_add_self, add_zero]
  | succ m ih =>
    refine affChain_linear_eq (affD.comp (affSd (m + 2))) ((affSd (m + 1)).comp affD)
      (fun v => ?_) c
    simp only [LinearMap.comp_apply, affSd_succ_single, affD_affCone_succ]
    rw [ih, affD_affD, map_zero, map_zero, add_zero]

/-- Naturality of `affSd` under affine pushforwards. -/
theorem affPush_affSd {k n : ℕ} (w : AffSimplex k n) (m : ℕ) (c : AffChain n m) :
    affPush w (affSd m c) = affSd m (affPush w c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine affChain_linear_eq ((affPush w).comp (affSd (m + 1)))
      ((affSd (m + 1)).comp (affPush w)) (fun v => ?_) c
    simp only [LinearMap.comp_apply, affSd_succ_single, affPush_affCone, affineSimplex_barycenter,
      ih, affPush_affD, affPush_single]

/-- Chain homotopy operator `affT : AffChain n m →ₗ AffChain n (m + 1)` between `id` and `affSd`. -/
noncomputable def affT {n : ℕ} (m : ℕ) : AffChain n m →ₗ[ZMod 2] AffChain n (m + 1) :=
  match m with
  | 0 => 0
  | m + 1 =>
    Finsupp.lsum (ZMod 2) fun v =>
      LinearMap.toSpanSingleton (ZMod 2) (AffChain n (m + 2))
        (affCone (barycenter v)
          (Finsupp.single v (1 : ZMod 2) +
            affSd (m + 1) (Finsupp.single v (1 : ZMod 2)) +
            affT m (affD (Finsupp.single v (1 : ZMod 2)))))

@[simp] lemma affT_zero {n : ℕ} (c : AffChain n 0) : affT 0 c = 0 := rfl

@[simp] lemma affT_succ_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    affT (m + 1) (Finsupp.single v (1 : ZMod 2)) =
      affCone (barycenter v) (Finsupp.single v 1 + affSd (m + 1) (Finsupp.single v 1) +
        affT m (affD (Finsupp.single v 1))) := by simp [affT]

/-- Degree-0 homotopy identity `affD (affT 0 c) = c + affSd 0 c`. -/
theorem affD_affT_zero {n : ℕ} (c : AffChain n 0) : affD (affT 0 c) = c + affSd 0 c := by
  rw [affT_zero, map_zero, affSd_zero, affChain_add_self]

/-- Chain homotopy identity `affD (affT (m + 1) c) + affT m (affD c) = c + affSd (m + 1) c`. -/
theorem affD_affT_add_affT_affD {n : ℕ} (m : ℕ) (c : AffChain n (m + 1)) :
    affD (affT (m + 1) c) + affT m (affD c) = c + affSd (m + 1) c := by
  induction m with
  | zero =>
    refine affChain_linear_eq (affD.comp (affT 1) + (affT 0).comp affD)
      (LinearMap.id + affSd 1) (fun v => ?_) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, affT_succ_single,
      affD_affCone_succ]
    have h0 : affD (Finsupp.single v (1 : ZMod 2) + affSd 1 (Finsupp.single v 1) +
        affT 0 (affD (Finsupp.single v 1))) = 0 := by
      rw [map_add, map_add, affD_affSd 0, affD_affT_zero, affChain_add_self]
    rw [h0, map_zero, add_zero, add_assoc, affChain_add_self, add_zero]
  | succ k ih =>
    refine affChain_linear_eq (affD.comp (affT (k + 2)) + (affT (k + 1)).comp affD)
      (LinearMap.id + affSd (k + 2)) (fun v => ?_) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, affT_succ_single,
      affD_affCone_succ]
    have hT := ih (affD (Finsupp.single v (1 : ZMod 2)))
    rw [affD_affD, map_zero, add_zero] at hT
    have h0 : affD (Finsupp.single v (1 : ZMod 2) + affSd (k + 2) (Finsupp.single v 1) +
        affT (k + 1) (affD (Finsupp.single v 1))) = 0 := by
      rw [map_add, map_add, affD_affSd (k + 1), hT, affChain_add_self]
    rw [h0, map_zero, add_zero, add_assoc, affChain_add_self, add_zero]

/-- Naturality of `affT` under affine pushforwards. -/
theorem affPush_affT {k n : ℕ} (w : AffSimplex k n) (m : ℕ) (c : AffChain n m) :
    affPush w (affT m c) = affT m (affPush w c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine affChain_linear_eq ((affPush w).comp (affT (m + 1)))
      ((affT (m + 1)).comp (affPush w)) (fun v => ?_) c
    simp only [LinearMap.comp_apply, affT_succ_single, affPush_affCone, affineSimplex_barycenter,
      affPush_single, map_add, affPush_affSd, ih, affPush_affD]

/-! ### 3. Support Containment in `sdSimplicesIter` -/

private lemma affChain_eq_sum_support {n m : ℕ} (c : AffChain n m) :
    c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ZMod 2) := by
  ext x; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact not_not.mp h

lemma mem_support_affCone {n m : ℕ} {p : StdSimp n} {c : AffChain n m}
    {u : AffSimplex n (m + 1)} (hu : u ∈ (affCone p c).support) :
    ∃ v ∈ c.support, u = coneVerts p v := by
  rw [affChain_eq_sum_support c, map_sum] at hu
  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  rw [map_smul, affCone_single] at hvu; exact ⟨v, hv, by simpa using Finsupp.support_smul hvu⟩

lemma mem_support_affPush {k n m : ℕ} {w : AffSimplex k n} {c : AffChain n m}
    {u : AffSimplex k m} (hu : u ∈ (affPush w c).support) :
    ∃ v ∈ c.support, u = fun a => affineSimplex w (v a) := by
  rw [affChain_eq_sum_support c, map_sum] at hu
  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  rw [map_smul, affPush_single] at hvu; exact ⟨v, hv, by simpa using Finsupp.support_smul hvu⟩

/-- Every simplex in the support of `affSd m (single stdVertex 1)` lies in `sdSimplices m`. -/
lemma mem_sdSimplices_of_mem_support_affSd (m : ℕ) :
    ∀ {u : AffSimplex m m},
      u ∈ (affSd m (Finsupp.single (stdVertex : AffSimplex m m) (1 : ZMod 2))).support →
      u ∈ sdSimplices m := by
  induction m with
  | zero =>
    intro u hu; rw [affSd_zero] at hu; simpa [sdSimplices] using hu
  | succ m ih =>
    classical
    intro u hu
    rw [affSd_succ_single] at hu
    obtain ⟨v, hv, rfl⟩ := mem_support_affCone hu
    rw [affD_single, map_sum] at hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    have hface : (stdVertex ∘ i.succAbove : AffSimplex (m + 1) m) =
        fun a => affineSimplex (faceVerts i) (stdVertex a) := by
      funext a; simp [faceVerts]
    rw [hface, ← affPush_single, ← affPush_affSd] at hvi
    obtain ⟨w, hw, rfl⟩ := mem_support_affPush hvi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, ih hw, rfl⟩⟩

/-- Every simplex in the support of `(affSd n)^[k] (single stdVertex 1)` lies in
`sdSimplicesIter n k`. -/
lemma mem_sdSimplicesIter_of_mem_support_affSd_iter (n k : ℕ) :
    ∀ {u : AffSimplex n n},
      u ∈ ((affSd n)^[k] (Finsupp.single (stdVertex : AffSimplex n n) (1 : ZMod 2))).support →
      u ∈ sdSimplicesIter n k := by
  induction k with
  | zero => intro u hu; simpa [sdSimplicesIter] using hu
  | succ k ih =>
    classical
    intro u hu
    rw [Function.iterate_succ_apply'] at hu
    set c := (affSd n)^[k] (Finsupp.single (stdVertex : AffSimplex n n) (1 : ZMod 2))
    rw [affChain_eq_sum_support c, map_sum] at hu
    obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
    rw [map_smul] at hvu
    have hvu' : u ∈ (affSd n (Finsupp.single v (1 : ZMod 2))).support := Finsupp.support_smul hvu
    have hv_eq : v = fun a => affineSimplex v (stdVertex a) := by funext a; simp
    rw [hv_eq, ← affPush_single, ← affPush_affSd] at hvu'
    obtain ⟨w, hw, rfl⟩ := mem_support_affPush hvu'
    exact Finset.mem_biUnion.mpr
      ⟨v, ih hv, Finset.mem_image.mpr ⟨w, mem_sdSimplices_of_mem_support_affSd n hw, rfl⟩⟩

/-! ### 4. Barycentric Subdivision and Chain Homotopy on Mathlib's Singular Chain Complex -/

/-- Mathlib's mod-2 singular chain complex of `X : TopCat.{0}`. -/
noncomputable abbrev singularChainComplex (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (TopCat.toSSet.obj X).chainComplex Mod2

lemma singularChainComplex_eq (X : TopCat.{0}) :
    singularChainComplex X =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Mod2).obj X := rfl

/-- Induced map on mod-2 singular chain complexes from a continuous map `f : X ⟶ Y`. -/
noncomputable abbrev singularChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularChainComplex X ⟶ singularChainComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) Mod2

lemma singularChainMap_eq {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularChainMap f =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Mod2).map f := rfl

/-- Precompose a singular `n`-simplex `σ` in `X` with an affine map `v : Δ^m → Δ^n`. -/
noncomputable def precompAff (X : TopCat.{0}) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (v : AffSimplex n m) : (TopCat.toSSet.obj X) _⦋m⦌ :=
  (X.toSSetObjEquiv (.op ⦋m⦌)).symm ((X.toSSetObjEquiv (.op ⦋n⦌) σ).comp (affineSimplex v))

@[simp] lemma precompAff_stdVertex (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    precompAff X σ (stdVertex : AffSimplex n n) = σ := by simp [precompAff]

lemma precompAff_comp (X : TopCat.{0}) {k n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (w : AffSimplex k n) (v : AffSimplex n m) :
    precompAff X (precompAff X σ w) v = precompAff X σ (fun a => affineSimplex w (v a)) := by
  simp [precompAff, ContinuousMap.comp_assoc, affineSimplex_comp]

lemma precompAff_faceVerts (X : TopCat.{0}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    precompAff X σ (faceVerts i) = (TopCat.toSSet.obj X).δ i σ := by
  apply (X.toSSetObjEquiv (.op ⦋n⦌)).injective
  simp only [precompAff, Equiv.apply_symm_apply, affineSimplex_faceVerts]; ext t; rfl

lemma precompAff_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (v : AffSimplex n m) :
    (TopCat.toSSet.map f).app (.op ⦋m⦌) (precompAff X σ v) =
      precompAff Y ((TopCat.toSSet.map f).app (.op ⦋n⦌) σ) v := by
  apply (Y.toSSetObjEquiv (.op ⦋m⦌)).injective; ext t; rfl

/-- Push an affine `m`-chain in `Δ^n` forward along a singular `n`-simplex `σ` in `X`
as a linear map `AffChain n m →ₗ[ZMod 2] (Mod2 ⟶ (singularChainComplex X).X m)`. -/
noncomputable def pushAffChain (X : TopCat.{0}) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    AffChain n m →ₗ[ZMod 2] (Mod2 ⟶ (singularChainComplex X).X m) :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.toSpanSingleton (ZMod 2) (Mod2 ⟶ (singularChainComplex X).X m)
      ((TopCat.toSSet.obj X).ιChainComplex (precompAff X σ v))

@[simp] lemma pushAffChain_single (X : TopCat.{0}) {n m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (v : AffSimplex n m) : pushAffChain X σ (Finsupp.single v (1 : ZMod 2)) =
      (TopCat.toSSet.obj X).ιChainComplex (precompAff X σ v) := by simp [pushAffChain]

private noncomputable def postCompLinear {A B C : ModuleCat.{0} (ZMod 2)} (g : B ⟶ C) :
    (A ⟶ B) →ₗ[ZMod 2] (A ⟶ C) where
  toFun f := f ≫ g
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := Linear.smul_comp A B C r f g

lemma pushAffChain_d (X : TopCat.{0}) {n m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (c : AffChain n (m + 1)) :
    pushAffChain X σ c ≫ (singularChainComplex X).d (m + 1) m = pushAffChain X σ (affD c) := by
  refine affChain_linear_eq
    ((postCompLinear ((singularChainComplex X).d (m + 1) m)).comp (pushAffChain X σ))
    ((pushAffChain X σ).comp affD) (fun v => ?_) c
  simp only [LinearMap.comp_apply, postCompLinear, LinearMap.coe_mk, AddHom.coe_mk,
    pushAffChain_single, SSet.ιChainComplex_d, affD_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mod2_zsmul_neg_one_pow, ← precompAff_faceVerts, precompAff_comp]
  congr 1; congr 1; funext a; exact affineSimplex_eval_stdVertex v (i.succAbove a)

lemma pushAffChain_affPush (X : TopCat.{0}) {k n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (w : AffSimplex k n) (c : AffChain n m) :
    pushAffChain X σ (affPush w c) = pushAffChain X (precompAff X σ w) c := by
  refine affChain_linear_eq ((pushAffChain X σ).comp (affPush w))
    (pushAffChain X (precompAff X σ w)) (fun v => ?_) c
  simp [precompAff_comp]

lemma pushAffChain_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (c : AffChain n m) :
    pushAffChain X σ c ≫ (singularChainMap f).f m =
      pushAffChain Y ((TopCat.toSSet.map f).app (.op ⦋n⦌) σ) c := by
  refine affChain_linear_eq
    ((postCompLinear ((singularChainMap f).f m)).comp (pushAffChain X σ))
    (pushAffChain Y ((TopCat.toSSet.map f).app (.op ⦋n⦌) σ)) (fun v => ?_) c
  simp [postCompLinear, precompAff_map]

/-- The barycentric subdivision chain map `sd : C_*(X; 𝔽₂) ⟶ C_*(X; 𝔽₂)`. -/
noncomputable def sdMap (X : TopCat.{0}) :
    singularChainComplex X ⟶ singularChainComplex X where
  f n := descChain fun σ => pushAffChain X σ (affSd n (Finsupp.single stdVertex (1 : ZMod 2)))
  comm' m n hmn := by
    change n + 1 = m at hmn
    subst hmn
    refine SSet.chainComplex_hom_ext fun σ => ?_
    rw [← Category.assoc, ι_descChain, pushAffChain_d, affD_affSd, SSet.ιChainComplex_d_assoc,
      Preadditive.sum_comp, affD_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, ι_descChain]
    have hf : (stdVertex ∘ i.succAbove : AffSimplex (n + 1) n) =
        fun a => affineSimplex (faceVerts i) (stdVertex a) := by
      funext a; simp [faceVerts]
    rw [hf, ← affPush_single, ← affPush_affSd, pushAffChain_affPush, precompAff_faceVerts]

@[simp] lemma ι_sdMap_f (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdMap X).f n =
      pushAffChain X σ (affSd n (Finsupp.single stdVertex (1 : ZMod 2))) := ι_descChain _ σ

/-- Naturality of barycentric subdivision `sd` with respect to continuous maps. -/
theorem sdMap_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    sdMap X ≫ singularChainMap f = singularChainMap f ≫ sdMap Y := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun σ => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ι_sdMap_f,
    pushAffChain_map, ← Category.assoc, SSet.ι_chainComplexMap_f, ι_sdMap_f]

/-- Barycentric subdivision as a natural endomorphism of the mod-2 singular chain complex functor. -/
noncomputable def sdNatTrans :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Mod2) ⟶
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Mod2) where
  app X := sdMap X
  naturality _ _ f := (sdMap_naturality f).symm

/-- Degree-`(i, i + 1)` component of the subdivision homotopy `T`. -/
noncomputable def sdHomotopyStep (X : TopCat.{0}) (i : ℕ) :
    (singularChainComplex X).X i ⟶ (singularChainComplex X).X (i + 1) :=
  descChain fun σ => pushAffChain X σ (affT i (Finsupp.single stdVertex (1 : ZMod 2)))

@[simp] lemma ι_sdHomotopyStep (X : TopCat.{0}) {i : ℕ} (σ : (TopCat.toSSet.obj X) _⦋i⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ sdHomotopyStep X i =
      pushAffChain X σ (affT i (Finsupp.single stdVertex (1 : ZMod 2))) := ι_descChain _ σ

/-- The explicit chain homotopy `T : Homotopy (𝟙 C_*(X)) (sdMap X)`. -/
noncomputable def sdHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (singularChainComplex X)) (sdMap X) where
  hom i j :=
    if h : j = i + 1 then
      sdHomotopyStep X i ≫ eqToHom (congrArg (singularChainComplex X).X h.symm)
    else 0
  zero i j hij := by
    have hne : j ≠ i + 1 := fun h => hij (by change i + 1 = j; exact h.symm)
    simp [hne]
  comm i := by
    refine SSet.chainComplex_hom_ext fun σ => ?_
    simp only [HomologicalComplex.id_f, Category.comp_id, Preadditive.comp_add, ι_sdMap_f]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
      simp only [comp_zero, zero_add, dif_pos rfl, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, ι_sdHomotopyStep, pushAffChain_d, affD_affT_zero, affSd_zero,
        affChain_add_self, map_zero, zero_add, pushAffChain_single, precompAff_stdVertex]
    | succ m =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
      have hprev :
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            sdHomotopyStep X (m + 1) ≫ (singularChainComplex X).d (m + 2) (m + 1) =
          pushAffChain X σ (affD (affT (m + 1) (Finsupp.single stdVertex (1 : ZMod 2)))) := by
        rw [← Category.assoc, ι_sdHomotopyStep, pushAffChain_d]
      have hdnext :
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            (singularChainComplex X).d (m + 1) m ≫ sdHomotopyStep X m =
          pushAffChain X σ
            (affT m (affD (Finsupp.single (stdVertex : AffSimplex (m + 1) (m + 1)) (1 : ZMod 2)))) := by
        rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, affD_single, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, ι_sdHomotopyStep]
        have hf : (stdVertex ∘ j.succAbove : AffSimplex (m + 1) m) =
            fun a => affineSimplex (faceVerts j) (stdVertex a) := by
          funext a; simp [faceVerts]
        rw [hf, ← affPush_single, ← affPush_affT, pushAffChain_affPush, precompAff_faceVerts]
      have hcomb := (add_comm _ _).trans
        (affD_affT_add_affT_affD m
          (Finsupp.single (stdVertex : AffSimplex (m + 1) (m + 1)) (1 : ZMod 2)))
      rw [hprev, hdnext, ← map_add, hcomb, map_add, add_assoc, mod2_add_self, add_zero,
        pushAffChain_single, precompAff_stdVertex]

@[simp] lemma ι_sdHomotopy_hom (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdHomotopy X).hom n (n + 1) =
      pushAffChain X σ (affT n (Finsupp.single stdVertex (1 : ZMod 2))) := by
  simp only [sdHomotopy, dif_pos rfl, eqToHom_refl, Category.comp_id, ι_sdHomotopyStep]

/-- Naturality of the subdivision chain homotopy `sdHomotopy`. -/
theorem sdHomotopy_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (i j : ℕ) :
    (sdHomotopy X).hom i j ≫ (singularChainMap f).f j =
      (singularChainMap f).f i ≫ (sdHomotopy Y).hom i j := by
  by_cases h : j = i + 1
  · subst h; refine SSet.chainComplex_hom_ext fun σ => ?_
    rw [← Category.assoc, ι_sdHomotopy_hom, pushAffChain_map, ← Category.assoc,
      SSet.ι_chainComplexMap_f, ι_sdHomotopy_hom]
  · simp [sdHomotopy, h]

/-- The `k`-fold iterated barycentric subdivision chain map `sd^k`. -/
noncomputable def sdPow (X : TopCat.{0}) (k : ℕ) :
    singularChainComplex X ⟶ singularChainComplex X :=
  match k with
  | 0 => 𝟙 (singularChainComplex X)
  | k + 1 => sdPow X k ≫ sdMap X

lemma ι_sdPow_f (X : TopCat.{0}) {n : ℕ} (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdPow X k).f n =
      pushAffChain X σ ((affSd n)^[k] (Finsupp.single stdVertex (1 : ZMod 2))) := by
  induction k with
  | zero => simp [sdPow]
  | succ k ih =>
    rw [sdPow, HomologicalComplex.comp_f, ← Category.assoc, ih, Function.iterate_succ_apply']
    refine affChain_linear_eq ((postCompLinear ((sdMap X).f n)).comp (pushAffChain X σ))
      ((pushAffChain X σ).comp (affSd n)) (fun v => ?_) _
    simp only [LinearMap.comp_apply, postCompLinear, LinearMap.coe_mk, AddHom.coe_mk,
      pushAffChain_single, ι_sdMap_f]
    have hv : v = fun a => affineSimplex v (stdVertex a) := by funext a; simp
    conv_rhs => rw [hv, ← affPush_single, ← affPush_affSd, pushAffChain_affPush]

/-- The `k`-fold iterated subdivision chain homotopy `D_k : Homotopy (𝟙 C_*(X)) (sdPow X k)`. -/
noncomputable def sdPowHomotopy (X : TopCat.{0}) (k : ℕ) :
    Homotopy (𝟙 (singularChainComplex X)) (sdPow X k) :=
  match k with
  | 0 => Homotopy.refl (𝟙 (singularChainComplex X))
  | k + 1 =>
    (sdPowHomotopy X k).trans
      ((Homotopy.ofEq (Category.comp_id (sdPow X k)).symm).trans
        ((sdHomotopy X).compLeft (sdPow X k)))

lemma sdPowHomotopy_hom_succ (X : TopCat.{0}) (k i j : ℕ) :
    (sdPowHomotopy X (k + 1)).hom i j =
      (sdPowHomotopy X k).hom i j + (sdPow X k).f i ≫ (sdHomotopy X).hom i j := by
  change (sdPowHomotopy X k).hom i j + (0 + (sdPow X k).f i ≫ (sdHomotopy X).hom i j) = _
  rw [zero_add]

lemma sdPowHomotopy_hom_zero (X : TopCat.{0}) (i j : ℕ) :
    (sdPowHomotopy X 0).hom i j = 0 := rfl

end SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
