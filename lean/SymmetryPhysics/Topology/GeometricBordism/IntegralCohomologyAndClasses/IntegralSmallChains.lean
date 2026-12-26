/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SmallChains

/-!
# Integral Barycentric Subdivision and Adaptive Small-Chains Deformation Retract

Generalizes barycentric subdivision and the adaptive small-chains strong deformation retract
from `ZMod 2` to `ℤ`, reusing `AffineSimplexGeometry` and `SmallChains` (`IsSmall`,
`smallSSet`, `smallOrder`).

## Main Definitions and Theorems

1. **Signed affine chains over `ℤ`:** `IntAffChain`, `intAffD`, `intAffCone`, `intAffSd`,
   `intAffT`, satisfying `intAffD ∘ intAffD = 0`, `intAffD ∘ intAffSd = intAffSd ∘ intAffD`,
   and `intAffD ∘ intAffT + intAffT ∘ intAffD = id - intAffSd`.
2. **Integral singular and small chains:** `intSingularChainComplex`, `intSmallChains`,
   and the strong deformation retract `intSmallChainsIncl_homotopyEquiv`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains

open CategoryTheory Limits Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### 1. Integral Coefficient Object and Signed Affine Chains -/

/-- The coefficient object `ℤ` in `ModuleCat.{0} ℤ`. -/
abbrev ZModObj : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Universal coproduct map out of `(S.chainComplex ZModObj).X n` determined on simplices. -/
noncomputable def intDescChain {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    (f : S _⦋n⦌ → (ZModObj ⟶ T)) : (S.chainComplex ZModObj).X n ⟶ T :=
  (S.isColimitChainComplexXCofan ZModObj n).desc (Cofan.mk T f)

@[simp] lemma ι_intDescChain {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    (f : S _⦋n⦌ → (ZModObj ⟶ T)) (σ : S _⦋n⦌) : S.ιChainComplex σ ≫ intDescChain f = f σ :=
  (S.isColimitChainComplexXCofan ZModObj n).fac (Cofan.mk T f) ⟨σ⟩

/-- Formal integral chains of affine `m`-simplices inside `Δ^n`. -/
abbrev IntAffChain (n m : ℕ) : Type := AffSimplex n m →₀ ℤ

private lemma intAffChain_linear_eq {n m : ℕ} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : IntAffChain n m →ₗ[ℤ] M)
    (h : ∀ v : AffSimplex n m, f (Finsupp.single v (1 : ℤ)) = g (Finsupp.single v (1 : ℤ)))
    (c : IntAffChain n m) : f c = g c :=
  congrArg (fun L => L c) (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v))

/-- Signed boundary operator on integral affine chains. -/
noncomputable def intAffD {n m : ℕ} : IntAffChain n (m + 1) →ₗ[ℤ] IntAffChain n m :=
  Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (IntAffChain n m)
    (∑ i : Fin (m + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℤ))

@[simp] lemma intAffD_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    intAffD (Finsupp.single v (1 : ℤ)) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℤ) := by
  simp [intAffD]

private lemma succAbove_comp_le {m : ℕ} {j i : Fin (m + 2)} (h : j.1 ≤ i.1) :
    j.castSucc.succAbove ∘ i.succAbove = i.succ.succAbove ∘ j.succAbove := by
  funext a; apply Fin.ext; simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp [Fin.lt_def] at * <;> omega

/-- `intAffD ∘ intAffD = 0` on integral affine chains. -/
theorem intAffD_intAffD {n m : ℕ} (c : IntAffChain n (m + 2)) : intAffD (intAffD c) = 0 := by
  refine intAffChain_linear_eq (intAffD.comp intAffD) 0 (fun v => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, intAffD_single, map_sum, map_smul]
  let g : Fin (m + 3) × Fin (m + 2) → IntAffChain n m := fun p =>
    ((-1 : ℤ) ^ (p.1.1 + p.2.1)) • Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℤ)
  have hrew : (∑ j : Fin (m + 3), (-1 : ℤ) ^ j.1 •
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.1 • Finsupp.single ((v ∘ j.succAbove) ∘ i.succAbove) 1) =
      ∑ p : Fin (m + 3) × Fin (m + 2), g p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← pow_add]
  rw [hrew, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (m + 3) × Fin (m + 2) => p.1.1 ≤ p.2.1) g]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 2) => p.1.1 ≤ p.2.1), g p =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 2) => ¬ p.1.1 ≤ p.2.1), g p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij
      (fun p => (p.2.succ, (⟨min p.1.1 (m + 1), by omega⟩ : Fin (m + 2)))) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h2 := Fin.succ_injective _ (Prod.mk.inj heq).1
      have h1 : p₁.1.1 = p₂.1.1 := by have hm := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at hm; omega
      exact Prod.ext (Fin.ext h1) h2
    · intro q hq; rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩),
        by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by change q.2.1 ≤ q.1.1 - 1; omega⟩,
        by apply Prod.ext <;> apply Fin.ext <;> simp <;> omega⟩
    · intro p hp; rw [Finset.mem_filter] at hp
      let j : Fin (m + 2) := ⟨min p.1.1 (m + 1), by omega⟩
      have hj : j.castSucc = p.1 := Fin.ext (by change min p.1.1 (m + 1) = p.1.1; omega)
      have hji : j.1 ≤ p.2.1 := by change min p.1.1 (m + 1) ≤ p.2.1; omega
      dsimp only [g]
      have hface : (v ∘ p.1.succAbove) ∘ p.2.succAbove = (v ∘ p.2.succ.succAbove) ∘ j.succAbove := by
        rw [← hj, Function.comp_assoc, Function.comp_assoc, succAbove_comp_le hji]
      rw [hface, ← neg_smul]; congr 1
      have hval : (p.2.succ : ℕ) + j.1 = p.1.1 + p.2.1 + 1 := by simp only [Fin.val_succ, j]; omega
      rw [hval, pow_succ, mul_neg_one, neg_neg]
  rw [hbij, neg_add_cancel]

/-- Cone operator on integral affine chains from `p ∈ Δ^n`. -/
noncomputable def intAffCone {n m : ℕ} (p : StdSimp n) : IntAffChain n m →ₗ[ℤ] IntAffChain n (m + 1) :=
  Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (IntAffChain n (m + 1)) (Finsupp.single (coneVerts p v) (1 : ℤ))

@[simp] lemma intAffCone_single {n m : ℕ} (p : StdSimp n) (v : AffSimplex n m) :
    intAffCone p (Finsupp.single v (1 : ℤ)) = Finsupp.single (coneVerts p v) (1 : ℤ) := by simp [intAffCone]

lemma intAffD_intAffCone_zero {n : ℕ} (p : StdSimp n) (v : AffSimplex n 0) :
    intAffD (intAffCone p (Finsupp.single v (1 : ℤ))) =
      Finsupp.single v (1 : ℤ) - Finsupp.single (fun _ => p) (1 : ℤ) := by
  rw [intAffCone_single, intAffD_single, Fin.sum_univ_two, coneVerts_comp_succAbove_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg]
  congr 1; congr 1; funext a; fin_cases a; simp [coneVerts]

lemma intAffD_intAffCone_succ {n m : ℕ} (p : StdSimp n) (c : IntAffChain n (m + 1)) :
    intAffD (intAffCone p c) = c - intAffCone p (intAffD c) := by
  refine intAffChain_linear_eq (intAffD.comp (intAffCone p)) (LinearMap.id - (intAffCone p).comp intAffD) (fun v => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, intAffCone_single, intAffD_single]
  rw [Fin.sum_univ_succ, coneVerts_comp_succAbove_zero, Fin.val_zero, pow_zero, one_smul,
    map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, intAffCone_single, coneVerts_comp_succAbove_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- Pushforward of integral affine chains along `w : Δ^n → Δ^k`. -/
noncomputable def intAffPush {k n m : ℕ} (w : AffSimplex k n) : IntAffChain n m →ₗ[ℤ] IntAffChain k m :=
  Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (IntAffChain k m)
    (Finsupp.single (fun a => affineSimplex w (v a)) (1 : ℤ))

@[simp] lemma intAffPush_single {k n m : ℕ} (w : AffSimplex k n) (v : AffSimplex n m) :
    intAffPush w (Finsupp.single v (1 : ℤ)) = Finsupp.single (fun a => affineSimplex w (v a)) (1 : ℤ) := by
  simp [intAffPush]

lemma intAffPush_intAffD {k n m : ℕ} (w : AffSimplex k n) (c : IntAffChain n (m + 1)) :
    intAffPush w (intAffD c) = intAffD (intAffPush w c) :=
  intAffChain_linear_eq ((intAffPush w).comp intAffD) (intAffD.comp (intAffPush w))
    (fun v => by simp only [LinearMap.comp_apply, intAffD_single, map_sum, map_smul, intAffPush_single]; rfl) c

lemma intAffPush_intAffCone {k n m : ℕ} (w : AffSimplex k n) (p : StdSimp n) (c : IntAffChain n m) :
    intAffPush w (intAffCone p c) = intAffCone (affineSimplex w p) (intAffPush w c) :=
  intAffChain_linear_eq ((intAffPush w).comp (intAffCone p)) ((intAffCone (affineSimplex w p)).comp (intAffPush w))
    (fun v => by simp [affineSimplex_coneVerts]) c

/-- Signed barycentric subdivision operator on integral affine chains. -/
noncomputable def intAffSd {n : ℕ} (m : ℕ) : IntAffChain n m →ₗ[ℤ] IntAffChain n m :=
  match m with
  | 0 => LinearMap.id
  | m + 1 => Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (IntAffChain n (m + 1))
      (intAffCone (barycenter v) (intAffSd m (intAffD (Finsupp.single v (1 : ℤ)))))

@[simp] lemma intAffSd_zero {n : ℕ} (c : IntAffChain n 0) : intAffSd 0 c = c := rfl
@[simp] lemma intAffSd_succ_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    intAffSd (m + 1) (Finsupp.single v (1 : ℤ)) =
      intAffCone (barycenter v) (intAffSd m (intAffD (Finsupp.single v (1 : ℤ)))) := by simp [intAffSd]

theorem intAffD_intAffSd {n : ℕ} (m : ℕ) (c : IntAffChain n (m + 1)) :
    intAffD (intAffSd (m + 1) c) = intAffSd m (intAffD c) := by
  induction m with
  | zero =>
    refine intAffChain_linear_eq (intAffD.comp (intAffSd 1)) ((intAffSd 0).comp intAffD) (fun v => ?_) c
    simp only [LinearMap.comp_apply, intAffSd_succ_single, intAffSd_zero, intAffD_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg,
      map_sub, intAffD_intAffCone_zero]; abel
  | succ m ih =>
    refine intAffChain_linear_eq (intAffD.comp (intAffSd (m + 2))) ((intAffSd (m + 1)).comp intAffD) (fun v => ?_) c
    simp only [LinearMap.comp_apply, intAffSd_succ_single, intAffD_intAffCone_succ]
    rw [ih, intAffD_intAffD, map_zero, map_zero, sub_zero]

theorem intAffPush_intAffSd {k n : ℕ} (w : AffSimplex k n) (m : ℕ) (c : IntAffChain n m) :
    intAffPush w (intAffSd m c) = intAffSd m (intAffPush w c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine intAffChain_linear_eq ((intAffPush w).comp (intAffSd (m + 1))) ((intAffSd (m + 1)).comp (intAffPush w))
      (fun v => by simp only [LinearMap.comp_apply, intAffSd_succ_single, intAffPush_intAffCone,
        affineSimplex_barycenter, ih, intAffPush_intAffD, intAffPush_single]) c

/-- Signed chain homotopy operator `intAffT` between `id` and `intAffSd`. -/
noncomputable def intAffT {n : ℕ} (m : ℕ) : IntAffChain n m →ₗ[ℤ] IntAffChain n (m + 1) :=
  match m with
  | 0 => 0
  | m + 1 => Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (IntAffChain n (m + 2))
      (intAffCone (barycenter v)
        (Finsupp.single v (1 : ℤ) - intAffSd (m + 1) (Finsupp.single v (1 : ℤ)) -
          intAffT m (intAffD (Finsupp.single v (1 : ℤ)))))

@[simp] lemma intAffT_zero {n : ℕ} (c : IntAffChain n 0) : intAffT 0 c = 0 := rfl
@[simp] lemma intAffT_succ_single {n m : ℕ} (v : AffSimplex n (m + 1)) :
    intAffT (m + 1) (Finsupp.single v (1 : ℤ)) = intAffCone (barycenter v)
      (Finsupp.single v 1 - intAffSd (m + 1) (Finsupp.single v 1) - intAffT m (intAffD (Finsupp.single v 1))) := by
  simp [intAffT]

theorem intAffD_intAffT_zero {n : ℕ} (c : IntAffChain n 0) : intAffD (intAffT 0 c) = c - intAffSd 0 c := by
  rw [intAffT_zero, map_zero, intAffSd_zero, sub_self]

theorem intAffD_intAffT_add_intAffT_intAffD {n : ℕ} (m : ℕ) (c : IntAffChain n (m + 1)) :
    intAffD (intAffT (m + 1) c) + intAffT m (intAffD c) = c - intAffSd (m + 1) c := by
  induction m with
  | zero =>
    refine intAffChain_linear_eq (intAffD.comp (intAffT 1) + (intAffT 0).comp intAffD) (LinearMap.id - intAffSd 1) (fun v => ?_) c
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      intAffT_succ_single, intAffD_intAffCone_succ]
    have h0 : intAffD (Finsupp.single v (1 : ℤ) - intAffSd 1 (Finsupp.single v 1) -
        intAffT 0 (intAffD (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub, intAffD_intAffSd 0, intAffD_intAffT_zero, intAffSd_zero]; abel
    rw [h0, map_zero, sub_zero, sub_add_cancel]
  | succ k ih =>
    refine intAffChain_linear_eq (intAffD.comp (intAffT (k + 2)) + (intAffT (k + 1)).comp intAffD)
      (LinearMap.id - intAffSd (k + 2)) (fun v => ?_) c
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      intAffT_succ_single, intAffD_intAffCone_succ]
    have hT := ih (intAffD (Finsupp.single v (1 : ℤ)))
    rw [intAffD_intAffD, map_zero, add_zero] at hT
    have h0 : intAffD (Finsupp.single v (1 : ℤ) - intAffSd (k + 2) (Finsupp.single v 1) -
        intAffT (k + 1) (intAffD (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub, intAffD_intAffSd (k + 1), hT]; abel
    rw [h0, map_zero, sub_zero, sub_add_cancel]

theorem intAffPush_intAffT {k n : ℕ} (w : AffSimplex k n) (m : ℕ) (c : IntAffChain n m) :
    intAffPush w (intAffT m c) = intAffT m (intAffPush w c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine intAffChain_linear_eq ((intAffPush w).comp (intAffT (m + 1))) ((intAffT (m + 1)).comp (intAffPush w))
      (fun v => by simp only [LinearMap.comp_apply, intAffT_succ_single, intAffPush_intAffCone,
        affineSimplex_barycenter, intAffPush_single, map_sub, intAffPush_intAffSd, ih, intAffPush_intAffD]) c

/-! ### 2. Support Containment in `sdSimplicesIter` -/

private lemma intAffChain_eq_sum_support {n m : ℕ} (c : IntAffChain n m) :
    c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ℤ) := by
  ext x; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact not_not.mp h

private lemma mem_support_intAffCone {n m : ℕ} {p : StdSimp n} {c : IntAffChain n m}
    {u : AffSimplex n (m + 1)} (hu : u ∈ (intAffCone p c).support) :
    ∃ v ∈ c.support, u = coneVerts p v := by
  rw [intAffChain_eq_sum_support c, map_sum] at hu
  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  rw [map_smul, intAffCone_single] at hvu; exact ⟨v, hv, by simpa using Finsupp.support_smul hvu⟩

private lemma mem_support_intAffPush {k n m : ℕ} {w : AffSimplex k n} {c : IntAffChain n m}
    {u : AffSimplex k m} (hu : u ∈ (intAffPush w c).support) :
    ∃ v ∈ c.support, u = fun a => affineSimplex w (v a) := by
  rw [intAffChain_eq_sum_support c, map_sum] at hu
  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  rw [map_smul, intAffPush_single] at hvu; exact ⟨v, hv, by simpa using Finsupp.support_smul hvu⟩

private lemma mem_sdSimplices_of_mem_support_intAffSd (m : ℕ) :
    ∀ {u : AffSimplex m m},
      u ∈ (intAffSd m (Finsupp.single (stdVertex : AffSimplex m m) (1 : ℤ))).support → u ∈ sdSimplices m := by
  induction m with
  | zero => intro u hu; rw [intAffSd_zero] at hu; simpa [sdSimplices] using hu
  | succ m ih =>
    classical
    intro u hu; rw [intAffSd_succ_single] at hu
    obtain ⟨v, hv, rfl⟩ := mem_support_intAffCone hu
    rw [intAffD_single, map_sum] at hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    rw [map_smul] at hvi
    have hvi' : v ∈ (intAffSd m (Finsupp.single (stdVertex ∘ i.succAbove) (1 : ℤ))).support := Finsupp.support_smul hvi
    have hface : (stdVertex ∘ i.succAbove : AffSimplex (m + 1) m) = fun a => affineSimplex (faceVerts i) (stdVertex a) := by
      funext a; simp [faceVerts]
    rw [hface, ← intAffPush_single, ← intAffPush_intAffSd] at hvi'
    obtain ⟨w, hw, rfl⟩ := mem_support_intAffPush hvi'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, ih hw, rfl⟩⟩

lemma mem_sdSimplicesIter_of_mem_support_intAffSd_iter (n k : ℕ) :
    ∀ {u : AffSimplex n n},
      u ∈ ((intAffSd n)^[k] (Finsupp.single (stdVertex : AffSimplex n n) (1 : ℤ))).support → u ∈ sdSimplicesIter n k := by
  induction k with
  | zero => intro u hu; simpa [sdSimplicesIter] using hu
  | succ k ih =>
    classical
    intro u hu; rw [Function.iterate_succ_apply'] at hu
    set c := (intAffSd n)^[k] (Finsupp.single (stdVertex : AffSimplex n n) (1 : ℤ))
    rw [intAffChain_eq_sum_support c, map_sum] at hu
    obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
    rw [map_smul] at hvu
    have hvu' : u ∈ (intAffSd n (Finsupp.single v (1 : ℤ))).support := Finsupp.support_smul hvu
    have hv_eq : v = fun a => affineSimplex v (stdVertex a) := by funext a; simp
    rw [hv_eq, ← intAffPush_single, ← intAffPush_intAffSd] at hvu'
    obtain ⟨w, hw, rfl⟩ := mem_support_intAffPush hvu'
    exact Finset.mem_biUnion.mpr ⟨v, ih hv, Finset.mem_image.mpr ⟨w, mem_sdSimplices_of_mem_support_intAffSd n hw, rfl⟩⟩

/-! ### 3. Integral Singular Chains, Subdivision, and Adaptive Small-Chains Retract -/

/-- Mathlib's integral singular chain complex of `X : TopCat.{0}`. -/
noncomputable abbrev intSingularChainComplex (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex ZModObj

/-- The `𝒰`-small integral singular chain complex of `X`. -/
noncomputable abbrev intSmallChains (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (smallSSet X 𝒰).chainComplex ZModObj

/-- Integral small-chains inclusion `intSmallChains X 𝒰 ⟶ intSingularChainComplex X`. -/
noncomputable abbrev intSmallChainsIncl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) :
    intSmallChains X 𝒰 ⟶ intSingularChainComplex X :=
  SSet.chainComplexMap (smallSSetIncl X 𝒰) ZModObj

/-- Push an integral affine `m`-chain in `Δ^n` forward along `σ`. -/
noncomputable def intPushAffChain (X : TopCat.{0}) {n m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    IntAffChain n m →ₗ[ℤ] (ZModObj ⟶ (intSingularChainComplex X).X m) :=
  Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ (ZModObj ⟶ (intSingularChainComplex X).X m)
    ((TopCat.toSSet.obj X).ιChainComplex (precompAff X σ v))

@[simp] lemma intPushAffChain_single (X : TopCat.{0}) {n m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (v : AffSimplex n m) : intPushAffChain X σ (Finsupp.single v (1 : ℤ)) =
      (TopCat.toSSet.obj X).ιChainComplex (precompAff X σ v) := by simp [intPushAffChain]

private noncomputable def intPostCompLinear {A B C : ModuleCat.{0} ℤ} (g : B ⟶ C) : (A ⟶ B) →ₗ[ℤ] (A ⟶ C) where
  toFun f := f ≫ g; map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _; map_smul' r f := Linear.smul_comp A B C r f g

private lemma intPushAffChain_d (X : TopCat.{0}) {n m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) (c : IntAffChain n (m + 1)) :
    intPushAffChain X σ c ≫ (intSingularChainComplex X).d (m + 1) m = intPushAffChain X σ (intAffD c) := by
  refine intAffChain_linear_eq ((intPostCompLinear ((intSingularChainComplex X).d (m + 1) m)).comp (intPushAffChain X σ))
    ((intPushAffChain X σ).comp intAffD) (fun v => ?_) c
  simp only [LinearMap.comp_apply, intPostCompLinear, LinearMap.coe_mk, AddHom.coe_mk,
    intPushAffChain_single, SSet.ιChainComplex_d, intAffD_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← precompAff_faceVerts, precompAff_comp]
  have hf : (fun a => affineSimplex v (faceVerts i a)) = v ∘ i.succAbove := by
    funext a; exact affineSimplex_eval_stdVertex v (i.succAbove a)
  rw [hf]

private lemma intPushAffChain_affPush (X : TopCat.{0}) {k n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (w : AffSimplex k n) (c : IntAffChain n m) :
    intPushAffChain X σ (intAffPush w c) = intPushAffChain X (precompAff X σ w) c :=
  intAffChain_linear_eq ((intPushAffChain X σ).comp (intAffPush w)) (intPushAffChain X (precompAff X σ w))
    (fun v => by simp [precompAff_comp]) c

/-- Integral barycentric subdivision chain map `sd : C_*(X; ℤ) ⟶ C_*(X; ℤ)`. -/
noncomputable def intSdMap (X : TopCat.{0}) : intSingularChainComplex X ⟶ intSingularChainComplex X where
  f n := intDescChain fun σ => intPushAffChain X σ (intAffSd n (Finsupp.single stdVertex (1 : ℤ)))
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    refine SSet.chainComplex_hom_ext fun σ => ?_
    rw [← Category.assoc, ι_intDescChain, intPushAffChain_d, intAffD_intAffSd,
      SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, intAffD_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, ι_intDescChain, map_smul, map_smul]; congr 1
    have hf : (stdVertex ∘ i.succAbove : AffSimplex (n + 1) n) = fun a => affineSimplex (faceVerts i) (stdVertex a) := by
      funext a; simp [faceVerts]
    rw [hf, ← intAffPush_single, ← intAffPush_intAffSd, intPushAffChain_affPush, precompAff_faceVerts]

private noncomputable def intSdHomotopyStep (X : TopCat.{0}) (i : ℕ) :
    (intSingularChainComplex X).X i ⟶ (intSingularChainComplex X).X (i + 1) :=
  intDescChain fun σ => intPushAffChain X σ (intAffT i (Finsupp.single stdVertex (1 : ℤ)))

/-- Explicit integral chain homotopy `Homotopy (𝟙 C_*(X; ℤ)) (intSdMap X)`. -/
noncomputable def intSdHomotopy (X : TopCat.{0}) : Homotopy (𝟙 (intSingularChainComplex X)) (intSdMap X) where
  hom i j := if h : j = i + 1 then intSdHomotopyStep X i ≫ eqToHom (congrArg (intSingularChainComplex X).X h.symm) else 0
  zero i j hij := by have hne : j ≠ i + 1 := fun h => hij (by change i + 1 = j; exact h.symm); simp [hne]
  comm i := by
    refine SSet.chainComplex_hom_ext fun σ => ?_
    simp only [HomologicalComplex.id_f, Category.comp_id, Preadditive.comp_add, intSdMap, ι_intDescChain]
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
      simp only [comp_zero, zero_add, dif_pos rfl, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, intSdHomotopyStep, ι_intDescChain, intPushAffChain_d, intAffD_intAffT_zero,
        intAffSd_zero, sub_self, map_zero, zero_add, intPushAffChain_single, precompAff_stdVertex]
    | succ m =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
      have hprev : (TopCat.toSSet.obj X).ιChainComplex σ ≫ intSdHomotopyStep X (m + 1) ≫
            (intSingularChainComplex X).d (m + 2) (m + 1) =
          intPushAffChain X σ (intAffD (intAffT (m + 1) (Finsupp.single stdVertex (1 : ℤ)))) := by
        rw [← Category.assoc, intSdHomotopyStep, ι_intDescChain, intPushAffChain_d]
      have hdnext : (TopCat.toSSet.obj X).ιChainComplex σ ≫ (intSingularChainComplex X).d (m + 1) m ≫
            intSdHomotopyStep X m =
          intPushAffChain X σ (intAffT m (intAffD (Finsupp.single (stdVertex : AffSimplex (m + 1) (m + 1)) (1 : ℤ)))) := by
        rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, intAffD_single, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, intSdHomotopyStep, ι_intDescChain, map_smul, map_smul]; congr 1
        have hf : (stdVertex ∘ j.succAbove : AffSimplex (m + 1) m) = fun a => affineSimplex (faceVerts j) (stdVertex a) := by
          funext a; simp [faceVerts]
        rw [hf, ← intAffPush_single, ← intAffPush_intAffT, intPushAffChain_affPush, precompAff_faceVerts]
      have hcomb := (add_comm _ _).trans (intAffD_intAffT_add_intAffT_intAffD m
        (Finsupp.single (stdVertex : AffSimplex (m + 1) (m + 1)) (1 : ℤ)))
      rw [hprev, hdnext, ← map_add, hcomb, map_sub, sub_add_cancel, intPushAffChain_single, precompAff_stdVertex]

private noncomputable def intSdPow (X : TopCat.{0}) (k : ℕ) :
    intSingularChainComplex X ⟶ intSingularChainComplex X :=
  match k with
  | 0 => 𝟙 (intSingularChainComplex X)
  | k + 1 => intSdPow X k ≫ intSdMap X

private lemma ι_intSdPow_f (X : TopCat.{0}) {n : ℕ} (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (intSdPow X k).f n =
      intPushAffChain X σ ((intAffSd n)^[k] (Finsupp.single stdVertex (1 : ℤ))) := by
  induction k with
  | zero => simp [intSdPow]
  | succ k ih =>
    rw [intSdPow, HomologicalComplex.comp_f, ← Category.assoc, ih, Function.iterate_succ_apply']
    refine intAffChain_linear_eq ((intPostCompLinear ((intSdMap X).f n)).comp (intPushAffChain X σ))
      ((intPushAffChain X σ).comp (intAffSd n)) (fun v => ?_) _
    simp only [LinearMap.comp_apply, intPostCompLinear, LinearMap.coe_mk, AddHom.coe_mk, intPushAffChain_single,
      intSdMap, ι_intDescChain]
    have hv : v = fun a => affineSimplex v (stdVertex a) := by funext a; simp
    conv_rhs => rw [hv, ← intAffPush_single, ← intAffPush_intAffSd, intPushAffChain_affPush]

private noncomputable def intSdPowHomotopy (X : TopCat.{0}) (k : ℕ) :
    Homotopy (𝟙 (intSingularChainComplex X)) (intSdPow X k) :=
  match k with
  | 0 => Homotopy.refl (𝟙 (intSingularChainComplex X))
  | k + 1 => (intSdPowHomotopy X k).trans ((Homotopy.ofEq (Category.comp_id (intSdPow X k)).symm).trans
      ((intSdHomotopy X).compLeft (intSdPow X k)))

open Classical in
private noncomputable def intProjSmall (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) (n : ℕ) :
    (intSingularChainComplex X).X n ⟶ (intSmallChains X 𝒰).X n :=
  intDescChain fun σ => if h : IsSmall 𝒰 σ then (smallSSet X 𝒰).ιChainComplex (⟨σ, h⟩ : (smallSSet X 𝒰) _⦋n⦌) else 0

private lemma intSmallChainsIncl_projSmall (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) (n : ℕ) :
    (intSmallChainsIncl X 𝒰).f n ≫ intProjSmall X 𝒰 n = 𝟙 ((intSmallChains X 𝒰).X n) := by
  classical refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]; change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ intProjSmall X 𝒰 n = _
  rw [intProjSmall, ι_intDescChain, dif_pos σ.2, Category.comp_id]; rfl

private lemma intPushAffChain_projSmall_incl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (c : IntAffChain n m) (hc : ∀ v ∈ c.support, IsSmall 𝒰 (precompAff X σ v)) :
    intPushAffChain X σ c ≫ intProjSmall X 𝒰 m ≫ (intSmallChainsIncl X 𝒰).f m = intPushAffChain X σ c := by
  classical
  conv_lhs => rw [intAffChain_eq_sum_support c, map_sum]
  conv_rhs => rw [intAffChain_eq_sum_support c, map_sum]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, intPushAffChain_single, Linear.smul_comp, ← Category.assoc, intProjSmall, ι_intDescChain, dif_pos (hc v hv)]
  exact congrArg _ (SSet.ι_chainComplexMap_f (X := smallSSet X 𝒰) (Y := TopCat.toSSet.obj X)
    (f := smallSSetIncl X 𝒰) (R := ZModObj) (⟨precompAff X σ v, hc v hv⟩ : (smallSSet X 𝒰) _⦋m⦌))

private noncomputable def intSmallHomotopyRaw (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (i j : ℕ) :
    (intSingularChainComplex X).X i ⟶ (intSingularChainComplex X).X j :=
  if h : j = i + 1 then
    (intDescChain fun σ => (TopCat.toSSet.obj X).ιChainComplex σ ≫ (intSdPowHomotopy X (smallOrder 𝒰 h𝒰 σ)).hom i (i + 1)) ≫
      eqToHom (congrArg (intSingularChainComplex X).X h.symm)
  else 0

private noncomputable def intSmallRetractFull (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) : intSingularChainComplex X ⟶ intSingularChainComplex X where
  f i := 𝟙 _ - dNext i (intSmallHomotopyRaw X 𝒰 h𝒰) - prevD i (intSmallHomotopyRaw X 𝒰 h𝒰)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
    simp only [Category.assoc, HomologicalComplex.d_comp_d, comp_zero, sub_zero]
    have hd : (intSingularChainComplex X).d (n + 1) n ≫ dNext n (intSmallHomotopyRaw X 𝒰 h𝒰) = 0 := by
      cases n with
      | zero => rw [dNext_eq_zero _ 0 (by simp), comp_zero]
      | succ k => rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl), HomologicalComplex.d_comp_d_assoc, zero_comp]
    rw [hd, sub_zero]

private lemma intSdPowHomotopy_sub_of_le (X : TopCat.{0}) {r₀ k : ℕ} (hle : r₀ ≤ k) (i j : ℕ) :
    (intSdPowHomotopy X k).hom i j - (intSdPowHomotopy X r₀).hom i j =
      ∑ r ∈ Finset.Ico r₀ k, (intSdPow X r).f i ≫ (intSdHomotopy X).hom i j := by
  induction hle with
  | refl => simp
  | @step m hm ih =>
    have hs : (intSdPowHomotopy X (m + 1)).hom i j =
        (intSdPowHomotopy X m).hom i j + (intSdPow X m).f i ≫ (intSdHomotopy X).hom i j := by
      change (intSdPowHomotopy X m).hom i j + (0 + (intSdPow X m).f i ≫ (intSdHomotopy X).hom i j) = _; rw [zero_add]
    rw [hs, Nat.Ico_succ_right_eq_insert_Ico hm, Finset.sum_insert (by simp), ← ih]; abel

private lemma intSmallRetractFull_factors (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    (intSmallRetractFull X 𝒰 h𝒰).f n ≫ intProjSmall X 𝒰 n ≫ (intSmallChainsIncl X 𝒰).f n =
      (intSmallRetractFull X 𝒰 h𝒰).f n := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  set k := smallOrder 𝒰 h𝒰 σ
  have hraw : ∀ {m : ℕ} (τ : (TopCat.toSSet.obj X) _⦋m⦌),
      (TopCat.toSSet.obj X).ιChainComplex τ ≫ intSmallHomotopyRaw X 𝒰 h𝒰 m (m + 1) =
        (TopCat.toSSet.obj X).ιChainComplex τ ≫ (intSdPowHomotopy X (smallOrder 𝒰 h𝒰 τ)).hom m (m + 1) :=
    fun τ => by simp [intSmallHomotopyRaw]
  have hrewrite : (TopCat.toSSet.obj X).ιChainComplex σ ≫ (intSmallRetractFull X 𝒰 h𝒰).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (intSdPow X k).f n +
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (dNext n (intSdPowHomotopy X k).hom - dNext n (intSmallHomotopyRaw X 𝒰 h𝒰)) := by
    have hprev : (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (intSmallHomotopyRaw X 𝒰 h𝒰) =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (intSdPowHomotopy X k).hom := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), ← Category.assoc, hraw, Category.assoc]
    have h1 : (𝟙 ((intSingularChainComplex X).X n) - prevD n (intSdPowHomotopy X k).hom) =
        dNext n (intSdPowHomotopy X k).hom + (intSdPow X k).f n := by
      have h' := congrArg (· - prevD n (intSdPowHomotopy X k).hom) ((intSdPowHomotopy X k).comm n)
      dsimp only [HomologicalComplex.id_f] at h'; rw [h']; abel
    simp only [intSmallRetractFull, Preadditive.comp_sub, Category.comp_id]
    rw [hprev]
    calc (TopCat.toSSet.obj X).ιChainComplex σ - (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (intSmallHomotopyRaw X 𝒰 h𝒰) -
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (intSdPowHomotopy X k).hom
        = (TopCat.toSSet.obj X).ιChainComplex σ ≫ (𝟙 _ - prevD n (intSdPowHomotopy X k).hom) -
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (intSmallHomotopyRaw X 𝒰 h𝒰) := by rw [Preadditive.comp_sub, Category.comp_id]; abel
      _ = (TopCat.toSSet.obj X).ιChainComplex σ ≫ (dNext n (intSdPowHomotopy X k).hom + (intSdPow X k).f n) -
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (intSmallHomotopyRaw X 𝒰 h𝒰) := by rw [h1]
      _ = _ := by simp only [Preadditive.comp_add]; abel
  rw [← Category.assoc, hrewrite, Preadditive.add_comp]
  congr 1
  · rw [ι_intSdPow_f]
    exact intPushAffChain_projSmall_incl X 𝒰 σ _ fun v hv =>
      smallOrder_spec 𝒰 h𝒰 σ v (mem_sdSimplicesIter_of_mem_support_intAffSd_iter n k hv)
  · cases n with
    | zero => simp
    | succ m =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        ← Preadditive.comp_sub, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]; congr 1
      rw [Preadditive.comp_sub, hraw, ← Preadditive.comp_sub,
        intSdPowHomotopy_sub_of_le X (smallOrder_face_le 𝒰 h𝒰 σ j), Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsmallr : IsSmallAt 𝒰 ((TopCat.toSSet.obj X).δ j σ) r :=
        isSmallAt_mono 𝒰 (smallOrder_spec 𝒰 h𝒰 _) (Finset.mem_Ico.mp hr).1
      set τ := (TopCat.toSSet.obj X).δ j σ
      set c := (intAffSd m)^[r] (Finsupp.single (stdVertex : AffSimplex m m) (1 : ℤ))
      have hstep : (TopCat.toSSet.obj X).ιChainComplex τ ≫ (intSdPow X r).f m ≫ (intSdHomotopy X).hom m (m + 1) =
          intPushAffChain X τ c ≫ (intSdHomotopy X).hom m (m + 1) := by rw [← Category.assoc, ι_intSdPow_f]
      rw [hstep, intAffChain_eq_sum_support c, map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, intPushAffChain_single, Linear.smul_comp, Linear.smul_comp]
      have hhom : (TopCat.toSSet.obj X).ιChainComplex (precompAff X τ v) ≫ (intSdHomotopy X).hom m (m + 1) =
          intPushAffChain X (precompAff X τ v) (intAffT m (Finsupp.single stdVertex (1 : ℤ))) := by
        simp only [intSdHomotopy, dif_pos rfl, eqToHom_refl, Category.comp_id, intSdHomotopyStep, ι_intDescChain]
      rw [hhom]; congr 1
      exact intPushAffChain_projSmall_incl X 𝒰 (precompAff X τ v) _ fun w _ =>
        isSmall_precompAff 𝒰 (hsmallr v (mem_sdSimplicesIter_of_mem_support_intAffSd_iter m r hv)) w

/-- Integral retraction chain map `ρ : C_*(X; ℤ) ⟶ intSmallChains X 𝒰`. -/
noncomputable def intSmallRetract (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) : intSingularChainComplex X ⟶ intSmallChains X 𝒰 where
  f n := (intSmallRetractFull X 𝒰 h𝒰).f n ≫ intProjSmall X 𝒰 n
  comm' m n _ := by
    have : Mono ((intSmallChainsIncl X 𝒰).f n) := mono_of_mono_fac (intSmallChainsIncl_projSmall X 𝒰 n)
    rw [← cancel_mono ((intSmallChainsIncl X 𝒰).f n)]
    calc ((intSmallRetractFull X 𝒰 h𝒰).f m ≫ intProjSmall X 𝒰 m) ≫
          (intSmallChains X 𝒰).d m n ≫ (intSmallChainsIncl X 𝒰).f n
        = ((intSmallRetractFull X 𝒰 h𝒰).f m ≫ intProjSmall X 𝒰 m ≫ (intSmallChainsIncl X 𝒰).f m) ≫
            (intSingularChainComplex X).d m n := by rw [← (intSmallChainsIncl X 𝒰).comm m n]; simp only [Category.assoc]
      _ = (intSmallRetractFull X 𝒰 h𝒰).f m ≫ (intSingularChainComplex X).d m n := by rw [intSmallRetractFull_factors]
      _ = (intSingularChainComplex X).d m n ≫ (intSmallRetractFull X 𝒰 h𝒰).f n := (intSmallRetractFull X 𝒰 h𝒰).comm m n
      _ = (intSingularChainComplex X).d m n ≫
            ((intSmallRetractFull X 𝒰 h𝒰).f n ≫ intProjSmall X 𝒰 n ≫ (intSmallChainsIncl X 𝒰).f n) := by rw [intSmallRetractFull_factors]
      _ = _ := by simp only [Category.assoc]

/-- **Integral Small-Chains Strong Deformation Retract:** `intSmallChains X 𝒰 ≃ C_*(X; ℤ)`. -/
noncomputable def intSmallChainsIncl_homotopyEquiv (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) : HomotopyEquiv (intSmallChains X 𝒰) (intSingularChainComplex X) where
  hom := intSmallChainsIncl X 𝒰
  inv := intSmallRetract X 𝒰 h𝒰
  homotopyHomInvId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun σ => by
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id, ← Category.assoc, SSet.ι_chainComplexMap_f]
    change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ (intSmallRetractFull X 𝒰 h𝒰).f n ≫ intProjSmall X 𝒰 n = _
    have hon : (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ (intSmallRetractFull X 𝒰 h𝒰).f n =
        (TopCat.toSSet.obj X).ιChainComplex σ.1 := by
      simp only [intSmallRetractFull, Preadditive.comp_sub, Category.comp_id]
      have hraw : ∀ {m : ℕ} (τ : (TopCat.toSSet.obj X) _⦋m⦌), IsSmall 𝒰 τ →
          (TopCat.toSSet.obj X).ιChainComplex τ ≫ intSmallHomotopyRaw X 𝒰 h𝒰 m (m + 1) = 0 := fun τ hτ => by
        simp only [intSmallHomotopyRaw, dif_pos rfl, eqToHom_refl, Category.comp_id, ι_intDescChain]
        rw [smallOrder_eq_zero_of_isSmall 𝒰 h𝒰 hτ]; exact comp_zero
      have hprev : (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ prevD n (intSmallHomotopyRaw X 𝒰 h𝒰) = 0 := by
        rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), ← Category.assoc, hraw σ.1 σ.2, zero_comp]
      have hdnext : (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ dNext n (intSmallHomotopyRaw X 𝒰 h𝒰) = 0 := by
        cases n with
        | zero => rw [dNext_eq_zero _ 0 (by simp), comp_zero]
        | succ m =>
          rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl), SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
          exact Finset.sum_eq_zero fun j _ => by
            have hδ : IsSmall 𝒰 ((TopCat.toSSet.obj X).δ j σ.1) := isSmall_map 𝒰 (SimplexCategory.δ j) σ.2
            rw [Preadditive.zsmul_comp, hraw _ hδ, smul_zero]
      rw [hdnext, hprev, sub_zero, sub_zero]
    rw [← Category.assoc, hon]; classical rw [intProjSmall, ι_intDescChain, dif_pos σ.2]; rfl
  homotopyInvHomId := (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => intSmallRetractFull_factors X 𝒰 h𝒰 n)).trans
    ({ hom := intSmallHomotopyRaw X 𝒰 h𝒰
       zero := fun i j hij => by have hne : j ≠ i + 1 := fun h => hij (by change i + 1 = j; exact h.symm); simp [intSmallHomotopyRaw, hne]
       comm := fun i => by
         change 𝟙 _ = dNext i (intSmallHomotopyRaw X 𝒰 h𝒰) + prevD i (intSmallHomotopyRaw X 𝒰 h𝒰) +
           (𝟙 _ - dNext i (intSmallHomotopyRaw X 𝒰 h𝒰) - prevD i (intSmallHomotopyRaw X 𝒰 h𝒰)); abel } :
      Homotopy (𝟙 (intSingularChainComplex X)) (intSmallRetractFull X 𝒰 h𝒰)).symm

end SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains
