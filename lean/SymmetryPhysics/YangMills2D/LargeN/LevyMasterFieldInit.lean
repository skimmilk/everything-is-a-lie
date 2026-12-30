/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldConv

/-!
# Matrix-Entry Monomial Character Expansion and `t → 0⁺` Dirac-Delta Limits on `SU(N)` & `U(N)`

Proves that for every finite list `m : List (Fin N × Fin N × Bool)` of matrix-entry factors
`(U_{ij})` or `((U⁻¹)_{ij})`:
1. On `CompactSU N` (`N ≥ 2`), the conjugation average `U ↦ ∫ V, evalMonomialSU m (V U V⁻¹) dμ(V)`
   is a finite linear combination of irreducible `SU(N)` characters
   (`exists_suN_char_expansion_monomial_avg`).
2. `tendsto_suN_heatKernel_monomial`: `∫ U, K_t(U) * evalMonomialSU m U dμ(U) → evalMonomialSU m 1`
   as `t → 0⁺` for every `N ≥ 2`.
3. `tendsto_uN_heatKernel_monomial`: `∫ W, uNHeatKernel N t W * evalMonomialU m W dμ(W) → evalMonomialU m 1`
   as `t → 0⁺` for every `N ≥ 1`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.AbelianContinuum
open SymmetryPhysics.YangMills2D.UNHeatEquation

noncomputable section

/-- Matrix-entry monomial `∏_{(i,j,b) ∈ m} (if b then U_{ij} else (U⁻¹)_{ij})` on `CompactSU N`. -/
def evalMonomialSU {N : ℕ} (m : List (Fin N × Fin N × Bool)) (U : CompactSU N) : ℂ :=
  (m.map fun e => if e.2.2 then U.1 e.1 e.2.1 else (U⁻¹).1 e.1 e.2.1).prod

/-- Matrix-entry monomial `∏_{(i,j,b) ∈ m} (if b then W_{ij} else (W⁻¹)_{ij})` on `CompactU N`. -/
def evalMonomialU {N : ℕ} (m : List (Fin N × Fin N × Bool)) (W : CompactU N) : ℂ :=
  (m.map fun e => if e.2.2 then W.1 e.1 e.2.1 else (W⁻¹).1 e.1 e.2.1).prod

/-- Net degree `(# positive) - (# negative)` of a matrix-entry monomial. -/
def monomialDeg {N : ℕ} (m : List (Fin N × Fin N × Bool)) : ℤ :=
  (m.map fun e => if e.2.2 then (1 : ℤ) else -1).sum

lemma continuous_evalMonomialSU {N : ℕ} (m : List (Fin N × Fin N × Bool)) :
    Continuous (evalMonomialSU m) := by
  have hval : Continuous fun U : CompactSU N => U.1 := continuous_subtype_val
  induction m with
  | nil => exact continuous_const
  | cons e m ih =>
    have hfun : evalMonomialSU (e :: m) = fun U =>
        (if e.2.2 then U.1 e.1 e.2.1 else (U⁻¹).1 e.1 e.2.1) * evalMonomialSU m U := rfl
    rw [hfun]; refine Continuous.mul ?_ ih
    cases e.2.2
    · exact (continuous_apply e.2.1).comp ((continuous_apply e.1).comp (hval.comp continuous_inv))
    · exact (continuous_apply e.2.1).comp ((continuous_apply e.1).comp hval)

lemma continuous_evalMonomialU {N : ℕ} (m : List (Fin N × Fin N × Bool)) :
    Continuous (evalMonomialU m) := by
  have hval : Continuous fun W : CompactU N => W.1 := continuous_subtype_val
  induction m with
  | nil => exact continuous_const
  | cons e m ih =>
    have hfun : evalMonomialU (e :: m) = fun W =>
        (if e.2.2 then W.1 e.1 e.2.1 else (W⁻¹).1 e.1 e.2.1) * evalMonomialU m W := rfl
    rw [hfun]; refine Continuous.mul ?_ ih
    cases e.2.2
    · exact (continuous_apply e.2.1).comp ((continuous_apply e.1).comp (hval.comp continuous_inv))
    · exact (continuous_apply e.2.1).comp ((continuous_apply e.1).comp hval)

lemma evalMonomialU_u1MulSUN {N : ℕ} (m : List (Fin N × Fin N × Bool)) (z : Circle) (U : CompactSU N) :
    evalMonomialU m (u1MulSUN N (z, U)) = (z : ℂ) ^ monomialDeg m * evalMonomialSU m U := by
  induction m with
  | nil => simp [evalMonomialU, evalMonomialSU, monomialDeg]
  | cons e m ih =>
    have hL : evalMonomialU (e :: m) (u1MulSUN N (z, U)) =
        (if e.2.2 then (u1MulSUN N (z, U)).1 e.1 e.2.1 else ((u1MulSUN N (z, U))⁻¹).1 e.1 e.2.1) *
          evalMonomialU m (u1MulSUN N (z, U)) := rfl
    have hR : evalMonomialSU (e :: m) U =
        (if e.2.2 then U.1 e.1 e.2.1 else (U⁻¹).1 e.1 e.2.1) * evalMonomialSU m U := rfl
    have hD : monomialDeg (e :: m) = (if e.2.2 then (1 : ℤ) else -1) + monomialDeg m := rfl
    rw [hL, hR, hD, zpow_add₀ (Circle.coe_ne_zero z), ih]
    cases hb : e.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg, zpow_one]
      have hinv : ((u1MulSUN N (z, U))⁻¹).1 e.1 e.2.1 = (z : ℂ)⁻¹ * (U⁻¹).1 e.1 e.2.1 := by
        rw [← map_inv]; change (((z⁻¹ : Circle) : ℂ) • (U⁻¹).1) e.1 e.2.1 = _
        rw [Matrix.smul_apply, smul_eq_mul, Circle.coe_inv]
      rw [hinv]; ring
    · simp only [↓reduceIte, zpow_one]
      have hpos : (u1MulSUN N (z, U)).1 e.1 e.2.1 = (z : ℂ) * U.1 e.1 e.2.1 := rfl
      rw [hpos]; ring

/-- Conjugation-invariant signed permutation matrix in `CompactSU N` (`N ≥ 2`) permuting torus
eigenvalues by `perm : Equiv.Perm (Fin N)`. -/
private def permMatSU {N : ℕ} (hN : 2 ≤ N) (perm : Equiv.Perm (Fin N)) : CompactSU N :=
  let s : ℂ := ((Equiv.Perm.sign perm : ℤ) : ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i => if i = ⟨0, by omega⟩ then s else 1
  let Q : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix perm id
  have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [s, h]
  have hs_star : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [s, h]
  have hD_u : D ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [D, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = ⟨0, by omega⟩ <;> simp [h0, hs_star, hs_sq]
    · simp [hij, Ne.symm hij]
  have hQ_u : Q ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Q, Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (perm i) (fun k _ hki => by simp [Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : perm j ≠ perm i := fun h => hij (perm.injective h.symm)
      simp [hij, hne]
  have hD_det : D.det = s := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_eq_single (a := ⟨0, by omega⟩)
      (f := fun i : Fin N => if i = ⟨0, by omega⟩ then s else 1)
      (fun i _ hi => if_neg hi) (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
  have hQ_det : Q.det = s := by
    rw [show Q = (1 : Matrix (Fin N) (Fin N) ℂ).submatrix perm id from rfl, Matrix.det_permute, Matrix.det_one, mul_one]
  ⟨D * Q, ⟨Submonoid.mul_mem _ hD_u hQ_u, show (D * Q).det = 1 by rw [Matrix.det_mul, hD_det, hQ_det, hs_sq]⟩⟩

private lemma suN_inv_val_eq {N : ℕ} (D : CompactSU N) : (D⁻¹).1 = D.1ᴴ := rfl

private lemma permMatSU_conj_torus {N : ℕ} (hN : 2 ≤ N) (perm : Equiv.Perm (Fin N)) (θ : Fin (N - 1) → ℝ) :
    (permMatSU hN perm * suNTorus N θ * (permMatSU hN perm)⁻¹).1 =
      Matrix.diagonal (fun i => suNTorusDiag N θ (perm i)) := by
  ext i j
  change (((permMatSU hN perm).1 * (suNTorus N θ).1) * (permMatSU hN perm).1ᴴ) i j = _
  simp only [permMatSU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply, suNTorus]
  set s : ℂ := ((Equiv.Perm.sign perm : ℤ) : ℂ)
  have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [s, h]
  have hs_star : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [s, h]
  have hDQ (a b : Fin N) :
      (∑ x : Fin N, (if a = x then if a = ⟨0, by omega⟩ then s else 1 else 0) * (if perm x = b then (1 : ℂ) else 0)) =
      (if a = ⟨0, by omega⟩ then s else 1) * (if perm a = b then 1 else 0) := by
    rw [Finset.sum_eq_single a (fun k _ hka => by simp [Ne.symm hka]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  simp_rw [hDQ]
  rw [Finset.sum_eq_single (perm i) (fun k _ hki => by
    have : ∑ x : Fin N, (if i = ⟨0, by omega⟩ then s else 1) * (if perm i = x then (1 : ℂ) else 0) *
        (if x = k then suNTorusDiag N θ x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by by_cases hx : x = k <;> simp [hx, Ne.symm hki]
    rw [this, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (perm i) (fun x _ hxi => by simp [Ne.symm hxi]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; by_cases h0 : i = ⟨0, by omega⟩
    · subst h0; simp only [↓reduceIte, hs_star, mul_one]
      linear_combination (suNTorusDiag N θ (perm ⟨0, by omega⟩)) * hs_sq
    · simp [h0]
  · have hne : perm j ≠ perm i := fun h => hij (perm.injective h.symm)
    simp [hij, hne]

private lemma suNTorusDiag_prod_one {N : ℕ} (hN : 2 ≤ N) (θ : Fin (N - 1) → ℝ) :
    ∏ j : Fin N, suNTorusDiag N θ j = 1 := by
  have hsum0 : ∑ i : Fin N, suNAngle N θ i = 0 := by
    cases N with | zero => omega | succ r => rw [Fin.sum_univ_castSucc]; simp [suNAngle, Fin.last]
  unfold suNTorusDiag
  rw [← Complex.exp_sum, show ∑ j : Fin N, ((1 : ℤ) : ℂ) * (suNAngle N θ j : ℂ) * Complex.I =
    ((∑ j : Fin N, suNAngle N θ j : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring,
    hsum0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private lemma suNTorusDiag_inv_eq_prod_erase {N : ℕ} (hN : 2 ≤ N) (θ : Fin (N - 1) → ℝ) (k : Fin N) :
    (suNTorusDiag N θ k)⁻¹ = ∏ j ∈ Finset.univ.erase k, suNTorusDiag N θ j := by
  have hmul := Finset.mul_prod_erase Finset.univ (suNTorusDiag N θ) (Finset.mem_univ k)
  rw [suNTorusDiag_prod_one hN θ] at hmul
  exact inv_eq_of_mul_eq_one_right hmul

private lemma suNWeylAlt_eq_signed_char' {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℕ) :
    ∃ (c : ℂ) (mu : SUNDomPart N), ∀ θ : Fin (N - 1) → ℝ,
      suNWeylAlt N s θ = c * (suNWeylDenom N θ * (suNYM2DSystem N hN).char mu (suNTorus N θ)) := by
  classical
  by_cases hinj : Function.Injective s
  · let img : Finset ℕ := Finset.univ.image s
    have hcard : img.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let o : Fin N ≃o img := img.orderIsoOfFin hcard
    let f : Fin N → Fin N := fun i => (Finset.mem_image.mp (o i.rev).2).choose
    have hsf (i : Fin N) : s (f i) = (o i.rev).1 := (Finset.mem_image.mp (o i.rev).2).choose_spec.2
    have hanti : StrictAnti (s ∘ f) := fun i j hij => by
      simp only [Function.comp_apply, hsf]; exact o.strictMono (Fin.rev_lt_rev.mpr hij)
    have hfinj : Function.Injective f := fun i j h => hanti.injective (by simp [h])
    let perm : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hstep : ∀ (n : ℕ) (a b : Fin N), b.1 = a.1 + n → s (perm b) + n ≤ s (perm a) := fun n => by
      induction n with
      | zero => intro a b h; obtain rfl : a = b := Fin.ext (by omega); simp
      | succ n ih =>
        intro a b h; let c : Fin N := ⟨a.1 + n, by omega⟩
        have hlt : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
        have hbc : s (perm b) < s (perm c) := hanti hlt; have hca := ih a c rfl; omega
    let last : Fin N := ⟨N - 1, by omega⟩
    let c0 : ℕ := s (perm last)
    let muVal : Fin N → ℕ := fun i => (s (perm i) - c0) - (N - 1 - i.1)
    have hge (i : Fin N) : c0 + (N - 1 - i.1) ≤ s (perm i) := hstep (N - 1 - i.1) i last (by dsimp [last]; omega)
    let mu : SUNDomPart N := ⟨muVal, fun i j hij => by
      have h1 := hstep (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega)
      have h2 := hge i; have h3 := hge j; have hi := i.isLt; have hj := j.isLt; dsimp only [muVal]; omega,
      fun _ => by dsimp only [muVal, c0, last]; omega⟩
    refine ⟨((Equiv.Perm.sign perm : ℤ) : ℂ), mu, fun θ => ?_⟩
    have hcomp : suNWeylAlt N (s ∘ perm) θ = ((Equiv.Perm.sign perm : ℤ) : ℂ) * suNWeylAlt N s θ := by
      unfold suNWeylAlt; rw [Finset.mul_sum]; symm; rw [← Fintype.sum_equiv (Equiv.mulLeft perm) _ _ fun _ => rfl]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsign : ((Equiv.Perm.sign (perm * σ) : ℤ) : ℂ) = ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by rw [map_mul, Units.val_mul, Int.cast_mul]
      have hinv : ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign perm : ℤ) : ℂ) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
      change ((Equiv.Perm.sign perm : ℤ) : ℂ) * (((Equiv.Perm.sign (perm * σ) : ℤ) : ℂ) *
          ∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
      rw [hsign]; linear_combination (∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) * ((Equiv.Perm.sign σ : ℤ) : ℂ) * hinv
    have hinv : ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign perm : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
    have hsub : suNWeylAlt N (fun i => (s ∘ perm) i - c0) θ = suNWeylAlt N (s ∘ perm) θ := by
      have hsum0 : ∑ i : Fin N, suNAngle N θ i = 0 := by
        cases N with | zero => omega | succ r => rw [Fin.sum_univ_castSucc]; simp [suNAngle, Fin.last]
      unfold suNWeylAlt; refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
      rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
      have hrew : ∑ i : Fin N, (((s (perm (σ i)) - c0 : ℕ) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I =
          (∑ i : Fin N, ((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) -
            ((c0 : ℂ) * Complex.I) * ((∑ i : Fin N, suNAngle N θ i : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle := le_trans (Nat.le_add_right c0 (N - 1 - (σ i).1)) (hge (σ i))
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hle]; ring
      simp only [Function.comp_apply]; rw [hrew, hsum0, Complex.ofReal_zero, mul_zero, sub_zero]
    have h2 : suNWeylAlt N s θ = ((Equiv.Perm.sign perm : ℤ) : ℂ) * suNWeylAlt N (s ∘ perm) θ := by
      rw [hcomp, ← mul_assoc, hinv, one_mul]
    rw [h2, ← hsub]
    have heq : (fun i : Fin N => (s ∘ perm) i - c0) = fun i => mu.val i + (N - 1 - i.1) := funext fun i => by
      have := hge i; dsimp only [Function.comp_apply, mu, muVal]; omega
    rw [heq, ← suNWeylDenom_mul_suNSchurClassFn hN mu.val θ, suNSchurClassFn_eq_irrep_char hN mu.val (mu.dom hN)]; rfl
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by by_contra h; push Not at h; exact hinj h
    exact ⟨0, ⟨0, fun _ _ _ => le_rfl, fun _ => rfl⟩, fun θ => by rw [zero_mul]; exact suNWeylAlt_eq_zero_of_eq hne hij θ⟩

private lemma compactSUN_classFn_eq_zero'' {N : ℕ} (hN : 2 ≤ N) {G : CompactSU N → ℂ} (hcont : Continuous G)
    (hconj : ∀ V U, G (V * U * V⁻¹) = G U) (h0 : ∀ θ : Fin (N - 1) → ℝ, suNWeylDenom N θ * G (suNTorus N θ) = 0) (U : CompactSU N) : G U = 0 := by
  have hnc : Continuous (fun X : CompactSU N => ‖G X‖ ^ 2) := (continuous_norm.comp hcont).pow 2
  have hni : Integrable (fun X : CompactSU N => ‖G X‖ ^ 2) (suNHaarMeasure N) := hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ∫ X : CompactSU N, ((‖G X‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 0 := by
    rw [compactSUN_haar_weyl_integration hN (fun X => ((‖G X‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hnc) (fun V X => by rw [hconj V X])]
    unfold suNWeylIntegral suNWeylDensity
    have hz : (fun θ : Fin (N - 1) → ℝ => ((‖G (suNTorus N θ)‖ ^ 2 : ℝ) : ℂ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ)) = fun _ => 0 := funext fun θ => by
      have hm : ‖G (suNTorus N θ)‖ ^ 2 * ‖suNWeylDenom N θ‖ ^ 2 = 0 := by
        rw [mul_comm, ← mul_pow, ← norm_mul, h0 θ, norm_zero, zero_pow two_ne_zero]
      rw [← Complex.ofReal_mul, hm, Complex.ofReal_zero]
    rw [hz, torusIntegral_zero_fun, mul_zero]
  have hr : ∫ X : CompactSU N, ‖G X‖ ^ 2 ∂(suNHaarMeasure N) = 0 := Complex.ofReal_injective ((Complex.ofRealCLM.integral_comp_comm hni).symm.trans hw)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hni).mp hr) hnc continuous_const) U))

private lemma list_prod_eq_fin_prod {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l[i]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    change f a * ∏ i : Fin l.length, f (l[i]) = ∏ i : Fin (l.length + 1), f ((a :: l)[i])
    rw [Fin.prod_univ_succ]; rfl

/-- Conjugation average of any `CompactSU N` matrix-entry monomial is a finite linear combination of
irreducible `SU(N)` characters. -/
theorem exists_suN_char_expansion_monomial_avg {N : ℕ} (hN : 2 ≤ N) (m : List (Fin N × Fin N × Bool)) :
    ∃ (F : Finset (SUNDomPart N)) (c : SUNDomPart N → ℂ), ∀ U : CompactSU N,
      (∫ V : CompactSU N, evalMonomialSU m (V * U * V⁻¹) ∂(suNHaarMeasure N)) =
        ∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam U := by
  classical
  let S := suNYM2DSystem N hN
  let fAvg : CompactSU N → ℂ := fun U => ∫ V : CompactSU N, evalMonomialSU m (V * U * V⁻¹) ∂(suNHaarMeasure N)
  have hfAvg_conj (W U : CompactSU N) : fAvg (W * U * W⁻¹) = fAvg U := by
    dsimp only [fAvg]
    rw [← integral_mul_right_eq_self (fun V : CompactSU N => evalMonomialSU m (V * U * V⁻¹)) W]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by dsimp only; congr 1; group)
  have hfAvg_cont : Continuous fAvg := by
    have hcomp : Continuous fun p : CompactSU N × CompactSU N => evalMonomialSU m (p.2 * p.1 * p.2⁻¹) :=
      (continuous_evalMonomialSU m).comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp.continuousOn
    exact continuous_of_dominated (bound := fun _ => B)
      (fun U => ((continuous_evalMonomialSU m).comp ((continuous_id.mul continuous_const).mul continuous_inv)).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun V => hB (U, V) (Set.mem_univ _))
      (integrable_const _) (Filter.Eventually.of_forall fun V =>
        (continuous_evalMonomialSU m).comp ((continuous_const.mul continuous_id).mul continuous_const))
  let coeff (f : Fin m.length → Fin N) : ℂ :=
    ∫ V : CompactSU N, (∏ idx : Fin m.length, V.1 (m[idx]).1 (f idx) * (V⁻¹).1 (f idx) (m[idx]).2.1) ∂(suNHaarMeasure N)
  let expVec (f : Fin m.length → Fin N) (j : Fin N) : ℕ :=
    ∑ idx : Fin m.length, if (m[idx]).2.2 then (if f idx = j then 1 else 0) else (if j ≠ f idx then 1 else 0)
  have hexp_torus (perm : Equiv.Perm (Fin N)) (θ : Fin (N - 1) → ℝ) :
      fAvg (suNTorus N θ) = ∑ f : Fin m.length → Fin N, coeff f * ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j) := by
    rw [← hfAvg_conj (permMatSU hN perm) (suNTorus N θ)]
    dsimp only [fAvg]
    have hpt (V : CompactSU N) : evalMonomialSU m (V * (permMatSU hN perm * suNTorus N θ * (permMatSU hN perm)⁻¹) * V⁻¹) =
        ∑ f : Fin m.length → Fin N, (∏ idx : Fin m.length, V.1 (m[idx]).1 (f idx) * (V⁻¹).1 (f idx) (m[idx]).2.1) *
          ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j) := by
      set D := permMatSU hN perm * suNTorus N θ * (permMatSU hN perm)⁻¹
      have hD : D.1 = Matrix.diagonal fun k => suNTorusDiag N θ (perm k) := permMatSU_conj_torus hN perm θ
      have hDinv : (D⁻¹).1 = Matrix.diagonal fun k => (suNTorusDiag N θ (perm k))⁻¹ := by
        ext a b
        rw [suN_inv_val_eq, hD, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, suNTorusDiag, Complex.star_def, ← Complex.exp_conj, map_mul,
            Complex.conj_I, Complex.conj_ofReal, Int.cast_one, map_one, ← Complex.exp_neg]; congr 1; ring
        · simp [hab, Ne.symm hab]
      have hentry (e : Fin N × Fin N × Bool) :
          (if e.2.2 then (V * D * V⁻¹).1 e.1 e.2.1 else ((V * D * V⁻¹)⁻¹).1 e.1 e.2.1) =
          ∑ k : Fin N, (V.1 e.1 k * (V⁻¹).1 k e.2.1) *
            (if e.2.2 then suNTorusDiag N θ (perm k) else (suNTorusDiag N θ (perm k))⁻¹) := by
        cases hb : e.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hinv : (V * D * V⁻¹)⁻¹ = V * D⁻¹ * V⁻¹ := by group
          rw [hinv]; change ((V.1 * (D⁻¹).1) * (V⁻¹).1) e.1 e.2.1 = _
          rw [hDinv, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]; ring
        · simp only [↓reduceIte]
          change ((V.1 * D.1) * (V⁻¹).1) e.1 e.2.1 = _
          rw [hD, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]; ring
      rw [evalMonomialSU, list_prod_eq_fin_prod]
      simp_rw [hentry, Fintype.prod_sum, Finset.prod_mul_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]; congr 1
      have hpow (idx : Fin m.length) :
          (if (m[idx]).2.2 then suNTorusDiag N θ (perm (f idx)) else (suNTorusDiag N θ (perm (f idx)))⁻¹) =
          ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (if (m[idx]).2.2 then (if f idx = j then 1 else 0) else (if j ≠ f idx then 1 else 0)) := by
        cases hb : (m[idx]).2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [suNTorusDiag_inv_eq_prod_erase hN θ (perm (f idx))]
          have hbij : ∏ j ∈ Finset.univ.erase (perm (f idx)), suNTorusDiag N θ j =
              ∏ j ∈ Finset.univ.erase (f idx), suNTorusDiag N θ (perm j) :=
            Finset.prod_bij (fun j _ => perm.symm j)
              (fun j hj => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩)
              (fun _ _ _ _ h => perm.symm.injective h)
              (fun j hj => ⟨perm j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (perm.injective h), Finset.mem_univ _⟩, Equiv.symm_apply_apply perm j⟩)
              (fun j _ => by rw [Equiv.apply_symm_apply])
          rw [hbij]; symm
          simp_rw [pow_ite, pow_one, pow_zero]
          have hfilt : (Finset.univ.filter fun j : Fin N => j ≠ f idx) = Finset.univ.erase (f idx) := by ext j; simp
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
        · simp only [↓reduceIte]
          rw [Finset.prod_eq_single (f idx) (fun j _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      simp_rw [hpow]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
    simp_rw [hpt]
    have hint (f : Fin m.length → Fin N) : Integrable (fun V : CompactSU N =>
        (∏ idx : Fin m.length, V.1 (m[idx]).1 (f idx) * (V⁻¹).1 (f idx) (m[idx]).2.1) *
          ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j)) (suNHaarMeasure N) := by
      have hval : Continuous fun V : CompactSU N => V.1 := continuous_subtype_val
      exact ((continuous_finsetProd _ fun idx _ =>
        ((continuous_apply _).comp ((continuous_apply _).comp hval)).mul
          ((continuous_apply _).comp ((continuous_apply _).comp (hval.comp continuous_inv)))).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun f _ => hint f]
    exact Finset.sum_congr rfl fun f _ => integral_mul_const _ _
  let pairTerm (p : (Fin m.length → Fin N) × Equiv.Perm (Fin N)) :=
    suNWeylAlt_eq_signed_char' hN (fun k : Fin N => (N - 1 - k.1) + expVec p.1 (p.2 k))
  let pairCoeff (p : (Fin m.length → Fin N) × Equiv.Perm (Fin N)) : ℂ :=
    (1 / (N.factorial : ℂ)) * coeff p.1 * (pairTerm p).choose
  let pairPart (p : (Fin m.length → Fin N) × Equiv.Perm (Fin N)) : SUNDomPart N :=
    (pairTerm p).choose_spec.choose
  let F : Finset (SUNDomPart N) := Finset.univ.image pairPart
  let c : SUNDomPart N → ℂ := fun mu => ∑ p ∈ Finset.univ.filter (fun p => pairPart p = mu), pairCoeff p
  refine ⟨F, c, fun U => sub_eq_zero.mp (compactSUN_classFn_eq_zero'' hN
    (G := fun X => fAvg X - ∑ mu ∈ F, c mu * S.char mu X)
    (hfAvg_cont.sub (continuous_finsetSum F fun mu _ => continuous_const.mul (S.char_cont mu)))
    (fun V X => by rw [hfAvg_conj]; simp_rw [S.char_conj]) (fun θ => ?_) U)⟩
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have havg : fAvg (suNTorus N θ) = (1 / (N.factorial : ℂ)) * ∑ perm : Equiv.Perm (Fin N),
      ∑ f : Fin m.length → Fin N, coeff f * ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j) := by
    have hconst : ∑ _perm : Equiv.Perm (Fin N), fAvg (suNTorus N θ) = (N.factorial : ℂ) * fAvg (suNTorus N θ) := by
      simp [Fintype.card_perm]
    rw [← Finset.sum_congr rfl fun perm _ => hexp_torus perm θ, hconst]; field_simp [hNfac]
  rw [mul_sub, sub_eq_zero, havg, mul_left_comm, Finset.mul_sum]
  have hprod_alt : ∑ perm : Equiv.Perm (Fin N), suNWeylDenom N θ *
        ∑ f : Fin m.length → Fin N, coeff f * ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j) =
      ∑ p : (Fin m.length → Fin N) × Equiv.Perm (Fin N),
        coeff p.1 * suNWeylAlt N (fun k : Fin N => (N - 1 - k.1) + expVec p.1 (p.2 k)) θ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [mul_left_comm (suNWeylDenom N θ) (coeff f), ← Finset.mul_sum]; congr 1
    unfold suNWeylDenom suNWeylAlt
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hreindex (σ : Equiv.Perm (Fin N)) :
        ∑ perm : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ i : Fin N, Complex.exp ((((N - 1 - (σ i).1 : ℕ) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) *
            (∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j)) =
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin N, Complex.exp (((((N - 1 - (σ i).1) + expVec f (τ (σ i)) : ℕ) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) := by
      refine Fintype.sum_equiv ((Equiv.mulLeft σ).trans (Equiv.inv (Equiv.Perm (Fin N)))) _ _ fun perm => ?_
      rw [mul_assoc]; congr 1
      have hτ : ∀ i : Fin N, (((Equiv.mulLeft σ).trans (Equiv.inv (Equiv.Perm (Fin N)))) perm) (σ i) = perm⁻¹ i := fun i => by
        change (σ * perm)⁻¹ (σ i) = perm⁻¹ i
        rw [mul_inv_rev, Equiv.Perm.mul_apply]; exact congrArg (⇑perm⁻¹) (Equiv.symm_apply_apply σ i)
      have hprod_re : ∏ j : Fin N, (suNTorusDiag N θ (perm j)) ^ (expVec f j) =
          ∏ i : Fin N, (suNTorusDiag N θ i) ^ (expVec f (perm⁻¹ i)) :=
        Fintype.prod_equiv perm _ _ fun j => by simp
      rw [hprod_re, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hτ i]; unfold suNTorusDiag
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    unfold suNRho; simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun σ _ => hreindex σ, Finset.sum_comm]
  rw [hprod_alt, Finset.mul_sum, Finset.mul_sum]
  have hspec (p : (Fin m.length → Fin N) × Equiv.Perm (Fin N)) :
      (1 / (N.factorial : ℂ)) * (coeff p.1 * suNWeylAlt N (fun k : Fin N => (N - 1 - k.1) + expVec p.1 (p.2 k)) θ) =
        pairCoeff p * (suNWeylDenom N θ * S.char (pairPart p) (suNTorus N θ)) := by
    rw [(pairTerm p).choose_spec.choose_spec θ]; dsimp only [pairCoeff, pairPart]; ring
  simp_rw [hspec]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F) (g := pairPart)
    (fun p _ => Finset.mem_image_of_mem pairPart (Finset.mem_univ p))]
  refine Finset.sum_congr rfl fun mu _ => ?_
  dsimp only [c]; rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_; rw [(Finset.mem_filter.mp hp).2]; ring

/-- **Exact `t → 0⁺` Dirac-Delta Limit for Any Matrix-Entry Monomial on `CompactSU N` (`N ≥ 2`):**
`∫ U, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U ∂(suNHaarMeasure N) → evalMonomialSU m 1`. -/
theorem tendsto_suN_heatKernel_monomial {N : ℕ} (hN : 2 ≤ N) (m : List (Fin N × Fin N × Bool)) :
    Tendsto (fun t : ℝ => ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U ∂(suNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalMonomialSU m 1)) := by
  let mStar : List (Fin N × Fin N × Bool) := m.map fun e => (e.2.1, e.1, !e.2.2)
  have hmStar (U : CompactSU N) : star (evalMonomialSU mStar U) = evalMonomialSU m U := by
    induction m with
    | nil => simp [mStar, evalMonomialSU]
    | cons e m ih =>
      simp only [mStar, evalMonomialSU, List.map_cons, List.prod_cons, star_mul'] at ih ⊢
      rw [ih]; congr 1
      cases hb : e.2.2
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change star (star (U.1 e.1 e.2.1)) = U.1 e.1 e.2.1; exact star_star _
  obtain ⟨F, c, hF⟩ := exists_suN_char_expansion_monomial_avg hN mStar
  have hlim : Tendsto (fun t : ℝ => ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U *
        star (∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (star (∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam 1))) :=
    tendsto_suN_heatKernel_integral_char_linearComb hN F c
  have h1 : star (∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam 1) = evalMonomialSU m 1 := by
    rw [← hF 1]; simp only [mul_one, mul_inv_cancel, integral_const, probReal_univ, one_smul, hmStar]
  rw [h1] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have hconj_int : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U ∂(suNHaarMeasure N) =
      ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U *
        star (∫ V : CompactSU N, evalMonomialSU mStar (V * U * V⁻¹) ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N) := by
    have hcomp : Continuous fun p : CompactSU N × CompactSU N =>
        heatKernelG (suNYM2DSystem N hN) t p.2 * evalMonomialSU m (p.1 * p.2 * p.1⁻¹) :=
      ((continuous_heatKernelG (suNYM2DSystem N hN) ht).comp continuous_snd).mul
        ((continuous_evalMonomialSU m).comp ((continuous_fst.mul continuous_snd).mul continuous_fst.inv))
    have hswap := integral_integral_swap (μ := suNHaarMeasure N) (ν := suNHaarMeasure N)
      (f := fun V U : CompactSU N => heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m (V * U * V⁻¹))
      (hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hV_const (V : CompactSU N) :
        ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m (V * U * V⁻¹) ∂(suNHaarMeasure N) =
        ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U ∂(suNHaarMeasure N) := by
      rw [← integral_mul_left_eq_self (fun U => heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U) V,
        ← integral_mul_right_eq_self (fun U => heatKernelG (suNYM2DSystem N hN) t (V * U) * evalMonomialSU m (V * U)) V⁻¹]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [← mul_assoc, heatKernelG_conj])
    have havg_eq : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m U ∂(suNHaarMeasure N) =
        ∫ U : CompactSU N, (∫ V : CompactSU N, heatKernelG (suNYM2DSystem N hN) t U * evalMonomialSU m (V * U * V⁻¹) ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N) := by
      rw [← hswap]; simp_rw [hV_const]; simp
    rw [havg_eq]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [integral_const_mul]; congr 1
    have hstar_int : star (∫ V : CompactSU N, evalMonomialSU mStar (V * U * V⁻¹) ∂(suNHaarMeasure N)) =
        ∫ V : CompactSU N, star (evalMonomialSU mStar (V * U * V⁻¹)) ∂(suNHaarMeasure N) :=
      (Complex.conjCLE.integral_comp_comm (μ := suNHaarMeasure N)
        (fun V : CompactSU N => evalMonomialSU mStar (V * U * V⁻¹))).symm
    rw [hstar_int]; exact integral_congr_ae (Filter.Eventually.of_forall fun V => (hmStar _).symm)
  dsimp only; rw [hconj_int]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hF U])

/-- **Exact `t → 0⁺` Dirac-Delta Limit for Any Matrix-Entry Monomial on `CompactU N` (`N ≥ 1`):**
`∫ W, uNHeatKernel N t W * evalMonomialU m W ∂(uNHaarMeasure N) → evalMonomialU m 1`. -/
theorem tendsto_uN_heatKernel_monomial {N : ℕ} (hN : 1 ≤ N) (m : List (Fin N × Fin N × Bool)) :
    Tendsto (fun t : ℝ => ∫ W : CompactU N, uNHeatKernel N t W * evalMonomialU m W ∂(uNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalMonomialU m 1)) := by
  by_cases h2 : 2 ≤ N
  · set d : ℤ := monomialDeg m
    have hexp : Tendsto (fun t : ℝ => (Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (Real.exp (-((0 : ℝ) / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) = 1 := by simp
      rw [← h0]; exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((((continuous_id.div_const _).neg).mul continuous_const).div_const _))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t : ℝ => (Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) *
          ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) t U * evalMonomialSU m U ∂(suNHaarMeasure N))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalMonomialU m 1)) := by
      have h1 : evalMonomialU m 1 = evalMonomialSU m 1 := by
        have h := evalMonomialU_u1MulSUN m 1 1
        have h11 : u1MulSUN N (1, 1) = 1 := map_one (u1MulSUN N)
        rw [h11] at h; simpa using h
      rw [h1]; simpa using hexp.mul (tendsto_suN_heatKernel_monomial h2 m)
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have htN : 0 < t / (N : ℝ) := div_pos htpos (by positivity)
    have hcont : Continuous fun W : CompactU N => uNHeatKernel N t W * evalMonomialU m W :=
      (continuous_uNHeatKernel hN htpos).mul (continuous_evalMonomialU m)
    symm; dsimp only; rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).aemeasurable hcont.aestronglyMeasurable]
    let gU (r : Fin N) (p : Circle × CompactSU N) : ℂ :=
      (heatKernelG u1YM2DSystem (t / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * (p.1 : ℂ) ^ d) *
      (heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * p.2) * evalMonomialSU m p.2)
    have hrew : (fun p : Circle × CompactSU N => uNHeatKernel N t (u1MulSUN N p) * evalMonomialU m (u1MulSUN N p)) =
        fun p => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N, gU r p := funext fun p => by
      rw [uNHeatKernel_u1MulSUN h2, evalMonomialU_u1MulSUN m p.1 p.2, mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun r _ => by dsimp only [gU, d]; ring)
    have hvalC : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
    have hc_gU (r : Fin N) : Continuous (gU r) :=
      (((continuous_heatKernelG u1YM2DSystem htN).comp (continuous_fst.mul continuous_const)).mul
        ((hvalC.comp continuous_fst).zpow₀ d fun p => Or.inl (Circle.coe_ne_zero p.1))).mul
      (((continuous_heatKernelG (suNYM2DSystem N h2) htpos).comp (continuous_const.mul continuous_snd)).mul
        ((continuous_evalMonomialSU m).comp continuous_snd))
    rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun r _ => (hc_gU r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm (r : Fin N) : ∫ p : Circle × CompactSU N, gU r p ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
        (Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) *
          ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) t U * evalMonomialSU m U ∂(suNHaarMeasure N) := by
      dsimp only [gU]
      rw [integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * (z : ℂ) ^ d)
        (g := fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * U) * evalMonomialSU m U),
        u1_heatKernel_zpow_shift_integral d htN]
      let ζ : Circle := Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))
      have hsu : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * U) * evalMonomialSU m U ∂(suNHaarMeasure N) =
          (ζ : ℂ) ^ d * ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) t U * evalMonomialSU m U ∂(suNHaarMeasure N) := by
        rw [← integral_mul_left_eq_self (fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * U) * evalMonomialSU m U) ((suNCenterZeta N) ^ r.1)]
        have hpow : ∀ n : ℕ, ((suNCenterZeta N) ^ n).1 = (suNZeta N) ^ n • (1 : Matrix (Fin N) (Fin N) ℂ) := fun n => by
          induction n with
          | zero => simp
          | succ n ih => change ((suNCenterZeta N) ^ n).1 * (suNCenterZeta N).1 = _; rw [ih, suNCenterZeta_val hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
        have hzeta : (ζ : ℂ) = (suNZeta N) ^ r.1 := by dsimp only [ζ]; rw [Circle.coe_exp, suNZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hcan : ((suNCenterZeta N)⁻¹) ^ r.1 * (suNCenterZeta N) ^ r.1 = 1 := by rw [inv_pow, inv_mul_cancel]
        have hmon (U : CompactSU N) : evalMonomialSU m ((suNCenterZeta N) ^ r.1 * U) = (ζ : ℂ) ^ d * evalMonomialSU m U := by
          have h1 : u1MulSUN N (ζ, U) = u1MulSUN N (1, (suNCenterZeta N) ^ r.1 * U) := Subtype.ext (by
            change (ζ : ℂ) • U.1 = (1 : ℂ) • (((suNCenterZeta N) ^ r.1).1 * U.1)
            rw [one_smul, hpow r.1, Matrix.smul_mul, Matrix.one_mul, ← hzeta])
          have h2 := congrArg (evalMonomialU m) h1
          rw [evalMonomialU_u1MulSUN, evalMonomialU_u1MulSUN] at h2; simpa [d] using h2.symm
        have hrew2 : (fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * ((suNCenterZeta N) ^ r.1 * U)) *
            evalMonomialSU m ((suNCenterZeta N) ^ r.1 * U)) =
            fun U => (ζ : ℂ) ^ d * (heatKernelG (suNYM2DSystem N h2) t U * evalMonomialSU m U) := funext fun U => by
          rw [← mul_assoc, hcan, one_mul, hmon U]; ring
        rw [hrew2, integral_const_mul]
      rw [hsu]
      have hcan : ((ζ⁻¹ : Circle) : ℂ) ^ d * (ζ : ℂ) ^ d = 1 := by
        rw [Circle.coe_inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero d (Circle.coe_ne_zero ζ))]
      set Isu := ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) t U * evalMonomialSU m U ∂(suNHaarMeasure N)
      calc ((ζ⁻¹ : Circle) : ℂ) ^ d * (Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) * ((ζ : ℂ) ^ d * Isu)
          = (((ζ⁻¹ : Circle) : ℂ) ^ d * (ζ : ℂ) ^ d) * ((Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) * Isu) := by ring
        _ = (Real.exp (-(t / (N : ℝ)) * (d : ℝ) ^ 2 / 2) : ℂ) * Isu := by rw [hcan, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN0]
  · obtain rfl : N = 1 := by omega
    set d : ℤ := monomialDeg m
    have h1 : evalMonomialU m 1 = 1 := by
      have hm1 : ∀ l : List (Fin 1 × Fin 1 × Bool), evalMonomialU l 1 = 1 := fun l => by
        induction l with
        | nil => rfl
        | cons e l ih =>
          rcases e with ⟨i, j, b⟩; fin_cases i; fin_cases j
          change (if b then ((1 : CompactU 1).1) 0 0 else (((1 : CompactU 1)⁻¹).1) 0 0) * evalMonomialU l 1 = 1
          rw [ih, mul_one]
          have h100 : ((1 : CompactU 1).1) 0 0 = 1 := rfl
          have hi00 : (((1 : CompactU 1)⁻¹).1) 0 0 = 1 := by rw [inv_one]; rfl
          cases b
          · exact hi00
          · exact h100
      exact hm1 m
    rw [h1]
    have hexp : Tendsto (fun t : ℝ => (Real.exp (-t * (d : ℝ) ^ 2 / 2) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (Real.exp (-(0 : ℝ) * (d : ℝ) ^ 2 / 2) : ℂ) = 1 := by simp
      rw [← h0]; exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_id.neg.mul continuous_const).div_const _))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hexp.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have hcont : Continuous fun W : CompactU 1 => uNHeatKernel 1 t W * evalMonomialU m W :=
      (continuous_uNHeatKernel le_rfl htpos).mul (continuous_evalMonomialU m)
    symm; dsimp only; rw [uNHaarMeasure, integral_map (continuous_u1MulSUN 1).aemeasurable hcont.aestronglyMeasurable]
    have hrew : (fun p : Circle × CompactSU 1 => uNHeatKernel 1 t (u1MulSUN 1 p) * evalMonomialU m (u1MulSUN 1 p)) =
        fun p => (heatKernelG u1YM2DSystem t p.1 * (p.1 : ℂ) ^ d) * (1 : ℂ) := funext fun p => by
      have hp2 : p.2.1 0 0 = 1 := by have hd : p.2.1.det = 1 := p.2.2.2; simpa [Matrix.det_fin_one] using hd
      have hp1 : p.2 = 1 := Subtype.ext (by ext i j; fin_cases i; fin_cases j; exact hp2)
      have h00 : (u1MulSUN 1 p).1 0 0 = (p.1 : ℂ) := by change (p.1 : ℂ) * p.2.1 0 0 = (p.1 : ℂ); rw [hp2, mul_one]
      have hhk : uNHeatKernel 1 t (u1MulSUN 1 p) = heatKernelG u1YM2DSystem t p.1 := by
        unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte]; congr 1; exact Subtype.ext h00
      have hsu : evalMonomialSU m p.2 = 1 := by
        rw [hp1]; have h := evalMonomialU_u1MulSUN m 1 1
        have h11 : u1MulSUN 1 (1, 1) = 1 := map_one (u1MulSUN 1)
        rw [h11] at h; simpa [h1] using h.symm
      rw [hhk, evalMonomialU_u1MulSUN, hsu, mul_one, mul_one]
    rw [hrew, integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem t z * (z : ℂ) ^ d)
      (g := fun _ : CompactSU 1 => (1 : ℂ)), u1_heatKernel_zpow_integral d htpos]; simp

end
end SymmetryPhysics.YangMills2D.LevyMasterField
