/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.ZeroOrbit

/-!
# Wigner's Tachyonic ($p^2 = -\mu^2 < 0$) Orbit, Little Group `SU(1, 1) ≃* SL(2, ℝ)`, and Unitary `L²` Rep

1. **Tachyonic Little Group `SU(1, 1) ≃* SL(2, ℝ)`:** Explicit Cayley isomorphism between the
   stabilizer of `tachyonicRep μ = (0, 0, 0, μ)` (`μ ≠ 0`) and `SL(2, ℝ)`.
2. **One-Sheeted Hyperboloid Chart & Lorentz-Invariant Measure:** Two-branch chart
   `TachyonChart := Bool × (Fin 3 → ℝ)` on the exterior `{q | μ² < ∑ qᵢ²}` with measure
   `d³q / (2 √(‖q‖² - μ²))` on each sheet, quadratic-slice proof that the boosted equator has
   measure zero, exact Jacobian `|det J| = E_μ(q') / E_μ(q)`, and sheet-crossing invariance
   `Measure.map (boostTachyon μ A) (lorentzTachyonicMeasure μ) = lorentzTachyonicMeasure μ`.
3. **Scalar Tachyonic Unitary `L²` Representation:** `wignerTachyonicL2Rep μ` of `PoincareCover`
   on `L²(TachyonChart, lorentzTachyonicMeasure μ)`, strong translation continuity, and explicit
   nonzero wavepackets on both energy branches.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Tachyonic Little Group `SU(1, 1) ≃* SL(2, ℝ)` -/

/-- The tachyonic little group `SU(1, 1) = {A ∈ SL(2, ℂ) | A η Aᴴ = η}` as a subgroup of `SL(2, ℂ)`. -/
def SU11Subgroup : Subgroup SL2C where
  carrier := {A : SL2C | A.1 * etaSU11 * A.1ᴴ = etaSU11}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    calc (A.1 * B.1) * etaSU11 * (A.1 * B.1)ᴴ = A.1 * (B.1 * etaSU11 * B.1ᴴ) * A.1ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = etaSU11 := by rw [hB, hA]
  inv_mem' {A} hA := by
    have h1 : A⁻¹.1 * A.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A)
    have h2 : A.1ᴴ * A⁻¹.1ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc A⁻¹.1 * etaSU11 * A⁻¹.1ᴴ = A⁻¹.1 * (A.1 * etaSU11 * A.1ᴴ) * A⁻¹.1ᴴ := by rw [hA]
      _ = (A⁻¹.1 * A.1) * etaSU11 * (A.1ᴴ * A⁻¹.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = etaSU11 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

abbrev SU11 := SU11Subgroup
abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ
theorem stabilizer_tachyonic_eq_SU11 {μ : ℝ} (hμ : μ ≠ 0) (A : SL2C) :
    sl2Act A (tachyonicRep μ) = tachyonicRep μ ↔ A ∈ SU11Subgroup := stabilizer_tachyonic_iff A hμ

private def cayleyMat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -I; 1, I]
private def cayleyInv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; I / 2, -I / 2]
private lemma cayley_mul_inv : cayleyMat * cayleyInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [cayleyMat, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
private lemma cayley_inv_mul : cayleyInv * cayleyMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [cayleyMat, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
private lemma su11_entries (A : SU11) : A.1.1 1 1 = star (A.1.1 0 0) ∧ A.1.1 1 0 = star (A.1.1 0 1) := by
  have heta2 : etaSU11 * etaSU11 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [etaSU11, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : A.1.1ᴴ = etaSU11 * A.1⁻¹.1 * etaSU11 := by
    have h1 : A.1⁻¹.1 * A.1.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A.1)
    calc A.1.1ᴴ = etaSU11 * (A.1⁻¹.1 * A.1.1) * etaSU11 * A.1.1ᴴ := by rw [h1, Matrix.mul_one, heta2, Matrix.one_mul]
      _ = etaSU11 * A.1⁻¹.1 * (A.1.1 * etaSU11 * A.1.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = etaSU11 * A.1⁻¹.1 * etaSU11 := by rw [A.2]
  have h00 := congr_fun (congr_fun hH 0) 0; have h01 := congr_fun (congr_fun hH 0) 1
  simp only [conjTranspose_apply, sl2c_inv_val, etaSU11, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  exact ⟨by simpa using h00.symm, by have := congr_arg star h01; simpa using this⟩
private def sl2rToMat (M : SL2R) : Matrix (Fin 2) (Fin 2) ℂ := cayleyMat * M.1.map Complex.ofReal * cayleyInv
private def su11ToMat (A : SU11) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(A.1.1 0 0 + A.1.1 0 1).re, (A.1.1 0 0 - A.1.1 0 1).im; -(A.1.1 0 0 + A.1.1 0 1).im, (A.1.1 0 0 - A.1.1 0 1).re]
private lemma su11ToMat_map_eq (A : SU11) : (su11ToMat A).map Complex.ofReal = cayleyInv * A.1.1 * cayleyMat := by
  obtain ⟨h11, h10⟩ := su11_entries A
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [su11ToMat, cayleyMat, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h11, h10]; apply Complex.ext <;> simp <;> ring)

/-- **Explicit Cayley Isomorphism `SU(1, 1) ≃* SL(2, ℝ)`:** the tachyonic little group is isomorphic to `SL(2, ℝ)`. -/
def su11MulEquivSL2R : SU11 ≃* SL2R where
  toFun A := ⟨su11ToMat A, by
    have hdet := A.1.2; rw [Matrix.det_fin_two, (su11_entries A).1, (su11_entries A).2] at hdet
    have hre := congr_arg Complex.re hdet; rw [su11ToMat, Matrix.det_fin_two]; simp at hre ⊢; linarith⟩
  invFun M :=
    let Mℂ := M.1.map Complex.ofReal; let J : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]
    have hdetN : (sl2rToMat M).det = 1 := by
      have hM : Mℂ.det = 1 := by rw [Matrix.det_fin_two]; have h := M.2; rw [Matrix.det_fin_two] at h; simpa [Mℂ] using congr_arg Complex.ofReal h
      rw [sl2rToMat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, cayley_mul_inv, Matrix.det_one, one_mul, hM]
    have hsu : sl2rToMat M * etaSU11 * (sl2rToMat M)ᴴ = etaSU11 := by
      have h1 : cayleyInv * etaSU11 * cayleyInvᴴ = (-I / 2) • J := by
        ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [cayleyInv, etaSU11, J, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, map_ofNat] <;> norm_num)
      have h2 : cayleyMat * J * cayleyMatᴴ = (2 * I) • etaSU11 := by
        ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [cayleyMat, etaSU11, J, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> norm_num)
      have h3 : Mℂ * J * Mℂᴴ = J := by
        have hdet : (M.1 0 0 : ℂ) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by have h := M.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
        ext i j; fin_cases i <;> fin_cases j <;> simp [Mℂ, J, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
        · ring
        · linear_combination hdet
        · linear_combination -hdet
        · ring
      calc sl2rToMat M * etaSU11 * (sl2rToMat M)ᴴ
          = cayleyMat * Mℂ * (cayleyInv * etaSU11 * cayleyInvᴴ) * Mℂᴴ * cayleyMatᴴ := by simp only [sl2rToMat, Mℂ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (-I / 2) • (cayleyMat * (Mℂ * J * Mℂᴴ) * cayleyMatᴴ) := by rw [h1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (-I / 2) • ((2 * I) • etaSU11) := by rw [h3, h2]
        _ = etaSU11 := by rw [smul_smul, show (-I / 2) * (2 * I) = 1 by linear_combination -Complex.I_sq, one_smul]
    ⟨⟨sl2rToMat M, hdetN⟩, hsu⟩
  left_inv A := Subtype.ext <| Subtype.ext <| by
    change cayleyMat * (su11ToMat A).map Complex.ofReal * cayleyInv = A.1.1
    rw [su11ToMat_map_eq]; simp only [Matrix.mul_assoc, cayley_mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc cayleyMat cayleyInv, cayley_mul_inv, Matrix.one_mul]
  right_inv M := Subtype.ext <| by
    ext i j; apply Complex.ofReal_injective
    have hsim : cayleyInv * sl2rToMat M * cayleyMat = M.1.map Complex.ofReal := by
      rw [sl2rToMat, ← Matrix.mul_assoc cayleyInv, ← Matrix.mul_assoc cayleyInv, cayley_inv_mul, Matrix.one_mul, Matrix.mul_assoc, cayley_inv_mul, Matrix.mul_one]
    change (su11ToMat ⟨⟨sl2rToMat M, _⟩, _⟩).map Complex.ofReal i j = M.1.map Complex.ofReal i j; rw [su11ToMat_map_eq, hsim]
  map_mul' A B := Subtype.ext <| by
    ext i j; apply Complex.ofReal_injective
    have h : cayleyInv * (A * B).1.1 * cayleyMat = (cayleyInv * A.1.1 * cayleyMat) * (cayleyInv * B.1.1 * cayleyMat) := by
      change cayleyInv * (A.1.1 * B.1.1) * cayleyMat = _
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cayleyMat cayleyInv, cayley_mul_inv, Matrix.one_mul]
    have h' := congr_fun (congr_fun h i) j
    rw [← su11ToMat_map_eq (A * B), ← su11ToMat_map_eq A, ← su11ToMat_map_eq B] at h'
    change Complex.ofReal (su11ToMat (A * B) i j) = Complex.ofReal ((su11ToMat A * su11ToMat B) i j)
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h'

/-! ### Section 2: Tachyonic Hyperboloid Chart, Lorentz-Invariant Measure & Boost Invariance -/

/-- One-sheeted tachyonic hyperboloid `{p : Momentum // minkNormSq p = -(μ^2)}` and two-branch chart. -/
abbrev TachyonOrbit (μ : ℝ) := {p : Momentum // minkNormSq p = -(μ ^ 2)}
abbrev TachyonChart := Bool × (Fin 3 → ℝ)
def tachyonSign (b : Bool) : ℝ := if b then 1 else -1
def tachyonExt (μ : ℝ) : Set (Fin 3 → ℝ) := {q : Fin 3 → ℝ | μ ^ 2 < ∑ i : Fin 3, q i ^ 2}
def tachyonEnergy (μ : ℝ) (q : Fin 3 → ℝ) : ℝ := Real.sqrt ((∑ i : Fin 3, q i ^ 2) - μ ^ 2)
def tachyonVec (μ : ℝ) (x : TachyonChart) : Momentum := ![tachyonSign x.1 * tachyonEnergy μ x.2, x.2 0, x.2 1, x.2 2]

lemma tachyonSign_sq (b : Bool) : tachyonSign b ^ 2 = 1 := by cases b <;> norm_num [tachyonSign]
lemma tachyonSign_ne_zero (b : Bool) : tachyonSign b ≠ 0 := by cases b <;> norm_num [tachyonSign]
lemma isOpen_tachyonExt (μ : ℝ) : IsOpen (tachyonExt μ) :=
  isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
lemma tachyonEnergy_pos {μ : ℝ} {q : Fin 3 → ℝ} (hq : q ∈ tachyonExt μ) : 0 < tachyonEnergy μ q := Real.sqrt_pos.mpr (sub_pos.mpr hq)
lemma continuous_tachyonEnergy (μ : ℝ) : Continuous (tachyonEnergy μ) :=
  Real.continuous_sqrt.comp ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sub continuous_const)
private lemma continuous_tachyonVec (μ : ℝ) : Continuous (tachyonVec μ) := continuous_pi fun i => by
  fin_cases i <;> [exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul ((continuous_tachyonEnergy μ).comp continuous_snd);
    exact (continuous_apply (0 : Fin 3)).comp continuous_snd; exact (continuous_apply (1 : Fin 3)).comp continuous_snd; exact (continuous_apply (2 : Fin 3)).comp continuous_snd]
private lemma continuous_sl2Act_comp {X : Type*} [TopologicalSpace X] (A : SL2C) {f : X → Momentum} (hf : Continuous f) :
    Continuous fun x => sl2Act A (f x) := continuous_pi fun i => by
  have heq : (fun x => sl2Act A (f x) i) = fun x => ∑ j : Fin 4, lorentzMat A i j * f x j := funext fun x => by rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
  rw [heq]; exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hf)
private lemma tachyonVec_normSq {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) : minkNormSq (tachyonVec μ x) = -(μ ^ 2) := by
  rw [minkNormSq_eq]; simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le, Fin.sum_univ_three]; ring
private lemma tachyonVec_zero_ne {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) : tachyonVec μ x 0 ≠ 0 :=
  mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
private lemma tachyonVec_succ (μ : ℝ) (x : TachyonChart) (i : Fin 3) : tachyonVec μ x i.succ = x.2 i := by fin_cases i <;> rfl
private lemma tachyonVec_sign {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) : decide (0 < tachyonVec μ x 0) = x.1 := by
  cases h : x.1 <;> simp [tachyonVec, tachyonSign, h, tachyonEnergy_pos hx, not_lt.mpr (tachyonEnergy_pos hx).le]
private lemma tachyonVec_reconstruct {μ : ℝ} {p : Momentum} (hp : minkNormSq p = -(μ ^ 2)) (hp0 : p 0 ≠ 0) :
    (fun i : Fin 3 => p i.succ) ∈ tachyonExt μ ∧ tachyonVec μ (decide (0 < p 0), fun i => p i.succ) = p := by
  have hsum : ∑ i : Fin 3, p i.succ ^ 2 = μ ^ 2 + p 0 ^ 2 := by
    rw [minkNormSq_eq] at hp; rw [Fin.sum_univ_three]; change p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = _; linarith
  have hext : (fun i : Fin 3 => p i.succ) ∈ tachyonExt μ := by simp only [tachyonExt, Set.mem_ofPred_eq, hsum]; nlinarith [sq_pos_of_ne_zero hp0]
  refine ⟨hext, ?_⟩; ext i; fin_cases i <;> try rfl
  change tachyonSign (decide (0 < p 0)) * Real.sqrt ((∑ i : Fin 3, p i.succ ^ 2) - μ ^ 2) = p 0; rw [hsum, add_sub_cancel_left]
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]

/-- Lorentz-invariant tachyonic density `1 / (2 √(‖q‖² - μ²))` on `tachyonExt μ` and measure on `TachyonChart`. -/
def invTachyonDensity (μ : ℝ) (q : Fin 3 → ℝ) : ℝ := if μ ^ 2 < ∑ i : Fin 3, q i ^ 2 then 1 / (2 * tachyonEnergy μ q) else 0
def tachyonSpatialMeasure (μ : ℝ) : Measure (Fin 3 → ℝ) := volume.withDensity fun q => ENNReal.ofReal (invTachyonDensity μ q)
def lorentzTachyonicMeasure (μ : ℝ) : Measure TachyonChart := Measure.count.prod (tachyonSpatialMeasure μ)

private lemma measurable_invTachyonDensity (μ : ℝ) : Measurable (invTachyonDensity μ) :=
  Measurable.ite (isOpen_tachyonExt μ).measurableSet (measurable_const.div (measurable_const.mul (continuous_tachyonEnergy μ).measurable)) measurable_const
instance tachyonSpatialMeasure_sigmaFinite (μ : ℝ) : SigmaFinite (tachyonSpatialMeasure μ) := by unfold tachyonSpatialMeasure; infer_instance
instance tachyonSpatialMeasure_sFinite (μ : ℝ) : SFinite (tachyonSpatialMeasure μ) := by unfold tachyonSpatialMeasure; infer_instance
instance lorentzTachyonicMeasure_sigmaFinite (μ : ℝ) : SigmaFinite (lorentzTachyonicMeasure μ) := by unfold lorentzTachyonicMeasure; infer_instance
instance lorentzTachyonicMeasure_sFinite (μ : ℝ) : SFinite (lorentzTachyonicMeasure μ) := by unfold lorentzTachyonicMeasure; infer_instance

/-- Lorentz boost action on the two-branch tachyonic chart (mapping the measure-zero equator to `(b, 0)`). -/
def boostTachyon (μ : ℝ) (A : SL2C) (x : TachyonChart) : TachyonChart := by
  classical exact if x.2 ∈ tachyonExt μ then let p' := sl2Act A (tachyonVec μ x); if p' 0 ≠ 0 then (decide (0 < p' 0), fun i => p' i.succ) else (x.1, 0) else (x.1, 0)

private lemma boostTachyon_eq_of_good {μ : ℝ} {A : SL2C} {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ x)) 0 ≠ 0) :
    boostTachyon μ A x = (decide (0 < (sl2Act A (tachyonVec μ x)) 0), fun i => (sl2Act A (tachyonVec μ x)) i.succ) := by
  unfold boostTachyon; rw [if_pos hx, if_pos h0]
private lemma measurable_decide_pos {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => decide (0 < f x) := fun s _ => by
  have hm : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
  · convert MeasurableSet.univ; ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; cases decide (0 < f x) <;> assumption
  · convert hm; ext x; by_cases h : 0 < f x <;> simp [h, ht, hf']
  · convert hm.compl; ext x; by_cases h : 0 < f x <;> simp [h, ht, hf']
  · convert MeasurableSet.empty; ext x; by_cases h : 0 < f x <;> simp [h, ht, hf']
private lemma measurable_boostTachyon (μ : ℝ) (A : SL2C) : Measurable (boostTachyon μ A) := by
  classical
  have hact := continuous_sl2Act_comp A (continuous_tachyonVec μ)
  have h0 : Measurable fun x : TachyonChart => (sl2Act A (tachyonVec μ x)) 0 := ((continuous_apply 0).comp hact).measurable
  refine Measurable.ite ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet
    (Measurable.ite (isOpen_ne.preimage ((continuous_apply 0).comp hact)).measurableSet
      ((measurable_decide_pos h0).prodMk (measurable_pi_lambda _ fun (i : Fin 3) => ((continuous_apply i.succ).comp hact).measurable))
      (measurable_fst.prodMk measurable_const)) (measurable_fst.prodMk measurable_const)

private lemma lorentzMat_row0_sq (A : SL2C) :
    lorentzMat A 0 0 ^ 2 - lorentzMat A 0 1 ^ 2 - lorentzMat A 0 2 ^ 2 - lorentzMat A 0 3 ^ 2 = 1 := by
  set Λ := lorentzMat A
  have hL : (eta * Λᵀ * eta) * Λ = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, lorentzMat_preserves_minkowski A, eta_mul_eta]
  have hR : Λ * eta * Λᵀ = eta := by simpa [Matrix.mul_assoc, eta_mul_eta] using congr_arg (· * eta) (mul_eq_one_comm.mp hL)
  have h00 := congr_fun (congr_fun hR 0) 0; simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h00; linarith

private lemma volume_tachyon_equator_zero {μ : ℝ} (b : Bool) (A : SL2C) :
    (volume : Measure (Fin 3 → ℝ)) {q : Fin 3 → ℝ | q ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ (b, q))) 0 = 0} = 0 := by
  set Λ := lorentzMat A
  have ha_pos : 0 < Λ 0 0 ^ 2 - Λ 0 1 ^ 2 := by have := lorentzMat_row0_sq A; nlinarith [sq_nonneg (Λ 0 2), sq_nonneg (Λ 0 3)]
  let P : (Fin 3 → ℝ) → ℝ := fun q => Λ 0 0 ^ 2 * ((∑ i : Fin 3, q i ^ 2) - μ ^ 2) - (Λ 0 1 * q 0 + Λ 0 2 * q 1 + Λ 0 3 * q 2) ^ 2
  have hsub : {q : Fin 3 → ℝ | q ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ (b, q))) 0 = 0} ⊆ {q | P q = 0} := by
    rintro q ⟨hq, h0⟩
    have hlin : Λ 0 0 * (tachyonSign b * tachyonEnergy μ q) + (Λ 0 1 * q 0 + Λ 0 2 * q 1 + Λ 0 3 * q 2) = 0 := by
      have hmv := congr_fun (lorentzMat_mulVec_eq_sl2Act A (tachyonVec μ (b, q))) 0
      rw [h0] at hmv; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, tachyonVec] at hmv; linarith
    have hE2 : (tachyonSign b * tachyonEnergy μ q) ^ 2 = (∑ i : Fin 3, q i ^ 2) - μ ^ 2 := by
      rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hq).le]
    have hsq : (Λ 0 0 * (tachyonSign b * tachyonEnergy μ q)) ^ 2 = (Λ 0 1 * q 0 + Λ 0 2 * q 1 + Λ 0 3 * q 2) ^ 2 := by
      linear_combination (Λ 0 0 * (tachyonSign b * tachyonEnergy μ q) - (Λ 0 1 * q 0 + Λ 0 2 * q 1 + Λ 0 3 * q 2)) * hlin
    simp only [Set.mem_ofPred_eq, P]; rw [← hE2, ← mul_pow, hsq, sub_self]
  refine measure_mono_null hsub ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hP_meas : MeasurableSet {q : Fin 3 → ℝ | P q = 0} :=
    (isClosed_eq ((continuous_const.mul ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sub continuous_const)).sub
      ((((continuous_const.mul (continuous_apply (0 : Fin 3))).add (continuous_const.mul (continuous_apply (1 : Fin 3)))).add
        (continuous_const.mul (continuous_apply (2 : Fin 3)))).pow 2)) continuous_const).measurableSet
  rw [← hmp.measure_preimage hP_meas.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hP_meas)]
  have hzero_y (y : Fin 2 → ℝ) : volume ((Prod.mk · y) ⁻¹' (e.symm ⁻¹' {q | P q = 0})) = 0 := by
    set a : ℝ := Λ 0 0 ^ 2 - Λ 0 1 ^ 2; set bb : ℝ := -2 * Λ 0 1 * (Λ 0 2 * y 0 + Λ 0 3 * y 1)
    set cc : ℝ := Λ 0 0 ^ 2 * (y 0 ^ 2 + y 1 ^ 2 - μ ^ 2) - (Λ 0 2 * y 0 + Λ 0 3 * y 1) ^ 2; set s : ℝ := Real.sqrt (bb ^ 2 - 4 * a * cc)
    have hslice : (Prod.mk · y) ⁻¹' (e.symm ⁻¹' {q | P q = 0}) ⊆ {(s - bb) / (2 * a), (-s - bb) / (2 * a)} := by
      intro x hx
      have hq : a * x ^ 2 + bb * x + cc = 0 := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, e, Fin.sum_univ_three] at hx
        rw [show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, y) 0 = x by simp [MeasurableEquiv.piFinSuccAbove],
          show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, y) 1 = y 0 by simp [MeasurableEquiv.piFinSuccAbove],
          show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, y) 2 = y 1 from rfl] at hx
        dsimp only [a, bb, cc]; linear_combination hx
      have hdisc : (2 * a * x + bb) ^ 2 = bb ^ 2 - 4 * a * cc := by linear_combination 4 * a * hq
      have hs2 : s ^ 2 = (2 * a * x + bb) ^ 2 := by rw [hdisc]; exact Real.sq_sqrt (hdisc ▸ sq_nonneg _)
      rcases mul_eq_zero.mp (show (2 * a * x + bb - s) * (2 * a * x + bb + s) = 0 by linear_combination -hs2) with h1 | h2
      · left; field_simp [ha_pos.ne']; linarith
      · right; rw [Set.mem_singleton_iff]; field_simp [ha_pos.ne']; linarith
    exact measure_mono_null hslice (Set.Finite.measure_zero (Set.toFinite _) volume)
  exact (lintegral_congr hzero_y).trans lintegral_zero

private def tachyonBranchSpatial (μ : ℝ) (b : Bool) (A : SL2C) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => lorentzMat A i.succ 0 * (tachyonSign b * tachyonEnergy μ q) + ∑ j : Fin 3, lorentzMat A i.succ j.succ * q j
private def tachyonBranchJac (μ : ℝ) (b : Bool) (A : SL2C) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => lorentzMat A i.succ 0 * (q j / (tachyonSign b * tachyonEnergy μ q)) + lorentzMat A i.succ j.succ
private lemma tachyonBranchSpatial_eq (μ : ℝ) (b : Bool) (A : SL2C) (q : Fin 3 → ℝ) (i : Fin 3) :
    (sl2Act A (tachyonVec μ (b, q))) i.succ = tachyonBranchSpatial μ b A q i := by
  rw [← lorentzMat_mulVec_eq_sl2Act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; simp only [tachyonBranchSpatial, tachyonVec_succ]; rfl

private lemma hasFDerivAt_tachyonBranchSpatial {μ : ℝ} (b : Bool) (A : SL2C) {q : Fin 3 → ℝ} (hq : q ∈ tachyonExt μ) :
    HasFDerivAt (tachyonBranchSpatial μ b A) (Matrix.toLin' (tachyonBranchJac μ b A q)).toContinuousLinearMap q := by
  have hsum : HasFDerivAt (fun x : Fin 3 → ℝ => (∑ j : Fin 3, x j ^ 2) - μ ^ 2)
      (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) (x := q) (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => x j ^ 2)
      (A' := fun j : Fin 3 => (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => by simpa [mul_comm] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := q)).pow 2
    simpa only [sub_zero] using h1.fun_sub (hasFDerivAt_const (μ ^ 2) q)
  have hE : HasFDerivAt (fun x => tachyonSign b * tachyonEnergy μ x)
      (∑ j : Fin 3, (q j / (tachyonSign b * tachyonEnergy μ q)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q := by
    have hcomp := ((Real.hasDerivAt_sqrt (sub_pos.mpr hq).ne').hasFDerivAt.comp q hsum).const_mul (tachyonSign b)
    have heq : tachyonSign b • (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt ((∑ i : Fin 3, q i ^ 2) - μ ^ 2)))).comp
        (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) =
        ∑ j : Fin 3, (q j / (tachyonSign b * tachyonEnergy μ q)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
      ext v; simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, tachyonEnergy]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hEne : Real.sqrt ((∑ i : Fin 3, q i ^ 2) - μ ^ 2) ≠ 0 := (tachyonEnergy_pos hq).ne'
      have hs2 := tachyonSign_sq b; have hsne := tachyonSign_ne_zero b; field_simp [hEne, hsne]; linear_combination q j * v j * hs2
    rwa [heq] at hcomp
  let L := (Matrix.toLin' (tachyonBranchJac μ b A q)).toContinuousLinearMap
  have hpi : HasFDerivAt (tachyonBranchSpatial μ b A)
      (ContinuousLinearMap.pi fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) q := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have h1 := hE.const_mul (lorentzMat A i.succ 0)
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) (x := q)
      (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => lorentzMat A i.succ j.succ * x j)
      (A' := fun j : Fin 3 => lorentzMat A i.succ j.succ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).const_mul (lorentzMat A i.succ j.succ)
    have heq_f : (lorentzMat A i.succ 0 • ∑ j : Fin 3, (q j / (tachyonSign b * tachyonEnergy μ q)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) +
        (∑ j : Fin 3, lorentzMat A i.succ j.succ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L := by
      ext v; simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, tachyonBranchJac, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact heq_f ▸ h1.fun_add h2
  have heq : ContinuousLinearMap.pi (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) = L := by ext v i; rfl
  rwa [heq] at hpi

private lemma tachyonBranchJac_det {μ : ℝ} (b : Bool) (A : SL2C) {q : Fin 3 → ℝ} (hq : q ∈ tachyonExt μ) :
    (tachyonBranchJac μ b A q).det = (sl2Act A (tachyonVec μ (b, q))) 0 / (tachyonSign b * tachyonEnergy μ q) := by
  set Λ := lorentzMat A; set p : Fin 4 → ℝ := tachyonVec μ (b, q); set p' : Fin 4 → ℝ := Λ *ᵥ p
  set E := tachyonSign b * tachyonEnergy μ q; set E' := p' 0
  have hE : E ≠ 0 := mul_ne_zero (tachyonSign_ne_zero b) (tachyonEnergy_pos hq).ne'; have hp0 : p 0 = E := rfl
  have hp'0 : p' 0 = (sl2Act A (tachyonVec μ (b, q))) 0 := congr_fun (lorentzMat_mulVec_eq_sl2Act A p) 0
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 then etaDiag j * p' j else if i = j then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 then (if hj : j = 0 then 1 else q (j.pred hj) / E) else if i = j then 1 else 0
  have hR_det : R.det = E' := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have hi : i ≠ 0 := fun h => by subst h; exact not_lt.mpr (Fin.zero_le j) hij
      have hne : i ≠ j := ne_of_gt hij; simp [R, hi, hne]), Fin.prod_univ_four]; simp [R, etaDiag, E']
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have hi : i ≠ 0 := fun h => by subst h; exact not_lt.mpr (Fin.zero_le j) hij
      have hne : i ≠ j := ne_of_gt hij; simp [B, hi, hne]), Fin.prod_univ_four]; simp [B]
  have hrow0 : ∀ j : Fin 4, (R * Λ) 0 j = etaDiag j * p j := fun j => by
    have hmul : ((Λᵀ * eta * Λ) *ᵥ p) j = (eta *ᵥ p) j := by rw [lorentzMat_preserves_minkowski A]
    have hstep : ((Λᵀ * eta * Λ) *ᵥ p) j = ∑ i : Fin 4, etaDiag i * p' i * Λ i j := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [p', Matrix.mulVec, dotProduct, Matrix.transpose_apply, eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa [R, Matrix.mul_apply, hstep, show (eta *ᵥ p) j = etaDiag j * p j by simp [eta, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]] using hmul
  have hrow_succ : ∀ (i : Fin 3) (j : Fin 4), (R * Λ) i.succ j = Λ i.succ j := fun i j => by simp [R, Matrix.mul_apply, Fin.succ_ne_zero]
  have hM_row0 : ∀ j : Fin 4, (R * Λ * B) 0 j = if j = 0 then E else 0 := fun j => by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [hrow0]
    by_cases hj : j = 0
    · subst hj; simp [B, etaDiag, hp0]
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj; simp only [Fin.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [B, Fin.succ_ne_zero, hlk]) (by simp)]
      have hneg : etaDiag k.succ = -1 := by fin_cases k <;> rfl
      have hpk : p k.succ = q k := tachyonVec_succ μ (b, q) k
      rw [show B 0 k.succ = q k / E by simp [B, Fin.succ_ne_zero], show B k.succ k.succ = 1 by simp [B, Fin.succ_ne_zero], hneg, hpk, hp0]
      simp only [etaDiag, Matrix.cons_val_zero]; field_simp [hE]; ring
  have hM_sub : (R * Λ * B).submatrix Fin.succ Fin.succ = tachyonBranchJac μ b A q := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hrow_succ]; simp only [hrow_succ]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [B, Fin.succ_ne_zero, hkj]) (by simp)]
    rw [show B 0 j.succ = q j / E by simp [B, Fin.succ_ne_zero], show B j.succ j.succ = 1 by simp [B, Fin.succ_ne_zero], mul_one]; rfl
  have hM_det : (R * Λ * B).det = E * (tachyonBranchJac μ b A q).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hM_row0 0]; simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM_sub]
    rw [Finset.sum_eq_zero fun j _ => by rw [hM_row0 j.succ]; simp [Fin.succ_ne_zero], add_zero]
  have hM_det' : (R * Λ * B).det = E' := by rw [Matrix.det_mul, Matrix.det_mul, hR_det, lorentzMat_det A, hB_det]; ring
  rw [← hp'0]; exact eq_div_of_mul_eq hE (by rw [mul_comm, ← hM_det, hM_det'])

private lemma tachyonBranch_reconstruct {μ : ℝ} {b b' : Bool} {A : SL2C} {q : Fin 3 → ℝ}
    (hq : q ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ (b, q))) 0 ≠ 0) (hs : decide (0 < (sl2Act A (tachyonVec μ (b, q))) 0) = b') :
    tachyonBranchSpatial μ b A q ∈ tachyonExt μ ∧ tachyonVec μ (b', tachyonBranchSpatial μ b A q) = sl2Act A (tachyonVec μ (b, q)) := by
  have hrec := tachyonVec_reconstruct (p := sl2Act A (tachyonVec μ (b, q))) (by rw [sl2Act_preserves_minkNormSq, tachyonVec_normSq hq]) h0
  rw [hs, show (fun i : Fin 3 => (sl2Act A (tachyonVec μ (b, q))) i.succ) = tachyonBranchSpatial μ b A q from funext (tachyonBranchSpatial_eq μ b A q)] at hrec; exact hrec

/-- **Exact Lorentz Invariance of the Tachyonic Hyperboloid Measure:** pushforward under
`boostTachyon μ A` preserves `lorentzTachyonicMeasure μ` (accounting for sheet-crossing). -/
theorem lorentzTachyonicMeasure_map_boostTachyon (μ : ℝ) (A : SL2C) :
    Measure.map (boostTachyon μ A) (lorentzTachyonicMeasure μ) = lorentzTachyonicMeasure μ := by
  have hmeas := measurable_boostTachyon μ A; refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hmeas ht, lorentzTachyonicMeasure, Measure.prod_apply (hmeas ht), Measure.prod_apply ht]
  simp only [lintegral_count, tsum_fintype, Fintype.sum_bool]
  have hsp (s : Set (Fin 3 → ℝ)) (hs : MeasurableSet s) :
      tachyonSpatialMeasure μ s = ∫⁻ q in s ∩ tachyonExt μ, ENNReal.ofReal (invTachyonDensity μ q) ∂volume := by
    rw [tachyonSpatialMeasure, withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hs.inter (isOpen_tachyonExt μ).measurableSet)]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ tachyonExt μ <;> by_cases hqs : q ∈ s <;>
      simp [hq, hqs, invTachyonDensity, show (μ ^ 2 < ∑ i : Fin 3, q i ^ 2) ↔ q ∈ tachyonExt μ from Iff.rfl]
  let piece (b b' : Bool) : Set (Fin 3 → ℝ) :=
    {q | q ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ (b, q))) 0 ≠ 0 ∧ decide (0 < (sl2Act A (tachyonVec μ (b, q))) 0) = b' ∧ (b', tachyonBranchSpatial μ b A q) ∈ t}
  have hact (b : Bool) (B : SL2C) : Continuous fun q : Fin 3 → ℝ => sl2Act B (tachyonVec μ (b, q)) :=
    continuous_sl2Act_comp B ((continuous_tachyonVec μ).comp (continuous_const.prodMk continuous_id))
  have hpiece_meas (b b' : Bool) : MeasurableSet (piece b b') := by
    have hsp_cont : Continuous (tachyonBranchSpatial μ b A) := continuous_pi fun i => by simp_rw [← tachyonBranchSpatial_eq μ b A _ i]; exact (continuous_apply i.succ).comp (hact b A)
    exact (isOpen_tachyonExt μ).measurableSet.inter ((isOpen_ne.preimage ((continuous_apply 0).comp (hact b A))).measurableSet.inter
      (((measurable_decide_pos ((continuous_apply 0).comp (hact b A)).measurable) (measurableSet_singleton b')).inter ((continuous_const.prodMk hsp_cont).measurable ht)))
  have hpiece_img (b b' : Bool) : tachyonBranchSpatial μ b A '' piece b b' =
      {q' | q' ∈ tachyonExt μ ∧ (b', q') ∈ t ∧ (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 ≠ 0 ∧ decide (0 < (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0) = b} := by
    ext q'; constructor
    · rintro ⟨q, hq, rfl⟩; obtain ⟨hext', hvec⟩ := tachyonBranch_reconstruct hq.1 hq.2.1 hq.2.2.1
      have hinv : sl2Act A⁻¹ (tachyonVec μ (b', tachyonBranchSpatial μ b A q)) = tachyonVec μ (b, q) := by rw [hvec, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
      exact ⟨hext', hq.2.2.2, by rw [hinv]; exact tachyonVec_zero_ne hq.1, by rw [hinv]; exact tachyonVec_sign hq.1⟩
    · rintro ⟨hq', hmem, hne, hb⟩; obtain ⟨hext, hrec⟩ := tachyonBranch_reconstruct (A := A⁻¹) hq' hne hb
      have hAp : sl2Act A (tachyonVec μ (b, tachyonBranchSpatial μ b' A⁻¹ q')) = tachyonVec μ (b', q') := by rw [hrec, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      have hsp_eq : tachyonBranchSpatial μ b A (tachyonBranchSpatial μ b' A⁻¹ q') = q' := funext fun i => by rw [← tachyonBranchSpatial_eq, hAp, tachyonVec_succ]
      exact ⟨_, ⟨hext, by rw [hAp]; exact tachyonVec_zero_ne hq', by rw [hAp]; exact tachyonVec_sign hq', by rwa [hsp_eq]⟩, hsp_eq⟩
  have hpiece_int (b b' : Bool) :
      ∫⁻ q' in tachyonBranchSpatial μ b A '' piece b b', ENNReal.ofReal (invTachyonDensity μ q') ∂volume =
        ∫⁻ q in piece b b', ENNReal.ofReal (invTachyonDensity μ q) ∂volume := by
    have hinj : Set.InjOn (tachyonBranchSpatial μ b A) (piece b b') := fun q₁ h₁ q₂ h₂ h => by
      have hvec : tachyonVec μ (b, q₁) = tachyonVec μ (b, q₂) := by
        have heq := (tachyonBranch_reconstruct h₁.1 h₁.2.1 h₁.2.2.1).2.symm.trans ((congr_arg (fun y => tachyonVec μ (b', y)) h).trans (tachyonBranch_reconstruct h₂.1 h₂.2.1 h₂.2.2.1).2)
        have := congr_arg (sl2Act A⁻¹) heq; rwa [← sl2Act_mul, ← sl2Act_mul, inv_mul_cancel, sl2Act_one, sl2Act_one] at this
      ext i; exact (tachyonVec_succ μ (b, q₁) i).symm.trans ((congr_fun hvec i.succ).trans (tachyonVec_succ μ (b, q₂) i))
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hpiece_meas b b') (fun q hq => (hasFDerivAt_tachyonBranchSpatial b A hq.1).hasFDerivWithinAt) hinj]
    refine setLIntegral_congr_fun (hpiece_meas b b') fun q hq => ?_
    obtain ⟨hq'_ext, hvec⟩ := tachyonBranch_reconstruct hq.1 hq.2.1 hq.2.2.1
    have hE' : |(sl2Act A (tachyonVec μ (b, q))) 0| = tachyonEnergy μ (tachyonBranchSpatial μ b A q) := by
      rw [← hvec]; simp only [tachyonVec, Matrix.cons_val_zero, abs_mul, show |tachyonSign b'| = 1 by cases b' <;> simp [tachyonSign], one_mul, abs_of_pos (tachyonEnergy_pos hq'_ext)]
    have hdet : |((Matrix.toLin' (tachyonBranchJac μ b A q)).toContinuousLinearMap).det| = tachyonEnergy μ (tachyonBranchSpatial μ b A q) / tachyonEnergy μ q := by
      change |LinearMap.det (Matrix.toLin' (tachyonBranchJac μ b A q))| = _
      rw [LinearMap.det_toLin', tachyonBranchJac_det b A hq.1, abs_div, hE', abs_mul, show |tachyonSign b| = 1 by cases b <;> simp [tachyonSign], one_mul, abs_of_pos (tachyonEnergy_pos hq.1)]
    have hpos : 0 < tachyonEnergy μ (tachyonBranchSpatial μ b A q) / tachyonEnergy μ q := div_pos (tachyonEnergy_pos hq'_ext) (tachyonEnergy_pos hq.1)
    rw [hdet, ← ENNReal.ofReal_mul hpos.le]; congr 1
    simp only [invTachyonDensity, show μ ^ 2 < ∑ i, tachyonBranchSpatial μ b A q i ^ 2 from hq'_ext, show μ ^ 2 < ∑ i, q i ^ 2 from hq.1, ↓reduceIte]
    field_simp [(tachyonEnergy_pos hq'_ext).ne', (tachyonEnergy_pos hq.1).ne']
  have hlhs (b : Bool) : tachyonSpatialMeasure μ (Prod.mk b ⁻¹' (boostTachyon μ A ⁻¹' t)) =
      (∫⁻ q in piece b true, ENNReal.ofReal (invTachyonDensity μ q) ∂volume) + (∫⁻ q in piece b false, ENNReal.ofReal (invTachyonDensity μ q) ∂volume) := by
    rw [hsp _ (measurable_prodMk_left (hmeas ht)), ← lintegral_union (hpiece_meas b false) (Set.disjoint_left.mpr fun _ h1 h2 => by cases h1.2.2.1.symm.trans h2.2.2.1)]
    refine setLIntegral_congr ?_; filter_upwards [compl_mem_ae_iff.mpr (volume_tachyon_equator_zero (μ := μ) b A)] with q hq
    apply propext; change ((b, q) ∈ boostTachyon μ A ⁻¹' t ∧ q ∈ tachyonExt μ) ↔ (q ∈ piece b true ∨ q ∈ piece b false)
    by_cases h1 : q ∈ tachyonExt μ
    · have h0 : (sl2Act A (tachyonVec μ (b, q))) 0 ≠ 0 := fun hz => hq ⟨h1, hz⟩
      have hbt : boostTachyon μ A (b, q) = (decide (0 < (sl2Act A (tachyonVec μ (b, q))) 0), tachyonBranchSpatial μ b A q) := by
        rw [boostTachyon_eq_of_good h1 h0]; exact Prod.ext rfl (funext (tachyonBranchSpatial_eq μ b A q))
      by_cases hp : 0 < (sl2Act A (tachyonVec μ (b, q))) 0
      · simp [piece, h1, h0, hbt, hp, not_le.mpr hp]
      · simp [piece, h1, h0, hbt, hp, not_lt.mp hp]
    · exact iff_of_false (fun h => h1 h.2) (by rintro (h | h) <;> exact h1 h.1)
  have hrhs (b' : Bool) : tachyonSpatialMeasure μ (Prod.mk b' ⁻¹' t) =
      (∫⁻ q in piece true b', ENNReal.ofReal (invTachyonDensity μ q) ∂volume) + (∫⁻ q in piece false b', ENNReal.ofReal (invTachyonDensity μ q) ∂volume) := by
    rw [hsp _ (measurable_prodMk_left ht), ← hpiece_int true b', ← hpiece_int false b', hpiece_img true b', hpiece_img false b']
    have hm_img (b : Bool) : MeasurableSet {q' | q' ∈ tachyonExt μ ∧ (b', q') ∈ t ∧ (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 ≠ 0 ∧ decide (0 < (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0) = b} :=
      (isOpen_tachyonExt μ).measurableSet.inter ((measurable_prodMk_left ht).inter ((isOpen_ne.preimage ((continuous_apply 0).comp (hact b' A⁻¹))).measurableSet.inter
        ((measurable_decide_pos ((continuous_apply 0).comp (hact b' A⁻¹)).measurable) (measurableSet_singleton b))))
    rw [← lintegral_union (hm_img false) (Set.disjoint_left.mpr fun _ h1 h2 => by cases h1.2.2.2.symm.trans h2.2.2.2)]
    refine setLIntegral_congr ?_; filter_upwards [compl_mem_ae_iff.mpr (volume_tachyon_equator_zero (μ := μ) b' A⁻¹)] with q' hq'
    apply propext
    change ((b', q') ∈ t ∧ q' ∈ tachyonExt μ) ↔
      (q' ∈ tachyonExt μ ∧ (b', q') ∈ t ∧ (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 ≠ 0 ∧ decide (0 < (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0) = true) ∨
      (q' ∈ tachyonExt μ ∧ (b', q') ∈ t ∧ (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 ≠ 0 ∧ decide (0 < (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0) = false)
    by_cases h1 : q' ∈ tachyonExt μ
    · have h0 : (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 ≠ 0 := fun hz => hq' ⟨h1, hz⟩
      by_cases hp : 0 < (sl2Act A⁻¹ (tachyonVec μ (b', q'))) 0 <;> simp [h1, h0, hp]
    · exact iff_of_false (fun h => h1 h.2) (by rintro (h | h) <;> exact h1 h.1)
  rw [hlhs true, hlhs false, hrhs true, hrhs false]; abel

theorem measurePreserving_boostTachyon (μ : ℝ) (A : SL2C) :
    MeasurePreserving (boostTachyon μ A) (lorentzTachyonicMeasure μ) (lorentzTachyonicMeasure μ) :=
  ⟨measurable_boostTachyon μ A, lorentzTachyonicMeasure_map_boostTachyon μ A⟩

/-! ### Section 3: Scalar Tachyonic Unitary `L²` Representation, Continuity & Wavepackets -/

/-- Genuine separable Hilbert space `L²(TachyonChart, lorentzTachyonicMeasure μ)`. -/
abbrev WignerTachyonicL2 (μ : ℝ) := MeasureTheory.Lp ℂ 2 (lorentzTachyonicMeasure μ)
theorem wignerTachyonicL2_complete (μ : ℝ) : CompleteSpace (WignerTachyonicL2 μ) := inferInstance
theorem wignerTachyonicL2_separable (μ : ℝ) : TopologicalSpace.SeparableSpace (WignerTachyonicL2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩; infer_instance

private lemma ae_mem_tachyonExt (μ : ℝ) : ∀ᵐ x : TachyonChart ∂(lorentzTachyonicMeasure μ), x.2 ∈ tachyonExt μ := by
  have hm : MeasurableSet {x : TachyonChart | x.2 ∉ tachyonExt μ} := ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.compl
  rw [ae_iff, lorentzTachyonicMeasure, Measure.prod_apply hm]; simp only [lintegral_count, tsum_fintype, Fintype.sum_bool, add_eq_zero]
  have h1 (b : Bool) : tachyonSpatialMeasure μ (Prod.mk b ⁻¹' {x : TachyonChart | x.2 ∉ tachyonExt μ}) = 0 := by
    rw [tachyonSpatialMeasure, withDensity_apply _ (measurable_prodMk_left hm)]
    exact setLIntegral_eq_zero (measurable_prodMk_left hm) fun q hq => by have : ¬ (μ ^ 2 < ∑ i : Fin 3, q i ^ 2) := hq; simp [invTachyonDensity, this]
  exact ⟨h1 true, h1 false⟩
private lemma ae_boostTachyon_good (μ : ℝ) (A : SL2C) :
    ∀ᵐ x : TachyonChart ∂(lorentzTachyonicMeasure μ), x.2 ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ x)) 0 ≠ 0 := by
  have hm : MeasurableSet {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ x)) 0 = 0} :=
    ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.inter (isClosed_eq ((continuous_apply 0).comp (continuous_sl2Act_comp A (continuous_tachyonVec μ))) continuous_const).measurableSet
  have heq_zero : lorentzTachyonicMeasure μ {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ x)) 0 = 0} = 0 := by
    rw [lorentzTachyonicMeasure, Measure.prod_apply hm]; simp only [lintegral_count, tsum_fintype, Fintype.sum_bool, add_eq_zero]
    have h1 (b : Bool) : tachyonSpatialMeasure μ (Prod.mk b ⁻¹' {x : TachyonChart | x.2 ∈ tachyonExt μ ∧ (sl2Act A (tachyonVec μ x)) 0 = 0}) = 0 := by
      rw [tachyonSpatialMeasure, withDensity_apply _ (measurable_prodMk_left hm)]; exact setLIntegral_measure_zero _ _ (volume_tachyon_equator_zero b A)
    exact ⟨h1 true, h1 false⟩
  filter_upwards [ae_mem_tachyonExt μ, compl_mem_ae_iff.mpr heq_zero] with x hx hnot; exact ⟨hx, fun h0 => hnot ⟨hx, h0⟩⟩
private lemma boostTachyon_one_of_mem {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) : boostTachyon μ 1 x = x := by
  rw [boostTachyon_eq_of_good hx (by rw [sl2Act_one]; exact tachyonVec_zero_ne hx), sl2Act_one]
  exact Prod.ext (tachyonVec_sign hx) (funext (tachyonVec_succ μ x))
private lemma memLp_tachyon_phase (μ : ℝ) (a : Momentum) (φ : WignerTachyonicL2 μ) :
    MemLp (fun x => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) * φ x) 2 (lorentzTachyonicMeasure μ) := by
  have hcont : Continuous fun x : TachyonChart => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) := by
    have hc (i : Fin 4) := (continuous_apply i).comp (continuous_tachyonVec μ)
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3)))))
  refine ⟨hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ), ?_⟩
  have hnorm (x : TachyonChart) : ‖Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) * φ x‖ = ‖φ x‖ := by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [eLpNorm_congr_norm_ae (ae_of_all _ hnorm)]; exact Lp.eLpNorm_lt_top φ
private def wignerTachyonMulOp (μ : ℝ) (a : Momentum) : WignerTachyonicL2 μ →ₗᵢ[ℂ] WignerTachyonicL2 μ where
  toLinearMap :=
    { toFun := fun φ => (memLp_tachyon_phase μ a φ).toLp _
      map_add' := fun φ₁ φ₂ => by
        let f₁ := (memLp_tachyon_phase μ a φ₁).toLp _; let f₂ := (memLp_tachyon_phase μ a φ₂).toLp _; apply Lp.ext
        filter_upwards [(memLp_tachyon_phase μ a (φ₁ + φ₂)).coeFn_toLp, (memLp_tachyon_phase μ a φ₁).coeFn_toLp,
          (memLp_tachyon_phase μ a φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add f₁ f₂] with x h12 h1 h2 ha1 ha2
        change ((memLp_tachyon_phase μ a (φ₁ + φ₂)).toLp _) x = (f₁ + f₂) x; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, mul_add, h1, h2]
      map_smul' := fun c φ => by
        let f := (memLp_tachyon_phase μ a φ).toLp _; apply Lp.ext
        filter_upwards [(memLp_tachyon_phase μ a (c • φ)).coeFn_toLp, (memLp_tachyon_phase μ a φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c f] with x h1 h2 hs1 hs2
        change ((memLp_tachyon_phase μ a (c • φ)).toLp _) x = (c • f) x; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2]; ring }
  norm_map' φ := by
    change ‖(memLp_tachyon_phase μ a φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]))
private def wignerTachyonL2Op (μ : ℝ) (g : PoincareCover) : WignerTachyonicL2 μ →ₗᵢ[ℂ] WignerTachyonicL2 μ :=
  (wignerTachyonMulOp μ g.trans).comp (Lp.compMeasurePreservingₗᵢ ℂ (boostTachyon μ g.rot⁻¹) (measurePreserving_boostTachyon μ g.rot⁻¹))
theorem wignerTachyonL2Op_coeFn (μ : ℝ) (g : PoincareCover) (ψ : WignerTachyonicL2 μ) :
    wignerTachyonL2Op μ g ψ =ᵐ[lorentzTachyonicMeasure μ]
      fun x => Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) * ψ (boostTachyon μ g.rot⁻¹ x) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostTachyon μ g.rot⁻¹) (measurePreserving_boostTachyon μ g.rot⁻¹) ψ
  filter_upwards [(memLp_tachyon_phase μ g.trans φ).coeFn_toLp, Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostTachyon μ g.rot⁻¹)] with x h1 h2
  exact h1.trans (congr_arg (Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) * ·) h2)

/-- **Scalar Tachyonic Unitary `L²` Representation of `PoincareCover`** on `L²(TachyonChart, lorentzTachyonicMeasure μ)`. -/
def wignerTachyonicL2Rep (μ : ℝ) : PoincareCover →* (WignerTachyonicL2 μ →ₗᵢ[ℂ] WignerTachyonicL2 μ) where
  toFun := wignerTachyonL2Op μ
  map_one' := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerTachyonL2Op_coeFn μ 1 ψ, ae_mem_tachyonExt μ] with x hx hext
    change (wignerTachyonL2Op μ 1 ψ) x = ψ x; rw [hx]
    have hrot : (1 : PoincareCover).rot = 1 := rfl; have htrans : (1 : PoincareCover).trans = 0 := rfl
    rw [htrans, hrot, inv_one, boostTachyon_one_of_mem hext, minkDot_zero_left]; simp
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerTachyonL2Op_coeFn μ (g₁ * g₂) ψ, wignerTachyonL2Op_coeFn μ g₁ (wignerTachyonL2Op μ g₂ ψ),
      (measurePreserving_boostTachyon μ g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (wignerTachyonL2Op_coeFn μ g₂ ψ),
      ae_boostTachyon_good μ g₁.rot⁻¹, ae_boostTachyon_good μ (g₁ * g₂).rot⁻¹] with x h12 h1 h2 hg1 hg12
    simp only [Function.comp_apply] at h2; change (wignerTachyonL2Op μ (g₁ * g₂) ψ) x = (wignerTachyonL2Op μ g₁ (wignerTachyonL2Op μ g₂ ψ)) x
    rw [h12, h1, h2]
    have hrec1 := tachyonVec_reconstruct (p := sl2Act g₁.rot⁻¹ (tachyonVec μ x)) (by rw [sl2Act_preserves_minkNormSq, tachyonVec_normSq hg1.1]) hg1.2
    have hvec1 : tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x) = sl2Act g₁.rot⁻¹ (tachyonVec μ x) := by rw [boostTachyon_eq_of_good hg1.1 hg1.2]; exact hrec1.2
    have h1_ext : (boostTachyon μ g₁.rot⁻¹ x).2 ∈ tachyonExt μ := by rw [boostTachyon_eq_of_good hg1.1 hg1.2]; exact hrec1.1
    have hbt_mul : boostTachyon μ (g₁ * g₂).rot⁻¹ x = boostTachyon μ g₂.rot⁻¹ (boostTachyon μ g₁.rot⁻¹ x) := by
      have hact_eq : sl2Act g₂.rot⁻¹ (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x)) = sl2Act (g₁ * g₂).rot⁻¹ (tachyonVec μ x) := by
        rw [hvec1, ← sl2Act_mul]; change sl2Act (g₂.rot⁻¹ * g₁.rot⁻¹) _ = sl2Act (g₁.rot * g₂.rot)⁻¹ _; rw [_root_.mul_inv_rev]
      rw [boostTachyon_eq_of_good hg12.1 hg12.2, boostTachyon_eq_of_good h1_ext (hact_eq.symm ▸ hg12.2), hact_eq]
    have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans (tachyonVec μ x) : ℂ)) =
        Complex.exp (I * (minkDot g₁.trans (tachyonVec μ x) : ℂ)) * Complex.exp (I * (minkDot g₂.trans (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x)) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [hvec1]; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) (tachyonVec μ x) : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; ring
    rw [hbt_mul, hexp]; ring

theorem wignerTachyonicL2Rep_trans_coeFn (μ : ℝ) (a : Momentum) (ψ : WignerTachyonicL2 μ) :
    wignerTachyonicL2Rep μ (poincareTrans a) ψ =ᵐ[lorentzTachyonicMeasure μ] fun x => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) * ψ x := by
  filter_upwards [wignerTachyonL2Op_coeFn μ (poincareTrans a) ψ, ae_mem_tachyonExt μ] with x hx hext
  change (wignerTachyonL2Op μ (poincareTrans a) ψ) x = _; rw [hx]; simp [poincareTrans, boostTachyon_one_of_mem hext]

/-- **Strong Continuity of Spacetime Translations** for the tachyonic `L²` representation. -/
theorem wignerTachyonicL2Rep_trans_continuous (μ : ℝ) (ψ : WignerTachyonicL2 μ) :
    Continuous fun a : Momentum => wignerTachyonicL2Rep μ (poincareTrans a) ψ := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]; set ν := lorentzTachyonicMeasure μ
  let F : ℕ → TachyonChart → ℝ := fun k x => ‖(Complex.exp (I * (minkDot (a k) (tachyonVec μ x) : ℂ)) - Complex.exp (I * (minkDot a₀ (tachyonVec μ x) : ℂ))) * ψ x‖ ^ 2
  have hnorm_sq (k : ℕ) : ‖wignerTachyonicL2Rep μ (poincareTrans (a k)) ψ - wignerTachyonicL2Rep μ (poincareTrans a₀) ψ‖ ^ 2 = ∫ x, F k x ∂ν := by
    let δ := wignerTachyonicL2Rep μ (poincareTrans (a k)) ψ - wignerTachyonicL2Rep μ (poincareTrans a₀) ψ
    have h1 : ‖δ‖ ^ 2 = ∫ x, ‖δ x‖ ^ 2 ∂ν := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
    rw [h1]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wignerTachyonicL2Rep μ (poincareTrans (a k)) ψ) (wignerTachyonicL2Rep μ (poincareTrans a₀) ψ),
      wignerTachyonicL2Rep_trans_coeFn μ (a k) ψ, wignerTachyonicL2Rep_trans_coeFn μ a₀ ψ] with x hs h1 h2; simp only [δ, F, hs, Pi.sub_apply, h1, h2, sub_mul]
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) ν := by
    have hdot (b : Momentum) : Continuous fun x : TachyonChart => minkDot b (tachyonVec μ x) := by
      have hc (i : Fin 4) := (continuous_apply i).comp (continuous_tachyonVec μ)
      exact (((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3))
    exact ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hdot (a k))))).sub
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hdot a₀))))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)).norm).pow 2
  have hbound_int : Integrable (fun x => 4 * ‖ψ x‖ ^ 2) ν :=
    ((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun x => ‖ψ x‖ ^ 2) ν)).const_mul 4
  have hbound (k : ℕ) : ∀ᵐ x ∂ν, ‖F k x‖ ≤ 4 * ‖ψ x‖ ^ 2 := ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_mul, mul_pow]
    set z₁ := Complex.exp (I * (minkDot (a k) (tachyonVec μ x) : ℂ)); set z₂ := Complex.exp (I * (minkDot a₀ (tachyonVec μ x) : ℂ))
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_sub_le z₁ z₂, norm_nonneg (z₁ - z₂), show ‖z₁‖ = 1 by simp [z₁], show ‖z₂‖ = 1 by simp [z₂]]) (sq_nonneg _)
  have hlim : ∀ᵐ x ∂ν, Filter.Tendsto (fun k => F k x) Filter.atTop (nhds 0) := ae_of_all _ fun x => by
    have hdot : Continuous fun b : Momentum => minkDot b (tachyonVec μ x) := by
      unfold minkDot; exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub
        ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
    have hcont_b : Continuous fun b : Momentum => ‖(Complex.exp (I * (minkDot b (tachyonVec μ x) : ℂ)) - Complex.exp (I * (minkDot a₀ (tachyonVec μ x) : ℂ))) * ψ x‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub continuous_const).mul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hcont_b.continuousAt.tendsto.comp ha
  have htend_sq : Filter.Tendsto (fun k => ‖wignerTachyonicL2Rep μ (poincareTrans (a k)) ψ - wignerTachyonicL2Rep μ (poincareTrans a₀) ψ‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence (fun x => 4 * ‖ψ x‖ ^ 2) hmeas hbound_int hbound hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

def tachyonBall (μ : ℝ) : Set (Fin 3 → ℝ) := Metric.ball ![μ + 1, 0, 0] (1 / 2)
lemma tachyonBall_bounds {μ : ℝ} (hμ : 0 < μ) {q : Fin 3 → ℝ} (hq : q ∈ tachyonBall μ) :
    q ∈ tachyonExt μ ∧ Real.sqrt (μ + 1 / 4) ≤ tachyonEnergy μ q ∧ tachyonEnergy μ q ≤ μ + 2 := by
  have hd := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp hq)
  have h0 : |q 0 - (μ + 1)| < 1 / 2 := by simpa [Real.dist_eq] using hd 0
  have h1 : |q 1| < 1 / 2 := by simpa [Real.dist_eq] using hd 1
  have h2 : |q 2| < 1 / 2 := by simpa [Real.dist_eq] using hd 2
  have hsum_lo : μ ^ 2 + (μ + 1 / 4) ≤ ∑ i : Fin 3, q i ^ 2 := by rw [Fin.sum_univ_three]; nlinarith [(abs_lt.mp h0).1, sq_nonneg (q 1), sq_nonneg (q 2)]
  have hsum_hi : (∑ i : Fin 3, q i ^ 2) - μ ^ 2 ≤ (μ + 2) ^ 2 := by rw [Fin.sum_univ_three]; nlinarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2, (abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  refine ⟨by change μ ^ 2 < _; linarith, Real.sqrt_le_sqrt (by linarith), (Real.sqrt_le_sqrt hsum_hi).trans (by rw [Real.sqrt_sq (by linarith)])⟩
lemma tachyonSheetBall_measure {μ : ℝ} (hμ : 0 < μ) (b : Bool) :
    0 < lorentzTachyonicMeasure μ ({b} ×ˢ tachyonBall μ) ∧ lorentzTachyonicMeasure μ ({b} ×ˢ tachyonBall μ) < ∞ := by
  rw [lorentzTachyonicMeasure, Measure.prod_prod, Measure.count_singleton, one_mul, tachyonSpatialMeasure, withDensity_apply _ (show MeasurableSet (tachyonBall μ) from measurableSet_ball)]
  constructor
  · exact (setLIntegral_pos_iff (measurable_invTachyonDensity μ).ennreal_ofReal).mpr ((Metric.measure_ball_pos volume (![μ + 1, 0, 0] : Fin 3 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (measure_mono fun q hq => by
      have hb := (tachyonBall_bounds hμ hq).1; exact ⟨(ENNReal.ofReal_pos.mpr (by simp only [invTachyonDensity, show μ ^ 2 < _ from hb, ↓reduceIte]; exact one_div_pos.mpr (mul_pos two_pos (tachyonEnergy_pos hb)))).ne', hq⟩))
  · have hle : ∀ q ∈ tachyonBall μ, ENNReal.ofReal (invTachyonDensity μ q) ≤ ENNReal.ofReal (1 / (2 * Real.sqrt (μ + 1 / 4))) := fun q hq => by
      obtain ⟨hext, hlo, _⟩ := tachyonBall_bounds hμ hq; refine ENNReal.ofReal_le_ofReal ?_; simp only [invTachyonDensity, show μ ^ 2 < _ from hext, ↓reduceIte]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo (by norm_num))
    calc ∫⁻ q in tachyonBall μ, ENNReal.ofReal (invTachyonDensity μ q) ∂volume
        ≤ ∫⁻ _ in tachyonBall μ, ENNReal.ofReal (1 / (2 * Real.sqrt (μ + 1 / 4))) ∂volume := setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ hle)
      _ = ENNReal.ofReal (1 / (2 * Real.sqrt (μ + 1 / 4))) * volume (tachyonBall μ) := by simp
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top)
lemma tachyonSheetPacket_memLp {μ : ℝ} (hμ : 0 < μ) (b : Bool) : MemLp (({b} ×ˢ tachyonBall μ).indicator fun _ => (1 : ℂ)) 2 (lorentzTachyonicMeasure μ) :=
  memLp_indicator_const 2 ((measurableSet_singleton b).prod measurableSet_ball) (1 : ℂ) (Or.inr (tachyonSheetBall_measure hμ b).2.ne)
/-- Explicit nonzero tachyonic wavepacket supported on the `b`-energy branch (`true` = `p₀ > 0`, `false` = `p₀ < 0`). -/
def tachyonWavepacket {μ : ℝ} (hμ : 0 < μ) (b : Bool) : WignerTachyonicL2 μ := (tachyonSheetPacket_memLp hμ b).toLp _
theorem tachyonWavepacket_ne_zero {μ : ℝ} (hμ : 0 < μ) (b : Bool) : tachyonWavepacket hμ b ≠ 0 := fun h0 => by
  have hae : (({b} ×ˢ tachyonBall μ).indicator fun _ => (1 : ℂ)) =ᵐ[lorentzTachyonicMeasure μ] 0 := by
    have h1 := (tachyonSheetPacket_memLp hμ b).coeFn_toLp; rw [show (tachyonSheetPacket_memLp hμ b).toLp _ = 0 from h0] at h1; exact h1.symm.trans (Lp.coeFn_zero ℂ 2 _)
  exact (tachyonSheetBall_measure hμ b).1.ne' (measure_mono_null (fun x hx => by intro h; rw [Set.indicator_of_mem hx] at h; exact one_ne_zero h) (ae_iff.mp hae))

end
end EverythingIsALie.Spacetime.Wigner