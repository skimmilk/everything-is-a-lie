/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.GrassmannOSAlgebra
import EverythingIsALie.LatticeGauge.LatticeQCD.OSPositivity

/-!
# Multi-Flavor 4D Slab Grassmann Wilson Action & Temporal-Gauge Decoupling

Constructs the `N_f`-flavor 4D slab Wilson Dirac Grassmann action `slabWilsonAction` in
`Grassmann (2 * m + 2 * m)` (`embedL` = negative time, `embedR` = positive time), the unit-Jacobian
temporal-gauge Grassmann automorphism `slabGaugeAutom`, and proves:

1. `berezinInt_slabGaugeAutom`: exact invariance of the Berezin integral under `slabGaugeAutom`.
2. `thetaSign_halfGaugeAutom`: exact intertwining of `thetaSign` and `halfGaugeAutom`.
3. `slabGaugeAutom_neg_slabWilsonAction`: exact decoupling of the time-crossing gauge links
   `uC = g⁻¹ h` into the canonical Osterwalder–Seiler form
   `embedL (Θ (-S_+(w_-))) + embedR (-S_+(w_+)) + 2|κ| ∑_r embedL (Θ a_r) * embedR (a_r)`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix

noncomputable section

section SlabGrassmannAction

variable {N Lx Ly Lz T : ℕ}

/-- Positive-half multi-flavor index `Fin Nf × PosFermionIdx Lx Ly Lz T N`. -/
abbrev MultiPosIdx (Lx Ly Lz T N Nf : ℕ) := Fin Nf × PosFermionIdx Lx Ly Lz T N
def multiPosCard (Lx Ly Lz T N Nf : ℕ) : ℕ := Fintype.card (MultiPosIdx Lx Ly Lz T N Nf)
def multiPosEquiv (Lx Ly Lz T N Nf : ℕ) : Fin (multiPosCard Lx Ly Lz T N Nf) ≃ MultiPosIdx Lx Ly Lz T N Nf :=
  (Fintype.equivFin (MultiPosIdx Lx Ly Lz T N Nf)).symm

/-- `N_f`-flavor Osterwalder–Seiler sign vector `s_κ(f, x, α, a) = -(sgn κ) γ₃(α, α)`. -/
def osSignVec (Lx Ly Lz T N Nf : ℕ) (κ : ℝ) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) : ℂ :=
  if 0 ≤ κ then -γE 3 (multiPosEquiv Lx Ly Lz T N Nf i).2.2.1 (multiPosEquiv Lx Ly Lz T N Nf i).2.2.1
  else γE 3 (multiPosEquiv Lx Ly Lz T N Nf i).2.2.1 (multiPosEquiv Lx Ly Lz T N Nf i).2.2.1

lemma osSignVec_sq (Lx Ly Lz T N Nf : ℕ) (κ : ℝ) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) :
    osSignVec Lx Ly Lz T N Nf κ i * osSignVec Lx Ly Lz T N Nf κ i = 1 := by
  have hα : ∀ α : Fin 4, γE 3 α α * γE 3 α α = 1 := fun α => by fin_cases α <;> simp [γE]
  unfold osSignVec; split_ifs <;> simp [hα]

/-- Flavor-diagonal block lifting a single-flavor positive-half matrix to `Fin (multiPosCard ...)`. -/
def diagFlavorBlock (Nf : ℕ) (M : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ) :
    Matrix (Fin (multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf)) ℂ :=
  Matrix.of fun i j =>
    if (multiPosEquiv Lx Ly Lz T N Nf i).1 = (multiPosEquiv Lx Ly Lz T N Nf j).1 then
      M (multiPosEquiv Lx Ly Lz T N Nf i).2 (multiPosEquiv Lx Ly Lz T N Nf j).2
    else 0

lemma diagFlavorBlock_one (Nf : ℕ) :
    diagFlavorBlock (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) Nf 1 = 1 := by
  set e := multiPosEquiv Lx Ly Lz T N Nf
  ext i j; simp only [diagFlavorBlock, Matrix.of_apply, Matrix.one_apply]
  change (if (e i).1 = (e j).1 then (if (e i).2 = (e j).2 then (1 : ℂ) else 0) else 0) = if i = j then 1 else 0
  by_cases hf : (e i).1 = (e j).1
  · rw [if_pos hf]; by_cases hp : (e i).2 = (e j).2
    · rw [if_pos hp, if_pos (e.injective (Prod.ext hf hp))]
    · rw [if_neg hp, if_neg fun h => hp (congrArg (fun z => (e z).2) h)]
  · rw [if_neg hf, if_neg fun h => hf (congrArg (fun z => (e z).1) h)]

lemma diagFlavorBlock_conjTranspose (Nf : ℕ)
    (M : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ) :
    (diagFlavorBlock Nf M)ᴴ = diagFlavorBlock Nf Mᴴ := by
  set e := multiPosEquiv Lx Ly Lz T N Nf
  ext i j; simp only [Matrix.conjTranspose_apply, diagFlavorBlock, Matrix.of_apply]
  change star (if (e j).1 = (e i).1 then M (e j).2 (e i).2 else 0) = if (e i).1 = (e j).1 then star (M (e j).2 (e i).2) else 0
  by_cases hf : (e i).1 = (e j).1
  · rw [if_pos hf, if_pos hf.symm]
  · rw [if_neg hf, if_neg (Ne.symm hf), star_zero]

lemma diagFlavorBlock_mul (Nf : ℕ)
    (X Y : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ) :
    diagFlavorBlock Nf X * diagFlavorBlock Nf Y = diagFlavorBlock Nf (X * Y) := by
  set e := multiPosEquiv Lx Ly Lz T N Nf
  ext i j; simp only [Matrix.mul_apply, diagFlavorBlock, Matrix.of_apply]
  let g : MultiPosIdx Lx Ly Lz T N Nf → ℂ := fun p =>
    (if (e i).1 = p.1 then X (e i).2 p.2 else 0) * (if p.1 = (e j).1 then Y p.2 (e j).2 else 0)
  change ∑ k, g (e k) = if (e i).1 = (e j).1 then ∑ p, X (e i).2 p * Y p (e j).2 else 0
  rw [Equiv.sum_comp e g, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (e i).1 (Finset.mem_univ _)
    (fun f _ hf => Finset.sum_eq_zero fun _ _ => by simp [g, Ne.symm hf])]
  by_cases hf : (e i).1 = (e j).1 <;> simp [g, hf]

/-- `N_f`-flavor slab Wilson Dirac Grassmann action (`embedL` = negative time, `embedR` = positive time). -/
def slabWilsonAction (Nf : ℕ) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (κ : ℝ) :
    Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf) :=
  let e := multiPosEquiv Lx Ly Lz T N Nf
  let D := (wilsonDirac U κ).submatrix fermionHalfSplit fermionHalfSplit
  ∑ i : Fin (multiPosCard Lx Ly Lz T N Nf), ∑ j : Fin (multiPosCard Lx Ly Lz T N Nf),
    if (e i).1 = (e j).1 then
      D (.inr (e i).2) (.inr (e j).2) • (embedL (psiBar i) * embedL (psi j)) +
      D (.inr (e i).2) (.inl (e j).2) • (embedL (psiBar i) * embedR (psi j)) +
      D (.inl (e i).2) (.inr (e j).2) • (embedR (psiBar i) * embedL (psi j)) +
      D (.inl (e i).2) (.inl (e j).2) • (embedR (psiBar i) * embedR (psi j))
    else 0

def multiPosDirac (Nf : ℕ) (u : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    Matrix (Fin (multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf)) ℂ :=
  diagFlavorBlock Nf (posWilsonDirac u κ)

def multiPosGauge (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) :
    Matrix (Fin (multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf)) ℂ :=
  diagFlavorBlock Nf (posGaugeOp k)

lemma multiPosGauge_unit (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) :
    multiPosGauge Nf k * (multiPosGauge Nf k)ᴴ = 1 ∧ (multiPosGauge Nf k)ᴴ * multiPosGauge Nf k = 1 :=
  ⟨by rw [multiPosGauge, diagFlavorBlock_conjTranspose, diagFlavorBlock_mul, (posGaugeOp_unit k).1, diagFlavorBlock_one],
   by rw [multiPosGauge, diagFlavorBlock_conjTranspose, diagFlavorBlock_mul, (posGaugeOp_unit k).2, diagFlavorBlock_one]⟩

def halfGaugeAutom (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) :
    Grassmann (2 * multiPosCard Lx Ly Lz T N Nf) →ₐ[ℂ] Grassmann (2 * multiPosCard Lx Ly Lz T N Nf) :=
  linChangeVar (unitaryPairMat (multiPosGauge Nf k))

lemma halfGaugeAutom_psiBar (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) :
    halfGaugeAutom Nf k (psiBar i) = ∑ j, (multiPosGauge Nf k)ᴴ j i • psiBar j := by
  unfold halfGaugeAutom linChangeVar psiBar; rw [evalOdd_gen, ← Equiv.sum_comp (pairSplitEquiv _), Fintype.sum_sum_type]
  have h0 : (∑ j, unitaryPairMat (multiPosGauge Nf k) (psiBarIdx i) (pairSplitEquiv _ (.inr j)) • gen (pairSplitEquiv _ (.inr j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [pairSplitEquiv, unitaryPairMat, psiBarIdx, psiIdx]
  rw [h0, add_zero]; exact Finset.sum_congr rfl fun j _ => by simp [pairSplitEquiv, unitaryPairMat, psiBarIdx]

lemma halfGaugeAutom_psi (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) :
    halfGaugeAutom Nf k (psi i) = ∑ j, multiPosGauge Nf k i j • psi j := by
  unfold halfGaugeAutom linChangeVar psi; rw [evalOdd_gen, ← Equiv.sum_comp (pairSplitEquiv _), Fintype.sum_sum_type]
  have h0 : (∑ j, unitaryPairMat (multiPosGauge Nf k) (psiIdx i) (pairSplitEquiv _ (.inl j)) • gen (pairSplitEquiv _ (.inl j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [pairSplitEquiv, unitaryPairMat, psiBarIdx, psiIdx]
  rw [h0, zero_add]; exact Finset.sum_congr rfl fun j _ => by
    simp [pairSplitEquiv, unitaryPairMat, psiIdx, show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]

lemma thetaSign_halfGaugeAutom (Nf : ℕ) (k : CrossConfigSUN4D N Lx Ly Lz T) (κ : ℝ)
    (a : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)) :
    thetaSign (osSignVec Lx Ly Lz T N Nf κ) (halfGaugeAutom Nf k a) =
      halfGaugeAutom Nf k (thetaSign (osSignVec Lx Ly Lz T N Nf κ) a) := by
  have hdiag : ∀ i j, multiPosGauge Nf k i j ≠ 0 → osSignVec Lx Ly Lz T N Nf κ i = osSignVec Lx Ly Lz T N Nf κ j := fun i j hne => by
    simp only [multiPosGauge, diagFlavorBlock, Matrix.of_apply, posGaugeOp] at hne
    split_ifs at hne with h1 h2; · unfold osSignVec; rw [h2.2]
    all_goals exact absurd rfl hne
  have hgen : ∀ r : Fin (2 * multiPosCard Lx Ly Lz T N Nf),
      thetaSign (osSignVec Lx Ly Lz T N Nf κ) (halfGaugeAutom Nf k (gen r)) =
        halfGaugeAutom Nf k (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (gen r)) := fun r => by
    let i : Fin (multiPosCard Lx Ly Lz T N Nf) := ⟨r.1 / 2, by omega⟩
    by_cases he : r.1 % 2 = 0
    · rw [show r = psiBarIdx i by ext; simp [psiBarIdx, i]; omega]
      change thetaSign _ (halfGaugeAutom Nf k (psiBar i)) = halfGaugeAutom Nf k (thetaSign _ (psiBar i))
      rw [halfGaugeAutom_psiBar, thetaSign_sum, thetaSign_psiBar, map_smul, halfGaugeAutom_psi, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [thetaSign_smul, thetaSign_psiBar, smul_smul, smul_smul, Matrix.conjTranspose_apply, star_star]
      by_cases h0 : multiPosGauge Nf k i j = 0; · simp [h0]
      · congr 1; rw [hdiag i j h0, mul_comm]
    · rw [show r = psiIdx i by ext; simp [psiIdx, i]; omega]
      change thetaSign _ (halfGaugeAutom Nf k (psi i)) = halfGaugeAutom Nf k (thetaSign _ (psi i))
      rw [halfGaugeAutom_psi, thetaSign_sum, thetaSign_psi, map_smul, halfGaugeAutom_psiBar, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [thetaSign_smul, thetaSign_psi, smul_smul, smul_smul, Matrix.conjTranspose_apply]
      by_cases h0 : multiPosGauge Nf k i j = 0; · simp [h0]
      · congr 1; rw [hdiag i j h0, mul_comm]
  conv_lhs => rw [eq_sum_monomial a]
  conv_rhs => rw [eq_sum_monomial a]
  simp only [map_sum, map_smul, thetaSign_sum, thetaSign_smul]
  refine Finset.sum_congr rfl fun S _ => ?_; congr 1; rw [← list_prod_gen_sort]
  induction (S.sort (· ≤ ·)) with
  | nil => simp [thetaSign_one]
  | cons r t ih => simp only [List.map_cons, List.prod_cons, map_mul, thetaSign_mul, ih, hgen r]

def slabGaugeAutom (Nf : ℕ) (g h : CrossConfigSUN4D N Lx Ly Lz T) :
    Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf) →ₐ[ℂ]
      Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf) :=
  let m := multiPosCard Lx Ly Lz T N Nf
  let v : Fin (2 * m + 2 * m) → Grassmann (2 * m + 2 * m) := fun r =>
    if hr : r.1 < 2 * m then embedL (n := 2 * m) (halfGaugeAutom Nf g (gen ⟨r.1, hr⟩))
    else embedR (m := 2 * m) (halfGaugeAutom Nf h (gen ⟨r.1 - 2 * m, by omega⟩))
  have hv_odd : ∀ r, IsOdd (v r) := fun r => by
    dsimp only [v]; split_ifs with hr
    · refine embedL_isOdd ?_; unfold halfGaugeAutom linChangeVar; rw [evalOdd_gen]; exact IsOdd.sum fun c _ => (isOdd_gen c).smul _
    · refine embedR_isOdd ?_; unfold halfGaugeAutom linChangeVar; rw [evalOdd_gen]; exact IsOdd.sum fun c _ => (isOdd_gen c).smul _
  evalOdd v (fun r => (hv_odd r).mul_self_eq_zero) (fun r s => (hv_odd r).mul_comm_neg (hv_odd s))

private lemma grassmann_algHom_ext_gen {n p : ℕ} (f g : Grassmann n →ₐ[ℂ] Grassmann p)
    (hgen : ∀ r, f (gen r) = g (gen r)) (a : Grassmann n) : f a = g a := by
  conv_lhs => rw [eq_sum_monomial a]
  conv_rhs => rw [eq_sum_monomial a]
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun S _ => ?_; congr 1; rw [← list_prod_gen_sort]
  induction (S.sort (· ≤ ·)) with
  | nil => simp
  | cons r t ih => simp only [List.map_cons, List.prod_cons, map_mul, ih, hgen r]

lemma slabGaugeAutom_embedL (Nf : ℕ) (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (a : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)) :
    slabGaugeAutom Nf g h (embedL a) = embedL (halfGaugeAutom Nf g a) :=
  grassmann_algHom_ext_gen ((slabGaugeAutom Nf g h).comp embedL) (embedL.comp (halfGaugeAutom Nf g))
    (fun r => by simp [slabGaugeAutom, embedL_gen, evalOdd_gen, r.2]) a

lemma slabGaugeAutom_embedR (Nf : ℕ) (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (a : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)) :
    slabGaugeAutom Nf g h (embedR a) = embedR (halfGaugeAutom Nf h a) :=
  grassmann_algHom_ext_gen ((slabGaugeAutom Nf g h).comp embedR) (embedR.comp (halfGaugeAutom Nf h))
    (fun r => by simp [slabGaugeAutom, embedR_gen, evalOdd_gen]) a

lemma berezinInt_slabGaugeAutom (Nf : ℕ) (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (a : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf)) :
    berezinInt (slabGaugeAutom Nf g h a) = berezinInt a := by
  let m := multiPosCard Lx Ly Lz T N Nf
  have hhalf1 : ∀ k : CrossConfigSUN4D N Lx Ly Lz T,
      halfGaugeAutom Nf k (monomial (Finset.univ : Finset (Fin (2 * m)))) = monomial Finset.univ := fun k => by
    unfold halfGaugeAutom linChangeVar
    rw [evalOdd_monomial_univ, finProd_linear_gen, unitaryPairMat_det _ (multiPosGauge_unit Nf k).1, one_smul]
  have htop : slabGaugeAutom Nf g h (monomial (Finset.univ : Finset (Fin (2 * m + 2 * m)))) = monomial Finset.univ := by
    have huniv : monomial (Finset.univ : Finset (Fin (2 * m + 2 * m))) =
        embedL (n := 2 * m) (monomial Finset.univ) * embedR (m := 2 * m) (monomial Finset.univ) := by
      have h1 := berezinInt_embedL_mul_embedR (monomial (Finset.univ : Finset (Fin (2 * m)))) (monomial (Finset.univ : Finset (Fin (2 * m))))
      ext U; by_cases hU : U = Finset.univ
      · subst hU; simpa [berezinInt_apply] using h1.symm
      · rw [monomial_apply, if_neg hU, embedL_monomial, embedR_monomial, monomial_mul_monomial]
        split_ifs with hd
        · have hu : Finset.univ.map (Fin.castAddEmb (2 * m)) ∪ Finset.univ.map (Fin.natAddEmb (2 * m)) = Finset.univ := by
            ext z; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
            by_cases hz : z.1 < 2 * m
            · exact Or.inl ⟨⟨z.1, hz⟩, by ext; simp⟩
            · exact Or.inr ⟨⟨z.1 - 2 * m, by omega⟩, by ext; simp; omega⟩
          simp [hu, hU]
        · rfl
    rw [huniv, map_mul, slabGaugeAutom_embedL, slabGaugeAutom_embedR, hhalf1 g, hhalf1 h]
  conv_lhs => rw [eq_sum_monomial a]
  rw [map_sum, map_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_smul, map_smul, htop, berezinInt_monomial_univ, smul_eq_mul, mul_one]; rfl
  · intro S _ hS; rw [map_smul, map_smul, ← list_prod_gen_sort]
    have hlt : S.card < 2 * m + 2 * m := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
    have h1 : ∀ r : Fin (2 * m + 2 * m), HasMaxDeg 1 (slabGaugeAutom Nf g h (gen r)) := fun r => by
      dsimp only [slabGaugeAutom]; rw [evalOdd_gen]; split_ifs with hr
      · unfold halfGaugeAutom linChangeVar; rw [evalOdd_gen, map_sum]
        exact HasMaxDeg.sum fun c _ => by rw [map_smul, embedL_gen]; exact (hasMaxDeg_gen _).smul _
      · unfold halfGaugeAutom linChangeVar; rw [evalOdd_gen, map_sum]
        exact HasMaxDeg.sum fun c _ => by rw [map_smul, embedR_gen]; exact (hasMaxDeg_gen _).smul _
    have hmap : slabGaugeAutom Nf g h ((S.sort (· ≤ ·)).map gen).prod =
        ((S.sort (· ≤ ·)).map fun r => slabGaugeAutom Nf g h (gen r)).prod := by
      induction (S.sort (· ≤ ·)) with
      | nil => simp
      | cons r t ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]
    have hmd_raw := hasMaxDeg_list_prod ((S.sort (· ≤ ·)).map fun r => slabGaugeAutom Nf g h (gen r))
      fun x hx => by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; exact h1 r
    have hmd : HasMaxDeg S.card (slabGaugeAutom Nf g h ((S.sort (· ≤ ·)).map gen).prod) := by
      rw [hmap]; simpa [List.length_map, Finset.length_sort] using hmd_raw
    rw [berezinInt_eq_zero_of_hasMaxDeg hmd hlt, smul_zero]
  · intro h; simp at h

def bdryDstPos (b : BdryIdx Lx Ly Lz T N) : PosSite4D Lx Ly Lz T :=
  ⟨linkDst4D b.1.1, by rcases b.1 with ⟨⟨μ, ⟨v, hv⟩⟩, ⟨hμ, ht⟩⟩; dsimp only at hμ ht; subst hμ; simp [linkDst4D, step4D_apply_self, ht]⟩

/-- Boundary odd crossing generators `a_r` on `Grassmann (2 * m)`. -/
def crossOddGen (Nf : ℕ) :
    Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N)) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf) :=
  let eb := (Fintype.equivFin (Fin Nf × BdryIdx Lx Ly Lz T N)).symm
  let eM := multiPosEquiv Lx Ly Lz T N Nf
  fun r =>
    if hr : r.1 < Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N) then
      let fb := eb ⟨r.1, hr⟩; psiBar (eM.symm (fb.1, (bdryDstPos fb.2, fb.2.2.1.castAdd 2, fb.2.2.2)))
    else
      let fb := eb ⟨r.1 - Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N), by omega⟩
      psi (eM.symm (fb.1, (bdryDstPos fb.2, fb.2.2.1.addNat 2, fb.2.2.2)))

lemma crossOddGen_isOdd (Nf : ℕ) (r : Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))) :
    IsOdd (crossOddGen (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) (N := N) Nf r) := by
  unfold crossOddGen; split_ifs <;> [exact isOdd_psiBar _; exact isOdd_psi _]

private lemma slabGaugeAutom_bilinear (Nf : ℕ) (g h k₁ k₂ : CrossConfigSUN4D N Lx Ly Lz T)
    (A : Matrix (Fin (multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf)) ℂ)
    (E₁ E₂ : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf) →ₐ[ℂ]
      Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf))
    (hE₁ : ∀ i, slabGaugeAutom Nf g h (E₁ (psiBar i)) = E₁ (halfGaugeAutom Nf k₁ (psiBar i)))
    (hE₂ : ∀ j, slabGaugeAutom Nf g h (E₂ (psi j)) = E₂ (halfGaugeAutom Nf k₂ (psi j))) :
    slabGaugeAutom Nf g h (∑ i, ∑ j, A i j • (E₁ (psiBar i) * E₂ (psi j))) =
      ∑ i, ∑ j, ((multiPosGauge Nf k₁)ᴴ * A * multiPosGauge Nf k₂) i j • (E₁ (psiBar i) * E₂ (psi j)) := by
  simp_rw [map_sum, map_smul, map_mul, hE₁, hE₂, halfGaugeAutom_psiBar, halfGaugeAutom_psi, map_sum,
    map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  have hswap : ∀ (F : Fin (multiPosCard Lx Ly Lz T N Nf) → Fin (multiPosCard Lx Ly Lz T N Nf) →
      Fin (multiPosCard Lx Ly Lz T N Nf) → Fin (multiPosCard Lx Ly Lz T N Nf) →
      Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf)),
      (∑ i, ∑ j, ∑ i', ∑ j', F i j i' j') = ∑ i', ∑ j', ∑ i, ∑ j, F i j i' j' := fun F => by
    trans ∑ i, ∑ i', ∑ j, ∑ j', F i j i' j'
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ => ?_
      trans ∑ i, ∑ j', ∑ j, F i j i' j'
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 1; ring

private lemma bdryInj_cross_decouple (f : Fin 2 → Fin 4) (g h : CrossConfigSUN4D N Lx Ly Lz T) :
    (posGaugeOp (fun e => (g e)⁻¹))ᴴ * (bdryInj f * ((crossGaugeMat g)ᴴ * crossGaugeMat h) * (bdryInj f)ᴴ) *
      posGaugeOp (fun e => (h e)⁻¹) = bdryInj f * (bdryInj f)ᴴ := by
  have hg : (posGaugeOp (fun e => (g e)⁻¹))ᴴ = posGaugeOp g := by rw [← posGaugeOp_inv]; simp
  have hh : posGaugeOp (fun e => (h e)⁻¹) = (posGaugeOp h)ᴴ := posGaugeOp_inv h
  have hJH : (bdryInj (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) f)ᴴ * (posGaugeOp h)ᴴ =
      (crossGaugeMat h)ᴴ * (bdryInj f)ᴴ := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (bdryInj_intertwine f h)
  rw [hg, hh, Matrix.mul_assoc (posGaugeOp g), Matrix.mul_assoc (bdryInj f), Matrix.mul_assoc (bdryInj f),
    Matrix.mul_assoc ((crossGaugeMat g)ᴴ), ← Matrix.mul_assoc (posGaugeOp g) (bdryInj f),
    bdryInj_intertwine f g, Matrix.mul_assoc (bdryInj f),
    Matrix.mul_assoc ((crossGaugeMat g)ᴴ), Matrix.mul_assoc (crossGaugeMat h),
    ← Matrix.mul_assoc (crossGaugeMat g) (crossGaugeMat g)ᴴ, (crossGaugeMat_unit g).1, Matrix.one_mul,
    hJH, ← Matrix.mul_assoc (crossGaugeMat h) (crossGaugeMat h)ᴴ, (crossGaugeMat_unit h).1, Matrix.one_mul]

private lemma gamma3PosOp_conj_apply (M : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ)
    (p q : PosFermionIdx Lx Ly Lz T N) :
    ((gamma3PosOp * Mᴴ * gamma3PosOp : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ) p q) =
      γE 3 p.2.1 p.2.1 * Mᴴ p q * γE 3 q.2.1 q.2.1 := by
  have hdiag3 : ∀ α β : Fin 4, γE 3 α β = if α = β then γE 3 α α else 0 := fun α β => by fin_cases α <;> fin_cases β <;> simp [γE]
  rcases p with ⟨x, α, a⟩; rcases q with ⟨y, β, b⟩
  simp only [Matrix.mul_apply, gamma3PosOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun _ _ hz => by simp [hz]),
    Finset.sum_eq_single_of_mem β (Finset.mem_univ _) (fun γ _ hγ => by simp [hdiag3 γ β, hγ]),
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun _ _ hc => by simp [hc])]
  simp only [and_self, ↓reduceIte]; congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun _ _ hz => by simp [Ne.symm hz]),
    Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [hdiag3 α γ, Ne.symm hγ]),
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun _ _ hc => by simp [Ne.symm hc])]; simp

private lemma sum_diagFlavorBlock_bdryInj (Nf : ℕ) (f : Fin 2 → Fin 4) (s0 : ℂ)
    (Fterm : Fin (multiPosCard Lx Ly Lz T N Nf) → Fin (multiPosCard Lx Ly Lz T N Nf) →
      Grassmann (2 * multiPosCard Lx Ly Lz T N Nf + 2 * multiPosCard Lx Ly Lz T N Nf)) :
    (∑ i, ∑ j, diagFlavorBlock Nf (s0 • (bdryInj f * (bdryInj f)ᴴ)) i j • Fterm i j) =
      s0 • ∑ fb : Fin Nf × BdryIdx Lx Ly Lz T N,
        let i0 := (multiPosEquiv Lx Ly Lz T N Nf).symm (fb.1, (bdryDstPos fb.2, f fb.2.2.1, fb.2.2.2))
        Fterm i0 i0 := by
  set eM := multiPosEquiv Lx Ly Lz T N Nf
  rw [Finset.smul_sum]; symm
  have hterm : ∀ fb : Fin Nf × BdryIdx Lx Ly Lz T N,
      s0 • Fterm (eM.symm (fb.1, (bdryDstPos fb.2, f fb.2.2.1, fb.2.2.2))) (eM.symm (fb.1, (bdryDstPos fb.2, f fb.2.2.1, fb.2.2.2))) =
      ∑ i, ∑ j, (if (eM i).1 = fb.1 ∧ (eM j).1 = fb.1 then
        s0 * (bdryInj f (eM i).2 fb.2 * star (bdryInj f (eM j).2 fb.2)) else 0) • Fterm i j := fun fb => by
    let i0 := eM.symm (fb.1, (bdryDstPos fb.2, f fb.2.2.1, fb.2.2.2))
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _) (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      by_cases h1 : (eM i).1 = fb.1 ∧ (eM j).1 = fb.1
      · rw [if_pos h1]
        have hbi : bdryInj f (eM i).2 fb.2 = 0 := by
          simp only [bdryInj]; rw [if_neg]; intro h2
          apply hi; apply eM.injective; rw [Equiv.apply_symm_apply]
          exact Prod.ext h1.1 (Prod.ext (Subtype.ext h2.1) (Prod.ext h2.2.1 h2.2.2))
        simp [hbi]
      · simp [h1]),
      Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _) (fun j _ hj => by
      by_cases h1 : (eM i0).1 = fb.1 ∧ (eM j).1 = fb.1
      · rw [if_pos h1]
        have hbj : bdryInj f (eM j).2 fb.2 = 0 := by
          simp only [bdryInj]; rw [if_neg]; intro h2
          apply hj; apply eM.injective; rw [Equiv.apply_symm_apply]
          exact Prod.ext h1.2 (Prod.ext (Subtype.ext h2.1) (Prod.ext h2.2.1 h2.2.2))
        simp [hbj]
      · simp [h1])]
    simp [i0, bdryInj, bdryDstPos]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (eM i).1 (Finset.mem_univ _)
    (fun _ _ hfl => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hfl])]
  congr 1; simp only [diagFlavorBlock, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
  by_cases hf : (eM i).1 = (eM j).1
  · rw [if_pos hf]; exact Finset.sum_congr rfl fun b _ => by simp [hf, eM]
  · rw [if_neg hf]; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hf]

/-- Exact temporal-gauge decoupling & Osterwalder–Seiler canonical form of `-slabWilsonAction`. -/
theorem slabGaugeAutom_neg_slabWilsonAction (Nf : ℕ) (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (wM wP : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    let uC : CrossConfigSUN4D N Lx Ly Lz T := fun e => (g e)⁻¹ * h e
    let uP := gaugePosW (fun e => (h e)⁻¹) wP
    let uM := gaugePosW (fun e => (g e)⁻¹) wM
    let m := multiPosCard Lx Ly Lz T N Nf
    slabGaugeAutom Nf (fun e => (g e)⁻¹) (fun e => (h e)⁻¹)
        (-slabWilsonAction Nf (mergeConfigSUN4D uC uP uM) κ) =
      embedL (n := 2 * m) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (-fermionAction (multiPosDirac Nf wM κ))) +
      embedR (m := 2 * m) (-fermionAction (multiPosDirac Nf wP κ)) +
      ((2 * |κ| : ℝ) : ℂ) • ∑ r,
        embedL (n := 2 * m) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (crossOddGen Nf r)) *
          embedR (m := 2 * m) (crossOddGen Nf r) := by
  intro uC uP uM m
  set eM := multiPosEquiv Lx Ly Lz T N Nf; set s := osSignVec Lx Ly Lz T N Nf κ
  set gI : CrossConfigSUN4D N Lx Ly Lz T := fun e => (g e)⁻¹
  set hI : CrossConfigSUN4D N Lx Ly Lz T := fun e => (h e)⁻¹
  have hDsplit : slabWilsonAction Nf (mergeConfigSUN4D uC uP uM) κ =
      (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf (gamma3PosOp * (posWilsonDirac uM κ)ᴴ * gamma3PosOp) i j • (embedL (psiBar i) * embedL (psi j))) +
      (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf ((-(2 * κ : ℂ)) • (bdryInjMinus * crossGaugeMat uC * bdryInjMinusᴴ)) i j • (embedL (psiBar i) * embedR (psi j))) +
      (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf ((-(2 * κ : ℂ)) • (bdryInjPlus * (crossGaugeMat uC)ᴴ * bdryInjPlusᴴ)) i j • (embedR (psiBar i) * embedL (psi j))) +
      (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf (posWilsonDirac uP κ) i j • (embedR (psiBar i) * embedR (psi j))) := by
    unfold slabWilsonAction
    simp_rw [wilsonDirac_merge_fromBlocks uC uP uM κ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, diagFlavorBlock, Matrix.of_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hDsplit, map_neg, map_add, map_add, map_add,
    slabGaugeAutom_bilinear Nf gI hI gI gI _ embedL embedL (fun _ => slabGaugeAutom_embedL Nf gI hI _) (fun _ => slabGaugeAutom_embedL Nf gI hI _),
    slabGaugeAutom_bilinear Nf gI hI gI hI _ embedL embedR (fun _ => slabGaugeAutom_embedL Nf gI hI _) (fun _ => slabGaugeAutom_embedR Nf gI hI _),
    slabGaugeAutom_bilinear Nf gI hI hI gI _ embedR embedL (fun _ => slabGaugeAutom_embedR Nf gI hI _) (fun _ => slabGaugeAutom_embedL Nf gI hI _),
    slabGaugeAutom_bilinear Nf gI hI hI hI _ embedR embedR (fun _ => slabGaugeAutom_embedR Nf gI hI _) (fun _ => slabGaugeAutom_embedR Nf gI hI _)]
  simp_rw [multiPosGauge, diagFlavorBlock_conjTranspose, diagFlavorBlock_mul]
  have hg_comm : posGaugeOp gI * gamma3PosOp = gamma3PosOp * posGaugeOp gI := by
    ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.mul_apply, posGaugeOp, gamma3PosOp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun _ _ hz => by simp [Ne.symm hz]),
      Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun _ _ hγ => by simp [Ne.symm hγ]),
      Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun _ _ hz => by simp [hz]),
      Finset.sum_eq_single_of_mem β (Finset.mem_univ _) (fun _ _ hγ => by simp [hγ])]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun _ _ hc => by simp [hc]),
        Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun _ _ hc => by simp [Ne.symm hc])]; simp [mul_comm]
    · simp [hxy]
  have hMM : (posGaugeOp gI)ᴴ * (gamma3PosOp * (posWilsonDirac uM κ)ᴴ * gamma3PosOp) * posGaugeOp gI =
      gamma3PosOp * (posWilsonDirac wM κ)ᴴ * gamma3PosOp := by
    rw [show uM = gaugePosW gI wM from rfl, posWilsonDirac_gauge_covariant, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hg3H : (gamma3PosOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))ᴴ = gamma3PosOp := by
      ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.conjTranspose_apply, gamma3PosOp]
      by_cases h : y = x ∧ b = a; · rcases h with ⟨rfl, rfl⟩; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (γE_conjTranspose 3) α) β
      · simp [h, show ¬ (x = y ∧ a = b) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩]
    have h1 : (posGaugeOp gI)ᴴ * gamma3PosOp = gamma3PosOp * (posGaugeOp gI)ᴴ := by
      simpa [Matrix.conjTranspose_mul, hg3H] using (congrArg Matrix.conjTranspose hg_comm).symm
    calc _ = ((posGaugeOp gI)ᴴ * gamma3PosOp) * (posGaugeOp gI * (posWilsonDirac wM κ)ᴴ * (posGaugeOp gI)ᴴ) * (gamma3PosOp * posGaugeOp gI) := by simp only [Matrix.mul_assoc]
      _ = gamma3PosOp * ((posGaugeOp gI)ᴴ * posGaugeOp gI) * (posWilsonDirac wM κ)ᴴ * ((posGaugeOp gI)ᴴ * posGaugeOp gI) * gamma3PosOp := by
          rw [h1, ← hg_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [(posGaugeOp_unit gI).2, Matrix.mul_one, Matrix.mul_one]
  have hPP : (posGaugeOp hI)ᴴ * posWilsonDirac uP κ * posGaugeOp hI = posWilsonDirac wP κ := by
    rw [show uP = gaugePosW hI wP from rfl, posWilsonDirac_gauge_covariant]
    calc _ = ((posGaugeOp hI)ᴴ * posGaugeOp hI) * posWilsonDirac wP κ * ((posGaugeOp hI)ᴴ * posGaugeOp hI) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [(posGaugeOp_unit hI).2, Matrix.one_mul, Matrix.mul_one]
  have huC_mat : crossGaugeMat uC = (crossGaugeMat g)ᴴ * crossGaugeMat h := by
    change crossGaugeMat (fun e => (g e)⁻¹ * h e) = _; rw [crossGaugeMat_mul, crossGaugeMat_inv]
  have hMP : (posGaugeOp gI)ᴴ * ((-(2 * κ : ℂ)) • (bdryInjMinus * crossGaugeMat uC * bdryInjMinusᴴ)) * posGaugeOp hI =
      (-(2 * κ : ℂ)) • (bdryInjMinus * bdryInjMinusᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, huC_mat]; exact congrArg ((-(2 * κ : ℂ)) • ·) (bdryInj_cross_decouple (fun σ => σ.addNat 2) g h)
  have hPM : (posGaugeOp hI)ᴴ * ((-(2 * κ : ℂ)) • (bdryInjPlus * (crossGaugeMat uC)ᴴ * bdryInjPlusᴴ)) * posGaugeOp gI =
      (-(2 * κ : ℂ)) • (bdryInjPlus * bdryInjPlusᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, huC_mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact congrArg ((-(2 * κ : ℂ)) • ·) (bdryInj_cross_decouple (fun σ => σ.castAdd 2) h g)
  rw [hMM, hPP, hMP, hPM]
  have hT1 : (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf (gamma3PosOp * (posWilsonDirac wM κ)ᴴ * gamma3PosOp) i j • (embedL (psiBar i) * embedL (psi j))) =
      embedL (n := 2 * m) (thetaSign s (fermionAction (multiPosDirac Nf wM κ))) := by
    rw [thetaSign_fermionAction, fermionAction, map_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [map_smul, map_mul]; congr 1
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [diagFlavorBlock, Matrix.of_apply, Matrix.conjTranspose_apply, multiPosDirac]
      change (if (eM i).1 = (eM j).1 then ((gamma3PosOp * (posWilsonDirac wM κ)ᴴ * gamma3PosOp : Matrix _ _ ℂ) (eM i).2 (eM j).2) else 0) =
        s i * star (if (eM j).1 = (eM i).1 then posWilsonDirac wM κ (eM j).2 (eM i).2 else 0) * s j
      rw [gamma3PosOp_conj_apply]
      by_cases hf : (eM i).1 = (eM j).1
      · rw [if_pos hf, if_pos hf.symm]; simp only [Matrix.conjTranspose_apply, s, osSignVec]; split_ifs <;> ring
      · rw [if_neg hf, if_neg (Ne.symm hf)]; simp
  have hT4 : (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf (posWilsonDirac wP κ) i j • (embedR (psiBar i) * embedR (psi j))) =
      embedR (m := 2 * m) (fermionAction (multiPosDirac Nf wP κ)) := by
    rw [fermionAction, map_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, map_mul]; rfl
  have hCross : -((∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf ((-(2 * κ : ℂ)) • (bdryInjMinus * bdryInjMinusᴴ)) i j • (embedL (psiBar i) * embedR (psi j))) +
      (∑ i : Fin m, ∑ j : Fin m, diagFlavorBlock Nf ((-(2 * κ : ℂ)) • (bdryInjPlus * bdryInjPlusᴴ)) i j • (embedR (psiBar i) * embedL (psi j)))) =
      ((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r) := by
    set nb := Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N)
    let eb := (Fintype.equivFin (Fin Nf × BdryIdx Lx Ly Lz T N)).symm
    let σb : (Fin nb ⊕ Fin nb) ≃ Fin (2 * nb) :=
      { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + nb, by omega⟩)
        invFun := fun r => if hr : r.1 < nb then .inl ⟨r.1, hr⟩ else .inr ⟨r.1 - nb, by omega⟩
        left_inv := fun x => by
          rcases x with i | i
          · simp [i.2]
          · simp [show ¬ i.1 + nb < nb by omega]
        right_inv := fun r => by
          dsimp; split_ifs with hr
          · ext; simp
          · ext; simp; omega }
    rw [← Equiv.sum_comp σb, Fintype.sum_sum_type, smul_add]
    conv_rhs => rw [add_comm]
    have hκsign : ∀ b : Bool, ((2 * |κ| : ℝ) : ℂ) * (if 0 ≤ κ then (if b then -1 else 1) else (if b then 1 else -1)) =
        if b then -(2 * (κ : ℂ)) else 2 * (κ : ℂ) := fun b => by
      by_cases hκ0 : 0 ≤ κ <;> cases b <;> simp [abs_of_nonneg, abs_of_neg, hκ0, not_le.mp]
    rw [neg_add, sum_diagFlavorBlock_bdryInj Nf (fun σ => σ.addNat 2) (-(2 * κ : ℂ)),
      sum_diagFlavorBlock_bdryInj Nf (fun σ => σ.castAdd 2) (-(2 * κ : ℂ))]
    congr 1
    · rw [← neg_smul, neg_neg, Finset.smul_sum, Finset.smul_sum, ← Equiv.sum_comp eb]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcg : crossOddGen Nf (σb (.inr i)) = psi (eM.symm ((eb i).1, (bdryDstPos (eb i).2, (eb i).2.2.1.addNat 2, (eb i).2.2.2))) := by
        unfold crossOddGen; rw [dif_neg (show ¬ (σb (.inr i)).1 < nb by simp [σb])]
        have hidx : (⟨(σb (.inr i)).1 - Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N), by omega⟩ : Fin nb) = i := by
          ext; simp [σb, nb]
        simp only [hidx, eb, eM]
      rw [hcg, thetaSign_psi, map_smul, smul_mul_assoc, smul_smul]; congr 1
      have hγ : γE 3 ((eb i).2.2.1.addNat 2) ((eb i).2.2.1.addNat 2) = -1 := by
        generalize (eb i).2.2.1 = σ; fin_cases σ <;> simp [γE]
      have hsval : s (eM.symm ((eb i).1, (bdryDstPos (eb i).2, (eb i).2.2.1.addNat 2, (eb i).2.2.2))) =
          if 0 ≤ κ then 1 else -1 := by simp [s, osSignVec, eM, hγ]
      rw [hsval]; simpa using (hκsign false).symm
    · rw [← neg_smul, neg_neg, Finset.smul_sum, Finset.smul_sum, ← Equiv.sum_comp eb]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcg : crossOddGen Nf (σb (.inl i)) = psiBar (eM.symm ((eb i).1, (bdryDstPos (eb i).2, (eb i).2.2.1.castAdd 2, (eb i).2.2.2))) := by
        unfold crossOddGen; rw [dif_pos (show (σb (.inl i)).1 < nb by simp [σb])]
        simp [eb, σb, eM]
      rw [hcg, thetaSign_psiBar, map_smul, smul_mul_assoc, smul_smul]
      rw [(embedL_isOdd (isOdd_psi _)).mul_comm_neg (embedR_isOdd (isOdd_psiBar _)), smul_neg, ← neg_smul]; congr 1
      have hγ : γE 3 ((eb i).2.2.1.castAdd 2) ((eb i).2.2.1.castAdd 2) = 1 := by
        generalize (eb i).2.2.1 = σ; fin_cases σ <;> simp [γE]
      have hsval : s (eM.symm ((eb i).1, (bdryDstPos (eb i).2, (eb i).2.2.1.castAdd 2, (eb i).2.2.2))) =
          if 0 ≤ κ then -1 else 1 := by simp [s, osSignVec, eM, hγ]
      rw [hsval]; have h1 := hκsign true; simp only [↓reduceIte] at h1; rw [h1, neg_neg]
  rw [hT1, hT4, thetaSign_neg, map_neg, map_neg, ← hCross]; abel

end SlabGrassmannAction

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
