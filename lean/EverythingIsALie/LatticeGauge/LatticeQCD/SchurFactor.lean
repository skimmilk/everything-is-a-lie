/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.SpatialAndDetKernel

/-!
# Osterwalder–Seiler Half-Space `P_±(3)` Block Decomposition & Schur-Complement Factorization

Establishes the exact half-space block decomposition and determinant factorization of the 4D gauged
Wilson Dirac operator on the symmetric 4D slab `symL4 Lx Ly Lz T`:

1. **Half-Space Block Decomposition (`wilsonDirac_merge_fromBlocks`):**
   Under `fermionHalfSplit : PosFermionIdx ⊕ PosFermionIdx ≃ FermionIdx`,
   `D_W(merge uC uP uM, κ) = [[A(uP), -2κ J_+ U_Cᴴ J_+ᴴ], [-2κ J_- U_C J_-ᴴ, Γ₃ A(uM)ᴴ Γ₃]]`.
2. **Osterwalder–Seiler (1978) Schur-Complement Factorization (`wilsonDirac_det_schur_factorization`):**
   For all `|κ| < 1/8` and all `(uC, uP, uM)`:
   `det D_W(merge uC uP uM, κ) = det A(uP) * star (det A(uM)) * det (1 + 4κ² U_Cᴴ W(uM)ᴴ U_C W(uP))`,
   where `W(u, κ) = J_-ᴴ A(u, κ)⁻¹ J_+` is the boundary-slice chiral propagator on `BdryIdx`.
3. **Reflection-Symmetric Determinant Positivity (`wilsonDirac_det_reflect_symm_factor`):**
   For temporal-gauge reflection-symmetric configurations `uC = 1, uM = uP` and `|κ| < 1/8`:
   `det D_W(merge 1 uP uP, κ) = |det A(uP)|² * det (1 + (2κ W(uP))ᴴ (2κ W(uP))) > 0`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open scoped BigOperators Matrix

noncomputable section
section OSHalfSpace
variable {N Lx Ly Lz T : ℕ}

/-! ### 1. Symmetric Slab Reflection Helpers & Half-Space Definitions -/

theorem site_t_le_sym (v : Site4D (symL4 Lx Ly Lz T)) : (v 3).1 ≤ 2 * T + 1 := by
  have h : (v 3).1 < 2 * T + 2 := (v 3).2; omega
theorem refSite_3_sym (v : Site4D (symL4 Lx Ly Lz T)) : (reflectSite4D v 3).1 = 2 * T + 1 - (v 3).1 := by
  unfold reflectSite4D; rw [Function.update_self]
theorem refSite_ne_sym (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (h : μ ≠ 3) : reflectSite4D v μ = v μ :=
  Function.update_of_ne h _ v
private lemma refEdge_3_sym (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) :
    (reflectTimeEdge4D v ht 3).1 = 2 * T - (v 3).1 := by unfold reflectTimeEdge4D; rw [Function.update_self]
private lemma refEdge_ne_sym (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) {μ : Fin 4} (h : μ ≠ 3) :
    reflectTimeEdge4D v ht μ = v μ := Function.update_of_ne h _ v
private lemma refEdge_lt_sym (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) :
    (reflectTimeEdge4D v ht 3).1 < symL4 Lx Ly Lz T 3 := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; rw [refEdge_3_sym]; show 2 * T - (v 3).1 < 2 * T + 1; omega
private lemma refSite_step_ne_sym (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL4 Lx Ly Lz T μ) :
    reflectSite4D (step4D v μ hμ) = step4D (reflectSite4D v) μ (by simpa [refSite_ne_sym, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [refSite_3_sym, step4D_apply_ne _ _ hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [refSite_ne_sym, step4D_apply_self, h3]
    · simp [refSite_ne_sym, step4D_apply_ne _ _ hρ, h3]
private lemma refSite_eq_step_time_sym (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) :
    reflectSite4D (step4D v 3 ht) = reflectTimeEdge4D v ht := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [refSite_3_sym, step4D_apply_self, refEdge_3_sym]; omega
  · simp [step4D_apply_ne _ _ h3, refSite_ne_sym, refEdge_ne_sym, h3]

private lemma refLink_three {v : Site4D (symL4 Lx Ly Lz T)} {ht : (v 3).1 < symL4 Lx Ly Lz T 3} :
    reflectLink4D (⟨3, ⟨v, ht⟩⟩ : SU2Link4D (symL4 Lx Ly Lz T)) =
      ⟨3, ⟨reflectTimeEdge4D v ht, refEdge_lt_sym v ht⟩⟩ := rfl
private lemma refLink_spatial {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL4 Lx Ly Lz T)}
    {hμ : (v μ).1 < symL4 Lx Ly Lz T μ} :
    reflectLink4D (⟨μ, ⟨v, hμ⟩⟩ : SU2Link4D (symL4 Lx Ly Lz T)) =
      ⟨μ, ⟨reflectSite4D v, by simpa [refSite_ne_sym, h3] using hμ⟩⟩ :=
  match μ, h3, hμ with | 0, _, _ => rfl | 1, _, _ => rfl | 2, _, _ => rfl | 3, h, _ => absurd rfl h

theorem reflectLink4D_fst_sym (e : SU2Link4D (symL4 Lx Ly Lz T)) : (reflectLink4D e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLink_three]
  · rw [refLink_spatial h3]
theorem isPosLink_ref_sym (e : SU2Link4D (symL4 Lx Ly Lz T)) : isPosLink4D (reflectLink4D e) ↔ isNegLink4D e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; have ht : (v 3).1 < 2 * T + 1 := hμ; rw [refLink_three]
    simp only [isPosLink4D, isNegLink4D, refEdge_3_sym, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := site_t_le_sym v; rw [refLink_spatial h3]
    simp only [isPosLink4D, isNegLink4D, refSite_3_sym, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
theorem isNegLink_ref_sym (e : SU2Link4D (symL4 Lx Ly Lz T)) : isNegLink4D (reflectLink4D e) ↔ isPosLink4D e := by
  have h := isPosLink_ref_sym (reflectLink4D e); rw [reflectLink4D_invol] at h; exact h.symm
theorem isCrossLink_ref_sym {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isCrossLink4D e) : reflectLink4D e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases h with ⟨h3, ht⟩; dsimp only at h3 ht; subst h3
  rw [refLink_three]; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [refEdge_3_sym]; omega
  · simp [refEdge_ne_sym, hρ]
theorem isNegOfNot_sym {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : ¬ isCrossLink4D e) (hp : ¬ isPosLink4D e) : isNegLink4D e := by
  by_cases h3 : e.1 = 3 <;> [right; left] <;> refine ⟨h3, by omega⟩

theorem merge_cross_sym (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : isCrossLink4D e) : mergeConfigSUN4D uC uP uM e = uC ⟨e, hc⟩ := by
  rw [mergeConfigSUN4D, dif_pos hc]
theorem merge_pos_sym (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    {e : SU2Link4D (symL4 Lx Ly Lz T)} (hp : isPosLink4D e) : mergeConfigSUN4D uC uP uM e = uP ⟨e, hp⟩ := by
  rw [mergeConfigSUN4D, dif_neg (fun ⟨_, ht⟩ => by omega), dif_pos hp]
theorem merge_neg_sym (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    {e : SU2Link4D (symL4 Lx Ly Lz T)} (hn : isNegLink4D e) :
    mergeConfigSUN4D uC uP uM e = if e.1 = 3 then (uM ⟨reflectLink4D e, (isPosLink_ref_sym e).mpr hn⟩)⁻¹ else uM ⟨reflectLink4D e, (isPosLink_ref_sym e).mpr hn⟩ := by
  rw [mergeConfigSUN4D, dif_neg (fun ⟨h3, ht⟩ => by rcases hn with ⟨hne, _⟩ | ⟨_, hlt⟩; exact hne h3; omega),
    dif_neg (fun hp => by rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega)]
  rfl
theorem reflect_merge_sym (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) :
    reflectConfigSUN4D (mergeConfigSUN4D uC uP uM) = mergeConfigSUN4D (fun e => (uC e)⁻¹) uM uP := by
  funext e; change (if e.1 = 3 then (mergeConfigSUN4D uC uP uM (reflectLink4D e))⁻¹ else mergeConfigSUN4D uC uP uM (reflectLink4D e)) = _
  by_cases hc : isCrossLink4D e
  · rw [isCrossLink_ref_sym hc, merge_cross_sym _ _ _ hc, merge_cross_sym _ _ _ hc, if_pos hc.1]
  · by_cases hp : isPosLink4D e
    · have hn := (isNegLink_ref_sym e).mpr hp
      rw [merge_neg_sym _ _ _ hn, merge_pos_sym _ _ _ hp, reflectLink4D_fst_sym,
        show (⟨reflectLink4D (reflectLink4D e), (isPosLink_ref_sym _).mpr hn⟩ : PosLink4D _ _ _ _) = ⟨e, hp⟩ from Subtype.ext (reflectLink4D_invol e)]
      split_ifs <;> simp
    · have hn := isNegOfNot_sym hc hp; rw [merge_pos_sym _ _ _ ((isPosLink_ref_sym e).mpr hn), merge_neg_sym _ _ _ hn]

/-- Positive-time sites `t ≥ T + 1`, positive-half fermion indices, and boundary-slice chiral indices. -/
abbrev PosSite4D (Lx Ly Lz T : ℕ) := {x : Site4D (symL4 Lx Ly Lz T) // T + 1 ≤ (x 3).1}
abbrev PosFermionIdx (Lx Ly Lz T N : ℕ) := PosSite4D Lx Ly Lz T × Fin 4 × Fin N
abbrev BdryIdx (Lx Ly Lz T N : ℕ) := CrossLink4D Lx Ly Lz T × Fin 2 × Fin N

instance instFintype_detMinorIdx_bdry : Fintype (DetMinorIdx (BdryIdx Lx Ly Lz T N)) := by
  classical exact inferInstance

def posEmbed (p : PosFermionIdx Lx Ly Lz T N) : FermionIdx (symL4 Lx Ly Lz T) N := (p.1.1, p.2.1, p.2.2)

/-- Equivalence splitting `FermionIdx (symL4 Lx Ly Lz T) N` into positive-time (`t ≥ T+1`) and
reflected negative-time (`t ≤ T`) halves. -/
def fermionHalfSplit : (PosFermionIdx Lx Ly Lz T N ⊕ PosFermionIdx Lx Ly Lz T N) ≃ FermionIdx (symL4 Lx Ly Lz T) N where
  toFun | .inl ⟨x, α, a⟩ => (x.1, α, a) | .inr ⟨x, α, a⟩ => (reflectSite4D x.1, α, a)
  invFun | (x, α, a) => if h : T + 1 ≤ (x 3).1 then .inl ⟨⟨x, h⟩, α, a⟩
      else .inr ⟨⟨reflectSite4D x, by have := site_t_le_sym x; rw [refSite_3_sym]; omega⟩, α, a⟩
  left_inv
    | .inl ⟨⟨x, hx⟩, α, a⟩ => by dsimp only; rw [dif_pos hx]
    | .inr ⟨⟨x, hx⟩, α, a⟩ => by
        have hlt : ¬ T + 1 ≤ (reflectSite4D x 3).1 := by have := site_t_le_sym x; rw [refSite_3_sym]; omega
        dsimp only; rw [dif_neg hlt]; congr 1; exact Prod.ext (Subtype.ext (reflectSite4D_invol x)) rfl
  right_inv := fun ⟨x, α, a⟩ => by
    dsimp only; by_cases h : T + 1 ≤ (x 3).1
    · rw [dif_pos h]
    · rw [dif_neg h]; exact Prod.ext (reflectSite4D_invol x) rfl

private lemma fermionHalfSplit_inl (p : PosFermionIdx Lx Ly Lz T N) : fermionHalfSplit (.inl p) = (p.1.1, p.2.1, p.2.2) := rfl
private lemma fermionHalfSplit_inr (p : PosFermionIdx Lx Ly Lz T N) : fermionHalfSplit (.inr p) = (reflectSite4D p.1.1, p.2.1, p.2.2) := rfl

/-- Positive-half Wilson Dirac block `A(uP, κ)` supported strictly on `t ≥ T + 1`. -/
def posWilsonDirac (uP : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ :=
  (wilsonDirac (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)) κ).submatrix posEmbed posEmbed

def gamma3PosOp : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ :=
  fun ⟨x, α, a⟩ ⟨y, β, b⟩ => if x = y ∧ a = b then γE 3 α β else 0
def bdryInj (f : Fin 2 → Fin 4) : Matrix (PosFermionIdx Lx Ly Lz T N) (BdryIdx Lx Ly Lz T N) ℂ :=
  fun ⟨x, α, a⟩ ⟨e, σ, b⟩ => if x.1 = linkDst4D e.1 ∧ α = f σ ∧ a = b then 1 else 0
abbrev bdryInjPlus : Matrix (PosFermionIdx Lx Ly Lz T N) (BdryIdx Lx Ly Lz T N) ℂ := bdryInj (fun σ => σ.castAdd 2)
abbrev bdryInjMinus : Matrix (PosFermionIdx Lx Ly Lz T N) (BdryIdx Lx Ly Lz T N) ℂ := bdryInj (fun σ => σ.addNat 2)

/-- Diagonal crossing-link color matrix `U_C` and boundary-slice chiral propagator `W(uP, κ)`. -/
def crossGaugeMat (uC : CrossConfigSUN4D N Lx Ly Lz T) :
    Matrix (BdryIdx Lx Ly Lz T N) (BdryIdx Lx Ly Lz T N) ℂ :=
  fun ⟨e₁, σ₁, a⟩ ⟨e₂, σ₂, b⟩ => if e₁ = e₂ ∧ σ₁ = σ₂ then (uC e₁).1 a b else 0
def bdryPropOp (uP : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    Matrix (BdryIdx Lx Ly Lz T N) (BdryIdx Lx Ly Lz T N) ℂ :=
  bdryInjMinusᴴ * (posWilsonDirac uP κ)⁻¹ * bdryInjPlus

theorem posWilsonDirac_isUnit (uP : PosConfigSUN4D N Lx Ly Lz T) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    IsUnit (posWilsonDirac uP κ) := by
  set U0 := mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)
  have hdet : (posWilsonDirac uP κ).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : EuclideanSpace ℂ (FermionIdx (symL4 Lx Ly Lz T) N) :=
      WithLp.toLp 2 (fun i => if h : T + 1 ≤ (i.1 3).1 then v (⟨i.1, h⟩, i.2.1, i.2.2) else 0)
    have hR0 : ∀ q : PosFermionIdx Lx Ly Lz T N, w.ofLp (fermionHalfSplit (.inr q)) = 0 := fun ⟨⟨x, hx⟩, _, _⟩ => by
      have hlt : ¬ T + 1 ≤ (reflectSite4D x 3).1 := by have := site_t_le_sym x; rw [refSite_3_sym]; omega
      simp [w, fermionHalfSplit_inr, hlt]
    have hL0 : ∀ q : PosFermionIdx Lx Ly Lz T N, w.ofLp (fermionHalfSplit (.inl q)) = v q := fun ⟨⟨x, hx⟩, _, _⟩ => by
      simp [w, fermionHalfSplit_inl, hx]
    have hw_sq : ‖w‖ ^ 2 = ∑ p : PosFermionIdx Lx Ly Lz T N, ‖v p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp fermionHalfSplit, Fintype.sum_sum_type]; simp [hL0, hR0]
    have hw_ne : w ≠ 0 := fun h0' => by
      have : ∑ p : PosFermionIdx Lx Ly Lz T N, ‖v p‖ ^ 2 = 0 := by rw [← hw_sq, h0']; simp
      exact hv0 (funext fun p => norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp this p (Finset.mem_univ p))))
    have hHw_ge : ‖w‖ ^ 2 ≤ ‖((κ : ℂ) • matOp (wilsonHopping U0)) w‖ ^ 2 := by
      rw [hw_sq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp fermionHalfSplit, Fintype.sum_sum_type]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      refine Finset.sum_congr rfl fun p _ => ?_; congr 1
      have hp : (posWilsonDirac uP κ *ᵥ v) p = 0 := congrFun hvker p
      have hmv : (posWilsonDirac uP κ *ᵥ v) p = v p - (κ : ℂ) * (wilsonHopping U0 *ᵥ w.ofLp) (posEmbed p) := by
        simp only [posWilsonDirac, wilsonDirac, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
          · simp
          · intro q _ hq; simp [show posEmbed p ≠ posEmbed q from fun h => hq (by
              rcases p with ⟨⟨x, hx⟩, α, a⟩; rcases q with ⟨⟨y, hy⟩, β, b⟩; simp [posEmbed] at h
              rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
        · rw [← Equiv.sum_comp fermionHalfSplit, Fintype.sum_sum_type]
          have hRsum : (∑ q : PosFermionIdx Lx Ly Lz T N, wilsonHopping U0 (posEmbed p) (fermionHalfSplit (.inr q)) * w.ofLp (fermionHalfSplit (.inr q))) = 0 :=
            Finset.sum_eq_zero fun q _ => by rw [hR0 q, mul_zero]
          rw [hRsum, add_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [hL0 q]; simp only [fermionHalfSplit_inl, posEmbed, U0]; ring
      rw [hmv, sub_eq_zero] at hp
      simpa [matOp_apply, fermionHalfSplit_inl, posEmbed] using congrArg norm hp
    have hnorm : ‖w‖ ≤ (8 * |κ|) * ‖w‖ :=
      (by nlinarith [norm_nonneg w, norm_nonneg (((κ : ℂ) • matOp (wilsonHopping U0)) w)] :
        ‖w‖ ≤ ‖((κ : ℂ) • matOp (wilsonHopping U0)) w‖).trans <|
      (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (kappa_wilsonHopping_opNorm_le U0 κ) (norm_nonneg w))
    nlinarith [norm_pos_iff.mpr hw_ne]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-! ### 2. Half-Space Block Decomposition of `D_W(merge uC uP uM, κ)` -/

private lemma gamma3PosOp_sq : gamma3PosOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) * gamma3PosOp = 1 := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.mul_apply, gamma3PosOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz])]
  trans ∑ γ : Fin 4, if x = y ∧ a = b then γE 3 α γ * γE 3 γ β else 0
  · refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]; simp
  · split_ifs with hxy
    · rcases hxy with ⟨rfl, rfl⟩; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (γE_sq 3) α) β
    · simp only [Finset.sum_const_zero, Matrix.one_apply]; rw [if_neg]; intro h
      exact hxy ⟨congrArg Prod.fst h, congrArg (fun p => p.2.2) h⟩

private lemma gamma3PosOp_conjTranspose :
    (gamma3PosOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))ᴴ = gamma3PosOp := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.conjTranspose_apply, gamma3PosOp]
  by_cases h : y = x ∧ b = a
  · rcases h with ⟨rfl, rfl⟩; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (γE_conjTranspose 3) α) β
  · simp [h, show ¬ (x = y ∧ a = b) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩]

private lemma gamma3PosOp_mul_bdryInj (f : Fin 2 → Fin 4) (s : ℂ)
    (hs : ∀ (α : Fin 4) (σ : Fin 2), γE 3 α (f σ) = if α = f σ then s else 0) :
    gamma3PosOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) * bdryInj f = s • bdryInj f := by
  ext ⟨x, α, a⟩ ⟨e, σ, b⟩; simp only [Matrix.mul_apply, Matrix.smul_apply, gamma3PosOp, bdryInj, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
    Finset.sum_eq_single_of_mem (f σ) (Finset.mem_univ _) (fun γ _ hγ => by simp [hγ]),
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]
  by_cases hx : x.1 = linkDst4D e.1 <;> by_cases hab : a = b <;> simp [hx, hab, hs]

private lemma gamma3PosOp_conj_apply (M : Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ)
    (x y : PosSite4D Lx Ly Lz T) (α β : Fin 4) (a b : Fin N) :
    ((gamma3PosOp * M * gamma3PosOp : Matrix (PosFermionIdx Lx Ly Lz T N) _ ℂ)) (x, α, a) (y, β, b) =
      γE 3 α α * M (x, α, a) (y, β, b) * γE 3 β β := by
  have hdiag : ∀ γ δ : Fin 4, γ ≠ δ → γE 3 γ δ = 0 := by intro γ δ h; fin_cases γ <;> fin_cases δ <;> simp_all [γE]
  simp only [Matrix.mul_apply, gamma3PosOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun z _ hz => by simp [hz]),
    Finset.sum_eq_single_of_mem β (Finset.mem_univ _) (fun γ _ hγ => by simp [hdiag γ β hγ]),
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun c _ hc => by simp [hc])]
  simp only [and_self, ↓reduceIte]; congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
    Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [hdiag α γ hγ.symm]),
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]; simp

private lemma bdryInj_conj_diag_apply (f : Fin 2 → Fin 4) (hf : Function.Injective f)
    (M : CrossLink4D Lx Ly Lz T → Matrix (Fin N) (Fin N) ℂ)
    (x y : PosSite4D Lx Ly Lz T) (α β : Fin 4) (a b : Fin N) :
    ((bdryInj f * (Matrix.of fun (p q : BdryIdx Lx Ly Lz T N) => if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.1 p.2.2 q.2.2 else 0) *
      (bdryInj f)ᴴ : Matrix (PosFermionIdx Lx Ly Lz T N) _ ℂ)) (x, α, a) (y, β, b) =
    if hxy : x.1 = y.1 ∧ (x.1 3).1 = T + 1 then
      (if (∃ σ : Fin 2, α = f σ) ∧ α = β then (1 : ℂ) else 0) *
        M ⟨mkLink4D (reflectSite4D x.1) 3 (by show (reflectSite4D x.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega),
          ⟨rfl, by simp only [mkLink4D, refSite_3_sym]; omega⟩⟩ a b else 0 := by
  have hdst_inj : ∀ {e₁ e₂ : CrossLink4D Lx Ly Lz T}, linkDst4D e₁.1 = linkDst4D e₂.1 → e₁ = e₂ := by
    intro ⟨⟨μ₁, ⟨v₁, h₁⟩⟩, ⟨hμ1, ht1⟩⟩ ⟨⟨μ₂, ⟨v₂, h₂⟩⟩, ⟨hμ2, ht2⟩⟩ heq
    dsimp only at hμ1 ht1 hμ2 ht2; subst hμ1; subst hμ2
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; exact Fin.ext (by omega)
    · simpa [linkDst4D, step4D_apply_ne _ _ hρ] using congrFun heq ρ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, bdryInj, Fintype.sum_prod_type]
  by_cases hxy : x.1 = y.1 ∧ (x.1 3).1 = T + 1
  · rcases hxy with ⟨hxe, hxt⟩
    let e0 : CrossLink4D Lx Ly Lz T := ⟨mkLink4D (reflectSite4D x.1) 3
      (by show (reflectSite4D x.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega), ⟨rfl, by simp only [mkLink4D, refSite_3_sym]; omega⟩⟩
    have hdst0 : linkDst4D e0.1 = x.1 := by
      funext ρ; by_cases hρ : ρ = 3
      · subst hρ; apply Fin.ext; simp [e0, mkLink4D, linkDst4D, step4D_apply_self, refSite_3_sym]; omega
      · simp [e0, mkLink4D, linkDst4D, step4D_apply_ne _ _ hρ, refSite_ne_sym _ hρ]
    rw [dif_pos ⟨hxe, hxt⟩, Finset.sum_eq_single_of_mem e0 (Finset.mem_univ _)
      (fun e _ he => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [show y.1 ≠ linkDst4D e.1 from fun h => he (hdst_inj ((h.symm.trans hxe.symm).trans hdst0.symm))])]
    by_cases hβ : ∃ σ₂ : Fin 2, β = f σ₂
    · rcases hβ with ⟨σ₂, rfl⟩
      rw [Finset.sum_eq_single_of_mem σ₂ (Finset.mem_univ _) (fun σ _ hσ => Finset.sum_eq_zero fun _ _ => by simp [show f σ₂ ≠ f σ from fun h => hσ (hf h.symm)]),
        Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]
      simp only [← hxe, hdst0, and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single_of_mem e0 (Finset.mem_univ _) (fun e _ he => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [he]),
        Finset.sum_eq_single_of_mem σ₂ (Finset.mem_univ _) (fun σ _ hσ => Finset.sum_eq_zero fun _ _ => by simp [hσ]),
        Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]
      by_cases hα : α = f σ₂
      · subst hα; simp [e0, hdst0]
      · simp [hα]
    · rw [if_neg (fun ⟨hα, hαβ⟩ => hβ (hαβ ▸ hα)), zero_mul]
      exact Finset.sum_eq_zero fun σ₂ _ => Finset.sum_eq_zero fun _ _ => by simp [show β ≠ f σ₂ from fun h => hβ ⟨σ₂, h⟩]
  · rw [dif_neg hxy]
    have h0 : ∀ e : CrossLink4D Lx Ly Lz T, ¬ (x.1 = linkDst4D e.1 ∧ y.1 = linkDst4D e.1) := fun e ⟨hx, hy⟩ =>
      hxy ⟨hx.trans hy.symm, by rw [hx]; rcases e with ⟨⟨μ, ⟨v, h⟩⟩, ⟨hμ, ht⟩⟩; dsimp at hμ ht; subst hμ; simp [linkDst4D, step4D_apply_self, ht]⟩
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun σ₂ _ => Finset.sum_eq_zero fun c₂ _ => ?_
    by_cases hye : y.1 = linkDst4D e.1
    · rw [Finset.sum_eq_zero fun e₁ _ => by
        by_cases hee : e₁ = e
        · subst hee; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [show x.1 ≠ linkDst4D e₁.1 from fun hx => h0 e₁ ⟨hx, hye⟩]
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hee], zero_mul]
    · simp [hye]

private lemma neg_step_time_iff (x y : PosSite4D Lx Ly Lz T) (h : (reflectSite4D x.1 3).1 < symL4 Lx Ly Lz T 3)
    (h' : (y.1 3).1 < symL4 Lx Ly Lz T 3) :
    reflectSite4D y.1 = step4D (reflectSite4D x.1) 3 h ↔ x.1 = step4D y.1 3 h' := by
  constructor <;> intro heq <;> funext ρ <;> by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; have h3 := congrArg (fun z : Site4D _ => (z 3).1) heq
    simp only [step4D_apply_self, refSite_3_sym] at h3 ⊢; have := site_t_le_sym x.1; have := site_t_le_sym y.1; omega
  · simpa [step4D_apply_ne _ _ hρ, refSite_ne_sym _ hρ] using (congrFun heq ρ).symm
  · subst hρ; apply Fin.ext; have h3 := congrArg (fun z : Site4D _ => (z 3).1) heq
    simp only [step4D_apply_self, refSite_3_sym] at h3 ⊢; have := site_t_le_sym x.1; have := site_t_le_sym y.1; omega
  · simpa [step4D_apply_ne _ _ hρ, refSite_ne_sym _ hρ] using (congrFun heq ρ).symm

private lemma neg_merge_time_eq (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    (x y : PosSite4D Lx Ly Lz T) (h : (reflectSite4D x.1 3).1 < symL4 Lx Ly Lz T 3)
    (h' : (y.1 3).1 < symL4 Lx Ly Lz T 3) (hxy : x.1 = step4D y.1 3 h') :
    mergeConfigSUN4D uC uP uM (mkLink4D (reflectSite4D x.1) 3 h) =
      (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1) (mkLink4D y.1 3 h'))⁻¹ := by
  have hn : isNegLink4D (mkLink4D (reflectSite4D x.1) 3 h) := Or.inr ⟨rfl, by
    have := x.2; have := y.2; have := site_t_le_sym x.1; have h3 := congrArg (fun z : Site4D _ => (z 3).1) hxy
    simp only [step4D_apply_self] at h3; simp only [mkLink4D, refSite_3_sym]; omega⟩
  have hp : isPosLink4D (mkLink4D y.1 3 h') := y.2
  have href : reflectLink4D (mkLink4D (reflectSite4D x.1) 3 h) = mkLink4D y.1 3 h' := by
    rw [mkLink4D, refLink_three]; refine mkLink4D_congr ?_ 3 _ _
    have h2 := refSite_eq_step_time_sym (reflectSite4D x.1) h
    rw [← (neg_step_time_iff x y h h').mpr hxy, reflectSite4D_invol] at h2; exact h2.symm
  rw [merge_neg_sym _ _ _ hn, merge_pos_sym _ _ _ hp]; simp only [mkLink4D, ↓reduceIte]
  exact congrArg Inv.inv (congrArg uM (Subtype.ext href))

private lemma neg_merge_spatial_eq (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    (x : PosSite4D Lx Ly Lz T) {μ : Fin 4} (hμ3 : μ ≠ 3) (h : (x.1 μ).1 < symL4 Lx Ly Lz T μ)
    (hr : (reflectSite4D x.1 μ).1 < symL4 Lx Ly Lz T μ) :
    mergeConfigSUN4D uC uP uM (mkLink4D (reflectSite4D x.1) μ hr) =
      mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1) (mkLink4D x.1 μ h) := by
  have hn : isNegLink4D (mkLink4D (reflectSite4D x.1) μ hr) :=
    Or.inl ⟨hμ3, by have := x.2; have := site_t_le_sym x.1; simp only [mkLink4D, refSite_3_sym]; omega⟩
  have hp : isPosLink4D (mkLink4D x.1 μ h) := x.2
  have href : reflectLink4D (mkLink4D (reflectSite4D x.1) μ hr) = mkLink4D x.1 μ h := by
    rw [mkLink4D, refLink_spatial hμ3]; exact mkLink4D_congr (reflectSite4D_invol x.1) μ _ _
  rw [merge_neg_sym _ _ _ hn, merge_pos_sym _ _ _ hp]; simp only [mkLink4D, hμ3, ↓reduceIte]
  exact congrArg uM (Subtype.ext href)

private lemma wilsonHoppingDir_cross_spatial_zero (U : SUNConfig4D N (symL4 Lx Ly Lz T))
    (x y : PosSite4D Lx Ly Lz T) {μ : Fin 4} (hμ3 : μ ≠ 3) (α β : Fin 4) (a b : Fin N) :
    wilsonHoppingDir U μ (x.1, α, a) (reflectSite4D y.1, β, b) = 0 ∧
    wilsonHoppingDir U μ (reflectSite4D x.1, α, a) (y.1, β, b) = 0 := by
  have hne : ∀ (u v : Site4D (symL4 Lx Ly Lz T)) (h : (u μ).1 < symL4 Lx Ly Lz T μ),
      (u 3).1 ≠ (v 3).1 → v ≠ step4D u μ h := fun u v h hne heq =>
    hne (by have := congrArg (fun z : Site4D _ => (z 3).1) heq; rw [step4D_apply_ne _ _ (Ne.symm hμ3)] at this; exact this.symm)
  have hlt : ∀ z : PosSite4D Lx Ly Lz T, (reflectSite4D z.1 3).1 ≤ T := fun z => by
    have := z.2; have := site_t_le_sym z.1; rw [refSite_3_sym]; omega
  refine ⟨?_, ?_⟩ <;> simp only [wilsonHoppingDir]
  · by_cases h1 : (x.1 μ).1 < symL4 Lx Ly Lz T μ <;> by_cases h2 : (reflectSite4D y.1 μ).1 < symL4 Lx Ly Lz T μ
    · rw [dif_pos h1, dif_pos h2, if_neg (hne _ _ h1 (by have := x.2; have := hlt y; omega)),
        if_neg (hne _ _ h2 (by have := x.2; have := hlt y; omega)), add_zero]
    · rw [dif_pos h1, dif_neg h2, if_neg (hne _ _ h1 (by have := x.2; have := hlt y; omega)), add_zero]
    · rw [dif_neg h1, dif_pos h2, if_neg (hne _ _ h2 (by have := x.2; have := hlt y; omega)), add_zero]
    · rw [dif_neg h1, dif_neg h2, add_zero]
  · by_cases h1 : (reflectSite4D x.1 μ).1 < symL4 Lx Ly Lz T μ <;> by_cases h2 : (y.1 μ).1 < symL4 Lx Ly Lz T μ
    · rw [dif_pos h1, dif_pos h2, if_neg (hne _ _ h1 (by have := y.2; have := hlt x; omega)),
        if_neg (hne _ _ h2 (by have := y.2; have := hlt x; omega)), add_zero]
    · rw [dif_pos h1, dif_neg h2, if_neg (hne _ _ h1 (by have := y.2; have := hlt x; omega)), add_zero]
    · rw [dif_neg h1, dif_pos h2, if_neg (hne _ _ h2 (by have := y.2; have := hlt x; omega)), add_zero]
    · rw [dif_neg h1, dif_neg h2, add_zero]

private lemma one_add_gamma3_eq (α β : Fin 4) :
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE 3) α β =
      2 * (if (∃ σ : Fin 2, α = σ.castAdd 2) ∧ α = β then (1 : ℂ) else 0) := by
  fin_cases α <;> fin_cases β <;> simp [γE] <;> norm_num

private lemma one_sub_gamma3_eq (α β : Fin 4) :
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE 3) α β =
      2 * (if (∃ σ : Fin 2, α = σ.addNat 2) ∧ α = β then (1 : ℂ) else 0) := by
  fin_cases α <;> fin_cases β <;> simp [γE] <;> norm_num

lemma wilsonDirac_merge_fromBlocks (uC : CrossConfigSUN4D N Lx Ly Lz T)
    (uP uM : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    (wilsonDirac (mergeConfigSUN4D uC uP uM) κ).submatrix fermionHalfSplit fermionHalfSplit =
      Matrix.fromBlocks (posWilsonDirac uP κ)
        ((-(2 * κ : ℂ)) • (bdryInjPlus * (crossGaugeMat uC)ᴴ * bdryInjPlusᴴ))
        ((-(2 * κ : ℂ)) • (bdryInjMinus * crossGaugeMat uC * bdryInjMinusᴴ))
        (gamma3PosOp * (posWilsonDirac uM κ)ᴴ * gamma3PosOp) := by
  have hgamma3_conj : ∀ (μ α β : Fin 4),
      γE 3 α α * star (((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) β α) * γE 3 β β =
        (if μ = 3 then (1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ else (1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) α β ∧
      γE 3 α α * star (((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) β α) * γE 3 β β =
        (if μ = 3 then (1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ else (1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) α β := by
    intro μ α β; fin_cases μ <;> fin_cases α <;> fin_cases β <;> simp [γE]
  have hpos_ne_ref : ∀ (x y : PosSite4D Lx Ly Lz T), x.1 ≠ reflectSite4D y.1 := fun x y h => by
    have h3 := congrArg (fun z : Site4D _ => (z 3).1) h; have := x.2; have := y.2; have := site_t_le_sym y.1; rw [refSite_3_sym] at h3; omega
  have hcross_eq : ∀ (x y : PosSite4D Lx Ly Lz T) (hlt : (reflectSite4D y.1 3).1 < symL4 Lx Ly Lz T 3),
      x.1 = step4D (reflectSite4D y.1) 3 hlt ↔ x.1 = y.1 ∧ (x.1 3).1 = T + 1 := fun x y hlt => by
    constructor
    · intro hstep; have h3 := congrArg (fun z : Site4D _ => (z 3).1) hstep
      simp only [step4D_apply_self, refSite_3_sym] at h3; have := x.2; have := y.2; have := site_t_le_sym y.1
      refine ⟨funext fun ρ => ?_, by omega⟩; by_cases hρ : ρ = 3
      · subst hρ; exact Fin.ext (by omega)
      · simpa [step4D_apply_ne _ _ hρ, refSite_ne_sym _ hρ] using congrFun hstep ρ
    · rintro ⟨hxe, hxt⟩; funext ρ; by_cases hρ : ρ = 3
      · subst hρ; apply Fin.ext; simp [step4D_apply_self, refSite_3_sym, ← hxe, hxt]; omega
      · simp [step4D_apply_ne _ _ hρ, refSite_ne_sym _ hρ, hxe]
  ext p q; rcases p with ⟨x, α, a⟩ | ⟨x, α, a⟩ <;> rcases q with ⟨y, β, b⟩ | ⟨y, β, b⟩
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, posWilsonDirac, fermionHalfSplit_inl,
      posEmbed, wilsonDirac, wilsonHopping, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 2; refine Finset.sum_congr rfl fun μ _ => ?_; simp only [wilsonHoppingDir]; congr 1
    · split_ifs <;> try rfl
      rw [merge_pos_sym _ _ _ (show isPosLink4D _ from x.2), merge_pos_sym _ _ _ (show isPosLink4D _ from x.2)]
    · split_ifs <;> try rfl
      rw [merge_pos_sym _ _ _ (show isPosLink4D _ from y.2), merge_pos_sym _ _ _ (show isPosLink4D _ from y.2)]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, fermionHalfSplit_inl, fermionHalfSplit_inr,
      wilsonDirac, wilsonHopping, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (fun h => hpos_ne_ref x y (congrArg Prod.fst h)), zero_sub]
    have hM : (crossGaugeMat uC)ᴴ = Matrix.of (fun (p q : BdryIdx Lx Ly Lz T N) => if p.1 = q.1 ∧ p.2.1 = q.2.1 then (uC p.1).1ᴴ p.2.2 q.2.2 else 0) := by
      ext ⟨e₁, σ₁, c₁⟩ ⟨e₂, σ₂, c₂⟩; simp only [Matrix.conjTranspose_apply, crossGaugeMat, Matrix.of_apply]
      by_cases h : e₁ = e₂ ∧ σ₁ = σ₂; · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h, show ¬ (e₂ = e₁ ∧ σ₂ = σ₁) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩]
    rw [hM, bdryInj_conj_diag_apply (fun σ : Fin 2 => σ.castAdd 2)
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun e => (uC e).1ᴴ) x y α β a b]
    rw [Finset.sum_eq_single_of_mem (3 : Fin 4) (Finset.mem_univ _) (fun μ _ hμ3 => (wilsonHoppingDir_cross_spatial_zero _ x y hμ3 α β a b).1)]
    simp only [wilsonHoppingDir]
    have hfwd0 : (if h : (x.1 3).1 < symL4 Lx Ly Lz T 3 then if reflectSite4D y.1 = step4D x.1 3 h then
        ((1 - γE 3) α β * (mergeConfigSUN4D uC uP uM (mkLink4D x.1 3 h)).1 a b) else 0 else 0) = 0 := by
      by_cases h : (x.1 3).1 < symL4 Lx Ly Lz T 3
      · rw [dif_pos h, if_neg (fun hy => by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hy; simp [refSite_3_sym, step4D_apply_self] at h3; have := x.2; have := y.2; have := site_t_le_sym y.1; omega)]
      · rw [dif_neg h]
    have hlt_ry : (reflectSite4D y.1 3).1 < symL4 Lx Ly Lz T 3 := by
      have := y.2; have := site_t_le_sym y.1; show (reflectSite4D y.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega
    rw [hfwd0, zero_add, dif_pos hlt_ry]
    by_cases hxy : x.1 = y.1 ∧ (x.1 3).1 = T + 1
    · rw [dif_pos hxy, if_pos ((hcross_eq x y hlt_ry).mpr hxy),
        merge_cross_sym _ _ _ ⟨rfl, by simp only [mkLink4D, refSite_3_sym, ← hxy.1, hxy.2]; omega⟩,
        one_add_gamma3_eq α β]
      have heqU : (uC ⟨mkLink4D (reflectSite4D y.1) 3 hlt_ry, ⟨rfl, by simp only [mkLink4D, refSite_3_sym, ← hxy.1, hxy.2]; omega⟩⟩).1ᴴ a b =
          (uC ⟨mkLink4D (reflectSite4D x.1) 3 (by show (reflectSite4D x.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega),
            ⟨rfl, by simp only [mkLink4D, refSite_3_sym]; omega⟩⟩).1ᴴ a b :=
        congrArg (fun e => (uC e).1ᴴ a b) (Subtype.ext (mkLink4D_congr (congrArg reflectSite4D hxy.1.symm) 3 _ _))
      change -((κ : ℂ) * (_ * (uC _).1ᴴ a b)) = _; rw [heqU]; ring
    · rw [dif_neg hxy, if_neg (fun hs => hxy ((hcross_eq x y hlt_ry).mp hs))]; ring
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, fermionHalfSplit_inl, fermionHalfSplit_inr,
      wilsonDirac, wilsonHopping, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (fun h => hpos_ne_ref y x (congrArg Prod.fst h).symm), zero_sub]
    have hM : crossGaugeMat uC = Matrix.of (fun (p q : BdryIdx Lx Ly Lz T N) => if p.1 = q.1 ∧ p.2.1 = q.2.1 then (uC p.1).1 p.2.2 q.2.2 else 0) := rfl
    rw [hM, bdryInj_conj_diag_apply (fun σ : Fin 2 => σ.addNat 2)
      (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)) (fun e => (uC e).1) x y α β a b]
    rw [Finset.sum_eq_single_of_mem (3 : Fin 4) (Finset.mem_univ _) (fun μ _ hμ3 => (wilsonHoppingDir_cross_spatial_zero _ x y hμ3 α β a b).2)]
    simp only [wilsonHoppingDir]
    have hbwd0 : (if h : (y.1 3).1 < symL4 Lx Ly Lz T 3 then if reflectSite4D x.1 = step4D y.1 3 h then
        ((1 + γE 3) α β * (star (mergeConfigSUN4D uC uP uM (mkLink4D y.1 3 h)).1) a b) else 0 else 0) = 0 := by
      by_cases h : (y.1 3).1 < symL4 Lx Ly Lz T 3
      · rw [dif_pos h, if_neg (fun hx => by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hx; simp [refSite_3_sym, step4D_apply_self] at h3; have := x.2; have := y.2; have := site_t_le_sym x.1; omega)]
      · rw [dif_neg h]
    have hlt_rx : (reflectSite4D x.1 3).1 < symL4 Lx Ly Lz T 3 := by
      have := x.2; have := site_t_le_sym x.1; show (reflectSite4D x.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega
    rw [hbwd0, add_zero, dif_pos hlt_rx]
    by_cases hxy : x.1 = y.1 ∧ (x.1 3).1 = T + 1
    · rw [dif_pos hxy, if_pos ((hcross_eq y x hlt_rx).mpr ⟨hxy.1.symm, by rw [← hxy.1, hxy.2]⟩),
        merge_cross_sym _ _ _ ⟨rfl, by simp only [mkLink4D, refSite_3_sym, hxy.2]; omega⟩,
        one_sub_gamma3_eq α β]; ring
    · rw [dif_neg hxy, if_neg (fun hs => hxy (let ⟨hyx, hyt⟩ := (hcross_eq y x hlt_rx).mp hs; ⟨hyx.symm, by rw [← hyx, hyt]⟩))]; ring
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, fermionHalfSplit_inr]
    rw [gamma3PosOp_conj_apply, Matrix.conjTranspose_apply]
    simp only [posWilsonDirac, Matrix.submatrix_apply, posEmbed, wilsonDirac, wilsonHopping,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_sub, star_mul',
      star_sum, Complex.star_def, Complex.conj_ofReal]
    have hdiag1 : γE 3 α α * (starRingEnd ℂ) ((1 : Matrix (FermionIdx (symL4 Lx Ly Lz T) N) _ ℂ) (y.1, β, b) (x.1, α, a)) * γE 3 β β =
        (1 : Matrix (FermionIdx (symL4 Lx Ly Lz T) N) _ ℂ) (reflectSite4D x.1, α, a) (reflectSite4D y.1, β, b) := by
      have hsq3 : γE 3 α α * γE 3 α α = 1 := by fin_cases α <;> simp [γE]
      by_cases heq : (y.1, β, b) = (x.1, α, a)
      · rcases Prod.mk.inj heq with ⟨hyx, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [hyx]; simp only [Matrix.one_apply_eq, map_one, mul_one, hsq3]
      · have hne' : (reflectSite4D x.1, α, a) ≠ (reflectSite4D y.1, β, b) := fun h => heq (by
          rcases Prod.mk.inj h with ⟨hxy, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have := congrArg reflectSite4D hxy; simp only [reflectSite4D_invol] at this; exact Prod.ext this.symm rfl)
        rw [Matrix.one_apply_ne heq, Matrix.one_apply_ne hne']; simp
    rw [mul_sub, sub_mul, hdiag1, show γE 3 α α * ((κ : ℂ) * ∑ μ : Fin 4, (starRingEnd ℂ) (wilsonHoppingDir (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1)) μ (y.1, β, b) (x.1, α, a))) * γE 3 β β =
      (κ : ℂ) * ∑ μ : Fin 4, γE 3 α α * (starRingEnd ℂ) (wilsonHoppingDir (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1)) μ (y.1, β, b) (x.1, α, a)) * γE 3 β β by
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring]
    congr 2; refine Finset.sum_congr rfl fun μ _ => ?_; simp only [wilsonHoppingDir, map_add, mul_add, add_mul]
    have hrearr : ∀ (u v w z : ℂ), u * (v * w) * z = (u * v * z) * w := fun _ _ _ _ => by ring
    by_cases hμ3 : μ = 3
    · subst hμ3; congr 1
      · by_cases h : (reflectSite4D x.1 3).1 < symL4 Lx Ly Lz T 3 <;> by_cases h' : (y.1 3).1 < symL4 Lx Ly Lz T 3
        · rw [dif_pos h, dif_pos h']; by_cases hyx : x.1 = step4D y.1 3 h'
          · rw [if_pos ((neg_step_time_iff x y h h').mpr hyx), if_pos hyx, neg_merge_time_eq uC uP uM x y h h' hyx]
            have hg := (hgamma3_conj 3 α β).1; rw [if_pos rfl] at hg; rw [map_mul, hrearr, show (starRingEnd ℂ) _ = star _ from rfl, hg]; rfl
          · rw [if_neg (fun hxy => hyx ((neg_step_time_iff x y h h').mp hxy)), if_neg hyx]; simp
        · rw [dif_pos h, dif_neg h', if_neg (fun hxy => h' (by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hxy; simp only [refSite_3_sym, step4D_apply_self] at h3; have := site_t_le_sym x.1; have := site_t_le_sym y.1; show (y.1 3).1 < 2 * T + 1; omega))]; simp
        · rw [dif_neg h, dif_pos h', if_neg (fun hyx => h (by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hyx; simp only [step4D_apply_self] at h3; have := site_t_le_sym x.1; have := site_t_le_sym y.1; show (reflectSite4D x.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega))]; simp
        · rw [dif_neg h, dif_neg h']; simp
      · by_cases h : (reflectSite4D y.1 3).1 < symL4 Lx Ly Lz T 3 <;> by_cases h' : (x.1 3).1 < symL4 Lx Ly Lz T 3
        · rw [dif_pos h, dif_pos h']; by_cases hxy : y.1 = step4D x.1 3 h'
          · rw [if_pos ((neg_step_time_iff y x h h').mpr hxy), if_pos hxy, neg_merge_time_eq uC uP uM y x h h' hxy]
            have hg := (hgamma3_conj 3 α β).2; rw [if_pos rfl] at hg; rw [map_mul, hrearr, show (starRingEnd ℂ) _ = star _ from rfl, hg]
            change _ * (star (star (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1) (mkLink4D x.1 3 h')).1)) a b = _; rw [star_star]; simp [Matrix.star_apply]
          · rw [if_neg (fun hyx => hxy ((neg_step_time_iff y x h h').mp hyx)), if_neg hxy]; simp
        · rw [dif_pos h, dif_neg h', if_neg (fun hyx => h' (by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hyx; simp only [refSite_3_sym, step4D_apply_self] at h3; have := site_t_le_sym x.1; have := site_t_le_sym y.1; show (x.1 3).1 < 2 * T + 1; omega))]; simp
        · rw [dif_neg h, dif_pos h', if_neg (fun hxy => h (by have h3 := congrArg (fun z : Site4D _ => (z 3).1) hxy; simp only [step4D_apply_self] at h3; have := site_t_le_sym x.1; have := site_t_le_sym y.1; show (reflectSite4D y.1 3).1 < 2 * T + 1; rw [refSite_3_sym]; omega))]; simp
        · rw [dif_neg h, dif_neg h']; simp
    · rw [add_comm]; congr 1
      · by_cases h : (y.1 μ).1 < symL4 Lx Ly Lz T μ
        · have hr : (reflectSite4D y.1 μ).1 < symL4 Lx Ly Lz T μ := by simpa [refSite_ne_sym _ hμ3] using h
          rw [dif_pos hr, dif_pos h]
          by_cases hxy : x.1 = step4D y.1 μ h
          · rw [if_pos (by rw [← refSite_step_ne_sym y.1 hμ3 h]; exact congrArg reflectSite4D hxy), if_pos hxy,
              neg_merge_spatial_eq uC uP uM y hμ3 h hr]
            have hg := (hgamma3_conj μ α β).1; rw [if_neg hμ3] at hg; rw [map_mul, hrearr, show (starRingEnd ℂ) _ = star _ from rfl, hg]; rfl
          · rw [if_neg (fun hxr => hxy (by rw [← refSite_step_ne_sym y.1 hμ3 h] at hxr; have := congrArg reflectSite4D hxr; simpa using this)), if_neg hxy]; simp
        · rw [dif_neg (fun hr => h (by simpa [refSite_ne_sym _ hμ3] using hr)), dif_neg h]; simp
      · by_cases h : (x.1 μ).1 < symL4 Lx Ly Lz T μ
        · have hr : (reflectSite4D x.1 μ).1 < symL4 Lx Ly Lz T μ := by simpa [refSite_ne_sym _ hμ3] using h
          rw [dif_pos hr, dif_pos h]
          by_cases hyx : y.1 = step4D x.1 μ h
          · rw [if_pos (by rw [← refSite_step_ne_sym x.1 hμ3 h]; exact congrArg reflectSite4D hyx), if_pos hyx,
              neg_merge_spatial_eq uC uP uM x hμ3 h hr]
            have hg := (hgamma3_conj μ α β).2; rw [if_neg hμ3] at hg; rw [map_mul, hrearr, show (starRingEnd ℂ) _ = star _ from rfl, hg]; simp [Matrix.star_apply]
          · rw [if_neg (fun hyr => hyx (by rw [← refSite_step_ne_sym x.1 hμ3 h] at hyr; have := congrArg reflectSite4D hyr; simpa using this)), if_neg hyx]; simp
        · rw [dif_neg (fun hr => h (by simpa [refSite_ne_sym _ hμ3] using hr)), dif_neg h]; simp

/-! ### 3. Osterwalder–Seiler Schur Factorization & Reflection-Symmetric Positivity -/

theorem crossGaugeMat_unit (uC : CrossConfigSUN4D N Lx Ly Lz T) :
    crossGaugeMat uC * (crossGaugeMat uC)ᴴ = 1 ∧ (crossGaugeMat uC)ᴴ * crossGaugeMat uC = 1 := by
  refine ⟨?_, ?_⟩ <;> ext ⟨e₁, σ₁, a⟩ ⟨e₂, σ₂, b⟩ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, crossGaugeMat, Fintype.sum_prod_type]
  · rw [Finset.sum_eq_single_of_mem e₁ (Finset.mem_univ _) (fun e _ he => by simp [Ne.symm he]),
      Finset.sum_eq_single_of_mem σ₁ (Finset.mem_univ _) (fun σ _ hσ => by simp [Ne.symm hσ])]
    by_cases h : e₂ = e₁ ∧ σ₂ = σ₁
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (uC e₂).2.1.2 a) b
    · simp [h, show (e₁, σ₁, a) ≠ (e₂, σ₂, b) from fun h0 => h ⟨(congrArg Prod.fst h0).symm, (congrArg (fun p => p.2.1) h0).symm⟩]
  · rw [Finset.sum_eq_single_of_mem e₁ (Finset.mem_univ _) (fun e _ he => by simp [he]),
      Finset.sum_eq_single_of_mem σ₁ (Finset.mem_univ _) (fun σ _ hσ => by simp [hσ])]
    by_cases h : e₁ = e₂ ∧ σ₁ = σ₂
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (uC e₁).2.1.1 a) b
    · simp [h, show (e₁, σ₁, a) ≠ (e₂, σ₂, b) from fun h0 => h ⟨congrArg Prod.fst h0, congrArg (fun p => p.2.1) h0⟩]

theorem crossGaugeMat_mul (u₁ u₂ : CrossConfigSUN4D N Lx Ly Lz T) :
    crossGaugeMat (fun e => u₁ e * u₂ e) = crossGaugeMat u₁ * crossGaugeMat u₂ := by
  ext ⟨e₁, σ₁, a⟩ ⟨e₂, σ₂, b⟩; simp only [Matrix.mul_apply, crossGaugeMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem e₁ (Finset.mem_univ _) (fun e _ he => by simp [Ne.symm he]),
    Finset.sum_eq_single_of_mem σ₁ (Finset.mem_univ _) (fun σ _ hσ => by simp [Ne.symm hσ])]
  by_cases h : e₁ = e₂ ∧ σ₁ = σ₂; · rcases h with ⟨rfl, rfl⟩; simp [Matrix.mul_apply]
  · simp [h]

theorem crossGaugeMat_inv (u : CrossConfigSUN4D N Lx Ly Lz T) :
    crossGaugeMat (fun e => (u e)⁻¹) = (crossGaugeMat u)ᴴ := by
  ext ⟨e₁, σ₁, a⟩ ⟨e₂, σ₂, b⟩; simp only [Matrix.conjTranspose_apply, crossGaugeMat]
  by_cases h : e₁ = e₂ ∧ σ₁ = σ₂
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    change (star (u e₁).1) a b = _; exact Matrix.star_apply _ _ _
  · simp [h, show ¬ (e₂ = e₁ ∧ σ₂ = σ₁) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩]

/-- **Osterwalder–Seiler (1978) Half-Space `P_±(3)` Schur-Complement Determinant Factorization:**
For all `|κ| < 1/8` and all `(uC, uP, uM)`:
`det D_W(merge uC uP uM, κ) = det A(uP) * star (det A(uM)) * det (1 + 4κ² U_Cᴴ W(uM)ᴴ U_C W(uP))`. -/
theorem wilsonDirac_det_schur_factorization (uC : CrossConfigSUN4D N Lx Ly Lz T)
    (uP uM : PosConfigSUN4D N Lx Ly Lz T) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (wilsonDirac (mergeConfigSUN4D uC uP uM) κ).det =
      (posWilsonDirac uP κ).det * star (posWilsonDirac uM κ).det *
        (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • ((crossGaugeMat uC)ᴴ * (bdryPropOp uM κ)ᴴ * crossGaugeMat uC * bdryPropOp uP κ)).det := by
  have hJpG : (bdryInjPlus (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))ᴴ * gamma3PosOp = bdryInjPlusᴴ := by
    have h := congrArg Matrix.conjTranspose (gamma3PosOp_mul_bdryInj (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)
      (fun σ => σ.castAdd 2) 1 (fun α σ => by fin_cases α <;> fin_cases σ <;> simp [γE]))
    simpa [Matrix.conjTranspose_mul, gamma3PosOp_conjTranspose] using h
  have hJmG : gamma3PosOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) * bdryInjMinus = -bdryInjMinus := by
    simpa using gamma3PosOp_mul_bdryInj (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)
      (fun σ => σ.addNat 2) (-1) (fun α σ => by fin_cases α <;> fin_cases σ <;> simp [γE])
  rw [← Matrix.det_submatrix_equiv_self fermionHalfSplit, wilsonDirac_merge_fromBlocks]
  exact det_schur_block_generic gamma3PosOp (posWilsonDirac uP κ) (posWilsonDirac uM κ)
    bdryInjPlus bdryInjMinus (crossGaugeMat uC) κ gamma3PosOp_sq hJpG hJmG
    ((Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit uP hκ))
    ((Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit uM hκ)) (crossGaugeMat_unit uC).2

/-- **Reflection-Symmetric Determinant Factorization & Strict Positivity (`uC = 1, uM = uP`):**
For all `|κ| < 1/8` and every `uP`, `det D_W(merge 1 uP uP, κ) = |det A(uP)|² * det (1 + (2κ W)ᴴ (2κ W)) > 0`. -/
theorem wilsonDirac_det_reflect_symm_factor (uP : PosConfigSUN4D N Lx Ly Lz T) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (wilsonDirac (mergeConfigSUN4D (fun _ => 1) uP uP) κ).det =
      ((‖(posWilsonDirac uP κ).det‖ ^ 2 : ℝ) : ℂ) *
        (1 + ((2 * κ : ℂ) • bdryPropOp uP κ)ᴴ * ((2 * κ : ℂ) • bdryPropOp uP κ)).det ∧
    0 < (wilsonDirac (mergeConfigSUN4D (fun _ => 1) uP uP) κ).det.re := by
  have hU1 : crossGaugeMat (fun _ : CrossLink4D Lx Ly Lz T => (1 : CompactSU N)) = 1 := by
    ext ⟨e₁, σ₁, a⟩ ⟨e₂, σ₂, b⟩; simp only [crossGaugeMat, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : e₁ = e₂ <;> by_cases h2 : σ₁ = σ₂ <;> by_cases h3 : a = b <;> simp [h1, h2, h3]
  have h2k : star (2 * (κ : ℂ)) = 2 * (κ : ℂ) := by
    rw [show (2 * (κ : ℂ)) = ((2 * κ : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
  have hf := wilsonDirac_det_schur_factorization (fun _ => 1) uP uP hκ
  rw [hU1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow] at hf
  have hscale : ((4 * κ ^ 2 : ℝ) : ℂ) • ((bdryPropOp uP κ)ᴴ * bdryPropOp uP κ) =
      ((2 * κ : ℂ) • bdryPropOp uP κ)ᴴ * ((2 * κ : ℂ) • bdryPropOp uP κ) := by
    simp only [Matrix.conjTranspose_smul, h2k, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; push_cast; ring
  rw [hscale] at hf; refine ⟨hf, ?_⟩
  have hge1 := det_one_add_conjTranspose_mul_self_ge_one ((2 * κ : ℂ) • bdryPropOp uP κ)
  have hApos : 0 < ‖(posWilsonDirac uP κ).det‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit uP hκ))))
  rw [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hApos (by linarith [hge1.1])

end OSHalfSpace
end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
