/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CMatrixUnits

/-!
# Exact Multiplicity-One & Finite `SU(2)`-Multiplicity Theorem for `SL(2, ℂ)`

Proves unconditionally that every strongly continuous topologically irreducible unitary
representation `(H, U)` of `SL(2, ℂ)` on ANY complex Hilbert space `H` satisfies:
1. `sl2c_irred_highestWeight_finrank_le_one`: for every `j : ℕ`, `sl2cHighestWeightSubspace U hU j`
   is finite-dimensional with `Module.finrank ℂ ≤ 1`.
2. `sl2c_irred_isotypic_finrank_le`: for every `j : ℕ`, `sl2cIsotypicSubspace U hU j` is
   finite-dimensional with `Module.finrank ℂ ≤ j + 1`.
3. `sl2cKFinite_dense`: the algebraic span of all `sl2cIsotypicSubspace U hU j` is dense in `H`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar
open scoped Matrix InnerProductSpace Topology MackeyPolar
noncomputable section

section SL2CMultiplicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restriction of a unitary `SL(2, ℂ)` representation to `SU(2)`. -/
def su2Restrict (U : SL2C →* (H →ₗᵢ[ℂ] H)) : SU2 →* (H →ₗᵢ[ℂ] H) :=
  U.comp SU2Subgroup.subtype

omit [CompleteSpace H] in
lemma su2Restrict_continuous (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (v : H) :
    Continuous fun k : SU2 => su2Restrict U k v :=
  (hU v).comp continuous_subtype_val

private lemma integrable_su2_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SU2 → E} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [CompleteSpace H] in
private lemma int_matCoeff (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s : Fin (j + 1)) (v : H) :
    Integrable (fun k : SU2 => star (su2MatCoeff j r s k) • U k.1 v) su2Haar :=
  integrable_su2_cont ((continuous_star.comp (continuous_su2MatCoeff j r s)).smul (su2Restrict_continuous U hU v))

/-- Matrix-unit intertwining operator `E_{r, s}^j v = (j + 1) ∫ star(D_{r, s}^j(k)) · U(k) v dk`. -/
def su2MatUnit (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s : Fin (j + 1)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ((j + 1 : ℕ) : ℂ) •
        ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar
      map_add' := fun u v => by
        simp_rw [map_add, smul_add]
        rw [integral_add (int_matCoeff U hU j r s u) (int_matCoeff U hU j r s v), smul_add]
      map_smul' := fun c v => by
        simp_rw [map_smul, smul_comm (star (su2MatCoeff j r s _)) c]
        rw [integral_smul, RingHom.id_apply, smul_comm] }
    ((j + 1 : ℕ) : ℝ) fun v => by
      change ‖((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar‖ ≤ _
      rw [norm_smul, Complex.norm_natCast]
      have hint : ‖∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar‖ ≤ ‖v‖ := by
        calc ‖∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar‖
            ≤ ∫ k : SU2, ‖star (su2MatCoeff j r s k) • U k.1 v‖ ∂su2Haar := norm_integral_le_integral_norm _
          _ ≤ ∫ _k : SU2, ‖v‖ ∂su2Haar :=
              integral_mono
                (integrable_su2_cont (((continuous_star.comp (continuous_su2MatCoeff j r s)).smul (su2Restrict_continuous U hU v)).norm))
                (integrable_const _) fun k => by
                  rw [norm_smul, norm_star, (U k.1).norm_map]
                  exact mul_le_of_le_one_left (norm_nonneg v) (norm_su2MatCoeff_le_one j r s k)
          _ = ‖v‖ := by simp
      exact mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg _)

lemma su2MatUnit_left_su2 (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s : Fin (j + 1)) (h : SU2) (v : H) :
    U h.1 (su2MatUnit U hU j r s v) =
      ∑ p : Fin (j + 1), su2MatCoeff j p r h • su2MatUnit U hU j p s v := by
  change U h.1 (((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar) = _
  rw [map_smul]
  change ((j + 1 : ℕ) : ℂ) • (U h.1).toContinuousLinearMap
      (∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar) = _
  rw [← (U h.1).toContinuousLinearMap.integral_comp_comm (int_matCoeff U hU j r s v)]
  have hshift : ∫ k : SU2, (U h.1).toContinuousLinearMap (star (su2MatCoeff j r s k) • U k.1 v) ∂su2Haar =
      ∫ g : SU2, star (su2MatCoeff j r s (h⁻¹ * g)) • U g.1 v ∂su2Haar := by
    rw [← integral_mul_left_eq_self (fun g : SU2 => star (su2MatCoeff j r s (h⁻¹ * g)) • U g.1 v) h]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change U h.1 (star (su2MatCoeff j r s k) • U k.1 v) =
      star (su2MatCoeff j r s (h⁻¹ * (h * k))) • U (h * k).1 v
    rw [map_smul, inv_mul_cancel_left]; congr 1
    change (U h.1 * U k.1) v = U (h * k).1 v; rw [← map_mul]; rfl
  rw [hshift]
  have hexp (g : SU2) : star (su2MatCoeff j r s (h⁻¹ * g)) • U g.1 v =
      ∑ p : Fin (j + 1), su2MatCoeff j p r h • (star (su2MatCoeff j p s g) • U g.1 v) := by
    rw [su2MatCoeff_mul, star_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [su2MatCoeff_inv, star_mul', star_star, mul_comm, mul_smul, smul_comm]
  simp_rw [hexp]
  have hint (p : Fin (j + 1)) : Integrable (fun g : SU2 =>
      su2MatCoeff j p r h • star (su2MatCoeff j p s g) • U g.1 v) su2Haar :=
    (int_matCoeff U hU j p s v).smul _
  rw [integral_finsetSum _ fun p _ => hint p, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul, smul_comm]; rfl

omit [CompleteSpace H] in
lemma su2MatUnit_right_su2 (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s : Fin (j + 1)) (h : SU2) (v : H) :
    su2MatUnit U hU j r s (U h.1 v) =
      ∑ q : Fin (j + 1), su2MatCoeff j s q h • su2MatUnit U hU j r q v := by
  change ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 (U h.1 v) ∂su2Haar = _
  have hshift : ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 (U h.1 v) ∂su2Haar =
      ∫ g : SU2, star (su2MatCoeff j r s (g * h⁻¹)) • U g.1 v ∂su2Haar := by
    rw [← integral_mul_right_eq_self (fun g : SU2 => star (su2MatCoeff j r s (g * h⁻¹)) • U g.1 v) h]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only; rw [mul_inv_cancel_right]; congr 1
    change (U k.1 * U h.1) v = U (k * h).1 v; rw [← map_mul]; rfl
  rw [hshift]
  have hexp (g : SU2) : star (su2MatCoeff j r s (g * h⁻¹)) • U g.1 v =
      ∑ q : Fin (j + 1), su2MatCoeff j s q h • (star (su2MatCoeff j r q g) • U g.1 v) := by
    rw [su2MatCoeff_mul, star_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [su2MatCoeff_inv, star_mul', star_star, mul_smul, smul_comm]
  simp_rw [hexp]
  have hint (q : Fin (j + 1)) : Integrable (fun g : SU2 =>
      su2MatCoeff j s q h • star (su2MatCoeff j r q g) • U g.1 v) su2Haar :=
    (int_matCoeff U hU j r q v).smul _
  rw [integral_finsetSum _ fun q _ => hint q, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_smul, smul_comm]; rfl

/-- Exact matrix-unit multiplication law: `E_{r, s}^j ∘ E_{p, q}^j = δ_{s, p} E_{r, q}^j`. -/
lemma su2MatUnit_comp (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s p q : Fin (j + 1)) (v : H) :
    su2MatUnit U hU j r s (su2MatUnit U hU j p q v) =
      if s = p then su2MatUnit U hU j r q v else 0 := by
  change ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 (su2MatUnit U hU j p q v) ∂su2Haar = _
  simp_rw [su2MatUnit_left_su2, Finset.smul_sum, smul_smul]
  have hint (m : Fin (j + 1)) : Integrable (fun k : SU2 =>
      (star (su2MatCoeff j r s k) * su2MatCoeff j m p k) • su2MatUnit U hU j m q v) su2Haar :=
    (integrable_su2_cont ((continuous_star.comp (continuous_su2MatCoeff j r s)).mul
      (continuous_su2MatCoeff j m p))).smul_const (su2MatUnit U hU j m q v)
  rw [integral_finsetSum _ fun m _ => hint m, Finset.smul_sum]
  have hterm (m : Fin (j + 1)) :
      ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, (star (su2MatCoeff j r s k) * su2MatCoeff j m p k) •
          su2MatUnit U hU j m q v ∂su2Haar =
        (if r = m ∧ s = p then (1 : ℂ) else 0) • su2MatUnit U hU j m q v := by
    rw [integral_smul_const, smul_smul, su2_schur_orthogonality]
  simp_rw [hterm]
  by_cases hsp : s = p
  · rw [if_pos hsp, Finset.sum_eq_single r
      (fun m _ hmr => by simp [Ne.symm hmr]) (by simp), if_pos ⟨rfl, hsp⟩, one_smul]
  · rw [if_neg hsp, Finset.sum_eq_zero fun m _ => by simp [hsp]]

/-- Adjoint relation: `(E_{r, s}^j)* = E_{s, r}^j`. -/
lemma su2MatUnit_adj (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (r s : Fin (j + 1)) (u v : H) :
    ⟪u, su2MatUnit U hU j r s v⟫_ℂ = ⟪su2MatUnit U hU j s r u, v⟫_ℂ := by
  change ⟪u, ((j + 1 : ℕ) : ℂ) • _⟫_ℂ = ⟪((j + 1 : ℕ) : ℂ) • _, v⟫_ℂ
  rw [inner_smul_right, inner_smul_left, map_natCast]
  congr 1
  have hL := (innerSL ℂ u).integral_comp_comm (int_matCoeff U hU j r s v)
  have hR := (innerSL ℂ v).integral_comp_comm (int_matCoeff U hU j s r u)
  have hconj_int : Integrable (fun k : SU2 =>
      (innerSL ℂ v) (star (su2MatCoeff j s r k) • U k.1 u)) su2Haar :=
    integrable_su2_cont ((innerSL ℂ v).continuous.comp
      ((continuous_star.comp (continuous_su2MatCoeff j s r)).smul (su2Restrict_continuous U hU u)))
  rw [← inner_conj_symm (y := v)]
  change (innerSL ℂ u) (∫ k : SU2, star (su2MatCoeff j r s k) • U k.1 v ∂su2Haar) =
    Complex.conjCLE.toContinuousLinearMap ((innerSL ℂ v) (∫ k : SU2, star (su2MatCoeff j s r k) • U k.1 u ∂su2Haar))
  rw [← hL, ← hR, ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hconj_int]
  have hinv_mp : MeasurePreserving (Inv.inv : SU2 → SU2) su2Haar su2Haar :=
    ⟨continuous_inv.measurable, Measure.map_inv_eq_self su2Haar⟩
  rw [← hinv_mp.integral_comp (Homeomorph.inv SU2).measurableEmbedding
    (fun k : SU2 => (innerSL ℂ u) (star (su2MatCoeff j r s k) • U k.1 v))]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change ⟪u, star (su2MatCoeff j r s k⁻¹) • U (k⁻¹).1 v⟫_ℂ =
    starRingEnd ℂ (⟪v, star (su2MatCoeff j s r k) • U k.1 u⟫_ℂ)
  rw [inner_smul_right, inner_smul_right, map_mul, show starRingEnd ℂ (star (su2MatCoeff j s r k)) = su2MatCoeff j s r k from star_star _,
    su2MatCoeff_inv, star_star, inner_conj_symm]
  congr 1
  have hinv : U k.1 (U (k⁻¹).1 v) = v := by
    change (U k.1 * U k.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  conv_rhs => rw [← hinv]
  exact ((U k.1).inner_map_map _ _).symm

omit [CompleteSpace H] in
lemma sum_su2MatUnit_diag_eq_isotypic (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (v : H) :
    ∑ r : Fin (j + 1), su2MatUnit U hU j r r v =
      su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v := by
  change ∑ r : Fin (j + 1), ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r r k) • U k.1 v ∂su2Haar =
    ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2Char j k) • U k.1 v ∂su2Haar
  rw [← Finset.smul_sum, ← integral_finsetSum _ fun r _ => int_matCoeff U hU j r r v]
  congr 1; refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only; rw [su2Char_eq_sum_inner, star_sum, Finset.sum_smul]; rfl

/-- **Off-diagonal vanishing on the Cartan boost subgroup `A`:** because `M = {su2Torus u}`
commutes with `sl2cDiagBoost t` and has multiplicity-one weights on `SpinHilb j`,
`E_{0, q}^j U(a_t) E_{p, 0}^j = 0` whenever `p ≠ q`. -/
lemma su2MatUnit_boost_diag (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) {p q : Fin (j + 1)} (hpq : p ≠ q) (t : ℝ) (v : H) :
    su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ q
      (U (sl2cDiagBoost t) (su2MatUnit U hU j p ⟨0, Nat.succ_pos j⟩ v)) = 0 := by
  let θ : ℝ := Real.pi / (2 * ((p.1 : ℝ) - (q.1 : ℝ)))
  have hdiff_ne : (p.1 : ℝ) - (q.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hpq))
  let u : Circle := Circle.exp θ
  let zeroFin : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  have hcomm_op : U (su2Torus u).1 (U (sl2cDiagBoost t) (U (su2Torus u)⁻¹.1 (su2MatUnit U hU j p zeroFin v))) =
      U (sl2cDiagBoost t) (su2MatUnit U hU j p zeroFin v) := by
    change (U (su2Torus u).1 * U (sl2cDiagBoost t) * U (su2Torus u)⁻¹.1) _ = _
    rw [← map_mul, ← map_mul, ← sl2cDiagBoost_comm_torus, mul_assoc,
      show (su2Torus u).1 * (su2Torus u)⁻¹.1 = 1 from mul_inv_cancel _, mul_one]
  have hL : su2MatUnit U hU j zeroFin q (U (su2Torus u).1 (U (sl2cDiagBoost t) (U (su2Torus u)⁻¹.1 (su2MatUnit U hU j p zeroFin v)))) =
      ((u : ℂ) ^ (j - q.1) * (star (u : ℂ)) ^ q.1) •
        su2MatUnit U hU j zeroFin q (U (sl2cDiagBoost t) (U (su2Torus u)⁻¹.1 (su2MatUnit U hU j p zeroFin v))) := by
    rw [su2MatUnit_right_su2, Finset.sum_eq_single q
      (fun r _ hrq => by rw [su2MatCoeff_diag, if_neg (Ne.symm hrq), zero_smul]) (by simp),
      su2MatCoeff_diag, if_pos rfl]
  have hR : U (su2Torus u)⁻¹.1 (su2MatUnit U hU j p zeroFin v) =
      (star ((u : ℂ) ^ (j - p.1) * (star (u : ℂ)) ^ p.1)) • su2MatUnit U hU j p zeroFin v := by
    rw [su2MatUnit_left_su2, Finset.sum_eq_single p
      (fun r _ hrp => by rw [su2MatCoeff_inv, su2MatCoeff_diag, if_neg (Ne.symm hrp), star_zero, zero_smul]) (by simp),
      su2MatCoeff_inv, su2MatCoeff_diag, if_pos rfl]
  set X : H := su2MatUnit U hU j zeroFin q (U (sl2cDiagBoost t) (su2MatUnit U hU j p zeroFin v))
  have hX : X = (((u : ℂ) ^ (j - q.1) * (star (u : ℂ)) ^ q.1) *
      star ((u : ℂ) ^ (j - p.1) * (star (u : ℂ)) ^ p.1)) • X := by
    conv_lhs => change su2MatUnit U hU j zeroFin q (U (sl2cDiagBoost t) (su2MatUnit U hU j p zeroFin v)); rw [← hcomm_op]
    rw [hL, hR, map_smul, map_smul, smul_smul]
  have hphase : ((u : ℂ) ^ (j - q.1) * (star (u : ℂ)) ^ q.1) *
      star ((u : ℂ) ^ (j - p.1) * (star (u : ℂ)) ^ p.1) = -1 := by
    have hu_exp : (u : ℂ) = Complex.exp ((θ : ℂ) * I) := Circle.coe_exp θ
    have hu_star : star (u : ℂ) = Complex.exp (-((θ : ℂ) * I)) := by
      rw [hu_exp, Complex.star_def, ← Complex.exp_conj]; simp
    rw [star_mul', star_pow, star_pow, star_star, hu_star, hu_exp,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hq_le : q.1 ≤ j := Nat.lt_succ_iff.mp q.2
    have hp_le : p.1 ≤ j := Nat.lt_succ_iff.mp p.2
    have hexp : (((j - q.1 : ℕ) : ℂ) * ((θ : ℂ) * I) + (q.1 : ℂ) * -((θ : ℂ) * I) +
        (((j - p.1 : ℕ) : ℂ) * -((θ : ℂ) * I) + (p.1 : ℂ) * ((θ : ℂ) * I))) = Real.pi * I := by
      rw [Nat.cast_sub hq_le, Nat.cast_sub hp_le]
      have hmul : 2 * ((p.1 : ℝ) - (q.1 : ℝ)) * θ = Real.pi := by
        dsimp [θ]; field_simp [hdiff_ne]
      have hmulC : (2 : ℂ) * ((p.1 : ℂ) - (q.1 : ℂ)) * (θ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast hmul
      linear_combination hmulC * I
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hphase, neg_one_smul] at hX
  have h2 : (2 : ℂ) • X = 0 := by
    rw [two_smul]; calc X + X = X + (-X) := by rw [← hX]
      _ = 0 := add_neg_cancel X
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Section 2: Highest-Weight Multiplicity Space, Commutative Hecke Family & Multiplicity-One -/

/-- The spin-`j/2` highest-weight multiplicity space `H(j, top) = ran(E_{0, 0}^j)`. -/
def sl2cHighestWeightSubspace (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) : Submodule ℂ H :=
  LinearMap.range (su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩).toLinearMap

lemma mem_sl2cHighestWeightSubspace {U : SL2C →* (H →ₗᵢ[ℂ] H)}
    {hU : ∀ v : H, Continuous fun g : SL2C => U g v} {j : ℕ} {v : H} :
    v ∈ sl2cHighestWeightSubspace U hU j ↔
      su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change su2MatUnit U hU j ⟨0, _⟩ ⟨0, _⟩ (su2MatUnit U hU j ⟨0, _⟩ ⟨0, _⟩ w) =
      su2MatUnit U hU j ⟨0, _⟩ ⟨0, _⟩ w
    rw [su2MatUnit_comp, if_pos rfl]
  · intro hv; exact ⟨v, hv⟩

lemma sl2cHighestWeightSubspace_isClosed (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) :
    IsClosed (sl2cHighestWeightSubspace U hU j : Set H) := by
  have heq : (sl2cHighestWeightSubspace U hU j : Set H) =
      {v : H | su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ v = v} := by
    ext v; exact mem_sl2cHighestWeightSubspace
  rw [heq]
  exact isClosed_eq (su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩).continuous continuous_id

instance sl2cHighestWeightSubspace_complete (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) :
    CompleteSpace (sl2cHighestWeightSubspace U hU j) :=
  (sl2cHighestWeightSubspace_isClosed U hU j).completeSpace_coe

/-- The compressed spin-`j/2` spherical Hecke operator `T_j(g) = E_{0, 0}^j U(g) E_{0, 0}^j` on
`sl2cHighestWeightSubspace U hU j`. -/
def sl2cHeckeOp (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (g : SL2C) : sl2cHighestWeightSubspace U hU j →L[ℂ] sl2cHighestWeightSubspace U hU j :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ (U g v.1),
        ⟨U g v.1, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp) }
    ((j + 1 : ℕ) : ℝ) fun v => by
      change ‖su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ (U g v.1)‖ ≤ _
      calc ‖su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ (U g v.1)‖
          ≤ ‖su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩‖ * ‖U g v.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((j + 1 : ℕ) : ℝ) * ‖U g v.1‖ := mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _) (norm_nonneg _)
        _ = ((j + 1 : ℕ) : ℝ) * ‖v.1‖ := by rw [(U g).norm_map]

omit [CompleteSpace H] in
lemma sl2cHeckeOp_apply (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (j : ℕ) (g : SL2C) (v : sl2cHighestWeightSubspace U hU j) :
    (sl2cHeckeOp U hU j g v).1 =
      su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ (U g v.1) := rfl

/-- **Key Transpose Invariance for All Spins `j`:**
`E_{0, 0}^j U(gᵀ) E_{0, 0}^j = E_{0, 0}^j U(g) E_{0, 0}^j` for EVERY `g ∈ SL(2, ℂ)`. -/
lemma sl2cHeckeOp_transpose (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (g : SL2C) :
    sl2cHeckeOp U hU j (sl2cTranspose g) = sl2cHeckeOp U hU j g := by
  let z0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  have hkak_expand : ∀ (k₁ k₂ : SU2) (t : ℝ) (v : sl2cHighestWeightSubspace U hU j),
      (sl2cHeckeOp U hU j (k₁.1 * sl2cDiagBoost t * k₂.1) v).1 =
        ∑ m : Fin (j + 1), (su2MatCoeff j z0 m k₁ * su2MatCoeff j m z0 k₂) •
          su2MatUnit U hU j z0 m (U (sl2cDiagBoost t) (su2MatUnit U hU j m z0 v.1)) := fun k₁ k₂ t v => by
    rw [sl2cHeckeOp_apply]
    have hv0 : su2MatUnit U hU j z0 z0 v.1 = v.1 := mem_sl2cHighestWeightSubspace.mp v.2
    conv_lhs => rw [← hv0, map_mul, map_mul]; change su2MatUnit U hU j z0 z0 (U k₁.1 (U (sl2cDiagBoost t) (U k₂.1 (su2MatUnit U hU j z0 z0 v.1))))
    rw [su2MatUnit_right_su2, su2MatUnit_left_su2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_eq_single m (fun p _ hpm => by rw [su2MatUnit_boost_diag U hU j hpm t v.1, smul_zero])
      (fun h => absurd (Finset.mem_univ m) h)]
  obtain ⟨k₁, k₂, t, rfl⟩ := sl2c_exists_KAK g
  have htr : sl2cTranspose (k₁.1 * sl2cDiagBoost t * k₂.1) =
      (su2Transpose k₂).1 * sl2cDiagBoost t * (su2Transpose k₁).1 := by
    rw [sl2cTranspose_mul, sl2cTranspose_mul, sl2cTranspose_diagBoost, mul_assoc]; rfl
  rw [htr]
  ext v
  rw [hkak_expand (su2Transpose k₂) (su2Transpose k₁) t v, hkak_expand k₁ k₂ t v]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [su2MatCoeff_transpose, su2MatCoeff_transpose, mul_comm]

/-- **Commutativity of the Spin-`j/2` Spherical Hecke Family:**
`T_j(g₁) T_j(g₂) = T_j(g₂) T_j(g₁)` for all `g₁, g₂ ∈ SL(2, ℂ)`. -/
theorem sl2cHeckeOp_comm (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (g₁ g₂ : SL2C) :
    Commute (sl2cHeckeOp U hU j g₁) (sl2cHeckeOp U hU j g₂) := by
  let z0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  have hmul : ∀ a b : SL2C, ∀ v : sl2cHighestWeightSubspace U hU j,
      ((sl2cHeckeOp U hU j a * sl2cHeckeOp U hU j b) v).1 =
        ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j z0 z0 k) •
          (sl2cHeckeOp U hU j (a * k.1 * b) v).1 ∂su2Haar := fun a b v => by
    change su2MatUnit U hU j z0 z0 (U a (su2MatUnit U hU j z0 z0 (U b v.1))) = _
    let L : H →L[ℂ] H := (su2MatUnit U hU j z0 z0).comp (U a).toContinuousLinearMap
    change L (((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j z0 z0 k) • U k.1 (U b v.1) ∂su2Haar) = _
    rw [map_smul, ← L.integral_comp_comm (int_matCoeff U hU j z0 z0 (U b v.1))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change su2MatUnit U hU j z0 z0 (U a (star (su2MatCoeff j z0 z0 k) • U k.1 (U b v.1))) = _
    rw [map_smul, map_smul]
    congr 1; rw [sl2cHeckeOp_apply, map_mul, map_mul]; rfl
  have htr_me : MeasurableEmbedding su2Transpose :=
    (Homeomorph.mk ⟨su2Transpose, su2Transpose, su2Transpose_invol, su2Transpose_invol⟩
      continuous_su2Transpose continuous_su2Transpose).measurableEmbedding
  rw [commute_iff_eq]
  calc sl2cHeckeOp U hU j g₁ * sl2cHeckeOp U hU j g₂
      = sl2cHeckeOp U hU j (sl2cTranspose g₂) * sl2cHeckeOp U hU j (sl2cTranspose g₁) := by
          ext v
          rw [hmul g₁ g₂ v, hmul (sl2cTranspose g₂) (sl2cTranspose g₁) v]
          congr 1
          rw [← measurePreserving_su2Transpose.integral_comp htr_me
            (fun h : SU2 => star (su2MatCoeff j z0 z0 h) •
              (sl2cHeckeOp U hU j (sl2cTranspose g₂ * h.1 * sl2cTranspose g₁) v).1)]
          refine integral_congr_ae (ae_of_all _ fun k => ?_)
          dsimp only
          have htr : sl2cTranspose (g₁ * k.1 * g₂) =
              sl2cTranspose g₂ * (su2Transpose k).1 * sl2cTranspose g₁ := by
            rw [sl2cTranspose_mul, sl2cTranspose_mul, mul_assoc]; rfl
          rw [← htr, sl2cHeckeOp_transpose, su2MatCoeff_transpose]
    _ = sl2cHeckeOp U hU j g₂ * sl2cHeckeOp U hU j g₁ := by
          rw [sl2cHeckeOp_transpose, sl2cHeckeOp_transpose]

lemma sl2cHeckeOp_star (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (g : SL2C) :
    star (sl2cHeckeOp U hU j g) = sl2cHeckeOp U hU j g⁻¹ := by
  let z0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  change ContinuousLinearMap.adjoint (sl2cHeckeOp U hU j g) = sl2cHeckeOp U hU j g⁻¹
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪(sl2cHeckeOp U hU j g⁻¹ u).1, v.1⟫_ℂ = ⟪u.1, (sl2cHeckeOp U hU j g v).1⟫_ℂ
  simp only [sl2cHeckeOp_apply]
  rw [← su2MatUnit_adj, mem_sl2cHighestWeightSubspace.mp v.2,
    su2MatUnit_adj, mem_sl2cHighestWeightSubspace.mp u.2]
  have hinv : U g (U g⁻¹ u.1) = u.1 := by
    change (U g * U g⁻¹) u.1 = u.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  conv_rhs => rw [← hinv]
  exact ((U g).inner_map_map _ _).symm

lemma sl2cHeckeOp_irred (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) (j : ℕ) :
    IsTopologicallyIrreducibleFamily (Set.range (sl2cHeckeOp U hU j)) := by
  let z0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  intro W hW_cl hW_inv
  by_cases hW_bot : W = ⊥
  · exact Or.inl hW_bot
  · right
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h; exact hW_bot (eq_bot_iff.mpr h)
    let M : Submodule ℂ H := (Submodule.span ℂ {x : H | ∃ g : SL2C, x = U g w.1}).topologicalClosure
    have hM_cl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    have hM_inv : ∀ h : SL2C, ∀ x ∈ M, U h x ∈ M := fun h x hx => by
      have hspan : ∀ y ∈ Submodule.span ℂ {x : H | ∃ g : SL2C, x = U g w.1},
          U h y ∈ Submodule.span ℂ {x : H | ∃ g : SL2C, x = U g w.1} := fun y hy =>
        Submodule.span_induction
          (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨h * g, by rw [map_mul]; rfl⟩)
          (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hy
      exact (hM_cl.preimage (U h).continuous).closure_subset_iff.mpr
        (fun y hy => Submodule.le_topologicalClosure _ (hspan y hy)) hx
    have hM_ne : M ≠ ⊥ := fun hbot => hw0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
      (hbot ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩))))
    have hM_top : M = ⊤ := (hirr.2 M hM_cl hM_inv).resolve_left hM_ne
    let Q_to : H →L[ℂ] sl2cHighestWeightSubspace U hU j :=
      (su2MatUnit U hU j z0 z0).codRestrict (sl2cHighestWeightSubspace U hU j) fun x => ⟨x, rfl⟩
    have hQ_maps : ∀ x ∈ Submodule.span ℂ {x : H | ∃ g : SL2C, x = U g w.1}, Q_to x ∈ W := fun x hx =>
      Submodule.span_induction
        (by rintro _ ⟨g, rfl⟩; exact hW_inv _ ⟨g, rfl⟩ w hwW)
        (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact W.smul_mem c h1) hx
    have hQ_cl : ∀ x ∈ M, Q_to x ∈ W :=
      (hW_cl.preimage Q_to.continuous).closure_subset_iff.mpr hQ_maps
    refine eq_top_iff.mpr fun v _ => ?_
    have hv_eq : Q_to v.1 = v := Subtype.ext (mem_sl2cHighestWeightSubspace.mp v.2)
    rw [← hv_eq]
    exact hQ_cl v.1 (hM_top ▸ Submodule.mem_top)

/-- **Unconditional Multiplicity-One Theorem for `SL(2, ℂ)`:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SL(2, ℂ)` on ANY complex Hilbert space `H` and EVERY spin `j / 2` (`j : ℕ`), the highest-weight
multiplicity space `sl2cHighestWeightSubspace U hU j` is finite-dimensional with `dim_ℂ ≤ 1`. -/
theorem sl2c_irred_highestWeight_finrank_le_one (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) (j : ℕ) :
    FiniteDimensional ℂ (sl2cHighestWeightSubspace U hU j) ∧
      Module.finrank ℂ (sl2cHighestWeightSubspace U hU j) ≤ 1 := by
  refine hilbert_commutative_schur_finrank_le_one (sl2cHeckeOp_irred U hU hirr j) ?_ ?_
  · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact sl2cHeckeOp_comm U hU j g₁ g₂
  · rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, (sl2cHeckeOp_star U hU j g).symm⟩

/-! ### Section 3: `SU(2)` Isotypic Subspace Dimension Bound `≤ j + 1` & `SU(2)`-Finite Density -/

/-- The spin-`j/2` isotypic subspace `H(j) = ran(Π_j)` of `(H, U)`. -/
def sl2cIsotypicSubspace (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) : Submodule ℂ H :=
  LinearMap.range (su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j).toLinearMap

lemma su2IsotypicOp_idem (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (v : H) :
    su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j
      (su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v) =
      su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v := by
  rw [← sum_su2MatUnit_diag_eq_isotypic U hU, ← sum_su2MatUnit_diag_eq_isotypic U hU]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]; simp_rw [su2MatUnit_comp]
  rw [Finset.sum_eq_single r (fun s _ hsr => if_neg (Ne.symm hsr))
    (fun h => absurd (Finset.mem_univ r) h), if_pos rfl]

lemma su2IsotypicOp_selfAdj (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) (u v : H) :
    ⟪u, su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v⟫_ℂ =
      ⟪su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j u, v⟫_ℂ := by
  rw [← sum_su2MatUnit_diag_eq_isotypic U hU, ← sum_su2MatUnit_diag_eq_isotypic U hU, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun r _ => su2MatUnit_adj U hU j r r u v

lemma mem_sl2cIsotypicSubspace {U : SL2C →* (H →ₗᵢ[ℂ] H)}
    {hU : ∀ v : H, Continuous fun g : SL2C => U g v} {j : ℕ} {v : H} :
    v ∈ sl2cIsotypicSubspace U hU j ↔
      su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v = v := by
  constructor
  · rintro ⟨w, rfl⟩; exact su2IsotypicOp_idem U hU j w
  · intro hv; exact ⟨v, hv⟩

/-- **Unconditional Finite `SU(2)`-Multiplicity Theorem for `SL(2, ℂ)`:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SL(2, ℂ)` on ANY complex Hilbert space `H` and EVERY spin `j / 2` (`j : ℕ`), the isotypic
subspace `sl2cIsotypicSubspace U hU j` is finite-dimensional with `dim_ℂ ≤ j + 1`. -/
theorem sl2c_irred_isotypic_finrank_le (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) (j : ℕ) :
    FiniteDimensional ℂ (sl2cIsotypicSubspace U hU j) ∧
      Module.finrank ℂ (sl2cIsotypicSubspace U hU j) ≤ j + 1 := by
  obtain ⟨hfin_hw, hle_hw⟩ := sl2c_irred_highestWeight_finrank_le_one U hU hirr j
  let z0 : Fin (j + 1) := ⟨0, Nat.succ_pos j⟩
  have hmem_iso (r : Fin (j + 1)) (w : sl2cHighestWeightSubspace U hU j) :
      su2MatUnit U hU j r z0 w.1 ∈ sl2cIsotypicSubspace U hU j := by
    rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U hU]
    simp_rw [su2MatUnit_comp]
    rw [Finset.sum_eq_single r (fun s _ hsr => if_neg hsr) (fun h => absurd (Finset.mem_univ r) h), if_pos rfl]
  let Φ : (Fin (j + 1) → sl2cHighestWeightSubspace U hU j) →ₗ[ℂ] sl2cIsotypicSubspace U hU j :=
    { toFun := fun f => ⟨∑ r : Fin (j + 1), su2MatUnit U hU j r z0 (f r).1,
        Submodule.sum_mem _ fun r _ => hmem_iso r (f r)⟩
      map_add' := fun f g => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun c f => Subtype.ext (by simp [Finset.smul_sum]) }
  have hsurj : Function.Surjective Φ := fun v => by
    refine ⟨fun r => ⟨su2MatUnit U hU j z0 r v.1, ⟨su2MatUnit U hU j z0 r v.1, ?_⟩⟩, Subtype.ext ?_⟩
    · change su2MatUnit U hU j z0 z0 (su2MatUnit U hU j z0 r v.1) = su2MatUnit U hU j z0 r v.1
      rw [su2MatUnit_comp, if_pos rfl]
    · change ∑ r : Fin (j + 1), su2MatUnit U hU j r z0 (su2MatUnit U hU j z0 r v.1) = v.1
      simp only [su2MatUnit_comp, ↓reduceIte]
      rw [sum_su2MatUnit_diag_eq_isotypic U hU, mem_sl2cIsotypicSubspace.mp v.2]
  have hfin_dom : FiniteDimensional ℂ (Fin (j + 1) → sl2cHighestWeightSubspace U hU j) := inferInstance
  have hfin_iso : FiniteDimensional ℂ (sl2cIsotypicSubspace U hU j) := Module.Finite.of_surjective Φ hsurj
  refine ⟨hfin_iso, ?_⟩
  calc Module.finrank ℂ (sl2cIsotypicSubspace U hU j)
      ≤ Module.finrank ℂ (Fin (j + 1) → sl2cHighestWeightSubspace U hU j) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = (j + 1) * Module.finrank ℂ (sl2cHighestWeightSubspace U hU j) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ (j + 1) * 1 := Nat.mul_le_mul_left (j + 1) hle_hw
    _ = j + 1 := Nat.mul_one _

/-- The `SU(2)`-finite subspace `H_K = span_ℂ (⋃ j, H(j))` is dense in `H`. -/
theorem sl2cKFinite_dense (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) :
    (Submodule.span ℂ (⋃ j : ℕ, (sl2cIsotypicSubspace U hU j : Set H))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (⋃ j : ℕ, (sl2cIsotypicSubspace U hU j : Set H))
  have hcl : IsClosed (S.topologicalClosure : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace S.topologicalClosure := hcl.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra hne
  have : Nontrivial S.topologicalClosureᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hinv_orth : ∀ k : SU2, ∀ v ∈ S.topologicalClosureᗮ, su2Restrict U k v ∈ S.topologicalClosureᗮ := fun k v hv => by
    have hS_inv : ∀ w ∈ S, su2Restrict U k⁻¹ w ∈ S := fun w hw =>
      Submodule.span_induction
        (by
          rintro x ⟨_, ⟨j, rfl⟩, hj⟩
          refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, ?_⟩)
          change x ∈ sl2cIsotypicSubspace U hU j at hj
          change su2Restrict U k⁻¹ x ∈ sl2cIsotypicSubspace U hU j
          rw [mem_sl2cIsotypicSubspace] at hj ⊢
          have hcomm : su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j (su2Restrict U k⁻¹ x) =
              su2Restrict U k⁻¹ (su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j x) := by
            rw [← sum_su2MatUnit_diag_eq_isotypic U hU, ← sum_su2MatUnit_diag_eq_isotypic U hU, map_sum]
            change ∑ p : Fin (j + 1), su2MatUnit U hU j p p (U (k⁻¹).1 x) =
              ∑ r : Fin (j + 1), U (k⁻¹).1 (su2MatUnit U hU j r r x)
            simp_rw [su2MatUnit_right_su2, su2MatUnit_left_su2]; exact Finset.sum_comm
          rw [hcomm, hj])
        (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact S.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact S.smul_mem c h1) hw
    have hcl_inv : ∀ w ∈ S.topologicalClosure, su2Restrict U k⁻¹ w ∈ S.topologicalClosure :=
      (hcl.preimage (su2Restrict U k⁻¹).continuous).closure_subset_iff.mpr
        (fun w hw => S.le_topologicalClosure (hS_inv w hw))
    intro w hw
    have h1 : ⟪w, su2Restrict U k v⟫_ℂ = ⟪su2Restrict U k⁻¹ w, v⟫_ℂ := by
      have hinv : su2Restrict U k (su2Restrict U k⁻¹ w) = w := by
        change (su2Restrict U k * su2Restrict U k⁻¹) w = w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
      conv_lhs => rw [← hinv]
      exact (su2Restrict U k).inner_map_map _ _
    rw [h1]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (hcl_inv w hw)
  let σ : SU2 →* (S.topologicalClosureᗮ →ₗᵢ[ℂ] S.topologicalClosureᗮ) :=
    { toFun := fun k =>
        { toLinearMap := (su2Restrict U k).toLinearMap.restrict (hinv_orth k)
          norm_map' := fun v => (su2Restrict U k).norm_map v.1 }
      map_one' := by ext v; simp
      map_mul' := fun k₁ k₂ => by
        ext v; change (su2Restrict U (k₁ * k₂)) v.1 = (su2Restrict U k₁) ((su2Restrict U k₂) v.1)
        rw [map_mul]; rfl }
  have hσ_cont : ∀ v : S.topologicalClosureᗮ, Continuous fun k : SU2 => σ k v := fun v =>
    continuous_induced_rng.mpr (su2Restrict_continuous U hU v.1)
  obtain ⟨j, hj_ne⟩ := su2_exists_isotypicOp_ne_zero σ hσ_cont
  obtain ⟨v, hv_ne⟩ : ∃ v : S.topologicalClosureᗮ, su2IsotypicOp σ hσ_cont j v ≠ 0 := by
    by_contra h; push Not at h; exact hj_ne (ContinuousLinearMap.ext h)
  have hval : (su2IsotypicOp σ hσ_cont j v).1 =
      su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j v.1 := by
    change (((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2Char j k) • σ k v ∂su2Haar).1 = _
    rw [Submodule.coe_smul_of_tower]
    have hcomm := S.topologicalClosureᗮ.subtypeL.integral_comp_comm
      (integrable_su2_cont ((continuous_star.comp (continuous_su2Char j)).smul (hσ_cont v)))
    exact congr_arg (((j + 1 : ℕ) : ℂ) • ·) hcomm.symm
  have hv_mem : (su2IsotypicOp σ hσ_cont j v).1 ∈ S.topologicalClosure := by
    rw [hval]
    exact S.le_topologicalClosure (Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, ⟨v.1, rfl⟩⟩))
  have hv_zero : (su2IsotypicOp σ hσ_cont j v).1 = 0 :=
    (Submodule.mem_bot ℂ).mp (Submodule.inf_orthogonal_eq_bot (K := S.topologicalClosure) ▸
      ⟨hv_mem, (su2IsotypicOp σ hσ_cont j v).2⟩)
  exact hv_ne (Subtype.ext hv_zero)

end SL2CMultiplicity

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
