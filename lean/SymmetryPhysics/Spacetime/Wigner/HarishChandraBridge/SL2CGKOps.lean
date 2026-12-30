/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CGardingSmooth
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKCore

/-!
# Canonical Admissible `(𝔰𝔩(2, ℂ), SU(2))`-Module on `K`-Finite Vectors

Packages the smooth Lie derivatives from `SL2CGardingSmooth.lean` into the canonical admissible
`SL2CUnitaryGKModule (SL2CKFinite U hU)` (`sl2cIrredToGKModule U hU hirr`) for EVERY strongly
continuous topologically irreducible unitary representation `(H, U)` of `SL(2, ℂ)`:
1. Proves `J₊ = 0` on `sl2cHighestWeightSubspace U hU j`, proves `J₋^r v₀` spans
   `sl2cIsotypicSubspace U hU j`, and identifies `M.highestWeightSpace j` with
   `sl2cHighestWeightSubspace U hU j`.
2. Verifies all 4 adjointness relations and all 15 `𝔰𝔩(2, ℂ)` commutation relations.
3. Provides the exact 1-parameter derivative identities on `SL2CKFinite U hU` for `sl2cBoost3`,
   `su2Rot3`, and `su2Rot2`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar Filter Topology
open scoped Matrix InnerProductSpace ContDiff MackeyPolar
noncomputable section

section SL2CGKOps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sl2c_kfin_rot_mem (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (hirr : IsUnitaryIrreducible U)
    {γ : ℝ → SU2} {X : Mat2} (h0 : (γ 0).1 = 1) (ha : ∀ s t, (γ (s + t)).1 = (γ s).1 * (γ t).1)
    (hc : ContDiff ℝ ∞ fun t => matOfSL2C (γ t).1) (hd : HasDerivAt (fun t => matOfSL2C (γ t).1) X 0)
    {v : H} (hv : v ∈ SL2CKFinite U hU) :
    oneParamDeriv U (fun t => (γ t).1) v ∈ SL2CKFinite U hU := by
  have hsm := sl2cKFinite_le_gardingSmooth U hU hirr
  let D := sl2cDerivLM U hU h0 ha hc hd
  refine Submodule.span_induction (p := fun w _ => oneParamDeriv U (fun t => (γ t).1) w ∈ SL2CKFinite U hU) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨_, ⟨j, rfl⟩, hx⟩
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,
      sl2cIsotypicSubspace_su2_deriv_mem U hU hirr h0 hx
        (sl2cGardingSmooth_hasDerivAt_zero U hU h0 ha hc hd (sl2cIsotypicSubspace_le_gardingSmooth U hU hirr j hx))⟩)
  · have h0' : oneParamDeriv U (fun t => (γ t).1) (0 : H) = 0 := by
      have hfun : (fun t : ℝ => U (γ t).1 (0 : H)) = fun _ => (0 : H) := funext fun _ => map_zero _
      rw [oneParamDeriv, hfun, deriv_const]
    rw [h0']; exact Submodule.zero_mem _
  · intro a b ha' hb' iha ihb
    have heq : oneParamDeriv U (fun t => (γ t).1) (a + b) =
        oneParamDeriv U (fun t => (γ t).1) a + oneParamDeriv U (fun t => (γ t).1) b :=
      congr_arg Subtype.val (D.map_add ⟨a, hsm ha'⟩ ⟨b, hsm hb'⟩)
    rw [heq]; exact Submodule.add_mem _ iha ihb
  · intro c a ha' iha
    have heq : oneParamDeriv U (fun t => (γ t).1) (c • a) = c • oneParamDeriv U (fun t => (γ t).1) a :=
      congr_arg Subtype.val (D.map_smul c ⟨a, hsm ha'⟩)
    rw [heq]; exact Submodule.smul_mem _ c iha

private lemma sl2c_hw_le_iso (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ) {v : H}
    (hv : v ∈ sl2cHighestWeightSubspace U hU j) :
    v ∈ sl2cIsotypicSubspace U hU j := by
  rw [mem_sl2cHighestWeightSubspace] at hv
  rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U hU, ← hv,
    Finset.sum_eq_single (⟨0, Nat.succ_pos j⟩ : Fin (j + 1))
      (fun r _ hr0 => by rw [su2MatUnit_comp, if_neg hr0]) (by simp),
    su2MatUnit_comp, if_pos rfl]

private lemma sl2c_iso_eq_bot_of_hw_eq_bot (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (j : ℕ)
    (hbot : sl2cHighestWeightSubspace U hU j = ⊥) {x : H} (hx : x ∈ sl2cIsotypicSubspace U hU j) :
    x = 0 := by
  rw [← (mem_sl2cIsotypicSubspace).mp hx, ← sum_su2MatUnit_diag_eq_isotypic U hU]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hc : su2MatUnit U hU j r r x = su2MatUnit U hU j r ⟨0, Nat.succ_pos j⟩
      (su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩
        (su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ r x)) := by
    rw [su2MatUnit_comp, if_pos rfl, su2MatUnit_comp, if_pos rfl]
  have h0 : su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩
      (su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ r x) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨_, rfl⟩)
  rw [hc, h0, map_zero]

/-- On any `sl2cIsotypicSubspace U hU j`, a nonzero highest-weight vector `v₀` generates the full
isotypic space via `{J₋^r v₀ | r : Fin (j + 1)}`. -/
private lemma sl2c_su2_ladder_span (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (hirr : IsUnitaryIrreducible U)
    (J3op Jpop Jmop : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU)
    (hJ3_herm : ∀ u v, ⟪J3op u, v⟫_ℂ = ⟪u, J3op v⟫_ℂ)
    (hcomm_J3_Jm : ∀ v, J3op (Jmop v) - Jmop (J3op v) = -Jmop v)
    (hcomm_Jp_Jm : ∀ v, Jpop (Jmop v) - Jmop (Jpop v) = (2 : ℂ) • J3op v)
    (hJm_iso : ∀ (j : ℕ) (v : SL2CKFinite U hU), v.1 ∈ sl2cIsotypicSubspace U hU j → (Jmop v).1 ∈ sl2cIsotypicSubspace U hU j)
    {j : ℕ} {v₀ : SL2CKFinite U hU} (hv₀_iso : v₀.1 ∈ sl2cIsotypicSubspace U hU j)
    (hv₀_ne : v₀ ≠ 0) (hv₀_J3 : J3op v₀ = (((j : ℝ) / 2 : ℝ) : ℂ) • v₀) (hv₀_Jp : Jpop v₀ = 0) :
    (∀ r : ℕ, ((Jmop ^ r) v₀).1 ∈ sl2cIsotypicSubspace U hU j ∧
      J3op ((Jmop ^ r) v₀) = ((((j : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ)) • ((Jmop ^ r) v₀) ∧
      Jpop ((Jmop ^ (r + 1)) v₀) = (((((r + 1 : ℕ) : ℝ) * ((j : ℝ) - (r : ℝ)) : ℝ) : ℂ)) • ((Jmop ^ r) v₀)) ∧
    ∀ (x : H) (hx : x ∈ sl2cIsotypicSubspace U hU j),
      (⟨x, Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩ : SL2CKFinite U hU) ∈
        Submodule.span ℂ (Set.range fun r : Fin (j + 1) => (Jmop ^ r.1) v₀) := by
  have hladder : ∀ r : ℕ, ((Jmop ^ r) v₀).1 ∈ sl2cIsotypicSubspace U hU j ∧
      J3op ((Jmop ^ r) v₀) = ((((j : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ)) • ((Jmop ^ r) v₀) ∧
      Jpop ((Jmop ^ (r + 1)) v₀) = (((((r + 1 : ℕ) : ℝ) * ((j : ℝ) - (r : ℝ)) : ℝ) : ℂ)) • ((Jmop ^ r) v₀) := by
    intro r; induction r with
    | zero =>
      refine ⟨hv₀_iso, by simpa using hv₀_J3, ?_⟩
      rw [pow_one, pow_zero, Module.End.one_apply, eq_add_of_sub_eq' (hcomm_Jp_Jm v₀),
        hv₀_Jp, map_zero, zero_add, hv₀_J3, smul_smul]
      congr 1; push_cast; ring
    | succ r ih =>
      rcases ih with ⟨hiso_r, hJ3_r, hJp_s⟩
      have hstep : (Jmop ^ (r + 1)) v₀ = Jmop ((Jmop ^ r) v₀) := by rw [pow_succ']; rfl
      have hiso_s : ((Jmop ^ (r + 1)) v₀).1 ∈ sl2cIsotypicSubspace U hU j := by
        rw [hstep]; exact hJm_iso j _ hiso_r
      have hJ3_s : J3op ((Jmop ^ (r + 1)) v₀) = ((((j : ℝ) / 2 - ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • ((Jmop ^ (r + 1)) v₀) := by
        rw [hstep, eq_add_of_sub_eq' (hcomm_J3_Jm ((Jmop ^ r) v₀)), hJ3_r, map_smul]; push_cast; module
      refine ⟨hiso_s, hJ3_s, ?_⟩
      have hstep2 : (Jmop ^ (r + 1 + 1)) v₀ = Jmop ((Jmop ^ (r + 1)) v₀) := by rw [pow_succ']; rfl
      rw [hstep2, eq_add_of_sub_eq' (hcomm_Jp_Jm ((Jmop ^ (r + 1)) v₀)), hJp_s, map_smul, hJ3_s, smul_smul, hstep]
      push_cast; module
  refine ⟨hladder, fun x hx => ?_⟩
  have hne_r : ∀ r : Fin (j + 1), (Jmop ^ r.1) v₀ ≠ 0 := fun ⟨r, hr⟩ => by
    induction r with
    | zero => exact hv₀_ne
    | succ r ih =>
      intro h0; have h1 := (hladder r).2.2; rw [h0, map_zero] at h1
      have hlt : (r : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (by omega)
      have hc : (((((r + 1 : ℕ) : ℝ) * ((j : ℝ) - (r : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) (sub_ne_zero.mpr (ne_of_gt hlt)))
      exact ih (by omega) ((smul_eq_zero.mp h1.symm).resolve_left hc)
  let vecs : Fin (j + 1) → sl2cIsotypicSubspace U hU j := fun r => ⟨((Jmop ^ r.1) v₀).1, (hladder r.1).1⟩
  have hli : LinearIndependent ℂ vecs := linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun r h0 => hne_r r (Subtype.ext (congr_arg (Subtype.val : sl2cIsotypicSubspace U hU j → H) h0))) fun r s hrs => by
      have hH := hJ3_herm ((Jmop ^ r.1) v₀) ((Jmop ^ s.1) v₀)
      rw [(hladder r.1).2.1, (hladder s.1).2.1, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hH
      have hne : ((((j : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ) - (((j : ℝ) / 2 - (s.1 : ℝ) : ℝ) : ℂ)) ≠ 0 := fun h0 =>
        hrs (Fin.ext (Nat.cast_injective (by linarith [Complex.ofReal_injective (sub_eq_zero.mp h0)] : (r.1 : ℝ) = (s.1 : ℝ))))
      exact mul_left_cancel₀ hne (by
        change ((((j : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ) - (((j : ℝ) / 2 - (s.1 : ℝ) : ℝ) : ℂ)) * ⟪(Jmop ^ r.1) v₀, (Jmop ^ s.1) v₀⟫_ℂ = _
        rw [mul_zero]; linear_combination hH)
  have : FiniteDimensional ℂ (sl2cIsotypicSubspace U hU j) := (sl2c_irred_isotypic_finrank_le U hU hirr j).1
  have hspan_top : Submodule.span ℂ (Set.range vecs) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      ((sl2c_irred_isotypic_finrank_le U hU hirr j).2.trans (by rw [finrank_span_eq_card hli, Fintype.card_fin])))
  exact Submodule.span_induction
    (p := fun y _ => (⟨y.1, Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, y.2⟩)⟩ : SL2CKFinite U hU) ∈
      Submodule.span ℂ (Set.range fun r : Fin (j + 1) => (Jmop ^ r.1) v₀))
    (by rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨r, rfl⟩)
    (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun c _ _ ha => Submodule.smul_mem _ c ha)
    (hspan_top.symm ▸ Submodule.mem_top : (⟨x, hx⟩ : sl2cIsotypicSubspace U hU j) ∈ _)

/-- **Canonical Admissible `(𝔰𝔩(2, ℂ), SU(2))`-Module** associated to ANY strongly continuous
topologically irreducible unitary Hilbert-space representation `(H, U)` of `SL(2, ℂ)`. -/
def sl2cIrredToGKModule (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) : SL2CUnitaryGKModule (SL2CKFinite U hU) :=
  let hsm := sl2cKFinite_le_gardingSmooth U hU hirr
  let dJ1 := sl2cDerivLM U hU su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt
  let dJ2 := sl2cDerivLM U hU su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt
  let dJ3 := sl2cDerivLM U hU su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt
  let dK1 := sl2cDerivLM U hU sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt
  let dK2 := sl2cDerivLM U hU sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt
  let dK3 := sl2cDerivLM U hU sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt
  let J1s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dJ1
  let J2s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dJ2
  let J3s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dJ3
  let K1s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dK1
  let K2s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dK2
  let K3s : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U := I • dK3
  let Jps := J1s + I • J2s; let Jms := J1s - I • J2s
  let Kps := K1s + I • K2s; let Kms := K1s - I • K2s
  have hJ1K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (J1s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2c_kfin_rot_mem U hU hirr su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt hv)
  have hJ2K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (J2s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2c_kfin_rot_mem U hU hirr su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt hv)
  have hJ3K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (J3s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2c_kfin_rot_mem U hU hirr su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt hv)
  have hK1K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (K1s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2cKFinite_boost_mem U hU hirr hv).1
  have hK2K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (K2s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2cKFinite_boost_mem U hU hirr hv).2.1
  have hK3K : ∀ (v : H) (hv : v ∈ SL2CKFinite U hU), (K3s ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU := fun v hv =>
    Submodule.smul_mem _ I (sl2cKFinite_boost_mem U hU hirr hv).2.2
  let mkOp (T : SL2CGardingSmooth U →ₗ[ℂ] SL2CGardingSmooth U)
      (hT : ∀ v (hv : v ∈ SL2CKFinite U hU), (T ⟨v, hsm hv⟩).1 ∈ SL2CKFinite U hU) :
      SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU :=
    { toFun := fun v => ⟨(T ⟨v.1, hsm v.2⟩).1, hT v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (congr_arg (Subtype.val : SL2CGardingSmooth U → H) (T.map_add ⟨u.1, hsm u.2⟩ ⟨v.1, hsm v.2⟩))
      map_smul' := fun c v => Subtype.ext (congr_arg (Subtype.val : SL2CGardingSmooth U → H) (T.map_smul c ⟨v.1, hsm v.2⟩)) }
  let J3op := mkOp J3s hJ3K
  let Jpop := mkOp Jps (fun v hv => Submodule.add_mem _ (hJ1K v hv) (Submodule.smul_mem _ I (hJ2K v hv)))
  let Jmop := mkOp Jms (fun v hv => Submodule.sub_mem _ (hJ1K v hv) (Submodule.smul_mem _ I (hJ2K v hv)))
  let K3op := mkOp K3s hK3K
  let Kpop := mkOp Kps (fun v hv => Submodule.add_mem _ (hK1K v hv) (Submodule.smul_mem _ I (hK2K v hv)))
  let Kmop := mkOp Kms (fun v hv => Submodule.sub_mem _ (hK1K v hv) (Submodule.smul_mem _ I (hK2K v hv)))
  have hHerm (γ : ℝ → SL2C) (X : Mat2) (h0 : γ 0 = 1) (ha : ∀ s t, γ (s + t) = γ s * γ t)
      (hc : ContDiff ℝ ∞ fun t => matOfSL2C (γ t)) (hd : HasDerivAt (fun t => matOfSL2C (γ t)) X 0)
      (u v : SL2CKFinite U hU) :
      ⟪I • oneParamDeriv U γ u.1, v.1⟫_ℂ = ⟪u.1, I • oneParamDeriv U γ v.1⟫_ℂ := by
    have hsk := inner_deriv_skew U h0 (sl2cGardingSmooth_hasDerivAt_zero U hU h0 ha hc hd (hsm u.2))
      (sl2cGardingSmooth_hasDerivAt_zero U hU h0 ha hc hd (hsm v.2))
    rw [inner_smul_left, inner_smul_right, Complex.conj_I]; linear_combination -I * hsk
  have hrel := sl2c_matComm_relations
  have hbr_J12 (x) : dJ1 (dJ2 x) - dJ2 (dJ1 x) = dJ3 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt (by rw [one_smul]; exact hrel.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_J23 (x) : dJ2 (dJ3 x) - dJ3 (dJ2 x) = dJ1 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt (by rw [one_smul]; exact hrel.2.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_J31 (x) : dJ3 (dJ1 x) - dJ1 (dJ3 x) = dJ2 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt (by rw [one_smul]; exact hrel.2.2.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_JK11 (x) : dJ1 (dK1 x) - dK1 (dJ1 x) = 0 := by have h := sl2cDerivLM_bracket U hU (c := 0) su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt (by rw [zero_smul]; exact hrel.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_zero, zero_smul] at h; exact h
  have hbr_JK22 (x) : dJ2 (dK2 x) - dK2 (dJ2 x) = 0 := by have h := sl2cDerivLM_bracket U hU (c := 0) su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt (by rw [zero_smul]; exact hrel.2.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_zero, zero_smul] at h; exact h
  have hbr_JK33 (x) : dJ3 (dK3 x) - dK3 (dJ3 x) = 0 := by have h := sl2cDerivLM_bracket U hU (c := 0) su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt (by rw [zero_smul]; exact hrel.2.2.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_zero, zero_smul] at h; exact h
  have hbr_JK12 (x) : dJ1 (dK2 x) - dK2 (dJ1 x) = dK3 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt (by rw [one_smul]; exact hrel.2.2.2.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_JK21 (x) : dJ2 (dK1 x) - dK1 (dJ2 x) = -dK3 x := by simpa using sl2cDerivLM_bracket U hU su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt hrel.2.2.2.2.2.2.2.1 x
  have hbr_JK23 (x) : dJ2 (dK3 x) - dK3 (dJ2 x) = dK1 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt (by rw [one_smul]; exact hrel.2.2.2.2.2.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_JK32 (x) : dJ3 (dK2 x) - dK2 (dJ3 x) = -dK1 x := by simpa using sl2cDerivLM_bracket U hU su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt hrel.2.2.2.2.2.2.2.2.2.1 x
  have hbr_JK31 (x) : dJ3 (dK1 x) - dK1 (dJ3 x) = dK2 x := by have h := sl2cDerivLM_bracket U hU (c := 1) su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt (by rw [one_smul]; exact hrel.2.2.2.2.2.2.2.2.2.2.1) x; dsimp only at h; rw [Complex.ofReal_one, one_smul] at h; exact h
  have hbr_JK13 (x) : dJ1 (dK3 x) - dK3 (dJ1 x) = -dK2 x := by simpa using sl2cDerivLM_bracket U hU su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt hrel.2.2.2.2.2.2.2.2.2.2.2.1 x
  have hbr_KK12 (x) : dK1 (dK2 x) - dK2 (dK1 x) = -dJ3 x := by simpa using sl2cDerivLM_bracket U hU sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt hrel.2.2.2.2.2.2.2.2.2.2.2.2.1 x
  have hbr_KK23 (x) : dK2 (dK3 x) - dK3 (dK2 x) = -dJ1 x := by simpa using sl2cDerivLM_bracket U hU sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
  have hbr_KK31 (x) : dK3 (dK1 x) - dK1 (dK3 x) = -dJ2 x := by simpa using sl2cDerivLM_bracket U hU sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x
  have hI2 : I * I = -1 := Complex.I_mul_I
  have hcomm_J3_Jp (v : SL2CKFinite U hU) : J3op (Jpop v) - Jpop (J3op v) = Jpop v := Subtype.ext <| by
    let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
    change (J3s (Jps x) - Jps (J3s x)).1 = (Jps x).1; refine congr_arg Subtype.val ?_
    have h1 := eq_add_of_sub_eq' (hbr_J31 x); have h2' : dJ3 (dJ2 x) = dJ2 (dJ3 x) - dJ1 x := by rw [eq_add_of_sub_eq' (hbr_J23 x)]; abel
    simp only [Jps, J1s, J2s, J3s, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]; rw [h1, h2']
    simp only [smul_add, smul_sub, smul_smul, hI2]; module
  have hcomm_J3_Jm (v : SL2CKFinite U hU) : J3op (Jmop v) - Jmop (J3op v) = -Jmop v := Subtype.ext <| by
    let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
    change (J3s (Jms x) - Jms (J3s x)).1 = (-Jms x).1; refine congr_arg Subtype.val ?_
    have h1 := eq_add_of_sub_eq' (hbr_J31 x); have h2' : dJ3 (dJ2 x) = dJ2 (dJ3 x) - dJ1 x := by rw [eq_add_of_sub_eq' (hbr_J23 x)]; abel
    simp only [Jms, J1s, J2s, J3s, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]; rw [h1, h2']
    simp only [smul_add, smul_sub, smul_smul, hI2]; module
  have hcomm_Jp_Jm (v : SL2CKFinite U hU) : Jpop (Jmop v) - Jmop (Jpop v) = (2 : ℂ) • J3op v := Subtype.ext <| by
    let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
    change (Jps (Jms x) - Jms (Jps x)).1 = ((2 : ℂ) • J3s x).1; refine congr_arg Subtype.val ?_
    simp only [Jps, Jms, J1s, J2s, J3s, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_add, map_sub, map_smul]; rw [eq_add_of_sub_eq' (hbr_J12 x)]
    simp only [smul_add, smul_sub, smul_smul, hI2]; module
  have hJ3_herm : ∀ u v : SL2CKFinite U hU, ⟪J3op u, v⟫_ℂ = ⟪u, J3op v⟫_ℂ :=
    hHerm _ _ su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt
  have hJp_adj (u v : SL2CKFinite U hU) : ⟪Jpop u, v⟫_ℂ = ⟪u, Jmop v⟫_ℂ := by
    change ⟪I • oneParamDeriv U (fun t => (su2Rot1 t).1) u.1 + I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) u.1), v.1⟫_ℂ =
      ⟪u.1, I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 - I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1)⟫_ℂ
    rw [inner_add_left, inner_sub_right,
      hHerm _ _ su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt u v,
      inner_smul_left, Complex.conj_I,
      hHerm _ _ su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt u v]
    simp only [inner_smul_right]; ring
  have hJ3_iso (k : ℕ) (x : SL2CKFinite U hU) (hx : x.1 ∈ sl2cIsotypicSubspace U hU k) : (J3op x).1 ∈ sl2cIsotypicSubspace U hU k :=
    Submodule.smul_mem _ _ (sl2cIsotypicSubspace_su2_deriv_mem U hU hirr su2Rot3_zero hx
      (sl2cGardingSmooth_hasDerivAt_zero U hU su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt (hsm x.2)))
  have hJp_iso (k : ℕ) (x : SL2CKFinite U hU) (hx : x.1 ∈ sl2cIsotypicSubspace U hU k) : (Jpop x).1 ∈ sl2cIsotypicSubspace U hU k :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (sl2cIsotypicSubspace_su2_deriv_mem U hU hirr su2Rot1_zero hx
      (sl2cGardingSmooth_hasDerivAt_zero U hU su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt (hsm x.2))))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (sl2cIsotypicSubspace_su2_deriv_mem U hU hirr su2Rot2_zero hx
        (sl2cGardingSmooth_hasDerivAt_zero U hU su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt (hsm x.2)))))
  have hJm_iso (k : ℕ) (x : SL2CKFinite U hU) (hx : x.1 ∈ sl2cIsotypicSubspace U hU k) : (Jmop x).1 ∈ sl2cIsotypicSubspace U hU k :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (sl2cIsotypicSubspace_su2_deriv_mem U hU hirr su2Rot1_zero hx
      (sl2cGardingSmooth_hasDerivAt_zero U hU su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt (hsm x.2))))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (sl2cIsotypicSubspace_su2_deriv_mem U hU hirr su2Rot2_zero hx
        (sl2cGardingSmooth_hasDerivAt_zero U hU su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt (hsm x.2)))))
  have hhw_Jp0 (j : ℕ) (v : SL2CKFinite U hU) (hv : v.1 ∈ sl2cHighestWeightSubspace U hU j) : Jpop v = 0 := by
    have hv_iso := sl2c_hw_le_iso U hU j hv
    have hJ3_v : J3op v = (((j : ℝ) / 2 : ℝ) : ℂ) • v := Subtype.ext <| by
      have h := sl2c_J3_on_matUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ v.1
      rw [(mem_sl2cHighestWeightSubspace).mp hv] at h
      change I • oneParamDeriv U (fun t => (su2Rot3 t).1) v.1 = (((j : ℝ) / 2 : ℝ) : ℂ) • v.1
      simpa using h
    have hJ3_Jp : J3op (Jpop v) = ((((j : ℝ) / 2 + 1 : ℝ) : ℂ)) • Jpop v := by
      rw [eq_add_of_sub_eq' (hcomm_J3_Jp v), hJ3_v, map_smul]; push_cast; module
    have hsum : (Jpop v).1 = ∑ r : Fin (j + 1), su2MatUnit U hU j r r (Jpop v).1 := by
      rw [sum_su2MatUnit_diag_eq_isotypic U hU]; exact ((mem_sl2cIsotypicSubspace).mp (hJp_iso j v hv_iso)).symm
    have hself : ⟪(Jpop v).1, (Jpop v).1⟫_ℂ = 0 := by
      rw [show ⟪(Jpop v).1, (Jpop v).1⟫_ℂ = ⟪(Jpop v).1, ∑ r : Fin (j + 1), su2MatUnit U hU j r r (Jpop v).1⟫_ℂ from
        congr_arg _ hsum, inner_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr_mem : su2MatUnit U hU j r r (Jpop v).1 ∈ SL2CKFinite U hU :=
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, by
          rw [SetLike.mem_coe, mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U hU,
            Finset.sum_eq_single r (fun p _ hpr => by rw [su2MatUnit_comp, if_neg hpr]) (by simp),
            su2MatUnit_comp, if_pos rfl]⟩)
      let wr : SL2CKFinite U hU := ⟨su2MatUnit U hU j r r (Jpop v).1, hr_mem⟩
      have hH := hJ3_herm (Jpop v) wr
      rw [hJ3_Jp, show J3op wr = ((((j : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) • wr from
        Subtype.ext (sl2c_J3_on_matUnit U hU j r r (Jpop v).1),
        inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hH
      have hne : ((((j : ℝ) / 2 + 1 : ℝ) : ℂ) - (((j : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) ≠ 0 := fun h0 => by
        linarith [Complex.ofReal_injective (sub_eq_zero.mp h0), Nat.cast_nonneg (α := ℝ) r.1]
      exact mul_left_cancel₀ hne (by
        change ((((j : ℝ) / 2 + 1 : ℝ) : ℂ) - (((j : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) * ⟪Jpop v, wr⟫_ℂ = _
        rw [mul_zero]; linear_combination hH)
    exact Subtype.ext (inner_self_eq_zero (𝕜 := ℂ) |>.mp hself)
  have hsu2_span : Submodule.span ℂ {w : SL2CKFinite U hU | ∃ (n r : ℕ) (v : SL2CKFinite U hU),
      J3op v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ Jpop v = 0 ∧ w = (Jmop ^ r) v} = ⊤ := by
    refine eq_top_iff.mpr fun w _ => Submodule.span_induction
      (p := fun x hx => (⟨x, hx⟩ : SL2CKFinite U hU) ∈ Submodule.span ℂ
        {y : SL2CKFinite U hU | ∃ (n r : ℕ) (v : SL2CKFinite U hU),
          J3op v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ Jpop v = 0 ∧ y = (Jmop ^ r) v})
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c _ _ ha => Submodule.smul_mem _ c ha) w.2
    rintro x ⟨_, ⟨j, rfl⟩, hx⟩
    by_cases hhw_bot : sl2cHighestWeightSubspace U hU j = ⊥
    · have : (⟨x, Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩ : SL2CKFinite U hU) = 0 :=
        Subtype.ext (sl2c_iso_eq_bot_of_hw_eq_bot U hU j hhw_bot hx)
      rw [this]; exact Submodule.zero_mem _
    · obtain ⟨v₀H, hv₀_hw, hv₀_ne⟩ : ∃ y ∈ sl2cHighestWeightSubspace U hU j, y ≠ 0 := by
        by_contra h; push Not at h; exact hhw_bot (eq_bot_iff.mpr h)
      have hv₀_iso := sl2c_hw_le_iso U hU j hv₀_hw
      let v₀ : SL2CKFinite U hU := ⟨v₀H, Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, hv₀_iso⟩)⟩
      have hv₀_J3 : J3op v₀ = (((j : ℝ) / 2 : ℝ) : ℂ) • v₀ := Subtype.ext <| by
        have h := sl2c_J3_on_matUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ v₀H
        rw [(mem_sl2cHighestWeightSubspace).mp hv₀_hw] at h
        change I • oneParamDeriv U (fun t => (su2Rot3 t).1) v₀H = (((j : ℝ) / 2 : ℝ) : ℂ) • v₀H
        simpa using h
      have hv₀_Jp : Jpop v₀ = 0 := hhw_Jp0 j v₀ hv₀_hw
      have hsp := (sl2c_su2_ladder_span U hU hirr J3op Jpop Jmop hJ3_herm hcomm_J3_Jm hcomm_Jp_Jm hJm_iso
        hv₀_iso (fun h => hv₀_ne (congr_arg Subtype.val h)) hv₀_J3 hv₀_Jp).2 x hx
      exact Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨j, r.1, v₀, hv₀_J3, hv₀_Jp, rfl⟩) hsp
  have hP_comp_ne {k m : ℕ} (hkm : k ≠ m) (y : H) :
      su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) k
        (su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m y) = 0 := by
    rw [← sum_su2MatUnit_diag_eq_isotypic U hU k, ← sum_su2MatUnit_diag_eq_isotypic U hU m]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun s _ => su2MatUnit_comp_ne U hU hkm r r s s y
  have hhw_le (j : ℕ) (v : SL2CKFinite U hU)
      (hJ3 : J3op v = (((j : ℝ) / 2 : ℝ) : ℂ) • v) (hJp : Jpop v = 0) :
      v.1 ∈ sl2cHighestWeightSubspace U hU j := by
    have hv_sum : ∀ y : H, y ∈ SL2CKFinite U hU →
        ∃ (R : ℕ), y = ∑ m ∈ Finset.range R, su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m y := fun y hy =>
      Submodule.span_induction
        (by rintro x ⟨_, ⟨m, rfl⟩, hxm⟩
            refine ⟨m + 1, ?_⟩
            rw [Finset.sum_eq_single m (fun k _ hkm => by
              rw [← (mem_sl2cIsotypicSubspace).mp hxm, hP_comp_ne hkm])
              (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h), (mem_sl2cIsotypicSubspace).mp hxm])
        ⟨0, by simp⟩
        (by rintro a b _ _ ⟨Ra, ha⟩ ⟨Rb, hb⟩
            have hext (z : H) (Rz R' : ℕ) (hle : Rz ≤ R')
                (hz : z = ∑ m ∈ Finset.range Rz, su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m z) :
                z = ∑ m ∈ Finset.range R', su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m z := by
              conv_lhs => rw [hz]
              exact Finset.sum_subset (Finset.range_mono hle) fun m _ hmn => by
                conv_lhs => rw [hz]
                rw [map_sum]; exact Finset.sum_eq_zero fun k hk => hP_comp_ne (fun (h : m = k) => hmn (h ▸ hk)) z
            refine ⟨max Ra Rb, ?_⟩
            simp_rw [map_add]; rw [Finset.sum_add_distrib]
            exact congr_arg₂ (· + ·) (hext a Ra (max Ra Rb) (le_max_left _ _) ha) (hext b Rb (max Ra Rb) (le_max_right _ _) hb))
        (by rintro c a _ ⟨Ra, ha⟩; exact ⟨Ra, by simp_rw [map_smul]; rw [← Finset.smul_sum, ← ha]⟩) hy
    obtain ⟨R, hv_eq⟩ := hv_sum v.1 v.2
    have hP_proj (m : ℕ) : su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1 =
        if m = j then su2MatUnit U hU j ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩ v.1 else 0 := by
      have hm_mem : su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1 ∈ SL2CKFinite U hU :=
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨m, ⟨v.1, rfl⟩⟩)
      have hcomm_iso (T : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU)
          (hT_iso : ∀ k (x : SL2CKFinite U hU), x.1 ∈ sl2cIsotypicSubspace U hU k → (T x).1 ∈ sl2cIsotypicSubspace U hU k) :
          (T ⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1, hm_mem⟩).1 =
            su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m (T v).1 := by
        have hv_eq' : v = ∑ k ∈ Finset.range R,
            (⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) k v.1,
              Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨v.1, rfl⟩⟩)⟩ : SL2CKFinite U hU) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hv_eq)
        conv_rhs => rw [hv_eq', map_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
        have hkill (k : ℕ) (hmk : m ≠ k) :
            su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m
              (T ⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) k v.1,
                Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨v.1, rfl⟩⟩)⟩).1 = 0 := by
          rw [← (mem_sl2cIsotypicSubspace).mp (hT_iso k _ ⟨v.1, rfl⟩), hP_comp_ne hmk]
        by_cases hmR : m ∈ Finset.range R
        · rw [Finset.sum_eq_single m (fun k _ hkm => hkill k (Ne.symm hkm)) (fun h => absurd hmR h),
            (mem_sl2cIsotypicSubspace).mp (hT_iso m _ ⟨v.1, rfl⟩)]
        · have hzero : su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1 = 0 := by
            conv_lhs => rw [hv_eq]
            rw [map_sum]; exact Finset.sum_eq_zero fun k hk => hP_comp_ne (fun (h : m = k) => hmR (h ▸ hk)) v.1
          rw [show (⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1, hm_mem⟩ : SL2CKFinite U hU) = 0 from Subtype.ext hzero,
            map_zero]
          exact (Finset.sum_eq_zero fun k hk => hkill k (fun h => hmR (h ▸ hk))).symm
      let vm : SL2CKFinite U hU := ⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1, hm_mem⟩
      have hJ3_vm : J3op vm = (((j : ℝ) / 2 : ℝ) : ℂ) • vm := Subtype.ext <| by
        rw [hcomm_iso J3op hJ3_iso, hJ3, Submodule.coe_smul_of_tower, map_smul]; rfl
      have hJp_vm : Jpop vm = 0 := Subtype.ext <| by rw [hcomm_iso Jpop hJp_iso, hJp]; simp
      have hmu_zero (r : Fin (m + 1)) (hne : (m : ℝ) / 2 - (r.1 : ℝ) ≠ (j : ℝ) / 2) : su2MatUnit U hU m r r v.1 = 0 := by
        have hcomp : su2MatUnit U hU m r r vm.1 = su2MatUnit U hU m r r v.1 := by
          change su2MatUnit U hU m r r (su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) m v.1) = _
          rw [← sum_su2MatUnit_diag_eq_isotypic U hU m, map_sum, Finset.sum_eq_single r
            (fun p _ hpr => by rw [su2MatUnit_comp, if_neg (Ne.symm hpr)]) (by simp),
            su2MatUnit_comp, if_pos rfl]
        have hr_mem : su2MatUnit U hU m r r v.1 ∈ SL2CKFinite U hU :=
          Submodule.subset_span (Set.mem_iUnion.mpr ⟨m, by
            rw [SetLike.mem_coe, mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U hU,
              Finset.sum_eq_single r (fun p _ hpr => by rw [su2MatUnit_comp, if_neg hpr]) (by simp),
              su2MatUnit_comp, if_pos rfl]⟩)
        let wr : SL2CKFinite U hU := ⟨su2MatUnit U hU m r r v.1, hr_mem⟩
        have hH := hJ3_herm vm wr
        rw [hJ3_vm, show J3op wr = ((((m : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) • wr from
          Subtype.ext (sl2c_J3_on_matUnit U hU m r r v.1),
          inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hH
        have hneC : ((((j : ℝ) / 2 : ℝ) : ℂ) - (((m : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) ≠ 0 :=
          fun h0 => hne (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm
        have hin0 : ⟪vm.1, wr.1⟫_ℂ = 0 := mul_left_cancel₀ hneC (by
          change ((((j : ℝ) / 2 : ℝ) : ℂ) - (((m : ℝ) / 2 - (r.1 : ℝ) : ℝ) : ℂ)) * ⟪vm, wr⟫_ℂ = _
          rw [mul_zero]; linear_combination hH)
        exact inner_self_eq_zero (𝕜 := ℂ) |>.mp (by
          rw [← hcomp]; change ⟪su2MatUnit U hU m r r vm.1, su2MatUnit U hU m r r vm.1⟫_ℂ = 0
          rw [su2MatUnit_adj, su2MatUnit_comp, if_pos rfl, hcomp]; exact inner_eq_zero_symm.mp hin0)
      split_ifs with hmj
      · subst hmj
        rw [← sum_su2MatUnit_diag_eq_isotypic U hU m, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩
          (fun r _ hr0 => hmu_zero r (by
            have : (0 : ℝ) < (r.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h)))
            linarith)) (by simp)]
      · by_contra hvm_ne
        have hhw_ne : sl2cHighestWeightSubspace U hU m ≠ ⊥ := fun hbot =>
          hvm_ne (sl2c_iso_eq_bot_of_hw_eq_bot U hU m hbot ⟨v.1, rfl⟩)
        have hex_r : ∃ r : Fin (m + 1), (m : ℝ) / 2 - (r.1 : ℝ) = (j : ℝ) / 2 := by
          by_contra hall; push Not at hall; apply hvm_ne
          rw [← sum_su2MatUnit_diag_eq_isotypic U hU m]; exact Finset.sum_eq_zero fun r _ => hmu_zero r (hall r)
        obtain ⟨r, hr_eq⟩ := hex_r
        have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun hr0 => hmj (by
          have : (m : ℝ) = (j : ℝ) := by rw [hr0] at hr_eq; push_cast at hr_eq; linarith
          exact_mod_cast this)
        obtain ⟨v₀H, hv₀_hw, hv₀_ne⟩ : ∃ y ∈ sl2cHighestWeightSubspace U hU m, y ≠ 0 := by
          by_contra h; push Not at h; exact hhw_ne (eq_bot_iff.mpr h)
        have hv₀_iso := sl2c_hw_le_iso U hU m hv₀_hw
        let v₀ : SL2CKFinite U hU := ⟨v₀H, Submodule.subset_span (Set.mem_iUnion.mpr ⟨m, hv₀_iso⟩)⟩
        have hv₀_J3 : J3op v₀ = (((m : ℝ) / 2 : ℝ) : ℂ) • v₀ := Subtype.ext <| by
          have h := sl2c_J3_on_matUnit U hU m ⟨0, Nat.succ_pos m⟩ ⟨0, Nat.succ_pos m⟩ v₀H
          rw [(mem_sl2cHighestWeightSubspace).mp hv₀_hw] at h
          change I • oneParamDeriv U (fun t => (su2Rot3 t).1) v₀H = (((m : ℝ) / 2 : ℝ) : ℂ) • v₀H
          simpa using h
        have hv₀_Jp : Jpop v₀ = 0 := hhw_Jp0 m v₀ hv₀_hw
        rcases sl2c_su2_ladder_span U hU hirr J3op Jpop Jmop hJ3_herm hcomm_J3_Jm hcomm_Jp_Jm hJm_iso
          hv₀_iso (fun h => hv₀_ne (congr_arg Subtype.val h)) hv₀_J3 hv₀_Jp with ⟨hlad, hsp⟩
        have horth_vecs (q : Fin (m + 1)) : ⟪(Jmop ^ q.1) v₀, vm⟫_ℂ = 0 := by
          by_cases hqr : q = r
          · subst hqr
            have hq1 : q.1 = (q.1 - 1) + 1 := by omega
            have hstep : (Jmop ^ q.1) v₀ = Jmop ((Jmop ^ (q.1 - 1)) v₀) := by rw [hq1, pow_succ']; rfl
            rw [hstep, ← inner_conj_symm, ← hJp_adj, inner_conj_symm, hJp_vm, inner_zero_right]
          · have hH := hJ3_herm ((Jmop ^ q.1) v₀) vm
            rw [(hlad q.1).2.1, hJ3_vm, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hH
            have hne : ((((m : ℝ) / 2 - (q.1 : ℝ) : ℝ) : ℂ) - (((j : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := fun h0 =>
              hqr (Fin.ext (Nat.cast_injective (by linarith [Complex.ofReal_injective (sub_eq_zero.mp h0), hr_eq] : (q.1 : ℝ) = (r.1 : ℝ))))
            exact mul_left_cancel₀ hne (by rw [mul_zero]; linear_combination hH)
        have hself0 : ⟪vm, vm⟫_ℂ = 0 := Submodule.span_induction
          (p := fun y _ => ⟪y, vm⟫_ℂ = 0)
          (by rintro _ ⟨q, rfl⟩; exact horth_vecs q) (by simp)
          (fun _ _ _ _ ha hb => by simp [inner_add_left, ha, hb])
          (fun c _ _ ha => by simp [inner_smul_left, ha]) (hsp vm.1 ⟨v.1, rfl⟩)
        exact hvm_ne (congr_arg Subtype.val (inner_self_eq_zero (𝕜 := ℂ) |>.mp hself0))
    rw [hv_eq]
    by_cases hjR : j ∈ Finset.range R
    · rw [Finset.sum_eq_single j (fun m _ hmj => by rw [hP_proj m, if_neg hmj]) (fun h => absurd hjR h),
        hP_proj j, if_pos rfl]; exact ⟨v.1, rfl⟩
    · rw [Finset.sum_eq_zero fun m hm => by rw [hP_proj m, if_neg (fun (h : m = j) => hjR (h ▸ hm))]]
      exact Submodule.zero_mem _
  { J3 := J3op, Jp := Jpop, Jm := Jmop, K3 := K3op, Kp := Kpop, Km := Kmop
    J3_herm := hJ3_herm, Jp_adj := hJp_adj
    K3_herm := hHerm _ _ sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt
    Kp_adj := fun u v => by
      change ⟪I • oneParamDeriv U sl2cBoost1 u.1 + I • (I • oneParamDeriv U sl2cBoost2 u.1), v.1⟫_ℂ =
        ⟪u.1, I • oneParamDeriv U sl2cBoost1 v.1 - I • (I • oneParamDeriv U sl2cBoost2 v.1)⟫_ℂ
      rw [inner_add_left, inner_sub_right,
        hHerm _ _ sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt u v,
        inner_smul_left, Complex.conj_I,
        hHerm _ _ sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt u v]
      simp only [inner_smul_right]; ring
    comm_J3_Jp := hcomm_J3_Jp, comm_J3_Jm := hcomm_J3_Jm, comm_Jp_Jm := hcomm_Jp_Jm
    comm_J3_K3 := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (J3s (K3s x) - K3s (J3s x)).1 = (0 : SL2CGardingSmooth U).1; refine congr_arg Subtype.val ?_
      simp only [J3s, K3s, LinearMap.smul_apply, map_smul]; rw [sub_eq_zero.mp (hbr_JK33 x), sub_self]
    comm_J3_Kp := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (J3s (Kps x) - Kps (J3s x)).1 = (Kps x).1; refine congr_arg Subtype.val ?_
      simp only [J3s, Kps, K1s, K2s, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [eq_add_of_sub_eq' (hbr_JK31 x), eq_add_of_sub_eq' (hbr_JK32 x)]
      simp only [smul_add, smul_neg, smul_smul, hI2]; module
    comm_J3_Km := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (J3s (Kms x) - Kms (J3s x)).1 = (-Kms x).1; refine congr_arg Subtype.val ?_
      simp only [J3s, Kms, K1s, K2s, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [eq_add_of_sub_eq' (hbr_JK31 x), eq_add_of_sub_eq' (hbr_JK32 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_Jp_K3 := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jps (K3s x) - K3s (Jps x)).1 = (-Kps x).1; refine congr_arg Subtype.val ?_
      simp only [Jps, J1s, J2s, K3s, Kps, K1s, K2s, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [eq_add_of_sub_eq' (hbr_JK13 x), eq_add_of_sub_eq' (hbr_JK23 x)]
      simp only [smul_add, smul_neg, smul_smul, hI2]; module
    comm_Jm_K3 := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jms (K3s x) - K3s (Jms x)).1 = (Kms x).1; refine congr_arg Subtype.val ?_
      simp only [Jms, J1s, J2s, K3s, Kms, K1s, K2s, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [eq_add_of_sub_eq' (hbr_JK13 x), eq_add_of_sub_eq' (hbr_JK23 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_Jp_Kp := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jps (Kps x) - Kps (Jps x)).1 = (0 : SL2CGardingSmooth U).1; refine congr_arg Subtype.val ?_
      simp only [Jps, Kps, J1s, J2s, K1s, K2s, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [sub_eq_zero.mp (hbr_JK11 x), sub_eq_zero.mp (hbr_JK22 x), eq_add_of_sub_eq' (hbr_JK12 x), eq_add_of_sub_eq' (hbr_JK21 x)]
      simp only [smul_add, smul_neg, smul_smul, hI2]; module
    comm_Jm_Km := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jms (Kms x) - Kms (Jms x)).1 = (0 : SL2CGardingSmooth U).1; refine congr_arg Subtype.val ?_
      simp only [Jms, Kms, J1s, J2s, K1s, K2s, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [sub_eq_zero.mp (hbr_JK11 x), sub_eq_zero.mp (hbr_JK22 x), eq_add_of_sub_eq' (hbr_JK12 x), eq_add_of_sub_eq' (hbr_JK21 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_Jp_Km := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jps (Kms x) - Kms (Jps x)).1 = ((2 : ℂ) • K3s x).1; refine congr_arg Subtype.val ?_
      simp only [Jps, Kms, J1s, J2s, K1s, K2s, K3s, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul]
      rw [sub_eq_zero.mp (hbr_JK11 x), sub_eq_zero.mp (hbr_JK22 x), eq_add_of_sub_eq' (hbr_JK12 x), eq_add_of_sub_eq' (hbr_JK21 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_Jm_Kp := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Jms (Kps x) - Kps (Jms x)).1 = ((-2 : ℂ) • K3s x).1; refine congr_arg Subtype.val ?_
      simp only [Jms, Kps, J1s, J2s, K1s, K2s, K3s, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul]
      rw [sub_eq_zero.mp (hbr_JK11 x), sub_eq_zero.mp (hbr_JK22 x), eq_add_of_sub_eq' (hbr_JK12 x), eq_add_of_sub_eq' (hbr_JK21 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_K3_Kp := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (K3s (Kps x) - Kps (K3s x)).1 = (-Jps x).1; refine congr_arg Subtype.val ?_
      have h2' : dK3 (dK2 x) = dK2 (dK3 x) + dJ1 x := by rw [eq_add_of_sub_eq' (hbr_KK23 x)]; abel
      simp only [K3s, Kps, K1s, K2s, Jps, J1s, J2s, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      rw [eq_add_of_sub_eq' (hbr_KK31 x), h2']
      simp only [smul_add, smul_neg, smul_smul, hI2]; module
    comm_K3_Km := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (K3s (Kms x) - Kms (K3s x)).1 = (Jms x).1; refine congr_arg Subtype.val ?_
      have h2' : dK3 (dK2 x) = dK2 (dK3 x) + dJ1 x := by rw [eq_add_of_sub_eq' (hbr_KK23 x)]; abel
      simp only [K3s, Kms, K1s, K2s, Jms, J1s, J2s, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [eq_add_of_sub_eq' (hbr_KK31 x), h2']
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    comm_Kp_Km := fun v => Subtype.ext <| by
      let x : SL2CGardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Kps (Kms x) - Kms (Kps x)).1 = ((-2 : ℂ) • J3s x).1; refine congr_arg Subtype.val ?_
      simp only [Kps, Kms, K1s, K2s, J3s, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul]; rw [eq_add_of_sub_eq' (hbr_KK12 x)]
      simp only [smul_add, smul_sub, smul_neg, smul_smul, hI2]; module
    highestWeightSpace_finDim := fun n => by
      have : FiniteDimensional ℂ (sl2cHighestWeightSubspace U hU n) := (sl2c_irred_highestWeight_finrank_le_one U hU hirr n).1
      let f : (LinearMap.ker (J3op - (((n : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker Jpop :
          Submodule ℂ (SL2CKFinite U hU)) →ₗ[ℂ] sl2cHighestWeightSubspace U hU n :=
        { toFun := fun v => ⟨v.1.1, hhw_le n v.1 (sub_eq_zero.mp v.2.1) v.2.2⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact FiniteDimensional.of_injective f fun u v huv =>
        Subtype.ext (Subtype.ext (congr_arg (Subtype.val : sl2cHighestWeightSubspace U hU n → H) huv))
    su2_span := hsu2_span }

lemma sl2cIrredToGKModule_hasDerivAt_boost3 (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (hirr : IsUnitaryIrreducible U)
    (v : SL2CKFinite U hU) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (sl2cBoost3 t) v.1)
      (U (sl2cBoost3 t₀) ((-I) • (sl2cIrredToGKModule U hU hirr).K3 v).1) t₀ := by
  have heq : ((-I) • (sl2cIrredToGKModule U hU hirr).K3 v).1 = oneParamDeriv U sl2cBoost3 v.1 := by
    change (-I) • (I • oneParamDeriv U sl2cBoost3 v.1) = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [heq]
  exact (sl2cGardingSmooth_hasDerivAt U hU sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff
    sl2cBoost3_hasDerivAt (sl2cKFinite_le_gardingSmooth U hU hirr v.2)).1 t₀

lemma sl2cIrredToGKModule_hasDerivAt_rot3 (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (hirr : IsUnitaryIrreducible U)
    (v : SL2CKFinite U hU) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (su2Rot3 t).1 v.1)
      (U (su2Rot3 t₀).1 ((-I) • (sl2cIrredToGKModule U hU hirr).J3 v).1) t₀ := by
  have heq : ((-I) • (sl2cIrredToGKModule U hU hirr).J3 v).1 = oneParamDeriv U (fun t => (su2Rot3 t).1) v.1 := by
    change (-I) • (I • oneParamDeriv U (fun t => (su2Rot3 t).1) v.1) = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [heq]
  exact (sl2cGardingSmooth_hasDerivAt U hU su2Rot3_zero su2Rot3_add su2Rot3_contDiff
    su2Rot3_hasDerivAt (sl2cKFinite_le_gardingSmooth U hU hirr v.2)).1 t₀

lemma sl2cIrredToGKModule_hasDerivAt_rot2 (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v) (hirr : IsUnitaryIrreducible U)
    (v : SL2CKFinite U hU) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (su2Rot2 t).1 v.1)
      (U (su2Rot2 t₀).1 ((-(1 / 2 : ℂ)) • ((sl2cIrredToGKModule U hU hirr).Jp v -
        (sl2cIrredToGKModule U hU hirr).Jm v)).1) t₀ := by
  have heq : ((-(1 / 2 : ℂ)) • ((sl2cIrredToGKModule U hU hirr).Jp v -
      (sl2cIrredToGKModule U hU hirr).Jm v)).1 = oneParamDeriv U (fun t => (su2Rot2 t).1) v.1 := by
    change (-(1 / 2 : ℂ)) • ((I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 +
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1)) -
      (I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 -
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1))) = _
    have hI2 : I * I = -1 := Complex.I_mul_I
    simp only [smul_smul, hI2]; module
  rw [heq]
  exact (sl2cGardingSmooth_hasDerivAt U hU su2Rot2_zero su2Rot2_add su2Rot2_contDiff
    su2Rot2_hasDerivAt (sl2cKFinite_le_gardingSmooth U hU hirr v.2)).1 t₀

end SL2CGKOps

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
