/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Representations.SUNExteriorAndSymRepBridge
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem
import EverythingIsALie.Lie.Anomalies.IsKillingWeylAnomalyComplete

/-!
# Universal Arbitrary-Weight `SU(N)` Cubic Anomaly Trace Bridge

Proves the Banks–Georgi / Okubo cubic anomaly trace theorem uniformly for every `N ≥ 3`,
every finite-dimensional irreducible `sl_N(ℂ)`-module `M` with dominant integral highest weight
`λ` on the standard upper-triangular base `slNPosBase N`, and every off-Cartan triple
`X, Y, Z : SpecialLinear.sl (Fin N) ℂ`:
$$\operatorname{Tr}_M\bigl(\rho(X)\rho(Y)\rho(Z) + \rho(Y)\rho(X)\rho(Z)\bigr)
  = A(\lambda) \cdot \operatorname{Tr}_{\mathbb{C}^N}(X Y Z + Y X Z),$$
where `A(λ) = suCubicAnomaly N λ` is the exact highest-weight closed form in
`HighestWeightAnomalyIndices`.
-/

namespace EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.SUNExteriorAndSymRepBridge
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. All-`N` `IsKilling ℂ (SL N)`, Diagonal Cartan, `P_{ij}` Generators, and Standard Base -/
private lemma sl_trace_zero {N : ℕ} (X : SL N) : ∑ i : Fin N, X.val i i = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp X.2
private lemma sl_sum_val {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SL N) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((f a).val + ·) ih
private lemma sum_Ico_telescope {α : Type*} [AddCommGroup α] (f : ℕ → α) {a b : ℕ} (hab : a ≤ b) : ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b with | zero => simp [Nat.le_zero.mp hab] | succ n ih => rcases eq_or_lt_of_le hab with rfl | hlt; · simp
                                                                      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; abel
private lemma sum_filter_Ico {α : Type*} [AddCommMonoid α] {N : ℕ} {i j : Fin N} (f : ℕ → α) : ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), f k.1 = ∑ m ∈ Finset.Ico i.1 j.1, f m :=
  Finset.sum_bij (fun k _ => k.1) (fun _ hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, by have := Finset.mem_Ico.mp hm; have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩) (fun _ _ => rfl)
private lemma single_mul_single_eq {N : ℕ} (a b c d : Fin N) : Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) = if b = c then Matrix.single a d 1 else 0 := by
  by_cases hbc : b = c <;> [ (subst hbc; simp [Matrix.single_mul_single_same]); (rw [if_neg hbc]; ext r s; rw [Matrix.mul_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun k _ => by by_cases hkb : k = b <;> [ (subst hkb; simp [Matrix.single, Ne.symm hbc]); simp [Matrix.single, Ne.symm hkb] ]) ]
private lemma sl_single_ne_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) : SpecialLinear.single i j hij (1 : ℂ) ≠ 0 := fun h0 => by have hv : (Matrix.single i j (1 : ℂ)) i j = 0 := congrArg (fun X : SL N => X.val i j) h0; simp [Matrix.single] at hv
private lemma rhoWeight_rev_C (N : ℕ) (i : Fin N) : rhoWeight N (Fin.rev i) = -rhoWeight N i := by
  have hq : ((Fin.rev i : ℕ) : ℚ) + (i : ℚ) + 1 = (N : ℚ) := by exact_mod_cast (show (Fin.rev i : ℕ) + i.1 + 1 = N by simp [Fin.val_rev]; omega)
  simp only [rhoWeight]; linarith
private lemma sum_rhoWeight_zero_C (N : ℕ) : ∑ i : Fin N, (rhoWeight N i : ℂ) = 0 := by exact_mod_cast (show ∑ i : Fin N, rhoWeight N i = 0 by have h := (Equiv.sum_comp Fin.revPerm (rhoWeight N)).symm; simp only [Fin.revPerm_apply, rhoWeight_rev_C, Finset.sum_neg_distrib] at h; linarith)
private lemma sum_rhoWeight_cube_zero_C (N : ℕ) : ∑ i : Fin N, (rhoWeight N i : ℂ) ^ 3 = 0 := by exact_mod_cast (show ∑ i : Fin N, (rhoWeight N i) ^ 3 = 0 by have h := (Equiv.sum_comp Fin.revPerm (fun i => (rhoWeight N i) ^ 3)).symm; simp only [Fin.revPerm_apply, show ∀ i : Fin N, (rhoWeight N (Fin.rev i)) ^ 3 = -(rhoWeight N i) ^ 3 from fun i => by rw [rhoWeight_rev_C]; ring, Finset.sum_neg_distrib] at h; linarith)
/-- `SpecialLinear.sl (Fin N) ℂ` satisfies Mathlib's `LieAlgebra.IsKilling ℂ` for every `N : ℕ`. -/
instance slN_isKilling (N : ℕ) : LieAlgebra.IsKilling ℂ (SL N) := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩; by_cases hN : 2 ≤ N
  · have hA0 : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.2
    let Astar : SL N := ⟨A.valᴴ, LinearMap.mem_ker.mpr <| by change Matrix.trace A.valᴴ = 0; rw [Matrix.trace_conjTranspose, hA0, star_zero]⟩
    have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by have h0 := hA Astar; change LinearMap.trace ℂ (SL N) (LieAlgebra.ad ℂ (SL N) Astar * LieAlgebra.ad ℂ (SL N) A) = 0 at h0; rw [(slAdjointRep_quadTrace hN Astar A).1, Matrix.trace_mul_comm] at h0; exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hre : ∑ i : Fin N, ∑ j : Fin N, ‖A.val i j‖ ^ 2 = 0 := by
      have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
      rw [Matrix.trace, Complex.re_sum] at h0; refine (Finset.sum_congr rfl fun i _ => ?_).trans h0; rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj']; norm_cast]; exact (Complex.ofReal_re _).symm
    apply Subtype.ext; ext i j; have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i); exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))
  · apply Subtype.ext; ext i j; match N, hN with | 0, _ => exact Fin.elim0 i | 1, _ => have htr := sl_trace_zero A; rw [Fin.sum_univ_one] at htr; rw [Fin.eq_zero i, Fin.eq_zero j]; exact htr | _ + 2, hN => omega
private lemma slCartanSub_bracket_zero {N : ℕ} {x y : SL N} (hx : x ∈ slCartanSub N) (hy : y ∈ slCartanSub N) : ⁅x, y⁆ = 0 := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
  by_cases hij : i = j <;> [ (subst hij; rw [Finset.sum_eq_single i (fun _ _ hki => by rw [hx i _ hki.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun _ _ hki => by rw [hy i _ hki.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; ring); rw [Finset.sum_eq_zero fun k _ => by by_cases hki : k = i <;> [ (subst hki; rw [hy k j hij, mul_zero]); rw [hx i k (Ne.symm hki), zero_mul] ], Finset.sum_eq_zero fun k _ => by by_cases hki : k = i <;> [ (subst hki; rw [hx k j hij, mul_zero]); rw [hy i k (Ne.symm hki), zero_mul] ], sub_self] ]
/-- The diagonal Cartan Lie subalgebra `𝔥 ⊂ sl_N(ℂ)` (abelian and self-normalizing for all `N`). -/
def slNCartanLie (N : ℕ) : LieSubalgebra ℂ (SL N) where toSubmodule := slCartanSub N; lie_mem' {x y} hx hy := by rw [slCartanSub_bracket_zero hx hy]; exact Submodule.zero_mem _
instance slNCartanLie_isLieAbelian (N : ℕ) : IsLieAbelian (slNCartanLie N) := ⟨fun x y => Subtype.ext (slCartanSub_bracket_zero x.2 y.2)⟩
instance slNCartanLie_isCartanSubalgebra (N : ℕ) : (slNCartanLie N).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz; let d : Fin N → ℂ := fun i => (rhoWeight N i : ℂ)
    let Hreg : SL N := ⟨Matrix.diagonal d, LinearMap.mem_ker.mpr <| by change Matrix.trace (Matrix.diagonal d) = 0; rw [Matrix.trace_diagonal]; exact sum_rhoWeight_zero_C N⟩
    have hmem : ⁅z, Hreg⁆ ∈ slNCartanLie N := (LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg (fun i j hij => by simp [Hreg, Matrix.diagonal, hij])
    intro i j hij; have hij0 := hmem i j hij; change (z.val * Matrix.diagonal d - Matrix.diagonal d * z.val) i j = 0 at hij0; simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij0
    have hne : d j - d i ≠ 0 := fun heq => by simp only [d, rhoWeight, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at heq; exact hij (Fin.ext (Nat.cast_injective (show (i.1 : ℂ) = (j.1 : ℂ) by linear_combination heq)))
    exact (mul_eq_zero.mp (show (d j - d i) * z.val i j = 0 by linear_combination hij0)).resolve_left hne
local instance slNRoot_decEq (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

/-- Trace-free matrix generator `P_{ij} = E_{ij} - (δ_{ij}/N) I ∈ sl_N(ℂ)`. -/
def slNP {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) : SL N :=
  ⟨Matrix.single i j (1 : ℂ) - (if i = j then (N : ℂ)⁻¹ else 0) • (1 : Mat N), LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.single i j (1 : ℂ) - (if i = j then (N : ℂ)⁻¹ else 0) • (1 : Mat N)) = 0; rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    by_cases hij : i = j <;> [ (subst hij; simp [Matrix.trace, Matrix.single, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0)]); simp [Matrix.trace, Matrix.single, hij, Ne.symm hij] ]⟩
lemma slNP_val {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) : (slNP hN i j).val = Matrix.single i j (1 : ℂ) - (if i = j then (N : ℂ)⁻¹ else 0) • (1 : Mat N) := rfl
lemma slNP_eq_single {N : ℕ} (hN : 1 ≤ N) {i j : Fin N} (hij : i ≠ j) : slNP hN i j = SpecialLinear.single i j hij (1 : ℂ) := Subtype.ext (by simp [slNP_val, hij])
lemma slNP_diag_mem_cartan {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : slNP hN i i ∈ slNCartanLie N := fun a b hab => by simp [slNP_val, Matrix.single, Matrix.one_apply_ne hab]; intro h1 h2; exact absurd (h1.symm.trans h2) hab
lemma slNP_sum_diag {N : ℕ} (hN : 1 ≤ N) : ∑ i : Fin N, slNP hN i i = 0 := by
  apply Subtype.ext; rw [sl_sum_val]; ext a b; simp only [Matrix.sum_apply, slNP_val, ite_true, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hab : a = b <;> [ (subst hab; simp [Matrix.single, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0)]); (rw [Matrix.one_apply_ne hab, mul_zero, mul_zero, sub_zero]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single]; intro h1 h2; exact absurd (h1.symm.trans h2) hab) ]
lemma slNP_bracket {N : ℕ} (hN : 1 ≤ N) (a b c d : Fin N) : ⁅slNP hN a b, slNP hN c d⁆ = (if b = c then slNP hN a d else 0) - (if a = d then slNP hN c b else 0) := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket, Submodule.coe_sub]; simp only [slNP_val]
  have h1 : (Matrix.single a b (1 : ℂ) - (if a = b then (N : ℂ)⁻¹ else 0) • (1 : Mat N)) * (Matrix.single c d (1 : ℂ) - (if c = d then (N : ℂ)⁻¹ else 0) • (1 : Mat N)) - (Matrix.single c d (1 : ℂ) - (if c = d then (N : ℂ)⁻¹ else 0) • (1 : Mat N)) * (Matrix.single a b (1 : ℂ) - (if a = b then (N : ℂ)⁻¹ else 0) • (1 : Mat N)) = Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) - Matrix.single c d (1 : ℂ) * Matrix.single a b (1 : ℂ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]; rw [mul_comm (if a = b then (N : ℂ)⁻¹ else 0)]; abel
  rw [h1, single_mul_single_eq, single_mul_single_eq]
  by_cases hbc : b = c <;> by_cases had : a = d <;> [ (subst hbc; subst had; simp [slNP_val]); (subst hbc; simp [slNP_val, had, Ne.symm had]); (subst had; simp [slNP_val, hbc, Ne.symm hbc]); simp [hbc, had, Ne.symm had] ]
lemma slNP_bracket_any {N : ℕ} (hN : 1 ≤ N) (X : SL N) (i j : Fin N) : ⁅X, slNP hN i j⁆ = ∑ a : Fin N, X.val a i • slNP hN a j - ∑ b : Fin N, X.val j b • slNP hN i b := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket, Submodule.coe_sub, sl_sum_val, sl_sum_val]; ext r s
  simp only [slNP_val, Matrix.sub_apply, Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_sub_sub_cancel_right, mul_sub, Finset.sum_sub_distrib]
  have hL : (X.val * Matrix.single i j (1 : ℂ)) r s = if j = s then X.val r i else 0 := by rw [Matrix.mul_apply]; by_cases hjs : j = s <;> [ (subst hjs; rw [if_pos rfl, Finset.sum_eq_single i (fun _ _ hki => by simp [Matrix.single, Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]); (rw [if_neg hjs]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hjs]) ]
  have hR : (Matrix.single i j (1 : ℂ) * X.val) r s = if i = r then X.val j s else 0 := by rw [Matrix.mul_apply]; by_cases hir : i = r <;> [ (subst hir; rw [if_pos rfl, Finset.sum_eq_single j (fun _ _ hkj => by simp [Matrix.single, Ne.symm hkj]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]); (rw [if_neg hir]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir]) ]
  have hS1 : ∑ a : Fin N, X.val a i * Matrix.single a j (1 : ℂ) r s = if j = s then X.val r i else 0 := by by_cases hjs : j = s <;> [ (subst hjs; rw [if_pos rfl, Finset.sum_eq_single r (fun _ _ har => by simp [Matrix.single, har]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]); (rw [if_neg hjs]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hjs]) ]
  have hS2 : ∑ b : Fin N, X.val j b * Matrix.single i b (1 : ℂ) r s = if i = r then X.val j s else 0 := by by_cases hir : i = r <;> [ (subst hir; rw [if_pos rfl, Finset.sum_eq_single s (fun _ _ hbs => by simp [Matrix.single, hbs]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]); (rw [if_neg hir]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir]) ]
  have hS3 : ∑ a : Fin N, X.val a i * ((if a = j then (N : ℂ)⁻¹ else 0) * (1 : Mat N) r s) = ∑ b : Fin N, X.val j b * ((if i = b then (N : ℂ)⁻¹ else 0) * (1 : Mat N) r s) := by simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hL, hR, hS1, hS2, hS3]; ring

/-- Diagonal coroot `H_{ij} = E_{ii} - E_{jj} ∈ slNCartanLie N` and root functional `α_{ij}`. -/
def slNHij (N : ℕ) (i j : Fin N) : slNCartanLie N :=
  ⟨SpecialLinear.singleSubSingle i j (1 : ℂ), fun a b hab => by change (Matrix.single i i (1 : ℂ) - Matrix.single j j (1 : ℂ)) a b = 0; simp [Matrix.single, show ¬(i = a ∧ i = b) from fun h => hab (h.1.symm.trans h.2), show ¬(j = a ∧ j = b) from fun h => hab (h.1.symm.trans h.2)]⟩
lemma slNHij_val_diag (N : ℕ) (i j k : Fin N) : (slNHij N i j).1.val k k = (if k = i then (1 : ℂ) else 0) - (if k = j then 1 else 0) := by change (Matrix.single i i (1 : ℂ) - Matrix.single j j (1 : ℂ)) k k = _; simp [Matrix.single, eq_comm]
lemma slNHij_eq_sub_slNP {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) : (slNHij N i j : SL N) = slNP hN i i - slNP hN j j := Subtype.ext (by ext a b; simp [slNHij, slNP_val])
lemma slN_sum_slNHij_eq_N_smul_slNP {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : ∑ j : Fin N, (slNHij N i j : SL N) = (N : ℂ) • slNP hN i i := by simp_rw [slNHij_eq_sub_slNP hN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, slNP_sum_diag hN, sub_zero, Nat.cast_smul_eq_nsmul]
def slNRootFun (N : ℕ) (i j : Fin N) : Module.Dual ℂ (slNCartanLie N) where
  toFun h := h.1.val i i - h.1.val j j; map_add' x y := by change (x.1.val i i + y.1.val i i) - (x.1.val j j + y.1.val j j) = _; ring
  map_smul' _ _ := by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
private lemma slNRootE_bracket {N : ℕ} (h : slNCartanLie N) {i j : Fin N} (hij : i ≠ j) : ⁅(h : SL N), SpecialLinear.single i j hij (1 : ℂ)⁆ = slNRootFun N i j h • SpecialLinear.single i j hij (1 : ℂ) := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext a b; change (h.1.val * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * h.1.val) a b = (h.1.val i i - h.1.val j j) * Matrix.single i j (1 : ℂ) a b; simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a (fun _ _ hka => by rw [h.2 a _ hka.symm, zero_mul]) (fun ha => absurd (Finset.mem_univ _) ha), Finset.sum_eq_single b (fun _ _ hkb => by rw [h.2 _ b hkb, mul_zero]) (fun hb => absurd (Finset.mem_univ _) hb)]
  by_cases ha : i = a <;> by_cases hb : j = b <;> [ (subst ha; subst hb; simp [Matrix.single]); simp [Matrix.single, ha, hb]; simp [Matrix.single, ha, hb]; simp [Matrix.single, ha, hb] ]
private lemma slNRootE_mem_rootSpace {N : ℕ} {i j : Fin N} (hij : i ≠ j) : SpecialLinear.single i j hij (1 : ℂ) ∈ LieAlgebra.rootSpace (slNCartanLie N) (⇑(slNRootFun N i j)) :=
  (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; change ⁅(h : SL N), SpecialLinear.single i j hij (1 : ℂ)⁆ - slNRootFun N i j h • SpecialLinear.single i j hij (1 : ℂ) = 0; rw [slNRootE_bracket h hij, sub_self]⟩

/-- Off-diagonal root `α_{ij} = e_i - e_j` (`i ≠ j`) of `slNCartanLie N`. -/
def slNRoot (N : ℕ) (i j : Fin N) (hij : i ≠ j) : (slNCartanLie N).root :=
  ⟨⟨⇑(slNRootFun N i j), fun hbot => sl_single_ne_zero hij (by have hm := slNRootE_mem_rootSpace hij; rw [LieAlgebra.rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0; have h := congrFun h0 (slNHij N i j); change (slNHij N i j).1.val i i - (slNHij N i j).1.val j j = 0 at h; simp [slNHij_val_diag, hij, hij.symm] at h⟩
private lemma slNRoot_injective {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (heq : slNRoot N i₁ j₁ h₁ = slNRoot N i₂ j₂ h₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i₁.isLt)
  have hfn (a : Fin N) : (slNRootFun N i₁ j₁) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ = (slNRootFun N i₂ j₂) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ := congrFun (congrArg (fun r : (slNCartanLie N).root => (r.1 : slNCartanLie N → ℂ)) heq) _
  have hev (x y a : Fin N) : (slNRootFun N x y) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ = (if a = x then (1 : ℂ) else 0) - if a = y then 1 else 0 := by simp [slNRootFun, slNP_val, Matrix.single, eq_comm]
  refine ⟨by have h0 := hfn i₁; rw [hev, hev, if_pos rfl, if_neg h₁, sub_zero] at h0; by_contra hne; rw [if_neg hne] at h0; by_cases h02 : i₁ = j₂ <;> simp [h02] at h0; norm_num at h0,
          by have h0 := hfn j₁; rw [hev, hev, if_neg h₁.symm, if_pos rfl, zero_sub] at h0; by_contra hne; rw [if_neg hne, sub_zero] at h0; by_cases h01 : j₁ = i₂ <;> simp [h01] at h0; norm_num at h0⟩

/-- Standard `sl₂`-triple `(H_{ij}, E_{ij}, E_{ji})` and coroot evaluation `coroot α_{ij} = H_{ij}`. -/
theorem slN_isSl2Triple {N : ℕ} {i j : Fin N} (hij : i ≠ j) : IsSl2Triple (slNHij N i j : SL N) (SpecialLinear.single i j hij (1 : ℂ)) (SpecialLinear.single j i hij.symm (1 : ℂ)) where
  h_ne_zero h := by have hd := slNHij_val_diag N i j i; simp [hij] at hd; rw [h] at hd; simp at hd
  lie_e_f := Subtype.ext <| by rw [SpecialLinear.sl_bracket]; change Matrix.single i j (1 : ℂ) * Matrix.single j i (1 : ℂ) - Matrix.single j i (1 : ℂ) * Matrix.single i j (1 : ℂ) = Matrix.single i i (1 : ℂ) - Matrix.single j j (1 : ℂ); rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
  lie_h_e_nsmul := by rw [← Nat.cast_smul_eq_nsmul ℂ, slNRootE_bracket (slNHij N i j) hij]; congr 1; change (slNHij N i j).1.val i i - (slNHij N i j).1.val j j = 2; simp [slNHij_val_diag, hij, hij.symm]; ring
  lie_h_f_nsmul := by rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, slNRootE_bracket (slNHij N i j) hij.symm]; congr 1; change (slNHij N i j).1.val j j - (slNHij N i j).1.val i i = -2; simp [slNHij_val_diag, hij, hij.symm]; ring
lemma slNRoot_coroot {N : ℕ} {i j : Fin N} (hij : i ≠ j) : LieAlgebra.IsKilling.coroot (slNRoot N i j hij).1 = slNHij N i j := by
  have hneg : SpecialLinear.single j i hij.symm (1 : ℂ) ∈ LieAlgebra.rootSpace (slNCartanLie N) (-(slNRoot N i j hij).1 : slNCartanLie N → ℂ) := by convert slNRootE_mem_rootSpace hij.symm using 2; funext h; change -(h.1.val i i - h.1.val j j) = h.1.val j j - h.1.val i i; ring
  exact Subtype.ext ((slN_isSl2Triple hij).h_eq_coroot (LieSubalgebra.isNonZero_coe_root (slNRoot N i j hij)) (slNRootE_mem_rootSpace hij) hneg).symm

private lemma slNRoot_eq_exists {N : ℕ} (α : (slNCartanLie N).root) : ∃ (i j : Fin N) (hij : i ≠ j), α = slNRoot N i j hij := by
  by_contra hnot; push Not at hnot
  have hne (i j : Fin N) (hij : i ≠ j) : (⇑(slNRootFun N i j) : slNCartanLie N → ℂ) ≠ (α.1 : slNCartanLie N → ℂ) := fun heq => hnot i j hij (Subtype.ext (by ext h; exact (congrFun heq h).symm))
  have h0ne : (0 : slNCartanLie N → ℂ) ≠ (α.1 : slNCartanLie N → ℂ) := fun heq => LieSubalgebra.isNonZero_coe_root α (by ext h; exact (congrFun heq h).symm)
  set U := ⨆ (χ : slNCartanLie N → ℂ) (_ : χ ≠ (α.1 : slNCartanLie N → ℂ)), LieModule.genWeightSpace (SL N) χ
  have htop : U = ⊤ := by
    rw [eq_top_iff]; intro X _
    let D : SL N := ⟨Matrix.diagonal (fun i : Fin N => X.val i i), LinearMap.mem_ker.mpr <| by change Matrix.trace (Matrix.diagonal fun i => X.val i i) = 0; rw [Matrix.trace_diagonal]; exact sl_trace_zero X⟩
    let off (i j : Fin N) : SL N := if h : i = j then 0 else X.val i j • SpecialLinear.single i j h (1 : ℂ)
    have hdec : X = D + ∑ i : Fin N, ∑ j : Fin N, off i j := by
      apply Subtype.ext; ext a b; rw [show (D + ∑ i : Fin N, ∑ j : Fin N, off i j).val a b = Matrix.diagonal (fun i => X.val i i) a b + ∑ i : Fin N, ∑ j : Fin N, (off i j).val a b by change D.val a b + (∑ i, ∑ j, off i j).val a b = _; rw [sl_sum_val, Matrix.sum_apply]; simp_rw [sl_sum_val, Matrix.sum_apply]; rfl, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by by_cases hij : i = j <;> [ simp [off, hij]; (simp only [off, dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) a a = 0; simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) hij) ], add_zero]
      · rw [if_neg hab, zero_add, Finset.sum_eq_single a (fun i _ hia => Finset.sum_eq_zero fun j _ => by by_cases hij : i = j <;> [ simp [off, hij]; (simp only [off, dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) a b = 0; simp [Matrix.single, hia]) ]) (fun ha => absurd (Finset.mem_univ _) ha), Finset.sum_eq_single b (fun j _ hjb => by by_cases haj : a = j <;> [ simp [off, haj]; (simp only [off, dif_neg haj, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val a j * Matrix.single a j (1 : ℂ) a b = 0; simp [Matrix.single, hjb]) ]) (fun hb => absurd (Finset.mem_univ _) hb)]; simp only [off, dif_neg hab, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val a b = X.val a b * Matrix.single a b (1 : ℂ) a b; simp [Matrix.single]
    have hD : D ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne ((LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; change ⁅(h : SL N), D⁆ - (0 : ℂ) • D = 0; rw [slCartanSub_bracket_zero h.2 (fun a b hab => by simp [D, Matrix.diagonal, hab]), zero_smul, sub_self]⟩))
    rw [hdec]; refine U.add_mem hD (Submodule.sum_mem U.toSubmodule fun i _ => Submodule.sum_mem U.toSubmodule fun j _ => ?_); by_cases hij : i = j <;> [ simp [off, hij]; (simp only [off, dif_neg hij]; exact U.smul_mem _ (LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hne i j hij) (slNRootE_mem_rootSpace hij)))) ]
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (slNCartanLie N) (SL N) (α.1 : slNCartanLie N → ℂ); change Disjoint (LieModule.genWeightSpace (SL N) (α.1 : slNCartanLie N → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj
/-- The `k`-th simple root `α_k = e_k - e_{k+1}` and coroot `H_{k,k+1}` (`k : Fin (N - 1)`). -/
def slNSimpleRoot (N : ℕ) (hN : 2 ≤ N) (k : Fin (N - 1)) : (slNCartanLie N).root := slNRoot N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.ext_iff])
def slNSimpleCoroot (N : ℕ) (hN : 2 ≤ N) (k : Fin (N - 1)) : slNCartanLie N := slNHij N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
private lemma slNSimpleRoot_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective (slNSimpleRoot N hN) := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (slNRoot_injective _ _ h).1)
private lemma slN_telescope_root {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i < j) : (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j (ne_of_lt hij)) = ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN k) := by
  ext h; rw [LinearMap.sum_apply]; let f : ℕ → ℂ := fun m => if hm : m < N then h.1.val ⟨m, hm⟩ ⟨m, hm⟩ else 0; change h.1.val i i - h.1.val j j = ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), (h.1.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ - h.1.val ⟨k.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
  rw [Finset.sum_congr rfl fun k _ => show _ = f k.1 - f (k.1 + 1) by simp [f, show k.1 < N by omega, show k.1 + 1 < N by omega], sum_filter_Ico (fun m => f m - f (m + 1)), sum_Ico_telescope f (Nat.le_of_lt hij)]; simp [f, i.isLt, j.isLt]
private lemma slN_telescope_coroot {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i < j) : slNHij N i j = ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), slNSimpleCoroot N hN k := by
  apply Subtype.ext; apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum, sl_sum_val]; ext a b; rw [Matrix.sum_apply]
  by_cases hab : a = b <;> [ (subst hab; rw [Finset.sum_congr rfl fun k _ => show (slNSimpleCoroot N hN k).1.val a a = (if a.1 = k.1 then (1 : ℂ) else 0) - if a.1 = k.1 + 1 then 1 else 0 by simp [slNSimpleCoroot, slNHij_val_diag, Fin.ext_iff], sum_filter_Ico (fun m => (if a.1 = m then (1 : ℂ) else 0) - if a.1 = m + 1 then 1 else 0), sum_Ico_telescope (fun m => if a.1 = m then (1 : ℂ) else 0) (Nat.le_of_lt hij)]; simp [slNHij_val_diag, Fin.ext_iff]); rw [(slNHij N i j).2 a b hab, Finset.sum_eq_zero fun k _ => (slNSimpleCoroot N hN k).2 a b hab] ]

/-- Standard upper-triangular base `{α_0, …, α_{N-2}}` of `IsKilling.rootSystem (slNCartanLie N)`. -/
def slNPosBase (N : ℕ) (hN : 2 ≤ N) : (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).Base := by
  refine { support := Finset.univ.image (slNSimpleRoot N hN), linearIndepOn_root := ?_, linearIndepOn_coroot := ?_, root_mem_or_neg_mem := ?_, coroot_mem_or_neg_mem := ?_ }
  · rw [linearIndepOn_iff']; intro s c hs hsum α hα; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hs hα)
    let Sm : slNCartanLie N := ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.1 ≤ k.1), ⟨slNP (by omega) r r, slNP_diag_mem_cartan (by omega) r⟩
    have hpair (l : Fin (N - 1)) : (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN l) Sm = if l = k then (1 : ℂ) else 0 := by
      have hSm (a : Fin N) : Sm.1.val a a = ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.1 ≤ k.1), ((if r = a then (1 : ℂ) else 0) - (N : ℂ)⁻¹) := by rw [AddSubmonoidClass.coe_finsetSum, sl_sum_val, Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ => by simp [slNP_val, Matrix.single]
      change Sm.1.val ⟨l.1, by omega⟩ ⟨l.1, by omega⟩ - Sm.1.val ⟨l.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ = _; rw [hSm, hSm, ← Finset.sum_sub_distrib]; simp_rw [sub_sub_sub_cancel_right]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      by_cases hlk : l.1 = k.1 <;> [ rw [if_pos hlk, if_pos (by omega), if_neg (by omega), sub_zero]; (rw [if_neg hlk]; by_cases hlt : l.1 ≤ k.1 <;> [ rw [if_pos hlt, if_pos (by omega), sub_self]; rw [if_neg hlt, if_neg (by omega), sub_self] ]) ]
    have hev := LinearMap.congr_fun hsum Sm; rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_eq_single (slNSimpleRoot N hN k)] at hev
    · simp only [LinearMap.smul_apply, smul_eq_mul] at hev; rw [hpair k, if_pos rfl, mul_one] at hev; exact hev
    · intro β hβ hβne; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (hs hβ); rw [LinearMap.smul_apply, smul_eq_mul, hpair l, if_neg (fun h => hβne (congrArg _ h)), mul_zero]
    · intro hnot; exact absurd hα hnot
  · rw [linearIndepOn_iff']; intro s c hs hsum α hα; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hs hα)
    let g : ℕ → ℂ := fun m => if hm : m < N - 1 then (if slNSimpleRoot N hN ⟨m, hm⟩ ∈ s then c (slNSimpleRoot N hN ⟨m, hm⟩) else 0) else 0
    have hdiag (m : ℕ) (hm : m < N - 1) : g m = if m = 0 then 0 else g (m - 1) := by
      have h0 : (∑ β ∈ s, c β • (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).coroot β).1.val ⟨m, by omega⟩ ⟨m, by omega⟩ = 0 := by rw [hsum]; rfl
      rw [AddSubmonoidClass.coe_finsetSum, sl_sum_val, Matrix.sum_apply] at h0
      have hsum_all : ∑ l : Fin (N - 1), g l.1 * (slNSimpleCoroot N hN l).1.val ⟨m, by omega⟩ ⟨m, by omega⟩ = 0 := by
        rw [show (∑ l : Fin (N - 1), g l.1 * (slNSimpleCoroot N hN l).1.val ⟨m, by omega⟩ ⟨m, by omega⟩) = ∑ l ∈ Finset.univ.filter (fun l : Fin (N - 1) => slNSimpleRoot N hN l ∈ s), c (slNSimpleRoot N hN l) * (slNSimpleCoroot N hN l).1.val ⟨m, by omega⟩ ⟨m, by omega⟩ by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun l _ => by simp only [g, l.isLt, dite_true]; split_ifs <;> simp, ← h0]
        exact Finset.sum_bij (fun l _ => slNSimpleRoot N hN l) (fun _ hl => (Finset.mem_filter.mp hl).2) (fun _ _ _ _ h => slNSimpleRoot_injective hN h) (fun β hβ => by obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (hs hβ); exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, rfl⟩) (fun l _ => by change c (slNSimpleRoot N hN l) * (slNSimpleCoroot N hN l).1.val _ _ = c (slNSimpleRoot N hN l) * (LieAlgebra.IsKilling.coroot (slNSimpleRoot N hN l).1).1.val _ _; rw [slNSimpleRoot, slNRoot_coroot]; rfl)
      have heval : ∑ l : Fin (N - 1), g l.1 * (slNSimpleCoroot N hN l).1.val ⟨m, by omega⟩ ⟨m, by omega⟩ = g m - (if m = 0 then 0 else g (m - 1)) := by
        simp_rw [slNSimpleCoroot, slNHij_val_diag, Fin.mk.injEq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]; rw [Finset.sum_eq_single ⟨m, hm⟩ (fun l _ hlm => if_neg (fun h => hlm (Fin.ext h.symm))) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; congr 1
        by_cases hm0 : m = 0 <;> [ (subst hm0; rw [if_pos rfl]; exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)); rw [if_neg hm0, Finset.sum_eq_single ⟨m - 1, by omega⟩ (fun l _ hlm => if_neg (fun h => hlm (Fin.ext (by dsimp only; omega)))) (fun h => absurd (Finset.mem_univ _) h), if_pos (by dsimp only; omega)] ]
      rw [heval] at hsum_all; exact sub_eq_zero.mp hsum_all
    have hzero : ∀ m : ℕ, m < N - 1 → g m = 0 := fun m => by induction m with | zero => intro hm; simpa using hdiag 0 hm | succ n ih => intro hm; rw [hdiag (n + 1) hm, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; exact ih (by omega)
    have hgk := hzero k.1 k.isLt; simp [g, k.isLt, hα] at hgk; exact hgk
  · intro α; obtain ⟨i, j, hij, rfl⟩ := slNRoot_eq_exists α; rcases lt_or_gt_of_ne hij with hlt | hgt
    · left; rw [slN_telescope_root hN hlt]; exact AddSubmonoid.sum_mem _ fun k _ => AddSubmonoid.subset_closure ⟨slNSimpleRoot N hN k, Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
    · right; rw [show -(LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j hij) = (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N j i (ne_of_lt hgt)) by ext h; change -(h.1.val i i - h.1.val j j) = h.1.val j j - h.1.val i i; ring, slN_telescope_root hN hgt]; exact AddSubmonoid.sum_mem _ fun k _ => AddSubmonoid.subset_closure ⟨slNSimpleRoot N hN k, Finset.mem_image_of_mem _ (Finset.mem_univ k), rfl⟩
  · intro α; obtain ⟨i, j, hij, rfl⟩ := slNRoot_eq_exists α; change LieAlgebra.IsKilling.coroot (slNRoot N i j hij).1 ∈ _ ∨ -(LieAlgebra.IsKilling.coroot (slNRoot N i j hij).1) ∈ _; rw [slNRoot_coroot hij]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · left; rw [slN_telescope_coroot hN hlt]; exact AddSubmonoid.sum_mem _ fun k _ => AddSubmonoid.subset_closure ⟨slNSimpleRoot N hN k, Finset.mem_image_of_mem _ (Finset.mem_univ k), by change LieAlgebra.IsKilling.coroot (slNSimpleRoot N hN k).1 = _; rw [slNSimpleRoot, slNRoot_coroot]; rfl⟩
    · right; rw [show -(slNHij N i j) = slNHij N j i by apply Subtype.ext; apply Subtype.ext; ext a b; by_cases hab : a = b <;> [ (subst hab; simp [slNHij_val_diag]); simp [(slNHij N i j).2 a b hab, (slNHij N j i).2 a b hab] ], slN_telescope_coroot hN hgt]; exact AddSubmonoid.sum_mem _ fun k _ => AddSubmonoid.subset_closure ⟨slNSimpleRoot N hN k, Finset.mem_image_of_mem _ (Finset.mem_univ k), by change LieAlgebra.IsKilling.coroot (slNSimpleRoot N hN k).1 = _; rw [slNSimpleRoot, slNRoot_coroot]; rfl⟩

/-- A root `slNRoot N i j hij` is positive for `slNPosBase N hN` iff `i < j`. -/
theorem slNPosBase_isPos_iff {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) : (slNPosBase N hN).IsPos (slNRoot N i j hij) ↔ i < j := by
  have hpos {a b : Fin N} (hab : a < b) : (slNPosBase N hN).IsPos (slNRoot N a b (ne_of_lt hab)) := by
    rw [RootPairing.Base.isPos_iff]; let f : (slNCartanLie N).root → ℤ := fun β => if ∃ k : Fin (N - 1), a.1 ≤ k.1 ∧ k.1 < b.1 ∧ β = slNSimpleRoot N hN k then 1 else 0
    have hsum : (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N a b (ne_of_lt hab)) = ∑ β ∈ (slNPosBase N hN).support, f β • (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root β := by
      rw [slN_telescope_root hN hab]; change _ = ∑ β ∈ Finset.univ.image (slNSimpleRoot N hN), _; rw [Finset.sum_image (fun _ _ _ _ h => slNSimpleRoot_injective hN h), Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by by_cases hk : a.1 ≤ k.1 ∧ k.1 < b.1 <;> [ rw [if_pos hk, show f (slNSimpleRoot N hN k) = 1 from if_pos ⟨k, hk.1, hk.2, rfl⟩, one_zsmul]; rw [if_neg hk, show f (slNSimpleRoot N hN k) = 0 from if_neg fun ⟨l, h1, h2, he⟩ => hk (by rw [slNSimpleRoot_injective hN he]; exact ⟨h1, h2⟩), zero_zsmul] ]
    rw [(slNPosBase N hN).height_eq_sum hsum]; change (0 : ℤ) < ∑ β ∈ Finset.univ.image (slNSimpleRoot N hN), f β; rw [Finset.sum_image (fun _ _ _ _ h => slNSimpleRoot_injective hN h)]
    let k0 : Fin (N - 1) := ⟨a.1, by have := b.isLt; omega⟩
    exact lt_of_lt_of_le (show (0 : ℤ) < f (slNSimpleRoot N hN k0) by simp only [f]; rw [if_pos ⟨k0, le_rfl, hab, rfl⟩]; norm_num) (Finset.single_le_sum (f := fun k : Fin (N - 1) => f (slNSimpleRoot N hN k)) (fun k _ => by simp only [f]; split_ifs <;> norm_num) (Finset.mem_univ k0))
  refine ⟨fun hp => ?_, hpos⟩; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt
  · exfalso; have hneg : (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j hij) = -(LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N j i (ne_of_lt hgt)) := by ext h; change h.1.val i i - h.1.val j j = -(h.1.val j j - h.1.val i i); ring
    exact (LieAlgebra.IsKilling.rootSystem (slNCartanLie N)).ne_zero (slNRoot N j i (ne_of_lt hgt)) ((isPartialOrder_weightLE (slNPosBase N hN)).antisymm _ _ (by simpa [WeightLE] using mem_closure_of_isPos (slNPosBase N hN) (hpos hgt)) (by rw [WeightLE, zero_sub, ← hneg]; exact mem_closure_of_isPos (slNPosBase N hN) hp)).symm
private lemma slN_eval_coroot_of_simple {N : ℕ} (hN : 2 ≤ N) (μ : Module.Dual ℂ (slNCartanLie N)) (lam : Fin N → ℕ)
    (hlam : ∀ k : Fin (N - 1), μ (slNSimpleCoroot N hN k) = (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ)) {i j : Fin N} (hij : i < j) : μ (slNHij N i j) = (lam i : ℂ) - (lam j : ℂ) := by
  let f : ℕ → ℂ := fun m => if hm : m < N then (lam ⟨m, hm⟩ : ℂ) else 0
  rw [slN_telescope_coroot hN hij, map_sum, Finset.sum_congr rfl fun k _ => show μ (slNSimpleCoroot N hN k) = f k.1 - f (k.1 + 1) by rw [hlam k]; simp [f, show k.1 < N by omega, show k.1 + 1 < N by omega], sum_filter_Ico (fun m => f m - f (m + 1)), sum_Ico_telescope f (Nat.le_of_lt hij)]; simp [f, i.isLt, j.isLt]
/-- `weylDim (slNPosBase N hN) μ` equals `(suWeylDim N lam : ℂ)` whenever `μ` matches `lam` on simple coroots. -/
theorem slN_weylDim_eq_suWeylDim {N : ℕ} (hN : 2 ≤ N) (μ : Module.Dual ℂ (slNCartanLie N)) (lam : Fin N → ℕ)
    (hlam : ∀ k : Fin (N - 1), μ (slNSimpleCoroot N hN k) = (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ)) : weylDim (slNPosBase N hN) μ = (suWeylDim N lam : ℂ) := by
  have hρ_ij {i j : Fin N} (hij : i < j) : weylRho (slNPosBase N hN) (slNHij N i j) = (j.1 : ℂ) - (i.1 : ℂ) := by
    rw [slN_telescope_coroot hN hij, map_sum, Finset.sum_congr rfl fun k _ => show weylRho (slNPosBase N hN) (slNSimpleCoroot N hN k) = 1 by have hp := weylRho_pairing_simple (b := slNPosBase N hN) (Finset.mem_image_of_mem _ (Finset.mem_univ k)); change weylRho (slNPosBase N hN) (LieAlgebra.IsKilling.coroot (slNSimpleRoot N hN k).1) = 1 at hp; rwa [slNSimpleRoot, slNRoot_coroot] at hp, sum_filter_Ico (fun _ => (1 : ℂ)), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.le_of_lt hij)]
  unfold weylDim suWeylDim; rw [Rat.cast_div, Rat.cast_prod, Rat.cast_prod, ← Finset.prod_div_distrib]; symm
  refine Finset.prod_bij (fun p hp => slNRoot N p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)) (fun p hp => mem_posRoots.mpr ((slNPosBase_isPos_iff hN _).mpr (Finset.mem_filter.mp hp).2)) (fun _ _ _ _ heq => let ⟨h1, h2⟩ := slNRoot_injective _ _ heq; Prod.ext h1 h2) (fun α hα => by obtain ⟨i, j, hij, rfl⟩ := slNRoot_eq_exists α; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (slNPosBase_isPos_iff hN hij).mp (mem_posRoots.mp hα)⟩, rfl⟩)
    (fun p hp => by have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2; change ((shiftedWeight N lam p.1 - shiftedWeight N lam p.2 : ℚ) : ℂ) / (((p.2 : ℚ) - (p.1 : ℚ) : ℚ) : ℂ) = (μ + weylRho (slNPosBase N hN)) (LieAlgebra.IsKilling.coroot (slNRoot N p.1 p.2 (ne_of_lt hlt)).1) / (weylRho (slNPosBase N hN)) (LieAlgebra.IsKilling.coroot (slNRoot N p.1 p.2 (ne_of_lt hlt)).1); rw [slNRoot_coroot, LinearMap.add_apply, slN_eval_coroot_of_simple hN μ lam hlam hlt, hρ_ij hlt]; simp only [shiftedWeight, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]; ring)

/-! ### 2. One-Dimensionality of `sl_N(ℂ)`-Invariant Symmetric Cubic Forms (`N ≥ 3`) -/

private def swapCartan {N : ℕ} (a b : Fin N) (H : SL N) : SL N :=
  ⟨Matrix.diagonal (fun k : Fin N => H.val (Equiv.swap a b k) (Equiv.swap a b k)), LinearMap.mem_ker.mpr <| by change Matrix.trace (Matrix.diagonal (fun k : Fin N => H.val (Equiv.swap a b k) (Equiv.swap a b k))) = 0; rw [Matrix.trace_diagonal, Equiv.sum_comp (Equiv.swap a b) (fun k => H.val k k)]; exact sl_trace_zero H⟩
private lemma swapCartan_eq_refl {N : ℕ} {a b : Fin N} (hab : a ≠ b) {H : SL N} (hH : H ∈ slCartanSub N) : swapCartan a b H = H - (H.val a a - H.val b b) • (slNHij N a b : SL N) := by
  apply Subtype.ext; ext i j; change Matrix.diagonal (fun k : Fin N => H.val (Equiv.swap a b k) (Equiv.swap a b k)) i j = H.val i j - (H.val a a - H.val b b) * (slNHij N a b).1.val i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, slNHij_val_diag]; by_cases hia : i = a <;> [ (subst hia; simp [hab]); (by_cases hib : i = b <;> [ (subst hib; simp [hab.symm]); simp [Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib] ]) ]
  · rw [Matrix.diagonal_apply_ne _ hij, hH i j hij, (slNHij N a b).2 i j hij]; ring
private lemma sl_cubicForm_swap_invariant {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) (a b : Fin N)
    {H₁ H₂ H₃ : SL N} (h₁ : H₁ ∈ slCartanSub N) (h₂ : H₂ ∈ slCartanSub N) (h₃ : H₃ ∈ slCartanSub N) : repSymCubicTraceK ℂ ρ (swapCartan a b H₁) (swapCartan a b H₂) (swapCartan a b H₃) = repSymCubicTraceK ℂ ρ H₁ H₂ H₃ := by
  by_cases hab : a = b
  · subst hab; have hid {H : SL N} (hH : H ∈ slCartanSub N) : swapCartan a a H = H := Subtype.ext <| by ext i j; by_cases hij : i = j <;> [ (subst hij; simp [swapCartan]); simp [swapCartan, hij, hH i j hij] ]
    rw [hid h₁, hid h₂, hid h₃]
  · have hdiag {H : SL N} (hH : H ∈ slCartanSub N) : repSymCubicFormK ℂ ρ (swapCartan a b H) (swapCartan a b H) (swapCartan a b H) = repSymCubicFormK ℂ ρ H H H := by
      simp only [repSymCubicFormK_apply, repSymCubicTraceK_diag]; rw [swapCartan_eq_refl hab hH]; congr 1
      exact sl2Triple_weyl_conj_cartan_trace ℂ ρ (slN_isSl2Triple hab) H (H.val a a - H.val b b) (slNRootE_bracket ⟨H, hH⟩ hab) (by rw [slNRootE_bracket ⟨H, hH⟩ (Ne.symm hab)]; congr 1; change H.val b b - H.val a a = -(H.val a a - H.val b b); ring) 3
    have hadd (X Y : SL N) : swapCartan a b X + swapCartan a b Y = swapCartan a b (X + Y) := Subtype.ext <| by ext i j; by_cases hij : i = j <;> [ (subst hij; simp [swapCartan]); simp [swapCartan, hij] ]
    have hp1 := invSym3K_polarize (repSymCubicFormK ℂ ρ) (swapCartan a b H₁) (swapCartan a b H₂) (swapCartan a b H₃); have hp2 := invSym3K_polarize (repSymCubicFormK ℂ ρ) H₁ H₂ H₃
    rw [hadd H₁ H₂, hadd (H₁ + H₂) H₃, hadd H₁ H₃, hadd H₂ H₃, hdiag ((slCartanSub N).add_mem ((slCartanSub N).add_mem h₁ h₂) h₃), hdiag ((slCartanSub N).add_mem h₁ h₂), hdiag ((slCartanSub N).add_mem h₁ h₃), hdiag ((slCartanSub N).add_mem h₂ h₃), hdiag h₁, hdiag h₂, hdiag h₃] at hp1
    have h6 : (6 : ℂ) * (repSymCubicTraceK ℂ ρ (swapCartan a b H₁) (swapCartan a b H₂) (swapCartan a b H₃) - repSymCubicTraceK ℂ ρ H₁ H₂ H₃) = 0 := by change (6 : ℂ) * (repSymCubicFormK ℂ ρ _ _ _ - repSymCubicFormK ℂ ρ _ _ _) = 0; rw [mul_sub, hp1, hp2, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (by norm_num))
private lemma swapCartan_slNP {N : ℕ} (hN : 1 ≤ N) (a b i : Fin N) : swapCartan a b (slNP hN i i) = slNP hN (Equiv.swap a b i) (Equiv.swap a b i) := by
  apply Subtype.ext; ext r s; by_cases hrs : r = s <;> [ (subst hrs; simp [swapCartan, slNP_val, Matrix.single, Equiv.swap_apply_eq_iff]); simp [swapCartan, hrs, slNP_diag_mem_cartan hN (Equiv.swap a b i) r s hrs] ]

/-- **Uniqueness of `sl_N(ℂ)`-Invariant Symmetric Cubic Forms (`N ≥ 3`):**
every finite-dimensional representation `ρ` of `sl_N(ℂ)` has a scalar `A : ℂ` with
`repSymCubicTraceK ℂ ρ X Y Z = A * repSymCubicTraceK ℂ (slFundRep N) X Y Z` for all `X, Y, Z`. -/
theorem sl_exists_cubicAnomaly_scalar {N : ℕ} (hN : 3 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) :
    ∃ A : ℂ, ∀ X Y Z : SL N, repSymCubicTraceK ℂ ρ X Y Z = A * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  have h1 : 1 ≤ N := by omega
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩; let i2 : Fin N := ⟨2, by omega⟩
  have ⟨h01, h02, h12⟩ : i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := ⟨by simp [i0, i1, Fin.ext_iff], by simp [i0, i2, Fin.ext_iff], by simp [i1, i2, Fin.ext_iff]⟩
  let t (a b c : Fin N) : ℂ := repSymCubicTraceK ℂ ρ (slNP h1 a a) (slNP h1 b b) (slNP h1 c c)
  have hswap (u v a b c : Fin N) : t (Equiv.swap u v a) (Equiv.swap u v b) (Equiv.swap u v c) = t a b c := by simp only [t, ← swapCartan_slNP h1 u v]; exact sl_cubicForm_swap_invariant ρ u v (slNP_diag_mem_cartan h1 a) (slNP_diag_mem_cartan h1 b) (slNP_diag_mem_cartan h1 c)
  have ht1 (a : Fin N) : t a a a = t i0 i0 i0 := by have := hswap i0 a a a a; simpa using this.symm
  have ht2 {a b : Fin N} (hab : a ≠ b) : t a a b = t i0 i0 i1 := by
    let b' := Equiv.swap i0 a b; have hb' : b' ≠ i0 := fun h => hab (by have := congrArg (Equiv.swap i0 a) h; simpa [b'] using this.symm)
    exact (show t i0 i0 b' = t a a b by have := hswap i0 a a a b; simpa [b'] using this).symm.trans (show t i0 i0 i1 = t i0 i0 b' by have := hswap i1 b' i0 i0 b'; rwa [Equiv.swap_apply_of_ne_of_ne h01 hb'.symm, Equiv.swap_apply_right] at this).symm
  have ht3 {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : t a b c = t i0 i1 i2 := by
    let b₁ := Equiv.swap i0 a b; let c₁ := Equiv.swap i0 a c; have hb₁ : b₁ ≠ i0 := fun h => hab (by have := congrArg (Equiv.swap i0 a) h; simpa [b₁] using this.symm); have hc₁ : c₁ ≠ i0 := fun h => hac (by have := congrArg (Equiv.swap i0 a) h; simpa [c₁] using this.symm)
    let c₂ := Equiv.swap i1 b₁ c₁; have hc₂0 : c₂ ≠ i0 := fun h => hc₁ (by have := congrArg (Equiv.swap i1 b₁) h; simpa [c₂, Equiv.swap_apply_of_ne_of_ne h01 hb₁.symm] using this); have hc₂1 : c₂ ≠ i1 := fun h => hbc (by have := congrArg (Equiv.swap i1 b₁) h; simpa [c₂, b₁, c₁] using this.symm)
    exact ((show t i0 i1 i2 = t i0 i1 c₂ by have := hswap i2 c₂ i0 i1 c₂; rwa [Equiv.swap_apply_of_ne_of_ne h02 hc₂0.symm, Equiv.swap_apply_of_ne_of_ne h12 hc₂1.symm, Equiv.swap_apply_right] at this).trans ((show t i0 i1 c₂ = t i0 b₁ c₁ by have := hswap i1 b₁ i0 b₁ c₁; rwa [Equiv.swap_apply_of_ne_of_ne h01 hb₁.symm, Equiv.swap_apply_right] at this).trans (show t i0 b₁ c₁ = t a b c by have := hswap i0 a a b c; simpa [b₁, c₁] using this))).symm
  let c₁ := t i0 i0 i0; let c₂ := t i0 i0 i1; let c₃ := t i0 i1 i2; refine ⟨(c₁ - 3 * c₂ + 2 * c₃) / 2, sl_cubicTrace_of_cartan ρ _ fun H hH => ?_⟩
  have h0 : ∑ i : Fin N, H.val i i = 0 := sl_trace_zero H
  have hH_exp : H = ∑ i : Fin N, H.val i i • slNP h1 i i := by apply Subtype.ext; rw [sl_sum_val]; ext a b; simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, slNP_val, ite_true, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]; by_cases hab : a = b <;> [ (subst hab; rw [Finset.sum_eq_single a (fun _ _ hia => by simp [Matrix.single, hia]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]); (rw [hH a b hab]; exact (Finset.sum_eq_zero fun _ _ => by simp [Matrix.single]; intro h1' h2'; exact absurd (h1'.symm.trans h2') hab).symm) ]
  have hF_exp : repSymCubicTraceK ℂ ρ H H H = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, H.val i i * H.val j j * H.val k k * t i j k := by
    let F := repSymCubicFormK ℂ ρ
    have h1x (Y Z : SL N) : F (∑ i : Fin N, H.val i i • slNP h1 i i) Y Z = ∑ i : Fin N, H.val i i * F (slNP h1 i i) Y Z := by change F.toFun _ Y Z = _; simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    have h2x (X Z : SL N) : F X (∑ j : Fin N, H.val j j • slNP h1 j j) Z = ∑ j : Fin N, H.val j j * F X (slNP h1 j j) Z := by change F.toFun X _ Z = _; simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    have h3x (X Y : SL N) : F X Y (∑ k : Fin N, H.val k k • slNP h1 k k) = ∑ k : Fin N, H.val k k * F X Y (slNP h1 k k) := by change F.toFun X Y _ = _; simp [map_sum, map_smul]
    change F H H H = _; conv_lhs => rw [hH_exp]
    rw [h1x]; refine Finset.sum_congr rfl fun i _ => ?_; rw [h2x, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [h3x, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [F, t, repSymCubicFormK_apply]; ring
  have hterm (i j k : Fin N) : H.val i i * H.val j j * H.val k k * t i j k = c₃ * (H.val i i * H.val j j * H.val k k) + ((c₂ - c₃) * (if i = j then H.val i i ^ 2 * H.val k k else 0) + (c₂ - c₃) * (if i = k then H.val i i ^ 2 * H.val j j else 0) + (c₂ - c₃) * (if j = k then H.val j j ^ 2 * H.val i i else 0)) + (if i = j ∧ j = k then (c₁ - 3 * c₂ + 2 * c₃) * H.val i i ^ 3 else 0) := by
    by_cases hij : i = j <;> [ (subst hij; by_cases hik : i = k <;> [ (subst hik; rw [ht1 i]; simp [c₁, c₂, c₃]; ring); (rw [ht2 hik]; simp [hik, c₂, c₃]; ring) ]); (by_cases hik : i = k <;> [ (subst hik; rw [show t i j i = t i i j from repSymCubicTraceK_symm23 ℂ ρ _ _ _, ht2 hij]; simp [hij, Ne.symm hij, c₂, c₃]; ring); (by_cases hjk : j = k <;> [ (subst hjk; rw [show t i j j = t j j i from repSymCubicTraceK_symm13 ℂ ρ _ _ _, ht2 (Ne.symm hij)]; simp [hij, c₂, c₃]; ring); (rw [ht3 hij hik hjk]; simp [hij, hik, hjk, c₃]; ring) ]) ]) ]
  have hz0 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, c₃ * (H.val i i * H.val j j * H.val k k) = 0 := by simp_rw [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero, mul_zero]
  have ha : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (c₂ - c₃) * (if i = j then H.val i i ^ 2 * H.val k k else 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [Finset.sum_eq_single i (fun _ _ hji => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]; simp [← Finset.mul_sum, h0]
  have hb : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (c₂ - c₃) * (if i = k then H.val i i ^ 2 * H.val j j else 0) = 0 := by simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial, ← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero, mul_zero]
  have hc : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (c₂ - c₃) * (if j = k then H.val j j ^ 2 * H.val i i else 0) = 0 := by simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero, mul_zero]
  have hdiag : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i = j ∧ j = k then (c₁ - 3 * c₂ + 2 * c₃) * H.val i i ^ 3 else 0) = (c₁ - 3 * c₂ + 2 * c₃) * ∑ i : Fin N, H.val i i ^ 3 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_eq_single i (fun _ _ hji => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun _ _ hki => by simp [Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hfund : repSymCubicTraceK ℂ (slFundRep N) H H H = 2 * ∑ i : Fin N, H.val i i ^ 3 := by rw [slFundRep_cubicTrace_eq, show Matrix.trace (H.val * H.val * H.val) = ∑ i : Fin N, H.val i i ^ 3 by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_eq_single i (fun _ _ hki => by rw [hH _ i hki, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun _ _ hki => by rw [hH i _ hki.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; ring]; ring
  rw [hF_exp]; simp_rw [hterm, Finset.sum_add_distrib]; rw [hz0, ha, hb, hc, hdiag, hfund]; ring

/-! ### 3. Central Cubic Casimir `slCasimir3`, Fundamental Trace, and Schur's Lemma -/
/-- Quadratic, left cubic, and symmetrized cubic Casimir operators of `sl_N(ℂ)`. -/
def slCasimir2 {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) : Module.End ℂ M := ∑ i : Fin N, ∑ j : Fin N, ρ (slNP hN i j) * ρ (slNP hN j i)
def slCasimir3Left {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) : Module.End ℂ M := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i)
def slCasimir3 {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) : Module.End ℂ M := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i) + ρ (slNP hN j k) * ρ (slNP hN i j) * ρ (slNP hN k i))
lemma slCasimir3_eq_two_mul_left_sub {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) : slCasimir3 hN ρ = (2 : ℂ) • slCasimir3Left hN ρ - (N : ℂ) • slCasimir2 hN ρ := by
  have hcomm (i j k : Fin N) : ρ (slNP hN j k) * ρ (slNP hN i j) = ρ (slNP hN i j) * ρ (slNP hN j k) + (if k = i then ρ (slNP hN j j) else 0) - ρ (slNP hN i k) := by have hbr := congrArg ρ (slNP_bracket hN j k i j); simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, apply_ite ρ, map_zero, ite_true] at hbr; exact sub_eq_zero.mp (by rw [show ρ (slNP hN j k) * ρ (slNP hN i j) - (ρ (slNP hN i j) * ρ (slNP hN j k) + (if k = i then ρ (slNP hN j j) else 0) - ρ (slNP hN i k)) = (ρ (slNP hN j k) * ρ (slNP hN i j) - ρ (slNP hN i j) * ρ (slNP hN j k)) - ((if k = i then ρ (slNP hN j j) else 0) - ρ (slNP hN i k)) by abel, hbr, sub_self])
  have hdiff : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ρ (slNP hN j k) * ρ (slNP hN i j) * ρ (slNP hN k i) = slCasimir3Left hN ρ - (N : ℂ) • slCasimir2 hN ρ := by
    simp_rw [hcomm, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h0 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if k = i then ρ (slNP hN j j) else 0) * ρ (slNP hN k i) = 0 := by simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial, ← Finset.sum_mul]; simp [show ∑ j : Fin N, ρ (slNP hN j j) = 0 by rw [← map_sum, slNP_sum_diag hN, map_zero]]
    have hN2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ρ (slNP hN i k) * ρ (slNP hN k i) = (N : ℂ) • slCasimir2 hN ρ := by rw [show (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ρ (slNP hN i k) * ρ (slNP hN k i)) = ∑ i : Fin N, ∑ k : Fin N, ∑ _j : Fin N, ρ (slNP hN i k) * ρ (slNP hN k i) from Finset.sum_congr rfl fun _ _ => Finset.sum_comm]; simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum]; rfl
    rw [h0, add_zero, hN2]; rfl
  unfold slCasimir3; simp_rw [Finset.sum_add_distrib]; rw [hdiff, two_smul]; change slCasimir3Left hN ρ + (slCasimir3Left hN ρ - (N : ℂ) • slCasimir2 hN ρ) = _; abel
private lemma slCasimir2_comm {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) (X : SL N) : ρ X * slCasimir2 hN ρ = slCasimir2 hN ρ * ρ X := by
  apply sub_eq_zero.mp; unfold slCasimir2; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hder (i j : Fin N) : ρ X * (ρ (slNP hN i j) * ρ (slNP hN j i)) - ρ (slNP hN i j) * ρ (slNP hN j i) * ρ X = ρ ⁅X, slNP hN i j⁆ * ρ (slNP hN j i) + ρ (slNP hN i j) * ρ ⁅X, slNP hN j i⁆ := by simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]; abel
  simp_rw [hder, slNP_bracket_any hN X, map_sub, map_sum, map_smul, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin N, X.val a i • (ρ (slNP hN a j) * ρ (slNP hN j i))) = ∑ i, ∑ j, ∑ b, X.val i b • (ρ (slNP hN i j) * ρ (slNP hN j b)) from (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)), show (∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin N, X.val j b • (ρ (slNP hN i b) * ρ (slNP hN j i))) = ∑ i, ∑ j, ∑ a, X.val a j • (ρ (slNP hN i j) * ρ (slNP hN a i)) from Finset.sum_congr rfl fun _ _ => Finset.sum_comm]; abel
private lemma slCasimir3Left_comm {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) (X : SL N) : ρ X * slCasimir3Left hN ρ = slCasimir3Left hN ρ * ρ X := by
  apply sub_eq_zero.mp; unfold slCasimir3Left; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hder (i j k : Fin N) : ρ X * (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i)) - ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i) * ρ X =
      (∑ a : Fin N, X.val a i • (ρ (slNP hN a j) * ρ (slNP hN j k) * ρ (slNP hN k i)) - ∑ b : Fin N, X.val j b • (ρ (slNP hN i b) * ρ (slNP hN j k) * ρ (slNP hN k i))) +
      (∑ a : Fin N, X.val a j • (ρ (slNP hN i j) * ρ (slNP hN a k) * ρ (slNP hN k i)) - ∑ b : Fin N, X.val k b • (ρ (slNP hN i j) * ρ (slNP hN j b) * ρ (slNP hN k i))) +
      (∑ a : Fin N, X.val a k • (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN a i)) - ∑ b : Fin N, X.val i b • (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k b))) := by
    rw [show ρ X * (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i)) - ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k i) * ρ X = ρ ⁅X, slNP hN i j⁆ * ρ (slNP hN j k) * ρ (slNP hN k i) + ρ (slNP hN i j) * ρ ⁅X, slNP hN j k⁆ * ρ (slNP hN k i) + ρ (slNP hN i j) * ρ (slNP hN j k) * ρ ⁅X, slNP hN k i⁆ by simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]; abel, slNP_bracket_any hN X i j, slNP_bracket_any hN X j k, slNP_bracket_any hN X k i]; simp only [map_sub, map_sum, map_smul, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  simp_rw [hder, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin N, X.val a i • (ρ (slNP hN a j) * ρ (slNP hN j k) * ρ (slNP hN k i)) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ b : Fin N, X.val i b • (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN k b)) := (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <| (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <| Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have h2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ b : Fin N, X.val j b • (ρ (slNP hN i b) * ρ (slNP hN j k) * ρ (slNP hN k i)) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin N, X.val a j • (ρ (slNP hN i j) * ρ (slNP hN a k) * ρ (slNP hN k i)) := (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <| (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have h3 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ b : Fin N, X.val k b • (ρ (slNP hN i j) * ρ (slNP hN j b) * ρ (slNP hN k i)) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin N, X.val a k • (ρ (slNP hN i j) * ρ (slNP hN j k) * ρ (slNP hN a i)) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h1, h2, h3]; abel
theorem slCasimir3_comm {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) (X : SL N) : ρ X * slCasimir3 hN ρ = slCasimir3 hN ρ * ρ X := by rw [slCasimir3_eq_two_mul_left_sub, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, slCasimir3Left_comm hN ρ X, slCasimir2_comm hN ρ X]
theorem slCasimir3_trace_eq_sum_cubic {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M) : LinearMap.trace ℂ M (slCasimir3 hN ρ) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, repSymCubicTraceK ℂ ρ (slNP hN i j) (slNP hN j k) (slNP hN k i) := by unfold slCasimir3 repSymCubicTraceK; simp only [map_sum]
/-- Exact fundamental normalization: `Tr_{ℂ^N}(C₃(fund)) = (N² - 1)(N² - 4) / N`. -/
theorem slCasimir3_fund_trace {N : ℕ} (hN : 1 ≤ N) : LinearMap.trace ℂ (Fin N → ℂ) (slCasimir3 hN (slFundRep N)) = (((N : ℂ) ^ 2 - 1) * ((N : ℂ) ^ 2 - 4)) / (N : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hmul : ∀ A B : Mat N, Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) := fun A B => (Matrix.toLin'_mul A B).symm
  have hP2 (i k : Fin N) : ∑ j : Fin N, (slNP hN i j).val * (slNP hN j k).val = ((N : ℂ) - 2 * (N : ℂ)⁻¹) • Matrix.single i k (1 : ℂ) + (if i = k then (N : ℂ)⁻¹ ^ 2 else 0) • (1 : Mat N) := by
    simp only [slNP_val, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_sub, Matrix.single_mul_single_same, mul_one, Finset.sum_sub_distrib]
    rw [show ∑ _j : Fin N, Matrix.single i k (1 : ℂ) = (N : ℂ) • Matrix.single i k (1 : ℂ) by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul], show ∑ j : Fin N, (if j = k then (N : ℂ)⁻¹ else 0) • Matrix.single i j (1 : ℂ) = (N : ℂ)⁻¹ • Matrix.single i k (1 : ℂ) by rw [Finset.sum_eq_single k (fun _ _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ _) h)]; simp, show ∑ j : Fin N, (if i = j then (N : ℂ)⁻¹ else 0) • Matrix.single j k (1 : ℂ) = (N : ℂ)⁻¹ • Matrix.single i k (1 : ℂ) by rw [Finset.sum_eq_single i (fun _ _ hji => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]; simp, show ∑ j : Fin N, (if j = k then (N : ℂ)⁻¹ else 0) • (if i = j then (N : ℂ)⁻¹ else 0) • (1 : Mat N) = (if i = k then (N : ℂ)⁻¹ ^ 2 else 0) • (1 : Mat N) by rw [Finset.sum_eq_single i (fun _ _ hji => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]; by_cases hik : i = k <;> simp [hik, smul_smul, sq]]; module
  have hC2_tr : LinearMap.trace ℂ (Fin N → ℂ) (slCasimir2 hN (slFundRep N)) = (N : ℂ) ^ 2 - 1 := by unfold slCasimir2; simp only [slFundRep, LieHom.coe_mk, hmul, ← map_sum, Matrix.trace_toLin'_eq]; simp_rw [hP2, ite_true, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; rw [show ∑ i : Fin N, Matrix.trace (Matrix.single i i (1 : ℂ)) = (N : ℂ) by simp [Matrix.trace, Matrix.single]]; field_simp [hN0]; ring
  have hK1_tr : LinearMap.trace ℂ (Fin N → ℂ) (slCasimir3Left hN (slFundRep N)) = ((N : ℂ) ^ 2 - 1) * ((N : ℂ) ^ 2 - 2) / (N : ℂ) := by
    unfold slCasimir3Left; simp only [slFundRep, LieHom.coe_mk, hmul, ← map_sum, Matrix.trace_toLin'_eq]
    rw [show ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (slNP hN i j).val * (slNP hN j k).val * (slNP hN k i).val = ∑ i : Fin N, ∑ k : Fin N, (∑ j : Fin N, (slNP hN i j).val * (slNP hN j k).val) * (slNP hN k i).val from Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm]
    simp_rw [hP2, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_add_distrib]
    rw [show ∑ i : Fin N, ∑ k : Fin N, (if i = k then (N : ℂ)⁻¹ ^ 2 else 0) • (slNP hN k i).val = 0 by simp_rw [show ∀ i k : Fin N, (if i = k then (N : ℂ)⁻¹ ^ 2 else 0) • (slNP hN k i).val = if k = i then (N : ℂ)⁻¹ ^ 2 • (slNP hN i i).val else 0 from fun i k => by by_cases h : k = i <;> [ (subst h; simp); simp [h, Ne.symm h] ], Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial, ← Finset.smul_sum, ← sl_sum_val, slNP_sum_diag hN]; simp, add_zero, Matrix.trace_sum]
    have hinner (i : Fin N) : Matrix.trace (∑ k : Fin N, ((N : ℂ) - 2 * (N : ℂ)⁻¹) • (Matrix.single i k (1 : ℂ) * (slNP hN k i).val)) = ((N : ℂ) - 2 * (N : ℂ)⁻¹) * ((N : ℂ) - (N : ℂ)⁻¹) := by rw [← Finset.smul_sum, Matrix.trace_smul, smul_eq_mul]; congr 1; simp only [slNP_val, Matrix.mul_sub, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one, Finset.sum_sub_distrib, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]; rw [show ∑ _k : Fin N, Matrix.trace (Matrix.single i i (1 : ℂ)) = (N : ℂ) by simp [Matrix.trace, Matrix.single], Finset.sum_eq_single i (fun _ _ hki => by simp [hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.trace, Matrix.single]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0]
  rw [slCasimir3_eq_two_mul_left_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK1_tr, hC2_tr]; field_simp [hN0]; ring
/-- Schur's Lemma for `slCasimir3`: a single nonzero eigenvector on an irreducible module forces `C₃ = c • id`. -/
theorem slCasimir3_eq_smul_of_isIrreducible {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (SL N) M] [LieModule ℂ (SL N) M] [LieModule.IsIrreducible ℂ (SL N) M]
    {v : M} (hv : v ≠ 0) {c : ℂ} (hcv : slCasimir3 hN (LieModule.toEnd ℂ (SL N) M) v = c • v) : slCasimir3 hN (LieModule.toEnd ℂ (SL N) M) = c • LinearMap.id := by
  let C := slCasimir3 hN (LieModule.toEnd ℂ (SL N) M)
  let eigSub : LieSubmodule ℂ (SL N) M := { toSubmodule := LinearMap.ker (C - c • (LinearMap.id : Module.End ℂ M)), lie_mem := fun {x m} hm => by change (C - c • (LinearMap.id : Module.End ℂ M)) m = 0 at hm; change (C - c • (LinearMap.id : Module.End ℂ M)) ⁅x, m⁆ = 0; rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hm ⊢; have hc := LinearMap.congr_fun (slCasimir3_comm hN (LieModule.toEnd ℂ (SL N) M) x) m; change ⁅x, C m⁆ = C ⁅x, m⁆ at hc; rw [← hc, hm, lie_smul] }
  have hv_mem : v ∈ eigSub := by change C v - c • v = 0; rw [hcv, sub_self]
  have htop : eigSub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top eigSub).resolve_left fun hbot => hv (by rw [hbot] at hv_mem; exact hv_mem)
  ext w; rw [LinearMap.smul_apply, LinearMap.id_apply]; exact sub_eq_zero.mp (by rw [htop]; trivial : w ∈ eigSub)

/-! ### 4. Highest-Weight Eigenvalue and Universal Banks–Georgi / Okubo Trace Theorem -/
private lemma card_fin_gt {N : ℕ} (a : Fin N) : (Finset.univ.filter (fun j : Fin N => a < j)).card = N - 1 - a.1 := by rw [show N - 1 - a.1 = N - (a.1 + 1) by omega, ← Nat.card_Ico (a.1 + 1) N]; exact Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
private lemma card_fin_lt {N : ℕ} (a : Fin N) : (Finset.univ.filter (fun i : Fin N => i < a)).card = a.1 := by rw [← Finset.card_range a.1]; exact Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
private lemma sum_lt_diff {N : ℕ} (f : Fin N → ℂ) : ∑ i : Fin N, ∑ j : Fin N, (if i < j then f i - f j else 0) = 2 * ∑ a : Fin N, (rhoWeight N a : ℂ) * f a := by
  simp_rw [show ∀ i j : Fin N, (if i < j then f i - f j else 0) = (if i < j then f i else 0) - (if i < j then f j else 0) from fun _ _ => by split_ifs <;> ring, Finset.sum_sub_distrib]
  rw [show ∑ i : Fin N, ∑ j : Fin N, (if i < j then f i else 0) = ∑ a : Fin N, ((N - 1 - a.1 : ℕ) : ℂ) * f a from Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter, Finset.sum_const, card_fin_gt a, nsmul_eq_mul], show ∑ i : Fin N, ∑ j : Fin N, (if i < j then f j else 0) = ∑ a : Fin N, (a.1 : ℂ) * f a by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt a, nsmul_eq_mul], ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Nat.cast_sub (Nat.le_sub_one_of_lt a.isLt), Nat.cast_sub (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt a.isLt)), Nat.cast_one]; simp only [rhoWeight, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]; ring
private lemma sum_lt_sq_diff {N : ℕ} (w : Fin N → ℂ) (hw : ∑ i : Fin N, w i = 0) : ∑ i : Fin N, ∑ j : Fin N, (if i < j then (w i - w j) ^ 2 else 0) = (N : ℂ) * ∑ a : Fin N, w a ^ 2 := by
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i < j then (w i - w j) ^ 2 else 0) + ∑ i : Fin N, ∑ j : Fin N, (if j < i then (w i - w j) ^ 2 else 0) = ∑ i : Fin N, ∑ j : Fin N, (w i - w j) ^ 2 := by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; rcases lt_trichotomy i j with hlt | rfl | hgt <;> [ rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), add_zero]; simp; rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, zero_add] ]
  rw [show ∑ i : Fin N, ∑ j : Fin N, (if j < i then (w i - w j) ^ 2 else 0) = ∑ i : Fin N, ∑ j : Fin N, (if i < j then (w i - w j) ^ 2 else 0) by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring, show ∑ i : Fin N, ∑ j : Fin N, (w i - w j) ^ 2 = 2 * ((N : ℂ) * ∑ a : Fin N, w a ^ 2) by simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [show ∑ i : Fin N, ∑ j : Fin N, 2 * w i * w j = 0 by simp_rw [← Finset.mul_sum, hw, mul_zero, Finset.sum_const_zero], ← Finset.mul_sum]; ring] at h2; linear_combination h2 / 2
private lemma sum_lt_weight_tail {N : ℕ} (w : Fin N → ℂ) (hw : ∑ i : Fin N, w i = 0) :
    4 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * (w i - w j) else 0) + (4 - 2 * (N : ℂ)) * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a = 6 * ∑ a : Fin N, (rhoWeight N a : ℂ) ^ 2 * w a := by
  simp_rw [show ∀ i j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * (w i - w j) else 0) = (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) else 0) * w i - (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * w j else 0) from fun _ _ => by split_ifs <;> ring, Finset.sum_sub_distrib]
  have hsum_id (m : ℕ) : 2 * ∑ r ∈ Finset.range m, (r : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h1 (a : Fin N) : 2 * ∑ j : Fin N, (if a < j then ((N - 1 - j.1 : ℕ) : ℂ) else 0) = ((N - 1 - a.1 : ℕ) : ℂ) * (((N - 1 - a.1 : ℕ) : ℂ) - 1) := by have ha := a.isLt; rw [← Finset.sum_filter, show ∑ j ∈ Finset.univ.filter (fun j : Fin N => a < j), ((N - 1 - j.1 : ℕ) : ℂ) = ∑ r ∈ Finset.range (N - 1 - a.1), (r : ℂ) from Finset.sum_bij (fun j _ => N - 1 - j.1) (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)) (fun j₁ _ j₂ _ h => Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)) (fun r hr => ⟨⟨N - 1 - r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.1 < N - 1 - r by have := Finset.mem_range.mp hr; omega⟩, by dsimp only; have := Finset.mem_range.mp hr; omega⟩) (fun _ _ => rfl), hsum_id]
  rw [mul_sub, show 4 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) else 0) * w i = ∑ a : Fin N, (2 * ((N - 1 - a.1 : ℕ) : ℂ) * (((N - 1 - a.1 : ℕ) : ℂ) - 1)) * w a by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_mul]; linear_combination 2 * w a * h1 a, show 4 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * w j else 0) = ∑ a : Fin N, (4 * (a.1 : ℂ) * ((N - 1 - a.1 : ℕ) : ℂ)) * w a by rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt a, nsmul_eq_mul]; ring, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_zero (∑ a : Fin N, 6 * ((rhoWeight N a : ℂ) ^ 2 * w a)), ← show ∑ a : Fin N, ((((N : ℂ) - 1) ^ 2 / 2 + ((N : ℂ) - 1)) * w a) = 0 by rw [← Finset.mul_sum, hw, mul_zero], ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Nat.cast_sub (Nat.le_sub_one_of_lt a.isLt), Nat.cast_sub (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt a.isLt)), Nat.cast_one]; simp only [rhoWeight, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]; ring

/-- **Exact Highest-Weight Eigenvalue of `slCasimir3`:** `C₃ v = (2 ∑ (w_i + ρ_i)³) • v`. -/
theorem slCasimir3_apply_highestWeight {N : ℕ} (hN : 1 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ M)
    {v : M} {w : Fin N → ℂ} (hw_sum : ∑ i : Fin N, w i = 0) (hdiag : ∀ i : Fin N, ρ (slNP hN i i) v = w i • v) (hraise : ∀ i j : Fin N, i < j → ρ (slNP hN i j) v = 0) :
    slCasimir3 hN ρ v = (2 * ∑ i : Fin N, (w i + (rhoWeight N i : ℂ)) ^ 3) • v := by
  have hcomm (a b c d : Fin N) (u : M) : ρ (slNP hN a b) (ρ (slNP hN c d) u) = ρ (slNP hN c d) (ρ (slNP hN a b) u) + (if b = c then ρ (slNP hN a d) u else 0) - (if a = d then ρ (slNP hN c b) u else 0) := by
    have hbr := LinearMap.congr_fun (congrArg ρ (slNP_bracket hN a b c d)) u; simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply, map_sub, LinearMap.sub_apply, apply_ite ρ, map_zero] at hbr
    have hsub : ρ (slNP hN a b) (ρ (slNP hN c d) u) - ρ (slNP hN c d) (ρ (slNP hN a b) u) = (if b = c then ρ (slNP hN a d) u else 0) - (if a = d then ρ (slNP hN c b) u else 0) := by convert hbr using 2 <;> split_ifs <;> rfl
    exact sub_eq_zero.mp (by rw [show ρ (slNP hN a b) (ρ (slNP hN c d) u) - (ρ (slNP hN c d) (ρ (slNP hN a b) u) + (if b = c then ρ (slNP hN a d) u else 0) - (if a = d then ρ (slNP hN c b) u else 0)) = (ρ (slNP hN a b) (ρ (slNP hN c d) u) - ρ (slNP hN c d) (ρ (slNP hN a b) u)) - ((if b = c then ρ (slNP hN a d) u else 0) - (if a = d then ρ (slNP hN c b) u else 0)) by abel, hsub, sub_self])
  have hpair (i j : Fin N) : ρ (slNP hN i j) (ρ (slNP hN j i) v) = (if i = j then w i ^ 2 else if i < j then w i - w j else 0) • v := by rcases lt_trichotomy i j with hlt | rfl | hgt <;> [ rw [if_neg (ne_of_lt hlt), if_pos hlt, hcomm, hraise i j hlt, map_zero, zero_add, if_pos rfl, if_pos rfl, hdiag i, hdiag j, sub_smul]; rw [if_pos rfl, hdiag i, map_smul, hdiag i, smul_smul, sq]; rw [if_neg (ne_of_gt hgt), if_neg (not_lt.mpr (le_of_lt hgt)), hraise j i hgt, map_zero, zero_smul] ]
  have hC2 : slCasimir2 hN ρ v = (∑ a : Fin N, w a ^ 2 + 2 * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a) • v := by
    unfold slCasimir2; simp only [LinearMap.sum_apply, Module.End.mul_apply, hpair, ← Finset.sum_smul]; congr 1
    simp_rw [show ∀ i j : Fin N, (if i = j then w i ^ 2 else if i < j then w i - w j else 0) = (if i = j then w i ^ 2 else 0) + (if i < j then w i - w j else 0) from fun i j => by by_cases h1 : i = j <;> by_cases h2 : i < j <;> simp [h1, h2], Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial, sum_lt_diff]
  have htriple (i j k : Fin N) : ρ (slNP hN i j) (ρ (slNP hN j k) (ρ (slNP hN k i) v)) = ((if i = j ∧ j = k then w i ^ 3 else 0) + (if k = i ∧ i < j then w i * (w i - w j) else 0) + (if i = j ∧ i < k then w i * (w i - w k) else 0) + (if j = k ∧ i < k then (w k + 1) * (w i - w k) else 0) + (if i < j ∧ j < k then w i - w j else 0) + (if i < k ∧ k < j then w i - w k else 0)) • v := by
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [hraise k i hki, map_zero, map_zero]; symm; convert zero_smul ℂ v; simp [show ¬(i = j ∧ j = k) from fun h => (ne_of_gt hki) (h.1.trans h.2), show ¬(k = i ∧ i < j) from fun h => (ne_of_lt hki) h.1, show ¬(i = j ∧ i < k) from fun h => (not_lt.mpr (le_of_lt hki)) h.2, show ¬(j = k ∧ i < k) from fun h => (not_lt.mpr (le_of_lt hki)) h.2, show ¬(i < j ∧ j < k) from fun h => (not_lt.mpr (le_of_lt hki)) (lt_trans h.1 h.2), show ¬(i < k ∧ k < j) from fun h => (not_lt.mpr (le_of_lt hki)) h.1]
    · rw [hdiag k, map_smul, map_smul, hpair k j, smul_smul]; rcases lt_trichotomy k j with hkj | rfl | hjk
      · rw [if_neg (ne_of_lt hkj), if_pos hkj]; congr 1; simp [ne_of_lt hkj, hkj, not_lt.mpr (le_of_lt hkj)]
      · rw [if_pos rfl]; congr 1; simp [pow_three, sq]
      · rw [if_neg (ne_of_gt hjk), if_neg (not_lt.mpr (le_of_lt hjk)), mul_zero]; congr 1; simp [ne_of_gt hjk, not_lt.mpr (le_of_lt hjk)]
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rcases lt_trichotomy j i with hji | rfl | hij
        · rw [hcomm j k k i, hraise j k hjk, map_zero, zero_add, if_pos rfl, if_neg (ne_of_lt hji), sub_zero, hraise j i hji, map_zero]; symm; convert zero_smul ℂ v; simp [ne_of_gt hji, ne_of_lt hjk, not_lt.mpr (le_of_lt hji), not_lt.mpr (le_of_lt hjk)]
        · rw [hpair j k, if_neg (ne_of_lt hik), if_pos hik, map_smul, hdiag j, smul_smul]; congr 1; simp [hik, ne_of_lt hik, not_lt.mpr (le_of_lt hik)]; ring
        · rw [hcomm j k k i, hraise j k hjk, map_zero, zero_add, if_pos rfl, if_neg (ne_of_gt hij), sub_zero, hpair i j, if_neg (ne_of_lt hij), if_pos hij]; congr 1; simp [ne_of_lt hij, ne_of_lt hjk, ne_of_gt hik, hij, hjk, not_lt.mpr (le_of_lt hjk)]
      · rw [hcomm j j j i, hdiag j, map_smul, if_pos rfl, if_neg (ne_of_gt hik), sub_zero, show w j • ρ (slNP hN j i) v + ρ (slNP hN j i) v = (w j + 1) • ρ (slNP hN j i) v by rw [add_smul, one_smul], map_smul, hpair i j, if_neg (ne_of_lt hik), if_pos hik, smul_smul]; congr 1; simp [ne_of_lt hik, ne_of_gt hik, hik]
      · have hij : i < j := lt_trans hik hkj; rw [hcomm i j j k, if_pos rfl, if_neg (ne_of_lt hik), sub_zero, hcomm i j k i, hraise i j hij, map_zero, zero_add, if_neg (ne_of_gt hkj), zero_sub, if_pos rfl, hraise k j hkj, neg_zero, map_zero, zero_add, hpair i k, if_neg (ne_of_lt hik), if_pos hik]; congr 1; simp [ne_of_lt hij, ne_of_gt hik, ne_of_gt hkj, hik, hkj, not_lt.mpr (le_of_lt hkj)]
  have hK1 : slCasimir3Left hN ρ v = (∑ a : Fin N, w a ^ 3 + 3 * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a ^ 2 + ((N : ℂ) / 2) * ∑ a : Fin N, w a ^ 2 + 2 * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a + 2 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * (w i - w j) else 0)) • v := by
    unfold slCasimir3Left; simp only [LinearMap.sum_apply, Module.End.mul_apply, htriple, ← Finset.sum_smul]; congr 1; simp_rw [Finset.sum_add_distrib]
    have t1 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i = j ∧ j = k then w i ^ 3 else 0) = ∑ a : Fin N, w a ^ 3 := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single i (fun _ _ hji => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun _ _ hki => by simp [Ne.symm hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have t2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if k = i ∧ i < j then w i * (w i - w j) else 0) = ∑ i : Fin N, ∑ j : Fin N, (if i < j then w i * (w i - w j) else 0) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_eq_single i (fun _ _ hki => by simp [hki]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have t3 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i = j ∧ i < k then w i * (w i - w k) else 0) = ∑ i : Fin N, ∑ k : Fin N, (if i < k then w i * (w i - w k) else 0) := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single i (fun _ _ hji => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have t4 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if j = k ∧ i < k then (w k + 1) * (w i - w k) else 0) = ∑ i : Fin N, ∑ k : Fin N, (if i < k then (w k + 1) * (w i - w k) else 0) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_eq_single k (fun _ _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have t5 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i < j ∧ j < k then w i - w j else 0) = ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * (w i - w j) else 0) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by by_cases hij : i < j <;> [ (simp only [hij, true_and, if_pos]; rw [← Finset.sum_filter, Finset.sum_const, card_fin_gt j, nsmul_eq_mul]); simp [hij] ]
    have t6 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i < k ∧ k < j then w i - w k else 0) = ∑ i : Fin N, ∑ j : Fin N, (if i < j then ((N - 1 - j.1 : ℕ) : ℂ) * (w i - w j) else 0) := by rw [← t5]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h234 : (∑ i : Fin N, ∑ j : Fin N, (if i < j then w i * (w i - w j) else 0)) + (∑ i : Fin N, ∑ j : Fin N, (if i < j then w i * (w i - w j) else 0)) + (∑ i : Fin N, ∑ j : Fin N, (if i < j then (w j + 1) * (w i - w j) else 0)) = 3 * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a ^ 2 + ((N : ℂ) / 2) * ∑ a : Fin N, w a ^ 2 + 2 * ∑ a : Fin N, (rhoWeight N a : ℂ) * w a := by
      simp_rw [← Finset.sum_add_distrib, show ∀ i j : Fin N, (if i < j then w i * (w i - w j) else 0) + (if i < j then w i * (w i - w j) else 0) + (if i < j then (w j + 1) * (w i - w j) else 0) = (3 / 2 : ℂ) * (if i < j then w i ^ 2 - w j ^ 2 else 0) + (1 / 2 : ℂ) * (if i < j then (w i - w j) ^ 2 else 0) + (if i < j then w i - w j else 0) from fun _ _ => by split_ifs <;> ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lt_diff (fun a => w a ^ 2), sum_lt_sq_diff w hw_sum, sum_lt_diff w]; ring
    rw [t1, t2, t3, t4, t5, t6]; linear_combination h234
  rw [slCasimir3_eq_two_mul_left_sub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hK1, hC2, smul_smul, smul_smul, ← sub_smul]; congr 1
  have hexp : 2 * ∑ i : Fin N, (w i + (rhoWeight N i : ℂ)) ^ 3 = 2 * ∑ i : Fin N, w i ^ 3 + 6 * ∑ i : Fin N, (rhoWeight N i : ℂ) * w i ^ 2 + 6 * ∑ i : Fin N, (rhoWeight N i : ℂ) ^ 2 * w i := by simp_rw [show ∀ x y : ℂ, (x + y) ^ 3 = x ^ 3 + 3 * (y * x ^ 2) + 3 * (y ^ 2 * x) + y ^ 3 by intros; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rhoWeight_cube_zero_C N, add_zero]; ring
  rw [hexp]; linear_combination sum_lt_weight_tail w hw_sum

/-- **Universal Banks–Georgi / Okubo Cubic Anomaly Trace Theorem (All `N ≥ 3`, All Irreducibles):**
for every `N ≥ 3`, every finite-dimensional irreducible `sl_N(ℂ)`-module `M` with highest-weight
vector `v` of weight `μ` on `slNPosBase N`, every partition `lam : Fin N → ℕ` matching `μ` on
simple coroots, and every off-Cartan triple `X, Y, Z : SL N`:
`repSymCubicTraceK ℂ (toEnd ℂ (SL N) M) X Y Z = (suCubicAnomaly N lam : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z`. -/
theorem universal_sun_cubic_anomaly_trace {N : ℕ} (hN : 3 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule (SL N) M] [LieModule ℂ (SL N) M] [LieModule.IsIrreducible ℂ (SL N) M]
    {v : M} {μ : Module.Dual ℂ (slNCartanLie N)} (hv : IsHighestWeightVector (slNPosBase N (by omega)) v μ)
    (lam : Fin N → ℕ) (hlam : ∀ k : Fin (N - 1), μ (slNSimpleCoroot N (by omega) k) = (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ)) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) M) X Y Z = (suCubicAnomaly N lam : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  have ⟨h1, h2⟩ : 1 ≤ N ∧ 2 ≤ N := ⟨by omega, by omega⟩; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (show ((N : ℚ) ^ 2 - 1 : ℚ) ≠ 0 by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN])
  have hN4 : (N : ℂ) ^ 2 - 4 ≠ 0 := by exact_mod_cast (show ((N : ℚ) ^ 2 - 4 : ℚ) ≠ 0 by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN])
  obtain ⟨A, hA⟩ := sl_exists_cubicAnomaly_scalar hN (LieModule.toEnd ℂ (SL N) M)
  have hway1 : LinearMap.trace ℂ M (slCasimir3 h1 (LieModule.toEnd ℂ (SL N) M)) = A * ((((N : ℂ) ^ 2 - 1) * ((N : ℂ) ^ 2 - 4)) / (N : ℂ)) := by rw [slCasimir3_trace_eq_sum_cubic, ← slCasimir3_fund_trace h1, slCasimir3_trace_eq_sum_cubic, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => hA _ _ _
  let w : Fin N → ℂ := fun i => (lam i : ℂ) - (∑ j : Fin N, (lam j : ℂ)) / (N : ℂ)
  have hw_sum : ∑ i : Fin N, w i = 0 := by simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN0, sub_self]
  have hμ_ij (i j : Fin N) : μ (slNHij N i j) = (lam i : ℂ) - (lam j : ℂ) := by rcases lt_trichotomy i j with h | rfl | h <;> [ exact slN_eval_coroot_of_simple h2 μ lam hlam h; (rw [show slNHij N i i = 0 by apply Subtype.ext; apply Subtype.ext; ext a b; simp [slNHij], map_zero, sub_self]); (rw [show slNHij N i j = -slNHij N j i by apply Subtype.ext; apply Subtype.ext; ext a b; by_cases hab : a = b <;> [ (subst hab; simp [slNHij_val_diag]); simp [(slNHij N i j).2 a b hab, (slNHij N j i).2 a b hab] ], map_neg, slN_eval_coroot_of_simple h2 μ lam hlam h]; ring) ]
  have hdiag (i : Fin N) : LieModule.toEnd ℂ (SL N) M (slNP h1 i i) v = w i • v := by
    have h1' := hv.lie_cartan ⟨slNP h1 i i, slNP_diag_mem_cartan h1 i⟩
    have hμP : μ ⟨slNP h1 i i, slNP_diag_mem_cartan h1 i⟩ = w i := by have hval := congrArg μ (Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact slN_sum_slNHij_eq_N_smul_slNP h1 i) : ∑ j : Fin N, slNHij N i j = (N : ℂ) • (⟨slNP h1 i i, slNP_diag_mem_cartan h1 i⟩ : slNCartanLie N)); rw [map_sum, map_smul, smul_eq_mul] at hval; simp_rw [hμ_ij i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hval; exact mul_left_cancel₀ hN0 (by simp only [w, mul_sub, mul_div_cancel₀ _ hN0]; exact hval.symm)
    rw [hμP] at h1'; exact h1'
  have hraise (i j : Fin N) (hij : i < j) : LieModule.toEnd ℂ (SL N) M (slNP h1 i j) v = 0 := by rw [slNP_eq_single h1 (ne_of_lt hij)]; exact hv.lie_pos_root (slNRoot N i j (ne_of_lt hij)) ((slNPosBase_isPos_iff h2 (ne_of_lt hij)).mpr hij) _ (slNRootE_mem_rootSpace (ne_of_lt hij))
  have hcent (i : Fin N) : w i + (rhoWeight N i : ℂ) = (centeredWeight N lam i : ℂ) := by
    have hrho0 : ∑ j : Fin N, rhoWeight N j = 0 := Rat.cast_injective (α := ℂ) (by simpa using sum_rhoWeight_zero_C N)
    have hsum_sh : ∑ j : Fin N, shiftedWeight N lam j = (∑ j : Fin N, (lam j : ℚ)) + (N : ℚ) * (((N : ℚ) - 1) / 2) := by simp_rw [shiftedWeight, show ∀ j : Fin N, (N : ℚ) - 1 - (j : ℚ) = rhoWeight N j + ((N : ℚ) - 1) / 2 from fun _ => by simp only [rhoWeight]; ring, Finset.sum_add_distrib, hrho0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    rw [show centeredWeight N lam i = rhoWeight N i + ((lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ)) by have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [centeredWeight, hsum_sh, shiftedWeight, rhoWeight]; field_simp [hNq]; ring]; simp only [w, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]; ring
  have heig : slCasimir3 h1 (LieModule.toEnd ℂ (SL N) M) = (2 * ∑ i : Fin N, (centeredWeight N lam i : ℂ) ^ 3) • LinearMap.id := slCasimir3_eq_smul_of_isIrreducible h1 hv.ne_zero (by rw [slCasimir3_apply_highestWeight h1 _ hw_sum hdiag hraise]; simp_rw [hcent])
  have hway2 : LinearMap.trace ℂ M (slCasimir3 h1 (LieModule.toEnd ℂ (SL N) M)) = (suWeylDim N lam : ℂ) * (2 * ∑ i : Fin N, (centeredWeight N lam i : ℂ) ^ 3) := by rw [heig, map_smul, LinearMap.trace_id, smul_eq_mul, complex_weyl_dimension_formula (slNPosBase N h2) hv, slN_weylDim_eq_suWeylDim h2 μ lam hlam]; ring
  rw [hA X Y Z, show A = (suCubicAnomaly N lam : ℂ) by rw [suCubicAnomaly]; simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_sum, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]; apply mul_right_cancel₀ (div_ne_zero (mul_ne_zero hN1 hN4) hN0); rw [hway1.symm.trans hway2]; field_simp [hN0, hN1, hN4]]

/-- **Canonical-Partition Form:** extracts the unique antitone partition `lam : Fin N → ℕ` (`lam (N - 1) = 0`)
from any `IsHighestWeightVector (slNPosBase N _) v μ`. -/
theorem universal_sun_cubic_anomaly_trace_exists_partition {N : ℕ} (hN : 3 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule (SL N) M] [LieModule ℂ (SL N) M] [LieModule.IsIrreducible ℂ (SL N) M]
    {v : M} {μ : Module.Dual ℂ (slNCartanLie N)} (hv : IsHighestWeightVector (slNPosBase N (by omega)) v μ) :
    ∃ lam : Fin N → ℕ, Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0 ∧ (Module.finrank ℂ M : ℂ) = (suWeylDim N lam : ℂ) ∧
      ∀ X Y Z : SL N, repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) M) X Y Z = (suCubicAnomaly N lam : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  have h2 : 2 ≤ N := by omega
  have hdyn (k : Fin (N - 1)) : ∃ a : ℕ, μ (slNSimpleCoroot N h2 k) = (a : ℂ) := by obtain ⟨a, ha⟩ := hv.isDominantIntegral (slNPosBase N h2) _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)); change μ (LieAlgebra.IsKilling.coroot (slNSimpleRoot N h2 k).1) = (a : ℂ) at ha; rw [slNSimpleRoot, slNRoot_coroot] at ha; exact ⟨a, ha⟩
  let d : Fin (N - 1) → ℕ := fun k => (hdyn k).choose; let lam : Fin N → ℕ := fun i => ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1), d k
  have hlam (k : Fin (N - 1)) : μ (slNSimpleCoroot N h2 k) = (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ) := by
    have hsub : lam ⟨k.1, by omega⟩ = d k + lam ⟨k.1 + 1, by omega⟩ := by simp only [lam]; rw [show Finset.univ.filter (fun l : Fin (N - 1) => k.1 ≤ l.1) = insert k (Finset.univ.filter (fun l : Fin (N - 1) => k.1 + 1 ≤ l.1)) by ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
    rw [(hdyn k).choose_spec, hsub, Nat.cast_add]; ring
  exact ⟨lam, fun _ _ hij => Finset.sum_le_sum_of_subset fun _ hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact le_trans hij hk,
    Finset.sum_eq_zero fun _ hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega,
    by rw [complex_weyl_dimension_formula (slNPosBase N h2) hv, slN_weylDim_eq_suWeylDim h2 μ lam hlam], fun X Y Z => universal_sun_cubic_anomaly_trace hN hv lam hlam X Y Z⟩

/-! ### 5. Concrete Non-Vacuity Instantiations (`ℂ^N`, `SL3Harmonic p q`, and `Λ²`/`Λ³`) -/
section ConcreteChecks
private lemma slNRoot_rootSpace_mem_smul {N : ℕ} {i j : Fin N} (hij : i ≠ j) {x : SL N} (hx : x ∈ LieAlgebra.rootSpace (slNCartanLie N) (slNRoot N i j hij).1) : ∃ c : ℂ, c • SpecialLinear.single i j hij (1 : ℂ) = x := by
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
  have hpow (h : slNCartanLie N) (c : ℂ) (a b : Fin N) : ∀ n : ℕ, (((LieModule.toEnd ℂ (slNCartanLie N) (SL N) h - c • (1 : Module.End ℂ (SL N))) ^ n) x).val a b = ((h.1.val a a - h.1.val b b) - c) ^ n * x.val a b := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; set y := ((LieModule.toEnd ℂ (slNCartanLie N) (SL N) h - c • (1 : Module.End ℂ (SL N))) ^ n) x; change (h.1.val * y.val - y.val * h.1.val) a b - c * y.val a b = _; simp only [Matrix.sub_apply, Matrix.mul_apply]; rw [Finset.sum_eq_single a (fun _ _ hka => by rw [h.2 a _ hka.symm, zero_mul]) (fun ha => absurd (Finset.mem_univ _) ha), Finset.sum_eq_single b (fun _ _ hkb => by rw [h.2 _ b hkb, mul_zero]) (fun hb => absurd (Finset.mem_univ _) hb), ih]; ring
  have hzero (a b : Fin N) (hab : ¬(a = i ∧ b = j)) : x.val a b = 0 := by
    by_cases hai : a ≠ i
    · obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hx ⟨slNP h1 i i, slNP_diag_mem_cartan h1 i⟩; have hv := congrArg (fun Y : SL N => Y.val a b) hn; rw [hpow] at hv
      have hne : ((slNP h1 i i).val a a - (slNP h1 i i).val b b) - ((slNP h1 i i).val i i - (slNP h1 i i).val j j) ≠ 0 := by simp only [slNP_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_sub_sub_cancel_right, Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, hij, Ne.symm hai, sub_zero]; by_cases hbi : i = b <;> [ (rw [if_pos hbi]; norm_num); (rw [if_neg hbi]; norm_num) ]
      exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero n hne)
    · push Not at hai; subst hai; have hbj : b ≠ j := fun h => hab ⟨rfl, h⟩; obtain ⟨n, hn⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hx ⟨slNP h1 j j, slNP_diag_mem_cartan h1 j⟩; have hv := congrArg (fun Y : SL N => Y.val a b) hn; rw [hpow] at hv
      have hne : ((slNP h1 j j).val a a - (slNP h1 j j).val b b) - ((slNP h1 j j).val a a - (slNP h1 j j).val j j) ≠ 0 := by simp only [slNP_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, Ne.symm hij, Ne.symm hbj, zero_sub, sub_neg_eq_add]; norm_num
      exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero n hne)
  refine ⟨x.val i j, Subtype.ext <| by ext a b; change x.val i j * Matrix.single i j (1 : ℂ) a b = x.val a b; by_cases hab : a = i ∧ b = j <;> [ (obtain ⟨rfl, rfl⟩ := hab; simp [Matrix.single]); (rw [hzero a b hab]; simp [Matrix.single, show ¬(i = a ∧ j = b) from fun h => hab ⟨h.1.symm, h.2.symm⟩]) ]⟩
private local instance fundLieRingModule (N : ℕ) : LieRingModule (SL N) (Fin N → ℂ) where
  bracket X v := X.val *ᵥ v; add_lie _ _ _ := Matrix.add_mulVec _ _ _; lie_add _ _ _ := Matrix.mulVec_add _ _ _
  leibniz_lie X Y v := by change X.val *ᵥ (Y.val *ᵥ v) = (X.val * Y.val - Y.val * X.val) *ᵥ v + Y.val *ᵥ (X.val *ᵥ v); rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel
private local instance fundLieModule (N : ℕ) : LieModule ℂ (SL N) (Fin N → ℂ) where smul_lie c X v := Matrix.smul_mulVec c X.val v; lie_smul c X v := Matrix.mulVec_smul X.val c v
/-- **Check 1 (All `N ≥ 3`, Fundamental `ℂ^N`):** instantiates `universal_sun_cubic_anomaly_trace` on `Fin N → ℂ`. -/
theorem universal_cubic_check_fund {N : ℕ} (hN : 3 ≤ N) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) (Fin N → ℂ)) X Y Z = (suCubicAnomaly N (fundWeight N) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z ∧ suCubicAnomaly N (fundWeight N) = 1 := by
  have : Nontrivial (Fin N → ℂ) := ⟨⟨Pi.single ⟨0, by omega⟩ 1, 0, fun h => by simpa using congrFun h ⟨0, by omega⟩⟩⟩
  have : LieModule.IsIrreducible ℂ (SL N) (Fin N → ℂ) := by
    constructor; intro S; by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right; rw [eq_top_iff]; intro u _
      obtain ⟨w, hwS, hw0⟩ : ∃ w ∈ S, w ≠ 0 := by by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
      obtain ⟨j, hj⟩ : ∃ j : Fin N, w j ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
      have hsingle {v : Fin N → ℂ} (hvS : v ∈ S) {a b : Fin N} (hab : a ≠ b) (hvb : v b ≠ 0) : Pi.single (M := fun _ => ℂ) a (1 : ℂ) ∈ S := by
        have hmem : (v b)⁻¹ • ⁅SpecialLinear.single a b hab (1 : ℂ), v⁆ ∈ S := S.smul_mem _ (S.lie_mem hvS)
        convert hmem using 1; ext r; change Pi.single (M := fun _ => ℂ) a (1 : ℂ) r = (v b)⁻¹ * (Matrix.single a b (1 : ℂ) *ᵥ v) r
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b (fun _ _ hkb => by simp [Matrix.single, Ne.symm hkb]) (fun h => absurd (Finset.mem_univ _) h)]; by_cases hra : r = a <;> [ (subst hra; simp [Matrix.single, inv_mul_cancel₀ hvb]); simp [Matrix.single, Ne.symm hra] ]
      obtain ⟨i', hi'⟩ : ∃ i' : Fin N, i' ≠ j := ⟨if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by split_ifs with h0 <;> simp [Fin.ext_iff, h0, Ne.symm]⟩
      have hj_mem : Pi.single (M := fun _ => ℂ) j (1 : ℂ) ∈ S := hsingle (hsingle hwS hi' hj) hi'.symm (by simp)
      rw [show u = ∑ i : Fin N, u i • Pi.single (M := fun _ => ℂ) i (1 : ℂ) by ext a; simp [Finset.sum_apply, Pi.single_apply]]; exact Submodule.sum_mem S.toSubmodule fun i _ => S.smul_mem (u i) (if hij : i = j then hij ▸ hj_mem else hsingle hwS hij hj)
  let e0 : Fin N → ℂ := Pi.single ⟨0, by omega⟩ 1; let μ0 : Module.Dual ℂ (slNCartanLie N) := ⟨⟨fun h => h.1.val ⟨0, by omega⟩ ⟨0, by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hv0 : IsHighestWeightVector (slNPosBase N (by omega)) e0 μ0 := by
    refine ⟨fun h => by simpa [e0] using congrFun h ⟨0, by omega⟩, fun h => ?_, fun α hα x hx => ?_⟩
    · ext a; change (h.1.val *ᵥ e0) a = h.1.val ⟨0, by omega⟩ ⟨0, by omega⟩ * e0 a; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩ (fun _ _ hk0 => by simp [e0, Pi.single_eq_of_ne hk0]) (fun h => absurd (Finset.mem_univ _) h)]; by_cases ha : a = ⟨0, by omega⟩ <;> [ (subst ha; simp [e0]); simp [e0, Pi.single_eq_of_ne ha, h.2 a ⟨0, by omega⟩ ha] ]
    · obtain ⟨i, j, hij, rfl⟩ := slNRoot_eq_exists α; have hlt : i < j := (slNPosBase_isPos_iff (by omega) hij).mp hα; obtain ⟨c, rfl⟩ := slNRoot_rootSpace_mem_smul hij hx; rw [smul_lie]; convert smul_zero c; ext a; change (Matrix.single i j (1 : ℂ) *ᵥ e0) a = 0; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩ (fun _ _ hk0 => by simp [e0, Pi.single_eq_of_ne hk0]) (fun h => absurd (Finset.mem_univ _) h)]; simp [e0, Matrix.single, show j ≠ ⟨0, by omega⟩ from fun h => by rw [h] at hlt; exact absurd hlt (Nat.not_lt_zero _)]
  have hlam (k : Fin (N - 1)) : μ0 (slNSimpleCoroot N (by omega) k) = (fundWeight N ⟨k.1, by omega⟩ : ℂ) - (fundWeight N ⟨k.1 + 1, by omega⟩ : ℂ) := by change (slNHij N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩).1.val ⟨0, by omega⟩ ⟨0, by omega⟩ = _; rw [slNHij_val_diag]; simp only [fundWeight, singleRowWeight, Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero, sub_zero]; by_cases hk0 : k.1 = 0 <;> simp [hk0, eq_comm]
  exact ⟨universal_sun_cubic_anomaly_trace hN hv0 (fundWeight N) hlam X Y Z, suCubicAnomaly_fund hN⟩
/-- **Check 2 (All `p, q : ℕ`, Every Irreducible `sl₃(ℂ)`-Module `SL3Harmonic p q`):** -/
theorem universal_cubic_check_sl3Harmonic (p q : ℕ) (X Y Z : SL 3) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL 3) (SL3AllIrredsBridge.SL3Harmonic p q)) X Y Z = (suCubicAnomaly 3 ![p + q, q, 0] : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z := by
  let μ : Module.Dual ℂ (slNCartanLie 3) := ⟨⟨fun h => (p : ℂ) * h.1.val 0 0 - (q : ℂ) * h.1.val 2 2, fun x y => by change (p : ℂ) * (x.1.val 0 0 + y.1.val 0 0) - (q : ℂ) * (x.1.val 2 2 + y.1.val 2 2) = _; ring⟩, fun _ _ => by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
  have hv : IsHighestWeightVector (slNPosBase 3 (by omega)) (SL3HarmonicIrreducibility.hwVec p q) μ := by
    rw [isHighestWeightVector_iff_simple]; refine ⟨SL3HarmonicIrreducibility.hwVec_ne_zero p q, fun h => (SL3HarmonicIrreducibility.hwVec_cartan_weight p q h.2).1, fun α hα x hx => ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα; fin_cases k
    · obtain ⟨c, rfl⟩ := slNRoot_rootSpace_mem_smul (by decide : (0 : Fin 3) ≠ 1) hx; rw [smul_lie, show SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℂ) = SL3HarmonicIrreducibility.sl3E01 from Subtype.ext rfl, (SL3HarmonicIrreducibility.hwVec_annihilated_by_posRoots p q).1, smul_zero]
    · obtain ⟨c, rfl⟩ := slNRoot_rootSpace_mem_smul (by decide : (1 : Fin 3) ≠ 2) hx; rw [smul_lie, show SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℂ) = SL3HarmonicIrreducibility.sl3E12 from Subtype.ext rfl, (SL3HarmonicIrreducibility.hwVec_annihilated_by_posRoots p q).2.1, smul_zero]
  have hlam (k : Fin 2) : μ (slNSimpleCoroot 3 (by omega) k) = (![p + q, q, 0] ⟨k.1, by omega⟩ : ℂ) - (![p + q, q, 0] ⟨k.1 + 1, by omega⟩ : ℂ) := by fin_cases k <;> simp [μ, slNSimpleCoroot, slNHij_val_diag]
  exact universal_sun_cubic_anomaly_trace (by omega : 3 ≤ 3) hv ![p + q, q, 0] hlam X Y Z
/-- **Check 3 (All `N ≥ 3`, Exterior Weights `Λ²` and `Λ³`):** any irreducible `sl_N(ℂ)`-module
of fundamental weight `ω_k` (`k ≤ N`, including `k = 2, 3`) matches `slExtRep N k` on all `X, Y, Z`. -/
theorem universal_cubic_check_ext {N k : ℕ} (hN : 3 ≤ N) (hkN : k ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule (SL N) M] [LieModule ℂ (SL N) M] [LieModule.IsIrreducible ℂ (SL N) M]
    {v : M} {μ : Module.Dual ℂ (slNCartanLie N)} (hv : IsHighestWeightVector (slNPosBase N (by omega)) v μ)
    (hlam : ∀ r : Fin (N - 1), μ (slNSimpleCoroot N (by omega) r) = (fundColWeight N k ⟨r.1, by omega⟩ : ℂ) - (fundColWeight N k ⟨r.1 + 1, by omega⟩ : ℂ)) (X Y Z : SL N) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) M) X Y Z = repSymCubicTraceK ℂ (slExtRep N k) X Y Z := by rw [universal_sun_cubic_anomaly_trace hN hv (fundColWeight N k) hlam X Y Z, (slExtRep_highestWeight_bridge hN hkN X Y Z).2.2]
end ConcreteChecks
end
end EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
