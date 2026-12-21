/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Representations.SUNRepBridge
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# All-`N` `SU(N)` Fundamental Exterior (`Λ^k`) and Symmetric (`Sym^p`) Representation Bridge

Constructs concrete Mathlib Lie-algebra representations `SpecialLinear.sl (Fin N) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V`
for all `N ≥ 3`, all exterior powers `Λ^k(ℂ^N)` (`0 ≤ k ≤ N`, covering every fundamental weight `ω₁, …, ω_{N-1}`),
and all symmetric powers `Sym^p(ℂ^N)` (`p : ℕ`, covering all `p • ω₁`), proving exact equality between actual
`Module.finrank`, off-Cartan quadratic Dynkin trace, off-Cartan symmetrized cubic anomaly trace
`repSymCubicTraceK`, and the highest-weight formulas `suWeylDim`, `suDynkinIndex`, and `suCubicAnomaly`.
-/

namespace EverythingIsALie.Lie.SUNExteriorAndSymRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.SUNRepBridge
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. All-`N` Chevalley Trace Lifting & Weighted Power-Sum Contractions -/

/-- The diagonal Cartan subalgebra `𝔥 ⊂ sl_N(ℂ)`. -/
def slCartanSub (N : ℕ) : Submodule ℂ (SL N) :=
  { carrier := {H | ∀ i j : Fin N, i ≠ j → H.val i j = 0}, add_mem' := fun hA hB i j hij => by simp [hA i j hij, hB i j hij],
    zero_mem' := fun _ _ _ => by simp, smul_mem' := fun _ _ hA i j hij => by simp [hA i j hij] }
private def slDiag {N : ℕ} (d : Fin N → ℂ) (hd : ∑ i : Fin N, d i = 0) : SL N := ⟨Matrix.diagonal d, by change Matrix.trace (Matrix.diagonal d) = 0; rw [Matrix.trace_diagonal]; exact hd⟩
private def slRootMat {N : ℕ} (i j : Fin N) (hij : i ≠ j) : SL N := ⟨Matrix.single i j 1, by change Matrix.trace (Matrix.single i j (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single, hij.symm]⟩
private lemma sl_sum_val {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SL N) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((f a).val + ·) ih
private lemma choose_pascal_C (a b : ℕ) : ((a + 1).choose (b + 1) : ℂ) = (a.choose b : ℂ) + (a.choose (b + 1) : ℂ) := by exact_mod_cast Nat.choose_succ_succ a b
private lemma slRootMat_isRootVec {N : ℕ} {i j : Fin N} (hij : i ≠ j) : IsRootVecK (slCartanSub N) (fun h => h.1.val i i - h.1.val j j) (slRootMat i j hij) := fun h => Subtype.ext <| by
  ext a b; change (h.1.val * Matrix.single i j 1 - Matrix.single i j 1 * h.1.val : Mat N) a b = (h.1.val i i - h.1.val j j) * Matrix.single i j 1 a b
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a (fun k _ hka => by rw [h.2 a k hka.symm, zero_mul]) (fun ha => absurd (Finset.mem_univ _) ha), Finset.sum_eq_single b (fun k _ hkb => by rw [h.2 k b hkb, mul_zero]) (fun hb => absurd (Finset.mem_univ _) hb)]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha; subst hb; simp [Matrix.single]
  all_goals simp [Matrix.single, ha, hb]
private lemma sl_zero_rootVec_mem_cartan {N : ℕ} (z : SL N) (hz : IsRootVecK (slCartanSub N) 0 z) : z ∈ slCartanSub N := by
  intro i j hij; let d : Fin N → ℂ := fun k => (if k = i then (1 : ℂ) else 0) + if k = j then (-1 : ℂ) else 0
  have hd : ∑ k : Fin N, d k = 0 := by simp [d, Finset.sum_add_distrib]
  have hbr := congrArg (fun M : SL N => M.val i j) (hz ⟨slDiag d hd, fun a b hab => by simp [slDiag, Matrix.diagonal, hab]⟩)
  simp only [SpecialLinear.sl_bracket, slDiag, Pi.zero_apply, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hbr
  have hdd : d i - d j = 2 := by simp [d, hij, hij.symm]; norm_num
  exact (mul_eq_zero.mp (show (2 : ℂ) * z.val i j = 0 by linear_combination hbr - z.val i j * hdd)).resolve_left two_ne_zero
private def slWeightSpace (N : ℕ) (α : slCartanSub N → ℂ) : Submodule ℂ (SL N) :=
  { carrier := {x | IsRootVecK (slCartanSub N) α x}, add_mem' := fun hx hy h => by rw [lie_add, hx h, hy h, smul_add], zero_mem' := fun h => by rw [lie_zero, smul_zero], smul_mem' := fun _ _ hx h => by rw [lie_smul, hx h, smul_comm] }
private lemma sl_weightSpace_iSup_eq_top (N : ℕ) : (⨆ α : slCartanSub N → ℂ, slWeightSpace N α) = ⊤ := by
  rw [eq_top_iff]; intro X _; have htr : ∑ i : Fin N, X.val i i = 0 := (by simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp X.2)
  let off (i j : Fin N) : SL N := if h : i = j then 0 else X.val i j • slRootMat i j h
  have hdec : X = slDiag (fun i => X.val i i) htr + ∑ i : Fin N, ∑ j : Fin N, off i j := by
    apply Subtype.ext; ext a b
    have hval : (slDiag (fun i => X.val i i) htr + ∑ i : Fin N, ∑ j : Fin N, off i j).val a b = Matrix.diagonal (fun i => X.val i i) a b + ∑ i : Fin N, ∑ j : Fin N, (off i j).val a b := by
      change (slDiag (fun i => X.val i i) htr).val a b + (∑ i : Fin N, ∑ j : Fin N, off i j).val a b = _; rw [sl_sum_val, Matrix.sum_apply]; simp_rw [sl_sum_val, Matrix.sum_apply]; rfl
    rw [hval, Matrix.diagonal_apply]; by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases hij : i = j <;> [ simp [off, hij]; (simp only [off, dif_neg hij, SetLike.val_smul, slRootMat, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]; by_cases hia : i = a <;> [ (subst hia; simp [Ne.symm hij]); simp [hia] ]) ], add_zero]
    · rw [if_neg hab, zero_add, Finset.sum_eq_single a (fun i _ hia => Finset.sum_eq_zero fun j _ => by by_cases hij : i = j <;> simp [off, hij, slRootMat, Matrix.single, hia]) (fun ha => absurd (Finset.mem_univ _) ha),
        Finset.sum_eq_single b (fun j _ hjb => by by_cases haj : a = j <;> simp [off, haj, slRootMat, Matrix.single, hjb]) (fun hb => absurd (Finset.mem_univ _) hb)]; simp [off, hab, slRootMat, Matrix.single]
  have hH : slDiag (fun i => X.val i i) htr ∈ slWeightSpace N 0 := fun h => Subtype.ext <| by
    ext a b; simp only [SpecialLinear.sl_bracket, slDiag, Pi.zero_apply, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : a = b <;> [ (subst hab; ring); simp [h.2 a b hab] ]
  rw [hdec]; refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hH) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  by_cases hij : i = j <;> [ simp [off, hij]; (simp only [off, dif_neg hij]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (slRootMat_isRootVec hij))) ]

/-- Chevalley bilinear restriction on `sl_N(ℂ)` for all `N : ℕ`. -/
theorem sl_invSym2_eq_zero_of_cartan {N : ℕ} (B : SL N →ₗ[ℂ] SL N →ₗ[ℂ] ℂ)
    (hsym : ∀ X Y : SL N, B X Y = B Y X) (hinv : ∀ W X Y : SL N, B ⁅W, X⁆ Y + B X ⁅W, Y⁆ = 0) (hH : ∀ H ∈ slCartanSub N, B H H = 0) : ∀ X Y : SL N, B X Y = 0 := by
  have hH2 : ∀ H₁ ∈ slCartanSub N, ∀ H₂ ∈ slCartanSub N, B H₁ H₂ = 0 := fun H₁ h₁ H₂ h₂ => by
    have hp : B (H₁ + H₂) (H₁ + H₂) = B H₁ H₁ + 2 * B H₁ H₂ + B H₂ H₂ := by simp only [map_add, LinearMap.add_apply, hsym H₂ H₁]; ring
    rw [hH _ ((slCartanSub N).add_mem h₁ h₂), hH H₁ h₁, hH H₂ h₂] at hp; exact (mul_eq_zero.mp (show (2 : ℂ) * B H₁ H₂ = 0 by linear_combination -hp)).resolve_left two_ne_zero
  have hwt : ∀ {α β : slCartanSub N → ℂ} {u v : SL N}, IsRootVecK (slCartanSub N) α u → IsRootVecK (slCartanSub N) β v → B u v = 0 := fun {α β u v} hu hv => by
    by_cases hab : α + β ≠ 0
    · obtain ⟨h, hh⟩ : ∃ h : slCartanSub N, (α + β) h ≠ 0 := by by_contra! hall; exact hab (funext hall)
      have hi := hinv h.1 u v; rw [hu h, hv h, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hi
      exact (mul_eq_zero.mp (show (α + β) h * B u v = 0 by simp only [Pi.add_apply]; linear_combination hi)).resolve_left hh
    · push Not at hab; by_cases hα : α = 0
      · subst hα; rw [show β = 0 by simpa using hab] at hv; exact hH2 u (sl_zero_rootVec_mem_cartan u hu) v (sl_zero_rootVec_mem_cartan v hv)
      · obtain ⟨h, hh⟩ : ∃ h : slCartanSub N, α h ≠ 0 := by by_contra! hall; exact hα (funext hall)
        have hβ : β = -α := eq_neg_of_add_eq_zero_right hab; have hvu : ⁅v, u⁆ ∈ slCartanSub N := sl_zero_rootVec_mem_cartan _ (by have hbr := hv.bracket hu; rwa [hβ, neg_add_cancel] at hbr)
        have hi := hinv v h.1 u; rw [show ⁅v, h.1⁆ = α h • v by rw [← lie_skew, hv h, hβ, Pi.neg_apply, neg_smul, neg_neg], map_smul, LinearMap.smul_apply, smul_eq_mul, hH2 h.1 h.2 ⁅v, u⁆ hvu, add_zero, hsym v u] at hi
        exact (mul_eq_zero.mp hi).resolve_left hh
  intro X Y; exact LinearMap.mem_ker.mp ((sl_weightSpace_iSup_eq_top N ▸ iSup_le fun _ _ hu =>
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ((sl_weightSpace_iSup_eq_top N ▸ iSup_le fun _ _ hv => LinearMap.mem_ker.mpr (hwt hu hv) : ⊤ ≤ LinearMap.ker (B _)) trivial)) : ⊤ ≤ LinearMap.ker (B.flip Y)) trivial)

/-- Lift a diagonal Cartan quadratic trace identity to all `X, Y : SL N`. -/
theorem sl_quadTrace_of_cartan {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ V) (c : ℂ)
    (hH : ∀ H ∈ slCartanSub N, LinearMap.trace ℂ V (ρ H * ρ H) = c * Matrix.trace (H.val * H.val)) : ∀ X Y : SL N, LinearMap.trace ℂ V (ρ X * ρ Y) = c * Matrix.trace (X.val * Y.val) := by
  have hca : ∀ A C : SL N, (A + C).val = A.val + C.val := fun _ _ => rfl
  let B : SL N →ₗ[ℂ] SL N →ₗ[ℂ] ℂ :=
    ⟨⟨fun A => ⟨⟨fun C => LinearMap.trace ℂ V (ρ A * ρ C) - c * Matrix.trace (A.val * C.val), fun _ _ => by simp only [map_add, mul_add, hca, Matrix.trace_add]; ring⟩,
        fun _ _ => by simp only [map_smul, Algebra.mul_smul_comm, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring⟩,
      fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul, hca, Matrix.trace_add]; ring⟩,
      fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Algebra.smul_mul_assoc, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring⟩
  intro X Y; refine sub_eq_zero.mp (sl_invSym2_eq_zero_of_cartan B (fun A C => by change LinearMap.trace ℂ V (ρ A * ρ C) - c * Matrix.trace (A.val * C.val) = _; rw [LinearMap.trace_mul_comm, Matrix.trace_mul_comm]; rfl)
    (fun W A C => by
      change (LinearMap.trace ℂ V (ρ ⁅W, A⁆ * ρ C) - c * Matrix.trace (⁅W, A⁆.val * C.val)) + (LinearMap.trace ℂ V (ρ A * ρ ⁅W, C⁆) - c * Matrix.trace (A.val * ⁅W, C⁆.val)) = 0
      simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, SpecialLinear.sl_bracket]
      have h1 : LinearMap.trace ℂ V ((ρ W * ρ A - ρ A * ρ W) * ρ C + ρ A * (ρ W * ρ C - ρ C * ρ W)) = 0 := by rw [show (ρ W * ρ A - ρ A * ρ W) * ρ C + ρ A * (ρ W * ρ C - ρ C * ρ W) = ρ W * (ρ A * ρ C) - (ρ A * ρ C) * ρ W by simp only [sub_mul, mul_sub, mul_assoc]; abel, map_sub, LinearMap.trace_mul_comm, sub_self]
      have h2 : Matrix.trace ((W.val * A.val - A.val * W.val) * C.val + A.val * (W.val * C.val - C.val * W.val)) = 0 := by rw [show (W.val * A.val - A.val * W.val) * C.val + A.val * (W.val * C.val - C.val * W.val) = W.val * (A.val * C.val) - (A.val * C.val) * W.val by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
      rw [map_add] at h1; rw [Matrix.trace_add] at h2; linear_combination h1 - c * h2) (fun H hh => sub_eq_zero.mpr (hH H hh)) X Y)

/-- Lift a diagonal Cartan cubic anomaly identity to all `X, Y, Z : SL N`. -/
theorem sl_cubicTrace_of_cartan {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : SL N →ₗ⁅ℂ⁆ Module.End ℂ V) (c : ℂ)
    (hH : ∀ H ∈ slCartanSub N, repSymCubicTraceK ℂ ρ H H H = c * repSymCubicTraceK ℂ (slFundRep N) H H H) : ∀ X Y Z : SL N, repSymCubicTraceK ℂ ρ X Y Z = c * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  let F₁ := repSymCubicFormK ℂ ρ; let F₂ := repSymCubicFormK ℂ (slFundRep N)
  let T : InvSym3FormK ℂ (SL N) := ⟨F₁.toFun - c • F₂.toFun, fun A B C => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, F₁.symm12, F₂.symm12],
    fun A B C => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, F₁.symm23, F₂.symm23], fun W A B C => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linear_combination F₁.lie_inv W A B C - c * F₂.lie_inv W A B C⟩
  intro X Y Z; exact sub_eq_zero.mp ((chevalley_cubic_restriction_injective_field (slCartanSub N) (slWeightSpace N) sl_zero_rootVec_mem_cartan (fun _ _ hx => hx) (sl_weightSpace_iSup_eq_top N) T).mp (fun H hh => sub_eq_zero.mpr (hH H hh)) X Y Z)

private lemma cartan_diag_traces {N : ℕ} {H : SL N} (hH : H ∈ slCartanSub N) :
    (∑ i : Fin N, H.val i i = 0) ∧ (Matrix.trace (H.val * H.val) = ∑ i : Fin N, H.val i i ^ 2) ∧ (repSymCubicTraceK ℂ (slFundRep N) H H H = 2 * ∑ i : Fin N, H.val i i ^ 3) := by
  have h0 : ∑ i : Fin N, H.val i i = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp H.2
  have h2 : Matrix.trace (H.val * H.val) = ∑ i : Fin N, H.val i i ^ 2 := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single i (fun k _ hki => by rw [hH i k hki.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), sq]
  have h3 : Matrix.trace (H.val * H.val * H.val) = ∑ i : Fin N, H.val i i ^ 3 := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single i (fun k _ hki => by rw [hH k i hki, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun k _ hki => by rw [hH i k hki.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), pow_three, mul_assoc]
  exact ⟨h0, h2, by rw [slFundRep_cubicTrace_eq, h3]; ring⟩
private lemma trace_of_diag_equiv {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι] (e : V ≃ₗ[ℂ] (ι → ℂ)) (F : Module.End ℂ V) (lam : ι → ℂ)
    (hF : ∀ v : V, ∀ a : ι, e (F v) a = lam a * e v a) : LinearMap.trace ℂ V F = ∑ a : ι, lam a := by
  rw [← LinearMap.trace_conj' F e, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), Matrix.trace]
  exact Finset.sum_congr rfl fun a _ => by change (e (F (e.symm (Pi.single a (1 : ℂ))))) a = lam a; rw [hF, e.apply_symm_apply, Pi.single_eq_same, mul_one]
private lemma sum_weighted_sq {N : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin N → ℂ) (h : Fin N → ℂ) (hh : ∑ i : Fin N, h i = 0) (c₁ c₂ : ℂ)
    (h1 : ∀ i : Fin N, ∑ a : ι, w a i ^ 2 = c₁) (h2 : ∀ i j : Fin N, i ≠ j → ∑ a : ι, w a i * w a j = c₂) : ∑ a : ι, (∑ i : Fin N, h i * w a i) ^ 2 = (c₁ - c₂) * ∑ i : Fin N, h i ^ 2 := by
  simp_rw [show ∀ a : ι, (∑ i : Fin N, h i * w a i) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, (h i * h j) * (w a i * w a j) from fun a => by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
  rw [show ∑ a : ι, ∑ i : Fin N, ∑ j : Fin N, (h i * h j) * (w a i * w a j) = ∑ i : Fin N, ∑ j : Fin N, (h i * h j) * (∑ a : ι, w a i * w a j) by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]]
  have hcoef (i j : Fin N) : (h i * h j) * (∑ a : ι, w a i * w a j) = c₂ * (h i * h j) + if i = j then (c₁ - c₂) * h i ^ 2 else 0 := by
    by_cases hij : i = j <;> [ (subst hij; rw [if_pos rfl, show (∑ a : ι, w a i * w a i) = c₁ by simp_rw [← sq]; exact h1 i]; ring); (rw [h2 i j hij, if_neg hij]; ring) ]
  simp_rw [hcoef, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial, hh, mul_zero, Finset.sum_const_zero, mul_zero, zero_add, ← Finset.mul_sum]
private lemma sum_weighted_cube {N : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin N → ℂ) (h : Fin N → ℂ) (hh : ∑ i : Fin N, h i = 0) (c₁ c₂ c₃ : ℂ)
    (h1 : ∀ i : Fin N, ∑ a : ι, w a i ^ 3 = c₁) (h2 : ∀ i j : Fin N, i ≠ j → ∑ a : ι, w a i ^ 2 * w a j = c₂) (h3 : ∀ i j l : Fin N, i ≠ j → i ≠ l → j ≠ l → ∑ a : ι, w a i * w a j * w a l = c₃) :
    ∑ a : ι, (∑ i : Fin N, h i * w a i) ^ 3 = (c₁ - 3 * c₂ + 2 * c₃) * ∑ i : Fin N, h i ^ 3 := by
  simp_rw [show ∀ a : ι, (∑ i : Fin N, h i * w a i) ^ 3 = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (h i * h j * h l) * (w a i * w a j * w a l) from fun a => by simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
  rw [show ∑ a : ι, ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (h i * h j * h l) * (w a i * w a j * w a l) = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (h i * h j * h l) * (∑ a : ι, w a i * w a j * w a l) by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]]
  have hcoef (i j l : Fin N) : (h i * h j * h l) * (∑ a : ι, w a i * w a j * w a l) = c₃ * (h i * h j * h l) +
      (c₂ - c₃) * ((if i = j then h i ^ 2 * h l else 0) + (if i = l then h i ^ 2 * h j else 0) + (if j = l then h j ^ 2 * h i else 0)) + (if i = j ∧ j = l then (c₁ - 3 * c₂ + 2 * c₃) * h i ^ 3 else 0) := by
    by_cases hij : i = j
    · subst hij; by_cases hil : i = l <;> [ (subst hil; rw [show (∑ a : ι, w a i * w a i * w a i) = c₁ by simp_rw [show ∀ x : ℂ, x * x * x = x ^ 3 by intro; ring]; exact h1 i, if_pos rfl, if_pos ⟨rfl, rfl⟩]; ring); (rw [show (∑ a : ι, w a i * w a i * w a l) = c₂ by simp_rw [← sq]; exact h2 i l hil, if_pos rfl, if_neg hil, if_neg (fun h => hil h.2)]; ring) ]
    · by_cases hil : i = l
      · subst hil; rw [show (∑ a : ι, w a i * w a j * w a i) = c₂ by simp_rw [show ∀ x y : ℂ, x * y * x = x ^ 2 * y by intros; ring]; exact h2 i j hij, if_neg hij, if_pos rfl, if_neg (Ne.symm hij), if_neg (fun h => hij h.1)]; ring
      · by_cases hjl : j = l <;> [ (subst hjl; rw [show (∑ a : ι, w a i * w a j * w a j) = c₂ by simp_rw [show ∀ x y : ℂ, x * y * y = y ^ 2 * x by intros; ring]; exact h2 j i (Ne.symm hij), if_neg hij, if_pos rfl, if_neg (fun h => hij h.1)]; ring); (rw [h3 i j l hij hil hjl, if_neg hij, if_neg hil, if_neg hjl, if_neg (fun h => hij h.1)]; ring) ]
  simp_rw [hcoef, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hz2a : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (if i = j then h i ^ 2 * h l else 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun _ _ => if_neg hji.symm) (fun h => absurd (Finset.mem_univ _) h)]; simp [← Finset.mul_sum, hh]
  have hz2b : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (if i = l then h i ^ 2 * h j else 0) = 0 := by simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial, ← Finset.mul_sum, hh, mul_zero, Finset.sum_const_zero]
  have hz2c : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (if j = l then h j ^ 2 * h i else 0) = 0 := by simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hh, mul_zero, Finset.sum_const_zero]
  have hdiag : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (if i = j ∧ j = l then (c₁ - 3 * c₂ + 2 * c₃) * h i ^ 3 else 0) = (c₁ - 3 * c₂ + 2 * c₃) * ∑ i : Fin N, h i ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun _ _ => if_neg (fun h => hji h.1.symm)) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun l _ hli => if_neg (fun h => hli h.2.symm)) (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]
  simp_rw [hh, mul_zero, Finset.sum_const_zero, Finset.sum_add_distrib, hz2a, hz2b, hz2c, hdiag]; ring

/-! ### 2. All Fundamental Exterior Powers `Λ^k(ℂ^N)` (`slExtRep N k`) -/

/-- `k`-element subsets of `Fin N` indexing the standard basis of `Λ^k(ℂ^N)`. -/
abbrev FinsetK (N k : ℕ) := {S : Finset (Fin N) // S.card = k}
/-- Concrete vector space realizing `Λ^k(ℂ^N)` via alternating `k`-forms on `ℂ^N`. -/
abbrev ExtSpace (N k : ℕ) := AlternatingMap ℂ (Fin N → ℂ) ℂ (Fin k)
/-- Exact quadratic Dynkin coefficient `C(N - 2, k - 1)` for `Λ^k(ℂ^N)`. -/
def extQuadCoeff (N k : ℕ) : ℕ := if k = 0 then 0 else (N - 2).choose (k - 1)
/-- Exact cubic anomaly coefficient `C(N - 3, k - 1) - C(N - 3, k - 2)` for `Λ^k(ℂ^N)`. -/
def extCubicCoeff (N k : ℕ) : ℤ := if k = 0 then 0 else if k = 1 then 1 else ((N - 3).choose (k - 1) : ℤ) - ((N - 3).choose (k - 2) : ℤ)
/-- Partition highest weight `(1, …, 1, 0, …, 0)` (`k` ones) for the `k`-th fundamental weight `ω_k`. -/
def fundColWeight (N k : ℕ) : Fin N → ℕ := fun i => if i.1 < k then 1 else 0
private def stdVec {N : ℕ} (i : Fin N) : Fin N → ℂ := Pi.single (M := fun _ => ℂ) i (1 : ℂ)
private def detAlt {N k : ℕ} (S : FinsetK N k) : ExtSpace N k := (Matrix.detRowAlternating (R := ℂ) (n := Fin k)).compLinearMap { toFun := fun v r => v (S.1.orderEmbOfFin S.2 r), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private lemma alt_sum_apply {N k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ExtSpace N k) (v : Fin k → Fin N → ℂ) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma detAlt_basis {N k : ℕ} (S T : FinsetK N k) : detAlt S (fun r => stdVec (T.1.orderEmbOfFin T.2 r)) = if S = T then 1 else 0 := by
  change Matrix.det (fun a b : Fin k => stdVec (T.1.orderEmbOfFin T.2 a) (S.1.orderEmbOfFin S.2 b)) = _
  by_cases hST : S = T
  · subst hST; rw [if_pos rfl, show (fun a b : Fin k => stdVec (S.1.orderEmbOfFin S.2 a) (S.1.orderEmbOfFin S.2 b)) = (1 : Matrix (Fin k) (Fin k) ℂ) by ext a b; by_cases hab : a = b <;> [ (subst hab; simp [stdVec]); simp [stdVec, Matrix.one_apply_ne hab, Pi.single_eq_of_ne ((S.1.orderEmbOfFin S.2).injective.ne (Ne.symm hab))] ], Matrix.det_one]
  · rw [if_neg hST]; obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp (fun hsub => hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2]))))
    obtain ⟨b, hb⟩ : ∃ b : Fin k, S.1.orderEmbOfFin S.2 b = x := by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hxS
    exact Matrix.det_eq_zero_of_column_eq_zero b fun a => Pi.single_eq_of_ne (by rw [hb]; intro heq; exact hxT (heq ▸ Finset.orderEmbOfFin_mem T.1 T.2 a)) _
private lemma alt_ext_on_finsetK {N k : ℕ} {f g : ExtSpace N k} (hfg : ∀ S : FinsetK N k, f (fun r => stdVec (S.1.orderEmbOfFin S.2 r)) = g (fun r => stdVec (S.1.orderEmbOfFin S.2 r))) : f = g := by
  apply AlternatingMap.coe_multilinearMap_injective; refine Module.Basis.ext_multilinear (fun _ : Fin k => Pi.basisFun ℂ (Fin N)) fun ι => ?_
  simp only [AlternatingMap.coe_multilinearMap, Pi.basisFun_apply]; change f (fun r => stdVec (ι r)) = g (fun r => stdVec (ι r))
  by_cases hinj : Function.Injective ι
  · let S : FinsetK N k := ⟨Finset.univ.image ι, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    let gEquiv : Fin k ≃ S.1 := Equiv.ofBijective (fun r => ⟨ι r, Finset.mem_image_of_mem ι (Finset.mem_univ r)⟩) ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy; exact ⟨r, Subtype.ext hr⟩⟩
    let σ : Equiv.Perm (Fin k) := gEquiv.trans (S.1.orderIsoOfFin S.2).symm.toEquiv
    rw [show (fun r => stdVec (ι r)) = (fun j => stdVec (S.1.orderEmbOfFin S.2 j)) ∘ σ from funext fun r => congrArg stdVec (congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply (gEquiv r))).symm, f.map_perm, g.map_perm, hfg S]
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨a, b, hab, hne⟩ := hinj; rw [f.map_eq_zero_of_eq _ (by simp [hab]) hne, g.map_eq_zero_of_eq _ (by simp [hab]) hne]

/-- Coordinate equivalence `ExtSpace N k ≃ₗ[ℂ] (FinsetK N k → ℂ)`. -/
def extEquiv (N k : ℕ) : ExtSpace N k ≃ₗ[ℂ] (FinsetK N k → ℂ) :=
  { toFun := fun f S => f (fun r => stdVec (S.1.orderEmbOfFin S.2 r)), invFun := fun c => ∑ S : FinsetK N k, c S • detAlt S, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    left_inv := fun f => (alt_ext_on_finsetK fun T => by dsimp only; rw [alt_sum_apply]; simp only [AlternatingMap.smul_apply, detAlt_basis, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]).symm,
    right_inv := fun c => funext fun T => by dsimp only; rw [alt_sum_apply]; simp only [AlternatingMap.smul_apply, detAlt_basis, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial] }
instance extSpace_finite (N k : ℕ) : Module.Finite ℂ (ExtSpace N k) := Module.Finite.equiv (extEquiv N k).symm

/-- Derivation action of `X : Mat N` on alternating `k`-forms `ExtSpace N k`. -/
def matExtOp {N k : ℕ} (X : Mat N) : Module.End ℂ (ExtSpace N k) where
  toFun f :=
    { toFun := fun v => ∑ r : Fin k, f (Function.update v r (Matrix.toLin' Xᵀ (v r)))
      map_update_add' := fun v i x y => by
        cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k); rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hri : r = i <;> [ (subst hri; simp only [Function.update_self, map_add, f.map_update_add, Function.update_idem]); rw [Function.update_of_ne hri, Function.update_of_ne hri, Function.update_of_ne hri, Function.update_comm (Ne.symm hri), f.map_update_add, Function.update_comm hri, Function.update_comm hri] ]
      map_update_smul' := fun v i c x => by
        cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k); rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hri : r = i <;> [ (subst hri; simp only [Function.update_self, map_smul, f.map_update_smul, Function.update_idem]); rw [Function.update_of_ne hri, Function.update_of_ne hri, Function.update_comm (Ne.symm hri), f.map_update_smul, Function.update_comm hri] ]
      map_eq_zero_of_eq' := fun v i j hv hij => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, f (Function.update v r (Matrix.toLin' Xᵀ (v r))) = 0 := Finset.sum_eq_zero fun r hr => f.map_eq_zero_of_eq _ (by
          have hrj := (Finset.mem_erase.mp hr).1; have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1; simp [Function.update_of_ne (Ne.symm hri), Function.update_of_ne (Ne.symm hrj), hv]) hij
        have hswap : Function.update v j (Matrix.toLin' Xᵀ (v j)) = Function.update v i (Matrix.toLin' Xᵀ (v i)) ∘ Equiv.swap i j := funext fun r => by
          by_cases hri : r = i <;> [ (subst hri; simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, hv]); (by_cases hrj : r = j <;> [ (subst hrj; simp [hv]); simp [Function.update_of_ne hri, Function.update_of_ne hrj, Equiv.swap_apply_of_ne_of_ne hri hrj] ]) ]
        rw [hrest, add_zero, hswap, f.map_swap _ hij, add_neg_cancel] }
  map_add' _ _ := AlternatingMap.ext fun _ => by simp [Finset.sum_add_distrib]
  map_smul' _ _ := AlternatingMap.ext fun _ => by simp [Finset.mul_sum]
private lemma matExtOp_apply {N k : ℕ} (X : Mat N) (f : ExtSpace N k) (v : Fin k → Fin N → ℂ) : matExtOp X f v = ∑ r : Fin k, f (Function.update v r (Matrix.toLin' Xᵀ (v r))) := rfl
/-- Concrete Lie-algebra representation `sl_N(ℂ) →ₗ⁅ℂ⁆ End(Λ^k(ℂ^N))` for all `N, k : ℕ`. -/
def slExtRep (N k : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (ExtSpace N k) where
  toFun X := matExtOp X.val
  map_add' X Y := LinearMap.ext fun f => AlternatingMap.ext fun v => by simp only [LinearMap.add_apply, AlternatingMap.add_apply, matExtOp_apply, show (X + Y).val = X.val + Y.val from rfl, Matrix.transpose_add, map_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => f.map_update_add _ _ _ _
  map_smul' c X := LinearMap.ext fun f => AlternatingMap.ext fun v => by simp only [LinearMap.smul_apply, AlternatingMap.smul_apply, RingHom.id_apply, matExtOp_apply, SetLike.val_smul, Matrix.transpose_smul, map_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ => f.map_update_smul _ _ _ _
  map_lie' {X Y} := LinearMap.ext fun f => AlternatingMap.ext fun v => by
    let A := Matrix.toLin' X.valᵀ; let B := Matrix.toLin' Y.valᵀ
    have hcomp (M₁ M₂ : Module.End ℂ (Fin N → ℂ)) : ∑ r : Fin k, ∑ s : Fin k, f (Function.update (Function.update v r (M₁ (v r))) s (M₂ ((Function.update v r (M₁ (v r))) s))) = (∑ r : Fin k, f (Function.update v r ((M₂ ∘ₗ M₁) (v r)))) + ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r, f (Function.update (Function.update v r (M₁ (v r))) s (M₂ (v s))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]; congr 1 <;> [ simp [Function.update_idem, Function.update_self]; exact Finset.sum_congr rfl fun s hs => by simp [Function.update_of_ne (Finset.mem_erase.mp hs).1] ]
    have herase (g : Fin k → ℂ) (r : Fin k) : ∑ s ∈ Finset.univ.erase r, g s = ∑ s : Fin k, if s = r then 0 else g s := by rw [← Finset.add_sum_erase Finset.univ (fun s => if s = r then 0 else g s) (Finset.mem_univ r), if_pos rfl, zero_add]; exact Finset.sum_congr rfl fun s hs => (if_neg (Finset.mem_erase.mp hs).1).symm
    have hoff : ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r, f (Function.update (Function.update v r (A (v r))) s (B (v s))) = ∑ r : Fin k, ∑ s ∈ Finset.univ.erase r, f (Function.update (Function.update v r (B (v r))) s (A (v s))) := by
      simp_rw [herase]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases hsr : s = r <;> [ (subst hsr; simp); rw [if_neg hsr, if_neg (Ne.symm hsr), Function.update_comm hsr] ]
    change matExtOp ⁅X, Y⁆.val f v = matExtOp X.val (matExtOp Y.val f) v - matExtOp Y.val (matExtOp X.val f) v
    simp only [matExtOp_apply, SpecialLinear.sl_bracket]; rw [hcomp A B, hcomp B A, hoff, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply, f.map_update_sub, show B ∘ₗ A = Matrix.toLin' (X.val * Y.val)ᵀ by rw [← Matrix.toLin'_mul, Matrix.transpose_mul], show A ∘ₗ B = Matrix.toLin' (Y.val * X.val)ᵀ by rw [← Matrix.toLin'_mul, Matrix.transpose_mul]]
private lemma extEquiv_slExtRep_cartan {N k : ℕ} {H : SL N} (hH : H ∈ slCartanSub N) (f : ExtSpace N k) (S : FinsetK N k) : extEquiv N k (slExtRep N k H f) S = (∑ i ∈ S.1, H.val i i) * extEquiv N k f S := by
  have hHt : H.valᵀ = H.val := Matrix.ext fun i j => by by_cases hij : i = j <;> [ (subst hij; rfl); simp [hH j i (Ne.symm hij), hH i j hij] ]
  have hsingle (a : Fin N) : Matrix.toLin' H.valᵀ (stdVec a) = H.val a a • stdVec a := by
    rw [hHt]; ext b; change (H.val *ᵥ stdVec a) b = _; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, stdVec]
    rw [Finset.sum_eq_single a (fun c _ hca => by simp [Pi.single_eq_of_ne hca]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    by_cases hba : b = a <;> [ (subst hba; simp); simp [hH b a hba, Pi.single_eq_of_ne hba] ]
  change matExtOp H.val f (fun j => stdVec (S.1.orderEmbOfFin S.2 j)) = _; rw [matExtOp_apply]; simp_rw [hsingle, f.map_update_smul, Function.update_eq_self, smul_eq_mul, ← Finset.sum_mul]; congr 1
  exact Finset.sum_bij (fun r _ => S.1.orderEmbOfFin S.2 r) (fun r _ => Finset.orderEmbOfFin_mem S.1 S.2 r) (fun _ _ _ _ h => (S.1.orderEmbOfFin S.2).injective h)
    (fun x hx => by obtain ⟨r, hr⟩ : x ∈ Set.range (S.1.orderEmbOfFin S.2) := (by rw [Finset.range_orderEmbOfFin]; exact hx); exact ⟨r, Finset.mem_univ r, hr⟩) (fun _ _ => rfl)
private lemma ext_superset_sum {N k : ℕ} (A : Finset (Fin N)) : ∑ S : FinsetK N k, (if A ⊆ S.1 then (1 : ℂ) else 0) = if A.card ≤ k then ((N - A.card).choose (k - A.card) : ℂ) else 0 := by
  rw [Finset.sum_boole]; by_cases hle : A.card ≤ k
  · rw [if_pos hle]; exact_mod_cast (show (Finset.univ.filter (fun S : FinsetK N k => A ⊆ S.1)).card = (N - A.card).choose (k - A.card) by
      rw [← show (Finset.univ \ A).card = N - A.card by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin], ← Finset.card_powersetCard]
      refine Finset.card_bij (fun S _ => S.1 \ A)
        (fun S hS => by have hsub := (Finset.mem_filter.mp hS).2; rw [Finset.mem_powersetCard]; exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.2]⟩)
        (fun S₁ h₁ S₂ h₂ heq => Subtype.ext <| by rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2, heq, Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2])
        (fun T hT => by rw [Finset.mem_powersetCard] at hT; have hdisj : Disjoint T A := Finset.disjoint_left.mpr fun x hxT hxA => (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxA
                        exact ⟨⟨T ∪ A, by rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hle]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩))
  · rw [if_neg hle, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun (S : FinsetK N k) _ hsub => hle (S.2 ▸ Finset.card_le_card hsub)), Nat.cast_zero]
private lemma ext_moments (N k : ℕ) :
    let w : FinsetK N k → Fin N → ℂ := fun S i => if i ∈ S.1 then 1 else 0
    (∀ i : Fin N, ∑ S : FinsetK N k, w S i ^ 2 = if 1 ≤ k then ((N - 1).choose (k - 1) : ℂ) else 0) ∧
    (∀ i : Fin N, ∑ S : FinsetK N k, w S i ^ 3 = if 1 ≤ k then ((N - 1).choose (k - 1) : ℂ) else 0) ∧
    (∀ i j : Fin N, i ≠ j → ∑ S : FinsetK N k, w S i * w S j = if 2 ≤ k then ((N - 2).choose (k - 2) : ℂ) else 0) ∧
    (∀ i j : Fin N, i ≠ j → ∑ S : FinsetK N k, w S i ^ 2 * w S j = if 2 ≤ k then ((N - 2).choose (k - 2) : ℂ) else 0) ∧
    (∀ i j l : Fin N, i ≠ j → i ≠ l → j ≠ l → ∑ S : FinsetK N k, w S i * w S j * w S l = if 3 ≤ k then ((N - 3).choose (k - 3) : ℂ) else 0) :=
  ⟨fun i => by simp_rw [show ∀ S : FinsetK N k, (if i ∈ S.1 then (1 : ℂ) else 0) ^ 2 = if ({i} : Finset (Fin N)) ⊆ S.1 then 1 else 0 from fun _ => by simp, ext_superset_sum, Finset.card_singleton],
   fun i => by simp_rw [show ∀ S : FinsetK N k, (if i ∈ S.1 then (1 : ℂ) else 0) ^ 3 = if ({i} : Finset (Fin N)) ⊆ S.1 then 1 else 0 from fun _ => by simp, ext_superset_sum, Finset.card_singleton],
   fun i j hij => by simp_rw [show ∀ S : FinsetK N k, (if i ∈ S.1 then (1 : ℂ) else 0) * (if j ∈ S.1 then 1 else 0) = if ({i, j} : Finset (Fin N)) ⊆ S.1 then 1 else 0 from fun S => by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> simp [hi, hj], ext_superset_sum, Finset.card_pair hij],
   fun i j hij => by simp_rw [show ∀ S : FinsetK N k, (if i ∈ S.1 then (1 : ℂ) else 0) ^ 2 * (if j ∈ S.1 then 1 else 0) = if ({i, j} : Finset (Fin N)) ⊆ S.1 then 1 else 0 from fun S => by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> simp [hi, hj], ext_superset_sum, Finset.card_pair hij],
   fun i j l hij hil hjl => by
     have h3c : ({i, j, l} : Finset (Fin N)).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
     simp_rw [show ∀ S : FinsetK N k, (if i ∈ S.1 then (1 : ℂ) else 0) * (if j ∈ S.1 then 1 else 0) * (if l ∈ S.1 then 1 else 0) = if ({i, j, l} : Finset (Fin N)) ⊆ S.1 then 1 else 0 from fun S => by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> by_cases hl : l ∈ S.1 <;> simp [hi, hj, hl], ext_superset_sum, h3c]⟩

/-- **Exact dimension of `Λ^k(ℂ^N)` for all `N, k : ℕ`.** -/
theorem slExtRep_finrank (N k : ℕ) : Module.finrank ℂ (ExtSpace N k) = N.choose k := by
  rw [(extEquiv N k).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, show Finset.univ.filter (fun S : Finset (Fin N) => S.card = k) = Finset.univ.powersetCard k by ext; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- **Exact off-Cartan quadratic Dynkin trace for `Λ^k(ℂ^N)` (all `N ≥ 2`, all `k`, all `X, Y`).** -/
theorem slExtRep_quadTrace {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (X Y : SL N) : LinearMap.trace ℂ (ExtSpace N k) (slExtRep N k X * slExtRep N k Y) = (extQuadCoeff N k : ℂ) * Matrix.trace (X.val * Y.val) := by
  refine sl_quadTrace_of_cartan (slExtRep N k) (extQuadCoeff N k : ℂ) (fun H hH => ?_) X Y; obtain ⟨h0, h2, _⟩ := cartan_diag_traces hH
  have htr : LinearMap.trace ℂ (ExtSpace N k) (slExtRep N k H * slExtRep N k H) = ∑ S : FinsetK N k, (∑ i ∈ S.1, H.val i i) ^ 2 := trace_of_diag_equiv (extEquiv N k) _ _ fun f S => by rw [Module.End.mul_apply, extEquiv_slExtRep_cartan hH, extEquiv_slExtRep_cartan hH]; ring
  rw [htr, h2]; simp_rw [show ∀ S : FinsetK N k, ∑ i ∈ S.1, H.val i i = ∑ i : Fin N, H.val i i * (if i ∈ S.1 then 1 else 0) from fun S => by simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
  obtain ⟨h1, _, h12, _, _⟩ := ext_moments N k; rw [sum_weighted_sq (fun S : FinsetK N k => fun i : Fin N => if i ∈ S.1 then (1 : ℂ) else 0) (fun i => H.val i i) h0 (if 1 ≤ k then ((N - 1).choose (k - 1) : ℂ) else 0) (if 2 ≤ k then ((N - 2).choose (k - 2) : ℂ) else 0) h1 h12]; congr 1
  rcases k with _ | _ | k' <;> [ simp [extQuadCoeff]; simp [extQuadCoeff]; (simp only [extQuadCoeff, show 1 ≤ k' + 2 by omega, show 2 ≤ k' + 2 by omega, show k' + 2 ≠ 0 by omega, if_pos trivial, if_false, show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega]; have hpas := choose_pascal_C (N - 2) k'; rw [show N - 2 + 1 = N - 1 by omega] at hpas; linear_combination hpas) ]
/-- **Exact off-Cartan cubic anomaly trace for `Λ^k(ℂ^N)` (all `N ≥ 3`, all `k`, all `X, Y, Z`).** -/
theorem slExtRep_cubicTrace {N : ℕ} (hN : 3 ≤ N) (k : ℕ) (X Y Z : SL N) : repSymCubicTraceK ℂ (slExtRep N k) X Y Z = (extCubicCoeff N k : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  refine sl_cubicTrace_of_cartan (slExtRep N k) (extCubicCoeff N k : ℂ) (fun H hH => ?_) X Y Z; obtain ⟨h0, _, h3⟩ := cartan_diag_traces hH
  have htr : LinearMap.trace ℂ (ExtSpace N k) (slExtRep N k H ^ 3) = ∑ S : FinsetK N k, (∑ i ∈ S.1, H.val i i) ^ 3 := trace_of_diag_equiv (extEquiv N k) _ _ fun f S => by rw [pow_three, Module.End.mul_apply, Module.End.mul_apply, extEquiv_slExtRep_cartan hH, extEquiv_slExtRep_cartan hH, extEquiv_slExtRep_cartan hH]; ring
  rw [repSymCubicTraceK_diag, htr, h3]; simp_rw [show ∀ S : FinsetK N k, ∑ i ∈ S.1, H.val i i = ∑ i : Fin N, H.val i i * (if i ∈ S.1 then 1 else 0) from fun S => by simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
  obtain ⟨_, h1, _, h2, h3m⟩ := ext_moments N k; rw [sum_weighted_cube (fun S : FinsetK N k => fun i : Fin N => if i ∈ S.1 then (1 : ℂ) else 0) (fun i => H.val i i) h0 (if 1 ≤ k then ((N - 1).choose (k - 1) : ℂ) else 0) (if 2 ≤ k then ((N - 2).choose (k - 2) : ℂ) else 0) (if 3 ≤ k then ((N - 3).choose (k - 3) : ℂ) else 0) h1 h2 h3m]
  have hcoeff : (if 1 ≤ k then ((N - 1).choose (k - 1) : ℂ) else 0) - 3 * (if 2 ≤ k then ((N - 2).choose (k - 2) : ℂ) else 0) + 2 * (if 3 ≤ k then ((N - 3).choose (k - 3) : ℂ) else 0) = (extCubicCoeff N k : ℂ) := by
    rcases k with _ | _ | _ | k' <;> [ simp [extCubicCoeff]; simp [extCubicCoeff]; (simp only [extCubicCoeff, show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, show ¬(3 ≤ 2) by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_pos trivial, if_false, Int.cast_sub, Int.cast_natCast]; rw [show (0 + 1 + 1 - 1 : ℕ) = 1 by omega, show (0 + 1 + 1 - 2 : ℕ) = 0 by omega, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 3 ≤ N)]; push_cast; ring); (simp only [extCubicCoeff, show 1 ≤ k' + 3 by omega, show 2 ≤ k' + 3 by omega, show 3 ≤ k' + 3 by omega, show k' + 3 ≠ 0 by omega, show k' + 3 ≠ 1 by omega, if_pos trivial, if_false, show k' + 3 - 1 = k' + 2 by omega, show k' + 3 - 2 = k' + 1 by omega, show k' + 3 - 3 = k' by omega]; have hp1 := choose_pascal_C (N - 2) (k' + 1); rw [show N - 2 + 1 = N - 1 by omega] at hp1; have hp2 := choose_pascal_C (N - 3) k'; rw [show N - 3 + 1 = N - 2 by omega] at hp2; have hp3 := choose_pascal_C (N - 3) (k' + 1); rw [show N - 3 + 1 = N - 2 by omega] at hp3; push_cast; linear_combination hp1 - 2 * hp2 + hp3) ]
  rw [hcoeff]; ring

/-! ### 3. All Symmetric Powers `Sym^p(ℂ^N)` (`slSymRep N p`) -/

/-- Degree-`p` monomials in `N` variables, indexed as a finite subtype. -/
abbrev MonN (N p : ℕ) := {a : Fin N → Fin (p + 1) // ∑ i : Fin N, (a i : ℕ) = p}
/-- Exact quadratic Dynkin coefficient `C(N + p, p - 1)` for `Sym^p(ℂ^N)`. -/
def symQuadCoeff (N p : ℕ) : ℕ := if p = 0 then 0 else (N + p).choose (p - 1)
/-- Exact cubic anomaly coefficient `C(N + p + 1, p - 1) + C(N + p, p - 2)` for `Sym^p(ℂ^N)`. -/
def symCubicCoeff (N p : ℕ) : ℕ := if p = 0 then 0 else if p = 1 then 1 else (N + p + 1).choose (p - 1) + (N + p).choose (p - 2)
private lemma sum_range_add_choose (n p : ℕ) : ∑ k ∈ Finset.range (p + 1), (n + k).choose k = (n + p + 1).choose p := by induction p with | zero => simp | succ p ih => rw [Finset.sum_range_succ, ih, show n + (p + 1) + 1 = (n + p + 1) + 1 by omega, Nat.choose_succ_succ, show n + (p + 1) = n + p + 1 by omega, add_comm]
private lemma monN_heq {M p₁ p₂ : ℕ} (hp : p₁ = p₂) {a : MonN M p₁} {b : MonN M p₂} (h : ∀ j, (a.1 j).1 = (b.1 j).1) : HEq a b := by subst hp; exact heq_of_eq (Subtype.ext <| funext fun j => Fin.ext (h j))
private lemma card_monN_succ (n p : ℕ) : Fintype.card (MonN (n + 1) p) = (n + p).choose p := by
  induction n generalizing p with
  | zero => have h1 : Fintype.card (MonN 1 p) = 1 := Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => ⟨p, Nat.lt_succ_self p⟩, by simp⟩, fun a => Subtype.ext <| funext fun i => Fin.ext <| by have := a.2; simp only [Fin.sum_univ_one] at this; rw [Fin.eq_zero i]; exact this⟩; simp [h1]
  | succ n ih =>
    let e : MonN (n + 2) p ≃ Σ r : Fin (p + 1), MonN (n + 1) (p - r.1) :=
      { toFun := fun a => ⟨a.1 (Fin.last (n + 1)), ⟨fun j => ⟨(a.1 j.castSucc).1, by have hle := Finset.single_le_sum (f := fun i : Fin (n + 1) => (a.1 i.castSucc).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); have := a.2; rw [Fin.sum_univ_castSucc] at this; omega⟩, by dsimp only; have := a.2; rw [Fin.sum_univ_castSucc] at this; omega⟩⟩,
        invFun := fun ⟨r, b⟩ => ⟨Fin.snoc (fun j => ⟨(b.1 j).1, by have := (b.1 j).2; omega⟩) r, by rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [b.2]; have := r.2; omega⟩,
        left_inv := fun a => Subtype.ext <| funext fun i => Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i,
        right_inv := fun ⟨r, b⟩ => Sigma.ext (by simp [Fin.snoc_last]) (monN_heq (by simp [Fin.snoc_last]) fun j => by simp [Fin.snoc_castSucc]) }
    rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun r => Fintype.card (MonN (n + 1) (p - r)))]; simp_rw [ih]; rw [show ∑ k ∈ Finset.range (p + 1), (n + (p - k)).choose (p - k) = ∑ k ∈ Finset.range (p + 1), (n + k).choose k by simpa using Finset.sum_range_reflect (fun k => (n + k).choose k) (p + 1), sum_range_add_choose]; congr 1; omega
private def monNSplit {N p : ℕ} (i : Fin N) : (Σ a : MonN N p, Fin ((a.1 i).1 + 1)) ≃ MonN (N + 1) p where
  toFun := fun ⟨a, k⟩ => let v : Fin (p + 1) := ⟨(a.1 i).1 - k.1, by have := (a.1 i).2; omega⟩
    ⟨Fin.snoc (fun j => if j = i then v else a.1 j) ⟨k.1, by have := (a.1 i).2; have := k.2; omega⟩, by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, show ∑ j ∈ Finset.univ.erase i, (if j = i then v else a.1 j).1 = ∑ j ∈ Finset.univ.erase i, (a.1 j).1 from Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]]
      have ha := a.2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at ha; have := k.2; simp only [v]; omega⟩
  invFun b := let w : Fin (p + 1) := ⟨(b.1 i.castSucc).1 + (b.1 (Fin.last N)).1, by have hle := Finset.single_le_sum (f := fun x : Fin N => (b.1 x.castSucc).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); have := b.2; rw [Fin.sum_univ_castSucc] at this; omega⟩
    ⟨⟨fun j => if j = i then w else b.1 j.castSucc, by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; dsimp only; rw [if_pos rfl, show ∑ j ∈ Finset.univ.erase i, (if j = i then w else b.1 j.castSucc).1 = ∑ j ∈ Finset.univ.erase i, (b.1 j.castSucc).1 from Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]]
      have hb := b.2; rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hb; simp only [w]; omega⟩, ⟨(b.1 (Fin.last N)).1, by simp [w]⟩⟩
  left_inv := fun ⟨a, k⟩ => by
    refine Sigma.ext (Subtype.ext <| funext fun j => ?_) ((Fin.heq_ext_iff (by simp [Fin.snoc_castSucc, Fin.snoc_last]; have := k.2; omega)).mpr (by simp [Fin.snoc_last]))
    by_cases hji : j = i <;> [ (subst hji; exact Fin.ext (by simp [Fin.snoc_castSucc, Fin.snoc_last]; have := k.2; omega)); simp [hji, Fin.snoc_castSucc] ]
  right_inv b := Subtype.ext <| funext fun x => Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by by_cases hji : j = i <;> [ (subst hji; exact Fin.ext (by simp [Fin.snoc_castSucc])); simp [hji, Fin.snoc_castSucc] ]) x
private lemma sum_range_succ_pows (n : ℕ) : (∑ k ∈ Finset.range n, ((k : ℂ) + 1) = (n : ℂ) * ((n : ℂ) + 1) / 2) ∧ (∑ k ∈ Finset.range n, ((k : ℂ) + 1) ^ 2 = (n : ℂ) * ((n : ℂ) + 1) * (2 * (n : ℂ) + 1) / 6) := by induction n with | zero => simp | succ n ih => exact ⟨by rw [Finset.sum_range_succ, ih.1]; push_cast; ring, by rw [Finset.sum_range_succ, ih.2]; push_cast; ring⟩
private lemma monN_moments (N p : ℕ) :
    (∀ i : Fin N, ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) ^ 2 = 2 * ((N + 1 + p).choose p : ℂ) - ((N + p).choose p : ℂ)) ∧
    (∀ i j : Fin N, i ≠ j → ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) * (((a.1 j).1 : ℂ) + 1) = ((N + 1 + p).choose p : ℂ)) ∧
    (∀ i : Fin N, ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) ^ 3 = 6 * ((N + 2 + p).choose p : ℂ) - 6 * ((N + 1 + p).choose p : ℂ) + ((N + p).choose p : ℂ)) ∧
    (∀ i j : Fin N, i ≠ j → ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) ^ 2 * (((a.1 j).1 : ℂ) + 1) = 2 * ((N + 2 + p).choose p : ℂ) - ((N + 1 + p).choose p : ℂ)) ∧
    (∀ i j l : Fin N, i ≠ j → i ≠ l → j ≠ l → ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) * (((a.1 j).1 : ℂ) + 1) * (((a.1 l).1 : ℂ) + 1) = ((N + 2 + p).choose p : ℂ)) := by
  have h1 (M : ℕ) (i : Fin M) : ∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) = ((M + p).choose p : ℂ) := by exact_mod_cast (show (M + p).choose p = ∑ a : MonN M p, ((a.1 i).1 + 1) by rw [← card_monN_succ M p, ← Fintype.card_congr (monNSplit (p := p) i), Fintype.card_sigma]; simp).symm
  have hstep (M : ℕ) (i : Fin M) (F : MonN M p → ℂ) (G : MonN (M + 1) p → ℂ) (hFG : ∀ a k, G (monNSplit i ⟨a, k⟩) = F a) : ∑ a : MonN M p, F a * (((a.1 i).1 : ℂ) + 1) = ∑ b : MonN (M + 1) p, G b := by
    rw [← Equiv.sum_comp (monNSplit (p := p) i), Fintype.sum_sigma]; exact Finset.sum_congr rfl fun a _ => by simp_rw [hFG, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have h2 (M : ℕ) (i : Fin M) : ∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) ^ 2 = 2 * ((M + 1 + p).choose p : ℂ) - ((M + p).choose p : ℂ) := by
    have hpull : ∑ b : MonN (M + 1) p, (((b.1 (Fin.last M)).1 : ℂ) + 1) = ∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) * (((a.1 i).1 : ℂ) + 2) / 2 := by
      rw [← Equiv.sum_comp (monNSplit (p := p) i), Fintype.sum_sigma]; exact Finset.sum_congr rfl fun a _ => by simp only [monNSplit, Equiv.coe_fn_mk, Fin.snoc_last]; rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℂ) + 1)), (sum_range_succ_pows ((a.1 i).1 + 1)).1]; push_cast; ring
    rw [h1 (M + 1) (Fin.last M), show ∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) * (((a.1 i).1 : ℂ) + 2) / 2 = (∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) ^ 2) / 2 + (∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1)) / 2 by rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, h1 M i] at hpull; linear_combination -2 * hpull
  have h11 (M : ℕ) (i j : Fin M) (hij : i ≠ j) : ∑ a : MonN M p, (((a.1 i).1 : ℂ) + 1) * (((a.1 j).1 : ℂ) + 1) = ((M + 1 + p).choose p : ℂ) := by
    rw [hstep M j (fun a => ((a.1 i).1 : ℂ) + 1) (fun b => ((b.1 i.castSucc).1 : ℂ) + 1) (fun a k => by simp [monNSplit, hij, Fin.snoc_castSucc]), h1 (M + 1) i.castSucc]
  refine ⟨h2 N, h11 N, fun i => ?_, fun i j hij => ?_, fun i j l hij hil hjl => ?_⟩
  · have hpull : ∑ b : MonN (N + 1) p, (((b.1 (Fin.last N)).1 : ℂ) + 1) ^ 2 = ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) * (((a.1 i).1 : ℂ) + 2) * (2 * ((a.1 i).1 : ℂ) + 3) / 6 := by
      rw [← Equiv.sum_comp (monNSplit (p := p) i), Fintype.sum_sigma]; exact Finset.sum_congr rfl fun a _ => by simp only [monNSplit, Equiv.coe_fn_mk, Fin.snoc_last]; rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℂ) + 1) ^ 2), (sum_range_succ_pows ((a.1 i).1 + 1)).2]; push_cast; ring
    rw [h2 (N + 1) (Fin.last N), show N + 1 + 1 + p = N + 2 + p by omega, show ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) * (((a.1 i).1 : ℂ) + 2) * (2 * ((a.1 i).1 : ℂ) + 3) / 6 = (2 * (∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) ^ 3) + 3 * (∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1) ^ 2) + ∑ a : MonN N p, (((a.1 i).1 : ℂ) + 1)) / 6 by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, h2 N i, h1 N i] at hpull; linear_combination -3 * hpull
  · rw [hstep N j (fun a => (((a.1 i).1 : ℂ) + 1) ^ 2) (fun b => (((b.1 i.castSucc).1 : ℂ) + 1) ^ 2) (fun a k => by simp [monNSplit, hij, Fin.snoc_castSucc]), h2 (N + 1) i.castSucc, show N + 1 + 1 + p = N + 2 + p by omega]
  · rw [hstep N l (fun a => (((a.1 i).1 : ℂ) + 1) * (((a.1 j).1 : ℂ) + 1)) (fun b => (((b.1 i.castSucc).1 : ℂ) + 1) * (((b.1 j.castSucc).1 : ℂ) + 1)) (fun a k => by simp [monNSplit, hil, hjl, Fin.snoc_castSucc]), h11 (N + 1) i.castSucc j.castSucc (Fin.castSucc_injective N |>.ne hij), show N + 1 + 1 + p = N + 2 + p by omega]

/-- Homogeneous degree-`p` polynomials in `N` variables realizing `Sym^p(ℂ^N)`. -/
def SymSpace (N p : ℕ) : Submodule ℂ (MvPolynomial (Fin N) ℂ) :=
  { carrier := {P | ∀ m ∈ P.support, ∑ i : Fin N, m i = p}, add_mem' := fun hP hQ m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP m) (hQ m), zero_mem' := fun _ hm => by simp at hm, smul_mem' := fun _ _ hP m hm => hP m (MvPolynomial.support_smul hm) }
private def toSymExp {N p : ℕ} (a : MonN N p) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a.1 i).1)
private def monSym {N p : ℕ} (a : MonN N p) : SymSpace N p := ⟨MvPolynomial.monomial (toSymExp a) (1 : ℂ), fun m hm => by rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; exact a.2⟩
/-- Coordinate equivalence `SymSpace N p ≃ₗ[ℂ] (MonN N p → ℂ)`. -/
def symEquiv (N p : ℕ) : SymSpace N p ≃ₗ[ℂ] (MonN N p → ℂ) where
  toFun P a := MvPolynomial.coeff (toSymExp a) P.1; invFun f := ∑ a : MonN N p, f a • monSym a
  map_add' P Q := funext fun _ => MvPolynomial.coeff_add _ P.1 Q.1; map_smul' c P := funext fun _ => MvPolynomial.coeff_smul _ c P.1
  left_inv P := Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∑ i : Fin N, m i = p
    · let a₀ : MonN N p := ⟨fun i => ⟨m i, by have hle := Finset.single_le_sum (f := fun j : Fin N => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega⟩, hm⟩
      have ha₀ : toSymExp a₀ = m := (by ext i; rfl); rw [Finset.sum_eq_single a₀ (fun a _ hne => by simp [monSym, MvPolynomial.coeff_monomial, show toSymExp a ≠ m from fun h => hne (Subtype.ext <| funext fun i => Fin.ext <| congrArg (fun f : Fin N →₀ ℕ => f i) (h.trans ha₀.symm))]) (fun h => absurd (Finset.mem_univ _) h)]; simp [monSym, MvPolynomial.coeff_monomial, ha₀]
    · rw [Finset.sum_eq_zero fun a _ => by simp [monSym, MvPolynomial.coeff_monomial, show toSymExp a ≠ m from fun h => hm (h ▸ a.2)]]; exact (MvPolynomial.notMem_support_iff.mp fun hsup => hm (P.2 m hsup)).symm
  right_inv f := funext fun a => by simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]; rw [Finset.sum_eq_single a (fun b _ hne => by simp [monSym, MvPolynomial.coeff_monomial, show toSymExp b ≠ toSymExp a from fun h => hne (Subtype.ext <| funext fun i => Fin.ext <| congrArg (fun f : Fin N →₀ ℕ => f i) h)]) (fun h => absurd (Finset.mem_univ _) h)]; simp [monSym, MvPolynomial.coeff_monomial]
instance symSpace_finite (N p : ℕ) : Module.Finite ℂ (SymSpace N p) := Module.Finite.equiv (symEquiv N p).symm
/-- The `gl_N(ℂ)` polynomial derivation `∑_{i,j} X_{ij} z_i ∂_{z_j}`. -/
def glSymDeriv {N : ℕ} (X : Mat N) : Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) := ∑ i : Fin N, ∑ j : Fin N, (MvPolynomial.C (X i j) * MvPolynomial.X i) • MvPolynomial.pderiv j
private lemma deriv_sum_apply_N {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ)) (P : MvPolynomial (Fin N) ℂ) : (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by classical induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma glSymDeriv_apply {N : ℕ} (X : Mat N) (P : MvPolynomial (Fin N) ℂ) : glSymDeriv X P = ∑ i : Fin N, ∑ j : Fin N, X i j • (MvPolynomial.X i * MvPolynomial.pderiv j P) := by unfold glSymDeriv; simp_rw [deriv_sum_apply_N]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Derivation.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring
private lemma glSymDeriv_X {N : ℕ} (X : Mat N) (k : Fin N) : glSymDeriv X (MvPolynomial.X k) = ∑ i : Fin N, X i k • MvPolynomial.X i := by rw [glSymDeriv_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single k (fun j _ hjk => by simp [MvPolynomial.pderiv_X, hjk.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [MvPolynomial.pderiv_X]
private lemma glSymDeriv_lie {N : ℕ} (X Y : Mat N) (P : MvPolynomial (Fin N) ℂ) : glSymDeriv (X * Y - Y * X) P = glSymDeriv X (glSymDeriv Y P) - glSymDeriv Y (glSymDeriv X P) := by
  let Dcomm : Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) := { toLinearMap := (glSymDeriv X).toLinearMap ∘ₗ (glSymDeriv Y).toLinearMap - (glSymDeriv Y).toLinearMap ∘ₗ (glSymDeriv X).toLinearMap, map_one_eq_zero' := by simp, leibniz' := fun a b => by simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, map_add, smul_eq_mul]; ring }
  suffices h : glSymDeriv (X * Y - Y * X) = Dcomm from congrArg (fun D : Derivation ℂ _ _ => D P) h
  apply MvPolynomial.derivation_ext; intro k; change glSymDeriv (X * Y - Y * X) (MvPolynomial.X k) = (glSymDeriv X).toLinearMap ((glSymDeriv Y).toLinearMap (MvPolynomial.X k)) - (glSymDeriv Y).toLinearMap ((glSymDeriv X).toLinearMap (MvPolynomial.X k))
  simp only [Derivation.coeFn_coe, glSymDeriv_X, map_sum, LinearMap.map_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm (f := fun j i => (Y j k * X i j) • MvPolynomial.X i), Finset.sum_comm (f := fun j i => (X j k * Y i j) • MvPolynomial.X i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]; congr 1; simp only [Matrix.sub_apply, Matrix.mul_apply, mul_comm]
private lemma X_mul_pderiv_mon {N : ℕ} (i j : Fin N) (m : Fin N →₀ ℕ) : MvPolynomial.X i * MvPolynomial.pderiv j (MvPolynomial.monomial m (1 : ℂ)) = (m j : ℂ) • MvPolynomial.monomial (m - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) := by rw [MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm (Finsupp.single i 1), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma glSymDeriv_mem_symSpace {N p : ℕ} (X : Mat N) {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ SymSpace N p) : glSymDeriv X P ∈ SymSpace N p := by
  have heq : P = ∑ a : MonN N p, symEquiv N p ⟨P, hP⟩ a • MvPolynomial.monomial (toSymExp a) (1 : ℂ) := by simpa only [symEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul, monSym] using congrArg Subtype.val ((symEquiv N p).left_inv ⟨P, hP⟩).symm
  change (glSymDeriv X).toLinearMap P ∈ SymSpace N p; rw [heq, map_sum]; refine Submodule.sum_mem _ fun a _ => ?_; rw [LinearMap.map_smul]; refine Submodule.smul_mem _ _ ?_
  change glSymDeriv X (MvPolynomial.monomial (toSymExp a) (1 : ℂ)) ∈ SymSpace N p; rw [glSymDeriv_apply]; refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_; rw [X_mul_pderiv_mon]
  by_cases hj : toSymExp a j = 0 <;> [ simp [hj]; (refine Submodule.smul_mem _ _ fun m hm => ?_; rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm) ]
  have hsum : ∑ k : Fin N, (toSymExp a - Finsupp.single j 1 + Finsupp.single i 1 : Fin N →₀ ℕ) k = ∑ k : Fin N, toSymExp a k := by
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ (fun k => toSymExp a k) (Finset.mem_univ j), if_pos rfl, show ∑ k ∈ Finset.univ.erase j, (toSymExp a k - if j = k then 1 else 0) = ∑ k ∈ Finset.univ.erase j, toSymExp a k from Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1.symm]]; omega
  exact hsum.trans a.2
/-- Concrete Lie-algebra representation `sl_N(ℂ) →ₗ⁅ℂ⁆ End(Sym^p(ℂ^N))` for all `N, p : ℕ`. -/
def slSymRep (N p : ℕ) : SL N →ₗ⁅ℂ⁆ Module.End ℂ (SymSpace N p) where
  toFun X := LinearMap.restrict (glSymDeriv X.val).toLinearMap fun _ => glSymDeriv_mem_symSpace X.val
  map_add' X Y := LinearMap.ext fun P => Subtype.ext <| by change glSymDeriv (X.val + Y.val) P.1 = glSymDeriv X.val P.1 + glSymDeriv Y.val P.1; simp [glSymDeriv_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := LinearMap.ext fun P => Subtype.ext <| by change glSymDeriv (c • X.val) P.1 = c • glSymDeriv X.val P.1; simp [glSymDeriv_apply, smul_smul, Finset.smul_sum]
  map_lie' {X Y} := LinearMap.ext fun P => Subtype.ext (glSymDeriv_lie X.val Y.val P.1)
private lemma slSymRep_cartan_monSym {N p : ℕ} {H : SL N} (hH : H ∈ slCartanSub N) (b : MonN N p) : slSymRep N p H (monSym b) = (∑ i : Fin N, H.val i i * ((b.1 i).1 : ℂ)) • monSym b := by
  apply Subtype.ext; change glSymDeriv H.val (MvPolynomial.monomial (toSymExp b) (1 : ℂ)) = _; rw [glSymDeriv_apply]
  have hdiag (i : Fin N) : ∑ j : Fin N, H.val i j • (MvPolynomial.X i * MvPolynomial.pderiv j (MvPolynomial.monomial (toSymExp b) (1 : ℂ))) = (H.val i i * ((b.1 i).1 : ℂ)) • MvPolynomial.monomial (toSymExp b) (1 : ℂ) := by
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hH i j hji.symm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), X_mul_pderiv_mon, smul_smul]
    by_cases h0 : toSymExp b i = 0 <;> [ (have hbi : (b.1 i).1 = 0 := h0; simp [h0, hbi]); (have hexp : toSymExp b - Finsupp.single i 1 + Finsupp.single i 1 = toSymExp b := (by ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hw : i = w <;> [ (subst hw; rw [if_pos rfl]; exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)); rw [if_neg hw, Nat.sub_zero, add_zero] ]); rw [hexp]; rfl) ]
  simp_rw [hdiag, ← Finset.sum_smul]; rfl
private lemma trace_symSpace_diag {N p : ℕ} (F : Module.End ℂ (SymSpace N p)) (lam : MonN N p → ℂ) (hF : ∀ a : MonN N p, F (monSym a) = lam a • monSym a) : LinearMap.trace ℂ (SymSpace N p) F = ∑ a : MonN N p, lam a := by
  rw [← LinearMap.trace_conj' F (symEquiv N p), LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (MonN N p)), Matrix.trace]
  have hbasis (b a : MonN N p) : symEquiv N p (monSym b) a = if b = a then 1 else 0 := by change MvPolynomial.coeff (toSymExp a) (MvPolynomial.monomial (toSymExp b) (1 : ℂ)) = _; rw [MvPolynomial.coeff_monomial]; by_cases h : b = a <;> [ (subst h; simp); rw [if_neg (fun heq => h (Subtype.ext <| funext fun i => Fin.ext <| congrArg (fun f : Fin N →₀ ℕ => f i) heq)), if_neg h] ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : (symEquiv N p).symm (Pi.single a (1 : ℂ)) = monSym a := (symEquiv N p).injective <| by rw [LinearEquiv.apply_symm_apply]; ext b; rw [hbasis, Pi.single_apply]; by_cases h : a = b <;> simp [h, eq_comm]
  change (symEquiv N p (F ((symEquiv N p).symm (Pi.single a (1 : ℂ))))) a = lam a; rw [hs, hF, map_smul, Pi.smul_apply, hbasis, if_pos rfl, smul_eq_mul, mul_one]

/-- **Exact dimension of `Sym^p(ℂ^N)` for all `N ≥ 1` and all `p : ℕ`.** -/
theorem slSymRep_finrank {N : ℕ} (hN : 1 ≤ N) (p : ℕ) : Module.finrank ℂ (SymSpace N p) = (N + p - 1).choose p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); rw [(symEquiv (n + 1) p).finrank_eq, Module.finrank_fintype_fun_eq_card, card_monN_succ]; congr 1; omega
/-- **Exact off-Cartan quadratic Dynkin trace for `Sym^p(ℂ^N)` (all `N`, all `p`, all `X, Y`).** -/
theorem slSymRep_quadTrace (N p : ℕ) (X Y : SL N) : LinearMap.trace ℂ (SymSpace N p) (slSymRep N p X * slSymRep N p Y) = (symQuadCoeff N p : ℂ) * Matrix.trace (X.val * Y.val) := by
  refine sl_quadTrace_of_cartan (slSymRep N p) (symQuadCoeff N p : ℂ) (fun H hH => ?_) X Y; obtain ⟨h0, h2, _⟩ := cartan_diag_traces hH
  have htr : LinearMap.trace ℂ (SymSpace N p) (slSymRep N p H * slSymRep N p H) = ∑ a : MonN N p, (∑ i : Fin N, H.val i i * ((a.1 i).1 : ℂ)) ^ 2 := trace_symSpace_diag _ _ fun a => by change slSymRep N p H (slSymRep N p H (monSym a)) = _; rw [slSymRep_cartan_monSym hH, map_smul, slSymRep_cartan_monSym hH, smul_smul, sq]
  rw [htr, h2]; simp_rw [show ∀ a : MonN N p, ∑ i : Fin N, H.val i i * ((a.1 i).1 : ℂ) = ∑ i : Fin N, H.val i i * (((a.1 i).1 : ℂ) + 1) from fun a => by simp_rw [mul_add, mul_one, Finset.sum_add_distrib, h0, add_zero]]
  obtain ⟨hm2, hm11, _, _, _⟩ := monN_moments N p; rw [sum_weighted_sq (fun a : MonN N p => fun i : Fin N => ((a.1 i).1 : ℂ) + 1) (fun i => H.val i i) h0 (2 * ((N + 1 + p).choose p : ℂ) - ((N + p).choose p : ℂ)) ((N + 1 + p).choose p : ℂ) hm2 hm11]; congr 1
  cases p with | zero => simp [symQuadCoeff]; ring | succ p' =>
    have hpas := choose_pascal_C (N + p' + 1) p'; rw [show N + p' + 1 + 1 = N + 1 + (p' + 1) by omega, show N + p' + 1 = N + (p' + 1) by omega] at hpas
    simp only [symQuadCoeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; linear_combination hpas
/-- **Exact off-Cartan cubic anomaly trace for `Sym^p(ℂ^N)` (all `N`, all `p`, all `X, Y, Z`).** -/
theorem slSymRep_cubicTrace (N p : ℕ) (X Y Z : SL N) : repSymCubicTraceK ℂ (slSymRep N p) X Y Z = (symCubicCoeff N p : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  refine sl_cubicTrace_of_cartan (slSymRep N p) (symCubicCoeff N p : ℂ) (fun H hH => ?_) X Y Z; obtain ⟨h0, _, h3⟩ := cartan_diag_traces hH
  have htr : LinearMap.trace ℂ (SymSpace N p) (slSymRep N p H ^ 3) = ∑ a : MonN N p, (∑ i : Fin N, H.val i i * ((a.1 i).1 : ℂ)) ^ 3 := trace_symSpace_diag _ _ fun a => by change (slSymRep N p H * slSymRep N p H * slSymRep N p H) (monSym a) = _; simp only [Module.End.mul_apply, slSymRep_cartan_monSym hH, map_smul, smul_smul, pow_three, mul_assoc]
  rw [repSymCubicTraceK_diag, htr, h3]; simp_rw [show ∀ a : MonN N p, ∑ i : Fin N, H.val i i * ((a.1 i).1 : ℂ) = ∑ i : Fin N, H.val i i * (((a.1 i).1 : ℂ) + 1) from fun a => by simp_rw [mul_add, mul_one, Finset.sum_add_distrib, h0, add_zero]]
  obtain ⟨_, _, hm3, hm21, hm111⟩ := monN_moments N p; rw [sum_weighted_cube (fun a : MonN N p => fun i : Fin N => ((a.1 i).1 : ℂ) + 1) (fun i => H.val i i) h0 (6 * ((N + 2 + p).choose p : ℂ) - 6 * ((N + 1 + p).choose p : ℂ) + ((N + p).choose p : ℂ)) (2 * ((N + 2 + p).choose p : ℂ) - ((N + 1 + p).choose p : ℂ)) ((N + 2 + p).choose p : ℂ) hm3 hm21 hm111]
  have hcoeff : 2 * (((N + 2 + p).choose p : ℂ)) - 3 * (((N + 1 + p).choose p : ℂ)) + ((N + p).choose p : ℂ) = (symCubicCoeff N p : ℂ) := by
    rcases p with _ | _ | p' <;> [ (simp [symCubicCoeff]; ring); (simp only [symCubicCoeff, show (0 + 1 : ℕ) ≠ 0 by omega, if_false, ite_true]; rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]; push_cast; ring); (simp only [symCubicCoeff, show p' + 2 ≠ 0 by omega, show p' + 2 ≠ 1 by omega, if_false, show p' + 2 - 1 = p' + 1 by omega, show p' + 2 - 2 = p' by omega]; have hp1 := choose_pascal_C (N + p' + 3) (p' + 1); have hp2 := choose_pascal_C (N + p' + 2) (p' + 1); have hp3 := choose_pascal_C (N + p' + 2) p'; rw [show N + 2 + (p' + 1 + 1) = N + p' + 3 + 1 by omega, show N + 1 + (p' + 1 + 1) = N + p' + 2 + 1 by omega, show N + (p' + 1 + 1) + 1 = N + p' + 2 + 1 by omega, show N + (p' + 1 + 1) = N + p' + 2 by omega]; rw [show N + p' + 3 = N + p' + 2 + 1 by omega] at hp1; push_cast; linear_combination 2 * hp1 - hp2 + hp3) ]
  linear_combination 2 * hcoeff * ∑ i : Fin N, H.val i i ^ 3

/-! ### 4. Bridge to `HighestWeightAnomalyIndices` & Physics Corollaries -/

private lemma prod_Ico_succ_div_rat (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : ∏ m ∈ Finset.Ico a b, ((m : ℚ) + 1) / (m : ℚ) = (b : ℚ) / (a : ℚ) := by
  induction b with | zero => omega | succ m ih => rcases eq_or_lt_of_le hab with rfl | hlt <;> [ (simp; field_simp); (have hm : a ≤ m := Nat.lt_succ_iff.mp hlt; rw [Finset.prod_Ico_succ_top hm, ih hm]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]) ]
private lemma prod_range_sub_desc (M k : ℕ) (hk : k ≤ M) : ∏ m ∈ Finset.range k, ((M : ℚ) - (m : ℚ)) = (M.descFactorial k : ℚ) := by induction k with | zero => simp | succ r ih => rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]; ring
private lemma sum_range_rat_pows (n : ℕ) : (∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2) ∧ (∑ k ∈ Finset.range n, (k : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6) := by induction n with | zero => simp | succ n ih => exact ⟨by rw [Finset.sum_range_succ, ih.1]; push_cast; ring, by rw [Finset.sum_range_succ, ih.2]; push_cast; ring⟩
private lemma choose_rat_eq {n k : ℕ} (hk : k ≤ n) : (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hk); push_cast at h; exact (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).mpr (by linarith)
private lemma fac_sub1_rat {n : ℕ} (hn : 1 ≤ n) : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]
private lemma prod_Ico_add_div_rat (n p : ℕ) : ∏ m ∈ Finset.Ico 1 (n + 1), ((m : ℚ) + (p : ℚ)) / (m : ℚ) = ((n + p).choose p : ℚ) := by
  induction n with | zero => simp | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih, choose_rat_eq (by omega : p ≤ m + p), choose_rat_eq (by omega : p ≤ m + 1 + p), show m + p - p = m by omega, show m + 1 + p - p = m + 1 by omega, show m + 1 + p = (m + p) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), show ((m : ℚ) + 1) ≠ 0 by positivity]; ring
private lemma shifted_div_eq_one {N : ℕ} (lam : Fin N → ℕ) {i j : Fin N} (hij : i < j) (h : lam i = lam j) : (shiftedWeight N lam i - shiftedWeight N lam j) / ((j : ℚ) - (i : ℚ)) = 1 := by
  rw [shiftedWeight, shiftedWeight, h, show (lam j : ℚ) + ((N : ℚ) - 1 - (i.1 : ℚ)) - ((lam j : ℚ) + ((N : ℚ) - 1 - (j.1 : ℚ))) = (j.1 : ℚ) - (i.1 : ℚ) by ring, div_self (sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_gt hij)))]
private lemma ind_casimir_and_cube {N : ℕ} (hN : 1 ≤ N) (S : Finset (Fin N)) (lam : Fin N → ℕ) (c : ℕ) (hlam : ∀ i : Fin N, lam i = if i ∈ S then c else 0) :
    let q : ℚ := (S.card : ℚ) * (c : ℚ) / (N : ℚ)
    suCasimir N lam = ((((c : ℚ) - q) ^ 2 - (-q) ^ 2) * (S.card : ℚ) + (-q) ^ 2 * (N : ℚ) + 2 * (c : ℚ) * ∑ i ∈ S, rhoWeight N i) / 2 ∧
    ∑ i : Fin N, (centeredWeight N lam i) ^ 3 = 3 * ((c : ℚ) * (∑ i ∈ S, (rhoWeight N i) ^ 2) - q * ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12)) + 3 * ((((c : ℚ) - q) ^ 2 - (-q) ^ 2) * ∑ i ∈ S, rhoWeight N i) + ((((c : ℚ) - q) ^ 3 - (-q) ^ 3) * (S.card : ℚ) + (-q) ^ 3 * (N : ℚ)) := by
  intro q; have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev (i : Fin N) : rhoWeight N (Fin.rev i) = -rhoWeight N i := by
    have hq : ((Fin.rev i).1 : ℚ) + (i.1 : ℚ) + 1 = (N : ℚ) := by exact_mod_cast (show (Fin.rev i).1 + i.1 + 1 = N by simp [Fin.val_rev]; omega)
    simp only [rhoWeight]; linarith
  have hr1 : ∑ i : Fin N, rhoWeight N i = 0 := by have h := (Equiv.sum_comp Fin.revPerm (rhoWeight N)).symm; simp only [Fin.revPerm_apply, hrev, Finset.sum_neg_distrib] at h; linarith
  have hr3 : ∑ i : Fin N, (rhoWeight N i) ^ 3 = 0 := by have h := (Equiv.sum_comp Fin.revPerm (fun i => (rhoWeight N i) ^ 3)).symm; simp only [Fin.revPerm_apply, show ∀ i : Fin N, (rhoWeight N (Fin.rev i)) ^ 3 = -(rhoWeight N i) ^ 3 from fun i => by rw [hrev]; ring, Finset.sum_neg_distrib] at h; linarith
  have hr2 : ∑ i : Fin N, (rhoWeight N i) ^ 2 = (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 := by
    simp_rw [rhoWeight, show ∀ i : Fin N, (((N : ℚ) - 1) / 2 - (i.1 : ℚ)) ^ 2 = (((N : ℚ) - 1) / 2) ^ 2 - ((N : ℚ) - 1) * (i.1 : ℚ) + (i.1 : ℚ) ^ 2 from fun _ => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (k : ℚ)), Fin.sum_univ_eq_sum_range (fun k => (k : ℚ) ^ 2), (sum_range_rat_pows N).1, (sum_range_rat_pows N).2]; ring
  have hsum_ind (f : Fin N → ℚ) (r : ℚ) (m : ℕ) : ∑ i : Fin N, f i * ((lam i : ℚ) - r) ^ m = (((c : ℚ) - r) ^ m - (-r) ^ m) * (∑ i ∈ S, f i) + (-r) ^ m * ∑ i : Fin N, f i := by
    have hpt (i : Fin N) : f i * ((lam i : ℚ) - r) ^ m = (if i ∈ S then (((c : ℚ) - r) ^ m - (-r) ^ m) * f i else 0) + (-r) ^ m * f i := by rw [hlam i]; by_cases hi : i ∈ S <;> [ (simp [hi]; ring); (simp [hi]; ring) ]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  have hcw (i : Fin N) : centeredWeight N lam i = rhoWeight N i + ((lam i : ℚ) - q) := by
    have hl : ∑ j : Fin N, (lam j : ℚ) = (S.card : ℚ) * (c : ℚ) := by simpa [mul_comm] using hsum_ind (fun _ => 1) 0 1
    have hs : ∑ j : Fin N, shiftedWeight N lam j = (S.card : ℚ) * (c : ℚ) + (N : ℚ) * (((N : ℚ) - 1) / 2) := by simp_rw [shiftedWeight, show ∀ j : Fin N, (N : ℚ) - 1 - (j.1 : ℚ) = rhoWeight N j + ((N : ℚ) - 1) / 2 from fun _ => by simp only [rhoWeight]; ring, Finset.sum_add_distrib, hl, hr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    rw [centeredWeight, hs, shiftedWeight, rhoWeight]; dsimp only [q]; field_simp [hN0]; ring
  have hs1 := hsum_ind (fun i => (rhoWeight N i) ^ 2) q 1; have hs2 := hsum_ind (rhoWeight N) q 2; have hs3 := hsum_ind (fun _ => 1) q 3; have hlin := hsum_ind (rhoWeight N) q 1; have hsq := hsum_ind (fun _ => 1) q 2
  simp only [one_mul, pow_one, hr1, hr2, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs1 hs2 hs3 hlin hsq
  exact ⟨by unfold suCasimir; simp_rw [hcw, show ∀ x y : ℚ, (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 from fun _ _ => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, hsq]; ring,
    by simp_rw [hcw, show ∀ x y : ℚ, (x + y) ^ 3 = x ^ 3 + 3 * (x ^ 2 * y) + 3 * (x * y ^ 2) + y ^ 3 from fun _ _ => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, hr3, hs1, hs2, hs3]; ring⟩
private lemma su_denoms {N : ℕ} (hN : 3 ≤ N) : (N : ℚ) ≠ 0 ∧ (N : ℚ) ^ 2 - 1 ≠ 0 ∧ (N : ℚ) ^ 2 - 4 ≠ 0 :=
  ⟨Nat.cast_ne_zero.mpr (by omega), by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN], by nlinarith [show (3 : ℚ) ≤ N by exact_mod_cast hN]⟩
private lemma hfac_ne_zero (m : ℕ) : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
private lemma fundCol_invariants {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N) :
    suWeylDim N (fundColWeight N k) = (N.choose k : ℚ) ∧ 2 * suDynkinIndex N (fundColWeight N k) = (extQuadCoeff N k : ℚ) ∧ suCubicAnomaly N (fundColWeight N k) = (extCubicCoeff N k : ℚ) := by
  obtain ⟨hN0, hN1, hN4⟩ := su_denoms hN
  have hdim : suWeylDim N (fundColWeight N k) = (N.choose k : ℚ) := by
    unfold suWeylDim suPosPairs; rw [← Finset.prod_div_distrib, Finset.prod_filter, Fintype.prod_prod_type]
    have hinner (i : Fin N) : ∏ j : Fin N, (if i < j then (shiftedWeight N (fundColWeight N k) i - shiftedWeight N (fundColWeight N k) j) / ((j : ℚ) - (i : ℚ)) else 1) = if i.1 < k then ((N : ℚ) - (i.1 : ℚ)) / ((k : ℚ) - (i.1 : ℚ)) else 1 := by
      by_cases hi : i.1 < k
      · rw [if_pos hi]; have hf : ∏ j : Fin N, (if i < j then (shiftedWeight N (fundColWeight N k) i - shiftedWeight N (fundColWeight N k) j) / ((j : ℚ) - (i : ℚ)) else 1) = ∏ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.1), ((j.1 : ℚ) - (i.1 : ℚ) + 1) / ((j.1 : ℚ) - (i.1 : ℚ)) := by
          rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hjk : k ≤ j.1 <;> [ (rw [if_pos (Fin.mk_lt_mk.mpr (by omega)), if_pos hjk]; simp only [shiftedWeight, fundColWeight, if_pos hi, if_neg (by omega : ¬(j.1 < k)), Nat.cast_one, Nat.cast_zero]; ring); (rw [if_neg hjk]; by_cases hij : i < j <;> [ (rw [if_pos hij]; exact shifted_div_eq_one _ hij (by simp [fundColWeight, hi, show j.1 < k by omega])); rw [if_neg hij] ]) ]
        rw [hf]; trans ∏ m ∈ Finset.Ico (k - i.1) (N - i.1), ((m : ℚ) + 1) / (m : ℚ)
        · exact Finset.prod_bij (fun j _ => j.1 - i.1) (fun j hj => by have := (Finset.mem_filter.mp hj).2; have := j.2; simp; omega) (fun j₁ h₁ j₂ h₂ h => Fin.ext (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
            (fun m hm => ⟨⟨m + i.1, by simp at hm; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp at hm; simp; omega⟩, by simp⟩) (fun j hj => by rw [Nat.cast_sub (by have := (Finset.mem_filter.mp hj).2; omega : i.1 ≤ j.1)])
        · rw [prod_Ico_succ_div_rat (k - i.1) (N - i.1) (by omega) (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      · rw [if_neg hi]; exact Finset.prod_eq_one fun j _ => by by_cases hij : i < j <;> [ (rw [if_pos hij]; exact shifted_div_eq_one _ hij (by simp [fundColWeight, hi, show ¬(j.1 < k) by omega])); rw [if_neg hij] ]
    simp_rw [hinner, ← Finset.prod_filter]; trans ∏ m ∈ Finset.range k, ((N : ℚ) - (m : ℚ)) / ((k : ℚ) - (m : ℚ))
    · exact Finset.prod_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) (fun _ _ => rfl)
    · rw [Finset.prod_div_distrib, prod_range_sub_desc N k hk, prod_range_sub_desc k k le_rfl, Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; field_simp [hfac_ne_zero k]
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < k)
  have hSbij (f : ℕ → ℚ) : ∑ i ∈ S, f i.1 = ∑ m ∈ Finset.range k, f m := Finset.sum_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) (fun _ _ => rfl)
  have hSc : (S.card : ℚ) = (k : ℚ) := by simpa using hSbij (fun _ => 1)
  have hSr1 : ∑ i ∈ S, rhoWeight N i = (k : ℚ) * ((N : ℚ) - (k : ℚ)) / 2 := by rw [show ∑ i ∈ S, rhoWeight N i = ∑ i ∈ S, (((N : ℚ) - 1) / 2 - (i.1 : ℚ)) from rfl, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hSc, hSbij (fun m => (m : ℚ)), (sum_range_rat_pows k).1]; ring
  have hSr2 : ∑ i ∈ S, (rhoWeight N i) ^ 2 = (k : ℚ) * (((N : ℚ) - 1) / 2) ^ 2 - ((N : ℚ) - 1) * ((k : ℚ) * ((k : ℚ) - 1) / 2) + (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) / 6 := by
    simp_rw [rhoWeight, show ∀ i : Fin N, (((N : ℚ) - 1) / 2 - (i.1 : ℚ)) ^ 2 = (((N : ℚ) - 1) / 2) ^ 2 - ((N : ℚ) - 1) * (i.1 : ℚ) + (i.1 : ℚ) ^ 2 from fun _ => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hSc, ← Finset.mul_sum, hSbij (fun m => (m : ℚ)), hSbij (fun m => (m : ℚ) ^ 2), (sum_range_rat_pows k).1, (sum_range_rat_pows k).2]
  have ⟨hcas0, hcube0⟩ := ind_casimir_and_cube (by omega : 1 ≤ N) S (fundColWeight N k) 1 (fun i => by simp [fundColWeight, S])
  rw [hSc, hSr1] at hcas0; rw [hSc, hSr1, hSr2] at hcube0
  have hcas : suCasimir N (fundColWeight N k) = (k : ℚ) * ((N : ℚ) - (k : ℚ)) * ((N : ℚ) + 1) / (2 * (N : ℚ)) := by rw [hcas0]; field_simp [hN0]; ring
  have hcube : ∑ i : Fin N, (centeredWeight N (fundColWeight N k) i) ^ 3 = (k : ℚ) * ((N : ℚ) - (k : ℚ)) * ((N : ℚ) - 2 * (k : ℚ)) * ((N : ℚ) + 1) * ((N : ℚ) + 2) / (2 * (N : ℚ) ^ 2) := by rw [hcube0]; field_simp [hN0]; ring
  have hfN2 : (N.factorial : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N - 2).factorial : ℚ) := by rw [fac_sub1_rat (by omega : 1 ≤ N), fac_sub1_rat (by omega : 1 ≤ N - 1), show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  have hfN3 : (N.factorial : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N - 3).factorial : ℚ) := by rw [hfN2, fac_sub1_rat (by omega : 1 ≤ N - 2), show N - 2 - 1 = N - 3 by omega, Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  refine ⟨hdim, ?_, ?_⟩
  · rw [suDynkinIndex, hdim, hcas]; have hbin : (N : ℚ) * ((N : ℚ) - 1) * (extQuadCoeff N k : ℚ) = (N.choose k : ℚ) * (k : ℚ) * ((N : ℚ) - (k : ℚ)) := by
      cases k with | zero => simp [extQuadCoeff] | succ k' =>
        simp only [extQuadCoeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; by_cases hkN : k' + 1 = N
        · rw [← hkN, Nat.choose_eq_zero_of_lt (by omega)]; push_cast; ring
        · rw [choose_rat_eq (by omega : k' ≤ N - 2), choose_rat_eq hk, show N - 2 - k' = N - (k' + 1) - 1 by omega, hfN2, fac_sub1_rat (by omega : 1 ≤ k' + 1), Nat.add_sub_cancel, fac_sub1_rat (by omega : 1 ≤ N - (k' + 1)), Nat.cast_sub hk]
          have hdne : (N : ℚ) - ((k' : ℚ) + 1) ≠ 0 := by have hlt : ((k' + 1 : ℕ) : ℚ) < (N : ℚ) := Nat.cast_lt.mpr (by omega); push_cast at hlt; linarith
          push_cast; field_simp [hfac_ne_zero k', hfac_ne_zero (N - (k' + 1) - 1), show ((k' : ℚ) + 1) ≠ 0 by positivity, hdne]
    field_simp [hN0, hN1]; linear_combination -hbin * ((N : ℚ) + 1)
  · rw [suCubicAnomaly, hdim, hcube]; have hbin : (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * (extCubicCoeff N k : ℚ) = (N.choose k : ℚ) * (k : ℚ) * ((N : ℚ) - (k : ℚ)) * ((N : ℚ) - 2 * (k : ℚ)) := by
      rcases k with _ | _ | k' <;> [ simp [extCubicCoeff]; simp [extCubicCoeff, Nat.choose_one_right]; (simp only [extCubicCoeff, show k' + 2 ≠ 0 by omega, show k' + 2 ≠ 1 by omega, if_false, show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega]; by_cases hkN : k' + 2 = N) ]
      · rw [← hkN, Nat.choose_eq_zero_of_lt (by omega : k' + 2 - 3 < k' + 1), Nat.choose_eq_zero_of_lt (by omega : k' + 2 - 3 < k')]; push_cast; ring
      · by_cases hkN1 : k' + 3 = N
        · rw [← hkN1, Nat.choose_eq_zero_of_lt (by omega : k' + 3 - 3 < k' + 1), show k' + 3 - 3 = k' by omega, Nat.choose_self, show (k' + 3).choose (k' + 2) = k' + 3 by rw [← Nat.choose_symm (by omega : k' + 2 ≤ k' + 3), show k' + 3 - (k' + 2) = 1 by omega, Nat.choose_one_right]]; push_cast; ring
        · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; refine mul_right_cancel₀ (mul_ne_zero (hfac_ne_zero (k' + 2)) (hfac_ne_zero (N - (k' + 2)))) ?_
          have hcf (m r : ℕ) (hr : r ≤ m) : (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) = (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
          have hA : ((N - 3).choose (k' + 1) : ℚ) * (((k' + 2).factorial : ℚ) * ((N - (k' + 2)).factorial : ℚ)) = ((k' : ℚ) + 2) * ((N : ℚ) - ((k' : ℚ) + 2)) * ((N : ℚ) - ((k' : ℚ) + 3)) * ((N - 3).factorial : ℚ) := by
            rw [fac_sub1_rat (by omega : 1 ≤ k' + 2), show k' + 2 - 1 = k' + 1 by omega, fac_sub1_rat (by omega : 1 ≤ N - (k' + 2)), fac_sub1_rat (by omega : 1 ≤ N - (k' + 2) - 1), show N - (k' + 2) - 1 - 1 = N - 3 - (k' + 1) by omega, Nat.cast_sub (by omega : 1 ≤ N - (k' + 2)), Nat.cast_sub hk]
            have hc := hcf (N - 3) (k' + 1) (by omega); push_cast at hc ⊢; linear_combination ((k' : ℚ) + 2) * ((N : ℚ) - ((k' : ℚ) + 2)) * ((N : ℚ) - ((k' : ℚ) + 3)) * hc
          have hB : ((N - 3).choose k' : ℚ) * (((k' + 2).factorial : ℚ) * ((N - (k' + 2)).factorial : ℚ)) = ((k' : ℚ) + 2) * ((k' : ℚ) + 1) * ((N : ℚ) - ((k' : ℚ) + 2)) * ((N - 3).factorial : ℚ) := by
            rw [fac_sub1_rat (by omega : 1 ≤ k' + 2), show k' + 2 - 1 = k' + 1 by omega, fac_sub1_rat (by omega : 1 ≤ k' + 1), Nat.add_sub_cancel, fac_sub1_rat (by omega : 1 ≤ N - (k' + 2)), show N - (k' + 2) - 1 = N - 3 - k' by omega, Nat.cast_sub hk]
            have hc := hcf (N - 3) k' (by omega); push_cast at hc ⊢; linear_combination ((k' : ℚ) + 2) * ((k' : ℚ) + 1) * ((N : ℚ) - ((k' : ℚ) + 2)) * hc
          have hC : (N.choose (k' + 2) : ℚ) * (((k' + 2).factorial : ℚ) * ((N - (k' + 2)).factorial : ℚ)) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N - 3).factorial : ℚ) := by have hc := hcf N (k' + 2) hk; rw [← hfN3]; linear_combination hc
          push_cast; linear_combination (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * (hA - hB) - ((k' : ℚ) + 2) * ((N : ℚ) - ((k' : ℚ) + 2)) * ((N : ℚ) - 2 * ((k' : ℚ) + 2)) * hC
    field_simp [hN0, hN1, hN4]; linear_combination -hbin * ((N : ℚ) + 1) * ((N : ℚ) + 2)
private lemma singleRow_invariants {N : ℕ} (hN : 3 ≤ N) (p : ℕ) :
    suWeylDim N (singleRowWeight N p) = ((N + p - 1).choose p : ℚ) ∧ 2 * suDynkinIndex N (singleRowWeight N p) = (symQuadCoeff N p : ℚ) ∧ suCubicAnomaly N (singleRowWeight N p) = (symCubicCoeff N p : ℚ) := by
  obtain ⟨hN0, hN1, hN4⟩ := su_denoms hN
  have hdim : suWeylDim N (singleRowWeight N p) = ((N + p - 1).choose p : ℚ) := by
    unfold suWeylDim suPosPairs; rw [← Finset.prod_div_distrib, Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_eq_single (⟨0, by omega⟩ : Fin N)]
    · have h0 : ∏ j : Fin N, (if (⟨0, by omega⟩ : Fin N) < j then (shiftedWeight N (singleRowWeight N p) ⟨0, by omega⟩ - shiftedWeight N (singleRowWeight N p) j) / ((j : ℚ) - (⟨0, by omega⟩ : Fin N).1) else 1) = ∏ m ∈ Finset.Ico 1 N, ((m : ℚ) + (p : ℚ)) / (m : ℚ) := by
        rw [← Finset.prod_filter]; exact Finset.prod_bij (fun j _ => j.1) (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩) (fun j hj => by simp only [shiftedWeight, singleRowWeight, show j.1 ≠ 0 from Nat.ne_of_gt (Finset.mem_filter.mp hj).2, ite_true, ite_false, Nat.cast_zero]; ring)
      change (∏ j : Fin N, if (⟨0, by omega⟩ : Fin N) < j then _ else 1) = _; rw [h0]; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); rw [show n + 1 + p - 1 = n + p by omega, prod_Ico_add_div_rat]
    · intro i _ hi; exact Finset.prod_eq_one fun j _ => by by_cases hij : i < j <;> [ (rw [if_pos hij]; exact shifted_div_eq_one _ hij (by simp [singleRowWeight, show i.1 ≠ 0 from fun h => hi (Fin.ext h), show j.1 ≠ 0 by omega])); rw [if_neg hij] ]
    · simp
  have ⟨hcas0, hcube0⟩ := ind_casimir_and_cube (by omega : 1 ≤ N) ({⟨0, by omega⟩} : Finset (Fin N)) (singleRowWeight N p) p (fun i => by simp [singleRowWeight, Fin.ext_iff])
  simp only [Finset.card_singleton, Finset.sum_singleton, rhoWeight, Nat.cast_one, Nat.cast_zero, sub_zero] at hcas0 hcube0
  have hcas : suCasimir N (singleRowWeight N p) = (p : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) + (p : ℚ)) / (2 * (N : ℚ)) := by rw [hcas0]; field_simp [hN0]; ring
  have hcube : ∑ i : Fin N, (centeredWeight N (singleRowWeight N p) i) ^ 3 = (p : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N : ℚ) + (p : ℚ)) * ((N : ℚ) + 2 * (p : ℚ)) / (2 * (N : ℚ) ^ 2) := by rw [hcube0]; field_simp [hN0]; ring
  have hfN1 : ((N + 1).factorial : ℚ) = ((N : ℚ) + 1) * (N : ℚ) * ((N - 1).factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul, fac_sub1_rat (by omega : 1 ≤ N)]; push_cast; ring
  have hfN2 : ((N + 2).factorial : ℚ) = ((N : ℚ) + 2) * ((N : ℚ) + 1) * (N : ℚ) * ((N - 1).factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul, hfN1]; push_cast; ring
  refine ⟨hdim, ?_, ?_⟩
  · rw [suDynkinIndex, hdim, hcas]; have hbin : (N : ℚ) * ((N : ℚ) + 1) * (symQuadCoeff N p : ℚ) = ((N + p - 1).choose p : ℚ) * (p : ℚ) * ((N : ℚ) + (p : ℚ)) := by
      cases p with | zero => simp [symQuadCoeff] | succ p' =>
        simp only [symQuadCoeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; rw [choose_rat_eq (by omega : p' ≤ N + (p' + 1)), choose_rat_eq (by omega : p' + 1 ≤ N + (p' + 1) - 1), show N + (p' + 1) - p' = N + 1 by omega, show N + (p' + 1) - 1 - (p' + 1) = N - 1 by omega, show N + (p' + 1) - 1 = N + p' by omega, show N + (p' + 1) = (N + p') + 1 by omega, hfN1, Nat.factorial_succ (N + p'), Nat.factorial_succ p', Nat.cast_mul, Nat.cast_mul]
        push_cast; field_simp [hfac_ne_zero p', hfac_ne_zero (N - 1), hN0, show (N : ℚ) + 1 ≠ 0 by positivity, show (p' : ℚ) + 1 ≠ 0 by positivity]; ring
    field_simp [hN0, hN1]; linear_combination -hbin * ((N : ℚ) - 1)
  · rw [suCubicAnomaly, hdim, hcube]; have hbin : (N : ℚ) * ((N : ℚ) + 1) * ((N : ℚ) + 2) * (symCubicCoeff N p : ℚ) = ((N + p - 1).choose p : ℚ) * (p : ℚ) * ((N : ℚ) + (p : ℚ)) * ((N : ℚ) + 2 * (p : ℚ)) := by
      rcases p with _ | _ | p' <;> [ simp [symCubicCoeff]; (simp only [symCubicCoeff, show (0 + 1 : ℕ) ≠ 0 by omega, if_false, ite_true]; rw [show N + (0 + 1) - 1 = N by omega, Nat.choose_one_right]; push_cast; ring); (simp only [symCubicCoeff, show p' + 2 ≠ 0 by omega, show p' + 2 ≠ 1 by omega, if_false, show p' + 2 - 1 = p' + 1 by omega, show p' + 2 - 2 = p' by omega]; rw [Nat.cast_add, choose_rat_eq (by omega : p' + 1 ≤ N + (p' + 2) + 1), choose_rat_eq (by omega : p' ≤ N + (p' + 2)), choose_rat_eq (by omega : p' + 2 ≤ N + (p' + 2) - 1), show N + (p' + 2) + 1 - (p' + 1) = N + 2 by omega, show N + (p' + 2) - p' = N + 2 by omega, show N + (p' + 2) - 1 - (p' + 2) = N - 1 by omega, show N + (p' + 2) - 1 = N + p' + 1 by omega]) ]
      have hfA : ((N + (p' + 2)).factorial : ℚ) = ((N : ℚ) + ((p' : ℚ) + 2)) * ((N + p' + 1).factorial : ℚ) := by rw [show N + (p' + 2) = (N + p' + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hfB : ((N + (p' + 2) + 1).factorial : ℚ) = ((N : ℚ) + ((p' : ℚ) + 3)) * ((N : ℚ) + ((p' : ℚ) + 2)) * ((N + p' + 1).factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul, hfA]; push_cast; ring
      have hfP1 : ((p' + 1).factorial : ℚ) = ((p' : ℚ) + 1) * (p'.factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hfP2 : ((p' + 2).factorial : ℚ) = ((p' : ℚ) + 2) * ((p' : ℚ) + 1) * (p'.factorial : ℚ) := by rw [Nat.factorial_succ, Nat.cast_mul, hfP1]; push_cast; ring
      rw [hfB, hfA, hfP2, hfP1, hfN2]; push_cast; field_simp [hfac_ne_zero p', hfac_ne_zero (N - 1), hN0, show (N : ℚ) + 1 ≠ 0 by positivity, show (N : ℚ) + 2 ≠ 0 by positivity, show (p' : ℚ) + 1 ≠ 0 by positivity, show (p' : ℚ) + 2 ≠ 0 by positivity]; ring
    field_simp [hN0, hN1, hN4]; linear_combination -hbin * ((N : ℚ) - 1) * ((N : ℚ) - 2)

/-- **Full Highest-Weight Bridge for ALL Fundamental Exterior Powers `Λ^k(ℂ^N)` (`N ≥ 3`, `k ≤ N`).** -/
theorem slExtRep_highestWeight_bridge {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N) (X Y Z : SL N) :
    (Module.finrank ℂ (ExtSpace N k) : ℚ) = suWeylDim N (fundColWeight N k) ∧ LinearMap.trace ℂ (ExtSpace N k) (slExtRep N k X * slExtRep N k Y) = 2 * (suDynkinIndex N (fundColWeight N k) : ℂ) * Matrix.trace (X.val * Y.val) ∧ repSymCubicTraceK ℂ (slExtRep N k) X Y Z = (suCubicAnomaly N (fundColWeight N k) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  obtain ⟨hd, ht, ha⟩ := fundCol_invariants hN hk; exact ⟨by rw [slExtRep_finrank, hd], by rw [slExtRep_quadTrace (by omega) k X Y, ← show (2 * suDynkinIndex N (fundColWeight N k) : ℂ) = (extQuadCoeff N k : ℂ) by exact_mod_cast ht], by rw [slExtRep_cubicTrace hN k X Y Z, ha]; push_cast; rfl⟩
/-- **Full Highest-Weight Bridge for ALL Symmetric Powers `Sym^p(ℂ^N)` (`N ≥ 3`, all `p : ℕ`).** -/
theorem slSymRep_highestWeight_bridge {N : ℕ} (hN : 3 ≤ N) (p : ℕ) (X Y Z : SL N) :
    (Module.finrank ℂ (SymSpace N p) : ℚ) = suWeylDim N (singleRowWeight N p) ∧ LinearMap.trace ℂ (SymSpace N p) (slSymRep N p X * slSymRep N p Y) = 2 * (suDynkinIndex N (singleRowWeight N p) : ℂ) * Matrix.trace (X.val * Y.val) ∧ repSymCubicTraceK ℂ (slSymRep N p) X Y Z = (suCubicAnomaly N (singleRowWeight N p) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
  obtain ⟨hd, ht, ha⟩ := singleRow_invariants hN p; exact ⟨by rw [slSymRep_finrank (by omega), hd], by rw [slSymRep_quadTrace N p X Y, ← show (2 * suDynkinIndex N (singleRowWeight N p) : ℂ) = (symQuadCoeff N p : ℂ) by exact_mod_cast ht], by rw [slSymRep_cubicTrace N p X Y Z, ha]; push_cast; rfl⟩
/-- **Self-Conjugate Middle Exterior Power `Λ^m(ℂ^{2m})` Anomaly Freedom (`m ≥ 2`).** -/
theorem su2m_midExt_trace_cubic_vanishes {m : ℕ} (hm : 2 ≤ m) (X Y Z : SL (2 * m)) : repSymCubicTraceK ℂ (slExtRep (2 * m) m) X Y Z = 0 := by
  rw [slExtRep_cubicTrace (by omega) m X Y Z, show extCubicCoeff (2 * m) m = 0 by simp only [extCubicCoeff, show m ≠ 0 by omega, show m ≠ 1 by omega, if_false]; rw [show (2 * m - 3).choose (m - 1) = (2 * m - 3).choose (m - 2) by rw [← Nat.choose_symm (by omega : m - 2 ≤ 2 * m - 3)]; congr 1; omega, sub_self]]; simp
/-- **Concrete `SU(6)` `20 = Λ³(ℂ⁶)` Trace-Level Anomaly Vanishing.** -/
theorem su6_ext3_trace_cubic_vanishes (X Y Z : SL 6) : Module.finrank ℂ (ExtSpace 6 3) = 20 ∧ repSymCubicTraceK ℂ (slExtRep 6 3) X Y Z = 0 :=
  ⟨by rw [slExtRep_finrank]; decide, su2m_midExt_trace_cubic_vanishes (m := 3) (by omega) X Y Z⟩
/-- **Concrete `SU(7)` `21 = Λ²(ℂ⁷)` (`A = 3`) & `35 = Λ³(ℂ⁷)` (`A = 2`) Exact Cubic Ratios.** -/
theorem su7_ext2_ext3_trace_cubic_ratios (X Y Z : SL 7) :
    Module.finrank ℂ (ExtSpace 7 2) = 21 ∧ Module.finrank ℂ (ExtSpace 7 3) = 35 ∧ repSymCubicTraceK ℂ (slExtRep 7 2) X Y Z = 3 * repSymCubicTraceK ℂ (slFundRep 7) X Y Z ∧ repSymCubicTraceK ℂ (slExtRep 7 3) X Y Z = 2 * repSymCubicTraceK ℂ (slFundRep 7) X Y Z :=
  ⟨by rw [slExtRep_finrank]; decide, by rw [slExtRep_finrank]; decide, by rw [slExtRep_cubicTrace (by omega) 2 X Y Z, show extCubicCoeff 7 2 = 3 by decide]; norm_num, by rw [slExtRep_cubicTrace (by omega) 3 X Y Z, show extCubicCoeff 7 3 = 2 by decide]; norm_num⟩
/-- **Concrete `SU(5)` `15 = Sym²(ℂ⁵)` (`A = 9`) Exact Trace-Level Cubic Ratio.** -/
theorem su5_sym2_trace_cubic_eq_nine_fund (X Y Z : SL 5) : Module.finrank ℂ (SymSpace 5 2) = 15 ∧ repSymCubicTraceK ℂ (slSymRep 5 2) X Y Z = 9 * repSymCubicTraceK ℂ (slFundRep 5) X Y Z :=
  ⟨by rw [slSymRep_finrank (by omega)]; decide, by rw [slSymRep_cubicTrace 5 2 X Y Z, show symCubicCoeff 5 2 = 9 by decide]; norm_num⟩
/-- **Unified All-`N` Fundamental Exterior and Symmetric Representation Bridge Master Theorem.** -/
theorem sun_ext_and_sym_bridge_master {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N) (p : ℕ) (X Y Z : SL N) :
    (Module.finrank ℂ (ExtSpace N k) = N.choose k ∧ (Module.finrank ℂ (ExtSpace N k) : ℚ) = suWeylDim N (fundColWeight N k) ∧ LinearMap.trace ℂ (ExtSpace N k) (slExtRep N k X * slExtRep N k Y) = 2 * (suDynkinIndex N (fundColWeight N k) : ℂ) * Matrix.trace (X.val * Y.val) ∧ repSymCubicTraceK ℂ (slExtRep N k) X Y Z = (suCubicAnomaly N (fundColWeight N k) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    (Module.finrank ℂ (SymSpace N p) = (N + p - 1).choose p ∧ (Module.finrank ℂ (SymSpace N p) : ℚ) = suWeylDim N (singleRowWeight N p) ∧ LinearMap.trace ℂ (SymSpace N p) (slSymRep N p X * slSymRep N p Y) = 2 * (suDynkinIndex N (singleRowWeight N p) : ℂ) * Matrix.trace (X.val * Y.val) ∧ repSymCubicTraceK ℂ (slSymRep N p) X Y Z = (suCubicAnomaly N (singleRowWeight N p) : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) :=
  let ⟨he1, he2, he3⟩ := slExtRep_highestWeight_bridge hN hk X Y Z; let ⟨hs1, hs2, hs3⟩ := slSymRep_highestWeight_bridge hN p X Y Z
  ⟨⟨slExtRep_finrank N k, he1, he2, he3⟩, ⟨slSymRep_finrank (by omega) p, hs1, hs2, hs3⟩⟩

end
end EverythingIsALie.Lie.SUNExteriorAndSymRepBridge
