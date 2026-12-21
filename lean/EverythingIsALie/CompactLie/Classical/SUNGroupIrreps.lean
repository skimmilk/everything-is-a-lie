/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SUNExteriorGivens
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# All-`N` Continuous Irreducible `CompactSU N` Group Representations

Proves via `NormedSpace.exp` that every `U ∈ CompactSU N` preserves every `sl_N(ℂ)`-submodule of
`TensorSpace N ks`, constructs the cyclic highest-weight irreducible `sl_N(ℂ)`-module
`SUNIrrepSpace N lam` and the continuous finite-dimensional irreducible `CompactSU N` group
representation `suNGroupIrrep N hN lam hlam`, proves continuity of its endomorphism action and
complex character, and proves that `evalTorus N θ (formalChar (slNCartanLie N) (SUNIrrepSpace N lam))`
equals `groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ)`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.SUNExteriorAndSymRepBridge
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

noncomputable section

local instance slNRoot_decEq_irrep (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

/-! ### 1. Exponential Invariance of `sl_N(ℂ)`-Submodules Under `CompactSU N` -/

/-- Any smooth 1-parameter subgroup `γ : ℝ → CompactSU N` with tangent `X : SL N` preserves every
`sl_N(ℂ)`-submodule `V` of `TensorSpace N ks` via `NormedSpace.exp`. -/
lemma tensorGroupAct_mem_of_oneParam {N : ℕ} {ks : List ℕ} {γ : ℝ → CompactSU N} {X : SL N}
    (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => (γ t).1 i j) (X.1 i j) 0)
    (V : LieSubmodule ℂ (SL N) (TensorSpace N ks)) (t : ℝ) {v : TensorSpace N ks} (hv : v ∈ V) : tensorGroupAct ks (γ t) v ∈ V := by
  let toCLM : (TensorIdx N ks → TensorIdx N ks → ℂ) →ₗ[ℂ] (TensorSpace N ks →L[ℂ] TensorSpace N ks) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  let toCLM_cont : (TensorIdx N ks → TensorIdx N ks → ℂ) →L[ℝ] (TensorSpace N ks →L[ℂ] TensorSpace N ks) := (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ
  let P : ℝ → (TensorSpace N ks →L[ℂ] TensorSpace N ks) := fun u => toCLM (tensorGroupMat ks (γ u).1)
  let A : TensorSpace N ks →L[ℂ] TensorSpace N ks := toCLM (tensorLieMat ks X.1)
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => by change tensorGroupAct ks (γ 0) w = w; rw [h0, tensorGroupAct_one]; rfl
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => by
    change tensorGroupAct ks (γ (s + u)) w = tensorGroupAct ks (γ s) (tensorGroupAct ks (γ u) w); rw [hadd s u, tensorGroupAct_mul]; rfl
  have hPderiv0 : HasDerivAt P A 0 := toCLM_cont.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hasDerivAt_tensorGroupMat ks (by rw [h0]; rfl) hderiv α β)
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * A)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-A) 0 := by
      have h0' : HasDerivAt P A (-(0 : ℝ)) := by rw [neg_zero]; exact hPderiv0
      exact (h0'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ A)
    have hmul : HasDerivAt (fun h : ℝ => P (-s) * P (-h)) (P (-s) * (-A)) 0 := hneg0.const_mul (P (-s))
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-A)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hmul
    have hshift : HasDerivAt (fun u : ℝ => P (-s) * P (-(u - s))) (P (-s) * (-A)) s :=
      (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    have heq : (fun u : ℝ => P (-s) * P (-(u - s))) = fun u => P (-u) := funext fun u => by rw [← hPadd, show -s + -(u - s) = -u by ring]
    rw [heq] at hshift; exact hshift.congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  let F : ℝ → (TensorSpace N ks →L[ℂ] TensorSpace N ks) := fun u => P (-u) * NormedSpace.exp (u • A)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' A s)).congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  have hFconst : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0
  have hPeq : P t = NormedSpace.exp (t • A) := by
    have hF0 : F 0 = 1 := by dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
    have h1 : P t * F t = P t * 1 := by rw [hFconst, hF0]
    simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1; exact h1.symm
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v ∈ V := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ']; change (t • A) (((t • A) ^ n) v) ∈ V; rw [smul_apply]
      exact (show (t : ℝ) • A (((t • A) ^ n) v) = (t : ℂ) • A (((t • A) ^ n) v) from rfl) ▸ V.smul_mem (t : ℂ) (V.lie_mem (x := X) ih)
  have htend : Filter.Tendsto (fun s : Finset ℕ => (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v) Filter.atTop (nhds (P t v)) := by
    rw [hPeq]; exact ((ContinuousLinearMap.apply ℂ (TensorSpace N ks) v).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have hpart : ∀ s : Finset ℕ, ((∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v) ∈ (V : Set (TensorSpace N ks)) := fun s => by
    have hsum_apply : (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • A) ^ n) v := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl
    rw [hsum_apply]; exact Submodule.sum_mem V.toSubmodule fun n _ => V.smul_mem _ (hpow n)
  exact V.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto htend (Filter.Eventually.of_forall hpart)

/-- Derivative of `suNRot i j hij` at `t = 0` is `E_{ij} - E_{ji}`. -/
lemma hasDerivAt_suNRot {N : ℕ} (i j : Fin N) (hij : i ≠ j) (r c : Fin N) :
    HasDerivAt (fun u : ℝ => (suNRot i j hij u).1 r c) (Matrix.single i j (1 : ℂ) r c - Matrix.single j i (1 : ℂ) r c) 0 := by
  change HasDerivAt (fun u : ℝ => (suNBlock i j hij (Real.cos u) (Real.sin u) _).1 r c) _ 0
  simp only [suNBlock, Matrix.of_apply, Matrix.single, Complex.star_def, Complex.conj_ofReal]
  by_cases hri : r = i <;> by_cases hci : c = i
  · subst hri; subst hci; simpa [hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
  · subst hri; by_cases hcj : c = j
    · subst hcj; simpa [hci, hij, hij.symm] using (Real.hasDerivAt_sin 0).ofReal_comp
    · simp [hci, hcj, hij, hij.symm, Ne.symm hcj]; exact hasDerivAt_const (0 : ℝ) _
  · subst hci; by_cases hrj : r = j
    · subst hrj; simpa [hri, hij, hij.symm] using (Real.hasDerivAt_sin 0).ofReal_comp.fun_neg
    · simp [hri, hrj, hij, hij.symm, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _
  · by_cases hrj : r = j <;> by_cases hcj : c = j
    · subst hrj; subst hcj; simpa [hri, hci, hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
    · subst hrj; simp [hri, hci, hcj, hij, Ne.symm hci]; exact hasDerivAt_const (0 : ℝ) _
    · subst hcj; simp [hri, hrj, hci, hij, Ne.symm hri]; exact hasDerivAt_const (0 : ℝ) _
    · simp [hri, hrj, hci, hcj, Ne.symm hri, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _

/-- Every `U ∈ CompactSU N` (`N ≥ 2`) preserves every `sl_N(ℂ)`-submodule `V` of `TensorSpace N ks`. -/
theorem suN_preserves_lieSubmodule {N : ℕ} (hN : 2 ≤ N) {ks : List ℕ}
    (V : LieSubmodule ℂ (SL N) (TensorSpace N ks)) (U : CompactSU N) {v : TensorSpace N ks} (hv : v ∈ V) : tensorGroupAct ks U v ∈ V := by
  let Stab : Subgroup (CompactSU N) :=
    { carrier := {g | (∀ w ∈ V, tensorGroupAct ks g w ∈ V) ∧ (∀ w ∈ V, tensorGroupAct ks g⁻¹ w ∈ V)}
      one_mem' := ⟨fun w hw => by simpa [tensorGroupAct_one] using hw, fun w hw => by simpa [tensorGroupAct_one] using hw⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ => ⟨fun w hw => by rw [tensorGroupAct_mul]; exact h₁.1 _ (h₂.1 w hw), fun w hw => by rw [mul_inv_rev, tensorGroupAct_mul]; exact h₂.2 _ (h₁.2 w hw)⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩ }
  have htorus (θ : Fin (N - 1) → ℝ) : suNTorus N θ ∈ Stab := by
    have hpos (φ : Fin (N - 1) → ℝ) : ∀ w ∈ V, tensorGroupAct ks (suNTorus N φ) w ∈ V := fun w hw => by
      let γ : ℝ → CompactSU N := fun t => suNTorus N (t • φ)
      let X : SL N := ⟨Matrix.diagonal (fun i => (suNAngle N φ i : ℂ) * Complex.I),
        LinearMap.mem_ker.mpr <| by change Matrix.trace (Matrix.diagonal fun i => (suNAngle N φ i : ℂ) * Complex.I) = 0; rw [Matrix.trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, suNAngle_sum]; simp⟩
      have h1 := tensorGroupAct_mem_of_oneParam (γ := γ) (X := X) (by simp [γ, suNTorus_zero]) (fun s t => by simp only [γ, add_smul, suNTorus_add])
        (fun i j => by
          by_cases hij : i = j
          · subst hij; simp only [γ, suNTorus, X, Matrix.diagonal_apply_eq, suNTorusDiag_eq]
            have hlin (t : ℝ) : suNAngle N (t • φ) i = t * suNAngle N φ i := by unfold suNAngle; split_ifs <;> simp [Finset.mul_sum]
            have hf : (fun t : ℝ => Complex.exp ((suNAngle N (t • φ) i : ℂ) * Complex.I)) = fun t : ℝ => Complex.exp ((t : ℂ) * ((suNAngle N φ i : ℂ) * Complex.I)) :=
              funext fun t => by rw [hlin t]; push_cast; ring_nf
            rw [hf]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((suNAngle N φ i : ℂ) * Complex.I)).cexp
          · simp [γ, suNTorus, X, hij]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)) V 1 hw
      simpa [γ] using h1
    refine ⟨hpos θ, ?_⟩; rw [show (suNTorus N θ)⁻¹ = suNTorus N (-θ) from (eq_inv_of_mul_eq_one_left (by rw [← suNTorus_add N (-θ) θ, neg_add_cancel, suNTorus_zero])).symm]; exact hpos (-θ)
  have hrot (i j : Fin N) (hij : i ≠ j) (t : ℝ) : suNRot i j hij t ∈ Stab := by
    have hpos (s : ℝ) : ∀ w ∈ V, tensorGroupAct ks (suNRot i j hij s) w ∈ V := fun w hw => by
      let X : SL N := SpecialLinear.single i j hij (1 : ℂ) - SpecialLinear.single j i hij.symm (1 : ℂ)
      exact tensorGroupAct_mem_of_oneParam (γ := suNRot i j hij) (X := X) (suNRot_zero i j hij) (suNRot_add i j hij) (hasDerivAt_suNRot i j hij) V s hw
    refine ⟨hpos t, ?_⟩; rw [show (suNRot i j hij t)⁻¹ = suNRot i j hij (-t) from (eq_inv_of_mul_eq_one_left (by rw [← suNRot_add i j hij (-t) t, neg_add_cancel, suNRot_zero])).symm]; exact hpos (-t)
  have hle : suNGenSubgroup N ≤ Stab := (Subgroup.closure_le Stab).mpr fun g hg => by rcases hg with ⟨θ, rfl⟩ | ⟨i, j, hij, t, rfl⟩ <;> [ exact htorus θ; exact hrot i j hij t ]
  rw [suN_generated_by_torus_and_rot hN] at hle; exact (hle (Subgroup.mem_top U)).1 v hv


/-! ### 2. Irreducible Highest-Weight `sl_N(ℂ)`-Submodule and `CompactSU N` Representation -/

/-- List of fundamental exterior degrees `k ∈ {1, …, N - 1}`, each repeated `lam (k - 1) - lam k` times. -/
def suNFundFactors (N : ℕ) (lam : Fin N → ℕ) : List ℕ :=
  (List.finRange (N - 1)).flatMap fun j => List.replicate (lam ⟨j.1, by omega⟩ - lam ⟨j.1 + 1, by omega⟩) (j.1 + 1)

/-- Cartan weight functional `H ↦ ∑ i, lam i * H_{ii}` associated with a partition `lam : Fin N → ℕ`. -/
def suNWeightFun {N : ℕ} (lam : Fin N → ℕ) : Module.Dual ℂ (slNCartanLie N) where
  toFun H := ∑ i : Fin N, (lam i : ℂ) * H.1.val i i
  map_add' X Y := by change ∑ i : Fin N, (lam i : ℂ) * (X.1.val i i + Y.1.val i i) = _; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    change ∑ i : Fin N, (lam i : ℂ) * (c * X.1.val i i) = c * ∑ i : Fin N, (lam i : ℂ) * X.1.val i i
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma suNFundFactors_lt {N : ℕ} (lam : Fin N → ℕ) (r : Fin (suNFundFactors N lam).length) : (suNFundFactors N lam).get r ≤ N := by
  have hmem : (suNFundFactors N lam).get r ∈ suNFundFactors N lam := List.get_mem _ _
  unfold suNFundFactors at hmem ⊢
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hmem
  obtain ⟨j, _, hj⟩ := hmem; rw [hj]; omega

/-- Top basis index `{0, …, k - 1}` in each factor and highest-weight basis tensor in `TensorSpace`. -/
def suNTopIdx (N : ℕ) (lam : Fin N → ℕ) : TensorIdx N (suNFundFactors N lam) := fun r =>
  ⟨Finset.univ.filter (fun x : Fin N => x.1 < (suNFundFactors N lam).get r), by
    have hk := suNFundFactors_lt lam r
    have hbij : (Finset.univ.filter (fun x : Fin N => x.1 < (suNFundFactors N lam).get r)).card =
        (Finset.univ : Finset (Fin ((suNFundFactors N lam).get r))).card :=
      Finset.card_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij⟩

def suNHWVec (N : ℕ) (lam : Fin N → ℕ) : TensorSpace N (suNFundFactors N lam) :=
  EuclideanSpace.single (suNTopIdx N lam) (1 : ℂ)

private lemma suNFundFactors_count_ge {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (i : Fin N) :
    (Finset.univ.filter fun r : Fin (suNFundFactors N lam).length => i.1 < (suNFundFactors N lam).get r).card = lam i := by
  have hcount : ∀ l : List ℕ, (Finset.univ.filter fun r : Fin l.length => i.1 < l.get r).card = (l.filter (fun k => decide (i.1 < k))).length := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.filter_cons]; have hcard := Fin.card_filter_univ_succ (p := fun r : Fin (a :: t).length => i.1 < (a :: t).get r)
      dsimp only [List.length_cons, List.get_eq_getElem] at hcard ⊢
      have ih' : (Finset.univ.filter fun r : Fin t.length => i.1 < t[r.1]).card = (t.filter (fun k => decide (i.1 < k))).length := ih
      by_cases hia : i.1 < a <;> simp [hia, hcard, ih', Nat.add_comm]
  rw [hcount]; unfold suNFundFactors; rw [List.filter_flatMap]
  have hlen : ∀ l : List (Fin (N - 1)), (l.flatMap fun j => (List.replicate (lam ⟨j.1, by omega⟩ - lam ⟨j.1 + 1, by omega⟩) (j.1 + 1)).filter (fun k => decide (i.1 < k))).length =
      (l.map fun j => if i.1 ≤ j.1 then lam ⟨j.1, by omega⟩ - lam ⟨j.1 + 1, by omega⟩ else 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih, List.filter_replicate]
      by_cases hia : i.1 ≤ a.1 <;> simp [hia, show i.1 < a.1 + 1 ↔ i.1 ≤ a.1 by omega]
  rw [hlen, ← Fin.sum_univ_def, ← Finset.sum_filter]
  have htel : ∀ d : ℕ, ∀ m : ℕ, ∀ (_hmd : m + d = N - 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (N - 1) => m ≤ j.1),
      (lam ⟨j.1, by omega⟩ - lam ⟨j.1 + 1, by omega⟩) = lam ⟨m, by omega⟩ - lam ⟨N - 1, by omega⟩ := fun d => by
    induction d with
    | zero =>
      intro m hmd; have hmN : m = N - 1 := by omega
      subst hmN; rw [Nat.sub_self]; exact Finset.sum_eq_zero fun j hj => by have := (Finset.mem_filter.mp hj).2; omega
    | succ d ih =>
      intro m hmd; let jm : Fin (N - 1) := ⟨m, by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin (N - 1) => m ≤ j.1) = insert jm (Finset.univ.filter (fun j : Fin (N - 1) => m + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]; omega
      rw [hsplit, Finset.sum_insert (by simp [jm]), ih (m + 1) (by omega)]
      have h1 : lam ⟨m + 1, by omega⟩ ≤ lam ⟨m, by omega⟩ := hlam.1 (Fin.mk_le_mk.mpr (by omega))
      have h2 : lam ⟨N - 1, by omega⟩ ≤ lam ⟨m + 1, by omega⟩ := hlam.1 (Fin.mk_le_mk.mpr (by omega))
      dsimp only [jm]; omega
  by_cases hi : i.1 < N - 1
  · rw [htel (N - 1 - i.1) i.1 (by omega), hlam.2, Nat.sub_zero]
  · have hiL : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
    rw [hiL, hlam.2]; exact Finset.sum_eq_zero fun j hj => by have := (Finset.mem_filter.mp hj).2; dsimp only at this; omega

lemma slN_single_mem_rootSpace {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    SpecialLinear.single a b hab (1 : ℂ) ∈ rootSpace (slNCartanLie N) (slNRoot N a b hab).1 :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    apply Subtype.ext; rw [Submodule.coe_sub, LieSubalgebra.coe_bracket_of_module, SpecialLinear.sl_bracket, SetLike.val_smul]; ext r c
    change (H.1.val * Matrix.single a b (1 : ℂ) - Matrix.single a b (1 : ℂ) * H.1.val) r c - (H.1.val a a - H.1.val b b) * Matrix.single a b (1 : ℂ) r c = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single r (fun _ _ h => by rw [H.2 r _ h.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single c (fun _ _ h => by rw [H.2 _ c h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h1 : a = r <;> by_cases h2 : b = c <;> [ (subst h1; subst h2; simp [Matrix.single]); simp [Matrix.single, h1, h2]; simp [Matrix.single, h1, h2]; simp [Matrix.single, h1, h2] ]⟩

private lemma suNHWVec_isHighestWeightVector {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    IsHighestWeightVector (slNPosBase N hN) (suNHWVec N lam) (suNWeightFun lam) := by
  rw [isHighestWeightVector_iff_simple]; refine ⟨?_, ?_, ?_⟩
  · intro h0; have := congrArg (fun v : TensorSpace N (suNFundFactors N lam) => v.ofLp (suNTopIdx N lam)) h0
    simp [suNHWVec] at this
  · intro H; apply WithLp.ofLp_injective; ext α
    change (tensorLieMat (suNFundFactors N lam) H.1.val *ᵥ (suNHWVec N lam).ofLp) α = suNWeightFun lam H * (suNHWVec N lam).ofLp α
    rw [tensorLieMat_cartan, Matrix.mulVec_diagonal]
    by_cases hα : α = suNTopIdx N lam
    · subst hα; simp only [suNHWVec, PiLp.single_apply, ↓reduceIte, mul_one, suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk]
      have hswap : ∑ r : Fin (suNFundFactors N lam).length, ∑ i ∈ (suNTopIdx N lam r).1, H.1.val i i =
          ∑ i : Fin N, ((Finset.univ.filter fun r : Fin (suNFundFactors N lam).length => i.1 < (suNFundFactors N lam).get r).card : ℂ) * H.1.val i i := by
        simp_rw [suNTopIdx, Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]; exact Finset.sum_congr rfl fun i _ => by rw [suNFundFactors_count_ge hN hlam i]
    · simp [suNHWVec, hα]
  · intro α hα x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
    let a : Fin N := ⟨k.1, by omega⟩; let b : Fin N := ⟨k.1 + 1, by omega⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega); have hne_ab : a ≠ b := ne_of_lt hab
    have hE_mem : SpecialLinear.single a b hne_ab (1 : ℂ) ∈ rootSpace (slNCartanLie N) (slNSimpleRoot N hN k).1 := slN_single_mem_rootSpace hne_ab
    have hE_ne : SpecialLinear.single a b hne_ab (1 : ℂ) ≠ 0 := fun h0 => by
      have hv : (Matrix.single a b (1 : ℂ)) a b = 0 := congrArg (fun X : SL N => X.val a b) h0; simp [Matrix.single] at hv
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨SpecialLinear.single a b hne_ab (1 : ℂ), hE_mem⟩ : rootSpace (slNCartanLie N) (slNSimpleRoot N hN k).1)
      (by simpa using hE_ne)).mp (LieAlgebra.IsKilling.finrank_rootSpace_eq_one (slNSimpleRoot N hN k).1 (LieSubalgebra.isNonZero_coe_root _)) ⟨x, hx⟩
    have hx_eq : x = c • SpecialLinear.single a b hne_ab (1 : ℂ) := by simpa using (congrArg Subtype.val hc).symm
    rw [hx_eq, smul_lie]; suffices h0 : ⁅SpecialLinear.single a b hne_ab (1 : ℂ), suNHWVec N lam⁆ = 0 by rw [h0, smul_zero]
    apply WithLp.ofLp_injective; ext α'
    change (tensorLieMat (suNFundFactors N lam) (Matrix.single a b (1 : ℂ)) *ᵥ (suNHWVec N lam).ofLp) α' = 0
    simp only [Matrix.mulVec, dotProduct, suNHWVec, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorLieMat]
    exact Finset.sum_eq_zero fun r _ => by rw [extLieMat_posRoot_top hab (suNTopIdx N lam r) (fun y => by simp [suNTopIdx]), zero_mul]

/-- The cyclic highest-weight `sl_N(ℂ)`-submodule `V_lam`, its carrier `SUNIrrepSpace`, and highest-weight vector. -/
def suNIrrepSubmodule (N : ℕ) (lam : Fin N → ℕ) : LieSubmodule ℂ (SL N) (TensorSpace N (suNFundFactors N lam)) :=
  LieSubmodule.lieSpan ℂ (SL N) {suNHWVec N lam}
abbrev SUNIrrepSpace (N : ℕ) (lam : Fin N → ℕ) := suNIrrepSubmodule N lam
def suNIrrepHWVec (N : ℕ) (lam : Fin N → ℕ) : SUNIrrepSpace N lam := ⟨suNHWVec N lam, LieSubmodule.subset_lieSpan rfl⟩

lemma suNIrrepHWVec_isHighestWeightVector {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    IsHighestWeightVector (slNPosBase N hN) (suNIrrepHWVec N lam) (suNWeightFun lam) :=
  let hv := suNHWVec_isHighestWeightVector hN hlam
  ⟨fun h => hv.ne_zero (congrArg Subtype.val h), fun H => Subtype.ext (hv.lie_cartan H),
   fun α hα x hx => Subtype.ext (hv.lie_pos_root α hα x hx)⟩

/-- `SUNIrrepSpace N lam` is an irreducible `sl_N(ℂ)`-module for every `N ≥ 2` and dominant `lam`. -/
theorem suNIrrepSpace_isIrreducible {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    LieModule.IsIrreducible ℂ (SL N) (SUNIrrepSpace N lam) := by
  let V := suNIrrepSubmodule N lam; let ks := suNFundFactors N lam
  have hv := suNHWVec_isHighestWeightVector hN hlam
  have _ : Nontrivial (SUNIrrepSpace N lam) := ⟨⟨suNIrrepHWVec N lam, 0, (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero⟩⟩
  refine LieModule.IsIrreducible.mk fun P hPbot => ?_
  by_contra hPtop
  let P_amb : LieSubmodule ℂ (SL N) (TensorSpace N ks) := P.map V.incl
  have hP_lt : P_amb < V := lt_of_le_of_ne (fun _ ⟨w, _, hw⟩ => hw ▸ w.2) fun heq =>
    hPtop (eq_top_iff.mpr fun w _ => by obtain ⟨u, hu, huw⟩ := show (w : TensorSpace N ks) ∈ P_amb from heq ▸ w.2; exact Subtype.ext huw ▸ hu)
  have hP_ne_bot : P_amb ≠ ⊥ := fun h0 => hPbot (eq_bot_iff.mpr fun w hw => Subtype.ext (show (w : TensorSpace N ks) ∈ (⊥ : LieSubmodule ℂ (SL N) (TensorSpace N ks)) from h0 ▸ ⟨w, hw, rfl⟩))
  let Porth : LieSubmodule ℂ (SL N) (TensorSpace N ks) :=
    { toSubmodule := P_amb.toSubmoduleᗮ
      lie_mem := fun {X u} hu => by
        change u ∈ P_amb.toSubmoduleᗮ at hu; change ⁅X, u⁆ ∈ P_amb.toSubmoduleᗮ
        rw [Submodule.mem_orthogonal] at hu ⊢; intro y hy
        let Xstar : SL N := ⟨X.1ᴴ, LinearMap.mem_ker.mpr <| by
          have htr : Matrix.trace X.1 = 0 := LinearMap.mem_ker.mp X.2
          change Matrix.trace X.1ᴴ = 0; rw [Matrix.trace_conjTranspose, htr, star_zero]⟩
        change inner ℂ y (Matrix.toEuclideanLin (tensorLieMat ks X.1) u) = 0
        rw [← inner_conj_symm, inner_toEuclideanLin_adjoint, tensorLieMat_conjTranspose, inner_conj_symm]
        exact hu (Matrix.toEuclideanLin (tensorLieMat ks Xstar.1) y) (P_amb.lie_mem (x := Xstar) hy) }
  let Q : LieSubmodule ℂ (SL N) (TensorSpace N ks) := V ⊓ Porth
  have hQ_lt : Q < V := lt_of_le_of_ne inf_le_left fun heq => hP_ne_bot (eq_bot_iff.mpr fun w hw =>
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal P_amb.toSubmodule w).mp (show w ∈ P_amb.toSubmoduleᗮ from (heq ▸ hP_lt.le hw : w ∈ Q).2) w hw))
  have hsup : P_amb ⊔ Q = V := le_antisymm (sup_le hP_lt.le inf_le_left) fun v hv => by
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (show v ∈ P_amb.toSubmodule ⊔ P_amb.toSubmoduleᗮ by rw [P_amb.toSubmodule.isCompl_orthogonal.sup_eq_top]; trivial)
    exact add_mem (LieSubmodule.mem_sup_left hp) (LieSubmodule.mem_sup_right ⟨by simpa using V.sub_mem hv (hP_lt.le hp), hq⟩)
  obtain ⟨M, ⟨hMlt, hMmax⟩, _⟩ := cyclic_exists_unique_maximal_proper_submodule (slNPosBase N hN) hv
  have hVM : V ≤ M := hsup ▸ sup_le (hMmax P_amb hP_lt) (hMmax Q hQ_lt)
  exact hMlt.ne (le_antisymm hMlt.le hVM)

/-- Concrete finite-dimensional continuous irreducible `CompactSU N` group representation of
highest weight `lam : Fin N → ℕ` (`N ≥ 2`, `Antitone lam ∧ lam (N - 1) = 0`). -/
def suNGroupIrrep (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (_hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    CompactSU N →* (SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam) where
  toFun U := (tensorGroupAct (suNFundFactors N lam) U).restrict fun _ hv =>
    suN_preserves_lieSubmodule hN (suNIrrepSubmodule N lam) U hv
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp [tensorGroupAct_one])
  map_mul' U₁ U₂ := LinearMap.ext fun v => Subtype.ext (by simp [tensorGroupAct_mul])

/-- Continuity of `suNGroupIrrep N hN lam hlam` as a map into continuous linear endomorphisms. -/
theorem continuous_suNGroupIrrep_clm (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    Continuous (fun U : CompactSU N => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam U)) := by
  let V := suNIrrepSubmodule N lam; let ks := suNFundFactors N lam
  let toEndV : (TensorIdx N ks → TensorIdx N ks → ℂ) →ₗ[ℂ] (SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp
        ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _
        rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (TensorIdx N ks → TensorIdx N ks → ℂ) →L[ℂ] (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  have heq : (fun U : CompactSU N => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam U)) =
      fun U => L (fun α β => tensorGroupMat ks U.1 α β) := funext fun U => ContinuousLinearMap.ext fun v => by
    change suNGroupIrrep N hN lam hlam U v = V.toSubmodule.orthogonalProjectionOnto (tensorGroupAct ks U v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (suNGroupIrrep N hN lam hlam U v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β =>
    (continuous_tensorGroupMat_entry ks α β).comp continuous_subtype_val)

/-- Continuity of the complex group character `U ↦ Tr(suNGroupIrrep N hN lam hlam U)` on `CompactSU N`. -/
theorem continuous_suNGroupIrrep_char (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    Continuous (fun U : CompactSU N => groupChar (suNGroupIrrep N hN lam hlam) U) := by
  let trL : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (SUNIrrepSpace N lam)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_suNGroupIrrep_clm N hN lam hlam)

/-! ### 3. `sl_N(ℂ)` Decomposition and Torus Formal-Character Trace Bridge -/

private lemma slN_sum_val {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SL N) : (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
  classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((g a).val + ·) ih

lemma slN_decomp {N : ℕ} (hN : 2 ≤ N) (X : SL N) :
    X = (∑ k : Fin (N - 1), X.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ • (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩ : SL N)) +
      ∑ i : Fin N, ∑ j : Fin N, if h : i = j then (0 : SL N) else X.val i j • SpecialLinear.single i j h (1 : ℂ) := by
  apply Subtype.ext; ext r c
  change X.val r c = (∑ k : Fin (N - 1), X.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ • (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩ : SL N)).val r c +
    (∑ i : Fin N, ∑ j : Fin N, if h : i = j then (0 : SL N) else X.val i j • SpecialLinear.single i j h (1 : ℂ)).val r c
  rw [slN_sum_val, slN_sum_val, Matrix.sum_apply, Matrix.sum_apply]; simp_rw [slN_sum_val, Matrix.sum_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j <;> [ simp [hij]; (simp only [dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) r r = 0; simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) hij) ], add_zero]
    simp_rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, slNHij_val_diag, Fin.ext_iff]
    by_cases hr : r.1 < N - 1
    · rw [Finset.sum_eq_single ⟨r.1, hr⟩ (fun k _ hkr => by simp [show r.1 ≠ k.1 from fun h => hkr (Fin.ext h.symm), show r.1 ≠ N - 1 by omega]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [show r.1 ≠ N - 1 by omega]
    · have hrL : r = ⟨N - 1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp only; omega)
      rw [hrL]; have htr : ∑ i : Fin N, X.val i i = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp X.2
      have hsplit : ∑ i : Fin N, X.val i i = (∑ k : Fin (N - 1), X.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) + X.val ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ ⟨N - 1, by omega⟩)]; congr 1
        exact Finset.sum_bij (fun i hi => ⟨i.1, by have hne : i.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩) (fun _ _ => rfl)
      have hev : ∑ k : Fin (N - 1), X.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ * ((if N - 1 = k.1 then (1 : ℂ) else 0) - if N - 1 = N - 1 then 1 else 0) =
          -∑ k : Fin (N - 1), X.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by simp [show N - 1 ≠ k.1 by omega]
      dsimp only; rw [hev]; linear_combination htr - hsplit
  · rw [Finset.sum_eq_zero fun k _ => by simp [SetLike.val_smul, (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩).2 r c hrc], zero_add]
    rw [Finset.sum_eq_single r (fun i _ hir => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j <;> [ simp [hij]; (simp only [dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) r c = 0; simp [Matrix.single, hir]) ]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single c (fun j _ hjc => by
      by_cases hrj : r = j <;> [ simp [hrj]; (simp only [dif_neg hrj, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val r j * Matrix.single r j (1 : ℂ) r c = 0; simp [Matrix.single, hjc]) ]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [dif_neg hrc, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val r c = X.val r c * Matrix.single r c (1 : ℂ) r c; simp [Matrix.single]

def suNTorusLie (N : ℕ) (θ : Fin (N - 1) → ℝ) : slNCartanLie N :=
  ⟨⟨Matrix.diagonal (fun i => (suNAngle N θ i : ℂ) * Complex.I), LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.diagonal fun i => (suNAngle N θ i : ℂ) * Complex.I) = 0
    rw [Matrix.trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, suNAngle_sum]; simp⟩, fun a b hab => by simp [Matrix.diagonal, hab]⟩

def evalTorus (N : ℕ) (θ : Fin (N - 1) → ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ (slNCartanLie N)) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ (slNCartanLie N))
    { toFun := fun μ => Complex.exp (Multiplicative.toAdd μ (suNTorusLie N θ))
      map_one' := by simp, map_mul' := fun _ _ => by simp [Complex.exp_add] }).toRingHom

lemma evalTorus_single (N : ℕ) (θ : Fin (N - 1) → ℝ) (μ : Module.Dual ℂ (slNCartanLie N)) (r : ℤ) :
    evalTorus N θ (AddMonoidAlgebra.single μ r) = (r : ℂ) * Complex.exp (μ (suNTorusLie N θ)) := by
  change AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ (slNCartanLie N)) _ (AddMonoidAlgebra.single μ r) = _
  rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]; rfl


private def wtOfIdx {N : ℕ} (ks : List ℕ) (α : TensorIdx N ks) : Module.Dual ℂ (slNCartanLie N) where
  toFun H := ∑ r : Fin ks.length, ∑ i ∈ (α r).1, H.1.val i i
  map_add' X Y := by change ∑ r : Fin ks.length, ∑ i ∈ (α r).1, (X.1.val i i + Y.1.val i i) = _; simp [Finset.sum_add_distrib]
  map_smul' c X := by change ∑ r : Fin ks.length, ∑ i ∈ (α r).1, (c * X.1.val i i) = c * _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

private lemma mem_genWeightSpace_ofLp_eq_zero {N : ℕ} {ks : List ℕ} {V : LieSubmodule ℂ (SL N) (TensorSpace N ks)}
    {χ : slNCartanLie N → ℂ} {u : V} (hu : u ∈ genWeightSpace V χ) {α : TensorIdx N ks}
    (hne : ∃ H : slNCartanLie N, wtOfIdx ks α H ≠ χ H) : u.1.ofLp α = 0 := by
  obtain ⟨H, hH⟩ := hne; obtain ⟨k, hk⟩ := (mem_genWeightSpace V χ u).mp hu H
  have hpow : ∀ n : ℕ, (((LieModule.toEnd ℂ (slNCartanLie N) V H - χ H • 1) ^ n) u).1.ofLp α = (wtOfIdx ks α H - χ H) ^ n * u.1.ofLp α := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change (tensorLieMat ks H.1.val *ᵥ (((LieModule.toEnd ℂ (slNCartanLie N) V H - χ H • 1) ^ n) u).1.ofLp) α -
          χ H * (((LieModule.toEnd ℂ (slNCartanLie N) V H - χ H • 1) ^ n) u).1.ofLp α = _
      rw [tensorLieMat_cartan, Matrix.mulVec_diagonal, ih]; change wtOfIdx ks α H * _ - _ = _; rw [pow_succ']; ring
  have h0 := congrArg (fun w : V => w.1.ofLp α) hk; rw [hpow k] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hH))

lemma suNGroupIrrep_torus_on_weightSpace {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (θ : Fin (N - 1) → ℝ)
    (μ : Module.Dual ℂ (slNCartanLie N)) {u : SUNIrrepSpace N lam} (hu : u ∈ genWeightSpace (SUNIrrepSpace N lam) μ) :
    suNGroupIrrep N hN lam hlam (suNTorus N θ) u = Complex.exp (μ (suNTorusLie N θ)) • u := by
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  change (tensorGroupMat (suNFundFactors N lam) (Matrix.diagonal (suNTorusDiag N θ)) *ᵥ u.1.ofLp) α = Complex.exp (μ (suNTorusLie N θ)) * u.1.ofLp α
  rw [tensorGroupMat_diagonal, Matrix.mulVec_diagonal]
  by_cases hμ : wtOfIdx (suNFundFactors N lam) α = μ
  · congr 1; simp_rw [suNTorusDiag_eq, ← Complex.exp_sum]; rw [← hμ]
    congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [suNTorusLie]
  · rw [mem_genWeightSpace_ofLp_eq_zero hu (by by_contra! hall; exact hμ (LinearMap.ext hall)), mul_zero, mul_zero]

private lemma trace_eq_sum_of_eigenvector_basis {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V) (f : V →ₗ[ℂ] V) (ev : ι → ℂ)
    (hf : ∀ p, f (b p) = ev p • b p) : LinearMap.trace ℂ V f = ∑ p, ev p := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hf, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

lemma evalTorus_formalChar_eq_groupChar {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (θ : Fin (N - 1) → ℝ) :
    evalTorus N θ (formalChar (slNCartanLie N) (SUNIrrepSpace N lam)) = groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) := by
  classical
  let V := SUNIrrepSpace N lam; let ks := suNFundFactors N lam
  let S : Finset (Module.Dual ℂ (slNCartanLie N)) := Finset.univ.image (wtOfIdx ks)
  have hbot_of_notMem (χ : slNCartanLie N → ℂ) (hχ : ∀ μ ∈ S, (μ : slNCartanLie N → ℂ) ≠ χ) : genWeightSpace V χ = ⊥ :=
    eq_bot_iff.mpr fun u hu => Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun α =>
      mem_genWeightSpace_ofLp_eq_zero hu (by by_contra! hall; exact hχ (wtOfIdx ks α) (Finset.mem_image_of_mem _ (Finset.mem_univ α)) (funext hall))
  let W : S → Submodule ℂ V := fun μ => (genWeightSpace V μ.1).toSubmodule
  have hind : iSupIndep W := fun μ => Submodule.disjoint_def.mpr fun x hx hy => by
    have h1 := LieModule.iSupIndep_genWeightSpace ℂ (slNCartanLie N) V (μ.1 : slNCartanLie N → ℂ)
    have hle : (⨆ (ν : S) (_ : ν ≠ μ), W ν) ≤ (⨆ (χ : slNCartanLie N → ℂ) (_ : χ ≠ (μ.1 : slNCartanLie N → ℂ)), genWeightSpace V χ).toSubmodule := by
      rw [LieSubmodule.iSup_toSubmodule]; refine iSup₂_le fun ν hν => le_iSup_of_le (ν.1 : slNCartanLie N → ℂ) ?_
      rw [LieSubmodule.iSup_toSubmodule]; exact le_iSup_of_le (fun h => hν (Subtype.ext (DFunLike.coe_injective h))) le_rfl
    exact show x ∈ (⊥ : LieSubmodule ℂ (slNCartanLie N) V) from (disjoint_iff.mp h1).le ⟨hx, hle hy⟩
  have htop : ⨆ μ : S, W μ = ⊤ := by
    have htopL := LieModule.iSup_genWeightSpace_eq_top ℂ (slNCartanLie N) V
    rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := ℂ) (L := slNCartanLie N), ← htopL, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ => ?_
    by_cases hχ : ∃ μ ∈ S, (μ : slNCartanLie N → ℂ) = χ
    · obtain ⟨μ, hμS, rfl⟩ := hχ; exact le_iSup W ⟨μ, hμS⟩
    · push Not at hχ; rw [hbot_of_notMem χ hχ, LieSubmodule.bot_toSubmodule]; exact bot_le
  let b_fun : (Σ μ : S, Fin (Module.finrank ℂ (W μ))) → V := fun p => (Module.finBasis ℂ (W p.1) p.2 : V)
  have hli : LinearIndependent ℂ b_fun := by
    rw [Fintype.linearIndependent_iff]; intro g hg p
    have hsum_zero : ∑ μ : S, (∑ i : Fin (Module.finrank ℂ (W μ)), g ⟨μ, i⟩ • (Module.finBasis ℂ (W μ) i : V)) = 0 := by
      rwa [Fintype.sum_sigma] at hg
    have hmem_W (μ : S) : (∑ i : Fin (Module.finrank ℂ (W μ)), g ⟨μ, i⟩ • (Module.finBasis ℂ (W μ) i : V)) ∈ W μ :=
      Submodule.sum_mem (W μ) fun i _ => (W μ).smul_mem _ (Module.finBasis ℂ (W μ) i).2
    have hzero_μ : ∑ i : Fin (Module.finrank ℂ (W p.1)), g ⟨p.1, i⟩ • (Module.finBasis ℂ (W p.1) i : V) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1)] at hsum_zero
      have heq_neg : ∑ i : Fin (Module.finrank ℂ (W p.1)), g ⟨p.1, i⟩ • (Module.finBasis ℂ (W p.1) i : V) =
          -(∑ μ ∈ Finset.univ.erase p.1, ∑ i : Fin (Module.finrank ℂ (W μ)), g ⟨μ, i⟩ • (Module.finBasis ℂ (W μ) i : V)) :=
        eq_neg_of_add_eq_zero_left hsum_zero
      have hmem_rest : -(∑ μ ∈ Finset.univ.erase p.1, ∑ i : Fin (Module.finrank ℂ (W μ)), g ⟨μ, i⟩ • (Module.finBasis ℂ (W μ) i : V)) ∈
          ⨆ (ν : S) (_ : ν ≠ p.1), W ν :=
        Submodule.neg_mem _ (Submodule.sum_mem _ fun μ hμ =>
          Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hμ).1 (hmem_W μ)))
      exact Submodule.disjoint_def.mp (hind p.1) _ (hmem_W p.1) (heq_neg.symm ▸ hmem_rest)
    have hzero_sub : ∑ i : Fin (Module.finrank ℂ (W p.1)), g ⟨p.1, i⟩ • Module.finBasis ℂ (W p.1) i = 0 :=
      Subtype.ext (by simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using hzero_μ)
    exact Fintype.linearIndependent_iff.mp (Module.finBasis ℂ (W p.1)).linearIndependent (fun i => g ⟨p.1, i⟩) hzero_sub p.2
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b_fun) := by
    rw [← htop]; refine iSup_le fun μ x hx => ?_
    have hrep := ((Module.finBasis ℂ (W μ)).sum_repr ⟨x, hx⟩).symm
    have hval : x = ∑ i : Fin (Module.finrank ℂ (W μ)), (Module.finBasis ℂ (W μ)).repr ⟨x, hx⟩ i • b_fun ⟨μ, i⟩ := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hrep
    rw [hval]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
  let b : Basis (Σ μ : S, Fin (Module.finrank ℂ (W μ))) ℂ V := Basis.mk hli hsp
  have hb_eig (p : Σ μ : S, Fin (Module.finrank ℂ (W μ))) :
      suNGroupIrrep N hN lam hlam (suNTorus N θ) (b p) = Complex.exp (p.1.1 (suNTorusLie N θ)) • b p := by
    rw [Basis.coe_mk]
    exact suNGroupIrrep_torus_on_weightSpace hN hlam θ p.1.1 (Module.finBasis ℂ (W p.1) p.2).2
  have htr : groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) =
      ∑ μ ∈ S, (Module.finrank ℂ (genWeightSpace V μ) : ℂ) * Complex.exp (μ (suNTorusLie N θ)) := by
    rw [groupChar, trace_eq_sum_of_eigenvector_basis b _ _ hb_eig]
    simp_rw [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_coe_sort S fun μ => (Module.finrank ℂ (genWeightSpace V μ) : ℂ) * Complex.exp (μ (suNTorusLie N θ))
  rw [htr]
  have hsupp : (formalChar (slNCartanLie N) V).coeff.support ⊆ S := fun μ hμ => by
    by_contra hnot
    have hbot : genWeightSpace V μ = ⊥ := hbot_of_notMem μ fun ν hν h => hnot (DFunLike.coe_injective h ▸ hν)
    exact Finsupp.mem_support_iff.mp hμ (by rw [formalChar_apply, show Module.finrank ℂ (genWeightSpace V μ) = 0 from by
      change Module.finrank ℂ (genWeightSpace V μ).toSubmodule = 0; rw [hbot, LieSubmodule.bot_toSubmodule]; exact Submodule.finrank_eq_zero.mpr rfl]; rfl)
  rw [show formalChar (slNCartanLie N) V = ∑ μ ∈ S, AddMonoidAlgebra.single μ ((formalChar (slNCartanLie N) V).coeff μ) from by
    ext μ; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hμ : μ ∈ S
    · rw [Finset.sum_eq_single μ (fun ν _ hν => if_neg hν) (fun h => absurd hμ h), if_pos rfl]
    · rw [Finset.sum_eq_zero fun ν hν => if_neg (fun heq : ν = μ => hμ (heq ▸ hν))]; exact Finsupp.notMem_support_iff.mp fun hs => hμ (hsupp hs)]
  rw [map_sum]; exact Finset.sum_congr rfl fun μ _ => by rw [evalTorus_single, formalChar_apply, Int.cast_natCast]


end
end EverythingIsALie.CompactLie