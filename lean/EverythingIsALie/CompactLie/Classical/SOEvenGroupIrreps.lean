/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenWittGivens
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# All-Rank Continuous Irreducible `CompactSO (2 * k)` Group Representations (`k ≥ 2`)

Establishes uniformly for every `k ≥ 2` and every dominant `SO(2k)` weight `lam : Fin k → ℤ`
(`lam 0 ≥ ⋯ ≥ lam (k - 2) ≥ |lam (k - 1)|`):
1. `NormedSpace.exp` invariance `soEven_preserves_lieSubmodule`: every `O ∈ CompactSO (2 * k)`
   preserves every `SOEvenC k`-submodule of `TensorSpace (2 * k) ks`.
2. Exterior-tensor realization of every dominant `SO(2k)` highest weight (both `lam (k - 1) ≥ 0`
   and `lam (k - 1) < 0` inside `⨂ Λ^{k_r} ℂ^{2k}`), irreducibility `soEvenIrrepSpace_isIrreducible`,
   and continuous group representations `soEvenGroupIrrep`, `continuous_soEvenGroupIrrep_clm`, and
   `continuous_soEvenGroupIrrep_char`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.SUNExteriorAndSymRepBridge EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

noncomputable section

local instance soEvenRoot_decEq_irrep (k : ℕ) : DecidableEq (soEvenCartanLie k).root := Classical.decEq _
private abbrev single2k {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℂ := Pi.single (M := fun _ => ℂ) i (1 : ℂ)

/-! ### 1. Exponential Invariance of `SOEvenC k`-Submodules Under `CompactSO (2 * k)` -/

/-- Any smooth 1-parameter subgroup `γ : ℝ → CompactSO (2 * k)` with Witt tangent `X : SOEvenC k`
preserves every `SOEvenC k`-submodule `V` of `TensorSpace (2 * k) ks`. -/
lemma soEven_tensorGroupAct_mem_of_oneParam {k : ℕ} {ks : List ℕ} {γ : ℝ → CompactSO (2 * k)} {X : SOEvenC k}
    (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => (soEvenToSU k (γ t)).1 i j) ((soEvenToSL k X).1 i j) 0)
    (V : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks)) (t : ℝ) {v : TensorSpace (2 * k) ks} (hv : v ∈ V) :
    soEvenTensorGroupAct ks (γ t) v ∈ V := by
  let toCLM : (TensorIdx (2 * k) ks → TensorIdx (2 * k) ks → ℂ) →ₗ[ℂ] (TensorSpace (2 * k) ks →L[ℂ] TensorSpace (2 * k) ks) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  let P : ℝ → (TensorSpace (2 * k) ks →L[ℂ] TensorSpace (2 * k) ks) := fun u => toCLM (tensorGroupMat ks (soEvenToSU k (γ u)).1)
  let A : TensorSpace (2 * k) ks →L[ℂ] TensorSpace (2 * k) ks := toCLM (tensorLieMat ks (soEvenToSL k X).1)
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => by change soEvenTensorGroupAct ks (γ 0) w = w; rw [h0, soEvenTensorGroupAct_one]; rfl
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => by
    change soEvenTensorGroupAct ks (γ (s + u)) w = soEvenTensorGroupAct ks (γ s) (soEvenTensorGroupAct ks (γ u) w); rw [hadd s u, soEvenTensorGroupAct_mul]; rfl
  have hPderiv0 : HasDerivAt P A 0 := (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hasDerivAt_tensorGroupMat ks (by rw [h0, map_one]; rfl) hderiv α β)
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * A)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-A) 0 := by
      have h0' : HasDerivAt P A (-(0 : ℝ)) := by rw [neg_zero]; exact hPderiv0
      exact (h0'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ A)
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-A)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hneg0.const_mul (P (-s))
    have hshift := (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    have hfeq : ((fun h : ℝ => P (-s) * P (-h)) ∘ fun x => x - s) = fun u => P (-u) :=
      funext fun u => by dsimp only [Function.comp_apply]; rw [← hPadd, show -s + -(u - s) = -u by ring]
    rw [hfeq] at hshift
    exact hshift.congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  let F : ℝ → (TensorSpace (2 * k) ks →L[ℂ] TensorSpace (2 * k) ks) := fun u => P (-u) * NormedSpace.exp (u • A)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' A s)).congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  have hPeq : P t = NormedSpace.exp (t • A) := by
    have hFconst : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0
    have hF0 : F 0 = 1 := by dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
    have h1 : P t * F t = P t * 1 := by rw [hFconst, hF0]
    simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1; exact h1.symm
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v ∈ V := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ']; change (t • A) (((t • A) ^ n) v) ∈ V; rw [smul_apply]
                   exact (show (t : ℝ) • A (((t • A) ^ n) v) = (t : ℂ) • A (((t • A) ^ n) v) from rfl) ▸ V.smul_mem (t : ℂ) (V.lie_mem (x := X) ih)
  have htend : Filter.Tendsto (fun s : Finset ℕ => (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v) Filter.atTop (nhds (P t v)) := by
    rw [hPeq]; exact ((ContinuousLinearMap.apply ℂ (TensorSpace (2 * k) ks) v).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  exact V.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto htend (Filter.Eventually.of_forall fun s => by
    have hsum_apply : (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • A) ^ n) v := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl
    rw [hsum_apply]; exact Submodule.sum_mem V.toSubmodule fun n _ => V.smul_mem _ (hpow n))

/-- Every `O ∈ CompactSO (2 * k)` preserves every `SOEvenC k`-submodule of `TensorSpace (2 * k) ks`. -/
theorem soEven_preserves_lieSubmodule {k : ℕ} {ks : List ℕ}
    (V : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks)) (O : CompactSO (2 * k))
    {v : TensorSpace (2 * k) ks} (hv : v ∈ V) : soEvenTensorGroupAct ks O v ∈ V := by
  let Stab : Subgroup (CompactSO (2 * k)) :=
    { carrier := {g | (∀ w ∈ V, soEvenTensorGroupAct ks g w ∈ V) ∧ (∀ w ∈ V, soEvenTensorGroupAct ks g⁻¹ w ∈ V)}
      one_mem' := ⟨fun w hw => by simpa [soEvenTensorGroupAct_one] using hw, fun w hw => by simpa [soEvenTensorGroupAct_one] using hw⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ => ⟨fun w hw => by rw [soEvenTensorGroupAct_mul]; exact h₁.1 _ (h₂.1 w hw), fun w hw => by rw [mul_inv_rev, soEvenTensorGroupAct_mul]; exact h₂.2 _ (h₁.2 w hw)⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩ }
  have hrot (a b : Fin (2 * k)) (hab : a ≠ b) (t : ℝ) : soEvenRot a b hab t ∈ Stab := by
    let X := soEvenSkewToC (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ)) (by ext x y; simp [Matrix.single, and_comm])
    have hpos (s : ℝ) : ∀ w ∈ V, soEvenTensorGroupAct ks (soEvenRot a b hab s) w ∈ V := fun w hw =>
      soEven_tensorGroupAct_mem_of_oneParam (γ := soEvenRot a b hab) (X := X) (soEvenRot_zero a b hab) (soEvenRot_add a b hab) (hasDerivAt_soEvenToSU_rot a b hab) V s hw
    refine ⟨hpos t, ?_⟩
    rw [show (soEvenRot a b hab t)⁻¹ = soEvenRot a b hab (-t) from (eq_inv_of_mul_eq_one_left (by rw [← soEvenRot_add a b hab (-t) t, neg_add_cancel, soEvenRot_zero])).symm]
    exact hpos (-t)
  have hle : Subgroup.closure {g : CompactSO (2 * k) | ∃ (a b : Fin (2 * k)) (hab : a ≠ b) (t : ℝ), g = soEvenRot a b hab t} ≤ Stab :=
    (Subgroup.closure_le Stab).mpr fun g ⟨a, b, hab, t, hg⟩ => hg ▸ hrot a b hab t
  rw [soEven_generated_by_oneParam (2 * k)] at hle; exact (hle (Subgroup.mem_top O)).1 v hv

/-! ### 2. Dominant `SO(2k)` Highest-Weight Irreps and Continuous Group Representations -/

/-- Dominant `SO(2k)` (`D_k`) weight predicate `lam 0 ≥ ⋯ ≥ lam (k - 2) ≥ |lam (k - 1)|`. -/
def IsSOEvenDom (k : ℕ) (lam : Fin k → ℤ) : Prop := ∀ i j : Fin k, i < j → |lam j| ≤ lam i
def soEvenAbsLam (k : ℕ) (lam : Fin k → ℤ) (i : Fin k) : ℕ := (|lam i|).toNat

/-- Exterior-power factor degrees realizing any dominant `SO(2k)` weight `lam : Fin k → ℤ`. -/
def soEvenFundFactors (k : ℕ) (lam : Fin k → ℤ) : List ℕ :=
  ((List.finRange (k - 1)).flatMap fun j =>
    List.replicate (soEvenAbsLam k lam ⟨j.1, by omega⟩ - soEvenAbsLam k lam ⟨j.1 + 1, by omega⟩) (j.1 + 1)) ++
  (if hk : 0 < k then List.replicate (soEvenAbsLam k lam ⟨k - 1, by omega⟩) k else [])

private lemma soEvenFundFactors_le {k : ℕ} (lam : Fin k → ℤ) (r : Fin (soEvenFundFactors k lam).length) :
    (soEvenFundFactors k lam).get r ≤ k := by
  set d := (soEvenFundFactors k lam).get r
  have hmem : d ∈ soEvenFundFactors k lam := List.get_mem _ _
  unfold soEvenFundFactors at hmem; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hmem
  rcases hmem with ⟨j, _, hj⟩ | h2; · omega
  · split_ifs at h2 with hk; · exact le_of_eq (List.mem_replicate.mp h2).2
    · simp at h2

/-- Top subset `{0, …, d - 1}` (or `{0, …, k - 2, 2k - 1}` for negative-chirality `d = k`) in `Fin (2 * k)`. -/
def soEvenTopSubset (k : ℕ) (lam : Fin k → ℤ) (d : ℕ) (hd : d ≤ k) : FinsetK (2 * k) d :=
  if hneg : d = k ∧ ∃ hk : 0 < k, lam ⟨k - 1, by omega⟩ < 0 then
    ⟨Finset.univ.filter fun x : Fin (2 * k) => x.1 < k - 1 ∨ x.1 = 2 * k - 1, by
      have hk := hneg.2.choose
      have hbij : (Finset.univ.filter fun x : Fin (2 * k) => x.1 < k - 1 ∨ x.1 = 2 * k - 1).card = (Finset.univ : Finset (Fin d)).card :=
        Finset.card_bij (fun x hx => if hlt : x.1 < k - 1 then ⟨x.1, by omega⟩ else ⟨k - 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy heq => by
            have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
            split_ifs at heq with h1 h2 <;> [ exact Fin.ext (Fin.mk.inj heq); (exfalso; have := Fin.mk.inj heq; omega); (exfalso; have := Fin.mk.inj heq; omega); exact Fin.ext (by omega) ])
          (fun y _ => by
            by_cases hy : y.1 < k - 1
            · exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hy⟩, by simp [hy]⟩
            · exact ⟨⟨2 * k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, by dsimp; rw [dif_neg (by omega)]; exact Fin.ext (by dsimp; omega)⟩)
      simpa using hbij⟩
  else
    ⟨Finset.univ.filter fun x : Fin (2 * k) => x.1 < d, by
      have hbij : (Finset.univ.filter fun x : Fin (2 * k) => x.1 < d).card = (Finset.univ : Finset (Fin d)).card :=
        Finset.card_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)) (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
      simpa using hbij⟩

def soEvenTopIdx (k : ℕ) (lam : Fin k → ℤ) : TensorIdx (2 * k) (soEvenFundFactors k lam) :=
  fun r => soEvenTopSubset k lam ((soEvenFundFactors k lam).get r) (soEvenFundFactors_le lam r)

def soEvenHWVec (k : ℕ) (lam : Fin k → ℤ) : TensorSpace (2 * k) (soEvenFundFactors k lam) :=
  EuclideanSpace.single (soEvenTopIdx k lam) (1 : ℂ)

/-- Any elementary matrix `E_{ab}` (`a ≠ b`) kills basis wedge `T` whenever `b ∉ T` or `a ∈ T`. -/
private lemma soEven_extLieMat_single_eq_zero {N d : ℕ} {a b : Fin N} (hab : a ≠ b)
    (T : FinsetK N d) (h : b ∉ T.1 ∨ a ∈ T.1) (S : FinsetK N d) :
    extLieMat N d (Matrix.single a b (1 : ℂ)) S T = 0 := by
  change ∑ r : Fin d, (extEquiv N d).symm (single2k T)
    (Function.update (fun c => single2k (S.1.orderEmbOfFin S.2 c)) r (Matrix.toLin' (Matrix.single a b (1 : ℂ))ᵀ (single2k (S.1.orderEmbOfFin S.2 r)))) = 0
  refine Finset.sum_eq_zero fun r _ => ?_
  have hsym : ∀ v : Fin d → Fin N → ℂ, (extEquiv N d).symm (single2k T) v = Matrix.det (fun p q : Fin d => v p (T.1.orderEmbOfFin T.2 q)) := fun v => by
    change (∑ U : FinsetK N d, single2k T U • ((Matrix.detRowAlternating (R := ℂ) (n := Fin d)).compLinearMap
      { toFun := fun w q => w (U.1.orderEmbOfFin U.2 q), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })) v = _
    rw [Finset.sum_eq_single T (fun _ _ hne => by simp [single2k, Pi.single_eq_of_ne hne]) (fun h0 => absurd (Finset.mem_univ _) h0),
      show single2k T T = 1 from Pi.single_eq_same (M := fun _ => ℂ) T (1 : ℂ), one_smul]; rfl
  rw [hsym]
  have hcol : Matrix.toLin' (Matrix.single a b (1 : ℂ))ᵀ (single2k (S.1.orderEmbOfFin S.2 r)) =
      if S.1.orderEmbOfFin S.2 r = a then single2k b else 0 := by
    ext x; change ((Matrix.single a b (1 : ℂ))ᵀ *ᵥ single2k (S.1.orderEmbOfFin S.2 r)) x = _
    simp only [single2k, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.single, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hra : S.1.orderEmbOfFin S.2 r = a <;> by_cases hxb : x = b <;> [ (subst hra; subst hxb; simp); (subst hra; simp [hxb, Ne.symm hxb]); (subst hxb; simp [hra, Ne.symm hra]); simp [hra, Ne.symm hra, Ne.symm hxb] ]
  rw [hcol]; by_cases hra : S.1.orderEmbOfFin S.2 r = a
  · rw [if_pos hra]; rcases h with hb | ha
    · exact Matrix.det_eq_zero_of_row_eq_zero r fun c => by simp [single2k, Function.update_self, show T.1.orderEmbOfFin T.2 c ≠ b from fun heq => hb (heq ▸ Finset.orderEmbOfFin_mem T.1 T.2 c)]
    · obtain ⟨c, hc⟩ : ∃ c : Fin d, T.1.orderEmbOfFin T.2 c = a := by rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact ha
      refine Matrix.det_eq_zero_of_column_eq_zero c fun row => ?_; rw [hc]
      by_cases hrow : row = r <;> [ (subst hrow; simp [single2k, Function.update_self, hab]);
        simp [single2k, Function.update_of_ne hrow, show a ≠ S.1.orderEmbOfFin S.2 row from fun heq => hrow ((S.1.orderEmbOfFin S.2).injective (heq.symm.trans hra.symm))] ]
  · rw [if_neg hra]; exact Matrix.det_eq_zero_of_row_eq_zero r fun _ => by simp [Function.update_self]

private lemma soEvenFundFactors_count {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℤ} (hlam : IsSOEvenDom k lam) (i : Fin k) :
    (Finset.univ.filter fun r : Fin (soEvenFundFactors k lam).length => i.1 < (soEvenFundFactors k lam).get r).card = soEvenAbsLam k lam i := by
  have hanti : Antitone (soEvenAbsLam k lam) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    · have hle := hlam a b hlt; have ha0 : 0 ≤ lam a := le_trans (abs_nonneg _) hle
      unfold soEvenAbsLam; rw [abs_of_nonneg ha0]; exact Int.toNat_le_toNat hle
  have hcount : ∀ l : List ℕ, (Finset.univ.filter fun r : Fin l.length => i.1 < l.get r).card = (l.filter (fun d => decide (i.1 < d))).length := fun l => by
    induction l with | nil => simp | cons a t ih =>
      rw [List.filter_cons]; have hcard := Fin.card_filter_univ_succ (p := fun r : Fin (a :: t).length => i.1 < (a :: t).get r)
      dsimp only [List.length_cons, List.get_eq_getElem] at hcard ⊢
      have ih' : (Finset.univ.filter fun r : Fin t.length => i.1 < t[r.1]).card = (t.filter (fun d => decide (i.1 < d))).length := ih
      by_cases hia : i.1 < a <;> simp [hia, hcard, ih', Nat.add_comm]
  rw [hcount]; unfold soEvenFundFactors; rw [List.filter_append, List.length_append, List.filter_flatMap, dif_pos (by omega : 0 < k), List.filter_replicate, if_pos (decide_eq_true i.isLt), List.length_replicate]
  have hlen : ∀ l : List (Fin (k - 1)), (l.flatMap fun j => (List.replicate (soEvenAbsLam k lam ⟨j.1, by omega⟩ - soEvenAbsLam k lam ⟨j.1 + 1, by omega⟩) (j.1 + 1)).filter (fun d => decide (i.1 < d))).length =
      (l.map fun j => if i.1 ≤ j.1 then soEvenAbsLam k lam ⟨j.1, by omega⟩ - soEvenAbsLam k lam ⟨j.1 + 1, by omega⟩ else 0).sum := fun l => by
    induction l with | nil => simp | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih, List.filter_replicate]
      by_cases hia : i.1 ≤ a.1 <;> simp [hia, show i.1 < a.1 + 1 ↔ i.1 ≤ a.1 by omega]
  rw [hlen, ← Fin.sum_univ_def, ← Finset.sum_filter]
  have htel : ∀ d m : ℕ, (hm : m + d = k - 1) → ∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) => m ≤ j.1),
      (soEvenAbsLam k lam ⟨j.1, by omega⟩ - soEvenAbsLam k lam ⟨j.1 + 1, by omega⟩) = soEvenAbsLam k lam ⟨m, by omega⟩ - soEvenAbsLam k lam ⟨k - 1, by omega⟩ := fun d => by
    induction d with
    | zero =>
      intro m hm; have hm' : m = k - 1 := by omega
      subst hm'; rw [Nat.sub_self]; exact Finset.sum_eq_zero fun j hj => by have := (Finset.mem_filter.mp hj).2; omega
    | succ d ih =>
      intro m hm; let jm : Fin (k - 1) := ⟨m, by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin (k - 1) => m ≤ j.1) = insert jm (Finset.univ.filter (fun j : Fin (k - 1) => m + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]; omega
      rw [hsplit, Finset.sum_insert (by simp [jm]), ih (m + 1) (by omega)]
      have h1 := hanti (show (⟨m, by omega⟩ : Fin k) ≤ ⟨m + 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have h2 := hanti (show (⟨m + 1, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      dsimp only [jm]; omega
  by_cases hi : i.1 < k - 1
  · rw [htel (k - 1 - i.1) i.1 (by omega), show (⟨i.1, by omega⟩ : Fin k) = i from Fin.ext rfl]
    have hle := hanti (show i ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)); omega
  · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega)]
    rw [Finset.sum_eq_zero fun j hj => by have := (Finset.mem_filter.mp hj).2; dsimp at this; omega, zero_add]

private lemma soEvenHWVec_isHighestWeightVector {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    {lam : Fin k → ℤ} (hlam : IsSOEvenDom k lam) :
    IsHighestWeightVector (soEvenPosBase k hk) (soEvenHWVec k lam) (soEvenWtFun fun i => (lam i : ℂ)) := by
  rw [isHighestWeightVector_iff_simple]; refine ⟨?_, ?_, ?_⟩
  · intro h0; have := congrArg (fun v : TensorSpace (2 * k) (soEvenFundFactors k lam) => v.ofLp (soEvenTopIdx k lam)) h0; simp [soEvenHWVec] at this
  · intro H; apply WithLp.ofLp_injective; ext α
    let Hsl : slNCartanLie (2 * k) := ⟨soEvenToSL k H.1, fun a b hab => by
      change H.1.val ((soEvenIdxEquiv k).symm a) ((soEvenIdxEquiv k).symm b) = 0; exact H.2 _ _ ((soEvenIdxEquiv k).symm.injective.ne hab)⟩
    change (tensorLieMat (soEvenFundFactors k lam) Hsl.1.val *ᵥ (soEvenHWVec k lam).ofLp) α = soEvenWtFun (fun i => (lam i : ℂ)) H * (soEvenHWVec k lam).ofLp α
    rw [tensorLieMat_cartan, Matrix.mulVec_diagonal]
    by_cases hα : α = soEvenTopIdx k lam
    · subst hα; simp only [soEvenHWVec, PiLp.single_apply, ↓reduceIte, mul_one, soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk]
      have hfac (r : Fin (soEvenFundFactors k lam).length) :
          ∑ x ∈ (soEvenTopIdx k lam r).1, Hsl.1.val x x =
            ∑ i : Fin k, (if i.1 < (soEvenFundFactors k lam).get r then
              (if i.1 = k - 1 ∧ lam ⟨k - 1, by omega⟩ < 0 then (-1 : ℂ) else 1) * H.1.val (Sum.inl i) (Sum.inl i) else 0) := by
        let d := (soEvenFundFactors k lam).get r; have hd := soEvenFundFactors_le lam r
        have hdiag_lt (x : Fin (2 * k)) (hx : x.1 < k) : Hsl.1.val x x = H.1.val (Sum.inl ⟨x.1, hx⟩) (Sum.inl ⟨x.1, hx⟩) := by
          change H.1.val ((soEvenIdxEquiv k).symm x) ((soEvenIdxEquiv k).symm x) = _; simp [soEvenIdxEquiv, hx]
        have hdiag_last : Hsl.1.val ⟨2 * k - 1, by omega⟩ ⟨2 * k - 1, by omega⟩ = -H.1.val (Sum.inl ⟨k - 1, by omega⟩) (Sum.inl ⟨k - 1, by omega⟩) := by
          change H.1.val ((soEvenIdxEquiv k).symm ⟨2 * k - 1, by omega⟩) ((soEvenIdxEquiv k).symm ⟨2 * k - 1, by omega⟩) = _
          simp only [soEvenIdxEquiv, Equiv.coe_fn_symm_mk, show ¬(2 * k - 1 < k) by omega, ↓reduceDIte]
          rw [(soEven_entry_relations H.1).1, show (⟨2 * k - 1 - k, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        unfold soEvenTopIdx soEvenTopSubset; by_cases hneg : d = k ∧ ∃ h0 : 0 < k, lam ⟨k - 1, by omega⟩ < 0
        · rw [dif_pos hneg]; dsimp only
          have hlamN : lam ⟨k - 1, by omega⟩ < 0 := hneg.2.choose_spec
          refine Finset.sum_bij (fun x hx => if hlt : x.1 < k - 1 then ⟨x.1, by omega⟩ else ⟨k - 1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy heq => by
              have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
              split_ifs at heq with h1 h2 <;> [ exact Fin.ext (Fin.mk.inj heq); (exfalso; have := Fin.mk.inj heq; omega); (exfalso; have := Fin.mk.inj heq; omega); exact Fin.ext (by omega) ])
            (fun i _ => by
              by_cases hi : i.1 < k - 1
              · exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩, by simp [hi]⟩
              · exact ⟨⟨2 * k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, by dsimp; rw [dif_neg (by omega)]; exact Fin.ext (by have := i.isLt; dsimp; omega)⟩)
            (fun x hx => by
              have hx' := (Finset.mem_filter.mp hx).2; by_cases hlt : x.1 < k - 1
              · rw [dif_pos hlt, hdiag_lt x (by omega), if_pos (by dsimp only [d] at hneg; rw [hneg.1]; dsimp; omega), if_neg (by dsimp; omega), one_mul]
              · have hxL : x = ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [dif_neg hlt, hxL, hdiag_last, if_pos (by dsimp only [d] at hneg; rw [hneg.1]; dsimp; omega), if_pos ⟨rfl, hlamN⟩]; ring)
        · rw [dif_neg hneg]; dsimp only
          rw [← Finset.sum_filter (p := fun i : Fin k => i.1 < d)]
          refine Finset.sum_bij (fun x hx => ⟨x.1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hd⟩)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
            (fun i hi => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
            (fun x hx => by
              have hxd := (Finset.mem_filter.mp hx).2
              have hnot : ¬(x.1 = k - 1 ∧ lam ⟨k - 1, by omega⟩ < 0) := fun ⟨hx1, hl⟩ => hneg ⟨by omega, ⟨by omega, hl⟩⟩
              rw [hdiag_lt x (by omega), if_neg hnot, one_mul])
      simp_rw [hfac]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, soEvenFundFactors_count hk hlam i, ← mul_assoc]; congr 1
      by_cases hneg : i.1 = k - 1 ∧ lam ⟨k - 1, by omega⟩ < 0
      · rw [if_pos hneg, show i = ⟨k - 1, by omega⟩ from Fin.ext hneg.1]
        have hto : ((soEvenAbsLam k lam ⟨k - 1, by omega⟩ : ℕ) : ℂ) = (-lam ⟨k - 1, by omega⟩ : ℂ) := by
          unfold soEvenAbsLam; rw [abs_of_neg hneg.2]; exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_lt hneg.2))
        rw [hto]; ring
      · rw [if_neg hneg, mul_one]; have hi0 : 0 ≤ lam i := by
          by_cases hil : i.1 = k - 1
          · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext hil]; by_contra hlt; push Not at hlt; exact hneg ⟨hil, hlt⟩
          · exact le_trans (abs_nonneg _) (hlam i ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by have := i.isLt; dsimp; omega)))
        unfold soEvenAbsLam; rw [abs_of_nonneg hi0]; exact_mod_cast Int.toNat_of_nonneg hi0
    · simp [soEvenHWVec, hα]
  · intro α hα x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα
    have hkill (a b : Fin (2 * k)) (hab : a ≠ b) (hcond : ∀ r : Fin (soEvenFundFactors k lam).length, b ∉ (soEvenTopIdx k lam r).1 ∨ a ∈ (soEvenTopIdx k lam r).1) :
        ⁅SpecialLinear.single a b hab (1 : ℂ), soEvenHWVec k lam⁆ = 0 := by
      apply WithLp.ofLp_injective; ext α'
      change (tensorLieMat (soEvenFundFactors k lam) (Matrix.single a b (1 : ℂ)) *ᵥ (soEvenHWVec k lam).ofLp) α' = 0
      simp only [Matrix.mulVec, dotProduct, soEvenHWVec, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorLieMat]
      exact Finset.sum_eq_zero fun r _ => by rw [soEven_extLieMat_single_eq_zero hab (soEvenTopIdx k lam r) (hcond r), zero_mul]
    have h1D (e : SOEvenC k) (he_mem : e ∈ rootSpace (soEvenCartanLie k) (soEvenSimpleRoot k hk j).1) (he_ne : e ≠ 0) (he_kill : ⁅e, soEvenHWVec k lam⁆ = 0) :
        ⁅x, soEvenHWVec k lam⁆ = 0 := by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he_mem⟩ : rootSpace (soEvenCartanLie k) (soEvenSimpleRoot k hk j).1) (by simpa using he_ne)).mp
        (LieAlgebra.IsKilling.finrank_rootSpace_eq_one (soEvenSimpleRoot k hk j).1 (LieSubalgebra.isNonZero_coe_root _)) ⟨x, hx⟩
      rw [show x = c • e by simpa using (congrArg Subtype.val hc).symm, smul_lie, he_kill, smul_zero]
    by_cases hj : j.1 + 1 < k
    · let j' : Fin k := ⟨j.1 + 1, hj⟩; let a1 := soEvenIdxEquiv k (Sum.inl j); let b1 := soEvenIdxEquiv k (Sum.inl j')
      let a2 := soEvenIdxEquiv k (Sum.inr j'); let b2 := soEvenIdxEquiv k (Sum.inr j)
      have hne1 : a1 ≠ b1 := by simp [a1, b1, soEvenIdxEquiv, j', Fin.ext_iff]
      have hne2 : a2 ≠ b2 := by simp [a2, b2, soEvenIdxEquiv, j', Fin.ext_iff]
      refine h1D (soEvenE j j') (by rw [soEvenSimpleRoot, dif_pos hj]; exact soEven_mem_rootSpace fun H => soEven_cartan_bracket_E H j j')
        (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl j) (Sum.inl j')) h0; simp [soEvenE, Matrix.single] at this) ?_
      have hE_eq : soEvenToSL k (soEvenE j j') = SpecialLinear.single a1 b1 hne1 (1 : ℂ) - SpecialLinear.single a2 b2 hne2 (1 : ℂ) := by
        apply Subtype.ext; ext p q
        change (soEvenE j j').val ((soEvenIdxEquiv k).symm p) ((soEvenIdxEquiv k).symm q) = Matrix.single a1 b1 (1 : ℂ) p q - Matrix.single a2 b2 (1 : ℂ) p q
        rcases hsp : (soEvenIdxEquiv k).symm p with ip | ip <;> rcases hsq : (soEvenIdxEquiv k).symm q with iq | iq
        · have hp : p = soEvenIdxEquiv k (Sum.inl ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inl iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp [soEvenE, a1, b1, a2, b2, Matrix.single]
        · have hp : p = soEvenIdxEquiv k (Sum.inl ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inr iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp [soEvenE, a1, b1, a2, b2, Matrix.single]
        · have hp : p = soEvenIdxEquiv k (Sum.inr ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inl iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp [soEvenE, a1, b1, a2, b2, Matrix.single]
        · have hp : p = soEvenIdxEquiv k (Sum.inr ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inr iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp [soEvenE, a1, b1, a2, b2, Matrix.single]; congr 1; exact propext and_comm
      change ⁅soEvenToSL k (soEvenE j j'), soEvenHWVec k lam⁆ = 0; rw [hE_eq, sub_lie, hkill a1 b1 hne1, hkill a2 b2 hne2, sub_zero]
      · intro r; left; have hle := soEvenFundFactors_le lam r; rw [List.get_eq_getElem] at hle
        unfold soEvenTopIdx soEvenTopSubset; split_ifs <;> simp [b2, soEvenIdxEquiv] <;> omega
      · intro r; have hle := soEvenFundFactors_le lam r; rw [List.get_eq_getElem] at hle
        unfold soEvenTopIdx soEvenTopSubset; split_ifs with hneg
        · by_cases hlt : j.1 + 1 < k - 1; · right; simp [a1, soEvenIdxEquiv]; omega
          · left; simp [b1, soEvenIdxEquiv, j']; omega
        · by_cases hlt : j.1 + 1 < (soEvenFundFactors k lam)[r.1]; · right; simp [a1, soEvenIdxEquiv]; omega
          · left; simp [b1, soEvenIdxEquiv, j']; omega
    · let i2 : Fin k := ⟨k - 2, by omega⟩; let i1 : Fin k := ⟨k - 1, by omega⟩
      let a1 := soEvenIdxEquiv k (Sum.inl i2); let b1 := soEvenIdxEquiv k (Sum.inr i1)
      let a2 := soEvenIdxEquiv k (Sum.inl i1); let b2 := soEvenIdxEquiv k (Sum.inr i2)
      have h21 : i2 ≠ i1 := by simp [i2, i1, Fin.ext_iff]; omega
      have hne1 : a1 ≠ b1 := by simp [a1, b1, soEvenIdxEquiv, i2, i1, Fin.ext_iff]; omega
      have hne2 : a2 ≠ b2 := by simp [a2, b2, soEvenIdxEquiv, i2, i1, Fin.ext_iff]; omega
      refine h1D (soEvenB i2 i1) (by rw [soEvenSimpleRoot, dif_neg hj]; exact soEven_mem_rootSpace fun H => soEven_cartan_bracket_B H i2 i1)
        (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl i2) (Sum.inr i1)) h0; simp [soEvenB, Matrix.single, h21, h21.symm] at this) ?_
      have hB_eq : soEvenToSL k (soEvenB i2 i1) = SpecialLinear.single a1 b1 hne1 (1 : ℂ) - SpecialLinear.single a2 b2 hne2 (1 : ℂ) := by
        apply Subtype.ext; ext p q
        change (soEvenB i2 i1).val ((soEvenIdxEquiv k).symm p) ((soEvenIdxEquiv k).symm q) = Matrix.single a1 b1 (1 : ℂ) p q - Matrix.single a2 b2 (1 : ℂ) p q
        rcases hsp : (soEvenIdxEquiv k).symm p with ip | ip <;> rcases hsq : (soEvenIdxEquiv k).symm q with iq | iq
        · have hp : p = soEvenIdxEquiv k (Sum.inl ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inl iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp only [soEvenB, soEvenMk_ll, Matrix.zero_apply, a1, b1, a2, b2, Matrix.single, Matrix.of_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, and_false, ↓reduceIte, sub_self]
        · have hp : p = soEvenIdxEquiv k (Sum.inl ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inr iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp only [soEvenB, soEvenMk_lr, a1, b1, a2, b2, Matrix.single, Matrix.of_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq]
          congr 2; exact propext and_comm
        · have hp : p = soEvenIdxEquiv k (Sum.inr ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inl iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp only [soEvenB, soEvenMk_rl, Matrix.zero_apply, a1, b1, a2, b2, Matrix.single, Matrix.of_apply, Equiv.apply_eq_iff_eq, reduceCtorEq, and_false, ↓reduceIte, sub_self]
        · have hp : p = soEvenIdxEquiv k (Sum.inr ip) := (soEvenIdxEquiv k).symm_apply_eq.mp hsp
          have hq : q = soEvenIdxEquiv k (Sum.inr iq) := (soEvenIdxEquiv k).symm_apply_eq.mp hsq
          subst hp; subst hq; simp only [soEvenB, soEvenMk_rr, Matrix.zero_apply, neg_zero, a1, b1, a2, b2, Matrix.single, Matrix.of_apply, Equiv.apply_eq_iff_eq, reduceCtorEq, false_and, ↓reduceIte, sub_self]
      change ⁅soEvenToSL k (soEvenB i2 i1), soEvenHWVec k lam⁆ = 0; rw [hB_eq, sub_lie, hkill a1 b1 hne1, hkill a2 b2 hne2, sub_zero]
      · intro r; left; have hle := soEvenFundFactors_le lam r; rw [List.get_eq_getElem] at hle
        unfold soEvenTopIdx soEvenTopSubset; split_ifs <;> simp [b2, soEvenIdxEquiv, i2] <;> omega
      · intro r; have hle := soEvenFundFactors_le lam r; rw [List.get_eq_getElem] at hle
        unfold soEvenTopIdx soEvenTopSubset; split_ifs with hneg
        · right; simp [a1, soEvenIdxEquiv, i2]; omega
        · left; simp [b1, soEvenIdxEquiv, i1]; omega

/-- Cyclic highest-weight `SOEvenC k`-submodule `soEvenIrrepSubmodule`, carrier `soEvenGroupIrrepSpace`, and HW vector. -/
def soEvenIrrepSubmodule (k : ℕ) (lam : Fin k → ℤ) : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) (soEvenFundFactors k lam)) :=
  LieSubmodule.lieSpan ℂ (SOEvenC k) {soEvenHWVec k lam}
abbrev soEvenGroupIrrepSpace (k : ℕ) (lam : Fin k → ℤ) := soEvenIrrepSubmodule k lam
def soEvenIrrepHWVec (k : ℕ) (lam : Fin k → ℤ) : soEvenGroupIrrepSpace k lam := ⟨soEvenHWVec k lam, LieSubmodule.subset_lieSpan rfl⟩

lemma soEvenIrrepHWVec_isHighestWeightVector {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    {lam : Fin k → ℤ} (hlam : IsSOEvenDom k lam) :
    IsHighestWeightVector (soEvenPosBase k hk) (soEvenIrrepHWVec k lam) (soEvenWtFun fun i => (lam i : ℂ)) :=
  let hv := soEvenHWVec_isHighestWeightVector hk hlam
  ⟨fun h => hv.ne_zero (congrArg Subtype.val h), fun H => Subtype.ext (hv.lie_cartan H), fun α hα x hx => Subtype.ext (hv.lie_pos_root α hα x hx)⟩

/-- `soEvenGroupIrrepSpace k lam` is an irreducible `SOEvenC k`-module for every `k ≥ 2` and dominant `lam`. -/
theorem soEvenIrrepSpace_isIrreducible {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℤ} (hlam : IsSOEvenDom k lam) :
    LieModule.IsIrreducible ℂ (SOEvenC k) (soEvenGroupIrrepSpace k lam) := by
  have : LieAlgebra.IsKilling ℂ (SOEvenC k) := soEvenC_isKilling k hk
  let V := soEvenIrrepSubmodule k lam; let ks := soEvenFundFactors k lam
  have hv := soEvenHWVec_isHighestWeightVector hk hlam
  have _ : Nontrivial (soEvenGroupIrrepSpace k lam) := ⟨⟨soEvenIrrepHWVec k lam, 0, (soEvenIrrepHWVec_isHighestWeightVector hk hlam).ne_zero⟩⟩
  refine LieModule.IsIrreducible.mk fun P hPbot => ?_; by_contra hPtop
  let P_amb : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks) := P.map V.incl
  have hP_lt : P_amb < V := lt_of_le_of_ne (fun _ ⟨w, _, hw⟩ => hw ▸ w.2) fun heq =>
    hPtop (eq_top_iff.mpr fun w _ => by obtain ⟨u, hu, huw⟩ := show (w : TensorSpace (2 * k) ks) ∈ P_amb from heq ▸ w.2; exact Subtype.ext huw ▸ hu)
  have hP_ne_bot : P_amb ≠ ⊥ := fun h0 => hPbot (eq_bot_iff.mpr fun w hw => Subtype.ext (show (w : TensorSpace (2 * k) ks) ∈ (⊥ : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks)) from h0 ▸ ⟨w, hw, rfl⟩))
  let Porth : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks) :=
    { toSubmodule := P_amb.toSubmoduleᗮ
      lie_mem := fun {X u} hu => by
        change u ∈ P_amb.toSubmoduleᗮ at hu; change ⁅X, u⁆ ∈ P_amb.toSubmoduleᗮ
        rw [Submodule.mem_orthogonal] at hu ⊢; intro y hy
        have hadj : (soEvenToSL k X).1ᴴ = (soEvenToSL k (soEvenConjTranspose X)).1 := by ext a b; rfl
        change inner ℂ y (Matrix.toEuclideanLin (tensorLieMat ks (soEvenToSL k X).1) u) = 0
        rw [← inner_conj_symm, inner_toEuclideanLin_adjoint, tensorLieMat_conjTranspose, hadj, inner_conj_symm]
        exact hu (Matrix.toEuclideanLin (tensorLieMat ks (soEvenToSL k (soEvenConjTranspose X)).1) y) (P_amb.lie_mem (x := soEvenConjTranspose X) hy) }
  let Q : LieSubmodule ℂ (SOEvenC k) (TensorSpace (2 * k) ks) := V ⊓ Porth
  have hQ_lt : Q < V := lt_of_le_of_ne inf_le_left fun heq => hP_ne_bot (eq_bot_iff.mpr fun w hw =>
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal P_amb.toSubmodule w).mp (show w ∈ P_amb.toSubmoduleᗮ from (heq ▸ hP_lt.le hw : w ∈ Q).2) w hw))
  have hsup : P_amb ⊔ Q = V := le_antisymm (sup_le hP_lt.le inf_le_left) fun v hv => by
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (show v ∈ P_amb.toSubmodule ⊔ P_amb.toSubmoduleᗮ by rw [P_amb.toSubmodule.isCompl_orthogonal.sup_eq_top]; trivial)
    exact add_mem (LieSubmodule.mem_sup_left hp) (LieSubmodule.mem_sup_right ⟨by simpa using V.sub_mem hv (hP_lt.le hp), hq⟩)
  obtain ⟨M, ⟨hMlt, hMmax⟩, _⟩ := cyclic_exists_unique_maximal_proper_submodule (soEvenPosBase k hk) hv
  have hVM : V ≤ M := hsup ▸ sup_le (hMmax P_amb hP_lt) (hMmax Q hQ_lt)
  exact hMlt.ne (le_antisymm hMlt.le hVM)

/-- Concrete finite-dimensional continuous irreducible `CompactSO (2 * k)` group representation. -/
def soEvenGroupIrrep (k : ℕ) (lam : Fin k → ℤ) :
    CompactSO (2 * k) →* (soEvenGroupIrrepSpace k lam →ₗ[ℂ] soEvenGroupIrrepSpace k lam) where
  toFun O := (soEvenTensorGroupAct (soEvenFundFactors k lam) O).restrict fun _ hv =>
    soEven_preserves_lieSubmodule (soEvenIrrepSubmodule k lam) O hv
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp [soEvenTensorGroupAct_one])
  map_mul' O₁ O₂ := LinearMap.ext fun v => Subtype.ext (by simp [soEvenTensorGroupAct_mul])

/-- Continuity of `soEvenGroupIrrep k lam` as a map into continuous linear endomorphisms. -/
theorem continuous_soEvenGroupIrrep_clm (k : ℕ) (lam : Fin k → ℤ) :
    Continuous (fun O : CompactSO (2 * k) => LinearMap.toContinuousLinearMap (soEvenGroupIrrep k lam O)) := by
  let V := soEvenIrrepSubmodule k lam; let ks := soEvenFundFactors k lam
  let toEndV : (TensorIdx (2 * k) ks → TensorIdx (2 * k) ks → ℂ) →ₗ[ℂ] (soEvenGroupIrrepSpace k lam →ₗ[ℂ] soEvenGroupIrrepSpace k lam) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _; rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _; rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (TensorIdx (2 * k) ks → TensorIdx (2 * k) ks → ℂ) →L[ℂ] (soEvenGroupIrrepSpace k lam →L[ℂ] soEvenGroupIrrepSpace k lam) :=
    LinearMap.toContinuousLinearMap { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M), map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_add], map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_smul] }
  have hval : Continuous (fun O : CompactSO (2 * k) => (soEvenToSU k O).1) :=
    (continuous_const.matrix_mul (continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp ((continuous_subtype_val : Continuous fun U : Matrix.orthogonalGroup (Fin (2 * k)) ℝ => U.1).comp continuous_subtype_val))))).matrix_mul continuous_const
  have heq : (fun O : CompactSO (2 * k) => LinearMap.toContinuousLinearMap (soEvenGroupIrrep k lam O)) =
      fun O => L (fun α β => tensorGroupMat ks (soEvenToSU k O).1 α β) := funext fun O => ContinuousLinearMap.ext fun v => by
    change soEvenGroupIrrep k lam O v = V.toSubmodule.orthogonalProjectionOnto (soEvenTensorGroupAct ks O v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (soEvenGroupIrrep k lam O v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => (continuous_tensorGroupMat_entry ks α β).comp hval)

/-- Continuity of the complex character `O ↦ Tr(soEvenGroupIrrep k lam O)` on `CompactSO (2 * k)`. -/
theorem continuous_soEvenGroupIrrep_char (k : ℕ) (lam : Fin k → ℤ) :
    Continuous (fun O : CompactSO (2 * k) => LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam O)) := by
  let trL : (soEvenGroupIrrepSpace k lam →L[ℂ] soEvenGroupIrrepSpace k lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_soEvenGroupIrrep_clm k lam)

end
end EverythingIsALie.CompactLie