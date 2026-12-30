/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Bargmann

/-!
# Irreducibility, Pairwise Inequivalence, and Spectrum Classification for Bargmann Models

1. Proves every canonical Bargmann model `bargmannModel F` (`F : BargmannFamily`) is algebraically
   irreducible (`bargmannModel_isIrreducible`).
2. Proves exact pairwise inequivalence:
   `Nonempty (SU11GKUnitaryEquiv (bargmannModel F₁) (bargmannModel F₂)) ↔ F₁ = F₂`.
3. Proves the pure spectrum-classification theorem `classify_bargmann_spectrum`: any nonempty
   parity-2 interval `S ⊆ ℤ` and real Casimir value `q` satisfying the `𝔰𝔲(1, 1)` positivity and
   ladder transition laws coincides with `(bargmannWeights F, bargmannCasimir F)` for some
   `F : BargmannFamily`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

/-- Any nonzero `H`-invariant submodule of a weight-decomposed module contains a nonzero weight vector. -/
lemma exists_weight_vec_of_H_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) {S : Submodule ℂ V} (hS_H : ∀ v ∈ S, M.H v ∈ S)
    {v : V} (hvS : v ∈ S) (hv0 : v ≠ 0) :
    ∃ (k : ℤ) (w : V), w ∈ S ∧ w ∈ M.weightSpace k ∧ w ≠ 0 := by
  have hrep : ∃ (s : Finset ℤ) (f : ℤ → V), (∀ k ∈ s, f k ∈ M.weightSpace k) ∧ v = ∑ k ∈ s, f k := by
    have hv : v ∈ Submodule.span ℂ {w : V | ∃ k : ℤ, M.H w = (((k : ℝ) / 2 : ℝ) : ℂ) • w} :=
      M.weight_span ▸ trivial
    refine Submodule.span_induction (p := fun x _ => ∃ (s : Finset ℤ) (f : ℤ → V),
      (∀ k ∈ s, f k ∈ M.weightSpace k) ∧ x = ∑ k ∈ s, f k) ?_ ?_ ?_ ?_ hv
    · rintro w ⟨k, hk⟩
      exact ⟨{k}, fun j => if j = k then w else 0, fun j hj => by
        dsimp only; rw [Finset.mem_singleton.mp hj, if_pos rfl]; exact M.mem_weightSpace.mpr hk, by simp⟩
    · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    · rintro x y _ _ ⟨sx, fx, hfx, rfl⟩ ⟨sy, fy, hfy, rfl⟩
      refine ⟨sx ∪ sy, fun k => (if k ∈ sx then fx k else 0) + (if k ∈ sy then fy k else 0),
        fun k _ => Submodule.add_mem _ (by split_ifs with hk; exact hfx k hk; exact Submodule.zero_mem _)
          (by split_ifs with hk; exact hfy k hk; exact Submodule.zero_mem _), ?_⟩
      rw [Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
    · rintro c x _ ⟨s, f, hf, rfl⟩
      exact ⟨s, fun k => c • f k, fun k hk => Submodule.smul_mem _ c (hf k hk), by rw [Finset.smul_sum]⟩
  obtain ⟨s, f, hf, rfl⟩ := hrep
  induction hn : s.card generalizing s f with
  | zero =>
    exfalso; rw [Finset.card_eq_zero.mp hn, Finset.sum_empty] at hv0; exact hv0 rfl
  | succ n ih =>
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    by_cases hrest : ∑ k ∈ s.erase k₀, f k = 0
    · have heq : ∑ k ∈ s, f k = f k₀ := by rw [← Finset.add_sum_erase s f hk₀, hrest, add_zero]
      exact ⟨k₀, f k₀, heq ▸ hvS, hf k₀ hk₀, heq ▸ hv0⟩
    · let w : V := M.H (∑ k ∈ s, f k) - (((k₀ : ℝ) / 2 : ℝ) : ℂ) • (∑ k ∈ s, f k)
      have hwS : w ∈ S := Submodule.sub_mem S (hS_H _ hvS) (Submodule.smul_mem S _ hvS)
      let g : ℤ → V := fun k => ((((k : ℝ) / 2 : ℝ) : ℂ) - (((k₀ : ℝ) / 2 : ℝ) : ℂ)) • f k
      have hw_eq : w = ∑ k ∈ s.erase k₀, g k := by
        simp only [w, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        rw [← Finset.add_sum_erase s _ hk₀, M.mem_weightSpace.mp (hf k₀ hk₀), sub_self, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [M.mem_weightSpace.mp (hf k (Finset.mem_of_mem_erase hk)), ← sub_smul]
      have hw0 : w ≠ 0 := by
        intro h0; apply hrest
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkne : k ≠ k₀ := Finset.ne_of_mem_erase hk
        have hgk_mem : g k ∈ M.weightSpace k := Submodule.smul_mem _ _ (hf k (Finset.mem_of_mem_erase hk))
        have hgin : ⟪g k, w⟫_ℂ = ⟪g k, g k⟫_ℂ := by
          rw [hw_eq, inner_sum, Finset.sum_eq_single k (fun j hj hjk =>
            M.weightSpace_orth (Ne.symm hjk) hgk_mem (Submodule.smul_mem _ _ (hf j (Finset.mem_of_mem_erase hj))))
            (fun h => absurd hk h)]
        rw [h0, inner_zero_right] at hgin
        have hgk0 : g k = 0 := inner_self_eq_zero.mp hgin.symm
        have hsc : ((((k : ℝ) / 2 : ℝ) : ℂ) - (((k₀ : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := fun hc => hkne <| by
          have hr : (k : ℝ) / 2 = (k₀ : ℝ) / 2 := Complex.ofReal_injective (sub_eq_zero.mp hc)
          exact_mod_cast (by linarith : (k : ℝ) = (k₀ : ℝ))
        exact (smul_eq_zero.mp hgk0).resolve_left hsc
      exact ih (s.erase k₀) g (fun k hk => Submodule.smul_mem _ _ (hf k (Finset.mem_of_mem_erase hk)))
        (hw_eq ▸ hwS) (hw_eq ▸ hw0) (by rw [Finset.card_erase_of_mem hk₀, hn]; simp)

lemma bargmannWeights_nonempty (F : BargmannFamily) : ∃ k : ℤ, k ∈ bargmannWeights F := by
  cases F with
  | trivial => exact ⟨0, Set.mem_singleton 0⟩
  | discretePos n _ => exact ⟨n, ⟨0, by simp⟩⟩
  | discreteNeg n _ => exact ⟨-n, ⟨0, by simp⟩⟩
  | principalEven _ _ => exact ⟨0, Even.zero⟩
  | principalOdd _ _ => exact ⟨1, odd_one⟩
  | complementary _ _ _ => exact ⟨0, Even.zero⟩

lemma bargmannWeights_connected (F : BargmannFamily) {k₁ k₂ : ℤ}
    (h₁ : k₁ ∈ bargmannWeights F) (h₂ : k₂ ∈ bargmannWeights F) :
    (∃ r : ℕ, k₂ = k₁ + 2 * (r : ℤ) ∧ ∀ j ≤ r, k₁ + 2 * (j : ℤ) ∈ bargmannWeights F) ∨
    (∃ r : ℕ, k₂ = k₁ - 2 * (r : ℤ) ∧ ∀ j ≤ r, k₁ - 2 * (j : ℤ) ∈ bargmannWeights F) := by
  cases F with
  | trivial =>
    have e1 : k₁ = 0 := h₁; have e2 : k₂ = 0 := h₂; subst e1; subst e2
    left; exact ⟨0, by simp, fun j hj => by rw [Nat.le_zero.mp hj]; simp [bargmannWeights]⟩
  | discretePos n hn =>
    obtain ⟨r₁, rfl⟩ := h₁; obtain ⟨r₂, rfl⟩ := h₂
    rcases le_total r₁ r₂ with hle | hle
    · left; refine ⟨r₂ - r₁, by omega, fun j _ => ⟨r₁ + j, by push_cast; ring⟩⟩
    · right; refine ⟨r₁ - r₂, by omega, fun j hj => ⟨r₁ - j, by omega⟩⟩
  | discreteNeg n hn =>
    obtain ⟨r₁, rfl⟩ := h₁; obtain ⟨r₂, rfl⟩ := h₂
    rcases le_total r₁ r₂ with hle | hle
    · right; refine ⟨r₂ - r₁, by omega, fun j _ => ⟨r₁ + j, by push_cast; ring⟩⟩
    · left; refine ⟨r₁ - r₂, by omega, fun j hj => ⟨r₁ - j, by omega⟩⟩
  | principalEven _ _ =>
    obtain ⟨t₁, rfl⟩ := h₁; obtain ⟨t₂, rfl⟩ := h₂
    rcases le_total t₁ t₂ with hle | hle
    · left; refine ⟨(t₂ - t₁).toNat, by omega, fun j _ => ⟨t₁ + j, by ring⟩⟩
    · right; refine ⟨(t₁ - t₂).toNat, by omega, fun j _ => ⟨t₁ - j, by ring⟩⟩
  | principalOdd _ _ =>
    obtain ⟨t₁, rfl⟩ := h₁; obtain ⟨t₂, rfl⟩ := h₂
    rcases le_total t₁ t₂ with hle | hle
    · left; refine ⟨(t₂ - t₁).toNat, by omega, fun j _ => ⟨t₁ + j, by ring⟩⟩
    · right; refine ⟨(t₁ - t₂).toNat, by omega, fun j _ => ⟨t₁ - j, by ring⟩⟩
  | complementary _ _ _ =>
    obtain ⟨t₁, rfl⟩ := h₁; obtain ⟨t₂, rfl⟩ := h₂
    rcases le_total t₁ t₂ with hle | hle
    · left; refine ⟨(t₂ - t₁).toNat, by omega, fun j _ => ⟨t₁ + j, by ring⟩⟩
    · right; refine ⟨(t₁ - t₂).toNat, by omega, fun j _ => ⟨t₁ - j, by ring⟩⟩

lemma bargmannCoord_zero (F : BargmannFamily) (k : ℤ) : bargmannCoord F 0 k = 0 := rfl

lemma bargmannCoord_smul (F : BargmannFamily) (c : ℂ) (u : BargmannCarrier F) (k : ℤ) :
    bargmannCoord F (c • u) k = c * bargmannCoord F u k := rfl

lemma bargmannBasis_ne_zero (F : BargmannFamily) (k : ℤ) (hk : k ∈ bargmannWeights F) :
    bargmannBasis F k hk ≠ 0 := fun h => by
  have h1 := congr_arg (fun w => bargmannCoord F w k) h
  rw [bargmannCoord_zero] at h1
  simp [bargmannCoord, bargmannBasis, bargmannBasisVec, lp.single_apply] at h1

lemma bargmannModel_H_coord (F : BargmannFamily) (u : BargmannCarrier F) (j : ℤ) :
    bargmannCoord F ((bargmannModel F).H u) j = (((j : ℝ) / 2 : ℝ) : ℂ) * bargmannCoord F u j := by
  let L₁ : BargmannCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun v => bargmannCoord F ((bargmannModel F).H v) j
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  let L₂ : BargmannCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun v => (((j : ℝ) / 2 : ℝ) : ℂ) * bargmannCoord F v j
      map_add' := fun u₁ u₂ => by change _ * (bargmannCoord F u₁ j + bargmannCoord F u₂ j) = _; ring
      map_smul' := fun a v => by change _ * (a * bargmannCoord F v j) = a * (_ * bargmannCoord F v j); ring }
  exact bargmann_linear_eq F L₁ L₂ (fun k hk => by
    change bargmannCoord F (bargmannShiftOp F 0 (fun l => (((l : ℝ) / 2 : ℝ) : ℂ)) (bargmannBasis F k hk)) j = _
    rw [bargmannShiftOp_basis, dif_pos (by simpa using hk), bargmannCoord_smul]
    by_cases hkj : j = k
    · subst hkj; simp [L₂, bargmannCoord, bargmannBasis, bargmannBasisVec, lp.single_apply]
    · simp [L₂, bargmannCoord, bargmannBasis, bargmannBasisVec, lp.single_apply, Ne.symm hkj]) u

lemma bargmannModel_weightVec_coord_eq_zero (F : BargmannFamily) {k j : ℤ} {w : BargmannCarrier F}
    (hw : w ∈ (bargmannModel F).weightSpace k) (hjk : j ≠ k) :
    bargmannCoord F w j = 0 := by
  by_contra hnz
  have h1 := congr_arg (fun u => bargmannCoord F u j) ((bargmannModel F).mem_weightSpace.mp hw)
  rw [bargmannModel_H_coord] at h1
  have hsc : (((j : ℝ) / 2 : ℝ) : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) := mul_right_cancel₀ hnz h1
  exact hjk (by exact_mod_cast (by linarith [Complex.ofReal_injective hsc] : (j : ℝ) = (k : ℝ)))

/-- Every canonical Bargmann model `bargmannModel F` is algebraically irreducible. -/
theorem bargmannModel_isIrreducible (F : BargmannFamily) : (bargmannModel F).IsIrreducible := by
  obtain ⟨k₀, hk₀⟩ := bargmannWeights_nonempty F
  have hnt : Nontrivial (BargmannCarrier F) := ⟨⟨bargmannBasis F k₀ hk₀, 0, bargmannBasis_ne_zero F k₀ hk₀⟩⟩
  refine ⟨hnt, fun S hSH hSEp hSEm => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
    obtain ⟨k₁, w, hwS, hwW, hw0⟩ := exists_weight_vec_of_H_inv (bargmannModel F) hSH hvS hv0
    have hk₁ : k₁ ∈ bargmannWeights F := by
      by_contra hnot
      exact hw0 <| Subtype.ext <| lp.ext <| funext fun j => by
        by_cases hjk : j = k₁
        · subst hjk; by_contra hnz; exact hnot ((bargmann_finite_supp F w).2 j hnz)
        · exact bargmannModel_weightVec_coord_eq_zero F hwW hjk
    have hbas₁ : bargmannBasis F k₁ hk₁ ∈ S := by
      have hcoord_nz : bargmannCoord F w k₁ ≠ 0 := fun hz => hw0 <| Subtype.ext <| lp.ext <| funext fun j => by
        by_cases hjk : j = k₁
        · exact hjk ▸ hz
        · exact bargmannModel_weightVec_coord_eq_zero F hwW hjk
      have hw_eq : w = bargmannCoord F w k₁ • bargmannBasis F k₁ hk₁ := by
        have hrep := bargmann_repr F w {k₁} fun j hnz => by
          rw [Finset.coe_singleton, Set.mem_singleton_iff]
          by_contra hjk; exact hnz (bargmannModel_weightVec_coord_eq_zero F hwW hjk)
        simpa [hk₁] using hrep
      set c : ℂ := bargmannCoord F w k₁
      have hsm := Submodule.smul_mem S c⁻¹ hwS
      rw [hw_eq, smul_smul, inv_mul_cancel₀ hcoord_nz, one_smul] at hsm
      exact hsm
    have hall : ∀ (k : ℤ) (hk : k ∈ bargmannWeights F), bargmannBasis F k hk ∈ S := fun k hk => by
      rcases bargmannWeights_connected F hk₁ hk with ⟨r, rfl, hpath⟩ | ⟨r, rfl, hpath⟩
      · induction r with
        | zero => simpa using hbas₁
        | succ r ih =>
          have hprev : bargmannBasis F (k₁ + 2 * (r : ℤ)) (hpath r (Nat.le_succ r)) ∈ S :=
            ih (fun j hj => hpath j (hj.trans (Nat.le_succ r))) (hpath r (Nat.le_succ r))
          have hEp := hSEp _ hprev
          change bargmannShiftOp F 2 (fun j => (bargmannAmpPos F j : ℂ)) _ ∈ S at hEp
          have hnext : k₁ + 2 * (r : ℤ) + 2 = k₁ + 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [bargmannShiftOp_basis, dif_pos (by rwa [hnext]), bargmannBasis_congr F hnext _ hk] at hEp
          have hpos : 0 < bargmannAmpPos F (k₁ + 2 * (r : ℤ)) :=
            Real.sqrt_pos.mpr ((bargmann_pos_transition F (hpath r (Nat.le_succ r))).2.mpr (by rwa [hnext]))
          have hsm := Submodule.smul_mem S ((bargmannAmpPos F (k₁ + 2 * (r : ℤ)) : ℂ)⁻¹) hEp
          rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul] at hsm
      · induction r with
        | zero => simpa using hbas₁
        | succ r ih =>
          have hprev : bargmannBasis F (k₁ - 2 * (r : ℤ)) (hpath r (Nat.le_succ r)) ∈ S :=
            ih (fun j hj => hpath j (hj.trans (Nat.le_succ r))) (hpath r (Nat.le_succ r))
          have hEm := hSEm _ hprev
          change bargmannShiftOp F (-2) (fun j => -(bargmannAmpNeg F j : ℂ)) _ ∈ S at hEm
          have hnext : k₁ - 2 * (r : ℤ) + (-2) = k₁ - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [bargmannShiftOp_basis, dif_pos (by rwa [hnext]), bargmannBasis_congr F hnext _ hk] at hEm
          have hpos : 0 < bargmannAmpNeg F (k₁ - 2 * (r : ℤ)) :=
            Real.sqrt_pos.mpr ((bargmann_neg_transition F (hpath r (Nat.le_succ r))).2.mpr (by
              have : k₁ - 2 * (r : ℤ) - 2 = k₁ - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
              rwa [this]))
          have hsm := Submodule.smul_mem S ((-(bargmannAmpNeg F (k₁ - 2 * (r : ℤ)) : ℂ))⁻¹) hEm
          rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')), one_smul] at hsm
    exact eq_top_iff.mpr fun x _ => by
      let s := (bargmann_finite_supp F x).1.toFinset
      have hsx : {k | bargmannCoord F x k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
        Finset.mem_coe.mpr ((bargmann_finite_supp F x).1.mem_toFinset.mpr hk)
      rw [bargmann_repr F x s hsx]; refine Submodule.sum_mem S fun k _ => ?_
      split_ifs with hk
      · exact Submodule.smul_mem S _ (hall k hk)
      · exact Submodule.zero_mem S

/-- A unitary `(𝔤, K)`-equivalence preserves Casimir eigenvalues and weight sets. -/
lemma su11GKUnitaryEquiv_preserves_invariants {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {M₁ : SU11UnitaryGKModule V₁} {M₂ : SU11UnitaryGKModule V₂}
    (e : SU11GKUnitaryEquiv M₁ M₂) :
    (∀ v, e.toEquiv (M₁.casimir v) = M₂.casimir (e.toEquiv v)) ∧
    (∀ k : ℤ, (∃ v ∈ M₁.weightSpace k, v ≠ 0) ↔ (∃ w ∈ M₂.weightSpace k, w ≠ 0)) := by
  refine ⟨fun v => ?_, fun k => ⟨fun ⟨v, hv, hv0⟩ => ⟨e.toEquiv v, ?_, fun h0 => hv0 (e.toEquiv.injective (by simpa using h0))⟩,
    fun ⟨w, hw, hw0⟩ => ⟨e.toEquiv.symm w, ?_, fun h0 => hw0 (e.toEquiv.symm.injective (by simpa using h0))⟩⟩⟩
  · simp only [SU11UnitaryGKModule.casimir, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_add, map_smul, e.map_H, e.map_Ep, e.map_Em]
  · rw [M₂.mem_weightSpace, ← e.map_H, M₁.mem_weightSpace.mp hv, map_smul]
  · rw [M₁.mem_weightSpace]; apply e.toEquiv.injective
    rw [e.map_H, map_smul, e.toEquiv.apply_symm_apply, M₂.mem_weightSpace.mp hw]

/-- **Exact Pairwise Inequivalence of Bargmann Families:** `(bargmannWeights F, bargmannCasimir F)`
uniquely determines `F : BargmannFamily`. -/
theorem bargmannFamily_eq_of_invariants {F₁ F₂ : BargmannFamily}
    (hW : bargmannWeights F₁ = bargmannWeights F₂) (hQ : bargmannCasimir F₁ = bargmannCasimir F₂) :
    F₁ = F₂ := by
  have hmem (k : ℤ) : k ∈ bargmannWeights F₁ ↔ k ∈ bargmannWeights F₂ := by rw [hW]
  cases F₁ <;> cases F₂ <;> simp only [bargmannCasimir, bargmannWeights] at hQ hW hmem
  · rfl
  · exfalso; have := (hmem 0).mp (Set.mem_singleton 0); obtain ⟨r, hr⟩ := this; omega
  · exfalso; have := (hmem 0).mp (Set.mem_singleton 0); obtain ⟨r, hr⟩ := this; omega
  · exfalso; have := (hmem 2).mpr even_two; norm_num at this
  · exfalso; have := (hmem 0).mp (Set.mem_singleton 0); exact Int.not_odd_zero this
  · exfalso; have := (hmem 2).mpr even_two; norm_num at this
  · exfalso; have := (hmem 0).mpr (Set.mem_singleton 0); obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ n₂ hn₂
    have h1 := (hmem n₁).mp ⟨0, by simp⟩; obtain ⟨r₁, hr₁⟩ := h1
    have h2 := (hmem n₂).mpr ⟨0, by simp⟩; obtain ⟨r₂, hr₂⟩ := h2
    have heq : n₁ = n₂ := by omega
    subst heq; rfl
  · rename_i n₁ hn₁ n₂ hn₂
    exfalso; have := (hmem n₁).mp ⟨0, by simp⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ s₂ hs₂
    exfalso; have := (hmem (-2 * (n₁ : ℤ))).mpr ⟨-(n₁ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ s₂ hs₂
    exfalso; have := (hmem (-2 * (n₁ : ℤ) - 1)).mpr ⟨-(n₁ : ℤ) - 1, by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ σ₂ _ _
    exfalso; have := (hmem (-2 * (n₁ : ℤ))).mpr ⟨-(n₁ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · exfalso; have := (hmem 0).mpr (Set.mem_singleton 0); obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ n₂ hn₂
    exfalso; have := (hmem (-n₁)).mp ⟨0, by simp⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ n₂ hn₂
    have h1 := (hmem (-n₁)).mp ⟨0, by simp⟩; obtain ⟨r₁, hr₁⟩ := h1
    have h2 := (hmem (-n₂)).mpr ⟨0, by simp⟩; obtain ⟨r₂, hr₂⟩ := h2
    have heq : n₁ = n₂ := by omega
    subst heq; rfl
  · rename_i n₁ hn₁ s₂ hs₂
    exfalso; have := (hmem (2 * (n₁ : ℤ))).mpr ⟨(n₁ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ s₂ hs₂
    exfalso; have := (hmem (2 * (n₁ : ℤ) + 1)).mpr ⟨(n₁ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i n₁ hn₁ σ₂ _ _
    exfalso; have := (hmem (2 * (n₁ : ℤ))).mpr ⟨(n₁ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · exfalso; have := (hmem 2).mp even_two; norm_num at this
  · rename_i s₁ hs₁ n₂ hn₂
    exfalso; have := (hmem (-2 * (n₂ : ℤ))).mp ⟨-(n₂ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i s₁ hs₁ n₂ hn₂
    exfalso; have := (hmem (2 * (n₂ : ℤ))).mp ⟨(n₂ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i s₁ hs₁ s₂ hs₂
    have heq : s₁ = s₂ := by nlinarith
    subst heq; rfl
  · exfalso; exact Int.not_odd_zero ((hmem 0).mp Even.zero)
  · rename_i s₁ hs₁ σ₂ hσ0 hσ1
    exfalso; nlinarith [sq_nonneg s₁, sq_pos_of_pos hσ0]
  · exfalso; exact Int.not_odd_zero ((hmem 0).mpr (Set.mem_singleton 0))
  · rename_i s₁ hs₁ n₂ hn₂
    exfalso; have := (hmem (-2 * (n₂ : ℤ) - 1)).mp ⟨-(n₂ : ℤ) - 1, by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i s₁ hs₁ n₂ hn₂
    exfalso; have := (hmem (2 * (n₂ : ℤ) + 1)).mp ⟨(n₂ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · exfalso; exact Int.not_odd_zero ((hmem 0).mpr Even.zero)
  · rename_i s₁ hs₁ s₂ hs₂
    have heq : s₁ = s₂ := by nlinarith
    subst heq; rfl
  · exfalso; exact Int.not_odd_zero ((hmem 0).mpr Even.zero)
  · exfalso; have := (hmem 2).mp even_two; norm_num at this
  · rename_i σ₁ _ _ n₂ hn₂
    exfalso; have := (hmem (-2 * (n₂ : ℤ))).mp ⟨-(n₂ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i σ₁ _ _ n₂ hn₂
    exfalso; have := (hmem (2 * (n₂ : ℤ))).mp ⟨(n₂ : ℤ), by ring⟩; obtain ⟨r, hr⟩ := this; omega
  · rename_i σ₁ hσ0 hσ1 s₂ hs₂
    exfalso; nlinarith [sq_nonneg s₂, sq_pos_of_pos hσ0]
  · exfalso; exact Int.not_odd_zero ((hmem 0).mp Even.zero)
  · rename_i σ₁ hσ0₁ hσ1₁ σ₂ hσ0₂ hσ1₂
    have heq : σ₁ = σ₂ := by nlinarith
    subst heq; rfl

theorem bargmannModel_equiv_iff (F₁ F₂ : BargmannFamily) :
    Nonempty (SU11GKUnitaryEquiv (bargmannModel F₁) (bargmannModel F₂)) ↔ F₁ = F₂ := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => by subst h; exact ⟨⟨LinearIsometryEquiv.refl ℂ _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩⟩
  obtain ⟨hQ, hW⟩ := su11GKUnitaryEquiv_preserves_invariants e
  have hQeq : bargmannCasimir F₁ = bargmannCasimir F₂ := by
    obtain ⟨k, hk⟩ := bargmannWeights_nonempty F₁
    have hv : bargmannBasis F₁ k hk ≠ 0 := bargmannBasis_ne_zero F₁ k hk
    have h1 := hQ (bargmannBasis F₁ k hk)
    rw [bargmannModel_casimir, bargmannModel_casimir, map_smul] at h1
    exact Complex.ofReal_injective (smul_left_injective ℂ (fun h0 => hv (e.toEquiv.injective (by simpa using h0))) h1)
  have hWeq : bargmannWeights F₁ = bargmannWeights F₂ := Set.ext fun k => by
    have hmem_iff (F : BargmannFamily) : k ∈ bargmannWeights F ↔ ∃ v ∈ (bargmannModel F).weightSpace k, v ≠ 0 := by
      refine ⟨fun hk => ⟨bargmannBasis F k hk, ?_, bargmannBasis_ne_zero F k hk⟩,
        fun ⟨v, hv, hv0⟩ => ?_⟩
      · rw [(bargmannModel F).mem_weightSpace]; simp [bargmannModel, bargmannShiftOp_basis, hk]
      · by_contra hnot
        have : v = 0 := Subtype.ext <| lp.ext <| funext fun j => by
          by_cases hjk : j = k
          · subst hjk; by_contra hnz; exact hnot ((bargmann_finite_supp F v).2 j hnz)
          · exact bargmannModel_weightVec_coord_eq_zero F hv hjk
        exact hv0 this
    rw [hmem_iff F₁, hmem_iff F₂, hW k]
  exact bargmannFamily_eq_of_invariants hWeq hQeq

/-- Pure spectral classification: any nonempty parity-2 interval `S ⊆ ℤ` with real Casimir `q`
satisfying the `𝔰𝔲(1, 1)` positivity and step laws coincides with `(bargmannWeights F, bargmannCasimir F)`. -/
theorem classify_bargmann_spectrum {S : Set ℤ} {q : ℝ} {k₀ : ℤ}
    (hk₀S : k₀ ∈ S)
    (hpar : ∀ k ∈ S, Even (k - k₀))
    (hinterval : ∀ k₁ k₂ k₃ : ℤ, k₁ ∈ S → k₃ ∈ S → k₁ ≤ k₂ → k₂ ≤ k₃ → Even (k₂ - k₁) → k₂ ∈ S)
    (hpos_ge : ∀ k ∈ S, 0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q)
    (hneg_ge : ∀ k ∈ S, 0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q)
    (hS_up : ∀ k ∈ S, k + 2 ∈ S ↔ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q > 0)
    (hS_down : ∀ k ∈ S, k - 2 ∈ S ↔ ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q > 0) :
    ∃ F : BargmannFamily, S = bargmannWeights F ∧ q = bargmannCasimir F := by
  by_cases hlow : ∃ k_min ∈ S, k_min - 2 ∉ S
  · obtain ⟨k_min, hminS, hmin_no⟩ := hlow
    have hq_min : q = ((k_min : ℝ) / 2) * ((k_min : ℝ) / 2 - 1) :=
      le_antisymm (by linarith [hneg_ge k_min hminS]) (by linarith [not_lt.mp ((not_iff_not.mpr (hS_down k_min hminS)).mp hmin_no)])
    have hge_min : ∀ k ∈ S, k_min ≤ k := fun k hk => by
      by_contra hlt; push Not at hlt
      have hpar1 : Even (k_min - k) := by
        have := (hpar k_min hminS).sub (hpar k hk); rwa [show k_min - k₀ - (k - k₀) = k_min - k by ring] at this
      have hle : k ≤ k_min - 2 := by obtain ⟨t, ht⟩ := hpar1; omega
      have hev : Even (k_min - 2 - k) := by rw [show k_min - 2 - k = (k_min - k) - 2 by ring]; exact hpar1.sub even_two
      exact hmin_no (hinterval k (k_min - 2) k_min hk hminS hle (by omega) hev)
    by_cases hhi : ∃ k_max ∈ S, k_max + 2 ∉ S
    · obtain ⟨k_max, hmaxS, hmax_no⟩ := hhi
      have hq_max : q = ((k_max : ℝ) / 2) * ((k_max : ℝ) / 2 + 1) :=
        le_antisymm (by linarith [hpos_ge k_max hmaxS]) (by linarith [not_lt.mp ((not_iff_not.mpr (hS_up k_max hmaxS)).mp hmax_no)])
      have hle_max : ∀ k ∈ S, k ≤ k_max := fun k hk => by
        by_contra hgt; push Not at hgt
        have hpar1 : Even (k - k_max) := by
          have := (hpar k hk).sub (hpar k_max hmaxS); rwa [show k - k₀ - (k_max - k₀) = k - k_max by ring] at this
        have hle : k_max + 2 ≤ k := by obtain ⟨t, ht⟩ := hpar1; omega
        exact hmax_no (hinterval k_max (k_max + 2) k hmaxS hk (by omega) hle (by simp))
      have hkm0 : k_min = 0 ∧ k_max = 0 := by
        have h1 : ((k_min : ℝ) / 2) ≥ 0 := by linarith [hpos_ge k_min hminS, hq_min]
        have h2 : ((k_max : ℝ) / 2) ≤ 0 := by linarith [hneg_ge k_max hmaxS, hq_max]
        have hleR : (k_min : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hge_min k_max hmaxS
        exact ⟨by exact_mod_cast (by linarith : (k_min : ℝ) = 0), by exact_mod_cast (by linarith : (k_max : ℝ) = 0)⟩
      refine ⟨.trivial, Set.ext fun k => ?_, by rw [hq_min, hkm0.1]; simp [bargmannCasimir]⟩
      simp only [bargmannWeights, Set.mem_singleton_iff]
      exact ⟨fun hk => by have := hge_min k hk; have := hle_max k hk; omega, fun h0 => h0 ▸ hkm0.1 ▸ hminS⟩
    · push Not at hhi
      have hpos_min : 0 < k_min := by
        have hstep := (hS_up k_min hminS).mp (hhi k_min hminS)
        rw [hq_min] at hstep; exact_mod_cast (by linarith : (0 : ℝ) < (k_min : ℝ))
      set n : ℕ := k_min.toNat
      have hn1 : 1 ≤ n := by omega
      have hnk : (n : ℤ) = k_min := Int.toNat_of_nonneg (by omega)
      refine ⟨.discretePos n hn1, Set.ext fun k => ?_, by rw [hq_min, ← hnk]; rfl⟩
      constructor
      · intro hk
        have hpar1 : Even (k - k_min) := by
          have := (hpar k hk).sub (hpar k_min hminS); rwa [show k - k₀ - (k_min - k₀) = k - k_min by ring] at this
        have hge := hge_min k hk
        obtain ⟨t, ht⟩ := hpar1; exact ⟨t.toNat, by omega⟩
      · rintro ⟨r, rfl⟩
        induction r with
        | zero => simpa [hnk] using hminS
        | succ r ih =>
          have h1 := hhi _ ih
          rwa [show (n : ℤ) + 2 * (r : ℤ) + 2 = (n : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  · push Not at hlow
    by_cases hhi : ∃ k_max ∈ S, k_max + 2 ∉ S
    · obtain ⟨k_max, hmaxS, hmax_no⟩ := hhi
      have hq_max : q = ((k_max : ℝ) / 2) * ((k_max : ℝ) / 2 + 1) :=
        le_antisymm (by linarith [hpos_ge k_max hmaxS]) (by linarith [not_lt.mp ((not_iff_not.mpr (hS_up k_max hmaxS)).mp hmax_no)])
      have hle_max : ∀ k ∈ S, k ≤ k_max := fun k hk => by
        by_contra hgt; push Not at hgt
        have hpar1 : Even (k - k_max) := by
          have := (hpar k hk).sub (hpar k_max hmaxS); rwa [show k - k₀ - (k_max - k₀) = k - k_max by ring] at this
        have hle : k_max + 2 ≤ k := by obtain ⟨t, ht⟩ := hpar1; omega
        exact hmax_no (hinterval k_max (k_max + 2) k hmaxS hk (by omega) hle (by simp))
      have hneg_max : k_max < 0 := by
        have hstep := (hS_down k_max hmaxS).mp (hlow k_max hmaxS)
        rw [hq_max] at hstep; exact_mod_cast (by linarith : (k_max : ℝ) < 0)
      set n : ℕ := (-k_max).toNat
      have hn1 : 1 ≤ n := by omega
      have hnk : -(n : ℤ) = k_max := by omega
      refine ⟨.discreteNeg n hn1, Set.ext fun k => ?_, by
        rw [hq_max, ← hnk]; simp only [bargmannCasimir, Int.cast_neg, Int.cast_natCast]; ring⟩
      constructor
      · intro hk
        have hpar1 : Even (k - k_max) := by
          have := (hpar k hk).sub (hpar k_max hmaxS); rwa [show k - k₀ - (k_max - k₀) = k - k_max by ring] at this
        have hle := hle_max k hk
        obtain ⟨t, ht⟩ := hpar1; exact ⟨(-t).toNat, by omega⟩
      · rintro ⟨r, rfl⟩
        induction r with
        | zero => simpa [hnk] using hmaxS
        | succ r ih =>
          have h1 := hlow _ ih
          rwa [show -(n : ℤ) - 2 * (r : ℤ) - 2 = -(n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    · push Not at hhi
      have hS_all (k : ℤ) : k ∈ S ↔ Even (k - k₀) := by
        refine ⟨hpar k, fun ⟨t, ht⟩ => ?_⟩
        rcases le_or_gt 0 t with ht0 | ht0
        · have : ∀ r : ℕ, k₀ + 2 * (r : ℤ) ∈ S := fun r => by
            induction r with
            | zero => simpa using hk₀S
            | succ r ih =>
              have := hhi _ ih; rwa [show k₀ + 2 * (r : ℤ) + 2 = k₀ + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at this
          have h1 := this t.toNat; rwa [show k₀ + 2 * (t.toNat : ℤ) = k by omega] at h1
        · have : ∀ r : ℕ, k₀ - 2 * (r : ℤ) ∈ S := fun r => by
            induction r with
            | zero => simpa using hk₀S
            | succ r ih =>
              have := hlow _ ih; rwa [show k₀ - 2 * (r : ℤ) - 2 = k₀ - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at this
          have h1 := this (-t).toNat; rwa [show k₀ - 2 * ((-t).toNat : ℤ) = k by omega] at h1
      rcases Int.even_or_odd k₀ with hev₀ | hodd₀
      · have hS_even : S = {k : ℤ | Even k} := Set.ext fun k => by
          rw [hS_all k]; exact ⟨fun h => by simpa using h.add hev₀, fun h => h.sub hev₀⟩
        have hq_neg : q < 0 := by
          have h0S : (0 : ℤ) ∈ S := hS_even ▸ Even.zero
          have := (hS_up 0 h0S).mp (hhi 0 h0S); norm_num at this; exact this
        by_cases hq_le : q ≤ -(1 / 4)
        · refine ⟨.principalEven (Real.sqrt (-(1 / 4) - q)) (Real.sqrt_nonneg _), hS_even, ?_⟩
          simp only [bargmannCasimir, Real.sq_sqrt (by linarith : 0 ≤ -(1 / 4) - q)]; ring
        · push Not at hq_le
          have hσ0 : 0 < Real.sqrt (q + 1 / 4) := Real.sqrt_pos.mpr (by linarith)
          have hσ1 : Real.sqrt (q + 1 / 4) < 1 / 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
          refine ⟨.complementary (Real.sqrt (q + 1 / 4)) hσ0 hσ1, hS_even, ?_⟩
          simp only [bargmannCasimir, Real.sq_sqrt (by linarith : 0 ≤ q + 1 / 4)]; ring
      · have hS_odd : S = {k : ℤ | Odd k} := Set.ext fun k => by
          rw [hS_all k]; exact ⟨fun h => by
            obtain ⟨t, ht⟩ := h; obtain ⟨s, hs⟩ := hodd₀; exact ⟨s + t, by omega⟩,
            fun h => by obtain ⟨t, ht⟩ := h; obtain ⟨s, hs⟩ := hodd₀; exact ⟨t - s, by omega⟩⟩
        have hq_lt : q < -(1 / 4) := by
          have hm1S : (-1 : ℤ) ∈ S := hS_odd ▸ ⟨-1, by norm_num⟩
          have := (hS_up (-1) hm1S).mp (hhi (-1) hm1S); norm_num at this; linarith
        refine ⟨.principalOdd (Real.sqrt (-(1 / 4) - q)) (Real.sqrt_pos.mpr (by linarith)), hS_odd, ?_⟩
        simp only [bargmannCasimir, Real.sq_sqrt (by linarith : 0 ≤ -(1 / 4) - q)]; ring

end
end SymmetryPhysics.Spacetime.Wigner
