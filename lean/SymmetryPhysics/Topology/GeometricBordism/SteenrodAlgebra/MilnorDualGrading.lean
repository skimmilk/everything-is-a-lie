/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdmissibleBasis
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.MilnorDualSteenrod

/-!
# Weighted Degree Grading and Dimension Match for `𝒜_*`

Defines the weighted degree grading `milnorDeg d` on `MilnorDualSteenrod` (`|ξ_k| = 2^k - 1`),
establishes the monomial basis `milnorBasis d`, constructs the canonical bijection
`admissibleEquivMilnorMono : AdmissibleSeqOfDeg d ≃ MilnorMonoOfDeg d` (`r_j = i_j - 2 i_{j+1}`),
and proves `finrank_milnorDeg : finrank (milnorDeg d) = finrank (steenrodDeg d)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators

/-- Weighted degree `∑ c_k (2^{k+1} - 1)` of a Milnor monomial exponent `e : ℕ →₀ ℕ`. -/
def milnorMonoDeg (e : ℕ →₀ ℕ) : ℕ := e.sum fun k c => c * xiDeg (k + 1)

lemma milnorMonoDeg_zero : milnorMonoDeg 0 = 0 := by simp [milnorMonoDeg]

lemma milnorMonoDeg_add (e1 e2 : ℕ →₀ ℕ) :
    milnorMonoDeg (e1 + e2) = milnorMonoDeg e1 + milnorMonoDeg e2 :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- Homogeneous degree-`d` subspace `(𝒜_*)_d ⊆ MilnorDualSteenrod`. -/
def milnorDeg (d : ℕ) : Submodule (ZMod 2) MilnorDualSteenrod where
  carrier := { p | ∀ e ∈ p.support, milnorMonoDeg e = d }
  zero_mem' := by simp
  add_mem' := fun hp hq e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  smul_mem' := fun _ _ hp e he => hp e (MvPolynomial.support_smul he)

lemma monomial_mem_milnorDeg (e : ℕ →₀ ℕ) :
    MvPolynomial.monomial e (1 : ZMod 2) ∈ milnorDeg (milnorMonoDeg e) := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with h
  · exact h ▸ rfl
  · exact absurd rfl hs

/-- Milnor monomial exponents of weighted degree `d`. -/
abbrev MilnorMonoOfDeg (d : ℕ) := { e : ℕ →₀ ℕ // milnorMonoDeg e = d }

private noncomputable def consExp (r : ℕ) (e : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 r + e.mapDomain Nat.succ

private noncomputable def tailExp (e : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  e.comapDomain Nat.succ (Nat.succ_injective.injOn)

private lemma consExp_zero (r : ℕ) (e : ℕ →₀ ℕ) : consExp r e 0 = r := by
  simp [consExp, Finsupp.mapDomain_of_notMem_range]

private lemma consExp_succ (r : ℕ) (e : ℕ →₀ ℕ) (k : ℕ) : consExp r e (k + 1) = e k := by
  simp [consExp, Finsupp.mapDomain_apply Nat.succ_injective]

private lemma tailExp_consExp (r : ℕ) (e : ℕ →₀ ℕ) : tailExp (consExp r e) = e := by
  ext k; rw [tailExp, Finsupp.comapDomain_apply]; exact consExp_succ r e k

private lemma consExp_tailExp (e : ℕ →₀ ℕ) : consExp (e 0) (tailExp e) = e := by
  ext k; cases k with
  | zero => exact consExp_zero _ _
  | succ k => rw [consExp_succ, tailExp, Finsupp.comapDomain_apply]

private lemma milnorMonoDeg_consExp (r : ℕ) (e : ℕ →₀ ℕ) :
    milnorMonoDeg (consExp r e) = r + 2 * milnorMonoDeg e + e.sum (fun _ c => c) := by
  rw [consExp, milnorMonoDeg_add, milnorMonoDeg, Finsupp.sum_single_index (zero_mul _),
    show xiDeg 1 = 1 from rfl, mul_one, milnorMonoDeg,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    milnorMonoDeg, add_assoc]
  congr 1
  simp only [Finsupp.sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [xiDeg, Nat.succ_eq_add_one]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  zify [h1, Nat.one_le_two_pow (n := k + 1 + 1)]
  have h2Z : ((2 : ℤ) ^ (k + 1 + 1)) = 2 * (2 ^ (k + 1)) := by exact_mod_cast h2
  nlinarith

private lemma sum_consExp (r : ℕ) (e : ℕ →₀ ℕ) :
    (consExp r e).sum (fun _ c => c) = r + e.sum (fun _ c => c) := by
  rw [consExp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- Map from admissible sequences to Milnor monomial exponents `r_j = i_j - 2 i_{j+1}`. -/
private noncomputable def admToExp : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | a :: L => consExp (a - 2 * L.headD 0) (admToExp L)

private lemma admToExp_deg_and_sum :
    ∀ (I : List ℕ), IsAdmissible I →
      milnorMonoDeg (admToExp I) = I.sum ∧ (admToExp I).sum (fun _ c => c) = excess I
  | [], _ => ⟨milnorMonoDeg_zero, by simp [admToExp, excess]⟩
  | a :: L, h => by
    rcases admToExp_deg_and_sum L (isAdmissible_tail h) with ⟨hdeg, hsum⟩
    rw [admToExp, milnorMonoDeg_consExp, sum_consExp, hdeg, hsum]
    have hsub := excess_cons_sub h
    have hex := excess_cons_ge h
    constructor
    · cases L with
      | nil => simp [excess]
      | cons b L' =>
        have hle := admissible_sum_le_two_mul_head h.2
        have hab : 2 * b ≤ a := h.1
        simp only [List.headD_cons, List.sum_cons, excess] at hle ⊢; omega
    · omega

private lemma milnorMonoDeg_pos_of_ne_zero {e : ℕ →₀ ℕ} (he : e ≠ 0) : 0 < milnorMonoDeg e := by
  have hsupp : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
  rcases hsupp with ⟨k, hk⟩
  have hck : 0 < e k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hxi : 1 ≤ xiDeg (k + 1) := by
    simp only [xiDeg]
    have : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    omega
  have hle : e k * xiDeg (k + 1) ≤ milnorMonoDeg e :=
    Finset.single_le_sum (f := fun j => e j * xiDeg (j + 1)) (fun _ _ => Nat.zero_le _) hk
  have : 1 ≤ e k * xiDeg (k + 1) := Nat.mul_pos hck hxi
  omega

private lemma milnorMonoDeg_tailExp_lt {e : ℕ →₀ ℕ} (he : e ≠ 0) :
    milnorMonoDeg (tailExp e) < milnorMonoDeg e := by
  have h := milnorMonoDeg_consExp (e 0) (tailExp e)
  rw [consExp_tailExp] at h
  by_cases ht : tailExp e = 0
  · rw [ht, milnorMonoDeg_zero]; exact milnorMonoDeg_pos_of_ne_zero he
  · have := milnorMonoDeg_pos_of_ne_zero ht; omega

/-- Inverse map from Milnor monomial exponents `e : ℕ →₀ ℕ` to admissible sequences. -/
private noncomputable def expToAdm (e : ℕ →₀ ℕ) : List ℕ :=
  if h : e = 0 then []
  else
    let L := expToAdm (tailExp e)
    (e 0 + 2 * L.headD 0) :: L
termination_by milnorMonoDeg e
decreasing_by exact milnorMonoDeg_tailExp_lt h

private lemma expToAdm_zero : expToAdm 0 = [] := by rw [expToAdm]; simp

private lemma expToAdm_ne_nil {e : ℕ →₀ ℕ} (he : e ≠ 0) : expToAdm e ≠ [] := by
  rw [expToAdm, dif_neg he]; simp

private lemma expToAdm_admissible (e : ℕ →₀ ℕ) : IsAdmissible (expToAdm e) := by
  rw [expToAdm]; split_ifs with h
  · trivial
  · have ih := expToAdm_admissible (tailExp e)
    cases hL : expToAdm (tailExp e) with
    | nil =>
      have ht0 : tailExp e = 0 := by
        by_contra hne; exact expToAdm_ne_nil hne hL
      have he0 : 0 < e 0 := by
        by_contra h0; apply h; rw [← consExp_tailExp e, ht0, show e 0 = 0 by omega]
        ext k; cases k <;> simp [consExp]
      simpa [IsAdmissible] using he0
    | cons b L' =>
      rw [hL] at ih; exact ⟨by simp, ih⟩
termination_by milnorMonoDeg e
decreasing_by exact milnorMonoDeg_tailExp_lt h

private lemma admToExp_expToAdm (e : ℕ →₀ ℕ) : admToExp (expToAdm e) = e := by
  rw [expToAdm]; split_ifs with h
  · exact h.symm
  · have ih := admToExp_expToAdm (tailExp e)
    simp only [admToExp, Nat.add_sub_cancel, ih, consExp_tailExp]
termination_by milnorMonoDeg e
decreasing_by exact milnorMonoDeg_tailExp_lt h

private lemma expToAdm_admToExp : ∀ (I : List ℕ), IsAdmissible I → expToAdm (admToExp I) = I
  | [], _ => expToAdm_zero
  | a :: L, h => by
    have hne : admToExp (a :: L) ≠ 0 := by
      intro h0
      have hdeg := (admToExp_deg_and_sum (a :: L) h).1
      rw [h0, milnorMonoDeg_zero] at hdeg
      have := isAdmissible_head_pos h; simp at hdeg; omega
    rw [expToAdm, dif_neg hne]
    have htail : tailExp (admToExp (a :: L)) = admToExp L := tailExp_consExp _ _
    have h0 : admToExp (a :: L) 0 = a - 2 * L.headD 0 := consExp_zero _ _
    rw [htail, expToAdm_admToExp L (isAdmissible_tail h), h0]
    dsimp only; congr 1
    cases L with
    | nil => simp
    | cons b L' => have hab : 2 * b ≤ a := h.1; change a - 2 * b + 2 * b = a; omega

/-- Bijection `AdmissibleSeqOfDeg d ≃ MilnorMonoOfDeg d`. -/
noncomputable def admissibleEquivMilnorMono (d : ℕ) :
    AdmissibleSeqOfDeg d ≃ MilnorMonoOfDeg d where
  toFun I := ⟨admToExp I.1, (admToExp_deg_and_sum I.1 I.2.1).1.trans I.2.2⟩
  invFun e := ⟨expToAdm e.1, expToAdm_admissible e.1, by
    have h := (admToExp_deg_and_sum (expToAdm e.1) (expToAdm_admissible e.1)).1
    rw [admToExp_expToAdm] at h; exact h.symm.trans e.2⟩
  left_inv I := Subtype.ext (expToAdm_admToExp I.1 I.2.1)
  right_inv e := Subtype.ext (admToExp_expToAdm e.1)

/-- Monomial basis of `(𝒜_*)_d = milnorDeg d` indexed by `MilnorMonoOfDeg d`. -/
noncomputable def milnorBasis (d : ℕ) :
    Module.Basis (MilnorMonoOfDeg d) (ZMod 2) (milnorDeg d) :=
  Module.Basis.mk
    (v := fun e => ⟨MvPolynomial.monomial e.1 1,
      Eq.mp (congrArg (fun k => MvPolynomial.monomial e.1 (1 : ZMod 2) ∈ milnorDeg k) e.2)
        (monomial_mem_milnorDeg e.1)⟩)
    (by
      rw [linearIndependent_iff']
      intro s g hsum e he
      have hc := congrArg (fun x : milnorDeg d => MvPolynomial.coeff e.1 x.1) hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
        Submodule.coe_zero, MvPolynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single e] at hc
      · simpa using hc
      · intro e' _ hne; rw [if_neg (fun h => hne (Subtype.ext h)), mul_zero]
      · intro hnot; exact absurd he hnot)
    (by
      intro ⟨p, hp⟩ _
      have hp_eq : (⟨p, hp⟩ : milnorDeg d) =
          ∑ e ∈ p.support.attach, MvPolynomial.coeff e.1 p •
            (⟨MvPolynomial.monomial e.1 1,
              Eq.mp (congrArg (fun k => MvPolynomial.monomial e.1 (1 : ZMod 2) ∈ milnorDeg k) (hp e.1 e.2))
                (monomial_mem_milnorDeg e.1)⟩ : milnorDeg d) := by
        apply Subtype.ext
        change p = _
        conv_lhs => rw [MvPolynomial.as_sum p]
        simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact (Finset.sum_attach p.support fun e => MvPolynomial.monomial e (MvPolynomial.coeff e p)).symm
      rw [hp_eq]
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨e.1, hp e.1 e.2⟩, rfl⟩))

/-- Exact `𝔽₂`-dimension match `dim (𝒜_*)_d = dim 𝒜_d` for every degree `d`. -/
theorem finrank_milnorDeg (d : ℕ) :
    Module.finrank (ZMod 2) (milnorDeg d) = Module.finrank (ZMod 2) (steenrodDeg d) := by
  let _ : Fintype (MilnorMonoOfDeg d) := Fintype.ofEquiv (AdmissibleSeqOfDeg d) (admissibleEquivMilnorMono d)
  rw [Module.finrank_eq_card_basis (milnorBasis d), Module.finrank_eq_card_basis (admissibleBasis d),
    Fintype.card_congr (admissibleEquivMilnorMono d).symm]

/-- Sanity check: low-degree dimensions of `milnorDeg` (`dim (𝒜_*)_3 = 2`, `dim (𝒜_*)_6 = 3`). -/
theorem sanity_milnorDeg_dims :
    Module.finrank (ZMod 2) (milnorDeg 0) = 1 ∧
    Module.finrank (ZMod 2) (milnorDeg 3) = 2 ∧
    Module.finrank (ZMod 2) (milnorDeg 6) = 3 := by
  simp only [finrank_milnorDeg, finrank_steenrodDeg_zero, finrank_steenrodDeg_three,
    finrank_steenrodDeg_six, and_self]

end SymmetryPhysics.Topology.GeometricBordism
