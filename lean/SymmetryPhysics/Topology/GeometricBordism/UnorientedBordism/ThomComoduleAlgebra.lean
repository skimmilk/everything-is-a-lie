/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ThomComoduleCore

/-!
# Comodule Algebra Isomorphism `ThomDualAlg ≃ 𝒜_* ⊗ N`

Constructs the non-dyadic polynomial algebra `NonDyadicAlg = 𝔽₂[b_n : n ≠ 2^r - 1]` and proves
that the canonical left `MilnorDualSteenrod`-comodule algebra homomorphism
`thomPhi = (id ⊗ π_N) ∘ ψ : ThomDualAlg →ₐ[ZMod 2] 𝒜_* ⊗ N` is bijective in every degree
(`thomPhiDeg_bijective`) and globally (`thomPhi_bijective`, `thomPhiEquiv`), together with
low-degree sanity witnesses (`dim N_d = 1, 0, 1, 0, 2` for `d = 0, 1, 2, 3, 4`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Non-Dyadic Algebra `N` and Tensor Grading `(𝒜_* ⊗ N)_d` -/

/-- Predicate holding iff `n = 2^r - 1` for some `r ≥ 1`. -/
def IsDyadic (n : ℕ) : Prop := 0 < n ∧ 2 ^ Nat.log 2 (n + 1) = n + 1

instance (n : ℕ) : Decidable (IsDyadic n) :=
  inferInstanceAs (Decidable (0 < n ∧ 2 ^ Nat.log 2 (n + 1) = n + 1))

lemma isDyadic_iff (n : ℕ) : IsDyadic n ↔ ∃ r : ℕ, 1 ≤ r ∧ n = 2 ^ r - 1 := by
  constructor
  · rintro ⟨hn, hlog⟩
    have hr : 1 ≤ Nat.log 2 (n + 1) := by
      by_contra h0; have hz : Nat.log 2 (n + 1) = 0 := by omega
      rw [hz, pow_zero] at hlog; omega
    exact ⟨Nat.log 2 (n + 1), hr, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    have h2 : 2 ≤ 2 ^ r := by
      rw [show r = (r - 1) + 1 by omega, pow_succ]; have := Nat.one_le_two_pow (n := r - 1); omega
    exact ⟨by omega, by rw [show 2 ^ r - 1 + 1 = 2 ^ r by omega, Nat.log_pow (by omega : 1 < 2)]⟩

/-- Indices `k` corresponding to non-dyadic generators `b_{k+1}` (`k + 1 ≠ 2^r - 1`). -/
abbrev NonDyadicIdx := { k : ℕ // ¬ IsDyadic (k + 1) }

/-- Polynomial algebra `N = 𝔽₂[b_n : n ≠ 2^r - 1]` on non-dyadic generators. -/
abbrev NonDyadicAlg := MvPolynomial NonDyadicIdx (ZMod 2)

/-- Weighted degree of a monomial exponent in `NonDyadicAlg`. -/
def nonDyadicMonoDeg (e : NonDyadicIdx →₀ ℕ) : ℕ := e.sum fun k c => c * (k.1 + 1)

lemma nonDyadicMonoDeg_zero : nonDyadicMonoDeg 0 = 0 := by simp [nonDyadicMonoDeg]
lemma nonDyadicMonoDeg_add (e₁ e₂ : NonDyadicIdx →₀ ℕ) :
    nonDyadicMonoDeg (e₁ + e₂) = nonDyadicMonoDeg e₁ + nonDyadicMonoDeg e₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
lemma nonDyadicMonoDeg_single (k : NonDyadicIdx) (c : ℕ) :
    nonDyadicMonoDeg (Finsupp.single k c) = c * (k.1 + 1) :=
  Finsupp.sum_single_index (zero_mul _)

/-- Homogeneous degree-`d` subspace `N_d ⊆ NonDyadicAlg`. -/
def nonDyadicDeg (d : ℕ) : Submodule (ZMod 2) NonDyadicAlg where
  carrier := { p | ∀ e ∈ p.support, nonDyadicMonoDeg e = d }
  zero_mem' := by simp
  add_mem' := fun hp hq e he => (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (hp e) (hq e)
  smul_mem' := fun _ _ hp e he => hp e (MvPolynomial.support_smul he)

abbrev NonDyadicMonoOfDeg (d : ℕ) := { e : NonDyadicIdx →₀ ℕ // nonDyadicMonoDeg e = d }

lemma monomial_mem_nonDyadicDeg (e : NonDyadicIdx →₀ ℕ) :
    MvPolynomial.monomial e (1 : ZMod 2) ∈ nonDyadicDeg (nonDyadicMonoDeg e) := fun s hs => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with h <;> [exact h ▸ rfl; exact absurd rfl hs]

/-- Monomial basis of `𝒜_* ⊗ N`. -/
noncomputable def tensorMonoBasis :
    Module.Basis ((ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ)) (ZMod 2)
      (MilnorDualSteenrod ⊗[ZMod 2] NonDyadicAlg) :=
  (mvMonoBasis ℕ).tensorProduct (mvMonoBasis NonDyadicIdx)

@[simp] lemma tensorMonoBasis_apply (p : (ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ)) :
    tensorMonoBasis p = MvPolynomial.monomial p.1 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial p.2 1 := by
  rcases p with ⟨p₁, p₂⟩; simp [tensorMonoBasis, Module.Basis.tensorProduct_apply]

lemma tensorMonoBasis_repr_tmul (x : MilnorDualSteenrod) (y : NonDyadicAlg)
    (p : (ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ)) :
    tensorMonoBasis.repr (x ⊗ₜ[ZMod 2] y) p = MvPolynomial.coeff p.1 x * MvPolynomial.coeff p.2 y := by
  rw [tensorMonoBasis, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm,
    mvMonoBasis_repr_apply, mvMonoBasis_repr_apply]

/-- Homogeneous degree-`d` subspace `(𝒜_* ⊗ N)_d`. -/
def tensorDeg (d : ℕ) : Submodule (ZMod 2) (MilnorDualSteenrod ⊗[ZMod 2] NonDyadicAlg) where
  carrier := { z | ∀ p ∈ (tensorMonoBasis.repr z).support,
    milnorMonoDeg p.1 + nonDyadicMonoDeg p.2 = d }
  zero_mem' := by simp
  add_mem' := fun hx hy p hp => by
    rw [map_add] at hp; exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hx p) (hy p)
  smul_mem' := fun _ _ hx p hp => by rw [map_smul] at hp; exact hx p (Finsupp.support_smul hp)

abbrev TensorMonoOfDeg (d : ℕ) :=
  { p : (ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ) // milnorMonoDeg p.1 + nonDyadicMonoDeg p.2 = d }

lemma tmul_mem_tensorDeg {p q : ℕ} {x : MilnorDualSteenrod} {y : NonDyadicAlg}
    (hx : x ∈ milnorDeg p) (hy : y ∈ nonDyadicDeg q) : x ⊗ₜ[ZMod 2] y ∈ tensorDeg (p + q) := fun s hs => by
  rw [Finsupp.mem_support_iff, tensorMonoBasis_repr_tmul] at hs
  rw [hx s.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs)),
    hy s.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs))]

lemma tensorMono_mem_tensorDeg (p : (ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ)) :
    tensorMonoBasis p ∈ tensorDeg (milnorMonoDeg p.1 + nonDyadicMonoDeg p.2) := by
  rw [tensorMonoBasis_apply]
  exact tmul_mem_tensorDeg (monomial_mem_milnorDeg p.1) (monomial_mem_nonDyadicDeg p.2)

/-- Monomial basis of `tensorDeg d`. -/
noncomputable def tensorDegBasis (d : ℕ) : Module.Basis (TensorMonoOfDeg d) (ZMod 2) (tensorDeg d) :=
  Module.Basis.mk
    (v := fun p => ⟨tensorMonoBasis p.1, Eq.mp (congrArg (fun k => tensorMonoBasis p.1 ∈ tensorDeg k) p.2) (tensorMono_mem_tensorDeg p.1)⟩)
    (by
      rw [linearIndependent_iff']; intro s g hsum p hp
      have hc := congrArg (fun z : tensorDeg d => tensorMonoBasis.repr z.1 p.1) hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Submodule.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      rw [Finset.sum_eq_single p (fun _ _ hne => by rw [if_neg (fun h => hne (Subtype.ext h)), mul_zero])
        (fun hnot => absurd hp hnot)] at hc; simpa using hc)
    (fun ⟨z, hz⟩ _ => by
      have hz_eq : (⟨z, hz⟩ : tensorDeg d) = ∑ p ∈ (tensorMonoBasis.repr z).support.attach,
          tensorMonoBasis.repr z p.1 • (⟨tensorMonoBasis p.1,
            Eq.mp (congrArg (fun k => tensorMonoBasis p.1 ∈ tensorDeg k) (hz p.1 p.2)) (tensorMono_mem_tensorDeg p.1)⟩ : tensorDeg d) := by
        apply Subtype.ext; change z = _; conv_lhs => rw [← tensorMonoBasis.linearCombination_repr z]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, SetLike.val_smul]
        exact (Finset.sum_attach (tensorMonoBasis.repr z).support fun p => tensorMonoBasis.repr z p • tensorMonoBasis p).symm
      rw [hz_eq]; exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.1, hz p.1 p.2⟩, rfl⟩))

/-! ### Part 2: Degree-Preserving Generator Bijection and Finiteness -/

/-- Degree-preserving bijection between generators of `ThomDualAlg` and `𝒜_* ⊗ N`. -/
def genEquiv : ℕ ≃ ℕ ⊕ NonDyadicIdx where
  toFun k := if h : IsDyadic (k + 1) then Sum.inl (Nat.log 2 (k + 2) - 1) else Sum.inr ⟨k, h⟩
  invFun | Sum.inl r => 2 ^ (r + 1) - 2 | Sum.inr ⟨k, _⟩ => k
  left_inv k := by
    dsimp only; split_ifs with h
    · dsimp only; have hlog := h.2
      have hpos : 1 ≤ Nat.log 2 (k + 2) := by
        by_contra h0; have hz : Nat.log 2 (k + 2) = 0 := by omega
        rw [hz, pow_zero] at hlog; omega
      rw [show Nat.log 2 (k + 2) - 1 + 1 = Nat.log 2 (k + 2) by omega, hlog]; omega
    · rfl
  right_inv x := by
    cases x with
    | inl r =>
      have h2 : 2 ≤ 2 ^ (r + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
      have hdy : IsDyadic (2 ^ (r + 1) - 2 + 1) := (isDyadic_iff _).mpr ⟨r + 1, by omega, by omega⟩
      simp only [dif_pos hdy, show 2 ^ (r + 1) - 2 + 2 = 2 ^ (r + 1) by omega,
        Nat.log_pow (by omega : 1 < 2), Nat.add_sub_cancel]
    | inr k => simp [k.2]

private lemma genEquiv_deg (k : ℕ) :
    (match genEquiv k with | Sum.inl r => xiDeg (r + 1) | Sum.inr j => j.1 + 1) = k + 1 := by
  by_cases h : IsDyadic (k + 1)
  · have hgk : genEquiv k = Sum.inl (Nat.log 2 (k + 2) - 1) := by simp [genEquiv, h]
    rw [hgk]; dsimp only; rw [xiDeg]; have hlog := h.2
    have hpos : 1 ≤ Nat.log 2 (k + 2) := by
      by_contra h0; have hz : Nat.log 2 (k + 2) = 0 := by omega
      rw [hz, pow_zero] at hlog; omega
    rw [show Nat.log 2 (k + 2) - 1 + 1 = Nat.log 2 (k + 2) by omega, hlog]; omega
  · have hgk : genEquiv k = Sum.inr ⟨k, h⟩ := by simp [genEquiv, h]
    rw [hgk]

/-- Degree-`d` monomial bijection `ThomMonoOfDeg d ≃ TensorMonoOfDeg d`. -/
noncomputable def thomMonoEquivTensorMono (d : ℕ) : ThomMonoOfDeg d ≃ TensorMonoOfDeg d := by
  let eF : (ℕ →₀ ℕ) ≃+ (ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ) :=
    (Finsupp.domCongr genEquiv).trans Finsupp.sumFinsuppAddEquivProdFinsupp
  have hdeg : ∀ e : ℕ →₀ ℕ, milnorMonoDeg (eF e).1 + nonDyadicMonoDeg (eF e).2 = thomMonoDeg e := fun e => by
    induction e using Finsupp.induction with
    | zero => simp [eF, milnorMonoDeg_zero, nonDyadicMonoDeg_zero, thomMonoDeg_zero]
    | single_add k c e _ _ ih =>
      rw [map_add, Prod.fst_add, Prod.snd_add, milnorMonoDeg_add, nonDyadicMonoDeg_add, thomMonoDeg_add]
      have hdom : (Finsupp.domCongr genEquiv) (Finsupp.single k c) = Finsupp.single (genEquiv k) c :=
        Finsupp.equivMapDomain_single genEquiv k c
      have hg := genEquiv_deg k
      have h1 : milnorMonoDeg (eF (Finsupp.single k c)).1 + nonDyadicMonoDeg (eF (Finsupp.single k c)).2 =
          thomMonoDeg (Finsupp.single k c) := by
        cases hgk : genEquiv k with
        | inl r =>
          rw [hgk] at hg; dsimp only at hg
          have hp : eF (Finsupp.single k c) = (Finsupp.single r c, 0) :=
            Prod.ext (Finsupp.ext fun _ => by simp [eF, hdom, hgk, Finsupp.sumFinsuppAddEquivProdFinsupp])
              (Finsupp.ext fun _ => by simp [eF, hdom, hgk, Finsupp.sumFinsuppAddEquivProdFinsupp])
          rw [hp, nonDyadicMonoDeg_zero, add_zero, milnorMonoDeg, Finsupp.sum_single_index (zero_mul _), thomMonoDeg_single, hg]
        | inr j =>
          rw [hgk] at hg; dsimp only at hg
          have hp : eF (Finsupp.single k c) = (0, Finsupp.single j c) :=
            Prod.ext (Finsupp.ext fun _ => by simp [eF, hdom, hgk, Finsupp.sumFinsuppAddEquivProdFinsupp])
              (Finsupp.ext fun _ => by simp [eF, hdom, hgk, Finsupp.sumFinsuppAddEquivProdFinsupp])
          rw [hp, milnorMonoDeg_zero, zero_add, nonDyadicMonoDeg_single, thomMonoDeg_single, hg]
      omega
  exact ⟨fun e => ⟨eF e.1, (hdeg e.1).trans e.2⟩,
    fun p => ⟨eF.symm p.1, by have h := hdeg (eF.symm p.1); rw [eF.apply_symm_apply] at h; exact h.symm.trans p.2⟩,
    fun e => Subtype.ext (eF.symm_apply_apply e.1), fun p => Subtype.ext (eF.apply_symm_apply p.1)⟩

instance finite_thomMonoOfDeg (d : ℕ) : Finite (ThomMonoOfDeg d) := by
  have hterm_le : ∀ (e : ThomMonoOfDeg d) (k : ℕ), e.1 k * (k + 1) ≤ d := fun e k => by
    calc e.1 k * (k + 1) ≤ thomMonoDeg e.1 := by
          by_cases hk : k ∈ e.1.support
          · exact Finset.single_le_sum (f := fun j => e.1 j * (j + 1)) (fun _ _ => Nat.zero_le _) hk
          · rw [Finsupp.notMem_support_iff.mp hk, zero_mul]; exact Nat.zero_le _
      _ = d := e.2
  let f : ThomMonoOfDeg d → (Fin d → Fin (d + 1)) := fun e i =>
    ⟨e.1 i.1, by have h1 := hterm_le e i.1; have h2 := Nat.le_mul_of_pos_right (e.1 i.1) (by omega : 0 < i.1 + 1); omega⟩
  refine Finite.of_injective f fun e₁ e₂ h => Subtype.ext (Finsupp.ext fun k => ?_)
  by_cases hk : k < d
  · exact congrArg Fin.val (congrFun h ⟨k, hk⟩)
  · have h0 : ∀ e : ThomMonoOfDeg d, e.1 k = 0 := fun e => by
      by_contra hne; have := hterm_le e k; have := Nat.mul_le_mul_right (k + 1) (Nat.pos_of_ne_zero hne); omega
    rw [h0 e₁, h0 e₂]

instance finite_tensorMonoOfDeg (d : ℕ) : Finite (TensorMonoOfDeg d) :=
  Finite.of_equiv (ThomMonoOfDeg d) (thomMonoEquivTensorMono d)

instance finite_nonDyadicMonoOfDeg (d : ℕ) : Finite (NonDyadicMonoOfDeg d) :=
  Finite.of_injective (fun e : NonDyadicMonoOfDeg d =>
    (⟨(0, e.1), by rw [milnorMonoDeg_zero, zero_add, e.2]⟩ : TensorMonoOfDeg d))
    (fun _ _ h => Subtype.ext (congrArg (fun p : TensorMonoOfDeg d => p.1.2) h))

/-! ### Part 3: The Left `𝒜_*`-Comodule Algebra Isomorphism `thomPhi : A ≃ 𝒜_* ⊗ N` -/

/-- Algebra projection `π_N : ThomDualAlg →ₐ[ZMod 2] NonDyadicAlg` killing `b_{2^r - 1}`. -/
noncomputable def projNonDyadic : ThomDualAlg →ₐ[ZMod 2] NonDyadicAlg :=
  MvPolynomial.aeval fun k => if h : IsDyadic (k + 1) then 0 else MvPolynomial.X ⟨k, h⟩

lemma projNonDyadic_bGen (n : ℕ) : projNonDyadic (bGen n) ∈ nonDyadicDeg n := by
  cases n with
  | zero =>
    rw [bGen_zero, map_one]
    simpa [nonDyadicMonoDeg_zero, MvPolynomial.monomial_zero'] using monomial_mem_nonDyadicDeg 0
  | succ k =>
    simp only [bGen_succ, projNonDyadic, MvPolynomial.aeval_X]; split_ifs with h
    · exact Submodule.zero_mem _
    · have hm := monomial_mem_nonDyadicDeg (Finsupp.single ⟨k, h⟩ 1)
      rw [nonDyadicMonoDeg_single, one_mul] at hm; simpa [MvPolynomial.X] using hm

/-- Canonical map `Φ = (id ⊗ π_N) ∘ ψ : ThomDualAlg →ₐ[ZMod 2] 𝒜_* ⊗ N`. -/
noncomputable def thomPhi : ThomDualAlg →ₐ[ZMod 2] (MilnorDualSteenrod ⊗[ZMod 2] NonDyadicAlg) :=
  (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) projNonDyadic).comp thomCoact

lemma thomPhi_bGen (n : ℕ) : thomPhi (bGen n) =
    ∑ j ∈ Finset.range (n + 1), thomSeriesPow (j + 1) (n + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j) := by
  simp only [thomPhi, AlgHom.comp_apply, thomCoact_bGen, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- `thomPhi` is a left `𝒜_*`-comodule algebra homomorphism. -/
theorem thomPhi_comodule :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) MilnorDualSteenrod MilnorDualSteenrod NonDyadicAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) NonDyadicAlg)).comp thomPhi) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomPhi).comp thomCoact := by
  apply MvPolynomial.algHom_ext; intro k; set n := k + 1
  change (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) MilnorDualSteenrod MilnorDualSteenrod NonDyadicAlg).toAlgHom
    ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) NonDyadicAlg)) (thomPhi (bGen n))) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomPhi) (thomCoact (bGen n))
  rw [thomPhi_bGen n, thomCoact_bGen n, map_sum, map_sum, map_sum]
  have hLHS : ∀ j ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) MilnorDualSteenrod MilnorDualSteenrod NonDyadicAlg).toAlgHom
        ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) NonDyadicAlg))
          (thomSeriesPow (j + 1) (n + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j))) =
      ∑ i ∈ Finset.range (n + 1), thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2]
        (thomSeriesPow (j + 1) (i + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j)) := fun j _ => by
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCoprod_thomSeriesPow (j + 1) (n + 1),
      Finset.sum_range_succ', thomSeriesPow_eq_zero_of_lt (Nat.succ_pos j), TensorProduct.tmul_zero, add_zero,
      TensorProduct.sum_tmul, map_sum]; rfl
  have hRHS : ∀ i ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) thomPhi)
        (thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2] bGen i) =
      ∑ j ∈ Finset.range (n + 1), thomSeriesPow (i + 1) (n + 1) ⊗ₜ[ZMod 2]
        (thomSeriesPow (j + 1) (i + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j)) := fun i hi => by
    rw [Finset.mem_range] at hi; rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, thomPhi_bGen i, TensorProduct.tmul_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => by
      rw [Finset.mem_range] at hnot; rw [thomSeriesPow_eq_zero_of_lt (by omega : i + 1 < j + 1), TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS, Finset.sum_comm]

lemma thomPhi_mem_tensorDeg {d : ℕ} {y : ThomDualAlg} (hy : y ∈ thomDualDeg d) :
    thomPhi y ∈ tensorDeg d := by
  have hproj : ∀ {q : ℕ} {v : ThomDualAlg}, v ∈ thomDualDeg q → projNonDyadic v ∈ nonDyadicDeg q := fun {q} {v} hv => by
    rw [MvPolynomial.as_sum v, map_sum]; refine Submodule.sum_mem _ fun e he => ?_
    rw [show MvPolynomial.monomial e (MvPolynomial.coeff e v) = MvPolynomial.coeff e v • MvPolynomial.monomial e 1 by simp [MvPolynomial.smul_monomial], map_smul]
    refine Submodule.smul_mem _ _ ?_; rw [← hv e he]; clear q v hv he
    induction e using Finsupp.induction with
    | zero => simpa [MvPolynomial.monomial_zero', thomMonoDeg_zero, nonDyadicMonoDeg_zero] using monomial_mem_nonDyadicDeg 0
    | single_add k c e hk hc ih =>
      clear hk hc; induction c with
      | zero => simpa using ih
      | succ c' ihc =>
        have hmul : MvPolynomial.monomial (Finsupp.single k (c' + 1) + e) (1 : ZMod 2) =
            bGen (k + 1) * MvPolynomial.monomial (Finsupp.single k c' + e) 1 := by
          rw [bGen_succ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← add_assoc, ← Finsupp.single_add, add_comm 1 c']
        have hdeg : thomMonoDeg (Finsupp.single k (c' + 1) + e) = (k + 1) + thomMonoDeg (Finsupp.single k c' + e) := by
          rw [thomMonoDeg_add, thomMonoDeg_add, thomMonoDeg_single, thomMonoDeg_single]; ring
        rw [hmul, map_mul, hdeg]; intro s hs
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        rw [nonDyadicMonoDeg_add, projNonDyadic_bGen (k + 1) s₁ hs₁, ihc s₂ hs₂]
  have hgr := thomCoact_mem_graded hy
  change Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) projNonDyadic (thomCoact y) ∈ _
  generalize thomCoact y = w at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem _ hz => rcases hz with ⟨_, _, _, _, hsum, hu, hv, rfl⟩; rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hsum]; exact tmul_mem_tensorDeg hu (hproj hv)
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | smul _ _ _ ihs => rw [map_smul]; exact Submodule.smul_mem _ _ ihs

/-- Degree-`d` restriction `thomPhiDeg d : A_d →ₗ[ZMod 2] (𝒜_* ⊗ N)_d`. -/
noncomputable def thomPhiDeg (d : ℕ) : thomDualDeg d →ₗ[ZMod 2] tensorDeg d where
  toFun y := ⟨thomPhi y.1, thomPhi_mem_tensorDeg y.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma thomPhiDeg_surjective_aux :
    ∀ d : ℕ, ∀ z ∈ tensorDeg d, ∃ y ∈ thomDualDeg d, thomPhi y = z := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    let S := Submodule.map thomPhi.toLinearMap (thomDualDeg d)
    have hmulS : ∀ {d₁ d₂ : ℕ} {z₁ z₂}, d₁ + d₂ = d → d₁ < d → d₂ < d →
        z₁ ∈ tensorDeg d₁ → z₂ ∈ tensorDeg d₂ → z₁ * z₂ ∈ S := fun hsum h1 h2 hz₁ hz₂ => by
      rcases ih _ h1 _ hz₁ with ⟨y₁, hy₁, rfl⟩; rcases ih _ h2 _ hz₂ with ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ * y₂, hsum ▸ mul_mem_thomDualDeg hy₁ hy₂, map_mul thomPhi y₁ y₂⟩
    have hmid : ∑ j ∈ Finset.Ico 1 d, thomSeriesPow (j + 1) (d + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j) ∈ S :=
      Submodule.sum_mem _ fun j hj => by
        rw [Finset.mem_Ico] at hj
        rw [show thomSeriesPow (j + 1) (d + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j) =
          (thomSeriesPow (j + 1) (d + 1) ⊗ₜ[ZMod 2] (1 : NonDyadicAlg)) *
            ((1 : MilnorDualSteenrod) ⊗ₜ[ZMod 2] projNonDyadic (bGen j)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
        refine hmulS (d₁ := d - j) (d₂ := j) (by omega) (by omega) (by omega) ?_ ?_
        · have h1 := tmul_mem_tensorDeg
            (by simpa [Nat.succ_sub_succ_eq_sub] using thomSeriesPow_mem_milnorDeg (by omega : j + 1 ≤ d + 1))
            (by simpa [nonDyadicMonoDeg_zero, MvPolynomial.monomial_zero'] using monomial_mem_nonDyadicDeg 0)
          rwa [add_zero] at h1
        · have h2 := tmul_mem_tensorDeg one_mem_milnorDeg (projNonDyadic_bGen j)
          rwa [zero_add] at h2
    have hIco : ∀ (n : ℕ) (f : ℕ → MilnorDualSteenrod ⊗[ZMod 2] NonDyadicAlg),
        ∑ i ∈ Finset.range n, f (i + 1) = ∑ j ∈ Finset.Ico 1 (n + 1), f j := fun n f =>
      Finset.sum_bij (fun i _ => i + 1)
        (fun i hi => Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by rw [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
          by rw [Finset.mem_Ico] at hj; omega⟩) (fun _ _ => rfl)
    have hpos1 : ∀ e₁ : ℕ →₀ ℕ, e₁ ≠ 0 → 0 < milnorMonoDeg e₁ := fun e₁ h => by
      rcases Finsupp.support_nonempty_iff.mpr h with ⟨r, hr⟩
      have hxi : 0 < xiDeg (r + 1) := by simp only [xiDeg]; rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)) hxi)
        (Finset.single_le_sum (f := fun j => e₁ j * xiDeg (j + 1)) (fun _ _ => Nat.zero_le _) hr)
    have hpos2 : ∀ e₂ : NonDyadicIdx →₀ ℕ, e₂ ≠ 0 → 0 < nonDyadicMonoDeg e₂ := fun e₂ h => by
      rcases Finsupp.support_nonempty_iff.mpr h with ⟨k, hk⟩
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)) (Nat.succ_pos _))
        (Finset.single_le_sum (f := fun j => e₂ j * (j.1 + 1)) (fun _ _ => Nat.zero_le _) hk)
    have hmono : ∀ (e₁ : ℕ →₀ ℕ) (e₂ : NonDyadicIdx →₀ ℕ), milnorMonoDeg e₁ + nonDyadicMonoDeg e₂ = d →
        MvPolynomial.monomial e₁ 1 ⊗ₜ[ZMod 2] MvPolynomial.monomial e₂ 1 ∈ S := fun e₁ e₂ hsum => by
      by_cases h1 : e₁ = 0
      · by_cases h2 : e₂ = 0
        · subst h1 h2; rw [milnorMonoDeg_zero, nonDyadicMonoDeg_zero] at hsum; subst hsum
          exact ⟨1, one_mem_thomDualDeg, by simp [MvPolynomial.monomial_zero', Algebra.TensorProduct.one_def]⟩
        · subst h1; rw [milnorMonoDeg_zero, zero_add] at hsum
          rcases Finsupp.support_nonempty_iff.mpr h2 with ⟨k, hk⟩
          let e₂' := e₂ - Finsupp.single k 1
          have he₂ : e₂ = Finsupp.single k 1 + e₂' := Finsupp.ext fun j => by
            by_cases hj : j = k
            · subst hj; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk); simp [e₂']; omega
            · simp [e₂', hj]
          by_cases h2' : e₂' = 0
          · rw [h2', add_zero] at he₂; subst he₂; rw [nonDyadicMonoDeg_single, one_mul] at hsum
            have h0 : xiSeriesCoeff (k.1 + 1 + 1) = 0 := xiSeriesCoeff_eq_zero_of_not_pow2 fun r hr => by
              apply k.2; rw [isDyadic_iff]
              have hr1 : 1 ≤ r := by
                by_contra h0
                have hz : r = 0 := by omega
                rw [hz, pow_zero] at hr; omega
              exact ⟨r, hr1, by omega⟩
            have htop : projNonDyadic (bGen (k.1 + 1)) = MvPolynomial.X k := by
              rw [bGen_succ, projNonDyadic, MvPolynomial.aeval_X, dif_neg k.2]
            have hsplit : thomPhi (bGen d) = (1 : MilnorDualSteenrod) ⊗ₜ[ZMod 2] MvPolynomial.X k +
                ∑ j ∈ Finset.Ico 1 d, thomSeriesPow (j + 1) (d + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j) := by
              rw [show d = k.1 + 1 from hsum.symm, thomPhi_bGen, Finset.sum_range_succ, Finset.sum_range_succ',
                thomSeriesPow_self, thomSeriesPow_one, h0, TensorProduct.zero_tmul, add_zero, htop, add_comm]
              congr 1; exact hIco k.1 (fun j => thomSeriesPow (j + 1) (k.1 + 1 + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j))
            have hsub := sub_mem (⟨bGen d, bGen_mem_thomDualDeg d, rfl⟩ : thomPhi (bGen d) ∈ S) hmid
            rw [hsplit, add_sub_cancel_right] at hsub; simpa [MvPolynomial.monomial_zero', MvPolynomial.X] using hsub
          · have hfac : (MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : ZMod 2)) ⊗ₜ[ZMod 2] MvPolynomial.monomial e₂ (1 : ZMod 2) =
                (MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial (Finsupp.single k 1) (1 : ZMod 2)) *
                  (MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial e₂' (1 : ZMod 2)) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, zero_add, one_mul, ← he₂]
            rw [hfac]
            have hdeg' : nonDyadicMonoDeg (Finsupp.single k 1) + nonDyadicMonoDeg e₂' = d := by rw [← nonDyadicMonoDeg_add, ← he₂, hsum]
            have hp1 : 0 < nonDyadicMonoDeg (Finsupp.single k 1) := by rw [nonDyadicMonoDeg_single]; omega
            have hp2 := hpos2 e₂' h2'
            exact hmulS hdeg' (by omega) (by omega)
              (by simpa [milnorMonoDeg_zero] using tensorMono_mem_tensorDeg (0, Finsupp.single k 1))
              (by simpa [milnorMonoDeg_zero] using tensorMono_mem_tensorDeg (0, e₂'))
      · by_cases h2 : e₂ = 0
        · subst h2; rw [nonDyadicMonoDeg_zero, add_zero] at hsum
          rcases Finsupp.support_nonempty_iff.mpr h1 with ⟨r, hr⟩
          let e₁' := e₁ - Finsupp.single r 1
          have he₁ : e₁ = Finsupp.single r 1 + e₁' := Finsupp.ext fun j => by
            by_cases hj : j = r
            · subst hj; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr); simp [e₁']; omega
            · simp [e₁', hj]
          by_cases h1' : e₁' = 0
          · rw [h1', add_zero] at he₁; subst he₁
            have hdeg_r : milnorMonoDeg (Finsupp.single r 1) = xiDeg (r + 1) := by rw [milnorMonoDeg, Finsupp.sum_single_index (zero_mul _), one_mul]
            rw [hdeg_r] at hsum; have hdy : IsDyadic d := (isDyadic_iff d).mpr ⟨r + 1, by omega, hsum.symm⟩
            have hd_pos : 0 < d := hdy.1
            have hpow : d - 1 + 1 + 1 = 2 ^ (r + 1) := by rw [show d - 1 + 1 = d by omega, ← hsum, xiDeg]; have := Nat.one_le_two_pow (n := r + 1); omega
            have hxi : xiSeriesCoeff (d - 1 + 1 + 1) = xiGen (r + 1) := by rw [hpow, xiSeriesCoeff_two_pow]
            have htop : projNonDyadic (bGen (d - 1 + 1)) = 0 := by rw [bGen_succ, projNonDyadic, MvPolynomial.aeval_X, dif_pos (by rwa [show d - 1 + 1 = d by omega])]
            have hsplit : thomPhi (bGen d) = xiGen (r + 1) ⊗ₜ[ZMod 2] (1 : NonDyadicAlg) +
                ∑ j ∈ Finset.Ico 1 d, thomSeriesPow (j + 1) (d + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j) := by
              rw [show d = (d - 1) + 1 by omega, thomPhi_bGen, Finset.sum_range_succ, Finset.sum_range_succ',
                thomSeriesPow_self, thomSeriesPow_one, hxi, htop, TensorProduct.tmul_zero,
                add_zero, bGen_zero, map_one, add_comm]
              congr 1; exact hIco (d - 1) (fun j => thomSeriesPow (j + 1) (d - 1 + 1 + 1) ⊗ₜ[ZMod 2] projNonDyadic (bGen j))
            have hsub := sub_mem (⟨bGen d, bGen_mem_thomDualDeg d, rfl⟩ : thomPhi (bGen d) ∈ S) hmid
            rw [hsplit, add_sub_cancel_right] at hsub; simpa [MvPolynomial.monomial_zero', xiGen, MvPolynomial.X] using hsub
          · have hfac : (MvPolynomial.monomial e₁ (1 : ZMod 2)) ⊗ₜ[ZMod 2] MvPolynomial.monomial (0 : NonDyadicIdx →₀ ℕ) (1 : ZMod 2) =
                (MvPolynomial.monomial (Finsupp.single r 1) (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial (0 : NonDyadicIdx →₀ ℕ) (1 : ZMod 2)) *
                  (MvPolynomial.monomial e₁' (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial (0 : NonDyadicIdx →₀ ℕ) (1 : ZMod 2)) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, zero_add, one_mul, ← he₁]
            rw [hfac]
            have hdeg' : milnorMonoDeg (Finsupp.single r 1) + milnorMonoDeg e₁' = d := by rw [← milnorMonoDeg_add, ← he₁, hsum]
            have hp1 : 0 < milnorMonoDeg (Finsupp.single r 1) := by
              rw [milnorMonoDeg, Finsupp.sum_single_index (zero_mul _), one_mul, xiDeg, pow_succ]; have := Nat.one_le_two_pow (n := r); omega
            have hp2 := hpos1 e₁' h1'
            exact hmulS hdeg' (by omega) (by omega)
              (by simpa [nonDyadicMonoDeg_zero] using tensorMono_mem_tensorDeg (Finsupp.single r 1, 0))
              (by simpa [nonDyadicMonoDeg_zero] using tensorMono_mem_tensorDeg (e₁', 0))
        · have hfac : (MvPolynomial.monomial e₁ (1 : ZMod 2)) ⊗ₜ[ZMod 2] MvPolynomial.monomial e₂ (1 : ZMod 2) =
              (MvPolynomial.monomial e₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial (0 : NonDyadicIdx →₀ ℕ) (1 : ZMod 2)) *
                (MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : ZMod 2) ⊗ₜ[ZMod 2] MvPolynomial.monomial e₂ (1 : ZMod 2)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, add_zero, zero_add, one_mul]
          rw [hfac]; have hp1 := hpos1 e₁ h1; have hp2 := hpos2 e₂ h2
          exact hmulS hsum (by omega) (by omega)
            (by simpa [nonDyadicMonoDeg_zero] using tensorMono_mem_tensorDeg (e₁, 0))
            (by simpa [milnorMonoDeg_zero] using tensorMono_mem_tensorDeg (0, e₂))
    intro z hz
    have hz_exp : z = ∑ p ∈ (tensorMonoBasis.repr z).support, tensorMonoBasis.repr z p • tensorMonoBasis p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (tensorMonoBasis.linearCombination_repr z).symm
    change z ∈ S; rw [hz_exp]
    exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (by rw [tensorMonoBasis_apply]; exact hmono p.1 p.2 (hz p hp))

/-- **Degree-`d` Comodule Isomorphism:** `thomPhiDeg d : A_d →ₗ (𝒜_* ⊗ N)_d` is bijective. -/
theorem thomPhiDeg_bijective (d : ℕ) : Function.Bijective (thomPhiDeg d) := by
  have hsurj : Function.Surjective (thomPhiDeg d) := fun ⟨z, hz⟩ => by
    rcases thomPhiDeg_surjective_aux d z hz with ⟨y, hy, hyz⟩; exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  let e1 := (thomDualBasis d).equivFun.toEquiv
  let e2 := (tensorDegBasis d).equivFun.toEquiv.trans
    (Equiv.arrowCongr (thomMonoEquivTensorMono d).symm (Equiv.refl (ZMod 2)))
  let g := e2 ∘ thomPhiDeg d ∘ e1.symm
  have hgbij := Finite.surjective_iff_bijective.mp (e2.surjective.comp (hsurj.comp e1.symm.surjective))
  rw [show thomPhiDeg d = e2.symm ∘ g ∘ e1 from funext fun x => by simp [g]]
  exact e2.symm.bijective.comp (hgbij.comp e1.bijective)

/-- Degree-`d` linear equivalence `A_d ≃ₗ[ZMod 2] (𝒜_* ⊗ N)_d`. -/
noncomputable def thomPhiDegEquiv (d : ℕ) : thomDualDeg d ≃ₗ[ZMod 2] tensorDeg d :=
  LinearEquiv.ofBijective (thomPhiDeg d) (thomPhiDeg_bijective d)

/-- **Global Comodule Algebra Isomorphism:** `thomPhi : ThomDualAlg →ₐ 𝒜_* ⊗ N` is bijective. -/
theorem thomPhi_bijective : Function.Bijective thomPhi := by
  constructor
  · intro x y hxy
    suffices h0 : ∀ z : ThomDualAlg, thomPhi z = 0 → z = 0 from sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, hxy, sub_self]))
    intro z hz; ext e; rw [MvPolynomial.coeff_zero]; let d := thomMonoDeg e
    let z_d : ThomDualAlg := ∑ s ∈ z.support.filter (fun s => thomMonoDeg s = d), MvPolynomial.monomial s (MvPolynomial.coeff s z)
    have hz_d_mem : z_d ∈ thomDualDeg d := Submodule.sum_mem _ fun s hs => by
      rw [show MvPolynomial.monomial s (MvPolynomial.coeff s z) = MvPolynomial.coeff s z • MvPolynomial.monomial s 1 by simp [MvPolynomial.smul_monomial]]
      exact Submodule.smul_mem _ _ ((Finset.mem_filter.mp hs).2 ▸ monomial_mem_thomDualDeg s)
    have hphi_d : thomPhi z_d = 0 := by
      apply tensorMonoBasis.repr.injective; ext p; rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hp : milnorMonoDeg p.1 + nonDyadicMonoDeg p.2 = d
      · have htot : tensorMonoBasis.repr (thomPhi z) p = 0 := by rw [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        conv_lhs at htot => rw [MvPolynomial.as_sum z]
        rw [map_sum, map_sum, Finsupp.finsetSum_apply, ← Finset.sum_filter_add_sum_filter_not z.support (fun s => thomMonoDeg s = d)] at htot
        have h2 : ∑ s ∈ z.support.filter (fun s => ¬thomMonoDeg s = d),
            tensorMonoBasis.repr (thomPhi (MvPolynomial.monomial s (MvPolynomial.coeff s z))) p = 0 :=
          Finset.sum_eq_zero fun s hs => by
            have hm : MvPolynomial.monomial s (MvPolynomial.coeff s z) ∈ thomDualDeg (thomMonoDeg s) := by
              rw [show MvPolynomial.monomial s (MvPolynomial.coeff s z) = MvPolynomial.coeff s z • MvPolynomial.monomial s 1 by simp [MvPolynomial.smul_monomial]]
              exact Submodule.smul_mem _ _ (monomial_mem_thomDualDeg s)
            by_contra hnz; exact (Finset.mem_filter.mp hs).2 (((thomPhi_mem_tensorDeg hm) p (Finsupp.mem_support_iff.mpr hnz)).symm.trans hp)
        rw [h2, add_zero] at htot; simpa [z_d, map_sum, Finsupp.finsetSum_apply] using htot
      · by_contra hnz; exact hp ((thomPhi_mem_tensorDeg hz_d_mem) p (Finsupp.mem_support_iff.mpr hnz))
    have hce := congrArg (fun x : thomDualDeg d => MvPolynomial.coeff e x.1)
      ((thomPhiDeg_bijective d).1 (Subtype.ext hphi_d : thomPhiDeg d ⟨z_d, hz_d_mem⟩ = thomPhiDeg d 0))
    simp only [Submodule.coe_zero, MvPolynomial.coeff_zero, z_d, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hce
    rw [Finset.sum_ite_eq'] at hce; split_ifs at hce with hmem
    · exact hce
    · by_cases hs : e ∈ z.support
      · exact absurd (Finset.mem_filter.mpr ⟨hs, (rfl : thomMonoDeg e = d)⟩) hmem
      · exact MvPolynomial.notMem_support_iff.mp hs
  · intro z; rw [← tensorMonoBasis.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    suffices h : ∀ s : Finset ((ℕ →₀ ℕ) × (NonDyadicIdx →₀ ℕ)),
        ∃ y : ThomDualAlg, thomPhi y = ∑ p ∈ s, tensorMonoBasis.repr z p • tensorMonoBasis p from h _
    intro s; classical induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert p s hp ih =>
      rcases ih with ⟨y, hy⟩
      rcases thomPhiDeg_surjective_aux (milnorMonoDeg p.1 + nonDyadicMonoDeg p.2) (tensorMonoBasis p) (tensorMono_mem_tensorDeg p) with ⟨yp, _, hyp⟩
      exact ⟨tensorMonoBasis.repr z p • yp + y, by rw [Finset.sum_insert hp, map_add, map_smul, hyp, hy]⟩

/-- Global algebra equivalence `ThomDualAlg ≃ₐ[ZMod 2] 𝒜_* ⊗ N`. -/
noncomputable def thomPhiEquiv : ThomDualAlg ≃ₐ[ZMod 2] (MilnorDualSteenrod ⊗[ZMod 2] NonDyadicAlg) :=
  AlgEquiv.ofBijective thomPhi thomPhi_bijective

/-! ### Part 4: Low-Degree Non-Vacuous Sanity Checks -/

/-- Exact cardinalities of non-dyadic monomials in degrees `0..4`: `1, 0, 1, 0, 2`. -/
theorem nonDyadic_card_low :
    Nat.card (NonDyadicMonoOfDeg 0) = 1 ∧ Nat.card (NonDyadicMonoOfDeg 1) = 0 ∧
    Nat.card (NonDyadicMonoOfDeg 2) = 1 ∧ Nat.card (NonDyadicMonoOfDeg 3) = 0 ∧
    Nat.card (NonDyadicMonoOfDeg 4) = 2 := by
  have h1 : IsDyadic 1 := (isDyadic_iff 1).mpr ⟨1, le_rfl, rfl⟩
  have h3 : IsDyadic 3 := (isDyadic_iff 3).mpr ⟨2, by omega, rfl⟩
  have h2 : ¬ IsDyadic 2 := fun h => by
    rcases (isDyadic_iff 2).mp h with ⟨_ | _ | r', _, hr⟩ <;> [omega; omega; skip]
    have : 4 ≤ 2 ^ (r' + 2) := by rw [pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := r'); omega
    omega
  have h4 : ¬ IsDyadic 4 := fun h => by
    rcases (isDyadic_iff 4).mp h with ⟨_ | _ | _ | r', _, hr⟩ <;> [omega; omega; omega; skip]
    have : 8 ≤ 2 ^ (r' + 3) := by rw [pow_succ, pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := r'); omega
    omega
  let k2 : NonDyadicIdx := ⟨1, h2⟩; let k4 : NonDyadicIdx := ⟨3, h4⟩
  have hbound : ∀ {d : ℕ} (e : NonDyadicMonoOfDeg d) (k : NonDyadicIdx), k.1 + 1 > d → e.1 k = 0 := fun e k hk => by
    by_contra hne
    have h1 := Finset.single_le_sum (f := fun j => e.1 j * (j.1 + 1)) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
    have h2 : ∑ j ∈ e.1.support, e.1 j * (j.1 + 1) = _ := e.2
    have h3 := Nat.mul_le_mul_right (k.1 + 1) (Nat.pos_of_ne_zero hne); omega
  have hne013 : ∀ k : NonDyadicIdx, k.1 ≠ 0 ∧ k.1 ≠ 2 := fun k => ⟨fun h => k.2 (h ▸ h1), fun h => k.2 (h ▸ h3)⟩
  have hsing : ∀ {d : ℕ} (hd : d ≤ 3) (e : NonDyadicMonoOfDeg d), e.1 = Finsupp.single k2 (e.1 k2) := fun {d} hd e =>
    Finsupp.ext fun k => by
      by_cases hk : k = k2
      · subst hk; simp
      · rw [Finsupp.single_eq_of_ne hk]; have hjk : k.1 ≠ 1 := fun h => hk (Subtype.ext h)
        by_cases hgt : k.1 + 1 > d <;> [exact hbound e k hgt; (have := hne013 k; omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Unique (NonDyadicMonoOfDeg 0) := ⟨⟨⟨0, nonDyadicMonoDeg_zero⟩⟩, fun e => Subtype.ext (Finsupp.ext fun k => hbound e k (Nat.succ_pos _))⟩
    exact Nat.card_unique
  · have : IsEmpty (NonDyadicMonoOfDeg 1) := ⟨fun e => by
      have he := hsing (by omega) e; have h0 := e.2; rw [he, nonDyadicMonoDeg_single] at h0; dsimp [k2] at h0; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  · have : Unique (NonDyadicMonoOfDeg 2) := ⟨⟨⟨Finsupp.single k2 1, by rw [nonDyadicMonoDeg_single]; rfl⟩⟩, fun e => Subtype.ext (by
      have he := hsing (by omega) e; have h0 := e.2; rw [he, nonDyadicMonoDeg_single] at h0
      have h2eq : e.1 k2 * 2 = 2 := h0; rw [he, show e.1 k2 = 1 by omega]; rfl)⟩
    exact Nat.card_unique
  · have : IsEmpty (NonDyadicMonoOfDeg 3) := ⟨fun e => by
      have he := hsing (by omega) e; have h0 := e.2; rw [he, nonDyadicMonoDeg_single] at h0; dsimp [k2] at h0; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  · let eA : NonDyadicMonoOfDeg 4 := ⟨Finsupp.single k4 1, by rw [nonDyadicMonoDeg_single]; rfl⟩
    let eB : NonDyadicMonoOfDeg 4 := ⟨Finsupp.single k2 2, by rw [nonDyadicMonoDeg_single]; rfl⟩
    have hAB : eA ≠ eB := fun h => by have h1 := congrArg (fun x : NonDyadicMonoOfDeg 4 => x.1 k4) h; simp [eA, eB, k2, k4] at h1
    let eqv : NonDyadicMonoOfDeg 4 ≃ Bool :=
      ⟨fun e => decide (e = eA), fun b => if b then eA else eB, fun e => by
        have he : e.1 = Finsupp.single k2 (e.1 k2) + Finsupp.single k4 (e.1 k4) := Finsupp.ext fun k => by
          by_cases h1' : k = k2
          · subst h1'; simp [k2, k4]
          · by_cases h2' : k = k4
            · subst h2'; simp [k2, k4]
            · have hk1 : k.1 ≠ 1 := fun h => h1' (Subtype.ext h); have hk3 : k.1 ≠ 3 := fun h => h2' (Subtype.ext h)
              have h0 : e.1 k = 0 := by by_cases hgt : k.1 + 1 > 4 <;> [exact hbound e k hgt; (have := hne013 k; omega)]
              simp [Finsupp.single_eq_of_ne h1', Finsupp.single_eq_of_ne h2', h0]
        have hdeg : e.1 k2 * 2 + e.1 k4 * 4 = 4 := by
          have h0 := e.2; rw [he, nonDyadicMonoDeg_add, nonDyadicMonoDeg_single, nonDyadicMonoDeg_single] at h0
          dsimp [k2, k4] at h0; exact h0
        by_cases h4v : e.1 k4 = 1
        · have : e = eA := Subtype.ext (by rw [he, show e.1 k2 = 0 by omega, h4v]; simp [eA]); simp [this]
        · have : e = eB := Subtype.ext (by rw [he, show e.1 k2 = 2 by omega, show e.1 k4 = 0 by omega]; simp [eB]); simp [this, hAB.symm],
       fun b => by cases b <;> simp [hAB.symm]⟩
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Sanity check: low-degree coaction formulas and non-dyadic dimensions `1, 0, 1, 0, 2`. -/
theorem sanity_thom_comodule_low :
    thomCoact (bGen 1) = xiGen 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] bGen 1 ∧
    thomCoact (bGen 2) = 1 ⊗ₜ[ZMod 2] bGen 2 ∧
    Nat.card (NonDyadicMonoOfDeg 0) = 1 ∧ Nat.card (NonDyadicMonoOfDeg 1) = 0 ∧
    Nat.card (NonDyadicMonoOfDeg 2) = 1 ∧ Nat.card (NonDyadicMonoOfDeg 3) = 0 ∧
    Nat.card (NonDyadicMonoOfDeg 4) = 2 := by
  have hxi2 : xiSeriesCoeff 2 = xiGen 1 := xiSeriesCoeff_two_pow 1
  refine ⟨?_, ?_, nonDyadic_card_low.1, nonDyadic_card_low.2.1, nonDyadic_card_low.2.2.1,
    nonDyadic_card_low.2.2.2.1, nonDyadic_card_low.2.2.2.2⟩
  · rw [thomCoact_bGen 1, Finset.sum_range_succ, Finset.sum_range_one, thomSeriesPow_one,
      thomSeriesPow_self, bGen_zero, show (1 + 1 : ℕ) = 2 from rfl, hxi2]
  · rw [thomCoact_bGen 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, thomSeriesPow_one, thomSeriesPow_self]
    have h3 : xiSeriesCoeff 3 = 0 := xiSeriesCoeff_eq_zero_of_not_pow2 fun r hr => by
      rcases r with _ | _ | r'' <;> [omega; omega; skip]
      have : 4 ≤ 2 ^ (r'' + 2) := by rw [pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := r''); omega
      omega
    have h23 : thomSeriesPow 2 3 = 0 := by
      rw [thomSeriesPow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
        thomSeriesPow_one, xiSeriesCoeff_zero, xiSeriesCoeff_one, mul_zero, add_zero, h3, hxi2]
      simpa [mul_one, one_mul] using zmod2_add_self_mod (xiGen 1)
    simp [h3, h23]

end SymmetryPhysics.Topology.GeometricBordism
