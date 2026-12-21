/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import EverythingIsALie.Lie.Representations.CartanWeylExistence
import EverythingIsALie.Lie.Representations.GeneralWeylDimensionTheorem

/-!
# Automatic Cartan Triangularizability over Characteristic-Zero Fields

Proves that for every finite-dimensional split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra
over any characteristic-zero field `K` with a splitting Cartan subalgebra `H`
(`[H.IsCartanSubalgebra] [IsTriangularizable K H L]`), the Cartan subalgebra `H` acts
triangularizably on EVERY finite-dimensional `L`-module `M`, with no algebraic-closure hypothesis
on `K`:

* `isTriangularizable_toEnd_of_isSl2Triple`: for any `sl₂`-triple `(h, e, f)` in a Lie algebra
  over a characteristic-zero field `K`, the action of `h` on any finite-dimensional `L`-module `M`
  is triangularizable over `K` (its eigenvalues in `AlgebraicClosure K` are integers).
* `isTriangularizable_of_isKilling`: `IsTriangularizable K H M` holds automatically for every
  finite-dimensional module `M` of a split semisimple Lie algebra over any `[Field K] [CharZero K]`.
* Unconditional characteristic-zero corollaries removing `[IsTriangularizable K H M]`:
  - `unconditional_charZero_weyl_character_and_dimension_formula`
  - `unconditional_charZero_weyl_dimension_formula`
  - `unconditional_charZero_exists_highestWeightVector`
  - `unconditional_charZero_cartan_weyl_classification`
* Concrete non-vacuity checks over `ℚ` on `SpecialLinear.sl (Fin 3) ℚ` (adjoint and standard
  representations) and `SpecialLinear.sl (Fin 2) ℚ` (`SL2Fund ℚ`).
-/

namespace EverythingIsALie.Lie.SplitTriangularizability
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section

open scoped TensorProduct BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension (weylRho weylAlt weylDenom weylDim)
open EverythingIsALie.Lie.WeylGroupWeightInvariance (formalChar)
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.GeneralWeylDimensionTheorem

/-! ### 1. Generalized Eigenspace Decomposition and Commuting Sums -/

private lemma finrank_biSup_of_iSupIndep {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : ι → Submodule K M} (hp : iSupIndep p) (s : Finset ι) :
    Module.finrank K (⨆ i ∈ s, p i : Submodule K M) = ∑ i ∈ s, Module.finrank K (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hsup : (⨆ i ∈ insert a t, p i : Submodule K M) = p a ⊔ ⨆ i ∈ t, p i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hdisj : Disjoint (p a) (⨆ i ∈ t, p i) := by
      have h := Finset.supIndep_iff_disjoint_erase.mp (hp.supIndep' (insert a t)) a
        (Finset.mem_insert_self a t)
      rwa [Finset.erase_insert hat, Finset.sup_eq_iSup] at h
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ t, p i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hsup, hadd, ih, Finset.sum_insert hat]

private lemma iSup_maxGenEigenspace_eq_top_of_baseChange_eigenvalues
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (φ : Module.End K M)
    (h : ∀ μ : AlgebraicClosure K,
      Module.End.HasEigenvalue (φ.baseChange (AlgebraicClosure K)) μ →
        μ ∈ (algebraMap K (AlgebraicClosure K)).range) :
    ⨆ μ : K, φ.maxGenEigenspace μ = ⊤ := by
  classical
  let A := AlgebraicClosure K
  have hchar : (φ.baseChange A).charpoly = φ.charpoly.map (algebraMap K A) :=
    LinearMap.charpoly_baseChange φ A
  have hfilter :
      (φ.charpoly.map (algebraMap K A)).roots.filter (· ∈ (algebraMap K A).range) =
        (φ.charpoly.map (algebraMap K A)).roots := by
    refine Multiset.filter_eq_self.mpr fun μ hμ ↦ h μ ?_
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar]
    exact (Polynomial.mem_roots (Polynomial.map_monic_ne_zero (LinearMap.charpoly_monic φ))).mp hμ
  have hroots_eq :
      (φ.charpoly.map (algebraMap K A)).roots = φ.charpoly.roots.map (algebraMap K A) := by
    rw [← hfilter, Polynomial.filter_roots_map_range_eq_map_roots (algebraMap K A).injective]
  have hcard : φ.charpoly.roots.card = Module.finrank K M :=
    calc φ.charpoly.roots.card
      _ = (φ.charpoly.roots.map (algebraMap K A)).card := (Multiset.card_map _ _).symm
      _ = (φ.charpoly.map (algebraMap K A)).roots.card := by rw [hroots_eq]
      _ = (φ.charpoly.map (algebraMap K A)).natDegree :=
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
      _ = φ.charpoly.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap K A).injective _
      _ = Module.finrank K M := LinearMap.charpoly_natDegree φ
  have hsum :
      Module.finrank K (⨆ μ ∈ φ.charpoly.roots.toFinset, φ.maxGenEigenspace μ : Submodule K M) =
        Module.finrank K M := by
    rw [finrank_biSup_of_iSupIndep φ.independent_maxGenEigenspace]
    calc ∑ μ ∈ φ.charpoly.roots.toFinset, Module.finrank K (φ.maxGenEigenspace μ)
      _ = ∑ μ ∈ φ.charpoly.roots.toFinset, φ.charpoly.rootMultiplicity μ :=
        Finset.sum_congr rfl fun μ _ ↦ LinearMap.finrank_maxGenEigenspace_eq φ μ
      _ = ∑ μ ∈ φ.charpoly.roots.toFinset, Multiset.count μ φ.charpoly.roots :=
        Finset.sum_congr rfl fun μ _ ↦ (Polynomial.count_roots φ.charpoly).symm
      _ = φ.charpoly.roots.card := Multiset.toFinset_sum_count_eq φ.charpoly.roots
      _ = Module.finrank K M := hcard
  have htop : (⨆ μ ∈ φ.charpoly.roots.toFinset, φ.maxGenEigenspace μ : Submodule K M) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hsum
  exact eq_top_iff.mpr <| htop ▸ iSup₂_le fun μ _ ↦ le_iSup φ.maxGenEigenspace μ

private lemma exists_pow_sum_apply_eq_zero {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (s : Finset ι) (g : ι → Module.End R M) (m : M)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (g i) (g j))
    (hkill : ∀ i ∈ s, ∃ k : ℕ, (g i ^ k) m = 0) :
    ∃ k : ℕ, ((∑ i ∈ s, g i) ^ k) m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a t hat ih =>
    obtain ⟨p, hp⟩ := hkill a (Finset.mem_insert_self a t)
    obtain ⟨q, hq⟩ := ih
      (fun i hi j hj ↦ hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi ↦ hkill i (Finset.mem_insert_of_mem hi))
    have hc : Commute (g a) (∑ i ∈ t, g i) :=
      Commute.sum_right t _ _ fun j hj ↦
        hcomm a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
    refine ⟨p + q, ?_⟩
    rw [Finset.sum_insert hat, hc.add_pow']
    simp only [Finset.sum_apply, LinearMap.coe_sum, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases x with ⟨r, u⟩
    have hru : r + u = p + q := Finset.mem_antidiagonal.mp hx
    suffices (g a ^ r * (∑ i ∈ t, g i) ^ u) m = 0 by rw [this, smul_zero]
    rcases le_or_gt p r with hpr | hpr
    · rw [(hc.pow_pow r u).eq, Module.End.mul_apply,
        Module.End.pow_map_zero_of_le hpr hp, map_zero]
    · have hqu : q ≤ u := by omega
      rw [Module.End.mul_apply, Module.End.pow_map_zero_of_le hqu hq, map_zero]

/-! ### 2. `sl₂`-Triple Integral Spectrum and Automatic Cartan Triangularizability -/

private lemma one_tmul_ne_zero {K A L : Type*} [Field K] [Field A] [Algebra K A]
    [AddCommGroup L] [Module K L] {h : L} (hh : h ≠ 0) :
    (1 : A) ⊗ₜ[K] h ≠ 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K A)
    (LinearMap.ker_eq_bot.mpr (algebraMap K A).injective)
  intro h0
  have h1 := congrArg (TensorProduct.lift ((LinearMap.lsmul K L).comp g)) h0
  have hg1 : g 1 = 1 := by
    have := LinearMap.congr_fun hg (1 : K)
    simpa [Algebra.linearMap_apply] using this
  simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, hg1,
    one_smul, map_zero] at h1
  exact hh h1

private lemma isSl2Triple_baseChange {K A L : Type*} [Field K] [Field A] [Algebra K A]
    [LieRing L] [LieAlgebra K L] {h e f : L} (t : IsSl2Triple h e f) :
    IsSl2Triple ((1 : A) ⊗ₜ[K] h) ((1 : A) ⊗ₜ[K] e) ((1 : A) ⊗ₜ[K] f) where
  h_ne_zero := one_tmul_ne_zero t.h_ne_zero
  lie_e_f := by simp [t.lie_e_f]
  lie_h_e_nsmul := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_h_e_nsmul, two_smul, two_smul,
      TensorProduct.tmul_add]
  lie_h_f_nsmul := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t.lie_h_f_nsmul, two_smul, two_smul,
      TensorProduct.tmul_neg, TensorProduct.tmul_add]

/-- Every eigenvalue of the Cartan element `h` of an `sl₂`-triple acting on a finite-dimensional
module over a characteristic-zero field is an integer. -/
theorem eigenvalue_mem_int_of_isSl2Triple {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] {h e f : L} (t : IsSl2Triple h e f) {μ : K}
    (hμ : (toEnd K L M h).HasEigenvalue μ) :
    ∃ z : ℤ, μ = (z : K) := by
  obtain ⟨m₀, hm₀⟩ := hμ.exists_hasEigenvector
  let evals (n : ℕ) : K := μ + 2 * (n : K)
  let e_vecs (n : ℕ) : M := (toEnd K L M e ^ n) m₀
  have h_exists_zero : ∃ k : ℕ, e_vecs k = 0 := by
    by_contra! contra
    have h_inj : Function.Injective evals := fun a b hab ↦ by
      simpa [evals, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range evals) :
        (toEnd K L M h).HasEigenvector ν (e_vecs ν.property.choose) := by
      set n := ν.property.choose
      refine ⟨?_, contra n⟩
      rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, ← ν.property.choose_spec]
      exact t.lie_h_pow_toEnd_e hm₀.apply_eq_smul n
    have _ := ((toEnd K L M h).eigenvectors_linearIndependent (Set.range evals) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨n, hn_ne, hn_zero⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists hm₀.2 h_exists_zero
  have prim : t.HasPrimitiveVectorWith (e_vecs n) (μ + 2 * (n : K)) :=
    { ne_zero := hn_ne
      lie_h := t.lie_h_pow_toEnd_e hm₀.apply_eq_smul n
      lie_e := by rwa [IsSl2Triple.lie_e_pow_toEnd_e n] }
  obtain ⟨k, hk⟩ := prim.exists_nat
  exact ⟨(k : ℤ) - 2 * (n : ℤ), by push_cast; linear_combination hk⟩

/-- The Cartan element `h` of any `sl₂`-triple acts triangularizably on every finite-dimensional
module over any characteristic-zero field `K`. -/
theorem isTriangularizable_toEnd_of_isSl2Triple {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] {h e f : L} (t : IsSl2Triple h e f) :
    ⨆ μ : K, (toEnd K L M h).maxGenEigenspace μ = ⊤ := by
  refine iSup_maxGenEigenspace_eq_top_of_baseChange_eigenvalues (toEnd K L M h) fun μ hμ ↦ ?_
  let A := AlgebraicClosure K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have hμ' : (toEnd A (A ⊗[K] L) (A ⊗[K] M) ((1 : A) ⊗ₜ[K] h)).HasEigenvalue μ := by
    simpa only [LieModule.toEnd_baseChange] using hμ
  obtain ⟨z, rfl⟩ := eigenvalue_mem_int_of_isSl2Triple (isSl2Triple_baseChange (A := A) t) hμ'
  exact ⟨(z : K), by simp⟩

/-- **Automatic Cartan Triangularizability over Any Characteristic-Zero Field:**
for any finite-dimensional split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra with a
splitting Cartan subalgebra `H` (`[H.IsCartanSubalgebra] [IsTriangularizable K H L]`), every
finite-dimensional `L`-module `M` is automatically `H`-triangularizable over `K`. -/
theorem isTriangularizable_of_isKilling
    {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] :
    IsTriangularizable K H M := by
  classical
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  let f : b.support → Module.End K M := fun i ↦ toEnd K H M (IsKilling.coroot i.1)
  have hcomm_H : ∀ x y : H, Commute (toEnd K H M x) (toEnd K H M y) := fun x y ↦
    LinearMap.ext fun m ↦ by
      change ⁅x, ⁅y, m⁆⁆ = ⁅y, ⁅x, m⁆⁆
      rw [leibniz_lie, show ⁅x, y⁆ = 0 from trivial_lie_zero H H x y, zero_lie, zero_add]
  have hcomm : Pairwise fun i j : b.support ↦ Commute (f i) (f j) :=
    fun i j _ ↦ hcomm_H _ _
  have htri : ∀ i : b.support, ⨆ μ : K, (f i).maxGenEigenspace μ = ⊤ := fun i ↦ by
    have hα : i.1.1.IsNonZero := LieSubalgebra.isNonZero_coe_root i.1
    obtain ⟨_, e, f', ht, he, hf'⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    obtain rfl := ht.h_eq_coroot hα he hf'
    have hfeq : f i = toEnd K L M (IsKilling.coroot i.1.1 : L) := LinearMap.ext fun _ ↦ rfl
    rw [hfeq]
    exact isTriangularizable_toEnd_of_isSl2Triple ht
  have hjoint : ⨆ χ : b.support → K, ⨅ i : b.support, (f i).maxGenEigenspace (χ i) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm htri
  refine ⟨fun h ↦ eq_top_iff.mpr ?_⟩
  rw [← hjoint]
  let c : b.support → K := fun i ↦ b.flip.toWeightBasis.repr h i
  have hh_eq : h = ∑ i : b.support, c i • IsKilling.coroot i.1 := by
    have hsum := (b.flip.toWeightBasis.sum_repr h).symm
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [RootPairing.Base.toWeightBasis_apply]; rfl
  have hend_eq : toEnd K H M h = ∑ i : b.support, c i • f i := by
    conv_lhs => rw [hh_eq]
    simp [f, map_sum, map_smul]
  refine iSup_le fun χ m hm ↦ ?_
  refine Submodule.mem_iSup_of_mem (∑ i : b.support, c i * χ i) ?_
  rw [Module.End.mem_maxGenEigenspace]
  have hsub :
      toEnd K H M h - (∑ i : b.support, c i * χ i) • (1 : Module.End K M) =
        ∑ i : b.support, c i • (f i - χ i • (1 : Module.End K M)) := by
    rw [hend_eq, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub, mul_smul]
  rw [hsub]
  refine exists_pow_sum_apply_eq_zero Finset.univ
    (fun i : b.support ↦ c i • (f i - χ i • (1 : Module.End K M))) m ?_ ?_
  · intro i _ j _
    have hc1 : Commute (f i) (f j - χ j • (1 : Module.End K M)) :=
      (hcomm_H _ _).sub_right ((Commute.one_right _).smul_right (χ j))
    have hc2 : Commute (χ i • (1 : Module.End K M)) (f j - χ j • (1 : Module.End K M)) :=
      (Commute.one_left _).smul_left (χ i)
    exact (hc1.sub_left hc2).smul_left (c i) |>.smul_right (c j)
  · intro i _
    have hmi : m ∈ (f i).maxGenEigenspace (χ i) := (Submodule.mem_iInf _).mp hm i
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hmi
    refine ⟨k, ?_⟩
    rw [smul_pow, LinearMap.smul_apply, hk, smul_zero]

/-! ### 3. Unconditional Characteristic-Zero Representation-Theory Corollaries -/

section UnconditionalCorollaries

variable {K L M : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- **Unconditional All-Rank Weyl Character and Dimension Formula over Every Characteristic-Zero
Field `K`:** no `IsTriangularizable K H M` hypothesis is needed. -/
theorem unconditional_charZero_weyl_character_and_dimension_formula
    [FiniteDimensional K M] [LieModule.IsIrreducible K L M]
    [Fintype (IsKilling.rootSystem H).weylGroup]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M =
      weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    weylDenom (IsKilling.rootSystem H) b * formalChar H M =
      weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    (Module.finrank K M : K) = weylDim b lam := by
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  exact charZero_weyl_character_and_dimension_formula b hv

/-- **Unconditional All-Rank Weyl Dimension Formula over Every Characteristic-Zero Field `K`:**
`(Module.finrank K M : K) = weylDim b lam` without `IsTriangularizable K H M`. -/
theorem unconditional_charZero_weyl_dimension_formula
    [FiniteDimensional K M] [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    (Module.finrank K M : K) = weylDim b lam := by
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  exact charZero_weyl_dimension_formula b hv

/-- **Unconditional Existence of Highest-Weight Vectors over Every Characteristic-Zero Field `K`:**
every nontrivial finite-dimensional module has a highest-weight vector without assuming
`IsTriangularizable K H M`. -/
theorem unconditional_charZero_exists_highestWeightVector
    [FiniteDimensional K M] [Nontrivial M] :
    ∃ (μ : Dual K H) (v : M), IsHighestWeightVector b v μ := by
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  exact exists_isHighestWeightVector b

end UnconditionalCorollaries

section UnconditionalClassification

universe u v

/-- **Unconditional All-Rank Cartan–Weyl Classification over Every Characteristic-Zero Field `K`:**
dominant integral weights biject with isomorphism classes of finite-dimensional irreducible
`L`-modules, with no `IsTriangularizable K H M` hypothesis. -/
theorem unconditional_charZero_cartan_weyl_classification
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) :
    (IsDominantIntegral b lam ↔
      ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
        (_ : LieRingModule L M) (_ : LieModule K L M) (_ : LieModule.IsIrreducible K L M)
        (v : M), IsHighestWeightVector b v lam) ∧
    (∀ {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
        [LieModule.IsIrreducible K L M₁] [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂]
        [LieModule K L M₂] [LieModule.IsIrreducible K L M₂] {v₁ : M₁} {v₂ : M₂},
        IsHighestWeightVector b v₁ lam → IsHighestWeightVector b v₂ lam →
        Nonempty (M₁ ≃ₗ⁅K, L⁆ M₂)) := by
  obtain ⟨hiff, huniq⟩ := cartan_weyl_classification_charZero b lam
  refine ⟨⟨fun hdom ↦ ?_, fun ⟨M, _, _, _, _, _, _, v, hv⟩ ↦ hv.isDominantIntegral b⟩, huniq⟩
  obtain ⟨M, h1, h2, h3, h4, h5, h6, _, v, hv⟩ := hiff.mp hdom
  exact ⟨M, h1, h2, h3, h4, h5, h6, v, hv⟩

end UnconditionalClassification

/-! ### 4. Concrete Rational Non-Vacuity Checks (`sl₃(ℚ)` and `sl₂(ℚ)`) -/

section ConcreteRationalChecks

/-- Non-vacuity check on `sl₃(ℚ)`: `isTriangularizable_of_isKilling` yields Cartan
triangularizability on the 8-dimensional adjoint representation over `ℚ`. -/
theorem sl3_rat_adjoint_isTriangularizable_check :
    IsTriangularizable ℚ sl3CartanRat (SpecialLinear.sl (Fin 3) ℚ) :=
  isTriangularizable_of_isKilling

@[instance_reducible]
private def sl3RatStdBracket : Bracket (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) :=
  ⟨fun X v ↦ Matrix.mulVec X.1 v⟩

@[instance_reducible]
private def sl3RatStdLieRingModule :
    @LieRingModule (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) _ _ :=
  let _ := sl3RatStdBracket
  { add_lie := fun X Y v ↦ Matrix.add_mulVec X.1 Y.1 v
    lie_add := fun X v w ↦ Matrix.mulVec_add X.1 v w
    leibniz_lie := fun X Y v ↦ by
      show Matrix.mulVec X.1 (Matrix.mulVec Y.1 v) =
        Matrix.mulVec (X.1 * Y.1 - Y.1 * X.1) v + Matrix.mulVec Y.1 (Matrix.mulVec X.1 v)
      simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec] }

private theorem sl3RatStdLieModule :
    @LieModule ℚ (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) _ _ _ _ _ sl3RatStdLieRingModule :=
  let _ := sl3RatStdLieRingModule
  { smul_lie := fun c X v ↦ Matrix.smul_mulVec c X.1 v
    lie_smul := fun c X v ↦ Matrix.mulVec_smul X.1 c v }

/-- Non-vacuity check on the 3-dimensional standard representation of `sl₃(ℚ)`:
`isTriangularizable_of_isKilling` automatically supplies Cartan triangularizability and a
highest-weight vector over `ℚ`. -/
theorem sl3_rat_standard_isTriangularizable_check :
    letI : LieRingModule (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) := sl3RatStdLieRingModule
    letI : LieModule ℚ (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) := sl3RatStdLieModule
    IsTriangularizable ℚ sl3CartanRat (Fin 3 → ℚ) ∧
    ∃ (μ : Dual ℚ sl3CartanRat) (v : Fin 3 → ℚ), IsHighestWeightVector sl3RatPosBase v μ := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) := sl3RatStdLieRingModule
  let _ : LieModule ℚ (SpecialLinear.sl (Fin 3) ℚ) (Fin 3 → ℚ) := sl3RatStdLieModule
  exact ⟨isTriangularizable_of_isKilling,
    unconditional_charZero_exists_highestWeightVector sl3RatPosBase⟩

/-- Non-vacuity check on `sl₂(ℚ)`: `isTriangularizable_of_isKilling` yields Cartan
triangularizability and the unconditional Weyl dimension formula on `SL2Fund ℚ` over `ℚ`. -/
theorem sl2_rat_fund_unconditional_check :
    letI : LieRingModule (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieRingModule ℚ
    letI : LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieModule ℚ
    IsTriangularizable ℚ (sl2CartanLie ℚ) (SL2Fund ℚ) ∧
    ∃ (b : (IsKilling.rootSystem (sl2CartanLie ℚ)).Base) (ω₁ : Dual ℚ (sl2CartanLie ℚ))
      (v : SL2Fund ℚ),
      IsHighestWeightVector b v ω₁ ∧ (Module.finrank ℚ (SL2Fund ℚ) : ℚ) = weylDim b ω₁ ∧
      weylDim b ω₁ = 2 := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieRingModule ℚ
  let _ : LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieModule ℚ
  have : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) :=
    sl2_fund_isIrreducible ℚ
  obtain ⟨b, ω₁, v, hv_ne, hwt, hpos, -⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℚ
  have hv : IsHighestWeightVector b v ω₁ :=
    ⟨hv_ne, hwt, fun α hα ↦ hpos α (WeylDimension.mem_posRoots.mpr hα)⟩
  have hdim : (Module.finrank ℚ (SL2Fund ℚ) : ℚ) = weylDim b ω₁ :=
    unconditional_charZero_weyl_dimension_formula b hv
  have hfr : Module.finrank ℚ (SL2Fund ℚ) = 2 := by simp [SL2Fund]
  exact ⟨isTriangularizable_of_isKilling, b, ω₁, v, hv, hdim, by rw [← hdim, hfr]; norm_num⟩

end ConcreteRationalChecks

end
end EverythingIsALie.Lie.SplitTriangularizability
