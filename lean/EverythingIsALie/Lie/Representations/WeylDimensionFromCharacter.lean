/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import EverythingIsALie.Lie.Representations.WeylCharacterRing

/-!
# Conditional Weyl Dimension Reduction from the Weyl Character Identity

Conditional reduction deriving the Weyl dimension identity `∑_μ χ(μ) = weylDim b λ` from the Weyl
character identity `A(ρ) · χ = A(λ + ρ)` (or from the Casimir norm condition, Weyl invariance, and
highest-weight cone hypotheses of `WeylCharacterRing.lean`) for every finite reduced
crystallographic `RootPairing ι K M N` over an ordered field `K` embedding into `ℝ` (including `ℚ`
and `ℝ`) with a base `b : P.Base`:

1. The exponential evaluation ring homomorphism `expEval φ t : AddMonoidAlgebra ℤ M →+* ℝ`,
   its value at `t = 0` (the total character dimension), its continuity in `t`, and its
   product factorization on the Weyl denominator `weylDenom P b`.
2. Duality between `P.weylGroup` and `P.flip.weylGroup`, yielding the all-rank evaluation of
   `weylAlt P μ` along `t • ρ^∨` (`expEval_rhoDual_weylAlt`) via `weylDenom_eq_weylAlt_weylRho`
   on the dual root pairing `P.flip`.
3. The `t → 0` slope limit and the conditional reductions `weyl_dimension_from_character`,
   `weyl_dimension_from_denom`, and `weyl_dimension_of_invariantForm`, instantiated on `A₁`.

For actual finite-dimensional irreducible modules of split `[LieAlgebra.IsKilling K L]` Lie
algebras, `FreudenthalMultiplicity.lean` discharges the character-formula hypotheses and
`GeneralWeylDimensionTheorem.lean` combines both results to prove the unconditional Weyl dimension
formula `(Module.finrank K M : K) = weylDim b λ`.
-/

namespace EverythingIsALie.Lie.WeylDimensionFromCharacter

open Function Set Filter RootPairing
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylCharacterRing

/-! ### 1. Exponential evaluation homomorphism and Weyl denominator factorization -/
section ExpEval

/-- The sum of all integer coefficients of a formal character. -/
noncomputable def charDim {M : Type*} (f : AddMonoidAlgebra ℤ M) : ℤ :=
  f.coeff.sum fun _ c => c

private noncomputable def expChar {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (t : ℝ) :
    Multiplicative M →* ℝ where
  toFun m := Real.exp (t * φ (Multiplicative.toAdd m))
  map_one' := by simp
  map_mul' x y := by
    change Real.exp (t * φ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add, mul_add, Real.exp_add]

/-- Ring homomorphism evaluating `∑ c_μ e^μ ∈ AddMonoidAlgebra ℤ M` at `t` along `φ : M →+ ℝ`
by sending `e^μ ↦ exp(t · φ(μ))`. -/
noncomputable def expEval {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (t : ℝ) :
    AddMonoidAlgebra ℤ M →+* ℝ :=
  (AddMonoidAlgebra.lift ℤ ℝ M (expChar φ t)).toRingHom

@[simp] lemma expEval_single {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (t : ℝ) (μ : M) (c : ℤ) :
    expEval φ t (AddMonoidAlgebra.single μ c) = (c : ℝ) * Real.exp (t * φ μ) := by
  change AddMonoidAlgebra.lift ℤ ℝ M (expChar φ t) (AddMonoidAlgebra.single μ c) = _
  rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]; rfl

lemma expEval_apply {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (t : ℝ) (f : AddMonoidAlgebra ℤ M) :
    expEval φ t f = f.coeff.sum fun μ c => (c : ℝ) * Real.exp (t * φ μ) := by
  change AddMonoidAlgebra.lift ℤ ℝ M (expChar φ t) f = _
  rw [AddMonoidAlgebra.lift_apply']
  rfl

/-- Evaluating `expEval φ` at `t = 0` sums all coefficients of the formal character. -/
theorem expEval_zero {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (f : AddMonoidAlgebra ℤ M) :
    expEval φ 0 f = f.coeff.sum fun _ c => (c : ℝ) := by
  rw [expEval_apply]
  exact Finset.sum_congr rfl fun μ _ => by simp

lemma expEval_zero_eq_charDim {M : Type*} [AddCommGroup M] (φ : M →+ ℝ)
    (f : AddMonoidAlgebra ℤ M) : expEval φ 0 f = (charDim f : ℝ) := by
  rw [expEval_zero, charDim, Finsupp.sum, Finsupp.sum, Int.cast_sum]

lemma charDim_cast {K M : Type*} [Ring K] (f : AddMonoidAlgebra ℤ M) :
    (charDim f : K) = f.coeff.sum fun _ c => (c : K) := by
  rw [charDim, Finsupp.sum, Finsupp.sum, Int.cast_sum]

/-- For every formal character `f`, `t ↦ expEval φ t f` is continuous on `ℝ`. -/
theorem expEval_continuous {M : Type*} [AddCommGroup M] (φ : M →+ ℝ) (f : AddMonoidAlgebra ℤ M) :
    Continuous (fun t : ℝ => expEval φ t f) := by
  simp_rw [expEval_apply, Finsupp.sum]
  exact continuous_finsetSum _ fun μ _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))

private lemma addMonoidHom_inv_two_smul {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (φ : M →+ ℝ) (x : M) :
    φ ((2 : K)⁻¹ • x) = φ x / 2 := by
  have h2 : (2 : K)⁻¹ • x + (2 : K)⁻¹ • x = x := by
    rw [← add_smul, show (2 : K)⁻¹ + (2 : K)⁻¹ = 1 by ring, one_smul]
  have hφ := congrArg φ h2
  rw [map_add] at hφ
  linarith

/-- Product factorization of `expEval` on the Weyl denominator polynomial `weylDenom P b`. -/
theorem expEval_weylDenom {ι K M N : Type*} [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} (b : P.Base) (φ : M →+ ℝ) (t : ℝ) :
    expEval φ t (weylDenom P b) =
      ∏ i ∈ posRoots b,
        (Real.exp (t * φ (P.root i) / 2) - Real.exp (-t * φ (P.root i) / 2)) := by
  unfold weylDenom
  rw [map_mul, expEval_single, Int.cast_one, one_mul, map_prod]
  have hrho : t * φ (weylRho b) = ∑ i ∈ posRoots b, t * φ (P.root i) / 2 := by
    unfold weylRho
    rw [addMonoidHom_inv_two_smul, map_sum, ← mul_div_assoc, Finset.mul_sum, div_eq_mul_inv,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm
  rw [hrho, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one, expEval_single, Int.cast_one, one_mul, map_neg, mul_sub, mul_one,
    ← Real.exp_add]
  congr 2
  ring

end ExpEval

/-! ### 2. Dual Weyl group isomorphism and evaluation of `weylAlt` along `t • ρ^∨` -/
section DualWeylAlt

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma toLinearMap_aut_smul (P : RootPairing ι K M N) (g : P.Aut) (μ : M) (ν : N) :
    P.toLinearMap (g • μ) ν = P.toLinearMap μ (g.toHom.coweightMap ν) := by
  have h := congrArg (fun f : Module.Dual K M => f μ)
    (Hom.weight_coweight_transpose_apply P P ν g.toHom)
  exact h

/-- Canonical group homomorphism `P.Aut →* P.flip.Aut` induced by `g ↦ g⁻¹` on the dual
coweight/weight components. -/
noncomputable def flipAut (P : RootPairing ι K M N) : P.Aut →* P.flip.Aut where
  toFun g :=
    { weightMap := g⁻¹.toHom.coweightMap
      coweightMap := g⁻¹.toHom.weightMap
      indexEquiv := g.toHom.indexEquiv
      weight_coweight_transpose := by
        ext μ ν
        exact (toLinearMap_aut_smul P g⁻¹ μ ν).symm
      root_weightMap := by
        ext i
        exact Hom.coroot_coweightMap_apply P P i g⁻¹.toHom
      coroot_coweightMap := by
        ext i
        exact Hom.root_weightMap_apply P P i g⁻¹.toHom
      bijective_weightMap := g⁻¹.bijective_coweightMap
      bijective_coweightMap := g⁻¹.bijective_weightMap }
  map_one' := by
    apply RootPairing.Equiv.ext <;> simp [RootPairing.Equiv.toHom_one]
  map_mul' x y := by
    apply RootPairing.Equiv.ext
    · ext ν
      change ((x * y)⁻¹).toHom.coweightMap ν = (x⁻¹).toHom.coweightMap ((y⁻¹).toHom.coweightMap ν)
      rw [mul_inv_rev]
      rfl
    · ext μ
      change ((x * y)⁻¹).toHom.weightMap μ = (y⁻¹).toHom.weightMap ((x⁻¹).toHom.weightMap μ)
      rw [mul_inv_rev]
      rfl
    · ext i
      rfl

private lemma flipAut_reflection (P : RootPairing ι K M N) (i : ι) :
    flipAut P (RootPairing.Equiv.reflection P i) = RootPairing.Equiv.reflection P.flip i := by
  apply RootPairing.Equiv.ext
  · ext ν
    change (RootPairing.Equiv.reflection P i)⁻¹.toHom.coweightMap ν = P.coreflection i ν
    rw [RootPairing.Equiv.reflection_inv]
    rfl
  · ext μ
    change (RootPairing.Equiv.reflection P i)⁻¹.toHom.weightMap μ = P.reflection i μ
    rw [RootPairing.Equiv.reflection_inv]
    rfl
  · ext j
    rfl

private lemma flipAut_flipAut (P : RootPairing ι K M N) (g : P.Aut) :
    flipAut P.flip (flipAut P g) = g := by
  apply RootPairing.Equiv.ext
  · ext μ
    have hinv : (flipAut P g)⁻¹ = flipAut P g⁻¹ := (map_inv (flipAut P) g).symm
    change ((flipAut P g)⁻¹).toHom.coweightMap μ = g.toHom.weightMap μ
    rw [hinv]
    change (g⁻¹)⁻¹.toHom.weightMap μ = g.toHom.weightMap μ
    rw [inv_inv]
  · ext ν
    have hinv : (flipAut P g)⁻¹ = flipAut P g⁻¹ := (map_inv (flipAut P) g).symm
    change ((flipAut P g)⁻¹).toHom.weightMap ν = g.toHom.coweightMap ν
    rw [hinv]
    change (g⁻¹)⁻¹.toHom.coweightMap ν = g.toHom.coweightMap ν
    rw [inv_inv]
  · ext i
    rfl

private lemma flipAut_mem_weylGroup (P : RootPairing ι K M N) {g : P.Aut}
    (hg : g ∈ P.weylGroup) : flipAut P g ∈ P.flip.weylGroup := by
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    rw [flipAut_reflection]
    exact P.flip.reflection_mem_weylGroup i
  | one =>
    rw [map_one]
    exact P.flip.weylGroup.one_mem
  | mul x y _ _ ihx ihy =>
    rw [map_mul]
    exact P.flip.weylGroup.mul_mem ihx ihy

/-- Canonical group isomorphism `P.weylGroup ≃* P.flip.weylGroup` pairing reflections and
coreflections. -/
noncomputable def weylGroupFlip (P : RootPairing ι K M N) : P.weylGroup ≃* P.flip.weylGroup where
  toFun w := ⟨flipAut P w.1, flipAut_mem_weylGroup P w.2⟩
  invFun u := ⟨flipAut P.flip u.1, flipAut_mem_weylGroup P.flip u.2⟩
  left_inv w := Subtype.ext (flipAut_flipAut P w.1)
  right_inv u := Subtype.ext (flipAut_flipAut P.flip u.1)
  map_mul' x y := Subtype.ext (map_mul (flipAut P) x.1 y.1)

lemma weylGroupFlip_ofIdx (P : RootPairing ι K M N) (i : ι) :
    weylGroupFlip P (weylGroup.ofIdx P i) = weylGroup.ofIdx P.flip i :=
  Subtype.ext (flipAut_reflection P i)

/-- Weyl-invariance of the root pairing expressed via `weylGroupFlip`:
`⟨w • μ, ν⟩ = ⟨μ, (weylGroupFlip P w⁻¹) • ν⟩`. -/
lemma toLinearMap_weylGroup_smul (P : RootPairing ι K M N) (w : P.weylGroup) (μ : M) (ν : N) :
    P.toLinearMap (w • μ) ν = P.toLinearMap μ ((weylGroupFlip P w⁻¹) • ν) := by
  change P.toLinearMap (w.1 • μ) ν = _
  rw [toLinearMap_aut_smul P w.1 μ ν]
  change P.toLinearMap μ (w.1.toHom.coweightMap ν) =
    P.toLinearMap μ (((w⁻¹)⁻¹).1.toHom.coweightMap ν)
  rw [inv_inv]

lemma weylSign_weylGroupFlip [CharZero K] [Module.Finite K M] (P : RootPairing ι K M N)
    (w : P.weylGroup) : weylSign P.flip (weylGroupFlip P w) = weylSign P w := by
  have : Module.Finite K N := Module.Finite.equiv P.flip.toPerfPair.symm
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    change weylSign P.flip (weylGroupFlip P (weylGroup.ofIdx P i)) =
      weylSign P (weylGroup.ofIdx P i)
    rw [weylGroupFlip_ofIdx, weylSign_ofIdx, weylSign_ofIdx]
  | one =>
    change weylSign P.flip (weylGroupFlip P 1) = weylSign P 1
    rw [map_one, weylSign_one, weylSign_one]
  | mul x y hx hy ihx ihy =>
    let wx : P.weylGroup := ⟨x, hx⟩
    let wy : P.weylGroup := ⟨y, hy⟩
    change weylSign P.flip (weylGroupFlip P (wx * wy)) = weylSign P (wx * wy)
    rw [map_mul, weylSign_mul, weylSign_mul, ihx, ihy]

variable [Fintype ι] [Algebra K ℝ]

/-- Real-valued linear functional `μ ↦ ⟨μ, ρ^∨⟩` pairing weights with the dual Weyl vector. -/
noncomputable def rhoDualEval [CharZero K] {P : RootPairing ι K M N} (b : P.Base) : M →+ ℝ where
  toFun μ := algebraMap K ℝ (P.toLinearMap μ (weylRho b.flip))
  map_zero' := by simp
  map_add' x y := by simp

/-- Real-valued linear functional `ν ↦ ⟨μ, ν⟩` pairing coweights with a fixed weight `μ`. -/
noncomputable def corootEval (P : RootPairing ι K M N) (μ : M) : N →+ ℝ where
  toFun ν := algebraMap K ℝ (P.toLinearMap μ ν)
  map_zero' := by simp
  map_add' x y := by simp

/-- **All-Rank Dual Weyl Alternator Factorization**: for every weight `μ` and real parameter `t`,
evaluating `weylAlt P μ` along `t • ρ^∨` factors as the product of hyperbolic sines over `Φ⁺`. -/
theorem expEval_rhoDual_weylAlt [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K]
    [Module.Finite K M] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]
    [Fintype P.weylGroup] (b : P.Base) (μ : M) (t : ℝ) :
    expEval (rhoDualEval b) t (weylAlt P μ) =
      ∏ i ∈ posRoots b,
        (Real.exp (t * algebraMap K ℝ (P.toLinearMap μ (P.coroot i)) / 2) -
          Real.exp (-t * algebraMap K ℝ (P.toLinearMap μ (P.coroot i)) / 2)) := by
  have : Module.Finite K N := Module.Finite.equiv P.flip.toPerfPair.symm
  have : Finite P.flip.weylGroup := finite_weylGroup (P := P.flip)
  let _ : Fintype P.flip.weylGroup := Fintype.ofFinite P.flip.weylGroup
  have hflip : expEval (rhoDualEval b) t (weylAlt P μ) =
      expEval (corootEval P μ) t (weylAlt P.flip (weylRho b.flip)) := by
    unfold weylAlt
    rw [map_sum, map_sum]
    let e : P.weylGroup ≃ P.flip.weylGroup :=
      (Equiv.inv P.weylGroup).trans (weylGroupFlip P).toEquiv
    refine Finset.sum_equiv e (fun _ => by simp) fun w _ => ?_
    rw [map_zsmul, map_zsmul, expEval_single, expEval_single, Int.cast_one, one_mul, one_mul,
      zsmul_eq_mul, zsmul_eq_mul]
    have hsign : weylSign P.flip (e w) = weylSign P w := by
      change weylSign P.flip (weylGroupFlip P w⁻¹) = weylSign P w
      rw [weylSign_weylGroupFlip, weylSign_inv]
    have hpair : rhoDualEval b (w • μ) = corootEval P μ (e w • weylRho b.flip) := by
      dsimp only [rhoDualEval, corootEval, e, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Equiv.trans_apply, Equiv.inv_apply, MulEquiv.coe_toEquiv]
      rw [toLinearMap_weylGroup_smul]
      rfl
    rw [hsign, hpair]
  have hpos : posRoots b.flip = posRoots b := by
    ext i; simp [isPos_flip_iff]
  rw [hflip, ← weylDenom_eq_weylAlt_weylRho b.flip, expEval_weylDenom b.flip (corootEval P μ) t,
    hpos]
  rfl

end DualWeylAlt

/-! ### 3. Slope limit at `t = 0` and conditional Weyl dimension reductions -/
section WeylDimensionTheorem

/-- Elementary slope limit `(exp(tc/2) - exp(-tc/2)) / t → c` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_exp_sub_neg_div (c : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * c / 2) - Real.exp (-t * c / 2)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * c / 2)) (c / 2) 0 := by
    have hd : HasDerivAt (fun t : ℝ => t * c / 2) (c / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).div_const 2
    simpa using hd.exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t * c / 2)) (-(c / 2)) 0 := by
    have hd : HasDerivAt (fun t : ℝ => -t * c / 2) (-(c / 2)) 0 := by
      simpa [neg_div] using ((hasDerivAt_id (0 : ℝ)).neg.mul_const c).div_const 2
    simpa using hd.exp
  have hsub : HasDerivAt (fun t : ℝ => Real.exp (t * c / 2) - Real.exp (-t * c / 2)) c 0 := by
    have h := h1.sub h2
    rwa [sub_neg_eq_add, add_halves] at h
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hsub
  refine hlim.congr fun t => ?_
  simp [smul_eq_mul, inv_mul_eq_div]

variable {ι K M N : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra K ℝ]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]

/-- Limit of the normalized Weyl alternator `A(μ)(t ρ^∨) / t^{|Φ⁺|}` as `t → 0`. -/
theorem tendsto_expEval_rhoDual_weylAlt_div [Module.Finite K M] [Fintype P.weylGroup]
    (b : P.Base) (μ : M) :
    Tendsto (fun t : ℝ => expEval (rhoDualEval b) t (weylAlt P μ) / t ^ (posRoots b).card)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∏ i ∈ posRoots b, algebraMap K ℝ (P.toLinearMap μ (P.coroot i)))) := by
  have hprod := tendsto_finsetProd (posRoots b) fun i _ =>
    tendsto_exp_sub_neg_div (algebraMap K ℝ (P.toLinearMap μ (P.coroot i)))
  refine hprod.congr fun t => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, expEval_rhoDual_weylAlt b μ t]

/-- **Conditional Weyl Dimension Reduction (from the Weyl Character Identity)**: for any finite
reduced crystallographic root pairing over an ordered field `K` embedding into `ℝ`, reduces the
Weyl dimension identity `∑_μ χ(μ) = weylDim b λ` to the Weyl character identity
`A(ρ) · χ = A(λ + ρ)`. For actual finite-dimensional irreducible modules of split
`[LieAlgebra.IsKilling K L]` Lie algebras, `FreudenthalMultiplicity.lean` proves `hchar` and
`GeneralWeylDimensionTheorem.lean` combines it with this reduction to equate `Module.finrank K M`
with `weylDim b λ`. -/
theorem weyl_dimension_from_character [Module.Finite K M] [Fintype P.weylGroup]
    {b : P.Base} {lam : M} {χ : AddMonoidAlgebra ℤ M}
    (hchar : weylAlt P (weylRho b) * χ = weylAlt P (lam + weylRho b)) :
    (χ.coeff.sum fun _ c => (c : K)) = weylDim b lam := by
  have hlim_rho := tendsto_expEval_rhoDual_weylAlt_div b (weylRho b)
  have hlim_lamrho := tendsto_expEval_rhoDual_weylAlt_div b (lam + weylRho b)
  have hlim_chi : Tendsto (fun t : ℝ => expEval (rhoDualEval b) t χ)
      (nhdsWithin 0 {0}ᶜ) (nhds (charDim χ : ℝ)) := by
    rw [← expEval_zero_eq_charDim (rhoDualEval b) χ]
    exact (expEval_continuous (rhoDualEval b) χ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto
      (fun t : ℝ => (expEval (rhoDualEval b) t (weylAlt P (weylRho b)) / t ^ (posRoots b).card) *
        expEval (rhoDualEval b) t χ)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((∏ i ∈ posRoots b, algebraMap K ℝ (P.toLinearMap (weylRho b) (P.coroot i))) *
        (charDim χ : ℝ))) := hlim_rho.mul hlim_chi
  have hEq : (fun t : ℝ =>
        (expEval (rhoDualEval b) t (weylAlt P (weylRho b)) / t ^ (posRoots b).card) *
          expEval (rhoDualEval b) t χ) =
      (fun t : ℝ => expEval (rhoDualEval b) t (weylAlt P (lam + weylRho b)) /
        t ^ (posRoots b).card) := by
    funext t
    rw [div_mul_eq_mul_div, ← map_mul, hchar]
  have hR : (∏ i ∈ posRoots b, algebraMap K ℝ (P.toLinearMap (weylRho b) (P.coroot i))) *
        (charDim χ : ℝ) =
      ∏ i ∈ posRoots b, algebraMap K ℝ (P.toLinearMap (lam + weylRho b) (P.coroot i)) :=
    tendsto_nhds_unique (hEq ▸ hlim_lhs) hlim_lamrho
  have hK : (∏ i ∈ posRoots b, P.toLinearMap (weylRho b) (P.coroot i)) * (charDim χ : K) =
      ∏ i ∈ posRoots b, P.toLinearMap (lam + weylRho b) (P.coroot i) := by
    apply (algebraMap K ℝ).injective
    rw [map_mul, map_prod, map_prod, map_intCast]
    exact hR
  have hden_ne : (∏ i ∈ posRoots b, P.toLinearMap (weylRho b) (P.coroot i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      obtain ⟨hρ, hge⟩ := weylRho_pairing_pos_eq_height hi
      exact hρ ▸ Int.cast_ne_zero.mpr (by lia)
  rw [← charDim_cast]
  unfold weylDim
  rw [Finset.prod_div_distrib, eq_div_iff hden_ne, mul_comm]
  exact hK

/-- **Conditional Weyl Dimension Reduction (Denominator Form)**: reduces
`∑_μ χ(μ) = weylDim b λ` to the denominator-form Weyl character identity `Δ · χ = A(λ + ρ)` via
`weylDenom_eq_weylAlt_weylRho`. Discharged for actual finite-dimensional irreducible modules of
split `[LieAlgebra.IsKilling K L]` Lie algebras in `FreudenthalMultiplicity.lean`. -/
theorem weyl_dimension_from_denom [Module.Finite K M] [Fintype P.weylGroup]
    {b : P.Base} {lam : M} {χ : AddMonoidAlgebra ℤ M}
    (hchar : weylDenom P b * χ = weylAlt P (lam + weylRho b)) :
    (χ.coeff.sum fun _ c => (c : K)) = weylDim b lam :=
  weyl_dimension_from_character (by rwa [← weylDenom_eq_weylAlt_weylRho b])

/-- **Conditional Weyl Character and Dimension Reduction (from the Casimir Norm Condition)**:
reduces both `A(ρ) · χ = A(λ + ρ)` and `∑_μ χ(μ) = weylDim b λ` to four hypotheses on a formal
character `χ`—Weyl invariance (`hinv`), multiplicity `1` at a dominant weight `λ` (`hcoeff`),
support below `λ` in the simple-root cone (`hsupp`), and the Casimir norm condition (`hnorm`) on
strictly dominant weights of `A(ρ) · χ`. For actual finite-dimensional irreducible modules of split
`[LieAlgebra.IsKilling K L]` Lie algebras, `FreudenthalMultiplicity.lean` discharges these
hypotheses. -/
theorem weyl_dimension_of_invariantForm [Module.Finite K M] [Fintype P.weylGroup]
    {b : P.Base} (B : P.InvariantForm) (hB : ∀ i ∈ b.support, 0 < B.form (P.root i) (P.root i))
    {lam : M} (hlam : IsDominant b lam) {χ : AddMonoidAlgebra ℤ M} (hinv : IsWeylInvariant P χ)
    (hcoeff : χ.coeff lam = 1)
    (hsupp : ∀ ν ∈ χ.coeff.support, lam - ν ∈ NonnegSimpleCone b)
    (hnorm : ∀ μ ∈ (weylAlt P (weylRho b) * χ).coeff.support, IsStrictlyDominant b μ →
      B.form μ μ = B.form (lam + weylRho b) (lam + weylRho b)) :
    weylAlt P (weylRho b) * χ = weylAlt P (lam + weylRho b) ∧
      (χ.coeff.sum fun _ c => (c : K)) = weylDim b lam := by
  have hchar := (weyl_character_formula_of_invariantForm B hB hlam hinv hcoeff hsupp hnorm).1
  exact ⟨hchar, weyl_dimension_from_character hchar⟩

end WeylDimensionTheorem

/-! ### 4. Rank-1 (`A₁`) non-vacuity sanity check -/
section Rank1SanityCheck

/-- Non-vacuity check on `a1RootPairing`: for every `n : ℕ`, `weyl_dimension_from_character`
recovers the dimension `(n + 1)` of the spin-`n/2` character `a1SpinChar n` and equates it to
`weylDim a1Base (n : ℚ)`. -/
theorem a1_weyl_dimension_from_character (n : ℕ) :
    ((a1SpinChar n).coeff.sum fun _ c => (c : ℚ)) = weylDim a1Base (n : ℚ) ∧
      weylDim a1Base (n : ℚ) = (n : ℚ) + 1 := by
  have : Finite a1RootPairing.weylGroup := finite_weylGroup (P := a1RootPairing)
  let _ : Fintype a1RootPairing.weylGroup := Fintype.ofFinite a1RootPairing.weylGroup
  have hchar := (a1_weyl_character_formula n).1
  have hdim : ((a1SpinChar n).coeff.sum fun _ c => (c : ℚ)) = weylDim a1Base (n : ℚ) :=
    weyl_dimension_from_character hchar
  have hpos : posRoots a1Base = {true} := by
    ext i
    simp only [mem_posRoots, Finset.mem_singleton]
    cases i
    · exact ⟨fun h => absurd h (not_isPos_reflectionPerm_self
        (by simp [a1Base] : true ∈ a1Base.support)), fun h => by cases h⟩
    · simp [a1Base.isPos_of_mem_support (by simp [a1Base] : true ∈ a1Base.support)]
  have hrho : weylRho a1Base = (1 : ℚ) := by
    unfold weylRho
    rw [hpos, Finset.sum_singleton]
    change (2 : ℚ)⁻¹ * 2 = 1
    norm_num
  have hweyl : weylDim a1Base (n : ℚ) = (n : ℚ) + 1 := by
    unfold weylDim
    rw [hpos, Finset.prod_singleton, hrho]
    change (((n : ℚ) + 1) * 1) / (1 * 1) = (n : ℚ) + 1
    ring
  exact ⟨hdim, hweyl⟩

end Rank1SanityCheck

end EverythingIsALie.Lie.WeylDimensionFromCharacter
