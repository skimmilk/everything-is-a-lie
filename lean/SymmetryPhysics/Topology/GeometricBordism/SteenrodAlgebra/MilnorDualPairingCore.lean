/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAlgebraFull
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.MilnorDualSteenrod

/-!
# Milnor Dual Hopf Pairing: Core Construction and Hopf Duality Laws

Constructs the convolution algebra `SteenrodDual` (`𝒜 →ₗ 𝔽₂`), the algebra homomorphism
`milnorToDual : 𝒜_* →ₐ SteenrodDual` sending `ξ_n ↦ (a ↦ coeff (x^{2^n}) (sqPolyAction 1 a x))`,
the bilinear pairing `milnorPairing` and tensor pairing `milnorPairingTensor`, and proves both
Hopf duality identities:

1. `milnorPairing_mul_right`: `⟨a, x * y⟩ = ⟨Δ(a), x ⊗ y⟩` (coproduct of `𝒜` ↔ product of `𝒜_*`).
2. `milnorPairing_mul_left`: `⟨a * b, x⟩ = ⟨a ⊗ b, Δ(x)⟩` (product of `𝒜` ↔ `milnorCoprod` of `𝒜_*`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Convolution Algebra on `𝒜^*` and the Milnor Pairing -/

/-- Dual vector space `𝒜 →ₗ[ZMod 2] 𝔽₂` with convolution product dual to `steenrodCoprod`. -/
@[ext]
structure SteenrodDual where
  toLinearMap : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2

private noncomputable def tensorEval (φ ψ : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2) :
    (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2) (fun a b => φ a * ψ b)
    (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul]; ring)
    (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]; ring))

@[simp] private lemma tensorEval_tmul (φ ψ : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2)
    (a b : SteenrodAlgebra) : tensorEval φ ψ (a ⊗ₜ[ZMod 2] b) = φ a * ψ b := rfl

namespace SteenrodDual

instance : Zero SteenrodDual := ⟨⟨0⟩⟩
instance : Add SteenrodDual := ⟨fun φ ψ => ⟨φ.1 + ψ.1⟩⟩
instance : SMul (ZMod 2) SteenrodDual := ⟨fun r φ => ⟨r • φ.1⟩⟩
instance : One SteenrodDual := ⟨⟨steenrodCounit.toLinearMap⟩⟩
noncomputable instance : Mul SteenrodDual :=
  ⟨fun φ ψ => ⟨(tensorEval φ.1 ψ.1).comp steenrodCoprod.toLinearMap⟩⟩

private lemma mul_assoc_aux (φ ψ χ : SteenrodDual) : φ * ψ * χ = φ * (ψ * χ) := by
  let evalL : ((SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift (LinearMap.mk₂ (ZMod 2) (fun z c => tensorEval φ.1 ψ.1 z * χ.1 c)
      (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul]; ring)
      (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]; ring))
  let evalR : (SteenrodAlgebra ⊗[ZMod 2] (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra)) →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift (LinearMap.mk₂ (ZMod 2) (fun a z => φ.1 a * tensorEval ψ.1 χ.1 z)
      (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul]; ring)
      (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]; ring))
  have h1 : ∀ z, tensorEval (φ * ψ).1 χ.1 z =
      evalL (Algebra.TensorProduct.map steenrodCoprod (AlgHom.id (ZMod 2) SteenrodAlgebra) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul _ _ => rfl
    | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  have h2 : ∀ z, tensorEval φ.1 (ψ * χ).1 z =
      evalR (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) SteenrodAlgebra) steenrodCoprod z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul _ _ => rfl
    | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  have h3 : ∀ w, evalR ((Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
      SteenrodAlgebra SteenrodAlgebra SteenrodAlgebra).toAlgHom w) = evalL w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z c =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact (mul_assoc (φ.1 a) (ψ.1 b) (χ.1 c)).symm
      | add _ _ ih1 ih2 => rw [TensorProduct.add_tmul, map_add, map_add, map_add, ih1, ih2]
    | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  ext a
  change tensorEval (φ * ψ).1 χ.1 (steenrodCoprod a) = tensorEval φ.1 (ψ * χ).1 (steenrodCoprod a)
  rw [h1, h2, ← h3]; exact congrArg evalR (AlgHom.congr_fun steenrodCoprod_coassoc a)

private lemma mul_comm_aux (φ ψ : SteenrodDual) : φ * ψ = ψ * φ := by
  have hswap : tensorEval φ.1 ψ.1 =
      (tensorEval ψ.1 φ.1).comp (Algebra.TensorProduct.comm (ZMod 2) SteenrodAlgebra SteenrodAlgebra).toLinearMap :=
    TensorProduct.ext' fun a b => mul_comm (φ.1 a) (ψ.1 b)
  ext a
  change tensorEval φ.1 ψ.1 (steenrodCoprod a) = tensorEval ψ.1 φ.1 (steenrodCoprod a)
  rw [hswap, LinearMap.comp_apply]
  exact congrArg (tensorEval ψ.1 φ.1) (AlgHom.congr_fun steenrodCoprod_cocomm a)

private lemma one_mul_aux (φ : SteenrodDual) : 1 * φ = φ := by
  have hl : tensorEval (1 : SteenrodDual).1 φ.1 =
      φ.1.comp ((Algebra.TensorProduct.lid (ZMod 2) SteenrodAlgebra).toLinearMap.comp
        (Algebra.TensorProduct.map steenrodCounit (AlgHom.id (ZMod 2) SteenrodAlgebra)).toLinearMap) :=
    TensorProduct.ext' fun a b => by
      change steenrodCounit a * φ.1 b = φ.1 (steenrodCounit a • b); rw [map_smul, smul_eq_mul]
  ext a
  change tensorEval (1 : SteenrodDual).1 φ.1 (steenrodCoprod a) = φ.1 a
  rw [hl, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg φ.1 (AlgHom.congr_fun steenrodCounit_left a)

private lemma left_distrib_aux (φ ψ χ : SteenrodDual) : φ * (ψ + χ) = φ * ψ + φ * χ := by
  have hd : tensorEval φ.1 (ψ + χ).1 = tensorEval φ.1 ψ.1 + tensorEval φ.1 χ.1 :=
    TensorProduct.ext' fun a b => mul_add (φ.1 a) (ψ.1 b) (χ.1 b)
  ext a; exact LinearMap.congr_fun hd (steenrodCoprod a)

private lemma zero_mul_aux (φ : SteenrodDual) : 0 * φ = 0 := by
  have hz : tensorEval (0 : SteenrodDual).1 φ.1 = 0 :=
    TensorProduct.ext' fun _ _ => zero_mul _
  ext a; exact LinearMap.congr_fun hz (steenrodCoprod a)

noncomputable instance : CommSemiring SteenrodDual where
  add_assoc _ _ _ := by ext _; exact add_assoc _ _ _
  zero_add _ := by ext _; exact zero_add _
  add_zero _ := by ext _; exact add_zero _
  nsmul := nsmulRec
  add_comm _ _ := by ext _; exact add_comm _ _
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one φ := by rw [mul_comm_aux, one_mul_aux]
  left_distrib := left_distrib_aux
  right_distrib φ ψ χ := by rw [mul_comm_aux, left_distrib_aux, mul_comm_aux, mul_comm_aux χ ψ]
  zero_mul := zero_mul_aux
  mul_zero φ := by rw [mul_comm_aux, zero_mul_aux]
  mul_comm := mul_comm_aux

private lemma smul_mul_aux (r : ZMod 2) (φ ψ : SteenrodDual) : (r • φ) * ψ = r • (φ * ψ) := by
  have hsm : ∀ z, tensorEval (r • φ).1 ψ.1 z = r * tensorEval φ.1 ψ.1 z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => change (r * φ.1 a) * ψ.1 b = r * (φ.1 a * ψ.1 b); ring
    | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2, mul_add]
  ext a; exact hsm (steenrodCoprod a)

noncomputable instance : Algebra (ZMod 2) SteenrodDual where
  algebraMap :=
    { toFun := fun r => r • (1 : SteenrodDual)
      map_one' := by ext a; exact one_mul (steenrodCounit a)
      map_mul' := fun r s => by
        rw [smul_mul_aux, mul_comm_aux, smul_mul_aux, mul_comm_aux, one_mul_aux]
        ext a; change (r * s) * steenrodCounit a = r * (s * steenrodCounit a); ring
      map_zero' := by ext a; exact zero_mul (steenrodCounit a)
      map_add' := fun r s => by ext a; exact add_mul r s (steenrodCounit a) }
  commutes' _ _ := mul_comm_aux _ _
  smul_def' r φ := by change r • φ = (r • (1 : SteenrodDual)) * φ; rw [smul_mul_aux, one_mul_aux]

end SteenrodDual

lemma sqPolyAction_isHomogeneous {m d d' : ℕ} {a : SteenrodAlgebra} (ha : a ∈ steenrodDeg d)
    {f : PolyMod2 m} (hf : MvPolynomial.IsHomogeneous f d') :
    MvPolynomial.IsHomogeneous (sqPolyAction m a f) (d' + d) := by
  induction ha using Submodule.span_induction generalizing d' f with
  | mem x hx =>
    rcases hx with ⟨I, rfl, rfl⟩
    induction I generalizing d' f with
    | nil => simpa using hf
    | cons k L ih =>
      rw [sqMonomial_cons, map_mul, Module.End.mul_apply, sqPolyAction_sqGen, List.sum_cons,
        show d' + (k + L.sum) = (d' + L.sum) + k by omega]
      exact (sqPolyOp_isHomogeneous_and_vanish m (d' + L.sum) _ (ih hf)).1 k
  | zero => simp [MvPolynomial.isHomogeneous_zero]
  | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply]; exact (ih1 hf).add (ih2 hf)
  | smul r _ _ ih =>
    rw [map_smul, LinearMap.smul_apply]
    intro s hs; rw [MvPolynomial.coeff_smul] at hs
    exact ih hf fun h0 => hs (by rw [h0, smul_zero])

/-- Pairing functional for a single Milnor generator `ξₙ`:
`a ↦ coeff (x^{2^n}) (sqPolyAction 1 a x)`. -/
noncomputable def xiPairFn (n : ℕ) : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2 where
  toFun a := MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.X 0))
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

lemma xiPairFn_zero : xiPairFn 0 = steenrodCounit.toLinearMap := by
  ext a
  have ha : a ∈ ⨆ d : ℕ, steenrodDeg d := by rw [iSup_steenrodDeg_eq_top]; trivial
  induction ha using Submodule.iSup_induction' with
  | mem d u hu =>
    cases d with
    | zero =>
      have hu0 : u = steenrodCounit u • (1 : SteenrodAlgebra) := by
        have h1 := degProj_of_mem_steenrodDeg (d := 0) hu
        rw [if_pos rfl, degProj_zero_eq_counit] at h1; exact h1.symm
      rw [hu0]; simp [xiPairFn, map_smul, MvPolynomial.X, MvPolynomial.coeff_monomial]
    | succ d' =>
      rw [AlgHom.toLinearMap_apply, steenrodCounit_of_mem_steenrodDeg_pos (Nat.succ_pos d') hu]
      by_contra hnz
      have hhom := sqPolyAction_isHomogeneous hu (MvPolynomial.isHomogeneous_X (ZMod 2) (0 : Fin 1))
      have hw := hhom hnz
      rw [pow_zero] at hw
      simp [Finsupp.weight_apply] at hw
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]

/-- Algebra homomorphism `𝒜_* →ₐ[ZMod 2] SteenrodDual` realizing the Milnor pairing. -/
noncomputable def milnorToDual : MilnorDualSteenrod →ₐ[ZMod 2] SteenrodDual :=
  MvPolynomial.aeval fun k => ⟨xiPairFn (k + 1)⟩

lemma milnorToDual_xiGen (n : ℕ) : milnorToDual (xiGen n) = ⟨xiPairFn n⟩ := by
  cases n with
  | zero => rw [xiGen_zero, map_one]; ext a; exact (LinearMap.congr_fun xiPairFn_zero a).symm
  | succ k => simp [milnorToDual, xiGen]

/-- The **Milnor Hopf duality pairing** `⟨·, ·⟩ : 𝒜 × 𝒜_* → 𝔽₂`. -/
noncomputable def milnorPairing :
    SteenrodAlgebra →ₗ[ZMod 2] (MilnorDualSteenrod →ₗ[ZMod 2] ZMod 2) where
  toFun a :=
    { toFun := fun x => (milnorToDual x).1 a
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by rw [map_smul]; rfl }
  map_add' _ _ := by apply LinearMap.ext; intro _; simp [map_add]
  map_smul' _ _ := by apply LinearMap.ext; intro _; simp [map_smul]

@[simp] lemma milnorPairing_xiGen (a : SteenrodAlgebra) (n : ℕ) :
    milnorPairing a (xiGen n) =
      MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.X 0)) := by
  change (milnorToDual (xiGen n)).1 a = _; rw [milnorToDual_xiGen]; rfl

@[simp] lemma milnorPairing_one (a : SteenrodAlgebra) :
    milnorPairing a 1 = steenrodCounit a := by
  change (milnorToDual 1).1 a = _; rw [map_one]; rfl

/-- Induced tensor pairing `(𝒜 ⊗ 𝒜) × (𝒜_* ⊗ 𝒜_*) → 𝔽₂`. -/
noncomputable def milnorPairingTensor :
    (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2]
      ((MilnorDualSteenrod ⊗[ZMod 2] MilnorDualSteenrod) →ₗ[ZMod 2] ZMod 2) :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun a b => TensorProduct.lift (LinearMap.mk₂ (ZMod 2) (fun x y => milnorPairing a x * milnorPairing b y)
      (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul]; ring)
      (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]; ring)))
    (fun _ _ _ => by apply TensorProduct.ext'; intro x y; simp [map_add, add_mul])
    (fun _ _ _ => by apply TensorProduct.ext'; intro x y; simp [map_smul]; ring)
    (fun _ _ _ => by apply TensorProduct.ext'; intro x y; simp [map_add, mul_add])
    (fun _ _ _ => by apply TensorProduct.ext'; intro x y; simp [map_smul]; ring))

@[simp] lemma milnorPairingTensor_tmul (a b : SteenrodAlgebra) (x y : MilnorDualSteenrod) :
    milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (x ⊗ₜ[ZMod 2] y) =
      milnorPairing a x * milnorPairing b y := rfl

/-- **Hopf Duality (Coproduct of `𝒜` ↔ Product of `𝒜_*`):** `⟨a, x * y⟩ = ⟨Δ(a), x ⊗ y⟩`. -/
theorem milnorPairing_mul_right (a : SteenrodAlgebra) (x y : MilnorDualSteenrod) :
    milnorPairing a (x * y) = milnorPairingTensor (steenrodCoprod a) (x ⊗ₜ[ZMod 2] y) := by
  change (milnorToDual (x * y)).1 a = _
  rw [map_mul]
  have h : ∀ z, tensorEval (milnorToDual x).1 (milnorToDual y).1 z =
      milnorPairingTensor z (x ⊗ₜ[ZMod 2] y) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul _ _ => rfl
    | add _ _ ih1 ih2 => rw [map_add, map_add, LinearMap.add_apply, ih1, ih2]
  exact h (steenrodCoprod a)

/-! ### Part 2: Hopf Duality (`a * b` in `𝒜` ↔ `milnorCoprod` in `𝒜_*`) -/

noncomputable def mulEvalPoly (m : ℕ) (f g : PolyMod2 m) :
    (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] PolyMod2 m :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2) (fun a b => sqPolyAction m a f * sqPolyAction m b g)
    (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]))

lemma sqPolyAction_mul_poly (m : ℕ) (a : SteenrodAlgebra) :
    ∀ f g : PolyMod2 m, sqPolyAction m a (f * g) = mulEvalPoly m f g (steenrodCoprod a) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel a
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro f g
    change sqPolyAction m (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) (f * g) =
      mulEvalPoly m f g (steenrodCoprod (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)))
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, map_one, map_one, Algebra.TensorProduct.one_def]
    simp [mulEvalPoly]
  | grade1 n =>
    intro f g
    change sqPolyAction m (sqGen n) (f * g) = mulEvalPoly m f g (steenrodCoprod (sqGen n))
    rw [sqPolyAction_sqGen, sqPolyOp_mul, steenrodCoprod_sqGen, map_sum]
    exact Finset.sum_congr rfl fun p _ => by simp [mulEvalPoly]
  | add _ _ ih1 ih2 => intro f g; simp only [map_add, LinearMap.add_apply, ih1, ih2]
  | mul w1 w2 ih1 ih2 =>
    intro f g
    rw [map_mul (RingQuot.mkAlgHom (ZMod 2) SteenrodRel), map_mul (sqPolyAction m),
      Module.End.mul_apply, ih2 f g, map_mul steenrodCoprod]
    have hstep : ∀ z1 z2 : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        (∀ f' g', sqPolyAction m (RingQuot.mkAlgHom (ZMod 2) SteenrodRel w1) (f' * g') = mulEvalPoly m f' g' z1) →
        sqPolyAction m (RingQuot.mkAlgHom (ZMod 2) SteenrodRel w1) (mulEvalPoly m f g z2) = mulEvalPoly m f g (z1 * z2) := by
      intro z1 z2 hz1
      induction z2 using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change sqPolyAction m (RingQuot.mkAlgHom (ZMod 2) SteenrodRel w1) (sqPolyAction m u f * sqPolyAction m v g) = _
        rw [hz1]; clear hz1
        induction z1 using TensorProduct.induction_on with
        | zero => simp
        | tmul _ _ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]; simp [mulEvalPoly, map_mul, Module.End.mul_apply]
        | add _ _ ihu ihv => rw [add_mul, map_add, map_add, ihu, ihv]
      | add _ _ ihu ihv => rw [mul_add, map_add, map_add, map_add, ihu, ihv]
    exact hstep _ _ ih1

lemma sqPolyAction_pow2_ge {m : ℕ} (a : SteenrodAlgebra) (c : ℕ) :
    ∀ f : PolyMod2 m, (∀ e ∈ f.support, IsPow2Mono e ∧ ∀ r, c ≤ e r) →
      ∀ e ∈ (sqPolyAction m a f).support, IsPow2Mono e ∧ ∀ r, c ≤ e r := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel a
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro f hf e he
    change e ∈ (sqPolyAction m (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) f).support at he
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      map_one, Module.End.one_apply] at he
    exact hf e (MvPolynomial.support_smul he)
  | grade1 n =>
    intro f hf e he
    change e ∈ (sqPolyAction m (sqGen n) f).support at he
    rw [sqPolyAction_sqGen] at he
    change e ∈ (sqPolyOp m n f).support at he
    rw [MvPolynomial.as_sum f, map_sum] at he
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨s, hs, hes⟩
    have hcoeff : MvPolynomial.coeff s f = 1 := by
      have hne := MvPolynomial.mem_support_iff.mp hs
      generalize MvPolynomial.coeff s f = v at hne ⊢; fin_cases v
      · exact absurd rfl hne
      · rfl
    rw [hcoeff, sqPolyOp_monomial_of_isPow2 n (hf s hs).1] at hes
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hes) with ⟨S, _, heS⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at heS
    split_ifs at heS with hde
    · subst hde
      refine ⟨isPow2Mono_doubleOn (hf s hs).1, fun r => ?_⟩
      rw [doubleOn_apply]; have := (hf s hs).2 r; split_ifs <;> omega
    · exact absurd rfl heS
  | add _ _ ih1 ih2 =>
    intro f hf e he
    rw [map_add, map_add, LinearMap.add_apply] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ih1 f hf e h
    · exact ih2 f hf e h
  | mul _ _ ih1 ih2 =>
    intro f hf e he
    rw [map_mul, map_mul, Module.End.mul_apply] at he
    exact ih1 _ (ih2 f hf) e he

private lemma two_pow_add_two_pow_eq {r s n : ℕ} (hn : 1 ≤ n) (h : 2 ^ r + 2 ^ s = 2 ^ n) :
    r = n - 1 ∧ s = n - 1 := by
  have hne : ∀ a b, a < b → 2 ^ a + 2 ^ b ≠ 2 ^ n := fun a b hab heq => by
    have han : a < n := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right Nat.two_pos hge; have := Nat.two_pow_pos b; omega
    have hmul : 2 ^ a * (1 + 2 ^ (b - a)) = 2 ^ a * 2 ^ (n - a) := by
      rw [mul_add, mul_one, ← pow_add, ← pow_add, show a + (b - a) = b by omega,
        show a + (n - a) = n by omega, heq]
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hmul
    have h1 : (1 + 2 ^ (b - a)) % 2 = 1 := by rw [show b - a = (b - a - 1) + 1 by omega, pow_succ]; omega
    have h2 : (2 ^ (n - a)) % 2 = 0 := by rw [show n - a = (n - a - 1) + 1 by omega, pow_succ]; omega
    omega
  have hrs : r = s := by
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact absurd h (hne r s hlt)
    · exact heq
    · exact absurd (by omega) (hne s r hgt)
  subst hrs
  have hrn : r + 1 = n := Nat.pow_right_injective (by omega : 1 < 2) (by dsimp; rw [pow_succ]; omega)
  omega

private lemma coeff_two_pow_mul_of_isPow2 {n : ℕ} (hn : 1 ≤ n) {u v : PolyMod2 1}
    (hu : ∀ e ∈ u.support, IsPow2Mono e) (hv : ∀ e ∈ v.support, IsPow2Mono e) :
    MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (u * v) =
      MvPolynomial.coeff (Finsupp.single 0 (2 ^ (n - 1))) u *
        MvPolynomial.coeff (Finsupp.single 0 (2 ^ (n - 1))) v := by
  rw [MvPolynomial.coeff_mul]
  let p0 : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := (Finsupp.single 0 (2 ^ (n - 1)), Finsupp.single 0 (2 ^ (n - 1)))
  have hp0 : p0 ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) (2 ^ n)) := by
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
    congr 1; have hsub : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ]
    omega
  rw [Finset.sum_eq_single p0]
  · intro p hp hne
    by_cases h1 : MvPolynomial.coeff p.1 u = 0
    · rw [h1, zero_mul]
    · by_cases h2 : MvPolynomial.coeff p.2 v = 0
      · rw [h2, mul_zero]
      · exfalso
        rcases hu p.1 (MvPolynomial.mem_support_iff.mpr h1) 0 with ⟨r, hr⟩
        rcases hv p.2 (MvPolynomial.mem_support_iff.mpr h2) 0 with ⟨s, hs⟩
        have hsum := congrArg (fun e : Fin 1 →₀ ℕ => e 0) (Finset.mem_antidiagonal.mp hp)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hr, hs] at hsum
        rcases two_pow_add_two_pow_eq hn hsum with ⟨rfl, rfl⟩
        apply hne; apply Prod.ext <;> (apply Finsupp.ext; intro i; fin_cases i; simp [p0, hr, hs])
  · intro hnot; exact absurd hp0 hnot

private lemma coeff_sqPolyAction_X_pow_two_pow :
    ∀ (i n : ℕ), i ≤ n → ∀ (a : SteenrodAlgebra),
      MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.X 0 ^ 2 ^ i)) =
        milnorPairing a (xiGen (n - i) ^ 2 ^ i)
  | 0, n, _, a => by simp [pow_zero]
  | i + 1, n, hi, a => by
    let xpow : PolyMod2 1 := (MvPolynomial.X (0 : Fin 1) : PolyMod2 1) ^ 2 ^ i
    have hpow : (MvPolynomial.X (0 : Fin 1) : PolyMod2 1) ^ 2 ^ (i + 1) = xpow * xpow := by
      dsimp only [xpow]; rw [← pow_add, pow_succ]; ring_nf
    rw [hpow, sqPolyAction_mul_poly]
    have hXpow : ∀ e ∈ xpow.support, IsPow2Mono e ∧ ∀ r : Fin 1, 2 ^ i ≤ e r := fun e he => by
      have hm : xpow = MvPolynomial.monomial (Finsupp.single 0 (2 ^ i)) 1 := by
        dsimp only [xpow]; rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      rw [hm, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h; exact ⟨fun r => by fin_cases r; exact ⟨i, by simp⟩, fun r => by fin_cases r; simp⟩
      · exact absurd rfl he
    have hlin : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (mulEvalPoly 1 xpow xpow z) =
        milnorPairingTensor z ((xiGen (n - (i + 1)) ^ 2 ^ i) ⊗ₜ[ZMod 2] (xiGen (n - (i + 1)) ^ 2 ^ i)) :=
      fun z => by induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          change MvPolynomial.coeff _ (sqPolyAction 1 u xpow * sqPolyAction 1 v xpow) = _
          rw [coeff_two_pow_mul_of_isPow2 (by omega)
            (fun e he => (sqPolyAction_pow2_ge u (2 ^ i) xpow hXpow e he).1)
            (fun e he => (sqPolyAction_pow2_ge v (2 ^ i) xpow hXpow e he).1),
            coeff_sqPolyAction_X_pow_two_pow i (n - 1) (by omega) u,
            coeff_sqPolyAction_X_pow_two_pow i (n - 1) (by omega) v,
            show n - 1 - i = n - (i + 1) by omega]; rfl
        | add _ _ ih1 ih2 => rw [map_add, MvPolynomial.coeff_add, map_add, LinearMap.add_apply, ih1, ih2]
    rw [hlin (steenrodCoprod a), ← milnorPairing_mul_right, ← pow_add, pow_succ, mul_two]

private lemma milnorPairing_mul_left_xiGen (a b : SteenrodAlgebra) (n : ℕ) :
    milnorPairing (a * b) (xiGen n) =
      milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod (xiGen n)) := by
  rw [milnorPairing_xiGen, map_mul, Module.End.mul_apply, milnorCoprod_xiGen, map_sum]
  set f := sqPolyAction 1 b (MvPolynomial.X 0)
  have hf_pow2 : ∀ e ∈ f.support, IsPow2Mono e := fun e he =>
    (sqPolyAction_pow2_ge b 1 (MvPolynomial.X 0) (fun s hs => by
      rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with h
      · subst h; exact ⟨fun r => by fin_cases r; exact ⟨0, by simp⟩, fun r => by fin_cases r; simp⟩
      · exact absurd rfl hs) e he).1
  have hmono_eq : ∀ i, MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (2 ^ i)) (1 : ZMod 2) =
      MvPolynomial.X 0 ^ 2 ^ i := fun i => by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hf_sum : MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a f) =
      ∑ e ∈ f.support, MvPolynomial.coeff e f *
        MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.monomial e 1)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show MvPolynomial.monomial e (MvPolynomial.coeff e f) =
        MvPolynomial.coeff e f • MvPolynomial.monomial e 1 by simp [MvPolynomial.smul_monomial],
      map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  rw [hf_sum]
  have hvan : ∀ i, n < i →
      MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.X 0 ^ 2 ^ i)) = 0 := by
    intro i hi; by_contra hnz
    have hge := (sqPolyAction_pow2_ge a (2 ^ i) (MvPolynomial.X 0 ^ 2 ^ i) (fun s hs => by
      rw [← hmono_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hs
      split_ifs at hs with h
      · subst h; exact ⟨fun r => by fin_cases r; exact ⟨i, by simp⟩, fun r => by fin_cases r; simp⟩
      · exact absurd rfl hs) _ (MvPolynomial.mem_support_iff.mpr hnz)).2 0
    simp only [Finsupp.single_eq_same] at hge
    have hlt : 2 ^ n < 2 ^ i := Nat.pow_lt_pow_right (by omega : 1 < 2) hi
    omega
  let S := (Finset.range (n + 1)).filter (fun i => Finsupp.single (0 : Fin 1) (2 ^ i) ∈ f.support)
  have he_char : ∀ e ∈ f.support, e 0 ≤ 2 ^ n →
      e = Finsupp.single 0 (2 ^ Nat.log 2 (e 0)) ∧ Nat.log 2 (e 0) ≤ n := fun e he hle => by
    rcases hf_pow2 e he 0 with ⟨i, hi⟩
    have hlog : Nat.log 2 (e 0) = i := by rw [hi, Nat.log_pow (by omega : 1 < 2)]
    refine ⟨Finsupp.ext fun r => by fin_cases r; rw [hlog]; simpa using hi, ?_⟩
    rw [hlog]; by_contra hgt; push Not at hgt
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
  have hLHS : ∑ e ∈ f.support, MvPolynomial.coeff e f *
      MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.monomial e 1)) =
      ∑ i ∈ S, milnorPairing a (xiGen (n - i) ^ 2 ^ i) * milnorPairing b (xiGen i) := by
    have hfilt : ∑ e ∈ f.support, MvPolynomial.coeff e f *
        MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.monomial e 1)) =
        ∑ e ∈ f.support.filter (fun e => e 0 ≤ 2 ^ n), MvPolynomial.coeff e f *
          MvPolynomial.coeff (Finsupp.single 0 (2 ^ n)) (sqPolyAction 1 a (MvPolynomial.monomial e 1)) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      rcases hf_pow2 e he 0 with ⟨i, hi⟩
      have he_eq : e = Finsupp.single 0 (2 ^ i) := Finsupp.ext fun r => by fin_cases r; simpa using hi
      have hlt : n < i := by
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_right Nat.two_pos hle; have := hnot he; omega
      rw [he_eq, hmono_eq, hvan i hlt, mul_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun e _ => Nat.log 2 (e 0)) ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter] at he
      rcases he_char e he.1 he.2 with ⟨he_eq, hle⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, he_eq ▸ he.1⟩
    · intro e1 he1 e2 he2 hlog
      rw [(he_char e1 (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he1).2).1,
        (he_char e2 (Finset.mem_filter.mp he2).1 (Finset.mem_filter.mp he2).2).1, hlog]
    · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨Finsupp.single 0 (2 ^ i), ?_, by simp [Nat.log_pow (by omega : 1 < 2)]⟩
      have hpow_le : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos (Nat.lt_succ_iff.mp hi.1)
      simp only [Finset.mem_filter, Finsupp.single_eq_same]; exact ⟨hi.2, hpow_le⟩
    · intro e he; simp only [Finset.mem_filter] at he
      rcases he_char e he.1 he.2 with ⟨he_eq, hle⟩
      conv_lhs => rw [he_eq]
      rw [hmono_eq, coeff_sqPolyAction_X_pow_two_pow _ n hle a, mul_comm, milnorPairing_xiGen]
  rw [hLHS]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
  simp only [S, Finset.mem_filter, not_and] at hnot
  have h0 : MvPolynomial.coeff (Finsupp.single (0 : Fin 1) (2 ^ i)) f = 0 :=
    MvPolynomial.notMem_support_iff.mp (hnot hi)
  rw [milnorPairing_xiGen]
  change milnorPairing a _ * MvPolynomial.coeff (Finsupp.single (0 : Fin 1) (2 ^ i)) f = 0
  rw [h0, mul_zero]

private noncomputable def pair22 (wx wy : MilnorDualSteenrod ⊗[ZMod 2] MilnorDualSteenrod) :
    (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2]
      ((SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] ZMod 2) :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
    (fun a1 a2 => TensorProduct.lift (LinearMap.mk₂ (ZMod 2)
      (fun b1 b2 => milnorPairingTensor (a1 ⊗ₜ[ZMod 2] b1) wx * milnorPairingTensor (a2 ⊗ₜ[ZMod 2] b2) wy)
      (fun _ _ _ => by simp [TensorProduct.tmul_add, map_add, add_mul])
      (fun _ _ _ => by simp [TensorProduct.tmul_smul, map_smul]; ring)
      (fun _ _ _ => by simp [TensorProduct.tmul_add, map_add, mul_add])
      (fun _ _ _ => by simp [TensorProduct.tmul_smul, map_smul]; ring)))
    (fun _ _ _ => by apply TensorProduct.ext'; intro b1 b2; simp [TensorProduct.add_tmul, map_add, add_mul])
    (fun _ _ _ => by apply TensorProduct.ext'; intro b1 b2; simp [← TensorProduct.smul_tmul', map_smul]; ring)
    (fun _ _ _ => by apply TensorProduct.ext'; intro b1 b2; simp [TensorProduct.add_tmul, map_add, mul_add])
    (fun _ _ _ => by apply TensorProduct.ext'; intro b1 b2; simp [← TensorProduct.smul_tmul', map_smul]; ring))

private lemma milnorPairing_mul_left_prod {x y : MilnorDualSteenrod}
    (hx : ∀ a b, milnorPairing (a * b) x = milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod x))
    (hy : ∀ a b, milnorPairing (a * b) y = milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod y)) :
    ∀ a b, milnorPairing (a * b) (x * y) =
      milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod (x * y)) := by
  intro a b
  rw [milnorPairing_mul_right, map_mul steenrodCoprod, map_mul milnorCoprod]
  have hL : ∀ za zb, milnorPairingTensor (za * zb) (x ⊗ₜ[ZMod 2] y) =
      pair22 (milnorCoprod x) (milnorCoprod y) za zb := fun za zb => by
    induction za using TensorProduct.induction_on with
    | zero => simp
    | tmul a1 a2 =>
      induction zb using TensorProduct.induction_on with
      | zero => simp
      | tmul b1 b2 =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, milnorPairingTensor_tmul, hx a1 b1, hy a2 b2]; rfl
      | add _ _ ih1 ih2 => rw [mul_add, map_add, map_add, LinearMap.add_apply, ih1, ih2]
    | add _ _ ih1 ih2 => rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih1, ih2]
  have hR : ∀ wx wy, milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (wx * wy) =
      pair22 wx wy (steenrodCoprod a) (steenrodCoprod b) := fun wx wy => by
    have heq : ∀ (F G : (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2]
        ((SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] ZMod 2)),
        (∀ a1 a2 b1 b2, F (a1 ⊗ₜ[ZMod 2] a2) (b1 ⊗ₜ[ZMod 2] b2) = G (a1 ⊗ₜ[ZMod 2] a2) (b1 ⊗ₜ[ZMod 2] b2)) →
        F (steenrodCoprod a) (steenrodCoprod b) = G (steenrodCoprod a) (steenrodCoprod b) := fun F G h =>
      congrArg (fun φ => φ (steenrodCoprod a) (steenrodCoprod b))
        (TensorProduct.ext' fun a1 a2 => TensorProduct.ext' fun b1 b2 => h a1 a2 b1 b2)
    induction wx using TensorProduct.induction_on with
    | zero =>
      rw [zero_mul, map_zero]
      exact (heq (pair22 0 wy) 0 fun _ _ _ _ => by simp [pair22]).symm
    | tmul x1 x2 =>
      induction wy using TensorProduct.induction_on with
      | zero =>
        rw [mul_zero, map_zero]
        exact (heq (pair22 (x1 ⊗ₜ[ZMod 2] x2) 0) 0 fun _ _ _ _ => by simp [pair22]).symm
      | tmul y1 y2 =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, milnorPairingTensor_tmul,
          milnorPairing_mul_right a x1 y1, milnorPairing_mul_right b x2 y2]
        let F : (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2]
            ((SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] ZMod 2) :=
          LinearMap.mk₂ (ZMod 2) (fun z1 z2 => milnorPairingTensor z1 (x1 ⊗ₜ[ZMod 2] y1) *
              milnorPairingTensor z2 (x2 ⊗ₜ[ZMod 2] y2))
            (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by simp [map_smul]; ring)
            (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _ => by simp [map_smul]; ring)
        exact heq F (pair22 (x1 ⊗ₜ[ZMod 2] x2) (y1 ⊗ₜ[ZMod 2] y2)) fun _ _ _ _ => by
          simp only [F, pair22, TensorProduct.lift.tmul, LinearMap.mk₂_apply, milnorPairingTensor_tmul]; ring
      | add y1 y2 ih1 ih2 =>
        rw [mul_add, map_add, ih1, ih2]
        exact (heq (pair22 (x1 ⊗ₜ[ZMod 2] x2) (y1 + y2))
          (pair22 (x1 ⊗ₜ[ZMod 2] x2) y1 + pair22 (x1 ⊗ₜ[ZMod 2] x2) y2)
          fun _ _ _ _ => by simp [pair22, map_add, mul_add]).symm
    | add x1 x2 ih1 ih2 =>
      rw [add_mul, map_add, ih1, ih2]
      exact (heq (pair22 (x1 + x2) wy) (pair22 x1 wy + pair22 x2 wy)
        fun _ _ _ _ => by simp [pair22, map_add, add_mul]).symm
  rw [hL, ← hR]

/-- **Hopf Duality (Multiplication in `𝒜` ↔ Milnor Coproduct in `𝒜_*`):**
`⟨a * b, x⟩ = ⟨a ⊗ b, Δ(x)⟩`. -/
theorem milnorPairing_mul_left (a b : SteenrodAlgebra) (x : MilnorDualSteenrod) :
    milnorPairing (a * b) x = milnorPairingTensor (a ⊗ₜ[ZMod 2] b) (milnorCoprod x) := by
  revert a b
  induction x using MvPolynomial.induction_on with
  | C r =>
    intro a b
    have hC : MvPolynomial.C r = r • (1 : MilnorDualSteenrod) := by
      rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
    rw [hC, map_smul, map_smul, map_smul, map_one (f := milnorCoprod), Algebra.TensorProduct.one_def,
      milnorPairing_one, milnorPairingTensor_tmul, milnorPairing_one, milnorPairing_one, map_mul]
  | add _ _ ihp ihq => intro a b; simp only [map_add, ihp, ihq]
  | mul_X _ k ihp => exact milnorPairing_mul_left_prod ihp fun a b => milnorPairing_mul_left_xiGen a b (k + 1)

end SymmetryPhysics.Topology.GeometricBordism
