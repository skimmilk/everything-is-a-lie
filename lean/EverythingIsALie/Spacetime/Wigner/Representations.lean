/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.Orbits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Wigner's Classification Stage 1.5: Poincaré Double Cover, Helicity, Spin, and Pauli–Lubanski

1. **Double-Cover Poincaré Group (`PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`):** Group law, projection, normal translations, conjugation.
2. **Massless Particles & Quantized Helicity (`ISO2 = U(1) ⋉ ℂ`):** Exact isomorphism onto `{A ∈ SL(2, ℂ) | A · p₀ = p₀}`, triviality
   of null-plane translations in finite-dimensional continuous unitary reps, and `U(1)` character classification (`n = 2h ∈ ℤ`, parity `(-1)^n`).
3. **Massive Particles & Spin-`j` (`SU(2)`):** `(n+1)`-dimensional unitary `SpinRep n` (`n = 2j`), `SU(2)`-invariant Bombieri inner product,
   boson/fermion parity `(-1)^n`, weight spectrum `{-j,…,j}`, ladder operators `J_±`, and irreducibility.
4. **Pauli–Lubanski Pseudovector `W^μ` & Casimir Identities:** `W · P = 0`, massive `W² = -m² j(j+1) id`, massless `W^μ = h P^μ`, `W² = 0`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix InnerProductSpace
noncomputable section

/-! ### Section 1: Double-Cover Poincaré Group `SL(2, ℂ) ⋉ ℝ^{1,3}` -/
theorem sl2Act_add (A : SL2C) (p q : Momentum) : sl2Act A (p + q) = sl2Act A p + sl2Act A q :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_add, Matrix.mul_add, Matrix.add_mul])
theorem sl2Act_smul (A : SL2C) (c : ℝ) (p : Momentum) : sl2Act A (c • p) = c • sl2Act A p :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_smul])

/-- Spinor double cover of the proper orthochronous Poincaré group `SL(2, ℂ) ⋉ ℝ^{1,3}`. -/
@[ext] structure PoincareCover where
  rot : SL2C
  trans : Momentum
instance : Group PoincareCover where
  mul g₁ g₂ := ⟨g₁.rot * g₂.rot, g₁.trans + sl2Act g₁.rot g₂.trans⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.rot⁻¹, -(sl2Act g.rot⁻¹ g.trans)⟩
  mul_assoc g₁ g₂ g₃ := PoincareCover.ext (mul_assoc _ _ _) (by change g₁.trans + sl2Act g₁.rot g₂.trans + sl2Act (g₁.rot * g₂.rot) g₃.trans = g₁.trans + sl2Act g₁.rot (g₂.trans + sl2Act g₂.rot g₃.trans); rw [sl2Act_add, sl2Act_mul, add_assoc])
  one_mul g := PoincareCover.ext (one_mul _) (by change 0 + sl2Act 1 g.trans = g.trans; rw [zero_add, sl2Act_one])
  mul_one g := PoincareCover.ext (mul_one _) (by change g.trans + sl2Act g.rot 0 = g.trans; rw [sl2Act_zero, add_zero])
  inv_mul_cancel g := PoincareCover.ext (inv_mul_cancel _) (by change -(sl2Act g.rot⁻¹ g.trans) + sl2Act g.rot⁻¹ g.trans = 0; simp)

def poincareToSL2C : PoincareCover →* SL2C := ⟨⟨PoincareCover.rot, rfl⟩, fun _ _ => rfl⟩
def poincareTrans (a : Momentum) : PoincareCover := ⟨1, a⟩
def poincareRot (A : SL2C) : PoincareCover := ⟨A, 0⟩
def poincareTransHom : Multiplicative Momentum →* PoincareCover :=
  ⟨⟨fun a => poincareTrans (Multiplicative.toAdd a), rfl⟩, fun _ _ => PoincareCover.ext (one_mul 1).symm (by change _ = _ + sl2Act 1 _; rw [sl2Act_one]; rfl)⟩
def poincareRotHom : SL2C →* PoincareCover :=
  ⟨⟨poincareRot, rfl⟩, fun A _ => PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero])⟩
theorem poincareToSL2C_surjective : Function.Surjective poincareToSL2C := fun A => ⟨poincareRot A, rfl⟩
theorem poincareTransHom_injective : Function.Injective poincareTransHom := fun _ _ h => Multiplicative.toAdd.injective (congr_arg PoincareCover.trans h)
theorem poincareToSL2C_ker_iff (g : PoincareCover) : poincareToSL2C g = 1 ↔ ∃ a : Momentum, g = poincareTrans a :=
  ⟨fun h => ⟨g.trans, PoincareCover.ext h rfl⟩, by rintro ⟨a, rfl⟩; rfl⟩
theorem poincare_conj_trans (g : PoincareCover) (a : Momentum) : g * poincareTrans a * g⁻¹ = poincareTrans (sl2Act g.rot a) :=
  PoincareCover.ext (by change g.rot * 1 * g.rot⁻¹ = 1; simp) (by
    change g.trans + sl2Act g.rot a + sl2Act (g.rot * 1) (-(sl2Act g.rot⁻¹ g.trans)) = sl2Act g.rot a; rw [mul_one, sl2Act_neg, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]; abel)

/-! ### Section 2: Massless Little Group `ISO(2)` & Quantized Helicity -/
/-- Double cover of the massless little group `ISO(2) = U(1) ⋉ ℂ` inside `SL(2, ℂ)`. -/
@[ext] structure ISO2 where
  angle : Circle
  trans : ℂ
instance : Group ISO2 where
  mul g₁ g₂ := ⟨g₁.angle * g₂.angle, g₁.trans + (g₁.angle : ℂ) ^ 2 * g₂.trans⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.angle⁻¹, -((g.angle⁻¹ : Circle) : ℂ) ^ 2 * g.trans⟩
  mul_assoc g₁ g₂ g₃ := ISO2.ext (mul_assoc _ _ _) (by change g₁.trans + (g₁.angle : ℂ) ^ 2 * g₂.trans + ((g₁.angle * g₂.angle : Circle) : ℂ) ^ 2 * g₃.trans = g₁.trans + (g₁.angle : ℂ) ^ 2 * (g₂.trans + (g₂.angle : ℂ) ^ 2 * g₃.trans); rw [Circle.coe_mul]; ring)
  one_mul g := ISO2.ext (one_mul _) (by change (0 : ℂ) + (1 : ℂ) ^ 2 * g.trans = g.trans; ring)
  mul_one g := ISO2.ext (mul_one _) (by change g.trans + (g.angle : ℂ) ^ 2 * 0 = g.trans; ring)
  inv_mul_cancel g := ISO2.ext (inv_mul_cancel _) (by change -((g.angle⁻¹ : Circle) : ℂ) ^ 2 * g.trans + ((g.angle⁻¹ : Circle) : ℂ) ^ 2 * g.trans = 0; ring)

def iso2Rot (u : Circle) : ISO2 := ⟨u, 0⟩
def iso2Trans (w : ℂ) : ISO2 := ⟨1, w⟩
lemma iso2Rot_mul (u₁ u₂ : Circle) : iso2Rot (u₁ * u₂) = iso2Rot u₁ * iso2Rot u₂ := ISO2.ext rfl (by change (0 : ℂ) = 0 + (u₁ : ℂ) ^ 2 * 0; ring)
lemma iso2Trans_add (w₁ w₂ : ℂ) : iso2Trans (w₁ + w₂) = iso2Trans w₁ * iso2Trans w₂ := ISO2.ext (one_mul 1).symm (by change w₁ + w₂ = w₁ + (1 : ℂ) ^ 2 * w₂; ring)
lemma iso2_decomp (g : ISO2) : g = iso2Trans g.trans * iso2Rot g.angle := ISO2.ext (one_mul g.angle).symm (by change g.trans = g.trans + (1 : ℂ) ^ 2 * 0; ring)
lemma iso2_trans_mul (w : ℂ) (g : ISO2) : iso2Trans w * g = g * iso2Trans (((g.angle⁻¹ : Circle) : ℂ) ^ 2 * w) :=
  ISO2.ext (by change 1 * g.angle = g.angle * 1; simp) (by
    change w + (1 : ℂ) ^ 2 * g.trans = g.trans + (g.angle : ℂ) ^ 2 * (((g.angle⁻¹ : Circle) : ℂ) ^ 2 * w); rw [← mul_assoc, ← mul_pow]; simp [add_comm])

/-- Faithful embedding of `ISO2` into `SL(2, ℂ)` onto `{A | sl2Act A masslessRep = masslessRep}`. -/
def iso2ToSL2C : ISO2 →* SL2C where
  toFun g := ⟨!![(g.angle : ℂ), g.trans * (g.angle : ℂ)⁻¹; 0, (g.angle : ℂ)⁻¹], by rw [Matrix.det_fin_two]; simp⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) _ _ <;> simp [show (1 : ISO2).angle = 1 from rfl, show (1 : ISO2).trans = 0 from rfl])
  map_mul' g₁ g₂ := Subtype.ext (by
    have h1 := Circle.coe_ne_zero g₁.angle; have h2 := Circle.coe_ne_zero g₂.angle
    ext i j; fin_cases i <;> fin_cases j <;> change _ = (!![(g₁.angle : ℂ), g₁.trans * (g₁.angle : ℂ)⁻¹; 0, (g₁.angle : ℂ)⁻¹] * !![(g₂.angle : ℂ), g₂.trans * (g₂.angle : ℂ)⁻¹; 0, (g₂.angle : ℂ)⁻¹]) _ _
    · change ((g₁.angle * g₂.angle : Circle) : ℂ) = _; rw [Circle.coe_mul]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change (g₁.trans + (g₁.angle : ℂ) ^ 2 * g₂.trans) * ((g₁.angle * g₂.angle : Circle) : ℂ)⁻¹ = _; rw [Circle.coe_mul]; simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h1, h2]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change ((g₁.angle * g₂.angle : Circle) : ℂ)⁻¹ = _; rw [Circle.coe_mul]; simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h1, h2])

lemma iso2ToSL2C_val (g : ISO2) : (iso2ToSL2C g).1 = !![(g.angle : ℂ), g.trans * (g.angle : ℂ)⁻¹; 0, (g.angle : ℂ)⁻¹] := rfl
theorem iso2ToSL2C_injective : Function.Injective iso2ToSL2C := fun g₁ g₂ h => by
  have hu : g₁.angle = g₂.angle := Subtype.ext (congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0)
  have h01 : g₁.trans * (g₁.angle : ℂ)⁻¹ = g₂.trans * (g₂.angle : ℂ)⁻¹ := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
  rw [hu] at h01; exact ISO2.ext hu (mul_right_cancel₀ (inv_ne_zero (Circle.coe_ne_zero g₂.angle)) h01)
theorem iso2ToSL2C_exp (θ : ℝ) (w : ℂ) : (iso2ToSL2C ⟨Circle.exp θ, w⟩).1 = iso2Mat θ w := by
  rw [iso2ToSL2C_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [iso2Mat, Circle.coe_exp, Complex.exp_neg]
theorem iso2ToSL2C_neg_one : iso2ToSL2C ⟨-1, 0⟩ = -1 := Subtype.ext (by rw [iso2ToSL2C_val]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem iso2ToSL2C_range : Set.range iso2ToSL2C = {A : SL2C | sl2Act A masslessRep = masslessRep} := by
  ext A; simp only [Set.mem_range, Set.mem_ofPred_eq, stabilizer_massless_iff]; constructor
  · rintro ⟨⟨u, w⟩, rfl⟩; set θ := (u : ℂ).arg
    have hu : Complex.exp ((θ : ℂ) * I) = (u : ℂ) := by rw [← Circle.coe_exp, Circle.exp_arg]
    refine ⟨θ, w * (u : ℂ)⁻¹, ?_⟩; rw [iso2ToSL2C_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, hu]
  · rintro ⟨θ, z, hA⟩; refine ⟨⟨Circle.exp θ, z * Complex.exp ((θ : ℂ) * I)⟩, Subtype.ext ?_⟩
    rw [iso2ToSL2C_exp, hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [iso2Mat, mul_assoc, ← Complex.exp_add]

private lemma exists_simultaneous_eigenvector {U : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    {ι : Type*} (F : ι → (U →ₗ[ℂ] U)) (hcomm : ∀ i j, F i ∘ₗ F j = F j ∘ₗ F i) : ∃ (v : U) (χ : ι → ℂ), v ≠ 0 ∧ ∀ i, F i v = χ i • v := by
  classical
  suffices ∀ n : ℕ, ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U], Module.finrank ℂ U = n →
      ∀ (F : ι → (U →ₗ[ℂ] U)), (∀ i j, F i ∘ₗ F j = F j ∘ₗ F i) → ∃ (v : U) (χ : ι → ℂ), v ≠ 0 ∧ ∀ i, F i v = χ i • v from
    this (Module.finrank ℂ U) U rfl F hcomm
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ _ hdim F hcomm
    by_cases hscal : ∀ i, ∃ c : ℂ, F i = c • LinearMap.id
    · obtain ⟨v, hv⟩ := exists_ne (0 : U); choose χ hχ using hscal; exact ⟨v, χ, hv, fun i => by simp [hχ i]⟩
    · push Not at hscal; obtain ⟨i₀, hi₀⟩ := hscal; obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (F i₀ : Module.End ℂ U)
      set E : Submodule ℂ U := Module.End.eigenspace (F i₀) μ; have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hμ
      have hne : E ≠ ⊤ := fun h => hi₀ μ (LinearMap.ext fun x => Module.End.mem_eigenspace_iff.mp (by rw [show Module.End.eigenspace (F i₀) μ = ⊤ from h]; trivial))
      have hinv : ∀ j, ∀ x ∈ E, F j x ∈ E := fun j x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢; have := congr_arg (fun f => f x) (hcomm i₀ j); simp only [LinearMap.comp_apply] at this; rw [this, hx, map_smul]
      obtain ⟨v, χ, hv, hFv⟩ := ih (Module.finrank ℂ E) (hdim ▸ Submodule.finrank_lt hne) E rfl
        (fun j => (F j).restrict (hinv j)) (fun i j => LinearMap.ext fun x => Subtype.ext (congr_arg (fun f => f x.1) (hcomm i j)))
      exact ⟨v.1, χ, fun h => hv (Subtype.ext h), fun i => congr_arg Subtype.val (hFv i)⟩

private lemma linearIndependent_of_distinct_eigenchars {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (F : ι → (V →ₗ[ℂ] V)) {S : Finset (ι → ℂ)} {v : (ι → ℂ) → V}
    (hv_ne : ∀ χ ∈ S, v χ ≠ 0) (hv_eig : ∀ χ ∈ S, ∀ i, F i (v χ) = χ i • v χ) : LinearIndependent ℂ (fun χ : S => v χ.1) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (S : Finset (ι → ℂ)) (d : (ι → ℂ) → ℂ), S.card = n → (∀ χ ∈ S, v χ ≠ 0) →
      (∀ χ ∈ S, ∀ i, F i (v χ) = χ i • v χ) → (∑ χ ∈ S, d χ • v χ = 0) → ∀ χ ∈ S, d χ = 0 := by
    intro n; induction n with
    | zero => intro S _ hc _ _ _ χ hχ; exact absurd (Finset.card_eq_zero.mp hc ▸ hχ) (Finset.notMem_empty _)
    | succ n ih =>
      intro S d hcard hne heig hsum ψ hψ
      by_cases hS1 : S.erase ψ = ∅
      · exact (smul_eq_zero.mp (by rw [← hsum, Finset.sum_eq_single ψ (fun φ hφ h => absurd (Finset.mem_erase.mpr ⟨h, hφ⟩) (hS1 ▸ Finset.notMem_empty _)) (fun h => absurd hψ h)])).resolve_right (hne ψ hψ)
      · obtain ⟨χ₁, hχ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hS1; obtain ⟨hχ₁_ne, hχ₁_mem⟩ := Finset.mem_erase.mp hχ₁
        obtain ⟨i, hi⟩ : ∃ i, χ₁ i ≠ ψ i := by by_contra h; push Not at h; exact hχ₁_ne (funext h)
        have hlin := congr_arg (fun x => F i x - χ₁ i • x) hsum
        simp only [map_zero, smul_zero, sub_zero, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib] at hlin
        have h0 : ∑ χ ∈ S, ((χ i - χ₁ i) * d χ) • v χ = 0 := by rw [← hlin]; exact Finset.sum_congr rfl fun χ hχ => by rw [heig χ hχ i, smul_smul, smul_smul, ← sub_smul, mul_comm (d χ), sub_mul]
        rw [← Finset.add_sum_erase S _ hχ₁_mem, sub_self, zero_mul, zero_smul, zero_add] at h0
        have hres := ih (S.erase χ₁) (fun χ => (χ i - χ₁ i) * d χ) (by rw [Finset.card_erase_of_mem hχ₁_mem, hcard]; simp)
          (fun χ h => hne χ (Finset.mem_of_mem_erase h)) (fun χ h => heig χ (Finset.mem_of_mem_erase h)) h0 ψ (Finset.mem_erase.mpr ⟨hχ₁_ne.symm, hψ⟩)
        exact (mul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hi.symm)
  rw [Fintype.linearIndependent_iff]; intro c hc ψ
  let d : (ι → ℂ) → ℂ := fun χ => if h : χ ∈ S then c ⟨χ, h⟩ else 0
  have hc' : ∑ χ ∈ S, d χ • v χ = 0 := by rw [← hc, ← Finset.sum_coe_sort S (fun χ => d χ • v χ)]; exact Finset.sum_congr rfl fun φ _ => by simp [d, φ.2]
  simpa [d, ψ.2] using hmain S.card S d rfl hv_ne hv_eig hc' ψ.1 ψ.2

private lemma continuous_real_const_of_finite_range {f : ℝ → ℝ} (hf : Continuous f) (hfin : (Set.range f).Finite) (a b : ℝ) : f a = f b := by
  by_contra hne; wlog hlt : f a < f b generalizing a b; · exact this b a (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact Set.Icc_infinite hlt (hfin.subset fun y hy => by obtain ⟨x, _, rfl⟩ := intermediate_value_uIcc hf.continuousOn (Set.Icc_subset_uIcc hy); exact ⟨x, rfl⟩)

/-- **Wigner's Massless Translation-Triviality Theorem:** Every finite-dimensional continuous unitary representation
of `ISO(2)` acts trivially on the null-plane translation subgroup `ℂ` and factors through `U(1)`. -/
theorem iso2_finite_dim_unitary_trivial_translations {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : ISO2 →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous (fun w : ℂ => ρ (iso2Trans w) v)) : ∀ w : ℂ, ρ (iso2Trans w) = 1 := by
  classical
  let W : Submodule ℂ V := ⟨⟨⟨{v | ∀ w, ρ (iso2Trans w) v = v}, fun hx hy w => by simp [map_add, hx w, hy w]⟩, fun w => by simp⟩, fun c x hx w => by simp [map_smul, hx w]⟩
  have hW_inv : ∀ g : ISO2, ∀ x ∈ W, ρ g x ∈ W := fun g x hx w => by simpa [map_mul, hx _] using congr_arg (fun f => f x) (congr_arg ρ (iso2_trans_mul w g))
  have hW_orth_inv : ∀ g : ISO2, ∀ x ∈ Wᗮ, ρ g x ∈ Wᗮ := fun g x hx => by
    rw [Submodule.mem_orthogonal] at hx ⊢; intro u hu
    have hinv : ρ g (ρ g⁻¹ u) = u := by change (ρ g * ρ g⁻¹) u = u; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← hinv, (ρ g).inner_map_map]; exact hx (ρ g⁻¹ u) (hW_inv g⁻¹ u hu)
  have hW_orth_bot : Wᗮ = ⊥ := by
    by_contra hne; have : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
    let F : ℂ → (Wᗮ →ₗ[ℂ] Wᗮ) := fun w => (ρ (iso2Trans w)).toLinearMap.restrict (hW_orth_inv (iso2Trans w))
    obtain ⟨v, χ, hv_ne, hv_eig⟩ := exists_simultaneous_eigenvector F fun w₁ w₂ => LinearMap.ext fun x => Subtype.ext (by
      simpa [F, map_mul] using congr_arg (fun g => ρ g x.1) (show iso2Trans w₁ * iso2Trans w₂ = iso2Trans w₂ * iso2Trans w₁ by rw [← iso2Trans_add, add_comm, iso2Trans_add]))
    have hv1_ne : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hv1_eig : ∀ w, ρ (iso2Trans w) v.1 = χ w • v.1 := fun w => congr_arg Subtype.val (hv_eig w)
    have hχ_add : ∀ w₁ w₂, χ (w₁ + w₂) = χ w₁ * χ w₂ := fun w₁ w₂ => smul_left_injective ℂ hv1_ne (by
      dsimp only; rw [← hv1_eig, iso2Trans_add, map_mul]; change ρ (iso2Trans w₁) (ρ (iso2Trans w₂) v.1) = _; rw [hv1_eig w₂, map_smul, hv1_eig w₁, smul_smul, mul_comm])
    have hχ_zero : χ 0 = 1 := smul_left_injective ℂ hv1_ne (by dsimp only; rw [← hv1_eig, one_smul]; change ρ 1 v.1 = v.1; simp)
    have hχ_cont : Continuous χ := by
      rw [show χ = fun w => ⟪v.1, ρ (iso2Trans w) v.1⟫_ℂ / ⟪v.1, v.1⟫_ℂ from funext fun w => by rw [hv1_eig w, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv1_ne)]]
      exact (Continuous.inner continuous_const (hcont v.1)).div_const _
    let EChars : Set (ℂ → ℂ) := {ψ | ∃ x : V, x ≠ 0 ∧ ∀ w, ρ (iso2Trans w) x = ψ w • x}
    have hEChars_fin : EChars.Finite := by
      by_contra hinf; obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ V + 1)
      choose vec hvec using fun ψ : ℂ → ℂ => (if h : ψ ∈ S then let ⟨x, hx⟩ := hS_sub h; ⟨x, fun _ => hx⟩ else ⟨0, fun h' => absurd h' h⟩ : ∃ x : V, ψ ∈ S → x ≠ 0 ∧ ∀ w, ρ (iso2Trans w) x = ψ w • x)
      have hle := (linearIndependent_of_distinct_eigenchars (fun w => (ρ (iso2Trans w)).toLinearMap) (fun ψ h => (hvec ψ h).1) (fun ψ h => (hvec ψ h).2)).fintype_card_le_finrank
      rw [Fintype.card_coe, hS_card] at hle; omega
    have hχ_one : ∀ w₀ : ℂ, χ w₀ = 1 := fun w₀ => by
      let g : ℝ → ℂ := fun θ => χ (Complex.exp ((2 * θ : ℝ) * I) * w₀)
      have hg_cont : Continuous g := hχ_cont.comp (by fun_prop)
      have hg_fin : (Set.range g).Finite := (hEChars_fin.image (fun ψ => ψ w₀)).subset (by
        rintro _ ⟨θ, rfl⟩; set u := Circle.exp (-θ)
        refine ⟨fun w => χ (((u⁻¹ : Circle) : ℂ) ^ 2 * w), ⟨ρ (iso2Rot u) v.1, fun h => hv1_ne ((ρ (iso2Rot u)).injective (by simpa using h)),
          fun w => by simpa [iso2Rot, map_mul, hv1_eig, map_smul] using congr_arg (fun f => f v.1) (congr_arg ρ (iso2_trans_mul w (iso2Rot u)))⟩, ?_⟩
        simp only [g, u, ← Circle.exp_neg, neg_neg, Circle.coe_exp, ← Complex.exp_nat_mul]
        rw [show ((2 : ℕ) : ℂ) * ((θ : ℂ) * I) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring])
      have hg_const : ∀ a b : ℝ, g a = g b := fun a b => Complex.ext
        (continuous_real_const_of_finite_range (Complex.continuous_re.comp hg_cont) ((hg_fin.image Complex.re).subset (by rintro _ ⟨t, rfl⟩; exact ⟨g t, ⟨t, rfl⟩, rfl⟩)) a b)
        (continuous_real_const_of_finite_range (Complex.continuous_im.comp hg_cont) ((hg_fin.image Complex.im).subset (by rintro _ ⟨t, rfl⟩; exact ⟨g t, ⟨t, rfl⟩, rfl⟩)) a b)
      have hsplit : Complex.exp ((2 * (Real.pi / 6) : ℝ) * I) + Complex.exp ((2 * (-(Real.pi / 6)) : ℝ) * I) = 1 := by
        rw [show (2 * (Real.pi / 6) : ℝ) = Real.pi / 3 by ring, show (2 * (-(Real.pi / 6)) : ℝ) = -(Real.pi / 3) by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          show Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2 by rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num]; ring
      have hsq : χ w₀ = χ w₀ * χ w₀ := by
        conv_lhs => rw [show w₀ = Complex.exp ((2 * (Real.pi / 6) : ℝ) * I) * w₀ + Complex.exp ((2 * (-(Real.pi / 6)) : ℝ) * I) * w₀ by rw [← add_mul, hsplit, one_mul]]
        rw [hχ_add]; change g (Real.pi / 6) * g (-(Real.pi / 6)) = _; rw [hg_const (Real.pi / 6) 0, hg_const (-(Real.pi / 6)) 0]; simp [g]
      have hne0 : χ w₀ ≠ 0 := fun h0 => one_ne_zero (by have := hχ_add w₀ (-w₀); rwa [add_neg_cancel, hχ_zero, h0, zero_mul] at this)
      exact mul_left_cancel₀ hne0 (by rw [mul_one]; exact hsq.symm)
    exact hv1_ne ((Submodule.mem_bot ℂ).mp (by rw [← Submodule.inf_orthogonal_eq_bot (K := W)]; exact ⟨fun w => by rw [hv1_eig w, hχ_one w, one_smul], v.2⟩))
  have hW_top : W = ⊤ := (Submodule.orthogonal_eq_bot_iff (K := W)).mp hW_orth_bot
  intro w; ext x; exact (show x ∈ W by rw [hW_top]; trivial) w

theorem iso2_finite_dim_unitary_factors_through_circle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ISO2 →* (V ≃ₗᵢ[ℂ] V)) (hcont : ∀ v : V, Continuous (fun w : ℂ => ρ (iso2Trans w) v)) (g : ISO2) : ρ g = ρ (iso2Rot g.angle) := by
  (conv_lhs => rw [iso2_decomp g]); rw [map_mul, iso2_finite_dim_unitary_trivial_translations ρ hcont g.trans, one_mul]

private lemma circle_exp_zmul (j : ℤ) (t : ℝ) : Circle.exp ((j : ℝ) * t) = Circle.exp t ^ j := Subtype.ext (by
  simp only [Circle.coe_exp, Circle.coe_zpow, ← Complex.exp_int_mul]; congr 1; push_cast; ring)

/-- **Classification of Continuous `U(1)` Characters:** Every continuous `φ : Circle →* Circle` is `u ↦ u ^ n` for a unique `n : ℤ`. -/
theorem circle_continuous_char_classification (φ : Circle →* Circle) (hφ : Continuous φ) : ∃! n : ℤ, ∀ u : Circle, φ u = u ^ n := by
  let f : ℝ → Circle := fun t => φ (Circle.exp t)
  have hf_cont : Continuous f := hφ.comp Circle.exp.continuous
  have hf_zpow : ∀ (j : ℤ) (t : ℝ), f (j * t) = f t ^ j := fun j t => by simp [f]
  have harg_cont : ContinuousAt (fun t => Complex.arg (f t : ℂ)) 0 := ContinuousAt.comp (g := Complex.arg) (f := fun t => (f t : ℂ))
    (by rw [show (f 0 : ℂ) = 1 by simp [f]]; exact Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])) (continuous_subtype_val.comp hf_cont).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp harg_cont (Real.pi / 2) (by positivity)
  have hhalf : ∀ t : ℝ, |t| < δ → 2 * Complex.arg (f (t / 2) : ℂ) = Complex.arg (f t : ℂ) := fun t ht => by
    have ha : |Complex.arg (f (t / 2) : ℂ)| < Real.pi / 2 := by simpa [Real.dist_eq, f] using hδ (show dist (t / 2) 0 < δ by rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hexp : Circle.exp (2 * Complex.arg (f (t / 2) : ℂ)) = f t := by
      rw [two_mul, Circle.exp_add, Circle.exp_arg]; show φ (Circle.exp (t / 2)) * φ (Circle.exp (t / 2)) = φ (Circle.exp t); rw [← map_mul, ← Circle.exp_add, add_halves]
    rw [← hexp, Circle.arg_exp (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 2 * Real.pi / (2 : ℝ) ^ k₀ < δ := by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * Real.pi / δ); have hlt : (k₀ : ℝ) < (2 : ℝ) ^ k₀ := by exact_mod_cast Nat.lt_two_pow_self
    exact ⟨k₀, (div_lt_iff₀ (by positivity)).mpr (by rw [div_lt_iff₀ hδ_pos] at hk₀; nlinarith)⟩
  set a : ℝ := Complex.arg (f (2 * Real.pi / (2 : ℝ) ^ k₀) : ℂ)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp (show Circle.exp ((2 : ℝ) ^ k₀ * a) = 1 by
    rw [show (2 : ℝ) ^ k₀ * a = (((2 ^ k₀ : ℕ) : ℤ) : ℝ) * a by push_cast; rfl, circle_exp_zmul, Circle.exp_arg, ← hf_zpow,
      show (((2 ^ k₀ : ℕ) : ℤ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ k₀) = 2 * Real.pi by push_cast; field_simp]; simp [f])
  have hdyadic : ∀ m : ℕ, Complex.arg (f (2 * Real.pi / (2 : ℝ) ^ (k₀ + m)) : ℂ) = (n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (k₀ + m)) := fun m => by
    induction m with
    | zero => simp only [add_zero]; change a = _; field_simp [show (2 : ℝ) ^ k₀ ≠ 0 by positivity]; linarith
    | succ m ih =>
      have hstep := hhalf (2 * Real.pi / (2 : ℝ) ^ (k₀ + m)) (by rw [abs_of_pos (by positivity)]; exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k₀ m))) hk₀)
      rw [show 2 * Real.pi / (2 : ℝ) ^ (k₀ + m) / 2 = 2 * Real.pi / (2 : ℝ) ^ (k₀ + (m + 1)) by rw [← add_assoc, pow_succ]; ring, ih] at hstep
      linarith [show (n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (k₀ + m)) = 2 * ((n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (k₀ + (m + 1)))) by rw [← add_assoc, pow_succ]; ring]
  have hf_eq : ∀ t : ℝ, f t = Circle.exp ((n : ℝ) * t) := fun t => by
    let step : ℕ → ℝ := fun m => 2 * Real.pi / (2 : ℝ) ^ (k₀ + m)
    let seq : ℕ → ℝ := fun m => (⌊t / step m⌋ : ℤ) * step m
    have hstep_pos : ∀ m, 0 < step m := fun m => by positivity
    have hstep_tend : Filter.Tendsto step Filter.atTop (nhds 0) := by
      have hinv := (tendsto_const_nhds (x := 2 * Real.pi / (2 : ℝ) ^ k₀)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      rw [mul_zero] at hinv; exact hinv.congr fun m => by simp only [step, pow_add, div_eq_mul_inv, mul_inv, inv_pow]; ring
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t) := Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_tend ε hε; refine ⟨N, fun m hm => ?_⟩
      have h1 : seq m ≤ t := by have := mul_le_mul_of_nonneg_right (Int.floor_le (t / step m)) (hstep_pos m).le; rwa [div_mul_cancel₀ _ (hstep_pos m).ne'] at this
      have h2 : t < seq m + step m := by have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / step m)) (hstep_pos m); rwa [div_mul_cancel₀ _ (hstep_pos m).ne', add_mul, one_mul] at this
      have hs := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos m)] at hs; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
    have hagree : ∀ m, f (seq m) = Circle.exp ((n : ℝ) * seq m) := fun m => by
      simp only [seq, hf_zpow]; have harg := congr_arg Circle.exp (hdyadic m); rw [Circle.exp_arg] at harg; rw [harg, ← circle_exp_zmul]; congr 1; ring
    exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hseq_tend)
      (((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hseq_tend).congr fun m => (hagree m).symm)
  refine ⟨n, fun u => ?_, fun m hm => ?_⟩
  · (conv_lhs => rw [← Circle.exp_arg u]); change f (u : ℂ).arg = u ^ n; rw [hf_eq, circle_exp_zmul, Circle.exp_arg]
  · by_contra hne; set d : ℤ := m - n; have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hθ : Circle.exp (Real.pi / (d : ℝ)) ^ d = 1 := by
      rw [_root_.zpow_sub, ← hm, show φ (Circle.exp (Real.pi / (d : ℝ))) = f (Real.pi / (d : ℝ)) from rfl, hf_eq, circle_exp_zmul, mul_inv_cancel]
    have h1 : (Circle.exp Real.pi : ℂ) = 1 := congr_arg Subtype.val ((by rw [← circle_exp_zmul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hd)] : Circle.exp (Real.pi / (d : ℝ)) ^ d = Circle.exp Real.pi) ▸ hθ)
    rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h1; norm_num at h1

/-- **Wigner's Massless Helicity Quantization Theorem:** Every continuous 1D unitary rep of `ISO(2)` is `g ↦ g.angle ^ n` (`n = 2h ∈ ℤ`). -/
theorem iso2_unitary_1d_classification (φ : ISO2 →* Circle)
    (hrot : Continuous (fun u : Circle => φ (iso2Rot u))) (htrans : Continuous (fun w : ℂ => φ (iso2Trans w))) : ∃! n : ℤ, ∀ g : ISO2, φ g = g.angle ^ n := by
  let ρ : ISO2 →* (ℂ ≃ₗᵢ[ℂ] ℂ) :=
    { toFun := fun g => ⟨LinearEquiv.smulOfNeZero ℂ ℂ (φ g : ℂ) (Circle.coe_ne_zero (φ g)), fun z => by simp [Circle.norm_coe]⟩
      map_one' := by ext z; simp, map_mul' := fun g₁ g₂ => by ext z; simp [Circle.coe_mul, mul_assoc] }
  have htriv : ∀ w : ℂ, φ (iso2Trans w) = 1 := fun w => Subtype.ext (by
    simpa [ρ] using congr_arg (fun f => f 1) (iso2_finite_dim_unitary_trivial_translations ρ (fun v => (continuous_subtype_val.comp htrans).mul continuous_const) w))
  let ψ : Circle →* Circle := ⟨⟨fun u => φ (iso2Rot u), by change φ 1 = 1; simp⟩, fun u₁ u₂ => by change φ (iso2Rot (u₁ * u₂)) = φ (iso2Rot u₁) * φ (iso2Rot u₂); rw [iso2Rot_mul, map_mul]⟩
  obtain ⟨n, hn, huniq⟩ := circle_continuous_char_classification ψ hrot
  refine ⟨n, fun g => by (conv_lhs => rw [iso2_decomp g]); rw [map_mul, htriv g.trans, one_mul]; exact hn g.angle, fun m hm => huniq m fun u => hm (iso2Rot u)⟩
theorem iso2_helicity_parity (n : ℤ) : ((-1 : Circle) ^ n : ℂ) = (-1 : ℂ) ^ n := by simp

/-! ### Section 3: Massive Little Group `SU(2)` & Unitary Spin-`j` Representations -/
def SU2Subgroup : Subgroup SL2C where
  carrier := {A : SL2C | A.1 * A.1ᴴ = 1}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by change (A.1 * B.1) * (A.1 * B.1)ᴴ = 1; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.1, hB, Matrix.one_mul, hA]
  inv_mem' {A} hA := by
    change A⁻¹.1 * A⁻¹.1ᴴ = 1
    have hinv : A⁻¹.1 = A.1ᴴ := by have h1 : A⁻¹.1 * A.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A); rw [← Matrix.mul_one A⁻¹.1, ← hA, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [hinv, Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hA
abbrev SU2 := SU2Subgroup
theorem stabilizer_massive_eq_SU2 {m : ℝ} (hm : m ≠ 0) (A : SL2C) : sl2Act A (massiveRep m) = massiveRep m ↔ A ∈ SU2Subgroup := by
  rw [stabilizer_massive_iff A hm]; exact ⟨fun h => h.1, fun h => ⟨h, A.2⟩⟩
def su2NegOne : SU2 := ⟨-1, by change ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1)ᴴ) = 1; simp⟩
abbrev SpinRep (n : ℕ) := Fin (n + 1) → ℂ
theorem finrank_spinRep (n : ℕ) : Module.finrank ℂ (SpinRep n) = n + 1 := by simp [SpinRep]

def spinPoly (n : ℕ) (c : SpinRep n) : MvPolynomial (Fin 2) ℂ := ∑ k : Fin (n + 1), MvPolynomial.C (c k) * MvPolynomial.X 0 ^ (n - k.1) * MvPolynomial.X 1 ^ k.1
def extractSpin (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) : SpinRep n := fun k => MvPolynomial.coeff (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1) P
private def matEndo (A : Matrix (Fin 2) (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.C (A 0 0) * MvPolynomial.X 0 + MvPolynomial.C (A 1 0) * MvPolynomial.X 1, MvPolynomial.C (A 0 1) * MvPolynomial.X 0 + MvPolynomial.C (A 1 1) * MvPolynomial.X 1]

private lemma extractSpin_spinPoly (n : ℕ) (c : SpinRep n) : extractSpin n (spinPoly n c) = c := by
  ext k; simp only [extractSpin, spinPoly, MvPolynomial.coeff_sum]; rw [Finset.sum_eq_single k]
  · rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
  · intro j _ hjk; rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
    intro heq; have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add] at h1; exact hjk (Fin.ext h1)
  · simp
private lemma spinPoly_injective (n : ℕ) : Function.Injective (spinPoly n) := Function.LeftInverse.injective (extractSpin_spinPoly n)
private lemma spinPoly_isHomogeneous (n : ℕ) (c : SpinRep n) : (spinPoly n c).IsHomogeneous n :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] using
    ((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (n - k.1)).C_mul (c k)).mul (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) k.1)
private lemma spinPoly_extractSpin {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous n) : spinPoly n (extractSpin n P) = P := by
  ext d; by_cases hd : d 0 + d 1 = n
  · let k : Fin (n + 1) := ⟨d 1, by omega⟩
    rw [show d = Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1 by ext i; fin_cases i <;> (simp [k]; try omega)]; exact congr_fun (extractSpin_spinPoly n (extractSpin n P)) k
  · have hdeg : d.degree ≠ n := by change ∑ x ∈ d.support, d x ≠ n; rw [Finset.sum_subset (Finset.subset_univ d.support) (fun x _ hx => by simpa using hx), Fin.sum_univ_two]; exact hd
    rw [hP.coeff_eq_zero hdeg, (spinPoly_isHomogeneous n _).coeff_eq_zero hdeg]
private lemma matEndo_isHomogeneous (A : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous n) : (matEndo A P).IsHomogeneous n := by
  have h := hP.eval₂ (algebraMap ℂ (MvPolynomial (Fin 2) ℂ))
    ![MvPolynomial.C (A 0 0) * MvPolynomial.X 0 + MvPolynomial.C (A 1 0) * MvPolynomial.X 1, MvPolynomial.C (A 0 1) * MvPolynomial.X 0 + MvPolynomial.C (A 1 1) * MvPolynomial.X 1]
    (fun _ => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ _) (fun i => by fin_cases i <;> exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _))
  rw [one_mul] at h; exact h

def spinAction (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : SpinRep n →ₗ[ℂ] SpinRep n :=
  ⟨⟨fun c => extractSpin n (matEndo A (spinPoly n c)), fun c₁ c₂ => by
      have h : spinPoly n (c₁ + c₂) = spinPoly n c₁ + spinPoly n c₂ := by simp [spinPoly, add_mul, Finset.sum_add_distrib]
      ext k; simp [extractSpin, h]⟩, fun r c => by
      have h : spinPoly n (r • c) = r • spinPoly n c := by simp [spinPoly, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]
      ext k; simp [extractSpin, h]⟩
lemma spinPoly_spinAction (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (c : SpinRep n) : spinPoly n (spinAction n A c) = matEndo A (spinPoly n c) :=
  spinPoly_extractSpin (matEndo_isHomogeneous A (spinPoly_isHomogeneous n c))
/-- Explicit spin-`j` (`j = n / 2`) representation `SU(2) →* End(SpinRep n)`. -/
def su2SpinRep (n : ℕ) : SU2 →* (SpinRep n →ₗ[ℂ] SpinRep n) where
  toFun A := spinAction n A.1.1
  map_one' := LinearMap.ext fun c => spinPoly_injective n (by change spinPoly n (spinAction n 1 c) = spinPoly n c; rw [spinPoly_spinAction, show matEndo (1 : Matrix (Fin 2) (Fin 2) ℂ) = AlgHom.id ℂ _ from MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [matEndo]]; rfl)
  map_mul' A B := LinearMap.ext fun c => spinPoly_injective n (by
    change spinPoly n (spinAction n (A.1.1 * B.1.1) c) = spinPoly n (spinAction n A.1.1 (spinAction n B.1.1 c))
    rw [spinPoly_spinAction, spinPoly_spinAction, spinPoly_spinAction, show matEndo (A.1.1 * B.1.1) = (matEndo A.1.1).comp (matEndo B.1.1) from MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [matEndo, Matrix.mul_apply, Fin.sum_univ_two] <;> ring]; rfl)
/-- **Boson–Fermion Parity:** `-1 ∈ SU(2)` acts as `+1` for integer spin (`n` even) and `-1` for half-integer spin (`n` odd). -/
theorem su2SpinRep_neg_one (n : ℕ) : su2SpinRep n su2NegOne = ((-1 : ℂ) ^ n) • LinearMap.id := by
  refine LinearMap.ext fun c => spinPoly_injective n ?_
  rw [show su2SpinRep n su2NegOne c = spinAction n (-1) c from rfl, spinPoly_spinAction]
  have hneg : ∀ i : Fin 2, matEndo (-1 : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.X i) = -MvPolynomial.X i := fun i => by fin_cases i <;> simp [matEndo]
  simp only [spinPoly, map_sum, map_mul, map_pow, hneg, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC : matEndo (-1 : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.C (c j)) = MvPolynomial.C (c j) := by simp [matEndo]
  have hexp : ((-1 : MvPolynomial (Fin 2) ℂ) ^ (n - j.1)) * ((-1) ^ j.1) = MvPolynomial.C (-1 : ℂ) ^ n := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]; simp
  rw [hC, neg_pow (MvPolynomial.X (R := ℂ) (0 : Fin 2)), neg_pow (MvPolynomial.X (R := ℂ) (1 : Fin 2))]
  linear_combination MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 * hexp
def spinInner (n : ℕ) (c d : SpinRep n) : ℂ := ∑ k : Fin (n + 1), ((k.1.factorial * (n - k.1).factorial : ℕ) : ℂ) * star (c k) * d k
def coherentSpin (n : ℕ) (u : Fin 2 → ℂ) : SpinRep n := fun k => (n.choose k.1 : ℂ) * u 0 ^ (n - k.1) * u 1 ^ k.1
theorem spinInner_pos {n : ℕ} {c : SpinRep n} (hc : c ≠ 0) : 0 < (spinInner n c c).re := by
  have hterm : ∀ k : Fin (n + 1), (((k.1.factorial * (n - k.1).factorial : ℕ) : ℂ) * star (c k) * c k).re = ((k.1.factorial * (n - k.1).factorial : ℕ) : ℝ) * ‖c k‖ ^ 2 :=
    fun k => by rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [spinInner, Complex.re_sum]; simp_rw [hterm]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, c k₀ ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    ⟨k₀, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
private lemma spinPoly_coherentSpin (n : ℕ) (u : Fin 2 → ℂ) : spinPoly n (coherentSpin n u) = (MvPolynomial.C (u 1) * MvPolynomial.X 1 + MvPolynomial.C (u 0) * MvPolynomial.X 0) ^ n := by
  rw [add_pow]; unfold spinPoly coherentSpin
  rw [Fin.sum_univ_eq_sum_range (fun k => MvPolynomial.C ((n.choose k : ℂ) * u 0 ^ (n - k) * u 1 ^ k) * MvPolynomial.X 0 ^ (n - k) * MvPolynomial.X 1 ^ k) (n + 1)]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_pow, ← map_pow, ← map_pow]; simp only [map_mul, map_natCast]; ring
private lemma spinInner_coherentSpin (n : ℕ) (u v : Fin 2 → ℂ) : spinInner n (coherentSpin n u) (coherentSpin n v) = (n.factorial : ℂ) * (star (u 1) * v 1 + star (u 0) * v 0) ^ n := by
  rw [add_pow, Finset.mul_sum]; unfold spinInner coherentSpin
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k.factorial * (n - k).factorial : ℕ) : ℂ) * star ((n.choose k : ℂ) * u 0 ^ (n - k) * u 1 ^ k) * ((n.choose k : ℂ) * v 0 ^ (n - k) * v 1 ^ k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfac : ((k.factorial * (n - k).factorial : ℕ) : ℂ) * (n.choose k : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast (by rw [mul_comm, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) : k.factorial * (n - k).factorial * n.choose k = n.factorial)
  simp only [star_mul, star_pow, star_natCast, mul_pow]; linear_combination ((star (u 1) ^ k * v 1 ^ k) * (star (u 0) ^ (n - k) * v 0 ^ (n - k)) * (n.choose k : ℂ)) * hfac
private lemma coherentSpin_span_top (n : ℕ) (c : SpinRep n) : ∃ α : Fin (n + 1) → ℂ, c = ∑ t : Fin (n + 1), α t • coherentSpin n ![1, (t.1 : ℂ)] := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun k t => coherentSpin n ![1, (t.1 : ℂ)] k
  have hMT_inj : Function.Injective Mᵀ.mulVec := fun f₁ f₂ h => by
    have h0 : Mᵀ.mulVec (f₁ - f₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    let p : Polynomial ℂ := ∑ k : Fin (n + 1), Polynomial.C ((f₁ k - f₂ k) * (n.choose k.1 : ℂ)) * Polynomial.X ^ k.1
    have hdeg : p.natDegree ≤ n := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.2))
    have hroots : ∀ t : Fin (n + 1), Polynomial.eval (t.1 : ℂ) p = 0 := fun t => by
      have ht := congr_fun h0 t; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, Pi.sub_apply] at ht
      simp only [M, coherentSpin, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at ht; simpa [p, Polynomial.eval_finsetSum, mul_assoc, mul_left_comm, mul_comm] using ht
    have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (fun a b hab => Fin.ext (Nat.cast_injective hab)) hroots (by rw [Fintype.card_fin]; omega)
    ext k; have hk : p.coeff k.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hk
    rw [Finset.sum_eq_single k (fun j _ hjk => by rw [if_neg (Fin.val_ne_of_ne hjk).symm, mul_zero]) (by simp)] at hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using hk)).resolve_right (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.2)).ne'))
  have hdet : M.det ≠ 0 := fun hd0 => by rw [← Matrix.det_transpose] at hd0; obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0; exact hv (hMT_inj (by rw [h0, Matrix.mulVec_zero]))
  refine ⟨M⁻¹.mulVec c, ?_⟩
  have hinv := congr_arg (fun A => A.mulVec c) (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hinv; ext k; simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using (congr_fun hinv k).symm

/-- **Unitarity of Spin-`j` Representations:** `spinInner n` is strictly invariant under `SU(2)`. -/
theorem spinInner_su2_invariant (n : ℕ) (A : SU2) (c d : SpinRep n) : spinInner n (su2SpinRep n A c) (su2SpinRep n A d) = spinInner n c d := by
  have hsesq_l : ∀ (α : Fin (n + 1) → ℂ) (f : Fin (n + 1) → SpinRep n) (y : SpinRep n), spinInner n (∑ t, α t • f t) y = ∑ t, star (α t) * spinInner n (f t) y := fun α f y => by
    simp only [spinInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  have hsesq_r : ∀ (β : Fin (n + 1) → ℂ) (g : Fin (n + 1) → SpinRep n) (x : SpinRep n), spinInner n x (∑ t, β t • g t) = ∑ t, β t * spinInner n x (g t) := fun β g x => by
    simp only [spinInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  have hact : ∀ u : Fin 2 → ℂ, su2SpinRep n A (coherentSpin n u) = coherentSpin n (A.1.1 *ᵥ u) := fun u =>
    spinPoly_injective n (by change spinPoly n (spinAction n A.1.1 (coherentSpin n u)) = _; rw [spinPoly_spinAction, spinPoly_coherentSpin, spinPoly_coherentSpin, map_pow]; congr 1; simp [matEndo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hcoh : ∀ u v : Fin 2 → ℂ, spinInner n (su2SpinRep n A (coherentSpin n u)) (su2SpinRep n A (coherentSpin n v)) = spinInner n (coherentSpin n u) (coherentSpin n v) := fun u v => by
    rw [hact u, hact v, spinInner_coherentSpin, spinInner_coherentSpin]; congr 2
    have hdot : star (A.1.1 *ᵥ u) ⬝ᵥ (A.1.1 *ᵥ v) = star u ⬝ᵥ v := by rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, mul_eq_one_comm.mp A.2, Matrix.vecMul_one]
    simpa [dotProduct, Fin.sum_univ_two, add_comm] using hdot
  obtain ⟨α, rfl⟩ := coherentSpin_span_top n c; obtain ⟨β, rfl⟩ := coherentSpin_span_top n d; simp only [map_sum, map_smul, hsesq_l, hsesq_r, hcoh]

/-! ### Section 4: `su(2)` Generators, Irreducibility, Pauli–Lubanski `W^μ` & Casimir Identities -/
def spinJPlus (n : ℕ) : SpinRep n →ₗ[ℂ] SpinRep n := ⟨⟨fun c k => if h : k.1 + 1 < n + 1 then ((k.1 + 1 : ℕ) : ℂ) * c ⟨k.1 + 1, h⟩ else 0, fun _ _ => by ext k; dsimp; split_ifs <;> ring⟩, fun _ _ => by ext k; dsimp; split_ifs <;> ring⟩
def spinJMinus (n : ℕ) : SpinRep n →ₗ[ℂ] SpinRep n := ⟨⟨fun c k => if h : 0 < k.1 then ((n - k.1 + 1 : ℕ) : ℂ) * c ⟨k.1 - 1, by omega⟩ else 0, fun _ _ => by ext k; dsimp; split_ifs <;> ring⟩, fun _ _ => by ext k; dsimp; split_ifs <;> ring⟩
def spinJ3 (n : ℕ) : SpinRep n →ₗ[ℂ] SpinRep n := ⟨⟨fun c k => ((n : ℂ) / 2 - (k.1 : ℂ)) * c k, fun _ _ => by ext k; dsimp; ring⟩, fun _ _ => by ext k; dsimp; ring⟩
def spinJ1 (n : ℕ) : SpinRep n →ₗ[ℂ] SpinRep n := (1 / 2 : ℂ) • (spinJPlus n + spinJMinus n)
def spinJ2 (n : ℕ) : SpinRep n →ₗ[ℂ] SpinRep n := (-(I / 2)) • (spinJPlus n - spinJMinus n)
theorem spinJ3_single (n : ℕ) (k : Fin (n + 1)) : spinJ3 n (Pi.single k (1 : ℂ)) = ((n : ℂ) / 2 - (k.1 : ℂ)) • Pi.single k (1 : ℂ) := by ext m; by_cases h : m = k <;> simp [spinJ3, h]

/-- **Irreducibility of Spin-`j` Representations under `su(2)`:** No nontrivial proper subspace is `{J₃, J_+, J_-}`-invariant. -/
theorem spinRep_irreducible (n : ℕ) (W : Submodule ℂ (SpinRep n))
    (h3 : ∀ x ∈ W, spinJ3 n x ∈ W) (hp : ∀ x ∈ W, spinJPlus n x ∈ W) (hm : ∀ x ∈ W, spinJMinus n x ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  let lam : Fin (n + 1) → ℂ := fun k => (n : ℂ) / 2 - (k.1 : ℂ)
  have hproj : ∀ v ∈ W, ∀ k : Fin (n + 1), v k ≠ 0 → Pi.single k (1 : ℂ) ∈ W := fun v hv k hvk => by
    have hprod : ∀ s : Finset (Fin (n + 1)), ∃ w ∈ W, ∀ m, w m = (∏ j ∈ s, (lam m - lam j)) * v m := fun s => by
      induction s using Finset.induction with
      | empty => exact ⟨v, hv, fun m => by simp⟩
      | insert a s ha ih => obtain ⟨w, hw, hwm⟩ := ih; exact ⟨spinJ3 n w - lam a • w, W.sub_mem (h3 w hw) (W.smul_mem _ hw), fun m => by
          simp only [spinJ3, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwm, Finset.prod_insert ha, lam]; ring⟩
    obtain ⟨w, hw, hwm⟩ := hprod (Finset.univ.erase k); set c : ℂ := (∏ j ∈ Finset.univ.erase k, (lam k - lam j)) * v k
    have hc : c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (by simp only [lam] at h; linear_combination h : (j.1 : ℂ) - (k.1 : ℂ) = 0))))) hvk
    have hsingle : c⁻¹ • w = Pi.single k (1 : ℂ) := by
      ext m; by_cases hmk : m = k
      · subst hmk; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hwm]; exact inv_mul_cancel₀ hc
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hmk, hwm]; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ _⟩) (sub_self _), zero_mul, mul_zero]
    exact hsingle ▸ W.smul_mem c⁻¹ hw
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, v k₀ ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have hdn : ∀ k : ℕ, (hk : k < n + 1) → Pi.single ⟨k, hk⟩ (1 : ℂ) ∈ W → Pi.single (0 : Fin (n + 1)) (1 : ℂ) ∈ W := by
    intro k; induction k with | zero => exact fun _ h => h | succ k ih => intro hk hmem; exact ih (by omega) (hproj _ (hp _ hmem) ⟨k, by omega⟩ (by simp [spinJPlus]; exact ⟨by omega, Nat.cast_add_one_ne_zero k⟩))
  have hall : ∀ k : ℕ, (hk : k < n + 1) → Pi.single ⟨k, hk⟩ (1 : ℂ) ∈ W := by
    intro k; induction k with | zero => exact fun _ => hdn k₀.1 k₀.2 (hproj v hvW k₀ hk₀) | succ k ih =>
      intro hk; exact hproj _ (hm _ (ih (by omega))) ⟨k + 1, hk⟩ (by simp [spinJMinus]; exact ⟨Nat.succ_pos k, Nat.cast_add_one_ne_zero _⟩)
  rw [eq_top_iff]; intro x _; rw [show x = ∑ k : Fin (n + 1), x k • Pi.single k (1 : ℂ) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  exact W.sum_mem fun k _ => W.smul_mem (x k) (hall k.1 k.2)
private lemma spinJPlus_JMinus_apply (n : ℕ) (c : SpinRep n) (k : Fin (n + 1)) : (spinJPlus n (spinJMinus n c)) k = ((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ)) * c k := by
  simp only [spinJPlus, spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> first | omega | (rw [show k.1 = n by omega]; simp) | (rw [show n - (k.1 + 1) + 1 = n - k.1 by omega, Nat.cast_sub (Nat.le_of_lt_succ k.2)]; push_cast; simp [mul_assoc])
private lemma spinJMinus_JPlus_apply (n : ℕ) (c : SpinRep n) (k : Fin (n + 1)) : (spinJMinus n (spinJPlus n c)) k = ((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ) * c k := by
  simp only [spinJPlus, spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> first | omega | (rw [show k.1 = 0 by omega]; simp) | (rw [show ((n - k.1 + 1 : ℕ) : ℂ) = (n : ℂ) - (k.1 : ℂ) + 1 by rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ k.2), Nat.cast_one]]; simp [show k.1 - 1 + 1 = k.1 by omega, mul_assoc])
/-- Exact `su(2)` angular-momentum Casimir `J₁² + J₂² + J₃² = j(j + 1) · id` (`j = n / 2`). -/
theorem spin_casimir (n : ℕ) : spinJ1 n * spinJ1 n + spinJ2 n * spinJ2 n + spinJ3 n * spinJ3 n = (((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • LinearMap.id := by
  have h12 : spinJ1 n * spinJ1 n + spinJ2 n * spinJ2 n = (1 / 2 : ℂ) • (spinJPlus n * spinJMinus n + spinJMinus n * spinJPlus n) := by
    refine LinearMap.ext fun c => funext fun k => ?_
    simp only [spinJ1, spinJ2, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (((spinJPlus n (spinJPlus n c)) k - (spinJPlus n (spinJMinus n c)) k - (spinJMinus n (spinJPlus n c)) k + (spinJMinus n (spinJMinus n c)) k) / 4) * Complex.I_sq
  rw [h12]; refine LinearMap.ext fun c => funext fun k => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, spinJPlus_JMinus_apply, spinJMinus_JPlus_apply, spinJ3, LinearMap.coe_mk, AddHom.coe_mk]; ring
def massivePauliLubanski (n : ℕ) (m : ℝ) : Fin 4 → (SpinRep n →ₗ[ℂ] SpinRep n) := ![0, (m : ℂ) • spinJ1 n, (m : ℂ) • spinJ2 n, (m : ℂ) • spinJ3 n]
def masslessPauliLubanski (h : ℝ) : Fin 4 → (ℂ →ₗ[ℂ] ℂ) := fun μ => ((h * masslessRep μ : ℝ) : ℂ) • LinearMap.id
def minkDotOp {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Fin 4 → (V →ₗ[ℂ] V)) (p : Momentum) : V →ₗ[ℂ] V := (p 0 : ℂ) • W 0 - (p 1 : ℂ) • W 1 - (p 2 : ℂ) • W 2 - (p 3 : ℂ) • W 3
def pauliLubanskiSq {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Fin 4 → (V →ₗ[ℂ] V)) : V →ₗ[ℂ] V := W 0 * W 0 - W 1 * W 1 - W 2 * W 2 - W 3 * W 3
theorem massivePauliLubanski_orthogonal (n : ℕ) (m : ℝ) : minkDotOp (massivePauliLubanski n m) (massiveRep m) = 0 := by simp [minkDotOp, massivePauliLubanski, massiveRep]
theorem massivePauliLubanski_casimir (n : ℕ) (m : ℝ) : pauliLubanskiSq (massivePauliLubanski n m) = -(((m : ℂ) ^ 2) * ((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • LinearMap.id := by
  have hsq : pauliLubanskiSq (massivePauliLubanski n m) = -((m : ℂ) ^ 2) • (spinJ1 n * spinJ1 n + spinJ2 n * spinJ2 n + spinJ3 n * spinJ3 n) := by
    refine LinearMap.ext fun c => funext fun k => ?_
    simp only [pauliLubanskiSq, massivePauliLubanski, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Module.End.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  rw [hsq, spin_casimir, smul_smul]; congr 1; ring
theorem masslessPauliLubanski_collinear (h : ℝ) (μ : Fin 4) : masslessPauliLubanski h μ = ((h : ℂ) * (masslessRep μ : ℂ)) • LinearMap.id := by simp [masslessPauliLubanski]
theorem masslessPauliLubanski_orthogonal (h : ℝ) : minkDotOp (masslessPauliLubanski h) masslessRep = 0 := LinearMap.ext fun _ => by simp [minkDotOp, masslessPauliLubanski, masslessRep]
theorem masslessPauliLubanski_casimir (h : ℝ) : pauliLubanskiSq (masslessPauliLubanski h) = 0 := LinearMap.ext fun _ => by simp [pauliLubanskiSq, masslessPauliLubanski, masslessRep]

/-! ### Sanity Checks: Spin-1/2 Fermion & Spin-1 Boson Multiplets -/
example : Module.finrank ℂ (SpinRep 1) = 2 ∧ su2SpinRep 1 su2NegOne = (-1 : ℂ) • LinearMap.id := ⟨finrank_spinRep 1, by simpa using su2SpinRep_neg_one 1⟩
example (m : ℝ) : pauliLubanskiSq (massivePauliLubanski 1 m) = -((3 / 4 : ℂ) * (m : ℂ) ^ 2) • LinearMap.id := by rw [massivePauliLubanski_casimir]; congr 1; ring
example (m : ℝ) : pauliLubanskiSq (massivePauliLubanski 2 m) = -((2 : ℂ) * (m : ℂ) ^ 2) • LinearMap.id := by rw [massivePauliLubanski_casimir]; congr 1; ring

end
end EverythingIsALie.Spacetime.Wigner