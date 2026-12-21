/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra
import EverythingIsALie.Topology.DiracEta.RP2PinMinusDiracEtaZ8
import EverythingIsALie.Topology.DiracEta.SmithCascadePinDiracEta
import Mathlib.Data.Matrix.Mul

/-!
# Minimal Free `𝒜(1)`-Resolutions of `M_{Pin⁻}` and `H̃*(ℝℙ^∞; 𝔽₂)`, Adams Collapse, and `ℤ₈` Pinching

Constructs `pinMinusMod` modeling `M_{Pin⁻} = H*(M(γ₁ - ℝ); 𝔽₂)` and `suspend 1 pinMinusMod`
modeling `H̃*(ℝℙ^∞; 𝔽₂)`, proves their exact minimal free `𝒜(1)`-resolutions (`pinMinusRes` through
`S = 5, T = 10` and `spinBZ2Res` through `S = 5, T = 11`), proves algebraic Adams `d_r = 0` collapse
in stems `0..6`, and pinches `Ω₂^{Pin⁻} ≃+ ZMod 8` and `Ω̃₃^{Spin}(Bℤ₂) ≃+ ZMod 8` against the
Dirac `η`-invariants on `ℝℙ²` and `ℝℙ³` (contrasting with `Ω₃^{Pin⁻} = 0` and `etaPinMinusRP3 = 0`).
-/

namespace EverythingIsALie.Topology.AdamsExtPinMinus

open scoped BigOperators Matrix
open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: Concrete `𝒜(1)`-Module `pinMinusMod = H*(M(γ₁ - ℝ); 𝔽₂)` -/

private lemma natCast_zmod2_eq_ite (n : ℕ) : ((n : ℕ) : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  rw [← ZMod.natCast_mod n 2]; interval_cases (n % 2) <;> decide

private lemma choose_succ_two_zmod2 (n : ℕ) :
    ((Nat.choose (n + 1) 2 : ℕ) : ZMod 2) = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  rw [Nat.choose_two_right (n + 1), Nat.add_sub_cancel, natCast_zmod2_eq_ite,
    show ((n + 1) * n / 2) % 2 = ((n + 1) * n % 4) / 2 by omega,
    show (n + 1) * n % 4 = ((n % 4 + 1) * (n % 4)) % 4 by rw [Nat.mul_mod, Nat.add_mod]; simp [Nat.mul_mod, Nat.add_mod]]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide); interval_cases (n % 4) <;> decide

/-- The `𝒜(1)`-module `M_{Pin⁻} = H*(M(γ₁ - ℝ); 𝔽₂)` (`Sq¹ x_t = (t+1) x_{t+1}`, `Sq² x_t = C(t+1, 2) x_{t+2}`). -/
def pinMinusMod : GradedA1Module where
  carrier _ := ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := ((t + 1 : ℕ) : ZMod 2) • LinearMap.id
  actSq2 t := ((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) • LinearMap.id
  sq1_sq1 t x := by
    change ((t + 2 : ℕ) : ZMod 2) * (((t + 1 : ℕ) : ZMod 2) * x) = 0
    rw [← mul_assoc, natCast_zmod2_eq_ite (t + 2), natCast_zmod2_eq_ite (t + 1)]
    have hlt : t % 2 < 2 := Nat.mod_lt t (by decide)
    rw [show (t + 1) % 2 = (t % 2 + 1) % 2 by omega, show (t + 2) % 2 = t % 2 by omega]; interval_cases (t % 2) <;> simp
  sq2_sq2 t x := by
    change ((Nat.choose (t + 3) 2 : ℕ) : ZMod 2) * (((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) * x) =
      ((t + 4 : ℕ) : ZMod 2) * (((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * (((t + 1 : ℕ) : ZMod 2) * x))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, choose_succ_two_zmod2 (t + 2), choose_succ_two_zmod2 t,
      choose_succ_two_zmod2 (t + 1), natCast_zmod2_eq_ite (t + 4), natCast_zmod2_eq_ite (t + 1)]
    have hlt : t % 4 < 4 := Nat.mod_lt t (by decide)
    rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega, show (t + 2) % 4 = (t % 4 + 2) % 4 by omega,
      show (t + 1) % 2 = (t % 4 + 1) % 2 by omega, show (t + 4) % 2 = t % 4 % 2 by omega]; interval_cases (t % 4) <;> simp

/-- Explicit scalar formula for the action of any `𝒜(1)` basis element `b` on `pinMinusMod`. -/
def pinMinusBasisCoeff (b : Fin 8) (t : ℕ) : ZMod 2 :=
  let s1 (n : ℕ) : ZMod 2 := ((n + 1 : ℕ) : ZMod 2)
  let s2 (n : ℕ) : ZMod 2 := ((Nat.choose (n + 1) 2 : ℕ) : ZMod 2)
  match b with
  | 0 => 1 | 1 => s1 t | 2 => s2 t | 3 => s1 (t + 2) * s2 t | 4 => s2 (t + 1) * s1 t
  | 5 => s1 (t + 3) * (s2 (t + 1) * s1 t) | 6 => s2 (t + 3) * (s1 (t + 2) * s2 t)
  | 7 => s1 (t + 5) * (s2 (t + 3) * (s1 (t + 2) * s2 t))

private def pmVal {t : ℕ} (x : pinMinusMod.carrier t) : ZMod 2 := x
private lemma pmVal_castDeg {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : pinMinusMod.carrier t₁) : pmVal (pinMinusMod.castDeg h x) = pmVal x := by subst h; rfl

lemma pinMinusMod_actBasis : ∀ (b : Fin 8) (t : ℕ) (x : pinMinusMod.carrier t),
    pmVal (pinMinusMod.actBasis b t x) = pinMinusBasisCoeff b t * pmVal x
  | 0, _, x => (one_mul (pmVal x)).symm | 1, _, _ | 2, _, _ => rfl
  | 3, t, x => by change ((t + 3 : ℕ) : ZMod 2) * (((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) * pmVal x) = _; unfold pinMinusBasisCoeff; ring
  | 4, t, x => by change ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * (((t + 1 : ℕ) : ZMod 2) * pmVal x) = _; unfold pinMinusBasisCoeff; ring
  | 5, t, x => by change ((t + 4 : ℕ) : ZMod 2) * (((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * (((t + 1 : ℕ) : ZMod 2) * pmVal x)) = _; unfold pinMinusBasisCoeff; ring
  | 6, t, x => by change ((Nat.choose (t + 4) 2 : ℕ) : ZMod 2) * (((t + 3 : ℕ) : ZMod 2) * (((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) * pmVal x)) = _; unfold pinMinusBasisCoeff; ring
  | 7, t, x => by change ((t + 6 : ℕ) : ZMod 2) * (((Nat.choose (t + 4) 2 : ℕ) : ZMod 2) * (((t + 3 : ℕ) : ZMod 2) * (((Nat.choose (t + 1) 2 : ℕ) : ZMod 2) * pmVal x))) = _; unfold pinMinusBasisCoeff; ring

/-! ### Part 2: Finite-Index Matrix Bridge for Exactness of Free `𝒜(1)`-Differentials -/

/-- Basis index type `{ (i, b) // L.get i + basisDeg b = t }` of `freeA1Sum L` in degree `t`. -/
abbrev FreeIdx (L : List ℕ) (t : ℕ) := { p : Fin L.length × Fin 8 // L.get p.1 + basisDeg p.2 = t }

def freeA1SumEquivIdx (L : List ℕ) (t : ℕ) : (freeA1Sum L).carrier t ≃ₗ[ZMod 2] (FreeIdx L t → ZMod 2) :=
  ⟨⟨⟨fun v p => v p.1.1 ⟨p.1.2, p.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun w i b => w ⟨(i, b.1), b.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Construct `A1Hom (freeA1Sum L₁) (freeA1Sum L₂)` from a generator-image specification. -/
def mkFreeDiff (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → ZMod 2) : A1Hom (freeA1Sum L₁) (freeA1Sum L₂) :=
  (freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm (fun i j b => spec i.1 j.1 b.1)

lemma isMinimalDiff_mkFreeDiff (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → ZMod 2) (h0 : ∀ i j, spec i j 0 = 0) :
    IsMinimalDiff (mkFreeDiff L₁ L₂ spec) := fun i j h => by
  let imgs : ∀ i : Fin L₁.length, (freeA1Sum L₂).carrier (L₁.get i) := fun i j' b => spec i.1 j'.1 b.1
  change ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)) ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm imgs) i) j ⟨0, h⟩ = 0
  rw [LinearEquiv.apply_symm_apply]; exact h0 i.1 j.1

/-- Explicit degree-`t` matrices of `mkFreeDiff L₁ L₂ spec` and `d0 : F(L₀) → pinMinusMod`. -/
def diffMatrix (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → ZMod 2) (t : ℕ) : Matrix (FreeIdx L₂ t) (FreeIdx L₁ t) (ZMod 2) :=
  fun r c => ∑ d : Fin 8, if L₂.get r.1.1 + basisDeg d = L₁.get c.1.1 ∧ basisMul c.1.2 d = some r.1.2 then spec c.1.1.1 r.1.1.1 d else 0

def d0Matrix (L₀ : List ℕ) (t : ℕ) : Matrix (Fin 1) (FreeIdx L₀ t) (ZMod 2) :=
  fun _ c => pinMinusBasisCoeff c.1.2 (L₀.get c.1.1)

private def zmod2EquivFin1 : ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
  ⟨⟨⟨fun x _ => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩

private lemma sum_freeIdx (L : List ℕ) (t : ℕ) (F : (i : Fin L.length) → { b : Fin 8 // L.get i + basisDeg b = t } → ZMod 2) :
    (∑ c : FreeIdx L t, F c.1.1 ⟨c.1.2, c.2⟩) = ∑ i : Fin L.length, ∑ b : { b : Fin 8 // L.get i + basisDeg b = t }, F i b := by
  rw [← Fintype.sum_sigma (fun x : (i : Fin L.length) × { b : Fin 8 // L.get i + basisDeg b = t } => F x.1 x.2)]
  exact Finset.sum_bij (fun c _ => ⟨c.1.1, ⟨c.1.2, c.2⟩⟩) (fun _ _ => Finset.mem_univ _)
    (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h => by cases h; rfl) (fun ⟨i, ⟨b, hb⟩⟩ _ => ⟨⟨(i, b), hb⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private lemma freeA1Sum_sum_apply {α : Type*} (L : List ℕ) (t : ℕ) (s : Finset α)
    (G : α → (freeA1Sum L).carrier t) (j : Fin L.length) (b : { c : Fin 8 // L.get j + basisDeg c = t }) :
    (∑ x ∈ s, G x) j b = ∑ x ∈ s, G x j b := by
  classical induction s using Finset.induction_on with
  | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (G a j b + ·) ih

private lemma mkFreeDiff_equiv_eq_mulVec (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → ZMod 2) (t : ℕ) (v : (freeA1Sum L₁).carrier t) :
    freeA1SumEquivIdx L₂ t ((mkFreeDiff L₁ L₂ spec).toFun t v) = (diffMatrix L₁ L₂ spec t).mulVec (freeA1SumEquivIdx L₁ t v) := by
  funext ⟨⟨j, b'⟩, hb'⟩
  let v' : ∀ i : Fin L₁.length, { b : Fin 8 // L₁.get i + basisDeg b = t } → ZMod 2 := v
  let imgs : ∀ i : Fin L₁.length, (freeA1Sum L₂).carrier (L₁.get i) := fun i j' d => spec i.1 j'.1 d.1
  change (∑ i : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get i + basisDeg b = t },
    v' i b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (imgs i))) j ⟨b', hb'⟩ = _
  rw [freeA1Sum_sum_apply]; simp_rw [freeA1Sum_sum_apply]
  have hterm : ∀ (i : Fin L₁.length) (b : { b : Fin 8 // L₁.get i + basisDeg b = t }),
      (v' i b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (imgs i))) j ⟨b', hb'⟩ =
      (∑ d : Fin 8, if L₂.get j + basisDeg d = L₁.get i ∧ basisMul b.1 d = some b' then spec i.1 j.1 d else 0) * v' i b := by
    intro i ⟨b, hb⟩; subst hb; rw [GradedA1Module.castDeg_refl]
    change v' i ⟨b, rfl⟩ * ((freeA1Sum L₂).actBasis b (L₁.get i) (imgs i) j ⟨b', hb'⟩) = _
    rw [freeA1Sum_actBasis, freeA1Gen_actBasis, mul_comm]; congr 1
    rw [show (∑ d : Fin 8, if L₂.get j + basisDeg d = L₁.get i ∧ basisMul b d = some b' then spec i.1 j.1 d else 0) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin 8 => L₂.get j + basisDeg d = L₁.get i), if basisMul b d = some b' then spec i.1 j.1 d else 0 by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : L₂.get j + basisDeg d = L₁.get i; · rw [if_pos h1, if_congr (and_iff_right h1) rfl rfl]
      · rw [if_neg h1, if_neg (fun h => h1 h.1)]]
    exact Finset.sum_bij (fun d _ => d.1) (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun d hd => ⟨⟨d, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  simp_rw [hterm]
  rw [← sum_freeIdx L₁ t (fun i b => (∑ d : Fin 8, if L₂.get j + basisDeg d = L₁.get i ∧ basisMul b.1 d = some b' then spec i.1 j.1 d else 0) * v' i b)]; rfl

private lemma d0_equiv_eq_mulVec (L₀ : List ℕ) (t : ℕ) (v : (freeA1Sum L₀).carrier t) :
    zmod2EquivFin1 (((freeA1SumHomEquiv L₀ pinMinusMod).symm (fun _ => (1 : ZMod 2))).toFun t v) = (d0Matrix L₀ t).mulVec (freeA1SumEquivIdx L₀ t v) := by
  funext r; let v' : ∀ i : Fin L₀.length, { b : Fin 8 // L₀.get i + basisDeg b = t } → ZMod 2 := v
  let one : ∀ i : Fin L₀.length, pinMinusMod.carrier (L₀.get i) := fun _ => (1 : ZMod 2)
  change (∑ i : Fin L₀.length, ∑ b : { b : Fin 8 // L₀.get i + basisDeg b = t },
      pmVal (v' i b • pinMinusMod.castDeg b.2 (pinMinusMod.actBasis b.1 (L₀.get i) (one i)))) = _
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by
      change v' i b * pmVal (pinMinusMod.castDeg b.2 (pinMinusMod.actBasis b.1 (L₀.get i) (one i))) = pinMinusBasisCoeff b.1 (L₀.get i) * v' i b
      rw [pmVal_castDeg, pinMinusMod_actBasis]; change v' i b * (pinMinusBasisCoeff b.1 (L₀.get i) * 1) = _; rw [mul_one, mul_comm],
    ← sum_freeIdx L₀ t (fun i b => pinMinusBasisCoeff b.1 (L₀.get i) * v' i b)]; rfl

private lemma exact_of_equiv_idx {A B C α β γ : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C] [Fintype α] [Fintype β] [Fintype γ]
    (eA : A ≃ₗ[ZMod 2] (α → ZMod 2)) (eB : B ≃ₗ[ZMod 2] (β → ZMod 2)) (eC : C ≃ₗ[ZMod 2] (γ → ZMod 2))
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (Mf : Matrix β α (ZMod 2)) (Mg : Matrix γ β (ZMod 2))
    (hf : ∀ a, eB (f a) = Mf.mulVec (eA a)) (hg : ∀ b, eC (g b) = Mg.mulVec (eB b))
    (hcomp : Mg * Mf = 0) (hexact : ∀ v : β → ZMod 2, Mg.mulVec v = 0 → ∃ u : α → ZMod 2, Mf.mulVec u = v) :
    LinearMap.range f = LinearMap.ker g := by
  ext b; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨fun ⟨a, ha⟩ => eC.injective (by rw [map_zero, hg, ← ha, hf, Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec]),
    fun hb => by obtain ⟨u, hu⟩ := hexact (eB b) (by rw [← hg, hb, map_zero]); exact ⟨eA.symm u, eB.injective (by rw [hf, eA.apply_symm_apply, hu])⟩⟩

/-! ### Part 3: Exact Minimal Free `𝒜(1)`-Resolution `pinMinusRes` (`S = 5, T = 10`) & Adams Collapse -/

/-- Minimal generator degrees and differential specifications for `M_{Pin⁻}` through `S = 5, T = 10`. -/
def pinMinusGens : ℕ → List ℕ | 0 => [0, 2, 6, 10] | 1 => [2, 3, 7] | 2 => [4, 8] | 3 => [9] | _ => []
def pinMinusSpec0 : ℕ → ℕ → Fin 8 → ZMod 2
  | 0, 0, 2 => 1 | 1, 0, 4 => 1 | 1, 1, 1 => 1 | 2, 1, 6 => 1 | 2, 2, 1 => 1 | _, _, _ => 0
def pinMinusSpec1 : ℕ → ℕ → Fin 8 → ZMod 2
  | 0, 0, 2 => 1 | 0, 1, 1 => 1 | 1, 1, 6 => 1 | 1, 2, 1 => 1 | _, _, _ => 0
def pinMinusSpec2 : ℕ → ℕ → Fin 8 → ZMod 2 | 0, 0, 6 => 1 | 0, 1, 1 => 1 | _, _, _ => 0

def pinMinusD0 : A1Hom (freeA1Sum (pinMinusGens 0)) pinMinusMod :=
  (freeA1SumHomEquiv (pinMinusGens 0) pinMinusMod).symm (fun _ => (1 : ZMod 2))
def pinMinusDiff : ∀ s : ℕ, A1Hom (freeA1Sum (pinMinusGens (s + 1))) (freeA1Sum (pinMinusGens s))
  | 0 => mkFreeDiff (pinMinusGens 1) (pinMinusGens 0) pinMinusSpec0
  | 1 => mkFreeDiff (pinMinusGens 2) (pinMinusGens 1) pinMinusSpec1
  | 2 => mkFreeDiff (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2
  | _ + 3 => 0

private lemma pinMinus_d0_surj_dec : ∀ t : Fin 11, ∀ c : Fin 1 → ZMod 2,
    ∃ u : FreeIdx (pinMinusGens 0) t.1 → ZMod 2, (d0Matrix (pinMinusGens 0) t.1).mulVec u = c := by decide
private lemma pinMinus_exact0_dec : ∀ t : Fin 11,
    d0Matrix (pinMinusGens 0) t.1 * diffMatrix (pinMinusGens 1) (pinMinusGens 0) pinMinusSpec0 t.1 = 0 ∧
    ∀ v : FreeIdx (pinMinusGens 0) t.1 → ZMod 2, (d0Matrix (pinMinusGens 0) t.1).mulVec v = 0 →
      ∃ u : FreeIdx (pinMinusGens 1) t.1 → ZMod 2, (diffMatrix (pinMinusGens 1) (pinMinusGens 0) pinMinusSpec0 t.1).mulVec u = v := by decide
private lemma pinMinus_exact1_dec : ∀ t : Fin 11,
    diffMatrix (pinMinusGens 1) (pinMinusGens 0) pinMinusSpec0 t.1 * diffMatrix (pinMinusGens 2) (pinMinusGens 1) pinMinusSpec1 t.1 = 0 ∧
    ∀ v : FreeIdx (pinMinusGens 1) t.1 → ZMod 2, (diffMatrix (pinMinusGens 1) (pinMinusGens 0) pinMinusSpec0 t.1).mulVec v = 0 →
      ∃ u : FreeIdx (pinMinusGens 2) t.1 → ZMod 2, (diffMatrix (pinMinusGens 2) (pinMinusGens 1) pinMinusSpec1 t.1).mulVec u = v := by decide
private lemma pinMinus_exact2_dec : ∀ t : Fin 11,
    diffMatrix (pinMinusGens 2) (pinMinusGens 1) pinMinusSpec1 t.1 * diffMatrix (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2 t.1 = 0 ∧
    ∀ v : FreeIdx (pinMinusGens 2) t.1 → ZMod 2, (diffMatrix (pinMinusGens 2) (pinMinusGens 1) pinMinusSpec1 t.1).mulVec v = 0 →
      ∃ u : FreeIdx (pinMinusGens 3) t.1 → ZMod 2, (diffMatrix (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2 t.1).mulVec u = v := by decide
private lemma pinMinus_exact3_dec : ∀ t : Fin 11, ∀ v : FreeIdx (pinMinusGens 3) t.1 → ZMod 2,
    (diffMatrix (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2 t.1).mulVec v = 0 → v = 0 := by decide

/-- **Exact Minimal Free `𝒜(1)`-Resolution of `M_{Pin⁻}` through `S = 5, T = 10`.** -/
def pinMinusRes : MinimalA1Resolution pinMinusMod 5 10 where
  gens := pinMinusGens; d0 := pinMinusD0; d := pinMinusDiff
  d0_surj t ht y := by
    obtain ⟨u, hu⟩ := pinMinus_d0_surj_dec ⟨t, by omega⟩ (zmod2EquivFin1 (pmVal y))
    refine ⟨(freeA1SumEquivIdx (pinMinusGens 0) t).symm u, zmod2EquivFin1.injective ?_⟩
    change zmod2EquivFin1 (((freeA1SumHomEquiv (pinMinusGens 0) pinMinusMod).symm (fun _ => (1 : ZMod 2))).toFun t _) = _
    rw [d0_equiv_eq_mulVec (pinMinusGens 0) t, LinearEquiv.apply_symm_apply, hu]; rfl
  exact_zero _ t ht := exact_of_equiv_idx (freeA1SumEquivIdx _ t) (freeA1SumEquivIdx _ t) zmod2EquivFin1
    ((pinMinusDiff 0).toFun t) (pinMinusD0.toFun t) (diffMatrix _ _ pinMinusSpec0 t) (d0Matrix _ t)
    (mkFreeDiff_equiv_eq_mulVec _ _ _ t) (d0_equiv_eq_mulVec _ t) (pinMinus_exact0_dec ⟨t, by omega⟩).1 (pinMinus_exact0_dec ⟨t, by omega⟩).2
  exact_succ s hs t ht := by
    match s with
    | 0 =>
      exact exact_of_equiv_idx (freeA1SumEquivIdx _ t) (freeA1SumEquivIdx _ t) (freeA1SumEquivIdx _ t) ((pinMinusDiff 1).toFun t)
        ((pinMinusDiff 0).toFun t) (diffMatrix _ _ pinMinusSpec1 t) (diffMatrix _ _ pinMinusSpec0 t) (mkFreeDiff_equiv_eq_mulVec _ _ _ t)
        (mkFreeDiff_equiv_eq_mulVec _ _ _ t) (pinMinus_exact1_dec ⟨t, by omega⟩).1 (pinMinus_exact1_dec ⟨t, by omega⟩).2
    | 1 =>
      exact exact_of_equiv_idx (freeA1SumEquivIdx _ t) (freeA1SumEquivIdx _ t) (freeA1SumEquivIdx _ t) ((pinMinusDiff 2).toFun t)
        ((pinMinusDiff 1).toFun t) (diffMatrix _ _ pinMinusSpec2 t) (diffMatrix _ _ pinMinusSpec1 t) (mkFreeDiff_equiv_eq_mulVec _ _ _ t)
        (mkFreeDiff_equiv_eq_mulVec _ _ _ t) (pinMinus_exact2_dec ⟨t, by omega⟩).1 (pinMinus_exact2_dec ⟨t, by omega⟩).2
    | 2 =>
      ext b; simp only [LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun ⟨_, h⟩ => by rw [← h]; exact map_zero _, fun hb => ⟨0, (freeA1SumEquivIdx (pinMinusGens 3) t).injective ?_⟩⟩
      have hb' : (mkFreeDiff (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2).toFun t b = 0 := hb
      rw [show (pinMinusDiff 3).toFun t 0 = 0 from rfl, map_zero]
      exact (pinMinus_exact3_dec ⟨t, by omega⟩ (freeA1SumEquivIdx (pinMinusGens 3) t b)
        (by rw [← mkFreeDiff_equiv_eq_mulVec (pinMinusGens 3) (pinMinusGens 2) pinMinusSpec2 t, hb', map_zero])).symm
    | 3 => ext b; simp only [LinearMap.mem_range, LinearMap.mem_ker]; exact ⟨fun _ => rfl, fun _ => ⟨0, funext fun i => i.elim0⟩⟩
    | _ + 4 => omega
  minimal s hs := by
    match s with
    | 0 => exact isMinimalDiff_mkFreeDiff _ _ pinMinusSpec0 (fun i j => by rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> rfl)
    | 1 => exact isMinimalDiff_mkFreeDiff _ _ pinMinusSpec1 (fun i j => by rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> rfl)
    | 2 => exact isMinimalDiff_mkFreeDiff _ _ pinMinusSpec2 (fun i j => by rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> rfl)
    | 3 | 4 => intro j; exact j.elim0
    | _ + 5 => omega

/-- Total number of `Ext^{s, s+d}_{𝒜(1)}(M_{Pin⁻}, 𝔽₂)` dots in stem `d` (`s < 5`). -/
noncomputable def pinMinusTotalExtDots (d : ℕ) : ℕ :=
  ∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + d))

/-- Exact `Ext^{s, s+d}_{𝒜(1)}(M_{Pin⁻}, 𝔽₂)` dimensions and dot totals in stems `d = 0..6`. -/
theorem pinMinus_ext_stems :
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s s) = if s = 0 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 1)) = if s = 1 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 2)) = if s ≤ 2 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 3)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 4)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (pinMinusRes.ext s (s + 6)) = if s ≤ 3 then 1 else 0) ∧
    pinMinusTotalExtDots 0 = 1 ∧ pinMinusTotalExtDots 1 = 1 ∧ pinMinusTotalExtDots 2 = 3 ∧
    pinMinusTotalExtDots 3 = 0 ∧ pinMinusTotalExtDots 4 = 0 ∧ pinMinusTotalExtDots 5 = 0 ∧ pinMinusTotalExtDots 6 = 4 := by
  have hsum : ∀ d, pinMinusTotalExtDots d = ∑ s ∈ Finset.range 5, (pinMinusGens s).count (s + d) :=
    fun d => Finset.sum_congr rfl fun s hs => pinMinusRes.ext_finrank s (Finset.mem_range.mp hs) (s + d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro s hs; rw [pinMinusRes.ext_finrank s hs]; interval_cases s <;> decide) | (rw [hsum]; decide)

private instance instFinite_minimalA1Ext {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s t : ℕ) : Module.Finite (ZMod 2) (R.ext s t) := by
  have : ∀ i : Fin (R.gens s).length, Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier ((R.gens s).get i)) := fun i => by
    by_cases heq : (R.gens s).get i = t
    · exact Module.Finite.equiv (⟨⟨⟨fun f => f ⟨by omega⟩ ⟨by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
        fun c _ _ => c, fun _ => rfl, fun _ => rfl⟩ : ((suspend t trivialA1Module).carrier ((R.gens s).get i)) ≃ₗ[ZMod 2] ZMod 2).symm
    · have : Subsingleton ((suspend t trivialA1Module).carrier ((R.gens s).get i)) :=
        ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => False.elim (heq (by omega))⟩
      infer_instance
  have : Module.Finite (ZMod 2) (A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module)) :=
    Module.Finite.equiv (freeA1SumHomEquiv (R.gens s) (suspend t trivialA1Module)).symm
  infer_instance

private lemma collapse_of_vanish {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) {s r d : ℕ}
    (hvan : Module.finrank (ZMod 2) (R.ext s (s + d)) = 0 ∨ Module.finrank (ZMod 2) (R.ext (s + r) (s + r + d - 1)) = 0) :
    (Module.finrank (ZMod 2) (R.ext s (s + d)) = 0 ∨ Module.finrank (ZMod 2) (R.ext (s + r) (s + r + d - 1)) = 0) ∧
    ∀ f : R.ext s (s + d) →ₗ[ZMod 2] R.ext (s + r) (s + r + d - 1), f = 0 := ⟨hvan, fun f => by
  rcases hvan with hV | hW
  · have hsub : Subsingleton (R.ext s (s + d)) := (Module.finrank_zero_iff (R := ZMod 2)).mp hV
    exact LinearMap.ext fun x => by rw [@Subsingleton.elim _ hsub x 0, map_zero, LinearMap.zero_apply]
  · have hsub : Subsingleton (R.ext (s + r) (s + r + d - 1)) := (Module.finrank_zero_iff (R := ZMod 2)).mp hW
    exact LinearMap.ext fun x => @Subsingleton.elim _ hsub _ _⟩

/-- **Algebraic Adams `d_r = 0` Collapse (`E₂ = E_∞`) for `M_{Pin⁻}` in ALL stems `d = 0..6`.** -/
theorem adams_pinMinus_collapse (r s d : ℕ) (hr : 2 ≤ r) (hd : d ≤ 6) (hsr : s + r < 5) :
    (Module.finrank (ZMod 2) (pinMinusRes.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (pinMinusRes.ext (s + r) (s + r + d - 1)) = 0) ∧
    ∀ f : pinMinusRes.ext s (s + d) →ₗ[ZMod 2] pinMinusRes.ext (s + r) (s + r + d - 1), f = 0 :=
  collapse_of_vanish pinMinusRes (by
    have hs : s < 5 := by omega
    have hr5 : r < 5 := by omega
    rw [pinMinusRes.ext_finrank s hs, pinMinusRes.ext_finrank (s + r) hsr]
    interval_cases d <;> interval_cases s <;> interval_cases r <;> decide)

/-! ### Part 4: General Resolution Suspension & `spinBZ2Res` for `H̃*(ℝℙ^∞; 𝔽₂)` (`Ω̃_*^{Spin}(Bℤ₂)`) -/

/-- Functorial suspension `Σ^k f : A1Hom (suspend k M) (suspend k N)`. -/
def suspendHom (k : ℕ) {M N : GradedA1Module} (f : A1Hom M N) : A1Hom (suspend k M) (suspend k N) where
  toFun t := ⟨⟨fun v hle => f.toFun (t - k) (v hle), fun _ _ => funext fun _ => map_add _ _ _⟩, fun _ _ => funext fun _ => map_smul _ _ _⟩
  map_sq1 t v := funext fun _ => by
    change f.toFun (t + 1 - k) (if h : k ≤ t then M.castDeg (by omega) (M.actSq1 (t - k) (v ⟨h⟩)) else 0) =
      if h : k ≤ t then N.castDeg (by omega) (N.actSq1 (t - k) (f.toFun (t - k) (v ⟨h⟩))) else 0
    split_ifs with h; · rw [f.map_castDeg, f.map_sq1]
    · exact map_zero _
  map_sq2 t v := funext fun _ => by
    change f.toFun (t + 2 - k) (if h : k ≤ t then M.castDeg (by omega) (M.actSq2 (t - k) (v ⟨h⟩)) else 0) =
      if h : k ≤ t then N.castDeg (by omega) (N.actSq2 (t - k) (f.toFun (t - k) (v ⟨h⟩))) else 0
    split_ifs with h; · rw [f.map_castDeg, f.map_sq2]
    · exact map_zero _

private lemma castDeg_freeA1Sum_apply (L : List ℕ) {t₁ t₂ : ℕ} (h : t₁ = t₂) (v : (freeA1Sum L).carrier t₁)
    (i : Fin L.length) (b : Fin 8) (hb : L.get i + basisDeg b = t₂) : (freeA1Sum L).castDeg h v i ⟨b, hb⟩ = v i ⟨b, by omega⟩ := by subst h; rfl
private def toSuspendFreeLin (k : ℕ) (L : List ℕ) (t : ℕ) : (freeA1Sum (L.map (· + k))).carrier t →ₗ[ZMod 2] (suspend k (freeA1Sum L)).carrier t :=
  ⟨⟨fun v hle i b => v ⟨i.1, by simp [i.2]⟩ ⟨b.1, by have hb := b.2; have := hle.down; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def fromSuspendFreeLin (k : ℕ) (L : List ℕ) (t : ℕ) : (suspend k (freeA1Sum L)).carrier t →ₗ[ZMod 2] (freeA1Sum (L.map (· + k))).carrier t :=
  ⟨⟨fun w i b => w ⟨by have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb; omega⟩ ⟨i.1, by simpa using i.2⟩
      ⟨b.1, by have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private lemma toSuspendFree_comm (k : ℕ) (L : List ℕ) (g : Fin 8) (t : ℕ) (v : (freeA1Sum (L.map (· + k))).carrier t)
    (hle : k ≤ t + basisDeg g) (i : Fin L.length) (b' : Fin 8) (hb' : L.get i + basisDeg b' = t + basisDeg g - k) :
    freeA1ActFun ((L.map (· + k)).get ⟨i.1, by simp [i.2]⟩) g t (v ⟨i.1, by simp [i.2]⟩) ⟨b', by simp only [List.get_eq_getElem, List.getElem_map] at hb' ⊢; omega⟩ =
      if h : k ≤ t then (freeA1Sum L).castDeg (by omega)
        (show (freeA1Sum L).carrier (t - k + basisDeg g) from fun j => freeA1ActFun (L.get j) g (t - k) (toSuspendFreeLin k L t v ⟨h⟩ j)) i ⟨b', hb'⟩ else 0 := by
  split_ifs with h
  · rw [castDeg_freeA1Sum_apply L (by omega)]
    exact Finset.sum_bij (fun b _ => ⟨b.1, by have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq => Subtype.ext (Subtype.mk.inj heq)) (fun b _ => ⟨⟨b.1, by have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb ⊢; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  · exact Finset.sum_eq_zero fun b _ => by exfalso; have hb := b.2; simp only [List.get_eq_getElem, List.getElem_map] at hb; omega
private def toSuspendFree (k : ℕ) (L : List ℕ) : A1Hom (freeA1Sum (L.map (· + k))) (suspend k (freeA1Sum L)) where
  toFun := toSuspendFreeLin k L
  map_sq1 t v := funext fun ⟨hle⟩ => funext fun i => funext fun ⟨b', hb'⟩ => by
    have hs : (suspend k (freeA1Sum L)).actSq1 t (toSuspendFreeLin k L t v) ⟨hle⟩ = if h : k ≤ t then (freeA1Sum L).castDeg (by omega) ((freeA1Sum L).actSq1 (t - k) (toSuspendFreeLin k L t v ⟨h⟩)) else 0 := rfl
    rw [hs]; have hc := toSuspendFree_comm k L 1 t v hle i b' hb'; split_ifs at hc ⊢ <;> exact hc
  map_sq2 t v := funext fun ⟨hle⟩ => funext fun i => funext fun ⟨b', hb'⟩ => by
    have hs : (suspend k (freeA1Sum L)).actSq2 t (toSuspendFreeLin k L t v) ⟨hle⟩ = if h : k ≤ t then (freeA1Sum L).castDeg (by omega) ((freeA1Sum L).actSq2 (t - k) (toSuspendFreeLin k L t v ⟨h⟩)) else 0 := rfl
    rw [hs]; have hc := toSuspendFree_comm k L 2 t v hle i b' hb'; split_ifs at hc ⊢ <;> exact hc
private def fromSuspendFree (k : ℕ) (L : List ℕ) : A1Hom (suspend k (freeA1Sum L)) (freeA1Sum (L.map (· + k))) where
  toFun := fromSuspendFreeLin k L
  map_sq1 t w := by
    have h1 : ∀ u v, fromSuspendFreeLin k L u ((toSuspendFree k L).toFun u v) = v := fun _ _ => funext fun _ => funext fun ⟨_, _⟩ => rfl
    conv_lhs => rw [← (funext fun ⟨_⟩ => funext fun _ => funext fun ⟨_, _⟩ => rfl : (toSuspendFree k L).toFun t (fromSuspendFreeLin k L t w) = w), ← (toSuspendFree k L).map_sq1 t, h1]
  map_sq2 t w := by
    have h1 : ∀ u v, fromSuspendFreeLin k L u ((toSuspendFree k L).toFun u v) = v := fun _ _ => funext fun _ => funext fun ⟨_, _⟩ => rfl
    conv_lhs => rw [← (funext fun ⟨_⟩ => funext fun _ => funext fun ⟨_, _⟩ => rfl : (toSuspendFree k L).toFun t (fromSuspendFreeLin k L t w) = w), ← (toSuspendFree k L).map_sq2 t, h1]
private lemma to_fromSuspendFree (k : ℕ) (L : List ℕ) (t : ℕ) (w : (suspend k (freeA1Sum L)).carrier t) :
    (toSuspendFree k L).toFun t ((fromSuspendFree k L).toFun t w) = w := funext fun ⟨_⟩ => funext fun _ => funext fun ⟨_, _⟩ => rfl
private lemma from_toSuspendFree (k : ℕ) (L : List ℕ) (t : ℕ) (v : (freeA1Sum (L.map (· + k))).carrier t) :
    (fromSuspendFree k L).toFun t ((toSuspendFree k L).toFun t v) = v := funext fun _ => funext fun ⟨_, _⟩ => rfl
private lemma exact_suspend_conj (k T : ℕ) {L₁ L₂ : List ℕ} {C : GradedA1Module}
    (f : A1Hom (freeA1Sum L₁) (freeA1Sum L₂)) (g : A1Hom (freeA1Sum L₂) C) (h : ExactA1Step f g T) :
    ExactA1Step ((fromSuspendFree k L₂).comp ((suspendHom k f).comp (toSuspendFree k L₁))) ((suspendHom k g).comp (toSuspendFree k L₂)) (T + k) := by
  intro t ht; ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, A1Hom.comp, LinearMap.comp_apply]
  by_cases hle : k ≤ t
  · have hv : (toSuspendFree k L₂).toFun t v ⟨hle⟩ ∈ LinearMap.range (f.toFun (t - k)) ↔ (toSuspendFree k L₂).toFun t v ⟨hle⟩ ∈ LinearMap.ker (g.toFun (t - k)) := by rw [h (t - k) (by omega)]
    refine ⟨fun ⟨a, ha⟩ => funext fun ⟨_⟩ => LinearMap.mem_ker.mp (hv.mp ⟨(toSuspendFree k L₁).toFun t a ⟨hle⟩, by
        have := congrArg (fun z => (toSuspendFree k L₂).toFun t z ⟨hle⟩) ha; rwa [to_fromSuspendFree k L₂ t] at this⟩), fun hker => by
      obtain ⟨w, hw⟩ := hv.mpr (congrFun hker ⟨hle⟩); let w' : (suspend k (freeA1Sum L₁)).carrier t := fun _ => w
      refine ⟨(fromSuspendFree k L₁).toFun t w', ?_⟩
      have hc : (toSuspendFree k L₂).toFun t ((fromSuspendFree k L₂).toFun t ((suspendHom k f).toFun t ((toSuspendFree k L₁).toFun t ((fromSuspendFree k L₁).toFun t w')))) = (toSuspendFree k L₂).toFun t v := by
        rw [to_fromSuspendFree k L₂ t, to_fromSuspendFree k L₁ t]; funext ⟨_⟩; exact hw
      simpa [from_toSuspendFree] using congrArg ((fromSuspendFree k L₂).toFun t) hc⟩
  · exact ⟨fun _ => funext fun ⟨h'⟩ => False.elim (hle h'), fun _ => ⟨0, funext fun i => funext fun ⟨b, hb⟩ => False.elim (by simp only [List.get_eq_getElem, List.getElem_map] at hb; omega)⟩⟩

/-- **General Suspension of a Minimal Free `𝒜(1)`-Resolution:** shifts generators `(R.gens s).map (· + k)` and extends `T` to `T + k`. -/
def suspendResolution (k : ℕ) {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) :
    MinimalA1Resolution (suspend k M) S (T + k) where
  gens s := (R.gens s).map (· + k)
  d0 := (suspendHom k R.d0).comp (toSuspendFree k (R.gens 0))
  d s := (fromSuspendFree k (R.gens s)).comp ((suspendHom k (R.d s)).comp (toSuspendFree k (R.gens (s + 1))))
  d0_surj t ht y := by
    by_cases hle : k ≤ t
    · obtain ⟨x, hx⟩ := R.d0_surj (t - k) (by omega) (y ⟨hle⟩); let x' : (suspend k (freeA1Sum (R.gens 0))).carrier t := fun _ => x
      refine ⟨(fromSuspendFree k (R.gens 0)).toFun t x', ?_⟩
      change (suspendHom k R.d0).toFun t ((toSuspendFree k (R.gens 0)).toFun t ((fromSuspendFree k (R.gens 0)).toFun t x')) = y
      rw [to_fromSuspendFree]; exact funext fun ⟨_⟩ => hx
    · exact ⟨0, funext fun ⟨h⟩ => False.elim (hle h)⟩
  exact_zero hS := exact_suspend_conj k T (R.d 0) R.d0 (R.exact_zero hS)
  exact_succ s hs t ht := by
    have hbase := exact_suspend_conj k T (R.d (s + 1)) (R.d s) (R.exact_succ s hs) t ht
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, A1Hom.comp, LinearMap.comp_apply]
    rw [show ((fromSuspendFree k (R.gens s)).toFun t ((suspendHom k (R.d s)).toFun t ((toSuspendFree k (R.gens (s + 1))).toFun t v)) = 0) ↔
        ((suspendHom k (R.d s)).toFun t ((toSuspendFree k (R.gens (s + 1))).toFun t v) = 0) from
      ⟨fun h => by have := congrArg ((toSuspendFree k (R.gens s)).toFun t) h; rwa [to_fromSuspendFree, map_zero] at this, fun h => by rw [h, map_zero]⟩]
    simpa [LinearMap.mem_range, LinearMap.mem_ker, A1Hom.comp, LinearMap.comp_apply] using SetLike.ext_iff.mp hbase v
  minimal s hs j i hdeg := by
    let j' : Fin (R.gens (s + 1)).length := ⟨j.1, by simpa using j.2⟩; let i' : Fin (R.gens s).length := ⟨i.1, by simpa using i.2⟩
    have hjdeg : (R.gens (s + 1)).get j' = ((R.gens (s + 1)).map (· + k)).get j - k := by simp only [List.get_eq_getElem, List.getElem_map, j']; omega
    have hdeg' : (R.gens s).get i' + basisDeg 0 = (R.gens (s + 1)).get j' := by simp only [List.get_eq_getElem, List.getElem_map, i', j'] at hdeg ⊢; omega
    have harg : (toSuspendFree k (R.gens (s + 1))).toFun (((R.gens (s + 1)).map (· + k)).get j) (freeA1SumGen ((R.gens (s + 1)).map (· + k)) j)
          ⟨by simp only [List.get_eq_getElem, List.getElem_map]; omega⟩ = (freeA1Sum (R.gens (s + 1))).castDeg hjdeg (freeA1SumGen (R.gens (s + 1)) j') := by
      funext l ⟨b, hb⟩; rw [castDeg_freeA1Sum_apply (R.gens (s + 1)) hjdeg _ l b hb]
      change (if (⟨l.1, by simp [l.2]⟩ : Fin ((R.gens (s + 1)).map (· + k)).length) = j ∧ b = 0 then 1 else 0) = (if l = j' ∧ b = 0 then 1 else 0); simp only [Fin.ext_iff, j']
    change ((R.d s).toFun (((R.gens (s + 1)).map (· + k)).get j - k) ((toSuspendFree k (R.gens (s + 1))).toFun (((R.gens (s + 1)).map (· + k)).get j)
        (freeA1SumGen ((R.gens (s + 1)).map (· + k)) j) ⟨by simp only [List.get_eq_getElem, List.getElem_map]; omega⟩)) i' ⟨0, by rw [← hjdeg]; exact hdeg'⟩ = 0
    rw [harg, (R.d s).map_castDeg, castDeg_freeA1Sum_apply (R.gens s) hjdeg]; exact R.minimal s hs j' i' hdeg'

/-- **Exact Minimal Free `𝒜(1)`-Resolution of `H̃*(ℝℙ^∞; 𝔽₂) = suspend 1 pinMinusMod` (`S = 5, T = 11`).** -/
def spinBZ2Res : MinimalA1Resolution (suspend 1 pinMinusMod) 5 11 := suspendResolution 1 pinMinusRes

noncomputable def spinBZ2TotalExtDots (d : ℕ) : ℕ :=
  ∑ s ∈ Finset.range 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + d))

/-- Exact `Ext^{s, s+d}` dimensions and dot totals for `Ω̃_d^{Spin}(Bℤ₂)` (`d = 0..6`: `0, ℤ₂, ℤ₂, ℤ₈, 0, 0, 0`). -/
theorem spinBZ2_ext_stems :
    (∀ s, spinBZ2Res.gens s = (pinMinusRes.gens s).map (· + 1)) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s s) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 1)) = if s = 0 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 2)) = if s = 1 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 3)) = if s ≤ 2 then 1 else 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 4)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 5)) = 0) ∧
    (∀ s < 5, Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + 6)) = 0) ∧
    spinBZ2TotalExtDots 0 = 0 ∧ spinBZ2TotalExtDots 1 = 1 ∧ spinBZ2TotalExtDots 2 = 1 ∧
    spinBZ2TotalExtDots 3 = 3 ∧ spinBZ2TotalExtDots 4 = 0 ∧ spinBZ2TotalExtDots 5 = 0 ∧ spinBZ2TotalExtDots 6 = 0 := by
  have hg : ∀ s, spinBZ2Res.gens s = (pinMinusGens s).map (· + 1) := fun _ => rfl
  have hsum : ∀ d, spinBZ2TotalExtDots d = ∑ s ∈ Finset.range 5, ((pinMinusGens s).map (· + 1)).count (s + d) :=
    fun d => Finset.sum_congr rfl fun s hs => by rw [spinBZ2Res.ext_finrank s (Finset.mem_range.mp hs), hg]
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro s hs; rw [spinBZ2Res.ext_finrank s hs, hg]; interval_cases s <;> decide) | (rw [hsum]; decide)

/-- **Algebraic Adams `d_r = 0` Collapse (`E₂ = E_∞`) for `H̃*(ℝℙ^∞; 𝔽₂)` in ALL stems `d = 0..6`**
(directly establishing `Ω̃₅^{Spin}(Bℤ₂) = 0` with zero differentials). -/
theorem adams_spinBZ2_collapse (r s d : ℕ) (hr : 2 ≤ r) (hd : d ≤ 6) (hsr : s + r < 5) :
    (Module.finrank (ZMod 2) (spinBZ2Res.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (spinBZ2Res.ext (s + r) (s + r + d - 1)) = 0) ∧
    ∀ f : spinBZ2Res.ext s (s + d) →ₗ[ZMod 2] spinBZ2Res.ext (s + r) (s + r + d - 1), f = 0 :=
  collapse_of_vanish spinBZ2Res (by
    have hs : s < 5 := by omega
    have hr5 : r < 5 := by omega
    have hg : ∀ k, spinBZ2Res.gens k = (pinMinusGens k).map (· + 1) := fun _ => rfl
    rw [spinBZ2Res.ext_finrank s hs, spinBZ2Res.ext_finrank (s + r) hsr, hg, hg]
    interval_cases d <;> interval_cases s <;> interval_cases r <;> decide)

/-! ### Part 5: Cyclic Completeness Pinching & Dirac `η`-Invariant Instantiations -/

/-- **Cyclic Completeness Pinching Lemma (`cyclic_pinch_of_order_bound`):**
If a finite abelian group `G` satisfies `Nat.card G ≤ n` (`0 < n`) and admits a character
`φ : Multiplicative G →* ℂˣ` sending `g ∈ G` to an element of exact order `n`, then
`Nat.card G = n` and `G ≃+ ZMod n` with `g ↦ 1` (cyclic, with zero missing generators). -/
theorem cyclic_pinch_of_order_bound {G : Type*} [AddCommGroup G] [Finite G]
    (n : ℕ) (hn : 0 < n) (hcard : Nat.card G ≤ n) (φ : Multiplicative G →* ℂˣ) (g : G)
    (hord : ∀ k : ℤ, (φ (Multiplicative.ofAdd g)) ^ k = 1 ↔ (n : ℤ) ∣ k) :
    Nat.card G = n ∧ ∃ e : G ≃+ ZMod n, e g = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩; let _ : Fintype G := Fintype.ofFinite G; let f : Fin n → G := fun i => (i : ℕ) • g
  have hfinj : Function.Injective f := fun i j hij => by
    have hsub : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • g = 0 := by rw [sub_zsmul, natCast_zsmul, natCast_zsmul]; change f i + -f j = 0; rw [hij, add_neg_cancel]
    obtain ⟨q, hq⟩ := (hord _).mp (by rw [← map_zpow, ← ofAdd_zsmul, hsub, ofAdd_zero, map_one])
    have hlti := i.isLt; have hltj := j.isLt; have hq0 : q = 0 := by nlinarith
    subst hq0; simp at hq; exact Fin.ext (by omega)
  have hcard_eq : Nat.card G = n := le_antisymm hcard (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using Fintype.card_le_of_injective f hfinj)
  have hng : (n : ℤ) • g = 0 := by
    have hfg : Fintype.card G = n := by rwa [Nat.card_eq_fintype_card] at hcard_eq
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := g); rw [natCast_zsmul, ← hfg, hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
  let ψ : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G g, by simpa [zmultiplesHom] using hng⟩
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hxval : ψ x = (x.val : ℕ) • g := by
      conv_lhs => rw [show x = (((x.val : ℕ) : ℤ) : ZMod n) by simp]
      rw [ZMod.lift_coe]; change ((x.val : ℕ) : ℤ) • g = _; rw [natCast_zsmul]
    have hv0 : x.val = 0 := congrArg Fin.val (hfinj (show f ⟨x.val, x.val_lt⟩ = f ⟨0, hn⟩ by simpa [f, hxval] using hx))
    rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
  have hψ_bij : Function.Bijective ψ := (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_eq]⟩
  refine ⟨hcard_eq, (AddEquiv.ofBijective ψ hψ_bij).symm, ?_⟩
  apply (AddEquiv.ofBijective ψ hψ_bij).injective; rw [AddEquiv.apply_symm_apply]; symm
  change ψ 1 = g; rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, ZMod.lift_coe]; simp [zmultiplesHom]

private lemma z8_pinch_of_eta {G : Type*} [AddCommGroup G] [Finite G] (hle8 : Nat.card G ≤ 8) (φ : Multiplicative G →* ℂˣ) (g : G) (η : ℝ)
    (hEta : ((φ (Multiplicative.ofAdd g)) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) * (η / 2 : ℂ))))
    (hiff : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (η / 2 : ℂ))) = 1 ↔ (8 : ℤ) ∣ k) :
    Nat.card G = 8 ∧ ∃ e : G ≃+ ZMod 8, e g = 1 :=
  cyclic_pinch_of_order_bound 8 (by decide) hle8 φ g fun k => by
    rw [← Units.val_inj, Units.val_zpow_eq_zpow_val, Units.val_one, hEta, ← Complex.exp_int_mul,
      show (k : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℤ) * (η / 2 : ℂ))) = 2 * Real.pi * Complex.I * ((k : ℂ) * (η / 2 : ℂ)) by push_cast; ring]
    exact hiff k

/-- **`Ω₂^{Pin⁻} ≃+ ZMod 8` Pinch Theorem** via `RP2PinMinusDiracEta.rp2_pinMinus_z8_anomaly_iff` (`ℝℙ²`). -/
theorem omega2_pinMinus_cyclic_z8_of_adams_and_dirac_eta {G : Type*} [AddCommGroup G] [Finite G]
    (hAdams : Nat.card G ≤ 2 ^ pinMinusTotalExtDots 2) (φ : Multiplicative G →* ℂˣ) (rp2Class : G)
    (hEta : ((φ (Multiplicative.ofAdd rp2Class)) : ℂ) = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1) :
    Nat.card G = 8 ∧ ∃ e : G ≃+ ZMod 8, e rp2Class = 1 :=
  z8_pinch_of_eta (by rwa [pinMinus_ext_stems.2.2.2.2.2.2.2.2.2.1] at hAdams) φ rp2Class RP2PinMinusDiracEta.etaPinMinusRP2 hEta RP2PinMinusDiracEta.rp2_pinMinus_z8_anomaly_iff

/-- **`Ω̃₃^{Spin}(Bℤ₂) ≃+ ZMod 8` Pinch Theorem** via `SmithCascadePin.rp3_spin_z8_anomaly_iff` (`ℝℙ³`). -/
theorem omega3_spinBZ2_cyclic_z8_of_adams_and_dirac_eta {G : Type*} [AddCommGroup G] [Finite G]
    (hAdams : Nat.card G ≤ 2 ^ spinBZ2TotalExtDots 3) (φ : Multiplicative G →* ℂˣ) (rp3Class : G)
    (hEta : ((φ (Multiplicative.ofAdd rp3Class)) : ℂ) = SmithCascadePin.rp3SpinDaiFreedPhase 1) :
    Nat.card G = 8 ∧ ∃ e : G ≃+ ZMod 8, e rp3Class = 1 :=
  z8_pinch_of_eta (by rwa [spinBZ2_ext_stems.2.2.2.2.2.2.2.2.2.2.2.1] at hAdams) φ rp3Class SmithCascadePin.etaSpinRP3 hEta SmithCascadePin.rp3_spin_z8_anomaly_iff

/-- **Vanishing Contrast (`Ω₃^{Pin⁻} = 0` vs. `η_{Pin⁻}(ℝℙ³) = 0`).** -/
theorem omega3_pinMinus_trivial_matches_eta_vanish {G : Type*} [AddCommGroup G] [Finite G] (hAdams : Nat.card G ≤ 2 ^ pinMinusTotalExtDots 3) :
    Nat.card G = 1 ∧ Subsingleton G ∧ SmithCascadePin.etaPinMinusRP3 = 0 := by
  have hle1 : Nat.card G ≤ 1 := by rwa [pinMinus_ext_stems.2.2.2.2.2.2.2.2.2.2.1] at hAdams
  exact ⟨le_antisymm hle1 Nat.card_pos, Finite.card_le_one_iff_subsingleton.mp hle1, SmithCascadePin.etaPinMinusRP3_eq_zero⟩

/-- **Master Theorem (`adams_ext_pin_minus_master`):** exact `Ext` dot counts, Adams `d_r = 0` collapse,
`ℤ₈` cyclic pinching for `Ω₂^{Pin⁻}` and `Ω̃₃^{Spin}(Bℤ₂)`, and the `Ω₃^{Pin⁻} = 0` contrast. -/
theorem adams_ext_pin_minus_master :
    (pinMinusTotalExtDots 0 = 1 ∧ pinMinusTotalExtDots 1 = 1 ∧ pinMinusTotalExtDots 2 = 3 ∧
      pinMinusTotalExtDots 3 = 0 ∧ pinMinusTotalExtDots 4 = 0 ∧ pinMinusTotalExtDots 5 = 0 ∧ pinMinusTotalExtDots 6 = 4) ∧
    (spinBZ2TotalExtDots 0 = 0 ∧ spinBZ2TotalExtDots 1 = 1 ∧ spinBZ2TotalExtDots 2 = 1 ∧
      spinBZ2TotalExtDots 3 = 3 ∧ spinBZ2TotalExtDots 4 = 0 ∧ spinBZ2TotalExtDots 5 = 0 ∧ spinBZ2TotalExtDots 6 = 0) ∧
    (∀ r s d, 2 ≤ r → d ≤ 6 → s + r < 5 →
      (∀ f : pinMinusRes.ext s (s + d) →ₗ[ZMod 2] pinMinusRes.ext (s + r) (s + r + d - 1), f = 0) ∧
      (∀ f : spinBZ2Res.ext s (s + d) →ₗ[ZMod 2] spinBZ2Res.ext (s + r) (s + r + d - 1), f = 0)) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G], Nat.card G ≤ 2 ^ pinMinusTotalExtDots 2 → ∀ (φ : Multiplicative G →* ℂˣ) (g : G),
      ((φ (Multiplicative.ofAdd g)) : ℂ) = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1 → Nat.card G = 8 ∧ Nonempty (G ≃+ ZMod 8)) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G], Nat.card G ≤ 2 ^ spinBZ2TotalExtDots 3 → ∀ (φ : Multiplicative G →* ℂˣ) (g : G),
      ((φ (Multiplicative.ofAdd g)) : ℂ) = SmithCascadePin.rp3SpinDaiFreedPhase 1 → Nat.card G = 8 ∧ Nonempty (G ≃+ ZMod 8)) ∧
    (SmithCascadePin.etaPinMinusRP3 = 0 ∧ 2 ^ pinMinusTotalExtDots 3 = 1) := by
  obtain ⟨_, _, _, _, _, _, _, p0, p1, p2, p3, p4, p5, p6⟩ := pinMinus_ext_stems
  obtain ⟨_, _, _, _, _, _, _, _, s0, s1, s2, s3, s4, s5, s6⟩ := spinBZ2_ext_stems
  refine ⟨⟨p0, p1, p2, p3, p4, p5, p6⟩, ⟨s0, s1, s2, s3, s4, s5, s6⟩,
    fun r s d hr hd hsr => ⟨(adams_pinMinus_collapse r s d hr hd hsr).2, (adams_spinBZ2_collapse r s d hr hd hsr).2⟩,
    fun G _ _ hA φ g hE => by obtain ⟨hc, e, _⟩ := omega2_pinMinus_cyclic_z8_of_adams_and_dirac_eta hA φ g hE; exact ⟨hc, ⟨e⟩⟩,
    fun G _ _ hA φ g hE => by obtain ⟨hc, e, _⟩ := omega3_spinBZ2_cyclic_z8_of_adams_and_dirac_eta hA φ g hE; exact ⟨hc, ⟨e⟩⟩,
    ⟨SmithCascadePin.etaPinMinusRP3_eq_zero, by rw [p3]; norm_num⟩⟩

/-! ### Part 6: Sanity Checks -/

private lemma exists_zmod_char (m : ℕ) [NeZero m] (η : ℝ) (hm : Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) : ℂ) * (η / 2 : ℂ))) = 1) :
    ∃ φ : Multiplicative (ZMod m) →* ℂˣ, ((φ (Multiplicative.ofAdd (1 : ZMod m))) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) * (η / 2 : ℂ))) := by
  let z : ℂ := 2 * Real.pi * Complex.I * ((1 : ℤ) * (η / 2 : ℂ)); let u : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero _)
  have hum : u ^ m = 1 := by rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one]; change (Complex.exp z) ^ m = 1; rw [← Complex.exp_nat_mul]; convert hm using 2; push_cast; ring
  let ψ : ZMod m →+ Additive ℂˣ := ZMod.lift m ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul u), by change m • Additive.ofMul u = 0; rw [← ofMul_pow, hum]; rfl⟩
  refine ⟨⟨⟨fun x => Additive.toMul (ψ (Multiplicative.toAdd x)), by simp [ψ]⟩, fun _ _ => by simp [ψ, map_add]⟩, ?_⟩
  change ((Additive.toMul (ψ (1 : ZMod m)) : ℂˣ) : ℂ) = _; rw [show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp, ZMod.lift_coe]; simp [zmultiplesHom, u, z]

/-- Non-vacuity and sharpness sanity check: `ZMod 8` satisfies both `ℤ₈` pinch theorems via `ℝℙ²` and `ℝℙ³`,
while `ZMod 16` admits an order-8 character (`Nat.card ≠ 8`), showing the Adams upper bound is essential. -/
theorem sanity_z8_pinch_nonvacuous_and_sharp :
    (∃ φ₂ : Multiplicative (ZMod 8) →* ℂˣ, Nat.card (ZMod 8) ≤ 2 ^ pinMinusTotalExtDots 2 ∧ ((φ₂ (Multiplicative.ofAdd (1 : ZMod 8))) : ℂ) = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1) ∧
    (∃ φ₃ : Multiplicative (ZMod 8) →* ℂˣ, Nat.card (ZMod 8) ≤ 2 ^ spinBZ2TotalExtDots 3 ∧ ((φ₃ (Multiplicative.ofAdd (1 : ZMod 8))) : ℂ) = SmithCascadePin.rp3SpinDaiFreedPhase 1) ∧
    (∃ φ₁₆ : Multiplicative (ZMod 16) →* ℂˣ, ((φ₁₆ (Multiplicative.ofAdd (1 : ZMod 16))) : ℂ) = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1 ∧ Nat.card (ZMod 16) ≠ 8) := by
  obtain ⟨φ2, hφ2⟩ := exists_zmod_char 8 RP2PinMinusDiracEta.etaPinMinusRP2 RP2PinMinusDiracEta.rp2_pinMinus_order_8_lower_bound.2
  obtain ⟨φ3, hφ3⟩ := exists_zmod_char 8 SmithCascadePin.etaSpinRP3 SmithCascadePin.rp3_spin_order_8_lower_bound.2
  obtain ⟨φ16, hφ16⟩ := exists_zmod_char 16 RP2PinMinusDiracEta.etaPinMinusRP2 ((RP2PinMinusDiracEta.rp2_pinMinus_z8_anomaly_iff 16).mpr (by decide))
  exact ⟨⟨φ2, by rw [Nat.card_zmod, pinMinus_ext_stems.2.2.2.2.2.2.2.2.2.1]; norm_num, hφ2⟩,
    ⟨φ3, by rw [Nat.card_zmod, spinBZ2_ext_stems.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num, hφ3⟩, ⟨φ16, hφ16, by rw [Nat.card_zmod]; decide⟩⟩

/-- Sanity check on low-degree `pinMinusMod` Steenrod action (`Sq¹` and `Sq²` on degrees `0..3`). -/
example : pinMinusMod.actSq1 0 (1 : ZMod 2) = (1 : ZMod 2) ∧ pinMinusMod.actSq1 1 (1 : ZMod 2) = (0 : ZMod 2) ∧
    pinMinusMod.actSq2 0 (1 : ZMod 2) = (0 : ZMod 2) ∧ pinMinusMod.actSq2 1 (1 : ZMod 2) = (1 : ZMod 2) ∧
    pinMinusMod.actSq2 2 (1 : ZMod 2) = (1 : ZMod 2) ∧ pinMinusMod.actSq2 3 (1 : ZMod 2) = (0 : ZMod 2) := by
  change ((0 + 1 : ℕ) : ZMod 2) * 1 = 1 ∧ ((1 + 1 : ℕ) : ZMod 2) * 1 = 0 ∧ ((Nat.choose 1 2 : ℕ) : ZMod 2) * 1 = 0 ∧
    ((Nat.choose 2 2 : ℕ) : ZMod 2) * 1 = 1 ∧ ((Nat.choose 3 2 : ℕ) : ZMod 2) * 1 = 1 ∧ ((Nat.choose 4 2 : ℕ) : ZMod 2) * 1 = 0; decide

end EverythingIsALie.Topology.AdamsExtPinMinus
