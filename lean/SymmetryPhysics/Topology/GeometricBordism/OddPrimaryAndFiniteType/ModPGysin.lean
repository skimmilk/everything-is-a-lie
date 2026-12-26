/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPBockstein
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomSpaceAndFiniteness

/-!
# Mod-`p` Thom Isomorphism and Gysin Long Exact Sequence

1. **Mod-`p` relative cup and Thom isomorphism (`modPCupRelRight`, `bocksteinRel_cupRelRight`,
   `modPThomCupEquiv`, `modPThomSpaceIso`, `reduceModP_intThomSpaceIso`,
   `modPThomSpace_lt_subsingleton`).**
2. **Mod-`p` Gysin long exact sequence (`modPGysinPullback`, `modPGysinCup`, `modPGysinPush`,
   `modPGysin_exact_at_base/sphere/cup`, `modPGysinPullback_injective_of_lt`,
   `modPGysinPullback_bijective_of_lt_pred`, `modPGysinCup_eq_zero_of_odd`).**
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 3. Mod-`p` Relative Cup Product, Thom Isomorphism, and Thom Space Isomorphism -/

section ModPThom

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Degree cast equivalence on `ModPRelCohomology`. -/
def modPRelCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    ModPRelCohomology p S A m ≃ₗ[ZMod p] ModPRelCohomology p S A n := by
  subst h; exact LinearEquiv.refl (ZMod p) _

private lemma modPCochainCup_rel {S : SSet.{0}} {A : S.Subcomplex} {a b : ℕ}
    (α : ModPCochain p S a) {β : ModPCochain p S b} (hβ : β ∈ modPRelCochains p S A b) :
    modPCochainCup p S α β ∈ modPRelCochains p S A (a + b) :=
  (modPRelCochains_mem_iff p S A _).mpr fun σ hσ => by
    change α _ * β (S.map (backFace _ _).op σ) = 0
    rw [(modPRelCochains_mem_iff p S A _).mp hβ _ (A.map _ hσ), mul_zero]

private lemma modPCupRelRight_cocycles_mem (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ}
    (α : modPCocycles p S m) (β : modPRelCocycles p S A n) :
    modPCochainCup p S α.1 β.1 ∈ modPRelCocycles p S A (m + n) :=
  ⟨modPCochainCup_rel p α.1 β.2.1, by
    change modPCoboundary p S (m + n) (modPCochainCup p S α.1 β.1) = 0
    rw [modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1 = 0 from α.2,
      show modPCoboundary p S n β.1 = 0 from β.2.2, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]⟩

/-- Mod-`p` relative cup product `H^m(S; 𝔽_p) × H^n(S, A; 𝔽_p) → H^{m+n}(S, A; 𝔽_p)`. -/
def modPCupRelRight (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} :
    ModPCohomology p S m →ₗ[ZMod p] ModPRelCohomology p S A n →ₗ[ZMod p] ModPRelCohomology p S A (m + n) :=
  Submodule.liftQ _
    { toFun := fun α => Submodule.liftQ _
        { toFun := fun β => modPRelCohomologyMk p S A (m + n) ⟨modPCochainCup p S α.1 β.1, modPCupRelRight_cocycles_mem p S A α β⟩
          map_add' := fun _ _ => congrArg (modPRelCohomologyMk p S A (m + n)) (Subtype.ext (by simp [map_add]))
          map_smul' := fun _ _ => congrArg (modPRelCohomologyMk p S A (m + n)) (Subtype.ext (by simp [map_smul])) }
        (by cases n with
          | zero => simp [modPRelCoboundaries]
          | succ n' =>
            rintro _ ⟨η, rfl⟩
            refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨(-1 : ZMod p) ^ m • modPCochainCup p S α.1 η.1,
              Submodule.smul_mem _ _ (modPCochainCup_rel p α.1 η.2)⟩, Subtype.ext ?_⟩
            change modPCoboundary p S (m + n') ((-1 : ZMod p) ^ m • modPCochainCup p S α.1 η.1) = _
            rw [map_smul, modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1 = 0 from α.2,
              map_zero, LinearMap.zero_apply, map_zero, zero_add, smul_smul, ← pow_add, ← two_mul,
              pow_mul, neg_one_sq, one_pow, one_smul]; rfl)
      map_add' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (modPRelCohomologyMk p S A (m + n)) (Subtype.ext (by simp [map_add]))
      map_smul' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (modPRelCohomologyMk p S A (m + n)) (Subtype.ext (by simp [map_smul])) }
    (by cases m with
      | zero => simp [modPCoboundaries]
      | succ m' =>
        rintro _ ⟨ξ, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => Quotient.inductionOn' y fun β => ?_
        have hEq : (m' + 1) + n = (m' + n) + 1 := Nat.add_right_comm m' 1 n
        apply (modPRelCohomologyCast p S A hEq).injective
        change modPRelCohomologyCast p S A hEq (modPRelCohomologyMk p S A (m' + 1 + n) ⟨modPCochainCup p S (modPCoboundary p S m' ξ) β.1, _⟩) =
          modPRelCohomologyCast p S A hEq 0
        rw [map_zero]
        have hmk : ∀ {a b : ℕ} (h : a = b) (u : modPRelCocycles p S A a) (v : modPRelCocycles p S A b),
            modPCochainCast p S h u.1 = v.1 →
            modPRelCohomologyCast p S A h (modPRelCohomologyMk p S A a u) = modPRelCohomologyMk p S A b v := by
          rintro _ _ rfl _ _ huv; exact congrArg (modPRelCohomologyMk p S A _) (Subtype.ext (by
            simpa [modPCochainCast, simplexCast_refl, op_id, S.map_id] using huv))
        have hleib := modPCoboundary_modPCochainCup p S ξ β.1
        rw [show modPCoboundary p S n β.1 = 0 from β.2.2, map_zero, smul_zero, add_zero] at hleib
        rw [hmk hEq _ ⟨modPCoboundary p S (m' + n) (modPCochainCup p S ξ β.1),
          modPCoboundary_mem_relCochains p S A (modPCochainCup_rel p ξ β.2.1), modPCoboundary_modPCoboundary p S _ _⟩ hleib.symm]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨modPCochainCup p S ξ β.1, modPCochainCup_rel p ξ β.2.1⟩, rfl⟩)

lemma reduceModPRel_cupRelRight (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ}
    (x : IntCohomology S m) (y : IntRelCohomology S A n) :
    reduceModPRel p S A (m + n) (intCupRelRight S A x y) =
      modPCupRelRight p S A (reduceModP p S m x) (reduceModPRel p S A n y) :=
  Quotient.inductionOn₂' x y fun α β => by
    change reduceModPRel p S A (m + n) (intCupRelRight S A (intCohomologyMk S m α) (intRelCohomologyMk S A n β)) =
      modPRelCohomologyMk p S A (m + n) _
    rw [intCupRelRight_mk]
    exact congrArg (modPRelCohomologyMk p S A (m + n)) (Subtype.ext (funext fun σ => Int.cast_mul _ _))

lemma bocksteinRel_cupRelRight (S : SSet.{0}) (A : S.Subcomplex) {m r : ℕ}
    (x : ModPCohomology p S m) (u : IntRelCohomology S A r) :
    bocksteinRel p S A (m + r) (modPCupRelRight p S A x (reduceModPRel p S A r u)) =
      intRelCohomologyCast S A (Nat.add_right_comm m 1 r)
        (intCupRelRight S A (intRelCohomologyBotEquiv S (m + 1) (bocksteinRel p S ⊥ m ((modPRelCohomologyBotEquiv p S m).symm x))) u) := by
  refine Quotient.inductionOn₂' x u fun α γ => ?_
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  let Lα : IntCochain S m := fun σ => (ZMod.val (α.1 σ) : ℤ)
  let Lcup : IntCochain S (m + r) := fun σ => (ZMod.val (modPCochainCup p S α.1 (reduceModPCochain p S r γ.1) σ) : ℤ)
  have hcast : ∀ {a b : ℕ} (h : a = b) (u : intRelCocycles S A a) (v : intRelCocycles S A b),
      intCochainCast S h u.1 = v.1 →
      intRelCohomologyCast S A h (intRelCohomologyMk S A a u) = intRelCohomologyMk S A b v := by
    rintro _ _ rfl _ _ huv; exact congrArg (intRelCohomologyMk S A _) (Subtype.ext (by
      simpa [intCochainCast, simplexCast_refl, op_id, S.map_id] using huv))
  let δα_div : IntCochain S (m + 1) := fun σ => intCoboundary S m Lα σ / (p : ℤ)
  have hδα_mul : (p : ℤ) • δα_div = intCoboundary S m Lα := funext fun σ =>
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
      have h1 := congrFun (reduceModPCochain_coboundary p S m Lα) σ
      have hL : reduceModPCochain p S m Lα = α.1 := funext fun τ => by
        change ((ZMod.val (α.1 τ) : ℤ) : ZMod p) = α.1 τ; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hL, show modPCoboundary p S m α.1 = 0 from α.2] at h1; exact h1))
  have hprod_coc : intCochainCast S (Nat.add_right_comm m 1 r) (intCochainCup S δα_div γ.1) ∈ intRelCocycles S A (m + r + 1) := by
    have hmem : intCochainCup S δα_div γ.1 ∈ intRelCocycles S A (m + 1 + r) :=
      ⟨(intRelCochains_mem_iff S A _).mpr fun σ hσ => by
          change _ * γ.1 (S.map (backFace _ _).op σ) = 0; rw [(intRelCochains_mem_iff S A _).mp γ.2.1 _ (A.map _ hσ), mul_zero],
       by change intCoboundary S _ (intCochainCup S δα_div γ.1) = 0
          rw [intCoboundary_intCochainCup, show intCoboundary S r γ.1 = 0 from γ.2.2, map_zero, smul_zero, add_zero]
          have hd0 : intCoboundary S (m + 1) δα_div = 0 := funext fun τ => (mul_eq_zero.mp (congrFun (by
            rw [← map_zsmul, hδα_mul, intCoboundary_intCoboundary] : (p : ℤ) • intCoboundary S (m + 1) δα_div = 0) τ)).resolve_left hp_ne
          rw [hd0, map_zero, LinearMap.zero_apply, map_zero]⟩
    refine ⟨(intRelCochains_mem_iff S A _).mpr fun σ hσ => (intRelCochains_mem_iff S A _).mp hmem.1 _ (A.map _ hσ), ?_⟩
    change intCoboundary S (m + r + 1) _ = 0; funext τ
    have hcb : intCoboundary S (m + r) (intCochainCup S Lα γ.1) = (p : ℤ) • intCochainCast S (Nat.add_right_comm m 1 r) (intCochainCup S δα_div γ.1) := by
      rw [intCoboundary_intCochainCup, show intCoboundary S r γ.1 = 0 from γ.2.2, map_zero, smul_zero, add_zero, ← hδα_mul, map_zsmul, LinearMap.smul_apply, map_zsmul]
    exact (mul_eq_zero.mp (congrFun (by rw [← map_zsmul, ← hcb, intCoboundary_intCoboundary] : (p : ℤ) • intCoboundary S (m + r + 1) _ = 0) τ)).resolve_left hp_ne
  have hRHS : intCupRelRight S A (intRelCohomologyBotEquiv S (m + 1) (bocksteinRel p S ⊥ m ((modPRelCohomologyBotEquiv p S m).symm (modPCohomologyMk p S m α))))
      (intRelCohomologyMk S A r γ) = intRelCohomologyMk S A (m + 1 + r) ⟨intCochainCup S δα_div γ.1, _⟩ := intCupRelRight_mk S A _ γ
  change intRelCohomologyMk S A (m + r + 1) _ = intRelCohomologyCast S A (Nat.add_right_comm m 1 r)
    (intCupRelRight S A (intRelCohomologyBotEquiv S (m + 1) (bocksteinRel p S ⊥ m ((modPRelCohomologyBotEquiv p S m).symm (modPCohomologyMk p S m α)))) (intRelCohomologyMk S A r γ))
  rw [hRHS, hcast (Nat.add_right_comm m 1 r) _ ⟨_, hprod_coc⟩ rfl, ← sub_eq_zero, ← map_sub]
  let d : IntCochain S (m + r) := Lcup - intCochainCup S Lα γ.1
  have hdvd : ∀ σ, (p : ℤ) ∣ d σ := fun σ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    dsimp only [d, Pi.sub_apply, Lcup, Lα]; rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    change modPCochainCup p S α.1 (reduceModPCochain p S r γ.1) σ - ((ZMod.val (α.1 _) : ℤ) * γ.1 _ : ℤ) = 0
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; simp [modPCochainCup, reduceModPCochain])
  let q : IntCochain S (m + r) := fun σ => d σ / (p : ℤ)
  have hpq : (p : ℤ) • q = d := funext fun σ => Int.mul_ediv_cancel' (hdvd σ)
  have hq_rel : q ∈ intRelCochains S A (m + r) := (intRelCochains_mem_iff S A q).mpr fun σ hσ => by
    have h0 : d σ = 0 := by
      have hg0 := (intRelCochains_mem_iff S A γ.1).mp γ.2.1 _ (A.map (backFace m r).op hσ)
      dsimp only [d, Pi.sub_apply, Lcup]; change (ZMod.val (α.1 _ * (γ.1 _ : ZMod p)) : ℤ) - Lα _ * γ.1 _ = 0
      rw [hg0, Int.cast_zero, mul_zero, ZMod.val_zero, mul_zero]; rfl
    exact (mul_eq_zero.mp ((congrFun hpq σ).trans h0)).resolve_left hp_ne
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨q, hq_rel⟩, Subtype.ext (funext fun τ => mul_left_cancel₀ hp_ne ?_)⟩
  have hL : (p : ℤ) * intCoboundary S (m + r) q τ = intCoboundary S (m + r) d τ := by rw [← hpq, map_zsmul]; rfl
  have hcb : intCoboundary S (m + r) (intCochainCup S Lα γ.1) = (p : ℤ) • intCochainCast S (Nat.add_right_comm m 1 r) (intCochainCup S δα_div γ.1) := by
    rw [intCoboundary_intCochainCup, show intCoboundary S r γ.1 = 0 from γ.2.2, map_zero, smul_zero, add_zero, ← hδα_mul, map_zsmul, LinearMap.smul_apply, map_zsmul]
  have hdivL : (p : ℤ) * (intCoboundary S (m + r) Lcup τ / (p : ℤ)) = intCoboundary S (m + r) Lcup τ :=
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
      have h1 := congrFun (reduceModPCochain_coboundary p S (m + r) Lcup) τ
      have hLu : reduceModPCochain p S (m + r) Lcup = modPCochainCup p S α.1 (reduceModPCochain p S r γ.1) :=
        funext fun σ => by change ((ZMod.val _ : ℤ) : ZMod p) = _; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hLu, modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1 = 0 from α.2,
        ← reduceModPCochain_coboundary, show intCoboundary S r γ.1 = 0 from γ.2.2,
        map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero] at h1; exact h1))
  change (p : ℤ) * intCoboundary S (m + r) q τ = (p : ℤ) * (intCoboundary S (m + r) Lcup τ / (p : ℤ) - intCochainCast S (Nat.add_right_comm m 1 r) (intCochainCup S δα_div γ.1) τ)
  rw [hL, mul_sub, hdivL]; change intCoboundary S (m + r) (Lcup - intCochainCup S Lα γ.1) τ = _
  rw [map_sub, hcb]; rfl

private theorem modP_bijective_of_cup_int {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (A : S₁.Subcomplex) {r : ℕ}
    (u : IntRelCohomology S₁ A r) (m : ℕ)
    (hZ0 : Function.Bijective fun x : IntCohomology S₂ m => intCupRelRight S₁ A (intCohomologyMap f m x) u)
    (hZ1 : Function.Bijective fun x : IntCohomology S₂ (m + 1) => intCupRelRight S₁ A (intCohomologyMap f (m + 1) x) u) :
    Function.Bijective fun x : ModPCohomology p S₂ m => modPCupRelRight p S₁ A (modPCohomologyMap p f m x) (reduceModPRel p S₁ A r u) := by
  let gZ (k : ℕ) : IntCohomology S₂ k →ₗ[ℤ] IntRelCohomology S₁ A (k + r) :=
    { toFun := fun x => intCupRelRight S₁ A (intCohomologyMap f k x) u
      map_add' := fun _ _ => by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by rw [map_smul, map_smul]; rfl }
  let gp (k : ℕ) : ModPCohomology p S₂ k →ₗ[ZMod p] ModPRelCohomology p S₁ A (k + r) :=
    { toFun := fun x => modPCupRelRight p S₁ A (modPCohomologyMap p f k x) (reduceModPRel p S₁ A r u)
      map_add' := fun _ _ => by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by rw [map_smul, map_smul]; rfl }
  let β2 (k : ℕ) : ModPCohomology p S₂ k →ₗ[ℤ] IntCohomology S₂ (k + 1) :=
    (intRelCohomologyBotEquiv S₂ (k + 1)).toLinearMap.comp
      ((bocksteinRel p S₂ ⊥ k).comp ((modPRelCohomologyBotEquiv p S₂ k).symm.toLinearMap.restrictScalars ℤ))
  have hred : ∀ k x, reduceModPRel p S₁ A (k + r) (gZ k x) = gp k (reduceModP p S₂ k x) := fun k x => by
    change reduceModPRel p S₁ A (k + r) (intCupRelRight S₁ A (intCohomologyMap f k x) u) = _
    rw [reduceModPRel_cupRelRight, reduceModP_natural]; rfl
  have hβ_comm : ∀ k x, bocksteinRel p S₁ A (k + r) (gp k x) = intRelCohomologyCast S₁ A (Nat.add_right_comm k 1 r) (gZ (k + 1) (β2 k x)) := fun k x => by
    change bocksteinRel p S₁ A (k + r) (modPCupRelRight p S₁ A (modPCohomologyMap p f k x) (reduceModPRel p S₁ A r u)) = _
    rw [bocksteinRel_cupRelRight]; congr 1; change intCupRelRight S₁ A _ u = intCupRelRight S₁ A (intCohomologyMap f (k + 1) (β2 k x)) u
    congr 1; congr 1; apply (intRelCohomologyBotEquiv S₁ (k + 1)).symm.injective; rw [LinearEquiv.symm_apply_apply]
    have hnat : intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) (k + 1) (bocksteinRel p S₂ ⊥ k ((modPRelCohomologyBotEquiv p S₂ k).symm x)) =
        bocksteinRel p S₁ ⊥ k ((modPRelCohomologyBotEquiv p S₁ k).symm (modPCohomologyMap p f k x)) :=
      (bocksteinRel_natural p f (fun _ _ h => h) k _).trans (congrArg (bocksteinRel p S₁ ⊥ k) (Quotient.inductionOn' x fun _ => rfl))
    rw [← hnat]
    change intRelCohomologyMap f (A₁ := ⊥) (A₂ := ⊥) (fun _ _ h => h) (k + 1) (bocksteinRel p S₂ ⊥ k ((modPRelCohomologyBotEquiv p S₂ k).symm x)) =
      (intRelCohomologyBotEquiv S₁ (k + 1)).symm (intCohomologyMap f (k + 1) (intRelCohomologyBotEquiv S₂ (k + 1) (bocksteinRel p S₂ ⊥ k ((modPRelCohomologyBotEquiv p S₂ k).symm x))))
    generalize bocksteinRel p S₂ ⊥ k ((modPRelCohomologyBotEquiv p S₂ k).symm x) = w
    exact Quotient.inductionOn' w fun _ => rfl
  have hZ0' : Function.Bijective (gZ m) := hZ0
  have hZ1' : Function.Bijective (gZ (m + 1)) := hZ1
  have hex_modP : ∀ x : ModPCohomology p S₂ m, β2 m x = 0 → ∃ v : IntCohomology S₂ m, reduceModP p S₂ m v = x := fun x hx => by
    have h0 : (modPRelCohomologyBotEquiv p S₂ m).symm x ∈ LinearMap.ker (bocksteinRel p S₂ ⊥ m) :=
      (intRelCohomologyBotEquiv S₂ (m + 1)).injective (hx.trans (map_zero _).symm)
    rw [reduceModPRel_exact_at_modP] at h0; rcases h0 with ⟨w, hw⟩
    refine ⟨intRelCohomologyBotEquiv S₂ m w, (modPRelCohomologyBotEquiv p S₂ m).symm.injective ?_⟩
    rw [← hw]; exact Quotient.inductionOn' w fun _ => rfl
  have hex_bock : ∀ z : IntCohomology S₂ (m + 1), (p : ℤ) • z = 0 → ∃ x : ModPCohomology p S₂ m, β2 m x = z := fun z hz => by
    have h0 : (intRelCohomologyBotEquiv S₂ (m + 1)).symm z ∈ LinearMap.ker ((p : ℤ) • (LinearMap.id : IntRelCohomology S₂ ⊥ (m + 1) →ₗ[ℤ] _)) := by
      change (p : ℤ) • (intRelCohomologyBotEquiv S₂ (m + 1)).symm z = 0; rw [← map_zsmul, hz, map_zero]
    rw [reduceModPRel_exact_at_bockstein] at h0; rcases h0 with ⟨u', hu'⟩
    exact ⟨modPRelCohomologyBotEquiv p S₂ m u', by change intRelCohomologyBotEquiv S₂ (m + 1) (bocksteinRel p S₂ ⊥ m ((modPRelCohomologyBotEquiv p S₂ m).symm _)) = z; rw [LinearEquiv.symm_apply_apply, hu', LinearEquiv.apply_symm_apply]⟩
  refine ⟨fun x₁ x₂ hx => sub_eq_zero.mp ?_, fun y => ?_⟩
  · set x := x₁ - x₂; change gp m x₁ = gp m x₂ at hx
    have hx0 : gp m x = 0 := by rw [map_sub, hx, sub_self]
    have hβ0 : β2 m x = 0 := hZ1'.1 ((intRelCohomologyCast S₁ A (Nat.add_right_comm m 1 r)).injective (by rw [← hβ_comm, hx0, map_zero, map_zero, map_zero]))
    obtain ⟨v, hv⟩ := hex_modP x hβ0
    have hgv0 : gZ m v ∈ LinearMap.ker (reduceModPRel p S₁ A (m + r)) := (hred m v).trans (hv.symm ▸ hx0)
    rw [reduceModPRel_exact_at_int] at hgv0; rcases hgv0 with ⟨w, hw⟩
    obtain ⟨w', rfl⟩ := hZ0'.2 w
    have hvw : v = (p : ℤ) • w' := hZ0'.1 (by rw [map_zsmul]; exact hw.symm)
    rw [← hv, hvw, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul]
  · have hby_ker : (p : ℤ) • bocksteinRel p S₁ A (m + r) y = 0 := (reduceModPRel_exact_at_bockstein p S₁ A (m + r)).ge ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hZ1'.2 ((intRelCohomologyCast S₁ A (Nat.add_right_comm m 1 r)).symm (bocksteinRel p S₁ A (m + r) y))
    have hz_ker : (p : ℤ) • z = 0 := hZ1'.1 (by rw [map_zsmul, hz, ← map_zsmul, hby_ker, map_zero, map_zero])
    obtain ⟨x₁, hx₁⟩ := hex_bock z hz_ker
    have hdiff : y - gp m x₁ ∈ LinearMap.ker (bocksteinRel p S₁ A (m + r)) := by
      change bocksteinRel p S₁ A (m + r) (y - gp m x₁) = 0
      rw [map_sub, hβ_comm, hx₁, hz, LinearEquiv.apply_symm_apply, sub_self]
    rw [reduceModPRel_exact_at_modP] at hdiff; rcases hdiff with ⟨v, hv⟩
    obtain ⟨v', rfl⟩ := hZ0'.2 v
    refine ⟨x₁ + reduceModP p S₂ m v', ?_⟩
    change gp m (x₁ + reduceModP p S₂ m v') = y; rw [map_add, ← hred, hv, add_sub_cancel]

section ModPBundleThom

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]

/-- **Mod-`p` Thom Isomorphism:** `H^m(B; 𝔽_p) ≃ₗ[ZMod p] H^{m+r}(E, E \ 0; 𝔽_p)`. -/
def modPThomCupEquiv (O : OrientedVectorBundle r E) (m : ℕ) :
    ModPTopCohomology p B m ≃ₗ[ZMod p]
      ModPTopRelCohomology p (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) (m + r) :=
  LinearEquiv.ofBijective
    { toFun := fun x => modPCupRelRight p _ _ (modPTopCohomologyMap p ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩ m x)
        (reduceModPRel p _ _ r (intThomClass O))
      map_add' := fun _ _ => by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun _ _ => by rw [map_smul, map_smul]; rfl }
    (modP_bijective_of_cup_int p (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩)
      (subspaceSubcomplex _ (nonzeroSet _ E)) (intThomClass O) m
      (intThomCupEquiv O m).bijective (intThomCupEquiv O (m + 1)).bijective)

lemma modPThom_relCohomology_lt_subsingleton (O : OrientedVectorBundle r E) {k : ℕ} (hk : k < r) :
    Subsingleton (ModPTopRelCohomology p (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) k) := by
  refine modPRelCohomology_subsingleton_of_int p _ _ k (intThom_relCohomology_lt_subsingleton O hk) fun y hy => ?_
  by_cases hk1 : k + 1 < r
  · exact (intThom_relCohomology_lt_subsingleton O hk1).elim y 0
  · have hkr : k + 1 = r := by omega
    subst hkr
    have e0 : IntTopCohomology B 0 ≃ₗ[ℤ] IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) E) (nonzeroSet _ E) (k + 1) :=
      (intThomCupEquiv O 0).trans (intRelCohomologyCast _ _ (zero_add (k + 1)))
    exact e0.symm.injective ((intCohomology_zero_torsion_free _ (p : ℤ) (Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
      (e0.symm y) (by rw [← map_zsmul, hy, map_zero])).trans (map_zero _).symm)

def modPDiskBundleRelEquiv (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) (m : ℕ) :
    ModPTopRelCohomology p (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) m ≃ₗ[ZMod p]
      ModPTopRelCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskNonzeroSet _ E) m :=
  LinearEquiv.ofBijective (modPTopRelCohomologyMap p (A := diskNonzeroSet _ E) (B := nonzeroSet _ E)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m)
    (modPRelCohomologyMap_bijective_of_int p _ _ m (intDiskBundleRelEquiv E hnorm m).bijective (intDiskBundleRelEquiv E hnorm (m + 1)).bijective)

def modPDiskSphereRelEquiv (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) (m : ℕ) :
    ModPTopRelCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskNonzeroSet _ E) m ≃ₗ[ZMod p]
      ModPTopRelCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet _ E) m :=
  LinearEquiv.ofBijective (modPTopRelCohomologyMap p (A := diskSphereSet _ E) (B := diskNonzeroSet _ E) (ContinuousMap.id _) (fun q hq hv => by
        change ‖q.1.2‖ = 1 at hq; change q.1.2 = 0 at hv; rw [hv, norm_zero] at hq; exact zero_ne_one hq) m)
    (modPRelCohomologyMap_bijective_of_int p _ _ m (intDiskSphereRelEquiv E hnorm m).bijective (intDiskSphereRelEquiv E hnorm (m + 1)).bijective)

def modPDiskSphereThomEquiv (O : OrientedVectorBundle r E) (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) (k : ℕ) :
    ModPTopCohomology p B k ≃ₗ[ZMod p] ModPTopRelCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet _ E) (k + r) :=
  (modPThomCupEquiv p E O k).trans ((modPDiskBundleRelEquiv p E hnorm (k + r)).trans (modPDiskSphereRelEquiv p E hnorm (k + r)))

def modPThomQuotRelEquiv (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) (m : ℕ) :
    ModPTopRelCohomology p (ThomSpace (EuclideanSpace ℝ (Fin r)) E) {thomBasepoint _ E} m ≃ₗ[ZMod p]
      ModPTopRelCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet _ E) m :=
  LinearEquiv.ofBijective (modPTopRelCohomologyMap p ⟨thomMk, continuous_thomMk⟩ (fun q hq => thomMk_eq_basepoint_of_norm_eq_one q hq) m)
    (modPRelCohomologyMap_bijective_of_int p _ _ m (intThomQuotRelEquiv E hnorm m).bijective (intThomQuotRelEquiv E hnorm (m + 1)).bijective)

def modPThomSpaceAbsEquiv {m : ℕ} (hm : 1 ≤ m) :
    ModPTopRelCohomology p (ThomSpace (EuclideanSpace ℝ (Fin r)) E) {thomBasepoint _ E} m ≃ₗ[ZMod p]
      ModPTopCohomology p (ThomSpace (EuclideanSpace ℝ (Fin r)) E) m := by
  let A := subspaceSubcomplex (ThomSpace (EuclideanSpace ℝ (Fin r)) E) {thomBasepoint _ E}
  let ePt : (A : SSet.{0}) ≅ topSSet PUnit.{1} :=
    { hom := { app := fun k => TypeCat.ofHom fun _ => ((TopCat.of PUnit.{1}).toSSetObjEquiv k).symm ⟨fun _ => PUnit.unit, continuous_const⟩
               naturality := fun _ _ _ => by ext _; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective; ext _ }
      inv := { app := fun k => TypeCat.ofHom fun _ => ⟨((TopCat.of _).toSSetObjEquiv k).symm ⟨fun _ => thomBasepoint _ E, continuous_const⟩, by rintro _ ⟨t, rfl⟩; rfl⟩
               naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext k σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun t => (σ.2 ⟨t, rfl⟩).symm
      inv_hom_id := by ext k τ; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv k).injective; ext _ }
  have hSubA : ∀ n, 0 < n → Subsingleton (ModPCohomology p (A : SSet.{0}) n) := fun n hn => by
    have hbij : Function.Bijective (modPCohomologyMap p ePt.hom n) := Function.bijective_iff_has_inverse.mpr ⟨modPCohomologyMap p ePt.inv n,
      fun x => Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ n) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)))),
      fun y => Quotient.inductionOn' y fun α => congrArg (modPCohomologyMk p _ n) (Subtype.ext (funext fun σ => congrArg α.1 (Subtype.ext (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => (σ.2 ⟨t, rfl⟩).symm)))))⟩
    have := modPCohomology_subsingleton_of_int p (topSSet PUnit.{1}) n (intPUnitCohomology_pos_subsingleton n hn) (fun y _ => (intPUnitCohomology_pos_subsingleton (n + 1) (by omega)).elim y 0)
    exact (Equiv.ofBijective _ hbij).subsingleton_congr.mp inferInstance
  have hSurj0 : Function.Surjective (modPCohomologyMap p A.ι 0) := fun z => Quotient.inductionOn' z fun α => by
    let c : ZMod p := α.1 ((ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩))
    have hc : (fun _ => c : ModPCochain p (topSSet (ThomSpace (EuclideanSpace ℝ (Fin r)) E)) 0) ∈ modPCocycles p _ 0 := by
      change modPCoboundary p _ 0 (fun _ => c) = 0; funext _; simp [modPCoboundary, Fin.sum_univ_two]
    refine ⟨modPCohomologyMk p _ 0 ⟨fun _ => c, hc⟩, congrArg (modPCohomologyMk p _ 0) (Subtype.ext (funext fun σ => ?_))⟩
    have hσ : σ = (ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩) :=
      Subtype.ext (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun t => σ.2 ⟨t, rfl⟩))
    change c = α.1 σ; rw [hσ]
  refine LinearEquiv.ofBijective (modPRelToAbs p (topSSet (ThomSpace (EuclideanSpace ℝ (Fin r)) E)) A m) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases ((modPPairLES_exact_rel p _ A m').symm ▸ hu : u ∈ LinearMap.range (modPCoboundaryConnect p _ A m')) with ⟨v, rfl⟩
    cases m' with
    | zero => obtain ⟨w, rfl⟩ := hSurj0 v; exact LinearMap.mem_ker.mp ((modPPairLES_exact_sub p _ A 0).symm ▸ ⟨w, rfl⟩)
    | succ k' => have := hSubA (k' + 1) (by omega); rw [Subsingleton.elim v 0, map_zero]
  · intro y; have := hSubA m (by omega); have hmem : y ∈ LinearMap.ker (modPCohomologyMap p A.ι m) := Subsingleton.elim _ 0
    rw [modPPairLES_exact_abs] at hmem; exact hmem

/-- **Mod-`p` Thom Space Isomorphism:** `H^k(B; 𝔽_p) ≃ₗ[ZMod p] H^{k+r}(Th(E); 𝔽_p)` (`k + r ≥ 1`). -/
def modPThomSpaceIso (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) {k : ℕ} (hkr : 1 ≤ k + r) :
    ModPTopCohomology p B k ≃ₗ[ZMod p] ModPTopCohomology p (ThomSpace (EuclideanSpace ℝ (Fin r)) E) (k + r) :=
  (modPDiskSphereThomEquiv p E O hnorm k).trans ((modPThomQuotRelEquiv p E hnorm (k + r)).symm.trans (modPThomSpaceAbsEquiv p E hkr))

/-- Mod-`p` Thom space isomorphism commutes with `reduceModP`. -/
lemma reduceModP_intThomSpaceIso (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) {k : ℕ} (hkr : 1 ≤ k + r)
    (x : IntTopCohomology B k) :
    reduceModP p _ (k + r) (intThomSpaceIso E O hnorm hkr x) =
      modPThomSpaceIso p E O hnorm hkr (reduceModP p _ k x) := by
  have hrel1 : reduceModPRel p _ _ (k + r) (intDiskSphereThomEquiv r E O hnorm k x) =
      modPDiskSphereThomEquiv p E O hnorm k (reduceModP p _ k x) := by
    have hsp : Set.MapsTo (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin r)) E)) (diskSphereSet _ E) (diskNonzeroSet _ E) :=
      fun q hq hv => by change ‖q.1.2‖ = 1 at hq; change q.1.2 = 0 at hv; rw [hv, norm_zero] at hq; exact zero_ne_one hq
    have h1 : ∀ m (σ : (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).obj m), σ ∈ (subspaceSubcomplex _ (diskSphereSet _ E)).obj m →
        (topSSetMap (ContinuousMap.id _)).app m σ ∈ (subspaceSubcomplex _ (diskNonzeroSet _ E)).obj m := fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hsp (hσ ⟨t, rfl⟩)
    have h2 : ∀ m (σ : (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).obj m), σ ∈ (subspaceSubcomplex _ (diskNonzeroSet _ E)).obj m →
        (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ ∈ (subspaceSubcomplex _ (nonzeroSet _ E)).obj m := fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩
    change reduceModPRel p _ _ (k + r) (intRelCohomologyMap (topSSetMap (ContinuousMap.id _)) h1 (k + r)
      (intRelCohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) h2 (k + r)
        (intCupRelRight _ _ (intCohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) k x) (intThomClass O)))) = _
    rw [reduceModPRel_natural, reduceModPRel_natural, reduceModPRel_cupRelRight, reduceModP_natural]; rfl
  have hrel2 : reduceModPRel p _ _ (k + r) ((intThomQuotRelEquiv E hnorm (k + r)).symm (intDiskSphereThomEquiv r E O hnorm k x)) =
      (modPThomQuotRelEquiv p E hnorm (k + r)).symm (modPDiskSphereThomEquiv p E O hnorm k (reduceModP p _ k x)) := by
    apply (modPThomQuotRelEquiv p E hnorm (k + r)).injective
    rw [LinearEquiv.apply_symm_apply, ← hrel1]
    have hq : ∀ m (σ : (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).obj m),
        σ ∈ (subspaceSubcomplex _ (diskSphereSet _ E)).obj m →
        (topSSetMap ⟨thomMk, continuous_thomMk⟩).app m σ ∈ (subspaceSubcomplex _ {thomBasepoint _ E}).obj m :=
      fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact thomMk_eq_basepoint_of_norm_eq_one _ (hσ ⟨t, rfl⟩)
    change modPRelCohomologyMap p (topSSetMap ⟨thomMk, continuous_thomMk⟩) hq (k + r)
      (reduceModPRel p _ _ (k + r) ((intThomQuotRelEquiv E hnorm (k + r)).symm (intDiskSphereThomEquiv r E O hnorm k x))) = _
    rw [← reduceModPRel_natural]
    exact congrArg (reduceModPRel p _ _ (k + r)) ((intThomQuotRelEquiv E hnorm (k + r)).apply_symm_apply _)
  change reduceModP p _ (k + r) (intRelToAbs _ _ (k + r) ((intThomQuotRelEquiv E hnorm (k + r)).symm (intDiskSphereThomEquiv r E O hnorm k x))) =
    modPRelToAbs p _ _ (k + r) ((modPThomQuotRelEquiv p E hnorm (k + r)).symm (modPDiskSphereThomEquiv p E O hnorm k (reduceModP p _ k x)))
  rw [← hrel2]; generalize (intThomQuotRelEquiv E hnorm (k + r)).symm (intDiskSphereThomEquiv r E O hnorm k x) = u
  exact Quotient.inductionOn' u fun _ => rfl

/-- `H^m(Th(E); 𝔽_p) = 0` for `1 ≤ m < r`. -/
theorem modPThomSpace_lt_subsingleton (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) {m : ℕ} (hm1 : 1 ≤ m) (hmr : m < r) :
    Subsingleton (ModPTopCohomology p (ThomSpace (EuclideanSpace ℝ (Fin r)) E) m) :=
  ((modPDiskBundleRelEquiv p E hnorm m).trans ((modPDiskSphereRelEquiv p E hnorm m).trans
    ((modPThomQuotRelEquiv p E hnorm m).symm.trans (modPThomSpaceAbsEquiv p E hm1)))).toEquiv.subsingleton_congr.mp
    (modPThom_relCohomology_lt_subsingleton p E O hmr)

end ModPBundleThom

end ModPThom

/-! ### 4. Mod-`p` Gysin Long Exact Sequence and Odd-Rank Euler Vanishing -/

section ModPGysinSeq

variable (p : ℕ) [Fact (Nat.Prime p)] {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]

def modPGysinPullback (m : ℕ) :
    ModPTopCohomology p B m →ₗ[ZMod p] ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m :=
  modPTopCohomologyMap p (sphereBundleProj r E) m

def modPGysinCup (O : OrientedVectorBundle r E) (m : ℕ) :
    ModPTopCohomology p B m →ₗ[ZMod p] ModPTopCohomology p B (m + r) where
  toFun x := modPCup p (topSSet B) x (reduceModP p (topSSet B) r (eulerClass O))
  map_add' _ _ := by rw [map_add, LinearMap.add_apply]
  map_smul' _ _ := by rw [map_smul]; rfl

omit [CompactSpace B] in
private lemma intDiskBundleProj_bijective (m : ℕ) : Function.Bijective (intTopCohomologyMap (diskBundleProj r E) m) := by
  let F := EuclideanSpace ℝ (Fin r)
  have hb : ∀ sd : unitInterval × DiskBundle F E, ‖(Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  let H : ContinuousMap.Homotopy (ContinuousMap.id (DiskBundle F E)) ((diskBundleZero r E).comp (diskBundleProj r E)) :=
    { toFun := fun sd => ⟨Bundle.TotalSpace.mk' F sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2), hb sd⟩
      continuous_toFun := (continuous_bundle_smul E (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hb
      map_zero_left := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp)))
      map_one_left := fun ⟨⟨b, v⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change (1 - (1 : ℝ)) • v = (0 : E b); rw [sub_self, zero_smul]))) }
  exact Function.bijective_iff_has_inverse.mpr ⟨intTopCohomologyMap (diskBundleZero r E) m,
    fun x => (intTopCohomologyMap_comp_eq_rg (h := ContinuousMap.id B) (fun _ => rfl) m x).trans (intTopCohomologyMap_id_rg (fun _ => rfl) m x),
    fun y => (intTopCohomologyMap_comp_eq_rg (h := (diskBundleZero r E).comp (diskBundleProj r E)) (fun _ => rfl) m y).trans
      ((LinearMap.congr_fun (intTopCohomologyMap_eq_of_homotopy H m).symm y).trans (intTopCohomologyMap_id_rg (fun _ => rfl) m y))⟩

omit [CompactSpace B] in
private def modPDiskBundleProjEquiv (m : ℕ) :
    ModPTopCohomology p B m ≃ₗ[ZMod p] ModPTopCohomology p (DiskBundle (EuclideanSpace ℝ (Fin r)) E) m :=
  LinearEquiv.ofBijective (modPTopCohomologyMap p (diskBundleProj r E) m)
    (modPCohomologyMap_bijective_of_int p _ m (intDiskBundleProj_bijective r E m) (intDiskBundleProj_bijective r E (m + 1)))

omit [CompactSpace B] in
private def modPSphereSubcomplexEquiv (m : ℕ) :
    ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin r)) E) m ≃ₗ[ZMod p]
      ModPCohomology p ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) m := by
  let eSph : ((subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet (EuclideanSpace ℝ (Fin r)) E) : _) : SSet.{0}) ≅
      topSSet (SphereBundle (EuclideanSpace ℝ (Fin r)) E) :=
    { hom := { app := fun k => TypeCat.ofHom fun σ => ((TopCat.of _).toSSetObjEquiv k).symm
                  ⟨fun t => ⟨(((TopCat.of _).toSSetObjEquiv k σ.1) t).1, σ.2 ⟨t, rfl⟩⟩, (continuous_subtype_val.comp ((TopCat.of _).toSSetObjEquiv k σ.1).continuous).subtype_mk _⟩
               naturality := fun _ _ _ => by ext σ; apply ((TopCat.of _).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      inv := { app := fun k => TypeCat.ofHom fun τ => ⟨(topSSetMap (sphereBundleIncl r E)).app k τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of _).toSSetObjEquiv k τ) t).2⟩
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
      hom_inv_id := by ext k σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun _ => rfl
      inv_hom_id := by ext k τ; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun _ => rfl }
  exact LinearEquiv.ofBijective (modPCohomologyMap p eSph.hom m)
    (Function.bijective_iff_has_inverse.mpr ⟨modPCohomologyMap p eSph.inv m,
      fun x => Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun σ => by have h := ConcreteCategory.congr_hom (NatTrans.congr_app eSph.inv_hom_id (op ⦋m⦌)) σ; exact congrArg α.1 h)),
      fun y => Quotient.inductionOn' y fun α => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun σ => by have h := ConcreteCategory.congr_hom (NatTrans.congr_app eSph.hom_inv_id (op ⦋m⦌)) σ; exact congrArg α.1 h))⟩)

omit [CompactSpace B] in
private lemma modPSphereSubcomplexEquiv_pullback (m : ℕ) (x : ModPTopCohomology p B m) :
    modPSphereSubcomplexEquiv p r E m (modPGysinPullback p r E m x) =
      modPCohomologyMap p (subspaceSubcomplex (DiskBundle (EuclideanSpace ℝ (Fin r)) E) (diskSphereSet _ E)).ι m
        (modPDiskBundleProjEquiv p r E m x) :=
  Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ m) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))

private lemma modPRelToAbs_diskSphereThomEquiv (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) (k : ℕ) (x : ModPTopCohomology p B k) :
    modPRelToAbs p (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)) (subspaceSubcomplex _ (diskSphereSet _ E)) (k + r)
        (modPDiskSphereThomEquiv p E O hnorm k x) = modPDiskBundleProjEquiv p r E (k + r) (modPGysinCup p r E O k x) := by
  have hleft : ∀ y : ModPTopCohomology p B (k + r),
      modPTopCohomologyMap p (diskBundleZero r E) (k + r) (modPDiskBundleProjEquiv p r E (k + r) y) = y := fun y =>
    Quotient.inductionOn' y fun α => congrArg (modPCohomologyMk p _ (k + r)) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  have hzero_inv : ∀ z, (modPDiskBundleProjEquiv p r E (k + r)).symm z = modPTopCohomologyMap p (diskBundleZero r E) (k + r) z :=
    fun z => (modPDiskBundleProjEquiv p r E (k + r)).injective (by
      rw [LinearEquiv.apply_symm_apply]; obtain ⟨y, rfl⟩ := (modPDiskBundleProjEquiv p r E (k + r)).surjective z
      exact congrArg (modPDiskBundleProjEquiv p r E (k + r)) (hleft y).symm)
  apply (modPDiskBundleProjEquiv p r E (k + r)).symm.injective; rw [LinearEquiv.symm_apply_apply]
  change (modPDiskBundleProjEquiv p r E (k + r)).symm (modPRelToAbs p _ _ (k + r) (modPDiskSphereThomEquiv p E O hnorm k x)) = _
  rw [hzero_inv]
  have hrelToAbs_cup : ∀ (S : SSet.{0}) (A : S.Subcomplex) {a b : ℕ} (u : ModPCohomology p S a) (v : ModPRelCohomology p S A b),
      modPRelToAbs p S A (a + b) (modPCupRelRight p S A u v) = modPCup p S u (modPRelToAbs p S A b v) := fun _ _ {_ _} u v => Quotient.inductionOn₂' u v fun _ _ => rfl
  have hrelToAbs_nat : ∀ {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
      (hf : ∀ m σ, σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (v : ModPRelCohomology p S₂ A₂ n),
      modPRelToAbs p S₁ A₁ n (modPRelCohomologyMap p f hf n v) = modPCohomologyMap p f n (modPRelToAbs p S₂ A₂ n v) := fun {_ _} _ {_ _} _ _ v => Quotient.inductionOn' v fun _ => rfl
  have hsp : Set.MapsTo (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin r)) E)) (diskSphereSet _ E) (diskNonzeroSet _ E) :=
    fun q hq hv => by change ‖q.1.2‖ = 1 at hq; change q.1.2 = 0 at hv; rw [hv, norm_zero] at hq; exact zero_ne_one hq
  have h1 : ∀ m (σ : (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).obj m), σ ∈ (subspaceSubcomplex _ (diskSphereSet _ E)).obj m → (topSSetMap (ContinuousMap.id _)).app m σ ∈ (subspaceSubcomplex _ (diskNonzeroSet _ E)).obj m := fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hsp (hσ ⟨t, rfl⟩)
  have h2 : ∀ m (σ : (topSSet (DiskBundle (EuclideanSpace ℝ (Fin r)) E)).obj m), σ ∈ (subspaceSubcomplex _ (diskNonzeroSet _ E)).obj m → (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ ∈ (subspaceSubcomplex _ (nonzeroSet _ E)).obj m := fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩
  change modPCohomologyMap p (topSSetMap (diskBundleZero r E)) (k + r) (modPRelToAbs p _ _ (k + r) (modPRelCohomologyMap p (topSSetMap (ContinuousMap.id _)) h1 (k + r) (modPRelCohomologyMap p (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) h2 (k + r) (modPCupRelRight p _ _ (modPTopCohomologyMap p ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩ k x) (reduceModPRel p _ _ r (intThomClass O)))))) = _
  rw [hrelToAbs_nat, hrelToAbs_nat, hrelToAbs_cup, modPCohomologyMap_cup, modPCohomologyMap_cup, modPCohomologyMap_cup]
  have hcomp_x : modPCohomologyMap p (topSSetMap (diskBundleZero r E)) k (modPCohomologyMap p (topSSetMap (ContinuousMap.id _)) k
      (modPCohomologyMap p (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) k (modPTopCohomologyMap p ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩ k x))) = x :=
    Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))))
  have hcomp_e : modPCohomologyMap p (topSSetMap (diskBundleZero r E)) r (modPCohomologyMap p (topSSetMap (ContinuousMap.id _)) r
      (modPCohomologyMap p (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r (modPRelToAbs p _ _ r (reduceModPRel p _ _ r (intThomClass O))))) = reduceModP p (topSSet B) r (eulerClass O) := by
    unfold eulerClass eulerClassGen intThomClass; generalize intThomClassGen O = U
    exact Quotient.inductionOn' U fun γ => congrArg (modPCohomologyMk p _ r) (Subtype.ext (funext fun _ => congrArg (fun z : ℤ => (z : ZMod p)) (congrArg γ.1 (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)))))
  change modPCup p _ _ _ = modPCup p _ x (reduceModP p (topSSet B) r (eulerClass O)); rw [hcomp_x, hcomp_e]

theorem modPGysinPullback_injective_of_lt (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) {m : ℕ} (hm : m < r) :
    Function.Injective (modPGysinPullback p r E m) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hmem : modPDiskBundleProjEquiv p r E m x ∈ LinearMap.ker (modPCohomologyMap p (subspaceSubcomplex _ (diskSphereSet _ E)).ι m) := by
    rw [LinearMap.mem_ker, ← modPSphereSubcomplexEquiv_pullback, hx, map_zero]
  rcases (modPPairLES_exact_abs p _ _ m ▸ hmem) with ⟨u, hu⟩
  have hsub : Subsingleton (ModPTopRelCohomology p (DiskBundle _ E) (diskSphereSet _ E) m) :=
    ((modPDiskBundleRelEquiv p E hnorm m).trans (modPDiskSphereRelEquiv p E hnorm m)).toEquiv.subsingleton_congr.mp
      (modPThom_relCohomology_lt_subsingleton p E O hm)
  rw [hsub.elim u 0, map_zero] at hu; exact (modPDiskBundleProjEquiv p r E m).injective (hu.symm.trans (map_zero _).symm)

theorem modPGysinPullback_bijective_of_lt_pred (O : OrientedVectorBundle r E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖q.2‖)) {m : ℕ} (hm : m + 1 < r) :
    Function.Bijective (modPGysinPullback p r E m) := by
  refine ⟨modPGysinPullback_injective_of_lt p r E O hnorm (Nat.lt_of_succ_lt hm), fun y => ?_⟩
  have hsub : Subsingleton (ModPTopRelCohomology p (DiskBundle _ E) (diskSphereSet _ E) (m + 1)) :=
    ((modPDiskBundleRelEquiv p E hnorm (m + 1)).trans (modPDiskSphereRelEquiv p E hnorm (m + 1))).toEquiv.subsingleton_congr.mp
      (modPThom_relCohomology_lt_subsingleton p E O hm)
  have hmem : modPSphereSubcomplexEquiv p r E m y ∈ LinearMap.ker (modPCoboundaryConnect p _ _ m) := hsub.elim _ 0
  rw [modPPairLES_exact_sub] at hmem; rcases hmem with ⟨z, hz⟩
  refine ⟨(modPDiskBundleProjEquiv p r E m).symm z, (modPSphereSubcomplexEquiv p r E m).injective ?_⟩
  rw [modPSphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]

theorem modPGysinCup_eq_zero_of_odd (hp2 : p ≠ 2) (hodd : Odd r) (O : OrientedVectorBundle r E) (m : ℕ) :
    modPGysinCup p r E O m = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have he0 : reduceModP p (topSSet B) r (eulerClass O) = 0 := by
    have h2 : (2 : ZMod p) • reduceModP p (topSSet B) r (eulerClass O) = 0 := by
      have := congrArg (reduceModP p (topSSet B) r) (two_smul_eulerClass_of_odd hodd O)
      rw [map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul (ZMod p)] at this; simpa using this
    exact (smul_eq_zero.mp h2).resolve_left h2ne
  exact LinearMap.ext fun x => by change modPCup p (topSSet B) x (reduceModP p (topSSet B) r (eulerClass O)) = 0; rw [he0, map_zero]

end ModPGysinSeq

section PositiveRankModPGysin

variable (p : ℕ) [Fact (Nat.Prime p)] {B : Type} [TopologicalSpace B] [CompactSpace B]
  (r' : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (r' + 1))) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r' + 1))) E]

def modPGysinPush (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖q.2‖)) (k : ℕ) :
    ModPTopCohomology p (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) E) (k + r') →ₗ[ZMod p] ModPTopCohomology p B k :=
  (modPDiskSphereThomEquiv p E O hnorm k).symm.toLinearMap.comp <|
    (modPCoboundaryConnect p (topSSet (DiskBundle _ E)) (subspaceSubcomplex _ (diskSphereSet _ E)) (k + r')).comp
      (modPSphereSubcomplexEquiv p (r' + 1) E (k + r')).toLinearMap

theorem modPGysin_exact_at_base (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖q.2‖)) (k : ℕ) :
    LinearMap.ker (modPGysinPullback p (r' + 1) E (k + (r' + 1))) = LinearMap.range (modPGysinCup p (r' + 1) E O k) := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hy
    have hmem : modPDiskBundleProjEquiv p (r' + 1) E (k + (r' + 1)) y ∈ LinearMap.ker (modPCohomologyMap p (subspaceSubcomplex _ (diskSphereSet _ E)).ι (k + (r' + 1))) := by
      rw [LinearMap.mem_ker, ← modPSphereSubcomplexEquiv_pullback, hy, map_zero]
    rcases (modPPairLES_exact_abs p _ _ (k + (r' + 1)) ▸ hmem) with ⟨u, hu⟩
    refine ⟨(modPDiskSphereThomEquiv p E O hnorm k).symm u, (modPDiskBundleProjEquiv p (r' + 1) E (k + (r' + 1))).injective ?_⟩
    rw [← modPRelToAbs_diskSphereThomEquiv p (r' + 1) E O hnorm k, LinearEquiv.apply_symm_apply, hu]
  · rintro ⟨x, rfl⟩
    apply (modPSphereSubcomplexEquiv p (r' + 1) E (k + (r' + 1))).injective
    rw [map_zero, modPSphereSubcomplexEquiv_pullback, ← modPRelToAbs_diskSphereThomEquiv p (r' + 1) E O hnorm k x]
    exact LinearMap.mem_ker.mp ((modPPairLES_exact_abs p _ _ (k + (r' + 1))).symm ▸ ⟨_, rfl⟩)

theorem modPGysin_exact_at_sphere (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖q.2‖)) (k : ℕ) :
    LinearMap.ker (modPGysinPush p r' E O hnorm k) = LinearMap.range (modPGysinPullback p (r' + 1) E (k + r')) := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range, modPGysinPush, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  change modPSphereSubcomplexEquiv p (r' + 1) E (k + r') y ∈ LinearMap.ker (modPCoboundaryConnect p _ _ (k + r')) ↔ _
  rw [modPPairLES_exact_sub, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨(modPDiskBundleProjEquiv p (r' + 1) E (k + r')).symm z, (modPSphereSubcomplexEquiv p (r' + 1) E (k + r')).injective ?_⟩
    rw [modPSphereSubcomplexEquiv_pullback, LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨x, rfl⟩; exact ⟨modPDiskBundleProjEquiv p (r' + 1) E (k + r') x, (modPSphereSubcomplexEquiv_pullback p _ E _ x).symm⟩

theorem modPGysin_exact_at_cup (O : OrientedVectorBundle (r' + 1) E)
    (hnorm : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r' + 1))) E => ‖q.2‖)) (k : ℕ) :
    LinearMap.ker (modPGysinCup p (r' + 1) E O k) = LinearMap.range (modPGysinPush p r' E O hnorm k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  have hiff : modPGysinCup p (r' + 1) E O k x = 0 ↔ modPDiskSphereThomEquiv p E O hnorm k x ∈ LinearMap.ker (modPRelToAbs p _ _ (k + r' + 1)) := by
    rw [LinearMap.mem_ker]; change modPGysinCup p (r' + 1) E O k x = 0 ↔ modPRelToAbs p _ _ (k + (r' + 1)) (modPDiskSphereThomEquiv p E O hnorm k x) = 0
    rw [modPRelToAbs_diskSphereThomEquiv, LinearEquiv.map_eq_zero_iff]
  rw [hiff, modPPairLES_exact_rel, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨(modPSphereSubcomplexEquiv p (r' + 1) E (k + r')).symm z, ?_⟩
    simp only [modPGysinPush, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]
  · rintro ⟨y, rfl⟩; exact ⟨modPSphereSubcomplexEquiv p (r' + 1) E (k + r') y, ((modPDiskSphereThomEquiv p E O hnorm k).apply_symm_apply _).symm⟩

end PositiveRankModPGysin

/-- Concrete non-vacuous sanity check at `p = 3`: `modPGysinCup 3` vanishes on the trivial
rank-3 bundle over `PUnit` and `H^1(Th(ℝ^3 → pt); 𝔽_3) = 0`. -/
theorem modPGysin_sanity :
    Subsingleton (ModPTopCohomology 3 (ThomSpace (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 3)))) 1) ∧
    modPGysinCup 3 3 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 3))) (trivialBundleOrientation 3) 0 = 0 :=
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨modPThomSpace_lt_subsingleton 3 _ (trivialBundleOrientation 3)
      (continuous_norm.comp (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin 3))).continuous))
      le_rfl (by omega),
   modPGysinCup_eq_zero_of_odd 3 3 _ (by decide) ⟨1, rfl⟩ (trivialBundleOrientation 3) 0⟩

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
