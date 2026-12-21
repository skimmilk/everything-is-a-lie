/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.PostnikovMonoidalEquivalence

/-!
# Intertwined Postnikov equivalences and cyclic group cohomology `H³(Bℤ_n, A)`

1. **Intertwined monoidal equivalences:** A group isomorphism `φ : G ≃* G'` and an additive
   isomorphism `ψ : A ≃+ A'` intertwining coefficient actions `ρ` and `ρ'` induce an equivalence
   `transportFunctor φ ψ β γ : PostnikovObject β ⥤ PostnikovObject γ`. It admits a monoidal
   structure exactly when `pushforwardCocycle φ ψ hρ β - γ` is a twisted coboundary.
2. **Complete classification of `H³(Bℤ_n, A)` with trivial action:** For every `n ≥ 1` and every
   abelian group `A`, normalized degree-three cohomology classes on `Cn n = Multiplicative (ZMod n)`
   are classified by `nTorsion n A = {a : A | n • a = 0}`, via `∑ k : Fin n, β(1, k, 1)`.
   Consequently, `H³(Bℤ_n, ℤ_m)` has cardinality `Nat.gcd n m` for `m ≥ 1` and `H³(Bℤ_n, ℤ)` is trivial.
-/

namespace EverythingIsALie.GeneralizedSymmetries
open CategoryTheory
open scoped MonoidalCategory

/-! ### Intertwined monoidal equivalences of Postnikov groupoids -/

section IntertwinedEquivalence

universe u v u' v'

variable {G : Type u} {G' : Type u'} {A : Type v} {A' : Type v'}
variable [Group G] [Group G'] [AddCommGroup A] [AddCommGroup A']
variable {ρ : CoefficientAction G A} {ρ' : CoefficientAction G' A'}
variable (φ : G ≃* G') (ψ : A ≃+ A')

/-- Pushforward of a normalized twisted Postnikov cocycle along an intertwining pair `(φ, ψ)`. -/
def pushforwardCocycle (hρ : ∀ g a, ψ ((ρ g).toAdd a) = (ρ' (φ g)).toAdd (ψ a))
    (β : TwistedPostnikovCocycle ρ) : TwistedPostnikovCocycle ρ' where
  toFun x y z := ψ (β.toFun (φ.symm x) (φ.symm y) (φ.symm z))
  normalized := ⟨fun _ _ => by simp [β.normalized.1],
    fun _ _ => by simp [β.normalized.2.1], fun _ _ => by simp [β.normalized.2.2]⟩
  cocycle x y z w := by
    have h := congrArg ψ (β.cocycle (φ.symm x) (φ.symm y) (φ.symm z) (φ.symm w))
    unfold twistedCoboundary3 at h ⊢
    simp only [map_add, map_sub, map_zero, hρ, MulEquiv.apply_symm_apply] at h
    simpa only [map_mul] using h

@[simp] theorem pushforwardCocycle_apply
    (hρ : ∀ g a, ψ ((ρ g).toAdd a) = (ρ' (φ g)).toAdd (ψ a))
    (β : TwistedPostnikovCocycle ρ) (x y z : G') :
    (pushforwardCocycle φ ψ hρ β).toFun x y z = ψ (β.toFun (φ.symm x) (φ.symm y) (φ.symm z)) := rfl

variable (β : TwistedPostnikovCocycle ρ) (γ : TwistedPostnikovCocycle ρ')

/-- The functor between Postnikov groupoids induced by `(φ, ψ)`. -/
def transportFunctor : PostnikovObject β ⥤ PostnikovObject γ where
  obj X := ⟨φ X.value⟩
  map f := ⟨congrArg φ f.same, ψ f.label⟩
  map_id _ := PostnikovObject.Hom.ext (map_zero ψ)
  map_comp _ _ := PostnikovObject.Hom.ext (map_add ψ _ _)

@[simp] theorem transportFunctor_obj_value (X : PostnikovObject β) :
    ((transportFunctor φ ψ β γ).obj X).value = φ X.value := rfl

@[simp] theorem transportFunctor_map_label {X Y : PostnikovObject β} (f : X ⟶ Y) :
    (show PostnikovObject.Hom _ _ from (transportFunctor φ ψ β γ).map f).label =
      ψ (show PostnikovObject.Hom _ _ from f).label := rfl

/-- The inverse pair `(φ.symm, ψ.symm)` makes `transportFunctor` an equivalence of categories. -/
def transportEquivalence : PostnikovObject β ≌ PostnikovObject γ where
  functor := transportFunctor φ ψ β γ
  inverse := transportFunctor φ.symm ψ.symm γ β
  unitIso := NatIso.ofComponents
    (fun X => PostnikovObject.labelIso (φ.symm_apply_apply X.value).symm 0) fun f => by
      apply PostnikovObject.Hom.ext; simp [PostnikovObject.labelIso]
  counitIso := NatIso.ofComponents
    (fun Y => PostnikovObject.labelIso (φ.apply_symm_apply Y.value) 0) fun g => by
      apply PostnikovObject.Hom.ext; simp [PostnikovObject.labelIso]
  functor_unitIso_comp _ := by apply PostnikovObject.Hom.ext; simp [PostnikovObject.labelIso]

instance : (transportFunctor φ ψ β γ).IsEquivalence :=
  (transportEquivalence φ ψ β γ).isEquivalence_functor

private theorem transport_associativity_labels_iff
    (hρ : ∀ g a, ψ ((ρ g).toAdd a) = (ρ' (φ g)).toAdd (ψ a))
    (η : G' → G' → A') (x y z : G') :
    (η x y + (η (x * y) z + (pushforwardCocycle φ ψ hρ β).toFun x y z) =
      γ.toFun x y z + ((ρ' x).toAdd (η y z) + η x (y * z))) ↔
      twistedCoboundary2 ρ' η x y z =
        (pushforwardCocycle φ ψ hρ β).toFun x y z - γ.toFun x y z := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := twistedCoboundary2 ρ' η x y z), ← neg_eq_zero]
  unfold twistedCoboundary2; abel_nf

/-- A normalized primitive for `pushforwardCocycle φ ψ hρ β - γ` yields a monoidal structure
on `transportFunctor φ ψ β γ`. -/
def transportCoreMonoidal (hρ : ∀ g a, ψ ((ρ g).toAdd a) = (ρ' (φ g)).toAdd (ψ a))
    (η : G' → G' → A') (hη : ∀ g, η 1 g = 0 ∧ η g 1 = 0)
    (hδ : twistedCoboundary2 ρ' η =
      fun x y z => (pushforwardCocycle φ ψ hρ β).toFun x y z - γ.toFun x y z) :
    (transportFunctor φ ψ β γ).CoreMonoidal where
  εIso := PostnikovObject.labelIso (map_one φ).symm 0
  μIso X Y := PostnikovObject.labelIso (map_mul φ X.value Y.value).symm (η (φ X.value) (φ Y.value))
  μIso_hom_natural_left f Z := by
    apply PostnikovObject.Hom.ext
    change ψ f.label + η (φ _) (φ Z.value) = η (φ _) (φ Z.value) + ψ f.label; rw [f.same, add_comm]
  μIso_hom_natural_right Z f := by
    apply PostnikovObject.Hom.ext
    change (ρ' (φ Z.value)).toAdd (ψ f.label) + η (φ Z.value) (φ _) =
      η (φ Z.value) (φ _) + ψ ((ρ Z.value).toAdd f.label); rw [f.same, hρ, add_comm]
  associativity X Y Z := by
    apply PostnikovObject.Hom.ext
    have hiff := (transport_associativity_labels_iff φ ψ β γ hρ η
      (φ X.value) (φ Y.value) (φ Z.value)).mpr
      (congrFun (congrFun (congrFun hδ (φ X.value)) (φ Y.value)) (φ Z.value))
    simp only [PostnikovObject.comp_label, PostnikovObject.whiskerRight_label,
      PostnikovObject.whiskerLeft_label, PostnikovObject.associator_label,
      transportFunctor_obj_value, transportFunctor_map_label, PostnikovObject.tensor_value,
      PostnikovObject.labelIso]
    simpa only [pushforwardCocycle_apply, MulEquiv.symm_apply_apply, map_mul] using hiff
  left_unitality X := by apply PostnikovObject.Hom.ext; simp [PostnikovObject.labelIso, (hη (φ X.value)).1]
  right_unitality X := by apply PostnikovObject.Hom.ext; simp [PostnikovObject.labelIso, (hη (φ X.value)).2]

/-- An intertwined transport functor admits a monoidal structure exactly when the pushforward
of `β` differs from `γ` by a twisted coboundary. -/
theorem transportFunctor_monoidal_iff
    (hρ : ∀ g a, ψ ((ρ g).toAdd a) = (ρ' (φ g)).toAdd (ψ a)) :
    Nonempty (transportFunctor φ ψ β γ).Monoidal ↔
      IsTwistedCoboundary ρ'
        (fun x y z => (pushforwardCocycle φ ψ hρ β).toFun x y z - γ.toFun x y z) := by
  constructor
  · rintro ⟨h⟩
    let _ : (transportFunctor φ ψ β γ).Monoidal := h
    let μLabel (X Y : PostnikovObject β) : A' :=
      (show PostnikovObject.Hom _ _ from Functor.LaxMonoidal.μ (transportFunctor φ ψ β γ) X Y).label
    let η (x y : G') : A' := μLabel ⟨φ.symm x⟩ ⟨φ.symm y⟩
    refine ⟨η, ?_⟩
    funext x y z
    apply (transport_associativity_labels_iff φ ψ β γ hρ η x y z).mp
    have hassoc := congrArg PostnikovObject.Hom.label
      (Functor.LaxMonoidal.associativity (transportFunctor φ ψ β γ) ⟨φ.symm x⟩ ⟨φ.symm y⟩ ⟨φ.symm z⟩)
    have h1 : μLabel (⟨φ.symm x⟩ ⊗ ⟨φ.symm y⟩) ⟨φ.symm z⟩ = η (x * y) z :=
      congrArg (fun W => μLabel W ⟨φ.symm z⟩) (congrArg PostnikovObject.mk (map_mul φ.symm x y).symm)
    have h2 : μLabel ⟨φ.symm x⟩ (⟨φ.symm y⟩ ⊗ ⟨φ.symm z⟩) = η x (y * z) :=
      congrArg (fun W => μLabel ⟨φ.symm x⟩ W) (congrArg PostnikovObject.mk (map_mul φ.symm y z).symm)
    simp only [PostnikovObject.comp_label, PostnikovObject.whiskerRight_label,
      PostnikovObject.whiskerLeft_label, PostnikovObject.associator_label,
      transportFunctor_obj_value, transportFunctor_map_label, MulEquiv.apply_symm_apply] at hassoc
    change η x y + (μLabel (⟨φ.symm x⟩ ⊗ ⟨φ.symm y⟩) ⟨φ.symm z⟩ +
        (pushforwardCocycle φ ψ hρ β).toFun x y z) =
      γ.toFun x y z + ((ρ' x).toAdd (η y z) + μLabel ⟨φ.symm x⟩ (⟨φ.symm y⟩ ⊗ ⟨φ.symm z⟩)) at hassoc
    rwa [h1, h2] at hassoc
  · intro h
    let β' := pushforwardCocycle φ ψ hρ β
    have hnorm : IsNormalized3Cocycle (fun x y z => β'.toFun x y z - γ.toFun x y z) :=
      ⟨fun _ _ => by simp only [β'.normalized.1, γ.normalized.1, sub_zero],
        fun _ _ => by simp only [β'.normalized.2.1, γ.normalized.2.1, sub_zero],
        fun _ _ => by simp only [β'.normalized.2.2, γ.normalized.2.2, sub_zero]⟩
    obtain ⟨η, hη, hδ⟩ := (isTwistedCoboundary_iff_exists_normalized_primitive ρ' hnorm).mp h
    exact ⟨(transportCoreMonoidal φ ψ β γ hρ η hη hδ).toMonoidal⟩

end IntertwinedEquivalence

/-! ### Complete classification of `H³(Bℤ_n, A)` with trivial action -/

section CyclicCohomology

/-- The cyclic group of order `n` written multiplicatively. -/
abbrev Cn (n : ℕ) := Multiplicative (ZMod n)

/-- The `n`-torsion subgroup `{a : A | n • a = 0}` of an abelian group `A`. -/
def nTorsion (n : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | n • a = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by show n • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by show n • (-a) = 0; rw [smul_neg, ha, neg_zero]

@[simp] theorem mem_nTorsion {n : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ nTorsion n A ↔ n • a = 0 := Iff.rfl

private def cnGen (n k : ℕ) : Cn n := Multiplicative.ofAdd (k : ZMod n)
private theorem cnGen_zero (n : ℕ) : cnGen n 0 = 1 := by simp [cnGen]
private theorem cnGen_n (n : ℕ) : cnGen n n = 1 := by simp [cnGen]
private theorem cnGen_add (n a b : ℕ) : cnGen n (a + b) = cnGen n a * cnGen n b := by simp [cnGen, ofAdd_add]
private theorem cnGen_val {n : ℕ} [NeZero n] (x : Cn n) : cnGen n x.toAdd.val = x := by simp [cnGen]
private theorem cnGen_val_of_lt {n k : ℕ} [NeZero n] (hk : k < n) : (cnGen n k).toAdd.val = k := by
  simp only [cnGen, toAdd_ofAdd]; exact ZMod.val_natCast_of_lt hk
private theorem cnGen_one_val {n : ℕ} (hn : 1 < n) : (cnGen n 1).toAdd.val = 1 := by
  simp only [cnGen, toAdd_ofAdd, Nat.cast_one]; exact ZMod.val_one'' (by omega)
private theorem div_mod_add_div (n : ℕ) (hn : 0 < n) (a b : ℕ) : (a % n + b) / n + a / n = (a + b) / n := by
  have h : a % n + b + n * (a / n) = a + b := by have := Nat.div_add_mod a n; omega
  rw [← h, Nat.add_mul_div_left _ _ hn]

private theorem twisted3_trivial_add {G A : Type*} [Group G] [AddCommGroup A]
    (f g : G → G → G → A) (x y z w : G) :
    twistedCoboundary3 (1 : CoefficientAction G A) (fun a b c => f a b c + g a b c) x y z w =
      twistedCoboundary3 (1 : CoefficientAction G A) f x y z w +
        twistedCoboundary3 (1 : CoefficientAction G A) g x y z w := by
  unfold twistedCoboundary3; simp only [MonoidHom.one_apply, toAdd_one, AddAut.zero_apply]; abel

private theorem twisted3_trivial_sub {G A : Type*} [Group G] [AddCommGroup A]
    (f g : G → G → G → A) (x y z w : G) :
    twistedCoboundary3 (1 : CoefficientAction G A) (fun a b c => f a b c - g a b c) x y z w =
      twistedCoboundary3 (1 : CoefficientAction G A) f x y z w -
        twistedCoboundary3 (1 : CoefficientAction G A) g x y z w := by
  unfold twistedCoboundary3; simp only [MonoidHom.one_apply, toAdd_one, AddAut.zero_apply]; abel

/-- The explicit normalized degree-three cocycle on `Cn n` determined by `a ∈ nTorsion n A`. -/
def cyclicPostnikovCocycle (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (a : nTorsion n A) : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A) where
  toFun x y z := (x.toAdd.val * ((y.toAdd.val + z.toAdd.val) / n)) • a.1
  normalized := ⟨fun _ _ => by simp,
    fun _ z => by simp [Nat.div_eq_of_lt (ZMod.val_lt z.toAdd)],
    fun _ y => by simp [Nat.div_eq_of_lt (ZMod.val_lt y.toAdd)]⟩
  cocycle g₁ g₂ g₃ g₄ := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have ha : n • a.1 = 0 := a.2
    unfold twistedCoboundary3
    simp only [MonoidHom.one_apply, toAdd_one, AddAut.zero_apply, toAdd_mul, ZMod.val_add]
    set x := g₁.toAdd.val; set y := g₂.toAdd.val; set z := g₃.toAdd.val; set w := g₄.toAdd.val
    have hdiv : ((y + z) % n + w) / n + (y + z) / n = (y + (z + w) % n) / n + (z + w) / n := by
      rw [div_mod_add_div n hn (y + z) w, add_comm y ((z + w) % n), div_mod_add_div n hn (z + w) y]; ring_nf
    have h1 : x * (((y + z) % n + w) / n) + x * ((y + z) / n) =
        x * ((y + (z + w) % n) / n) + x * ((z + w) / n) := by rw [← mul_add, hdiv, mul_add]
    have h2 : (x + y) * ((z + w) / n) =
        (x + y) % n * ((z + w) / n) + n * (((x + y) / n) * ((z + w) / n)) := by
      conv_lhs => rw [show x + y = (x + y) % n + n * ((x + y) / n) by have := Nat.div_add_mod (x + y) n; omega]
      ring
    have hsum : y * ((z + w) / n) + x * (((y + z) % n + w) / n) + x * ((y + z) / n) =
        (x + y) % n * ((z + w) / n) + x * ((y + (z + w) % n) / n) + n * (((x + y) / n) * ((z + w) / n)) := by linarith
    have hsmul : (y * ((z + w) / n)) • a.1 + (x * (((y + z) % n + w) / n)) • a.1 + (x * ((y + z) / n)) • a.1 -
        (((x + y) % n * ((z + w) / n)) • a.1 + (x * ((y + (z + w) % n) / n)) • a.1) = 0 := by
      apply sub_eq_zero.mpr; simpa only [add_nsmul] using
        (by rw [hsum, add_nsmul, mul_nsmul, ha, smul_zero, add_zero] :
          (y * ((z + w) / n) + x * (((y + z) % n + w) / n) + x * ((y + z) / n)) • a.1 =
            ((x + y) % n * ((z + w) / n) + x * ((y + (z + w) % n) / n)) • a.1)
    rw [← hsmul]; abel

/-- The cohomology invariant of a normalized degree-three cocycle on `Cn n`:
`∑ k : Fin n, β(1, k, 1)`. -/
def cyclicCocycleInvariant (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) : A :=
  ∑ k : Fin n, β.toFun (cnGen n 1) (cnGen n k.val) (cnGen n 1)

theorem cyclicCocycleInvariant_eq_sum_range (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    cyclicCocycleInvariant n β =
      ∑ k ∈ Finset.range n, β.toFun (cnGen n 1) (cnGen n k) (cnGen n 1) :=
  Fin.sum_univ_eq_sum_range (fun k => β.toFun (cnGen n 1) (cnGen n k) (cnGen n 1)) n

/-- Every degree-three coboundary on `Cn n` has zero cyclic invariant by telescoping. -/
theorem cyclicCocycleInvariant_coboundary (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (η : Cn n → Cn n → A) :
    ∑ k : Fin n, coboundary2 η (cnGen n 1) (cnGen n k.val) (cnGen n 1) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => coboundary2 η (cnGen n 1) (cnGen n k) (cnGen n 1)) n]
  have hterm : ∀ k : ℕ, coboundary2 η (cnGen n 1) (cnGen n k) (cnGen n 1) =
      (η (cnGen n k) (cnGen n 1) - η (cnGen n (k + 1)) (cnGen n 1)) +
        (η (cnGen n 1) (cnGen n (k + 1)) - η (cnGen n 1) (cnGen n k)) := fun k => by
    unfold coboundary2
    rw [show cnGen n 1 * cnGen n k = cnGen n (k + 1) by rw [← cnGen_add, Nat.add_comm],
      show cnGen n k * cnGen n 1 = cnGen n (k + 1) by rw [← cnGen_add]]; abel
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k => η (cnGen n k) (cnGen n 1)),
    Finset.sum_range_sub (fun k => η (cnGen n 1) (cnGen n k)), cnGen_zero, cnGen_n]; abel

/-- The invariant recovers `a` on the explicit cocycle `cyclicPostnikovCocycle n a`. -/
theorem cyclicCocycleInvariant_cyclicPostnikov (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (a : nTorsion n A) :
    cyclicCocycleInvariant n (cyclicPostnikovCocycle n a) = a.1 := by
  by_cases hn1 : n = 1
  · subst hn1; have ha : a.1 = 0 := by have h : 1 • a.1 = 0 := a.2; rwa [one_nsmul] at h
    rw [cyclicCocycleInvariant_eq_sum_range]; simp [cyclicPostnikovCocycle, ha]
  · have hn2 : 1 < n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    rw [cyclicCocycleInvariant_eq_sum_range, Finset.sum_eq_single (n - 1)]
    · simp only [cyclicPostnikovCocycle, cnGen_one_val hn2, cnGen_val_of_lt (by omega : n - 1 < n), one_mul]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.div_self (by omega), one_nsmul]
    · intro k hk hkne
      simp only [cyclicPostnikovCocycle, cnGen_one_val hn2, cnGen_val_of_lt (Finset.mem_range.mp hk), one_mul]
      rw [Nat.div_eq_of_lt (by have := Finset.mem_range.mp hk; omega), zero_nsmul]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

section ContractingHomotopy

variable (n : ℕ) {A : Type*} [AddCommGroup A]
variable (β : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A))

private def cyclicPrimitive (x y : Cn n) : A :=
  ∑ j ∈ Finset.range x.toAdd.val, β.toFun (cnGen n 1) (cnGen n j) y
private theorem cyclicPrimitive_one_left (y : Cn n) : cyclicPrimitive n β 1 y = 0 := by simp [cyclicPrimitive]
private theorem cyclicPrimitive_one_right (x : Cn n) : cyclicPrimitive n β x 1 = 0 := by
  simp [cyclicPrimitive, β.normalized.2.2]
private theorem cyclicPrimitive_gen_one [NeZero n] (y : Cn n) : cyclicPrimitive n β (cnGen n 1) y = 0 := by
  by_cases hn1 : n = 1
  · subst hn1; rw [cnGen_n 1]; exact cyclicPrimitive_one_left 1 β y
  · have hn2 : 1 < n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    simp [cyclicPrimitive, cnGen_one_val hn2, cnGen_zero, β.normalized.2.1]

private def reducedCocycle : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A) where
  toFun x y z := β.toFun x y z + coboundary2 (cyclicPrimitive n β) x y z
  normalized := ⟨fun _ _ => by simp [β.normalized.1, coboundary2, cyclicPrimitive_one_left],
    fun _ _ => by simp [β.normalized.2.1, coboundary2, cyclicPrimitive_one_left, cyclicPrimitive_one_right],
    fun _ _ => by simp [β.normalized.2.2, coboundary2, cyclicPrimitive_one_right]⟩
  cocycle x y z w := by
    rw [twisted3_trivial_add, β.cocycle, (twistedCoboundary3_trivial_iff _).mpr
      (coboundary_is_3cocycle (cyclicPrimitive n β)), add_zero]

private def sliceSum (z : Cn n) : A := ∑ j ∈ Finset.range n, β.toFun (cnGen n 1) (cnGen n j) z

private theorem reducedCocycle_gen_one [NeZero n] (y z : Cn n) :
    (reducedCocycle n β).toFun (cnGen n 1) y z = if y.toAdd.val + 1 = n then sliceSum n β z else 0 := by
  have hy : y.toAdd.val < n := ZMod.val_lt y.toAdd
  have hcob : coboundary2 (cyclicPrimitive n β) (cnGen n 1) y z =
      cyclicPrimitive n β y z - cyclicPrimitive n β (cnGen n 1 * y) z := by
    unfold coboundary2; rw [cyclicPrimitive_gen_one, cyclicPrimitive_gen_one]; abel
  change β.toFun (cnGen n 1) y z + coboundary2 (cyclicPrimitive n β) (cnGen n 1) y z = _
  rw [hcob]
  by_cases htop : y.toAdd.val + 1 = n
  · rw [if_pos htop, show cnGen n 1 * y = 1 by rw [← cnGen_val y, ← cnGen_add, Nat.add_comm, htop, cnGen_n],
      cyclicPrimitive_one_left, sub_zero]
    unfold sliceSum cyclicPrimitive
    have hsum : ∑ j ∈ Finset.range n, β.toFun (cnGen n 1) (cnGen n j) z =
        ∑ j ∈ Finset.range (y.toAdd.val + 1), β.toFun (cnGen n 1) (cnGen n j) z := by
      congr 1; exact congrArg Finset.range htop.symm
    rw [hsum, Finset.sum_range_succ, cnGen_val, add_comm]
  · rw [if_neg htop]
    have hmulval : (cnGen n 1 * y).toAdd.val = y.toAdd.val + 1 := by
      rw [toAdd_mul, ZMod.val_add, cnGen_one_val (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    unfold cyclicPrimitive; rw [hmulval, Finset.sum_range_succ, cnGen_val]; abel

private theorem reducedCocycle_formula_nat [NeZero n] :
    ∀ m : ℕ, m < n → ∀ y z : Cn n,
      (reducedCocycle n β).toFun (cnGen n m) y z = if m + y.toAdd.val < n then 0 else sliceSum n β z := by
  intro m; induction m with
  | zero => intro _ y z; rw [cnGen_zero, (reducedCocycle n β).normalized.1, if_pos (by have := ZMod.val_lt y.toAdd; omega)]
  | succ m ih =>
    intro hm1 y z; have hm : m < n := by omega
    have hy : y.toAdd.val < n := ZMod.val_lt y.toAdd
    have hcoc := (reducedCocycle n β).cocycle (cnGen n 1) (cnGen n m) y z
    unfold twistedCoboundary3 at hcoc
    simp only [MonoidHom.one_apply, toAdd_one, AddAut.zero_apply] at hcoc
    have hz1 : (reducedCocycle n β).toFun (cnGen n 1) (cnGen n m) (y * z) = 0 := by
      rw [reducedCocycle_gen_one, cnGen_val_of_lt hm, if_neg (by omega)]
    have hz2 : (reducedCocycle n β).toFun (cnGen n 1) (cnGen n m) y = 0 := by
      rw [reducedCocycle_gen_one, cnGen_val_of_lt hm, if_neg (by omega)]
    rw [show cnGen n 1 * cnGen n m = cnGen n (m + 1) by rw [← cnGen_add, Nat.add_comm], hz1, hz2] at hcoc
    have hstep : (reducedCocycle n β).toFun (cnGen n (m + 1)) y z =
        (reducedCocycle n β).toFun (cnGen n m) y z + (reducedCocycle n β).toFun (cnGen n 1) (cnGen n m * y) z :=
      sub_eq_zero.mp (neg_eq_zero.mp (by rw [← hcoc]; abel))
    rw [hstep, ih hm, reducedCocycle_gen_one, toAdd_mul, ZMod.val_add, cnGen_val_of_lt hm]
    by_cases hlt1 : m + y.toAdd.val + 1 < n
    · rw [if_pos (by omega), Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases heq : m + y.toAdd.val + 1 = n
      · rw [if_pos (by omega), Nat.mod_eq_of_lt (by omega), if_pos heq, if_neg (by omega), zero_add]
      · have hmod : (m + y.toAdd.val) % n = m + y.toAdd.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [if_neg (by omega), hmod, if_neg (by omega), if_neg (by omega), add_zero]

private theorem reducedCocycle_formula [NeZero n] (x y z : Cn n) :
    (reducedCocycle n β).toFun x y z = if x.toAdd.val + y.toAdd.val < n then 0 else sliceSum n β z := by
  simpa [cnGen_val] using reducedCocycle_formula_nat n β x.toAdd.val (ZMod.val_lt x.toAdd) y z

private theorem sliceSum_mul [NeZero n] (z₁ z₂ : Cn n) :
    sliceSum n β (z₁ * z₂) = sliceSum n β z₁ + sliceSum n β z₂ := by
  by_cases hn1 : n = 1
  · subst hn1; simp [sliceSum, cnGen_n 1, β.normalized.1]
  · have hn2 : 1 < n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    have hcoc := (reducedCocycle n β).cocycle (cnGen n (n - 1)) (cnGen n 1) z₁ z₂
    unfold twistedCoboundary3 at hcoc
    simp only [MonoidHom.one_apply, toAdd_one, AddAut.zero_apply] at hcoc
    have hge : ¬ (n - 1 + 1 < n) := by omega
    rw [show cnGen n (n - 1) * cnGen n 1 = 1 by rw [← cnGen_add, Nat.sub_add_cancel (by omega : 1 ≤ n), cnGen_n],
      (reducedCocycle n β).normalized.1, sub_zero, reducedCocycle_formula, reducedCocycle_formula,
      reducedCocycle_formula, reducedCocycle_formula, cnGen_one_val hn2, cnGen_val_of_lt (by omega : n - 1 < n)] at hcoc
    simp only [hge, ↓reduceIte] at hcoc
    have hz1 : z₁.toAdd.val < n := ZMod.val_lt z₁.toAdd
    have h13 : (if 1 + z₁.toAdd.val < n then (0 : A) else sliceSum n β z₂) +
        (if n - 1 + (cnGen n 1 * z₁).toAdd.val < n then 0 else sliceSum n β z₂) = sliceSum n β z₂ := by
      rw [toAdd_mul, ZMod.val_add, cnGen_one_val hn2]
      by_cases hlt : 1 + z₁.toAdd.val < n
      · rw [if_pos hlt, Nat.mod_eq_of_lt hlt, if_neg (by omega), zero_add]
      · rw [if_neg hlt, show 1 + z₁.toAdd.val = n by omega, Nat.mod_self, if_pos (by omega), add_zero]
    rw [h13] at hcoc
    exact sub_eq_zero.mp (neg_eq_zero.mp (by rw [← hcoc]; abel))

private theorem sliceSum_gen [NeZero n] :
    ∀ m : ℕ, sliceSum n β (cnGen n m) = m • cyclicCocycleInvariant n β := by
  intro m; induction m with
  | zero => rw [cnGen_zero, zero_nsmul]; simp [sliceSum, β.normalized.2.2]
  | succ m ih => rw [cnGen_add, sliceSum_mul, ih, succ_nsmul, cyclicCocycleInvariant_eq_sum_range]; rfl

end ContractingHomotopy

/-- The cyclic invariant of every normalized degree-three cocycle on `Cn n` is `n`-torsion. -/
theorem cyclicCocycleInvariant_mem_nTorsion (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    cyclicCocycleInvariant n β ∈ nTorsion n A := by
  rw [mem_nTorsion, ← sliceSum_gen n β n, cnGen_n]; simp [sliceSum, β.normalized.2.2]

/-- A normalized degree-three cocycle on `Cn n` with trivial action is a coboundary
exactly when its cyclic invariant vanishes. -/
theorem isCoboundary_iff_cyclicCocycleInvariant_eq_zero (n : ℕ) [NeZero n]
    {A : Type*} [AddCommGroup A]
    (β : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    IsTwistedCoboundary (1 : CoefficientAction (Cn n) A) β.toFun ↔
      cyclicCocycleInvariant n β = 0 := by
  constructor
  · rintro ⟨η, hη⟩; unfold cyclicCocycleInvariant; rw [← hη]; exact cyclicCocycleInvariant_coboundary n η
  · intro hinv
    refine ⟨fun x y => -cyclicPrimitive n β x y, ?_⟩
    funext x y z
    have hred := reducedCocycle_formula n β x y z
    have hslice : sliceSum n β z = 0 := by rw [← cnGen_val z, sliceSum_gen, hinv, smul_zero]
    rw [hslice, ite_self] at hred
    change coboundary2 (fun u v => -cyclicPrimitive n β u v) x y z = β.toFun x y z
    have hneg : coboundary2 (fun u v => -cyclicPrimitive n β u v) x y z =
        -coboundary2 (cyclicPrimitive n β) x y z := by
      simp only [coboundary2, sub_neg_eq_add, neg_sub]; abel
    rw [hneg]; exact (eq_neg_of_add_eq_zero_left hred).symm

private def subCyclicCocycle (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β γ : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A) where
  toFun x y z := β.toFun x y z - γ.toFun x y z
  normalized := ⟨fun _ _ => by simp [β.normalized.1, γ.normalized.1],
    fun _ _ => by simp [β.normalized.2.1, γ.normalized.2.1],
    fun _ _ => by simp [β.normalized.2.2, γ.normalized.2.2]⟩
  cocycle g h k l := by rw [twisted3_trivial_sub, β.cocycle, γ.cocycle, sub_zero]

/-- Two normalized cocycles on `Cn n` differ by a coboundary iff they share the same invariant. -/
theorem cyclic_same_class_iff (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β γ : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    IsTwistedCoboundary (1 : CoefficientAction (Cn n) A)
        (fun x y z => β.toFun x y z - γ.toFun x y z) ↔
      cyclicCocycleInvariant n β = cyclicCocycleInvariant n γ := by
  have h := isCoboundary_iff_cyclicCocycleInvariant_eq_zero n (subCyclicCocycle n β γ)
  have hinv : cyclicCocycleInvariant n (subCyclicCocycle n β γ) =
      cyclicCocycleInvariant n β - cyclicCocycleInvariant n γ := Finset.sum_sub_distrib _ _
  rwa [hinv, sub_eq_zero] at h

/-- Cohomology equivalence on normalized degree-three cocycles on `Cn n` with trivial action. -/
def cyclicPostnikovSetoid (n : ℕ) [NeZero n] (A : Type*) [AddCommGroup A] :
    Setoid (TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) where
  r β γ := IsTwistedCoboundary (1 : CoefficientAction (Cn n) A)
    (fun x y z => β.toFun x y z - γ.toFun x y z)
  iseqv := {
    refl β := (cyclic_same_class_iff n β β).mpr rfl
    symm {β γ} h := (cyclic_same_class_iff n γ β).mpr ((cyclic_same_class_iff n β γ).mp h).symm
    trans {β γ δ} h₁ h₂ := (cyclic_same_class_iff n β δ).mpr
      (((cyclic_same_class_iff n β γ).mp h₁).trans ((cyclic_same_class_iff n γ δ).mp h₂)) }

/-- Complete classification of `H³(Bℤ_n, A)` with trivial action: normalized cohomology classes
are in bijection with `nTorsion n A`. -/
def cyclicPostnikovClassesEquiv (n : ℕ) [NeZero n] (A : Type*) [AddCommGroup A] :
    Quotient (cyclicPostnikovSetoid n A) ≃ nTorsion n A where
  toFun := Quotient.lift
    (fun β => ⟨cyclicCocycleInvariant n β, cyclicCocycleInvariant_mem_nTorsion n β⟩)
    (fun β γ h => Subtype.ext ((cyclic_same_class_iff n β γ).mp h))
  invFun a := Quotient.mk _ (cyclicPostnikovCocycle n a)
  left_inv q := Quotient.inductionOn q fun _ => Quotient.sound <|
    (cyclic_same_class_iff n _ _).mpr (cyclicCocycleInvariant_cyclicPostnikov n _)
  right_inv a := Subtype.ext (cyclicCocycleInvariant_cyclicPostnikov n a)

/-- Marked monoidal equivalence of `Cn n` Postnikov groupoids is detected by the invariant. -/
theorem cyclic_relabel_monoidal_iff (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (β γ : TwistedPostnikovCocycle (1 : CoefficientAction (Cn n) A)) :
    Nonempty (PostnikovObject.relabel β γ).Monoidal ↔
      cyclicCocycleInvariant n β = cyclicCocycleInvariant n γ := by
  rw [PostnikovObject.relabel_monoidal_iff, cyclic_same_class_iff]

/-- For integer coefficients, `H³(Bℤ_n, ℤ)` is trivial for every `n ≥ 1`. -/
theorem cyclicPostnikov_int_subsingleton (n : ℕ) [NeZero n] :
    Subsingleton (Quotient (cyclicPostnikovSetoid n ℤ)) := by
  have hsub : Subsingleton (nTorsion n ℤ) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : (n : ℤ) * a.1 = 0 := by have h : n • a.1 = 0 := a.2; rwa [nsmul_eq_mul] at h
    have hb : (n : ℤ) * b.1 = 0 := by have h : n • b.1 = 0 := b.2; rwa [nsmul_eq_mul] at h
    have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact ((mul_eq_zero.mp ha).resolve_left hn).trans ((mul_eq_zero.mp hb).resolve_left hn).symm
  exact ⟨fun x y => (cyclicPostnikovClassesEquiv n ℤ).injective (hsub.elim _ _)⟩

/-- The `n`-torsion subgroup of `ZMod m` is in bijection with `ZMod (Nat.gcd n m)`. -/
def nTorsionZModEquiv (n m : ℕ) [NeZero n] [NeZero m] : nTorsion n (ZMod m) ≃ ZMod (Nat.gcd n m) := by
  set d := Nat.gcd n m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne n))
  haveI : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.gcd_dvd_right n m)) hd_pos
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  refine { toFun := fun x => ((x.1.val / (m / d) : ℕ) : ZMod d)
           invFun := fun r => ⟨((r.val * (m / d) : ℕ) : ZMod m), ?_⟩
           left_inv := ?_, right_inv := ?_ }
  · rw [mem_nTorsion, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    set p := n / d; set q := m / d
    exact ⟨p * r.val, by rw [← hdm, ← hdn]; ring⟩
  · intro x; apply Subtype.ext; dsimp only
    have h0 : ((n * x.1.val : ℕ) : ZMod m) = 0 := by
      have hx : n • x.1 = 0 := x.2; rwa [nsmul_eq_mul, ← ZMod.natCast_zmod_val x.1, ← Nat.cast_mul] at hx
    have hqdvd : (m / d) ∣ x.1.val := (Nat.coprime_div_gcd_div_gcd hd_pos).symm.dvd_of_dvd_mul_left <|
      Nat.dvd_of_mul_dvd_mul_left hd_pos <| by rw [hdm, ← mul_assoc, hdn]; exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : x.1.val / (m / d) < d := Nat.div_lt_of_lt_mul (by rw [mul_comm, hdm]; exact ZMod.val_lt x.1)
    rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hqdvd, ZMod.natCast_zmod_val]
  · intro r; dsimp only
    have hlt : r.val * (m / d) < m := (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt r) hq_pos).trans_eq hdm
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel r.val hq_pos, ZMod.natCast_zmod_val]

/-- `H³(Bℤ_n, ℤ_m)` is in bijection with `ZMod (Nat.gcd n m)`. -/
def cyclicPostnikovClassesZModEquiv (n m : ℕ) [NeZero n] [NeZero m] :
    Quotient (cyclicPostnikovSetoid n (ZMod m)) ≃ ZMod (Nat.gcd n m) :=
  (cyclicPostnikovClassesEquiv n (ZMod m)).trans (nTorsionZModEquiv n m)

/-- The cardinality of `H³(Bℤ_n, ℤ_m)` is `Nat.gcd n m`. -/
theorem cyclicPostnikovClassesZMod_card (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (Quotient (cyclicPostnikovSetoid n (ZMod m))) = Nat.gcd n m := by
  have : NeZero (Nat.gcd n m) :=
    ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne n)))⟩
  rw [Nat.card_congr (cyclicPostnikovClassesZModEquiv n m), Nat.card_eq_fintype_card, ZMod.card]

/-- Cardinality benchmarks for `H³(Bℤ_n, ℤ_m)`. -/
theorem cyclicPostnikov_card_benchmarks :
    Nat.card (Quotient (cyclicPostnikovSetoid 2 (ZMod 2))) = 2 ∧
    Nat.card (Quotient (cyclicPostnikovSetoid 2 (ZMod 6))) = 2 ∧
    Nat.card (Quotient (cyclicPostnikovSetoid 3 (ZMod 6))) = 3 ∧
    Nat.card (Quotient (cyclicPostnikovSetoid 4 (ZMod 6))) = 2 ∧
    Nat.card (Quotient (cyclicPostnikovSetoid 3 (ZMod 4))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [cyclicPostnikovClassesZMod_card] <;> decide

/-- On `Cn 3` with coefficients `ZMod 6`, coefficient negation sends `2` to `4`, giving a
monoidal equivalence to `4` and not to `2`. -/
theorem cyclic_negation_transport_benchmark :
    let a₂ : nTorsion 3 (ZMod 6) := ⟨2, by show (3 : ℕ) • (2 : ZMod 6) = 0; decide⟩
    let a₄ : nTorsion 3 (ZMod 6) := ⟨4, by show (3 : ℕ) • (4 : ZMod 6) = 0; decide⟩
    let negEquiv : ZMod 6 ≃+ ZMod 6 := (LinearEquiv.neg ℤ : ZMod 6 ≃ₗ[ℤ] ZMod 6).toAddEquiv
    Nonempty (transportFunctor (MulEquiv.refl (Cn 3)) negEquiv
      (cyclicPostnikovCocycle 3 a₂) (cyclicPostnikovCocycle 3 a₄)).Monoidal ∧
    ¬ Nonempty (transportFunctor (MulEquiv.refl (Cn 3)) negEquiv
      (cyclicPostnikovCocycle 3 a₂) (cyclicPostnikovCocycle 3 a₂)).Monoidal := by
  intro a₂ a₄ negEquiv
  have hρ : ∀ (g : Cn 3) (x : ZMod 6),
      negEquiv (((1 : CoefficientAction (Cn 3) (ZMod 6)) g).toAdd x) =
        ((1 : CoefficientAction (Cn 3) (ZMod 6)) (MulEquiv.refl (Cn 3) g)).toAdd (negEquiv x) := fun _ _ => rfl
  have hpush : cyclicCocycleInvariant 3
      (pushforwardCocycle (MulEquiv.refl (Cn 3)) negEquiv hρ (cyclicPostnikovCocycle 3 a₂)) = 4 := by
    rw [show cyclicCocycleInvariant 3 (pushforwardCocycle (MulEquiv.refl (Cn 3)) negEquiv hρ
        (cyclicPostnikovCocycle 3 a₂)) = negEquiv (cyclicCocycleInvariant 3 (cyclicPostnikovCocycle 3 a₂))
        from (map_sum negEquiv _ _).symm, cyclicCocycleInvariant_cyclicPostnikov]; decide
  rw [transportFunctor_monoidal_iff _ _ _ _ hρ, transportFunctor_monoidal_iff _ _ _ _ hρ,
    cyclic_same_class_iff, cyclic_same_class_iff, hpush,
    cyclicCocycleInvariant_cyclicPostnikov, cyclicCocycleInvariant_cyclicPostnikov]; decide

end CyclicCohomology

end EverythingIsALie.GeneralizedSymmetries