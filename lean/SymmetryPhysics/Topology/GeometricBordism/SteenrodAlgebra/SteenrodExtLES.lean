/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtMinRes

/-!
# Horseshoe Lemma and Long Exact Sequence in `Ext` over `𝒜`

Constructs the Horseshoe Resolution for any short exact sequence `0 → A → B → C → 0` of
`GradedAModule`s with global finite-type free `𝒜`-resolutions `PA, PC`, and deduces the
long exact sequence in `globalResExt`:

`0 → Ext^{0,t}(C, 𝔽₂) → Ext^{0,t}(B, 𝔽₂) → Ext^{0,t}(A, 𝔽₂) → Ext^{1,t}(C, 𝔽₂) → ⋯`
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators
open SymmetryPhysics.Topology.SteenrodA1Algebra

private lemma mod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

private lemma mod2_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V} :
    x + y = 0 ↔ x = y :=
  ⟨fun h => by rw [← add_zero x, ← mod2_add_self y, ← add_assoc, h, zero_add],
   fun h => h ▸ mod2_add_self y⟩

private lemma mod2_neg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) : -x = x :=
  eq_of_sub_eq_zero (by rw [sub_eq_add_neg, mod2_add_self])

/-- Pointwise sum of generator multiplicities. -/
abbrev addMult (g₁ g₂ : ℕ → ℕ) (d : ℕ) : ℕ := g₁ d + g₂ d

private noncomputable def freeAFTypeInl (g₁ g₂ : ℕ → ℕ) :
    AHom (freeAFType g₁) (freeAFType (addMult g₁ g₂)) :=
  (freeAFTypeHomEquiv g₁ _).symm fun d i => freeAFTypeGen (addMult g₁ g₂) d (Fin.castAdd (g₂ d) i)

private noncomputable def freeAFTypeInr (g₁ g₂ : ℕ → ℕ) :
    AHom (freeAFType g₂) (freeAFType (addMult g₁ g₂)) :=
  (freeAFTypeHomEquiv g₂ _).symm fun d j => freeAFTypeGen (addMult g₁ g₂) d (Fin.natAdd (g₁ d) j)

private noncomputable def freeAFTypeFst (g₁ g₂ : ℕ → ℕ) :
    AHom (freeAFType (addMult g₁ g₂)) (freeAFType g₁) :=
  (freeAFTypeHomEquiv (addMult g₁ g₂) _).symm fun d k =>
    Fin.addCases (fun i => freeAFTypeGen g₁ d i) (fun _ => 0) k

private noncomputable def freeAFTypeSnd (g₁ g₂ : ℕ → ℕ) :
    AHom (freeAFType (addMult g₁ g₂)) (freeAFType g₂) :=
  (freeAFTypeHomEquiv (addMult g₁ g₂) _).symm fun d k =>
    Fin.addCases (fun _ => 0) (fun j => freeAFTypeGen g₂ d j) k

private noncomputable def freeAFTypeCoprod {g₁ g₂ : ℕ → ℕ} {M : GradedAModule}
    (u : AHom (freeAFType g₁) M) (v : AHom (freeAFType g₂) M) :
    AHom (freeAFType (addMult g₁ g₂)) M :=
  u.comp (freeAFTypeFst g₁ g₂) + v.comp (freeAFTypeSnd g₁ g₂)

private lemma freeAFTypeCoprod_apply {g₁ g₂ : ℕ → ℕ} {M : GradedAModule}
    (u : AHom (freeAFType g₁) M) (v : AHom (freeAFType g₂) M) (t : ℕ)
    (x : (freeAFType (addMult g₁ g₂)).carrier t) :
    (freeAFTypeCoprod u v).toFun t x =
      u.toFun t ((freeAFTypeFst g₁ g₂).toFun t x) + v.toFun t ((freeAFTypeSnd g₁ g₂).toFun t x) := rfl

private lemma freeAFTypeHomEquiv_symm_gen {g : ℕ → ℕ} {N : GradedAModule}
    (F : ∀ d, Fin (g d) → N.carrier d) (d : ℕ) (i : Fin (g d)) :
    ((freeAFTypeHomEquiv g N).symm F).toFun d (freeAFTypeGen g d i) = F d i :=
  congrFun (congrFun ((freeAFTypeHomEquiv g N).apply_symm_apply F) d) i

private lemma freeAFType_split_laws (g₁ g₂ : ℕ → ℕ) :
    (freeAFTypeFst g₁ g₂).comp (freeAFTypeInl g₁ g₂) = AHom.id _ ∧
    (freeAFTypeFst g₁ g₂).comp (freeAFTypeInr g₁ g₂) = 0 ∧
    (freeAFTypeSnd g₁ g₂).comp (freeAFTypeInl g₁ g₂) = 0 ∧
    (freeAFTypeSnd g₁ g₂).comp (freeAFTypeInr g₁ g₂) = AHom.id _ ∧
    (freeAFTypeInl g₁ g₂).comp (freeAFTypeFst g₁ g₂) +
      (freeAFTypeInr g₁ g₂).comp (freeAFTypeSnd g₁ g₂) = AHom.id _ := by
  have heq : ∀ {g : ℕ → ℕ} {N : GradedAModule} (u v : AHom (freeAFType g) N),
      (∀ d i, u.toFun d (freeAFTypeGen g d i) = v.toFun d (freeAFTypeGen g d i)) → u = v :=
    fun u v h => (freeAFTypeHomEquiv _ _).injective (funext fun d => funext fun i => h d i)
  refine ⟨heq _ _ fun d i => ?_, heq _ _ fun d j => ?_, heq _ _ fun d i => ?_,
    heq _ _ fun d j => ?_, heq _ _ fun d k => ?_⟩
  · change (freeAFTypeFst g₁ g₂).toFun d ((freeAFTypeInl g₁ g₂).toFun d _) = _
    rw [freeAFTypeInl, freeAFTypeHomEquiv_symm_gen, freeAFTypeFst, freeAFTypeHomEquiv_symm_gen, Fin.addCases_left]; rfl
  · change (freeAFTypeFst g₁ g₂).toFun d ((freeAFTypeInr g₁ g₂).toFun d _) = 0
    rw [freeAFTypeInr, freeAFTypeHomEquiv_symm_gen, freeAFTypeFst, freeAFTypeHomEquiv_symm_gen, Fin.addCases_right]
  · change (freeAFTypeSnd g₁ g₂).toFun d ((freeAFTypeInl g₁ g₂).toFun d _) = 0
    rw [freeAFTypeInl, freeAFTypeHomEquiv_symm_gen, freeAFTypeSnd, freeAFTypeHomEquiv_symm_gen, Fin.addCases_left]
  · change (freeAFTypeSnd g₁ g₂).toFun d ((freeAFTypeInr g₁ g₂).toFun d _) = _
    rw [freeAFTypeInr, freeAFTypeHomEquiv_symm_gen, freeAFTypeSnd, freeAFTypeHomEquiv_symm_gen, Fin.addCases_right]; rfl
  · change (freeAFTypeInl g₁ g₂).toFun d ((freeAFTypeFst g₁ g₂).toFun d _) +
      (freeAFTypeInr g₁ g₂).toFun d ((freeAFTypeSnd g₁ g₂).toFun d _) = _
    rw [freeAFTypeFst, freeAFTypeHomEquiv_symm_gen, freeAFTypeSnd, freeAFTypeHomEquiv_symm_gen]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left, map_zero, add_zero]; rw [freeAFTypeInl, freeAFTypeHomEquiv_symm_gen]; rfl
    · simp only [Fin.addCases_right, map_zero, zero_add]; rw [freeAFTypeInr, freeAFTypeHomEquiv_symm_gen]; rfl

private lemma fst_inl (g₁ g₂ : ℕ → ℕ) (t : ℕ) (a : (freeAFType g₁).carrier t) :
    (freeAFTypeFst g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t a) = a :=
  congrArg (fun φ : AHom _ _ => φ.toFun t a) (freeAFType_split_laws g₁ g₂).1

private lemma fst_inr (g₁ g₂ : ℕ → ℕ) (t : ℕ) (c : (freeAFType g₂).carrier t) :
    (freeAFTypeFst g₁ g₂).toFun t ((freeAFTypeInr g₁ g₂).toFun t c) = 0 :=
  congrArg (fun φ : AHom _ _ => φ.toFun t c) (freeAFType_split_laws g₁ g₂).2.1

private lemma snd_inl (g₁ g₂ : ℕ → ℕ) (t : ℕ) (a : (freeAFType g₁).carrier t) :
    (freeAFTypeSnd g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t a) = 0 :=
  congrArg (fun φ : AHom _ _ => φ.toFun t a) (freeAFType_split_laws g₁ g₂).2.2.1

private lemma snd_inr (g₁ g₂ : ℕ → ℕ) (t : ℕ) (c : (freeAFType g₂).carrier t) :
    (freeAFTypeSnd g₁ g₂).toFun t ((freeAFTypeInr g₁ g₂).toFun t c) = c :=
  congrArg (fun φ : AHom _ _ => φ.toFun t c) (freeAFType_split_laws g₁ g₂).2.2.2.1

private lemma inl_fst_add_inr_snd (g₁ g₂ : ℕ → ℕ) (t : ℕ)
    (x : (freeAFType (addMult g₁ g₂)).carrier t) :
    (freeAFTypeInl g₁ g₂).toFun t ((freeAFTypeFst g₁ g₂).toFun t x) +
      (freeAFTypeInr g₁ g₂).toFun t ((freeAFTypeSnd g₁ g₂).toFun t x) = x :=
  congrArg (fun φ : AHom _ _ => φ.toFun t x) (freeAFType_split_laws g₁ g₂).2.2.2.2

private noncomputable def splitHomEquiv (g₁ g₂ : ℕ → ℕ) (K : GradedAModule) :
    AHom (freeAFType (addMult g₁ g₂)) K ≃ₗ[ZMod 2]
      AHom (freeAFType g₁) K × AHom (freeAFType g₂) K where
  toFun φ := (φ.comp (freeAFTypeInl g₁ g₂), φ.comp (freeAFTypeInr g₁ g₂))
  invFun p := freeAFTypeCoprod p.1 p.2
  map_add' _ _ := Prod.ext (by ext _ _; rfl) (by ext _ _; rfl)
  map_smul' _ _ := Prod.ext (by ext _ _; rfl) (by ext _ _; rfl)
  left_inv φ := by
    ext t x
    change φ.toFun t ((freeAFTypeInl g₁ g₂).toFun t ((freeAFTypeFst g₁ g₂).toFun t x)) +
      φ.toFun t ((freeAFTypeInr g₁ g₂).toFun t ((freeAFTypeSnd g₁ g₂).toFun t x)) = φ.toFun t x
    rw [← map_add, inl_fst_add_inr_snd]
  right_inv := fun ⟨u, v⟩ => Prod.ext
    (by ext t x; change u.toFun t ((freeAFTypeFst g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t x)) +
          v.toFun t ((freeAFTypeSnd g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t x)) = u.toFun t x
        rw [fst_inl, snd_inl, map_zero, add_zero])
    (by ext t x; change u.toFun t ((freeAFTypeFst g₁ g₂).toFun t ((freeAFTypeInr g₁ g₂).toFun t x)) +
          v.toFun t ((freeAFTypeSnd g₁ g₂).toFun t ((freeAFTypeInr g₁ g₂).toFun t x)) = v.toFun t x
        rw [fst_inr, snd_inr, map_zero, zero_add])

/-- Short exact sequence `0 → A -ι→ B -π→ C → 0` of `GradedAModule`s. -/
structure ShortExactA (A B C : GradedAModule) where
  ι : AHom A B
  π : AHom B C
  ι_inj : ∀ t, Function.Injective (ι.toFun t)
  π_surj : ∀ t, Function.Surjective (π.toFun t)
  exact : ∀ t, LinearMap.range (ι.toFun t) = LinearMap.ker (π.toFun t)

private lemma liftFreeAFTypeMap {g : ℕ → ℕ} {M N : GradedAModule}
    (u : AHom (freeAFType g) N) (p : AHom M N)
    (hmem : ∀ d i, ∃ x : M.carrier d, p.toFun d x = u.toFun d (freeAFTypeGen g d i)) :
    ∃ v : AHom (freeAFType g) M, p.comp v = u := by
  refine ⟨(freeAFTypeHomEquiv g M).symm fun d i => (hmem d i).choose, ?_⟩
  apply (freeAFTypeHomEquiv g N).injective; funext d; funext i
  change p.toFun d (((freeAFTypeHomEquiv g M).symm fun d i => (hmem d i).choose).toFun d (freeAFTypeGen g d i)) = _
  rw [freeAFTypeHomEquiv_symm_gen]
  exact (hmem d i).choose_spec

private lemma horseshoeRes {A B C : GradedAModule} (E : ShortExactA A B C)
    (PA : GlobalFreeAResolution A) (PC : GlobalFreeAResolution C) :
    ∃ (d0B : AHom (freeAFType (addMult (PA.gens 0) (PC.gens 0))) B)
      (dB : ∀ s, AHom (freeAFType (addMult (PA.gens (s + 1)) (PC.gens (s + 1))))
        (freeAFType (addMult (PA.gens s) (PC.gens s))))
      (h : ∀ s, AHom (freeAFType (PC.gens (s + 1))) (freeAFType (PA.gens s))),
      (∀ t, Function.Surjective (d0B.toFun t)) ∧
      (∀ t, LinearMap.range ((dB 0).toFun t) = LinearMap.ker (d0B.toFun t)) ∧
      (∀ s t, LinearMap.range ((dB (s + 1)).toFun t) = LinearMap.ker ((dB s).toFun t)) ∧
      (∀ s, (dB s).comp (freeAFTypeInl (PA.gens (s + 1)) (PC.gens (s + 1))) =
        (freeAFTypeInl (PA.gens s) (PC.gens s)).comp (PA.d s)) ∧
      (∀ s, (dB s).comp (freeAFTypeInr (PA.gens (s + 1)) (PC.gens (s + 1))) =
        (freeAFTypeInl (PA.gens s) (PC.gens s)).comp (h s) +
        (freeAFTypeInr (PA.gens s) (PC.gens s)).comp (PC.d s)) := by
  obtain ⟨s0, hs0⟩ := liftFreeAFTypeMap PC.d0 E.π fun d i => E.π_surj d _
  let d0B := freeAFTypeCoprod (E.ι.comp PA.d0) s0
  have hπ_d0B : E.π.comp d0B = PC.d0.comp (freeAFTypeSnd (PA.gens 0) (PC.gens 0)) := by
    ext t x; change E.π.toFun t (E.ι.toFun t _ + s0.toFun t _) = _
    rw [map_add, LinearMap.mem_ker.mp ((E.exact t) ▸ ⟨_, rfl⟩), zero_add]
    exact congrArg (fun φ : AHom _ _ => φ.toFun t _) hs0
  have hmk : ∀ g₁ g₂ t a c,
      (freeAFTypeFst g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t a + (freeAFTypeInr g₁ g₂).toFun t c) = a ∧
      (freeAFTypeSnd g₁ g₂).toFun t ((freeAFTypeInl g₁ g₂).toFun t a + (freeAFTypeInr g₁ g₂).toFun t c) = c := fun g₁ g₂ t a c =>
    ⟨by rw [map_add, fst_inl, fst_inr, add_zero], by rw [map_add, snd_inl, snd_inr, zero_add]⟩
  have hd0B_surj : ∀ t, Function.Surjective (d0B.toFun t) := fun t b => by
    rcases PC.d0_surj t (E.π.toFun t b) with ⟨c0, hc0⟩
    have hker : b + s0.toFun t c0 ∈ LinearMap.ker (E.π.toFun t) := by
      rw [LinearMap.mem_ker, map_add,
        show E.π.toFun t (s0.toFun t c0) = PC.d0.toFun t c0 from congrArg (fun φ : AHom _ _ => φ.toFun t c0) hs0,
        hc0]; exact mod2_add_self _
    rcases (E.exact t ▸ hker : b + s0.toFun t c0 ∈ LinearMap.range (E.ι.toFun t)) with ⟨a, ha⟩
    rcases PA.d0_surj t a with ⟨a0, ha0⟩
    refine ⟨(freeAFTypeInl _ _).toFun t a0 + (freeAFTypeInr _ _).toFun t c0, ?_⟩
    change E.ι.toFun t (PA.d0.toFun t ((freeAFTypeFst _ _).toFun t _)) + s0.toFun t ((freeAFTypeSnd _ _).toFun t _) = b
    rw [(hmk _ _ t a0 c0).1, (hmk _ _ t a0 c0).2, ha0, ha, add_assoc, mod2_add_self, add_zero]
  have hl0 : ∃ h0 : AHom (freeAFType (PC.gens 1)) (freeAFType (PA.gens 0)),
      (E.ι.comp PA.d0).comp h0 = s0.comp (PC.d 0) :=
    liftFreeAFTypeMap (s0.comp (PC.d 0)) (E.ι.comp PA.d0) fun d i => by
      have hker : s0.toFun d ((PC.d 0).toFun d (freeAFTypeGen (PC.gens 1) d i)) ∈ LinearMap.ker (E.π.toFun d) := by
        rw [LinearMap.mem_ker, show E.π.toFun d (s0.toFun d _) = PC.d0.toFun d _ from
          congrArg (fun φ : AHom _ _ => φ.toFun d _) hs0]
        exact LinearMap.mem_ker.mp ((PC.exact_zero d) ▸ ⟨_, rfl⟩)
      rcases (E.exact d ▸ hker : _ ∈ LinearMap.range (E.ι.toFun d)) with ⟨a, ha⟩
      rcases PA.d0_surj d a with ⟨a0, ha0⟩
      exact ⟨a0, by change E.ι.toFun d (PA.d0.toFun d a0) = _; rw [ha0, ha]; rfl⟩
  let h0 := hl0.choose
  have hh0_eq : (E.ι.comp PA.d0).comp h0 = s0.comp (PC.d 0) := hl0.choose_spec
  have hH_exists : ∃ h : ∀ s, AHom (freeAFType (PC.gens (s + 1))) (freeAFType (PA.gens s)),
      (E.ι.comp PA.d0).comp (h 0) = s0.comp (PC.d 0) ∧
      ∀ s', (PA.d s').comp (h (s' + 1)) = (h s').comp (PC.d (s' + 1)) := by
    let nextH : ∀ s (hs : AHom (freeAFType (PC.gens (s + 1))) (freeAFType (PA.gens s))),
        (∀ d i, hs.toFun d ((PC.d (s + 1)).toFun d (freeAFTypeGen (PC.gens (s + 2)) d i)) ∈
          LinearMap.range ((PA.d s).toFun d)) →
        { h' : AHom (freeAFType (PC.gens (s + 2))) (freeAFType (PA.gens (s + 1))) //
          (PA.d s).comp h' = hs.comp (PC.d (s + 1)) } := fun s hs hmem =>
      let hl := liftFreeAFTypeMap (hs.comp (PC.d (s + 1))) (PA.d s) hmem
      ⟨hl.choose, hl.choose_spec⟩
    let hSeq : ∀ s : ℕ, { hs : AHom (freeAFType (PC.gens (s + 1))) (freeAFType (PA.gens s)) //
        ∀ d i, hs.toFun d ((PC.d (s + 1)).toFun d (freeAFTypeGen (PC.gens (s + 2)) d i)) ∈
          LinearMap.range ((PA.d s).toFun d) } :=
      Nat.rec
        ⟨h0, fun d i => by
          rw [PA.exact_zero d, LinearMap.mem_ker]; apply E.ι_inj d; rw [map_zero]
          have h1 := congrArg (fun φ : AHom _ _ => φ.toFun d ((PC.d 1).toFun d (freeAFTypeGen (PC.gens 2) d i))) hh0_eq
          have h0c : (PC.d 0).toFun d ((PC.d 1).toFun d (freeAFTypeGen (PC.gens 2) d i)) = 0 :=
            LinearMap.mem_ker.mp ((PC.exact_succ 0 d) ▸ ⟨_, rfl⟩)
          exact h1.trans (by change s0.toFun d ((PC.d 0).toFun d _) = 0; rw [h0c, map_zero])⟩
        fun s' prev =>
          ⟨(nextH s' prev.1 prev.2).1, fun d i => by
            rw [PA.exact_succ s' d, LinearMap.mem_ker]
            have h1 := congrArg (fun φ : AHom _ _ => φ.toFun d ((PC.d (s' + 2)).toFun d (freeAFTypeGen (PC.gens (s' + 3)) d i)))
              (nextH s' prev.1 prev.2).2
            have h0c : (PC.d (s' + 1)).toFun d ((PC.d (s' + 2)).toFun d (freeAFTypeGen (PC.gens (s' + 3)) d i)) = 0 :=
              LinearMap.mem_ker.mp ((PC.exact_succ (s' + 1) d) ▸ ⟨_, rfl⟩)
            exact h1.trans (by change prev.1.toFun d ((PC.d (s' + 1)).toFun d _) = 0; rw [h0c, map_zero])⟩
    exact ⟨fun s => (hSeq s).1, hh0_eq, fun s' => (nextH s' (hSeq s').1 (hSeq s').2).2⟩
  obtain ⟨h, hh0_eq', hh_succ⟩ := hH_exists
  let dB : ∀ s, AHom (freeAFType (addMult (PA.gens (s + 1)) (PC.gens (s + 1))))
      (freeAFType (addMult (PA.gens s) (PC.gens s))) := fun s =>
    freeAFTypeCoprod ((freeAFTypeInl _ _).comp (PA.d s))
      ((freeAFTypeInl _ _).comp (h s) + (freeAFTypeInr _ _).comp (PC.d s))
  have hdB_fst : ∀ s t x, (freeAFTypeFst (PA.gens s) (PC.gens s)).toFun t ((dB s).toFun t x) =
      (PA.d s).toFun t ((freeAFTypeFst _ _).toFun t x) + (h s).toFun t ((freeAFTypeSnd _ _).toFun t x) := fun s t x => by
    dsimp only [dB]; rw [freeAFTypeCoprod_apply]
    change (freeAFTypeFst (PA.gens s) (PC.gens s)).toFun t
      ((freeAFTypeInl (PA.gens s) (PC.gens s)).toFun t ((PA.d s).toFun t ((freeAFTypeFst _ _).toFun t x)) +
      ((freeAFTypeInl (PA.gens s) (PC.gens s)).toFun t ((h s).toFun t ((freeAFTypeSnd _ _).toFun t x)) +
       (freeAFTypeInr (PA.gens s) (PC.gens s)).toFun t ((PC.d s).toFun t ((freeAFTypeSnd _ _).toFun t x)))) = _
    rw [map_add, map_add, fst_inl, fst_inl, fst_inr, add_zero]
  have hdB_snd : ∀ s t x, (freeAFTypeSnd (PA.gens s) (PC.gens s)).toFun t ((dB s).toFun t x) =
      (PC.d s).toFun t ((freeAFTypeSnd _ _).toFun t x) := fun s t x => by
    dsimp only [dB]; rw [freeAFTypeCoprod_apply]
    change (freeAFTypeSnd (PA.gens s) (PC.gens s)).toFun t
      ((freeAFTypeInl (PA.gens s) (PC.gens s)).toFun t ((PA.d s).toFun t ((freeAFTypeFst _ _).toFun t x)) +
      ((freeAFTypeInl (PA.gens s) (PC.gens s)).toFun t ((h s).toFun t ((freeAFTypeSnd _ _).toFun t x)) +
       (freeAFTypeInr (PA.gens s) (PC.gens s)).toFun t ((PC.d s).toFun t ((freeAFTypeSnd _ _).toFun t x)))) = _
    rw [map_add, map_add, snd_inl, snd_inl, snd_inr, zero_add, zero_add]
  have hexact0 : ∀ t, LinearMap.range ((dB 0).toFun t) = LinearMap.ker (d0B.toFun t) := fun t => by
    ext x; constructor
    · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]
      change E.ι.toFun t (PA.d0.toFun t ((freeAFTypeFst _ _).toFun t ((dB 0).toFun t y))) +
        s0.toFun t ((freeAFTypeSnd _ _).toFun t ((dB 0).toFun t y)) = 0
      rw [hdB_fst, hdB_snd, map_add, map_add]
      have hA0 : PA.d0.toFun t ((PA.d 0).toFun t ((freeAFTypeFst _ _).toFun t y)) = 0 :=
        LinearMap.mem_ker.mp ((PA.exact_zero t) ▸ LinearMap.mem_range_self _ _)
      have hh0 := congrArg (fun φ : AHom _ _ => φ.toFun t ((freeAFTypeSnd _ _).toFun t y)) hh0_eq'
      rw [hA0, map_zero, zero_add, show E.ι.toFun t (PA.d0.toFun t ((h 0).toFun t _)) = _ from hh0]
      exact mod2_add_self _
    · intro hx; rw [LinearMap.mem_ker] at hx
      have hπx : (freeAFTypeSnd _ _).toFun t x ∈ LinearMap.ker (PC.d0.toFun t) :=
        LinearMap.mem_ker.mpr ((congrArg (fun φ : AHom _ _ => φ.toFun t x) hπ_d0B).symm.trans
          (by change E.π.toFun t (d0B.toFun t x) = 0; rw [hx, map_zero]))
      rcases (PC.exact_zero t ▸ hπx : _ ∈ LinearMap.range ((PC.d 0).toFun t)) with ⟨c1, hc1⟩
      have hkerA : (freeAFTypeFst _ _).toFun t x + (h 0).toFun t c1 ∈ LinearMap.ker (PA.d0.toFun t) := by
        rw [LinearMap.mem_ker]; apply E.ι_inj t; rw [map_zero, map_add, map_add]
        have hh0 : E.ι.toFun t (PA.d0.toFun t ((h 0).toFun t c1)) = s0.toFun t ((PC.d 0).toFun t c1) :=
          congrArg (fun φ : AHom _ _ => φ.toFun t c1) hh0_eq'
        rw [hh0, hc1]; exact hx
      rcases (PA.exact_zero t ▸ hkerA : _ ∈ LinearMap.range ((PA.d 0).toFun t)) with ⟨a1, ha1⟩
      refine ⟨(freeAFTypeInl _ _).toFun t a1 + (freeAFTypeInr _ _).toFun t c1, ?_⟩
      rw [← inl_fst_add_inr_snd _ _ t x, ← inl_fst_add_inr_snd _ _ t ((dB 0).toFun t _), hdB_fst, hdB_snd,
        (hmk _ _ t a1 c1).1, (hmk _ _ t a1 c1).2, ha1, hc1, add_assoc, mod2_add_self, add_zero]
  have hexactS : ∀ s t, LinearMap.range ((dB (s + 1)).toFun t) = LinearMap.ker ((dB s).toFun t) := fun s t => by
    ext x; constructor
    · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker, ← inl_fst_add_inr_snd _ _ t ((dB s).toFun t _)]
      rw [hdB_fst s, hdB_snd s, hdB_fst (s + 1), hdB_snd (s + 1), map_add]
      have hA0 : (PA.d s).toFun t ((PA.d (s + 1)).toFun t ((freeAFTypeFst _ _).toFun t y)) = 0 :=
        LinearMap.mem_ker.mp ((PA.exact_succ s t) ▸ LinearMap.mem_range_self _ _)
      have hC0 : (PC.d s).toFun t ((PC.d (s + 1)).toFun t ((freeAFTypeSnd _ _).toFun t y)) = 0 :=
        LinearMap.mem_ker.mp ((PC.exact_succ s t) ▸ LinearMap.mem_range_self _ _)
      have hh : (PA.d s).toFun t ((h (s + 1)).toFun t ((freeAFTypeSnd _ _).toFun t y)) =
          (h s).toFun t ((PC.d (s + 1)).toFun t ((freeAFTypeSnd _ _).toFun t y)) :=
        congrArg (fun φ : AHom _ _ => φ.toFun t ((freeAFTypeSnd _ _).toFun t y)) (hh_succ s)
      rw [map_add, hA0, hC0, zero_add, hh, ← map_add, mod2_add_self, map_zero, map_zero, add_zero]
    · intro hx; rw [LinearMap.mem_ker] at hx
      have hC : (freeAFTypeSnd _ _).toFun t x ∈ LinearMap.ker ((PC.d s).toFun t) :=
        LinearMap.mem_ker.mpr (by rw [← hdB_snd s t x, hx, map_zero])
      rcases (PC.exact_succ s t ▸ hC : _ ∈ LinearMap.range ((PC.d (s + 1)).toFun t)) with ⟨c', hc'⟩
      have hA : (freeAFTypeFst _ _).toFun t x + (h (s + 1)).toFun t c' ∈ LinearMap.ker ((PA.d s).toFun t) := by
        rw [LinearMap.mem_ker, map_add]
        have hh : (PA.d s).toFun t ((h (s + 1)).toFun t c') = (h s).toFun t ((PC.d (s + 1)).toFun t c') :=
          congrArg (fun φ : AHom _ _ => φ.toFun t c') (hh_succ s)
        rw [hh, hc']
        have hfst0 := hdB_fst s t x; rw [hx, map_zero] at hfst0; exact hfst0.symm
      rcases (PA.exact_succ s t ▸ hA : _ ∈ LinearMap.range ((PA.d (s + 1)).toFun t)) with ⟨a', ha'⟩
      refine ⟨(freeAFTypeInl _ _).toFun t a' + (freeAFTypeInr _ _).toFun t c', ?_⟩
      rw [← inl_fst_add_inr_snd _ _ t x, ← inl_fst_add_inr_snd _ _ t ((dB (s + 1)).toFun t _), hdB_fst, hdB_snd,
        (hmk _ _ t a' c').1, (hmk _ _ t a' c').2, ha', hc', add_assoc, mod2_add_self, add_zero]
  refine ⟨d0B, dB, h, hd0B_surj, hexact0, hexactS, fun s => ?_, fun s => ?_⟩
  · ext t x
    change (freeAFTypeInl _ _).toFun t ((PA.d s).toFun t ((freeAFTypeFst _ _).toFun t ((freeAFTypeInl _ _).toFun t x))) +
      (((freeAFTypeInl _ _).comp (h s) + (freeAFTypeInr _ _).comp (PC.d s)).toFun t
        ((freeAFTypeSnd _ _).toFun t ((freeAFTypeInl _ _).toFun t x))) = _
    rw [fst_inl, snd_inl, map_zero, add_zero]; rfl
  · ext t x
    change (freeAFTypeInl _ _).toFun t ((PA.d s).toFun t ((freeAFTypeFst _ _).toFun t ((freeAFTypeInr _ _).toFun t x))) +
      (((freeAFTypeInl _ _).comp (h s) + (freeAFTypeInr _ _).comp (PC.d s)).toFun t
        ((freeAFTypeSnd _ _).toFun t ((freeAFTypeInr _ _).toFun t x))) = _
    rw [fst_inr, snd_inr, map_zero, map_zero, zero_add]

/-- **Long Exact Sequence in `globalResExt`:** for any short exact sequence `0 → A → B → C → 0`,
`Ext^{s,t}(C, 𝔽₂) -α→ Ext^{s,t}(B, 𝔽₂) -β→ Ext^{s,t}(A, 𝔽₂) -δ→ Ext^{s+1,t}(C, 𝔽₂)` is exact. -/
theorem globalResExt_les {A B C : GradedAModule} (E : ShortExactA A B C)
    (PA : GlobalFreeAResolution A) (PB : GlobalFreeAResolution B) (PC : GlobalFreeAResolution C)
    (t : ℕ) :
    ∃ (α : ∀ s, globalResExt PC trivialAModule s t →ₗ[ZMod 2] globalResExt PB trivialAModule s t)
      (β : ∀ s, globalResExt PB trivialAModule s t →ₗ[ZMod 2] globalResExt PA trivialAModule s t)
      (δ : ∀ s, globalResExt PA trivialAModule s t →ₗ[ZMod 2] globalResExt PC trivialAModule (s + 1) t),
      Function.Injective (α 0) ∧
      (∀ s, LinearMap.range (α s) = LinearMap.ker (β s)) ∧
      (∀ s, LinearMap.range (β s) = LinearMap.ker (δ s)) ∧
      (∀ s, LinearMap.range (δ s) = LinearMap.ker (α (s + 1))) := by
  obtain ⟨d0B, dB, h, hd0B, hex0, hexS, hd_inl, hd_inr⟩ := horseshoeRes E PA PC
  let PB' : GlobalFreeAResolution B :=
    { gens := fun s => addMult (PA.gens s) (PC.gens s), d0 := d0B, d := dB,
      d0_surj := hd0B, exact_zero := hex0, exact_succ := hexS }
  let K := suspendA t trivialAModule
  have hdiff : ∀ s (φ : AHom (freeAFType (PB'.gens s)) K),
      (splitHomEquiv (PA.gens (s + 1)) (PC.gens (s + 1)) K) (φ.comp (PB'.d s)) =
        ((φ.comp (freeAFTypeInl _ _)).comp (PA.d s),
         (φ.comp (freeAFTypeInl _ _)).comp (h s) + (φ.comp (freeAFTypeInr _ _)).comp (PC.d s)) := fun s φ =>
    Prod.ext (by ext d x; exact congrArg (fun u : AHom _ _ => φ.toFun d (u.toFun d x)) (hd_inl s))
      (by ext d x; exact (congrArg (fun u : AHom _ _ => φ.toFun d (u.toFun d x)) (hd_inr s)).trans (map_add _ _ _))
  have hker_iff : ∀ s (u : AHom (freeAFType (PA.gens s)) K) (v : AHom (freeAFType (PC.gens s)) K),
      (splitHomEquiv _ _ K).symm (u, v) ∈ globalResExtKer PB' trivialAModule s t ↔
        u.comp (PA.d s) = 0 ∧ u.comp (h s) + v.comp (PC.d s) = 0 := fun s u v => by
    rw [globalResExtKer, LinearMap.mem_ker]
    change ((splitHomEquiv _ _ K).symm (u, v)).comp (PB'.d s) = 0 ↔ _
    rw [← (splitHomEquiv _ _ K).map_eq_zero_iff, hdiff]
    have hsp := (splitHomEquiv (PA.gens s) (PC.gens s) K).apply_symm_apply (u, v)
    rw [show ((splitHomEquiv _ _ K).symm (u, v)).comp (freeAFTypeInl _ _) = u from congrArg Prod.fst hsp,
      show ((splitHomEquiv _ _ K).symm (u, v)).comp (freeAFTypeInr _ _) = v from congrArg Prod.snd hsp,
      Prod.mk_eq_zero]
  have hdh_comp : ∀ s (u : AHom (freeAFType (PA.gens s)) K),
      (u.comp (PA.d s)).comp (h (s + 1)) = (u.comp (h s)).comp (PC.d (s + 1)) := fun s u => by
    have hdd : (((splitHomEquiv _ _ K).symm (u, 0)).comp (PB'.d s)).comp (PB'.d (s + 1)) = 0 := by
      ext d x; change _ = 0
      exact congrArg (((splitHomEquiv _ _ K).symm (u, 0)).toFun d)
        (LinearMap.mem_ker.mp ((PB'.exact_succ s d) ▸ ⟨_, rfl⟩)) |>.trans (map_zero _)
    have h2 : (splitHomEquiv (PA.gens (s + 2)) (PC.gens (s + 2)) K
        ((((splitHomEquiv _ _ K).symm (u, 0)).comp (PB'.d s)).comp (PB'.d (s + 1)))).2 = 0 := by
      rw [hdd, map_zero]; rfl
    rw [hdiff (s + 1)] at h2
    have h1 := hdiff s ((splitHomEquiv _ _ K).symm (u, 0))
    have hsp := (splitHomEquiv (PA.gens s) (PC.gens s) K).apply_symm_apply (u, 0)
    rw [show ((splitHomEquiv _ _ K).symm (u, 0)).comp (freeAFTypeInl _ _) = u from congrArg Prod.fst hsp,
      show ((splitHomEquiv _ _ K).symm (u, 0)).comp (freeAFTypeInr _ _) = 0 from congrArg Prod.snd hsp] at h1
    have h1a : (((splitHomEquiv _ _ K).symm (u, 0)).comp (PB'.d s)).comp (freeAFTypeInl _ _) = u.comp (PA.d s) :=
      congrArg Prod.fst h1
    have h1b : (((splitHomEquiv _ _ K).symm (u, 0)).comp (PB'.d s)).comp (freeAFTypeInr _ _) = u.comp (h s) := by
      have h0c : (0 : AHom _ K).comp (PC.d s) = 0 := by ext _ _; rfl
      have hsnd := congrArg Prod.snd h1; rw [h0c, add_zero] at hsnd; exact hsnd
    dsimp only at h2; rw [h1a, h1b] at h2
    exact mod2_add_eq_zero.mp h2
  let α' : ∀ s, globalResExt PC trivialAModule s t →ₗ[ZMod 2] globalResExt PB' trivialAModule s t := fun s =>
    Submodule.mapQ _ _
      { toFun := fun v => ⟨(splitHomEquiv _ _ K).symm (0, v.1),
          (hker_iff s 0 v.1).mpr ⟨by ext _ _; rfl, by
            ext d x; change (0 : K.carrier d) + (v.1.comp (PC.d s)).toFun d x = 0
            rw [show v.1.comp (PC.d s) = 0 from v.2]; rfl⟩⟩
        map_add' := fun x y => Subtype.ext <| by
          change (splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, x.1 + y.1) =
            (splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, x.1) +
            (splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, y.1)
          rw [← map_add]; simp
        map_smul' := fun r x => Subtype.ext <| by
          change (splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, r • x.1) =
            r • (splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, x.1)
          rw [← map_smul]; simp }
      (by
        rintro ⟨v, _⟩ hmem; cases s with
        | zero =>
          rw [Submodule.mem_comap] at hmem ⊢
          have hv0 : v = 0 := hmem
          change (splitHomEquiv (PA.gens 0) (PC.gens 0) K).symm (0, v) = 0
          rw [hv0]; exact map_zero _
        | succ s' =>
          rcases hmem with ⟨η, rfl⟩
          refine ⟨(splitHomEquiv _ _ K).symm (0, η), (splitHomEquiv _ _ K).injective ?_⟩
          change splitHomEquiv _ _ K (((splitHomEquiv _ _ K).symm (0, η)).comp (PB'.d s')) =
            splitHomEquiv _ _ K ((splitHomEquiv _ _ K).symm (0, η.comp (PC.d s')))
          rw [LinearEquiv.apply_symm_apply, hdiff]
          have hsp := (splitHomEquiv (PA.gens s') (PC.gens s') K).apply_symm_apply (0, η)
          rw [show ((splitHomEquiv _ _ K).symm (0, η)).comp (freeAFTypeInl _ _) = 0 from congrArg Prod.fst hsp,
            show ((splitHomEquiv _ _ K).symm (0, η)).comp (freeAFTypeInr _ _) = η from congrArg Prod.snd hsp]
          exact Prod.ext (by ext _ _; rfl) (by
            have h0c : (0 : AHom _ K).comp (h s') = 0 := by ext _ _; rfl
            rw [h0c, zero_add]))
  let β' : ∀ s, globalResExt PB' trivialAModule s t →ₗ[ZMod 2] globalResExt PA trivialAModule s t := fun s =>
    Submodule.mapQ _ _
      { toFun := fun φ => ⟨φ.1.comp (freeAFTypeInl _ _), by
          have := congrArg (fun z => (splitHomEquiv _ _ K z).1) (show φ.1.comp (PB'.d s) = 0 from φ.2)
          rw [map_zero, hdiff] at this; exact this⟩
        map_add' := fun _ _ => Subtype.ext (by ext _ _; rfl)
        map_smul' := fun _ _ => Subtype.ext (by ext _ _; rfl) }
      (by
        rintro ⟨φ, _⟩ hmem; cases s with
        | zero =>
          rw [Submodule.mem_comap] at hmem ⊢; change φ = 0 at hmem; change φ.comp _ = 0; rw [hmem]; ext _ _; rfl
        | succ s' => rcases hmem with ⟨η, rfl⟩; exact ⟨η.comp (freeAFTypeInl _ _), (congrArg Prod.fst (hdiff s' η)).symm⟩)
  let δ' : ∀ s, globalResExt PA trivialAModule s t →ₗ[ZMod 2] globalResExt PC trivialAModule (s + 1) t := fun s =>
    Submodule.mapQ _ _
      { toFun := fun u => ⟨u.1.comp (h s), by
          rw [globalResExtKer, LinearMap.mem_ker]; change (u.1.comp (h s)).comp (PC.d (s + 1)) = 0
          rw [← hdh_comp s u.1, show u.1.comp (PA.d s) = 0 from u.2]; ext _ _; rfl⟩
        map_add' := fun _ _ => Subtype.ext (by ext _ _; rfl)
        map_smul' := fun _ _ => Subtype.ext (by ext _ _; rfl) }
      (by
        rintro ⟨u, _⟩ hmem; cases s with
        | zero =>
          rw [Submodule.mem_comap] at hmem ⊢
          have hu0 : u = 0 := hmem
          exact ⟨0, by change (0 : AHom _ K).comp (PC.d 0) = u.comp (h 0); rw [hu0]; ext _ _; rfl⟩
        | succ s' => rcases hmem with ⟨η, rfl⟩; exact ⟨η.comp (h s'), (hdh_comp s' η).symm⟩)
  have hα0 : Function.Injective (α' 0) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    refine Submodule.Quotient.induction_on _ x (fun v hx => ?_) hx
    rw [Submodule.Quotient.mk_eq_zero]; change v.1 = 0
    change Submodule.Quotient.mk _ = (0 : globalResExt PB' trivialAModule 0 t) at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    have h0 : (splitHomEquiv (PA.gens 0) (PC.gens 0) K).symm (0, v.1) = 0 := hx
    have h1 : ((0 : AHom (freeAFType (PA.gens 0)) K), v.1) = (0, 0) := by
      have := congrArg (splitHomEquiv (PA.gens 0) (PC.gens 0) K) h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this
      exact this
    exact congrArg Prod.snd h1
  have hαβ : ∀ s, LinearMap.range (α' s) = LinearMap.ker (β' s) := fun s => by
    ext x; induction x using Quotient.inductionOn' with | h φ =>
      constructor
      · rintro ⟨y, hy⟩; induction y using Quotient.inductionOn' with | h v =>
          rw [LinearMap.mem_ker, ← hy]; change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          have h0 : ((splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, v.1)).comp (freeAFTypeInl _ _) = 0 :=
            congrArg Prod.fst ((splitHomEquiv (PA.gens s) (PC.gens s) K).apply_symm_apply (0, v.1))
          change ((splitHomEquiv (PA.gens s) (PC.gens s) K).symm (0, v.1)).comp (freeAFTypeInl _ _) ∈
            globalResExtBdry PA trivialAModule s t
          rw [h0]; exact Submodule.zero_mem _
      · intro hx; rw [LinearMap.mem_ker] at hx
        change Submodule.Quotient.mk _ = 0 at hx; rw [Submodule.Quotient.mk_eq_zero] at hx
        set u := φ.1.comp (freeAFTypeInl _ _); set v := φ.1.comp (freeAFTypeInr _ _)
        have hφ_eq : φ.1 = (splitHomEquiv _ _ K).symm (u, v) := ((splitHomEquiv _ _ K).symm_apply_apply φ.1).symm
        have hφk := (hker_iff s u v).mp (hφ_eq ▸ φ.2)
        cases s with
        | zero =>
          have hu0 : u = 0 := hx
          refine ⟨Submodule.Quotient.mk ⟨v, by
            rw [globalResExtKer, LinearMap.mem_ker]; change v.comp (PC.d 0) = 0
            have h0c : u.comp (h 0) = 0 := by rw [hu0]; ext _ _; rfl
            have h2 := hφk.2; rw [h0c] at h2; exact (zero_add _).symm.trans h2⟩, ?_⟩
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext
          change (splitHomEquiv (PA.gens 0) (PC.gens 0) K).symm (0, v) = φ.1
          rw [hφ_eq, hu0]
        | succ s' =>
          rcases hx with ⟨η, hη⟩
          have hv' : v + η.comp (h s') ∈ globalResExtKer PC trivialAModule (s' + 1) t := by
            rw [globalResExtKer, LinearMap.mem_ker]
            have h1 : (v + η.comp (h s')).comp (PC.d (s' + 1)) = v.comp (PC.d (s' + 1)) + (η.comp (h s')).comp (PC.d (s' + 1)) := by
              ext _ _; rfl
            change (v + η.comp (h s')).comp (PC.d (s' + 1)) = 0
            rw [h1, ← hdh_comp s' η, show η.comp (PA.d s') = u from hη]
            exact (add_comm _ _).trans hφk.2
          refine ⟨Submodule.Quotient.mk ⟨v + η.comp (h s'), hv'⟩, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
          rw [Submodule.Quotient.eq, Submodule.mem_comap]
          refine ⟨(splitHomEquiv _ _ K).symm (η, 0), (splitHomEquiv _ _ K).injective ?_⟩
          change splitHomEquiv _ _ K (((splitHomEquiv _ _ K).symm (η, 0)).comp (PB'.d s')) =
            splitHomEquiv _ _ K ((splitHomEquiv _ _ K).symm (0, v + η.comp (h s')) - φ.1)
          rw [hdiff, map_sub, LinearEquiv.apply_symm_apply, show splitHomEquiv _ _ K φ.1 = (u, v) from rfl]
          have hsp := (splitHomEquiv (PA.gens s') (PC.gens s') K).apply_symm_apply (η, 0)
          rw [show ((splitHomEquiv _ _ K).symm (η, 0)).comp (freeAFTypeInl _ _) = η from congrArg Prod.fst hsp,
            show ((splitHomEquiv _ _ K).symm (η, 0)).comp (freeAFTypeInr _ _) = 0 from congrArg Prod.snd hsp]
          exact Prod.ext (by
              have hη' : η.comp (PA.d s') = u := hη
              change η.comp (PA.d s') = 0 - u
              rw [hη', sub_eq_add_neg, mod2_neg, zero_add])
            (by
              have h0c : (0 : AHom _ K).comp (PC.d s') = 0 := by ext _ _; rfl
              change η.comp (h s') + (0 : AHom _ K).comp (PC.d s') = (v + η.comp (h s')) - v
              rw [h0c, add_zero]
              ext d x; change (η.comp (h s')).toFun d x = (v.toFun d x + (η.comp (h s')).toFun d x) - v.toFun d x
              rw [sub_eq_add_neg, mod2_neg, add_comm (v.toFun d x), add_assoc, mod2_add_self, add_zero])
  have hβδ : ∀ s, LinearMap.range (β' s) = LinearMap.ker (δ' s) := fun s => by
    ext x; induction x using Quotient.inductionOn' with | h u =>
      constructor
      · rintro ⟨y, hy⟩; induction y using Quotient.inductionOn' with | h φ =>
          rw [LinearMap.mem_ker, ← hy]; change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          have hφk := (hker_iff s (φ.1.comp (freeAFTypeInl _ _)) (φ.1.comp (freeAFTypeInr _ _))).mp
            (by change (splitHomEquiv _ _ K).symm (splitHomEquiv _ _ K φ.1) ∈ _; rw [LinearEquiv.symm_apply_apply]; exact φ.2)
          exact ⟨φ.1.comp (freeAFTypeInr _ _), (mod2_add_eq_zero.mp hφk.2).symm⟩
      · intro hx; rw [LinearMap.mem_ker] at hx
        change Submodule.Quotient.mk _ = 0 at hx; rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
        rcases hx with ⟨v, hv⟩
        refine ⟨Submodule.Quotient.mk ⟨(splitHomEquiv _ _ K).symm (u.1, v),
          (hker_iff s u.1 v).mpr ⟨u.2, by rw [show v.comp (PC.d s) = u.1.comp (h s) from hv]; exact mod2_add_self _⟩⟩,
          congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.fst ((splitHomEquiv _ _ K).apply_symm_apply (u.1, v))))⟩
  have hδα : ∀ s, LinearMap.range (δ' s) = LinearMap.ker (α' (s + 1)) := fun s => by
    ext x; induction x using Quotient.inductionOn' with | h v =>
      constructor
      · rintro ⟨y, hy⟩; induction y using Quotient.inductionOn' with | h u =>
          rw [LinearMap.mem_ker, ← hy]; change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          refine ⟨(splitHomEquiv _ _ K).symm (u.1, 0), (splitHomEquiv _ _ K).injective ?_⟩
          change splitHomEquiv _ _ K (((splitHomEquiv _ _ K).symm (u.1, 0)).comp (PB'.d s)) =
            splitHomEquiv _ _ K ((splitHomEquiv _ _ K).symm (0, u.1.comp (h s)))
          rw [hdiff, LinearEquiv.apply_symm_apply]
          have hsp := (splitHomEquiv (PA.gens s) (PC.gens s) K).apply_symm_apply (u.1, 0)
          rw [show ((splitHomEquiv _ _ K).symm (u.1, 0)).comp (freeAFTypeInl _ _) = u.1 from congrArg Prod.fst hsp,
            show ((splitHomEquiv _ _ K).symm (u.1, 0)).comp (freeAFTypeInr _ _) = 0 from congrArg Prod.snd hsp]
          exact Prod.ext u.2 (by
            have h0c : (0 : AHom _ K).comp (PC.d s) = 0 := by ext _ _; rfl
            rw [h0c, add_zero])
      · intro hx; rw [LinearMap.mem_ker] at hx
        change Submodule.Quotient.mk _ = 0 at hx; rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
        rcases hx with ⟨η, hη⟩
        have hη_sp : splitHomEquiv (PA.gens (s + 1)) (PC.gens (s + 1)) K (η.comp (PB'.d s)) =
            splitHomEquiv (PA.gens (s + 1)) (PC.gens (s + 1)) K ((splitHomEquiv _ _ K).symm (0, v.1)) :=
          congrArg (splitHomEquiv _ _ K) hη
        rw [hdiff, LinearEquiv.apply_symm_apply] at hη_sp
        refine ⟨Submodule.Quotient.mk ⟨η.comp (freeAFTypeInl _ _), congrArg Prod.fst hη_sp⟩, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq, Submodule.mem_comap]
        refine ⟨η.comp (freeAFTypeInr _ _), ?_⟩
        have h2 : (η.comp (freeAFTypeInl _ _)).comp (h s) + (η.comp (freeAFTypeInr _ _)).comp (PC.d s) = v.1 :=
          congrArg Prod.snd hη_sp
        ext d x; have h2x := congrArg (fun φ : AHom _ _ => φ.toFun d x) h2
        change ((η.comp (freeAFTypeInr _ _)).comp (PC.d s)).toFun d x =
          ((η.comp (freeAFTypeInl _ _)).comp (h s)).toFun d x - v.1.toFun d x
        rw [sub_eq_add_neg, mod2_neg, ← h2x]
        change _ = ((η.comp (freeAFTypeInl _ _)).comp (h s)).toFun d x +
          (((η.comp (freeAFTypeInl _ _)).comp (h s)).toFun d x + ((η.comp (freeAFTypeInr _ _)).comp (PC.d s)).toFun d x)
        rw [← add_assoc, mod2_add_self, zero_add]
  let eB : ∀ s, globalResExt PB' trivialAModule s t ≃ₗ[ZMod 2] globalResExt PB trivialAModule s t :=
    fun s => global_ext_resolution_independent PB' PB trivialAModule s t
  refine ⟨fun s => (eB s).toLinearMap.comp (α' s), fun s => (β' s).comp (eB s).symm.toLinearMap, δ',
    (eB 0).injective.comp hα0, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [LinearMap.range_comp, hαβ s]; ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy, hye⟩ => by rw [← hye, (eB s).symm_apply_apply]; exact hy,
           fun hx => ⟨(eB s).symm x, hx, (eB s).apply_symm_apply x⟩⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hβδ s]
  · rw [hδα s]; ext x; simp [LinearMap.mem_ker]

end SymmetryPhysics.Topology.GeometricBordism
