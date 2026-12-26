/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtLES

/-!
# Truncation Invariance and Suspension Shift for `Ext` over `𝒜`

Builds on `SteenrodExtLES` to prove:
1. `linearEquiv_of_exact_subsingleton`: exactness isomorphism when flanking terms vanish.
2. `globalResExt_equiv_of_bijective_below`: any `f : AHom N M` bijective in degrees `< K`
   induces `Ext_𝒜^{s,t}(N, 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s,t}(M, 𝔽₂)` whenever `t + 1 < s + K`
   (or `s = 0 ∧ t < K`).
3. `globalResExt_suspendA_equiv`: suspension shift
   `Ext_𝒜^{s, t + k}(Σ^k M, 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s, t}(M, 𝔽₂)`.
4. `steenrodExtTruncation_sanity`: concrete verification on `Σ⁴ 𝒜`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-- Exactness isomorphism `V ≃ₗ W` from `U -f→ V -g→ W -h→ X` with `U, X` subsingletons. -/
noncomputable def linearEquiv_of_exact_subsingleton
    {U V W X : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup X] [Module (ZMod 2) X]
    (f : U →ₗ[ZMod 2] V) (g : V →ₗ[ZMod 2] W) (h : W →ₗ[ZMod 2] X)
    (h1 : LinearMap.range f = LinearMap.ker g) (h2 : LinearMap.range g = LinearMap.ker h)
    [Subsingleton U] [Subsingleton X] : V ≃ₗ[ZMod 2] W :=
  LinearEquiv.ofBijective g
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [← h1, eq_bot_iff]; rintro _ ⟨u, rfl⟩; rw [Subsingleton.elim u 0, map_zero]; exact Submodule.zero_mem _),
     LinearMap.range_eq_top.mp (by rw [h2, eq_top_iff]; intro w _; exact Subsingleton.elim _ 0)⟩

private noncomputable def shortExact_ext_left_equiv {A B C : GradedAModule}
    (E : ShortExactA A B C) (PA : GlobalFreeAResolution A) (PB : GlobalFreeAResolution B)
    (PC : GlobalFreeAResolution C) {K : ℕ} (hconn : ∀ d < K, Subsingleton (A.carrier d))
    (s t : ℕ) (hst : t + 1 < s + K ∨ (s = 0 ∧ t < K)) :
    globalResExt PC trivialAModule s t ≃ₗ[ZMod 2] globalResExt PB trivialAModule s t := by
  have hL := globalResExt_les E PA PB PC t
  let α := hL.choose; let β := hL.choose_spec.choose; let δ := hL.choose_spec.choose_spec.choose
  have hE := hL.choose_spec.choose_spec.choose_spec
  cases s with
  | zero =>
    haveI := globalResExt_subsingleton_of_connected PA hconn 0 t (by omega)
    exact LinearEquiv.ofBijective (α 0) ⟨hE.1, LinearMap.range_eq_top.mp (by
      rw [hE.2.1 0, eq_top_iff]; intro x _; exact Subsingleton.elim _ 0)⟩
  | succ s' =>
    haveI := globalResExt_subsingleton_of_connected PA hconn s' t (by omega)
    haveI := globalResExt_subsingleton_of_connected PA hconn (s' + 1) t (by omega)
    exact linearEquiv_of_exact_subsingleton (δ s') (α (s' + 1)) (β (s' + 1)) (hE.2.2.2 s') (hE.2.1 (s' + 1))

private noncomputable def shortExact_ext_right_equiv {A B C : GradedAModule}
    (E : ShortExactA A B C) (PA : GlobalFreeAResolution A) (PB : GlobalFreeAResolution B)
    (PC : GlobalFreeAResolution C) {K : ℕ} (hconn : ∀ d < K, Subsingleton (C.carrier d))
    (s t : ℕ) (hst : t + 1 < s + K ∨ (s = 0 ∧ t < K)) :
    globalResExt PB trivialAModule s t ≃ₗ[ZMod 2] globalResExt PA trivialAModule s t := by
  have hL := globalResExt_les E PA PB PC t
  let α := hL.choose; let β := hL.choose_spec.choose; let δ := hL.choose_spec.choose_spec.choose
  have hE := hL.choose_spec.choose_spec.choose_spec
  haveI := globalResExt_subsingleton_of_connected PC hconn s t (by omega)
  haveI := globalResExt_subsingleton_of_connected PC hconn (s + 1) t (by omega)
  exact linearEquiv_of_exact_subsingleton (α s) (β s) (δ s) (hE.2.1 s) (hE.2.2.1 s)

/-- **Truncation invariance of `globalResExt`:** if `f : AHom N M` is bijective in degrees `< K`,
then `Ext_𝒜^{s,t}(N, 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s,t}(M, 𝔽₂)` whenever `t + 1 < s + K` (or `s = 0 ∧ t < K`). -/
noncomputable def globalResExt_equiv_of_bijective_below {N M : GradedAModule}
    (P : GlobalFreeAResolution N) (Q : GlobalFreeAResolution M) (f : AHom N M) {K : ℕ}
    (hbij : ∀ d < K, Function.Bijective (f.toFun d)) (s t : ℕ)
    (hst : t + 1 < s + K ∨ (s = 0 ∧ t < K)) :
    globalResExt P trivialAModule s t ≃ₗ[ZMod 2] globalResExt Q trivialAModule s t := by
  have hFinN := degreewiseFinite_of_globalFreeAResolution P
  have hFinM := degreewiseFinite_of_globalFreeAResolution Q
  let Pker := minimalGlobalRes (kerAModule f) fun d => by
    have := hFinN d; change Module.Finite (ZMod 2) (LinearMap.ker (f.toFun d)); infer_instance
  let Pim := minimalGlobalRes (imAModule f) fun d => by
    have := hFinM d; change Module.Finite (ZMod 2) (LinearMap.range (f.toFun d)); infer_instance
  let Pcok := minimalGlobalRes (cokerAModule f) fun d => by
    have := hFinM d; change Module.Finite (ZMod 2) (M.carrier d ⧸ LinearMap.range (f.toFun d)); infer_instance
  have hker_conn : ∀ d < K, Subsingleton ((kerAModule f).carrier d) := fun d hd =>
    ⟨fun x y => Subtype.ext ((hbij d hd).1 (by rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2]))⟩
  have hcok_conn : ∀ d < K, Subsingleton ((cokerAModule f).carrier d) := fun d hd =>
    ⟨fun x y => Submodule.Quotient.induction_on _ x fun a => Submodule.Quotient.induction_on _ y fun b => by
      change Submodule.Quotient.mk a = (Submodule.Quotient.mk b : M.carrier d ⧸ LinearMap.range (f.toFun d))
      rw [Submodule.Quotient.eq]; rcases (hbij d hd).2 (a - b) with ⟨u, hu⟩; exact ⟨u, hu⟩⟩
  let E1 : ShortExactA (kerAModule f) N (imAModule f) :=
    { ι := { toFun := fun d => (LinearMap.ker (f.toFun d)).subtype, map_actA := fun _ _ _ _ => rfl }
      π := { toFun := fun d => LinearMap.rangeRestrict (f.toFun d), map_actA := fun p q a x => Subtype.ext (f.map_actA p q a x) }
      ι_inj := fun _ => Subtype.val_injective, π_surj := fun d ⟨_, x, rfl⟩ => ⟨x, rfl⟩
      exact := fun d => by
        ext x; constructor
        · rintro ⟨⟨y, hy⟩, rfl⟩; exact Subtype.ext (LinearMap.mem_ker.mp hy)
        · intro hx; exact ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, rfl⟩ }
  let E2 : ShortExactA (imAModule f) M (cokerAModule f) :=
    { ι := { toFun := fun d => (LinearMap.range (f.toFun d)).subtype, map_actA := fun _ _ _ _ => rfl }
      π := { toFun := fun d => (LinearMap.range (f.toFun d)).mkQ, map_actA := fun _ _ _ _ => rfl }
      ι_inj := fun _ => Subtype.val_injective, π_surj := fun _ => Submodule.Quotient.mk_surjective _
      exact := fun d => by
        ext y; constructor
        · rintro ⟨⟨_, x, rfl⟩, rfl⟩
          change (LinearMap.range (f.toFun d)).mkQ (f.toFun d x) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
        · intro hy; change (LinearMap.range (f.toFun d)).mkQ y = 0 at hy
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
          rcases hy with ⟨x, rfl⟩; exact ⟨⟨f.toFun d x, x, rfl⟩, rfl⟩ }
  exact (shortExact_ext_left_equiv E1 Pker P Pim hker_conn s t hst).symm.trans
    (shortExact_ext_right_equiv E2 Pim Q Pcok hcok_conn s t hst).symm

/-- Shifted generator multiplicity `(shiftMult k g) d = g (d - k)` for `d ≥ k` and `0` for `d < k`. -/
def shiftMult (k : ℕ) (g : ℕ → ℕ) (d : ℕ) : ℕ := if k ≤ d then g (d - k) else 0

private noncomputable def castSteenrod {a b : ℕ} (h : a = b) :
    steenrodDeg a ≃ₗ[ZMod 2] steenrodDeg b :=
  h ▸ LinearEquiv.refl (ZMod 2) (steenrodDeg a)

private lemma castSteenrod_val {a b : ℕ} (h : a = b) (x : steenrodDeg a) :
    (castSteenrod h x).1 = x.1 := by subst h; rfl

private noncomputable def shiftFreeCarrierEquiv (k : ℕ) (g : ℕ → ℕ) (d : ℕ) :
    (freeAFType (shiftMult k g)).carrier d ≃ₗ[ZMod 2] (suspendA k (freeAFType g)).carrier d where
  toFun x := fun ⟨hk⟩ d' i =>
    have hmul : shiftMult k g (d'.1 + k) = g d'.1 := by simp [shiftMult]
    castSteenrod (show d - (d'.1 + k) = d - k - d'.1 by omega) (x ⟨d'.1 + k, by omega⟩ (finCongr hmul.symm i))
  invFun y d'' i :=
    if hk : k ≤ d''.1 then
      have hmul : shiftMult k g d''.1 = g (d''.1 - k) := by simp [shiftMult, hk]
      castSteenrod (show d - k - (d''.1 - k) = d - d''.1 by omega)
        (y ⟨by omega⟩ ⟨d''.1 - k, by omega⟩ (finCongr hmul i))
    else Fin.elim0 (finCongr (by simp [shiftMult, hk] : shiftMult k g d''.1 = 0) i)
  map_add' _ _ := funext fun _ => funext fun _ => funext fun _ => map_add _ _ _
  map_smul' c x := funext fun ⟨hk⟩ => funext fun d' => funext fun i =>
    map_smul (castSteenrod (show d - (d'.1 + k) = d - k - d'.1 by omega)) c
      (x ⟨d'.1 + k, by omega⟩ (finCongr (by simp [shiftMult] : shiftMult k g (d'.1 + k) = g d'.1).symm i))
  left_inv x := funext fun d'' => funext fun i => by
    dsimp only
    by_cases hk : k ≤ d''.1
    · rw [dif_pos hk]; apply Subtype.ext; rw [castSteenrod_val, castSteenrod_val]
      have h1 : ∀ {d1 d2 : Fin (d + 1)} (heq : d1.1 = d2.1) (j : Fin (shiftMult k g d1.1)),
          (x d2 (finCongr (by rw [heq]) j)).1 = (x d1 j).1 := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ heq j; dsimp only at heq; subst heq; rfl
      exact h1 (Nat.sub_add_cancel hk).symm i
    · rw [dif_neg hk]; exact Fin.elim0 (finCongr (by simp [shiftMult, hk] : shiftMult k g d''.1 = 0) i)
  right_inv y := funext fun ⟨hk⟩ => funext fun d' => funext fun i => by
    apply Subtype.ext; dsimp only; rw [castSteenrod_val, dif_pos (Nat.le_add_left k d'.1), castSteenrod_val]
    have h1 : ∀ {d1 d2 : Fin (d - k + 1)} (heq : d1.1 = d2.1) (j : Fin (g d1.1)),
        (y ⟨hk⟩ d2 (finCongr (by rw [heq]) j)).1 = (y ⟨hk⟩ d1 j).1 := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq j; dsimp only at heq; subst heq; rfl
    exact h1 (Nat.add_sub_cancel d'.1 k).symm i

private lemma suspendA_actA_apply (k : ℕ) (N : GradedAModule) (p q : ℕ) (a : steenrodDeg p)
    (x : (suspendA k N).carrier q) (h : k ≤ q + p) :
    (suspendA k N).actA p q a x ⟨h⟩ =
      if hq : k ≤ q then N.castDeg (by omega) (N.actA p (q - k) a (x ⟨hq⟩)) else 0 := rfl

private lemma suspendA_castDeg_apply (k : ℕ) (N : GradedAModule) {a b : ℕ} (h : a = b)
    (z : (suspendA k N).carrier a) (hk : k ≤ b) :
    (suspendA k N).castDeg h z ⟨hk⟩ = N.castDeg (congrArg (· - k) h) (z ⟨by omega⟩) := by
  subst h; rfl

private lemma shiftFreeCarrierEquiv_actA (k : ℕ) (g : ℕ → ℕ) (p q : ℕ) (a : steenrodDeg p)
    (x : (freeAFType (shiftMult k g)).carrier q) :
    shiftFreeCarrierEquiv k g (q + p) ((freeAFType (shiftMult k g)).actA p q a x) =
      (suspendA k (freeAFType g)).actA p q a (shiftFreeCarrierEquiv k g q x) := by
  funext ⟨hk⟩; funext d'; funext i; apply Subtype.ext
  have hact : ∀ (g' : ℕ → ℕ) (q' : ℕ) (z : (freeAFType g').carrier q') (d1 : Fin (q' + p + 1)) (j : Fin (g' d1.1)),
      ((freeAFType g').actA p q' a z d1 j).1 =
        if hd : d1.1 ≤ q' then a.1 * (z ⟨d1.1, Nat.lt_succ_of_le hd⟩ j).1 else 0 := by
    intro g' q' z d1 j; change (freeAFTypeActA g' p q' a z d1 j).1 = _
    dsimp only [freeAFTypeActA, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
  change (castSteenrod (show q + p - (d'.1 + k) = q + p - k - d'.1 by omega)
      (((freeAFType (shiftMult k g)).actA p q a x) ⟨d'.1 + k, by omega⟩
        (finCongr (by simp [shiftMult] : shiftMult k g (d'.1 + k) = g d'.1).symm i))).1 =
    (((suspendA k (freeAFType g)).actA p q a (shiftFreeCarrierEquiv k g q x)) ⟨hk⟩ d' i).1
  rw [castSteenrod_val, hact, suspendA_actA_apply]
  by_cases hkq : k ≤ q
  · rw [dif_pos hkq]
    have hrec : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : (freeAFType g).carrier m₁) (d1 : Fin (m₂ + 1)) (j : Fin (g d1.1)),
        ((freeAFType g).castDeg h z d1 j).1 = (z ⟨d1.1, h ▸ d1.2⟩ j).1 := by rintro _ _ rfl _ _ _; rfl
    rw [hrec, hact]
    by_cases hd : d'.1 ≤ q - k
    · dsimp only; rw [dif_pos (by omega), dif_pos hd]
      change a.1 * _ = a.1 * (castSteenrod _ _).1; rw [castSteenrod_val]
    · dsimp only; rw [dif_neg (by omega), dif_neg hd]
  · dsimp only; rw [dif_neg hkq, dif_neg (by omega)]; rfl

private noncomputable def suspHom (k : ℕ) {A B : GradedAModule} (f : AHom A B) :
    AHom (suspendA k A) (suspendA k B) where
  toFun d :=
    { toFun := fun x ⟨h⟩ => f.toFun (d - k) (x ⟨h⟩)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_actA p q a x := funext fun ⟨h⟩ => by
    change f.toFun (q + p - k) ((suspendA k A).actA p q a x ⟨h⟩) = (suspendA k B).actA p q a _ ⟨h⟩
    rw [suspendA_actA_apply, suspendA_actA_apply]
    by_cases hq : k ≤ q
    · rw [dif_pos hq, dif_pos hq]
      have hrec : ∀ {a₁ a₂ : ℕ} (e : a₁ = a₂) (z : A.carrier a₁),
          f.toFun a₂ (A.castDeg e z) = B.castDeg e (f.toFun a₁ z) := by rintro _ _ rfl _; rfl
      rw [hrec, f.map_actA]; rfl
    · rw [dif_neg hq, dif_neg hq, map_zero]

private def mkSusp (k : ℕ) (A : GradedAModule) (d : ℕ) (x : A.carrier d) :
    (suspendA k A).carrier (d + k) :=
  fun _ => A.castDeg (Nat.add_sub_cancel d k).symm x

private noncomputable def suspAHomEquiv (k : ℕ) (A B : GradedAModule) :
    AHom (suspendA k A) (suspendA k B) ≃ₗ[ZMod 2] AHom A B where
  toFun F :=
    { toFun := fun d =>
        { toFun := fun x => B.castDeg (Nat.add_sub_cancel d k)
            (F.toFun (d + k) (mkSusp k A d x) ⟨Nat.le_add_left k d⟩)
          map_add' := fun x y => by
            have h1 : mkSusp k A d (x + y) = mkSusp k A d x + mkSusp k A d y :=
              funext fun _ => map_add _ x y
            rw [h1, map_add]; exact map_add _ _ _
          map_smul' := fun r x => by
            have h1 : mkSusp k A d (r • x) = r • mkSusp k A d x :=
              funext fun _ => map_smul _ r x
            rw [h1, map_smul]; exact map_smul _ r _ }
      map_actA := fun p q a x => by
        have hF := congrFun (F.map_actA p (q + k) a (mkSusp k A q x)) ⟨by omega⟩
        rw [suspendA_actA_apply, dif_pos (Nat.le_add_left k q)] at hF
        have hcastF : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : (suspendA k A).carrier m₁) (hk : k ≤ m₂),
            F.toFun m₂ ((suspendA k A).castDeg hm z) ⟨hk⟩ = B.castDeg (congrArg (· - k) hm) (F.toFun m₁ z ⟨by omega⟩) := by
          rintro _ _ rfl _ _; rfl
        have hA : mkSusp k A (q + p) (A.actA p q a x) =
            (suspendA k A).castDeg (show q + k + p = q + p + k by omega)
              ((suspendA k A).actA p (q + k) a (mkSusp k A q x)) := by
          funext ⟨hk⟩
          rw [suspendA_castDeg_apply, suspendA_actA_apply, dif_pos (Nat.le_add_left k q)]
          dsimp only [mkSusp]
          rw [A.actA_castDeg, A.castDeg_trans, A.castDeg_trans]
        change B.castDeg (Nat.add_sub_cancel (q + p) k) (F.toFun (q + p + k) (mkSusp k A (q + p) (A.actA p q a x)) ⟨_⟩) =
          B.actA p q a (B.castDeg (Nat.add_sub_cancel q k) (F.toFun (q + k) (mkSusp k A q x) ⟨Nat.le_add_left k q⟩))
        rw [hA, hcastF, hF, B.castDeg_trans, B.castDeg_trans, B.actA_castDeg] }
  invFun := suspHom k
  map_add' F₁ F₂ := by
    ext d x
    change B.castDeg (Nat.add_sub_cancel d k)
      (F₁.toFun (d + k) (mkSusp k A d x) ⟨Nat.le_add_left k d⟩ +
       F₂.toFun (d + k) (mkSusp k A d x) ⟨Nat.le_add_left k d⟩) = _
    exact map_add _ _ _
  map_smul' r F := by
    ext d x
    change B.castDeg (Nat.add_sub_cancel d k)
      (r • F.toFun (d + k) (mkSusp k A d x) ⟨Nat.le_add_left k d⟩) = _
    exact map_smul _ r _
  left_inv F := by
    ext d x; funext ⟨hk⟩
    have hdk : d - k + k = d := Nat.sub_add_cancel hk
    have hF : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : (suspendA k A).carrier m₁) (hk2 : k ≤ m₂),
        B.castDeg (congrArg (· - k) hm) (F.toFun m₁ z ⟨by omega⟩) = F.toFun m₂ ((suspendA k A).castDeg hm z) ⟨hk2⟩ := by
      rintro _ _ rfl _ _; rfl
    change B.castDeg (Nat.add_sub_cancel (d - k) k) (F.toFun (d - k + k) (mkSusp k A (d - k) (x ⟨hk⟩)) ⟨_⟩) = F.toFun d x ⟨hk⟩
    rw [show Nat.add_sub_cancel (d - k) k = congrArg (· - k) hdk from rfl, hF hdk _ hk]
    refine congrArg (fun z => F.toFun d z ⟨hk⟩) (funext fun ⟨_⟩ => ?_)
    rw [suspendA_castDeg_apply]; dsimp only [mkSusp]
    rw [A.castDeg_trans]; exact A.castDeg_refl _ _
  right_inv f := by
    ext d x
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : A.carrier b),
        B.castDeg h (f.toFun a (A.castDeg h.symm z)) = f.toFun b z := by rintro _ _ rfl _; rfl
    exact hcast (Nat.add_sub_cancel d k) x

private noncomputable def suspendAAddFwd (k t : ℕ) (N : GradedAModule) :
    AHom (suspendA (t + k) N) (suspendA k (suspendA t N)) where
  toFun d :=
    { toFun := fun x ⟨hk⟩ ⟨ht⟩ => N.castDeg (show d - (t + k) = d - k - t by omega) (x ⟨by omega⟩)
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
  map_actA p q a x := funext fun ⟨hk⟩ => funext fun ⟨ht⟩ => by
    change N.castDeg _ ((suspendA (t + k) N).actA p q a x ⟨_⟩) =
      (suspendA k (suspendA t N)).actA p q a _ ⟨hk⟩ ⟨ht⟩
    rw [suspendA_actA_apply, suspendA_actA_apply]
    by_cases h1 : t + k ≤ q
    · rw [dif_pos h1, dif_pos (by omega : k ≤ q), suspendA_castDeg_apply, suspendA_actA_apply,
        dif_pos (by omega : t ≤ q - k), N.castDeg_trans, N.castDeg_trans]
      change N.castDeg _ _ = N.castDeg _ (N.actA p (q - k - t) a (N.castDeg _ _))
      rw [N.actA_castDeg, N.castDeg_trans]
    · rw [dif_neg h1]; split_ifs with hq
      · rw [suspendA_castDeg_apply, suspendA_actA_apply, dif_neg (by omega : ¬ t ≤ q - k), map_zero, map_zero]
      · exact map_zero _

private noncomputable def suspendAAddBwd (k t : ℕ) (N : GradedAModule) :
    AHom (suspendA k (suspendA t N)) (suspendA (t + k) N) where
  toFun d :=
    { toFun := fun x ⟨htk⟩ => N.castDeg (show d - k - t = d - (t + k) by omega) (x ⟨by omega⟩ ⟨by omega⟩)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_actA p q a x := funext fun ⟨htk⟩ => by
    change N.castDeg _ ((suspendA k (suspendA t N)).actA p q a x ⟨_⟩ ⟨_⟩) =
      (suspendA (t + k) N).actA p q a _ ⟨htk⟩
    rw [suspendA_actA_apply, suspendA_actA_apply]
    by_cases h1 : t + k ≤ q
    · rw [dif_pos h1, dif_pos (by omega : k ≤ q), suspendA_castDeg_apply, suspendA_actA_apply,
        dif_pos (by omega : t ≤ q - k), N.castDeg_trans, N.castDeg_trans]
      change N.castDeg _ _ = N.castDeg _ (N.actA p (q - (t + k)) a (N.castDeg _ _))
      rw [N.actA_castDeg, N.castDeg_trans]
    · rw [dif_neg h1]; split_ifs with hq
      · rw [suspendA_castDeg_apply, suspendA_actA_apply, dif_neg (by omega : ¬ t ≤ q - k), map_zero, map_zero]
      · exact map_zero _

/-- Suspension shift `Ext_𝒜^{s, t + k}(Σ^k M, 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s, t}(M, 𝔽₂)`. -/
noncomputable def globalResExt_suspendA_equiv {M : GradedAModule} (k : ℕ)
    (P : GlobalFreeAResolution M) (Pk : GlobalFreeAResolution (suspendA k M)) (s t : ℕ) :
    globalResExt Pk trivialAModule s (t + k) ≃ₗ[ZMod 2] globalResExt P trivialAModule s t := by
  let eF : ∀ g, AHom (freeAFType (shiftMult k g)) (suspendA k (freeAFType g)) := fun g =>
    { toFun := fun d => (shiftFreeCarrierEquiv k g d).toLinearMap, map_actA := shiftFreeCarrierEquiv_actA k g }
  let eFinv : ∀ g, AHom (suspendA k (freeAFType g)) (freeAFType (shiftMult k g)) := fun g =>
    { toFun := fun d => (shiftFreeCarrierEquiv k g d).symm.toLinearMap
      map_actA := fun p q a y => (shiftFreeCarrierEquiv k g (q + p)).injective <| by
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, shiftFreeCarrierEquiv_actA] }
  let Psh : GlobalFreeAResolution (suspendA k M) :=
    { gens := fun r => shiftMult k (P.gens r)
      d0 := (suspHom k P.d0).comp (eF (P.gens 0))
      d := fun r => (eFinv (P.gens r)).comp ((suspHom k (P.d r)).comp (eF (P.gens (r + 1))))
      d0_surj := fun d y => by
        by_cases hk : k ≤ d
        · rcases P.d0_surj (d - k) (y ⟨hk⟩) with ⟨x, hx⟩
          let fx : (suspendA k (freeAFType (P.gens 0))).carrier d := fun _ => x
          refine ⟨(shiftFreeCarrierEquiv k (P.gens 0) d).symm fx, funext fun ⟨_⟩ => ?_⟩
          change P.d0.toFun (d - k) ((shiftFreeCarrierEquiv k (P.gens 0) d ((shiftFreeCarrierEquiv k (P.gens 0) d).symm fx)) ⟨hk⟩) = _
          rw [LinearEquiv.apply_symm_apply]; exact hx
        · exact ⟨0, funext fun ⟨h⟩ => absurd h hk⟩
      exact_zero := fun d => by
        ext x; constructor
        · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]; funext ⟨hk⟩
          change P.d0.toFun (d - k) ((shiftFreeCarrierEquiv k _ d ((shiftFreeCarrierEquiv k _ d).symm _)) ⟨hk⟩) = 0
          rw [LinearEquiv.apply_symm_apply]; exact LinearMap.mem_ker.mp ((P.exact_zero (d - k)) ▸ ⟨_, rfl⟩)
        · intro hx; rw [LinearMap.mem_ker] at hx
          by_cases hk : k ≤ d
          · have hker : (shiftFreeCarrierEquiv k (P.gens 0) d x) ⟨hk⟩ ∈ LinearMap.ker (P.d0.toFun (d - k)) :=
              congrFun hx ⟨hk⟩
            rcases (P.exact_zero (d - k) ▸ hker : _ ∈ LinearMap.range ((P.d 0).toFun (d - k))) with ⟨u, hu⟩
            let fu : (suspendA k (freeAFType (P.gens 1))).carrier d := fun _ => u
            refine ⟨(shiftFreeCarrierEquiv k (P.gens 1) d).symm fu, (shiftFreeCarrierEquiv k (P.gens 0) d).injective ?_⟩
            funext ⟨_⟩
            change (shiftFreeCarrierEquiv k (P.gens 0) d ((shiftFreeCarrierEquiv k (P.gens 0) d).symm _)) ⟨hk⟩ = _
            rw [LinearEquiv.apply_symm_apply]
            change (P.d 0).toFun (d - k) ((shiftFreeCarrierEquiv k (P.gens 1) d ((shiftFreeCarrierEquiv k (P.gens 1) d).symm fu)) ⟨hk⟩) = _
            rw [LinearEquiv.apply_symm_apply]; exact hu
          · exact ⟨0, (shiftFreeCarrierEquiv k (P.gens 0) d).injective (funext fun ⟨h⟩ => absurd h hk)⟩
      exact_succ := fun r d => by
        ext x; constructor
        · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]; apply (shiftFreeCarrierEquiv k (P.gens r) d).injective
          funext ⟨hk⟩; rw [map_zero]
          change (shiftFreeCarrierEquiv k (P.gens r) d ((shiftFreeCarrierEquiv k (P.gens r) d).symm _)) ⟨hk⟩ = 0
          rw [LinearEquiv.apply_symm_apply]
          change (P.d r).toFun (d - k) ((shiftFreeCarrierEquiv k (P.gens (r + 1)) d ((shiftFreeCarrierEquiv k (P.gens (r + 1)) d).symm _)) ⟨hk⟩) = 0
          rw [LinearEquiv.apply_symm_apply]
          exact LinearMap.mem_ker.mp ((P.exact_succ r (d - k)) ▸ ⟨_, rfl⟩)
        · intro hx; rw [LinearMap.mem_ker] at hx
          by_cases hk : k ≤ d
          · have hker : (shiftFreeCarrierEquiv k (P.gens (r + 1)) d x) ⟨hk⟩ ∈ LinearMap.ker ((P.d r).toFun (d - k)) := by
              have h0 := congrFun (congrArg (shiftFreeCarrierEquiv k (P.gens r) d) hx) ⟨hk⟩
              rw [map_zero] at h0
              change (shiftFreeCarrierEquiv k (P.gens r) d ((shiftFreeCarrierEquiv k (P.gens r) d).symm _)) ⟨hk⟩ = 0 at h0
              rw [LinearEquiv.apply_symm_apply] at h0; exact h0
            rcases (P.exact_succ r (d - k) ▸ hker : _ ∈ LinearMap.range ((P.d (r + 1)).toFun (d - k))) with ⟨u, hu⟩
            let fu : (suspendA k (freeAFType (P.gens (r + 2)))).carrier d := fun _ => u
            refine ⟨(shiftFreeCarrierEquiv k (P.gens (r + 2)) d).symm fu, (shiftFreeCarrierEquiv k (P.gens (r + 1)) d).injective ?_⟩
            funext ⟨_⟩
            change (shiftFreeCarrierEquiv k (P.gens (r + 1)) d ((shiftFreeCarrierEquiv k (P.gens (r + 1)) d).symm _)) ⟨hk⟩ = _
            rw [LinearEquiv.apply_symm_apply]
            change (P.d (r + 1)).toFun (d - k) ((shiftFreeCarrierEquiv k (P.gens (r + 2)) d ((shiftFreeCarrierEquiv k (P.gens (r + 2)) d).symm fu)) ⟨hk⟩) = _
            rw [LinearEquiv.apply_symm_apply]; exact hu
          · exact ⟨0, (shiftFreeCarrierEquiv k (P.gens (r + 1)) d).injective (funext fun ⟨h⟩ => absurd h hk)⟩ }
  let ab1 := suspendAAddFwd k t trivialAModule
  let ab2 := suspendAAddBwd k t trivialAModule
  let homEquiv : ∀ r, AHom (freeAFType (Psh.gens r)) (suspendA (t + k) trivialAModule) ≃ₗ[ZMod 2]
      AHom (freeAFType (P.gens r)) (suspendA t trivialAModule) := fun r =>
    { toFun := fun φ => suspAHomEquiv k _ _ ((ab1.comp φ).comp (eFinv (P.gens r)))
      invFun := fun ψ => (ab2.comp (suspHom k ψ)).comp (eF (P.gens r))
      map_add' := fun φ₁ φ₂ => by
        rw [← map_add]; congr 1; ext d x; change ab1.toFun d (φ₁.toFun d _ + φ₂.toFun d _) = _; rw [map_add]; rfl
      map_smul' := fun c φ => by
        rw [← map_smul]; congr 1; ext d x; change ab1.toFun d (c • φ.toFun d _) = _; rw [map_smul]; rfl
      left_inv := fun φ => by
        ext d x; funext ⟨htk⟩
        have hL := (suspAHomEquiv k (freeAFType (P.gens r)) (suspendA t trivialAModule)).left_inv
          ((ab1.comp φ).comp (eFinv (P.gens r)))
        change trivialAModule.castDeg _
          ((suspHom k (suspAHomEquiv k _ _ ((ab1.comp φ).comp (eFinv (P.gens r))))).toFun d ((eF (P.gens r)).toFun d x) ⟨_⟩ ⟨_⟩) = _
        rw [show suspHom k (suspAHomEquiv k _ _ ((ab1.comp φ).comp (eFinv (P.gens r)))) =
            (ab1.comp φ).comp (eFinv (P.gens r)) from hL]
        change trivialAModule.castDeg _ (trivialAModule.castDeg _
          (φ.toFun d ((shiftFreeCarrierEquiv k _ d).symm (shiftFreeCarrierEquiv k _ d x)) ⟨_⟩)) = _
        rw [LinearEquiv.symm_apply_apply, trivialAModule.castDeg_trans]; exact trivialAModule.castDeg_refl _ _
      right_inv := fun ψ => by
        have hcomp : (ab1.comp ((ab2.comp (suspHom k ψ)).comp (eF (P.gens r)))).comp (eFinv (P.gens r)) = suspHom k ψ := by
          ext d x; funext ⟨hk⟩; funext ⟨ht⟩
          change trivialAModule.castDeg _ (trivialAModule.castDeg _
            ((suspHom k ψ).toFun d (shiftFreeCarrierEquiv k _ d ((shiftFreeCarrierEquiv k _ d).symm x)) ⟨_⟩ ⟨_⟩)) = _
          rw [LinearEquiv.apply_symm_apply, trivialAModule.castDeg_trans]; exact trivialAModule.castDeg_refl _ _
        dsimp only; rw [hcomp]; exact (suspAHomEquiv k _ _).right_inv ψ }
  have hnat : ∀ r φ, homEquiv (r + 1) (φ.comp (Psh.d r)) = (homEquiv r φ).comp (P.d r) := fun r φ => by
    apply (suspAHomEquiv k _ _).symm.injective
    have hL1 := (suspAHomEquiv k (freeAFType (P.gens (r + 1))) (suspendA t trivialAModule)).left_inv
      ((ab1.comp (φ.comp (Psh.d r))).comp (eFinv (P.gens (r + 1))))
    have hL2 := (suspAHomEquiv k (freeAFType (P.gens r)) (suspendA t trivialAModule)).left_inv
      ((ab1.comp φ).comp (eFinv (P.gens r)))
    change suspHom k (homEquiv (r + 1) (φ.comp (Psh.d r))) = suspHom k ((homEquiv r φ).comp (P.d r))
    have h1 : suspHom k ((homEquiv r φ).comp (P.d r)) = (suspHom k (homEquiv r φ)).comp (suspHom k (P.d r)) := by
      ext _ _; funext _; rfl
    rw [h1]; change suspHom k (suspAHomEquiv k _ _ _) = (suspHom k (suspAHomEquiv k _ _ _)).comp (suspHom k (P.d r))
    rw [show suspHom k (suspAHomEquiv k _ _ ((ab1.comp (φ.comp (Psh.d r))).comp (eFinv (P.gens (r + 1))))) = _ from hL1,
      show suspHom k (suspAHomEquiv k _ _ ((ab1.comp φ).comp (eFinv (P.gens r)))) = _ from hL2]
    ext d x; funext ⟨hk⟩; funext ⟨ht⟩
    change trivialAModule.castDeg _ ((φ.toFun d ((shiftFreeCarrierEquiv k _ d).symm
      ((suspHom k (P.d r)).toFun d (shiftFreeCarrierEquiv k _ d ((shiftFreeCarrierEquiv k _ d).symm x))))) ⟨_⟩) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hker_map : (globalResExtKer Psh trivialAModule s (t + k)).map (homEquiv s).toLinearMap =
      globalResExtKer P trivialAModule s t := by
    ext ψ; constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [globalResExtKer, LinearMap.mem_ker, LinearEquiv.coe_coe]
      change (homEquiv s φ).comp (P.d s) = 0
      rw [← hnat s φ, show φ.comp (Psh.d s) = 0 from hφ, map_zero]
    · intro hψ; refine ⟨(homEquiv s).symm ψ, ?_, (homEquiv s).apply_symm_apply ψ⟩
      rw [SetLike.mem_coe, globalResExtKer, LinearMap.mem_ker]; apply (homEquiv (s + 1)).injective
      change homEquiv (s + 1) (((homEquiv s).symm ψ).comp (Psh.d s)) = homEquiv (s + 1) 0
      rw [hnat, (homEquiv s).apply_symm_apply, map_zero]; exact hψ
  have hbdry_map : (globalResExtBdry Psh trivialAModule s (t + k)).map (homEquiv s).toLinearMap =
      globalResExtBdry P trivialAModule s t := by
    cases s with
    | zero => simp [globalResExtBdry]
    | succ s' =>
      ext ψ; constructor
      · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
        exact ⟨homEquiv s' φ, by change (homEquiv s' φ).comp (P.d s') = homEquiv (s' + 1) (φ.comp (Psh.d s')); exact (hnat s' φ).symm⟩
      · rintro ⟨η, rfl⟩
        exact ⟨((homEquiv s').symm η).comp (Psh.d s'), ⟨_, rfl⟩, by
          change homEquiv (s' + 1) (((homEquiv s').symm η).comp (Psh.d s')) = η.comp (P.d s')
          rw [hnat s', (homEquiv s').apply_symm_apply]⟩
  let eKer : globalResExtKer Psh trivialAModule s (t + k) ≃ₗ[ZMod 2] globalResExtKer P trivialAModule s t :=
    (LinearEquiv.submoduleMap (homEquiv s) _).trans (LinearEquiv.ofEq _ _ hker_map)
  have hsub_map : ((globalResExtBdry Psh trivialAModule s (t + k)).comap (globalResExtKer Psh trivialAModule s (t + k)).subtype).map eKer.toLinearMap =
      (globalResExtBdry P trivialAModule s t).comap (globalResExtKer P trivialAModule s t).subtype := by
    ext ⟨ψ, hψ⟩; constructor
    · rintro ⟨⟨φ, _⟩, hmem, heq⟩; change ψ ∈ globalResExtBdry P trivialAModule s t
      have heq' : homEquiv s φ = ψ := congrArg Subtype.val heq
      rw [← heq', ← hbdry_map]; exact ⟨φ, hmem, rfl⟩
    · intro hmem; change ψ ∈ globalResExtBdry P trivialAModule s t at hmem; rw [← hbdry_map] at hmem
      rcases hmem with ⟨φ, hφb, hφe⟩
      have hφk : φ ∈ globalResExtKer Psh trivialAModule s (t + k) := by
        have h1 : homEquiv s φ ∈ globalResExtKer P trivialAModule s t := hφe.symm ▸ hψ
        rw [← hker_map] at h1; rcases h1 with ⟨φ', hφ'k, hφ'e⟩; exact ((homEquiv s).injective hφ'e) ▸ hφ'k
      exact ⟨⟨φ, hφk⟩, hφb, Subtype.ext hφe⟩
  exact (global_ext_resolution_independent Pk Psh trivialAModule s (t + k)).trans
    (Submodule.Quotient.equiv _ _ eKer hsub_map)

/-- Sanity check: `Ext^{0,0}_𝒜(Σ⁴ 𝒜, 𝔽₂) = 0` and `Ext^{0,4}_𝒜(Σ⁴ 𝒜, 𝔽₂) ≃ₗ 𝔽₂`. -/
theorem steenrodExtTruncation_sanity :
    let P := minimalGlobalRes (suspendA 4 (freeAFType (multDegZero 1)))
      (fun d => by
        by_cases h : 4 ≤ d
        · have := freeAFType_degreewiseFinite (multDegZero 1) (d - 4)
          let e : (suspendA 4 (freeAFType (multDegZero 1))).carrier d ≃ₗ[ZMod 2]
              (freeAFType (multDegZero 1)).carrier (d - 4) :=
            { toFun := fun f => f ⟨h⟩, invFun := fun x _ => x, map_add' := fun _ _ => rfl,
              map_smul' := fun _ _ => rfl, left_inv := fun _ => funext fun _ => rfl, right_inv := fun _ => rfl }
          exact Module.Finite.equiv e.symm
        · exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun f => ⟨0, funext fun ⟨h'⟩ => absurd h' h⟩)
    Subsingleton (globalResExt P trivialAModule 0 0) ∧
    Module.finrank (ZMod 2) (globalResExt P trivialAModule 0 4) = 1 := by
  intro P
  refine ⟨globalResExt_subsingleton_of_connected P (K := 4)
    (fun d hd => ⟨fun f g => funext fun ⟨h⟩ => absurd h (by omega)⟩) 0 0 (by omega), ?_⟩
  rw [(globalResExt_suspendA_equiv 4 minimalResA P 0 0).finrank_eq,
    (global_ext_resolution_independent minimalResA extendedResA trivialAModule 0 0).finrank_eq]
  exact sanity_ext_resolution_independent.2.1

end SymmetryPhysics.Topology.GeometricBordism
