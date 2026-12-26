/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtIndependence

/-!
# Submodules, Quotients, Minimal Global `𝒜`-Resolutions, and Connectivity Vanishing

Provides the foundational constructions for homological algebra over the full mod-2 Steenrod
algebra `𝒜`:

1. `IsDegreewiseFiniteA`, `kerAModule`, `imAModule`, `cokerAModule`, and `directSumA`.
2. `freeAFTypeHomTrivEquiv`: canonical isomorphism `Hom_𝒜(freeAFType g, Σ^t 𝔽₂) ≃ₗ (Fin (g t) → 𝔽₂)`.
3. `minimalGlobalRes`: minimal global free `𝒜`-resolution of any degreewise finite-dimensional
   `GradedAModule`, together with `globalResExt_subsingleton_of_connected` showing that if
   `M_t = 0` for `t < K` then `Ext_𝒜^{s,t}(M, 𝔽₂) = 0` for all `t < K + s`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-! ### Part 1: Degreewise Finiteness, Kernels, Images, Cokernels, Direct Sums -/

/-- Degreewise finite-dimensionality of a `GradedAModule`. -/
def IsDegreewiseFiniteA (M : GradedAModule) : Prop :=
  ∀ t, Module.Finite (ZMod 2) (M.carrier t)

lemma freeAFType_degreewiseFinite (g : ℕ → ℕ) : IsDegreewiseFiniteA (freeAFType g) := fun t => by
  have : ∀ d : Fin (t + 1), Module.Finite (ZMod 2) (steenrodDeg (t - d.1)) := fun d =>
    Module.Finite.of_basis (admissibleBasis (t - d.1))
  change Module.Finite (ZMod 2) (∀ d : Fin (t + 1), Fin (g d.1) → steenrodDeg (t - d.1))
  infer_instance

lemma degreewiseFinite_of_globalFreeAResolution {M : GradedAModule}
    (P : GlobalFreeAResolution M) : IsDegreewiseFiniteA M := fun t => by
  have := freeAFType_degreewiseFinite (P.gens 0) t
  exact Module.Finite.of_surjective (P.d0.toFun t) (P.d0_surj t)

private lemma subtype_eq_eqRec {M : GradedAModule} {S : ∀ t, Submodule (ZMod 2) (M.carrier t)}
    {a b : ℕ} (h : a = b) (u : S b) (v : S a) (heq : (u : M.carrier b) = h ▸ (v : M.carrier a)) :
    u = h ▸ v := by
  subst h; exact Subtype.ext heq

private lemma quot_mk_eq_eqRec {N : GradedAModule} {S : ∀ t, Submodule (ZMod 2) (N.carrier t)}
    {a b : ℕ} (h : a = b) (u : N.carrier b) (v : N.carrier a) (heq : u = h ▸ v) :
    (Submodule.Quotient.mk u : N.carrier b ⧸ S b) =
      h ▸ (Submodule.Quotient.mk v : N.carrier a ⧸ S a) := by
  subst h; exact congrArg Submodule.Quotient.mk heq

/-- Kernel `GradedAModule` of an `𝒜`-module homomorphism `f : AHom M N`. -/
noncomputable def kerAModule {M N : GradedAModule} (f : AHom M N) : GradedAModule where
  carrier t := LinearMap.ker (f.toFun t)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun x => ⟨M.actA p q a x.1, by
            rw [LinearMap.mem_ker, f.map_actA, LinearMap.mem_ker.mp x.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add (M.actA p q a) _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul (M.actA p q a) _ _) }
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext <| by
        change M.actA p q (a + b) x.1 = M.actA p q a x.1 + M.actA p q b x.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun x => Subtype.ext <| by
        change M.actA p q (r • a) x.1 = r • M.actA p q a x.1
        rw [map_smul, LinearMap.smul_apply] }
  actA_one q x := Subtype.ext (M.actA_one q x.1)
  actA_mul p₁ p₂ q a b x :=
    subtype_eq_eqRec (S := fun t => LinearMap.ker (f.toFun t))
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) _ _ (M.actA_mul p₁ p₂ q a b x.1)

/-- Image `GradedAModule` of an `𝒜`-module homomorphism `f : AHom M N`. -/
noncomputable def imAModule {M N : GradedAModule} (f : AHom M N) : GradedAModule where
  carrier t := LinearMap.range (f.toFun t)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun y => ⟨N.actA p q a y.1, by
            rcases y.2 with ⟨x, hx⟩; exact ⟨M.actA p q a x, by rw [f.map_actA, hx]⟩⟩
          map_add' := fun _ _ => Subtype.ext (map_add (N.actA p q a) _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul (N.actA p q a) _ _) }
      map_add' := fun a b => LinearMap.ext fun y => Subtype.ext <| by
        change N.actA p q (a + b) y.1 = N.actA p q a y.1 + N.actA p q b y.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun y => Subtype.ext <| by
        change N.actA p q (r • a) y.1 = r • N.actA p q a y.1
        rw [map_smul, LinearMap.smul_apply] }
  actA_one q y := Subtype.ext (N.actA_one q y.1)
  actA_mul p₁ p₂ q a b y :=
    subtype_eq_eqRec (S := fun t => LinearMap.range (f.toFun t))
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) _ _ (N.actA_mul p₁ p₂ q a b y.1)

/-- Cokernel `GradedAModule` of an `𝒜`-module homomorphism `f : AHom M N`. -/
noncomputable def cokerAModule {M N : GradedAModule} (f : AHom M N) : GradedAModule where
  carrier t := N.carrier t ⧸ LinearMap.range (f.toFun t)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a => Submodule.mapQ (LinearMap.range (f.toFun q))
        (LinearMap.range (f.toFun (q + p))) (N.actA p q a)
        (by rintro _ ⟨x, rfl⟩; exact ⟨M.actA p q a x, f.map_actA p q a x⟩)
      map_add' := fun a b => Submodule.linearMap_qext _ <| LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
        rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
      map_smul' := fun r a => Submodule.linearMap_qext _ <| LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply]
        rw [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul] }
  actA_one q := Quotient.ind fun x => congrArg Submodule.Quotient.mk (N.actA_one q x)
  actA_mul p₁ p₂ q a b := Quotient.ind fun x =>
    quot_mk_eq_eqRec (S := fun t => LinearMap.range (f.toFun t))
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) _ _ (N.actA_mul p₁ p₂ q a b x)

/-- Direct sum `M₁ ⊕ M₂` of two `GradedAModule`s. -/
noncomputable def directSumA (M₁ M₂ : GradedAModule) : GradedAModule where
  carrier t := M₁.carrier t × M₂.carrier t
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a => LinearMap.prodMap (M₁.actA p q a) (M₂.actA p q a)
      map_add' := fun a b => LinearMap.ext fun ⟨x, y⟩ => Prod.ext
        (by change M₁.actA p q (a + b) x = M₁.actA p q a x + M₁.actA p q b x; rw [map_add, LinearMap.add_apply])
        (by change M₂.actA p q (a + b) y = M₂.actA p q a y + M₂.actA p q b y; rw [map_add, LinearMap.add_apply])
      map_smul' := fun r a => LinearMap.ext fun ⟨x, y⟩ => Prod.ext
        (by change M₁.actA p q (r • a) x = r • M₁.actA p q a x; rw [map_smul, LinearMap.smul_apply])
        (by change M₂.actA p q (r • a) y = r • M₂.actA p q a y; rw [map_smul, LinearMap.smul_apply]) }
  actA_one q := fun ⟨x, y⟩ => Prod.ext (M₁.actA_one q x) (M₂.actA_one q y)
  actA_mul p₁ p₂ q a b := fun ⟨x, y⟩ => by
    have hrec : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (p : M₁.carrier a₁ × M₂.carrier a₁),
        (h ▸ p : M₁.carrier a₂ × M₂.carrier a₂) = (h ▸ p.1, h ▸ p.2) := by rintro _ _ rfl _; rfl
    rw [hrec]; exact Prod.ext (M₁.actA_mul p₁ p₂ q a b x) (M₂.actA_mul p₁ p₂ q a b y)

/-! ### Part 2: Universal Hom into `Σ^t 𝔽₂`, Minimal Resolution, and Connectivity Vanishing -/

/-- Canonical isomorphism `Hom_𝒜(freeAFType g, Σ^t 𝔽₂) ≃ₗ[ZMod 2] (Fin (g t) → ZMod 2)`. -/
noncomputable def freeAFTypeHomTrivEquiv (g : ℕ → ℕ) (t : ℕ) :
    AHom (freeAFType g) (suspendA t trivialAModule) ≃ₗ[ZMod 2] (Fin (g t) → ZMod 2) :=
  (freeAFTypeHomEquiv g (suspendA t trivialAModule)).trans
    { toFun := fun F i => F t i ⟨le_rfl⟩ ⟨Nat.sub_self t⟩
      invFun := fun v d i ⟨htd⟩ ⟨hsub⟩ => v ((show d = t by omega) ▸ i)
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun F => funext fun d => funext fun i => funext fun ⟨htd⟩ => funext fun ⟨hsub⟩ => by
        have hdt : d = t := by omega
        subst hdt; rfl
      right_inv := fun _ => funext fun _ => rfl }

private lemma steenrodDeg0_eq (a : steenrodDeg 0) :
    a = ((admissibleBasis 0).repr a ⟨[], trivial, rfl⟩) • ⟨1, one_mem_steenrodDeg⟩ := by
  conv_lhs => rw [← (admissibleBasis 0).sum_repr a]
  rw [Finset.sum_eq_single ⟨[], trivial, rfl⟩]
  · congr 1; apply Subtype.ext; simp [admissibleBasis]
  · intro J _ hne; exfalso; apply hne; apply Subtype.ext
    cases hL : J.1 with | nil => rfl | cons b L =>
      have hsum := J.2.2; rw [hL, List.sum_cons] at hsum
      have := isAdmissible_head_pos (hL ▸ J.2.1); omega
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Decomposable submodule `(𝒜_+ · M)_t ⊆ M_t`. -/
noncomputable def decomposableA (M : GradedAModule) (t : ℕ) : Submodule (ZMod 2) (M.carrier t) :=
  ⨆ (q : Fin t) (a : steenrodDeg (t - q.1)),
    LinearMap.range ((M.castDeg (Nat.add_sub_of_le (Nat.le_of_lt q.2))).toLinearMap.comp (M.actA (t - q.1) q.1 a))

private noncomputable def minimalCoverMult (M : GradedAModule) (t : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (M.carrier t ⧸ decomposableA M t)

private noncomputable def minimalCoverLift (M : GradedAModule) (hFin : IsDegreewiseFiniteA M)
    (d : ℕ) (i : Fin (minimalCoverMult M d)) : M.carrier d :=
  letI := hFin d
  let B := Module.finBasis (ZMod 2) (M.carrier d ⧸ decomposableA M d)
  (Submodule.Quotient.mk_surjective _ (B i)).choose

private lemma minimalCoverLift_mk (M : GradedAModule) (hFin : IsDegreewiseFiniteA M)
    (d : ℕ) (i : Fin (minimalCoverMult M d)) :
    letI := hFin d
    (decomposableA M d).mkQ (minimalCoverLift M hFin d i) =
      Module.finBasis (ZMod 2) (M.carrier d ⧸ decomposableA M d) i := by
  let := hFin d
  exact (Submodule.Quotient.mk_surjective _ _).choose_spec

private noncomputable def minimalCoverMap (M : GradedAModule) (hFin : IsDegreewiseFiniteA M) :
    AHom (freeAFType (minimalCoverMult M)) M :=
  (freeAFTypeHomEquiv (minimalCoverMult M) M).symm (minimalCoverLift M hFin)

private lemma minimalCoverMap_gen (M : GradedAModule) (hFin : IsDegreewiseFiniteA M)
    (d : ℕ) (i : Fin (minimalCoverMult M d)) :
    (minimalCoverMap M hFin).toFun d (freeAFTypeGen (minimalCoverMult M) d i) =
      minimalCoverLift M hFin d i :=
  congrFun (congrFun ((freeAFTypeHomEquiv (minimalCoverMult M) M).apply_symm_apply
    (minimalCoverLift M hFin)) d) i

private lemma minimalCoverMap_surj (M : GradedAModule) (hFin : IsDegreewiseFiniteA M) :
    ∀ t, Function.Surjective ((minimalCoverMap M hFin).toFun t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x
    let := hFin t
    let B := Module.finBasis (ZMod 2) (M.carrier t ⧸ decomposableA M t)
    let y : (freeAFType (minimalCoverMult M)).carrier t :=
      ∑ i : Fin (minimalCoverMult M t), (B.repr ((decomposableA M t).mkQ x) i) •
        freeAFTypeGen (minimalCoverMult M) t i
    have hy_map : (minimalCoverMap M hFin).toFun t y =
        ∑ i : Fin (minimalCoverMult M t),
          (B.repr ((decomposableA M t).mkQ x) i) • minimalCoverLift M hFin t i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, minimalCoverMap_gen]
    have hdiff : x - (minimalCoverMap M hFin).toFun t y ∈ decomposableA M t := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (decomposableA M t).mkQ (x - (minimalCoverMap M hFin).toFun t y) = 0
      rw [map_sub, sub_eq_zero, hy_map, map_sum]
      conv_lhs => rw [← B.sum_repr ((decomposableA M t).mkQ x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; exact congrArg (_ • ·) (minimalCoverLift_mk M hFin t i).symm
    have hdec_sub : decomposableA M t ≤ LinearMap.range ((minimalCoverMap M hFin).toFun t) := by
      refine iSup_le fun q => iSup_le fun a => ?_
      rintro _ ⟨v, rfl⟩
      rcases ih q.1 q.2 v with ⟨u, hu⟩
      refine ⟨(freeAFType (minimalCoverMult M)).castDeg (Nat.add_sub_of_le (Nat.le_of_lt q.2))
        ((freeAFType (minimalCoverMult M)).actA (t - q.1) q.1 a u), ?_⟩
      have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : (freeAFType (minimalCoverMult M)).carrier a₁),
          (minimalCoverMap M hFin).toFun a₂ ((freeAFType _).castDeg h z) =
            M.castDeg h ((minimalCoverMap M hFin).toFun a₁ z) := by rintro _ _ rfl _; rfl
      change (minimalCoverMap M hFin).toFun t ((freeAFType _).castDeg _ _) = M.castDeg _ (M.actA _ _ a v)
      rw [hcast, (minimalCoverMap M hFin).map_actA, hu]
    rcases hdec_sub hdiff with ⟨z, hz⟩
    exact ⟨y + z, by rw [map_add, hz, add_sub_cancel]⟩

private noncomputable def minimalSyz (M : GradedAModule) (hFin : IsDegreewiseFiniteA M) :
    ℕ → { K : GradedAModule // IsDegreewiseFiniteA K }
  | 0 => ⟨M, hFin⟩
  | s + 1 =>
    let prev := minimalSyz M hFin s
    ⟨kerAModule (minimalCoverMap prev.1 prev.2), fun t => by
      have := freeAFType_degreewiseFinite (minimalCoverMult prev.1) t
      change Module.Finite (ZMod 2) (LinearMap.ker ((minimalCoverMap prev.1 prev.2).toFun t))
      infer_instance⟩

/-- Minimal global free `𝒜`-resolution of any degreewise finite-dimensional `GradedAModule`. -/
noncomputable def minimalGlobalRes (M : GradedAModule) (hFin : IsDegreewiseFiniteA M) :
    GlobalFreeAResolution M where
  gens s := minimalCoverMult (minimalSyz M hFin s).1
  d0 := minimalCoverMap M hFin
  d s :=
    { toFun := fun t => (LinearMap.ker ((minimalCoverMap (minimalSyz M hFin s).1
        (minimalSyz M hFin s).2).toFun t)).subtype.comp
        ((minimalCoverMap (minimalSyz M hFin (s + 1)).1 (minimalSyz M hFin (s + 1)).2).toFun t)
      map_actA := fun p q a x => by
        change ((minimalCoverMap _ _).toFun (q + p) ((freeAFType _).actA p q a x)).1 = _
        rw [(minimalCoverMap _ _).map_actA]; rfl }
  d0_surj := minimalCoverMap_surj M hFin
  exact_zero t := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact ((minimalCoverMap (minimalSyz M hFin 1).1 (minimalSyz M hFin 1).2).toFun t y).2
    · intro hx
      rcases minimalCoverMap_surj (minimalSyz M hFin 1).1 (minimalSyz M hFin 1).2 t ⟨x, hx⟩ with ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact_succ s t := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]
      exact congrArg Subtype.val
        (show ((minimalCoverMap (minimalSyz M hFin (s + 1)).1 (minimalSyz M hFin (s + 1)).2).toFun t
          (((minimalCoverMap (minimalSyz M hFin (s + 2)).1 (minimalSyz M hFin (s + 2)).2).toFun t y).1)) = 0 from
            ((minimalCoverMap (minimalSyz M hFin (s + 2)).1 (minimalSyz M hFin (s + 2)).2).toFun t y).2)
    · intro hx; rw [LinearMap.mem_ker] at hx
      have hx' : x ∈ LinearMap.ker ((minimalCoverMap (minimalSyz M hFin (s + 1)).1
          (minimalSyz M hFin (s + 1)).2).toFun t) := by
        rw [LinearMap.mem_ker]; exact Subtype.ext hx
      rcases minimalCoverMap_surj (minimalSyz M hFin (s + 2)).1 (minimalSyz M hFin (s + 2)).2 t ⟨x, hx'⟩ with ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩

private lemma actA_zero_deg (N : GradedAModule) (t : ℕ) {k : ℕ} (hk : k = 0)
    (hadd : t + k = t) (b : steenrodDeg k) (u : N.carrier t) :
    N.castDeg hadd (N.actA k t b u) =
      ((admissibleBasis 0).repr (hk ▸ b) ⟨[], trivial, rfl⟩) • u := by
  subst hk
  conv_lhs => rw [steenrodDeg0_eq b]
  rw [map_smul, LinearMap.smul_apply, N.actA_one]; rfl

private lemma steenrodDeg_eq_zero_of_repr {k : ℕ} (hk : k = 0) (a : steenrodDeg k)
    (ha : (admissibleBasis 0).repr (hk ▸ a) ⟨[], trivial, rfl⟩ = 0) : a = 0 := by
  subst hk; rw [steenrodDeg0_eq a, ha, zero_smul]

lemma minimalGlobalRes_gens_eq_zero_of_connected {M : GradedAModule} (hFin : IsDegreewiseFiniteA M)
    {K : ℕ} (hconn : ∀ t < K, Subsingleton (M.carrier t)) :
    ∀ s t, t < K + s → (minimalGlobalRes M hFin).gens s t = 0 := by
  have hsyz : ∀ s t, t < K + s → Subsingleton ((minimalSyz M hFin s).1.carrier t) := by
    intro s; induction s with
    | zero => exact hconn
    | succ s ih =>
      intro t ht
      refine ⟨fun x y => Subtype.ext <| ?_⟩
      suffices hzero : ∀ z : (minimalSyz M hFin (s + 1)).1.carrier t, z.1 = 0 by
        rw [hzero x, hzero y]
      intro z
      set N := (minimalSyz M hFin s).1
      set hN := (minimalSyz M hFin s).2
      have hmult0 : ∀ d < K + s, minimalCoverMult N d = 0 := fun d hd => by
        have := ih d hd
        have : Subsingleton (N.carrier d ⧸ decomposableA N d) :=
          (Submodule.Quotient.mk_surjective _).subsingleton
        exact Module.finrank_zero_of_subsingleton
      by_cases hlt : t < K + s
      · funext d; funext i; exact Fin.elim0 ((hmult0 d.1 (by have := d.2; omega)) ▸ i)
      · have ht_eq : t = K + s := by omega
        funext d; funext i
        by_cases hd : d.1 < t
        · exact Fin.elim0 ((hmult0 d.1 (by omega)) ▸ i)
        · have hd_eq : d = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (show d.1 = t by have := d.2; omega)
          subst hd_eq
          let := hN t
          let B := Module.finBasis (ZMod 2) (N.carrier t ⧸ decomposableA N t)
          have hquot0 : (∑ j : Fin (minimalCoverMult N t),
              ((admissibleBasis 0).repr (show steenrodDeg 0 from (Nat.sub_self t) ▸ z.1 ⟨t, Nat.lt_succ_self t⟩ j)
                ⟨[], trivial, rfl⟩) • B j) = 0 := by
            have hz0 : (decomposableA N t).mkQ ((minimalCoverMap N hN).toFun t z.1) = 0 := by
              rw [LinearMap.mem_ker.mp z.2, map_zero]
            rw [freeAFType_decomp (minimalCoverMult N) t z.1, map_sum, map_sum] at hz0
            rw [Finset.sum_eq_single ⟨t, Nat.lt_succ_self t⟩] at hz0
            · rw [map_sum, map_sum] at hz0; rw [← hz0]; refine Finset.sum_congr rfl fun j _ => ?_
              have hcast : ∀ {a b : ℕ} (h : a = b) (u : (freeAFType (minimalCoverMult N)).carrier a),
                  (minimalCoverMap N hN).toFun b ((freeAFType _).castDeg h u) =
                    N.castDeg h ((minimalCoverMap N hN).toFun a u) := by rintro _ _ rfl _; rfl
              rw [hcast, (minimalCoverMap N hN).map_actA,
                actA_zero_deg N t (Nat.sub_self t) (Nat.add_sub_of_le le_rfl), map_smul,
                minimalCoverMap_gen]
              exact congrArg (_ • ·) (minimalCoverLift_mk N hN t j).symm
            · intro d' _ hne; rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun j _ => ?_
              have hne' : d'.1 ≠ t := fun h => hne (Fin.ext h)
              exact Fin.elim0 ((hmult0 d'.1 (by have := d'.2; omega)) ▸ j)
            · exact fun h => absurd (Finset.mem_univ _) h
          have hcoord : (admissibleBasis 0).repr (show steenrodDeg 0 from (Nat.sub_self t) ▸ z.1 ⟨t, Nat.lt_succ_self t⟩ i)
              ⟨[], trivial, rfl⟩ = 0 :=
            Fintype.linearIndependent_iff.mp B.linearIndependent _ hquot0 i
          exact steenrodDeg_eq_zero_of_repr (Nat.sub_self t) _ hcoord
  intro s t ht
  have := hsyz s t ht
  have : Subsingleton ((minimalSyz M hFin s).1.carrier t ⧸ decomposableA _ t) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- Connectivity vanishing: if `M_t = 0` for `t < K`, then `Ext_𝒜^{s,t}(M, 𝔽₂) = 0` for `t < K + s`. -/
theorem globalResExt_subsingleton_of_connected {M : GradedAModule}
    (P : GlobalFreeAResolution M) {K : ℕ} (hconn : ∀ t < K, Subsingleton (M.carrier t))
    (s t : ℕ) (ht : t < K + s) : Subsingleton (globalResExt P trivialAModule s t) := by
  let Pmin := minimalGlobalRes M (degreewiseFinite_of_globalFreeAResolution P)
  have e := global_ext_resolution_independent P Pmin trivialAModule s t
  have hg0 : Pmin.gens s t = 0 := minimalGlobalRes_gens_eq_zero_of_connected _ hconn s t ht
  have : Subsingleton (Fin (Pmin.gens s t) → ZMod 2) := by rw [hg0]; infer_instance
  have : Subsingleton (AHom (freeAFType (Pmin.gens s)) (suspendA t trivialAModule)) :=
    (freeAFTypeHomTrivEquiv (Pmin.gens s) t).toEquiv.subsingleton
  have : Subsingleton (globalResExt Pmin trivialAModule s t) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact e.toEquiv.subsingleton

end SymmetryPhysics.Topology.GeometricBordism
