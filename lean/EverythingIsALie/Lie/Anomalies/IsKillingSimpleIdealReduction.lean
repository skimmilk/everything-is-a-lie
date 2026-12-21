/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# Killing-Orthogonal Complements, Hereditary `[IsKilling]`, and Simple-Ideal Direct-Sum Reduction

For any field `K` and finite-dimensional `[LieAlgebra.IsKilling K L]`:
1. `killingOrthIdeal`, `killingOrthIdeal_inf_eq_bot`, `isCompl_killingOrthIdeal`,
   `commute_ideal_killingOrthIdeal`, `killingOrthIdeal_involutive`, `idealProdEquiv`.
2. `ideal_killingForm_eq_restrict`, `ideal_isKilling`, `ideal_killingForm_nondegenerate`,
   `ideal_isKilling_derivedSeries_one_eq_top`, `killingForm_prod_apply`, `prod_isKilling`, `fstIdeal`/`sndIdeal`.
3. `minimal_nonzero_ideal_isSimple`, `isKilling_eq_sSup_simple_ideals`,
   `isKilling_directSum_isInternal_simpleIdeals`, `isKilling_simpleIdeals_pairwise_killingOrth`,
   `isKilling_simpleIdealDirectSumEquiv`, `isKilling_exists_simple_ideal_decomp`,
   `isKilling_cubic_anomaly_splits_over_ideals`, `isKilling_cubic_anomaly_eq_zero_iff_simple_ideals`.
4. Concrete witness: `sl2_isSimple_rat` and `sl2_prod_sl2_simple_ideal_decomposition` (`so(4) ≅ sl₂ × sl₂`, dim `6`).
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix DirectSum
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Killing-Orthogonal Complement & Ideal-Complement Product Decomposition -/

section KillingOrthComplement
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Killing-orthogonal complement `I⊥ = {x : L | ∀ y ∈ I, κ(x, y) = 0}` as a Lie ideal. -/
noncomputable abbrev killingOrthIdeal (I : LieIdeal K L) : LieIdeal K L := LieIdeal.killingCompl K L I
theorem mem_killingOrthIdeal_iff (I : LieIdeal K L) {x : L} :
    x ∈ killingOrthIdeal I ↔ ∀ y ∈ I, killingForm K L x y = 0 := by
  simp only [killingOrthIdeal, LieIdeal.mem_killingCompl]
  exact ⟨fun h y hy => by rw [LieModule.traceForm_comm]; exact h y hy,
    fun h y hy => by rw [LieModule.traceForm_comm]; exact h y hy⟩
theorem killingOrthIdeal_inf_eq_bot [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : I ⊓ killingOrthIdeal I = ⊥ := (LieIdeal.isCompl_killingCompl I).inf_eq_bot
theorem killingOrthIdeal_sup_eq_top [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : I ⊔ killingOrthIdeal I = ⊤ := (LieIdeal.isCompl_killingCompl I).sup_eq_top
theorem isCompl_killingOrthIdeal [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : IsCompl I (killingOrthIdeal I) := LieIdeal.isCompl_killingCompl I
theorem commute_ideal_killingOrthIdeal [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) {x y : L} (hx : x ∈ I) (hy : y ∈ killingOrthIdeal I) : ⁅x, y⁆ = 0 := by
  have hmem : ⁅x, y⁆ ∈ I ⊓ killingOrthIdeal I :=
    ⟨lie_mem_left K L I x y hx, lie_mem_right K L (killingOrthIdeal I) x y hy⟩
  rw [killingOrthIdeal_inf_eq_bot I] at hmem; exact hmem
theorem killingOrthIdeal_involutive [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : killingOrthIdeal (killingOrthIdeal I) = I := by
  apply le_antisymm
  · intro z hz
    have hsup : z ∈ I ⊔ killingOrthIdeal I := by rw [killingOrthIdeal_sup_eq_top I]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup I (killingOrthIdeal I) z).mp hsup
    have ha' : a ∈ killingOrthIdeal (killingOrthIdeal I) := (mem_killingOrthIdeal_iff _).mpr fun y hy => by
      rw [LieModule.traceForm_comm]; exact (mem_killingOrthIdeal_iff I).mp hy a ha
    have hb' : b ∈ killingOrthIdeal I ⊓ killingOrthIdeal (killingOrthIdeal I) :=
      ⟨hb, by simpa using (killingOrthIdeal (killingOrthIdeal I)).sub_mem hz ha'⟩
    rw [killingOrthIdeal_inf_eq_bot (killingOrthIdeal I)] at hb'
    have hb0 : b = 0 := hb'; simpa [hb0] using ha
  · intro x hx; exact (mem_killingOrthIdeal_iff _).mpr fun y hy => by
      rw [LieModule.traceForm_comm]; exact (mem_killingOrthIdeal_iff I).mp hy x hx
theorem finrank_add_finrank_killingOrthIdeal [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : Module.finrank K I + Module.finrank K (killingOrthIdeal I) = Module.finrank K L :=
  Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_killingOrthIdeal I))

/-- Explicit Lie algebra isomorphism `(I × I⊥) ≃ₗ⁅K⁆ L` sending `(x, y) ↦ x + y`. -/
noncomputable def idealProdEquiv [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : (I × killingOrthIdeal I) ≃ₗ⁅K⁆ L := by
  let f : (I × killingOrthIdeal I) →ₗ⁅K⁆ L :=
    { toFun := fun p => (p.1 : L) + (p.2 : L)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, LieSubmodule.coe_add]; abel
      map_smul' := fun c p => by simp [smul_add]
      map_lie' := fun {p q} => by
        symm; change ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆ = (⁅p.1, q.1⁆ : L) + (⁅p.2, q.2⁆ : L)
        rw [add_lie, lie_add, lie_add, commute_ideal_killingOrthIdeal I p.1.2 q.2.2,
          ← lie_skew (p.2 : L) (q.1 : L), commute_ideal_killingOrthIdeal I q.1.2 p.2.2,
          neg_zero, add_zero, zero_add]; rfl }
  refine LieEquiv.ofBijective f ⟨fun p q hpq => ?_, fun z => ?_⟩
  · have hsub : ((p.1 : L) - (q.1 : L)) = (q.2 : L) - (p.2 : L) :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (q.2 : L) (q.1 : L)]; exact hpq)
    have hmem : (p.1 : L) - (q.1 : L) ∈ I ⊓ killingOrthIdeal I :=
      ⟨I.sub_mem p.1.2 q.1.2, hsub ▸ (killingOrthIdeal I).sub_mem q.2.2 p.2.2⟩
    rw [killingOrthIdeal_inf_eq_bot I] at hmem
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem)) (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem)).symm)
  · have hsup : z ∈ I ⊔ killingOrthIdeal I := by rw [killingOrthIdeal_sup_eq_top I]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup I (killingOrthIdeal I) z).mp hsup
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
@[simp] theorem idealProdEquiv_apply [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) (p : I × killingOrthIdeal I) : idealProdEquiv I p = (p.1 : L) + (p.2 : L) := rfl
end KillingOrthComplement

/-! ### 2. Restriction of `killingForm`, Hereditary `[IsKilling]`, Perfectness, & Products -/

section HereditaryIsKilling
variable {K L L₁ L₂ : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]

theorem ideal_killingForm_eq_restrict [FiniteDimensional K L] (I : LieIdeal K L) (x y : I) :
    killingForm K I x y = killingForm K L (x : L) (y : L) := by rw [LieIdeal.killingForm_eq]; rfl

/-- **Hereditary `[IsKilling]`:** Every ideal `I` of `[IsKilling K L]` carries `[IsKilling K I]`. -/
instance ideal_isKilling [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : LieAlgebra.IsKilling K I where
  killingCompl_top_eq_bot := by
    ext ⟨x, hx⟩
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left,
      LieSubmodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
    refine ⟨fun hI => ?_, fun h0 y => by have hx0 : (⟨x, hx⟩ : I) = 0 := Subtype.ext h0; rw [hx0, map_zero]⟩
    have hAll : ∀ z : L, killingForm K L z x = 0 := fun z => by
      have hmem : z ∈ I ⊔ killingOrthIdeal I := by rw [killingOrthIdeal_sup_eq_top I]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup I (killingOrthIdeal I) z).mp hmem
      rw [map_add, LinearMap.add_apply,
        show killingForm K L a x = 0 by simpa [ideal_killingForm_eq_restrict] using hI ⟨a, ha⟩,
        (mem_killingOrthIdeal_iff I).mp hb x hx, add_zero]
    have hker : x ∈ LinearMap.ker (killingForm K L) := by
      ext z; rw [LinearMap.zero_apply, LieModule.traceForm_comm]; exact hAll z
    simpa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] using hker
theorem ideal_killingForm_nondegenerate [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : (killingForm K I).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate K I

/-- **Perfectness of `[IsKilling]` Algebras:** `[L, L] = ⊤` for every finite-dimensional `[IsKilling]`. -/
theorem ideal_isKilling_derivedSeries_one_eq_top [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  let D : LieIdeal K L := LieAlgebra.derivedSeries K L 1
  have hAb : IsLieAbelian (killingOrthIdeal D) := ⟨fun x y => Subtype.ext <|
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L).1 _ fun z => by
      change killingForm K L ⁅(x : L), (y : L)⁆ z = 0; rw [LieModule.traceForm_apply_lie_apply]
      exact (mem_killingOrthIdeal_iff D).mp x.2 ⁅(y : L), z⁆
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (y : L)) (LieSubmodule.mem_top z))⟩
  have hbot : killingOrthIdeal D = ⊥ := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian _
  have hsup := killingOrthIdeal_sup_eq_top D; rwa [hbot, sup_bot_eq] at hsup

theorem killingForm_prod_apply [FiniteDimensional K L₁] [FiniteDimensional K L₂] (x y : L₁ × L₂) :
    killingForm K (L₁ × L₂) x y = killingForm K L₁ x.1 y.1 + killingForm K L₂ x.2 y.2 := by
  have hcomp : LieAlgebra.ad K (L₁ × L₂) x ∘ₗ LieAlgebra.ad K (L₁ × L₂) y =
      LinearMap.prodMap (LieAlgebra.ad K L₁ x.1 ∘ₗ LieAlgebra.ad K L₁ y.1)
        (LieAlgebra.ad K L₂ x.2 ∘ₗ LieAlgebra.ad K L₂ y.2) := LinearMap.ext fun ⟨_, _⟩ => rfl
  rw [killingForm_apply_apply, hcomp, LinearMap.trace_prodMap', ← killingForm_apply_apply, ← killingForm_apply_apply]

instance prod_isKilling [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] [LieAlgebra.IsKilling K L₂] : LieAlgebra.IsKilling K (L₁ × L₂) where
  killingCompl_top_eq_bot := by
    ext ⟨x₁, x₂⟩
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left,
      LieSubmodule.mem_bot, Prod.mk_eq_zero]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ y => by rw [h1, h2]; exact map_zero (killingForm K _ y)⟩
    · exact (LieAlgebra.IsKilling.killingForm_nondegenerate K L₁).1 x₁ fun y₁ => by
        have hy := h (y₁, 0)
        rwa [killingForm_prod_apply, map_zero, LinearMap.zero_apply, add_zero, LieModule.traceForm_comm] at hy
    · exact (LieAlgebra.IsKilling.killingForm_nondegenerate K L₂).1 x₂ fun y₂ => by
        have hy := h (0, y₂)
        rwa [killingForm_prod_apply, map_zero, LinearMap.zero_apply, zero_add, LieModule.traceForm_comm] at hy

def fstIdeal (K L₁ L₂ : Type*) [Field K] [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] : LieIdeal K (L₁ × L₂) := LieHom.ker (LieHom.snd K L₁ L₂)
def sndIdeal (K L₁ L₂ : Type*) [Field K] [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] : LieIdeal K (L₁ × L₂) := LieHom.ker (LieHom.fst K L₁ L₂)
@[simp] theorem mem_fstIdeal (x : L₁ × L₂) : x ∈ fstIdeal K L₁ L₂ ↔ x.2 = 0 := Iff.rfl
@[simp] theorem mem_sndIdeal (x : L₁ × L₂) : x ∈ sndIdeal K L₁ L₂ ↔ x.1 = 0 := Iff.rfl
theorem killingOrthIdeal_fstIdeal [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] : killingOrthIdeal (fstIdeal K L₁ L₂) = sndIdeal K L₁ L₂ := by
  ext ⟨a, b⟩; rw [mem_killingOrthIdeal_iff, mem_sndIdeal]
  refine ⟨fun h => (LieAlgebra.IsKilling.killingForm_nondegenerate K L₁).1 a fun y₁ => by
      have hy := h (y₁, 0) rfl; rwa [killingForm_prod_apply, map_zero, add_zero] at hy,
    fun ha y hy => by
      have hy2 : y.2 = 0 := hy
      rw [killingForm_prod_apply, ha, hy2, map_zero, LinearMap.zero_apply, map_zero, add_zero]⟩
theorem isCompl_fstIdeal_sndIdeal [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] [LieAlgebra.IsKilling K L₂] :
    IsCompl (fstIdeal K L₁ L₂) (sndIdeal K L₁ L₂) := by
  rw [← killingOrthIdeal_fstIdeal]; exact isCompl_killingOrthIdeal (fstIdeal K L₁ L₂)
theorem isAtom_fstIdeal_of_isSimple [LieAlgebra.IsSimple K L₁] : IsAtom (fstIdeal K L₁ L₂) := by
  refine ⟨fun hbot => ?_, fun J hJ => ?_⟩
  · obtain ⟨a, b, hab⟩ := (LieAlgebra.IsSimple.nontrivial K (L := L₁)).exists_pair_ne
    have ha : (a, (0 : L₂)) = 0 := by have h : (a, (0 : L₂)) ∈ fstIdeal K L₁ L₂ := rfl; rwa [hbot] at h
    have hb : (b, (0 : L₂)) = 0 := by have h : (b, (0 : L₂)) ∈ fstIdeal K L₁ L₂ := rfl; rwa [hbot] at h
    exact hab ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
  · let J' : LieIdeal K L₁ :=
      { toSubmodule := J.toSubmodule.map (LieHom.fst K L₁ L₂).toLinearMap
        lie_mem := by rintro x _ ⟨z, hz, rfl⟩; exact ⟨⁅(x, 0), z⁆, lie_mem_right K _ J (x, 0) z hz, rfl⟩ }
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K) J' with hJ0 | hJtop
    · rw [eq_bot_iff]; intro z hz; exact Prod.ext (by have hm : z.1 ∈ J' := ⟨z, hz, rfl⟩; rwa [hJ0] at hm) (hJ.le hz)
    · exfalso; apply hJ.ne; apply le_antisymm hJ.le; intro z hz
      obtain ⟨w, hw, hw1⟩ : z.1 ∈ J' := by rw [hJtop]; trivial
      rwa [show z = w from Prod.ext hw1.symm ((show z.2 = 0 from hz).trans (show w.2 = 0 from hJ.le hw).symm)]
theorem isAtom_sndIdeal_of_isSimple [LieAlgebra.IsSimple K L₂] : IsAtom (sndIdeal K L₁ L₂) := by
  refine ⟨fun hbot => ?_, fun J hJ => ?_⟩
  · obtain ⟨a, b, hab⟩ := (LieAlgebra.IsSimple.nontrivial K (L := L₂)).exists_pair_ne
    have ha : ((0 : L₁), a) = 0 := by have h : ((0 : L₁), a) ∈ sndIdeal K L₁ L₂ := rfl; rwa [hbot] at h
    have hb : ((0 : L₁), b) = 0 := by have h : ((0 : L₁), b) ∈ sndIdeal K L₁ L₂ := rfl; rwa [hbot] at h
    exact hab ((congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm)
  · let J' : LieIdeal K L₂ :=
      { toSubmodule := J.toSubmodule.map (LieHom.snd K L₁ L₂).toLinearMap
        lie_mem := by rintro x _ ⟨z, hz, rfl⟩; exact ⟨⁅(0, x), z⁆, lie_mem_right K _ J (0, x) z hz, rfl⟩ }
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K) J' with hJ0 | hJtop
    · rw [eq_bot_iff]; intro z hz; exact Prod.ext (hJ.le hz) (by have hm : z.2 ∈ J' := ⟨z, hz, rfl⟩; rwa [hJ0] at hm)
    · exfalso; apply hJ.ne; apply le_antisymm hJ.le; intro z hz
      obtain ⟨w, hw, hw2⟩ : z.2 ∈ J' := by rw [hJtop]; trivial
      rwa [show z = w from Prod.ext ((show z.1 = 0 from hz).trans (show w.1 = 0 from hJ.le hw).symm) hw2.symm]
end HereditaryIsKilling

/-! ### 3. Simple-Ideal Direct-Sum Decomposition & Cubic Anomaly Reduction -/

section SimpleIdealDecomposition
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

abbrev SimpleIdealK (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] := {I : LieIdeal K L // IsAtom I}
theorem minimal_nonzero_ideal_isAtom [FiniteDimensional K L] (S : LieIdeal K L) (hS : S ≠ ⊥)
    (hMin : ∀ J : LieIdeal K L, J ≠ ⊥ → J ≤ S → Module.finrank K S ≤ Module.finrank K J) : IsAtom S := by
  refine ⟨hS, fun J hJS => ?_⟩; by_contra hJne
  have hlt : J.toSubmodule < S.toSubmodule :=
    lt_of_le_of_ne hJS.le fun hEq => hJS.ne (by ext x; change x ∈ J.toSubmodule ↔ x ∈ S.toSubmodule; rw [hEq])
  exact not_lt_of_ge (hMin J hJne hJS.le) (Submodule.finrank_lt_finrank_of_lt hlt)
theorem minimal_nonzero_ideal_isSimple [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (S : LieIdeal K L) (hS : S ≠ ⊥)
    (hMin : ∀ J : LieIdeal K L, J ≠ ⊥ → J ≤ S → Module.finrank K S ≤ Module.finrank K J) :
    LieAlgebra.IsSimple K S := LieAlgebra.IsSemisimple.isSimple_of_isAtom S (minimal_nonzero_ideal_isAtom S hS hMin)
theorem isAtom_ideal_isSimple_and_isKilling [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (S : LieIdeal K L) (hS : IsAtom S) : LieAlgebra.IsSimple K S ∧ LieAlgebra.IsKilling K S :=
  ⟨LieAlgebra.IsSemisimple.isSimple_of_isAtom S hS, ideal_isKilling S⟩
theorem isKilling_iSupIndep_simpleIdeals [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    iSupIndep (fun I : SimpleIdealK K L => I.1.toSubmodule) := by
  intro I; rw [disjoint_iff]
  have hind : Disjoint I.1 (sSup ({J : LieIdeal K L | IsAtom J} \ {I.1})) :=
    LieAlgebra.IsSemisimple.sSupIndep_isAtom I.2
  have hsup : (⨆ (J : SimpleIdealK K L) (_ : J ≠ I), J.1.toSubmodule) =
      (sSup ({J : LieIdeal K L | IsAtom J} \ {I.1}) : LieIdeal K L).toSubmodule := by
    rw [show (⨆ (J : SimpleIdealK K L) (_ : J ≠ I), J.1.toSubmodule) =
        (⨆ (J : SimpleIdealK K L) (_ : J ≠ I), J.1 : LieIdeal K L).toSubmodule by
      simp only [LieSubmodule.iSup_toSubmodule]]
    congr 1; exact le_antisymm
      (iSup₂_le fun J hJI => le_sSup (α := LieIdeal K L) ⟨J.2, fun hEq => hJI (Subtype.ext hEq)⟩)
      (sSup_le (α := LieIdeal K L) fun J hJ => le_iSup₂_of_le ⟨J, hJ.1⟩ (fun hEq => hJ.2 (congrArg Subtype.val hEq)) le_rfl)
  rw [hsup, ← LieSubmodule.inf_toSubmodule, ← LieSubmodule.bot_toSubmodule (R := K) (L := L) (M := L)]
  exact congrArg (fun N : LieIdeal K L => N.toSubmodule) hind.eq_bot
theorem isKilling_eq_sSup_simple_ideals [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    (⨆ I : SimpleIdealK K L, I.1) = ⊤ := by
  have hsup : (⨆ I : SimpleIdealK K L, I.1) = sSup {I : LieIdeal K L | IsAtom I} :=
    le_antisymm (iSup_le fun I => le_sSup (α := LieIdeal K L) I.2)
      (sSup_le (α := LieIdeal K L) fun I hI => le_iSup (fun J : SimpleIdealK K L => J.1) ⟨I, hI⟩)
  rw [hsup, LieAlgebra.IsSemisimple.sSup_atoms_eq_top]
instance finite_simpleIdealK [FiniteDimensional K L] [LieAlgebra.IsKilling K L] : Finite (SimpleIdealK K L) := by
  let _ : Fintype {I : SimpleIdealK K L // I.1.toSubmodule ≠ ⊥} :=
    (isKilling_iSupIndep_simpleIdeals (K := K) (L := L)).fintypeNeBotOfFiniteDimensional
  exact Finite.of_equiv {I : SimpleIdealK K L // I.1.toSubmodule ≠ ⊥}
    { toFun := Subtype.val, invFun := fun I => ⟨I, fun hbot => I.2.1 ((LieSubmodule.toSubmodule_eq_bot (N := I.1)).mp hbot)⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
open Classical in
theorem isKilling_directSum_isInternal_simpleIdeals [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    DirectSum.IsInternal (fun I : SimpleIdealK K L => I.1.toSubmodule) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top isKilling_iSupIndep_simpleIdeals
    (by rw [← LieSubmodule.iSup_toSubmodule, isKilling_eq_sSup_simple_ideals, LieSubmodule.top_toSubmodule])
theorem isKilling_simpleIdeals_pairwise_commute [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {I J : SimpleIdealK K L} (hIJ : I ≠ J) {x y : L} (hx : x ∈ I.1) (hy : y ∈ J.1) : ⁅x, y⁆ = 0 := by
  have hdisj := (isKilling_iSupIndep_simpleIdeals (K := K) (L := L)).pairwiseDisjoint hIJ
  have hmem : ⁅x, y⁆ ∈ I.1.toSubmodule ⊓ J.1.toSubmodule := ⟨lie_mem_left K L I.1 x y hx, lie_mem_right K L J.1 x y hy⟩
  rw [hdisj.eq_bot] at hmem; exact hmem
theorem isKilling_simpleIdeal_le_killingOrthIdeal [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {I J : SimpleIdealK K L} (hIJ : I ≠ J) : J.1 ≤ killingOrthIdeal I.1 := by
  have hInf : J.1 ⊓ killingOrthIdeal I.1 = J.1 := by
    rcases J.2.le_iff.mp (inf_le_left : J.1 ⊓ killingOrthIdeal I.1 ≤ J.1) with hbot | hEq
    · exfalso; apply LieAlgebra.IsSemisimple.non_abelian_of_isAtom J.1 J.2; refine ⟨fun u v => Subtype.ext ?_⟩
      have hmem : ⁅(u : L), (v : L)⁆ ∈ J.1 ⊓ killingOrthIdeal I.1 := by
        refine ⟨lie_mem_right K L J.1 u.1 v.1 v.2, (mem_killingOrthIdeal_iff I.1).mpr fun x hx => ?_⟩
        rw [LieModule.traceForm_comm, ← LieModule.traceForm_apply_lie_apply,
          isKilling_simpleIdeals_pairwise_commute hIJ hx u.2, map_zero, LinearMap.zero_apply]
      rw [hbot] at hmem; exact hmem
    · exact hEq
  rw [← hInf]; exact inf_le_right
theorem isKilling_simpleIdeals_pairwise_killingOrth [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {I J : SimpleIdealK K L} (hIJ : I ≠ J) {x y : L} (hx : x ∈ I.1) (hy : y ∈ J.1) : killingForm K L x y = 0 := by
  rw [LieModule.traceForm_comm]; exact (mem_killingOrthIdeal_iff I.1).mp (isKilling_simpleIdeal_le_killingOrthIdeal hIJ hy) x hx
open Classical in
noncomputable def isKilling_simpleIdealDirectSumEquiv [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] : (⨁ I : SimpleIdealK K L, I.1) ≃ₗ⁅K⁆ L :=
  LieEquiv.ofBijective (DirectSum.toLieAlgebra L (fun I : SimpleIdealK K L => I.1.incl)
    (fun _ _ hIJ x y => isKilling_simpleIdeals_pairwise_commute hIJ x.2 y.2))
    (isKilling_directSum_isInternal_simpleIdeals (K := K) (L := L))

/-- **Headline Theorem 1 (Simple-Ideal Direct-Sum Decomposition for Every `[IsKilling]`):** -/
theorem isKilling_exists_simple_ideal_decomp [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    ∃ (S : Finset (LieIdeal K L)),
      (∀ I ∈ S, LieAlgebra.IsSimple K I ∧ LieAlgebra.IsKilling K I) ∧ S.sup id = ⊤ ∧
      (∀ I ∈ S, ∀ J ∈ S, I ≠ J →
        I ⊓ J = ⊥ ∧ (∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 ∧ killingForm K L x y = 0)) := by
  classical
  let _ : Fintype (SimpleIdealK K L) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun I : SimpleIdealK K L => I.1), ?_, ?_, ?_⟩
  · intro I hI; obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hI; exact isAtom_ideal_isSimple_and_isKilling J.1 J.2
  · rw [Finset.sup_image]
    have hEq : (Finset.univ.sup (fun I : SimpleIdealK K L => I.1)) = ⨆ I : SimpleIdealK K L, I.1 :=
      le_antisymm (Finset.sup_le fun I _ => le_iSup (fun J : SimpleIdealK K L => J.1) I)
        (iSup_le fun I => Finset.le_sup (f := fun J : SimpleIdealK K L => J.1) (Finset.mem_univ I))
    rw [show id ∘ (fun I : SimpleIdealK K L => I.1) = (fun I : SimpleIdealK K L => I.1) from rfl,
      hEq, isKilling_eq_sSup_simple_ideals]
  · intro I hI J hJ hIJ
    obtain ⟨I', -, rfl⟩ := Finset.mem_image.mp hI; obtain ⟨J', -, rfl⟩ := Finset.mem_image.mp hJ
    have hne : I' ≠ J' := fun h => hIJ (congrArg Subtype.val h)
    refine ⟨?_, fun x hx y hy => ⟨isKilling_simpleIdeals_pairwise_commute hne hx hy,
      isKilling_simpleIdeals_pairwise_killingOrth hne hx hy⟩⟩
    have hdisj := (isKilling_iSupIndep_simpleIdeals (K := K) (L := L)).pairwiseDisjoint hne
    ext x; change x ∈ I'.1.toSubmodule ⊓ J'.1.toSubmodule ↔ x ∈ (⊥ : Submodule K L); rw [hdisj.eq_bot]

/-- **Mixed-Ideal Vanishing:** `T x₁ y₁ z₂ = 0` for all `x₁, y₁ ∈ I`, `z₂ ∈ I⊥`. -/
theorem isKilling_invSym3_mixed_eq_zero [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (T : InvSym3FormK K L) (I : LieIdeal K L) {x₁ y₁ z₂ : L}
    (hx₁ : x₁ ∈ I) (hy₁ : y₁ ∈ I) (hz₂ : z₂ ∈ killingOrthIdeal I) : T x₁ y₁ z₂ = 0 := by
  have hspan : (⟨z₂, hz₂⟩ : killingOrthIdeal I) ∈
      Submodule.span K {⁅u, v⁆ | (u : killingOrthIdeal I) (v : killingOrthIdeal I)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, ideal_isKilling_derivedSeries_one_eq_top]; trivial
  refine Submodule.span_induction (p := fun (w : killingOrthIdeal I) _ => T x₁ y₁ (w : L) = 0)
    ?_ (by change T.toFun x₁ y₁ 0 = 0; simp)
    (fun a b _ _ ha hb => by simp [LieSubmodule.coe_add, ha, hb]) (fun c a _ ha => by simp [ha]) hspan
  rintro _ ⟨u, v, rfl⟩
  have hinv := T.lie_inv' (u : L) x₁ y₁ (v : L)
  have hux : ⁅(u : L), x₁⁆ = 0 := by rw [← lie_skew, commute_ideal_killingOrthIdeal I hx₁ u.2, neg_zero]
  have huy : ⁅(u : L), y₁⁆ = 0 := by rw [← lie_skew, commute_ideal_killingOrthIdeal I hy₁ u.2, neg_zero]
  have h0 : T 0 y₁ (v : L) = 0 := by change T.toFun 0 y₁ (v : L) = 0; simp
  have h1 : T x₁ 0 (v : L) = 0 := by change T.toFun x₁ 0 (v : L) = 0; simp
  rw [hux, huy, h0, h1, zero_add, zero_add] at hinv; exact hinv

theorem isKilling_invSym3_splits_over_ideal [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (T : InvSym3FormK K L) (I : LieIdeal K L) {x₁ y₁ z₁ x₂ y₂ z₂ : L}
    (hx₁ : x₁ ∈ I) (hy₁ : y₁ ∈ I) (hz₁ : z₁ ∈ I)
    (hx₂ : x₂ ∈ killingOrthIdeal I) (hy₂ : y₂ ∈ killingOrthIdeal I) (hz₂ : z₂ ∈ killingOrthIdeal I) :
    T (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = T x₁ y₁ z₁ + T x₂ y₂ z₂ := by
  have h1 := isKilling_invSym3_mixed_eq_zero T I hx₁ hy₁ hz₂
  have h2 : T x₁ y₂ z₁ = 0 := by rw [← T.symm23']; exact isKilling_invSym3_mixed_eq_zero T I hx₁ hz₁ hy₂
  have h3 : T x₂ y₁ z₁ = 0 := by rw [T.cycle]; exact isKilling_invSym3_mixed_eq_zero T I hy₁ hz₁ hx₂
  have h4 := isKilling_invSym3_mixed_eq_zero T (killingOrthIdeal I) hx₂ hy₂ (by rwa [killingOrthIdeal_involutive])
  have h5 : T x₂ y₁ z₂ = 0 := by
    rw [← T.symm23']; exact isKilling_invSym3_mixed_eq_zero T _ hx₂ hz₂ (by rwa [killingOrthIdeal_involutive])
  have h6 : T x₁ y₂ z₂ = 0 := by
    rw [T.cycle]; exact isKilling_invSym3_mixed_eq_zero T _ hy₂ hz₂ (by rwa [killingOrthIdeal_involutive])
  simp only [T.add₁, T.add₂, T.add₃, h1, h2, h3, h4, h5, h6, add_zero, zero_add]

/-- **Headline Theorem 2 (Exact Cubic Anomaly Splitting over Complementary Ideals):** -/
theorem isKilling_cubic_anomaly_splits_over_ideals [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) (I : LieIdeal K L)
    {x₁ y₁ z₁ x₂ y₂ z₂ : L} (hx₁ : x₁ ∈ I) (hy₁ : y₁ ∈ I) (hz₁ : z₁ ∈ I)
    (hx₂ : x₂ ∈ killingOrthIdeal I) (hy₂ : y₂ ∈ killingOrthIdeal I) (hz₂ : z₂ ∈ killingOrthIdeal I) :
    repSymCubicTraceK K ρ (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) =
      repSymCubicTraceK K ρ x₁ y₁ z₁ + repSymCubicTraceK K ρ x₂ y₂ z₂ :=
  isKilling_invSym3_splits_over_ideal (repSymCubicFormK K ρ) I hx₁ hy₁ hz₁ hx₂ hy₂ hz₂

/-- **Headline Theorem 3 (Reduction of Semisimple Cubic Anomalies to Simple Ideals):** -/
theorem isKilling_cubic_anomaly_eq_zero_iff_simple_ideals [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ↔
      (∀ I : SimpleIdealK K L, ∀ x y z : I.1, repSymCubicTraceK K (ρ.comp I.1.incl) x y z = 0) := by
  refine ⟨fun hAll I x y z => hAll x.1 y.1 z.1, fun hSimple => ?_⟩
  let T := repSymCubicFormK K ρ
  have hTop : (⨆ I : SimpleIdealK K L, I.1.toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, isKilling_eq_sSup_simple_ideals, LieSubmodule.top_toSubmodule]
  have hlin : ∀ (φ : L →ₗ[K] K), (∀ I : SimpleIdealK K L, ∀ x ∈ I.1, φ x = 0) → ∀ x : L, φ x = 0 :=
    fun φ hI x => LinearMap.mem_ker.mp ((show (⊤ : Submodule K L) ≤ LinearMap.ker φ by
      rw [← hTop]; exact iSup_le fun I u hu => LinearMap.mem_ker.mpr (hI I u hu)) trivial)
  have hTriple : ∀ (I J M : SimpleIdealK K L) {x y z : L},
      x ∈ I.1 → y ∈ J.1 → z ∈ M.1 → T x y z = 0 := fun I J M {x y z} hx hy hz => by
    by_cases hIJ : I = J
    · subst hIJ; by_cases hIM : I = M
      · subst hIM; exact hSimple I ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
      · exact isKilling_invSym3_mixed_eq_zero T I.1 hx hy (isKilling_simpleIdeal_le_killingOrthIdeal hIM hz)
    · by_cases hIM : I = M
      · subst hIM; rw [← T.symm23']
        exact isKilling_invSym3_mixed_eq_zero T I.1 hx hz (isKilling_simpleIdeal_le_killingOrthIdeal hIJ hy)
      · rw [T.cycle]; exact isKilling_invSym3_mixed_eq_zero T (killingOrthIdeal I.1)
          (isKilling_simpleIdeal_le_killingOrthIdeal hIJ hy)
          (isKilling_simpleIdeal_le_killingOrthIdeal hIM hz) (by rwa [killingOrthIdeal_involutive])
  intro x y z
  refine hlin ((T.toFun.flip y).flip z) (fun I u hu => ?_) x
  refine hlin ((T.toFun u).flip z) (fun J v hv => ?_) y
  exact hlin (T.toFun u v) (fun M w hw => hTriple I J M hu hv hw) z
end SimpleIdealDecomposition

/-! ### 4. Concrete Witness: `sl₂(ℚ) × sl₂(ℚ)` (`so(4) ≅ sl₂ × sl₂`, dim `6`) -/

section ConcreteSL2ProdWitness
private lemma sl2Rat_bracket_EF : ⁅sl2GenEK ℚ, sl2GenFK ℚ⁆ = sl2GenHK ℚ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]
private lemma sl2Rat_bracket_HE : ⁅sl2GenHK ℚ, sl2GenEK ℚ⁆ = (2 : ℚ) • sl2GenEK ℚ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenEK]; try norm_num)
private lemma sl2Rat_bracket_HF : ⁅sl2GenHK ℚ, sl2GenFK ℚ⁆ = (-2 : ℚ) • sl2GenFK ℚ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenFK]; try norm_num)
private lemma sl2Rat_decomp (A : SpecialLinear.sl (Fin 2) ℚ) :
    A = A.val 0 0 • sl2GenHK ℚ + A.val 0 1 • sl2GenEK ℚ + A.val 1 0 • sl2GenFK ℚ := by
  have htr : A.val 0 0 + A.val 1 1 = 0 := by
    simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]; linarith

/-- Mathlib's `SpecialLinear.sl (Fin 2) ℚ` is a simple Lie algebra (`LieAlgebra.IsSimple`). -/
instance sl2_isSimple_rat : LieAlgebra.IsSimple ℚ (SpecialLinear.sl (Fin 2) ℚ) where
  non_abelian := fun hAb => by
    have h0 : ⁅sl2GenHK ℚ, sl2GenEK ℚ⁆ = 0 := hAb.trivial (sl2GenHK ℚ) (sl2GenEK ℚ)
    rw [sl2Rat_bracket_HE] at h0
    have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ => M.val 0 1) h0; simp [sl2GenEK] at h01
  eq_bot_or_eq_top := fun I => by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right; rw [eq_top_iff]
      have hH_top : sl2GenHK ℚ ∈ I → ∀ A : SpecialLinear.sl (Fin 2) ℚ, A ∈ I := fun hH A => by
        have hE : sl2GenEK ℚ ∈ I := by
          have h := I.smul_mem (1 / 2 : ℚ) (lie_mem_left ℚ _ I (sl2GenHK ℚ) (sl2GenEK ℚ) hH)
          rw [sl2Rat_bracket_HE, smul_smul] at h; simpa using h
        have hF : sl2GenFK ℚ ∈ I := by
          have h := I.smul_mem (-1 / 2 : ℚ) (lie_mem_left ℚ _ I (sl2GenHK ℚ) (sl2GenFK ℚ) hH)
          rw [sl2Rat_bracket_HF, smul_smul] at h; simpa using h
        rw [sl2Rat_decomp A]; exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)
      obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by
        by_contra hall; push Not at hall; exact hbot (eq_bot_iff.mpr fun x hx => hall x hx)
      have h1 : ⁅sl2GenHK ℚ, A⁆ ∈ I := lie_mem_right ℚ _ I (sl2GenHK ℚ) A hAI
      have h2 : ⁅sl2GenHK ℚ, ⁅sl2GenHK ℚ, A⁆⁆ ∈ I := lie_mem_right ℚ _ I (sl2GenHK ℚ) _ h1
      have h1eq : ⁅sl2GenHK ℚ, A⁆ = (2 * A.val 0 1) • sl2GenEK ℚ + (-2 * A.val 1 0) • sl2GenFK ℚ := by
        conv_lhs => rw [sl2Rat_decomp A]
        simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, sl2Rat_bracket_HE, sl2Rat_bracket_HF, smul_smul]; ring_nf
      have h2eq : ⁅sl2GenHK ℚ, ⁅sl2GenHK ℚ, A⁆⁆ = (4 * A.val 0 1) • sl2GenEK ℚ + (4 * A.val 1 0) • sl2GenFK ℚ := by
        rw [h1eq]; simp only [lie_add, lie_smul, sl2Rat_bracket_HE, sl2Rat_bracket_HF, smul_smul]; ring_nf
      by_cases hb : A.val 0 1 ≠ 0
      · have hE : sl2GenEK ℚ ∈ I := by
          have hsum := I.add_mem h2 (I.smul_mem (2 : ℚ) h1); rw [h2eq, h1eq] at hsum
          have h8eq : (8 * A.val 0 1) • sl2GenEK ℚ = ((4 * A.val 0 1) • sl2GenEK ℚ + (4 * A.val 1 0) • sl2GenFK ℚ) +
              (2 : ℚ) • ((2 * A.val 0 1) • sl2GenEK ℚ + (-2 * A.val 1 0) • sl2GenFK ℚ) := by module
          have hsc := I.smul_mem (8 * A.val 0 1)⁻¹ (h8eq ▸ hsum)
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hb), one_smul] at hsc; exact hsc
        exact fun X _ => hH_top (by rw [← sl2Rat_bracket_EF]; exact lie_mem_left ℚ _ I _ _ hE) X
      · push Not at hb; by_cases hc : A.val 1 0 ≠ 0
        · have hF : sl2GenFK ℚ ∈ I := by
            rw [h2eq, hb, mul_zero, zero_smul, zero_add] at h2
            have hsc := I.smul_mem (4 * A.val 1 0)⁻¹ h2
            rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul] at hsc; exact hsc
          exact fun X _ => hH_top (by rw [← sl2Rat_bracket_EF]; exact lie_mem_right ℚ _ I _ _ hF) X
        · push Not at hc
          have ha : A.val 0 0 ≠ 0 := fun ha0 => hA0 (by rw [sl2Rat_decomp A, ha0, hb, hc]; simp)
          have hAeq : A = A.val 0 0 • sl2GenHK ℚ := by
            conv_lhs => rw [sl2Rat_decomp A]; rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero]
          have hsc := I.smul_mem (A.val 0 0)⁻¹ (hAeq ▸ hAI)
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsc; exact fun X _ => hH_top hsc X
theorem sl2_finrank_rat : Module.finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) = 3 := by
  let e : SpecialLinear.sl (Fin 2) ℚ ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun A => ![A.val 0 0, A.val 0 1, A.val 1 0]
      invFun := fun v => ⟨!![v 0, v 1; v 2, -v 0], by change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun A => by
        have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
      right_inv := fun _ => by ext i; fin_cases i <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
instance sl2_prod_sl2_isKilling : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) := prod_isKilling

/-- **Concrete Witness (`so(4) ≅ sl₂(ℚ) × sl₂(ℚ)`, dim `6`):** -/
theorem sl2_prod_sl2_simple_ideal_decomposition :
    let L := SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ
    let I₁ := fstIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ)
    let I₂ := sndIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ)
    Module.finrank ℚ L = 6 ∧ killingOrthIdeal I₁ = I₂ ∧ IsCompl I₁ I₂ ∧ IsAtom I₁ ∧ IsAtom I₂ ∧
    LieAlgebra.IsSimple ℚ I₁ ∧ LieAlgebra.IsSimple ℚ I₂ ∧ LieAlgebra.IsKilling ℚ I₁ ∧ LieAlgebra.IsKilling ℚ I₂ ∧
    (∀ I : LieIdeal ℚ L, IsAtom I ↔ I = I₁ ∨ I = I₂) := by
  intro L I₁ I₂
  have hAtom1 : IsAtom I₁ := isAtom_fstIdeal_of_isSimple; have hAtom2 : IsAtom I₂ := isAtom_sndIdeal_of_isSimple
  have horth : killingOrthIdeal I₁ = I₂ := killingOrthIdeal_fstIdeal
  have hClass : ∀ I : LieIdeal ℚ L, IsAtom I ↔ I = I₁ ∨ I = I₂ := fun I => by
    refine ⟨fun hI => ?_, fun h => h.elim (fun h1 => h1 ▸ hAtom1) (fun h2 => h2 ▸ hAtom2)⟩
    by_cases h1 : I = I₁
    · exact Or.inl h1
    · right; have hle : I ≤ I₂ := by
        rw [← horth]; exact isKilling_simpleIdeal_le_killingOrthIdeal (I := ⟨I₁, hAtom1⟩) (J := ⟨I, hI⟩) (fun hEq => h1 (congrArg Subtype.val hEq).symm)
      exact (hAtom2.le_iff.mp hle).resolve_left hI.1
  exact ⟨by rw [Module.finrank_prod, sl2_finrank_rat], horth, isCompl_fstIdeal_sndIdeal,
    hAtom1, hAtom2, (isAtom_ideal_isSimple_and_isKilling I₁ hAtom1).1,
    (isAtom_ideal_isSimple_and_isKilling I₂ hAtom2).1, ideal_isKilling I₁, ideal_isKilling I₂, hClass⟩
end ConcreteSL2ProdWitness

end EverythingIsALie.Lie.Anomalies