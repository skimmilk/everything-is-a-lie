/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedRootSysModelsBridge
import EverythingIsALie.Lie.Anomalies.G2IsKillingAllRepsAnomalyFree
import EverythingIsALie.Lie.Algebras.ExceptionalE8E7E6

/-!
# Concrete `RootSysModel` and `CertifiedPosRoots` Bridges for Exceptional `G₂` and `E₆`

Completes the concrete `RootSysModel` and `CertifiedPosRoots` bridge for the two exceptional
algebras (`G₂` and `E₆`) and bundles all nine algebras beyond `sl₂(ℂ)` into concrete
`SimpleHighestWeight` module trilinear singlet multiplicity theorems:

1. **Universal `LieAlgebra.Basis` / `GeckConstruction` Bridge (`basisRootSysModel`) & Exceptional `E₆`**:
   binds `(RootPairing.GeckConstruction.basis b).base` to any connected `RootSys` matching
   `b.cartanMatrix`, instantiates `e6RootSysModel` and `e6CertifiedPosRoots` on `e6LieAlgebra`,
   and proves `mult(0, V_27 ⊗ V_27 ⊗ V_27) = 1` and `mult(0, V_27 ⊗ V_27 ⊗ V_{27̄}) = 0`.
2. **Exceptional `G₂` (`g2InsideD4` over `ℚ`)**: constructs the simple-root base
   `g2PosBase = {α_short = (0, 1), α_long = (1, -1)}` on `g2CartanLie`, binds `g2RootSysModel`
   and `g2CertifiedPosRoots`, and proves `mult(0, V_7 ⊗ V_7 ⊗ V_7) = 1`.
3. **Master Bundle (`all_nine_algebras_trilinear_singlet_concrete`)**: collects the concrete
   `SimpleHighestWeight` module trilinear singlet theorems across `SU(3)`, `SU(4)`, `SU(5)`,
   `Sp(2)`, `G₂`, `SO(7)`, `SO(8)`, `SO(10)`, and `E₆`.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

section ExceptionalModels
noncomputable section

open scoped Matrix BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie

/-! ### 1. Universal `LieAlgebra.Basis` / `GeckConstruction` Bridge & Exceptional `E₆` -/

/-- Universal `RootSysModel` for any split semisimple `[LieAlgebra.IsKilling K L]` algebra
equipped with a Mathlib `LieAlgebra.Basis ι H` (in particular any `GeckConstruction` algebra),
given a surjection `g : Fin R.rank → ι` matching `R.cartan` to `B.A`. -/
def basisRootSysModel {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LieAlgebra.Basis ι H) {R : RootSys}
    (g : Fin R.rank → ι)
    (hsurj : Function.Surjective g)
    (hvalid : isConnectedCartan R = true)
    (hcartan : ∀ i j : Fin R.rank, getInt (getRow R.cartan i.1) j.1 = B.A (g i) (g j)) :
    RootSysModel B.base R :=
  rootSysModel_of_cartan B.base (fun i => (B.baseSupportEquiv (g i)).1)
    (fun r => ⟨fun hr => by
      obtain ⟨i, hi⟩ := hsurj (B.baseSupportEquiv.symm ⟨r, hr⟩)
      exact ⟨i, by simp [hi]⟩,
      fun ⟨i, hi⟩ => by subst hi; exact (B.baseSupportEquiv (g i)).2⟩)
    hvalid
    fun i j => by
      have hcm := B.base.algebraMap_cartanMatrixIn_apply ℤ
        (B.baseSupportEquiv (g i)) (B.baseSupportEquiv (g j))
      have hcm_eq : B.base.cartanMatrix (B.baseSupportEquiv (g i)) (B.baseSupportEquiv (g j)) =
          B.A (g i) (g j) := by
        have := congrFun (congrFun B.cartanMatrix_base_eq (B.baseSupportEquiv (g i))) (B.baseSupportEquiv (g j))
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
      have hpair : (IsKilling.rootSystem H).coroot' (B.baseSupportEquiv (g j)).1
          ((IsKilling.rootSystem H).root (B.baseSupportEquiv (g i)).1) = ((B.A (g i) (g j) : ℤ) : K) := by
        change (IsKilling.rootSystem H).pairing (B.baseSupportEquiv (g i)).1 (B.baseSupportEquiv (g j)).1 = _
        rw [← hcm]
        change (algebraMap ℤ K) (B.base.cartanMatrix (B.baseSupportEquiv (g i)) (B.baseSupportEquiv (g j))) = _
        rw [hcm_eq]; simp
      rw [hpair, hcartan i j]

/-- Cartan subalgebra and simple-root base of `e6LieAlgebra` from Mathlib's `GeckConstruction`. -/
abbrev e6Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (e6Base ℂ)
abbrev e6PosBase : (IsKilling.rootSystem e6Cartan).Base :=
  (RootPairing.GeckConstruction.basis (e6Base ℂ)).base

private def e6NodePerm : Fin 6 → Fin 6
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 1

private def e6BaseIdx (i : Fin rsE6.rank) : (e6Base ℂ).support :=
  ⟨e8SubSimpleIdx (le_refl 6) (by decide) (e6NodePerm i),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def e6RootSysModel : RootSysModel e6PosBase rsE6 :=
  basisRootSysModel (RootPairing.GeckConstruction.basis (e6Base ℂ)) e6BaseIdx
    (fun ⟨r, hr⟩ => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr
      obtain ⟨i, hi⟩ : ∃ i : Fin 6, e6NodePerm i = k := by
        fin_cases k
        exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
      exact ⟨i, Subtype.ext (by dsimp [e6BaseIdx]; rw [hi, hk])⟩)
    (by decide)
    fun i j => by
      dsimp only [rsE6] at i j
      rw [RootPairing.GeckConstruction.basis_A_eq]
      change getInt (getRow rsE6.cartan i.1) j.1 =
        (e6Base ℂ).cartanMatrix ⟨e8SubSimpleIdx (le_refl 6) (by decide) (e6NodePerm i), _⟩
          ⟨e8SubSimpleIdx (le_refl 6) (by decide) (e6NodePerm j), _⟩
      rw [e6Base_cartanMatrix_eq ℂ (e6NodePerm i) (e6NodePerm j)]
      fin_cases i <;> fin_cases j <;> rfl

private lemma checkPosRootsCert_rsE6 : checkPosRootsCert rsE6 (generatePosRoots rsE6) = true := by
  decide

def e6CertifiedPosRoots : CertifiedPosRoots e6RootSysModel (generatePosRoots rsE6) :=
  certifiedPosRoots_of_check e6RootSysModel (generatePosRoots rsE6) checkPosRootsCert_rsE6

/-! ### 2. Exceptional `G₂` (`g2InsideD4` over `ℚ`) -/

local instance g2Root_decEq : DecidableEq g2CartanLie.root := Classical.decEq _

private def g2H0' : g2CartanLie := ⟨g2H0, Submodule.subset_span (by simp)⟩
private def g2H1' : g2CartanLie := ⟨g2H1, Submodule.subset_span (by simp)⟩
private lemma g2CartanLie_coe_add (x y : g2CartanLie) : ((x + y : g2CartanLie) : g2InsideD4) = x.1 + y.1 := rfl
private lemma g2CartanLie_coe_smul (c : ℚ) (x : g2CartanLie) : ((c • x : g2CartanLie) : g2InsideD4) = c • x.1 := rfl
private lemma g2H0'_coe : (g2H0' : g2InsideD4) = g2H0 := rfl
private lemma g2H1'_coe : (g2H1' : g2InsideD4) = g2H1 := rfl

private lemma g2CartanLie_dual_lincomb (f : Module.Dual ℚ g2CartanLie) (a b : ℚ) (x y : g2CartanLie) :
    f (a • x + b • y) = a * f x + b * f y := by
  change f.toFun (a • x + b • y) = _
  rw [f.map_add', f.map_smul', f.map_smul']; rfl

private lemma g2_killingForm_lincomb (a b : ℚ) (x y z : g2InsideD4) :
    killingForm ℚ g2InsideD4 (a • x + b • y) z =
      a * killingForm ℚ g2InsideD4 x z + b * killingForm ℚ g2InsideD4 y z := by
  change ((killingForm ℚ g2InsideD4).toFun (a • x + b • y)) z = _
  rw [(killingForm ℚ g2InsideD4).map_add', (killingForm ℚ g2InsideD4).map_smul',
    (killingForm ℚ g2InsideD4).map_smul']; rfl

/-- Root functional `g2RootL k : Dual ℚ g2CartanLie` on the Cartan Lie subalgebra `g2CartanLie`. -/
private def g2RootL (k : Fin 12) : Module.Dual ℚ g2CartanLie where
  toFun h := (g2RootCoeff k).1 * g2EquivFin14 h.1 0 + (g2RootCoeff k).2 * g2EquivFin14 h.1 1
  map_add' x y := by rw [g2CartanLie_coe_add, map_add]; simp only [Pi.add_apply]; ring
  map_smul' c x := by rw [g2CartanLie_coe_smul, map_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma g2CartanLie_eq_lincomb (h : g2CartanLie) :
    h = g2EquivFin14 h.1 0 • g2H0' + g2EquivFin14 h.1 1 • g2H1' := by
  have hspan : ∃ a b : ℚ, h.1 = a • g2H0 + b • g2H1 := by
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ h.2
    · rintro _ (rfl | rfl); exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by module⟩
    · rintro c _ _ ⟨a, b, rfl⟩; exact ⟨c * a, c * b, by module⟩
  obtain ⟨a, b, hab⟩ := hspan
  have h0 : g2EquivFin14 h.1 0 = a := by rw [hab, map_add, map_smul, map_smul]; simp [g2H0, g2H1, g2Gen]
  have h1 : g2EquivFin14 h.1 1 = b := by rw [hab, map_add, map_smul, map_smul]; simp [g2H0, g2H1, g2Gen]
  exact Subtype.ext (by rw [h0, h1]; exact hab)

private lemma g2RootVec_ne_zero (k : Fin 12) : g2RootVec k ≠ 0 := fun h0 => by
  have := congrArg (fun X => g2EquivFin14 X ⟨k.1 + 2, by omega⟩) h0
  simp [g2RootVec, g2Gen] at this

private lemma g2_bracket_rootVec (k : Fin 12) (h : g2CartanLie) :
    ⁅(h : g2InsideD4), g2RootVec k⁆ = g2RootL k h • g2RootVec k :=
  g2RootVec_isRootVec k ⟨h.1, h.2⟩

private lemma g2RootL_apply_H (k : Fin 12) :
    g2RootL k g2H0' = (g2RootCoeff k).1 ∧ g2RootL k g2H1' = (g2RootCoeff k).2 := by
  constructor <;> simp [g2RootL, g2H0', g2H1', g2H0, g2H1, g2Gen]

private def g2MkRoot (k : Fin 12) : g2CartanLie.root :=
  ⟨⟨⇑(g2RootL k), fun hbot => g2RootVec_ne_zero k (by
      have hm : g2RootVec k ∈ LieModule.genWeightSpace g2InsideD4 (⇑(g2RootL k)) :=
        (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
          rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            LieModule.toEnd_apply_apply]
          change ⁅(h : g2InsideD4), g2RootVec k⁆ - g2RootL k h • g2RootVec k = 0
          rw [g2_bracket_rootVec k h, sub_self]⟩
      rw [hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0
      have hreg : g2RootL k ⟨g2HReg.1, g2HReg.2⟩ = 0 := congrFun h0 ⟨g2HReg.1, g2HReg.2⟩
      exact g2Root_reg_ne_zero k hreg⟩

private lemma g2Root_cases (α : g2CartanLie.root) : ∃ k : Fin 12, α = g2MkRoot k := by
  by_contra hnot; push Not at hnot
  have hne (k : Fin 12) : (⇑(g2RootL k) : g2CartanLie → ℚ) ≠ (α.1 : g2CartanLie → ℚ) :=
    fun heq => hnot k (Subtype.ext (by ext h; exact (congrFun heq h).symm))
  have h0ne : (0 : g2CartanLie → ℚ) ≠ (α.1 : g2CartanLie → ℚ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext h; exact (congrFun heq h).symm)
  set U := ⨆ (χ : g2CartanLie → ℚ) (_ : χ ≠ (α.1 : g2CartanLie → ℚ)),
    LieModule.genWeightSpace g2InsideD4 χ
  have hHmem (x : g2CartanLie) : (x : g2InsideD4) ∈ U :=
    LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
      ((LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          LieModule.toEnd_apply_apply]
        change ⁅(h : g2InsideD4), (x : g2InsideD4)⁆ - (0 : ℚ) • (x : g2InsideD4) = 0
        rw [g2RootSpaceDecomp.H_abelian ⟨h.1, h.2⟩ ⟨x.1, x.2⟩, zero_smul, sub_zero]⟩))
  have htop : U = ⊤ := eq_top_iff.mpr fun z _ => by
    rw [g2_decomp z]
    refine U.add_mem (U.add_mem (U.smul_mem _ (hHmem g2H0')) (U.smul_mem _ (hHmem g2H1')))
      (Submodule.sum_mem U.toSubmodule fun k _ => U.smul_mem _ ?_)
    exact LieSubmodule.mem_iSup_of_mem (⇑(g2RootL k)) (LieSubmodule.mem_iSup_of_mem (hne k)
      ((LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          LieModule.toEnd_apply_apply]
        change ⁅(h : g2InsideD4), g2RootVec k⁆ - g2RootL k h • g2RootVec k = 0
        rw [g2_bracket_rootVec k h, sub_self]⟩))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℚ g2CartanLie g2InsideD4 (α.1 : g2CartanLie → ℚ)
  change Disjoint (LieModule.genWeightSpace g2InsideD4 (α.1 : g2CartanLie → ℚ)) U at hdisj
  rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma g2_cartanEquivDual_apply (x y : g2CartanLie) :
    IsKilling.cartanEquivDual g2CartanLie x y = killingForm ℚ g2InsideD4 x.1 y.1 := by
  rw [IsKilling.cartanEquivDual_apply_apply, LieModule.traceForm_apply_apply]
  rfl

private lemma g2_killingForm_cartan_lincomb (a b : ℚ) :
    killingForm ℚ g2InsideD4 (a • g2H0 + b • g2H1) g2H0 = 16 * a + 8 * b ∧
    killingForm ℚ g2InsideD4 (a • g2H0 + b • g2H1) g2H1 = 8 * a + 16 * b := by
  obtain ⟨hK00, hK01, hK11⟩ := g2_killingForm_cartan_gram
  have hK10 : killingForm ℚ g2InsideD4 g2H1 g2H0 = 8 := by rw [killingForm_symm]; exact hK01
  exact ⟨by rw [g2_killingForm_lincomb a b g2H0 g2H1 g2H0, hK00, hK10]; ring,
    by rw [g2_killingForm_lincomb a b g2H0 g2H1 g2H1, hK01, hK11]; ring⟩

private lemma g2_cartanEquivDual_symm_eq (k : Fin 12) (h : g2CartanLie)
    (h0 : killingForm ℚ g2InsideD4 h.1 g2H0 = (g2RootCoeff k).1)
    (h1 : killingForm ℚ g2InsideD4 h.1 g2H1 = (g2RootCoeff k).2) :
    (IsKilling.cartanEquivDual g2CartanLie).symm (g2MkRoot k).1 = h := by
  apply (IsKilling.cartanEquivDual g2CartanLie).injective
  rw [LinearEquiv.apply_symm_apply]; ext x
  rw [g2CartanLie_eq_lincomb x, g2CartanLie_dual_lincomb, g2CartanLie_dual_lincomb]
  have he0 : IsKilling.cartanEquivDual g2CartanLie h g2H0' = (g2RootCoeff k).1 := by
    rw [g2_cartanEquivDual_apply h g2H0', g2H0'_coe, h0]
  have he1 : IsKilling.cartanEquivDual g2CartanLie h g2H1' = (g2RootCoeff k).2 := by
    rw [g2_cartanEquivDual_apply h g2H1', g2H1'_coe, h1]
  have hr0 : ((g2MkRoot k).1 : Module.Dual ℚ g2CartanLie) g2H0' = (g2RootCoeff k).1 := (g2RootL_apply_H k).1
  have hr1 : ((g2MkRoot k).1 : Module.Dual ℚ g2CartanLie) g2H1' = (g2RootCoeff k).2 := (g2RootL_apply_H k).2
  exact congrArg₂ (· + ·) (congrArg _ (hr0.trans he0.symm)) (congrArg _ (hr1.trans he1.symm))

private lemma q_two_nsmul_smul_lincomb {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c a b x y : ℚ) (u v : V) (hx : 2 * c * a = x) (hy : 2 * c * b = y) :
    (2 : ℕ) • (c • (a • u + b • v)) = x • u + y • v := by
  rw [← Nat.cast_smul_eq_nsmul ℚ 2, Nat.cast_ofNat, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, hx, hy]

private lemma q_nsmul_lincomb_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a b : ℕ) (s p0 q0 p1 q1 p q : ℚ) (u v : V)
    (h0 : (a : ℚ) * p0 + (b : ℚ) * p1 = s * p)
    (h1 : (a : ℚ) * q0 + (b : ℚ) * q1 = s * q) :
    a • (p0 • u + q0 • v) + b • (p1 • u + q1 • v) = s • (p • u + q • v) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ a, ← Nat.cast_smul_eq_nsmul ℚ b]
  simp only [smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, h0, h1]

private lemma isKilling_coroot_eq {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (α : H.root) (t : H) (d : K)
    (ht : (IsKilling.cartanEquivDual H).symm α.1 = t)
    (hd : (α.1 : Module.Dual K H) t = d) :
    (IsKilling.rootSystem H).coroot α = (2 : ℕ) • (d⁻¹ • t) := by
  change IsKilling.coroot α.1 = _
  rw [IsKilling.coroot, ht, ← hd]; rfl

private lemma mem_or_neg_mem_of_surj {ι M : Type*} [AddCommGroup M] (S : AddSubmonoid M)
    (g : ι → M) (f : Fin 12 → ι) (hsurj : ∀ α, ∃ k, α = f k)
    (hidx : ∀ k, g (f k) ∈ S ∨ -g (f k) ∈ S) (α : ι) :
    g α ∈ S ∨ -g α ∈ S := by
  obtain ⟨k, rfl⟩ := hsurj α; exact hidx k

private lemma g2RS_root_mk (k : Fin 12) :
    (IsKilling.rootSystem g2CartanLie).root (g2MkRoot k) = g2RootL k := by
  ext h; rfl

private lemma g2MkRoot_coroot (k : Fin 12) :
    (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot k) =
      let r := g2RootCoeff k
      let d := r.1 ^ 2 - r.1 * r.2 + r.2 ^ 2
      ((2 * r.1 - r.2) / d) • g2H0' + ((2 * r.2 - r.1) / d) • g2H1' := by
  dsimp only
  let r := g2RootCoeff k; let d := r.1 ^ 2 - r.1 * r.2 + r.2 ^ 2
  have hd : d ≠ 0 := by dsimp only [d, r]; fin_cases k <;> norm_num [g2RootCoeff]
  let a := (2 * r.1 - r.2) / 24; let b := (2 * r.2 - r.1) / 24
  let t : g2CartanLie := a • g2H0' + b • g2H1'
  have ht_coe : t.1 = a • g2H0 + b • g2H1 := by
    dsimp only [t]; rw [g2CartanLie_coe_add, g2CartanLie_coe_smul, g2CartanLie_coe_smul, g2H0'_coe, g2H1'_coe]
  have ht_eq : (IsKilling.cartanEquivDual g2CartanLie).symm (g2MkRoot k).1 = t :=
    g2_cartanEquivDual_symm_eq k t
      (by rw [ht_coe, (g2_killingForm_cartan_lincomb a b).1]; dsimp only [a, b]; ring)
      (by rw [ht_coe, (g2_killingForm_cartan_lincomb a b).2]; dsimp only [a, b]; ring)
  have hev : ((g2MkRoot k).1 : Module.Dual ℚ g2CartanLie) t = d / 12 := by
    rw [show ((g2MkRoot k).1 : Module.Dual ℚ g2CartanLie) = g2RootL k from g2RS_root_mk k]
    dsimp only [t]
    rw [g2CartanLie_dual_lincomb, (g2RootL_apply_H k).1, (g2RootL_apply_H k).2]; dsimp only [a, b, d]; ring
  rw [isKilling_coroot_eq (g2MkRoot k) t (d / 12) ht_eq hev]
  exact q_two_nsmul_smul_lincomb (d / 12)⁻¹ a b ((2 * r.1 - r.2) / d) ((2 * r.2 - r.1) / d)
    g2H0' g2H1' (by dsimp only [a]; field_simp; ring) (by dsimp only [b]; field_simp; ring)

private lemma linearIndepOn_pair_of_eval {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    {a b : ι} (hab : a ≠ b) (v : ι → V) (φ₁ φ₂ : V →ₗ[ℚ] ℚ)
    (hdet : φ₁ (v a) * φ₂ (v b) - φ₁ (v b) * φ₂ (v a) ≠ 0) :
    LinearIndepOn ℚ v ({a, b} : Finset ι) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr
  let f : ι → ℚ := fun x => if x ∈ s then c x else 0
  have heval (φ : V →ₗ[ℚ] ℚ) : f a * φ (v a) + f b * φ (v b) = 0 := by
    have h0 := congrArg φ hsum
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h0
    have h1 : ∑ x ∈ s, c x * φ (v x) = ∑ x ∈ s, f x * φ (v x) :=
      Finset.sum_congr rfl fun x hx => by simp [f, hx]
    have h2 := Finset.sum_subset (show s ⊆ {a, b} from hs) (f := fun x => f x * φ (v x))
      (fun x _ hx => by simp [f, hx])
    rw [h1, h2, Finset.sum_pair hab] at h0; exact h0
  have e1 := heval φ₁; have e2 := heval φ₂
  have hfa : f a = 0 := by
    have hmul : (φ₁ (v a) * φ₂ (v b) - φ₁ (v b) * φ₂ (v a)) * f a = 0 := by
      linear_combination φ₂ (v b) * e1 - φ₁ (v b) * e2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hfb : f b = 0 := by
    have hmul : (φ₁ (v a) * φ₂ (v b) - φ₁ (v b) * φ₂ (v a)) * f b = 0 := by
      linear_combination φ₁ (v a) * e2 - φ₂ (v a) * e1
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  rcases Finset.mem_insert.mp (hs hr) with rfl | hrb
  · simpa [f, hr] using hfa
  · obtain rfl := Finset.mem_singleton.mp hrb; simpa [f, hr] using hfb

private lemma g2MkRoot_6_ne_0 : g2MkRoot 6 ≠ g2MkRoot 0 := fun h => by
  have := congrArg (fun r : g2CartanLie.root => r.1 g2H0') h
  change g2RootL 6 g2H0' = g2RootL 0 g2H0' at this
  rw [(g2RootL_apply_H 6).1, (g2RootL_apply_H 0).1] at this; norm_num [g2RootCoeff] at this

private lemma mem_closure_of_lincomb {M : Type*} [AddCommGroup M] [Module ℚ M]
    {S : AddSubmonoid M} {u v w : M} (hu : u ∈ S) (hv : v ∈ S) (a b : ℕ)
    (h : a • u + b • v = (1 : ℚ) • w) : w ∈ S := by
  rw [one_smul] at h; exact h ▸ S.add_mem (S.nsmul_mem hu a) (S.nsmul_mem hv b)

private lemma neg_mem_closure_of_lincomb {M : Type*} [AddCommGroup M] [Module ℚ M]
    {S : AddSubmonoid M} {u v w : M} (hu : u ∈ S) (hv : v ∈ S) (a b : ℕ)
    (h : a • u + b • v = (-1 : ℚ) • w) : -w ∈ S := by
  rw [neg_one_smul] at h; exact h ▸ S.add_mem (S.nsmul_mem hu a) (S.nsmul_mem hv b)

private lemma g2_root_lincomb (k : Fin 12) (a b : ℕ) (s : ℚ)
    (h0v : (b : ℚ) = s * (g2RootCoeff k).1) (h1v : (a : ℚ) - (b : ℚ) = s * (g2RootCoeff k).2) :
    a • (IsKilling.rootSystem g2CartanLie).root (g2MkRoot 6) +
    b • (IsKilling.rootSystem g2CartanLie).root (g2MkRoot 0) =
      s • (IsKilling.rootSystem g2CartanLie).root (g2MkRoot k) := by
  simp_rw [g2RS_root_mk]
  ext h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
  change (a : ℚ) * ((g2RootCoeff 6).1 * g2EquivFin14 h.1 0 + (g2RootCoeff 6).2 * g2EquivFin14 h.1 1) +
    (b : ℚ) * ((g2RootCoeff 0).1 * g2EquivFin14 h.1 0 + (g2RootCoeff 0).2 * g2EquivFin14 h.1 1) =
    s * ((g2RootCoeff k).1 * g2EquivFin14 h.1 0 + (g2RootCoeff k).2 * g2EquivFin14 h.1 1)
  have h6c : g2RootCoeff 6 = (0, 1) := rfl
  have h0c : g2RootCoeff 0 = (1, -1) := rfl
  rw [h6c, h0c]; dsimp only
  linear_combination g2EquivFin14 h.1 0 * h0v + g2EquivFin14 h.1 1 * h1v

private lemma g2PosBase_root_mem_idx (k : Fin 12) :
    (IsKilling.rootSystem g2CartanLie).root (g2MkRoot k) ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) ∨
    -(IsKilling.rootSystem g2CartanLie).root (g2MkRoot k) ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root))
  have h6 : (IsKilling.rootSystem g2CartanLie).root (g2MkRoot 6) ∈ S := AddSubmonoid.subset_closure ⟨g2MkRoot 6, by simp, rfl⟩
  have h0 : (IsKilling.rootSystem g2CartanLie).root (g2MkRoot 0) ∈ S := AddSubmonoid.subset_closure ⟨g2MkRoot 0, by simp, rfl⟩
  fin_cases k
  · exact Or.inl h0
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 0 1 (g2_root_lincomb 1 0 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 3 2 (g2_root_lincomb 2 3 2 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 3 1 (g2_root_lincomb 3 3 1 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 3 2 (g2_root_lincomb 4 3 2 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 3 1 (g2_root_lincomb 5 3 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl h6
  · exact Or.inl (mem_closure_of_lincomb h6 h0 1 1 (g2_root_lincomb 7 1 1 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 2 1 (g2_root_lincomb 8 2 1 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 0 (g2_root_lincomb 9 1 0 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 1 (g2_root_lincomb 10 1 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 2 1 (g2_root_lincomb 11 2 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))

private lemma g2PosBase_root_mem (α : g2CartanLie.root) :
    (IsKilling.rootSystem g2CartanLie).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) ∨
    -(IsKilling.rootSystem g2CartanLie).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).root '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) :=
  mem_or_neg_mem_of_surj _ (IsKilling.rootSystem g2CartanLie).root g2MkRoot g2Root_cases
    g2PosBase_root_mem_idx α

private lemma g2_coroot_lincomb (k : Fin 12) (a b : ℕ) (s : ℚ)
    (h0v : -(a : ℚ) + (b : ℚ) = s * ((2 * (g2RootCoeff k).1 - (g2RootCoeff k).2) / ((g2RootCoeff k).1 ^ 2 - (g2RootCoeff k).1 * (g2RootCoeff k).2 + (g2RootCoeff k).2 ^ 2)))
    (h1v : 2 * (a : ℚ) - (b : ℚ) = s * ((2 * (g2RootCoeff k).2 - (g2RootCoeff k).1) / ((g2RootCoeff k).1 ^ 2 - (g2RootCoeff k).1 * (g2RootCoeff k).2 + (g2RootCoeff k).2 ^ 2))) :
    a • (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot 6) +
    b • (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot 0) =
      s • (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot k) := by
  simp_rw [g2MkRoot_coroot]
  have h6c0 : (2 * (g2RootCoeff 6).1 - (g2RootCoeff 6).2) /
      ((g2RootCoeff 6).1 ^ 2 - (g2RootCoeff 6).1 * (g2RootCoeff 6).2 + (g2RootCoeff 6).2 ^ 2) = -1 := by
    norm_num [g2RootCoeff]
  have h6c1 : (2 * (g2RootCoeff 6).2 - (g2RootCoeff 6).1) /
      ((g2RootCoeff 6).1 ^ 2 - (g2RootCoeff 6).1 * (g2RootCoeff 6).2 + (g2RootCoeff 6).2 ^ 2) = 2 := by
    norm_num [g2RootCoeff]
  have h0c0 : (2 * (g2RootCoeff 0).1 - (g2RootCoeff 0).2) /
      ((g2RootCoeff 0).1 ^ 2 - (g2RootCoeff 0).1 * (g2RootCoeff 0).2 + (g2RootCoeff 0).2 ^ 2) = 1 := by
    norm_num [g2RootCoeff]
  have h0c1 : (2 * (g2RootCoeff 0).2 - (g2RootCoeff 0).1) /
      ((g2RootCoeff 0).1 ^ 2 - (g2RootCoeff 0).1 * (g2RootCoeff 0).2 + (g2RootCoeff 0).2 ^ 2) = -1 := by
    norm_num [g2RootCoeff]
  exact q_nsmul_lincomb_eq a b s _ _ _ _ _ _ g2H0' g2H1'
    (by rw [h6c0, h0c0]; linear_combination h0v)
    (by rw [h6c1, h0c1]; linear_combination h1v)

private lemma g2PosBase_coroot_mem_idx (k : Fin 12) :
    (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot k) ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) ∨
    -(IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot k) ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root))
  have h6 : (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot 6) ∈ S := AddSubmonoid.subset_closure ⟨g2MkRoot 6, by simp, rfl⟩
  have h0 : (IsKilling.rootSystem g2CartanLie).coroot (g2MkRoot 0) ∈ S := AddSubmonoid.subset_closure ⟨g2MkRoot 0, by simp, rfl⟩
  fin_cases k
  · exact Or.inl h0
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 0 1 (g2_coroot_lincomb 1 0 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 1 2 (g2_coroot_lincomb 2 1 2 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 1 1 (g2_coroot_lincomb 3 1 1 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 2 (g2_coroot_lincomb 4 1 2 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 1 (g2_coroot_lincomb 5 1 1 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl h6
  · exact Or.inl (mem_closure_of_lincomb h6 h0 1 3 (g2_coroot_lincomb 7 1 3 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inl (mem_closure_of_lincomb h6 h0 2 3 (g2_coroot_lincomb 8 2 3 1 (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 0 (g2_coroot_lincomb 9 1 0 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 1 3 (g2_coroot_lincomb 10 1 3 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))
  · exact Or.inr (neg_mem_closure_of_lincomb h6 h0 2 3 (g2_coroot_lincomb 11 2 3 (-1) (by norm_num [g2RootCoeff]) (by norm_num [g2RootCoeff])))

private lemma g2PosBase_coroot_mem (α : g2CartanLie.root) :
    (IsKilling.rootSystem g2CartanLie).coroot α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) ∨
    -(IsKilling.rootSystem g2CartanLie).coroot α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem g2CartanLie).coroot '' ↑({g2MkRoot 6, g2MkRoot 0} : Finset g2CartanLie.root)) :=
  mem_or_neg_mem_of_surj _ (IsKilling.rootSystem g2CartanLie).coroot g2MkRoot g2Root_cases
    g2PosBase_coroot_mem_idx α

/-- Positive simple base `{α_short = (0, 1), α_long = (1, -1)}` of `G₂ = g2InsideD4`. -/
def g2PosBase : (IsKilling.rootSystem g2CartanLie).Base where
  support := {g2MkRoot 6, g2MkRoot 0}
  linearIndepOn_root :=
    linearIndepOn_pair_of_eval g2MkRoot_6_ne_0 (IsKilling.rootSystem g2CartanLie).root
      ⟨⟨fun f => f g2H0', fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ⟨⟨fun f => f g2H1', fun _ _ => rfl⟩, fun _ _ => rfl⟩ (by
        change g2RootL 6 g2H0' * g2RootL 0 g2H1' - g2RootL 0 g2H0' * g2RootL 6 g2H1' ≠ 0
        rw [(g2RootL_apply_H 6).1, (g2RootL_apply_H 6).2, (g2RootL_apply_H 0).1, (g2RootL_apply_H 0).2]
        norm_num [g2RootCoeff])
  linearIndepOn_coroot :=
    linearIndepOn_pair_of_eval g2MkRoot_6_ne_0 (IsKilling.rootSystem g2CartanLie).coroot
      (g2RootL 6) (g2RootL 0) (by
        simp_rw [g2MkRoot_coroot, g2CartanLie_dual_lincomb,
          (g2RootL_apply_H 6).1, (g2RootL_apply_H 6).2,
          (g2RootL_apply_H 0).1, (g2RootL_apply_H 0).2]
        norm_num [g2RootCoeff])
  root_mem_or_neg_mem := g2PosBase_root_mem
  coroot_mem_or_neg_mem := g2PosBase_coroot_mem

private def g2SimpleRoot : Fin 2 → g2CartanLie.root
  | 0 => g2MkRoot 6
  | 1 => g2MkRoot 0

def g2RootSysModel : RootSysModel g2PosBase rsG2 :=
  rootSysModel_of_cartan g2PosBase (fun i : Fin rsG2.rank => g2SimpleRoot i)
    (fun _ => by simp [g2PosBase, g2SimpleRoot, rsG2, Fin.exists_fin_two, eq_comm]) (by decide)
    fun i j => by
      dsimp only [rsG2] at i j
      change (getInt (getRow rsG2.cartan i.1) j.1 : ℚ) =
        (IsKilling.rootSystem g2CartanLie).root (g2SimpleRoot i)
          ((IsKilling.rootSystem g2CartanLie).coroot (g2SimpleRoot j))
      fin_cases i <;> fin_cases j <;>
        (simp only [g2SimpleRoot, g2MkRoot_coroot];
         change _ = g2RootL _ (_ • g2H0' + _ • g2H1');
         rw [g2CartanLie_dual_lincomb];
         simp [g2RootL_apply_H, g2RootCoeff, rsG2, getRow, getInt]; try norm_num)

def g2CertifiedPosRoots : CertifiedPosRoots g2RootSysModel (generatePosRoots rsG2) :=
  certifiedPosRoots_of_check g2RootSysModel (generatePosRoots rsG2) (by decide)

/-! ### 3. Concrete Exceptional & Nine-Algebra Master Trilinear Singlet Theorems -/

/-- Concrete `G₂ = g2InsideD4` `SimpleHighestWeight` trilinear singlet multiplicity: `7⊗7⊗7 = 1`. -/
theorem g2_trilinear_singlet_concrete :
    TrilinearSingletMultEq g2RootSysModel [1, 0] [1, 0] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  trilinearSingletMultEq_of_cert g2CertifiedPosRoots
    certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.1.2.1

/-- Concrete `E₆` (`e6LieAlgebra`) `SimpleHighestWeight` trilinear singlet multiplicities:
`27⊗27⊗27 = 1` and `27⊗27⊗27̄ = 0`. -/
theorem e6_trilinear_singlet_concrete :
    TrilinearSingletMultEq e6RootSysModel [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq e6RootSysModel [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 0 := by
  have h := certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.2.2
  exact ⟨trilinearSingletMultEq_of_cert e6CertifiedPosRoots h.1,
    trilinearSingletMultEq_of_cert e6CertifiedPosRoots h.2⟩

/-- Master concrete `SimpleHighestWeight` module trilinear singlet theorem across all nine
algebras beyond `sl₂(ℂ)` (`SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `G₂`, `SO(7)`, `SO(8)`, `SO(10)`, `E₆`). -/
theorem all_nine_algebras_trilinear_singlet_concrete :
    (TrilinearSingletMultEq sl3RootSysModel [1, 1] [1, 1] [1, 1] rfl (by decide) rfl (by decide) rfl (by decide) 2 ∧
     TrilinearSingletMultEq sl4RootSysModel [1, 0, 0] [0, 0, 1] [1, 0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
     TrilinearSingletMultEq sl5RootSysModel [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1) ∧
    (TrilinearSingletMultEq sp2RootSysModel [1, 0] [1, 0] [0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
     TrilinearSingletMultEq g2RootSysModel [1, 0] [1, 0] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
     TrilinearSingletMultEq so7RootSysModel [0, 0, 1] [0, 0, 1] [1, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1) ∧
    (TrilinearSingletMultEq so8RootSysModel [1, 0, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
     TrilinearSingletMultEq so10RootSysModel [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [1, 0, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
     TrilinearSingletMultEq e6RootSysModel [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1) :=
  ⟨⟨su3_trilinear_singlet_concrete.1, su4_trilinear_singlet_concrete.2, su5_trilinear_singlet_concrete.1⟩,
   ⟨sp2_trilinear_singlet_concrete, g2_trilinear_singlet_concrete, so7_trilinear_singlet_concrete⟩,
   ⟨so8_trilinear_singlet_concrete, so10_trilinear_singlet_concrete.1, e6_trilinear_singlet_concrete.1⟩⟩

end
end ExceptionalModels

end EverythingIsALie.Foundations.Translators