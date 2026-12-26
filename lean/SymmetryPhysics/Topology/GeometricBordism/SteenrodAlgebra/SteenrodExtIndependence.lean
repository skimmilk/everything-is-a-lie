/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodComparisonTheorem

/-!
# Resolution Independence of `Ext` over `𝒜`

Deduces canonical resolution independence of `Ext^{s,t}_𝒜(M, N)` from the Comparison Theorem
in `SteenrodComparisonTheorem`:

1. **Truncated Resolution Independence (`ext_resolution_independent`,
   `ext_trivial_resolution_independent`, `inducedExt_resolution_independent`):** for any two
   `FreeAResolution M S T`, any `s < S`, and any `N` whose `t`-suspension vanishes above `T`
   (automatic for `N = trivialAModule` when `t ≤ T`), `resExt P N s t ≃ₗ[ZMod 2] resExt Q N s t`,
   showing `inducedExt R s t` is canonically independent of the chosen free `𝒜`-resolution.
2. **Global Resolution Independence (`global_ext_resolution_independent`):** for any two
   finite-type `GlobalFreeAResolution M`, any `N : GradedAModule`, and all `s, t : ℕ`,
   `globalResExt P N s t ≃ₗ[ZMod 2] globalResExt Q N s t`.
3. **Concrete Sanity Checks:** compares minimal vs contractibly extended `GlobalFreeAResolution`s
   of `𝒜`, and witnesses the infinite-generator finite-type module `freeAFType ext1F2Mult`
   (with one generator in every degree `2^i`, matching `h_i ∈ Ext^{1, 2^i}_𝒜(𝔽₂, 𝔽₂)`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-! ### Part 1: `resExt`, `globalResExt`, and Unified Equivalence -/

/-- Coboundaries in `Hom_𝒜(P_•, Σ^t N)` for a truncated `FreeAResolution M S T`. -/
noncomputable def resExtBdry {M : GradedAModule} {S T : ℕ}
    (P : FreeAResolution M S T) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeASum (P.gens s)) (suspendA t N)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullbackA (K := suspendA t N) (P.d s'))

/-- Cocycles in `Hom_𝒜(P_•, Σ^t N)` for a truncated `FreeAResolution M S T`. -/
noncomputable def resExtKer {M : GradedAModule} {S T : ℕ}
    (P : FreeAResolution M S T) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeASum (P.gens s)) (suspendA t N)) :=
  LinearMap.ker (homPullbackA (K := suspendA t N) (P.d s))

/-- The `(s, t)`-th cohomology `Ext^{s,t}_𝒜(M, N)` computed from `P : FreeAResolution M S T`. -/
abbrev resExt {M : GradedAModule} {S T : ℕ}
    (P : FreeAResolution M S T) (N : GradedAModule) (s t : ℕ) :=
  resExtKer P N s t ⧸ (resExtBdry P N s t).comap (resExtKer P N s t).subtype

/-- Coboundaries in `Hom_𝒜(P_•, Σ^t N)` for a finite-type `GlobalFreeAResolution M`. -/
noncomputable def globalResExtBdry {M : GradedAModule}
    (P : GlobalFreeAResolution M) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeAFType (P.gens s)) (suspendA t N)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullbackA (K := suspendA t N) (P.d s'))

/-- Cocycles in `Hom_𝒜(P_•, Σ^t N)` for a finite-type `GlobalFreeAResolution M`. -/
noncomputable def globalResExtKer {M : GradedAModule}
    (P : GlobalFreeAResolution M) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeAFType (P.gens s)) (suspendA t N)) :=
  LinearMap.ker (homPullbackA (K := suspendA t N) (P.d s))

/-- Global cohomology `Ext^{s,t}_𝒜(M, N)` computed from `P : GlobalFreeAResolution M`. -/
abbrev globalResExt {M : GradedAModule}
    (P : GlobalFreeAResolution M) (N : GradedAModule) (s t : ℕ) :=
  globalResExtKer P N s t ⧸ (globalResExtBdry P N s t).comap (globalResExtKer P N s t).subtype

private lemma homPullbackA_eq_of_eq_on {A B K : GradedAModule} {inT : ℕ → Prop}
    (hK : ∀ k, ¬ inT k → Subsingleton (K.carrier k)) {u v : AHom A B}
    (heq : ∀ k, inT k → u.toFun k = v.toFun k) :
    homPullbackA (K := K) u = homPullbackA (K := K) v := by
  classical
  apply LinearMap.ext; intro φ; apply AHom.ext; funext k; apply LinearMap.ext; intro x
  by_cases hk : inT k
  · exact congrArg (φ.toFun k) (LinearMap.congr_fun (heq k hk) x)
  · exact @Subsingleton.elim _ (hK k hk) _ _

private noncomputable def genExtBdry {M : GradedAModule} {inS inT : ℕ → Prop}
    (P : GenFreeARes M inS inT) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (P.obj s) (suspendA t N)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullbackA (K := suspendA t N) (P.d s'))

private noncomputable def genExtKer {M : GradedAModule} {inS inT : ℕ → Prop}
    (P : GenFreeARes M inS inT) (N : GradedAModule) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (P.obj s) (suspendA t N)) :=
  LinearMap.ker (homPullbackA (K := suspendA t N) (P.d s))

private abbrev genExt {M : GradedAModule} {inS inT : ℕ → Prop}
    (P : GenFreeARes M inS inT) (N : GradedAModule) (s t : ℕ) :=
  genExtKer P N s t ⧸ (genExtBdry P N s t).comap (genExtKer P N s t).subtype

private noncomputable def genExtEquiv {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) (P Q : GenFreeARes M inS inT) (N : GradedAModule)
    (s t : ℕ) (hs : inS s) (hN : ∀ k, ¬ inT k → Subsingleton ((suspendA t N).carrier k)) :
    genExt P N s t ≃ₗ[ZMod 2] genExt Q N s t := by
  let mkExt : ∀ (A B : GenFreeARes M inS inT) (_ : GenChainMap A B),
      genExt B N s t →ₗ[ZMod 2] genExt A N s t := fun A B m => by
    let mapK : genExtKer B N s t →ₗ[ZMod 2] genExtKer A N s t :=
      { toFun := fun φ => ⟨φ.1.comp (m.f s), by
          rw [genExtKer, LinearMap.mem_ker]
          have hcomp := LinearMap.congr_fun (homPullbackA_eq_of_eq_on hN fun k hk => (m.comm_d s hs k hk).symm) φ.1
          have h0 : φ.1.comp (B.d s) = 0 := φ.2
          change φ.1.comp ((m.f s).comp (A.d s)) = 0
          change φ.1.comp ((m.f s).comp (A.d s)) = φ.1.comp ((B.d s).comp (m.f (s + 1))) at hcomp
          rw [hcomp]
          have hassoc : φ.1.comp ((B.d s).comp (m.f (s + 1))) = (φ.1.comp (B.d s)).comp (m.f (s + 1)) := by
            ext _ _; rfl
          rw [hassoc, h0]; ext _ _; rfl⟩
        map_add' := fun _ _ => Subtype.ext (by ext _ _; rfl)
        map_smul' := fun _ _ => Subtype.ext (by ext _ _; rfl) }
    refine Submodule.mapQ _ _ mapK ?_
    rintro ⟨φ, hφ⟩ hmem; cases s with
    | zero =>
      rw [Submodule.mem_comap] at hmem
      have h0 : φ = 0 := hmem
      change (mapK ⟨φ, hφ⟩).1 ∈ (⊥ : Submodule (ZMod 2) _)
      rw [Submodule.mem_bot]; change φ.comp (m.f 0) = 0; rw [h0]; ext _ _; rfl
    | succ s' =>
      rcases hmem with ⟨ψ, rfl⟩
      refine ⟨ψ.comp (m.f s'), ?_⟩
      have hcomp := LinearMap.congr_fun (homPullbackA_eq_of_eq_on hN (m.comm_d s' (hS s' hs))) ψ
      change (ψ.comp (m.f s')).comp (A.d s') = (ψ.comp (B.d s')).comp (m.f (s' + 1))
      change ψ.comp ((B.d s').comp (m.f (s' + 1))) = ψ.comp ((m.f s').comp (A.d s')) at hcomp
      exact hcomp.symm
  have hhtpy : ∀ (A B : GenFreeARes M inS inT) (m1 m2 : GenChainMap A B),
      GenChainHomotopy m1 m2 → mkExt A B m1 = mkExt A B m2 := fun A B m1 m2 H => by
    apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    have hφ0 : φ.comp (B.d s) = 0 := hφ
    cases s with
    | zero =>
      have heq := LinearMap.congr_fun (homPullbackA_eq_of_eq_on hN (H.htpy_zero hs)) φ
      change φ.comp ((B.d 0).comp (H.h 0)) = φ.comp (m1.f 0 - m2.f 0) at heq
      rw [genExtBdry, Submodule.mem_bot]; change φ.comp (m1.f 0) - φ.comp (m2.f 0) = 0
      have hsub : φ.comp (m1.f 0) - φ.comp (m2.f 0) = φ.comp (m1.f 0 - m2.f 0) := by
        ext k x; exact (map_sub (φ.toFun k) _ _).symm
      rw [hsub, ← heq]
      change (φ.comp (B.d 0)).comp (H.h 0) = 0; rw [hφ0]; ext _ _; rfl
    | succ s' =>
      have heq := LinearMap.congr_fun (homPullbackA_eq_of_eq_on hN (H.htpy_succ s' hs)) φ
      change φ.comp ((B.d (s' + 1)).comp (H.h (s' + 1)) + (H.h s').comp (A.d s')) =
        φ.comp (m1.f (s' + 1) - m2.f (s' + 1)) at heq
      refine ⟨φ.comp (H.h s'), ?_⟩
      change (φ.comp (H.h s')).comp (A.d s') = φ.comp (m1.f (s' + 1)) - φ.comp (m2.f (s' + 1))
      have hsub : φ.comp (m1.f (s' + 1)) - φ.comp (m2.f (s' + 1)) =
          φ.comp (m1.f (s' + 1) - m2.f (s' + 1)) := by ext k x; exact (map_sub (φ.toFun k) _ _).symm
      rw [hsub, ← heq]
      have hadd : φ.comp ((B.d (s' + 1)).comp (H.h (s' + 1)) + (H.h s').comp (A.d s')) =
          (φ.comp (B.d (s' + 1))).comp (H.h (s' + 1)) + (φ.comp (H.h s')).comp (A.d s') := by
        ext k x; exact map_add (φ.toFun k) _ _
      rw [hadd, hφ0]; ext k x; exact (zero_add _).symm
  let f : GenChainMap P Q := (exists_genChainMap hS P Q).some
  let g : GenChainMap Q P := (exists_genChainMap hS Q P).some
  let idP : GenChainMap P P := ⟨fun _ => AHom.id _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let idQ : GenChainMap Q Q := ⟨fun _ => AHom.id _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let gf : GenChainMap P P :=
    ⟨fun k => (g.f k).comp (f.f k),
     fun k hk => by
       apply LinearMap.ext; intro x
       exact (LinearMap.congr_fun (g.comm_d0 k hk) ((f.f 0).toFun k x)).trans (LinearMap.congr_fun (f.comm_d0 k hk) x),
     fun k hks j hj => by
       apply LinearMap.ext; intro x
       exact (LinearMap.congr_fun (g.comm_d k hks j hj) ((f.f (k + 1)).toFun j x)).trans
         (congrArg ((g.f k).toFun j) (LinearMap.congr_fun (f.comm_d k hks j hj) x))⟩
  let fg : GenChainMap Q Q :=
    ⟨fun k => (f.f k).comp (g.f k),
     fun k hk => by
       apply LinearMap.ext; intro x
       exact (LinearMap.congr_fun (f.comm_d0 k hk) ((g.f 0).toFun k x)).trans (LinearMap.congr_fun (g.comm_d0 k hk) x),
     fun k hks j hj => by
       apply LinearMap.ext; intro x
       exact (LinearMap.congr_fun (f.comm_d k hks j hj) ((g.f (k + 1)).toFun j x)).trans
         (congrArg ((f.f k).toFun j) (LinearMap.congr_fun (g.comm_d k hks j hj) x))⟩
  refine LinearEquiv.ofLinearMap (mkExt Q P g) (mkExt P Q f) ?_ ?_
  · calc (mkExt Q P g).comp (mkExt P Q f) = mkExt Q Q fg := by
          apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩; rfl
      _ = mkExt Q Q idQ := hhtpy Q Q fg idQ (exists_genChainHomotopy hS fg idQ).some
      _ = LinearMap.id := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩; rfl
  · calc (mkExt P Q f).comp (mkExt Q P g) = mkExt P P gf := by
          apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩; rfl
      _ = mkExt P P idP := hhtpy P P gf idP (exists_genChainHomotopy hS gf idP).some
      _ = LinearMap.id := by apply Submodule.linearMap_qext; apply LinearMap.ext; rintro ⟨φ, hφ⟩; rfl

/-! ### Part 2: Resolution Independence Theorems -/

/-- **Resolution Independence of `Ext` over `𝒜` (Truncated Range):**
for any two `FreeAResolution M S T`, any `s < S`, and any `N` whose `t`-suspension vanishes
above internal degree `T`, `resExt P N s t ≃ₗ[ZMod 2] resExt Q N s t`. -/
noncomputable def ext_resolution_independent {M : GradedAModule} {S T : ℕ}
    (P Q : FreeAResolution M S T) (N : GradedAModule) (s t : ℕ)
    (hs : s < S) (hN : ∀ k > T, Subsingleton ((suspendA t N).carrier k)) :
    resExt P N s t ≃ₗ[ZMod 2] resExt Q N s t :=
  genExtEquiv (inS := (· < S)) (inT := (· ≤ T)) (fun _ h => Nat.lt_of_succ_lt h)
    P.toGen Q.toGen N s t hs fun k hk => hN k (Nat.lt_of_not_ge hk)

/-- Resolution independence for `N = trivialAModule` in range `s < S, t ≤ T`. -/
noncomputable def ext_trivial_resolution_independent {M : GradedAModule} {S T : ℕ}
    (P Q : FreeAResolution M S T) (s t : ℕ) (hs : s < S) (ht : t ≤ T) :
    resExt P trivialAModule s t ≃ₗ[ZMod 2] resExt Q trivialAModule s t :=
  ext_resolution_independent P Q trivialAModule s t hs fun k hk =>
    ⟨fun x y => funext fun u => funext fun v => absurd v.down (by omega)⟩

/-- `inducedExt R s t` is canonically independent of the chosen free `𝒜`-resolution of
`𝒜 ⊗_{𝒜(1)} M` in the exact range `s < S, t ≤ T`. -/
noncomputable def inducedExt_resolution_independent {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (Q : FreeAResolution (induceA1ToA M) S T)
    (s t : ℕ) (hs : s < S) (ht : t ≤ T) :
    inducedExt R s t ≃ₗ[ZMod 2] resExt Q trivialAModule s t :=
  ext_trivial_resolution_independent (inducedResolution R) Q s t hs ht

/-- **Global Resolution Independence:** for any two finite-type `GlobalFreeAResolution M`,
any `N : GradedAModule`, and all `s, t : ℕ`, `globalResExt P N s t ≃ₗ[ZMod 2] globalResExt Q N s t`. -/
noncomputable def global_ext_resolution_independent {M : GradedAModule}
    (P Q : GlobalFreeAResolution M) (N : GradedAModule) (s t : ℕ) :
    globalResExt P N s t ≃ₗ[ZMod 2] globalResExt Q N s t :=
  genExtEquiv (inS := fun _ => True) (inT := fun _ => True) (fun _ _ => trivial)
    P.toGen Q.toGen N s t trivial fun _ h => (h trivial).elim

/-! ### Part 3: Concrete Non-Vacuous Sanity Checks -/

private lemma freeAFType_zero_subsingleton (t : ℕ) :
    Subsingleton ((freeAFType (fun _ => 0)).carrier t) :=
  ⟨fun _ _ => funext fun _ => funext fun i => i.elim0⟩

/-- Generator multiplicity `k` in degree `0` and `0` in all positive degrees. -/
def multDegZero (k : ℕ) : ℕ → ℕ
  | 0 => k
  | _ + 1 => 0

/-- Minimal global free `𝒜`-resolution of `𝒜 = freeAFType (multDegZero 1)`. -/
noncomputable def minimalResA : GlobalFreeAResolution (freeAFType (multDegZero 1)) where
  gens | 0 => multDegZero 1 | _ + 1 => fun _ => 0
  d0 := AHom.id (freeAFType (multDegZero 1))
  d _ := 0
  d0_surj _ y := ⟨y, rfl⟩
  exact_zero _ := by
    ext x; constructor
    · rintro ⟨_, rfl⟩; rfl
    · intro hx; have hx0 : x = 0 := LinearMap.mem_ker.mp hx; exact ⟨0, by rw [hx0]; rfl⟩
  exact_succ _ t := by
    ext x; have _ := freeAFType_zero_subsingleton t; simp [Subsingleton.elim x 0]

/-- Non-minimal global free `𝒜`-resolution of `𝒜` obtained by adding a contractible summand
`𝒜 ⊕ 𝒜` in homological degrees `0, 1` (`multDegZero 2`, `multDegZero 1`, `0`, …). -/
noncomputable def extendedResA : GlobalFreeAResolution (freeAFType (multDegZero 1)) := by
  let gen0 : (freeAFType (multDegZero 1)).carrier 0 := freeAFTypeGen (multDegZero 1) 0 ⟨0, by decide⟩
  let gen00 : (freeAFType (multDegZero 2)).carrier 0 := freeAFTypeGen (multDegZero 2) 0 ⟨0, by decide⟩
  let gen01 : (freeAFType (multDegZero 2)).carrier 0 := freeAFTypeGen (multDegZero 2) 0 ⟨1, by decide⟩
  let d0Img : ∀ d, Fin (multDegZero 2 d) → (freeAFType (multDegZero 1)).carrier d :=
    fun | 0 => fun i => if i.1 = 0 then gen0 else 0 | _ + 1 => fun i => i.elim0
  let i0Img : ∀ d, Fin (multDegZero 1 d) → (freeAFType (multDegZero 2)).carrier d :=
    fun | 0 => fun _ => gen00 | _ + 1 => fun i => i.elim0
  let d1Img : ∀ d, Fin (multDegZero 1 d) → (freeAFType (multDegZero 2)).carrier d :=
    fun | 0 => fun _ => gen01 | _ + 1 => fun i => i.elim0
  let p1Img : ∀ d, Fin (multDegZero 2 d) → (freeAFType (multDegZero 1)).carrier d :=
    fun | 0 => fun i => if i.1 = 0 then 0 else gen0 | _ + 1 => fun i => i.elim0
  let d0 : AHom (freeAFType (multDegZero 2)) (freeAFType (multDegZero 1)) :=
    (freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).symm d0Img
  let i0 : AHom (freeAFType (multDegZero 1)) (freeAFType (multDegZero 2)) :=
    (freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 2))).symm i0Img
  let d1 : AHom (freeAFType (multDegZero 1)) (freeAFType (multDegZero 2)) :=
    (freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 2))).symm d1Img
  let p1 : AHom (freeAFType (multDegZero 2)) (freeAFType (multDegZero 1)) :=
    (freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).symm p1Img
  have hd0_0 : d0.toFun 0 gen00 = gen0 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).apply_symm_apply d0Img) 0) ⟨0, by decide⟩
  have hd0_1 : d0.toFun 0 gen01 = 0 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).apply_symm_apply d0Img) 0) ⟨1, by decide⟩
  have hi0_0 : i0.toFun 0 gen0 = gen00 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 2))).apply_symm_apply i0Img) 0) ⟨0, by decide⟩
  have hd1_0 : d1.toFun 0 gen0 = gen01 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 2))).apply_symm_apply d1Img) 0) ⟨0, by decide⟩
  have hp1_0 : p1.toFun 0 gen00 = 0 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).apply_symm_apply p1Img) 0) ⟨0, by decide⟩
  have hp1_1 : p1.toFun 0 gen01 = gen0 :=
    congrFun (congrFun ((freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 1))).apply_symm_apply p1Img) 0) ⟨1, by decide⟩
  have hd0_i0 : d0.comp i0 = AHom.id _ :=
    (freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 1))).injective (funext fun d => funext fun i => by
      cases d with
      | zero => fin_cases i; change d0.toFun 0 (i0.toFun 0 gen0) = gen0; rw [hi0_0, hd0_0]
      | succ _ => exact i.elim0)
  have hd0_d1 : d0.comp d1 = 0 :=
    (freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 1))).injective (funext fun d => funext fun i => by
      cases d with
      | zero => fin_cases i; change d0.toFun 0 (d1.toFun 0 gen0) = 0; rw [hd1_0, hd0_1]
      | succ _ => exact i.elim0)
  have hp1_d1 : p1.comp d1 = AHom.id _ :=
    (freeAFTypeHomEquiv (multDegZero 1) (freeAFType (multDegZero 1))).injective (funext fun d => funext fun i => by
      cases d with
      | zero => fin_cases i; change p1.toFun 0 (d1.toFun 0 gen0) = gen0; rw [hd1_0, hp1_1]
      | succ _ => exact i.elim0)
  have hsplit : i0.comp d0 + d1.comp p1 = AHom.id _ :=
    (freeAFTypeHomEquiv (multDegZero 2) (freeAFType (multDegZero 2))).injective (funext fun d => funext fun i => by
      cases d with
      | zero =>
        fin_cases i
        · change i0.toFun 0 (d0.toFun 0 gen00) + d1.toFun 0 (p1.toFun 0 gen00) = gen00
          rw [hd0_0, hp1_0, hi0_0, map_zero, add_zero]
        · change i0.toFun 0 (d0.toFun 0 gen01) + d1.toFun 0 (p1.toFun 0 gen01) = gen01
          rw [hd0_1, hp1_1, hd1_0, map_zero, zero_add]
      | succ _ => exact i.elim0)
  exact
    { gens := fun | 0 => multDegZero 2 | 1 => multDegZero 1 | _ + 2 => fun _ => 0
      d0 := d0
      d := fun | 0 => d1 | _ + 1 => 0
      d0_surj := fun t y => ⟨i0.toFun t y, congrArg (fun φ : AHom _ _ => φ.toFun t y) hd0_i0⟩
      exact_zero := fun t => by
        ext x; constructor
        · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact congrArg (fun φ : AHom _ _ => φ.toFun t y) hd0_d1
        · intro hx; rw [LinearMap.mem_ker] at hx
          refine ⟨p1.toFun t x, ?_⟩
          have hs := congrArg (fun φ : AHom _ _ => φ.toFun t x) hsplit
          change i0.toFun t (d0.toFun t x) + d1.toFun t (p1.toFun t x) = x at hs
          rw [hx, map_zero, zero_add] at hs; exact hs
      exact_succ := fun s t => by
        cases s with
        | zero =>
          ext x; constructor
          · rintro ⟨_, rfl⟩; rw [LinearMap.mem_ker]; change d1.toFun t 0 = 0; exact map_zero _
          · intro hx; rw [LinearMap.mem_ker] at hx
            have h1 := congrArg (fun φ : AHom _ _ => φ.toFun t x) hp1_d1
            change p1.toFun t (d1.toFun t x) = x at h1
            rw [hx, map_zero] at h1; exact ⟨0, by simp [h1]⟩
        | succ _ =>
          ext x; have _ := freeAFType_zero_subsingleton t; simp [Subsingleton.elim x 0] }

/-- Degreewise generator multiplicity of stage `P₁` in the minimal `𝒜`-resolution of `𝔽₂`:
one generator `h_i` in every power-of-two internal degree `2^i` (infinitely many total,
finitely many in each degree). -/
noncomputable def ext1F2Mult (d : ℕ) : ℕ :=
  open Classical in if ∃ i : ℕ, d = 2 ^ i then 1 else 0

/-- Sanity checks:
1. `minimalResA` and `extendedResA` are distinct global free resolutions of `𝒜` with identical
   `Ext^{0,0}_𝒜(𝒜, 𝔽₂)` (dimension `1`) and `Ext^{1,0}_𝒜(𝒜, 𝔽₂)` (dimension `0`).
2. `freeAFType ext1F2Mult` is genuinely infinite-generator finite-type, with
   `dim Hom_𝒜(freeAFType ext1F2Mult, Σ^{2^i} 𝔽₂) = 1` for every `i : ℕ`. -/
theorem sanity_ext_resolution_independent :
    minimalResA.gens 0 0 ≠ extendedResA.gens 0 0 ∧
    Module.finrank (ZMod 2) (globalResExt extendedResA trivialAModule 0 0) = 1 ∧
    Module.finrank (ZMod 2) (globalResExt extendedResA trivialAModule 1 0) = 0 ∧
    (∀ i : ℕ, Module.finrank (ZMod 2) (AHom (freeAFType ext1F2Mult) (suspendA (2 ^ i) trivialAModule)) = 1) := by
  refine ⟨by change (1 : ℕ) ≠ 2; decide, ?_, ?_, ?_⟩
  · rw [← (global_ext_resolution_independent minimalResA extendedResA trivialAModule 0 0).finrank_eq]
    have hker : globalResExtKer minimalResA trivialAModule 0 0 = ⊤ := by
      rw [eq_top_iff]; intro φ _; rw [globalResExtKer, LinearMap.mem_ker]
      ext k x; exact map_zero (φ.toFun k)
    have hbdry : (globalResExtBdry minimalResA trivialAModule 0 0).comap
        (globalResExtKer minimalResA trivialAModule 0 0).subtype = ⊥ := by
      change Submodule.comap _ ⊥ = ⊥
      rw [Submodule.comap_bot, LinearMap.ker_eq_bot_of_injective Subtype.val_injective]
    dsimp only [globalResExt]
    rw [hbdry, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, (LinearEquiv.ofEq _ _ hker).finrank_eq,
      Submodule.topEquiv.finrank_eq]
    change Module.finrank (ZMod 2) (AHom (freeAFType (multDegZero 1)) (suspendA 0 trivialAModule)) = 1
    rw [(freeAFTypeHomEquiv (multDegZero 1) (suspendA 0 trivialAModule)).finrank_eq]
    let e : (∀ d : ℕ, Fin (multDegZero 1 d) → (suspendA 0 trivialAModule).carrier d) ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => v 0 ⟨0, by decide⟩ ⟨le_rfl⟩ ⟨rfl⟩
        invFun := fun c d i _ _ => match d, i with | 0, ⟨0, _⟩ => c | _ + 1, i => i.elim0
        left_inv := fun v => funext fun d => funext fun i => funext fun a => funext fun b => by
          cases d with
          | zero => fin_cases i; cases a; cases b; rfl
          | succ _ => exact i.elim0
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · rw [← (global_ext_resolution_independent minimalResA extendedResA trivialAModule 1 0).finrank_eq]
    have hhom : Subsingleton (AHom (freeAFType (minimalResA.gens 1)) (suspendA 0 trivialAModule)) :=
      (freeAFTypeHomEquiv (fun _ => 0) (suspendA 0 trivialAModule)).toEquiv.subsingleton_congr.mpr
        ⟨fun _ _ => funext fun _ => funext fun i => i.elim0⟩
    have hker : Subsingleton (globalResExtKer minimalResA trivialAModule 1 0) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have _ : Subsingleton (globalResExt minimalResA trivialAModule 1 0) :=
      ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg Submodule.Quotient.mk (Subsingleton.elim a b)⟩
    exact Module.finrank_zero_of_subsingleton
  · intro i
    rw [(freeAFTypeHomEquiv ext1F2Mult (suspendA (2 ^ i) trivialAModule)).finrank_eq]
    have hm1 : ext1F2Mult (2 ^ i) = 1 := by simp [ext1F2Mult]
    let i0 : Fin (ext1F2Mult (2 ^ i)) := ⟨0, by omega⟩
    let e : (∀ d : ℕ, Fin (ext1F2Mult d) → (suspendA (2 ^ i) trivialAModule).carrier d) ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => v (2 ^ i) i0 ⟨le_rfl⟩ ⟨Nat.sub_self _⟩
        invFun := fun c d _ h1 h2 => if d = 2 ^ i then c else 0
        left_inv := fun v => funext fun d => funext fun j => funext fun h1 => funext fun h2 => by
          have hd : d = 2 ^ i := by have := h1.down; have := h2.down; omega
          subst hd
          have hj : j = i0 := Fin.ext (by have := j.2; omega)
          subst hj; simp
        right_inv := fun _ => by simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]

end SymmetryPhysics.Topology.GeometricBordism
