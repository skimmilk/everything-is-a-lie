/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.PostnikovFiniteCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCohomologyLES
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.GenEMSpectrumRepresentability

/-!
# Construction of 2-Primary Adams Towers over Connective Finite-Type Spectra

Constructs canonical global free `𝒜`-resolutions and 2-primary `H𝔽₂`-Adams towers over every
connective finite-type sequential topological spectrum `E`:

1. **Canonical free `𝒜`-resolutions (`freeAFType_finiteType`, `canonicalFreeAResolution`,
   `adamsCohomologyRes`, `adamsE2Map`, `adamsE2Map_bijective`):** builds a canonical finite-type
   `GlobalFreeAResolution` for any finite-type `GradedAModule`, specializing to
   `spectrumMod2Cohomology E`, and packages the `E₂`-page isomorphism `adamsE2Map`.
2. **Kronecker pairing compatibility (`kanPiMod2Pairing_loopR`,
   `kanSpectrumHofibDeltaShift_pairing`):** proves `⟨δ_shift u, y⟩ = ⟨u, hofibShiftDelta y⟩`.
3. **Inductive Adams tower (`buildAdamsTower`, `buildAdamsTower_isAdamsStage`,
   `buildAdamsTower_proj_coh_zero`):** constructs `T : AdamsTower E` inductively from
   `omegaSpectrum (monoKanSpectrum (singSpectrum E))` using `genEMRepresentMap` and
   `kanSpectrumCohomology_adams_ses`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open StableHomotopy SingSpectrum KanHomotopy SimplicialEM KanLoop KanLoopPi
  KanSpectrumHofib KanSpectra KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology
  SpectrumCohomology GenEMCohomology GenEMRepresentability MonoKanSpectrum KanSpectrumPairing
  OmegaSpectrification OmegaSpectrumCohomology KanSpectrumCohomologyLES
  AdamsTowerCore PostnikovFiniteCohomology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsTowerSpectrum

/-! ### 1. Canonical Free `𝒜`-Resolutions and `adamsE2Map` -/

section CanonicalResolution

/-- Every finite-type free `𝒜`-module `freeAFType g` is finite-dimensional in every degree `t`. -/
theorem freeAFType_finiteType (g : ℕ → ℕ) (t : ℕ) :
    Module.Finite (ZMod 2) ((freeAFType g).carrier t) := by
  have : ∀ k, Module.Finite (ZMod 2) (steenrodDeg k) := fun k => Module.Finite.of_basis (admissibleBasis k)
  exact Module.Finite.pi

private def freeCoverMult (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) (d : ℕ) : ℕ :=
  letI : Module.Finite (ZMod 2) (M.carrier d) := hFin d
  Module.finrank (ZMod 2) (M.carrier d)

private def freeCoverGens (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) (d : ℕ) :
    Fin (freeCoverMult M hFin d) → M.carrier d :=
  letI : Module.Finite (ZMod 2) (M.carrier d) := hFin d
  ⇑(Module.finBasis (ZMod 2) (M.carrier d))

private lemma freeCoverGens_span (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) (d : ℕ) :
    Submodule.span (ZMod 2) (Set.range (freeCoverGens M hFin d)) = ⊤ := by
  have : Module.Finite (ZMod 2) (M.carrier d) := hFin d
  exact (Module.finBasis (ZMod 2) (M.carrier d)).span_eq

private lemma freeCoverMult_eq_zero_of_subsingleton (M : GradedAModule)
    (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) {d : ℕ} (hsub : Subsingleton (M.carrier d)) :
    freeCoverMult M hFin d = 0 := by
  have : Module.Finite (ZMod 2) (M.carrier d) := hFin d
  exact Module.finrank_zero_of_subsingleton

private lemma steenrodDeg_zero_eq_smul_one (a : steenrodDeg 0) :
    a = steenrodCounit a.1 • ⟨1, one_mem_steenrodDeg⟩ := by
  rcases a with ⟨aVal, ha⟩
  induction ha using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨I, hI0, rfl⟩
    have h1 : sqMonomial I = 1 := by
      induction I with
      | nil => rfl
      | cons k rest ih => simp only [List.sum_cons, Nat.add_eq_zero_iff] at hI0; rw [sqMonomial, hI0.1, sqGen_zero, one_mul, ih hI0.2]
    apply Subtype.ext; change sqMonomial I = steenrodCounit (sqMonomial I) • (1 : SteenrodAlgebra)
    rw [h1, map_one, one_smul]
  | zero => apply Subtype.ext; simp
  | add x y hx hy ihx ihy =>
    have hx' : x = steenrodCounit x • (1 : SteenrodAlgebra) := congrArg Subtype.val ihx
    have hy' : y = steenrodCounit y • (1 : SteenrodAlgebra) := congrArg Subtype.val ihy
    apply Subtype.ext; change x + y = steenrodCounit (x + y) • (1 : SteenrodAlgebra)
    rw [map_add, add_smul, ← hx', ← hy']
  | smul r x hx ihx =>
    have hx' : x = steenrodCounit x • (1 : SteenrodAlgebra) := congrArg Subtype.val ihx
    apply Subtype.ext; change r • x = steenrodCounit (r • x) • (1 : SteenrodAlgebra)
    rw [map_smul, smul_eq_mul, mul_smul, ← hx']

/-- Canonical surjective `AHom` from a degreewise-finite free `𝒜`-module onto any finite-type `M`. -/
def freeCoverMap (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) :
    AHom (freeAFType (freeCoverMult M hFin)) M :=
  (freeAFTypeHomEquiv (freeCoverMult M hFin) M).symm (freeCoverGens M hFin)

theorem freeCoverMap_surjective (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) (d : ℕ) :
    Function.Surjective ((freeCoverMap M hFin).toFun d) := fun x => by
  have hx : x ∈ Submodule.span (ZMod 2) (Set.range (freeCoverGens M hFin d)) := by
    rw [freeCoverGens_span M hFin d]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hx
  refine ⟨∑ i : Fin (freeCoverMult M hFin d), c i • freeAFTypeGen (freeCoverMult M hFin) d i, ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; congr 1
  exact congrFun (congrFun ((freeAFTypeHomEquiv (freeCoverMult M hFin) M).apply_symm_apply (freeCoverGens M hFin)) d) i

/-- In the lowest nonzero degree `d` (`M_k = 0` for all `k < d`), `freeCoverMap` is injective. -/
theorem freeCoverMap_injective_of_lt_subsingleton (M : GradedAModule)
    (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) {d : ℕ}
    (hlt : ∀ k < d, Subsingleton (M.carrier k)) :
    Function.Injective ((freeCoverMap M hFin).toFun d) := by
  have : Module.Finite (ZMod 2) (M.carrier d) := hFin d
  let g := freeCoverMult M hFin
  have hzero : ∀ k < d, g k = 0 := fun k hk => freeCoverMult_eq_zero_of_subsingleton M hFin (hlt k hk)
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hgen : ∀ (i : Fin (g d)) (e : ℕ) (he : e = 0) (he2 : d + e = d) (a : steenrodDeg e),
      (freeAFType g).castDeg he2 ((freeAFType g).actA e d a (freeAFTypeGen g d i)) =
        steenrodCounit a.1 • freeAFTypeGen g d i := by
    rintro i _ rfl _ a
    conv_lhs => rw [steenrodDeg_zero_eq_smul_one a]
    rw [map_smul, LinearMap.smul_apply, (freeAFType g).actA_one]; rfl
  have hdecomp : x = ∑ i : Fin (g d), steenrodCounit (x ⟨d, Nat.lt_succ_self d⟩ i).1 • freeAFTypeGen g d i := by
    conv_lhs => rw [freeAFType_decomp g d x]
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · exact Finset.sum_congr rfl fun i _ => hgen i (d - d) (Nat.sub_self d) (Nat.add_sub_of_le (le_refl d)) _
    · intro k _ hne
      have hk : k.1 < d := by have := k.2; have : k.1 ≠ d := fun h => hne (Fin.ext h); omega
      exact Finset.sum_eq_zero fun i _ => False.elim (by have := i.2; have := hzero k.1 hk; omega)
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hdecomp, map_sum] at hx
  have hlin : ∑ i : Fin (g d), steenrodCounit (x ⟨d, Nat.lt_succ_self d⟩ i).1 •
      (Module.finBasis (ZMod 2) (M.carrier d)) i = 0 := by
    rw [← hx]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; congr 1
    exact (congrFun (congrFun ((freeAFTypeHomEquiv g M).apply_symm_apply (freeCoverGens M hFin)) d) i).symm
  have hcoeff := Fintype.linearIndependent_iff.mp (Module.finBasis (ZMod 2) (M.carrier d)).linearIndependent
    (fun i => steenrodCounit (x ⟨d, Nat.lt_succ_self d⟩ i).1) hlin
  rw [hdecomp]; exact Finset.sum_eq_zero fun i _ => by rw [hcoeff i, zero_smul]

private lemma kerAModule_rec_val {A B : GradedAModule} (f : AHom A B) {m1 m2 : ℕ}
    (h : m1 = m2) (u : LinearMap.ker (f.toFun m1)) :
    ((h ▸ u : LinearMap.ker (f.toFun m2))).1 = (h ▸ u.1 : A.carrier m2) := by
  subst h; rfl

private def kerAModule {A B : GradedAModule} (f : AHom A B) : GradedAModule where
  carrier d := LinearMap.ker (f.toFun d)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun x => ⟨A.actA p q a x.1, by rw [LinearMap.mem_ker, f.map_actA, LinearMap.mem_ker.mp x.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by simp) }
  actA_one q x := Subtype.ext (A.actA_one q x.1)
  actA_mul p1 p2 q a b x :=
    Subtype.ext ((A.actA_mul p1 p2 q a b x.1).trans (kerAModule_rec_val f (show q + p2 + p1 = q + (p1 + p2) by omega)
      ⟨A.actA p1 (q + p2) a (A.actA p2 q b x.1), by
        rw [LinearMap.mem_ker, f.map_actA, f.map_actA, LinearMap.mem_ker.mp x.2, map_zero, map_zero]⟩).symm)

private def kerAModuleIncl {A B : GradedAModule} (f : AHom A B) : AHom (kerAModule f) A where
  toFun d := (LinearMap.ker (f.toFun d)).subtype
  map_actA _ _ _ _ := rfl

private lemma kerAModule_finiteType {A B : GradedAModule} (f : AHom A B)
    (hA : ∀ d, Module.Finite (ZMod 2) (A.carrier d)) (d : ℕ) :
    Module.Finite (ZMod 2) ((kerAModule f).carrier d) :=
  @module_finite_of_finite_zmod2 _ _ _
    (@Finite.of_injective _ _ (@finite_of_module_finite_zmod2 _ _ _ (hA d)) Subtype.val Subtype.val_injective)

private structure ResState where
  mod : GradedAModule
  fin : ∀ d, Module.Finite (ZMod 2) (mod.carrier d)

private def resStateSeq (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) : ℕ → ResState :=
  Nat.rec ⟨M, hFin⟩ fun _ prev =>
    ⟨kerAModule (freeCoverMap prev.mod prev.fin), kerAModule_finiteType _ (freeAFType_finiteType _)⟩

/-- Canonical global finite-type free `𝒜`-resolution of any finite-type `GradedAModule`. -/
def canonicalFreeAResolution (M : GradedAModule) (hFin : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) :
    GlobalFreeAResolution M where
  gens s := freeCoverMult (resStateSeq M hFin s).mod (resStateSeq M hFin s).fin
  d0 := freeCoverMap M hFin
  d s := (kerAModuleIncl (freeCoverMap (resStateSeq M hFin s).mod (resStateSeq M hFin s).fin)).comp
    (freeCoverMap (resStateSeq M hFin (s + 1)).mod (resStateSeq M hFin (s + 1)).fin)
  d0_surj t := freeCoverMap_surjective M hFin t
  exact_zero t := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact ((freeCoverMap (resStateSeq M hFin 1).mod (resStateSeq M hFin 1).fin).toFun t y).2
    · intro hx
      obtain ⟨y, hy⟩ := freeCoverMap_surjective (resStateSeq M hFin 1).mod (resStateSeq M hFin 1).fin t ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact_succ s t := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have h0 : (freeCoverMap (resStateSeq M hFin (s + 1)).mod (resStateSeq M hFin (s + 1)).fin).toFun t
          ((freeCoverMap (resStateSeq M hFin (s + 2)).mod (resStateSeq M hFin (s + 2)).fin).toFun t y).1 = 0 :=
        LinearMap.mem_ker.mp ((freeCoverMap (resStateSeq M hFin (s + 2)).mod (resStateSeq M hFin (s + 2)).fin).toFun t y).2
      exact (congrArg ((kerAModuleIncl (freeCoverMap (resStateSeq M hFin s).mod (resStateSeq M hFin s).fin)).toFun t) h0).trans (map_zero _)
    · intro hx
      have hx' : (freeCoverMap (resStateSeq M hFin (s + 1)).mod (resStateSeq M hFin (s + 1)).fin).toFun t x = 0 :=
        Subtype.ext hx
      obtain ⟨y, hy⟩ := freeCoverMap_surjective (resStateSeq M hFin (s + 2)).mod (resStateSeq M hFin (s + 2)).fin t ⟨x, hx'⟩
      exact ⟨y, congrArg Subtype.val hy⟩

/-- Canonical global free `𝒜`-resolution of `H^*(E; 𝔽₂)` for a connective finite-type spectrum `E`. -/
def adamsCohomologyRes (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E) :
    GlobalFreeAResolution (spectrumMod2Cohomology E) :=
  canonicalFreeAResolution (spectrumMod2Cohomology E) (spectrumMod2Cohomology_finiteType E hConn hFin)

/-- Canonical `E₂`-page homomorphism `C.pageE 2 s t →+ Ext_𝒜^{s,t}(H^*(E; 𝔽₂), 𝔽₂)`. -/
def adamsE2Map {E : Spectrum} (T : AdamsTower E) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s t : ℕ) :
    (adamsExactCouple T).pageE 2 (s : ℤ) (t : ℤ) →+
      globalResExt (adamsCohomologyRes E hConn hFin) trivialAModule s t :=
  (adamsE2EquivOfRes T (adamsCohomologyRes E hConn hFin) s t).toAddMonoidHom

/-- `adamsE2Map T hConn hFin s t` is bijective for every `s, t : ℕ`. -/
theorem adamsE2Map_bijective {E : Spectrum} (T : AdamsTower E) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s t : ℕ) :
    Function.Bijective (adamsE2Map T hConn hFin s t) :=
  (adamsE2EquivOfRes T (adamsCohomologyRes E hConn hFin) s t).bijective

end CanonicalResolution

/-! ### 2. Kronecker Pairing Compatibility for `kanSpectrumHofibDeltaShift` -/

section PairingCompatibility

/-- Space-level Kronecker pairing compatibility with right loop suspension `loopCohomologyMapR`. -/
lemma kanPiMod2Pairing_loopR {Y : SSet.{0}} [SSet.KanComplex Y] (y₀ : Y _⦋0⦌) (m : ℕ)
    (u : ReducedCohomology Y y₀ (m + 3))
    (x : kanPiAddGroup (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m) :
    kanPiMod2Pairing (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m (loopCohomologyMapR Y y₀ (m + 2) u) x =
      kanPiMod2Pairing Y y₀ (m + 1) u ((kanLoopRPiMulEquiv Y y₀ (m + 1)).toMonoidHom.toAdditive x) := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
  refine Submodule.Quotient.induction_on _ u fun α => Quot.inductionOn a fun s => ?_
  change α.1 (SSet.yonedaEquiv s.map).1.1 = α.1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.map).1.1))
  rw [Equiv.apply_symm_apply]

private lemma kanPiMod2Pairing_congr {X : SSet.{0}} [SSet.KanComplex X] {x₀ : X _⦋0⦌}
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : ReducedCohomology X x₀ (m₁ + 2))
    (x : kanPiAddGroup X x₀ m₁) :
    kanPiMod2Pairing X x₀ m₂ (gradCast (M := ReducedCohomology X x₀) (congrArg (· + 2) hm) u)
        (hm ▸ x) = kanPiMod2Pairing X x₀ m₁ u x := by
  subst hm; rfl

private lemma kanPiMod2Pairing_levelCongr (X : KanSpectrum) {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (u : ReducedCohomology (X.space n₁) (X.base n₁) (m₁ + 2))
    (x : kanPiAddGroup (X.space n₁) (X.base n₁) m₁) :
    kanPiMod2Pairing (X.space n₂) (X.base n₂) m₂
      (by subst hn; subst hm; exact u) (kanPiAddGroupCongr X hn hm x) =
      kanPiMod2Pairing (X.space n₁) (X.base n₁) m₁ u x := by
  subst hn; subst hm; rfl

private lemma kanSpectrumPairing_of (X : KanSpectrum) (t r : ℕ)
    (u : (kanSpectrumMod2Cohomology X).carrier t) (a : kanLevelGroup X (t : ℤ) r) :
    kanSpectrumPairing X t u (KanSeqColimit.of (kanStepHom X (t : ℤ)) r a) =
      kanPiMod2Pairing (X.space (kanStableShift (t : ℤ) + r)) (X.base (kanStableShift (t : ℤ) + r))
        (kanStableDeg (t : ℤ) - 2 + r)
        (gradCast (M := ReducedCohomology (X.space (kanStableShift (t : ℤ) + r)) (X.base (kanStableShift (t : ℤ) + r)))
          (by unfold kanStableDeg kanStableShift; omega) (u.1 (kanStableShift (t : ℤ) + r))) a := rfl

/-- Compatibility of the degree-0 connecting `AHom` `kanSpectrumHofibDeltaShift` with the
Kronecker pairing and `hofibShiftDelta`. -/
theorem kanSpectrumHofibDeltaShift_pairing {E F : KanSpectrum} (f : KanSpectrumMap E F)
    (hE : HasLinearConnectivity E 0) (hF : HasLinearConnectivity F 0) (t : ℕ)
    (u : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).carrier t)
    (y : kanStableHomotopyGroup F (t : ℤ)) :
    kanSpectrumPairing F t ((kanSpectrumHofibDeltaShift f hE hF).toFun t u) y =
      kanSpectrumPairing (shiftSpectrum (kanSpectrumHofib f)) t u (hofibShiftDelta f (t : ℤ) y) := by
  refine Quotient.inductionOn y fun ⟨r₀, a₀⟩ => ?_
  let H := kanSpectrumHofib f
  let k : ℤ := (t : ℤ) - 1
  have hk1 : k + 1 = (t : ℤ) := sub_add_cancel (t : ℤ) 1
  let d1 : ℕ := shiftOffset k
  let d2 : ℕ := 1 - shiftOffset k
  let r₁ : ℕ := max r₀ (serreThreshold 0 0 t + 4)
  let r : ℕ := d1 + (d2 + r₁)
  have hr₀ : r₀ ≤ r := by dsimp only [r, r₁]; omega
  let a : kanLevelGroup F (t : ℤ) r := iterStepTo (kanStepHom F (t : ℤ)) hr₀ a₀
  have hy_eq : KanSeqColimit.of (kanStepHom F (t : ℤ)) r a = KanSeqColimit.of (kanStepHom F (t : ℤ)) r₀ a₀ :=
    KanSeqColimit.of_iterStepTo (kanStepHom F (t : ℤ)) hr₀ a₀
  change kanSpectrumPairing F t ((kanSpectrumHofibDeltaShift f hE hF).toFun t u)
      (KanSeqColimit.of (kanStepHom F (t : ℤ)) r₀ a₀) =
    kanSpectrumPairing (shiftSpectrum H) t u (hofibShiftDelta f (t : ℤ) (KanSeqColimit.of (kanStepHom F (t : ℤ)) r₀ a₀))
  rw [← hy_eq]
  have hcast_of : ∀ {X : KanSpectrum} {k₁ k₂ : ℤ} (hk : k₁ = k₂) (s : ℕ) (x : kanLevelGroup X k₁ s),
      kanStableCast (rfl : X = X) hk (KanSeqColimit.of (kanStepHom X k₁) s x) =
        KanSeqColimit.of (kanStepHom X k₂) s
          (kanPiAddGroupCongr X (congrArg (fun z => kanStableShift z + s) hk)
            (congrArg (fun z => kanStableDeg z - 2 + s) hk) x) := by
    rintro X k₁ _ rfl s x; rfl
  let a_k1 : kanLevelGroup F (k + 1) r :=
    kanPiAddGroupCongr F (congrArg (fun z => kanStableShift z + r) hk1.symm)
      (congrArg (fun z => kanStableDeg z - 2 + r) hk1.symm) a
  have hδ_eval : kanSpectrumHofibDelta f k (kanStableCast rfl hk1.symm (KanSeqColimit.of (kanStepHom F (t : ℤ)) r a)) =
      KanSeqColimit.of (kanStepHom H k) (d2 + r₁) (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1) := by
    rw [hcast_of hk1.symm r a]
    exact KanSeqColimit.mapShift_of_add (kanStepHom F (k + 1)) (kanStepHom H k) d1
      (kanSpectrumHofibDeltaLevel f k) (kanSpectrumHofibDeltaLevel_step f k) (d2 + r₁) a_k1
  have hshift_eq : kanStableShift (k + 1) + r₁ + 1 = kanStableShift k + (d2 + r₁) := by
    dsimp only [d2, shiftOffset, kanStableShift]; omega
  have hdeg_eq : kanStableDeg (k + 1) - 2 + r₁ = kanStableDeg k - 2 + (d2 + r₁) := by
    dsimp only [d2, shiftOffset, kanStableDeg, kanStableShift]; omega
  have hsh_eval : (shiftSpectrumPiEquiv H k).symm (KanSeqColimit.of (kanStepHom H k) (d2 + r₁)
      (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1)) =
      KanSeqColimit.of (kanStepHom (shiftSpectrum H) (k + 1)) r₁
        ((kanPiAddGroupCongr H hshift_eq hdeg_eq).symm (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1)) :=
    (shiftSpectrumPiEquiv H k).injective
      (((shiftSpectrumPiEquiv H k).apply_symm_apply _).trans
        (congrArg (KanSeqColimit.of (kanStepHom H k) (d2 + r₁))
          ((kanPiAddGroupCongr H hshift_eq hdeg_eq).apply_symm_apply _).symm))
  have hrhs_arg : hofibShiftDelta f (t : ℤ) (KanSeqColimit.of (kanStepHom F (t : ℤ)) r a) =
      KanSeqColimit.of (kanStepHom (shiftSpectrum H) (t : ℤ)) r₁
        (kanPiAddGroupCongr (shiftSpectrum H) (congrArg (fun z => kanStableShift z + r₁) hk1)
          (congrArg (fun z => kanStableDeg z - 2 + r₁) hk1)
          ((kanPiAddGroupCongr H hshift_eq hdeg_eq).symm (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1))) := by
    change kanStableCast rfl hk1 ((shiftSpectrumPiEquiv H k).symm
      (kanSpectrumHofibDelta f k (kanStableCast rfl hk1.symm (KanSeqColimit.of (kanStepHom F (t : ℤ)) r a)))) = _
    rw [hδ_eval, hsh_eval]
    exact hcast_of (X := shiftSpectrum H) hk1 r₁
      ((kanPiAddGroupCongr H hshift_eq hdeg_eq).symm (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1))
  rw [hrhs_arg, kanSpectrumPairing_of, kanSpectrumPairing_of]
  let n : ℕ := kanStableShift (t : ℤ) + r₁
  let m' : ℕ := kanStableDeg (t : ℤ) - 2 + r₁
  have hn_thr : serreThreshold 0 0 t ≤ n := by dsimp only [n, r₁]; omega
  have hF_lvl : kanStableShift (t : ℤ) + r = n + 1 := by
    dsimp only [n, r, d1, d2, shiftOffset, kanStableShift]; omega
  have hF_deg : kanStableDeg (t : ℤ) - 2 + r = m' + 1 := by
    dsimp only [m', r, d1, d2, shiftOffset, kanStableDeg, kanStableShift]; omega
  have htn : t + n = m' + 2 := by dsimp only [n, m', kanStableDeg, kanStableShift]; omega
  let aF : kanPiAddGroup (F.space (n + 1)) (F.base (n + 1)) (m' + 1) := kanPiAddGroupCongr F hF_lvl hF_deg a
  have h_arg_eq : kanPiAddGroupCongr (shiftSpectrum H) (congrArg (fun z => kanStableShift z + r₁) hk1)
        (congrArg (fun z => kanStableDeg z - 2 + r₁) hk1)
        ((kanPiAddGroupCongr H hshift_eq hdeg_eq).symm (kanSpectrumHofibDeltaLevel f k (d2 + r₁) a_k1)) =
      (kanHofibRDelta (f.level (n + 1)) (f.level_base (n + 1)) (m' + 1)).toAdditive aF := by
    have hcongr_shift : ∀ {n1 n2 m1 m2 : ℕ} (hn : n1 = n2) (hm : m1 = m2)
        (x : kanPiAddGroup (H.space (n1 + 1)) (H.base (n1 + 1)) m1),
        kanPiAddGroupCongr (shiftSpectrum H) hn hm x =
          kanPiAddGroupCongr H (congrArg (· + 1) hn) hm x := by rintro _ _ _ _ rfl rfl _; rfl
    have hcongr_symm : ∀ (X : KanSpectrum) {n1 n2 m1 m2 : ℕ} (hn : n1 = n2) (hm : m1 = m2)
        (x : kanPiAddGroup (X.space n2) (X.base n2) m2),
        (kanPiAddGroupCongr X hn hm).symm x = kanPiAddGroupCongr X hn.symm hm.symm x := by rintro _ _ _ _ _ rfl rfl _; rfl
    have hcongr_comp : ∀ (X : KanSpectrum) {n1 n2 n3 m1 m2 m3 : ℕ}
        (hn1 : n1 = n2) (hn2 : n2 = n3) (hm1 : m1 = m2) (hm2 : m2 = m3) (x : kanPiAddGroup (X.space n1) (X.base n1) m1),
        kanPiAddGroupCongr X hn2 hm2 (kanPiAddGroupCongr X hn1 hm1 x) =
          kanPiAddGroupCongr X (hn1.trans hn2) (hm1.trans hm2) x := by rintro _ _ _ _ _ _ _ rfl rfl rfl rfl _; rfl
    have hδ_congr : ∀ {n1 n2 m1 m2 : ℕ} (hn : n1 = n2) (hm : m1 = m2)
        (x : kanPiAddGroup (F.space n1) (F.base n1) (m1 + 1)),
        kanPiAddGroupCongr H hn hm ((kanHofibRDelta (f.level n1) (f.level_base n1) (m1 + 1)).toAdditive x) =
          (kanHofibRDelta (f.level n2) (f.level_base n2) (m2 + 1)).toAdditive
            ((kanPiAddGroupCongr F hn (congrArg (· + 1) hm)).toAddMonoidHom x) := by rintro _ _ _ _ rfl rfl _; rfl
    rw [hcongr_shift, hcongr_symm H, hcongr_comp H]
    refine (hδ_congr _ _ ((kanPiAddGroupCongr F (shiftOffset_shift_eq k (d2 + r₁)) (shiftOffset_deg_eq k (d2 + r₁))) a_k1)).trans ?_
    refine congrArg (kanHofibRDelta (f.level (n + 1)) (f.level_base (n + 1)) (m' + 1)).toAdditive ?_
    change kanPiAddGroupCongr F _ _ (kanPiAddGroupCongr F _ _ (kanPiAddGroupCongr F _ _ a)) = kanPiAddGroupCongr F hF_lvl hF_deg a
    rw [hcongr_comp F, hcongr_comp F]
  rw [h_arg_eq]
  have hLHS : kanPiMod2Pairing (F.space (kanStableShift (t : ℤ) + r)) (F.base (kanStableShift (t : ℤ) + r))
        (kanStableDeg (t : ℤ) - 2 + r)
        (gradCast (by unfold kanStableDeg kanStableShift; omega)
          (((kanSpectrumHofibDeltaShift f hE hF).toFun t u).1 (kanStableShift (t : ℤ) + r))) a =
      kanPiMod2Pairing (F.space (n + 1)) (F.base (n + 1)) (m' + 1)
        (gradCast (show t + (n + 1) = (m' + 1) + 2 by omega)
          (((kanSpectrumHofibDeltaShift f hE hF).toFun t u).1 (n + 1))) aF := by
    have htrans : ∀ {n1 n2 m1 m2 : ℕ} (hn : n1 = n2) (hm : m1 = m2) (h1 : t + n1 = m1 + 2) (h2 : t + n2 = m2 + 2)
        (v : (kanSpectrumMod2Cohomology F).carrier t) (x : kanPiAddGroup (F.space n1) (F.base n1) m1),
        kanPiMod2Pairing (F.space n1) (F.base n1) m1 (gradCast h1 (v.1 n1)) x =
          kanPiMod2Pairing (F.space n2) (F.base n2) m2 (gradCast h2 (v.1 n2)) (kanPiAddGroupCongr F hn hm x) := by
      rintro _ _ _ _ rfl rfl _ _ _ _; rfl
    exact htrans hF_lvl hF_deg _ _ _ a
  rw [hLHS]
  let bR : kanPiAddGroup (kanLoopSpaceR (F.space (n + 1)) (F.base (n + 1))) (kanLoopRBase (F.space (n + 1)) (F.base (n + 1))) m' :=
    (kanLoopRPiMulEquiv (F.space (n + 1)) (F.base (n + 1)) (m' + 1)).symm.toMonoidHom.toAdditive aF
  have haF_eq : (kanLoopRPiMulEquiv (F.space (n + 1)) (F.base (n + 1)) (m' + 1)).toMonoidHom.toAdditive bR = aF :=
    congrArg Additive.ofMul ((kanLoopRPiMulEquiv _ _ (m' + 1)).apply_symm_apply (Additive.toMul aF))
  have h1 : kanPiMod2Pairing (F.space (n + 1)) (F.base (n + 1)) (m' + 1)
        (gradCast (show t + (n + 1) = (m' + 1) + 2 by omega) (((kanSpectrumHofibDeltaShift f hE hF).toFun t u).1 (n + 1))) aF =
      kanPiMod2Pairing (kanLoopSpaceR (F.space (n + 1)) (F.base (n + 1))) (kanLoopRBase (F.space (n + 1)) (F.base (n + 1))) m'
        (loopCohomologyMapR (F.space (n + 1)) (F.base (n + 1)) (m' + 2)
          (gradCast (show t + (n + 1) = m' + 3 by omega) (((kanSpectrumHofibDeltaShift f hE hF).toFun t u).1 (n + 1)))) bR := by
    rw [kanPiMod2Pairing_loopR, haF_eq]
  have hcast_loopR : ∀ {a1 a2 : ℕ} (ha : a1 = a2) (z : ReducedCohomology (F.space (n + 1)) (F.base (n + 1)) (a1 + 1)),
      loopCohomologyMapR (F.space (n + 1)) (F.base (n + 1)) a2 (gradCast (congrArg (· + 1) ha) z) =
        gradCast ha (loopCohomologyMapR (F.space (n + 1)) (F.base (n + 1)) a1 z) := by rintro _ _ rfl _; rfl
  have hfib_base : (kanHofibRFiberIncl (f.level (n + 1)) (f.level_base (n + 1))).app (op ⦋0⦌)
      (kanLoopRBase (F.space (n + 1)) (F.base (n + 1))) = kanHofibRBase (f.level (n + 1)) (f.level_base (n + 1)) := by
    apply Subtype.ext; exact Prod.ext (KanLoop.constSimplex_zero _ _) rfl
  have hcast_incl : ∀ {a1 a2 : ℕ} (ha : a1 = a2)
      (z : ReducedCohomology (kanHofibR (f.level (n + 1)) (F.base (n + 1)))
        (kanHofibRBase (f.level (n + 1)) (f.level_base (n + 1))) a1),
      gradCast ha (reducedCohomologyMap (kanHofibRFiberIncl (f.level (n + 1)) (f.level_base (n + 1))) hfib_base a1 z) =
        reducedCohomologyMap (kanHofibRFiberIncl (f.level (n + 1)) (f.level_base (n + 1))) hfib_base a2 (gradCast ha z) := by
    rintro _ _ rfl _; rfl
  rw [h1, hcast_loopR htn, kanSpectrumHofibDeltaShift_loop_spec f hE hF t n hn_thr u]
  exact (congrArg (fun c => kanPiMod2Pairing (kanLoopSpaceR (F.space (n + 1)) (F.base (n + 1)))
      (kanLoopRBase (F.space (n + 1)) (F.base (n + 1))) m' c bR) (hcast_incl htn (u.1 n))).trans
    (kanPiMod2Pairing_natural (kanHofibRFiberIncl (f.level (n + 1)) (f.level_base (n + 1))) hfib_base m'
      (gradCast htn (u.1 n)) bR)

end PairingCompatibility

/-! ### 3. Inductive Construction of `buildAdamsTower` -/

section BuildTower

private structure AdamsTowerStep where
  spec : KanSpectrum
  stage : IsAdamsStage spec
  cohFin : ∀ d, Module.Finite (ZMod 2) ((kanSpectrumMod2Cohomology spec).carrier d)

private def adamsStepMult (S : AdamsTowerStep) : ℕ → ℕ :=
  freeCoverMult (kanSpectrumMod2Cohomology S.spec) S.cohFin

private def adamsStepMap (S : AdamsTowerStep) : KanSpectrumMap S.spec (genEMKanSpectrum (adamsStepMult S)) :=
  genEMRepresentMap S.spec S.stage.inj (adamsStepMult S) (freeCoverMap (kanSpectrumMod2Cohomology S.spec) S.cohFin)

private lemma adamsStepMap_coh_surj (S : AdamsTowerStep) (d : ℕ) :
    Function.Surjective ((kanSpectrumMod2CohomologyMap (adamsStepMap S)).toFun d) := fun c => by
  obtain ⟨x, hx⟩ := freeCoverMap_surjective (kanSpectrumMod2Cohomology S.spec) S.cohFin d c
  refine ⟨(genEMFreeAFTypeEval (adamsStepMult S)).toFun d x, ?_⟩
  have hrep := genEM_representability S.spec S.stage.inj (adamsStepMult S)
    (freeCoverMap (kanSpectrumMod2Cohomology S.spec) S.cohFin)
  have h1 := LinearMap.congr_fun (congrFun (congrArg AHom.toFun hrep) d) x
  exact h1.trans hx

private def adamsNextStep (S : AdamsTowerStep) : AdamsTowerStep where
  spec := shiftSpectrum (kanSpectrumHofib (adamsStepMap S))
  stage := shift_hofib_isAdamsStage (adamsStepMap S) S.stage (genEM_isAdamsStage (adamsStepMult S))
  cohFin d := by
    have hses := kanSpectrumCohomology_adams_ses (adamsStepMap S) S.stage.conn (genEM_isAdamsStage (adamsStepMult S)).conn
      S.stage.levelCohFinite (genEM_isAdamsStage (adamsStepMult S)).levelCohFinite (adamsStepMap_coh_surj S) d
    have : Module.Finite (ZMod 2) ((freeAFType (adamsStepMult S)).carrier d) := freeAFType_finiteType (adamsStepMult S) d
    have : Finite ((freeAFType (adamsStepMult S)).carrier d) := finite_of_module_finite_zmod2
    have : Finite ((kanSpectrumMod2Cohomology (genEMKanSpectrum (adamsStepMult S))).carrier d) :=
      Finite.of_equiv _ (genEMCohomologyEquivFreeAFType (adamsStepMult S) d).toEquiv
    have : Finite ((kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib (adamsStepMap S)))).carrier d) :=
      Finite.of_injective _ hses.1
    exact module_finite_of_finite_zmod2

private lemma adamsStepSes (S : AdamsTowerStep) (t : ℕ) :
    Function.Injective ((kanSpectrumHofibDeltaShift (adamsStepMap S) S.stage.conn (genEM_isAdamsStage (adamsStepMult S)).conn).toFun t) ∧
    LinearMap.range ((kanSpectrumHofibDeltaShift (adamsStepMap S) S.stage.conn (genEM_isAdamsStage (adamsStepMult S)).conn).toFun t) =
      LinearMap.ker ((kanSpectrumMod2CohomologyMap (adamsStepMap S)).toFun t) ∧
    Function.Surjective ((kanSpectrumMod2CohomologyMap (adamsStepMap S)).toFun t) ∧
    (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj (adamsStepMap S))).toFun t = 0 :=
  kanSpectrumCohomology_adams_ses (adamsStepMap S) S.stage.conn (genEM_isAdamsStage (adamsStepMult S)).conn
    S.stage.levelCohFinite (genEM_isAdamsStage (adamsStepMult S)).levelCohFinite (adamsStepMap_coh_surj S) t

private def aHomCastDom {A₁ A₂ B : GradedAModule} (h : A₁ = A₂) (f : AHom A₁ B) : AHom A₂ B := by
  subst h; exact f

private lemma adamsStep_connectCoh_props (S : AdamsTowerStep) {X : KanSpectrum}
    (hX : X = shiftSpectrum (kanSpectrumHofib (adamsStepMap S))) :
    let δ : AHom (kanSpectrumMod2Cohomology X) (kanSpectrumMod2Cohomology (genEMKanSpectrum (adamsStepMult S))) :=
      aHomCastDom (congrArg kanSpectrumMod2Cohomology hX.symm)
        (kanSpectrumHofibDeltaShift (adamsStepMap S) S.stage.conn (genEM_isAdamsStage (adamsStepMult S)).conn)
    (∀ t u y, kanSpectrumPairing (genEMKanSpectrum (adamsStepMult S)) t (δ.toFun t u) y =
      kanSpectrumPairing X t u (kanStableCast hX.symm rfl (hofibShiftDelta (adamsStepMap S) (t : ℤ) y))) ∧
    (∀ t, Function.Injective (δ.toFun t)) ∧
    (∀ t, LinearMap.range (δ.toFun t) = LinearMap.ker ((kanSpectrumMod2CohomologyMap (adamsStepMap S)).toFun t)) := by
  subst hX
  refine ⟨fun t u y => kanSpectrumHofibDeltaShift_pairing (adamsStepMap S) S.stage.conn
      (genEM_isAdamsStage (adamsStepMult S)).conn t u y,
    fun t => (adamsStepSes S t).1, fun t => (adamsStepSes S t).2.1⟩

private def adamsStepSeq (step0 : AdamsTowerStep) : ℕ → AdamsTowerStep :=
  Nat.rec step0 fun _ prev => adamsNextStep prev

private lemma adamsStepSeq_succ (step0 : AdamsTowerStep) (s : ℕ) :
    adamsStepSeq step0 (s + 1) = adamsNextStep (adamsStepSeq step0 s) := rfl

private def buildAdamsTowerFromSeq (E : Spectrum) (seq : ℕ → AdamsTowerStep)
    (hsucc : ∀ s, (seq (s + 1)).spec = shiftSpectrum (kanSpectrumHofib (adamsStepMap (seq s))))
    (stage0Mid : KanSpectrum) (stage0Left : KanSpectrumMap stage0Mid (singSpectrum E))
    (stage0Right : KanSpectrumMap stage0Mid (seq 0).spec)
    (hLpi : ∀ k : ℤ, Function.Bijective (stage0Left.inducedHom k))
    (hRpi : ∀ k : ℤ, Function.Bijective (stage0Right.inducedHom k))
    (hLcoh : ∀ d : ℕ, Function.Bijective ((kanSpectrumMod2CohomologyMap stage0Left).toFun d))
    (hRcoh : ∀ d : ℕ, Function.Bijective ((kanSpectrumMod2CohomologyMap stage0Right).toFun d)) :
    AdamsTower E where
  stage s := (seq s).spec
  mult s := adamsStepMult (seq s)
  map s := adamsStepMap (seq s)
  stage0Mid := stage0Mid
  stage0Left := stage0Left
  stage0Right := stage0Right
  stage0Left_pi := hLpi
  stage0Right_pi := hRpi
  stage0Left_coh := hLcoh
  stage0Right_coh := hRcoh
  stage_succ := hsucc
  connectCoh s := aHomCastDom (congrArg kanSpectrumMod2Cohomology (hsucc s).symm)
    (kanSpectrumHofibDeltaShift (adamsStepMap (seq s)) (seq s).stage.conn (genEM_isAdamsStage (adamsStepMult (seq s))).conn)
  connectCoh_pairing s t u y := (adamsStep_connectCoh_props (seq s) (hsucc s)).1 t u y
  map_coh_surj s t := adamsStepMap_coh_surj (seq s) t
  connectCoh_inj s t := (adamsStep_connectCoh_props (seq s) (hsucc s)).2.1 t
  coh_exact s t := (adamsStep_connectCoh_props (seq s) (hsucc s)).2.2 t

private def adamsStep0 (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E) :
    AdamsTowerStep :=
  ⟨omegaSpectrum (monoKanSpectrum (singSpectrum E)), omegaMonoSing_isAdamsStage E hConn hFin,
    omegaSpectrum_coh_finite (monoKanSpectrum (singSpectrum E)) (omegaMonoSing_isAdamsStage E hConn hFin)⟩

/-- Canonical 2-primary `H𝔽₂`-Adams tower over any connective finite-type topological spectrum `E`. -/
def buildAdamsTower (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E) :
    AdamsTower E :=
  buildAdamsTowerFromSeq E (adamsStepSeq (adamsStep0 E hConn hFin))
    (fun s => congrArg AdamsTowerStep.spec (adamsStepSeq_succ (adamsStep0 E hConn hFin) s))
    (monoKanSpectrum (singSpectrum E))
    (monoKanSpectrumProj (singSpectrum E)) (omegaSpectrumIncl (monoKanSpectrum (singSpectrum E)))
    (monoKanSpectrumProj_pi_bijective (singSpectrum E))
    (omegaSpectrumIncl_pi_bijective (monoKanSpectrum (singSpectrum E)))
    (monoKanSpectrumProj_coh_bijective (singSpectrum E))
    (omegaSpectrumIncl_coh_bijective (monoKanSpectrum (singSpectrum E))
      (monoKanSpectrum_hasInjectiveStructMaps (singSpectrum E)))

/-- Every stage of `buildAdamsTower E hConn hFin` satisfies `IsAdamsStage`. -/
theorem buildAdamsTower_isAdamsStage (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s : ℕ) :
    IsAdamsStage ((buildAdamsTower E hConn hFin).stage s) :=
  (adamsStepSeq (adamsStep0 E hConn hFin) s).stage

/-- Every Adams tower fiber projection `hofib(map s) ⟶ stage s` induces `0` on mod-2 cohomology. -/
theorem buildAdamsTower_proj_coh_zero (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s d : ℕ)
    (u : (kanSpectrumMod2Cohomology ((buildAdamsTower E hConn hFin).stage s)).carrier d) :
    (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj ((buildAdamsTower E hConn hFin).map s))).toFun d u = 0 := by
  dsimp only [buildAdamsTower, buildAdamsTowerFromSeq] at u ⊢
  exact LinearMap.congr_fun (adamsStepSes (adamsStepSeq (adamsStep0 E hConn hFin) s) d).2.2.2 u

/-- In the lowest nonzero degree `d`, `(buildAdamsTower E hConn hFin).map s` induces an injection
on `H^d(-; 𝔽₂)` and `mult s k = 0` for all `k < d`. -/
theorem buildAdamsTower_map_coh_inj_of_lt_subsingleton (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s d : ℕ)
    (hlt : ∀ k < d, Subsingleton ((kanSpectrumMod2Cohomology ((buildAdamsTower E hConn hFin).stage s)).carrier k)) :
    (∀ k < d, (buildAdamsTower E hConn hFin).mult s k = 0) ∧
    Function.Injective ((kanSpectrumMod2CohomologyMap ((buildAdamsTower E hConn hFin).map s)).toFun d) := by
  dsimp only [buildAdamsTower, buildAdamsTowerFromSeq] at hlt ⊢
  let S := adamsStepSeq (adamsStep0 E hConn hFin) s
  have hlt' : ∀ k < d, Subsingleton ((kanSpectrumMod2Cohomology S.spec).carrier k) := hlt
  refine ⟨fun k hk => freeCoverMult_eq_zero_of_subsingleton (kanSpectrumMod2Cohomology S.spec) S.cohFin (hlt' k hk), ?_⟩
  have hrep := genEM_representability S.spec S.stage.inj (adamsStepMult S)
    (freeCoverMap (kanSpectrumMod2Cohomology S.spec) S.cohFin)
  have hcomp : ((kanSpectrumMod2CohomologyMap (adamsStepMap S)).toFun d).comp ((genEMFreeAFTypeEval (adamsStepMult S)).toFun d) =
      (freeCoverMap (kanSpectrumMod2Cohomology S.spec) S.cohFin).toFun d :=
    congrFun (congrArg AHom.toFun hrep) d
  have hinj := freeCoverMap_injective_of_lt_subsingleton (kanSpectrumMod2Cohomology S.spec) S.cohFin hlt'
  have hbij := genEMFreeAFTypeEval_bijective (adamsStepMult S) d
  intro a b hab
  obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b
  exact congrArg _ (hinj (by rw [← hcomp]; exact hab))

/-- Concrete non-vacuous sanity check: `canonicalFreeAResolution` resolves `trivialAModule`
surjectively in degree `0` with finite-type `freeAFType` terms, and `kanSpectrumHofibDeltaShift_pairing`
holds on `KanSpectrumMap.id hF2KanSpectrum`. -/
theorem adamsTowerSpectrum_sanity :
    have htriv : ∀ d, Module.Finite (ZMod 2) (trivialAModule.carrier d) := fun d =>
      @module_finite_of_finite_zmod2 (PLift (d = 0) → ZMod 2) _ _ inferInstance
    Function.Surjective ((canonicalFreeAResolution trivialAModule htriv).d0.toFun 0) ∧
    (∀ u y, kanSpectrumPairing hF2KanSpectrum 0
        ((kanSpectrumHofibDeltaShift (KanSpectrumMap.id hF2KanSpectrum)
          (genEM_isAdamsStage _).conn (genEM_isAdamsStage _).conn).toFun 0 u) y =
      kanSpectrumPairing (shiftSpectrum (kanSpectrumHofib (KanSpectrumMap.id hF2KanSpectrum))) 0 u
        (hofibShiftDelta (KanSpectrumMap.id hF2KanSpectrum) 0 y)) :=
  let htriv : ∀ d, Module.Finite (ZMod 2) (trivialAModule.carrier d) := fun d =>
    @module_finite_of_finite_zmod2 (PLift (d = 0) → ZMod 2) _ _ inferInstance
  ⟨(canonicalFreeAResolution trivialAModule htriv).d0_surj 0,
   fun u y => kanSpectrumHofibDeltaShift_pairing (KanSpectrumMap.id hF2KanSpectrum)
     (genEM_isAdamsStage _).conn (genEM_isAdamsStage _).conn 0 u y⟩

end BuildTower

end SymmetryPhysics.Topology.GeometricBordism.AdamsTowerSpectrum
