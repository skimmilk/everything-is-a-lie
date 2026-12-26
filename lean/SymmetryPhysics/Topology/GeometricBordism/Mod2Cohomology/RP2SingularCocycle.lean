/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2CoveringLift
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCupProduct

/-!
# Explicit Mod-2 Singular 1-Cocycle, Fundamental 2-Cycle, and Nonzero `x ⌣ x` on `ℝℙ²`

Using the 2-sheeted covering map `rpProj 2 : SmoothSphere 2 → RealProjManifold 2` and simplex
lifting from `RP2CoveringLift`, this file constructs:
1. A canonical lexicographic section `rp2Section : RealProjManifold 2 → SmoothSphere 2` and
   covering-monodromy mod-2 singular 1-cocycle `rp2MonodromyCochain`, defining
   `rp2ClassX : (mod2SingularCohomology 1).obj (op (TopCat.of (RealProjManifold 2)))`.
2. An explicit 4-triangle orthogonal-cone singular 2-cycle `rp2FundamentalCycle` in
   `(singularChainComplex (ZMod 2)).obj (TopCat.of (RealProjManifold 2))`, whose 12 boundary
   edges cancel in 6 exact mod-2 pairs.
3. The Kronecker evaluation linear functional
   `rp2KroneckerEval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2`,
   proving `rp2KroneckerEval (cohomologyCast rp2Top (ZMod 2) rfl (cup rp2ClassX rp2ClassX)) = 1`,
   hence `cup rp2ClassX rp2ClassX ≠ 0` and `rp2ClassX ≠ 0`.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

/-- `RealProjManifold 2` as an object of `TopCat.{0}`. -/
abbrev rp2Top : TopCat.{0} := TopCat.of (RealProjManifold 2)

/-! ### 1. Simplex-map helpers for `TopCat.toSSetObjEquiv` -/

lemma toSSetObjEquiv_δ {X : TopCat.{0}} {n : ℕ} (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv X (op ⦋n⦌) ((TopCat.toSSet.obj X).δ i σ) t =
      TopCat.toSSetObjEquiv X (op ⦋n + 1⦌) σ (stdSimplex.map (SimplexCategory.δ i) t) :=
  rfl

/-- Convert a continuous map `stdSimplex ℝ (Fin (n + 1)) → RealProjManifold 2` into a singular
`n`-simplex of `rp2Top`. -/
def mkRP2Simplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), RealProjManifold 2)) :
    (TopCat.toSSet.obj rp2Top) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌)).symm f

@[simp]
lemma toSSetObjEquiv_mkRP2Simplex {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), RealProjManifold 2)) :
    TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) (mkRP2Simplex f) = f :=
  (TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌)).apply_symm_apply f

lemma mkRP2Simplex_eq_of_apply {n : ℕ}
    {σ τ : (TopCat.toSSet.obj rp2Top) _⦋n⦌}
    (h : ∀ t, TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) σ t =
      TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) τ t) :
    σ = τ :=
  (TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌)).injective (ContinuousMap.ext h)

/-! ### 2. Lexicographic section `ℝℙ² → S²` and sign function -/

/-- Canonical lexicographic representative of `±x ∈ S²` (choosing the sign making the last
nonzero coordinate positive). -/
def rp2LexRep (x : SmoothSphere 2) : SmoothSphere 2 :=
  if 0 < x.1 2 then x
  else if x.1 2 < 0 then -x
  else if 0 < x.1 1 then x
  else if x.1 1 < 0 then -x
  else if 0 < x.1 0 then x
  else -x

private lemma sphere2_coords_not_all_zero (x : SmoothSphere 2)
    (h0 : x.1 0 = 0) (h1 : x.1 1 = 0) (h2 : x.1 2 = 0) : False := by
  have hzero : (x.1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> assumption
  have hnorm : ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
  rw [hzero, norm_zero] at hnorm; norm_num at hnorm

lemma rp2LexRep_eq_self_or_neg (x : SmoothSphere 2) :
    rp2LexRep x = x ∨ rp2LexRep x = -x := by
  unfold rp2LexRep; split_ifs <;> simp

lemma rp2LexRep_neg (x : SmoothSphere 2) : rp2LexRep (-x) = rp2LexRep x := by
  have hneg : ∀ i : Fin 3, ((-x : SmoothSphere 2).1 i) = -(x.1 i) := fun _ => rfl
  unfold rp2LexRep; simp only [hneg, neg_neg]
  by_cases h2p : 0 < x.1 2
  · simp [h2p, not_lt.mpr h2p.le]
  · by_cases h2n : x.1 2 < 0
    · simp [h2p, h2n]
    · have h2z : x.1 2 = 0 := le_antisymm (not_lt.mp h2p) (not_lt.mp h2n)
      by_cases h1p : 0 < x.1 1
      · simp [h2z, h1p, not_lt.mpr h1p.le]
      · by_cases h1n : x.1 1 < 0
        · simp [h2z, h1p, h1n]
        · have h1z : x.1 1 = 0 := le_antisymm (not_lt.mp h1p) (not_lt.mp h1n)
          by_cases h0p : 0 < x.1 0
          · have h0n : ¬ 0 < -(x.1 0) := by linarith
            simp [h2z, h1z, h0p, h0n]
          · have h0ne : x.1 0 ≠ 0 := fun h0z => sphere2_coords_not_all_zero x h0z h1z h2z
            have h0n : x.1 0 < 0 := lt_of_le_of_ne (not_lt.mp h0p) h0ne
            have h0negp : 0 < -(x.1 0) := by linarith
            simp [h2z, h1z, h0p, h0negp]

lemma rpProj_rp2LexRep (x : SmoothSphere 2) : rpProj 2 (rp2LexRep x) = rpProj 2 x := by
  rcases rp2LexRep_eq_self_or_neg x with h | h <;> simp [h, rpProj_neg]

/-- Pointwise section `ℝℙ² → S²` choosing the lexicographic representative of each antipodal pair. -/
def rp2Section : RealProjManifold 2 → SmoothSphere 2 :=
  Quotient.lift rp2LexRep fun _ y h => by
    rcases h with rfl | rfl
    · rfl
    · exact rp2LexRep_neg y

lemma rpProj_rp2Section (p : RealProjManifold 2) : rpProj 2 (rp2Section p) = p :=
  Quotient.inductionOn p rpProj_rp2LexRep

/-- Mod-2 sign of `x ∈ S²` relative to `rp2Section`: `0` if `x` is the chosen representative and
`1` if `-x` is. -/
def rp2Sign (x : SmoothSphere 2) : ZMod 2 :=
  if x = rp2LexRep x then 0 else 1

lemma rp2Sign_rp2Section (p : RealProjManifold 2) : rp2Sign (rp2Section p) = 0 := by
  refine Quotient.inductionOn p fun x => ?_
  change rp2Sign (rp2LexRep x) = 0
  unfold rp2Sign
  rcases rp2LexRep_eq_self_or_neg x with h | h <;> simp [h, rp2LexRep_neg]

lemma rp2Sign_neg (x : SmoothSphere 2) : rp2Sign (-x) = rp2Sign x + 1 := by
  have hne : -x ≠ x := antipodalSphereDiffeomorph_fixedPointFree 2 x
  unfold rp2Sign
  rw [rp2LexRep_neg]
  rcases rp2LexRep_eq_self_or_neg x with h | h
  · rw [h, if_neg hne, if_pos rfl]; decide
  · rw [h, if_pos rfl, if_neg hne.symm]; decide

/-! ### 3. Covering-monodromy mod-2 singular 1-cocycle and cohomology class `x ∈ H¹(ℝℙ²; ℤ/2)` -/

private lemma rp2CanonicalLift_exists {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n⦌) :
    ∃! F : C(stdSimplex ℝ (Fin (n + 1)), SmoothSphere 2),
      F (stdSimplex.vertex 0) =
        rp2Section (TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) σ (stdSimplex.vertex 0)) ∧
      rpProj 2 ∘ F = TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) σ :=
  rpProj_existsUnique_simplex_lift _ (stdSimplex.vertex 0) _ (rpProj_rp2Section _)

/-- Canonical continuous lift of a singular `n`-simplex `σ` of `ℝℙ²` starting at
`rp2Section (σ v₀)`. -/
def rp2CanonicalLift {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), SmoothSphere 2) :=
  Classical.choose (rp2CanonicalLift_exists σ)

lemma rp2CanonicalLift_vertex_zero {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n⦌) :
    rp2CanonicalLift σ (stdSimplex.vertex 0) =
      rp2Section (TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) σ (stdSimplex.vertex 0)) :=
  (Classical.choose_spec (rp2CanonicalLift_exists σ)).1.1

lemma rpProj_rp2CanonicalLift {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    rpProj 2 (rp2CanonicalLift σ t) = TopCat.toSSetObjEquiv rp2Top (op ⦋n⦌) σ t :=
  congrFun (Classical.choose_spec (rp2CanonicalLift_exists σ)).1.2 t

/-- Monodromy function on singular 1-simplices of `ℝℙ²`: `0` if the canonical lift starting at
`rp2Section (γ v₀)` ends at `rp2Section (γ v₁)`, and `1` if it ends at `-rp2Section (γ v₁)`. -/
def rp2MonodromyFun (γ : (TopCat.toSSet.obj rp2Top) _⦋1⦌) : ZMod 2 :=
  rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 1))

/-- The covering-monodromy mod-2 singular 1-cochain on `ℝℙ²`. -/
def rp2MonodromyCochain : (mod2SingularCochainComplex.obj (op rp2Top)).X 1 :=
  (cochainEquiv rp2Top (ZMod 2) 1).symm rp2MonodromyFun

@[simp]
lemma cochainEquiv_rp2MonodromyCochain (γ : (TopCat.toSSet.obj rp2Top) _⦋1⦌) :
    cochainEquiv rp2Top (ZMod 2) 1 rp2MonodromyCochain γ = rp2MonodromyFun γ :=
  congrFun ((cochainEquiv rp2Top (ZMod 2) 1).apply_symm_apply rp2MonodromyFun) γ

/-- Universal lift formula: for any continuous lift `F : Δ¹ → S²` of a singular 1-simplex `γ`,
`rp2MonodromyCochain` evaluates to `rp2Sign (F v₀) + rp2Sign (F v₁)`. -/
theorem rp2MonodromyCochain_eval_of_lift (γ : (TopCat.toSSet.obj rp2Top) _⦋1⦌)
    (F : C(stdSimplex ℝ (Fin 2), SmoothSphere 2))
    (hF : ∀ t, rpProj 2 (F t) = TopCat.toSSetObjEquiv rp2Top (op ⦋1⦌) γ t) :
    cochainEquiv rp2Top (ZMod 2) 1 rp2MonodromyCochain γ =
      rp2Sign (F (stdSimplex.vertex 0)) + rp2Sign (F (stdSimplex.vertex 1)) := by
  rw [cochainEquiv_rp2MonodromyCochain, rp2MonodromyFun]
  have hrel : ∀ t, rpProj 2 (F t) = rpProj 2 (rp2CanonicalLift γ t) := fun t =>
    (hF t).trans (rpProj_rp2CanonicalLift γ t).symm
  have h0 : rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 0)) = 0 := by
    rw [rp2CanonicalLift_vertex_zero, rp2Sign_rp2Section]
  rcases rpProj_lift_eq_or_neg F (rp2CanonicalLift γ) hrel with heq | hneg
  · rw [heq, heq, h0, zero_add]
  · rw [hneg, hneg, rp2Sign_neg, rp2Sign_neg, h0]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    calc rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 1))
        = rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 1)) + 0 := (add_zero _).symm
      _ = rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 1)) + (1 + 1) := by rw [h11]
      _ = (0 + 1) + (rp2Sign (rp2CanonicalLift γ (stdSimplex.vertex 1)) + 1) := by ring

/-- `rp2MonodromyCochain` is a mod-2 singular 1-cocycle (`d¹ α = 0`). -/
theorem rp2MonodromyCochain_isCocycle :
    rp2MonodromyCochain ∈ cocycleKer rp2Top (ZMod 2) 1 := by
  rw [LinearMap.mem_ker]
  apply (cochainEquiv rp2Top (ZMod 2) 2).injective
  rw [map_zero]; funext τ
  change cochainEquiv rp2Top (ZMod 2) 2
    ((mod2SingularCochainComplex.obj (op rp2Top)).d 1 2 rp2MonodromyCochain) τ = 0
  rw [cochainEquiv_d_mod2, Fin.sum_univ_three]
  let T := rp2CanonicalLift τ
  have hface : ∀ i : Fin 3,
      cochainEquiv rp2Top (ZMod 2) 1 rp2MonodromyCochain ((TopCat.toSSet.obj rp2Top).δ i τ) =
        rp2Sign (T (stdSimplex.vertex (SimplexCategory.δ i 0))) +
          rp2Sign (T (stdSimplex.vertex (SimplexCategory.δ i 1))) := fun i => by
    let Fi : C(stdSimplex ℝ (Fin 2), SmoothSphere 2) :=
      T.comp ⟨_, stdSimplex.continuous_map (SimplexCategory.δ i)⟩
    rw [rp2MonodromyCochain_eval_of_lift ((TopCat.toSSet.obj rp2Top).δ i τ) Fi (fun t =>
      rpProj_rp2CanonicalLift τ (stdSimplex.map (SimplexCategory.δ i) t))]
    simp only [Fi, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  rw [hface 0, hface 1, hface 2]
  have hd : SimplexCategory.δ (n := 1) (0 : Fin 3) (0 : Fin 2) = 1 ∧
      SimplexCategory.δ (n := 1) (0 : Fin 3) (1 : Fin 2) = 2 ∧
      SimplexCategory.δ (n := 1) (1 : Fin 3) (0 : Fin 2) = 0 ∧
      SimplexCategory.δ (n := 1) (1 : Fin 3) (1 : Fin 2) = 2 ∧
      SimplexCategory.δ (n := 1) (2 : Fin 3) (0 : Fin 2) = 0 ∧
      SimplexCategory.δ (n := 1) (2 : Fin 3) (1 : Fin 2) = 1 := by decide
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
  have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
  set s0 := rp2Sign (T (stdSimplex.vertex 0))
  set s1 := rp2Sign (T (stdSimplex.vertex 1))
  set s2 := rp2Sign (T (stdSimplex.vertex 2))
  calc (s1 + s2) + (s0 + s2) + (s0 + s1) = (s0 + s0) + (s1 + s1) + (s2 + s2) := by ring
    _ = 0 := by simp only [h2]

/-- The generator class `x ∈ H¹(ℝℙ²; ℤ/2)` represented by the covering-monodromy 1-cocycle. -/
def rp2ClassX : (mod2SingularCohomology 1).obj (op rp2Top) :=
  cohomologyMk rp2Top (ZMod 2) 1 ⟨rp2MonodromyCochain, rp2MonodromyCochain_isCocycle⟩

/-- Evaluation of `α ⌣ α` on any singular 2-simplex with a continuous lift `T : Δ² → S²`. -/
theorem rp2CupCochain_eval_of_lift (σ : (TopCat.toSSet.obj rp2Top) _⦋2⦌)
    (T : C(stdSimplex ℝ (Fin 3), SmoothSphere 2))
    (hT : ∀ t, rpProj 2 (T t) = TopCat.toSSetObjEquiv rp2Top (op ⦋2⦌) σ t) :
    cochainEquiv rp2Top (ZMod 2) (1 + 1)
        (cochainCup rp2MonodromyCochain rp2MonodromyCochain) σ =
      (rp2Sign (T (stdSimplex.vertex 0)) + rp2Sign (T (stdSimplex.vertex 1))) *
        (rp2Sign (T (stdSimplex.vertex 1)) + rp2Sign (T (stdSimplex.vertex 2))) := by
  rw [cochainEquiv_cochainCup]
  let Ffront : C(stdSimplex ℝ (Fin 2), SmoothSphere 2) :=
    T.comp ⟨_, stdSimplex.continuous_map (frontHom 1 1)⟩
  let Fback : C(stdSimplex ℝ (Fin 2), SmoothSphere 2) :=
    T.comp ⟨_, stdSimplex.continuous_map (backHom 1 1)⟩
  rw [rp2MonodromyCochain_eval_of_lift
        ((TopCat.toSSet.obj rp2Top).map (frontHom 1 1).op σ) Ffront
        (fun t => hT (stdSimplex.map (frontHom 1 1) t)),
      rp2MonodromyCochain_eval_of_lift
        ((TopCat.toSSet.obj rp2Top).map (backHom 1 1).op σ) Fback
        (fun t => hT (stdSimplex.map (backHom 1 1) t))]
  simp only [Ffront, Fback, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  have hfb : frontHom 1 1 (0 : Fin 2) = (0 : Fin 3) ∧ frontHom 1 1 (1 : Fin 2) = (1 : Fin 3) ∧
      backHom 1 1 (0 : Fin 2) = (1 : Fin 3) ∧ backHom 1 1 (1 : Fin 2) = (2 : Fin 3) := by decide
  rw [hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2]

/-! ### 4. Four-triangle orthogonal-cone singular 2-cycle on `ℝℙ²` -/

private def sphereAxis (i : Fin 3) : SmoothSphere 2 :=
  ⟨EuclideanSpace.single i (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

/-- Standard unit basis vectors `(1,0,0)`, `(0,1,0)`, `(0,0,1)` on `SmoothSphere 2`. -/
def rp2VecE : SmoothSphere 2 := sphereAxis 0
def rp2VecS : SmoothSphere 2 := sphereAxis 1
def rp2VecN : SmoothSphere 2 := sphereAxis 2

private lemma rp2Sign_sphereAxis (i : Fin 3) : rp2Sign (sphereAxis i) = 0 := by
  suffices rp2LexRep (sphereAxis i) = sphereAxis i by simp [rp2Sign, this]
  fin_cases i <;> (unfold rp2LexRep; simp [sphereAxis])

lemma rp2Sign_vecN : rp2Sign rp2VecN = 0 := rp2Sign_sphereAxis 2
lemma rp2Sign_vecS : rp2Sign rp2VecS = 0 := rp2Sign_sphereAxis 1
lemma rp2Sign_vecE : rp2Sign rp2VecE = 0 := rp2Sign_sphereAxis 0
lemma rp2Sign_neg_vecE : rp2Sign (-rp2VecE) = 1 := by rw [rp2Sign_neg, rp2Sign_vecE]; decide
lemma rp2Sign_neg_vecS : rp2Sign (-rp2VecS) = 1 := by rw [rp2Sign_neg, rp2Sign_vecS]; decide

/-- Normalized linear combination `t ↦ normalize(t₀ v₀ + t₁ v₁ + t₂ v₂)` mapping `Δ² → S²`. -/
def sphereTriMap (v₀ v₁ v₂ : SmoothSphere 2)
    (hne : ∀ t : stdSimplex ℝ (Fin 3), t 0 • v₀.1 + t 1 • v₁.1 + t 2 • v₂.1 ≠ 0) :
    C(stdSimplex ℝ (Fin 3), SmoothSphere 2) where
  toFun t :=
    let w := t 0 • v₀.1 + t 1 • v₁.1 + t 2 • v₂.1
    ⟨‖w‖⁻¹ • w, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr (hne t)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne t))]⟩
  continuous_toFun := by
    have hw : Continuous (fun t : stdSimplex ℝ (Fin 3) => t 0 • v₀.1 + t 1 • v₁.1 + t 2 • v₂.1) :=
      (((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).smul continuous_const |>.add
        (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).smul continuous_const)).add
        (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).smul continuous_const)
    exact Continuous.subtype_mk
      ((hw.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hw) _

lemma sphereTriMap_vertex (v₀ v₁ v₂ : SmoothSphere 2)
    (hne : ∀ t : stdSimplex ℝ (Fin 3), t 0 • v₀.1 + t 1 • v₁.1 + t 2 • v₂.1 ≠ 0) :
    sphereTriMap v₀ v₁ v₂ hne (stdSimplex.vertex 0) = v₀ ∧
    sphereTriMap v₀ v₁ v₂ hne (stdSimplex.vertex 1) = v₁ ∧
    sphereTriMap v₀ v₁ v₂ hne (stdSimplex.vertex 2) = v₂ := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
  · change ‖_‖⁻¹ • _ = _; simp [stdSimplex.vertex_coe, norm_eq_of_mem_sphere]

private lemma ortho_comb_ne_zero (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
    (s₁ s₂ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (t : stdSimplex ℝ (Fin 3)) :
    t 0 • rp2VecN.1 + t 1 • (s₁ • EuclideanSpace.single i (1 : ℝ)) +
      t 2 • (s₂ • EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
  intro h
  have h2 : t 0 = 0 := by
    simpa [rp2VecN, sphereAxis, hi.symm, hj.symm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have h1 : t 1 * s₁ = 0 := by
    simpa [rp2VecN, sphereAxis, hi, hij] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
  have h0 : t 2 * s₂ = 0 := by
    simpa [rp2VecN, sphereAxis, hj, hij.symm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
  have ht1 : t 1 = 0 := (mul_eq_zero.mp h1).resolve_right hs₁
  have ht2 : t 2 = 0 := (mul_eq_zero.mp h0).resolve_right hs₂
  have hsum : t 0 + t 1 + t 2 = 1 := by
    rw [← Fin.sum_univ_three]; exact stdSimplex.sum_eq_one t
  linarith

/-- The 4 spherical quadrant lifts `Δ² → S²` triangulating the upper hemisphere `z ≥ 0`. -/
def rp2TriLift1 : C(stdSimplex ℝ (Fin 3), SmoothSphere 2) :=
  sphereTriMap rp2VecN rp2VecE rp2VecS fun t => by
    simpa [rp2VecE, rp2VecS, sphereAxis] using
      ortho_comb_ne_zero 0 1 (by decide) (by decide) (by decide) 1 1 one_ne_zero one_ne_zero t

def rp2TriLift2 : C(stdSimplex ℝ (Fin 3), SmoothSphere 2) :=
  sphereTriMap rp2VecN rp2VecS (-rp2VecE) fun t => by
    simpa [rp2VecE, rp2VecS, sphereAxis] using
      ortho_comb_ne_zero 1 0 (by decide) (by decide) (by decide) 1 (-1) one_ne_zero (by norm_num) t

def rp2TriLift3 : C(stdSimplex ℝ (Fin 3), SmoothSphere 2) :=
  sphereTriMap rp2VecN (-rp2VecE) (-rp2VecS) fun t => by
    simpa [rp2VecE, rp2VecS, sphereAxis] using
      ortho_comb_ne_zero 0 1 (by decide) (by decide) (by decide) (-1) (-1) (by norm_num) (by norm_num) t

def rp2TriLift4 : C(stdSimplex ℝ (Fin 3), SmoothSphere 2) :=
  sphereTriMap rp2VecN (-rp2VecS) rp2VecE fun t => by
    simpa [rp2VecE, rp2VecS, sphereAxis] using
      ortho_comb_ne_zero 1 0 (by decide) (by decide) (by decide) (-1) 1 (by norm_num) one_ne_zero t

private def rpProjMap : C(SmoothSphere 2, RealProjManifold 2) :=
  ⟨rpProj 2, continuous_rpProj 2⟩

/-- The 4 singular 2-simplices on `ℝℙ²` obtained by projecting `rp2TriLift1..4`. -/
def rp2Tri1 : (TopCat.toSSet.obj rp2Top) _⦋2⦌ := mkRP2Simplex (rpProjMap.comp rp2TriLift1)
def rp2Tri2 : (TopCat.toSSet.obj rp2Top) _⦋2⦌ := mkRP2Simplex (rpProjMap.comp rp2TriLift2)
def rp2Tri3 : (TopCat.toSSet.obj rp2Top) _⦋2⦌ := mkRP2Simplex (rpProjMap.comp rp2TriLift3)
def rp2Tri4 : (TopCat.toSSet.obj rp2Top) _⦋2⦌ := mkRP2Simplex (rpProjMap.comp rp2TriLift4)

private lemma map_δ_eval (k j : Fin 3) (s : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map (SimplexCategory.δ (n := 1) k) s j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) k i = j), s i := by
  rw [congrFun (stdSimplex.map_coe (S := ℝ) (SimplexCategory.δ (n := 1) k) s) j,
    FunOnFinite.linearMap_apply_apply]

private lemma map_δ_coords (s : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (SimplexCategory.δ (n := 1) 0) s 0 = 0 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 0) s 1 = s 0 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 0) s 2 = s 1) ∧
    (stdSimplex.map (SimplexCategory.δ (n := 1) 1) s 0 = s 0 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 1) s 1 = 0 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 1) s 2 = s 1) ∧
    (stdSimplex.map (SimplexCategory.δ (n := 1) 2) s 0 = s 0 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 2) s 1 = s 1 ∧
     stdSimplex.map (SimplexCategory.δ (n := 1) 2) s 2 = 0) := by
  have hfilt :
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 0 i = 0) = ∅ ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 0 i = 1) = {0} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 0 i = 2) = {1} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 1 i = 0) = {0} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 1 i = 1) = ∅ ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 1 i = 2) = {1} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 2 i = 0) = {0} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 2 i = 1) = {1} ∧
      Finset.univ.filter (fun i : Fin 2 => SimplexCategory.δ (n := 1) 2 i = 2) = ∅ := by decide
  simp [map_δ_eval, hfilt]

private lemma rp2Tri_face_eq_of_vec {k₁ k₂ : Fin 3}
    {v₀ v₁ v₂ w₀ w₁ w₂ : SmoothSphere 2} {h₁ h₂}
    (hvec : ∀ s : stdSimplex ℝ (Fin 2),
      let t₁ := stdSimplex.map (SimplexCategory.δ (n := 1) k₁) s
      let t₂ := stdSimplex.map (SimplexCategory.δ (n := 1) k₂) s
      (t₁ 0 • v₀.1 + t₁ 1 • v₁.1 + t₁ 2 • v₂.1 = t₂ 0 • w₀.1 + t₂ 1 • w₁.1 + t₂ 2 • w₂.1) ∨
      (t₁ 0 • v₀.1 + t₁ 1 • v₁.1 + t₁ 2 • v₂.1 = -(t₂ 0 • w₀.1 + t₂ 1 • w₁.1 + t₂ 2 • w₂.1))) :
    (TopCat.toSSet.obj rp2Top).δ k₁ (mkRP2Simplex (rpProjMap.comp (sphereTriMap v₀ v₁ v₂ h₁))) =
    (TopCat.toSSet.obj rp2Top).δ k₂ (mkRP2Simplex (rpProjMap.comp (sphereTriMap w₀ w₁ w₂ h₂))) := by
  apply mkRP2Simplex_eq_of_apply; intro s
  rw [toSSetObjEquiv_δ, toSSetObjEquiv_δ, toSSetObjEquiv_mkRP2Simplex, toSSetObjEquiv_mkRP2Simplex]
  change rpProj 2 (sphereTriMap v₀ v₁ v₂ h₁ _) = rpProj 2 (sphereTriMap w₀ w₁ w₂ h₂ _)
  rcases hvec s with heq | hneg
  · congr 1; apply Subtype.ext; change ‖_‖⁻¹ • _ = ‖_‖⁻¹ • _; rw [heq]
  · rw [← rpProj_neg]; congr 1; apply Subtype.ext
    change -(‖_‖⁻¹ • _) = ‖_‖⁻¹ • _; rw [hneg, norm_neg, smul_neg, neg_neg]

private lemma rp2Tri_face_pairs :
    (TopCat.toSSet.obj rp2Top).δ 2 rp2Tri1 = (TopCat.toSSet.obj rp2Top).δ 1 rp2Tri4 ∧
    (TopCat.toSSet.obj rp2Top).δ 1 rp2Tri1 = (TopCat.toSSet.obj rp2Top).δ 2 rp2Tri2 ∧
    (TopCat.toSSet.obj rp2Top).δ 1 rp2Tri2 = (TopCat.toSSet.obj rp2Top).δ 2 rp2Tri3 ∧
    (TopCat.toSSet.obj rp2Top).δ 1 rp2Tri3 = (TopCat.toSSet.obj rp2Top).δ 2 rp2Tri4 ∧
    (TopCat.toSSet.obj rp2Top).δ 0 rp2Tri1 = (TopCat.toSSet.obj rp2Top).δ 0 rp2Tri3 ∧
    (TopCat.toSSet.obj rp2Top).δ 0 rp2Tri2 = (TopCat.toSSet.obj rp2Top).δ 0 rp2Tri4 := by
  refine ⟨rp2Tri_face_eq_of_vec fun s => ?_, rp2Tri_face_eq_of_vec fun s => ?_,
    rp2Tri_face_eq_of_vec fun s => ?_, rp2Tri_face_eq_of_vec fun s => ?_,
    rp2Tri_face_eq_of_vec fun s => ?_, rp2Tri_face_eq_of_vec fun s => ?_⟩
  · rcases map_δ_coords s with ⟨_, ⟨b0, b1, b2⟩, ⟨a0, a1, a2⟩⟩
    left; simp [a0, a1, a2, b0, b1, b2]
  · rcases map_δ_coords s with ⟨_, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
    left; simp [a0, a1, a2, b0, b1, b2]
  · rcases map_δ_coords s with ⟨_, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
    left; simp [a0, a1, a2, b0, b1, b2]
  · rcases map_δ_coords s with ⟨_, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
    left; simp [a0, a1, a2, b0, b1, b2]
  · rcases map_δ_coords s with ⟨⟨a0, a1, a2⟩, _, _⟩
    right; simp only [a0, a1, a2, zero_smul, zero_add]; change _ = -(s 0 • (-rp2VecE.1) + s 1 • (-rp2VecS.1))
    simp only [smul_neg, neg_add_rev, neg_neg]; abel
  · rcases map_δ_coords s with ⟨⟨a0, a1, a2⟩, _, _⟩
    right; simp only [a0, a1, a2, zero_smul, zero_add]
    change s 0 • rp2VecS.1 + s 1 • (-rp2VecE.1) = -(s 0 • (-rp2VecS.1) + s 1 • rp2VecE.1)
    simp only [smul_neg, neg_add_rev, neg_neg]; abel

/-! ### 5. Mod-2 fundamental 2-cycle and Kronecker evaluation -/

/-- Basis chain element corresponding to a singular `n`-simplex of `ℝℙ²`. -/
def rp2BasisSimplex {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n⦌) :
    ((singularChainComplex (ZMod 2)).obj rp2Top).X n :=
  ((TopCat.toSSet.obj rp2Top).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) σ) (1 : ZMod 2)

lemma rp2ChainD_basis {n : ℕ} (σ : (TopCat.toSSet.obj rp2Top) _⦋n + 1⦌) :
    ((singularChainComplex (ZMod 2)).obj rp2Top).d (n + 1) n (rp2BasisSimplex σ) =
      ∑ i : Fin (n + 2), rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ i σ) := by
  change ((TopCat.toSSet.obj rp2Top).ιChainComplex (R := ModuleCat.of (ZMod 2) (ZMod 2)) σ ≫
    ((TopCat.toSSet.obj rp2Top).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n)
      (1 : ZMod 2) = _
  rw [SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_pow, Int.cast_neg, Int.cast_one,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_smul]; rfl

/-- Explicit 4-triangle mod-2 fundamental singular 2-cycle `[ℝℙ²]`. -/
def rp2FundamentalCycle : ((singularChainComplex (ZMod 2)).obj rp2Top).X 2 :=
  rp2BasisSimplex rp2Tri1 + rp2BasisSimplex rp2Tri2 +
    rp2BasisSimplex rp2Tri3 + rp2BasisSimplex rp2Tri4

private lemma add_self_eq_zero_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

/-- `rp2FundamentalCycle` is a genuine mod-2 singular 2-cycle (`∂₂ z = 0`). -/
theorem rp2FundamentalCycle_isCycle :
    ((singularChainComplex (ZMod 2)).obj rp2Top).d 2 1 rp2FundamentalCycle = 0 := by
  unfold rp2FundamentalCycle
  have hd : ∀ σ : (TopCat.toSSet.obj rp2Top) _⦋2⦌,
      ((singularChainComplex (ZMod 2)).obj rp2Top).d 2 1 (rp2BasisSimplex σ) =
        rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 0 σ) +
        rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 1 σ) +
        rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 2 σ) := fun σ => by
    simpa [Fin.sum_univ_three] using rp2ChainD_basis (n := 1) σ
  simp only [map_add, hd]
  rcases rp2Tri_face_pairs with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [h1, h2, h3, h4, h5, h6]
  set e1 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 0 rp2Tri3)
  set e2 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 2 rp2Tri2)
  set e3 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 1 rp2Tri4)
  set e4 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 0 rp2Tri4)
  set e5 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 2 rp2Tri3)
  set e6 := rp2BasisSimplex ((TopCat.toSSet.obj rp2Top).δ 2 rp2Tri4)
  calc ((e1 + e2 + e3) + (e4 + e5 + e2) + (e1 + e6 + e5) + (e4 + e3 + e6))
      = (e1 + e1) + (e2 + e2) + (e3 + e3) + (e4 + e4) + (e5 + e5) + (e6 + e6) := by abel
    _ = 0 := by simp [add_self_eq_zero_zmod2]

/-- Evaluating any mod-2 coboundary `d^n b` on any `(n+1)`-cycle yields `0`. -/
theorem kronecker_coboundary_eq_zero {n : ℕ}
    (b : (mod2SingularCochainComplex.obj (op rp2Top)).X n)
    (z : ((singularChainComplex (ZMod 2)).obj rp2Top).X (n + 1))
    (hz : ((singularChainComplex (ZMod 2)).obj rp2Top).d (n + 1) n z = 0) :
    cochainToHom ((mod2SingularCochainComplex.obj (op rp2Top)).d n (n + 1) b) z = 0 := by
  let h : ((TopCat.toSSet.obj rp2Top).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X n ⟶
      ModuleCat.of (ZMod 2) (ZMod 2) := b
  have hz' : (((TopCat.toSSet.obj rp2Top).chainComplex
      (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n) z = 0 := hz
  change h ((((TopCat.toSSet.obj rp2Top).chainComplex
      (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n) z) = 0
  rw [hz', map_zero]

private def kroneckerOnCocycle :
    cocycleKer rp2Top (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2 where
  toFun z := cochainToHom z.1 rp2FundamentalCycle
  map_add' z₁ z₂ := by
    let h₁ : ((TopCat.toSSet.obj rp2Top).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X 2 ⟶ _ := z₁.1
    let h₂ : ((TopCat.toSSet.obj rp2Top).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X 2 ⟶ _ := z₂.1
    change (h₁ + h₂) rp2FundamentalCycle = h₁ rp2FundamentalCycle + h₂ rp2FundamentalCycle; rfl
  map_smul' r z := by
    let h : ((TopCat.toSSet.obj rp2Top).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X 2 ⟶ _ := z.1
    change (r • h) rp2FundamentalCycle = r • h rp2FundamentalCycle; rfl

private lemma kroneckerOnCocycle_coboundary :
    LinearMap.range (cochainSc rp2Top (ZMod 2) 2).moduleCatToCycles ≤
      LinearMap.ker kroneckerOnCocycle := by
  rintro z ⟨b, rfl⟩
  rw [LinearMap.mem_ker]
  exact kronecker_coboundary_eq_zero b rp2FundamentalCycle rp2FundamentalCycle_isCycle

/-- Kronecker evaluation `⟨-, [ℝℙ²]⟩ : H²(ℝℙ²; ℤ/2) →ₗ[ZMod 2] ZMod 2`. -/
def rp2KroneckerEval : (mod2SingularCohomology 2).obj (op rp2Top) →ₗ[ZMod 2] ZMod 2 :=
  (Submodule.liftQ _ kroneckerOnCocycle kroneckerOnCocycle_coboundary).comp
    (cohomologyQuotEquiv rp2Top (ZMod 2) 2).toLinearMap

lemma rp2KroneckerEval_mk (z : cocycleKer rp2Top (ZMod 2) 2) :
    rp2KroneckerEval (cohomologyMk rp2Top (ZMod 2) 2 z) =
      cochainToHom z.1 rp2FundamentalCycle := by
  simp [rp2KroneckerEval, cohomologyMk, kroneckerOnCocycle]

/-! ### 6. Computation of `⟨x ⌣ x, [ℝℙ²]⟩ = 1` and non-vanishing of `x ⌣ x` -/

theorem rp2CupX_eval_fundamentalCycle :
    cochainToHom (cochainCast (rfl : (1 + 1 : ℕ) = 2)
      (cochainCup rp2MonodromyCochain rp2MonodromyCochain)) rp2FundamentalCycle = 1 := by
  let h : ((singularChainComplex (ZMod 2)).obj rp2Top).X 2 ⟶ ModuleCat.of (ZMod 2) (ZMod 2) :=
    cochainCast (rfl : (1 + 1 : ℕ) = 2) (cochainCup rp2MonodromyCochain rp2MonodromyCochain)
  change h (rp2BasisSimplex rp2Tri1 + rp2BasisSimplex rp2Tri2 +
    rp2BasisSimplex rp2Tri3 + rp2BasisSimplex rp2Tri4) = 1
  rw [map_add, map_add, map_add]
  let f := cochainEquiv rp2Top (ZMod 2) (1 + 1) (cochainCup rp2MonodromyCochain rp2MonodromyCochain)
  change f rp2Tri1 + f rp2Tri2 + f rp2Tri3 + f rp2Tri4 = 1
  simp only [f]
  rw [rp2CupCochain_eval_of_lift rp2Tri1 rp2TriLift1 (fun _ => rfl),
      rp2CupCochain_eval_of_lift rp2Tri2 rp2TriLift2 (fun _ => rfl),
      rp2CupCochain_eval_of_lift rp2Tri3 rp2TriLift3 (fun _ => rfl),
      rp2CupCochain_eval_of_lift rp2Tri4 rp2TriLift4 (fun _ => rfl)]
  simp only [rp2TriLift1, rp2TriLift2, rp2TriLift3, rp2TriLift4,
    (sphereTriMap_vertex _ _ _ _).1, (sphereTriMap_vertex _ _ _ _).2.1,
    (sphereTriMap_vertex _ _ _ _).2.2,
    rp2Sign_vecN, rp2Sign_vecE, rp2Sign_vecS, rp2Sign_neg_vecE, rp2Sign_neg_vecS]
  decide

private lemma cohomologyCast_cohomologyMk_two (z : cocycleKer rp2Top (ZMod 2) (1 + 1)) :
    cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2)
      (cohomologyMk rp2Top (ZMod 2) (1 + 1) z) =
      cohomologyMk rp2Top (ZMod 2) 2 ⟨cochainCast rfl z.1, z.2⟩ :=
  rfl

/-- The Kronecker pairing of `x ⌣ x` with the fundamental 2-cycle `[ℝℙ²]` equals `1 ∈ ZMod 2`. -/
theorem rp2KroneckerEval_cup_self :
    rp2KroneckerEval (cohomologyCast rp2Top (ZMod 2) (rfl : (1 + 1 : ℕ) = 2)
      (cup rp2ClassX rp2ClassX)) = 1 := by
  have hcup : cup rp2ClassX rp2ClassX =
      cohomologyMk rp2Top (ZMod 2) (1 + 1)
        ⟨cochainCup rp2MonodromyCochain rp2MonodromyCochain, by
          rw [LinearMap.mem_ker]
          change (mod2SingularCochainComplex.obj (op rp2Top)).d (1 + 1) (1 + 1 + 1)
            (cochainCup rp2MonodromyCochain rp2MonodromyCochain) = 0
          rw [d_cochainCup_mod2,
            show (mod2SingularCochainComplex.obj (op rp2Top)).d 1 2 rp2MonodromyCochain = 0 from
              rp2MonodromyCochain_isCocycle]
          simp⟩ :=
    cup_cohomologyMk ⟨rp2MonodromyCochain, rp2MonodromyCochain_isCocycle⟩
      ⟨rp2MonodromyCochain, rp2MonodromyCochain_isCocycle⟩
  rw [hcup, cohomologyCast_cohomologyMk_two, rp2KroneckerEval_mk]
  exact rp2CupX_eval_fundamentalCycle

/-- The cup square `x ⌣ x` is nonzero in `H²(ℝℙ²; ℤ/2)`. -/
theorem rp2ClassX_cup_self_ne_zero :
    cup rp2ClassX rp2ClassX ≠ 0 := by
  intro h
  have h1 := rp2KroneckerEval_cup_self
  rw [h, map_zero, map_zero] at h1
  exact zero_ne_one h1

/-- The monodromy class `x` is nonzero in `H¹(ℝℙ²; ℤ/2)`. -/
theorem rp2ClassX_ne_zero :
    rp2ClassX ≠ 0 := by
  intro h
  apply rp2ClassX_cup_self_ne_zero
  rw [h]
  change (cupBilin rp2Top (ZMod 2) (0 : (mod2SingularCohomology 1).obj (op rp2Top))) 0 = 0
  simp

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
