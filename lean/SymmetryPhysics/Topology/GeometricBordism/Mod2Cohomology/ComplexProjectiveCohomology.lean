/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.TautComplexLine
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothComplexProj

/-!
# Integral Cohomology of Complex Projective Spaces: Charts, Hyperplane Class, and Relative Lifts

This module provides:
1. `complexProjSpaceHomeomorphManifold (n : ℕ) : ComplexProjSpace (n + 1) ≃ₜ ComplexProjManifold n`,
   identifying `(ℂ^{n+1} \ {0}) / ℂˣ` with the smooth manifold `S^{2n+1} / U(1)`.
2. Degree-2 cup powers `intCupPow2 t k ∈ H^{2k}(X; ℤ)`, the canonical hyperplane class
   `cpHyperplaneClass n ∈ H^2(ℂℙ^n; ℤ)`, and its restriction `cpIncl_hyperplaneClass` along the
   linear embedding `ℂℙ^n ↪ ℂℙ^{n+1}`.
3. Explicit global sections `cpHyperSection n j : ℂℙ^{n+1} → 𝒪(-1)` vanishing on `{z_{j+1} = 0}`,
   producing relative lifts `cpRelHyperplane n j ∈ H^2(ℂℙ^{n+1}, W_j; ℤ)` whose absolute image
   is `cpHyperplaneClass (n + 1)` and whose restriction on the affine chart `U_0 ≃ ℂ^{n+1}` equals
   `pr_j^* (intComplexStdThomClass 1)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Homeomorphism `ComplexProjSpace (n + 1) ≃ₜ ComplexProjManifold n` -/

/-- Homeomorphism identifying `(ℂ^{n+1} \ {0}) / ℂˣ` with the smooth manifold `S^{2n+1} / U(1)`. -/
def complexProjSpaceHomeomorphManifold (n : ℕ) :
    ComplexProjSpace (n + 1) ≃ₜ ComplexProjManifold n := by
  let e : (Fin (n + 1) → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toContinuousLinearEquiv.symm
  have hnorm_pos : ∀ v : {v : Fin (n + 1) → ℂ // v ≠ 0}, 0 < ‖e v.1‖ := fun v =>
    norm_pos_iff.mpr (e.map_ne_zero_iff.mpr v.2)
  let toSph : {v : Fin (n + 1) → ℂ // v ≠ 0} → ComplexSphere n := fun v =>
    ⟨((‖e v.1‖⁻¹ : ℝ) : ℂ) • e v.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (ne_of_gt (hnorm_pos v))]⟩
  have htoSph_cont : Continuous toSph := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp ((continuous_norm.comp (e.continuous.comp continuous_subtype_val)).inv₀
      (fun v => ne_of_gt (hnorm_pos v)))).smul (e.continuous.comp continuous_subtype_val)) _
  let toFun : ComplexProjSpace (n + 1) → ComplexProjManifold n :=
    Quotient.lift (fun v => cpProj n (toSph v)) fun v w ⟨c, hc⟩ => by
      refine Quotient.sound ⟨mkCircle ((c : ℂ) / (‖(c : ℂ)‖ : ℂ)) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr c.ne_zero)]), ?_⟩
      have hew : e w.1 = (c : ℂ) • e v.1 := by rw [← hc, Units.smul_def, map_smul]
      have hnw : ‖e w.1‖ = ‖(c : ℂ)‖ * ‖e v.1‖ := by rw [hew, norm_smul]
      change ((c : ℂ) / (‖(c : ℂ)‖ : ℂ)) • (((‖e v.1‖⁻¹ : ℝ) : ℂ) • e v.1) = (((‖e w.1‖⁻¹ : ℝ) : ℂ) • e w.1)
      rw [hnw, hew, smul_smul, smul_smul]; congr 1
      push_cast; field_simp [norm_ne_zero_iff.mpr c.ne_zero, ne_of_gt (hnorm_pos v)]
  have hsph_nz : ∀ z : ComplexSphere n, (e.symm z.1) ≠ 0 := fun z h0 => by
    have hz0 : z.1 = 0 := e.symm.map_eq_zero_iff.mp h0
    have h1 := norm_eq_of_mem_sphere z; rw [hz0, norm_zero] at h1; exact zero_ne_one h1
  let invFun : ComplexProjManifold n → ComplexProjSpace (n + 1) :=
    Quotient.lift (fun z => complexProjMk (e.symm z.1) (hsph_nz z)) fun z w ⟨u, hu⟩ => by
      refine Quotient.sound ⟨Units.mk0 (u : ℂ) (Circle.coe_ne_zero u), ?_⟩
      change (u : ℂ) • e.symm z.1 = e.symm w.1; rw [← hu, map_smul]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => Quotient.inductionOn' x fun v => by
        refine Quotient.sound ⟨Units.mk0 (‖e v.1‖ : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos v))), ?_⟩
        change (‖e v.1‖ : ℂ) • e.symm (((‖e v.1‖⁻¹ : ℝ) : ℂ) • e v.1) = v.1
        rw [map_smul, e.symm_apply_apply, smul_smul]
        have hmul : (‖e v.1‖ : ℂ) * ((‖e v.1‖⁻¹ : ℝ) : ℂ) = 1 := by
          norm_cast; exact mul_inv_cancel₀ (ne_of_gt (hnorm_pos v))
        rw [hmul, one_smul]
      right_inv := fun y => Quotient.inductionOn' y fun z => by
        refine Quotient.sound ⟨1, ?_⟩
        change (1 : ℂ) • (((‖e (e.symm z.1)‖⁻¹ : ℝ) : ℂ) • e (e.symm z.1)) = z.1
        rw [one_smul, e.apply_symm_apply, norm_eq_of_mem_sphere z]; simp
      continuous_toFun := ((continuous_cpProj n).comp htoSph_cont).quotient_lift _
      continuous_invFun := (continuous_quotient_mk'.comp ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _)).quotient_lift _ }

/-! ### 2. Degree-2 Cup Powers, Hyperplane Class on `ℂℙ^n`, and Linear Inclusion -/

/-- `k`-th cup power `t^k ∈ H^{2k}(X; ℤ)` of a degree-2 integral cohomology class `t ∈ H^2(X; ℤ)`. -/
def intCupPow2 {X : Type} [TopologicalSpace X] (t : IntTopCohomology X 2) :
    (k : ℕ) → IntTopCohomology X (2 * k) := fun k =>
  match k with
  | 0 => intCohomologyOne (topSSet X)
  | k + 1 => intCohomologyCast (topSSet X) (by omega : 2 * k + 2 = 2 * (k + 1))
      (intCup (topSSet X) (intCupPow2 t k) t)

lemma intTopCohomologyMap_intCup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {p q : ℕ} (a : IntTopCohomology Y p) (b : IntTopCohomology Y q) :
    intTopCohomologyMap f (p + q) (intCup (topSSet Y) a b) =
      intCup (topSSet X) (intTopCohomologyMap f p a) (intTopCohomologyMap f q b) :=
  Quotient.inductionOn₂' a b fun α β => by
    change intTopCohomologyMap f _ (intCup (topSSet Y) (intCohomologyMk _ _ α) (intCohomologyMk _ _ β)) = _
    rw [intCup_mk]
    exact (intCup_mk (topSSet X) ⟨intCochainMap (topSSetMap f) _ α.1, _⟩
      ⟨intCochainMap (topSSetMap f) _ β.1, _⟩).symm

lemma intTopCohomologyMap_intCupPow2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (t : IntTopCohomology Y 2) (k : ℕ) :
    intTopCohomologyMap f (2 * k) (intCupPow2 t k) = intCupPow2 (intTopCohomologyMap f 2 t) k := by
  induction k with
  | zero => exact Quotient.inductionOn' (intCohomologyOne (topSSet Y)) fun _ => rfl
  | succ k ih =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : IntTopCohomology Y a),
        intTopCohomologyMap f b (intCohomologyCast (topSSet Y) h z) =
          intCohomologyCast (topSSet X) h (intTopCohomologyMap f a z) := fun h z => by subst h; rfl
    change intTopCohomologyMap f (2 * (k + 1))
      (intCohomologyCast (topSSet Y) _ (intCup (topSSet Y) (intCupPow2 t k) t)) = _
    rw [hcast, intTopCohomologyMap_intCup, ih]; rfl

/-- Trivial rank-`r` complex bundle over `PUnit` whose projective bundle is homeomorphic to `ℂℙ^{r-1}`. -/
abbrev cpTrivBundle (r : ℕ) : PUnit.{1} → Type := Bundle.Trivial PUnit.{1} (Fin r → ℂ)

local instance instCompactCpTriv (r : ℕ) : CompactSpace (ComplexProjBundle (Fin r → ℂ) (cpTrivBundle r)) :=
  compactSpace_complexProjBundle (E := cpTrivBundle r) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ))
local instance instFiberCpTriv (r : ℕ) : FiberBundle ℂ (TautLineBundle (Fin r → ℂ) (cpTrivBundle r)) :=
  instFiberBundleTautLine (cpTrivBundle r) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ))
local instance instVBComplexCpTriv (r : ℕ) : VectorBundle ℂ ℂ (TautLineBundle (Fin r → ℂ) (cpTrivBundle r)) :=
  instVectorBundleComplexTautLine (cpTrivBundle r) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ))
local instance instVBRealCpTriv (r : ℕ) : VectorBundle ℝ ℂ (TautLineBundle (Fin r → ℂ) (cpTrivBundle r)) :=
  instVectorBundleRealTautLine (cpTrivBundle r) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ))

/-- Homeomorphism `ComplexProjSpace r ≃ₜ ComplexProjBundle (Fin r → ℂ) (cpTrivBundle r)`. -/
def cpSpaceHomeoBundle (r : ℕ) : ComplexProjSpace r ≃ₜ ComplexProjBundle (Fin r → ℂ) (cpTrivBundle r) where
  toFun := Quotient.lift (fun v => projBundleMk (Bundle.TotalSpace.mk' (Fin r → ℂ) PUnit.unit v.1) v.2)
    fun _ _ ⟨c, hc⟩ => Quotient.sound ⟨c, Bundle.TotalSpace.ext rfl (heq_of_eq hc)⟩
  invFun := Quotient.lift (fun p => complexProjMk p.1.2 p.2) fun ⟨⟨⟨⟩, _⟩, _⟩ ⟨⟨⟨⟩, _⟩, _⟩ ⟨c, hc⟩ =>
    Quotient.sound ⟨c, eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2⟩
  left_inv x := Quotient.inductionOn' x fun _ => rfl
  right_inv y := Quotient.inductionOn' y fun ⟨⟨⟨⟩, _⟩, _⟩ => rfl
  continuous_toFun :=
    (continuous_quotient_mk'.comp (((FiberBundle.continuous_totalSpaceMk (Fin r → ℂ) (cpTrivBundle r) PUnit.unit).comp
      continuous_subtype_val).subtype_mk _)).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (((continuous_snd.comp_continuousOn
      (trivializationAt (Fin r → ℂ) (cpTrivBundle r) PUnit.unit).continuousOn_toFun).comp_continuous
      continuous_subtype_val (fun _ => trivial)).subtype_mk _)).quotient_lift _

/-- The canonical hyperplane class `t ∈ H^2(ℂℙ^n; ℤ)` pulled back from `𝒪(-1) → ℙ(ℂ^{n+1})`. -/
def cpHyperplaneClass (n : ℕ) : IntTopCohomology (ComplexProjSpace (n + 1)) 2 :=
  intTopCohomologyMap ⟨cpSpaceHomeoBundle (n + 1), (cpSpaceHomeoBundle (n + 1)).continuous⟩ 2
    (projBundleClass (cpTrivBundle (n + 1)) (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ)))

/-- Standard linear embedding `ι : ℂℙ^n ↪ ℂℙ^{n+1}`, `[v] ↦ [0 : v]`. -/
def cpIncl (n : ℕ) : C(ComplexProjSpace (n + 1), ComplexProjSpace (n + 2)) :=
  ⟨Quotient.lift (fun v => complexProjMk (Fin.cons 0 v.1) (fun h0 => v.2 (funext fun j => by
      have := congrFun h0 j.succ; simpa using this)))
    fun v w ⟨c, hc⟩ => Quotient.sound ⟨c, by
      ext i; refine Fin.cases (by simp) (fun j => ?_) i
      change (c : ℂ) * v.1 j = w.1 j; exact congrFun hc j⟩,
    (continuous_quotient_mk'.comp ((continuous_pi fun i => Fin.cases continuous_const
      (fun j => (continuous_apply j).comp continuous_subtype_val) i).subtype_mk _)).quotient_lift _⟩

/-- The linear embedding `ℂℙ^n ↪ ℂℙ^{n+1}` pulls back the hyperplane class to the hyperplane class. -/
theorem cpIncl_hyperplaneClass (n : ℕ) :
    intTopCohomologyMap (cpIncl n) 2 (cpHyperplaneClass (n + 1)) = cpHyperplaneClass n := by
  let fB : C(ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)),
      ComplexProjBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))) :=
    ⟨fun x => cpSpaceHomeoBundle (n + 2) (cpIncl n ((cpSpaceHomeoBundle (n + 1)).symm x)),
      (cpSpaceHomeoBundle (n + 2)).continuous.comp ((cpIncl n).continuous.comp (cpSpaceHomeoBundle (n + 1)).symm.continuous)⟩
  have hcons_mem : ∀ (ℓ : ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))
      (v : TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) ℓ),
      (Fin.cons (0 : ℂ) (v.1 : Fin (n + 1) → ℂ) : cpTrivBundle (n + 2) (projBundleProj _ _ (fB ℓ))) ∈
        tautLineSubmodule (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) (fB ℓ) := by
    intro ℓ v; rcases v.2 with ⟨⟨⟨⟨⟩, u⟩, hu⟩, c, hq, hcu⟩
    let u' : Fin (n + 1) → ℂ := u
    have hv : c • u' = (v.1 : Fin (n + 1) → ℂ) := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hcu).2
    have hnz : (Fin.cons (0 : ℂ) u' : Fin (n + 2) → ℂ) ≠ 0 :=
      fun h0 => hu (funext fun j => by simpa using congrFun h0 j.succ)
    refine ⟨⟨Bundle.TotalSpace.mk' (Fin (n + 2) → ℂ) PUnit.unit (Fin.cons (0 : ℂ) u'), hnz⟩, c, ?_, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    · change projBundleMk _ hnz = fB ℓ; rw [← hq]; rfl
    · ext i; refine Fin.cases (by simp) (fun j => ?_) i; change c * u' j = (v.1 : Fin (n + 1) → ℂ) j; exact congrFun hv j
  let ψLM : ∀ ℓ, TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) ℓ →ₗ[ℂ]
      TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) (fB ℓ) := fun ℓ =>
    { toFun := fun v => ⟨Fin.cons (α := fun _ => ℂ) 0 v.1, hcons_mem ℓ v⟩
      map_add' := fun u v => Subtype.ext (funext fun i => by
        change Fin.cons (α := fun _ => ℂ) 0 (u.1 + v.1) i = Fin.cons (α := fun _ => ℂ) 0 u.1 i + Fin.cons (α := fun _ => ℂ) 0 v.1 i
        exact Fin.cases (by simp) (fun _ => rfl) i)
      map_smul' := fun c u => Subtype.ext (funext fun i => by
        change Fin.cons (α := fun _ => ℂ) 0 (c • u.1) i = c • Fin.cons (α := fun _ => ℂ) 0 u.1 i
        exact Fin.cases (by simp) (fun _ => rfl) i) }
  let ψ : ∀ ℓ, TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) ℓ ≃ₗ[ℂ]
      TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) (fB ℓ) := fun ℓ =>
    LinearEquiv.ofBijective (ψLM ℓ)
      ⟨fun u v huv => Subtype.ext (funext fun j => by
          have h := congrFun (congrArg Subtype.val huv) j.succ
          change (Fin.cons (α := fun _ => ℂ) 0 u.1) j.succ = (Fin.cons (α := fun _ => ℂ) 0 v.1) j.succ at h
          simpa using h),
       fun w => by
         rcases w.2 with ⟨p, c, hp, hcw⟩; set q := ℓ.out
         let qv : Fin (n + 1) → ℂ := q.1.2
         have hqnz : (Fin.cons (0 : ℂ) qv : Fin (n + 2) → ℂ) ≠ 0 :=
           fun h0 => q.2 (funext fun j => by simpa using congrFun h0 j.succ)
         have hfq : projBundleMk (Bundle.TotalSpace.mk' (Fin (n + 2) → ℂ) PUnit.unit (Fin.cons (0 : ℂ) qv)) hqnz = fB ℓ := by
           rw [← Quotient.out_eq ℓ]; rfl
         rcases Quotient.exact (hp.trans hfq.symm) with ⟨a, ha⟩
         have ha' : (a : ℂ) • (p.1.2 : Fin (n + 2) → ℂ) = Fin.cons (0 : ℂ) qv := eq_of_heq (Bundle.TotalSpace.ext_iff.mp ha).2
         have hw' : c • (p.1.2 : Fin (n + 2) → ℂ) = (w.1 : Fin (n + 2) → ℂ) := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hcw).2
         refine ⟨⟨(c * (a : ℂ)⁻¹) • qv, ⟨q, c * (a : ℂ)⁻¹, Quotient.out_eq ℓ, Bundle.TotalSpace.ext rfl HEq.rfl⟩⟩,
           Subtype.ext (funext fun i => ?_)⟩
         refine Fin.cases ?_ (fun j => ?_) i
         · have h0 := congrFun ha' (0 : Fin (n + 2)); simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h0
           rw [← hw']; change (Fin.cons (α := fun _ => ℂ) 0 ((c * (a : ℂ)⁻¹) • qv)) 0 = c * (p.1.2 : Fin (n + 2) → ℂ) 0
           simp [(mul_eq_zero.mp h0).resolve_left a.ne_zero]
         · have hj := congrFun ha' j.succ; simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at hj
           rw [← hw']; change c * (a : ℂ)⁻¹ * qv j = c * (p.1.2 : Fin (n + 2) → ℂ) j.succ; rw [← hj]; field_simp [a.ne_zero]⟩
  let φ : C(Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))),
      Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))) :=
    ⟨fun x => Bundle.TotalSpace.mk' ℂ (fB x.1) (ψ x.1 x.2), by
      rw [IsInducing.continuous_iff (⟨rfl⟩ : IsInducing (tautLineEmbed (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))))]
      have h1 : IsInducing (tautLineEmbed (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) := ⟨rfl⟩
      refine (fB.continuous.comp (continuous_fst.comp h1.continuous)).prodMk
        (continuous_to_totalSpace_c (continuous_const : Continuous fun _ => PUnit.unit) fun _ =>
          ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial, ?_⟩)
      have hv : Continuous (fun x : Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) =>
          (x.2.1 : Fin (n + 1) → ℂ)) :=
        ((continuous_snd.comp_continuousOn (trivializationAt (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) PUnit.unit).continuousOn_toFun).comp_continuous
          (continuous_snd.comp h1.continuous) (fun _ => trivial))
      exact (continuous_pi fun i => Fin.cases continuous_const (fun j => (continuous_apply j).comp hv) i).continuousOn⟩
  have hpull := complexEulerClassGen_pullback
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    fB φ ψ (fun _ _ => rfl)
  unfold cpHyperplaneClass projBundleClass; simp only [map_neg]; congr 1
  have hcomp : ∀ x : ComplexProjSpace (n + 1),
      fB (cpSpaceHomeoBundle (n + 1) x) = cpSpaceHomeoBundle (n + 2) (cpIncl n x) := fun x => by
    change cpSpaceHomeoBundle (n + 2) (cpIncl n ((cpSpaceHomeoBundle (n + 1)).symm (cpSpaceHomeoBundle (n + 1) x))) = _
    rw [(cpSpaceHomeoBundle (n + 1)).symm_apply_apply]
  have h1 : intTopCohomologyMap (cpIncl n) 2 (intTopCohomologyMap ⟨cpSpaceHomeoBundle (n + 2), (cpSpaceHomeoBundle (n + 2)).continuous⟩ 2
      (complexEulerClassGen (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)) =
      intTopCohomologyMap ⟨cpSpaceHomeoBundle (n + 1), (cpSpaceHomeoBundle (n + 1)).continuous⟩ 2
        (intTopCohomologyMap fB 2 (complexEulerClassGen (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))
          (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)) :=
    Quotient.inductionOn' (complexEulerClassGen (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) fun α =>
      congrArg (intCohomologyMk _ 2) (Subtype.ext (funext fun _ => congrArg α.1
        (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => (hcomp _).symm))))
  rw [h1, hpull]

/-! ### 3. Open Coordinate Patches, Global Sections `F_j`, and Relative Hyperplane Lifts -/

/-- Open coordinate patch `W_j = {[z] ∈ ℂℙ^{n+1} | z_{j+1} ≠ 0}`. -/
def cpOpenW (n : ℕ) (j : Fin (n + 1)) : Set (ComplexProjSpace (n + 2)) :=
  {ℓ | ∀ v : {v : Fin (n + 2) → ℂ // v ≠ 0}, Quotient.mk (complexProjSetoid (n + 2)) v = ℓ → v.1 j.succ ≠ 0}

/-- Open complement of `[1 : 0 : … : 0]` in `ℂℙ^{n+1}`, equal to `⋃ j, cpOpenW n j`. -/
def cpOpenV0 (n : ℕ) : Set (ComplexProjSpace (n + 2)) := ⋃ j : Fin (n + 1), cpOpenW n j

/-- Affine chart `U_0 = {[z] ∈ ℂℙ^{n+1} | z_0 ≠ 0}`. -/
def cpOpenU0 (n : ℕ) : Set (ComplexProjSpace (n + 2)) :=
  {ℓ | ∀ v : {v : Fin (n + 2) → ℂ // v ≠ 0}, Quotient.mk (complexProjSetoid (n + 2)) v = ℓ → v.1 0 ≠ 0}

lemma isOpen_cpOpenW (n : ℕ) (j : Fin (n + 1)) : IsOpen (cpOpenW n j) := by
  change IsOpen ((Quotient.mk (complexProjSetoid (n + 2))) ⁻¹' cpOpenW n j)
  have hpre : (Quotient.mk (complexProjSetoid (n + 2))) ⁻¹' cpOpenW n j =
      ({v | v.1 j.succ ≠ 0} : Set {v : Fin (n + 2) → ℂ // v ≠ 0}) := by
    ext v; exact ⟨fun h => h v rfl, fun hv w hw h0 => by
      rcases Quotient.exact hw with ⟨c, hc⟩; have h1 := congrFun hc j.succ; simp [h0] at h1; exact hv h1.symm⟩
  rw [hpre]; exact (isOpen_ne (x := (0 : ℂ))).preimage ((continuous_apply j.succ).comp
    (continuous_subtype_val : Continuous fun v : {v : Fin (n + 2) → ℂ // v ≠ 0} => v.1))

lemma isOpen_cpOpenV0 (n : ℕ) : IsOpen (cpOpenV0 n) := isOpen_iUnion (isOpen_cpOpenW n)

lemma isOpen_cpOpenU0 (n : ℕ) : IsOpen (cpOpenU0 n) := by
  change IsOpen ((Quotient.mk (complexProjSetoid (n + 2))) ⁻¹' cpOpenU0 n)
  have hpre : (Quotient.mk (complexProjSetoid (n + 2))) ⁻¹' cpOpenU0 n =
      ({v | v.1 0 ≠ 0} : Set {v : Fin (n + 2) → ℂ // v ≠ 0}) := by
    ext v; exact ⟨fun h => h v rfl, fun hv w hw h0 => by
      rcases Quotient.exact hw with ⟨c, hc⟩; have h1 := congrFun hc 0; simp [h0] at h1; exact hv h1.symm⟩
  rw [hpre]; exact (isOpen_ne (x := (0 : ℂ))).preimage ((continuous_apply 0).comp
    (continuous_subtype_val : Continuous fun v : {v : Fin (n + 2) → ℂ // v ≠ 0} => v.1))

lemma cpOpenU0_union_V0 (n : ℕ) : cpOpenU0 n ∪ cpOpenV0 n = Set.univ := by
  ext ℓ; simp only [Set.mem_union, Set.mem_univ, iff_true]
  refine Quotient.inductionOn' ℓ fun ⟨v, hv⟩ => ?_
  by_cases h0 : v 0 = 0
  · right
    have hex : ∃ j : Fin (n + 1), v j.succ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext fun i => Fin.cases h0 hall i)
    rcases hex with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, fun w hw => ?_⟩
    rcases Quotient.exact hw with ⟨c, hc⟩
    intro h0'; have h1 := congrFun hc j.succ; simp [h0'] at h1; exact hj h1.symm
  · left; intro w hw; rcases Quotient.exact hw with ⟨c, hc⟩
    intro h0'; have h1 := congrFun hc 0; simp [h0'] at h1; exact h0 h1.symm

/-- Affine chart embedding `ℂ^{n+1} → ℂℙ^{n+1}`, `w ↦ [1 : w]`. -/
def cpAffineChart (n : ℕ) : C(Fin (n + 1) → ℂ, ComplexProjSpace (n + 2)) :=
  ⟨fun w => complexProjMk (Fin.cons (1 : ℂ) w) (fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 (0 : Fin (n + 2)))),
    continuous_quotient_mk'.comp ((continuous_pi fun i => Fin.cases (continuous_const (y := (1 : ℂ)))
      (fun j => continuous_apply j) i).subtype_mk _)⟩

/-- Homeomorphism `(Fin (n + 1) → ℂ) ≃ₜ ↥(cpOpenU0 n)` identifying the affine chart `U_0` with `ℂ^{n+1}`. -/
def cpAffineHomeo (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₜ ↥(cpOpenU0 n) where
  toFun w := ⟨cpAffineChart n w, fun v hv => by
    change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
    rcases Quotient.exact hv with ⟨c, hc⟩
    intro h0; have h1 := congrFun hc 0; simp [h0] at h1⟩
  invFun ℓ := fun j => (ℓ.1.out.1 0)⁻¹ * ℓ.1.out.1 j.succ
  left_inv w := by
    ext j
    have hout : Quotient.mk (complexProjSetoid (n + 2)) (cpAffineChart n w).out =
        Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ := Quotient.out_eq (cpAffineChart n w)
    rcases Quotient.exact hout with ⟨c, hc⟩
    have h0 := congrFun hc 0; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_zero] at h0
    have hj := congrFun hc j.succ; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ] at hj
    change ((cpAffineChart n w).out.1 0)⁻¹ * (cpAffineChart n w).out.1 j.succ = w j
    have hinv : ((cpAffineChart n w).out.1 0)⁻¹ = (c : ℂ) := by
      rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right h0
    rw [hinv, hj]
  right_inv ℓ := by
    apply Subtype.ext
    have h0 : ℓ.1.out.1 0 ≠ 0 := ℓ.2 ℓ.1.out (Quotient.out_eq ℓ.1)
    refine (Quotient.sound (s := complexProjSetoid (n + 2)) ⟨Units.mk0 (ℓ.1.out.1 0) h0, ?_⟩).trans (Quotient.out_eq ℓ.1)
    ext i; refine Fin.cases (by simp) (fun j => ?_) i
    change ℓ.1.out.1 0 * ((ℓ.1.out.1 0)⁻¹ * ℓ.1.out.1 j.succ) = ℓ.1.out.1 j.succ
    rw [mul_inv_cancel_left₀ h0]
  continuous_toFun := (cpAffineChart n).continuous.subtype_mk _
  continuous_invFun := by
    let mkQ : {v : Fin (n + 2) → ℂ // v ≠ 0} → ComplexProjSpace (n + 2) := Quotient.mk (complexProjSetoid (n + 2))
    let f0 : ↥(mkQ ⁻¹' cpOpenU0 n) → ↥(cpOpenU0 n) := fun v => ⟨mkQ v.1, v.2⟩
    have hopen : IsOpenMap f0 := by
      intro W hW; rw [isOpen_induced_iff] at hW ⊢; rcases hW with ⟨V, hV, rfl⟩
      refine ⟨mkQ '' (V ∩ mkQ ⁻¹' cpOpenU0 n),
        isOpenMap_complexProjMk (n + 2) _ (hV.inter ((isOpen_cpOpenU0 n).preimage continuous_quotient_mk')), ?_⟩
      ext ⟨ℓ, hℓ⟩
      exact ⟨fun ⟨v, ⟨hV, hU⟩, heq⟩ => ⟨⟨v, hU⟩, hV, Subtype.ext heq⟩,
        fun ⟨⟨v, hU⟩, hV, heq⟩ => ⟨v, ⟨hV, hU⟩, congrArg Subtype.val heq⟩⟩
    have hsurj : Function.Surjective f0 := fun ⟨ℓ, hℓ⟩ => by
      have hout : mkQ ℓ.out = ℓ := Quotient.out_eq ℓ
      exact ⟨⟨ℓ.out, by change mkQ ℓ.out ∈ cpOpenU0 n; rw [hout]; exact hℓ⟩, Subtype.ext hout⟩
    have hf0_cont : Continuous f0 := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
    rw [(hopen.isQuotientMap hf0_cont hsurj).continuous_iff]
    have hcont : Continuous (fun v : ↥(mkQ ⁻¹' cpOpenU0 n) => fun j : Fin (n + 1) => (v.1.1 0)⁻¹ * v.1.1 j.succ) :=
      continuous_pi fun j =>
        (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          (fun v : ↥(mkQ ⁻¹' cpOpenU0 n) => v.2 v.1 rfl)).mul
          ((continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_subtype_val))
    refine hcont.congr fun ⟨v, hv⟩ => funext fun j => ?_
    have hout := Quotient.out_eq (mkQ v); rcases Quotient.exact hout with ⟨c, hc⟩
    have h0 := congrFun hc 0; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h0
    have hj := congrFun hc j.succ; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hj
    have hv0 : v.1 0 ≠ 0 := hv v rfl
    change (v.1 0)⁻¹ * v.1 j.succ = ((mkQ v).out.1 0)⁻¹ * (mkQ v).out.1 j.succ
    rw [← h0, ← hj]; field_simp [c.ne_zero, hv0]

private def sqNormSum {m : ℕ} (v : Fin m → ℂ) : ℝ := ∑ k : Fin m, ‖v k‖ ^ 2

private lemma sqNormSum_pos {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) : 0 < sqNormSum v := by
  have hex : ∃ k, v k ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  rcases hex with ⟨k, hk⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩

private lemma sqNormSum_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    sqNormSum (c • v) = ‖c‖ ^ 2 * sqNormSum v := by
  unfold sqNormSum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by change ‖c * v k‖ ^ 2 = ‖c‖ ^ 2 * ‖v k‖ ^ 2; rw [norm_mul, mul_pow]

/-- Global continuous section `F_j([v]) = (star (v_{j+1}) / ∑ ‖v_k‖^2) • v` of `𝒪(-1) → ℂℙ^{n+1}`,
nonzero precisely on `cpOpenW n j = {v_{j+1} ≠ 0}`. -/
def cpHyperSection (n : ℕ) (j : Fin (n + 1)) :
    C(ComplexProjSpace (n + 2), Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))) := by
  let coef : {v : Fin (n + 2) → ℂ // v ≠ 0} → ℂ := fun v => star (v.1 j.succ) / (sqNormSum v.1 : ℂ)
  let liftVec : ∀ v : {v : Fin (n + 2) → ℂ // v ≠ 0},
      TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) (cpSpaceHomeoBundle (n + 2) (Quotient.mk _ v)) :=
    fun v => ⟨coef v • v.1, ⟨⟨Bundle.TotalSpace.mk' _ PUnit.unit v.1, v.2⟩, coef v, rfl, Bundle.TotalSpace.ext rfl HEq.rfl⟩⟩
  let raw : {v : Fin (n + 2) → ℂ // v ≠ 0} → Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))) :=
    fun v => Bundle.TotalSpace.mk' ℂ (cpSpaceHomeoBundle (n + 2) (Quotient.mk _ v)) (liftVec v)
  have hwd : ∀ v w : {v : Fin (n + 2) → ℂ // v ≠ 0}, (complexProjSetoid (n + 2)).r v w → raw v = raw w := fun v w ⟨c, hc⟩ => by
    have hq : Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) w := Quotient.sound ⟨c, hc⟩
    refine Bundle.TotalSpace.ext (congrArg (cpSpaceHomeoBundle (n + 2)) hq) ?_
    have hvec : coef v • v.1 = coef w • w.1 := by
      have hsq : (sqNormSum w.1 : ℂ) = (star (c : ℂ) * (c : ℂ)) * (sqNormSum v.1 : ℂ) := by
        rw [← hc, Units.smul_def, sqNormSum_smul, Complex.ofReal_mul, Complex.ofReal_pow, RCLike.star_def, Complex.conj_mul']
      have hpos : (sqNormSum v.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos v.2))
      have hcw : coef w • w.1 = (star (c : ℂ) * star (v.1 j.succ) / ((star (c : ℂ) * (c : ℂ)) * (sqNormSum v.1 : ℂ))) • ((c : ℂ) • v.1) := by
        change (star (w.1 j.succ) / (sqNormSum w.1 : ℂ)) • w.1 = _
        rw [hsq, ← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm (star (v.1 j.succ))]
      rw [hcw, smul_smul]; congr 1
      have hsc : star (c : ℂ) ≠ 0 := star_ne_zero.mpr c.ne_zero
      change star (v.1 j.succ) / (sqNormSum v.1 : ℂ) = _; field_simp [hpos, c.ne_zero, hsc]
    have hsub : ∀ {ℓ₁ ℓ₂ : ComplexProjBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))} (h : ℓ₁ = ℓ₂)
        (a : TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) ℓ₁)
        (b : TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) ℓ₂), a.1 = b.1 → HEq a b := by
      intro _ _ h _ _ hab; subst h; exact heq_of_eq (Subtype.ext hab)
    exact hsub (congrArg (cpSpaceHomeoBundle (n + 2)) hq) _ _ hvec
  have hraw_cont : Continuous raw := by
    rw [IsInducing.continuous_iff (⟨rfl⟩ : IsInducing (tautLineEmbed (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))))]
    refine ((cpSpaceHomeoBundle (n + 2)).continuous.comp continuous_quotient_mk').prodMk
      (continuous_to_totalSpace_c continuous_const fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial, ?_⟩)
    have hsq_cont : Continuous (fun v : {v : Fin (n + 2) → ℂ // v ≠ 0} => (sqNormSum v.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
        (continuous_norm.comp ((continuous_apply k).comp continuous_subtype_val)).pow 2)
    have hcoef_cont : Continuous coef :=
      (continuous_star.comp ((continuous_apply j.succ).comp continuous_subtype_val)).div hsq_cont
        (fun v => Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos v.2)))
    exact (hcoef_cont.smul continuous_subtype_val).continuousOn
  exact ⟨Quotient.lift raw hwd, hraw_cont.quotient_lift _⟩

lemma cpHyperSection_mapsTo (n : ℕ) (j : Fin (n + 1)) :
    Set.MapsTo (cpHyperSection n j) (cpOpenW n j)
      (nonzeroSet ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))) := by
  intro ℓ hℓ; refine Quotient.inductionOn' ℓ (fun v hv => ?_) hℓ
  change (⟨(star (v.1 j.succ) / (sqNormSum v.1 : ℂ)) • v.1, _⟩ :
      TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) _) ≠ 0
  intro h0
  have hvec : (star (v.1 j.succ) / (sqNormSum v.1 : ℂ)) • v.1 = 0 := congrArg Subtype.val h0
  have hne : star (v.1 j.succ) / (sqNormSum v.1 : ℂ) ≠ 0 :=
    div_ne_zero (star_ne_zero.mpr (hv v rfl)) (Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos v.2)))
  exact v.2 ((smul_eq_zero.mp hvec).resolve_left hne)

/-- Relative hyperplane class `t_j = -F_j^* U_ℤ(𝒪(-1)) ∈ H^2(ℂℙ^{n+1}, W_j; ℤ)`. -/
def cpRelHyperplane (n : ℕ) (j : Fin (n + 1)) :
    IntTopRelCohomology (ComplexProjSpace (n + 2)) (cpOpenW n j) 2 :=
  -intTopRelCohomologyMap (cpHyperSection n j) (cpHyperSection_mapsTo n j) 2
    (intThomClassGen (complexBundleOrientation (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))
      (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm))

/-- The absolute image of `cpRelHyperplane n j` equals `cpHyperplaneClass (n + 1)`. -/
theorem intRelToAbs_cpRelHyperplane (n : ℕ) (j : Fin (n + 1)) :
    intRelToAbs (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex (ComplexProjSpace (n + 2)) (cpOpenW n j)) 2
      (cpRelHyperplane n j) = cpHyperplaneClass (n + 1) := by
  unfold cpRelHyperplane cpHyperplaneClass projBundleClass complexEulerClassGen eulerClassGen
  rw [map_neg, map_neg]; congr 1
  let U := intThomClassGen (complexBundleOrientation (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))
    (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
  have hnat : intRelToAbs _ _ 2 (intTopRelCohomologyMap (cpHyperSection n j) (cpHyperSection_mapsTo n j) 2 U) =
      intTopCohomologyMap (cpHyperSection n j) 2 (intRelToAbs _ _ 2 U) := Quotient.inductionOn' U fun _ => rfl
  rw [hnat]
  let z0 : C(ComplexProjSpace (n + 2), Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))) :=
    (zeroSectionMap ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))).comp
      ⟨cpSpaceHomeoBundle (n + 2), (cpSpaceHomeoBundle (n + 2)).continuous⟩
  have hcomp : intTopCohomologyMap ⟨cpSpaceHomeoBundle (n + 2), (cpSpaceHomeoBundle (n + 2)).continuous⟩ 2
      (intTopCohomologyMap (zeroSectionMap ℂ (TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)))) 2
        (intRelToAbs _ _ 2 U)) = intTopCohomologyMap z0 2 (intRelToAbs _ _ 2 U) :=
    Quotient.inductionOn' (intRelToAbs _ _ 2 U) fun _ => rfl
  rw [hcomp]
  let H : ContinuousMap.Homotopy z0 (cpHyperSection n j) :=
    { toFun := fun ⟨s, ℓ⟩ => Bundle.TotalSpace.mk' ℂ ((cpHyperSection n j ℓ).1) ((s : ℝ) • (cpHyperSection n j ℓ).2)
      continuous_toFun := by
        rw [IsInducing.continuous_iff (⟨rfl⟩ : IsInducing (tautLineEmbed (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))))]
        have h1 : IsInducing (tautLineEmbed (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))) := ⟨rfl⟩
        refine ((continuous_fst.comp (h1.continuous.comp (cpHyperSection n j).continuous)).comp continuous_snd).prodMk
          (continuous_to_totalSpace_c (continuous_const : Continuous fun _ : unitInterval × ComplexProjSpace (n + 2) => PUnit.unit)
            fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial, ?_⟩)
        have hv : Continuous (fun ℓ : ComplexProjSpace (n + 2) => (cpHyperSection n j ℓ).2.1) :=
          (continuous_snd.comp_continuousOn (trivializationAt (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) PUnit.unit).continuousOn_toFun).comp_continuous
            (continuous_snd.comp (h1.continuous.comp (cpHyperSection n j).continuous)) (fun _ => trivial)
        exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul (hv.comp continuous_snd)).continuousOn
      map_zero_left := fun ℓ => Quotient.inductionOn' ℓ fun _ => Bundle.TotalSpace.ext rfl (heq_of_eq (zero_smul ℝ _))
      map_one_left := fun _ => Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ _)) }
  exact (congrFun (congrArg DFunLike.coe (intTopCohomologyMap_eq_of_homotopy H 2)) (intRelToAbs _ _ 2 U)).symm

/-- On the affine chart `w ↦ [1 : w]`, `cpRelHyperplane n j` restricts to `pr_j^* U_ℂ^1`. -/
theorem cpAffineChart_cpRelHyperplane (n : ℕ) (j : Fin (n + 1)) :
    intTopRelCohomologyMap (A := ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ))) (B := cpOpenW n j)
      (cpAffineChart n)
      (fun w hw v hv => by
        change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
        rcases Quotient.exact hv with ⟨c, hc⟩
        intro h0; have h := congrFun hc j.succ; simp [h0] at h; exact hw h.symm)
      2 (cpRelHyperplane n j) =
    intTopRelCohomologyMap (A := ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ))) (B := complexNonzero 1)
      ⟨fun w _ => w j, continuous_pi fun _ => continuous_apply j⟩
      (fun _ hw h0 => hw (congrFun h0 0)) 2 (intComplexStdThomClass 1) := by
  unfold cpRelHyperplane; rw [map_neg]
  let E_taut := TautLineBundle (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2))
  let U_taut := intThomClassGen (complexBundleOrientation E_taut (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
  let T0 := tautLineTriv (ContinuousLinearEquiv.refl ℂ (Fin (n + 2) → ℂ))
    (trivializationAt (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)) PUnit.unit) 0
  have hT0_mem : ∀ w : Fin (n + 1) → ℂ, cpSpaceHomeoBundle (n + 2) (cpAffineChart n w) ∈ T0.baseSet := fun w =>
    ⟨trivial, fun q hq => by
      change Quotient.mk (complexProjBundleSetoid _ _) q =
        Quotient.mk (complexProjBundleSetoid _ _) ⟨Bundle.TotalSpace.mk' _ PUnit.unit (Fin.cons (1 : ℂ) w), _⟩ at hq
      rcases Quotient.exact hq with ⟨c, hc⟩
      have h0 : (c : ℂ) * (q.1.2 : Fin (n + 2) → ℂ) (0 : Fin (n + 2)) = 1 := by
        simpa [Units.smul_def] using congrFun (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2) (0 : Fin (n + 2))
      intro hz; have hz' : (q.1.2 : Fin (n + 2) → ℂ) 0 = 0 := hz
      rw [hz', mul_zero] at h0; exact zero_ne_one h0⟩
  let ℓ0 := cpSpaceHomeoBundle (n + 2) (cpAffineChart n 0)
  have hcons_nz : ∀ w : Fin (n + 1) → ℂ, (Fin.cons (1 : ℂ) w : Fin (n + 2) → ℂ) ≠ 0 :=
    fun _ h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin (n + 2)))
  have hcons_cont : Continuous (fun w : Fin (n + 1) → ℂ => Fin.cons (α := fun _ => ℂ) (1 : ℂ) w) :=
    continuous_pi fun i => Fin.cases (continuous_const (y := (1 : ℂ))) (fun a => continuous_apply a) i
  let cMap : C(Fin (n + 1) → ℂ, ℂ) := ⟨fun w => star (w j) / (sqNormSum (Fin.cons (1 : ℂ) w) : ℂ),
    (continuous_star.comp (continuous_apply j)).div
      (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ => (continuous_norm.comp ((continuous_apply k).comp hcons_cont)).pow 2))
      (fun w => Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos (hcons_nz w))))⟩
  let g0 : C(Fin (n + 1) → ℂ, Bundle.TotalSpace ℂ E_taut) :=
    ⟨fun w => T0.invFun (ℓ0, cMap w),
      T0.continuousOn_invFun.comp_continuous (continuous_const.prodMk cMap.continuous) (fun _ => ⟨hT0_mem 0, trivial⟩)⟩
  have hcomp_eq : ∀ w : Fin (n + 1) → ℂ,
      cpHyperSection n j (cpAffineChart n w) = T0.invFun (cpSpaceHomeoBundle (n + 2) (cpAffineChart n w), cMap w) := fun w => by
    have hsrc : cpHyperSection n j (cpAffineChart n w) ∈ T0.source := hT0_mem w
    have hfst : (T0 (cpHyperSection n j (cpAffineChart n w))).1 = cpSpaceHomeoBundle (n + 2) (cpAffineChart n w) := T0.coe_fst hsrc
    have hsnd : (T0 (cpHyperSection n j (cpAffineChart n w))).2 = cMap w := by
      change ((star (w j) / (sqNormSum (Fin.cons (1 : ℂ) w) : ℂ)) • Fin.cons (1 : ℂ) w) 0 = _; simp [cMap]
    rw [← hfst, ← hsnd]; exact (T0.left_inv hsrc).symm
  have hH : ∃ H : ContinuousMap.Homotopy ((cpHyperSection n j).comp (cpAffineChart n)) g0,
      ∀ s w, w ∈ ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) → H (s, w) ∈ nonzeroSet ℂ E_taut := by
    let H : ContinuousMap.Homotopy ((cpHyperSection n j).comp (cpAffineChart n)) g0 :=
      { toFun := fun ⟨s, w⟩ => T0.invFun (cpSpaceHomeoBundle (n + 2) (cpAffineChart n (((1 - (s : ℝ)) : ℂ) • w)), cMap w)
        continuous_toFun := T0.continuousOn_invFun.comp_continuous
          (((cpSpaceHomeoBundle (n + 2)).continuous.comp ((cpAffineChart n).continuous.comp
            ((continuous_const.sub (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).smul continuous_snd))).prodMk
            (cMap.continuous.comp continuous_snd))
          (fun _ => ⟨hT0_mem _, trivial⟩)
        map_zero_left := fun w => by simp [hcomp_eq]
        map_one_left := fun w => by simp [g0, ℓ0] }
    refine ⟨H, fun s w hw h0 => ?_⟩
    have hbase := hT0_mem (((1 - (s : ℝ)) : ℂ) • w)
    have hr := congrArg Prod.snd (T0.right_inv (⟨hbase, trivial⟩ : (_, cMap w) ∈ T0.target))
    have := tautLineTriv_isLinear (ContinuousLinearEquiv.refl ℂ (Fin (n + 2) → ℂ)) (trivializationAt _ (cpTrivBundle (n + 2)) PUnit.unit) 0
    have hproj : (H (s, w)).1 = cpSpaceHomeoBundle (n + 2) (cpAffineChart n (((1 - (s : ℝ)) : ℂ) • w)) := T0.proj_symm_apply' hbase
    have hzero : (T0 (H (s, w))).2 = 0 := by rw [← T0.linearEquivAt_apply (R := ℂ) (H (s, w)).1 (hproj.symm ▸ hbase), h0, map_zero]
    exact div_ne_zero (star_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos (hcons_nz w)))) (hr.symm.trans hzero)
  have hg0_nz : Set.MapsTo g0 ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) (nonzeroSet ℂ E_taut) := fun w hw => by
    rcases hH with ⟨H, hHnz⟩; simpa [H.map_one_left] using hHnz 1 w hw
  have hmap_aff : Set.MapsTo (cpAffineChart n) ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) (cpOpenW n j) := fun w hw v hv => by
    change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
    rcases Quotient.exact hv with ⟨c, hc⟩; intro h0; have h := congrFun hc j.succ; simp [h0] at h; exact hw h.symm
  have hcomp_rel : ∀ U, intTopRelCohomologyMap (cpAffineChart n) hmap_aff 2
      (intTopRelCohomologyMap (cpHyperSection n j) (cpHyperSection_mapsTo n j) 2 U) =
      intTopRelCohomologyMap ((cpHyperSection n j).comp (cpAffineChart n))
        (fun _ hw => cpHyperSection_mapsTo n j (hmap_aff hw)) 2 U := fun U => Quotient.inductionOn' U fun _ => rfl
  have h1 : intTopRelCohomologyMap (cpAffineChart n) hmap_aff 2
      (intTopRelCohomologyMap (cpHyperSection n j) (cpHyperSection_mapsTo n j) 2 U_taut) =
      intTopRelCohomologyMap g0 hg0_nz 2 U_taut :=
    (hcomp_rel U_taut).trans (congrFun (congrArg DFunLike.coe
      (intTopRelCohomologyMap_eq_of_pairHomotopy (f := (cpHyperSection n j).comp (cpAffineChart n)) (g := g0)
        (A := ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ))) (B := nonzeroSet ℂ E_taut) hH 2)) U_taut)
  rw [h1]
  have := tautLineTriv_isLinear (ContinuousLinearEquiv.refl ℂ (Fin (n + 2) → ℂ)) (trivializationAt _ (cpTrivBundle (n + 2)) PUnit.unit) 0
  let g0fib : C(Fin (n + 1) → ℂ, E_taut ℓ0) :=
    ⟨fun w => T0.symm ℓ0 (cMap w), (T0.continuousLinearEquivAt ℂ ℓ0 (hT0_mem 0)).symm.continuous.comp cMap.continuous⟩
  have hg0fib_nz : Set.MapsTo g0fib ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) {v | v ≠ 0} := fun w hw =>
    (T0.linearEquivAt ℂ ℓ0 (hT0_mem 0)).symm.map_ne_zero_iff.mpr
      (div_ne_zero (star_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos (hcons_nz w)))))
  have hfac : intTopRelCohomologyMap g0 hg0_nz 2 U_taut =
      intTopRelCohomologyMap g0fib hg0fib_nz 2 (intFiberRestrict E_taut ℓ0 U_taut) :=
    Quotient.inductionOn' U_taut fun α => congrArg (intRelCohomologyMk _ _ 2) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => (T0.mk_symm (hT0_mem 0) _).symm))))
  rw [hfac, intThomClassGen_fiber, complexBundleOrientation_ori_eq_of_triv (r := 1)
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm T0 ℓ0 (hT0_mem 0)]
  let cMap1 : C(Fin (n + 1) → ℂ, Fin 1 → ℂ) := ⟨fun w _ => cMap w, continuous_pi fun _ => cMap.continuous⟩
  have hcMap1_nz : Set.MapsTo cMap1 ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) (complexNonzero 1) := fun w hw h0 =>
    div_ne_zero (star_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNormSum_pos (hcons_nz w)))) (congrFun h0 0)
  have hcomp2 : ∀ (f : C(E_taut ℓ0, Fin 1 → ℂ)) (hf : Set.MapsTo f {v | v ≠ 0} (complexNonzero 1)),
      (∀ w, f (g0fib w) = cMap1 w) →
      intTopRelCohomologyMap g0fib hg0fib_nz 2 (intTopRelCohomologyMap f hf 2 (intComplexStdThomClass 1)) =
        intTopRelCohomologyMap cMap1 hcMap1_nz 2 (intComplexStdThomClass 1) := fun f hf hfeq =>
    Quotient.inductionOn' (intComplexStdThomClass 1) fun α => congrArg (intRelCohomologyMk _ _ 2) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of (Fin 1 → ℂ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => hfeq _))))
  refine (congrArg Neg.neg (hcomp2 _ _ fun w => funext fun _ =>
    (congrArg (fun x => (T0 x).2) (T0.mk_symm (hT0_mem 0) (cMap w))).trans
      (congrArg Prod.snd (T0.right_inv ⟨hT0_mem 0, trivial⟩)))).trans ?_
  let starMap : C(Fin (n + 1) → ℂ, Fin 1 → ℂ) := ⟨fun w _ => star (w j), continuous_pi fun _ => continuous_star.comp (continuous_apply j)⟩
  have hstar_nz : Set.MapsTo starMap ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) (complexNonzero 1) := fun _ hw h0 =>
    star_ne_zero.mpr hw (congrFun h0 0)
  have hH2 : ∃ H : ContinuousMap.Homotopy cMap1 starMap,
      ∀ s w, w ∈ ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ)) → H (s, w) ∈ complexNonzero 1 := by
    let scale : unitInterval × (Fin (n + 1) → ℂ) → ℝ := fun ⟨s, w⟩ => (1 - (s : ℝ)) * (sqNormSum (Fin.cons (1 : ℂ) w))⁻¹ + (s : ℝ)
    have hscale_pos : ∀ s w, 0 < scale (s, w) := fun ⟨s, hs0, hs1⟩ w => by
      have hp : 0 < (sqNormSum (Fin.cons (1 : ℂ) w))⁻¹ := inv_pos.mpr (sqNormSum_pos (hcons_nz w))
      by_cases hs : s = 0
      · subst hs; simpa [scale] using hp
      · linarith [mul_nonneg (sub_nonneg.mpr hs1) (le_of_lt hp), lt_of_le_of_ne hs0 (Ne.symm hs)]
    have hscale_cont : Continuous scale :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_finsetSum _ fun k _ => (continuous_norm.comp ((continuous_apply k).comp (hcons_cont.comp continuous_snd))).pow 2).inv₀
          (fun p => ne_of_gt (sqNormSum_pos (hcons_nz p.2))))).add (continuous_subtype_val.comp continuous_fst)
    refine ⟨{ toFun := fun p _ => (scale p : ℂ) * star (p.2 j)
              continuous_toFun := continuous_pi fun _ =>
                (Complex.continuous_ofReal.comp hscale_cont).mul (continuous_star.comp ((continuous_apply j).comp continuous_snd))
              map_zero_left := fun w => funext fun _ => by
                change (((1 - (0 : ℝ)) * (sqNormSum (Fin.cons (1 : ℂ) w))⁻¹ + 0 : ℝ) : ℂ) * star (w j) =
                  star (w j) / (sqNormSum (Fin.cons (1 : ℂ) w) : ℂ)
                simp [div_eq_mul_inv, mul_comm]
              map_one_left := fun w => funext fun _ => by change (((1 - (1 : ℝ)) * _ + 1 : ℝ) : ℂ) * star (w j) = star (w j); simp },
      fun s w hw h0 => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hscale_pos s w))) (star_ne_zero.mpr hw) (congrFun h0 0)⟩
  rw [intTopRelCohomologyMap_eq_of_pairHomotopy (f := cMap1) (g := starMap) (hg := hstar_nz)
    (A := ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ))) (B := complexNonzero 1) hH2 2]
  have hconj := intComplexStdThomClass_conj 1; simp only [pow_one, neg_one_zsmul] at hconj
  have hfac2 : intTopRelCohomologyMap starMap hstar_nz 2 (intComplexStdThomClass 1) =
      intTopRelCohomologyMap (A := ({w | w j ≠ 0} : Set (Fin (n + 1) → ℂ))) (B := complexNonzero 1)
        ⟨fun w _ => w j, continuous_pi fun _ => continuous_apply j⟩ (fun _ hw h0 => hw (congrFun h0 0)) 2
        (intTopRelCohomologyMap (A := complexNonzero 1) (B := complexNonzero 1)
          ⟨fun v i => star (v i), continuous_pi fun i => continuous_star.comp (continuous_apply i)⟩
          (fun v hv h0 => hv (funext fun i => star_eq_zero.mp (congrFun h0 i))) 2 (intComplexStdThomClass 1)) :=
    Quotient.inductionOn' (intComplexStdThomClass 1) fun _ => rfl
  rw [hfac2, hconj, map_neg, neg_neg]

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
