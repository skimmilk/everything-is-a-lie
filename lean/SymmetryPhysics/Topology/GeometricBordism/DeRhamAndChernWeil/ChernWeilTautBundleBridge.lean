/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilCP2Euler
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CP2PontryaginAndBordism

/-!
# Bundle Isomorphism Between `fubiniStudyAtlas n` and `TautLineBundle`

For every `n : ℕ`, establishes an explicit fiberwise `ℝ`-linear bundle isomorphism between
the real rank-2 clutching bundle defined by `fubiniStudyAtlas n` over `ComplexProjManifold n`
and the tautological complex line bundle `TautLineBundle` over `ℙ(ℂ^{n+1})`:

* `tautLineUnitaryCoord_transition`: on every chart overlap `U_α ∩ U_β`, the unitary
  trivialization coordinates of `TautLineBundle` transform by the exact orthogonal transition
  matrix `(fubiniStudyAtlas n).g β α`.
* `instAddCommGroupFubiniStudyFiber`, `instModuleRealFubiniStudyFiber`: intrinsic `ℝ`-vector
  space structure on each clutching fiber `FubiniStudyFiber n p` defined by chartwise addition
  and scalar multiplication.
* `fubiniStudyFiberEquivTautLine`: genuine `ℝ`-linear equivalence
  `FubiniStudyFiber n p ≃ₗ[ℝ] cpTautLine n (cpToProjBundle n p)`.
* `fubiniStudyTotalHomeoTautLine`: total-space homeomorphism
  `FubiniStudyTotalSpace n ≃ₜ Bundle.TotalSpace ℂ (cpTautLine n)` covering `cpToProjBundle n`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix FiberBundle
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open scoped BigOperators Classical Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Homeomorphism `ComplexProjManifold n ≃ₜ ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))`. -/
def cpToProjBundle (n : ℕ) :
    ComplexProjManifold n ≃ₜ ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) :=
  (complexProjSpaceHomeomorphManifold n).symm.trans (cpSpaceHomeoBundle (n + 1))

/-- Tautological complex line bundle over `ℙ(ℂ^{n+1})`. -/
abbrev cpTautLine (n : ℕ) : ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) → Type :=
  TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))

private lemma cpToProjBundle_proj (n : ℕ) (z : ComplexSphere n) :
    cpToProjBundle n (cpProj n z) =
      projBundleMk (Bundle.TotalSpace.mk' (Fin (n + 1) → ℂ) (E := cpTrivBundle (n + 1)) PUnit.unit (z.1 : Fin (n + 1) → ℂ))
        (fun h ↦ by
          have h1 := norm_eq_of_mem_sphere z
          rw [show z.1 = 0 from PiLp.ext fun a ↦ congrFun h a, norm_zero] at h1; norm_num at h1) := rfl

private lemma fsOpen_covers (n : ℕ) (p : ComplexProjManifold n) : ∃ α : Fin (n + 1), p ∈ fsOpen n α :=
  cpAffineChart_exists_mem n p

private def fsG (n : ℕ) (β α : Fin (n + 1)) (p : ComplexProjManifold n)
    (hα : p ∈ fsOpen n α) (hβ : p ∈ fsOpen n β) : Matrix (Fin 2) (Fin 2) ℝ :=
  matEval ((fubiniStudyAtlas n).g β α) ⟨p, hα, hβ⟩

private lemma fsG_self (n : ℕ) (α : Fin (n + 1)) (p : ComplexProjManifold n) (hα : p ∈ fsOpen n α) :
    fsG n α α p hα hα = 1 :=
  (fubiniStudyAtlas n).g_self α ⟨p, hα, hα⟩

private lemma fsG_cocycle (n : ℕ) (γ β α : Fin (n + 1)) (p : ComplexProjManifold n)
    (hα : p ∈ fsOpen n α) (hβ : p ∈ fsOpen n β) (hγ : p ∈ fsOpen n γ) :
    fsG n γ β p hβ hγ * fsG n β α p hα hβ = fsG n γ α p hα hγ :=
  (fubiniStudyAtlas n).g_cocycle γ β α p hα hβ hγ

private lemma cpProj_sqrt_diag (n : ℕ) (α : Fin (n + 1)) (z : ComplexSphere n) :
    Real.sqrt (cpProjector n (cpProj n z) α α).re = ‖z.1 α‖ := by
  have h : (cpProjector n (cpProj n z) α α).re = ‖z.1 α‖ ^ 2 := by
    change (z.1 α * star (z.1 α)).re = ‖z.1 α‖ ^ 2
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h, Real.sqrt_sq (norm_nonneg _)]

private lemma tautLine_eq_smul_sphere {n : ℕ} (z : ComplexSphere n)
    (v : cpTautLine n (cpToProjBundle n (cpProj n z))) :
    ∃ c : ℂ, v.1 = c • (z.1 : Fin (n + 1) → ℂ) := by
  let u : Fin (n + 1) → ℂ := v.1
  have hv : u ∈ tautLineSubmodule (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) (cpToProjBundle n (cpProj n z)) := v.2
  rw [cpToProjBundle_proj] at hv
  rcases hv with ⟨r, c, hr, hrv⟩; rcases Quotient.exact hr with ⟨t, ht⟩
  have hr_eq : (t : ℂ) • r.1.2 = (z.1 : Fin (n + 1) → ℂ) := eq_of_heq (Bundle.TotalSpace.ext_iff.mp ht).2
  refine ⟨c * ((t⁻¹ : ℂˣ) : ℂ), ?_⟩
  have hv_eq : u = c • r.1.2 := (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hrv).2).symm
  change u = _
  rw [hv_eq, show r.1.2 = ((t⁻¹ : ℂˣ) : ℂ) • (z.1 : Fin (n + 1) → ℂ) by
    rw [← hr_eq, ← mul_smul, show ((t⁻¹ : ℂˣ) : ℂ) * (t : ℂ) = 1 from by exact_mod_cast t.inv_mul, one_smul], smul_smul]

/-- Unitary local coordinate `TautLineBundle (cpToProjBundle n p) → ℝ²` over `U_α`. -/
def tautLineUnitaryCoord (n : ℕ) (α : Fin (n + 1)) (p : ComplexProjManifold n)
    (v : cpTautLine n (cpToProjBundle n p)) : Fin 2 → ℝ :=
  complexToReal2 (v.1 α / (Real.sqrt (cpProjector n p α α).re : ℂ))

/-- Unitary local frame lift `ℝ² → TautLineBundle (cpToProjBundle n p)` over `U_α`. -/
def tautLineUnitaryLift (n : ℕ) (α : Fin (n + 1)) (p : ComplexProjManifold n) (w : Fin 2 → ℝ) :
    cpTautLine n (cpToProjBundle n p) :=
  ⟨fun a ↦ complexToReal2.symm w * (cpProjector n p a α / (Real.sqrt (cpProjector n p α α).re : ℂ)), by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    refine ⟨⟨Bundle.TotalSpace.mk' (Fin (n + 1) → ℂ) (E := cpTrivBundle (n + 1)) PUnit.unit (z.1 : Fin (n + 1) → ℂ),
      fun h ↦ by have h1 := norm_eq_of_mem_sphere z; rw [show z.1 = 0 from PiLp.ext fun a ↦ congrFun h a, norm_zero] at h1; norm_num at h1⟩,
      complexToReal2.symm w * (star (z.1 α) / (‖z.1 α‖ : ℂ)), (cpToProjBundle_proj n z).symm,
      Bundle.TotalSpace.ext rfl (heq_of_eq (funext fun a ↦ ?_))⟩
    rw [cpProj_sqrt_diag]; change (complexToReal2.symm w * (star (z.1 α) / (‖z.1 α‖ : ℂ))) * z.1 a =
      complexToReal2.symm w * ((z.1 a * star (z.1 α)) / (‖z.1 α‖ : ℂ)); ring⟩

lemma tautLineUnitaryLift_add (n : ℕ) (α : Fin (n + 1)) (p : ComplexProjManifold n) (w₁ w₂ : Fin 2 → ℝ) :
    tautLineUnitaryLift n α p (w₁ + w₂) = tautLineUnitaryLift n α p w₁ + tautLineUnitaryLift n α p w₂ := by
  apply Subtype.ext; funext a
  change complexToReal2.symm (w₁ + w₂) * _ = complexToReal2.symm w₁ * _ + complexToReal2.symm w₂ * _
  rw [map_add, add_mul]

lemma tautLineUnitaryLift_smul (n : ℕ) (α : Fin (n + 1)) (p : ComplexProjManifold n) (r : ℝ) (w : Fin 2 → ℝ) :
    tautLineUnitaryLift n α p (r • w) = r • tautLineUnitaryLift n α p w := by
  apply Subtype.ext; funext a
  change complexToReal2.symm (r • w) * _ = (r : ℂ) * (complexToReal2.symm w * _)
  rw [map_smul, Complex.real_smul, mul_assoc]

lemma tautLineUnitaryCoord_lift {n : ℕ} {α : Fin (n + 1)} {p : ComplexProjManifold n}
    (hα : p ∈ fsOpen n α) (w : Fin 2 → ℝ) :
    tautLineUnitaryCoord n α p (tautLineUnitaryLift n α p w) = w := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  have hzα : z.1 α ≠ 0 := hα; have hn : (‖z.1 α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzα)
  simp only [tautLineUnitaryCoord, tautLineUnitaryLift, cpProj_sqrt_diag]
  have hsq : cpProjector n (cpProj n z) α α = (‖z.1 α‖ : ℂ) * (‖z.1 α‖ : ℂ) := by
    change z.1 α * star (z.1 α) = _; rw [RCLike.star_def, Complex.mul_conj', sq]
  rw [hsq, mul_div_cancel_right₀ _ hn, mul_div_cancel_right₀ _ hn, ContinuousLinearEquiv.apply_symm_apply]

lemma tautLineUnitaryLift_coord {n : ℕ} {α : Fin (n + 1)} {p : ComplexProjManifold n}
    (hα : p ∈ fsOpen n α) (v : cpTautLine n (cpToProjBundle n p)) :
    tautLineUnitaryLift n α p (tautLineUnitaryCoord n α p v) = v := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  obtain ⟨c, hc⟩ := tautLine_eq_smul_sphere z v
  have hzα : z.1 α ≠ 0 := hα; have hn : (‖z.1 α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzα)
  apply Subtype.ext; funext a
  simp only [tautLineUnitaryLift, tautLineUnitaryCoord, cpProj_sqrt_diag, ContinuousLinearEquiv.symm_apply_apply, hc, Pi.smul_apply, smul_eq_mul]
  change (c * z.1 α / (‖z.1 α‖ : ℂ)) * (z.1 a * star (z.1 α) / (‖z.1 α‖ : ℂ)) = c * z.1 a
  have hsq : z.1 α * star (z.1 α) = (‖z.1 α‖ : ℂ) * (‖z.1 α‖ : ℂ) := by rw [RCLike.star_def, Complex.mul_conj', sq]
  calc (c * z.1 α / (‖z.1 α‖ : ℂ)) * (z.1 a * star (z.1 α) / (‖z.1 α‖ : ℂ))
      = c * z.1 a * ((z.1 α * star (z.1 α)) / ((‖z.1 α‖ : ℂ) * (‖z.1 α‖ : ℂ))) := by ring
    _ = c * z.1 a := by rw [hsq, div_self (mul_ne_zero hn hn), mul_one]

/-- **Exact Cocycle Match (`fubiniStudyAtlas n` ↔ `TautLineBundle`):** on every overlap `U_α ∩ U_β`,
the unitary trivialization coordinates of `TautLineBundle` transform by the exact orthogonal
transition matrix `(fubiniStudyAtlas n).g β α`. -/
theorem tautLineUnitaryCoord_transition (n : ℕ) (β α : Fin (n + 1))
    (x : ↥(fsOpen n α ⊓ fsOpen n β)) (v : cpTautLine n (cpToProjBundle n x.1)) :
    tautLineUnitaryCoord n β x.1 v = (matEval ((fubiniStudyAtlas n).g β α) x).mulVec (tautLineUnitaryCoord n α x.1 v) := by
  rcases x with ⟨p, hα, hβ⟩
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  obtain ⟨c, hc⟩ := tautLine_eq_smul_sphere z v
  rw [fsAtlas_mulVec]; simp only [tautLineUnitaryCoord, ContinuousLinearEquiv.symm_apply_apply, cpProj_sqrt_diag]
  congr 1; rw [fsPhaseOf_eq_of_proj hα hβ, hc]
  have hunit : star (z.1 α / (‖z.1 α‖ : ℂ)) * (z.1 α / (‖z.1 α‖ : ℂ)) = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα)]; simp
  change c * z.1 β / (‖z.1 β‖ : ℂ) = (z.1 β / (‖z.1 β‖ : ℂ)) * star (z.1 α / (‖z.1 α‖ : ℂ)) * (c * z.1 α / (‖z.1 α‖ : ℂ))
  calc c * z.1 β / (‖z.1 β‖ : ℂ) = c * (z.1 β / (‖z.1 β‖ : ℂ)) * 1 := by ring
    _ = c * (z.1 β / (‖z.1 β‖ : ℂ)) * (star (z.1 α / (‖z.1 α‖ : ℂ)) * (z.1 α / (‖z.1 α‖ : ℂ))) := by rw [hunit]
    _ = _ := by ring

/-- Fiberwise clutching setoid of `fubiniStudyAtlas n` over `p : ComplexProjManifold n`. -/
def fsFiberSetoid (n : ℕ) (p : ComplexProjManifold n) :
    Setoid ({α : Fin (n + 1) // p ∈ fsOpen n α} × (Fin 2 → ℝ)) where
  r a b := b.2 = (fsG n b.1.1 a.1.1 p a.1.2 b.1.2).mulVec a.2
  iseqv :=
    { refl := fun a ↦ by rw [fsG_self, Matrix.one_mulVec]
      symm := fun {a b} h ↦ by rw [h, Matrix.mulVec_mulVec, fsG_cocycle, fsG_self, Matrix.one_mulVec]
      trans := fun {a b c} h1 h2 ↦ by rw [h2, h1, Matrix.mulVec_mulVec, fsG_cocycle] }

/-- Fiber over `p` of the real rank-2 clutching bundle associated to `fubiniStudyAtlas n`. -/
def FubiniStudyFiber (n : ℕ) (p : ComplexProjManifold n) : Type := Quotient (fsFiberSetoid n p)

private lemma fsFiber_chart_add (n : ℕ) (p : ComplexProjManifold n)
    (a₁ a₂ b₁ b₂ : {α : Fin (n + 1) // p ∈ fsOpen n α} × (Fin 2 → ℝ))
    (h1 : (fsFiberSetoid n p).r a₁ b₁) (h2 : (fsFiberSetoid n p).r a₂ b₂) :
    (fsFiberSetoid n p).r
      (a₁.1, a₁.2 + (fsG n a₁.1.1 a₂.1.1 p a₂.1.2 a₁.1.2).mulVec a₂.2)
      (b₁.1, b₁.2 + (fsG n b₁.1.1 b₂.1.1 p b₂.1.2 b₁.1.2).mulVec b₂.2) := by
  change b₁.2 + (fsG n b₁.1.1 b₂.1.1 p b₂.1.2 b₁.1.2).mulVec b₂.2 =
    (fsG n b₁.1.1 a₁.1.1 p a₁.1.2 b₁.1.2).mulVec (a₁.2 + (fsG n a₁.1.1 a₂.1.1 p a₂.1.2 a₁.1.2).mulVec a₂.2)
  rw [Matrix.mulVec_add, ← h1, Matrix.mulVec_mulVec, fsG_cocycle, h2, Matrix.mulVec_mulVec, fsG_cocycle]

private def fsFiberEquivAux (n : ℕ) (p : ComplexProjManifold n) :
    FubiniStudyFiber n p ≃ cpTautLine n (cpToProjBundle n p) where
  toFun := Quotient.lift (fun a ↦ tautLineUnitaryLift n a.1.1 p a.2) fun a b h ↦ by
    have h1 := tautLineUnitaryCoord_transition n b.1.1 a.1.1 ⟨p, a.1.2, b.1.2⟩ (tautLineUnitaryLift n a.1.1 p a.2)
    rw [tautLineUnitaryCoord_lift a.1.2 a.2] at h1
    rw [← tautLineUnitaryLift_coord b.1.2 (tautLineUnitaryLift n a.1.1 p a.2), h1]; exact congrArg _ h.symm
  invFun v :=
    let α : Fin (n + 1) := Classical.choose (cpAffineChart_exists_mem n p)
    let hα : p ∈ fsOpen n α := Classical.choose_spec (cpAffineChart_exists_mem n p)
    Quotient.mk (fsFiberSetoid n p) (⟨α, hα⟩, tautLineUnitaryCoord n α p v)
  left_inv x := Quotient.inductionOn' x fun a ↦ Quotient.sound <| by
    let α : Fin (n + 1) := Classical.choose (cpAffineChart_exists_mem n p)
    let hα : p ∈ fsOpen n α := Classical.choose_spec (cpAffineChart_exists_mem n p)
    have h1 := tautLineUnitaryCoord_transition n a.1.1 α ⟨p, hα, a.1.2⟩ (tautLineUnitaryLift n a.1.1 p a.2)
    rw [tautLineUnitaryCoord_lift a.1.2 a.2] at h1; exact h1
  right_inv v := tautLineUnitaryLift_coord (Classical.choose_spec (cpAffineChart_exists_mem n p)) v

private lemma fsFiberEquivAux_chart_add (n : ℕ) (p : ComplexProjManifold n)
    (u v : {α : Fin (n + 1) // p ∈ fsOpen n α} × (Fin 2 → ℝ)) :
    tautLineUnitaryLift n u.1.1 p (u.2 + (fsG n u.1.1 v.1.1 p v.1.2 u.1.2).mulVec v.2) =
      tautLineUnitaryLift n u.1.1 p u.2 + tautLineUnitaryLift n v.1.1 p v.2 := by
  rw [tautLineUnitaryLift_add]; congr 1
  have ht := tautLineUnitaryCoord_transition n u.1.1 v.1.1 ⟨p, v.1.2, u.1.2⟩ (tautLineUnitaryLift n v.1.1 p v.2)
  rw [tautLineUnitaryCoord_lift v.1.2 v.2] at ht
  exact (congrArg (tautLineUnitaryLift n u.1.1 p) ht.symm).trans (tautLineUnitaryLift_coord u.1.2 _)

instance (n : ℕ) (p : ComplexProjManifold n) : Zero (FubiniStudyFiber n p) :=
  ⟨Quotient.mk (fsFiberSetoid n p) (⟨Classical.choose (cpAffineChart_exists_mem n p),
    Classical.choose_spec (cpAffineChart_exists_mem n p)⟩, 0)⟩

instance (n : ℕ) (p : ComplexProjManifold n) : Add (FubiniStudyFiber n p) :=
  ⟨Quotient.lift₂ (fun a b ↦ Quotient.mk (fsFiberSetoid n p)
      (a.1, a.2 + (fsG n a.1.1 b.1.1 p b.1.2 a.1.2).mulVec b.2))
    (fun a₁ a₂ b₁ b₂ h1 h2 ↦ Quotient.sound (fsFiber_chart_add n p a₁ a₂ b₁ b₂ h1 h2))⟩

instance (n : ℕ) (p : ComplexProjManifold n) : Neg (FubiniStudyFiber n p) :=
  ⟨Quotient.lift (fun a ↦ Quotient.mk (fsFiberSetoid n p) (a.1, -a.2)) fun a b h ↦
    Quotient.sound (by change -b.2 = (fsG n b.1.1 a.1.1 p a.1.2 b.1.2).mulVec (-a.2); rw [Matrix.mulVec_neg, ← h])⟩

instance (n : ℕ) (p : ComplexProjManifold n) : SMul ℝ (FubiniStudyFiber n p) :=
  ⟨fun r ↦ Quotient.lift (fun a ↦ Quotient.mk (fsFiberSetoid n p) (a.1, r • a.2)) fun a b h ↦
    Quotient.sound (by change r • b.2 = (fsG n b.1.1 a.1.1 p a.1.2 b.1.2).mulVec (r • a.2); rw [Matrix.mulVec_smul, ← h])⟩

private lemma fsFiberEquivAux_add (n : ℕ) (p : ComplexProjManifold n) (x y : FubiniStudyFiber n p) :
    fsFiberEquivAux n p (x + y) = fsFiberEquivAux n p x + fsFiberEquivAux n p y :=
  Quotient.inductionOn₂' x y fun a b ↦ fsFiberEquivAux_chart_add n p a b

private lemma fsFiberEquivAux_zero (n : ℕ) (p : ComplexProjManifold n) :
    fsFiberEquivAux n p 0 = 0 := by
  apply Subtype.ext; funext a; change complexToReal2.symm 0 * _ = 0; simp

private lemma fsFiberEquivAux_neg (n : ℕ) (p : ComplexProjManifold n) (x : FubiniStudyFiber n p) :
    fsFiberEquivAux n p (-x) = -fsFiberEquivAux n p x :=
  Quotient.inductionOn' x fun a ↦ by
    apply Subtype.ext; funext k; change complexToReal2.symm (-a.2) * _ = -(complexToReal2.symm a.2 * _)
    rw [map_neg, neg_mul]

private lemma fsFiberEquivAux_smul (n : ℕ) (p : ComplexProjManifold n) (r : ℝ) (x : FubiniStudyFiber n p) :
    fsFiberEquivAux n p (r • x) = r • fsFiberEquivAux n p x :=
  Quotient.inductionOn' x fun a ↦ tautLineUnitaryLift_smul n a.1.1 p r a.2

/-- Intrinsic `AddCommGroup` on `FubiniStudyFiber n p` defined by chartwise addition. -/
instance instAddCommGroupFubiniStudyFiber (n : ℕ) (p : ComplexProjManifold n) :
    AddCommGroup (FubiniStudyFiber n p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_add, add_assoc]
  zero_add x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_add, fsFiberEquivAux_zero, zero_add]
  add_zero x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_add, fsFiberEquivAux_zero, add_zero]
  neg_add_cancel x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_add, fsFiberEquivAux_neg, fsFiberEquivAux_zero, neg_add_cancel]
  add_comm x y := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_add, add_comm]

/-- Intrinsic `ℝ`-module structure on `FubiniStudyFiber n p` defined by chartwise scalar multiplication. -/
instance instModuleRealFubiniStudyFiber (n : ℕ) (p : ComplexProjManifold n) :
    Module ℝ (FubiniStudyFiber n p) where
  one_smul x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, one_smul]
  mul_smul r s x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, mul_smul]
  smul_zero r := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, fsFiberEquivAux_zero, smul_zero]
  smul_add r x y := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, fsFiberEquivAux_add, smul_add]
  add_smul r s x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, fsFiberEquivAux_add, add_smul]
  zero_smul x := (fsFiberEquivAux n p).injective <| by simp only [fsFiberEquivAux_smul, fsFiberEquivAux_zero, zero_smul]

/-- **Fiberwise `ℝ`-Linear Equivalence (`fubiniStudyAtlas n` ↔ `TautLineBundle`):**
genuine `ℝ`-linear isomorphism `FubiniStudyFiber n p ≃ₗ[ℝ] cpTautLine n (cpToProjBundle n p)`. -/
def fubiniStudyFiberEquivTautLine (n : ℕ) (p : ComplexProjManifold n) :
    FubiniStudyFiber n p ≃ₗ[ℝ] cpTautLine n (cpToProjBundle n p) :=
  { fsFiberEquivAux n p with
    map_add' := fsFiberEquivAux_add n p
    map_smul' := fsFiberEquivAux_smul n p }

/-- Clutching total space setoid of `fubiniStudyAtlas n`: `(Σ α, U_α × ℝ²) / ~`. -/
def fsTotalSetoid (n : ℕ) :
    Setoid (Σ α : Fin (n + 1), ↥(fsOpen n α) × (Fin 2 → ℝ)) where
  r a b := ∃ h : a.2.1.1 = b.2.1.1, b.2.2 = (fsG n b.1 a.1 a.2.1.1 a.2.1.2 (h ▸ b.2.1.2)).mulVec a.2.2
  iseqv :=
    { refl := fun a ↦ ⟨rfl, by rw [fsG_self, Matrix.one_mulVec]⟩
      symm := fun {a b} ⟨h, hw⟩ ↦ ⟨h.symm, by
        rcases a with ⟨α, ⟨p, hα⟩, v⟩; rcases b with ⟨β, ⟨q, hβ⟩, w⟩; dsimp only at h hw; subst h
        rw [hw, Matrix.mulVec_mulVec, fsG_cocycle, fsG_self, Matrix.one_mulVec]⟩
      trans := fun {a b c} ⟨h1, w1⟩ ⟨h2, w2⟩ ↦ ⟨h1.trans h2, by
        rcases a with ⟨α, ⟨p, hα⟩, u⟩; rcases b with ⟨β, ⟨q, hβ⟩, v⟩; rcases c with ⟨γ, ⟨r, hγ⟩, w⟩
        dsimp only at h1 h2 w1 w2; subst h1; subst h2
        rw [w2, w1, Matrix.mulVec_mulVec, fsG_cocycle]⟩ }

/-- Total space of the real rank-2 clutching bundle of `fubiniStudyAtlas n` with its quotient topology. -/
def FubiniStudyTotalSpace (n : ℕ) : Type := Quotient (fsTotalSetoid n)

instance (n : ℕ) : TopologicalSpace (FubiniStudyTotalSpace n) :=
  inferInstanceAs (TopologicalSpace (Quotient (fsTotalSetoid n)))

/-- Base projection `FubiniStudyTotalSpace n → ComplexProjManifold n`. -/
def fubiniStudyProj (n : ℕ) : FubiniStudyTotalSpace n → ComplexProjManifold n :=
  Quotient.lift (fun a ↦ a.2.1.1) fun _ _ ⟨h, _⟩ ↦ h

private def fsTotalToTaut (n : ℕ) : FubiniStudyTotalSpace n → Bundle.TotalSpace ℂ (cpTautLine n) :=
  Quotient.lift (fun a ↦ Bundle.TotalSpace.mk' ℂ (cpToProjBundle n a.2.1.1)
      (tautLineUnitaryLift n a.1 a.2.1.1 a.2.2)) fun a b ⟨hp, hw⟩ ↦ by
    rcases a with ⟨α, ⟨p, hα⟩, v⟩; rcases b with ⟨β, ⟨q, hβ⟩, w⟩; dsimp only at hp hw; subst hp
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have h1 := tautLineUnitaryCoord_transition n β α ⟨p, hα, hβ⟩ (tautLineUnitaryLift n α p v)
    rw [tautLineUnitaryCoord_lift hα v] at h1
    dsimp only; rw [← tautLineUnitaryLift_coord hβ (tautLineUnitaryLift n α p v), h1]
    exact congrArg (tautLineUnitaryLift n β p) hw.symm

private def tautToFSTotal (n : ℕ) (y : Bundle.TotalSpace ℂ (cpTautLine n)) : FubiniStudyTotalSpace n :=
  let p := (cpToProjBundle n).symm y.1
  let α : Fin (n + 1) := Classical.choose (fsOpen_covers n p)
  let hα : p ∈ fsOpen n α := Classical.choose_spec (fsOpen_covers n p)
  Quotient.mk (fsTotalSetoid n) ⟨α, ⟨p, hα⟩, complexToReal2 (y.2.1 α / (Real.sqrt (cpProjector n p α α).re : ℂ))⟩

/-- **Total-Space Bundle Homeomorphism (`fubiniStudyAtlas n` ↔ `TautLineBundle`):**
explicit homeomorphism `FubiniStudyTotalSpace n ≃ₜ Bundle.TotalSpace ℂ (cpTautLine n)` covering
`cpToProjBundle n` whose restriction to each fiber is the `ℝ`-linear equivalence
`fubiniStudyFiberEquivTautLine n p`. -/
def fubiniStudyTotalHomeoTautLine (n : ℕ) :
    FubiniStudyTotalSpace n ≃ₜ Bundle.TotalSpace ℂ (cpTautLine n) where
  toFun := fsTotalToTaut n
  invFun := tautToFSTotal n
  left_inv x := Quotient.inductionOn x fun ⟨α, ⟨p, hα⟩, v⟩ ↦ Quotient.sound <| by
    have hp : (cpToProjBundle n).symm (cpToProjBundle n p) = p := (cpToProjBundle n).symm_apply_apply p
    let β : Fin (n + 1) := Classical.choose (fsOpen_covers n ((cpToProjBundle n).symm (cpToProjBundle n p)))
    let hβ := Classical.choose_spec (fsOpen_covers n ((cpToProjBundle n).symm (cpToProjBundle n p)))
    refine ⟨hp, ?_⟩
    change v = (fsG n α β ((cpToProjBundle n).symm (cpToProjBundle n p)) hβ (hp.symm ▸ hα)).mulVec
      (complexToReal2 ((tautLineUnitaryLift n α p v).1 β /
        (Real.sqrt (cpProjector n ((cpToProjBundle n).symm (cpToProjBundle n p)) β β).re : ℂ)))
    have hβp : p ∈ fsOpen n β := hp ▸ hβ
    have hcoord : complexToReal2 ((tautLineUnitaryLift n α p v).1 β /
        (Real.sqrt (cpProjector n ((cpToProjBundle n).symm (cpToProjBundle n p)) β β).re : ℂ)) =
        tautLineUnitaryCoord n β p (tautLineUnitaryLift n α p v) := by
      unfold tautLineUnitaryCoord; rw [hp]
    rw [hcoord]
    have h1 : fsG n α β ((cpToProjBundle n).symm (cpToProjBundle n p)) hβ (hp.symm ▸ hα) = fsG n α β p hβp hα := by
      unfold fsG; congr 1; exact Subtype.ext hp
    rw [h1]
    have ht := tautLineUnitaryCoord_transition n α β ⟨p, hβp, hα⟩ (tautLineUnitaryLift n α p v)
    rw [tautLineUnitaryCoord_lift hα v] at ht; exact ht
  right_inv := fun ⟨q, v⟩ ↦ by
    dsimp only [fsTotalToTaut, tautToFSTotal]
    have hq : cpToProjBundle n ((cpToProjBundle n).symm q) = q := (cpToProjBundle n).apply_symm_apply q
    refine Bundle.TotalSpace.ext hq ?_
    let p := (cpToProjBundle n).symm q
    let α : Fin (n + 1) := Classical.choose (fsOpen_covers n p)
    let hα : p ∈ fsOpen n α := Classical.choose_spec (fsOpen_covers n p)
    have h2 : ∀ (q' : ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))
        (hq' : cpToProjBundle n p = q') (v' : cpTautLine n q'),
        HEq (tautLineUnitaryLift n α p (complexToReal2 (v'.1 α / (Real.sqrt (cpProjector n p α α).re : ℂ)))) v' := by
      rintro _ rfl v'; exact heq_of_eq (tautLineUnitaryLift_coord hα v')
    exact h2 q hq v
  continuous_toFun := by
    have hInd : Topology.IsInducing (tautLineEmbed (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) := ⟨rfl⟩
    refine continuous_quot_lift _ (continuous_sigma_iff.mpr fun α ↦ ?_)
    rw [hInd.continuous_iff]
    refine ((cpToProjBundle n).continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
    refine (FiberBundle.continuous_totalSpaceMk (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) PUnit.unit).comp ?_
    refine continuous_pi fun a ↦ (complexToReal2.symm.continuous.comp continuous_snd).mul ?_
    have hP : ∀ r c, Continuous (fun q : ↥(fsOpen n α) × (Fin 2 → ℝ) ↦ cpProjector n q.1.1 r c) := fun r c ↦
      ((continuous_apply c).comp ((continuous_apply r).comp (continuous_cpProjector n))).comp (continuous_subtype_val.comp continuous_fst)
    refine (hP a α).div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp (hP α α)))) fun q ↦ ?_
    obtain ⟨z, hz⟩ : ∃ z, cpProj n z = q.1.1 := Quotient.mk_surjective q.1.1
    have hqα : q.1.1 ∈ fsOpen n α := q.1.2; rw [← hz] at hqα ⊢
    rw [cpProj_sqrt_diag]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqα)
  continuous_invFun := by
    have hInd : Topology.IsInducing (tautLineEmbed (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) := ⟨rfl⟩
    rw [continuous_iff_continuousAt]; intro y₀
    let p₀ := (cpToProjBundle n).symm y₀.1
    obtain ⟨α, hα₀⟩ := cpAffineChart_exists_mem n p₀
    let W : Set (Bundle.TotalSpace ℂ (cpTautLine n)) := (fun y ↦ (cpToProjBundle n).symm y.1) ⁻¹' (fsOpen n α : Set _)
    have hW : IsOpen W := (fsOpen n α).isOpen.preimage
      ((cpToProjBundle n).symm.continuous.comp (continuous_fst.comp hInd.continuous))
    have hloc : ContinuousOn (fun y : Bundle.TotalSpace ℂ (cpTautLine n) ↦
        if hy : y ∈ W then Quotient.mk (fsTotalSetoid n) ⟨α, ⟨(cpToProjBundle n).symm y.1, hy⟩,
          complexToReal2 (y.2.1 α / (Real.sqrt (cpProjector n ((cpToProjBundle n).symm y.1) α α).re : ℂ))⟩
        else Quotient.mk (fsTotalSetoid n) ⟨α, ⟨p₀, hα₀⟩, 0⟩) W := by
      have hsub : Continuous (fun y : ↥W ↦ Quotient.mk (fsTotalSetoid n) ⟨α, ⟨(cpToProjBundle n).symm y.1.1, y.2⟩,
          complexToReal2 (y.1.2.1 α / (Real.sqrt (cpProjector n ((cpToProjBundle n).symm y.1.1) α α).re : ℂ))⟩) := by
        refine continuous_quotient_mk'.comp (continuous_sigmaMk.comp (((((cpToProjBundle n).symm.continuous.comp
          (continuous_fst.comp hInd.continuous)).comp continuous_subtype_val).subtype_mk _).prodMk ?_))
        have htriv : Continuous (fun z : Bundle.TotalSpace (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) ↦ z.2) :=
          (FiberBundle.trivializationAt (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) PUnit.unit).continuousOn_toFun.comp_continuous
            continuous_id (fun z ↦ by simp [cpTrivBundle]) |>.snd
        have hvec : Continuous (fun y : ↥W ↦ y.1.2.1) :=
          (htriv.comp (continuous_snd.comp hInd.continuous)).comp continuous_subtype_val
        refine complexToReal2.continuous.comp (((continuous_apply α).comp hvec).div
          (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp
            (((continuous_apply α).comp ((continuous_apply α).comp (continuous_cpProjector n))).comp
              (((cpToProjBundle n).symm.continuous.comp (continuous_fst.comp hInd.continuous)).comp
                continuous_subtype_val))))) fun y ↦ ?_)
        obtain ⟨z, hz⟩ : ∃ z, cpProj n z = (cpToProjBundle n).symm y.1.1 := Quotient.mk_surjective _
        have hyα : (cpToProjBundle n).symm y.1.1 ∈ fsOpen n α := y.2; rw [← hz] at hyα ⊢
        rw [cpProj_sqrt_diag]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hyα)
      exact continuousOn_iff_continuous_domRestrict.mpr (hsub.congr fun y ↦ by simp [Set.domRestrict, y.2])
    refine (hloc.continuousAt (hW.mem_nhds hα₀)).congr (Filter.eventually_of_mem (hW.mem_nhds hα₀) fun y hy ↦ ?_)
    rcases y with ⟨q, v⟩; dsimp only [tautToFSTotal] at hy ⊢; rw [dif_pos hy]
    let p := (cpToProjBundle n).symm q
    have hq : cpToProjBundle n p = q := (cpToProjBundle n).apply_symm_apply q
    let β : Fin (n + 1) := Classical.choose (fsOpen_covers n p)
    let hβ : p ∈ fsOpen n β := Classical.choose_spec (fsOpen_covers n p)
    refine Quotient.sound ⟨rfl, ?_⟩
    have h2 : ∀ (q' : ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))
        (hq' : cpToProjBundle n p = q') (v' : cpTautLine n q'),
        complexToReal2 (v'.1 β / (Real.sqrt (cpProjector n p β β).re : ℂ)) =
          (fsG n β α p hy hβ).mulVec (complexToReal2 (v'.1 α / (Real.sqrt (cpProjector n p α α).re : ℂ))) := by
      rintro _ rfl v'; exact tautLineUnitaryCoord_transition n β α ⟨p, hy, hβ⟩ v'
    exact h2 q hq v

lemma fubiniStudyTotalHomeoTautLine_proj (n : ℕ) (x : FubiniStudyTotalSpace n) :
    (fubiniStudyTotalHomeoTautLine n x).1 = cpToProjBundle n (fubiniStudyProj n x) :=
  Quotient.inductionOn' x fun _ ↦ rfl

/-- Non-vacuous witness: the `ℝ`-linear fiber equivalence and total-space homeomorphism
are inhabited on `ℂℙ¹` and `ℂℙ²`. -/
example : Nonempty (FubiniStudyFiber 1 (cpBasepoint 1) ≃ₗ[ℝ] cpTautLine 1 (cpToProjBundle 1 (cpBasepoint 1))) ∧
    Nonempty (FubiniStudyTotalSpace 2 ≃ₜ Bundle.TotalSpace ℂ (cpTautLine 2)) :=
  ⟨⟨fubiniStudyFiberEquivTautLine 1 (cpBasepoint 1)⟩, ⟨fubiniStudyTotalHomeoTautLine 2⟩⟩

end SymmetryPhysics.Topology.GeometricBordism
