/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOActThomSwap
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum

/-!
# General `θ` Radial Unrescaling and Suspension Clamping

Generalizes `MOStabilizationHomotopy` to any tangential stabilization morphism
`f : TangentialHom (padStructure θ.stabilize hNN') θ'` and arbitrary target space `X`:

1. **Radial unrescaling (`thetaRadialHomotopy`, `inducedAddHom_halfSmashStructMap_eq_clamp`):**
   pointed homotopy deforming `thetaStructMap f` and `halfSmashStructMap X f` into the
   unit-disk-linear clamped maps `thetaClampStructMap f` and `halfSmashClampStructMap X f`.
2. **Suspension clamping (`suspThetaCollapseMapAt`, `inducedAddHom_halfSmashClamp_susp_eq`):**
   rel-boundary cube homotopy identifying `halfSmashClampStructMap X f ∘ Σ(thetaPtHomotopyClassAt
   s T r)` with the ball-supported class of `suspThetaCollapseMapAt s T r _ _ f`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Spectrum and Half-Smash Structure Maps & Radial Unrescaling -/

section ThetaRadial

/-- Spectrum-level Thom structure map `Σ Mθ θ → Mθ θ'` from `f : padStructure θ.stabilize hNN' → θ'`. -/
def thetaStructMap {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(ReducedSuspension (Mθ θ) (mthetaBase θ), Mθ θ') :=
  f.thomMap.comp ((padThomMap θ.stabilize hNN').comp
    ⟨θ.mthetaStabilizeHomeomorph.symm, θ.mthetaStabilizeHomeomorph.symm.continuous⟩)

@[simp] lemma thetaStructMap_base {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    thetaStructMap f (suspBasepoint (mthetaBase θ)) = mthetaBase θ' := rfl

/-- Half-smash Thom structure map `Σ(X_+ ∧ Mθ θ) → X_+ ∧ Mθ θ'`. -/
def halfSmashStructMap (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(ReducedSuspension (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)),
      HalfSmash X (Mθ θ') (mthetaBase θ')) :=
  (halfSmashMap (ContinuousMap.id X) (thetaStructMap f) (thetaStructMap_base f)).comp
    (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ))

@[simp] lemma halfSmashStructMap_base (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    halfSmashStructMap X f (suspBasepoint (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) =
      halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := rfl

private abbrev ThetaMaxProd {k N : ℕ} (θ : TangentialStructure k N) : Type :=
  ThomSpace (EuclideanSpace ℝ (Fin k) × ℝ)
    (fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b)

private lemma norm_radialScale_snocPad_eq {N N' : ℕ} (hNN' : N + 1 ≤ N') (τ : I)
    (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ‖radialScale τ ‖v‖ |r| • snocPad hNN' v r‖ =
      min 1 ((1 - τ.1) * max ‖v‖ |r| + τ.1 * Real.sqrt (‖v‖ ^ 2 + r ^ 2)) := by
  set d := Real.sqrt (‖v‖ ^ 2 + r ^ 2)
  have hd_eq : Real.sqrt (‖v‖ ^ 2 + |r| ^ 2) = d := by simp [d, sq_abs]
  have hm_nn : 0 ≤ (1 - τ.1) * max ‖v‖ |r| + τ.1 * d :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr τ.2.2) (le_trans (norm_nonneg v) (le_max_left _ _)))
      (mul_nonneg τ.2.1 (Real.sqrt_nonneg _))
  by_cases hd0 : d = 0
  · have hsq : ‖v‖ ^ 2 + r ^ 2 = 0 := by
      have := congrArg (· ^ 2) hd0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg r, norm_nonneg v])
    have hr0 : r = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
    simp [radialScale, hd0, hv0, hr0]
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    rw [norm_smul, norm_snocPad, Real.norm_eq_abs]
    simp only [radialScale, hd_eq, if_neg hd0]
    rw [abs_of_nonneg (div_nonneg (le_min zero_le_one hm_nn) hd_pos.le), div_mul_cancel₀ _ hd0]

private def thetaRadialDisk {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (q : DiskBundle (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b) × I) :
    DiskBundle (EuclideanSpace ℝ (Fin (k + 1))) θ'.tautBundle :=
  let w := radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2| • snocPad hNN' q.1.1.2.1.1 q.1.1.2.2
  ⟨Bundle.TotalSpace.mk (f.toFun q.1.1.1)
    ⟨w, by
      rw [f.map_comp q.1.1.1]
      change (padGr hNN' (stabilizeGr (θ.map q.1.1.1))).1 *ᵥ (radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2| •
        (snocPad hNN' q.1.1.2.1.1 q.1.1.2.2 : Fin N' → ℝ)) = _
      rw [Matrix.mulVec_smul, padStabGr_mulVec_snocPad hNN' (θ.map q.1.1.1) q.1.1.2.1.1 q.1.1.2.2 q.1.1.2.1.2]; rfl⟩,
    by change ‖w‖ ≤ 1; rw [norm_radialScale_snocPad_eq]; exact min_le_left _ _⟩

private lemma continuous_thetaRadialDisk {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b) × I => thomMk (thetaRadialDisk f q)) := by
  let F := EuclideanSpace ℝ (Fin k) × ℝ
  let E := fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b
  refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
  rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (k + 1))) (TautFiber (k + 1) N') θ'.map).continuous_iff]
  have hdiag := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) θ.tautBundle ℝ
    (Bundle.Trivial θ.B ℝ)).continuous.comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : DiskBundle F E × I → DiskBundle F E)))
  have hB : Continuous (fun q : DiskBundle F E × I => q.1.1.1) :=
    (Pullback.continuous_proj _ _ θ.map).comp (continuous_fst.comp hdiag)
  have hv : Continuous (fun q : DiskBundle F E × I => q.1.1.2.1.1) :=
    continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
      ((Pullback.continuous_lift _ _ θ.map).comp (continuous_fst.comp hdiag)))
  have hr : Continuous (fun q : DiskBundle F E × I => (q.1.1.2.2 : ℝ)) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd θ.B ℝ).continuous.comp (continuous_snd.comp hdiag))
  have hsnoc : Continuous (fun q : DiskBundle F E × I => snocPad hNN' q.1.1.2.1.1 q.1.1.2.2) := by
    refine (EuclideanSpace.equiv (Fin N') ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i.1 < N + 1
    · by_cases hiN : i.1 < N
      · exact ((EuclideanSpace.proj ⟨i.1, hiN⟩).continuous.comp hv).congr fun q => by simp [hi, Fin.snoc, hiN]
      · exact hr.congr fun q => by simp [hi, Fin.snoc, hiN]
    · exact (continuous_const (y := (0 : ℝ))).congr fun q => by simp [hi]
  refine (f.toFun.continuous.comp hB).prodMk ?_
  rw [(isInducing_tautEmbed (k + 1) N').continuous_iff]
  refine (θ'.map.continuous.comp (f.toFun.continuous.comp hB)).prodMk ?_
  change Continuous (fun q : DiskBundle F E × I =>
    radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2| • snocPad hNN' q.1.1.2.1.1 q.1.1.2.2)
  rw [continuous_iff_continuousAt]; intro q₀
  set d : DiskBundle F E × I → ℝ := fun q => Real.sqrt (‖q.1.1.2.1.1‖ ^ 2 + (q.1.1.2.2 : ℝ) ^ 2)
  have hd_cont : Continuous d := Real.continuous_sqrt.comp (((hv.norm).pow 2).add (hr.pow 2))
  by_cases hd0 : d q₀ = 0
  · have h0 : radialScale q₀.2 ‖q₀.1.1.2.1.1‖ |q₀.1.1.2.2| • snocPad hNN' q₀.1.1.2.1.1 q₀.1.1.2.2 = 0 := by
      have hda : Real.sqrt (‖q₀.1.1.2.1.1‖ ^ 2 + |q₀.1.1.2.2| ^ 2) = 0 := by simpa [d, sq_abs] using hd0
      simp only [radialScale, hda, ↓reduceIte, zero_smul]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := d) (fun q => ?_) (by rw [← hd0]; exact hd_cont.continuousAt)
    rw [norm_radialScale_snocPad_eq]
    have hmd : max ‖q.1.1.2.1.1‖ |q.1.1.2.2| ≤ d q := max_le
      ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
      ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_abs (q.1.1.2.2 : ℝ)])))
    exact (min_le_right _ _).trans (by nlinarith [sub_nonneg.mpr q.2.2.2, hmd])
  · have hsc : ContinuousAt (fun q : DiskBundle F E × I => radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2|) q₀ := by
      have hnum : Continuous (fun q : DiskBundle F E × I =>
          min 1 ((1 - q.2.1) * max ‖q.1.1.2.1.1‖ |q.1.1.2.2| + q.2.1 * d q)) :=
        continuous_const.min (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (hv.norm.max hr.abs)).add ((continuous_subtype_val.comp continuous_snd).mul hd_cont))
      refine (hnum.continuousAt.div hd_cont.continuousAt hd0).congr ?_
      filter_upwards [(isOpen_ne.preimage hd_cont).mem_nhds hd0] with q hq
      have hq' : d q ≠ 0 := hq
      change min 1 ((1 - q.2.1) * max ‖q.1.1.2.1.1‖ |q.1.1.2.2| + q.2.1 * d q) / d q =
        radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2|
      simp only [radialScale, show Real.sqrt (‖q.1.1.2.1.1‖ ^ 2 + |q.1.1.2.2| ^ 2) = d q by simp [d, sq_abs],
        if_neg hq']
    exact hsc.smul hsnoc.continuousAt

private lemma continuous_thomLift_prod' {B F Y Z : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Z] {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Norm (E b)] {g : (DiskBundle F E ⊕ PUnit.{1}) × Z → Y} (hg : Continuous g)
    (hresp : ∀ z o₁ o₂, (thomSetoid F E).r o₁ o₂ → g (o₁, z) = g (o₂, z)) :
    Continuous (fun p : ThomSpace F E × Z => Quotient.liftOn p.1 (fun o => g (o, p.2)) (hresp p.2)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left hg

private def thetaRadialHomotopyOnMax {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(ThetaMaxProd θ × I, Mθ θ') :=
  let F := EuclideanSpace ℝ (Fin k) × ℝ
  let E := fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b
  let raw : (DiskBundle F E ⊕ PUnit.{1}) × I → Mθ θ' := fun p =>
    match p.1 with | Sum.inr _ => mthetaBase θ' | Sum.inl q => thomMk (thetaRadialDisk f (q, p.2))
  have hraw : Continuous raw := by
    let e : (DiskBundle F E ⊕ PUnit.{1}) × I ≃ₜ (DiskBundle F E × I) ⊕ (PUnit.{1} × I) :=
      Homeomorph.sumProdDistrib
    have hcomp : Continuous (raw ∘ e.symm) :=
      ((continuous_thetaRadialDisk f).sumElim continuous_const).congr fun x => by cases x <;> rfl
    simpa [Function.comp_def] using hcomp.comp e.continuous
  have hresp : ∀ (τ : I) o₁ o₂, (thomSetoid F E).r o₁ o₂ → raw (o₁, τ) = raw (o₂, τ) := fun τ o₁ o₂ h => by
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · have hbd : ∀ o, isThomBoundary o → raw (o, τ) = mthetaBase θ' := fun o ho => by
        cases o with
        | inr _ => rfl
        | inl p =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          change ‖radialScale τ ‖p.1.2.1.1‖ |p.1.2.2| • snocPad hNN' p.1.2.1.1 p.1.2.2‖ = 1
          rw [norm_radialScale_snocPad_eq]
          have hm1 : max ‖p.1.2.1.1‖ |p.1.2.2| = 1 := by
            have ho' : ‖p.1.2‖ = 1 := ho; rw [Prod.norm_def, Real.norm_eq_abs] at ho'; exact ho'
          have hmd : max ‖p.1.2.1.1‖ |p.1.2.2| ≤ Real.sqrt (‖p.1.2.1.1‖ ^ 2 + (p.1.2.2 : ℝ) ^ 2) := max_le
            ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1.2.2 : ℝ)])))
            ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_abs (p.1.2.2 : ℝ), sq_nonneg ‖p.1.2.1.1‖])))
          exact min_eq_left (by nlinarith [hm1, hmd, τ.2.1, τ.2.2])
      rw [hbd o₁ h₁, hbd o₂ h₂]
  ⟨fun p => Quotient.liftOn p.1 (fun o => raw (o, p.2)) (hresp p.2),
    continuous_thomLift_prod' hraw hresp⟩

/-- Radial homotopy `I × Σ Mθ θ → Mθ θ'` from `thetaStructMap f` (`τ = 0`) to `thetaClampStructMap f` (`τ = 1`). -/
def thetaRadialHomotopy {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(I × ReducedSuspension (Mθ θ) (mthetaBase θ), Mθ θ') :=
  (thetaRadialHomotopyOnMax f).comp
    ⟨fun p => (thomDirectSumRealHomeomorph.symm p.2, p.1),
      (thomDirectSumRealHomeomorph.symm.continuous.comp continuous_snd).prodMk continuous_fst⟩

/-- Clamped tangential Thom structure map `Σ Mθ θ → Mθ θ'`, linear inside the unit disk. -/
def thetaClampStructMap {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(ReducedSuspension (Mθ θ) (mthetaBase θ), Mθ θ') :=
  ⟨fun z => thetaRadialHomotopy f (1, z),
    (thetaRadialHomotopy f).continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp] lemma thetaClampStructMap_base {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    thetaClampStructMap f (suspBasepoint (mthetaBase θ)) = mthetaBase θ' := rfl

lemma thetaRadialHomotopy_zero {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (z : ReducedSuspension (Mθ θ) (mthetaBase θ)) :
    thetaRadialHomotopy f (0, z) = thetaStructMap f z := by
  refine Quotient.inductionOn z fun ⟨x, s⟩ => Quotient.inductionOn x fun o => ?_
  cases o with
  | inr _ => rfl
  | inl p =>
    change thomMk _ = thomMk _
    refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))))
    set v := p.1.2.1; set r : ℝ := 2 * s.1 - 1
    have hmax_le : max ‖v‖ |r| ≤ 1 := max_le p.2 (abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
    set d := Real.sqrt (‖v‖ ^ 2 + r ^ 2)
    have hcast : ∀ {P₁ P₂ : Grassmannian (k + 1) N'} (h : P₁ = P₂) (w : TautFiber (k + 1) N' P₁),
        (cast (congrArg (TautFiber (k + 1) N') h) w).1 = w.1 := by rintro _ _ rfl _; rfl
    refine Eq.trans ?_ (hcast (f.map_comp p.1.1).symm _).symm
    dsimp only [padThomMap, TangentialStructure.mthetaStabilizeHomeomorph,
      TangentialStructure.stabilizeTotalHomeomorph, withLpProdTotalHomeomorph,
      Homeomorph.symm, Equiv.symm, Homeomorph.coe_toEquiv]
    change radialScale 0 ‖v‖ |r| • snocPad hNN' v r =
      padEuclid hNN' ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc _ _))
    simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    split_ifs with h0
    · have hv0 : v = 0 := congrArg Subtype.val (congrArg Prod.fst h0)
      have hr0 : r = 0 := congrArg Prod.snd h0
      have hd0 : Real.sqrt (‖v‖ ^ 2 + |r| ^ 2) = 0 := by simp [hv0, hr0]
      simp only [radialScale, hd0, ↓reduceIte, zero_smul]
      ext i; simp only [padEuclid_apply, PiLp.zero_apply]; split_ifs with hi
      · refine Fin.lastCases (by simp) (fun _ => by simp; rfl) (⟨i.1, hi⟩ : Fin (N + 1))
      · rfl
    · have hd_ne : d ≠ 0 := fun hd0 => h0 <| by
        have hsq : ‖v‖ ^ 2 + r ^ 2 = 0 := by
          have := congrArg (· ^ 2) hd0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
        have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg r, norm_nonneg v])
        have hr0 : r = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
        exact Prod.ext (Subtype.ext hv0) hr0
      have hsc : radialScale 0 ‖v‖ |r| = max ‖v‖ |r| / d := by
        simp only [radialScale, show Real.sqrt (‖v‖ ^ 2 + |r| ^ 2) = d by simp [d, sq_abs], if_neg hd_ne]
        rw [show (0 : I).1 = 0 from rfl]; simpa using congrArg (· / d) (min_eq_right hmax_le)
      have hnorm_l2 : ‖WithLp.toLp 2 (p.1.2, r)‖ = d := by
        rw [WithLp.prod_norm_eq_of_L2]; simp [d, Real.norm_eq_abs, sq_abs]; rfl
      have hnorm_max : ‖(p.1.2, r)‖ = max ‖v‖ |r| := by rw [Prod.norm_def, Real.norm_eq_abs]; rfl
      rw [hsc, ← snocPad_smul]
      change padEuclid hNN' ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin N => ((max ‖v‖ |r| / d) • v) i) ((max ‖v‖ |r| / d) * r))) = _
      congr 1; apply PiLp.ext; intro i
      refine Fin.lastCases (by rw [← hnorm_max, ← hnorm_l2]; rfl) (fun _ => by rw [← hnorm_max, ← hnorm_l2]; rfl) i

lemma thetaClampStructMap_mk_lt {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle) (s : I)
    (hlt : ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2 < 1) :
    thetaClampStructMap f (suspMk (mthetaBase θ) (thomMk p) s) =
      thomMk ⟨Bundle.TotalSpace.mk (f.toFun p.1.1)
        ⟨snocPad hNN' p.1.2.1 (2 * s.1 - 1), by
          rw [f.map_comp p.1.1]
          exact padStabGr_mulVec_snocPad hNN' (θ.map p.1.1) p.1.2.1 (2 * s.1 - 1) p.1.2.2⟩,
        by change ‖snocPad hNN' p.1.2.1 (2 * s.1 - 1)‖ ≤ 1; rw [norm_snocPad]; exact Real.sqrt_le_one.mpr hlt.le⟩ := by
  change thomMk _ = thomMk _
  refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))))
  set d := Real.sqrt (‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2)
  have hd_lt : d < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hlt)
  by_cases hd0 : d = 0
  · have hsq : ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hd0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hv0 : p.1.2.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg (2 * s.1 - 1), norm_nonneg p.1.2.1])
    have hr0 : 2 * s.1 - 1 = 0 := by nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg (2 * s.1 - 1)]
    have hsn0 : snocPad hNN' p.1.2.1 (2 * s.1 - 1) = 0 := by
      ext i; simp only [snocPad, padEuclid_apply, hv0, hr0, PiLp.zero_apply]; split_ifs with hi
      · refine Fin.lastCases (by simp) (fun _ => by simp) (⟨i.1, hi⟩ : Fin (N + 1))
      · rfl
    change radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1) = _; simp [hsn0]
  · have hsc : radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| = 1 := by
      simp only [radialScale, show Real.sqrt (‖p.1.2.1‖ ^ 2 + |2 * s.1 - 1| ^ 2) = d by simp [d, sq_abs],
        if_neg hd0, show (1 : I).1 = 1 from rfl, sub_self, zero_mul, zero_add, one_mul,
        min_eq_right hd_lt.le, div_self hd0]
    change radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1) = _; rw [hsc, one_smul]

lemma thetaClampStructMap_mk_ge {k N N' : ℕ} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle) (s : I)
    (hge : 1 ≤ ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2) :
    thetaClampStructMap f (suspMk (mthetaBase θ) (thomMk p) s) = mthetaBase θ' := by
  change thomMk _ = mthetaBase θ'
  apply thomMk_eq_basepoint_of_norm_eq_one
  change ‖radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1)‖ = 1
  rw [norm_radialScale_snocPad_eq]
  simp only [show (1 : I).1 = 1 from rfl, sub_self, zero_mul, zero_add, one_mul]
  exact min_eq_left (Real.one_le_sqrt.mpr hge)

/-- Clamped half-smash structure map `Σ(X_+ ∧ Mθ θ) → X_+ ∧ Mθ θ'`. -/
def halfSmashClampStructMap (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(ReducedSuspension (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)),
      HalfSmash X (Mθ θ') (mthetaBase θ')) :=
  (halfSmashMap (ContinuousMap.id X) (thetaClampStructMap f) (thetaClampStructMap_base f)).comp
    (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ))

@[simp] lemma halfSmashClampStructMap_base (X : Type*) [TopologicalSpace X] {k N N' : ℕ}
    {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    halfSmashClampStructMap X f (suspBasepoint (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) =
      halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := rfl

@[simp] lemma halfSmashClampStructMap_suspMk_halfSmashMk (X : Type*) [TopologicalSpace X] {k N N' : ℕ}
    {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') (x : X) (y : Mθ θ) (s : I) :
    halfSmashClampStructMap X f (suspMk (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) (halfSmashMk x y) s) =
      halfSmashMk x (thetaClampStructMap f (suspMk (mthetaBase θ) y s)) := rfl

private lemma continuous_halfSmashLift_prod {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [LocallyCompactSpace Z] {y₀ : Y}
    {g : ((X × Y) ⊕ PUnit.{1}) × Z → W} (hg : Continuous g)
    (hresp : ∀ z o₁ o₂, (halfSmashSetoid X Y y₀).r o₁ o₂ → g (o₁, z) = g (o₂, z)) :
    Continuous (fun p : HalfSmash X Y y₀ × Z => Quotient.liftOn p.1 (fun o => g (o, p.2)) (hresp p.2)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left hg

private def halfSmashRadialHomotopy (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(I × ReducedSuspension (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)),
      HalfSmash X (Mθ θ') (mthetaBase θ')) :=
  let S := ReducedSuspension (Mθ θ) (mthetaBase θ)
  let raw : ((X × S) ⊕ PUnit.{1}) × I → HalfSmash X (Mθ θ') (mthetaBase θ') := fun q =>
    match q.1 with
    | Sum.inr _ => halfSmashBasepoint X (Mθ θ') (mthetaBase θ')
    | Sum.inl xs => halfSmashMk xs.1 (thetaRadialHomotopy f (q.2, xs.2))
  have hraw : Continuous raw := by
    let e : ((X × S) ⊕ PUnit.{1}) × I ≃ₜ ((X × S) × I) ⊕ (PUnit.{1} × I) := Homeomorph.sumProdDistrib
    have h1 : Continuous (fun q : (X × S) × I =>
        halfSmashMk (y₀ := mthetaBase θ') q.1.1 (thetaRadialHomotopy f (q.2, q.1.2))) :=
      continuous_halfSmashMk.comp ((continuous_fst.comp continuous_fst).prodMk
        ((thetaRadialHomotopy f).continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    have hcomp : Continuous (raw ∘ e.symm) := (h1.sumElim continuous_const).congr fun x => by cases x <;> rfl
    simpa [Function.comp_def] using hcomp.comp e.continuous
  have hresp : ∀ (t : I) o₁ o₂, (halfSmashSetoid X S (suspBasepoint (mthetaBase θ))).r o₁ o₂ →
      raw (o₁, t) = raw (o₂, t) := fun t o₁ o₂ h => by
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · have hbd : ∀ o, isHalfSmashBase (suspBasepoint (mthetaBase θ)) o →
          raw (o, t) = halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := fun o ho => by
        cases o with
        | inr _ => rfl
        | inl xs =>
          have : xs.2 = suspBasepoint (mthetaBase θ) := ho
          change halfSmashMk xs.1 (thetaRadialHomotopy f (t, xs.2)) = _
          rw [this]; exact halfSmashMk_base xs.1
      rw [hbd o₁ h₁, hbd o₂ h₂]
  let onHS : C(HalfSmash X S (suspBasepoint (mthetaBase θ)) × I, HalfSmash X (Mθ θ') (mthetaBase θ')) :=
    ⟨fun p => Quotient.liftOn p.1 (fun o => raw (o, p.2)) (hresp p.2),
      continuous_halfSmashLift_prod hraw hresp⟩
  onHS.comp ⟨fun p => (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ) p.2, p.1),
    ((suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ)).continuous.comp continuous_snd).prodMk continuous_fst⟩

/-- `halfSmashStructMap` and `halfSmashClampStructMap` induce the same map on `PointedHomotopyGroup`. -/
theorem inducedAddHom_halfSmashStructMap_eq_clamp (m : ℕ) [Nonempty (Fin m)]
    (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    inducedAddHom m (halfSmashStructMap X f) (halfSmashStructMap_base X f) =
      inducedAddHom m (halfSmashClampStructMap X f) (halfSmashClampStructMap_base X f) := by
  refine inducedAddHom_eq_of_homotopicRel m (halfSmashStructMap_base X f) (halfSmashClampStructMap_base X f)
    ⟨{ toContinuousMap := halfSmashRadialHomotopy X f
       map_zero_left := fun z => by
         induction z using Quotient.inductionOn with | h p =>
         rcases p with ⟨a, s⟩
         induction a using Quotient.inductionOn with | h o => cases o with
         | inr _ => rfl
         | inl xy =>
           change halfSmashMk xy.1 (thetaRadialHomotopy f (0, suspMk (mthetaBase θ) xy.2 s)) =
             halfSmashMk xy.1 (thetaStructMap f (suspMk (mthetaBase θ) xy.2 s))
           rw [thetaRadialHomotopy_zero]
       map_one_left := fun z => by
         induction z using Quotient.inductionOn with | h p =>
         rcases p with ⟨a, s⟩
         induction a using Quotient.inductionOn with | h o => cases o <;> rfl
       prop' := fun _ _ hz => by rw [Set.mem_singleton_iff.mp hz]; rfl }⟩

end ThetaRadial

/-! ### 2. Suspension Clamping for `thetaCollapseMapAt` -/

section SuspensionClamping

/-- Suspended clamped collapse map `ℝ^{n+k+1} → X_+ ∧ Mθ θ'` at radius `r ∈ (0, T.radius]`. -/
def suspThetaCollapseMapAt {n k N N' : ℕ} {hN : n + k ≤ N} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (r : ℝ) (hr0 : 0 < r) (hrle : r ≤ T.radius)
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    C(EuclideanSpace ℝ (Fin (n + k + 1)), HalfSmash X (Mθ θ') (mthetaBase θ')) where
  toFun z := halfSmashClampStructMap X f
    (suspMk (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) (thetaCollapseMapAt s T r hr0 hrle (splitInit z))
      (Set.projIcc 0 1 zero_le_one ((splitLast z / r + 1) / 2)))
  continuous_toFun := (halfSmashClampStructMap X f).continuous.comp <| continuous_quotient_mk'.comp <|
    ((thetaCollapseMapAt s T r hr0 hrle).continuous.comp splitInit.continuous).prodMk
      (continuous_projIcc.comp (((splitLast.continuous.div_const r).add continuous_const).div_const 2))

lemma suspThetaCollapseMapAt_support {n k N N' : ℕ} {hN : n + k ≤ N} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (r : ℝ) (hr0 : 0 < r) (hrle : r ≤ T.radius)
    (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    {z : EuclideanSpace ℝ (Fin (n + k + 1))}
    (hz : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k + 1))) (ptSupportRadius T + r + 1)) :
    suspThetaCollapseMapAt s T r hr0 hrle f z = halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := by
  have hge : ptSupportRadius T + r + 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hsplit : ‖z‖ ≤ ‖splitInit z‖ + |splitLast z| := by
    have hsq : ‖z‖ ^ 2 = ‖splitInit z‖ ^ 2 + |splitLast z| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp [splitInit, splitLast]
    nlinarith [norm_nonneg z, norm_nonneg (splitInit z), abs_nonneg (splitLast z)]
  change halfSmashClampStructMap X f (suspMk _ (thetaCollapseMapAt s T r hr0 hrle (splitInit z)) _) = _
  by_cases hy : ‖splitInit z‖ < ptSupportRadius T
  · rcases le_abs.mp (show r ≤ |splitLast z| by linarith) with hpos | hneg
    · have h1 : Set.projIcc 0 1 zero_le_one ((splitLast z / r + 1) / 2) = 1 :=
        Set.projIcc_of_right_le zero_le_one (by have : 1 ≤ splitLast z / r := (le_div_iff₀ hr0).mpr (by linarith); linarith)
      rw [h1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl
    · have h0 : Set.projIcc 0 1 zero_le_one ((splitLast z / r + 1) / 2) = 0 :=
        Set.projIcc_of_le_left zero_le_one (by have : splitLast z / r ≤ -1 := (div_le_iff₀ hr0).mpr (by linarith); linarith)
      rw [h0, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl
  · rw [thetaCollapseMapAt_eq_basepoint_outside_ball s T r hr0 hrle
      (by simpa [Metric.mem_ball, dist_zero_right] using hy), suspMk_eq_basepoint (Or.inl rfl)]; rfl

/-- Clamping the suspension coordinate identifies `halfSmashClampStructMap ∘ Σ(thetaPtHomotopyClassAt)`
with the ball-supported class of `suspThetaCollapseMapAt`. -/
theorem inducedAddHom_halfSmashClamp_susp_eq {n k N N' : ℕ} [Nonempty (Fin (n + k))]
    {hN : n + k ≤ N} {hNN' : N + 1 ≤ N'} {θ : TangentialStructure k N}
    {θ' : TangentialStructure (k + 1) N'} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (r : ℝ) (hr0 : 0 < r) (hrle : r ≤ T.radius)
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    inducedAddHom (n + k + 1) (halfSmashClampStructMap X f) (halfSmashClampStructMap_base X f)
        (suspHomotopyHom (n + k) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
          (thetaPtHomotopyClassAt s T r hr0 hrle)) =
      homotopyGroupClassOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrle f)
        (halfSmashBasepoint X (Mθ θ') (mthetaBase θ')) (ptSupportRadius T + r + 1)
        (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrle f hz) := by
  let p := pointedMapEquivGenLoop (n + k) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
    (extendOfBallSupport (thetaCollapseMapAt s T r hr0 hrle) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
      (ptSupportRadius T) (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T r hr0 hrle hy))
  let q := pointedMapEquivGenLoop (n + k + 1) (halfSmashBasepoint X (Mθ θ') (mthetaBase θ'))
    (extendOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrle f)
      (halfSmashBasepoint X (Mθ θ') (mthetaBase θ')) (ptSupportRadius T + r + 1)
      (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrle f hz))
  let hseg : I × I → I := fun ⟨τ, u⟩ =>
    ⟨(1 - τ.1) * u.1 + τ.1 * (StableHomotopy.clampUnit r hr0 u).1,
      by nlinarith [τ.2.1, τ.2.2, u.2.1, (StableHomotopy.clampUnit r hr0 u).2.1],
      by nlinarith [τ.2.1, τ.2.2, u.2.2, (StableHomotopy.clampUnit r hr0 u).2.2]⟩
  have hseg_cont : Continuous hseg := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((StableHomotopy.clampUnit r hr0).continuous.comp continuous_snd)))) _
  apply congrArg Additive.ofMul; apply Quotient.sound
  refine ⟨{ toFun := fun st => halfSmashClampStructMap X f
              (suspMk _ (p (fun i : Fin (n + k) => st.2 i.castSucc)) (hseg (st.1, st.2 (Fin.last (n + k)))))
            continuous_toFun := (halfSmashClampStructMap X f).continuous.comp <| continuous_quotient_mk'.comp <|
              (p.1.continuous.comp (continuous_pi fun i : Fin (n + k) => (continuous_apply i.castSucc).comp continuous_snd)).prodMk
                (hseg_cont.comp (continuous_fst.prodMk ((continuous_apply (Fin.last (n + k))).comp continuous_snd)))
            map_zero_left := fun t => by
              change halfSmashClampStructMap X f (suspMk _ (p (fun i => t i.castSucc)) (hseg (0, t (Fin.last (n + k))))) =
                halfSmashClampStructMap X f (suspMk _ (p (fun i => t i.castSucc)) (t (Fin.last (n + k))))
              rw [show hseg (0, t (Fin.last (n + k))) = t (Fin.last (n + k)) from Subtype.ext (by simp [hseg])]
            map_one_left := fun t => by
              change halfSmashClampStructMap X f (suspMk _ (p (fun i => t i.castSucc)) (hseg (1, t (Fin.last (n + k))))) = q t
              rw [show hseg (1, t (Fin.last (n + k))) = StableHomotopy.clampUnit r hr0 (t (Fin.last (n + k))) from
                Subtype.ext (by simp [hseg])]
              by_cases hbd : t ∈ Cube.boundary (Fin (n + k + 1))
              · have hq0 : q t = halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := q.2 t hbd
                rw [hq0]; rcases hbd with ⟨j, hj⟩
                refine Fin.lastCases (fun h => h.elim
                  (fun h0 => by rw [h0, clampUnit_zero, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl)
                  (fun h1 => by rw [h1, clampUnit_one, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl))
                  (fun i hi => by
                    have hp0 : p (fun a : Fin (n + k) => t a.castSucc) = _ := p.2 _ ⟨i, hi⟩
                    rw [hp0, suspMk_eq_basepoint (Or.inl rfl)]; rfl) j hj
              · have hbd' : (fun i : Fin (n + k) => t i.castSucc) ∉ Cube.boundary (Fin (n + k)) :=
                  fun ⟨i, hi⟩ => hbd ⟨i.castSucc, hi⟩
                have hs0 : t (Fin.last (n + k)) ≠ 0 := fun h => hbd ⟨Fin.last (n + k), Or.inl h⟩
                have hs1 : t (Fin.last (n + k)) ≠ 1 := fun h => hbd ⟨Fin.last (n + k), Or.inr h⟩
                have hpt : p (fun i : Fin (n + k) => t i.castSucc) =
                    thetaCollapseMapAt s T r hr0 hrle (splitInit (cubeInteriorToEuclidean (n + k + 1) t)) := by
                  have hcs : cubeToSphere (n + k) (fun i => t i.castSucc) =
                      onePointEuclideanHomeoSphere (n + k) (cubeInteriorToEuclidean (n + k) (fun i => t i.castSucc)) := by
                    simp [cubeToSphere, cubeToOnePoint, hbd']
                  change extendOfBallSupport (thetaCollapseMapAt s T r hr0 hrle)
                    (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) (ptSupportRadius T)
                    (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T r hr0 hrle hy)
                    (cubeToSphere (n + k) (fun i => t i.castSucc)) = _
                  rw [hcs]
                  exact (extendOfCompactSupport_apply_coe _ _ _ _ _).trans
                    (congrArg (thetaCollapseMapAt s T r hr0 hrle) rfl)
                have hqt : q t = suspThetaCollapseMapAt s T r hr0 hrle f (cubeInteriorToEuclidean (n + k + 1) t) := by
                  have hcs : cubeToSphere (n + k + 1) t =
                      onePointEuclideanHomeoSphere (n + k + 1) (cubeInteriorToEuclidean (n + k + 1) t) := by
                    simp [cubeToSphere, cubeToOnePoint, hbd]
                  change extendOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrle f)
                    (halfSmashBasepoint X (Mθ θ') (mthetaBase θ')) (ptSupportRadius T + r + 1)
                    (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrle f hz)
                    (cubeToSphere (n + k + 1) t) = _
                  rw [hcs]; exact extendOfCompactSupport_apply_coe _ _ _ _ _
                rw [hpt, hqt]; simp only [suspThetaCollapseMapAt, ContinuousMap.coe_mk, StableHomotopy.clampUnit,
                  if_neg hs0, if_neg hs1]; rfl
            prop' := fun τ t ⟨j, hj⟩ => by
              change halfSmashClampStructMap X f (suspMk _ (p (fun i => t i.castSucc)) (hseg (τ, t (Fin.last (n + k))))) =
                halfSmashClampStructMap X f (suspMk _ (p (fun i => t i.castSucc)) (t (Fin.last (n + k))))
              refine Fin.lastCases (fun h => h.elim
                (fun h0 => by
                  rw [h0, show hseg (τ, 0) = 0 from Subtype.ext (by simp [hseg]), suspMk_eq_basepoint (Or.inr (Or.inl rfl))])
                (fun h1 => by
                  rw [h1, show hseg (τ, 1) = 1 from Subtype.ext (by simp [hseg]), suspMk_eq_basepoint (Or.inr (Or.inr rfl))]))
                (fun i hi => by
                  have hp0 : p (fun a : Fin (n + k) => t a.castSucc) = _ := p.2 _ ⟨i, hi⟩
                  rw [hp0, suspMk_eq_basepoint (Or.inl rfl), suspMk_eq_basepoint (Or.inl rfl)]) j hj }⟩

end SuspensionClamping

end SymmetryPhysics.Topology.GeometricBordism.Theta
