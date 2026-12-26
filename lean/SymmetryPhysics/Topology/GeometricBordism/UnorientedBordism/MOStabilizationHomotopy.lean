/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.StableHomotopyCore
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomInverse

/-!
# Radial Unrescaling and Suspension Clamping for `MO`

Bridges the sequential spectrum structure map `moStructMap k N N' hNN' : Σ MO(k, N) → MO(k + 1, N')`
to an explicit ball-supported collapse map `suspCollapseBallSupported T hN hNN'` on `ℝ^{n+k+1}`:

1. **Radial unrescaling (`inducedAddHom_moStructMap_eq_clamp`):** pointed homotopy `radialHomotopy`
   deforming `moStructMap` into the linear-on-the-open-disk map `clampStructMap`.
2. **Suspension clamping (`inducedAddHom_clamp_susp_eq`):** rel-boundary homotopy on the cube
   `I^{n+k+1}` identifying `clampStructMap ∘ Σ(ptCollapseMap T)` with the ball-supported map
   `suspCollapseBallSupported T hN hNN'`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

/-! ### 1. Radial Unrescaling Homotopy on `Σ MO(k, N) → MO(k + 1, N')` -/

section RadialHomotopy

/-- Embed `(v, r) ∈ ℝ^N × ℝ` into `ℝ^{N'}` (`N + 1 ≤ N'`) by appending `r` at index `N` and zeros. -/
def snocPad {N N' : ℕ} (hNN' : N + 1 ≤ N') (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    EuclideanSpace ℝ (Fin N') :=
  padEuclid hNN' ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc (fun i : Fin N => v i) r))

lemma snocPad_smul {N N' : ℕ} (hNN' : N + 1 ≤ N') (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    snocPad hNN' (c • v) (c * r) = c • snocPad hNN' v r := by
  ext i; simp only [snocPad, padEuclid_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with hi
  · refine Fin.lastCases (by simp) (fun j => by simp) (⟨i.1, hi⟩ : Fin (N + 1))
  · simp

lemma norm_snocPad {N N' : ℕ} (hNN' : N + 1 ≤ N') (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ‖snocPad hNN' v r‖ = Real.sqrt (‖v‖ ^ 2 + r ^ 2) := by
  rw [snocPad, norm_padEuclid]
  have hsq : ‖(EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc (fun i : Fin N => v i) r)‖ ^ 2 =
      ‖v‖ ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma padStabGr_mulVec_snocPad {k N N' : ℕ} (hNN' : N + 1 ≤ N') (P : Grassmannian k N)
    (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) (hv : P.1 *ᵥ v = v) :
    (padGr hNN' (stabilizeGr P)).1 *ᵥ snocPad hNN' v r = snocPad hNN' v r := by
  refine padGr_mulVec_padEuclid hNN' (stabilizeGr P) _ ?_
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases (by simp [stabilizeGr]) (fun j => ?_) i
  simpa [stabilizeGr, Matrix.mulVec, dotProduct] using congrFun hv j

/-- Continuous radial scaling factor interpolating `max a b / √(a² + b²)` (`τ = 0`) to
`min 1 √(a² + b²) / √(a² + b²)` (`τ = 1`). -/
def radialScale (τ : I) (a b : ℝ) : ℝ :=
  let d := Real.sqrt (a ^ 2 + b ^ 2)
  if d = 0 then 0 else min 1 ((1 - τ.1) * max a b + τ.1 * d) / d

private lemma norm_radialScale_snocPad {N N' : ℕ} (hNN' : N + 1 ≤ N') (τ : I)
    (v : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ‖radialScale τ ‖v‖ |r| • snocPad hNN' v r‖ =
      min 1 ((1 - τ.1) * max ‖v‖ |r| + τ.1 * Real.sqrt (‖v‖ ^ 2 + r ^ 2)) := by
  set d := Real.sqrt (‖v‖ ^ 2 + r ^ 2)
  have hd_eq : Real.sqrt (‖v‖ ^ 2 + |r| ^ 2) = d := by simp [d, sq_abs]
  have hm_nn : 0 ≤ (1 - τ.1) * max ‖v‖ |r| + τ.1 * d := by
    have h1 : 0 ≤ max ‖v‖ |r| := le_trans (norm_nonneg v) (le_max_left _ _)
    have h2 : 0 ≤ d := Real.sqrt_nonneg _
    nlinarith [τ.2.1, τ.2.2]
  by_cases hd0 : d = 0
  · have hsq : ‖v‖ ^ 2 + r ^ 2 = 0 := by
      have := congrArg (· ^ 2) hd0
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg r, norm_nonneg v])
    have hr0 : r = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
    simp [radialScale, hd0, hv0, hr0]
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    rw [norm_smul, norm_snocPad, Real.norm_eq_abs]
    simp only [radialScale, hd_eq, if_neg hd0]
    rw [abs_of_nonneg (div_nonneg (le_min zero_le_one hm_nn) hd_pos.le), div_mul_cancel₀ _ hd0]

/-- Unoriented max-norm product Thom space `Th(γ_{k,N} ⊕_∞ ℝ)`. -/
private abbrev MaxProdThom (k N : ℕ) : Type :=
  ThomSpace (EuclideanSpace ℝ (Fin k) × ℝ)
    (fun b => (unorientedStructure k N).tautBundle b × Bundle.Trivial (unorientedStructure k N).B ℝ b)

/-- Homeomorphism `Σ MO(k, N) ≃ₜ MaxProdThom k N`. -/
private def suspToMaxProdHomeo (k N : ℕ) :
    ReducedSuspension (MO k N) (moBase k N) ≃ₜ MaxProdThom k N :=
  let θ := unorientedStructure k N
  let e0 := mthetaUnorientedHomeomorph k N
  let eS : ReducedSuspension (MO k N) (moBase k N) ≃ₜ ReducedSuspension (Mθ θ) (mthetaBase θ) :=
    { toFun := suspMap ⟨e0.symm, e0.symm.continuous⟩ rfl
      invFun := suspMap ⟨e0, e0.continuous⟩ rfl
      left_inv := fun z => Quotient.inductionOn z fun ⟨x, s⟩ =>
        congrArg (fun y => suspMk (moBase k N) y s) (e0.apply_symm_apply x)
      right_inv := fun z => Quotient.inductionOn z fun ⟨x, s⟩ =>
        congrArg (fun y => suspMk (mthetaBase θ) y s) (e0.symm_apply_apply x)
      continuous_toFun := (suspMap _ _).continuous
      continuous_invFun := (suspMap _ _).continuous }
  eS.trans thomDirectSumRealHomeomorph.symm

private def radialHomotopyDisk {k N N' : ℕ} (hNN' : N + 1 ≤ N')
    (q : DiskBundle (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun b => (unorientedStructure k N).tautBundle b × Bundle.Trivial (unorientedStructure k N).B ℝ b) × I) :
    DiskBundle (EuclideanSpace ℝ (Fin (k + 1))) (TautFiber (k + 1) N') :=
  let w := radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2| • snocPad hNN' q.1.1.2.1.1 q.1.1.2.2
  ⟨Bundle.TotalSpace.mk (padGr hNN' (stabilizeGr q.1.1.1))
    ⟨w, by
      change (padGr hNN' (stabilizeGr q.1.1.1)).1 *ᵥ (radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2| •
        (snocPad hNN' q.1.1.2.1.1 q.1.1.2.2 : Fin N' → ℝ)) = _
      rw [Matrix.mulVec_smul, padStabGr_mulVec_snocPad hNN' q.1.1.1 q.1.1.2.1.1 q.1.1.2.2 q.1.1.2.1.2]; rfl⟩,
   by change ‖w‖ ≤ 1; rw [norm_radialScale_snocPad]; exact min_le_left _ _⟩

private lemma continuous_radialHomotopyDisk {k N N' : ℕ} (hNN' : N + 1 ≤ N') :
    Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k) × ℝ)
      (fun b => (unorientedStructure k N).tautBundle b × Bundle.Trivial (unorientedStructure k N).B ℝ b) × I =>
      thomMk (radialHomotopyDisk hNN' q)) := by
  let θ := unorientedStructure k N
  let F := EuclideanSpace ℝ (Fin k) × ℝ
  let E := fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b
  refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
  rw [(isInducing_tautEmbed (k + 1) N').continuous_iff]
  have hdiag := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) θ.tautBundle ℝ
    (Bundle.Trivial θ.B ℝ)).continuous.comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : DiskBundle F E × I → DiskBundle F E)))
  have hP : Continuous (fun q : DiskBundle F E × I => q.1.1.1) :=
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
  refine (((padGr hNN').comp (stabilizeGrMap k N)).continuous.comp hP).prodMk ?_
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
    rw [norm_radialScale_snocPad]
    have hmd : max ‖q.1.1.2.1.1‖ |q.1.1.2.2| ≤ d q := max_le
      ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
      ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_abs (q.1.1.2.2 : ℝ)])))
    have hle : (1 - q.2.1) * max ‖q.1.1.2.1.1‖ |q.1.1.2.2| + q.2.1 * d q ≤ d q := by
      have hq1 : 0 ≤ 1 - q.2.1 := sub_nonneg.mpr q.2.2.2
      nlinarith [hq1, hmd]
    exact (min_le_right _ _).trans hle
  · have hsc : ContinuousAt (fun q : DiskBundle F E × I => radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2|) q₀ := by
      have hnum : Continuous (fun q : DiskBundle F E × I =>
          min 1 ((1 - q.2.1) * max ‖q.1.1.2.1.1‖ |q.1.1.2.2| + q.2.1 * d q)) :=
        continuous_const.min (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (hv.norm.max hr.abs)).add ((continuous_subtype_val.comp continuous_snd).mul hd_cont))
      refine (hnum.continuousAt.div hd_cont.continuousAt hd0).congr ?_
      filter_upwards [(isOpen_ne.preimage hd_cont).mem_nhds hd0] with q hq
      have hq' : d q ≠ 0 := hq
      have hdq : Real.sqrt (‖q.1.1.2.1.1‖ ^ 2 + |q.1.1.2.2| ^ 2) = d q := by simp [d, sq_abs]
      change min 1 ((1 - q.2.1) * max ‖q.1.1.2.1.1‖ |q.1.1.2.2| + q.2.1 * d q) / d q =
        radialScale q.2 ‖q.1.1.2.1.1‖ |q.1.1.2.2|
      simp only [radialScale, hdq, if_neg hq']
    exact hsc.smul hsnoc.continuousAt

private lemma continuous_thomLift_prod {B F Y Z : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Z] {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Norm (E b)] {f : (DiskBundle F E ⊕ PUnit.{1}) × Z → Y} (hf : Continuous f)
    (hresp : ∀ z o₁ o₂, (thomSetoid F E).r o₁ o₂ → f (o₁, z) = f (o₂, z)) :
    Continuous (fun p : ThomSpace F E × Z => Quotient.liftOn p.1 (fun o => f (o, p.2)) (hresp p.2)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left hf

private def radialHomotopyOnMax (k N N' : ℕ) (hNN' : N + 1 ≤ N') :
    C(MaxProdThom k N × I, MO (k + 1) N') :=
  let θ := unorientedStructure k N
  let F := EuclideanSpace ℝ (Fin k) × ℝ
  let E := fun b => θ.tautBundle b × Bundle.Trivial θ.B ℝ b
  let raw : (DiskBundle F E ⊕ PUnit.{1}) × I → MO (k + 1) N' := fun p =>
    match p.1 with | Sum.inr _ => moBase (k + 1) N' | Sum.inl q => thomMk (radialHomotopyDisk hNN' (q, p.2))
  have hraw_cont : Continuous raw := by
    let e : (DiskBundle F E ⊕ PUnit.{1}) × I ≃ₜ (DiskBundle F E × I) ⊕ (PUnit.{1} × I) :=
      Homeomorph.sumProdDistrib
    have hcomp : Continuous (raw ∘ e.symm) :=
      ((continuous_radialHomotopyDisk hNN').sumElim continuous_const).congr fun x => by cases x <;> rfl
    simpa [Function.comp_def] using hcomp.comp e.continuous
  have hresp : ∀ (τ : I) o₁ o₂, (thomSetoid F E).r o₁ o₂ → raw (o₁, τ) = raw (o₂, τ) := fun τ o₁ o₂ h => by
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · have hbd : ∀ o, isThomBoundary o → raw (o, τ) = moBase (k + 1) N' := fun o ho => by
        cases o with
        | inr _ => rfl
        | inl p =>
          apply thomMk_eq_basepoint_of_norm_eq_one
          change ‖radialScale τ ‖p.1.2.1.1‖ |p.1.2.2| • snocPad hNN' p.1.2.1.1 p.1.2.2‖ = 1
          rw [norm_radialScale_snocPad]
          have hm1 : max ‖p.1.2.1.1‖ |p.1.2.2| = 1 := by
            have ho' : ‖p.1.2‖ = 1 := ho
            rw [Prod.norm_def, Real.norm_eq_abs] at ho'; exact ho'
          have hmd : max ‖p.1.2.1.1‖ |p.1.2.2| ≤ Real.sqrt (‖p.1.2.1.1‖ ^ 2 + (p.1.2.2 : ℝ) ^ 2) := max_le
            ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
            ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_abs (p.1.2.2 : ℝ)])))
          exact min_eq_left (by nlinarith [hm1, hmd, τ.2.1, τ.2.2])
      rw [hbd o₁ h₁, hbd o₂ h₂]
  ⟨fun p => Quotient.liftOn p.1 (fun o => raw (o, p.2)) (hresp p.2),
    continuous_thomLift_prod hraw_cont hresp⟩

/-- Radial homotopy `I × Σ MO(k, N) → MO(k + 1, N')` from `moStructMap` (`τ = 0`) to `clampStructMap` (`τ = 1`). -/
def radialHomotopy (k N N' : ℕ) (hNN' : N + 1 ≤ N') :
    C(I × ReducedSuspension (MO k N) (moBase k N), MO (k + 1) N') :=
  (radialHomotopyOnMax k N N' hNN').comp
    ⟨fun p => (suspToMaxProdHomeo k N p.2, p.1),
      ((suspToMaxProdHomeo k N).continuous.comp continuous_snd).prodMk continuous_fst⟩

/-- Clamped unoriented Thom structure map `Σ MO(k, N) → MO(k + 1, N')` (linear inside the unit disk). -/
def clampStructMap (k N N' : ℕ) (hNN' : N + 1 ≤ N') :
    C(ReducedSuspension (MO k N) (moBase k N), MO (k + 1) N') :=
  ⟨fun z => radialHomotopy k N N' hNN' (1, z),
    (radialHomotopy k N N' hNN').continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp] lemma clampStructMap_base (k N N' : ℕ) (hNN' : N + 1 ≤ N') :
    clampStructMap k N N' hNN' (suspBasepoint (moBase k N)) = moBase (k + 1) N' := rfl

lemma radialHomotopy_zero (k N N' : ℕ) (hNN' : N + 1 ≤ N')
    (z : ReducedSuspension (MO k N) (moBase k N)) :
    radialHomotopy k N N' hNN' (0, z) = moStructMap k N N' hNN' z := by
  refine Quotient.inductionOn z fun ⟨x, s⟩ => Quotient.inductionOn x fun o => ?_
  cases o with
  | inr _ => rfl
  | inl p =>
    change thomMk _ = thomMk _
    apply congrArg thomMk; apply Subtype.ext; refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
    set v := p.1.2.1; set r : ℝ := 2 * s.1 - 1
    have hmax_le : max ‖v‖ |r| ≤ 1 := max_le p.2 (abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
    have hmin : min 1 ((1 - (0 : ℝ)) * max ‖v‖ |r| + 0 * Real.sqrt (‖v‖ ^ 2 + r ^ 2)) = max ‖v‖ |r| := by
      simpa using min_eq_right hmax_le
    set d := Real.sqrt (‖v‖ ^ 2 + r ^ 2)
    dsimp only [radialHomotopyDisk, TangentialHom.liftTotal, Bundle.Pullback.lift,
      withLpProdTotalHomeomorph, TangentialStructure.stabilizeTotalHomeomorph]
    change radialScale 0 ‖v‖ |r| • snocPad hNN' v r =
      padEuclid hNN' ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc _ _))
    dsimp only [Homeomorph.symm, Equiv.symm, Homeomorph.coe_toEquiv]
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
          have := congrArg (· ^ 2) hd0
          rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
        have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖, sq_nonneg r, norm_nonneg v])
        have hr0 : r = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
        exact Prod.ext (Subtype.ext hv0) hr0
      have hsc : radialScale 0 ‖v‖ |r| = max ‖v‖ |r| / d := by
        simp only [radialScale, show Real.sqrt (‖v‖ ^ 2 + |r| ^ 2) = d by simp [d, sq_abs], if_neg hd_ne]
        rw [show (0 : I).1 = 0 from rfl, hmin]
      have hnorm_l2 : ‖WithLp.toLp 2 (p.1.2, r)‖ = d := by
        rw [WithLp.prod_norm_eq_of_L2]
        change Real.sqrt (‖v‖ ^ 2 + ‖r‖ ^ 2) = Real.sqrt (‖v‖ ^ 2 + r ^ 2)
        simp [Real.norm_eq_abs, sq_abs]
      have hnorm_max : ‖(p.1.2, r)‖ = max ‖v‖ |r| := by
        rw [Prod.norm_def, Real.norm_eq_abs]; rfl
      rw [hsc, ← snocPad_smul]
      change padEuclid hNN' ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin N => ((max ‖v‖ |r| / d) • v) i) ((max ‖v‖ |r| / d) * r))) = _
      congr 1; apply PiLp.ext; intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [← hnorm_max, ← hnorm_l2]; rfl
      · rw [← hnorm_max, ← hnorm_l2]; rfl

/-- `moStructMap` and `clampStructMap` induce the exact same homomorphism on `PointedHomotopyGroup`. -/
theorem inducedAddHom_moStructMap_eq_clamp (m : ℕ) [Nonempty (Fin m)] (k N N' : ℕ) (hNN' : N + 1 ≤ N') :
    inducedAddHom m (moStructMap k N N' hNN') (moStructMap_base k N N' hNN') =
      inducedAddHom m (clampStructMap k N N' hNN') (clampStructMap_base k N N' hNN') :=
  inducedAddHom_eq_of_homotopicRel m (moStructMap_base k N N' hNN') (clampStructMap_base k N N' hNN')
    ⟨{ toContinuousMap := radialHomotopy k N N' hNN'
       map_zero_left := radialHomotopy_zero k N N' hNN'
       map_one_left := fun _ => rfl
       prop' := fun _ _ hz => by cases hz; rfl }⟩

lemma clampStructMap_mk_lt {k N N' : ℕ} (hNN' : N + 1 ≤ N')
    (p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) (s : I)
    (hlt : ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2 < 1) :
    clampStructMap k N N' hNN' (suspMk (moBase k N) (thomMk p) s) =
      thomMk ⟨Bundle.TotalSpace.mk (padGr hNN' (stabilizeGr p.1.1))
        ⟨snocPad hNN' p.1.2.1 (2 * s.1 - 1),
          padStabGr_mulVec_snocPad hNN' p.1.1 p.1.2.1 (2 * s.1 - 1) p.1.2.2⟩,
        by change ‖snocPad hNN' p.1.2.1 (2 * s.1 - 1)‖ ≤ 1
           rw [norm_snocPad]; exact Real.sqrt_le_one.mpr hlt.le⟩ := by
  change thomMk _ = thomMk _
  apply congrArg thomMk; apply Subtype.ext; refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
  set d := Real.sqrt (‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2)
  have hd_lt : d < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hlt)
  by_cases hd0 : d = 0
  · have hsq : ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hd0
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hv0 : p.1.2.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg (2 * s.1 - 1), norm_nonneg p.1.2.1])
    have hr0 : 2 * s.1 - 1 = 0 := by nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg (2 * s.1 - 1)]
    have hsn0 : snocPad hNN' p.1.2.1 (2 * s.1 - 1) = 0 := by
      ext i; simp only [snocPad, padEuclid_apply, hv0, hr0, PiLp.zero_apply]; split_ifs with hi
      · refine Fin.lastCases (by simp) (fun _ => by simp) (⟨i.1, hi⟩ : Fin (N + 1))
      · rfl
    change radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1) = _
    simp [hsn0]
  · have hsc : radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| = 1 := by
      simp only [radialScale, show Real.sqrt (‖p.1.2.1‖ ^ 2 + |2 * s.1 - 1| ^ 2) = d by simp [d, sq_abs],
        if_neg hd0, show (1 : I).1 = 1 from rfl, sub_self, zero_mul, zero_add, one_mul,
        min_eq_right hd_lt.le, div_self hd0]
    change radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1) = _
    rw [hsc, one_smul]

lemma clampStructMap_mk_ge {k N N' : ℕ} (hNN' : N + 1 ≤ N')
    (p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) (s : I)
    (hge : 1 ≤ ‖p.1.2.1‖ ^ 2 + (2 * s.1 - 1) ^ 2) :
    clampStructMap k N N' hNN' (suspMk (moBase k N) (thomMk p) s) = moBase (k + 1) N' := by
  change thomMk _ = moBase (k + 1) N'
  apply thomMk_eq_basepoint_of_norm_eq_one
  change ‖radialScale 1 ‖p.1.2.1‖ |2 * s.1 - 1| • snocPad hNN' p.1.2.1 (2 * s.1 - 1)‖ = 1
  rw [norm_radialScale_snocPad]
  simp only [show (1 : I).1 = 1 from rfl, sub_self, zero_mul, zero_add, one_mul]
  exact min_eq_left (Real.one_le_sqrt.mpr hge)

end RadialHomotopy

/-! ### 2. Suspension Clamping Homotopy and Ball-Supported Collapse Map -/

section SuspensionClamping

/-- Projection `ℝ^{m+1} →L[ℝ] ℝ^m` onto the first `m` coordinates. -/
def splitInit {m : ℕ} : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (EuclideanSpace.equiv (Fin m) ℝ).symm fun i => z i.castSucc
      map_add' := fun _ _ => PiLp.ext fun _ => rfl
      map_smul' := fun _ _ => PiLp.ext fun _ => rfl }

/-- Projection `ℝ^{m+1} →L[ℝ] ℝ` onto the last coordinate. -/
def splitLast {m : ℕ} : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last m)

/-- Inclusion `ℝ^m × ℝ →L[ℝ] ℝ^{m+1}` via `Fin.snoc`. -/
def snocCLM {m : ℕ} : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.snoc (fun i => p.1 i) p.2)
      map_add' := fun _ _ => PiLp.ext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
      map_smul' := fun _ _ => PiLp.ext fun i => Fin.lastCases (by simp) (fun _ => by simp) i }

@[simp] lemma splitInit_snocCLM {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    splitInit (snocCLM (y, u)) = y := PiLp.ext fun i => by simp [splitInit, snocCLM]

@[simp] lemma splitLast_snocCLM {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    splitLast (snocCLM (y, u)) = u := by simp [splitLast, snocCLM]

/-- Continuous clamped reparametrization `I → I` sending `(0, 1)` to `[-R, R] → [0, 1]` via
`openUnitToReal`. -/
def clampUnit (R : ℝ) (hR : 0 < R) : C(I, I) where
  toFun s := if s = 0 then 0 else if s = 1 then 1 else
    Set.projIcc 0 1 zero_le_one ((openUnitToReal s.1 / R + 1) / 2)
  continuous_toFun := by
    let f : I → I := fun s => if s = 0 then 0 else if s = 1 then 1 else
      Set.projIcc 0 1 zero_le_one ((openUnitToReal s.1 / R + 1) / 2)
    rw [continuous_iff_continuousAt]; intro s₀
    have hopen_lt : ∀ s : I, (0 : ℝ) < s.1 → s.1 < 1 / (2 * (1 + R)) → openUnitToReal s.1 < -R := by
      intro s hs0 hs1
      have hmul : 2 * s.1 * (1 + R) < 1 := by
        have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + R))).mp hs1; linarith
      have h2s : 2 * s.1 < 1 := by nlinarith
      have habs : |2 * s.1 - 1| = 1 - 2 * s.1 := by rw [abs_of_neg (by linarith)]; ring
      unfold openUnitToReal; rw [habs, show 1 - (1 - 2 * s.1) = 2 * s.1 by ring, div_lt_iff₀ (by linarith)]
      nlinarith
    have hopen_gt : ∀ s : I, 1 - 1 / (2 * (1 + R)) < s.1 → s.1 < 1 → R < openUnitToReal s.1 := by
      intro s hs0 hs1
      have hmul : 2 * (1 - s.1) * (1 + R) < 1 := by
        have h : 1 - s.1 < 1 / (2 * (1 + R)) := by linarith
        have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + R))).mp h; linarith
      have h2s : 2 * (1 - s.1) < 1 := by nlinarith
      have habs : |2 * s.1 - 1| = 2 * s.1 - 1 := abs_of_pos (by linarith)
      unfold openUnitToReal; rw [habs, show 1 - (2 * s.1 - 1) = 2 * (1 - s.1) by ring, lt_div_iff₀ (by linarith)]
      nlinarith
    by_cases hs0 : s₀ = 0
    · subst hs0; refine (continuousAt_const (y := (0 : I))).congr ?_
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show ((0 : I) : ℝ) < 1 / (2 * (1 + R)) by positivity)] with s hs
      by_cases h0 : s = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < s.1 := lt_of_le_of_ne s.2.1 (fun h => h0 (Subtype.ext h.symm))
        have hlt1 : s.1 < 1 := lt_trans hs ((div_lt_one (by positivity)).mpr (by linarith))
        have h1 : s ≠ 1 := fun h => ne_of_lt hlt1 (congrArg Subtype.val h)
        have hle0 : (openUnitToReal s.1 / R + 1) / 2 ≤ 0 := by
          have := hopen_lt s hpos hs; have : openUnitToReal s.1 / R < -1 := (div_lt_iff₀ hR).mpr (by linarith); linarith
        simp [h0, h1, Set.projIcc_of_le_left zero_le_one hle0]
    · by_cases hs1 : s₀ = 1
      · subst hs1; refine (continuousAt_const (y := (1 : I))).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds
          (show 1 - 1 / (2 * (1 + R)) < ((1 : I) : ℝ) by
            have hposR : (0 : ℝ) < 1 / (2 * (1 + R)) := by positivity
            change 1 - 1 / (2 * (1 + R)) < 1; linarith)] with s hs
        by_cases h1 : s = 1
        · simp [h1]
        · have hlt1 : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => h1 (Subtype.ext h))
          have hpos : (0 : ℝ) < s.1 := lt_trans (by
            have : 1 / (2 * (1 + R)) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith) hs
          have h0 : s ≠ 0 := fun h => ne_of_gt hpos (congrArg Subtype.val h)
          have hge1 : 1 ≤ (openUnitToReal s.1 / R + 1) / 2 := by
            have := hopen_gt s hs hlt1; have : 1 < openUnitToReal s.1 / R := (lt_div_iff₀ hR).mpr (by linarith); linarith
          simp [h0, h1, Set.projIcc_of_right_le zero_le_one hge1]
      · have hpos : (0 : ℝ) < s₀.1 := lt_of_le_of_ne s₀.2.1 (fun h => hs0 (Subtype.ext h.symm))
        have hlt1 : s₀.1 < 1 := lt_of_le_of_ne s₀.2.2 (fun h => hs1 (Subtype.ext h))
        have hden : 1 - |2 * s₀.1 - 1| ≠ 0 := by
          have : |2 * s₀.1 - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
        have hop : ContinuousAt (fun s : I => openUnitToReal s.1) s₀ :=
          ((continuous_const.mul continuous_subtype_val).sub continuous_const).continuousAt.div
            (continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs).continuousAt hden
        have hct : ContinuousAt (fun s : I => Set.projIcc 0 1 zero_le_one ((openUnitToReal s.1 / R + 1) / 2)) s₀ :=
          continuous_projIcc.continuousAt.comp (((hop.div_const R).add continuousAt_const).div_const 2)
        refine hct.congr ?_
        filter_upwards [(isOpen_ne.preimage continuous_id).mem_nhds hs0,
          (isOpen_ne.preimage continuous_id).mem_nhds hs1] with s h0 h1
        have h0' : s ≠ 0 := h0; have h1' : s ≠ 1 := h1
        simp [h0', h1']

@[simp] lemma clampUnit_zero (R : ℝ) (hR : 0 < R) : clampUnit R hR 0 = 0 := if_pos rfl
@[simp] lemma clampUnit_one (R : ℝ) (hR : 0 < R) : clampUnit R hR 1 = 1 := by
  have h10 : (1 : I) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  change (if (1 : I) = 0 then 0 else if (1 : I) = 1 then 1 else _) = 1
  rw [if_neg h10, if_pos rfl]

/-- Ball-supported suspended Pontryagin–Thom collapse map `ℝ^{n+k+1} → MO(k + 1, N')`. -/
def suspCollapseMap {n k N N' : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    C(EuclideanSpace ℝ (Fin (n + k + 1)), MO (k + 1) N') where
  toFun z := clampStructMap k N N' hNN'
    (suspMk (moBase k N) (ptCollapseMap T hN (splitInit z))
      (Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2)))
  continuous_toFun := (clampStructMap k N N' hNN').continuous.comp <| continuous_quotient_mk'.comp <|
    ((ptCollapseMap T hN).continuous.comp splitInit.continuous).prodMk
      (continuous_projIcc.comp (((splitLast.continuous.div_const T.radius).add continuous_const).div_const 2))

/-- Ball-supported packaging of `suspCollapseMap`. -/
def suspCollapseBallSupported {n k N N' : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    BallSupportedMO (n + k + 1) (k + 1) N' where
  toContinuousMap := suspCollapseMap T hN hNN'
  radius := ptSupportRadius T + T.radius + 1
  radius_pos := by linarith [ptSupportRadius_pos T, T.radius_pos]
  support_ball := fun z hz => by
    have hge : ptSupportRadius T + T.radius + 1 ≤ ‖z‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsplit : ‖z‖ ≤ ‖splitInit z‖ + |splitLast z| := by
      have hsq : ‖z‖ ^ 2 = ‖splitInit z‖ ^ 2 + |splitLast z| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
        simp [splitInit, splitLast]
      nlinarith [norm_nonneg z, norm_nonneg (splitInit z), abs_nonneg (splitLast z)]
    change clampStructMap k N N' hNN' (suspMk (moBase k N) (ptCollapseMap T hN (splitInit z))
      (Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2))) = moBase (k + 1) N'
    by_cases hy : ‖splitInit z‖ < ptSupportRadius T
    · have hu : T.radius ≤ |splitLast z| := by linarith
      rcases le_abs.mp hu with hpos | hneg
      · have h1 : Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) = 1 :=
          Set.projIcc_of_right_le zero_le_one (by
            have : 1 ≤ splitLast z / T.radius := (le_div_iff₀ T.radius_pos).mpr (by linarith); linarith)
        rw [h1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl
      · have h0 : Set.projIcc 0 1 zero_le_one ((splitLast z / T.radius + 1) / 2) = 0 :=
          Set.projIcc_of_le_left zero_le_one (by
            have : splitLast z / T.radius ≤ -1 := (div_le_iff₀ T.radius_pos).mpr (by linarith); linarith)
        rw [h0, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl
    · have hbase : ptCollapseMap T hN (splitInit z) = moBase k N :=
        ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl
          (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      rw [hbase, suspMk_eq_basepoint (Or.inl rfl)]; rfl

/-- Clamping the suspension coordinate identifies `clampStructMap ∘ Σ(ptHomotopyClass T)` with
`(suspCollapseBallSupported T hN hNN').homotopyClass`. -/
theorem inducedAddHom_clamp_susp_eq {n k N N' : ℕ} [Nonempty (Fin (n + k))]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {he_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) (hN : n + k ≤ N) (hNN' : N + 1 ≤ N') :
    inducedAddHom (n + k + 1) (clampStructMap k N N' hNN') (clampStructMap_base k N N' hNN')
        (suspHomotopyHom (n + k) (moBase k N) (ptHomotopyClass T hN)) =
      (suspCollapseBallSupported T hN hNN').homotopyClass := by
  let p := pointedMapEquivGenLoop (n + k) (moBase k N)
    (extendOfBallSupport (ptCollapseMap T hN) (moBase k N) (ptSupportRadius T)
      (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy))
  let q := pointedMapEquivGenLoop (n + k + 1) (moBase (k + 1) N')
    (extendOfBallSupport (suspCollapseMap T hN hNN') (moBase (k + 1) N')
      (ptSupportRadius T + T.radius + 1) (suspCollapseBallSupported T hN hNN').support_ball)
  let hseg : I × I → I := fun ⟨τ, s⟩ =>
    ⟨(1 - τ.1) * s.1 + τ.1 * (clampUnit T.radius T.radius_pos s).1,
      by nlinarith [τ.2.1, τ.2.2, s.2.1, (clampUnit T.radius T.radius_pos s).2.1],
      by nlinarith [τ.2.1, τ.2.2, s.2.2, (clampUnit T.radius T.radius_pos s).2.2]⟩
  have hseg_cont : Continuous hseg := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((clampUnit T.radius T.radius_pos).continuous.comp continuous_snd)))) _
  apply congrArg Additive.ofMul; apply Quotient.sound
  refine ⟨{ toFun := fun st => clampStructMap k N N' hNN'
              (suspMk (moBase k N) (p (fun i : Fin (n + k) => st.2 i.castSucc)) (hseg (st.1, st.2 (Fin.last (n + k)))))
            continuous_toFun := (clampStructMap k N N' hNN').continuous.comp <| continuous_quotient_mk'.comp <|
              (p.1.continuous.comp (continuous_pi fun i : Fin (n + k) => (continuous_apply i.castSucc).comp continuous_snd)).prodMk
                (hseg_cont.comp (continuous_fst.prodMk ((continuous_apply (Fin.last (n + k))).comp continuous_snd)))
            map_zero_left := fun t => by
              change clampStructMap k N N' hNN' (suspMk (moBase k N) (p (fun i : Fin (n + k) => t i.castSucc))
                (hseg (0, t (Fin.last (n + k))))) =
                clampStructMap k N N' hNN' (suspMk (moBase k N) (p (fun i : Fin (n + k) => t i.castSucc))
                  (t (Fin.last (n + k))))
              rw [show hseg (0, t (Fin.last (n + k))) = t (Fin.last (n + k)) from Subtype.ext (by simp [hseg])]
            map_one_left := fun t => by
              change clampStructMap k N N' hNN' (suspMk (moBase k N) (p (fun i : Fin (n + k) => t i.castSucc))
                (hseg (1, t (Fin.last (n + k))))) = q t
              rw [show hseg (1, t (Fin.last (n + k))) = clampUnit T.radius T.radius_pos (t (Fin.last (n + k))) from
                Subtype.ext (by simp [hseg])]
              by_cases hbd : t ∈ Cube.boundary (Fin (n + k + 1))
              · have hq0 : q t = moBase (k + 1) N' := q.2 t hbd
                rw [hq0]
                rcases hbd with ⟨j, hj⟩
                refine Fin.lastCases (fun h => h.elim
                  (fun h0 => by rw [h0, clampUnit_zero, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl)
                  (fun h1 => by rw [h1, clampUnit_one, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl))
                  (fun i hi => by
                    have hp0 : p (fun r : Fin (n + k) => t r.castSucc) = moBase k N := p.2 _ ⟨i, hi⟩
                    rw [hp0, suspMk_eq_basepoint (Or.inl rfl)]; rfl) j hj
              · have hbd' : (fun i : Fin (n + k) => t i.castSucc) ∉ Cube.boundary (Fin (n + k)) :=
                  fun ⟨i, hi⟩ => hbd ⟨i.castSucc, hi⟩
                have hs0 : t (Fin.last (n + k)) ≠ 0 := fun h => hbd ⟨Fin.last (n + k), Or.inl h⟩
                have hs1 : t (Fin.last (n + k)) ≠ 1 := fun h => hbd ⟨Fin.last (n + k), Or.inr h⟩
                have hpt : p (fun i : Fin (n + k) => t i.castSucc) =
                    ptCollapseMap T hN (splitInit (cubeInteriorToEuclidean (n + k + 1) t)) := by
                  have hcs : cubeToSphere (n + k) (fun i => t i.castSucc) =
                      onePointEuclideanHomeoSphere (n + k) (cubeInteriorToEuclidean (n + k) (fun i => t i.castSucc)) := by
                    simp [cubeToSphere, cubeToOnePoint, hbd']
                  change extendOfBallSupport (ptCollapseMap T hN) (moBase k N) (ptSupportRadius T)
                    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy)
                    (cubeToSphere (n + k) (fun i => t i.castSucc)) = _
                  rw [hcs]; exact (extendOfCompactSupport_apply_coe _ _ _ _ _).trans (congrArg (ptCollapseMap T hN) rfl)
                have hqt : q t = suspCollapseMap T hN hNN' (cubeInteriorToEuclidean (n + k + 1) t) := by
                  have hcs : cubeToSphere (n + k + 1) t =
                      onePointEuclideanHomeoSphere (n + k + 1) (cubeInteriorToEuclidean (n + k + 1) t) := by
                    simp [cubeToSphere, cubeToOnePoint, hbd]
                  change extendOfBallSupport (suspCollapseMap T hN hNN') (moBase (k + 1) N')
                    (ptSupportRadius T + T.radius + 1) (suspCollapseBallSupported T hN hNN').support_ball
                    (cubeToSphere (n + k + 1) t) = _
                  rw [hcs]; exact extendOfCompactSupport_apply_coe _ _ _ _ _
                rw [hpt, hqt]; simp only [suspCollapseMap, ContinuousMap.coe_mk, clampUnit, if_neg hs0, if_neg hs1]
                rfl
            prop' := fun τ t ⟨j, hj⟩ => by
              change clampStructMap k N N' hNN' (suspMk (moBase k N) (p (fun i : Fin (n + k) => t i.castSucc))
                (hseg (τ, t (Fin.last (n + k))))) =
                clampStructMap k N N' hNN' (suspMk (moBase k N) (p (fun i : Fin (n + k) => t i.castSucc))
                  (t (Fin.last (n + k))))
              refine Fin.lastCases (fun h => h.elim
                (fun h0 => by
                  have hσ0 : hseg (τ, 0) = 0 := Subtype.ext (by simp [hseg])
                  rw [h0, hσ0, suspMk_eq_basepoint (Or.inr (Or.inl rfl))])
                (fun h1 => by
                  have hσ1 : hseg (τ, 1) = 1 := Subtype.ext (by simp [hseg])
                  rw [h1, hσ1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]))
                (fun i hi => by
                  have hp0 : p (fun r : Fin (n + k) => t r.castSucc) = moBase k N := p.2 _ ⟨i, hi⟩
                  rw [hp0]
                  rw [suspMk_eq_basepoint (Or.inl rfl), suspMk_eq_basepoint (Or.inl rfl)]) j hj }⟩

end SuspensionClamping

end SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
