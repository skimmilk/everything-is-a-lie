/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.DiagonalTubularMap
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.BundleStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2Kunneth

/-!
# Local Chart and Tangent-Fiber Pullback Helpers for the Diagonal Class

Provides modular relative-cohomology functoriality lemmas (`topRelCohomologyMap_congr_fun`,
`topRelCohomologyMap_comp`, `topRelCohomologyMap_comp_congr`), open-box excision pullbacks
(`openEmbedPull_ne_zero`, `finRealCohomologyZeroEquiv`), and local manifold/tangent-fiber
coordinate boxes (`exists_localDiagChart`) used by `DiagonalTubularNeighborhood`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Kunneth

/-! ### 1. Relative Cohomology Functoriality and Casting Helpers -/

lemma zmod2_eq_of_ne_zero {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  revert a b ha hb; decide

def relCohomologyCastEquiv {X : Type} [TopologicalSpace X] {A : Set X} {a b : ℕ} (h : a = b) :
    topRelCohomology X A a ≃ₗ[ZMod 2] topRelCohomology X A b := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

lemma relToAbs_relSq {X : Type} [TopologicalSpace X] {A : Set X} (k i : ℕ)
    (z : topRelCohomology X A k) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) (k + i)
        (relSq (topSSet X) (subspaceSubcomplex X A) k i z) =
      ssetSq (topSSet X) k i (relToAbs (topSSet X) (subspaceSubcomplex X A) k z) := by
  by_cases hik : i ≤ k
  · refine Quotient.inductionOn' z fun α => ?_
    change relToAbs _ _ (k + i) (relSq _ _ k i (relCohomologyMk _ _ k α)) =
      ssetSq _ k i (Mod2CapProduct.cohomologyMk _ k ⟨α.1, α.2.2⟩)
    rw [relSq_mk_of_le _ _ hik α, ssetSq_mk_of_le _ hik]; rfl
  · rw [relSq_of_gt _ _ (lt_of_not_ge hik), ssetSq_of_gt _ (lt_of_not_ge hik), map_zero]

lemma relToAbs_cast {X : Type} [TopologicalSpace X] {A : Set X} {a b : ℕ} (h : a = b)
    (z : topRelCohomology X A a) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) b
        (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z) =
      Mod2CapProduct.cohomologyCast (topSSet X) h
        (relToAbs (topSSet X) (subspaceSubcomplex X A) a z) := by subst h; rfl

lemma topRelCohomologyMap_cast' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {a b : ℕ} (h : a = b)
    (z : topRelCohomology Y B a) :
    topRelCohomologyMap f hf b (relCohomologyCast (topSSet Y) (subspaceSubcomplex Y B) h z) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h (topRelCohomologyMap f hf a z) := by
  subst h; rfl

lemma excision_relSq {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (n k : ℕ) (z : topRelCohomology X A n) :
    topRelCohomology_excision_open hU hUA (n + k)
        (relSq (topSSet X) (subspaceSubcomplex X A) n k z) =
      relSq (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) n k
        (topRelCohomology_excision_open hU hUA n z) := by
  rw [topRelCohomology_excision_open_apply, topRelCohomology_excision_open_apply]
  exact topRelCohomologyMap_relSq (subspaceInclusion U) (fun _ h => h) n k z

lemma excision_cupRelRight {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) {p q : ℕ}
    (a : topCohomology X p) (z : topRelCohomology X A q) :
    topRelCohomology_excision_open hU hUA (p + q)
        (cupRelRight (topSSet X) (subspaceSubcomplex X A) a z) =
      cupRelRight (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A))
        (Mod2CapProduct.cohomologyMap (topSSetMap (subspaceInclusion U)) p a)
        (topRelCohomology_excision_open hU hUA q z) := by
  rw [topRelCohomology_excision_open_apply, topRelCohomology_excision_open_apply]
  exact topRelCohomologyMap_cupRelRight (subspaceInclusion U) (fun _ h => h) a z

lemma excision_cast {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) {a b : ℕ} (h : a = b) (z : topRelCohomology X A a) :
    topRelCohomology_excision_open hU hUA b
        (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z) =
      relCohomologyCast (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) h
        (topRelCohomology_excision_open hU hUA a z) := by subst h; rfl

lemma topRelCohomologyMap_congr_fun {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : ∀ x, f x = g x)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (k : ℕ) (z : topRelCohomology Y B k) :
    topRelCohomologyMap f hf k z = topRelCohomologyMap g hg k z := by
  have h : f = g := ContinuousMap.ext hfg; subst h; rfl

lemma topRelCohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (k : ℕ) (z : topRelCohomology Z C k) :
    topRelCohomologyMap (g.comp f) (hg.comp hf) k z =
      topRelCohomologyMap f hf k (topRelCohomologyMap g hg k z) :=
  Quotient.inductionOn' z fun _ => rfl

lemma topRelCohomologyMap_comp_congr {X Y₁ Y₂ Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z]
    {A : Set X} {B₁ : Set Y₁} {B₂ : Set Y₂} {C : Set Z}
    (f₁ : C(X, Y₁)) (g₁ : C(Y₁, Z)) (f₂ : C(X, Y₂)) (g₂ : C(Y₂, Z))
    (hf₁ : Set.MapsTo f₁ A B₁) (hg₁ : Set.MapsTo g₁ B₁ C)
    (hf₂ : Set.MapsTo f₂ A B₂) (hg₂ : Set.MapsTo g₂ B₂ C)
    (hfg : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)) (k : ℕ) (z : topRelCohomology Z C k) :
    topRelCohomologyMap f₁ hf₁ k (topRelCohomologyMap g₁ hg₁ k z) =
      topRelCohomologyMap f₂ hf₂ k (topRelCohomologyMap g₂ hg₂ k z) := by
  rw [← topRelCohomologyMap_comp f₁ g₁ hf₁ hg₁, ← topRelCohomologyMap_comp f₂ g₂ hf₂ hg₂]
  exact topRelCohomologyMap_congr_fun hfg _ _ k z

lemma openEmbedPull_ne_zero {d : ℕ} {X : Type} [TopologicalSpace X]
    {A V₀ : Set X} (hV₀ : IsOpen V₀) (hV₀_exc : V₀ᶜ ⊆ interior A)
    (eφ : (Fin d → ℝ) ≃ₜ ↥V₀) (heφ : ∀ u, u ∈ finNonzero d ↔ eφ u ∈ Subtype.val ⁻¹' A)
    (f : C(Fin d → ℝ, X)) (hf : ∀ u, f u = (eφ u).1) (hfA : Set.MapsTo f (finNonzero d) A)
    {z : topRelCohomology X A d} (hz : z ≠ 0) :
    topRelCohomologyMap (A := finNonzero d) (B := A) f hfA d z ≠ 0 := by
  let eV₀ := topRelCohomology_excision_open hV₀ hV₀_exc d
  let gφ : C(Fin d → ℝ, X) := (subspaceInclusion V₀).comp ⟨eφ, eφ.continuous⟩
  have hfac : topRelCohomologyMap (A := finNonzero d) (B := A) f hfA d z =
      topPairHomeomorphEquiv eφ heφ d (eV₀ z) := by
    rw [topRelCohomology_excision_open_apply]
    refine (topRelCohomologyMap_congr_fun (g := gφ) hf hfA (fun u hu => (heφ u).mp hu) d z).trans ?_
    exact topRelCohomologyMap_comp ⟨eφ, eφ.continuous⟩ (subspaceInclusion V₀)
      (fun u hu => (heφ u).mp hu) (fun _ h => h) d z
  rw [hfac]
  exact fun h0 => hz (eV₀.injective ((topPairHomeomorphEquiv eφ heφ d).injective (h0.trans (by simp))))

def finRealCohomologyZeroEquiv (r : ℕ) : topCohomology (Fin r → ℝ) 0 ≃ₗ[ZMod 2] ZMod 2 := by
  let f : C(Fin r → ℝ, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let g : C(PUnit.{1}, Fin r → ℝ) := ⟨fun _ => 0, continuous_const⟩
  have hH : ContinuousMap.Homotopy (ContinuousMap.id (Fin r → ℝ)) (g.comp f) :=
    { toFun := fun q => (1 - (q.1 : ℝ)) • q.2
      continuous_toFun := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [f, g] }
  let e : topCohomology (Fin r → ℝ) 0 ≃ₗ[ZMod 2] topCohomology PUnit.{1} 0 :=
    LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap (topSSetMap g) 0)
      (Mod2CapProduct.cohomologyMap (topSSetMap f) 0)
      (LinearMap.ext fun z => Quotient.inductionOn' z fun _ => rfl)
      (LinearMap.ext fun z => by
        have h1 := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy hH 0) z
        have h2 : Mod2CapProduct.cohomologyMap (topSSetMap f) 0 (Mod2CapProduct.cohomologyMap (topSSetMap g) 0 z) =
            Mod2CapProduct.cohomologyMap (topSSetMap (g.comp f)) 0 z := Quotient.inductionOn' z fun _ => rfl
        have h3 : Mod2CapProduct.cohomologyMap (topSSetMap (ContinuousMap.id _)) 0 z = z := Quotient.inductionOn' z fun _ => rfl
        rw [LinearMap.comp_apply, LinearMap.id_apply, h2, ← h1, h3])
  exact e.trans punitCohomologyZeroEquiv

/-! ### 2. Open-Box Chart and Tangent-Fiber Local Pullback -/

private lemma openBox_subset_ball_half {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) :
    openBox (fun i => x₀.ofLp i - ε / (2 * ((d : ℝ) + 1)))
      (fun i => x₀.ofLp i + ε / (2 * ((d : ℝ) + 1))) ⊆ Metric.ball x₀ ε := by
  set r := ε / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hrε : ((d : ℝ) + 1) * r < ε := by
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    dsimp only [r]; field_simp [hpos.ne']; linarith
  intro y hy; rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖y - x₀‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖(y - x₀).ofLp i‖ ^ 2) ≤ (d : ℝ) * r ^ 2 :=
      (Finset.sum_le_sum fun i _ => by
        have hlt : ‖(y - x₀).ofLp i‖ < r := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
        exact sq_le_sq' (by linarith [norm_nonneg ((y - x₀).ofLp i)]) hlt.le).trans (by simp)
    have h1 : (d : ℝ) * r ^ 2 < ((d : ℝ) + 1) ^ 2 * r ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_pos_of_pos hr)
    have hpos : 0 < ((d : ℝ) + 1) * r := by positivity
    nlinarith [sq_nonneg (((d : ℝ) + 1) * r - ε)]
  nlinarith [norm_nonneg (y - x₀)]

private lemma openBoxHomeoFin_symm_zero {d : ℕ} {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((openBoxHomeoFin (fun i : Fin d => show x₀.ofLp i - r < x₀.ofLp i + r by linarith)).symm 0).1 = x₀ := by
  let e := openBoxHomeoFin (fun i : Fin d => show x₀.ofLp i - r < x₀.ofLp i + r by linarith)
  have hc : e ⟨x₀, fun _ => ⟨by linarith, by linarith⟩⟩ = 0 := by
    funext i
    change ((2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r))) / ((x₀.ofLp i + r) - (x₀.ofLp i - r))) /
      (1 - abs ((2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r))) / ((x₀.ofLp i + r) - (x₀.ofLp i - r)))) = 0
    rw [show 2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r)) = 0 by ring, zero_div, zero_div]
  exact congrArg Subtype.val (e.injective ((e.apply_symm_apply 0).trans hc.symm))

private def openPartialImageHomeo {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Box : Set Y} (eB : ↥Box ≃ₜ (Fin d → ℝ)) (ch : OpenPartialHomeomorph X Y) (hBox : Box ⊆ ch.target) :
    (Fin d → ℝ) ≃ₜ ↥(ch.symm '' Box) where
  toFun u := ⟨ch.symm (eB.symm u).1, ⟨(eB.symm u).1, (eB.symm u).2, rfl⟩⟩
  invFun w := eB ⟨ch w.1, by obtain ⟨y, hy, hyw⟩ := w.2; rw [← hyw, ch.right_inv (hBox hy)]; exact hy⟩
  left_inv u := by
    dsimp only
    rw [show (⟨ch (ch.symm (eB.symm u).1), _⟩ : ↥Box) = eB.symm u from
      Subtype.ext (ch.right_inv (hBox (eB.symm u).2)), eB.apply_symm_apply]
  right_inv w := Subtype.ext <| by
    obtain ⟨y, hy, hyw⟩ := w.2; dsimp only
    rw [show (⟨ch w.1, _⟩ : ↥Box) = ⟨y, hy⟩ from Subtype.ext (by change ch w.1 = y; rw [← hyw, ch.right_inv (hBox hy)]),
      eB.symm_apply_apply]
    exact hyw
  continuous_toFun := ((ch.continuousOn_symm.mono hBox).comp_continuous
    (continuous_subtype_val.comp eB.symm.continuous) fun u => (eB.symm u).2).subtype_mk _
  continuous_invFun := eB.continuous.comp (((ch.continuousOn.mono fun _ h => by
      obtain ⟨_, hy, rfl⟩ := h; exact ch.map_target (hBox hy)).comp_continuous continuous_subtype_val fun w => w.2).subtype_mk
    fun w => by obtain ⟨y, hy, hyw⟩ := w.2; change ch w.1 ∈ Box; rw [← hyw, ch.right_inv (hBox hy)]; exact hy)

/-- Given any open neighborhood `V` of `x` in a `d`-manifold `M`, constructs an open-box embedding
`ψ₁ : C(Fin d → ℝ, M)` into `V` sending `0 ↦ x` and preserving non-vanishing of local classes. -/
private lemma exists_localChartBox {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) {V : Set M} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ (ψ₁ : C(Fin d → ℝ, M)) (_hV : ∀ u, ψ₁ u ∈ V) (h0 : ∀ u, ψ₁ u = x ↔ u = 0),
      ∀ α : topRelCohomology M ({x}ᶜ : Set M) d, α ≠ 0 →
        topRelCohomologyMap (A := finNonzero d) (B := ({x}ᶜ : Set M)) ψ₁
          (fun u hu h => hu ((h0 u).mp h)) d α ≠ 0 := by
  let ch := chartAt (EuclideanSpace ℝ (Fin d)) x
  let V' : Set M := V ∩ ch.source
  have hchV : IsOpen (ch '' V') := ch.isOpen_image_of_subset_source (hV.inter ch.open_source) Set.inter_subset_right
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hchV (ch x) ⟨x, ⟨hxV, mem_chart_source _ x⟩, rfl⟩
  let r := ε / (2 * ((d : ℝ) + 1)); have hr : 0 < r := div_pos hε (by positivity)
  let Box := openBox (fun i => (ch x).ofLp i - r) (fun i => (ch x).ofLp i + r)
  have hBox_sub : Box ⊆ ch '' V' := (openBox_subset_ball_half hε (ch x)).trans hB
  let eB : ↥Box ≃ₜ (Fin d → ℝ) := openBoxHomeoFin (fun i => show (ch x).ofLp i - r < (ch x).ofLp i + r by linarith)
  have heB_0 : (eB.symm 0).1 = ch x := openBoxHomeoFin_symm_zero hr (ch x)
  have hBox_tgt : Box ⊆ ch.target := hBox_sub.trans (by rintro _ ⟨w, hw, rfl⟩; exact ch.map_source hw.2)
  let ψ₁ : C(Fin d → ℝ, M) := ⟨fun u => ch.symm (eB.symm u).1,
    (ch.continuousOn_symm.mono hBox_tgt).comp_continuous (continuous_subtype_val.comp eB.symm.continuous) fun u => (eB.symm u).2⟩
  have hmem : ∀ u, ψ₁ u ∈ V := fun u => by
    obtain ⟨w, hw, hwe⟩ := hBox_sub (eB.symm u).2
    change ch.symm (eB.symm u).1 ∈ V; rw [← hwe, ch.left_inv hw.2]; exact hw.1
  have h0 : ∀ u, ψ₁ u = x ↔ u = 0 := fun u =>
    ⟨fun h => eB.symm.injective (Subtype.ext <| (by
        have hch : ch (ch.symm (eB.symm u).1) = ch x := congrArg ch h
        rwa [ch.right_inv (hBox_tgt (eB.symm u).2)] at hch : (eB.symm u).1 = ch x).trans heB_0.symm),
     fun h => by subst h; change ch.symm (eB.symm 0).1 = x; rw [heB_0]; exact ch.left_inv (mem_chart_source _ x)⟩
  refine ⟨ψ₁, hmem, h0, fun α hα => openEmbedPull_ne_zero
    (ch.symm.isOpen_image_of_subset_source (isOpen_openBox _ _) hBox_tgt)
    (by rw [isOpen_compl_singleton.interior_eq]; intro w hw hwx
        rw [Set.mem_singleton_iff] at hwx; subst hwx
        exact hw ⟨ch w, ⟨fun _ => ⟨by linarith, by linarith⟩, ch.left_inv (mem_chart_source _ w)⟩⟩)
    (openPartialImageHomeo eB ch hBox_tgt)
    (fun u => by change u ≠ 0 ↔ ψ₁ u ≠ x; rw [not_iff_not]; exact (h0 u).symm) ψ₁ (fun _ => rfl) _ hα⟩

/-- Given a continuous linear equivalence `hcle : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` and an open
neighborhood `V₂` of `0`, constructs an open-box embedding `ψ₂ : C(Fin d → ℝ, ℝ^d)` into `V₂`
whose pull-back of any nonzero class in `H^d(E, E \ {0}; 𝔽₂)` along `hcle.symm ∘ ψ₂` is nonzero. -/
private lemma exists_localFiberBox {d : ℕ} {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (hcle : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {V₂ : Set (EuclideanSpace ℝ (Fin d))} (hV₂ : IsOpen V₂) (h0V₂ : 0 ∈ V₂) :
    ∃ (ψ₂ : C(Fin d → ℝ, EuclideanSpace ℝ (Fin d))) (_hV : ∀ v, ψ₂ v ∈ V₂) (h0 : ∀ v, ψ₂ v = 0 ↔ v = 0),
      ∀ z : topRelCohomology E (Set.ofPred fun w => w ≠ 0) d, z ≠ 0 →
        topRelCohomologyMap (A := finNonzero d) (B := Set.ofPred fun w => w ≠ 0)
          ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩
          (fun v hv h => hv ((h0 v).mp (hcle.symm.injective (h.trans (map_zero _).symm)))) d z ≠ 0 := by
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV₂ 0 h0V₂
  let r := ε / (2 * ((d : ℝ) + 1)); have hr : 0 < r := div_pos hε (by positivity)
  let Box := openBox (fun i => (0 : EuclideanSpace ℝ (Fin d)).ofLp i - r) (fun i => (0 : EuclideanSpace ℝ (Fin d)).ofLp i + r)
  have hBox_sub : Box ⊆ V₂ := (openBox_subset_ball_half hε 0).trans hB
  let eB : ↥Box ≃ₜ (Fin d → ℝ) := openBoxHomeoFin (fun i => show (0 : EuclideanSpace ℝ (Fin d)).ofLp i - r < (0 : EuclideanSpace ℝ (Fin d)).ofLp i + r by linarith)
  have heB_0 : (eB.symm 0).1 = 0 := openBoxHomeoFin_symm_zero hr 0
  let ψ₂ : C(Fin d → ℝ, EuclideanSpace ℝ (Fin d)) := ⟨fun v => (eB.symm v).1, continuous_subtype_val.comp eB.symm.continuous⟩
  have h0 : ∀ v, ψ₂ v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => eB.symm.injective (Subtype.ext (h.trans heB_0.symm)),
     fun h => by subst h; change (eB.symm 0).1 = 0; rw [heB_0]⟩
  let eFib : (Fin d → ℝ) ≃ₜ ↥(hcle.symm '' Box) :=
    { toFun := fun v => ⟨hcle.symm (eB.symm v).1, ⟨(eB.symm v).1, (eB.symm v).2, rfl⟩⟩
      invFun := fun w => eB ⟨hcle w.1, by obtain ⟨y, hy, hyw⟩ := w.2; rw [← hyw, hcle.apply_symm_apply]; exact hy⟩
      left_inv := fun v => by
        dsimp only; rw [show (⟨hcle (hcle.symm (eB.symm v).1), _⟩ : ↥Box) = eB.symm v from
          Subtype.ext (hcle.apply_symm_apply _), eB.apply_symm_apply]
      right_inv := fun w => Subtype.ext <| by
        obtain ⟨y, hy, hyw⟩ := w.2; dsimp only
        rw [show (⟨hcle w.1, _⟩ : ↥Box) = ⟨y, hy⟩ from Subtype.ext (by change hcle w.1 = y; rw [← hyw, hcle.apply_symm_apply]),
          eB.symm_apply_apply]; exact hyw
      continuous_toFun := (hcle.symm.continuous.comp (continuous_subtype_val.comp eB.symm.continuous)).subtype_mk _
      continuous_invFun := eB.continuous.comp ((hcle.continuous.comp continuous_subtype_val).subtype_mk fun w => by
        obtain ⟨y, hy, hyw⟩ := w.2; change hcle w.1 ∈ Box; rw [← hyw, hcle.apply_symm_apply]; exact hy) }
  have heFib : ∀ v, v ∈ finNonzero d ↔ eFib v ∈ Subtype.val ⁻¹' (Set.ofPred fun w : E => w ≠ 0) := fun v => by
    change v ≠ 0 ↔ hcle.symm (eB.symm v).1 ≠ 0; rw [not_iff_not, ← h0 v]
    exact ⟨fun h => by rw [show (eB.symm v).1 = 0 from h, map_zero],
      fun h => hcle.symm.injective (h.trans (map_zero _).symm)⟩
  have hNZ_open : IsOpen (Set.ofPred fun w : E => w ≠ 0) := by
    have heq : (Set.ofPred fun w : E => w ≠ 0) = hcle ⁻¹' (Set.ofPred fun y : EuclideanSpace ℝ (Fin d) => y ≠ 0) := by
      ext w; simp
    rw [heq]; exact isOpen_ne.preimage hcle.continuous
  refine ⟨ψ₂, fun v => hBox_sub (eB.symm v).2, h0, fun z hz => openEmbedPull_ne_zero
    (hcle.symm.toHomeomorph.isOpenMap _ (isOpen_openBox _ _))
    (by rw [hNZ_open.interior_eq]; intro w hw h0w
        exact hw (h0w ▸ ⟨0, ⟨fun _ => ⟨by linarith, by linarith⟩, map_zero hcle.symm⟩⟩))
    eFib heFib ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩ (fun _ => rfl) _ hz⟩

/-- Local product-box coordinate map into an open neighborhood `W` of the zero section of any
rank-`d` vector bundle `E → M`, centered at `(x, 0)`, pulling back both local manifold classes
and the Thom class `thomClass d E` non-trivially. -/
lemma exists_localBundleChart {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (E : M → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin d)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) E]
    {W : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) E)} (hW : IsOpen W)
    (h0W : ∀ b : M, Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) b (0 : E b) ∈ W) (x : M) :
    ∃ (ψ₁ : C(Fin d → ℝ, M)) (F_W : C((Fin d → ℝ) × (Fin d → ℝ), ↥W))
      (hψ₁_zero : ∀ u, ψ₁ u = x ↔ u = 0)
      (_hF_proj : ∀ p, (F_W p).1.1 = ψ₁ p.1)
      (hF_nz : ∀ p, (F_W p).1 ∈ nonzeroSet (EuclideanSpace ℝ (Fin d)) E ↔ p.2 ≠ 0),
      (∀ α : topRelCohomology M ({x}ᶜ : Set M) d, α ≠ 0 →
        topRelCohomologyMap (A := finNonzero d) (B := ({x}ᶜ : Set M)) ψ₁
          (fun u hu h => hu ((hψ₁_zero u).mp h)) d α ≠ 0) ∧
      topRelCohomologyMap (A := finNonzero d)
        (B := nonzeroSet (EuclideanSpace ℝ (Fin d)) E)
        (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
        (fun _ hv => (hF_nz _).mpr hv) d (thomClass d E) ≠ 0 := by
  let tr := trivializationAt (EuclideanSpace ℝ (Fin d)) E x
  have hbase_x : x ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ x
  let hcle := tr.continuousLinearEquivAt ℝ x hbase_x
  let z0 : Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) E :=
    Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x 0
  have hz0_mem : z0 ∈ W ∩ tr.source := ⟨h0W x, tr.mem_source.mpr hbase_x⟩
  have h0_img : (x, (0 : EuclideanSpace ℝ (Fin d))) ∈ tr.toOpenPartialHomeomorph '' (W ∩ tr.source) :=
    ⟨z0, hz0_mem, Prod.ext (tr.coe_fst hz0_mem.2) (by
      have hlin : tr.linearMapAt ℝ x (0 : E x) = (tr z0).2 := by
        rw [Bundle.Trivialization.linearMapAt_apply, if_pos hbase_x]
      rw [map_zero] at hlin; exact hlin.symm)⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, h0V₂, hVprod⟩ := isOpen_prod_iff.mp
    (tr.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hW.inter tr.open_source) Set.inter_subset_right) x 0 h0_img
  obtain ⟨ψ₁, hψ₁_mem, hψ₁_zero, hα_pull⟩ := exists_localChartBox (d := d) x (hV₁.inter tr.open_baseSet) ⟨hxV₁, hbase_x⟩
  obtain ⟨ψ₂, hψ₂_mem, hψ₂_zero, hfib_pull⟩ := exists_localFiberBox hcle hV₂ h0V₂
  have hF_mem : ∀ u v, tr.toOpenPartialHomeomorph.symm (ψ₁ u, ψ₂ v) ∈ W ∩ tr.source := fun u v => by
    obtain ⟨q, hq, hqt⟩ := hVprod (show (ψ₁ u, ψ₂ v) ∈ V₁ ×ˢ V₂ from ⟨(hψ₁_mem u).1, hψ₂_mem v⟩)
    rw [← hqt, tr.toOpenPartialHomeomorph.left_inv hq.2]; exact hq
  let F_W : C((Fin d → ℝ) × (Fin d → ℝ), ↥W) :=
    ⟨fun p => ⟨tr.toOpenPartialHomeomorph.symm (ψ₁ p.1, ψ₂ p.2), (hF_mem p.1 p.2).1⟩,
      ((tr.toOpenPartialHomeomorph.continuousOn_symm.mono
        (show tr.baseSet ×ˢ Set.univ ⊆ tr.toOpenPartialHomeomorph.target from fun q hq => tr.mem_target.mpr hq.1)).comp_continuous
        ((ψ₁.continuous.comp continuous_fst).prodMk (ψ₂.continuous.comp continuous_snd))
        fun p => ⟨(hψ₁_mem p.1).2, trivial⟩).subtype_mk _⟩
  have hF_proj : ∀ p, (F_W p).1.1 = ψ₁ p.1 := fun p =>
    (tr.coe_fst (hF_mem p.1 p.2).2).symm.trans
      (congrArg Prod.fst (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem p.1).2)))
  have hF_nz : ∀ p, (F_W p).1 ∈ nonzeroSet (EuclideanSpace ℝ (Fin d)) E ↔ p.2 ≠ 0 := fun p => by
    have hbase : (F_W p).1.1 ∈ tr.baseSet := tr.mem_source.mp (hF_mem p.1 p.2).2
    have hlin : tr.linearEquivAt ℝ (F_W p).1.1 hbase (F_W p).1.2 = ψ₂ p.2 :=
      (tr.linearEquivAt_apply (F_W p).1.1 hbase (F_W p).1.2).trans
        (congrArg Prod.snd (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem p.1).2)))
    change (F_W p).1.2 ≠ 0 ↔ p.2 ≠ 0
    rw [not_iff_not, ← (tr.linearEquivAt ℝ (F_W p).1.1 hbase).map_eq_zero_iff, hlin, hψ₂_zero]
  let fFib : C(Fin d → ℝ, E x) := ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩
  have hfFib_nz : Set.MapsTo fFib (finNonzero d) (Set.ofPred fun w : E x => w ≠ 0) :=
    fun v hv h => hv ((hψ₂_zero v).mp (hcle.symm.injective (h.trans (map_zero _).symm)))
  have hGi0_eq : ∀ v, (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩) v =
      fiberIncl (EuclideanSpace ℝ (Fin d)) E x (fFib v) := fun v => by
    have h2 : tr (tr.toOpenPartialHomeomorph.symm (ψ₁ 0, ψ₂ v)) = (x, ψ₂ v) :=
      (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem 0).2)).trans (Prod.ext ((hψ₁_zero 0).mpr rfl) rfl)
    have h3 : tr (fiberIncl _ _ x (fFib v)) = (x, ψ₂ v) :=
      Prod.ext (tr.coe_fst (tr.mem_source.mpr hbase_x))
        ((tr.linearEquivAt_apply x hbase_x (fFib v)).symm.trans (hcle.apply_symm_apply _))
    exact tr.toOpenPartialHomeomorph.injOn (hF_mem 0 v).2 (tr.mem_source.mpr hbase_x) (h2.trans h3.symm)
  have hfib_ne : topRelCohomologyMap (A := finNonzero d)
      (B := nonzeroSet (EuclideanSpace ℝ (Fin d)) E)
      (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
      (fun _ hv => (hF_nz _).mpr hv) d (thomClass d E) ≠ 0 := by
    intro h0
    have hne := hfib_pull (fiberRestrict E x (thomClass d E))
      (thomClassGen_fiber_ne_zero (E := E) (eucEquivFin d) (eucEquivFin_nonzero d) x)
    apply hne
    have hcomp := topRelCohomologyMap_comp (A := finNonzero d)
      (B := Set.ofPred fun w : E x => w ≠ 0) (C := nonzeroSet (EuclideanSpace ℝ (Fin d)) E)
      fFib (fiberIncl (EuclideanSpace ℝ (Fin d)) E x) hfFib_nz (fun _ h => h) d (thomClass d E)
    have hcongr := topRelCohomologyMap_congr_fun (A := finNonzero d)
      (B := nonzeroSet (EuclideanSpace ℝ (Fin d)) E)
      (f := (fiberIncl (EuclideanSpace ℝ (Fin d)) E x).comp fFib)
      (g := ((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
      (fun v => (hGi0_eq v).symm) (fun _ hv => hfFib_nz hv) (fun _ hv => (hF_nz _).mpr hv) d (thomClass d E)
    exact hcomp.symm.trans (hcongr.trans h0)
  exact ⟨ψ₁, F_W, hψ₁_zero, hF_proj, hF_nz, hα_pull, hfib_ne⟩

end SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
