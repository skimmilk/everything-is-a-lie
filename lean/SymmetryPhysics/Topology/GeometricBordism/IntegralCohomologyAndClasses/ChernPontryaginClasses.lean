/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ConjComplexifyBundles

/-!
# Integral Pontryagin Classes and Non-Vacuous Witnesses

Builds on `ConjComplexifyBundles` to prove:
1. **Odd Chern classes of a complexification are 2-torsion:**
   `two_smul_chernClass_complexify_odd : 2 • c_{2m+1}(E_ℂ) = 0`.
2. **Integral Pontryagin classes** `pontryaginClassGen E eF k := (-1)^k • c_{2k}(E_ℂ) ∈ H^{4k}(B; ℤ)`
   (and `pontryaginClass E k` for `EuclideanSpace ℝ (Fin r)`):
   - `pontryaginClassGen_zero`: `p_0(E) = 1`,
   - `pontryaginClassGen_gt`: `p_k(E) = 0` for `2k > r`,
   - `pontryaginClassGen_pullback`: naturality under fiberwise `ℝ`-linear bundle isomorphisms,
   - `pontryaginClassGen_whitney_sum_two_torsion`: `2 • (p_n(E₁ ⊕ E₂) - ∑ p_i(E₁) ⌣ p_{n-i}(E₂)) = 0`.
3. **Non-vacuous witnesses:**
   - Trivial bundles over `PUnit`,
   - Tautological complex line bundle `γ₁^ℂ → ℂℙ¹` (`c_1(γ₁^ℂ) = -cpHyperplaneClass 1 ≠ 0`,
     evaluating to `-1` in `H^2(ℂℙ¹; ℤ) ≃ₗ[ℤ] ℤ`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Complexification Bundle Structure and Odd-Chern 2-Torsion -/

/-- Total-space topology on `ComplexifyBundle E` induced by `⟨b, ⟨u, v⟩⟩ ↦ ⟨b, (u, v)⟩ ∈ E ×ᵇ E`. -/
@[instance_reducible]
def instTopologicalSpaceComplexifyTotal {B F : Type} [TopologicalSpace B] [TopologicalSpace F] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E)) :=
  TopologicalSpace.induced (fun x : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E) =>
    Bundle.TotalSpace.mk' (F × F) (E := E ×ᵇ E) x.1 (x.2.re, x.2.im)) inferInstance

/-- `ℂ`-linear local trivialization of `ComplexifyBundle E` induced by a real trivialization `t` of `E`. -/
def complexifyTriv {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℝ] :
    letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
    Bundle.Trivialization (Fin r → ℂ) (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E) → B) := by
  letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  let toProd : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E) → Bundle.TotalSpace (F × F) (E ×ᵇ E) :=
    fun x => Bundle.TotalSpace.mk' (F × F) x.1 (x.2.re, x.2.im)
  have htoProd : Continuous toProd := continuous_induced_dom
  let t2 := t.prod t
  exact
    { toFun := fun x => (x.1, fun i => ⟨eF (t ⟨x.1, x.2.re⟩).2 i, eF (t ⟨x.1, x.2.im⟩).2 i⟩)
      invFun := fun p => Bundle.TotalSpace.mk' (Fin r → ℂ) p.1
        ⟨t.symm p.1 (eF.symm (fun i => (p.2 i).re)), t.symm p.1 (eF.symm (fun i => (p.2 i).im))⟩
      source := Bundle.TotalSpace.proj ⁻¹' t.baseSet
      target := t.baseSet ×ˢ Set.univ
      map_source' := fun _ hx => ⟨hx, trivial⟩
      map_target' := fun _ hp => hp.1
      left_inv' := fun x hx => Bundle.TotalSpace.ext rfl (heq_of_eq (by
        change Complexify.mk _ _ = x.2
        have hr : (fun i => (⟨eF (t ⟨x.1, x.2.re⟩).2 i, eF (t ⟨x.1, x.2.im⟩).2 i⟩ : ℂ).re) = eF (t ⟨x.1, x.2.re⟩).2 := rfl
        have hi : (fun i => (⟨eF (t ⟨x.1, x.2.re⟩).2 i, eF (t ⟨x.1, x.2.im⟩).2 i⟩ : ℂ).im) = eF (t ⟨x.1, x.2.im⟩).2 := rfl
        rw [hr, hi, eF.symm_apply_apply, eF.symm_apply_apply, t.symm_apply_apply_mk hx, t.symm_apply_apply_mk hx]))
      right_inv' := fun ⟨b, w⟩ ⟨hb, _⟩ => Prod.ext rfl (funext fun i => Complex.ext
        (by change eF (t ⟨b, t.symm b (eF.symm (fun j => (w j).re))⟩).2 i = (w i).re; rw [t.apply_mk_symm hb, eF.apply_symm_apply])
        (by change eF (t ⟨b, t.symm b (eF.symm (fun j => (w j).im))⟩).2 i = (w i).im; rw [t.apply_mk_symm hb, eF.apply_symm_apply]))
      open_source := t.open_baseSet.preimage ((FiberBundle.continuous_proj (F × F) (E ×ᵇ E)).comp htoProd)
      open_target := t.open_baseSet.prod isOpen_univ
      continuousOn_toFun := ((FiberBundle.continuous_proj (F × F) (E ×ᵇ E)).comp htoProd).continuousOn.prodMk
        (continuousOn_pi.mpr fun i => Complex.equivRealProdCLM.symm.continuous.comp_continuousOn <|
          ((continuous_apply i).comp_continuousOn (eF.continuous.comp_continuousOn
            ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn t2.continuousOn_toFun)).comp
              htoProd.continuousOn (fun _ hx => t2.mem_source.mpr ⟨hx, hx⟩)))).prodMk
          ((continuous_apply i).comp_continuousOn (eF.continuous.comp_continuousOn
            ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn t2.continuousOn_toFun)).comp
              htoProd.continuousOn (fun _ hx => t2.mem_source.mpr ⟨hx, hx⟩)))))
      continuousOn_invFun := (IsInducing.mk (f := toProd) rfl).continuousOn_iff.mpr <|
        (t2.continuousOn_invFun.comp (continuousOn_fst.prodMk
          ((eF.symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => Complex.continuous_re.comp_continuousOn ((continuous_apply i).comp_continuousOn continuousOn_snd))).prodMk
           (eF.symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn continuousOn_snd)))))
          (fun p hp => t2.mem_target.mpr ⟨hp.1, hp.1⟩)).congr fun p hp => by
            let u := eF.symm (fun i => (p.2 i).re); let v := eF.symm (fun i => (p.2 i).im)
            refine t2.injOn (t2.mem_source.mpr ⟨hp.1, hp.1⟩) (t2.map_target (t2.mem_target.mpr ⟨hp.1, hp.1⟩)) ?_
            have hL : t2 ⟨p.1, (t.symm p.1 u, t.symm p.1 v)⟩ = (p.1, (u, v)) := by
              change (p.1, ((t ⟨p.1, t.symm p.1 u⟩).2, (t ⟨p.1, t.symm p.1 v⟩).2)) = (p.1, (u, v))
              rw [t.apply_mk_symm hp.1 u, t.apply_mk_symm hp.1 v]
            exact hL.trans (t2.right_inv (t2.mem_target.mpr ⟨hp.1, hp.1⟩)).symm
      baseSet := t.baseSet
      open_baseSet := t.open_baseSet
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }

lemma complexifyTriv_isLinear {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℝ] :
    letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
    (complexifyTriv eF t).IsLinear ℂ := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  exact ⟨fun b hb =>
    { map_add := fun x y => funext fun i => Complex.ext
        (by change eF (t ⟨b, x.re + y.re⟩).2 i = _; rw [← t.linearEquivAt_apply (R := ℝ) b hb, map_add, map_add]; rfl)
        (by change eF (t ⟨b, x.im + y.im⟩).2 i = _; rw [← t.linearEquivAt_apply (R := ℝ) b hb, map_add, map_add]; rfl)
      map_smul := fun c x => funext fun i => Complex.ext
        (by change eF (t ⟨b, c.re • x.re - c.im • x.im⟩).2 i = (c * _).re
            rw [← t.linearEquivAt_apply (R := ℝ) b hb, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, Complex.mul_re]; rfl)
        (by change eF (t ⟨b, c.im • x.re + c.re • x.im⟩).2 i = (c * _).im
            rw [← t.linearEquivAt_apply (R := ℝ) b hb, map_add, map_smul, map_smul, map_add, map_smul, map_smul, Complex.mul_im]
            change c.im * (eF ((t.linearEquivAt ℝ b hb) x.re) i) + c.re * (eF ((t.linearEquivAt ℝ b hb) x.im) i) =
              c.re * (eF (t ⟨b, x.im⟩).2 i) + c.im * (eF (t ⟨b, x.re⟩).2 i)
            rw [t.linearEquivAt_apply (R := ℝ) b hb, t.linearEquivAt_apply (R := ℝ) b hb]; ring) }⟩

@[instance_reducible]
def instFiberBundleComplexify {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) :
    letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
    FiberBundle (Fin r → ℂ) (ComplexifyBundle E) := by
  letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  exact
    { totalSpaceMk_isInducing' := fun b => by
        have h1 : IsInducing (fun x : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E) =>
            Bundle.TotalSpace.mk' (F × F) (E := E ×ᵇ E) x.1 (x.2.re, x.2.im)) := IsInducing.mk rfl
        have h2 : IsInducing (fun z : Complexify (E b) => Bundle.TotalSpace.mk' (F × F) (E := E ×ᵇ E) b (z.re, z.im)) :=
          (FiberBundle.totalSpaceMk_isInducing (F × F) (E ×ᵇ E) b).comp (IsInducing.mk rfl)
        exact h1.of_comp_iff.mp h2
      trivializationAtlas' := {T | ∃ b : B, T = complexifyTriv eF (trivializationAt F E b)}
      trivializationAt' := fun b => complexifyTriv eF (trivializationAt F E b)
      mem_baseSet_trivializationAt' := fun b => mem_baseSet_trivializationAt F E b
      trivialization_mem_atlas' := fun b => ⟨b, rfl⟩ }

theorem instVectorBundleComplexComplexify {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) :
    letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
    letI := instFiberBundleComplexify E eF
    VectorBundle ℂ (Fin r → ℂ) (ComplexifyBundle E) := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  let _ := instFiberBundleComplexify E eF
  exact
    { trivialization_linear' := fun T hT => by rcases hT.out with ⟨_, hT⟩; rw [hT]; exact complexifyTriv_isLinear eF _
      continuousOn_coordChange' := fun T₁ T₂ h₁ h₂ => by
        rcases h₁.out with ⟨b₁, h₁⟩; rcases h₂.out with ⟨b₂, h₂⟩; subst h₁; subst h₂
        have _ := complexifyTriv_isLinear eF (trivializationAt F E b₁); have _ := complexifyTriv_isLinear eF (trivializationAt F E b₂)
        refine continuousOn_clm_fin_of_cols fun j => ?_
        have hcont : ContinuousOn (fun b => (complexifyTriv eF (trivializationAt F E b₂)
            ((complexifyTriv eF (trivializationAt F E b₁)).invFun (b, Pi.single j (1 : ℂ)))).2)
            ((complexifyTriv eF (trivializationAt F E b₁)).baseSet ∩ (complexifyTriv eF (trivializationAt F E b₂)).baseSet) :=
          (continuous_snd.comp_continuousOn (complexifyTriv eF (trivializationAt F E b₂)).continuousOn_toFun).comp
            ((complexifyTriv eF (trivializationAt F E b₁)).continuousOn_invFun.comp
              (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h.1, trivial⟩)) (fun _ h => h.2)
        refine hcont.congr fun b hb => ?_
        let T1 := complexifyTriv eF (trivializationAt F E b₁)
        let T2 := complexifyTriv eF (trivializationAt F E b₂)
        change T1.coordChangeL ℂ T2 b (Pi.single j 1) = (T2 (T1.invFun (b, Pi.single j 1))).2
        rw [Bundle.Trivialization.coordChangeL_apply T1 T2 hb, T1.mk_symm hb.1]; rfl }

/-- **Odd Chern Classes of a Complexification Are 2-Torsion:** `2 • c_{2m+1}(E_ℂ) = 0`. -/
theorem two_smul_chernClass_complexify_odd {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) (m : ℕ) :
    letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
    letI := instFiberBundleComplexify E eF
    letI := instVectorBundleComplexComplexify E eF
    letI := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E)
    (2 : ℤ) • chernClassGen (ComplexifyBundle E) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ)) (2 * m + 1) = 0 := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  let _ := instFiberBundleComplexify E eF
  let _ := instVectorBundleComplexComplexify E eF
  let _ := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E)
  let eC := ContinuousLinearEquiv.refl ℂ (Fin r → ℂ)
  let _ := instTopologicalSpaceConjTotal (F := Fin r → ℂ) (r := r) (ComplexifyBundle E)
  let _ := instFiberBundleConj (ComplexifyBundle E) eC
  let _ := instVectorBundleComplexConj (ComplexifyBundle E) eC
  let _ := vectorBundleReal_of_complex_fin (r := r) (ConjBundle (ComplexifyBundle E))
  let ψ : ∀ b, ConjBundle (ComplexifyBundle E) b ≃ₗ[ℂ] ComplexifyBundle E b := fun b =>
    { toFun := fun z => ⟨z.val.re, -z.val.im⟩
      invFun := fun z => ⟨⟨z.re, -z.im⟩⟩
      left_inv := fun ⟨⟨_, _⟩⟩ => congrArg ConjFiber.mk (by simp)
      right_inv := fun ⟨_, _⟩ => by simp
      map_add' := fun x y => Complexify.ext rfl (by change -(x.val.im + y.val.im) = _; exact neg_add _ _)
      map_smul' := fun c z => Complexify.ext
        (by change (star c).re • z.val.re - (star c).im • z.val.im = c.re • z.val.re - c.im • (-z.val.im)
            simp [smul_neg])
        (by change -((star c).im • z.val.re + (star c).re • z.val.im) = c.im • z.val.re + c.re • (-z.val.im)
            simp [smul_neg]; abel) }
  let neg2_fn : Bundle.TotalSpace (F × F) (E ×ᵇ E) → Bundle.TotalSpace (F × F) (E ×ᵇ E) :=
    fun p => Bundle.TotalSpace.mk' (F × F) p.1 (p.2.1, -p.2.2)
  have hneg2 : Continuous neg2_fn := continuous_to_totalSpace_vb (g := neg2_fn)
    (FiberBundle.continuous_proj (F × F) (E ×ᵇ E)) fun p₀ => by
    let t := trivializationAt (F × F) (E ×ᵇ E) p₀.1
    refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ p₀.1,
      fun p hp => t.mem_source.mp hp,
      ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).prodMk
        (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).neg).congr fun p hp =>
        Prod.ext rfl (by
          change (trivializationAt F E p₀.1 ⟨p.1, -p.2.2⟩).2 = -(trivializationAt F E p₀.1 ⟨p.1, p.2.2⟩).2
          rw [← (trivializationAt F E p₀.1).linearEquivAt_apply (R := ℝ) p.1 (t.mem_source.mp hp).2, map_neg,
            (trivializationAt F E p₀.1).linearEquivAt_apply (R := ℝ) p.1 (t.mem_source.mp hp).2])⟩
  let φ : C(Bundle.TotalSpace (Fin r → ℂ) (ConjBundle (ComplexifyBundle E)), Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E)) :=
    ⟨fun x => Bundle.TotalSpace.mk' (Fin r → ℂ) x.1 (ψ x.1 x.2),
      continuous_induced_rng.mpr (hneg2.comp
        ((continuous_induced_dom (f := fun x : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E) =>
            Bundle.TotalSpace.mk' (F × F) (E := E ×ᵇ E) x.1 (x.2.re, x.2.im))).comp
          (continuous_induced_dom (f := fun x : Bundle.TotalSpace (Fin r → ℂ) (ConjBundle (ComplexifyBundle E)) =>
            Bundle.TotalSpace.mk' (Fin r → ℂ) x.1 x.2.val))))⟩
  have hpull := chernClassGen_pullback (E := ComplexifyBundle E) (E' := ConjBundle (ComplexifyBundle E))
    eC eC (ContinuousMap.id B) φ ψ (fun _ _ => rfl) (2 * m + 1)
  have hconj := chernClassGen_conj (ComplexifyBundle E) eC (2 * m + 1)
  have hid : ∀ z : IntTopCohomology B (2 * (2 * m + 1)), intTopCohomologyMap (ContinuousMap.id B) (2 * (2 * m + 1)) z = z :=
    fun z => Quotient.inductionOn' z fun _ => rfl
  rw [hid, hconj] at hpull
  have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow, neg_one_zsmul] at hpull
  rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr hpull

/-! ### 2. Integral Pontryagin Classes and 2-Torsion Whitney Formula -/

/-- Integral `k`-th Pontryagin class `p_k(E) := (-1)^k • c_{2k}(E_ℂ) ∈ H^{4k}(B; ℤ)`. -/
def pontryaginClassGen {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) (k : ℕ) : IntTopCohomology B (4 * k) := by
  letI := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  letI := instFiberBundleComplexify E eF
  letI := instVectorBundleComplexComplexify E eF
  letI := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E)
  exact intCohomologyCast (topSSet B) (by omega : 2 * (2 * k) = 4 * k)
    ((-1 : ℤ) ^ k • chernClassGen (ComplexifyBundle E) (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ)) (2 * k))

/-- Integral `k`-th Pontryagin class specialized to `F = EuclideanSpace ℝ (Fin r)`. -/
def pontryaginClass {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (k : ℕ) : IntTopCohomology B (4 * k) :=
  pontryaginClassGen E (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearEquiv k

theorem pontryaginClassGen_zero {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) :
    pontryaginClassGen E eF 0 = intCohomologyOne (topSSet B) := by
  simp [pontryaginClassGen, chernClassGen_zero]; rfl

theorem pontryaginClassGen_gt {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) {k : ℕ} (hk : r < 2 * k) :
    pontryaginClassGen E eF k = 0 := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  let _ := instFiberBundleComplexify E eF; let _ := instVectorBundleComplexComplexify E eF
  let _ := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E)
  unfold pontryaginClassGen; rw [chernClassGen_gt _ _ hk, zsmul_zero, map_zero]

/-- Naturality of integral Pontryagin classes under fiberwise `ℝ`-linear bundle isomorphisms. -/
theorem pontryaginClassGen_pullback {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} (eF : F ≃L[ℝ] (Fin r → ℝ)) (eF' : F' ≃L[ℝ] (Fin r → ℝ))
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' ≃ₗ[ℝ] E (f b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v))
    (k : ℕ) :
    intTopCohomologyMap f (4 * k) (pontryaginClassGen E eF k) = pontryaginClassGen E' eF' k := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F) (r := r) E
  let _ := instFiberBundleComplexify E eF; let _ := instVectorBundleComplexComplexify E eF
  let _ := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E)
  let _ := instTopologicalSpaceComplexifyTotal (F := F') (r := r) E'
  let _ := instFiberBundleComplexify E' eF'; let _ := instVectorBundleComplexComplexify E' eF'
  let _ := vectorBundleReal_of_complex_fin (r := r) (ComplexifyBundle E')
  let ψC : ∀ b', ComplexifyBundle E' b' ≃ₗ[ℂ] ComplexifyBundle E (f b') := fun b' =>
    { toFun := fun z => ⟨ψ b' z.re, ψ b' z.im⟩
      invFun := fun w => ⟨(ψ b').symm w.re, (ψ b').symm w.im⟩
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      map_add' := fun x y => Complexify.ext
        (by change ψ b' (x.re + y.re) = _; exact map_add _ _ _)
        (by change ψ b' (x.im + y.im) = _; exact map_add _ _ _)
      map_smul' := fun c z => Complexify.ext
        (by change ψ b' (c.re • z.re - c.im • z.im) = _; rw [map_sub, map_smul, map_smul]; rfl)
        (by change ψ b' (c.im • z.re + c.re • z.im) = _; rw [map_add, map_smul, map_smul]; rfl) }
  let φ2_fn : Bundle.TotalSpace (F' × F') (E' ×ᵇ E') → Bundle.TotalSpace (F × F) (E ×ᵇ E) :=
    fun p => Bundle.TotalSpace.mk' (F × F) (f p.1) (ψ p.1 p.2.1, ψ p.1 p.2.2)
  have hφ2 : Continuous φ2_fn := continuous_to_totalSpace_vb (g := φ2_fn)
    (f.continuous.comp (FiberBundle.continuous_proj (F' × F') (E' ×ᵇ E'))) fun p₀ => by
    let t := trivializationAt F E (f p₀.1)
    let U := (fun p : Bundle.TotalSpace (F' × F') (E' ×ᵇ E') => f p.1) ⁻¹' t.baseSet
    refine ⟨U, t.open_baseSet.preimage (f.continuous.comp (FiberBundle.continuous_proj _ _)),
      mem_baseSet_trivializationAt F E (f p₀.1), fun _ hp => ⟨hp, hp⟩, ?_⟩
    have h1 : ContinuousOn (fun p : Bundle.TotalSpace (F' × F') (E' ×ᵇ E') => (t (φ (prodPr1 E' E' p))).2) U :=
      (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp (φ.continuous.comp (prodPr1 E' E').continuous).continuousOn
        (fun p hp => by rw [t.mem_source, show (φ (prodPr1 E' E' p)).1 = f p.1 from congrArg Bundle.TotalSpace.proj (hφ_eq p.1 p.2.1)]; exact hp)
    have h2 : ContinuousOn (fun p : Bundle.TotalSpace (F' × F') (E' ×ᵇ E') => (t (φ (prodPr1 E' E' (prodSwap E' E' p)))).2) U :=
      (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp (φ.continuous.comp ((prodPr1 E' E').continuous.comp (prodSwap E' E').continuous)).continuousOn
        (fun p hp => by rw [t.mem_source, show (φ (prodPr1 E' E' (prodSwap E' E' p))).1 = f p.1 from congrArg Bundle.TotalSpace.proj (hφ_eq p.1 p.2.2)]; exact hp)
    exact (h1.prodMk h2).congr fun p _ => Prod.ext (congrArg (fun x => (t x).2) (hφ_eq p.1 p.2.1).symm) (congrArg (fun x => (t x).2) (hφ_eq p.1 p.2.2).symm)
  let φC : C(Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E'), Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E)) :=
    ⟨fun x => Bundle.TotalSpace.mk' (Fin r → ℂ) (f x.1) (ψC x.1 x.2),
      continuous_induced_rng.mpr (hφ2.comp (continuous_induced_dom (f := fun x : Bundle.TotalSpace (Fin r → ℂ) (ComplexifyBundle E') =>
        Bundle.TotalSpace.mk' (F' × F') (E := E' ×ᵇ E') x.1 (x.2.re, x.2.im))))⟩
  unfold pontryaginClassGen
  rw [intTopCohomologyMap_cast, map_zsmul, chernClassGen_pullback (ContinuousLinearEquiv.refl ℂ _) (ContinuousLinearEquiv.refl ℂ _) f φC ψC (fun _ _ => rfl)]

/-- **2-Torsion Whitney Sum Formula for Integral Pontryagin Classes:**
`2 • (p_n(E₁ ⊕ E₂) - ∑_{i=0}^n p_i(E₁) ⌣ p_{n-i}(E₂)) = 0`. -/
theorem pontryaginClassGen_whitney_sum_two_torsion {B F₁ F₂ : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} (eF₁ : F₁ ≃L[ℝ] (Fin r₁ → ℝ)) (eF₂ : F₂ ≃L[ℝ] (Fin r₂ → ℝ))
    (eF₁₂ : (F₁ × F₂) ≃L[ℝ] (Fin (r₁ + r₂) → ℝ)) (n : ℕ) :
    (2 : ℤ) • (pontryaginClassGen (F := F₁ × F₂) (E₁ ×ᵇ E₂) eF₁₂ n -
      ∑ i : Fin (n + 1), intCohomologyCast (topSSet B) (by omega : 4 * i.1 + 4 * (n - i.1) = 4 * n)
        (intCup (topSSet B) (pontryaginClassGen E₁ eF₁ i.1) (pontryaginClassGen E₂ eF₂ (n - i.1)))) = 0 := by
  let _ := instTopologicalSpaceComplexifyTotal (F := F₁) (r := r₁) E₁
  let _ := instFiberBundleComplexify E₁ eF₁; let _ := instVectorBundleComplexComplexify E₁ eF₁
  let _ := vectorBundleReal_of_complex_fin (r := r₁) (ComplexifyBundle E₁)
  let _ := instTopologicalSpaceComplexifyTotal (F := F₂) (r := r₂) E₂
  let _ := instFiberBundleComplexify E₂ eF₂; let _ := instVectorBundleComplexComplexify E₂ eF₂
  let _ := vectorBundleReal_of_complex_fin (r := r₂) (ComplexifyBundle E₂)
  let _ := instTopologicalSpaceComplexifyTotal (F := F₁ × F₂) (r := r₁ + r₂) (E₁ ×ᵇ E₂)
  let _ := instFiberBundleComplexify (E₁ ×ᵇ E₂) eF₁₂; let _ := instVectorBundleComplexComplexify (E₁ ×ᵇ E₂) eF₁₂
  let _ := vectorBundleReal_of_complex_fin (r := r₁ + r₂) (ComplexifyBundle (E₁ ×ᵇ E₂))
  let e1 := ContinuousLinearEquiv.refl ℂ (Fin r₁ → ℂ)
  let e2 := ContinuousLinearEquiv.refl ℂ (Fin r₂ → ℂ)
  let e12L : ((Fin r₁ → ℂ) × (Fin r₂ → ℂ)) ≃ₗ[ℂ] (Fin (r₁ + r₂) → ℂ) :=
    { toFun := fun p k => Fin.addCases p.1 p.2 k
      invFun := fun w => (fun i => w (Fin.castAdd r₂ i), fun j => w (Fin.natAdd r₁ j))
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp)
      right_inv := fun w => funext fun k => Fin.addCases (fun i => by simp) (fun j => by simp) k
      map_add' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_smul' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k }
  let e12 : ((Fin r₁ → ℂ) × (Fin r₂ → ℂ)) ≃L[ℂ] (Fin (r₁ + r₂) → ℂ) :=
    { e12L with
      continuous_toFun := e12L.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e12L.symm.toLinearMap.continuous_of_finiteDimensional }
  let ψ : ∀ b, ComplexifyBundle (E₁ ×ᵇ E₂) b ≃ₗ[ℂ] (ComplexifyBundle E₁ ×ᵇ ComplexifyBundle E₂) b := fun b =>
    { toFun := fun z => (⟨z.re.1, z.im.1⟩, ⟨z.re.2, z.im.2⟩)
      invFun := fun p => ⟨(p.1.re, p.2.re), (p.1.im, p.2.im)⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ_fn : Bundle.TotalSpace (Fin (r₁ + r₂) → ℂ) (ComplexifyBundle (E₁ ×ᵇ E₂)) →
      Bundle.TotalSpace ((Fin r₁ → ℂ) × (Fin r₂ → ℂ)) (ComplexifyBundle E₁ ×ᵇ ComplexifyBundle E₂) :=
    fun x => Bundle.TotalSpace.mk' ((Fin r₁ → ℂ) × (Fin r₂ → ℂ)) x.1 (ψ x.1 x.2)
  have hφ : Continuous φ_fn := continuous_to_totalSpace_vb (g := φ_fn)
    (FiberBundle.continuous_proj (Fin (r₁ + r₂) → ℂ) (ComplexifyBundle (E₁ ×ᵇ E₂))) fun x₀ => by
    let t₁ := trivializationAt F₁ E₁ x₀.1; let t₂ := trivializationAt F₂ E₂ x₀.1
    let U := (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin (r₁ + r₂) → ℂ) (ComplexifyBundle (E₁ ×ᵇ E₂)) → B) ⁻¹' (t₁.baseSet ∩ t₂.baseSet)
    refine ⟨U, (t₁.open_baseSet.inter t₂.open_baseSet).preimage (FiberBundle.continuous_proj _ _),
      ⟨mem_baseSet_trivializationAt _ _ x₀.1, mem_baseSet_trivializationAt _ _ x₀.1⟩, fun _ hx => hx, ?_⟩
    have hto : Continuous (fun x : Bundle.TotalSpace (Fin (r₁ + r₂) → ℂ) (ComplexifyBundle (E₁ ×ᵇ E₂)) =>
        Bundle.TotalSpace.mk' ((F₁ × F₂) × (F₁ × F₂)) (E := (E₁ ×ᵇ E₂) ×ᵇ (E₁ ×ᵇ E₂)) x.1 (x.2.re, x.2.im)) := continuous_induced_dom
    let tP := (t₁.prod t₂).prod (t₁.prod t₂)
    have htr : ContinuousOn (fun x => (tP (Bundle.TotalSpace.mk' ((F₁ × F₂) × (F₁ × F₂)) (E := (E₁ ×ᵇ E₂) ×ᵇ (E₁ ×ᵇ E₂)) x.1 (x.2.re, x.2.im))).2) U :=
      (continuous_snd.comp_continuousOn tP.continuousOn_toFun).comp hto.continuousOn (fun _ hx => tP.mem_source.mpr ⟨hx, hx⟩)
    exact (continuousOn_pi.mpr fun i => Complex.equivRealProdCLM.symm.continuous.comp_continuousOn <|
        ((continuous_apply i).comp_continuousOn (eF₁.continuous.comp_continuousOn (continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn htr)))).prodMk
        ((continuous_apply i).comp_continuousOn (eF₁.continuous.comp_continuousOn (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn htr))))).prodMk
      (continuousOn_pi.mpr fun j => Complex.equivRealProdCLM.symm.continuous.comp_continuousOn <|
        ((continuous_apply j).comp_continuousOn (eF₂.continuous.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn htr)))).prodMk
        ((continuous_apply j).comp_continuousOn (eF₂.continuous.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn htr)))))
  have hiso : chernClassGen (ComplexifyBundle (E₁ ×ᵇ E₂)) (ContinuousLinearEquiv.refl ℂ (Fin (r₁ + r₂) → ℂ)) (2 * n) =
      chernClassGen (F := (Fin r₁ → ℂ) × (Fin r₂ → ℂ)) (ComplexifyBundle E₁ ×ᵇ ComplexifyBundle E₂) e12 (2 * n) := by
    have h := chernClassGen_pullback (E := ComplexifyBundle E₁ ×ᵇ ComplexifyBundle E₂) (E' := ComplexifyBundle (E₁ ×ᵇ E₂))
      e12 (ContinuousLinearEquiv.refl ℂ (Fin (r₁ + r₂) → ℂ)) (ContinuousMap.id B) ⟨φ_fn, hφ⟩ ψ (fun _ _ => rfl) (2 * n)
    have hid : ∀ z : IntTopCohomology B (2 * (2 * n)), intTopCohomologyMap (ContinuousMap.id B) (2 * (2 * n)) z = z :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    exact h.symm.trans (hid _)
  rw [zsmul_sub, sub_eq_zero]
  unfold pontryaginClassGen
  rw [hiso, chernClassGen_whitney_sum (ComplexifyBundle E₁) (ComplexifyBundle E₂) e1 e2 e12 (2 * n)]
  have hsum_smul : ∀ {ι : Type} (a : ℤ) (s : Finset ι) (g : ι → IntTopCohomology B (4 * n)),
      a • ∑ i ∈ s, g i = ∑ i ∈ s, a • g i := fun _ _ _ => Finset.smul_sum
  simp only [chernSeqMul, map_sum, map_zsmul]
  rw [hsum_smul, hsum_smul, hsum_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * n + 1) => Even j.1)]
  have hodd : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => ¬Even j.1),
      (2 : ℤ) • ((-1 : ℤ) ^ n • intCohomologyCast (topSSet B) (by omega : 2 * (2 * n) = 4 * n)
        (intCohomologyCast (topSSet B) (by omega : 2 * j.1 + 2 * (2 * n - j.1) = 2 * (2 * n))
          (intCup (topSSet B) (chernClassGen (ComplexifyBundle E₁) e1 j.1) (chernClassGen (ComplexifyBundle E₂) e2 (2 * n - j.1)))))) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rcases Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
      have h2m_gen : ∀ {a : ℕ}, a = 2 * m + 1 → (2 : ℤ) • chernClassGen (ComplexifyBundle E₁) e1 a = 0 := by
        rintro _ rfl; exact two_smul_chernClass_complexify_odd E₁ eF₁ m
      have h2m := h2m_gen hm
      have hterm : (2 : ℤ) • intCup (topSSet B) (chernClassGen (ComplexifyBundle E₁) e1 j.1)
          (chernClassGen (ComplexifyBundle E₂) e2 (2 * n - j.1)) = 0 := by
        have h0 := congrArg (fun x => intCup (topSSet B) x (chernClassGen (ComplexifyBundle E₂) e2 (2 * n - j.1))) h2m
        rw [map_zsmul, map_zero, LinearMap.zero_apply] at h0; exact h0
      rw [intCohomologyCast_comp, ← mul_zsmul, mul_comm (2 : ℤ), mul_zsmul, ← map_zsmul, hterm, map_zero, zsmul_zero]
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun j hj => ⟨j.1 / 2, by have := j.2; omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
      rcases (Finset.mem_filter.mp hj₁).2 with ⟨m₁, hm₁⟩; rcases (Finset.mem_filter.mp hj₂).2 with ⟨m₂, hm₂⟩
      have h' : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val h; omega))
    (fun i _ => ⟨⟨2 * i.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.1, by dsimp only; omega⟩⟩, Fin.ext (by dsimp only; omega)⟩)
    (fun j hj => by
      rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
      have hrem : 2 * n - j.1 = 2 * (n - j.1 / 2) := by omega
      have heq1 : j.1 = 2 * (j.1 / 2) := by omega
      have hcup_eq : ∀ {a b : ℕ} (ha : j.1 = a) (hb : 2 * n - j.1 = b),
          intCohomologyCast (topSSet B) (by omega : 2 * j.1 + 2 * (2 * n - j.1) = 2 * (2 * n))
            (intCup (topSSet B) (chernClassGen (ComplexifyBundle E₁) e1 j.1) (chernClassGen (ComplexifyBundle E₂) e2 (2 * n - j.1))) =
          intCohomologyCast (topSSet B) (by omega : 2 * a + 2 * b = 2 * (2 * n))
            (intCup (topSSet B) (chernClassGen (ComplexifyBundle E₁) e1 a) (chernClassGen (ComplexifyBundle E₂) e2 b)) := by
        rintro _ _ rfl rfl; rfl
      rw [hcup_eq heq1 hrem, intCohomologyCast_comp]
      change (2 : ℤ) • ((-1 : ℤ) ^ n • intCohomologyCast (topSSet B) _
        (intCup (topSSet B) (chernClassGen (ComplexifyBundle E₁) e1 (2 * (j.1 / 2)))
          (chernClassGen (ComplexifyBundle E₂) e2 (2 * (n - j.1 / 2))))) =
        (2 : ℤ) • ((-1 : ℤ) ^ (n - j.1 / 2) • intCohomologyCast (topSSet B) _
          ((-1 : ℤ) ^ (j.1 / 2) • intCup (topSSet B)
            (intCohomologyCast (topSSet B) _ (chernClassGen (ComplexifyBundle E₁) e1 (2 * (j.1 / 2))))
            (intCohomologyCast (topSSet B) _ (chernClassGen (ComplexifyBundle E₂) e2 (2 * (n - j.1 / 2))))))
      rw [intCup_cast_left, intCup_cast_right, map_zsmul, intCohomologyCast_comp,
        intCohomologyCast_comp, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
      congr 1; rw [mul_assoc, ← pow_add, show n - j.1 / 2 + j.1 / 2 = n by have := j.2; omega])

/-! ### 3. Non-Vacuous Witnesses: `PUnit` and `γ₁^ℂ → ℂℙ¹` -/

/-- `H^2(ℂℙ¹; ℤ) ≃ₗ[ℤ] ℤ` sending `cpHyperplaneClass 1 ↦ 1`. -/
def cpOneH2EquivInt : IntTopCohomology (ComplexProjSpace 2) 2 ≃ₗ[ℤ] ℤ := by
  let eP : ComplexProjSpace 2 ≃ₜ PUnit.{1} × ComplexProjSpace 2 :=
    ⟨⟨fun x => (PUnit.unit, x), Prod.snd, fun _ => rfl, fun _ => rfl⟩, continuous_const.prodMk continuous_id, continuous_snd⟩
  let eLH : LerayHirschDom PUnit.{1} 2 2 ≃ₗ[ℤ] IntTopCohomology (PUnit.{1} × ComplexProjSpace 2) 2 :=
    LinearEquiv.ofBijective _ (lerayHirschProd_bijective PUnit.{1} 1 2)
  let eTop : IntTopCohomology (ComplexProjSpace 2) 2 ≃ₗ[ℤ] IntTopCohomology (PUnit.{1} × ComplexProjSpace 2) 2 :=
    LinearEquiv.ofLinearMap (intTopCohomologyMap ⟨eP.symm, eP.symm.continuous⟩ 2) (intTopCohomologyMap ⟨eP, eP.continuous⟩ 2)
      (LinearMap.ext fun z => (intTopCohomologyMap_comp_eq_ca (f := ⟨eP.symm, eP.symm.continuous⟩) (g := ⟨eP, eP.continuous⟩)
        (h := ContinuousMap.id _) (fun _ => rfl) 2 z).trans (Quotient.inductionOn' z fun _ => rfl))
      (LinearMap.ext fun z => (intTopCohomologyMap_comp_eq_ca (f := ⟨eP, eP.continuous⟩) (g := ⟨eP.symm, eP.symm.continuous⟩)
        (h := ContinuousMap.id _) (fun _ => rfl) 2 z).trans (Quotient.inductionOn' z fun _ => rfl))
  let eDom : LerayHirschDom PUnit.{1} 2 2 ≃ₗ[ℤ] IntTopCohomology PUnit.{1} 0 :=
    { toFun := fun c => c ⟨⟨1, by omega⟩, by omega⟩
      invFun := fun x i => if hi : i.1.1 = 1 then intCohomologyCast (topSSet PUnit.{1}) (by omega) x else 0
      left_inv := fun c => funext fun i => by
        by_cases hi : i.1.1 = 1
        · have hidx : i = ⟨⟨1, by omega⟩, by omega⟩ := Subtype.ext (Fin.ext hi)
          simp only [hi, ↓reduceDIte]; revert hi; rw [hidx]; intro _; rfl
        · simp only [hi, ↓reduceDIte]
          have := intPUnitCohomology_pos_subsingleton (2 - 2 * i.1.1) (by have := i.1.2; omega)
          exact Subsingleton.elim 0 (c i)
      right_inv := fun _ => by simp; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eTop.trans (eLH.symm.trans (eDom.trans intPUnitCohomologyZeroEquiv))

theorem cpOneH2EquivInt_hyperplaneClass : cpOneH2EquivInt (cpHyperplaneClass 1) = 1 := by
  let eLH : LerayHirschDom PUnit.{1} 2 2 ≃ₗ[ℤ] IntTopCohomology (PUnit.{1} × ComplexProjSpace 2) 2 :=
    LinearEquiv.ofBijective _ (lerayHirschProd_bijective PUnit.{1} 1 2)
  let c1 : LerayHirschDom PUnit.{1} 2 2 := fun i =>
    if hi : i.1.1 = 1 then intCohomologyCast (topSSet PUnit.{1}) (by omega) (intCohomologyOne (topSSet PUnit.{1})) else 0
  have hc1 : eLH c1 = intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 1) := by
    change ∑ i : {j : Fin 2 // 2 * j.1 ≤ 2}, _ = _
    have hsum : (∑ i : {j : Fin 2 // 2 * j.1 ≤ 2},
        intCohomologyCast (topSSet (PUnit.{1} × ComplexProjSpace 2)) (by omega : (2 - 2 * i.1.1) + 2 * i.1.1 = 2)
          (intCup (topSSet (PUnit.{1} × ComplexProjSpace 2)) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ _ (c1 i))
            (intCupPow2 (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 1)) i.1.1))) =
        intCohomologyCast (topSSet (PUnit.{1} × ComplexProjSpace 2)) (by omega : (2 - 2 * 1) + 2 * 1 = 2)
          (intCup (topSSet (PUnit.{1} × ComplexProjSpace 2))
            (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ 0 (intCohomologyOne (topSSet PUnit.{1})))
            (intCupPow2 (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 1)) 1)) := by
      rw [Finset.sum_eq_single ⟨⟨1, by omega⟩, by omega⟩]
      · simp [c1]; rfl
      · intro i _ hne; have hi : i.1.1 ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
        simp only [c1, hi, ↓reduceDIte, map_zero, LinearMap.zero_apply]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, intTopCohomologyMap_one, intCup_one_left]
    change intCohomologyCast _ _ (intCup _ (intCohomologyOne _) _) = _
    exact intCup_one_left _ _
  change intPUnitCohomologyZeroEquiv ((eLH.symm (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 1))) ⟨⟨1, by omega⟩, by omega⟩) = 1
  rw [← hc1, eLH.symm_apply_apply]; rfl

/-- **Non-vacuous Chern-class witness:** the tautological complex line bundle `γ₁^ℂ → ℙ(ℂ²) ≃ ℂℙ¹`
satisfies `(cpSpaceHomeoBundle 2)^* c_1(γ₁^ℂ) = -cpHyperplaneClass 1`, evaluates to `-1` in
`H^2(ℂℙ¹; ℤ) ≃ₗ[ℤ] ℤ`, and is nonzero. -/
theorem tautLine_cpOne_chernClass_eval :
    letI := compactSpace_complexProjBundle (E := cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instFiberBundleTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instVectorBundleComplexTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instVectorBundleRealTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    cpOneH2EquivInt (intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2
      (chernClassGen (TautLineBundle (Fin 2 → ℂ) (cpTrivBundle 2))
        (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1)) = -1 := by
  let _ := compactSpace_complexProjBundle (E := cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ := instFiberBundleTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ := instVectorBundleComplexTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ := instVectorBundleRealTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  rw [chernClassGen_top (TautLineBundle (Fin 2 → ℂ) (cpTrivBundle 2)) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm]
  have hneg : intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2
      (complexEulerClassGen (TautLineBundle (Fin 2 → ℂ) (cpTrivBundle 2)) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) =
      -cpHyperplaneClass 1 := by
    change _ = -intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2
      (-complexEulerClassGen (TautLineBundle (Fin 2 → ℂ) (cpTrivBundle 2)) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
    rw [map_neg, neg_neg]
  rw [hneg, map_neg, cpOneH2EquivInt_hyperplaneClass]

theorem tautLine_cpOne_chernClass_ne_zero :
    letI := compactSpace_complexProjBundle (E := cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instFiberBundleTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instVectorBundleComplexTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    letI := instVectorBundleRealTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    chernClassGen (TautLineBundle (Fin 2 → ℂ) (cpTrivBundle 2))
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1 ≠ 0 := by
  intro h0
  have h := tautLine_cpOne_chernClass_eval
  rw [h0, map_zero, map_zero] at h
  norm_num at h

/-- Non-vacuous Pontryagin-class witness: trivial rank-`r` real bundle over `PUnit`. -/
theorem pontryaginClassGen_punit (r k : ℕ) :
    pontryaginClassGen (Bundle.Trivial PUnit.{1} (Fin r → ℝ)) (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)) k =
      if hk : k = 0 then intCohomologyCast (topSSet PUnit.{1}) (by omega) (intCohomologyOne (topSSet PUnit.{1})) else 0 := by
  cases k with
  | zero => simp only [↓reduceDIte]; exact pontryaginClassGen_zero _ _
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have := intPUnitCohomology_pos_subsingleton (4 * (k' + 1)) (by omega)
    exact Subsingleton.elim _ 0

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
