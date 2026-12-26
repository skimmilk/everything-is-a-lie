/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGluing

/-!
# Transitivity of Collared `θ`-Bordisms

Constructs:
1. `ThetaBordism.tau`, `mfderiv_add_const_apply`, `normalSubspace_add_const`,
   `normalGaussMap_add_const`, `bordismNormalGaussMap_add_const`:
   height projection and invariance of normal subspaces/Gauss maps under constant translations.
2. `ThetaBordism.trans`: glues `B₁ : ThetaBordism hN1 s u` (height `L₁`) and
   `B₂ : ThetaBordism hN1 u t` (height `L₂`) along their smooth open collars using
   `OpenGlueData`, producing a collared `θ`-bordism of height `L₁ + L₂`.
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Height Projection and Constant Ambient Translations -/

section AmbientShift

/-- Vertical height coordinate `τ(z) = (E z)_{n+k}` of a collared `θ`-bordism. -/
def ThetaBordism.tau {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (B : ThetaBordism hN1 s t) (z : B.U) : ℝ :=
  (B.E z) (Fin.last (n + k))

lemma ThetaBordism.continuous_tau {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (B : ThetaBordism hN1 s t) :
    Continuous B.tau :=
  (EuclideanSpace.proj (Fin.last (n + k))).continuous.comp B.E_smooth.continuous

lemma mfderiv_add_const_apply {m D : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {f : M → EuclideanSpace ℝ (Fin D)} (hf : ContMDiff (𝓡 m) (𝓡 D) ∞ f)
    (c : EuclideanSpace ℝ (Fin D)) (x : M) (v : TangentSpace (𝓡 m) x) :
    (mfderiv (𝓡 m) (𝓡 D) (fun y => f y + c) x v : EuclideanSpace ℝ (Fin D)) =
      (mfderiv (𝓡 m) (𝓡 D) f x v : EuclideanSpace ℝ (Fin D)) := by
  have hc : ContMDiff (𝓡 D) (𝓡 D) ∞ (fun w : EuclideanSpace ℝ (Fin D) => w + c) :=
    contMDiff_id.add contMDiff_const
  have hcomp := mfderiv_comp x ((hc (f x)).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))
  have hadd : mfderiv (𝓡 D) (𝓡 D) (fun w : EuclideanSpace ℝ (Fin D) => w + c) (f x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)) := by
    rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_id (f x) |>.add_const c).fderiv
  have h1 := DFunLike.congr_fun hcomp v
  change (mfderiv (𝓡 m) (𝓡 D) (fun y => f y + c) x v : EuclideanSpace ℝ (Fin D)) = _ at h1
  rw [h1]
  change (mfderiv (𝓡 D) (𝓡 D) (fun w => w + c) (f x) (mfderiv (𝓡 m) (𝓡 D) f x v) :
    EuclideanSpace ℝ (Fin D)) = _
  rw [hadd]; rfl

lemma mfderiv_add_const_injective {m D : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {f : M → EuclideanSpace ℝ (Fin D)} (hf : ContMDiff (𝓡 m) (𝓡 D) ∞ f)
    (c : EuclideanSpace ℝ (Fin D)) (x : M) (himm : Injective (mfderiv (𝓡 m) (𝓡 D) f x)) :
    Injective (mfderiv (𝓡 m) (𝓡 D) (fun y => f y + c) x) := fun v₁ v₂ hv =>
  himm ((mfderiv_add_const_apply hf c x v₁).symm.trans (hv.trans (mfderiv_add_const_apply hf c x v₂)))

lemma normalSubspace_add_const {m D : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {f : M → EuclideanSpace ℝ (Fin D)} (hf : ContMDiff (𝓡 m) (𝓡 D) ∞ f)
    (c : EuclideanSpace ℝ (Fin D)) (x : M) :
    normalSubspace m (fun y => f y + c) x = normalSubspace m f x := by
  unfold normalSubspace tangentSubspace; congr 1
  ext w
  exact ⟨fun ⟨v, hv⟩ => ⟨v, (mfderiv_add_const_apply hf c x v).symm.trans hv⟩,
    fun ⟨v, hv⟩ => ⟨v, (mfderiv_add_const_apply hf c x v).trans hv⟩⟩

lemma normalGaussMap_add_const {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) (c : EuclideanSpace ℝ (Fin (n + k))) (x : M) :
    normalGaussMap n (fun y => e y + c)
      (fun y => mfderiv_add_const_injective he c y (he_imm y)) hN x =
    normalGaussMap n e he_imm hN x := by
  apply Subtype.ext; ext i j
  simp only [normalGaussMap, normalProjMatrix, normalProjOp, normalProj, normalSubspace_add_const he c x]

lemma bordismNormalGaussMap_add_const {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))} (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    (hE_imm : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z))
    (hN1 : n + k + 1 ≤ N) (c : EuclideanSpace ℝ (Fin (n + k + 1))) (z : U) :
    bordismNormalGaussMap (n := n) (k := k) (N := N) (fun w => E w + c)
      (fun w => mfderiv_add_const_injective hE c w (hE_imm w)) hN1 z =
    bordismNormalGaussMap (n := n) (k := k) (N := N) E hE_imm hN1 z :=
  bordismNormalGaussMap_eq_of_normalSubspace_eq _ _ hN1 (normalSubspace_add_const hE c z)

end AmbientShift

/-! ### 2. Transitivity of Collared `θ`-Bordisms (`ThetaBordism.trans`) -/

section Transitivity

/-- Diffeomorphism between two empty manifolds. -/
private def emptyDiffeo {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    (hM : IsEmpty M) (hM' : IsEmpty M') : Diffeomorph I I' M M' ∞ where
  toEquiv := Equiv.equivOfIsEmpty M M'
  contMDiff_toFun x := hM.elim x
  contMDiff_invFun y := hM'.elim y

/-- Vertical translation vector `(0, L) ∈ ℝ^{m+1}`. -/
private def shiftLastVec (m : ℕ) (L : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  snocVec m (0, L)

@[simp] private lemma shiftLastVec_last (m : ℕ) (L : ℝ) :
    shiftLastVec m L (Fin.last m) = L := by
  simp [shiftLastVec, snocVec, Fin.snoc]

@[simp] private lemma snocVec_add_shiftLastVec {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t L : ℝ) :
    snocVec m (x, t) + shiftLastVec m L = snocVec m (x, t + L) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [shiftLastVec, snocVec, Fin.snoc]
  · simp [shiftLastVec, snocVec, Fin.snoc]

/-- Restricting a smooth immersion to an open subset preserves `normalSubspace`. -/
private lemma normalSubspace_comp_opens_val {m D : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
    {O : TopologicalSpace.Opens U} {f : U → EuclideanSpace ℝ (Fin D)}
    (hf : ContMDiff (𝓡 m) (𝓡 D) ∞ f) (z : O) :
    normalSubspace m (fun w : O => f w.1) z = normalSubspace m f z.1 := by
  unfold normalSubspace tangentSubspace; congr 1
  have hcomp := mfderiv_comp z ((hf z.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 m) (n := ∞) (U := O) z).mdifferentiableAt (by simp))
  have hbij := mfderiv_opens_subtype_val_bijective (m := m) O z
  ext v; constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mfderiv (𝓡 m) (𝓡 m) Subtype.val z a, (DFunLike.congr_fun hcomp a).symm⟩
  · rintro ⟨b, rfl⟩; obtain ⟨a, rfl⟩ := hbij.2 b
    exact ⟨a, DFunLike.congr_fun hcomp a⟩

section GluedCollars

variable {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
  {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
  {s u t : ThetaSingularManifold n k N hN θ X}
  (B₁ : ThetaBordism hN1 s u) (B₂ : ThetaBordism hN1 u t)
  {δ : ℝ} (hδ_pos : 0 < δ)
  {U₁ : TopologicalSpace.Opens B₁.U} {U₂ : TopologicalSpace.Opens B₂.U}
  (hU₁ : ∀ z : B₁.U, z ∈ U₁ ↔ -δ < B₁.tau z ∧ B₁.tau z < B₁.L + δ)
  (hU₂ : ∀ w : B₂.U, w ∈ U₂ ↔ -δ < B₂.tau w ∧ B₂.tau w < B₂.L + δ)
  (G : OpenGlueData (n + 1) U₁ U₂)
  (E : G.Space → EuclideanSpace ℝ (Fin (n + k + 1)))
  (hE₁ : ∀ z : U₁, E (G.ι₁ z) = B₁.E z.1)
  (hE₂ : ∀ w : U₂, E (G.ι₂ w) = B₂.E w.1 + shiftLastVec (n + k) B₁.L)
  (hE_cont : Continuous E)

private def gluedLeftCollar (hδ1 : δ < B₁.δ) (hδL1 : 2 * δ < B₁.L) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      (⟨{q : G.Space | E q (Fin.last (n + k)) < δ},
        isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_cont)
          continuous_const⟩ : TopologicalSpace.Opens G.Space) ∞ :=
  let Onew : TopologicalSpace.Opens G.Space :=
    ⟨{q : G.Space | E q (Fin.last (n + k)) < δ},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_cont) continuous_const⟩
  if hne : Nonempty U₁ then
    let z₀ : U₁ := Classical.choice hne
    have hq_range : ∀ q : Onew, ∃ z : U₁, G.ι₁ z = q.1 := fun q => by
      rcases Quotient.exists_rep q.1 with ⟨z | w, hrep⟩
      · exact ⟨z, hrep⟩
      · exfalso
        have hqτ : E q.1 (Fin.last (n + k)) < δ := q.2
        have hw : -δ < B₂.tau w.1 := ((hU₂ w.1).mp w.2).1
        have hEq : E q.1 = B₂.E w.1 + shiftLastVec (n + k) B₁.L := by rw [← hrep]; exact hE₂ w
        have htau : E q.1 (Fin.last (n + k)) = B₂.tau w.1 + B₁.L := by rw [hEq]; simp [ThetaBordism.tau]
        linarith
    pushShiftedCollar (c := -δ) (d := δ) (s0 := 0) B₁.leftCollar G.ι₁ G.contMDiff_ι₁ (G.embed₁ z₀).symm
      (G.embed₁_symm_ι₁ z₀)
      (fun q => by obtain ⟨z, hz⟩ := hq_range q; rw [← hz, G.embed₁_symm_ι₁])
      (fun q => by obtain ⟨z, hz⟩ := hq_range q; rw [← hz]; exact G.contMDiffAt_embed₁_symm z₀ z)
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun x r => (hU₁ _).mpr <| by
        have hτ : B₁.tau (B₁.leftCollar (x, ⟨r.1 - 0, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 = r.1 - 0 := by
          simp [ThetaBordism.tau, B₁.leftCollar_E]
        exact ⟨by linarith [r.2.1], by linarith [r.2.2, B₁.L_pos]⟩)
      (fun x r => by
        change E (G.ι₁ _) (Fin.last (n + k)) < δ; rw [hE₁]; simp [B₁.leftCollar_E]; linarith [r.2.2])
      (fun q => by
        obtain ⟨z, hz⟩ := hq_range q
        have hsub : (G.embed₁ z₀).symm q.1 = z := by rw [← hz, G.embed₁_symm_ι₁]
        rw [hsub]; have hqτ : E q.1 (Fin.last (n + k)) < δ := q.2
        rw [← hz, hE₁] at hqτ; exact lt_trans hqτ hδ1)
      (fun q => by
        obtain ⟨z, hz⟩ := hq_range q
        have hsub : (G.embed₁ z₀).symm q.1 = z := by rw [← hz, G.embed₁_symm_ι₁]
        have hqτ : B₁.tau z.1 < δ := by
          have h : E q.1 (Fin.last (n + k)) < δ := q.2; rw [← hz, hE₁] at h; exact h
        have hz_lt : B₁.E ((G.embed₁ z₀).symm q.1).1 (Fin.last (n + k)) < B₁.δ := by
          rw [hsub]; exact lt_trans hqτ hδ1
        set pr := B₁.leftCollar.symm ⟨((G.embed₁ z₀).symm q.1).1, hz_lt⟩
        have hap : (B₁.leftCollar (pr.1, pr.2)).1 = z.1 :=
          (congrArg Subtype.val (B₁.leftCollar.apply_symm_apply _)).trans (congrArg Subtype.val hsub)
        have h1 : B₁.tau z.1 = pr.2.1 := by
          have hE := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (B₁.leftCollar_E pr.1 pr.2)
          rw [hap] at hE; simpa [ThetaBordism.tau] using hE
        have hz1 : -δ < B₁.tau z.1 := ((hU₁ z.1).mp z.2).1
        exact ⟨by linarith, by linarith⟩)
  else
    have hE1 : IsEmpty U₁ := not_nonempty_iff.mp hne
    have hM : IsEmpty (s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :=
      ⟨fun ⟨x, r⟩ => hE1.elim ⟨(B₁.leftCollar (x, ⟨r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1,
        (hU₁ _).mpr (by simp [ThetaBordism.tau, B₁.leftCollar_E]; exact ⟨r.2.1, by linarith [r.2.2, B₁.L_pos]⟩)⟩⟩
    have hO : IsEmpty Onew := ⟨fun q => by
      rcases Quotient.exists_rep q.1 with ⟨z | w, hrep⟩
      · exact hE1.elim z
      · have hqτ : E q.1 (Fin.last (n + k)) < δ := q.2
        have hw : -δ < B₂.tau w.1 := ((hU₂ w.1).mp w.2).1
        have hEq : E q.1 = B₂.E w.1 + shiftLastVec (n + k) B₁.L := by rw [← hrep]; exact hE₂ w
        have htau : E q.1 (Fin.last (n + k)) = B₂.tau w.1 + B₁.L := by rw [hEq]; simp [ThetaBordism.tau]
        linarith⟩
    emptyDiffeo hM hO

private def gluedRightCollar (hδ2 : δ < B₂.δ) (hδL2 : 2 * δ < B₂.L) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (t.M × (⟨Set.Ioo (B₁.L + B₂.L - δ) (B₁.L + B₂.L + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      (⟨{q : G.Space | B₁.L + B₂.L - δ < E q (Fin.last (n + k))},
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp
          hE_cont)⟩ : TopologicalSpace.Opens G.Space) ∞ :=
  let Onew : TopologicalSpace.Opens G.Space :=
    ⟨{q : G.Space | B₁.L + B₂.L - δ < E q (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_cont)⟩
  if hne : Nonempty U₂ then
    let w₀ : U₂ := Classical.choice hne
    have hq_range : ∀ q : Onew, ∃ w : U₂, G.ι₂ w = q.1 := fun q => by
      rcases Quotient.exists_rep q.1 with ⟨z | w, hrep⟩
      · exfalso
        have hqτ : B₁.L + B₂.L - δ < E q.1 (Fin.last (n + k)) := q.2
        have hz : B₁.tau z.1 < B₁.L + δ := ((hU₁ z.1).mp z.2).2
        have hEq : E q.1 = B₁.E z.1 := by rw [← hrep]; exact hE₁ z
        have htau : E q.1 (Fin.last (n + k)) = B₁.tau z.1 := by rw [hEq]; rfl
        linarith
      · exact ⟨w, hrep⟩
    pushShiftedCollar (c := B₁.L + B₂.L - δ) (d := B₁.L + B₂.L + δ) (s0 := B₁.L)
      B₂.rightCollar G.ι₂ G.contMDiff_ι₂ (G.embed₂ w₀).symm
      (G.embed₂_symm_ι₂ w₀)
      (fun q => by obtain ⟨w, hw⟩ := hq_range q; rw [← hw, G.embed₂_symm_ι₂])
      (fun q => by obtain ⟨w, hw⟩ := hq_range q; rw [← hw]; exact G.contMDiffAt_embed₂_symm w₀ w)
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun x r => (hU₂ _).mpr <| by
        have hτ : B₂.tau (B₂.rightCollar (x, ⟨r.1 - B₁.L, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 = r.1 - B₁.L := by
          simp [ThetaBordism.tau, B₂.rightCollar_E]
        exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
      (fun x r => by
        change B₁.L + B₂.L - δ < E (G.ι₂ _) (Fin.last (n + k))
        rw [hE₂]; simp [B₂.rightCollar_E]; linarith [r.2.1])
      (fun q => by
        obtain ⟨w, hw⟩ := hq_range q
        have hsub : (G.embed₂ w₀).symm q.1 = w := by rw [← hw, G.embed₂_symm_ι₂]
        rw [hsub]
        have hqτ : B₁.L + B₂.L - δ < B₂.tau w.1 + B₁.L := by
          have h : B₁.L + B₂.L - δ < E q.1 (Fin.last (n + k)) := q.2
          rw [← hw, hE₂] at h; simpa [ThetaBordism.tau] using h
        change B₂.L - B₂.δ < B₂.tau w.1; linarith)
      (fun q => by
        obtain ⟨w, hw⟩ := hq_range q
        have hsub : (G.embed₂ w₀).symm q.1 = w := by rw [← hw, G.embed₂_symm_ι₂]
        have hqτ : B₁.L + B₂.L - δ < B₂.tau w.1 + B₁.L := by
          have h : B₁.L + B₂.L - δ < E q.1 (Fin.last (n + k)) := q.2
          rw [← hw, hE₂] at h; simpa [ThetaBordism.tau] using h
        have hw_gt : B₂.L - B₂.δ < B₂.E ((G.embed₂ w₀).symm q.1).1 (Fin.last (n + k)) := by
          rw [hsub]; change B₂.L - B₂.δ < B₂.tau w.1; linarith
        set pr := B₂.rightCollar.symm ⟨((G.embed₂ w₀).symm q.1).1, hw_gt⟩
        have hap : (B₂.rightCollar (pr.1, pr.2)).1 = w.1 :=
          (congrArg Subtype.val (B₂.rightCollar.apply_symm_apply _)).trans (congrArg Subtype.val hsub)
        have h1 : B₂.tau w.1 = pr.2.1 := by
          have hE := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (B₂.rightCollar_E pr.1 pr.2)
          rw [hap] at hE; simpa [ThetaBordism.tau] using hE
        have hw2 : B₂.tau w.1 < B₂.L + δ := ((hU₂ w.1).mp w.2).2
        exact ⟨by linarith, by linarith⟩)
  else
    have hE2 : IsEmpty U₂ := not_nonempty_iff.mp hne
    have hM : IsEmpty (t.M × (⟨Set.Ioo (B₁.L + B₂.L - δ) (B₁.L + B₂.L + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :=
      ⟨fun ⟨x, r⟩ => hE2.elim ⟨(B₂.rightCollar (x, ⟨r.1 - B₁.L, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1,
        (hU₂ _).mpr (by simp [ThetaBordism.tau, B₂.rightCollar_E]; exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)⟩⟩
    have hO : IsEmpty Onew := ⟨fun q => by
      rcases Quotient.exists_rep q.1 with ⟨z | w, hrep⟩
      · have hqτ : B₁.L + B₂.L - δ < E q.1 (Fin.last (n + k)) := q.2
        have hz : B₁.tau z.1 < B₁.L + δ := ((hU₁ z.1).mp z.2).2
        have hEq : E q.1 = B₁.E z.1 := by rw [← hrep]; exact hE₁ z
        have htau : E q.1 (Fin.last (n + k)) = B₁.tau z.1 := by rw [hEq]; rfl
        linarith
      · exact hE2.elim w⟩
    emptyDiffeo hM hO

private lemma gluedLeftCollar_val (hδ1 : δ < B₁.δ) (hδL1 : 2 * δ < B₁.L)
    (x : s.M) (r : (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    ∃ z : U₁, (gluedLeftCollar B₁ B₂ hδ_pos hU₁ hU₂ G E hE₁ hE₂ hE_cont hδ1 hδL1 (x, r)).1 = G.ι₁ z ∧
      z.1 = (B₁.leftCollar (x, ⟨r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 := by
  have hmem : (B₁.leftCollar (x, ⟨r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 ∈ U₁ :=
    (hU₁ _).mpr (by simp [ThetaBordism.tau, B₁.leftCollar_E]; exact ⟨r.2.1, by linarith [r.2.2, B₁.L_pos]⟩)
  have hne : Nonempty U₁ := ⟨⟨_, hmem⟩⟩
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  unfold gluedLeftCollar; rw [dif_pos hne]
  change G.ι₁ ⟨(B₁.leftCollar (x, ⟨r.1 - 0, _⟩)).1, _⟩ = G.ι₁ ⟨(B₁.leftCollar (x, ⟨r.1, _⟩)).1, hmem⟩
  congr 3; apply Subtype.ext; simp [sub_zero]

private lemma gluedRightCollar_val (hδ2 : δ < B₂.δ) (hδL2 : 2 * δ < B₂.L)
    (x : t.M) (r : (⟨Set.Ioo (B₁.L + B₂.L - δ) (B₁.L + B₂.L + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    ∃ w : U₂, (gluedRightCollar B₁ B₂ hδ_pos hU₁ hU₂ G E hE₁ hE₂ hE_cont hδ2 hδL2 (x, r)).1 = G.ι₂ w ∧
      w.1 = (B₂.rightCollar (x, ⟨r.1 - B₁.L, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 := by
  have hmem : (B₂.rightCollar (x, ⟨r.1 - B₁.L, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 ∈ U₂ :=
    (hU₂ _).mpr (by simp [ThetaBordism.tau, B₂.rightCollar_E]; exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
  have hne : Nonempty U₂ := ⟨⟨_, hmem⟩⟩
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  unfold gluedRightCollar; rw [dif_pos hne]; rfl

end GluedCollars

section TransHelpers

variable {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
  {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
  {s u t : ThetaSingularManifold n k N hN θ X}

private def transU₁ (B₁ : ThetaBordism hN1 s u) (δ : ℝ) : TopologicalSpace.Opens B₁.U :=
  ⟨{z : B₁.U | -δ < B₁.tau z ∧ B₁.tau z < B₁.L + δ},
    (isOpen_lt continuous_const B₁.continuous_tau).inter (isOpen_lt B₁.continuous_tau continuous_const)⟩

private def transO₁ (B₁ : ThetaBordism hN1 s u) (δ : ℝ) : TopologicalSpace.Opens (transU₁ B₁ δ) :=
  ⟨{z : transU₁ B₁ δ | B₁.L - δ < B₁.tau z.1},
    isOpen_lt continuous_const (B₁.continuous_tau.comp continuous_subtype_val)⟩

private def transO₂ (B₂ : ThetaBordism hN1 u t) (δ : ℝ) : TopologicalSpace.Opens (transU₁ B₂ δ) :=
  ⟨{w : transU₁ B₂ δ | B₂.tau w.1 < δ},
    isOpen_lt (B₂.continuous_tau.comp continuous_subtype_val) continuous_const⟩

private def transLeftOverlap (B₁ : ThetaBordism hN1 s u) {δ : ℝ} (hδ1 : δ < B₁.δ) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (u.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) (transO₁ B₁ δ) ∞ :=
  pushShiftedCollar (c := -δ) (d := δ) (s0 := -B₁.L) B₁.rightCollar id contMDiff_id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => contMDiff_id _)
    (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun x r => by simp [transU₁, ThetaBordism.tau, B₁.rightCollar_E]; exact ⟨by linarith [r.2.1, B₁.L_pos], by linarith [r.2.2]⟩)
    (fun x r => by simp [transO₁, ThetaBordism.tau, B₁.rightCollar_E]; linarith [r.2.1])
    (fun q => show B₁.L - B₁.δ < B₁.tau q.1.1 from lt_trans (by linarith) q.2)
    (fun q => by
      have hgt : B₁.L - B₁.δ < B₁.tau q.1.1 := lt_trans (by linarith) q.2
      set pr := B₁.rightCollar.symm ⟨q.1.1, hgt⟩
      have h1 : B₁.tau q.1.1 = pr.2.1 := by
        have hap : (B₁.rightCollar (pr.1, pr.2)).1 = q.1.1 :=
          congrArg Subtype.val (B₁.rightCollar.apply_symm_apply ⟨q.1.1, hgt⟩)
        have hE := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (B₁.rightCollar_E pr.1 pr.2)
        rw [hap] at hE; simpa [ThetaBordism.tau] using hE
      have hq1 : B₁.L - δ < B₁.tau q.1.1 := q.2; have hq2 : B₁.tau q.1.1 < B₁.L + δ := q.1.2.2
      change pr.2.1 + (-B₁.L) ∈ Set.Ioo (-δ) δ; exact ⟨by linarith, by linarith⟩)

private def transRightOverlap (B₂ : ThetaBordism hN1 u t) {δ : ℝ} (hδ2 : δ < B₂.δ) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (u.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) (transO₂ B₂ δ) ∞ :=
  pushShiftedCollar (c := -δ) (d := δ) (s0 := 0) B₂.leftCollar id contMDiff_id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => contMDiff_id _)
    (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun x r => by simp [transU₁, ThetaBordism.tau, B₂.leftCollar_E]; exact ⟨by linarith [r.2.1], by linarith [r.2.2, B₂.L_pos]⟩)
    (fun x r => by simp [transO₂, ThetaBordism.tau, B₂.leftCollar_E]; linarith [r.2.2])
    (fun q => show B₂.tau q.1.1 < B₂.δ from lt_trans q.2 hδ2)
    (fun q => by
      have hlt : B₂.tau q.1.1 < B₂.δ := lt_trans q.2 hδ2
      set pr := B₂.leftCollar.symm ⟨q.1.1, hlt⟩
      have h1 : B₂.tau q.1.1 = pr.2.1 := by
        have hap : (B₂.leftCollar (pr.1, pr.2)).1 = q.1.1 :=
          congrArg Subtype.val (B₂.leftCollar.apply_symm_apply ⟨q.1.1, hlt⟩)
        have hE := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (B₂.leftCollar_E pr.1 pr.2)
        rw [hap] at hE; simpa [ThetaBordism.tau] using hE
      have hq1 : -δ < B₂.tau q.1.1 := q.1.2.1; have hq2 : B₂.tau q.1.1 < δ := q.2
      change pr.2.1 + 0 ∈ Set.Ioo (-δ) δ; exact ⟨by linarith, by linarith⟩)

private def transGlue (B₁ : ThetaBordism hN1 s u) (B₂ : ThetaBordism hN1 u t)
    {δ : ℝ} (hδ1 : δ < B₁.δ) (hδ2 : δ < B₂.δ) :
    OpenGlueData (n + 1) (transU₁ B₁ δ) (transU₁ B₂ δ) :=
  ⟨transO₁ B₁ δ, transO₂ B₂ δ, (transLeftOverlap B₁ hδ1).symm.trans (transRightOverlap B₂ hδ2)⟩

end TransHelpers

/-- Transitivity of collared `θ`-bordisms: glues `B₁` (height `L₁`) and `B₂` (height `L₂`) along
their smooth open collars around `u`, producing a collared `θ`-bordism of height `L₁ + L₂`. -/
def ThetaBordism.trans {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s u t : ThetaSingularManifold n k N hN θ X}
    (B₁ : ThetaBordism hN1 s u) (B₂ : ThetaBordism hN1 u t) :
    ThetaBordism hN1 s t := by
  let δ : ℝ := min B₁.δ B₂.δ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [lt_min B₁.δ_pos B₂.δ_pos]
  have hδ1 : δ < B₁.δ := by dsimp [δ]; linarith [min_le_left B₁.δ B₂.δ, B₁.δ_pos]
  have hδ2 : δ < B₂.δ := by dsimp [δ]; linarith [min_le_right B₁.δ B₂.δ, B₂.δ_pos]
  have hδL1 : 2 * δ < B₁.L := by linarith [B₁.δ_lt]
  have hδL2 : 2 * δ < B₂.L := by linarith [B₂.δ_lt]
  let U₁ := transU₁ B₁ δ
  let U₂ := transU₁ B₂ δ
  let O₁ := transO₁ B₁ δ
  let O₂ := transO₂ B₂ δ
  let Iδ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩
  let leftOverlap := transLeftOverlap B₁ hδ1
  let rightOverlap := transRightOverlap B₂ hδ2
  let G := transGlue B₁ B₂ hδ1 hδ2
  have hφ_eq : ∀ (x : u.M) (r : Iδ), (G.φ (leftOverlap (x, r))).1 = (rightOverlap (x, r)).1 := fun x r => by
    change (rightOverlap (leftOverlap.symm (leftOverlap (x, r)))).1 = _; rw [leftOverlap.symm_apply_apply]
  have hE1_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ (fun z : U₁ => B₁.E z.1) :=
    B₁.E_smooth.comp (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₁))
  have hE2_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ (fun w : U₂ => B₂.E w.1 + shiftLastVec (n + k) B₁.L) :=
    (B₂.E_smooth.comp (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₂))).add contMDiff_const
  have hE1_imm : ∀ z : U₁, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (fun z : U₁ => B₁.E z.1) z) := fun z => by
    have hcomp := mfderiv_comp z ((B₁.E_smooth z.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₁) z).mdifferentiableAt (by simp))
    change Injective (mfderiv _ _ (B₁.E ∘ Subtype.val) z); rw [hcomp]
    exact (B₁.E_imm z.1).comp (mfderiv_opens_subtype_val_bijective U₁ z).1
  have hE2_imm : ∀ w : U₂, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (fun w : U₂ => B₂.E w.1 + shiftLastVec (n + k) B₁.L) w) := fun w => by
    refine mfderiv_add_const_injective (B₂.E_smooth.comp (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₂))) _ w ?_
    have hcomp := mfderiv_comp w ((B₂.E_smooth w.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₂) w).mdifferentiableAt (by simp))
    change Injective (mfderiv _ _ (B₂.E ∘ Subtype.val) w); rw [hcomp]
    exact (B₂.E_imm w.1).comp (mfderiv_opens_subtype_val_bijective U₂ w).1
  have hE_compat : ∀ p : G.O₁, B₁.E p.1.1 = B₂.E (G.φ p).1.1 + shiftLastVec (n + k) B₁.L := fun p => by
    obtain ⟨⟨x, r⟩, hxr⟩ := leftOverlap.surjective p
    have hxr' : leftOverlap (x, r) = p := hxr; rw [← hxr', hφ_eq]
    have h1 : (leftOverlap (x, r)).1.1 = (B₁.rightCollar (x, ⟨r.1 - (-B₁.L), ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 := rfl
    have h2 : (rightOverlap (x, r)).1.1 = (B₂.leftCollar (x, ⟨r.1 - 0, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩)).1 := rfl
    rw [h1, h2, B₁.rightCollar_E, B₂.leftCollar_E, snocVec_add_shiftLastVec]
    exact congrArg (snocVec (n + k)) (Prod.ext rfl (by dsimp only; ring))
  have hF_compat : ∀ p : G.O₁, B₁.F p.1.1 = B₂.F (G.φ p).1.1 := fun p => by
    obtain ⟨⟨x, r⟩, hxr⟩ := leftOverlap.surjective p
    have hxr' : leftOverlap (x, r) = p := hxr; rw [← hxr', hφ_eq]
    exact (B₁.rightCollar_F x _).trans (B₂.leftCollar_F x _).symm
  have hL_compat : ∀ p : G.O₁, B₁.lift.lift p.1.1 = B₂.lift.lift (G.φ p).1.1 := fun p => by
    obtain ⟨⟨x, r⟩, hxr⟩ := leftOverlap.surjective p
    have hxr' : leftOverlap (x, r) = p := hxr; rw [← hxr', hφ_eq]
    exact (B₁.rightCollar_lift x _).trans (B₂.leftCollar_lift x _).symm
  let E : G.Space → EuclideanSpace ℝ (Fin (n + k + 1)) :=
    G.liftMap (fun z : U₁ => B₁.E z.1) (fun w : U₂ => B₂.E w.1 + shiftLastVec (n + k) B₁.L) hE_compat
  have hE_sm_imm : ∀ q : G.Space, ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E q ∧
      Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E q) := fun q => by
    rcases Quotient.exists_rep q with ⟨z | w, rfl⟩
    · exact ⟨(G.contMDiffAt_imm_normal_liftMap_ι₁ z (hE1_cd z) (hE1_imm z)).1,
        (G.contMDiffAt_imm_normal_liftMap_ι₁ z (hE1_cd z) (hE1_imm z)).2.1⟩
    · exact ⟨(G.contMDiffAt_imm_normal_liftMap_ι₂ w (hE2_cd w) (hE2_imm w)).1,
        (G.contMDiffAt_imm_normal_liftMap_ι₂ w (hE2_cd w) (hE2_imm w)).2.1⟩
  have hE_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := fun q => (hE_sm_imm q).1
  have hE_imm : ∀ q, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E q) := fun q => (hE_sm_imm q).2
  have hCross : ∀ (z : U₁) (w : U₂), B₁.E z.1 = B₂.E w.1 + shiftLastVec (n + k) B₁.L → G.ι₁ z = G.ι₂ w := fun z w hq => by
    have hτ : B₁.tau z.1 = B₂.tau w.1 + B₁.L := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hq
      simpa [ThetaBordism.tau] using this
    have hzO : z ∈ O₁ := by change B₁.L - δ < B₁.tau z.1; linarith [w.2.1]
    have hwO : w ∈ O₂ := by change B₂.tau w.1 < δ; linarith [z.2.2]
    obtain ⟨⟨x₁, r₁⟩, hr₁⟩ := leftOverlap.surjective ⟨z, hzO⟩
    obtain ⟨⟨x₂, r₂⟩, hr₂⟩ := rightOverlap.surjective ⟨w, hwO⟩
    have h1 : B₁.E z.1 = snocVec (n + k) (u.e x₁, r₁.1 + B₁.L) := by
      have : z.1 = (B₁.rightCollar (x₁, ⟨r₁.1 - (-B₁.L), ⟨by linarith [r₁.2.1], by linarith [r₁.2.2]⟩⟩)).1 :=
        congrArg (fun a : O₁ => a.1.1) hr₁.symm
      rw [this, B₁.rightCollar_E]; exact congrArg (snocVec (n + k)) (Prod.ext rfl (by dsimp only; ring))
    have h2 : B₂.E w.1 + shiftLastVec (n + k) B₁.L = snocVec (n + k) (u.e x₂, r₂.1 + B₁.L) := by
      have : w.1 = (B₂.leftCollar (x₂, ⟨r₂.1 - 0, ⟨by linarith [r₂.2.1], by linarith [r₂.2.2]⟩⟩)).1 :=
        congrArg (fun a : O₂ => a.1.1) hr₂.symm
      rw [this, B₂.leftCollar_E, snocVec_add_shiftLastVec]
      exact congrArg (snocVec (n + k)) (Prod.ext rfl (by dsimp only; ring))
    have hsn := h1.symm.trans (hq.trans h2)
    have hx : x₁ = x₂ := u.e_inj (congrArg Prod.fst ((snocVec (n + k)).injective hsn))
    have hr : r₁ = r₂ := Subtype.ext (by linarith [congrArg Prod.snd ((snocVec (n + k)).injective hsn)])
    have hr1' : (⟨z, hzO⟩ : G.O₁) = leftOverlap (x₁, r₁) := hr₁.symm
    exact (G.ι₁_eq_ι₂_iff z w).mpr ⟨hzO, by rw [hr1', hφ_eq, hx, hr]; exact congrArg Subtype.val hr₂⟩
  have hE_inj : Injective E := fun q₁ q₂ hq => by
    rcases Quotient.exists_rep q₁ with ⟨z₁ | w₁, rfl⟩ <;> rcases Quotient.exists_rep q₂ with ⟨z₂ | w₂, rfl⟩
    · exact congrArg G.ι₁ (Subtype.ext (B₁.E_inj hq))
    · exact hCross z₁ w₂ hq
    · exact (hCross z₂ w₁ hq.symm).symm
    · exact congrArg G.ι₂ (Subtype.ext (B₂.E_inj (add_right_cancel hq)))
  have hT2 : T2Space G.Space := T2Space.of_injective_continuous hE_inj hE_smooth.continuous
  let leftC := gluedLeftCollar B₁ B₂ hδ_pos (fun _ => Iff.rfl) (fun _ => Iff.rfl) G E (fun _ => rfl) (fun _ => rfl) hE_smooth.continuous hδ1 hδL1
  let rightC := gluedRightCollar B₁ B₂ hδ_pos (fun _ => Iff.rfl) (fun _ => Iff.rfl) G E (fun _ => rfl) (fun _ => rfl) hE_smooth.continuous hδ2 hδL2
  have hLval := gluedLeftCollar_val B₁ B₂ hδ_pos (fun _ => Iff.rfl) (fun _ => Iff.rfl) G E (fun _ => rfl) (fun _ => rfl) hE_smooth.continuous hδ1 hδL1
  have hRval := gluedRightCollar_val B₁ B₂ hδ_pos (fun _ => Iff.rfl) (fun _ => Iff.rfl) G E (fun _ => rfl) (fun _ => rfl) hE_smooth.continuous hδ2 hδL2
  refine
    { L := B₁.L + B₂.L, L_pos := add_pos B₁.L_pos B₂.L_pos, δ := δ, δ_pos := hδ_pos, δ_lt := by linarith
      U := G.Space, E := E, E_smooth := hE_smooth, E_imm := hE_imm, E_inj := hE_inj
      tau_bounds := fun q => by
        rcases Quotient.exists_rep q with ⟨z | w, rfl⟩
        · change -δ < B₁.tau z.1 ∧ B₁.tau z.1 < B₁.L + B₂.L + δ
          exact ⟨z.2.1, by linarith [z.2.2, B₂.L_pos]⟩
        · change -δ < (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) ∧
            (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) < B₁.L + B₂.L + δ
          simp only [PiLp.add_apply, shiftLastVec_last]
          change -δ < B₂.tau w.1 + B₁.L ∧ B₂.tau w.1 + B₁.L < B₁.L + B₂.L + δ
          exact ⟨by linarith [w.2.1, B₁.L_pos], by linarith [w.2.2]⟩
      slab_compact := by
        let K₁ : Set G.Space := G.ι₁ '' {z : U₁ | 0 ≤ B₁.tau z.1 ∧ B₁.tau z.1 ≤ B₁.L}
        let K₂ : Set G.Space := G.ι₂ '' {w : U₂ | 0 ≤ B₂.tau w.1 ∧ B₂.tau w.1 ≤ B₂.L}
        have hK1 : IsCompact K₁ := by
          refine IsCompact.image ?_ G.continuous_ι₁
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have heq : (Subtype.val : U₁ → B₁.U) '' {z : U₁ | 0 ≤ B₁.tau z.1 ∧ B₁.tau z.1 ≤ B₁.L} =
              {z : B₁.U | 0 ≤ B₁.E z (Fin.last (n + k)) ∧ B₁.E z (Fin.last (n + k)) ≤ B₁.L} := by
            ext z; exact ⟨fun ⟨z', h, hz'⟩ => hz' ▸ h, fun h =>
              ⟨⟨z, ⟨by linarith [show 0 ≤ B₁.tau z from h.1], by linarith [show B₁.tau z ≤ B₁.L from h.2]⟩⟩, h, rfl⟩⟩
          exact heq.symm ▸ B₁.slab_compact
        have hK2 : IsCompact K₂ := by
          refine IsCompact.image ?_ G.continuous_ι₂
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have heq : (Subtype.val : U₂ → B₂.U) '' {w : U₂ | 0 ≤ B₂.tau w.1 ∧ B₂.tau w.1 ≤ B₂.L} =
              {w : B₂.U | 0 ≤ B₂.E w (Fin.last (n + k)) ∧ B₂.E w (Fin.last (n + k)) ≤ B₂.L} := by
            ext w; exact ⟨fun ⟨w', h, hw'⟩ => hw' ▸ h, fun h =>
              ⟨⟨w, ⟨by linarith [show 0 ≤ B₂.tau w from h.1], by linarith [show B₂.tau w ≤ B₂.L from h.2]⟩⟩, h, rfl⟩⟩
          exact heq.symm ▸ B₂.slab_compact
        have hEq : {q : G.Space | 0 ≤ E q (Fin.last (n + k)) ∧ E q (Fin.last (n + k)) ≤ B₁.L + B₂.L} = K₁ ∪ K₂ := by
          ext q; constructor
          · intro hq
            rcases Quotient.exists_rep q with ⟨z | w, rfl⟩
            · by_cases hle : B₁.tau z.1 ≤ B₁.L
              · exact Or.inl ⟨z, ⟨hq.1, hle⟩, rfl⟩
              · have hlt : B₁.L < B₁.tau z.1 := lt_of_not_ge hle
                have hzO : z ∈ O₁ := by change B₁.L - δ < B₁.tau z.1; linarith
                refine Or.inr ⟨G.φ ⟨z, hzO⟩, ?_, ((G.ι₁_eq_ι₂_iff z _).mpr ⟨hzO, rfl⟩).symm⟩
                have hτ : B₁.tau z.1 = B₂.tau (G.φ ⟨z, hzO⟩).1.1 + B₁.L := by
                  have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_compat ⟨z, hzO⟩)
                  simpa [ThetaBordism.tau] using this
                exact ⟨by linarith, by linarith [z.2.2]⟩
            · have hq' : 0 ≤ B₂.tau w.1 + B₁.L ∧ B₂.tau w.1 + B₁.L ≤ B₁.L + B₂.L := by
                change 0 ≤ (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) ∧
                  (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) ≤ B₁.L + B₂.L at hq
                simpa [ThetaBordism.tau] using hq
              by_cases hge : 0 ≤ B₂.tau w.1
              · exact Or.inr ⟨w, ⟨hge, by linarith [hq'.2]⟩, rfl⟩
              · have hlt : B₂.tau w.1 < 0 := lt_of_not_ge hge
                have hwO : w ∈ O₂ := by change B₂.tau w.1 < δ; linarith
                refine Or.inl ⟨(G.φ.symm ⟨w, hwO⟩).1, ?_,
                  (G.ι₁_eq_ι₂_iff _ w).mpr ⟨(G.φ.symm ⟨w, hwO⟩).2, congrArg Subtype.val (G.φ.apply_symm_apply _)⟩⟩
                have hτ : B₁.tau (G.φ.symm ⟨w, hwO⟩).1.1 = B₂.tau w.1 + B₁.L := by
                  have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k)))
                    (hE_compat (G.φ.symm ⟨w, hwO⟩))
                  have hap : (G.φ (G.φ.symm ⟨w, hwO⟩)).1 = w := congrArg Subtype.val (G.φ.apply_symm_apply _)
                  rw [hap] at this; simpa [ThetaBordism.tau] using this
                exact ⟨by linarith [hq'.1], by linarith⟩
          · rintro (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
            · change 0 ≤ B₁.tau z.1 ∧ B₁.tau z.1 ≤ B₁.L + B₂.L
              exact ⟨hz.1, by linarith [hz.2, B₂.L_pos]⟩
            · change 0 ≤ (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) ∧
                (B₂.E w.1 + shiftLastVec (n + k) B₁.L) (Fin.last (n + k)) ≤ B₁.L + B₂.L
              simp only [PiLp.add_apply, shiftLastVec_last]
              change 0 ≤ B₂.tau w.1 + B₁.L ∧ B₂.tau w.1 + B₁.L ≤ B₁.L + B₂.L
              exact ⟨by linarith [hw.1, B₁.L_pos], by linarith [hw.2]⟩
        rw [hEq]; exact hK1.union hK2
      F := ⟨G.liftMap (fun z : U₁ => B₁.F z.1) (fun w : U₂ => B₂.F w.1) hF_compat,
        G.continuous_liftMap _ _ (B₁.F.continuous.comp continuous_subtype_val)
          (B₂.F.continuous.comp continuous_subtype_val) hF_compat⟩
      leftCollar := leftC, rightCollar := rightC
      leftCollar_E := fun x r => by
        obtain ⟨z, hz, hz1⟩ := hLval x r; rw [hz]; change B₁.E z.1 = _; rw [hz1, B₁.leftCollar_E]
      rightCollar_E := fun x r => by
        obtain ⟨w, hw, hw1⟩ := hRval x r; rw [hw]; change B₂.E w.1 + shiftLastVec (n + k) B₁.L = _
        rw [hw1, B₂.rightCollar_E, snocVec_add_shiftLastVec]
        exact congrArg (snocVec (n + k)) (Prod.ext rfl (by dsimp only; ring))
      leftCollar_F := fun x r => by
        obtain ⟨z, hz, hz1⟩ := hLval x r; rw [hz]; change B₁.F z.1 = _; rw [hz1, B₁.leftCollar_F]
      rightCollar_F := fun x r => by
        obtain ⟨w, hw, hw1⟩ := hRval x r; rw [hw]; change B₂.F w.1 = _; rw [hw1, B₂.rightCollar_F]
      lift :=
        { lift := ⟨G.liftMap (fun z : U₁ => B₁.lift.lift z.1) (fun w : U₂ => B₂.lift.lift w.1) hL_compat,
            G.continuous_liftMap _ _ (B₁.lift.lift.continuous.comp continuous_subtype_val)
              (B₂.lift.lift.continuous.comp continuous_subtype_val) hL_compat⟩
          map_lift := fun q => by
            rcases Quotient.exists_rep q with ⟨z | w, rfl⟩
            · change θ.map (B₁.lift.lift z.1) = bordismNormalGaussMap (n := n) E hE_imm hN1 (G.ι₁ z)
              rw [B₁.lift.map_lift z.1]
              have hN_eq : normalSubspace (n + 1) E (G.ι₁ z) = normalSubspace (n + 1) B₁.E z.1 :=
                (G.contMDiffAt_imm_normal_liftMap_ι₁ z (hE1_cd z) (hE1_imm z)).2.2.trans
                  (normalSubspace_comp_opens_val B₁.E_smooth z)
              exact (bordismNormalGaussMap_eq_of_normalSubspace_eq hE_imm B₁.E_imm hN1 hN_eq).symm
            · change θ.map (B₂.lift.lift w.1) = bordismNormalGaussMap (n := n) E hE_imm hN1 (G.ι₂ w)
              rw [B₂.lift.map_lift w.1]
              have hN_eq : normalSubspace (n + 1) E (G.ι₂ w) = normalSubspace (n + 1) B₂.E w.1 :=
                (G.contMDiffAt_imm_normal_liftMap_ι₂ w (hE2_cd w) (hE2_imm w)).2.2.trans
                  ((normalSubspace_add_const (B₂.E_smooth.comp (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U₂))) _ w).trans
                    (normalSubspace_comp_opens_val B₂.E_smooth w))
              exact (bordismNormalGaussMap_eq_of_normalSubspace_eq hE_imm B₂.E_imm hN1 hN_eq).symm }
      leftCollar_lift := fun x r => by
        obtain ⟨z, hz, hz1⟩ := hLval x r; rw [hz]; change B₁.lift.lift z.1 = _; rw [hz1, B₁.leftCollar_lift]
      rightCollar_lift := fun x r => by
        obtain ⟨w, hw, hw1⟩ := hRval x r; rw [hw]; change B₂.lift.lift w.1 = _; rw [hw1, B₂.rightCollar_lift] }

end Transitivity

end SymmetryPhysics.Topology.GeometricBordism.Theta
