/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.KatoGrassmannianLift
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismExtension
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Stable-Range Re-Embedding and Disjoint-Sum Splitting for `θ`-Bordism

1. `clampUnit`, `prodOpenSubCollar`, `prodOpen_isCompact_Icc`, `normalSubspace_prodOpen_straight`:
   cylinder collar and straight-normal helpers on `ProdOpen M J`.
2. `ThetaBordism.exists_reembed`: in the stable Whitney range `n + 1 < k`, any
   `[SOEquivariantStructure θ]` singular manifold `s` is `θ`-bordant to a manifold on `s.M` with
   any prescribed smooth embedding `e' : s.M ↪ ℝ^{n+k}`.
3. `thetaBordismGroup_sum_split`: splits any `s` with carrier diffeomorphic to `M₁ ⊕ M₂` as
   `mk t₁ + mk t₂` with prescribed embeddings `e₁'` and `e₂'`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Cylinder Helpers -/

section CylinderTools

/-- Clamp any real number into `[0, 1]`. -/
def clampUnit (r : ℝ) : unitInterval := ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma continuous_clampUnit : Continuous clampUnit := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
lemma clampUnit_of_nonpos {r : ℝ} (hr : r ≤ 0) : clampUnit r = 0 := Subtype.ext (by simp [clampUnit, min_eq_right (hr.trans zero_le_one), max_eq_left hr])
lemma clampUnit_of_one_le {r : ℝ} (hr : 1 ≤ r) : clampUnit r = 1 := Subtype.ext (by simp [clampUnit, min_eq_left hr])

/-- Open sub-interval inclusion diffeomorphism `M × I₁ ≃ₘ^∞ {p : ProdOpen M I | p.val.2.1 ∈ I₁}`. -/
def prodOpenSubCollar {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (P : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩ → Prop)
    (hPo : IsOpen {p : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩ | P p})
    (hP_iff : ∀ p : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩, P p ↔ p.val.2.1 ∈ Set.Ioo c d) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo c d, isOpen_Ioo⟩ : Opens ℝ))
      (⟨{p : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩ | P p}, hPo⟩ : Opens (ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩)) ∞ where
  toEquiv :=
    { toFun := fun ⟨x, r⟩ => ⟨⟨(x, ⟨r.1, lt_of_le_of_lt hac r.2.1, lt_of_lt_of_le r.2.2 hdb⟩)⟩, (hP_iff _).mpr r.2⟩
      invFun := fun z => (z.1.val.1, ⟨z.1.val.2.1, (hP_iff z.1).mp z.2⟩)
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨⟨⟨_, _⟩⟩, _⟩ => rfl }
  contMDiff_toFun := by
    let J₁ : Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩; let J₀ : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
    have h2 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun y : M × J₁ => (⟨y.2.1, lt_of_le_of_lt hac y.2.2.1, lt_of_lt_of_le y.2.2.2 hdb⟩ : J₀)) :=
      contMDiff_opens_mk ((contMDiff_subtype_val (U := J₁)).comp (contMDiff_snd (I := 𝓡 n) (J := 𝓘(ℝ, ℝ))))
    exact contMDiff_opens_mk (ProdOpen.diffeo.contMDiff.comp (contMDiff_fst.prodMk h2))
  contMDiff_invFun := by
    let J₁ : Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩; let J₀ : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
    let W : Opens (ProdOpen M J₀) := ⟨{p | P p}, hPo⟩
    have hsym : ContMDiff (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun z : W => ProdOpen.diffeo.symm z.1) :=
      ProdOpen.diffeo.symm.contMDiff.comp contMDiff_subtype_val
    exact (contMDiff_fst.comp hsym).prodMk
      (contMDiff_opens_mk (U := J₁) ((contMDiff_subtype_val (U := J₀)).comp (contMDiff_snd.comp hsym)))

lemma prodOpen_isCompact_Icc {M : Type} [TopologicalSpace M] [CompactSpace M]
    {a b c d : ℝ} (hac : a < c) (hdb : d < b) :
    IsCompact {p : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩ | c ≤ p.val.2.1 ∧ p.val.2.1 ≤ d} := by
  let J : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  have hcomp : IsCompact ((ProdOpen.toProdHomeo (M := M) (I := J)).symm '' (Set.univ ×ˢ
      {r : J | c ≤ r.1 ∧ r.1 ≤ d})) :=
    (isCompact_univ.prod ((Topology.IsInducing.subtypeVal.isCompact_iff).mpr (by
      convert isCompact_Icc (a := c) (b := d) using 1
      ext t; simp only [mem_image, Subtype.exists, mem_Icc]
      exact ⟨fun ⟨u, _, hu, heq⟩ => heq ▸ hu, fun ht => ⟨t, ⟨lt_of_lt_of_le hac ht.1, lt_of_le_of_lt ht.2 hdb⟩, ht, rfl⟩⟩))).image
      (ProdOpen.toProdHomeo (M := M) (I := J)).symm.continuous
  convert hcomp using 1; ext ⟨⟨x, r⟩⟩
  simp [ProdOpen.toProdHomeo]

lemma prodOpen_diffeo_mfderiv_surj {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {J : Opens ℝ} (p : ProdOpen M J) :
    Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (ProdOpen.diffeo (n := n) (M := M) (I := J)) p.val) := fun w =>
  ⟨mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (ProdOpen.diffeo (n := n) (M := M) (I := J)).symm p w, by
    have hinv := mfderiv_comp p (((ProdOpen.diffeo (n := n) (M := M) (I := J)).contMDiff p.val).mdifferentiableAt (by simp))
      (((ProdOpen.diffeo (n := n) (M := M) (I := J)).symm.contMDiff p).mdifferentiableAt (by simp))
    have hid : (ProdOpen.diffeo (n := n) (M := M) (I := J) : M × J → ProdOpen M J) ∘
        ProdOpen.val = id := funext fun _ => rfl
    rw [hid, mfderiv_id] at hinv; exact (congrArg (fun L => L w) hinv).symm⟩

/-- Normal subspace of an embedding on `ProdOpen M J` that agrees with `(e x, τ)` near `(x, τ)`. -/
lemma normalSubspace_prodOpen_straight {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e) (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {E : ProdOpen M ⟨Set.Ioo a b, isOpen_Ioo⟩ → EuclideanSpace ℝ (Fin (n + k + 1))}
    (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    (hE_imm : ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p))
    {c d : ℝ} (hcd_sub : Set.Ioo c d ⊆ Set.Ioo a b)
    (hE_eq : ∀ (x : M) (r : ℝ) (hr : r ∈ Set.Ioo c d),
      E ⟨(x, ⟨r, hcd_sub hr⟩)⟩ = snocVec (n + k) (e x, r))
    (x : M) (r : ℝ) (hr : r ∈ Set.Ioo c d) :
    ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      v ∈ normalSubspace (n + 1) E ⟨(x, ⟨r, hcd_sub hr⟩)⟩ ↔
        v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e x := by
  let J : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let ψ : M × ℝ → ProdOpen M J := fun p =>
    if h : p.2 ∈ Set.Ioo a b then ⟨(p.1, ⟨p.2, h⟩)⟩ else ⟨(p.1, ⟨r, hcd_sub hr⟩)⟩
  have hψ_at : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ ψ (x, r) := by
    have hcd : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞
        (fun p : M × ℝ => ProdOpen.diffeo (n := n) (I := J) (p.1,
          (⟨if h : p.2 ∈ Set.Ioo a b then p.2 else r, by split_ifs with h; exact h; exact hcd_sub hr⟩ : J))) (x, r) := by
      refine (ProdOpen.diffeo (n := n) (M := M) (I := J)).contMDiff.contMDiffAt.comp (x, r)
        (contMDiffAt_fst.prodMk (contMDiffAt_opens_mk ?_))
      exact contMDiffAt_snd.congr_of_eventuallyEq <|
        Filter.Eventually.mono ((isOpen_Ioo.preimage continuous_snd).mem_nhds (hcd_sub hr)) fun p hp => by
          change (if h : p.2 ∈ Set.Ioo a b then p.2 else r) = p.2; rw [dif_pos hp]
    exact hcd.congr_of_eventuallyEq <|
      Filter.Eventually.mono ((isOpen_Ioo.preimage continuous_snd).mem_nhds (hcd_sub hr)) fun p hp => by
        dsimp only [ψ]; rw [dif_pos hp]; exact congrArg ProdOpen.mk (Prod.ext rfl (Subtype.ext (by simp [hp])))
  have hψ_eq : ψ (x, r) = ⟨(x, ⟨r, hcd_sub hr⟩)⟩ := by dsimp only [ψ]; rw [dif_pos (hcd_sub hr)]
  intro v
  have hnorm := normalSubspace_of_straight_chart he he_imm hE hψ_at (hE_imm (ψ (x, r)))
    (by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hr] with p hp
      change E (ψ p) = snocVec (n + k) (e p.1, p.2)
      dsimp only [ψ]; rw [dif_pos (hcd_sub hp)]; exact hE_eq p.1 p.2 hp) v
  simpa [hψ_eq] using hnorm

end CylinderTools

/-! ### 2. Stable-Range Re-Embedding and Disjoint-Sum Splitting -/

section ReembedAndSplit

lemma hasMFDerivAt_opens_val_real {J : Opens ℝ} (r : J) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) r (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hfe : ((Subtype.val : J → ℝ) ∘ (extChartAt 𝓘(ℝ, ℝ) r).symm) =ᶠ[𝓝 r.1] id := by
    filter_upwards [(chartAt ℝ r).open_target.mem_nhds (mem_chart_target ℝ r)] with t ht
    exact (chartAt ℝ r).right_inv ht
  exact ((hasFDerivAt_id r.1).congr_of_eventuallyEq hfe).hasFDerivWithinAt

/-- Open sub-interval inclusion `ProdOpen M J₁ → ProdOpen M J₂` is a smooth injective immersion. -/
private lemma prodOpen_incl_smooth_inj_imm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    let J₁ : Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩
    let J₂ : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
    let ι : ProdOpen M J₁ → ProdOpen M J₂ := fun p => ⟨(p.val.1, ⟨p.val.2.1, lt_of_le_of_lt hac p.val.2.2.1, lt_of_lt_of_le p.val.2.2.2 hdb⟩)⟩
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ ι ∧ Injective ι ∧ ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ι p) := by
  intro J₁ J₂ ι
  have hsm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ ι :=
    (ProdOpen.diffeo (n := n) (M := M) (I := J₂)).contMDiff.comp <|
      (contMDiff_fst.comp (ProdOpen.diffeo (n := n) (M := M) (I := J₁)).symm.contMDiff).prodMk
        (contMDiff_opens_mk ((contMDiff_subtype_val (U := J₁)).comp
          (contMDiff_snd.comp (ProdOpen.diffeo (n := n) (M := M) (I := J₁)).symm.contMDiff)))
  refine ⟨hsm, fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by
      have h1 := congrArg (fun p : ProdOpen M J₂ => p.val) h
      exact congrArg ProdOpen.mk (Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (congrArg (Subtype.val : J₂ → ℝ) (Prod.mk.inj h1).2))),
    fun p => by
      let ψinv : ProdOpen M J₂ → ProdOpen M J₁ := fun q =>
        if h : q.val.2.1 ∈ Set.Ioo c d then ⟨(q.val.1, ⟨q.val.2.1, h⟩)⟩ else p
      have hUopen : IsOpen {q : ProdOpen M J₂ | q.val.2.1 ∈ Set.Ioo c d} :=
        isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_snd.comp ProdOpen.toProdHomeo.continuous))
      have hψ_at : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ ψinv (ι p) := by
        let f_aux : ProdOpen M J₂ → ProdOpen M J₁ := fun q => ProdOpen.diffeo (n := n) (M := M) (I := J₁) (q.val.1,
          (⟨if h : q.val.2.1 ∈ Set.Ioo c d then q.val.2.1 else p.val.2.1, by split_ifs with h; exact h; exact p.val.2.2⟩ : J₁))
        have hcd : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f_aux (ι p) := by
          refine (ProdOpen.diffeo (n := n) (M := M) (I := J₁)).contMDiff.contMDiffAt.comp (ι p)
            ((contMDiff_fst.comp (ProdOpen.diffeo (n := n) (M := M) (I := J₂)).symm.contMDiff).contMDiffAt.prodMk
              (contMDiffAt_opens_mk ?_))
          exact ((contMDiff_subtype_val (U := J₂)).comp
              (contMDiff_snd.comp (ProdOpen.diffeo (n := n) (M := M) (I := J₂)).symm.contMDiff)).contMDiffAt.congr_of_eventuallyEq <|
            Filter.Eventually.mono (hUopen.mem_nhds p.val.2.2) fun q hq => by
              change (if h : q.val.2.1 ∈ _ then q.val.2.1 else p.val.2.1) = q.val.2.1; rw [dif_pos hq]
        exact hcd.congr_of_eventuallyEq <| Filter.Eventually.mono (hUopen.mem_nhds p.val.2.2) fun q hq => by
          dsimp only [ψinv, f_aux]; rw [dif_pos hq]; exact congrArg ProdOpen.mk (Prod.ext rfl (Subtype.ext (by simp [hq])))
      have hid : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (ψinv ∘ ι) p = ContinuousLinearMap.id ℝ _ := by
        have hfeq : ψinv ∘ ι = id := funext fun q => by
          have hq : q.val.2.1 ∈ Set.Ioo c d := q.val.2.2
          change (if h : q.val.2.1 ∈ Set.Ioo c d then ⟨(q.val.1, ⟨q.val.2.1, h⟩)⟩ else p) = q; rw [dif_pos hq]
        rw [hfeq, mfderiv_id]
      have hcomp := mfderiv_comp p (hψ_at.mdifferentiableAt (by simp)) ((hsm p).mdifferentiableAt (by simp))
      intro w₁ w₂ hw
      exact (congrArg (fun L => L w₁) (hid.symm.trans hcomp)).trans
        ((congrArg _ hw).trans (congrArg (fun L => L w₂) (hid.symm.trans hcomp)).symm)⟩

private abbrev reembedJ : Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 2, isOpen_Ioo⟩
private def reembedPt {M : Type} (x : M) (r : ℝ) : ProdOpen M reembedJ :=
  if h : r ∈ Set.Ioo (-1 : ℝ) 2 then ⟨(x, ⟨r, h⟩)⟩ else ⟨(x, ⟨0, ⟨by norm_num, by norm_num⟩⟩)⟩

private lemma reembedPt_of_mem {M : Type} (x : M) {r : ℝ} (h : r ∈ Set.Ioo (-1 : ℝ) 2) :
    reembedPt x r = ⟨(x, ⟨r, h⟩)⟩ := dif_pos h

/-- Step 1 of stable-range re-embedding: shear-drop from `ℝ^{2(n+k)}` to `ℝ^{n+k}`. -/
private lemma exists_reembed_shear {n k : ℕ} (hnk : n + 1 < k)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (e e' : M → EuclideanSpace ℝ (Fin (n + k)))
    (he_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e) (he_inj : Injective e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (he'_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e') (he'_inj : Injective e')
    (he'_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e' x)) :
    let K : Set (ProdOpen M reembedJ) := {p | -1 / 2 ≤ p.val.2.1 ∧ p.val.2.1 ≤ 3 / 2}
    ∃ (δ' : ℝ) (_ : 0 < δ') (_ : δ' ≤ 1 / 4) (f' : ProdOpen M reembedJ → EuclideanSpace ℝ (Fin (n + k))) (τ' : ProdOpen M reembedJ → ℝ),
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + k)) ∞ f' ∧ ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ τ' ∧
      Set.InjOn (fun z => (f' z, τ' z)) K ∧
      (∀ z ∈ K, ∀ v : TangentSpace (𝓡 (n + 1)) z,
        mfderiv (𝓡 (n + 1)) (𝓡 (n + k)) f' z v = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ' z v = 0 → v = 0) ∧
      (∀ x r, -3 / 4 < r → r < 1 / 4 → f' (reembedPt x r) = e x ∧ τ' (reembedPt x r) = r) ∧
      (∀ x r, 3 / 4 < r → r < 7 / 4 → f' (reembedPt x r) = e' x ∧ τ' (reembedPt x r) = r) ∧
      (∀ z ∈ K, (¬ ∃ x r, -3 / 4 < r ∧ r < δ' ∧ z = reembedPt x r) →
        (¬ ∃ y r, 1 - δ' < r ∧ r < 7 / 4 ∧ z = reembedPt y r) → δ' ≤ τ' z ∧ τ' z ≤ 1 - δ') := by
  intro K
  let U := ProdOpen M reembedJ
  have hK : IsCompact K := prodOpen_isCompact_Icc (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  let φ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (8 * t - 2) * (1 - Real.smoothTransition (8 * t - 5))
  have hφ_cd : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hφ0 : ∀ t ≤ (1 / 4 : ℝ), φ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 : ∀ t ≥ (3 / 4 : ℝ), φ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hψ0L : ∀ t ≤ (1 / 4 : ℝ), ψ t = 0 := fun t ht => by simp [ψ, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * t - 2 ≤ 0)]
  have hψ0R : ∀ t ≥ (3 / 4 : ℝ), ψ t = 0 := fun t ht => by simp [ψ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * t - 5)]
  have hψ_pos : ∀ t, 1 / 4 < t → t < 3 / 4 → 0 < ψ t := fun t h1 h2 =>
    mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by linarith)))
  let f : U → EuclideanSpace ℝ (Fin (n + k + (n + k))) := fun p =>
    packEquiv (n + k) (n + k) ((1 - φ p.val.2.1) • e p.val.1 + φ p.val.2.1 • e' p.val.1, ψ p.val.2.1 • e p.val.1)
  let τ : U → ℝ := fun p => p.val.2.1
  have hτ_sm : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ τ :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp ProdOpen.diffeo.symm.contMDiff)
  have hf_sm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + (n + k))) ∞ f :=
    (packEquiv (n + k) (n + k)).contDiff.contMDiff.comp <|
      ((((contDiff_const.sub hφ_cd).contMDiff.comp hτ_sm).smul
          (he_sm.comp (contMDiff_fst.comp ProdOpen.diffeo.symm.contMDiff))).add
        ((hφ_cd.contMDiff.comp hτ_sm).smul
          (he'_sm.comp (contMDiff_fst.comp ProdOpen.diffeo.symm.contMDiff)))).prodMk_space
        ((hψ_cd.contMDiff.comp hτ_sm).smul (he_sm.comp (contMDiff_fst.comp ProdOpen.diffeo.symm.contMDiff)))
  have hf_inj : Set.InjOn (fun p => (f p, τ p)) K := fun ⟨⟨x₁, r₁⟩⟩ _ ⟨⟨x₂, r₂⟩⟩ _ h => by
    have hr : r₁ = r₂ := Subtype.ext (Prod.mk.inj h).2; subst hr
    have hp := (packEquiv (n + k) (n + k)).injective (Prod.mk.inj h).1
    have hx : x₁ = x₂ := by
      by_cases h1 : r₁.1 ≤ 1 / 4
      · have hfst := (Prod.mk.inj hp).1; rw [hφ0 r₁.1 h1] at hfst; simp only [sub_zero, one_smul, zero_smul, add_zero] at hfst; exact he_inj hfst
      · by_cases h2 : 3 / 4 ≤ r₁.1
        · have hfst := (Prod.mk.inj hp).1; rw [hφ1 r₁.1 h2] at hfst; simp only [sub_self, zero_smul, one_smul, zero_add] at hfst; exact he'_inj hfst
        · exact he_inj (smul_right_injective _ (hψ_pos r₁.1 (not_le.mp h1) (not_le.mp h2)).ne' (Prod.mk.inj hp).2)
    exact congrArg ProdOpen.mk (Prod.ext hx rfl)
  have hf_imm : ∀ p ∈ K, ∀ v : TangentSpace (𝓡 (n + 1)) p,
      mfderiv (𝓡 (n + 1)) (𝓡 (n + k + (n + k))) f p v = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ p v = 0 → v = 0 := by
    intro p _ v hfv hτv
    obtain ⟨a, rfl⟩ := prodOpen_diffeo_mfderiv_surj p v
    have hcomp_τ := mfderiv_comp p.val ((hτ_sm (ProdOpen.diffeo p.val)).mdifferentiableAt (by simp))
      ((ProdOpen.diffeo.contMDiff p.val).mdifferentiableAt (by simp))
    have ha2 : a.2 = 0 := by
      have h2a := (hasMFDerivAt_opens_val_real p.val.2).comp p.val (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p.val))
      have hval : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (τ ∘ ProdOpen.diffeo (n := n) (M := M) (I := reembedJ)) p.val a = a.2 :=
        congrArg (fun L => L a) h2a.mfderiv
      rw [← hval, hcomp_τ]; exact hτv
    have hslice_sm : ContMDiff (𝓡 n) (𝓡 (n + k + (n + k))) ∞ (fun x => f ⟨(x, p.val.2)⟩) :=
      hf_sm.comp ((ProdOpen.diffeo (n := n) (M := M) (I := reembedJ)).contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    have hslice : mfderiv (𝓡 n) (𝓡 (n + k + (n + k))) (fun x => f ⟨(x, p.val.2)⟩) p.val.1 a.1 = 0 := by
      have hincl : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (fun x : M => (x, p.val.2)) p.val.1
          ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) p.val.1)).prod 0) :=
        (hasMFDerivAt_id (I := 𝓡 n) p.val.1).prodMk (hasMFDerivAt_const p.val.2 p.val.1)
      have hcf := (((hf_sm (ProdOpen.diffeo p.val)).comp p.val (ProdOpen.diffeo.contMDiff p.val)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p.val.1 hincl |>.mfderiv
      have hcomp_f := mfderiv_comp p.val ((hf_sm (ProdOpen.diffeo p.val)).mdifferentiableAt (by simp))
        ((ProdOpen.diffeo.contMDiff p.val).mdifferentiableAt (by simp))
      have ha_eq : ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) p.val.1)).prod 0) a.1 = a := Prod.ext rfl ha2.symm
      have h1 := congrArg (fun L => L a.1) hcf
      change mfderiv (𝓡 n) (𝓡 (n + k + (n + k))) (fun x => f ⟨(x, p.val.2)⟩) p.val.1 a.1 =
        mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + (n + k))) (f ∘ ProdOpen.diffeo) p.val (((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) p.val.1)).prod 0) a.1) at h1
      rw [h1, ha_eq, hcomp_f]; exact hfv
    let P1 : EuclideanSpace ℝ (Fin (n + k + (n + k))) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (packEquiv (n + k) (n + k)).symm.toContinuousLinearMap
    let P2 : EuclideanSpace ℝ (Fin (n + k + (n + k))) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (packEquiv (n + k) (n + k)).symm.toContinuousLinearMap
    have hP1c := (P1.hasFDerivAt.hasMFDerivAt.comp p.val.1 ((hslice_sm p.val.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hP2c := (P2.hasFDerivAt.hasMFDerivAt.comp p.val.1 ((hslice_sm p.val.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hslice0 : (mfderiv (𝓡 n) (𝓡 (n + k + (n + k))) (fun x => f ⟨(x, p.val.2)⟩) p.val.1 a.1 : EuclideanSpace ℝ (Fin (n + k + (n + k)))) = 0 := hslice
    have ha1 : a.1 = 0 := by
      by_cases h1 : p.val.2.1 ≤ 1 / 4
      · rw [show P1 ∘ (fun x => f ⟨(x, p.val.2)⟩) = e from funext fun x => by simp [P1, f, hφ0 p.val.2.1 h1]] at hP1c
        exact he_imm p.val.1 (((congrArg (fun L => L a.1) hP1c : _ = P1 _).trans ((congrArg P1 hslice0).trans (map_zero P1))).trans (map_zero _).symm)
      · by_cases h2 : 3 / 4 ≤ p.val.2.1
        · rw [show P1 ∘ (fun x => f ⟨(x, p.val.2)⟩) = e' from funext fun x => by simp [P1, f, hφ1 p.val.2.1 h2]] at hP1c
          exact he'_imm p.val.1 (((congrArg (fun L => L a.1) hP1c : _ = P1 _).trans ((congrArg P1 hslice0).trans (map_zero P1))).trans (map_zero _).symm)
        · let S : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) := (ψ p.val.2.1) • ContinuousLinearMap.id ℝ _
          have hc2 := (S.hasFDerivAt.hasMFDerivAt.comp p.val.1 ((he_sm p.val.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
          rw [show P2 ∘ (fun x => f ⟨(x, p.val.2)⟩) = S ∘ e from funext fun x => by simp [P2, f, S]] at hP2c
          have h0 : ψ p.val.2.1 • (mfderiv (𝓡 n) (𝓡 (n + k)) e p.val.1 a.1 : EuclideanSpace ℝ (Fin (n + k))) = 0 :=
            (congrArg (fun L => L a.1) (hc2.symm.trans hP2c) : _ = P2 _).trans ((congrArg P2 hslice0).trans (map_zero P2))
          exact he_imm p.val.1 ((smul_eq_zero.mp h0).resolve_left (hψ_pos p.val.2.1 (not_le.mp h1) (not_le.mp h2)).ne' |>.trans (map_zero _).symm)
    rw [show a = 0 from Prod.ext ha1 ha2, map_zero]; rfl
  exact exists_bordism_shear_drop (e_s := e) (e_t := e') (leftPt := reembedPt) (rightPt := reembedPt)
    hnk hK (n + k) (1 / 4) (by norm_num) le_rfl f τ hf_sm hτ_sm hf_inj hf_imm
    (fun x r h1 h2 => ⟨by
        have hr : r ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        rw [reembedPt_of_mem x hr]
        simp only [f, hφ0 r (le_of_lt h2), hψ0L r (le_of_lt h2), sub_zero, one_smul, zero_smul, add_zero]
        exact packEquiv_zero (n + k) (n + k) (e x),
      by rw [reembedPt_of_mem x ⟨by linarith, by linarith⟩]⟩)
    (fun x r h1 h2 => ⟨by
        have hr : r ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        rw [reembedPt_of_mem x hr]
        simp only [f, hφ1 r (le_of_lt h1), hψ0R r (le_of_lt h1), sub_self, zero_smul, one_smul, zero_add]
        exact packEquiv_zero (n + k) (n + k) (e' x),
      by rw [reembedPt_of_mem x ⟨by linarith, by linarith⟩]⟩)
    (fun ⟨⟨x, r⟩⟩ hpK hnotL hnotR => ⟨by
        by_contra hlt
        exact hnotL ⟨x, r.1, by linarith [hpK.1], lt_of_not_ge hlt, (reembedPt_of_mem x r.2).symm⟩,
      by
        by_contra hlt
        exact hnotR ⟨x, r.1, lt_of_not_ge hlt, by linarith [hpK.2], (reembedPt_of_mem x r.2).symm⟩⟩)

/-- In the stable Whitney range `n + 1 < k`, any `θ`-singular manifold `s` is `θ`-bordant to a
manifold on the same carrier `s.M` with any prescribed smooth embedding `e' : s.M ↪ ℝ^{n+k}`. -/
theorem ThetaBordism.exists_reembed {n k N : ℕ} (hnk : n + 1 < k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (e' : s.M → EuclideanSpace ℝ (Fin (n + k)))
    (he'_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e') (he'_inj : Injective e')
    (he'_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e' x)) :
    ∃ (lift' : NormalThetaStructure θ
        ⟨normalGaussMap n e' he'_imm hN, continuous_normalGaussMap he'_sm he'_imm hN⟩),
      Nonempty (ThetaBordism hN1 s { s with e := e', e_smooth := he'_sm, e_inj := he'_inj, e_imm := he'_imm, lift := lift' }) := by
  let U := ProdOpen s.M reembedJ
  let K : Set U := {p | -1 / 2 ≤ p.val.2.1 ∧ p.val.2.1 ≤ 3 / 2}
  obtain ⟨δ', hδ'0, hδ'le, f', τ', hf'_sm, hτ'_sm, hf'_inj, hf'_imm, hf'L, hf'R, hf'mid⟩ :=
    exists_reembed_shear hnk s.e e' s.e_smooth s.e_inj s.e_imm he'_sm he'_inj he'_imm
  let d : ℝ := δ' / 2
  have hd_pos : 0 < d := half_pos hδ'0
  let J' : Opens ℝ := ⟨Set.Ioo (-d) (1 + d), isOpen_Ioo⟩
  let U' := ProdOpen s.M J'
  let ι : U' → U := fun p => ⟨(p.val.1, ⟨p.val.2.1, lt_of_le_of_lt (by dsimp [d]; linarith) p.val.2.2.1, lt_of_lt_of_le p.val.2.2.2 (by dsimp [d]; linarith)⟩)⟩
  have hι_mem : ∀ p : U', ι p ∈ K := fun ⟨⟨_, r⟩⟩ =>
    ⟨by have hr := r.2.1; dsimp [d] at hr; linarith, by have hr := r.2.2; dsimp [d] at hr; linarith⟩
  obtain ⟨hι_sm, hι_inj, hι_imm⟩ := prodOpen_incl_smooth_inj_imm (n := n) (M := s.M) (by dsimp [d]; linarith : (-1 : ℝ) ≤ -d) (by dsimp [d]; linarith : 1 + d ≤ 2)
  let E' : U' → EuclideanSpace ℝ (Fin (n + k + 1)) := fun p => snocVec (n + k) (f' (ι p), τ' (ι p))
  have hE'_last : ∀ p : U', E' p (Fin.last (n + k)) = τ' (ι p) := fun p => snocVec_last _ _
  have hE'_sm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E' :=
    (snocVec (n + k)).contDiff.contMDiff.comp ((hf'_sm.comp hι_sm).prodMk_space (hτ'_sm.comp hι_sm))
  have hE'_inj : Injective E' := fun p₁ p₂ h => hι_inj (hf'_inj (hι_mem p₁) (hι_mem p₂) ((snocVec (n + k)).injective h))
  have hE'_imm : ∀ p : U', Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' p) := fun p w₁ w₂ hw => by
    have hker : ∀ w, mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' p w = 0 → w = 0 := fun w hw0 => by
      have hw0' : (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' p w : EuclideanSpace ℝ (Fin (n + k + 1))) = 0 := hw0
      let pr : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) := projVec (Nat.le_succ (n + k))
      let lc : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (n + k))
      have hf0 : mfderiv (𝓡 (n + 1)) (𝓡 (n + k)) f' (ι p) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ι p w) = 0 := by
        have h1 := (pr.hasFDerivAt.hasMFDerivAt.comp p ((hE'_sm p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        have h2 := mfderiv_comp p ((hf'_sm (ι p)).mdifferentiableAt (by simp)) ((hι_sm p).mdifferentiableAt (by simp))
        rw [show pr ∘ E' = f' ∘ ι from funext fun _ => projVec_snocVec _ _] at h1
        exact ((congrArg (fun L => L w) (h2.symm.trans h1) : _ = pr _)).trans ((congrArg pr hw0').trans (map_zero pr))
      have hτ0 : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ' (ι p) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ι p w) = 0 := by
        have h1 := (lc.hasFDerivAt.hasMFDerivAt.comp p ((hE'_sm p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        have h2 := mfderiv_comp p ((hτ'_sm (ι p)).mdifferentiableAt (by simp)) ((hι_sm p).mdifferentiableAt (by simp))
        rw [show lc ∘ E' = τ' ∘ ι from funext fun _ => snocVec_last _ _] at h1
        exact ((congrArg (fun L => L w) (h2.symm.trans h1) : _ = lc _)).trans ((congrArg lc hw0').trans (map_zero lc))
      exact hι_imm p ((hf'_imm (ι p) (hι_mem p) _ hf0 hτ0).trans (map_zero _).symm)
    exact sub_eq_zero.mp (hker (w₁ - w₂) (by rw [map_sub, hw, sub_self]))
  have hL_eq : ∀ (x : s.M) (r : ℝ) (hr : r ∈ Set.Ioo (-d) δ'),
      E' ⟨(x, ⟨r, hr.1, by dsimp [d]; linarith [hr.2]⟩)⟩ = snocVec (n + k) (s.e x, r) := fun x r hr => by
    have hpt : ι ⟨(x, ⟨r, hr.1, by dsimp [d]; linarith [hr.2]⟩)⟩ = reembedPt x r :=
      (reembedPt_of_mem x ⟨by dsimp [d] at hr; linarith [hr.1], by linarith [hr.2]⟩).symm
    have h := hf'L x r (by dsimp [d] at hr; linarith [hr.1]) (by linarith [hr.2]); dsimp only [E']; rw [hpt, h.1, h.2]
  have hR_eq : ∀ (x : s.M) (r : ℝ) (hr : r ∈ Set.Ioo (1 - δ') (1 + d)),
      E' ⟨(x, ⟨r, by dsimp [d]; linarith [hr.1], hr.2⟩)⟩ = snocVec (n + k) (e' x, r) := fun x r hr => by
    have hpt : ι ⟨(x, ⟨r, by dsimp [d]; linarith [hr.1], hr.2⟩)⟩ = reembedPt x r :=
      (reembedPt_of_mem x ⟨by linarith [hr.1], by dsimp [d] at hr; linarith [hr.2]⟩).symm
    have h := hf'R x r (by linarith [hr.1]) (by dsimp [d] at hr; linarith [hr.2]); dsimp only [E']; rw [hpt, h.1, h.2]
  have hτL : ∀ p : U', p.val.2.1 < δ' → τ' (ι p) = p.val.2.1 := fun ⟨⟨x, r⟩⟩ hr => by
    simpa [E', snocVec_last] using congrArg (fun v => v (Fin.last (n + k))) (hL_eq x r.1 ⟨r.2.1, hr⟩)
  have hτR : ∀ p : U', 1 - δ' < p.val.2.1 → τ' (ι p) = p.val.2.1 := fun ⟨⟨x, r⟩⟩ hr => by
    simpa [E', snocVec_last] using congrArg (fun v => v (Fin.last (n + k))) (hR_eq x r.1 ⟨hr, r.2.2⟩)
  have hmid_val : ∀ p : U', δ' ≤ p.val.2.1 → p.val.2.1 ≤ 1 - δ' → δ' ≤ τ' (ι p) ∧ τ' (ι p) ≤ 1 - δ' := by
    intro ⟨⟨x, r⟩⟩ h1 h2
    refine hf'mid (ι ⟨(x, r)⟩) (hι_mem _) (fun ⟨y, s', hs1, hs2, hEq⟩ => ?_) (fun ⟨y, s', hs1, hs2, hEq⟩ => ?_)
    · rw [reembedPt_of_mem y ⟨by linarith, by linarith⟩] at hEq; linarith [congrArg (fun q : U => q.val.2.1) hEq]
    · rw [reembedPt_of_mem y ⟨by linarith, by linarith⟩] at hEq; linarith [congrArg (fun q : U => q.val.2.1) hEq]
  have hgaussL : ∀ (x : s.M) (r : ℝ) (hr : r ∈ Set.Ioo (-d) δ'),
      bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, ⟨r, hr.1, by dsimp [d]; linarith [hr.2]⟩)⟩ = normalGaussMap n s.e s.e_imm hN x :=
    fun x r hr => bordismNormalGaussMap_eq_normalGaussMap_of_straight s.e_imm hE'_imm hN1
      (normalSubspace_prodOpen_straight s.e_smooth s.e_imm hE'_sm hE'_imm (fun _ h => ⟨h.1, by dsimp [d]; linarith [h.2]⟩) hL_eq x r hr)
  have hgaussR : ∀ (x : s.M) (r : ℝ) (hr : r ∈ Set.Ioo (1 - δ') (1 + d)),
      bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, ⟨r, by dsimp [d]; linarith [hr.1], hr.2⟩)⟩ = normalGaussMap n e' he'_imm hN x :=
    fun x r hr => bordismNormalGaussMap_eq_normalGaussMap_of_straight he'_imm hE'_imm hN1
      (normalSubspace_prodOpen_straight he'_sm he'_imm hE'_sm hE'_imm (fun _ h => ⟨by dsimp [d]; linarith [h.1], h.2⟩) hR_eq x r hr)
  let τOf : unitInterval → J' := fun u => ⟨d + (u : ℝ) * (1 - δ'), by dsimp [d]; nlinarith [u.2.1], by dsimp [d]; nlinarith [u.2.2]⟩
  have hτ0 : τOf 0 = ⟨d, by linarith, by dsimp [d]; linarith⟩ := Subtype.ext (by dsimp [τOf]; ring)
  have hτ1 : τOf 1 = ⟨1 - d, by dsimp [d]; linarith, by dsimp [d]; linarith⟩ := Subtype.ext (by dsimp [τOf, d]; ring)
  let P : C(unitInterval × s.M, Grassmannian k N) :=
    ⟨fun q => bordismNormalGaussMap n E' hE'_imm hN1 ⟨(q.2, τOf q.1)⟩,
      (continuous_bordismNormalGaussMap hE'_sm hE'_imm hN1).comp <| ProdOpen.toProdHomeo.symm.continuous.comp <|
        continuous_snd.prodMk ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp continuous_fst |>.subtype_mk _)⟩
  obtain ⟨G, hG0, hGmap, _⟩ := exists_thetaHomotopy_lift θ P s.lift.lift fun x =>
    (s.lift.map_lift x).trans ((congrArg (fun r => bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, r)⟩) hτ0).trans
      (hgaussL x d ⟨by linarith, by dsimp [d]; linarith⟩)).symm
  let lift' : NormalThetaStructure θ ⟨normalGaussMap n e' he'_imm hN, continuous_normalGaussMap he'_sm he'_imm hN⟩ :=
    ⟨⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x => (hGmap 1 x).trans ((congrArg (fun r => bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, r)⟩) hτ1).trans
        (hgaussR x (1 - d) ⟨by dsimp [d]; linarith, by linarith⟩))⟩
  refine ⟨lift', ⟨{
    L := 1, L_pos := zero_lt_one, δ := d, δ_pos := hd_pos, δ_lt := by dsimp [d]; linarith
    U := U', E := E', E_smooth := hE'_sm, E_inj := hE'_inj, E_imm := hE'_imm
    tau_bounds := fun p => by
      rw [hE'_last]
      by_cases h1 : p.val.2.1 < δ'
      · rw [hτL p h1]; exact p.val.2.2
      · by_cases h2 : 1 - δ' < p.val.2.1
        · rw [hτR p h2]; exact p.val.2.2
        · have hm := hmid_val p (not_lt.mp h1) (not_lt.mp h2); exact ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
    slab_compact := by
      refine (prodOpen_isCompact_Icc (M := s.M) (by linarith : -d < 0) (by linarith : (1 : ℝ) < 1 + d)).of_isClosed_subset
        ((isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_sm.continuous)).inter
          (isClosed_le ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_sm.continuous) continuous_const)) ?_
      rintro p ⟨h0, h1⟩; rw [hE'_last] at h0 h1
      exact ⟨by by_contra hlt; linarith [hτL p (by linarith [lt_of_not_ge hlt])],
        by by_contra hlt; linarith [hτR p (by linarith [lt_of_not_ge hlt])]⟩
    leftCollar := prodOpenSubCollar (a := -d) (b := 1 + d) le_rfl (by linarith) _ _ fun p => by
      rw [hE'_last]; by_cases h1 : p.val.2.1 < δ'
      · rw [hτL p h1]; exact ⟨fun h => ⟨p.val.2.2.1, h⟩, fun h => h.2⟩
      · by_cases h2 : 1 - δ' < p.val.2.1
        · rw [hτR p h2]; exact ⟨fun h => by dsimp [d] at h; linarith, fun h => by dsimp [d] at h; linarith [h.2]⟩
        · have hm := hmid_val p (not_lt.mp h1) (not_lt.mp h2); exact ⟨fun h => by dsimp [d] at h; linarith, fun h => by dsimp [d] at h; linarith [h.2]⟩
    rightCollar := prodOpenSubCollar (a := -d) (b := 1 + d) (by dsimp [d]; linarith) le_rfl _ _ fun p => by
      rw [hE'_last]; by_cases h1 : p.val.2.1 < δ'
      · rw [hτL p h1]; exact ⟨fun h => by dsimp [d] at h; linarith, fun h => by dsimp [d] at h; linarith [h.1]⟩
      · by_cases h2 : 1 - δ' < p.val.2.1
        · rw [hτR p h2]; exact ⟨fun h => ⟨h, p.val.2.2.2⟩, fun h => h.1⟩
        · have hm := hmid_val p (not_lt.mp h1) (not_lt.mp h2); exact ⟨fun h => by dsimp [d] at h; linarith, fun h => by dsimp [d] at h; linarith [h.1]⟩
    leftCollar_E := fun x r => hL_eq x r.1 ⟨r.2.1, by dsimp [d] at r; linarith [r.2.2]⟩
    rightCollar_E := fun y r => hR_eq y r.1 ⟨by dsimp [d] at r; linarith [r.2.1], r.2.2⟩
    F := s.f.comp ⟨fun p => p.val.1, continuous_fst.comp ProdOpen.toProdHomeo.continuous⟩
    leftCollar_F := fun _ _ => rfl, rightCollar_F := fun _ _ => rfl
    lift := ⟨⟨fun p => G (clampUnit ((p.val.2.1 - d) / (1 - δ')), p.val.1),
        G.continuous.comp ((continuous_clampUnit.comp (((continuous_subtype_val.comp
          (continuous_snd.comp ProdOpen.toProdHomeo.continuous)).sub continuous_const).div_const _)).prodMk
          (continuous_fst.comp ProdOpen.toProdHomeo.continuous))⟩,
      fun ⟨⟨x, r⟩⟩ => by
        change θ.map (G (clampUnit ((r.1 - d) / (1 - δ')), x)) = bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, r)⟩
        by_cases hL : r.1 ≤ d
        · rw [clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), hGmap 0 x]
          exact ((congrArg (fun r' => bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, r')⟩) hτ0).trans
            (hgaussL x d ⟨by linarith, by dsimp [d]; linarith⟩)).trans (hgaussL x r.1 ⟨r.2.1, by dsimp [d] at hL; linarith⟩).symm
        · by_cases hR : 1 - d ≤ r.1
          · rw [clampUnit_of_one_le (by rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ')]; dsimp [d] at hR ⊢; linarith), hGmap 1 x]
            exact ((congrArg (fun r' => bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, r')⟩) hτ1).trans
              (hgaussR x (1 - d) ⟨by dsimp [d]; linarith, by linarith⟩)).trans (hgaussR x r.1 ⟨by dsimp [d] at hR; linarith, r.2.2⟩).symm
          · rw [hGmap]; change bordismNormalGaussMap n E' hE'_imm hN1 ⟨(x, τOf _)⟩ = _
            congr 1; apply congrArg ProdOpen.mk; exact Prod.ext rfl <| Subtype.ext <| by
              dsimp only [τOf, clampUnit]
              have hpos : (0 : ℝ) < 1 - δ' := by linarith
              rw [min_eq_right (by rw [div_le_iff₀ hpos]; dsimp [d] at hR ⊢; linarith),
                max_eq_right (div_nonneg (by linarith) hpos.le)]
              field_simp [hpos.ne']; ring⟩
    leftCollar_lift := fun x r => by
      change G (clampUnit ((r.1 - d) / (1 - δ')), x) = s.lift.lift x
      rw [clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [r.2.2]) (by linarith)), hG0 x]
    rightCollar_lift := fun y r => by
      change G (clampUnit ((r.1 - d) / (1 - δ')), y) = lift'.lift y
      rw [clampUnit_of_one_le (by rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ')]; dsimp [d] at r ⊢; linarith [r.2.1])]; rfl }⟩⟩

/-- In the stable Whitney range `n + 1 < k`, any `θ`-singular manifold whose carrier is a disjoint
union `M₁ ⊕ M₂` splits in `ThetaBordismGroup` as `mk t₁ + mk t₂` for prescribed smooth embeddings
`e₁' : M₁ ↪ ℝ^{n+k}` and `e₂' : M₂ ↪ ℝ^{n+k}`. -/
theorem thetaBordismGroup_sum_split {n k N : ℕ} (hnk : n + 1 < k) {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
    (s : ThetaSingularManifold n k N (by omega) θ X)
    (d : Diffeomorph (𝓡 n) (𝓡 n) s.M (M₁ ⊕ M₂) ∞)
    (e₁' : M₁ → EuclideanSpace ℝ (Fin (n + k)))
    (he₁'_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e₁') (he₁'_inj : Injective e₁')
    (he₁'_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e₁' x))
    (e₂' : M₂ → EuclideanSpace ℝ (Fin (n + k)))
    (he₂'_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e₂') (he₂'_inj : Injective e₂')
    (he₂'_imm : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e₂' y)) :
    ∃ (lift₁ : NormalThetaStructure θ ⟨normalGaussMap n e₁' he₁'_imm (by omega), continuous_normalGaussMap he₁'_sm he₁'_imm (by omega)⟩)
      (lift₂ : NormalThetaStructure θ ⟨normalGaussMap n e₂' he₂'_imm (by omega), continuous_normalGaussMap he₂'_sm he₂'_imm (by omega)⟩),
      (ThetaBordismGroup.mk s : ThetaBordismGroup n k N h2 hN2 θ X) =
        ThetaBordismGroup.mk
          { M := M₁, e := e₁', e_smooth := he₁'_sm, e_inj := he₁'_inj, e_imm := he₁'_imm,
            f := s.f.comp ⟨fun x => d.symm (Sum.inl x), d.symm.continuous.comp continuous_inl⟩,
            lift := lift₁ } +
        ThetaBordismGroup.mk
          { M := M₂, e := e₂', e_smooth := he₂'_sm, e_inj := he₂'_inj, e_imm := he₂'_imm,
            f := s.f.comp ⟨fun y => d.symm (Sum.inr y), d.symm.continuous.comp continuous_inr⟩,
            lift := lift₂ } := by
  let hpos : 0 < n + k := (by omega); let j0 : Fin (n + k) := ⟨0, hpos⟩
  obtain ⟨_, b₁, hb₁⟩ := exists_compact_bounds (fun x : M₁ => (e₁' x) j0) ((EuclideanSpace.proj j0).continuous.comp he₁'_sm.continuous)
  obtain ⟨a₂, _, ha₂⟩ := exists_compact_bounds (fun y : M₂ => (e₂' y) j0) ((EuclideanSpace.proj j0).continuous.comp he₂'_sm.continuous)
  let R : ℝ := b₁ - a₂ + 1; let vR : EuclideanSpace ℝ (Fin (n + k)) := R • EuclideanSpace.single j0 1
  have hsep : ∀ x y, (e₁' x) j0 < (e₂' y) j0 + R := fun x y => by dsimp [R]; linarith [(hb₁ x).2, (ha₂ y).1]
  have hdisj : ∀ x y, e₁' x ≠ e₂' y + vR := fun x y h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v j0) h
    simp only [vR, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0; linarith [hsep x y]
  let eSum : M₁ ⊕ M₂ → EuclideanSpace ℝ (Fin (n + k)) := Sum.elim e₁' (fun y => e₂' y + vR)
  have heSum_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ eSum := he₁'_sm.sumElim (he₂'_sm.add contMDiff_const)
  have heSum_inj : Injective eSum := fun z₁ z₂ h => by
    cases z₁ with
    | inl x₁ => cases z₂ with | inl x₂ => exact congrArg Sum.inl (he₁'_inj h) | inr y₂ => exact (hdisj x₁ y₂ h).elim
    | inr y₁ => cases z₂ with | inl x₂ => exact (hdisj x₂ y₁ h.symm).elim | inr y₂ => exact congrArg Sum.inr (he₂'_inj (add_right_cancel h))
  have he₂_sh : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (fun y => e₂' y + vR) := he₂'_sm.add contMDiff_const
  have hsh : ∀ y, mfderiv (𝓡 n) (𝓡 (n + k)) (fun y => e₂' y + vR) y = mfderiv (𝓡 n) (𝓡 (n + k)) e₂' y := fun y => by
    have h1 := ((hasFDerivAt_id (e₂' y)).add_const vR).hasMFDerivAt.comp y
      ((he₂'_sm y).mdifferentiableAt (by simp)).hasMFDerivAt
    ext v; exact congrArg (fun L => L v) h1.mfderiv
  have heSum_imm : ∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) eSum z) := fun z => by
    cases z with
    | inl x => exact (mfderiv_sumElim_inl he₁'_sm he₂_sh x).mpr (he₁'_imm x)
    | inr y => exact (mfderiv_sumElim_inr he₁'_sm he₂_sh y).mpr (by rw [hsh y]; exact he₂'_imm y)
  let e' : s.M → EuclideanSpace ℝ (Fin (n + k)) := eSum ∘ d
  have he'_sm : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e' := heSum_sm.comp d.contMDiff
  have he'_inj : Injective e' := heSum_inj.comp d.injective
  have he'_imm : ∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e' z) := fun z => by
    have hcomp := mfderiv_comp z ((heSum_sm (d z)).mdifferentiableAt (by simp)) ((d.contMDiff z).mdifferentiableAt (by simp))
    have hinv := mfderiv_comp z ((d.symm.contMDiff (d z)).mdifferentiableAt (by simp)) ((d.contMDiff z).mdifferentiableAt (by simp))
    have hid : (d.symm ∘ d : s.M → s.M) = id := funext fun w => d.symm_apply_apply w
    rw [hid, mfderiv_id] at hinv
    intro w₁ w₂ hw
    have h1 := heSum_imm (d z) (by simpa [e', hcomp] using hw)
    have he1 := congrArg (fun L : TangentSpace (𝓡 n) z →L[ℝ] TangentSpace (𝓡 n) z => L w₁) hinv
    have he2 := congrArg (fun L : TangentSpace (𝓡 n) z →L[ℝ] TangentSpace (𝓡 n) z => L w₂) hinv
    exact he1.trans ((congrArg _ h1).trans he2.symm)
  obtain ⟨lift', ⟨B₁⟩⟩ := ThetaBordism.exists_reembed hnk (by omega : n + k + 1 ≤ N) s e' he'_sm he'_inj he'_imm
  have hnorm_d : ∀ z : s.M, normalSubspace n e' z = normalSubspace n eSum (d z) := fun z => by
    have hcomp := mfderiv_comp z ((heSum_sm (d z)).mdifferentiableAt (by simp)) ((d.contMDiff z).mdifferentiableAt (by simp))
    have hsurj : Surjective (mfderiv (𝓡 n) (𝓡 n) d z) := fun w =>
      ⟨mfderiv (𝓡 n) (𝓡 n) d.symm (d z) w, by
        have hinv := mfderiv_comp (d z) ((d.contMDiff (d.symm (d z))).mdifferentiableAt (by simp))
          ((d.symm.contMDiff (d z)).mdifferentiableAt (by simp))
        have hid : (d ∘ d.symm : M₁ ⊕ M₂ → M₁ ⊕ M₂) = id := funext fun q => d.apply_symm_apply q
        rw [d.symm_apply_apply, hid, mfderiv_id] at hinv
        exact (congrArg (fun L : TangentSpace (𝓡 n) (d z) →L[ℝ] TangentSpace (𝓡 n) (d z) => L w) hinv).symm⟩
    have htan : tangentSubspace n e' z = tangentSubspace n eSum (d z) := by
      ext v; constructor
      · rintro ⟨u, rfl⟩; exact ⟨mfderiv (𝓡 n) (𝓡 n) d z u, (congrArg (fun L => L u) hcomp).symm⟩
      · rintro ⟨w, rfl⟩; obtain ⟨u, rfl⟩ := hsurj w; exact ⟨u, congrArg (fun L => L u) hcomp⟩
    exact congrArg Submodule.orthogonal htan
  have hN : n + k ≤ N := by omega
  have hng_inl : ∀ x : M₁, normalGaussMap n e' he'_imm hN (d.symm (Sum.inl x)) =
      normalGaussMap n e₁' he₁'_imm hN x := fun x => Subtype.ext <| by
    have hsub : normalSubspace n e' (d.symm (Sum.inl x)) = normalSubspace n e₁' x := by
      rw [hnorm_d, d.apply_symm_apply]; exact normalSubspace_sumElim_inl he₁'_sm he₂_sh x
    ext a b; change (padVec hN ((normalSubspace n e' _).starProjection _)) a =
      (padVec hN ((normalSubspace n e₁' x).starProjection _)) a
    rw [hsub]
  have hng_inr : ∀ y : M₂, normalGaussMap n e' he'_imm hN (d.symm (Sum.inr y)) =
      normalGaussMap n e₂' he₂'_imm hN y := fun y => Subtype.ext <| by
    have hsub : normalSubspace n e' (d.symm (Sum.inr y)) = normalSubspace n e₂' y := by
      rw [hnorm_d, d.apply_symm_apply, normalSubspace_sumElim_inr he₁'_sm he₂_sh y]
      exact congrArg Submodule.orthogonal (by ext v; simp [tangentSubspace, hsh y])
    ext a b; change (padVec hN ((normalSubspace n e' _).starProjection _)) a =
      (padVec hN ((normalSubspace n e₂' y).starProjection _)) a
    rw [hsub]
  let lift₁ : NormalThetaStructure θ ⟨normalGaussMap n e₁' he₁'_imm hN, continuous_normalGaussMap he₁'_sm he₁'_imm hN⟩ :=
    ⟨⟨fun x => lift'.lift (d.symm (Sum.inl x)), lift'.lift.continuous.comp (d.symm.continuous.comp continuous_inl)⟩,
      fun x => (lift'.map_lift _).trans (hng_inl x)⟩
  let lift₂ : NormalThetaStructure θ ⟨normalGaussMap n e₂' he₂'_imm hN, continuous_normalGaussMap he₂'_sm he₂'_imm hN⟩ :=
    ⟨⟨fun y => lift'.lift (d.symm (Sum.inr y)), lift'.lift.continuous.comp (d.symm.continuous.comp continuous_inr)⟩,
      fun y => (lift'.map_lift _).trans (hng_inr y)⟩
  let t₁ : ThetaSingularManifold n k N hN θ X :=
    { M := M₁, e := e₁', e_smooth := he₁'_sm, e_inj := he₁'_inj, e_imm := he₁'_imm,
      f := s.f.comp ⟨fun x => d.symm (Sum.inl x), d.symm.continuous.comp continuous_inl⟩, lift := lift₁ }
  let t₂ : ThetaSingularManifold n k N hN θ X :=
    { M := M₂, e := e₂', e_smooth := he₂'_sm, e_inj := he₂'_inj, e_imm := he₂'_imm,
      f := s.f.comp ⟨fun y => d.symm (Sum.inr y), d.symm.continuous.comp continuous_inr⟩, lift := lift₂ }
  have B₂ : ThetaBordism (by omega : n + k + 1 ≤ N)
      { s with e := e', e_smooth := he'_sm, e_inj := he'_inj, e_imm := he'_imm, lift := lift' }
      (t₁.disjointSum (t₂.shift vR) hdisj) :=
    ThetaBordism.ofDiffeomorph (by omega) d
      (fun z => by cases hd : d z <;> simp [e', eSum, t₁, t₂, ThetaSingularManifold.disjointSum, ThetaSingularManifold.shift, hd])
      (fun z => by
        cases hd : d z with
        | inl x => change s.f (d.symm (Sum.inl x)) = s.f z; rw [← hd, d.symm_apply_apply]
        | inr y => change s.f (d.symm (Sum.inr y)) = s.f z; rw [← hd, d.symm_apply_apply])
      (fun z => by
        cases hd : d z with
        | inl x => change lift'.lift (d.symm (Sum.inl x)) = lift'.lift z; rw [← hd, d.symm_apply_apply]
        | inr y => change lift'.lift (d.symm (Sum.inr y)) = lift'.lift z; rw [← hd, d.symm_apply_apply])
  obtain ⟨B₃⟩ := ThetaBordism.slideSecond h2 (by omega : n + k + 1 ≤ N) t₁ t₂ R
    (ThetaSingularManifold.sepShift hpos t₁ t₂)
    (fun x y h => by linarith [hsep x y])
    (fun x y h => by linarith [ThetaSingularManifold.sepShift_lt hpos t₁ t₂ x y])
  exact ⟨lift₁, lift₂, ThetaBordismGroup.sound ⟨(B₁.trans B₂).trans B₃⟩⟩

end ReembedAndSplit

end SymmetryPhysics.Topology.GeometricBordism.Theta
