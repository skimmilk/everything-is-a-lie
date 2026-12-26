/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDouble

/-!
# Charts and Compact Topology for the Rounded Double Slab

Constructs the collar-decay bump `collarDecay`, the compact Hausdorff topological space
`DoubleSpace c₁ c₂ h₁ h₂ ⊆ M × [-doubleL, doubleL]`, the factored 2D corner charts
`cornerChartA`/`cornerChartB`, and the three open partial homeomorphism families
(`chartOfOpen`, `chartSideFlat`, `chartSideCollar`) forming the smooth atlas on `DoubleSpace`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Slab Thickness, Decay/Rise Inequalities, and Half-Space Smoothness Helpers -/

/-- Slab half-thickness chosen small enough for smooth seam reparametrization. -/
def doubleL : ℝ := 1 / 256
lemma doubleL_pos : 0 < doubleL := by norm_num [doubleL]

lemma smoothRise_lt_one_of_lt {u : ℝ} (hu : u < 1) : smoothRise u < 1 := by
  by_cases h : 1 / 2 < u
  · rw [← smoothRise_one]; exact smoothRise_strictMonoOn h (by norm_num) hu
  · rw [smoothRise_eq_zero_of_le (not_lt.mp h)]; norm_num

lemma smoothDecay_lt_one_of_pos {s : ℝ} (hs : 0 < s) : smoothDecay s < 1 := by
  by_cases h : s < 1 / 2
  · rw [← smoothDecay_zero]; exact smoothDecay_strictAntiOn (by norm_num) h hs
  · rw [smoothDecay_eq_zero_of_ge (not_lt.mp h)]; norm_num

lemma smoothDecayInv_nonneg_of_le_one {y : ℝ} (hy : y ∈ Ioc 0 1) : 0 ≤ smoothDecayInv y := by
  by_contra hlt; push Not at hlt
  have h1 := smoothDecay_strictAntiOn (lt_trans hlt (by norm_num)) (by norm_num) hlt
  rw [smoothDecay_zero, smoothDecay_smoothDecayInv ⟨hy.1, lt_of_le_of_lt hy.2 (Real.one_lt_exp_iff.mpr zero_lt_one)⟩] at h1; linarith [hy.2]

lemma smoothRiseInv_gt_half {y : ℝ} (hy : y ∈ Ioo 0 (Real.exp 1)) : 1 / 2 < smoothRiseInv y := by
  unfold smoothRiseInv; linarith [smoothDecayInv_lt_half hy]

lemma smoothRiseInv_le_one_of_le_one {y : ℝ} (hy : y ∈ Ioc 0 1) : smoothRiseInv y ≤ 1 := by
  unfold smoothRiseInv; linarith [smoothDecayInv_nonneg_of_le_one hy]

/-- Smoothness of `t ↦ t.1 0` on `EuclideanHalfSpace 1`. -/
lemma contMDiff_halfCoord : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.1 0) := fun t ↦ by
  rw [contMDiffAt_iff]; refine ⟨continuous_halfCoord.continuousAt, ?_⟩
  refine ((contDiff_apply ℝ ℝ 0).comp PiLp.contDiff_ofLp).contDiffWithinAt.congr (fun v hv ↦ ?_)
    (by change max (t.1 0) 0 = t.1 0; exact max_eq_left t.2)
  obtain ⟨⟨a, ha⟩, rfl⟩ := hv; exact max_eq_left ha

/-- Smoothness of `x ↦ mkHalfClamped (g x)` on a set where `g ≥ 0`. -/
lemma contMDiffOn_mkHalfClamped {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : X → ℝ} {s : Set X} (hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g s) (hnn : ∀ x ∈ s, 0 ≤ g x) :
    ContMDiffOn I (𝓡∂ 1) ∞ (fun x ↦ mkHalfClamped (g x)) s := fun x hx ↦ by
  rw [contMDiffWithinAt_iff]
  refine ⟨continuous_mkHalfClamped.continuousAt.comp_continuousWithinAt (hg x hx).continuousWithinAt, ?_⟩
  have hcd : ContDiffWithinAt ℝ ∞ (fun v : E ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ g ((extChartAt I x).symm v)))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) :=
    (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).contDiffAt.comp_contDiffWithinAt _
      (contMDiffWithinAt_iff.mp (hg x hx)).2
  refine hcd.congr (fun v hv ↦ by ext i; rw [Subsingleton.elim i 0]; exact max_eq_left (hnn _ hv.1)) ?_
  ext i; rw [Subsingleton.elim i 0]; change max (g ((extChartAt I x).symm (extChartAt I x x))) 0 = _
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]; exact max_eq_left (hnn x hx)

/-! ### 2. Collar Decay Bump and `DoubleSpace` Topology -/

section CollarDecay
variable {d : ℕ} {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]

/-- Smooth collar-decay bump function on `M`: equals `smoothDecay s` in `c.target` and `0` outside. -/
def collarDecay (c : BoundaryCollar (𝓡 d) ∞ N M) (p : M) : ℝ :=
  if hp : p ∈ c.target then smoothDecay ((c.symmVal ⟨p, hp⟩).2.1 0) else 0

lemma collarDecay_nonneg (c : BoundaryCollar (𝓡 d) ∞ N M) (p : M) : 0 ≤ collarDecay c p := by
  unfold collarDecay; split_ifs; exact smoothDecay_nonneg _; exact le_rfl

lemma collarDecay_le_one (c : BoundaryCollar (𝓡 d) ∞ N M) (p : M) : collarDecay c p ≤ 1 := by
  unfold collarDecay; split_ifs with hp; exact smoothDecay_le_one_of_nonneg (c.symmVal ⟨p, hp⟩).2.2; exact zero_le_one

lemma collarDecay_eq_one_iff (c : BoundaryCollar (𝓡 d) ∞ N M) (p : M) :
    collarDecay c p = 1 ↔ p ∈ Set.range c.bdy := by
  constructor
  · intro h1; unfold collarDecay at h1; split_ifs at h1 with hp
    · have hs0 : (c.symmVal ⟨p, hp⟩).2.1 0 = 0 := by
        by_contra hne; linarith [smoothDecay_lt_one_of_pos (lt_of_le_of_ne (c.symmVal ⟨p, hp⟩).2.2 (Ne.symm hne))]
      refine ⟨(c.symmVal ⟨p, hp⟩).1, ?_⟩
      have hsub : (⟨((c.symmVal ⟨p, hp⟩).1, 0), mem_collarDomain_zero _⟩ : collarOpen N) =
          ⟨c.symmVal ⟨p, hp⟩, c.symmVal_mem_collar ⟨p, hp⟩⟩ :=
        Subtype.ext (Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; exact hs0.symm))
      change c.val ⟨((c.symmVal ⟨p, hp⟩).1, 0), _⟩ = p; rw [hsub]; exact c.val_symmVal ⟨p, hp⟩
    · norm_num at h1
  · rintro ⟨x, rfl⟩; unfold collarDecay; rw [dif_pos (c.bdy_mem_target x), c.symmVal_bdy x]; exact smoothDecay_zero

/-- The open subset of `M` where the collar coordinate is `> 1/2` (or outside `c.target`). -/
def collarFarOpen [CompactSpace N] [T2Space M] (c : BoundaryCollar (𝓡 d) ∞ N M) : Opens M :=
  ⟨(c.val '' {q : collarOpen N | q.1.2.1 0 ≤ 1 / 2})ᶜ, by
    have hK : IsCompact ({q : collarOpen N | q.1.2.1 0 ≤ 1 / 2} : Set (collarOpen N)) := by
      let φ : N × Icc (0 : ℝ) (1 / 2) → collarOpen N := fun ⟨x, t⟩ ↦ ⟨(x, mkHalf t.1 t.2.1), by change t.1 < 1; linarith [t.2.2]⟩
      have hcont : Continuous φ := Continuous.subtype_mk (continuous_fst.prodMk
        ((continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd)).congr fun ⟨_, t⟩ ↦ mkHalfClamped_eq_mkHalf t.2.1)) _
      have himg : Set.range φ = {q : collarOpen N | q.1.2.1 0 ≤ 1 / 2} := by
        ext ⟨⟨x, t⟩, _⟩; constructor
        · rintro ⟨⟨_, t'⟩, h⟩; cases Subtype.ext_iff.mp h; exact t'.2.2
        · intro hle; refine ⟨(x, ⟨t.1 0, t.2, hle⟩), Subtype.ext (Prod.ext rfl ?_)⟩; ext i; rw [Subsingleton.elim i 0]; rfl
      rw [← himg]; exact isCompact_range hcont
    exact (hK.image c.toDiffeomorph.continuous.subtype_val).isClosed.isOpen_compl⟩

lemma collarDecay_eq_zero_of_mem_farOpen [CompactSpace N] [T2Space M] (c : BoundaryCollar (𝓡 d) ∞ N M)
    {p : M} (hp : p ∈ collarFarOpen c) : collarDecay c p = 0 := by
  unfold collarDecay; split_ifs with hmem
  · exact smoothDecay_eq_zero_of_ge (le_of_not_ge fun hle ↦ hp ⟨⟨c.symmVal ⟨p, hmem⟩, c.symmVal_mem_collar ⟨p, hmem⟩⟩, hle, c.val_symmVal ⟨p, hmem⟩⟩)
  · rfl

lemma contMDiff_collarDecay [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] (c : BoundaryCollar (𝓡 d) ∞ N M) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (collarDecay c) := fun p ↦ by
  by_cases hp : p ∈ c.target
  · have hcm : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun q : c.targetOpen ↦ smoothDecay ((c.symmVal q).2.1 0)) :=
      contDiff_smoothDecay.contMDiff.comp (contMDiff_halfCoord.comp (contMDiff_snd.comp (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff)))
    exact (contMDiffAt_subtype_iff (U := c.targetOpen) (f := collarDecay c) (x := ⟨p, hp⟩)).mp
      (hcm.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ dif_pos q.2))
  · have hfar : p ∈ collarFarOpen c := fun ⟨q, _, hq⟩ ↦ hp (hq ▸ c.val_mem_target q)
    exact (contMDiffAt_subtype_iff (U := collarFarOpen c) (f := collarDecay c) (x := ⟨p, hfar⟩)).mp
      (contMDiff_const.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ collarDecay_eq_zero_of_mem_farOpen c q.2))

/-- Underlying closed subset of `M × ℝ` for the smooth rounded double slab. -/
def doubleSet (c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M) : Set (M × ℝ) :=
  {z | z.2 ∈ Icc (-doubleL) doubleL ∧
    smoothRise (z.2 / doubleL) + collarDecay c₁ z.1 ≤ 1 ∧
    smoothRise (-z.2 / doubleL) + collarDecay c₂ z.1 ≤ 1}

/-- The compact Hausdorff smooth rounded slab bounding `(M, c₁) ∪_N (M, c₂)`. -/
@[ext] structure DoubleSpace (c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M)
    (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) where
  val : M × ℝ
  prop : val ∈ doubleSet c₁ c₂

end CollarDecay

/-! ### 3. Factored 2D Corner Charts and Chart Families on `DoubleSpace` -/

/-- Factored 2D smooth corner-chart specification used for both `cornerChartA` and `cornerChartB`. -/
structure Corner2DChart where
  src : Set (ℝ × ℝ)
  tgt : Set (ℝ × ℝ)
  toA : ℝ → ℝ → ℝ
  invS : ℝ → ℝ → ℝ
  invU : ℝ → ℝ → ℝ
  hsrc_open : IsOpen src
  htgt_open : IsOpen tgt
  htoA_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ toA p.1 p.2) src
  hinvS_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invS p.1 p.2) tgt
  hinvU_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invU p.1 p.2) tgt
  hmap_src : ∀ {s u}, 0 ≤ s → s < 1 → 0 < u → u ≤ doubleL → smoothRise (u / doubleL) + smoothDecay s ≤ 1 →
    (s, u) ∈ src → (toA s u, 1 - smoothRise (u / doubleL) - smoothDecay s) ∈ tgt
  hmap_tgt : ∀ {a r}, 0 ≤ r → (a, r) ∈ tgt →
    0 ≤ invS a r ∧ invS a r < 1 ∧ 0 < invU a r ∧ invU a r ≤ doubleL ∧
    smoothRise (invU a r / doubleL) + smoothDecay (invS a r) = 1 - r ∧ (invS a r, invU a r) ∈ src
  hleft : ∀ {s u}, 0 ≤ s → s < 1 → 0 < u → u ≤ doubleL → smoothRise (u / doubleL) + smoothDecay s ≤ 1 →
    (s, u) ∈ src → invS (toA s u) (1 - smoothRise (u / doubleL) - smoothDecay s) = s ∧
      invU (toA s u) (1 - smoothRise (u / doubleL) - smoothDecay s) = u
  hright : ∀ {a r}, 0 ≤ r → (a, r) ∈ tgt → toA (invS a r) (invU a r) = a

/-- Corner chart parametrized by `u` on `s < 1/2, 0 < u < doubleL`. -/
def cornerChartA : Corner2DChart where
  src := {p | p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < doubleL}
  tgt := {p | 0 < p.1 ∧ p.1 < doubleL ∧ 1 - smoothRise (p.1 / doubleL) - p.2 ∈ Ioo 0 (Real.exp 1)}
  toA _ u := u; invS a r := smoothDecayInv (1 - smoothRise (a / doubleL) - r); invU a _ := a
  hsrc_open := (isOpen_Iio.preimage continuous_fst).inter ((isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd))
  htgt_open := (isOpen_Ioi.preimage continuous_fst).inter ((isOpen_Iio.preimage continuous_fst).inter
    (isOpen_Ioo.preimage ((continuous_const.sub (contDiff_smoothRise.continuous.comp (continuous_fst.div_const _))).sub continuous_snd)))
  htoA_cd := contDiff_snd.contDiffOn; hinvU_cd := contDiff_fst.contDiffOn
  hinvS_cd := fun p hp ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - smoothRise (q.1 / doubleL) - q.2) p :=
      (contDiffAt_const.sub (contDiff_smoothRise.contDiffAt.comp p (contDiffAt_fst.div_const _))).sub contDiffAt_snd
    exact ((contDiffOn_smoothDecayInv.contDiffAt (isOpen_Ioo.mem_nhds hp.2.2)).comp p h1).contDiffWithinAt
  hmap_src := fun {s u} _ _ _ _ _ h ↦ ⟨h.2.1, h.2.2, by
    change 1 - smoothRise (u / doubleL) - (1 - smoothRise (u / doubleL) - smoothDecay s) ∈ Ioo 0 (Real.exp 1)
    rw [show 1 - smoothRise (u / doubleL) - (1 - smoothRise (u / doubleL) - smoothDecay s) = smoothDecay s by ring]
    exact ⟨smoothDecay_pos_of_lt h.1, smoothDecay_lt_exp_one s⟩⟩
  hmap_tgt := fun {a r} hr h ↦ by
    have hlt := smoothDecayInv_lt_half h.2.2
    exact ⟨smoothDecayInv_nonneg_of_le_one ⟨h.2.2.1, by linarith [smoothRise_nonneg (a / doubleL)]⟩, by linarith, h.1, h.2.1.le,
      by rw [smoothDecay_smoothDecayInv h.2.2]; ring, ⟨hlt, h.1, h.2.1⟩⟩
  hleft := fun {s u} _ _ _ _ _ h ↦ ⟨by
    rw [show 1 - smoothRise (u / doubleL) - (1 - smoothRise (u / doubleL) - smoothDecay s) = smoothDecay s by ring, smoothDecayInv_smoothDecay h.1], rfl⟩
  hright := fun _ _ ↦ rfl

/-- Corner chart parametrized by `s` on `0 < s < 1, doubleL / 2 < u`. -/
def cornerChartB : Corner2DChart where
  src := {p | 0 < p.1 ∧ doubleL / 2 < p.2}
  tgt := {p | 0 < p.1 ∧ p.1 < 1 ∧ 1 - smoothDecay p.1 - p.2 ∈ Ioo 0 (Real.exp 1)}
  toA s _ := s; invS a _ := a; invU a r := doubleL * smoothRiseInv (1 - smoothDecay a - r)
  hsrc_open := (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
  htgt_open := (isOpen_Ioi.preimage continuous_fst).inter ((isOpen_Iio.preimage continuous_fst).inter
    (isOpen_Ioo.preimage ((continuous_const.sub (contDiff_smoothDecay.continuous.comp continuous_fst)).sub continuous_snd)))
  htoA_cd := contDiff_fst.contDiffOn; hinvS_cd := contDiff_fst.contDiffOn
  hinvU_cd := fun p hp ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - smoothDecay q.1 - q.2) p :=
      (contDiffAt_const.sub (contDiff_smoothDecay.contDiffAt.comp p contDiffAt_fst)).sub contDiffAt_snd
    exact (contDiffAt_const.mul ((contDiffOn_smoothRiseInv.contDiffAt (isOpen_Ioo.mem_nhds hp.2.2)).comp p h1)).contDiffWithinAt
  hmap_src := fun {s u} _ hs1 _ _ _ h ↦ ⟨h.1, hs1, by
    change 1 - smoothDecay s - (1 - smoothRise (u / doubleL) - smoothDecay s) ∈ Ioo 0 (Real.exp 1)
    rw [show 1 - smoothDecay s - (1 - smoothRise (u / doubleL) - smoothDecay s) = smoothRise (u / doubleL) by ring]
    exact ⟨smoothRise_pos_of_gt ((lt_div_iff₀ doubleL_pos).mpr (by linarith [h.2])), smoothDecay_lt_exp_one _⟩⟩
  hmap_tgt := fun {a r} hr h ↦ by
    have hgt := smoothRiseInv_gt_half h.2.2
    have hle := smoothRiseInv_le_one_of_le_one ⟨h.2.2.1, by linarith [smoothDecay_nonneg a]⟩
    exact ⟨h.1.le, h.2.1, mul_pos doubleL_pos (by linarith), by nlinarith [doubleL_pos],
      by rw [mul_div_cancel_left₀ _ doubleL_pos.ne', smoothRise_smoothRiseInv h.2.2]; ring, ⟨h.1, by nlinarith [doubleL_pos]⟩⟩
  hleft := fun {s u} _ _ _ _ _ h ↦ ⟨rfl, by
    rw [show 1 - smoothDecay s - (1 - smoothRise (u / doubleL) - smoothDecay s) = smoothRise (u / doubleL) by ring,
      smoothRiseInv_smoothRise ((lt_div_iff₀ doubleL_pos).mpr (by linarith [h.2])), mul_div_cancel₀ _ doubleL_pos.ne']⟩
  hright := fun _ _ ↦ rfl

namespace DoubleSpace

abbrev ModelH (d : ℕ) := ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)
abbrev ModelM (d : ℕ) := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)

lemma contMDiff_modelProd_fst {E₁ H₁ E₂ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) :
    ContMDiff (I₁.prod I₂) I₁ ∞ (fun p : ModelProd H₁ H₂ ↦ p.1) := fun x ↦ by
  rw [contMDiffAt_iff]; refine ⟨continuous_fst.continuousAt, ?_⟩
  exact (contDiff_fst : ContDiff ℝ ∞ fun p : E₁ × E₂ ↦ p.1).contDiffWithinAt.congr
    (fun _ hp ↦ by obtain ⟨⟨a, b⟩, rfl⟩ := hp; exact congrArg I₁ (I₁.left_inv a)) (congrArg I₁ (I₁.left_inv x.1))

lemma contMDiff_modelProd_snd {E₁ H₁ E₂ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) :
    ContMDiff (I₁.prod I₂) I₂ ∞ (fun p : ModelProd H₁ H₂ ↦ p.2) := fun x ↦ by
  rw [contMDiffAt_iff]; refine ⟨continuous_snd.continuousAt, ?_⟩
  exact (contDiff_snd : ContDiff ℝ ∞ fun p : E₁ × E₂ ↦ p.2).contDiffWithinAt.congr
    (fun _ hp ↦ by obtain ⟨⟨a, b⟩, rfl⟩ := hp; exact congrArg I₂ (I₂.left_inv b)) (congrArg I₂ (I₂.left_inv x.2))

lemma contMDiffOn_toModelProd {E H E₁ H₁ E₂ H₂ X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace X] [ChartedSpace H X] {f : X → H₁} {g : X → H₂} {s : Set X}
    (hf : ContMDiffOn I I₁ ∞ f s) (hg : ContMDiffOn I I₂ ∞ g s) :
    @ContMDiffOn ℝ _ E _ _ H _ I X _ _ (E₁ × E₂) _ _ (ModelProd H₁ H₂) _ (I₁.prod I₂) (ModelProd H₁ H₂) _
      (chartedSpaceSelf (ModelProd H₁ H₂)) ∞ (fun x ↦ ((f x, g x) : ModelProd H₁ H₂)) s := fun x hx ↦
  (@contMDiffWithinAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartedSpaceSelf (ModelProd H₁ H₂)) _ _ _ _).mpr
    ⟨(contMDiffWithinAt_iff.mp (hf x hx)).1.prodMk (contMDiffWithinAt_iff.mp (hg x hx)).1,
      (contMDiffWithinAt_iff.mp (hf x hx)).2.prodMk (contMDiffWithinAt_iff.mp (hg x hx)).2⟩

variable {d : ℕ} {N M : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
  {c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M}
  {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}
  {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}

instance : TopologicalSpace (DoubleSpace c₁ c₂ h₁ h₂) := TopologicalSpace.induced DoubleSpace.val inferInstance

/-- Homeomorphism identifying `DoubleSpace` with the subtype `doubleSet c₁ c₂ ⊆ M × ℝ`. -/
def toSubtype : DoubleSpace c₁ c₂ h₁ h₂ ≃ₜ doubleSet c₁ c₂ where
  toFun w := ⟨w.val, w.prop⟩; invFun z := ⟨z.1, z.2⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _; continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

instance : T2Space (DoubleSpace c₁ c₂ h₁ h₂) := toSubtype.symm.t2Space

instance [CompactSpace M] : CompactSpace (DoubleSpace c₁ c₂ h₁ h₂) := by
  have hcl : IsClosed (doubleSet c₁ c₂) := (isClosed_Icc.preimage continuous_snd).inter <|
    (isClosed_le ((contDiff_smoothRise.continuous.comp (continuous_snd.div_const _)).add ((contMDiff_collarDecay c₁).continuous.comp continuous_fst)) continuous_const).inter
    (isClosed_le ((contDiff_smoothRise.continuous.comp (continuous_snd.neg.div_const _)).add ((contMDiff_collarDecay c₂).continuous.comp continuous_fst)) continuous_const)
  have : CompactSpace (doubleSet c₁ c₂) :=
    isCompact_iff_compactSpace.mp ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset hcl fun _ hz ↦ ⟨trivial, hz.1⟩)
  exact toSubtype.symm.compactSpace

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma continuous_val : Continuous (DoubleSpace.val (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂)) := continuous_induced_dom

/-- Bundles the top (`σ = 1, c = c₁`) or bottom (`σ = -1, c = c₂`) half of the slab. -/
structure SideSpec (c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M) where
  σ : ℝ
  c : BoundaryCollar (𝓡 d) ∞ N M
  hσ : (σ = 1 ∧ c = c₁) ∨ (σ = -1 ∧ c = c₂)

def SideSpec.top : SideSpec c₁ c₂ := ⟨1, c₁, Or.inl ⟨rfl, rfl⟩⟩
def SideSpec.bot : SideSpec c₁ c₂ := ⟨-1, c₂, Or.inr ⟨rfl, rfl⟩⟩
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma SideSpec.sq (S : SideSpec c₁ c₂) : S.σ * S.σ = 1 := by rcases S with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> ring
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma SideSpec.prop_le (S : SideSpec c₁ c₂) (w : DoubleSpace c₁ c₂ h₁ h₂) : S.σ * w.val.2 ≤ doubleL := by
  rcases S with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> linarith [w.prop.1.1, w.prop.1.2]
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma SideSpec.prop_ineq (S : SideSpec c₁ c₂) (w : DoubleSpace c₁ c₂ h₁ h₂) :
    smoothRise (S.σ * w.val.2 / doubleL) + collarDecay S.c w.val.1 ≤ 1 := by
  rcases S with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; simpa using w.prop.2.1; simpa using w.prop.2.2
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma SideSpec.bdy_eq (S : SideSpec c₁ c₂) (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) : Set.range S.c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M := by
  rcases S with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩; exact h₁; exact h₂
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma SideSpec.mem_doubleSet {S : SideSpec c₁ c₂} {p : M} {u : ℝ} (hpos : 0 < S.σ * u) (hle : S.σ * u ≤ doubleL)
    (hineq : smoothRise (S.σ * u / doubleL) + collarDecay S.c p ≤ 1) : (p, u) ∈ doubleSet c₁ c₂ := by
  rcases S with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp only [one_mul] at hpos hle hineq
    exact ⟨⟨by linarith [doubleL_pos], hle⟩, hineq, by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [doubleL_pos])), zero_add]; exact collarDecay_le_one c₂ p⟩
  · simp only [neg_mul, one_mul] at hpos hle hineq
    exact ⟨⟨by linarith, by linarith [doubleL_pos]⟩, by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [doubleL_pos])), zero_add]; exact collarDecay_le_one c₁ p, hineq⟩

/-- Chart family 1 (covers both middle strip and strict interior): any open `U ⊆ doubleSet`. -/
def chartOfOpen (w₀ : DoubleSpace c₁ c₂ h₁ h₂) (e : OpenPartialHomeomorph M (ModelM d))
    (U : Opens (M × ℝ)) (hU : U.carrier ⊆ doubleSet c₁ c₂) :
    OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d) where
  toFun w := (snocE (e w.val.1).1 w.val.2, (e w.val.1).2)
  invFun q := if h : (initE q.1, q.2) ∈ e.target ∧ (e.symm (initE q.1, q.2), q.1 (Fin.last d)) ∈ U then
    ⟨(e.symm (initE q.1, q.2), q.1 (Fin.last d)), hU h.2⟩ else w₀
  source := {w | w.val.1 ∈ e.source ∧ w.val ∈ U}
  target := {q | (initE q.1, q.2) ∈ e.target ∧ (e.symm (initE q.1, q.2), q.1 (Fin.last d)) ∈ U}
  map_source' w hw := by
    have heta : ((initE (snocE (e w.val.1).1 w.val.2), (e w.val.1).2) : ModelM d) = e w.val.1 := by rw [initE_snocE]; exact Prod.mk.eta
    exact ⟨by rw [heta]; exact e.map_source hw.1,
      by change (e.symm (initE _, _), (snocE _ _) _) ∈ U; rw [heta, snocE_last, e.left_inv hw.1]; exact hw.2⟩
  map_target' q hq := by
    have hq' : (initE q.1, q.2) ∈ e.target ∧ (e.symm (initE q.1, q.2), q.1 (Fin.last d)) ∈ U := hq
    dsimp only; rw [dif_pos hq']; exact ⟨e.map_target hq'.1, hq'.2⟩
  left_inv' w hw := by
    have heta : ((initE (snocE (e w.val.1).1 w.val.2), (e w.val.1).2) : ModelM d) = e w.val.1 := by rw [initE_snocE]; exact Prod.mk.eta
    have hq : (initE (snocE (e w.val.1).1 w.val.2), (e w.val.1).2) ∈ e.target ∧
        (e.symm (initE (snocE (e w.val.1).1 w.val.2), (e w.val.1).2), (snocE (e w.val.1).1 w.val.2) (Fin.last d)) ∈ U :=
      ⟨by rw [heta]; exact e.map_source hw.1, by rw [heta, snocE_last, e.left_inv hw.1]; exact hw.2⟩
    dsimp only; rw [dif_pos hq]; apply DoubleSpace.ext; dsimp only
    exact Prod.ext (by rw [heta, e.left_inv hw.1]) (snocE_last _ _)
  right_inv' q hq := by
    rcases q with ⟨q1, q2⟩
    have hq' : (initE q1, q2) ∈ e.target ∧ (e.symm (initE q1, q2), q1 (Fin.last d)) ∈ U := hq
    dsimp only; rw [dif_pos hq']; dsimp only; have h1 := e.right_inv hq'.1
    exact Prod.ext (by rw [h1, snocE_initE_last]) (by rw [h1])
  open_source := (e.open_source.preimage (continuous_fst.comp continuous_val)).inter (U.isOpen.preimage continuous_val)
  open_target := ((e.continuousOn_invFun.comp ((contDiff_initE.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ h ↦ h).prodMk
    (contDiff_lastE.continuous.comp continuous_fst).continuousOn).isOpen_inter_preimage
      (e.open_target.preimage ((contDiff_initE.continuous.comp continuous_fst).prodMk continuous_snd)) U.isOpen
  continuousOn_toFun :=
    have hec : ContinuousOn (fun w : DoubleSpace c₁ c₂ h₁ h₂ ↦ e w.val.1) {w | w.val.1 ∈ e.source ∧ w.val ∈ U} :=
      e.continuousOn_toFun.comp (continuous_fst.comp continuous_val).continuousOn fun _ h ↦ h.1
    (contDiff_snocE.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hec).prodMk (continuous_snd.comp continuous_val).continuousOn)).prodMk
      (continuous_snd.comp_continuousOn hec)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    have hcont : ContinuousOn (fun q : ModelH d ↦ (e.symm (initE q.1, q.2), q.1 (Fin.last d)))
        {q | (initE q.1, q.2) ∈ e.target ∧ (e.symm (initE q.1, q.2), q.1 (Fin.last d)) ∈ U} :=
      (e.continuousOn_invFun.comp ((contDiff_initE.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ h ↦ h.1).prodMk
        (contDiff_lastE.continuous.comp continuous_fst).continuousOn
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun ⟨q, hq⟩ ↦ by
      have hq' : (initE q.1, q.2) ∈ e.target ∧ (e.symm (initE q.1, q.2), q.1 (Fin.last d)) ∈ U := hq
      dsimp only [Function.comp_apply, Set.domRestrict_apply]; rw [dif_pos hq']

/-- Chart family 2: top/bottom flat region `S.σ * u > L / 2` and `p ∈ collarFarOpen S.c`. -/
def chartSideFlat (w₀ : DoubleSpace c₁ c₂ h₁ h₂) (S : SideSpec c₁ c₂) (e : OpenPartialHomeomorph M (ModelM d)) :
    OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d) where
  toFun w := (snocE (e w.val.1).1 ((e w.val.1).2.1 0), mkHalfClamped (doubleL - S.σ * w.val.2))
  invFun q := if h : 0 < q.1 (Fin.last d) ∧ (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ e.target ∧
      e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2 then
    ⟨(e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))), S.σ * (doubleL - q.2.1 0)), by
      have hsu : S.σ * (S.σ * (doubleL - q.2.1 0)) = doubleL - q.2.1 0 := by rw [← mul_assoc, S.sq, one_mul]
      refine S.mem_doubleSet (by rw [hsu]; linarith [h.2.2.2, doubleL_pos]) (by rw [hsu]; linarith [q.2.2]) ?_
      rw [hsu, collarDecay_eq_zero_of_mem_farOpen S.c h.2.2.1, add_zero]
      exact smoothRise_le_one_of_le ((div_le_one doubleL_pos).mpr (by linarith [q.2.2]))⟩ else w₀
  source := {w | w.val.1 ∈ e.source ∧ 0 < (e w.val.1).2.1 0 ∧ w.val.1 ∈ collarFarOpen S.c ∧ doubleL / 2 < S.σ * w.val.2}
  target := {q | 0 < q.1 (Fin.last d) ∧ (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ e.target ∧
    e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2}
  map_source' w hw := by
    have hmk : ((initE (snocE (e w.val.1).1 ((e w.val.1).2.1 0)), mkHalfClamped ((snocE (e w.val.1).1 ((e w.val.1).2.1 0)) (Fin.last d))) : ModelM d) = e w.val.1 :=
      Prod.ext (initE_snocE _ _) (by rw [snocE_last, mkHalfClamped_of_nonneg])
    exact ⟨by simpa only [snocE_last] using hw.2.1, by rw [hmk]; exact e.map_source hw.1,
      by rw [hmk, e.left_inv hw.1]; exact hw.2.2.1,
      by change (mkHalfClamped _).1 0 < _; rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (S.prop_le w))]; linarith [hw.2.2.2]⟩
  map_target' q hq := by
    have hq' : 0 < q.1 (Fin.last d) ∧ (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ e.target ∧
        e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2 := hq
    dsimp only; rw [dif_pos hq']; have h1 := e.right_inv hq'.2.1
    exact ⟨e.map_target hq'.2.1, by rw [congrArg Prod.snd h1, mkHalfClamped_val_zero, max_eq_left hq'.1.le]; exact hq'.1,
      hq'.2.2.1, by rw [← mul_assoc, S.sq, one_mul]; linarith [hq'.2.2.2]⟩
  left_inv' w hw := by
    have hmk : ((initE (snocE (e w.val.1).1 ((e w.val.1).2.1 0)), mkHalfClamped ((snocE (e w.val.1).1 ((e w.val.1).2.1 0)) (Fin.last d))) : ModelM d) = e w.val.1 :=
      Prod.ext (initE_snocE _ _) (by rw [snocE_last, mkHalfClamped_of_nonneg])
    have hq : 0 < (snocE (e w.val.1).1 ((e w.val.1).2.1 0)) (Fin.last d) ∧
        (initE (snocE (e w.val.1).1 ((e w.val.1).2.1 0)), mkHalfClamped ((snocE (e w.val.1).1 ((e w.val.1).2.1 0)) (Fin.last d))) ∈ e.target ∧
        e.symm (initE (snocE (e w.val.1).1 ((e w.val.1).2.1 0)), mkHalfClamped ((snocE (e w.val.1).1 ((e w.val.1).2.1 0)) (Fin.last d))) ∈ collarFarOpen S.c ∧
        (mkHalfClamped (doubleL - S.σ * w.val.2)).1 0 < doubleL / 2 :=
      ⟨by simpa only [snocE_last] using hw.2.1, by rw [hmk]; exact e.map_source hw.1, by rw [hmk, e.left_inv hw.1]; exact hw.2.2.1,
        by rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (S.prop_le w))]; linarith [hw.2.2.2]⟩
    dsimp only; rw [dif_pos hq]; apply DoubleSpace.ext; dsimp only; refine Prod.ext (by rw [hmk, e.left_inv hw.1]) ?_
    rw [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (S.prop_le w)),
      show S.σ * (doubleL - (doubleL - S.σ * w.val.2)) = (S.σ * S.σ) * w.val.2 by ring, S.sq, one_mul]
  right_inv' q hq := by
    rcases q with ⟨q1, q2⟩
    have hq' : 0 < q1 (Fin.last d) ∧ (initE q1, mkHalfClamped (q1 (Fin.last d))) ∈ e.target ∧
        e.symm (initE q1, mkHalfClamped (q1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q2.1 0 < doubleL / 2 := hq
    dsimp only; rw [dif_pos hq']; dsimp only; have h1 := e.right_inv hq'.2.1
    refine Prod.ext (by rw [congrArg Prod.fst h1, congrArg Prod.snd h1, mkHalfClamped_val_zero, max_eq_left hq'.1.le, snocE_initE_last]) ?_
    rw [show doubleL - S.σ * (S.σ * (doubleL - q2.1 0)) = doubleL - (S.σ * S.σ) * (doubleL - q2.1 0) by ring, S.sq, one_mul, sub_sub_cancel, mkHalfClamped_of_nonneg]
  open_source := by
    have h1 := (e.continuousOn_toFun.comp (continuous_fst.comp (continuous_val (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂))).continuousOn fun _ h ↦ h).isOpen_inter_preimage
      (e.open_source.preimage (continuous_fst.comp continuous_val)) (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_halfCoord.comp continuous_snd))
    have hEq : {w : DoubleSpace c₁ c₂ h₁ h₂ | w.val.1 ∈ e.source ∧ 0 < (e w.val.1).2.1 0 ∧ w.val.1 ∈ collarFarOpen S.c ∧ doubleL / 2 < S.σ * w.val.2} =
        ({w | w.val.1 ∈ e.source} ∩ (fun w : DoubleSpace c₁ c₂ h₁ h₂ ↦ e w.val.1) ⁻¹' {q : ModelM d | 0 < q.2.1 0}) ∩
        ({w | w.val.1 ∈ collarFarOpen S.c} ∩ {w | doubleL / 2 < S.σ * w.val.2}) := by ext w; simp; tauto
    exact hEq ▸ h1.inter (((collarFarOpen S.c).isOpen.preimage (continuous_fst.comp continuous_val)).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_val))))
  open_target := by
    let g : ModelH d → ModelM d := fun q ↦ (initE q.1, mkHalfClamped (q.1 (Fin.last d)))
    have hg : Continuous g := (contDiff_initE.continuous.comp continuous_fst).prodMk (continuous_mkHalfClamped.comp (contDiff_lastE.continuous.comp continuous_fst))
    have hfar := (e.continuousOn_invFun.comp hg.continuousOn fun _ h ↦ h).isOpen_inter_preimage (e.open_target.preimage hg) (collarFarOpen S.c).isOpen
    have hEq : {q : ModelH d | 0 < q.1 (Fin.last d) ∧ g q ∈ e.target ∧ e.symm (g q) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2} =
        {q | 0 < q.1 (Fin.last d)} ∩ ({q | g q ∈ e.target ∧ e.symm (g q) ∈ collarFarOpen S.c} ∩ {q | q.2.1 0 < doubleL / 2}) := by ext q; simp; tauto
    exact hEq ▸ (isOpen_lt continuous_const (contDiff_lastE.continuous.comp continuous_fst)).inter (hfar.inter (isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const))
  continuousOn_toFun :=
    have hec : ContinuousOn (fun w : DoubleSpace c₁ c₂ h₁ h₂ ↦ e w.val.1) {w | w.val.1 ∈ e.source ∧ 0 < (e w.val.1).2.1 0 ∧ w.val.1 ∈ collarFarOpen S.c ∧ doubleL / 2 < S.σ * w.val.2} :=
      e.continuousOn_toFun.comp (continuous_fst.comp continuous_val).continuousOn fun _ h ↦ h.1
    (contDiff_snocE.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hec).prodMk (continuous_halfCoord.comp_continuousOn (continuous_snd.comp_continuousOn hec)))).prodMk
      (continuous_mkHalfClamped.comp (continuous_const.sub (continuous_const.mul (continuous_snd.comp continuous_val)))).continuousOn
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    have hcont : ContinuousOn (fun q : ModelH d ↦ (e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))), S.σ * (doubleL - q.2.1 0)))
        {q | 0 < q.1 (Fin.last d) ∧ (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ e.target ∧
          e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2} :=
      (e.continuousOn_invFun.comp ((contDiff_initE.continuous.comp continuous_fst).prodMk
        (continuous_mkHalfClamped.comp (contDiff_lastE.continuous.comp continuous_fst))).continuousOn fun _ h ↦ h.2.1).prodMk
        (continuous_const.mul (continuous_const.sub (continuous_halfCoord.comp continuous_snd))).continuousOn
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun ⟨q, hq⟩ ↦ by
      have hq' : 0 < q.1 (Fin.last d) ∧ (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ e.target ∧
          e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))) ∈ collarFarOpen S.c ∧ q.2.1 0 < doubleL / 2 := hq
      dsimp only [Function.comp_apply, Set.domRestrict_apply]; rw [dif_pos hq']

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma isOpen_collarPreimage (S : SideSpec c₁ c₂) (C : Corner2DChart)
    (eN : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) :
    IsOpen {z : M × ℝ | ∃ hp : z.1 ∈ S.c.target, (S.c.symmVal ⟨z.1, hp⟩).1 ∈ eN.source ∧ ((S.c.symmVal ⟨z.1, hp⟩).2.1 0, S.σ * z.2) ∈ C.src} := by
  have h1 : IsOpen {z : M × ℝ | z.1 ∈ S.c.target} := S.c.targetOpen.isOpen.preimage continuous_fst
  have hsym : Continuous (fun z : {z : M × ℝ | z.1 ∈ S.c.target} ↦ S.c.symmVal ⟨z.1.1, z.2⟩) :=
    continuous_subtype_val.comp (S.c.toDiffeomorph.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z ↦ z.2))
  let φ : {z : M × ℝ | z.1 ∈ S.c.target} → N × (ℝ × ℝ) := fun z ↦ ((S.c.symmVal ⟨z.1.1, z.2⟩).1, ((S.c.symmVal ⟨z.1.1, z.2⟩).2.1 0, S.σ * z.1.2))
  have hφ : Continuous φ := (continuous_fst.comp hsym).prodMk ((continuous_halfCoord.comp (continuous_snd.comp hsym)).prodMk (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))
  have hEq : {z : M × ℝ | ∃ hp : z.1 ∈ S.c.target, (S.c.symmVal ⟨z.1, hp⟩).1 ∈ eN.source ∧ ((S.c.symmVal ⟨z.1, hp⟩).2.1 0, S.σ * z.2) ∈ C.src} =
      Subtype.val '' (φ ⁻¹' ((Prod.fst ⁻¹' eN.source) ∩ (Prod.snd ⁻¹' C.src))) := by
    ext z; exact ⟨fun ⟨hp, hN, hsrc⟩ ↦ ⟨⟨z, hp⟩, ⟨hN, hsrc⟩, rfl⟩, fun ⟨⟨_, hp⟩, ⟨hN, hsrc⟩, hz⟩ ↦ hz ▸ ⟨hp, hN, hsrc⟩⟩
  exact hEq ▸ h1.isOpenMap_subtype_val _ (((eN.open_source.preimage continuous_fst).inter (C.hsrc_open.preimage continuous_snd)).preimage hφ)

/-- Chart family 3: top/bottom rounded corner charts from `Corner2DChart` (`cornerChartA`/`cornerChartB`). -/
def chartSideCollar (w₀ : DoubleSpace c₁ c₂ h₁ h₂) (S : SideSpec c₁ c₂) (C : Corner2DChart)
    (eN : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) :
    OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d) where
  toFun w := if hp : w.val.1 ∈ S.c.target then
    (snocE (eN (S.c.symmVal ⟨w.val.1, hp⟩).1) (C.toA ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0) (S.σ * w.val.2)),
      mkHalfClamped (1 - smoothRise (S.σ * w.val.2 / doubleL) - smoothDecay ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0))) else (0, 0)
  invFun q := if h : initE q.1 ∈ eN.target ∧ (q.1 (Fin.last d), q.2.1 0) ∈ C.tgt then
      ⟨(S.c.val ⟨(eN.symm (initE q.1), mkHalf (C.invS (q.1 (Fin.last d)) (q.2.1 0)) (C.hmap_tgt q.2.2 h.2).1), (C.hmap_tgt q.2.2 h.2).2.1⟩,
        S.σ * C.invU (q.1 (Fin.last d)) (q.2.1 0)), by
        have hm := C.hmap_tgt q.2.2 h.2
        have hsu : S.σ * (S.σ * C.invU (q.1 (Fin.last d)) (q.2.1 0)) = C.invU (q.1 (Fin.last d)) (q.2.1 0) := by rw [← mul_assoc, S.sq, one_mul]
        refine S.mem_doubleSet (by rw [hsu]; exact hm.2.2.1) (by rw [hsu]; exact hm.2.2.2.1) ?_
        have hcd : collarDecay S.c (S.c.val ⟨(eN.symm (initE q.1), mkHalf (C.invS (q.1 (Fin.last d)) (q.2.1 0)) hm.1), hm.2.1⟩) =
            smoothDecay (C.invS (q.1 (Fin.last d)) (q.2.1 0)) := by unfold collarDecay; rw [dif_pos (S.c.val_mem_target _), S.c.symmVal_val]; rfl
        rw [hsu, hcd, hm.2.2.2.2.1]; linarith [q.2.2]⟩ else w₀
  source := {w | ∃ hp : w.val.1 ∈ S.c.target, (S.c.symmVal ⟨w.val.1, hp⟩).1 ∈ eN.source ∧ 0 < S.σ * w.val.2 ∧ ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0, S.σ * w.val.2) ∈ C.src}
  target := {q | initE q.1 ∈ eN.target ∧ (q.1 (Fin.last d), q.2.1 0) ∈ C.tgt}
  map_source' w hw := by
    rcases hw with ⟨hp, hN, hu0, hsrc⟩; dsimp only; rw [dif_pos hp]; have hi := S.prop_ineq w; unfold collarDecay at hi; rw [dif_pos hp] at hi
    exact ⟨by change initE (snocE _ _) ∈ eN.target; rw [initE_snocE]; exact eN.map_source hN,
      by change ((snocE _ _) _, (mkHalfClamped _).1 0) ∈ C.tgt; rw [snocE_last, mkHalfClamped_val_zero, max_eq_left (by linarith)]
         exact C.hmap_src (S.c.symmVal ⟨w.val.1, hp⟩).2.2 (S.c.symmVal_mem_collar ⟨w.val.1, hp⟩) hu0 (S.prop_le w) hi hsrc⟩
  map_target' q hq := by
    have hq' : initE q.1 ∈ eN.target ∧ (q.1 (Fin.last d), q.2.1 0) ∈ C.tgt := hq
    dsimp only; rw [dif_pos hq']; have hm := C.hmap_tgt q.2.2 hq'.2
    refine ⟨S.c.val_mem_target _, ?_⟩; rw [S.c.symmVal_val, ← mul_assoc, S.sq, one_mul]; exact ⟨eN.map_target hq'.1, hm.2.2.1, hm.2.2.2.2.2⟩
  left_inv' w hw := by
    rcases hw with ⟨hp, hN, hu0, hsrc⟩; have hi := S.prop_ineq w; unfold collarDecay at hi; rw [dif_pos hp] at hi
    have hnn : 0 ≤ 1 - smoothRise (S.σ * w.val.2 / doubleL) - smoothDecay ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0) := by linarith
    have hq : initE (snocE (eN (S.c.symmVal ⟨w.val.1, hp⟩).1) (C.toA ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0) (S.σ * w.val.2))) ∈ eN.target ∧
        ((snocE (eN (S.c.symmVal ⟨w.val.1, hp⟩).1) (C.toA ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0) (S.σ * w.val.2))) (Fin.last d),
          (mkHalfClamped (1 - smoothRise (S.σ * w.val.2 / doubleL) - smoothDecay ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0))).1 0) ∈ C.tgt := by
      simp only [initE_snocE, snocE_last, mkHalfClamped_val_zero, max_eq_left hnn]
      exact ⟨eN.map_source hN, C.hmap_src (S.c.symmVal ⟨w.val.1, hp⟩).2.2 (S.c.symmVal_mem_collar ⟨w.val.1, hp⟩) hu0 (S.prop_le w) hi hsrc⟩
    have hl := C.hleft (S.c.symmVal ⟨w.val.1, hp⟩).2.2 (S.c.symmVal_mem_collar ⟨w.val.1, hp⟩) hu0 (S.prop_le w) hi hsrc
    dsimp only; rw [dif_pos hp, dif_pos hq]; apply DoubleSpace.ext; dsimp only
    refine Prod.ext ?_ (by simp only [snocE_last, mkHalfClamped_val_zero, max_eq_left hnn, hl.2, ← mul_assoc, S.sq, one_mul])
    refine (congrArg S.c.val (Subtype.ext (Prod.ext (by dsimp only; rw [initE_snocE, eN.left_inv hN]) ?_))).trans (S.c.val_symmVal ⟨w.val.1, hp⟩)
    ext i; rw [Subsingleton.elim i 0]; simp only [snocE_last, mkHalf_val_zero, mkHalfClamped_val_zero, max_eq_left hnn, hl.1]
  right_inv' q hq := by
    rcases q with ⟨q1, q2⟩; have hq' : initE q1 ∈ eN.target ∧ (q1 (Fin.last d), q2.1 0) ∈ C.tgt := hq
    have hm := C.hmap_tgt q2.2 hq'.2; have hr := C.hright q2.2 hq'.2
    have hsu : S.σ * (S.σ * C.invU (q1 (Fin.last d)) (q2.1 0)) = C.invU (q1 (Fin.last d)) (q2.1 0) := by rw [← mul_assoc, S.sq, one_mul]
    dsimp only; rw [dif_pos hq', dif_pos (S.c.val_mem_target _), S.c.symmVal_val, eN.right_inv hq'.1, hsu, mkHalf_val_zero, hr, snocE_initE_last]
    exact Prod.ext rfl (by change mkHalfClamped _ = q2; rw [show 1 - smoothRise (C.invU _ _ / doubleL) - smoothDecay (C.invS _ _) = q2.1 0 by linarith [hm.2.2.2.2.1], mkHalfClamped_of_nonneg])
  open_source := by
    have hEq : {w : DoubleSpace c₁ c₂ h₁ h₂ | ∃ hp : w.val.1 ∈ S.c.target, (S.c.symmVal ⟨w.val.1, hp⟩).1 ∈ eN.source ∧ 0 < S.σ * w.val.2 ∧ ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0, S.σ * w.val.2) ∈ C.src} =
        DoubleSpace.val ⁻¹' {z : M × ℝ | ∃ hp : z.1 ∈ S.c.target, (S.c.symmVal ⟨z.1, hp⟩).1 ∈ eN.source ∧ ((S.c.symmVal ⟨z.1, hp⟩).2.1 0, S.σ * z.2) ∈ C.src} ∩ {w | 0 < S.σ * w.val.2} := by
      ext w; exact ⟨fun ⟨hp, hN, hu0, hsrc⟩ ↦ ⟨⟨hp, hN, hsrc⟩, hu0⟩, fun ⟨⟨hp, hN, hsrc⟩, hu0⟩ ↦ ⟨hp, hN, hu0, hsrc⟩⟩
    exact hEq ▸ ((isOpen_collarPreimage S C eN).preimage continuous_val).inter (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_val)))
  open_target := (eN.open_target.preimage (contDiff_initE.continuous.comp continuous_fst)).inter
    (C.htgt_open.preimage ((contDiff_lastE.continuous.comp continuous_fst).prodMk (continuous_halfCoord.comp continuous_snd)))
  continuousOn_toFun := by
    let Src : Set (DoubleSpace c₁ c₂ h₁ h₂) := {w | ∃ hp : w.val.1 ∈ S.c.target, (S.c.symmVal ⟨w.val.1, hp⟩).1 ∈ eN.source ∧ 0 < S.σ * w.val.2 ∧ ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0, S.σ * w.val.2) ∈ C.src}
    change ContinuousOn _ Src; refine continuousOn_iff_continuous_domRestrict.mpr ?_
    let fN : Src → N × EuclideanHalfSpace 1 := fun w ↦ S.c.symmVal ⟨w.1.val.1, w.2.1⟩
    have hfN : Continuous fN := continuous_subtype_val.comp (S.c.toDiffeomorph.symm.continuous.comp ((continuous_fst.comp (continuous_val.comp continuous_subtype_val)).subtype_mk fun w ↦ w.2.1))
    have h1 := eN.continuousOn_toFun.comp_continuous (continuous_fst.comp hfN) fun w ↦ w.2.2.1
    have h2 := C.htoA_cd.continuousOn.comp_continuous ((continuous_halfCoord.comp (continuous_snd.comp hfN)).prodMk
      (continuous_const.mul (continuous_snd.comp (continuous_val.comp continuous_subtype_val)))) fun w ↦ w.2.2.2.2
    have h3 : Continuous (fun w : Src ↦ 1 - smoothRise (S.σ * w.1.val.2 / doubleL) - smoothDecay ((fN w).2.1 0)) :=
      ((continuous_const (y := (1 : ℝ))).sub (contDiff_smoothRise.continuous.comp (((continuous_const (y := S.σ)).mul (continuous_snd.comp (continuous_val.comp continuous_subtype_val))).div_const doubleL))).sub
        (contDiff_smoothDecay.continuous.comp (continuous_halfCoord.comp (continuous_snd.comp hfN)))
    refine ((contDiff_snocE.continuous.comp (h1.prodMk h2)).prodMk (continuous_mkHalfClamped.comp h3)).congr fun ⟨w, hw⟩ ↦ by
      dsimp only [Function.comp_apply, Set.domRestrict_apply, fN]; rw [dif_pos hw.1]; rfl
  continuousOn_invFun := by
    let Tgt : Set (ModelH d) := {q | initE q.1 ∈ eN.target ∧ (q.1 (Fin.last d), q.2.1 0) ∈ C.tgt}
    change ContinuousOn _ Tgt; refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    let p2 : Tgt → ℝ × ℝ := fun q ↦ (q.1.1 (Fin.last d), q.1.2.1 0)
    have hp2 : Continuous p2 := (contDiff_lastE.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))
    have hcol : Continuous (fun q : Tgt ↦ (⟨(eN.symm (initE q.1.1), mkHalfClamped (C.invS (p2 q).1 (p2 q).2)), by
        have hm := C.hmap_tgt q.1.2.2 q.2.2; change max (C.invS _ _) 0 < 1; rw [max_eq_left hm.1]; exact hm.2.1⟩ : collarOpen N)) :=
      ((eN.continuousOn_invFun.comp_continuous (contDiff_initE.continuous.comp (continuous_fst.comp continuous_subtype_val)) fun q ↦ q.2.1).prodMk
        (continuous_mkHalfClamped.comp (C.hinvS_cd.continuousOn.comp_continuous hp2 fun q ↦ q.2.2))).subtype_mk _
    refine ((S.c.toDiffeomorph.continuous.subtype_val.comp hcol).prodMk ((continuous_const (y := S.σ)).mul (C.hinvU_cd.continuousOn.comp_continuous hp2 fun q ↦ q.2.2))).congr fun ⟨q, hq⟩ ↦ ?_
    have hq' : initE q.1 ∈ eN.target ∧ (q.1 (Fin.last d), q.2.1 0) ∈ C.tgt := hq
    dsimp only [Function.comp_apply, Set.domRestrict_apply]; rw [dif_pos hq']
    exact Prod.ext (congrArg S.c.val (Subtype.ext (Prod.ext rfl (mkHalfClamped_eq_mkHalf _)))) rfl

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma chartOfOpen_symm_val {w₀ : DoubleSpace c₁ c₂ h₁ h₂} {e : OpenPartialHomeomorph M (ModelM d)}
    {U : Opens (M × ℝ)} {hU : U.carrier ⊆ doubleSet c₁ c₂} {q : ModelH d}
    (hq : q ∈ (chartOfOpen w₀ e U hU).target) :
    ((chartOfOpen w₀ e U hU).symm q).val = (e.symm (initE q.1, q.2), q.1 (Fin.last d)) := by
  change DoubleSpace.val (if h : _ then _ else _) = _; rw [dif_pos (by exact hq)]

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma chartSideFlat_apply {w₀ : DoubleSpace c₁ c₂ h₁ h₂} {S : SideSpec c₁ c₂}
    {e : OpenPartialHomeomorph M (ModelM d)} (w : DoubleSpace c₁ c₂ h₁ h₂) :
    chartSideFlat w₀ S e w = (snocE (e w.val.1).1 ((e w.val.1).2.1 0), mkHalfClamped (doubleL - S.σ * w.val.2)) := rfl

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma chartSideFlat_symm_val {w₀ : DoubleSpace c₁ c₂ h₁ h₂} {S : SideSpec c₁ c₂}
    {e : OpenPartialHomeomorph M (ModelM d)} {q : ModelH d} (hq : q ∈ (chartSideFlat w₀ S e).target) :
    ((chartSideFlat w₀ S e).symm q).val = (e.symm (initE q.1, mkHalfClamped (q.1 (Fin.last d))), S.σ * (doubleL - q.2.1 0)) := by
  change DoubleSpace.val (if h : _ then _ else _) = _; rw [dif_pos (by exact hq)]

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma chartSideCollar_apply {w₀ : DoubleSpace c₁ c₂ h₁ h₂} {S : SideSpec c₁ c₂} {C : Corner2DChart}
    {eN : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))} {w : DoubleSpace c₁ c₂ h₁ h₂} (hp : w.val.1 ∈ S.c.target) :
    chartSideCollar w₀ S C eN w =
      (snocE (eN (S.c.symmVal ⟨w.val.1, hp⟩).1) (C.toA ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0) (S.σ * w.val.2)),
        mkHalfClamped (1 - smoothRise (S.σ * w.val.2 / doubleL) - smoothDecay ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0))) := by
  change (if hp : _ then _ else _) = _; rw [dif_pos hp]

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
lemma chartSideCollar_symm_val {w₀ : DoubleSpace c₁ c₂ h₁ h₂} {S : SideSpec c₁ c₂} {C : Corner2DChart}
    {eN : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))} {q : ModelH d} (hq : q ∈ (chartSideCollar w₀ S C eN).target) :
    ((chartSideCollar w₀ S C eN).symm q).val =
      (S.c.val ⟨(eN.symm (initE q.1), mkHalf (C.invS (q.1 (Fin.last d)) (q.2.1 0)) (C.hmap_tgt q.2.2 hq.2).1), (C.hmap_tgt q.2.2 hq.2).2.1⟩,
        S.σ * C.invU (q.1 (Fin.last d)) (q.2.1 0)) := by
  change DoubleSpace.val (if h : _ then _ else _) = _; rw [dif_pos (by exact hq)]

end DoubleSpace
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
