/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DoldManifolds

/-!
# Tautological Rank-2 Real Vector Bundle `DoldTautFiber m n` over `DoldManifold m n`

Constructs the rank-2 real vector bundle `DoldTautFiber m n → DoldManifold m n` obtained as the
`ℤ₂`-quotient `(S^m × γ_ℂ) / ((x, [z], v) ~ (-x, [conj z], conj v))`, embedded isometrically into
`DoldAmbient m n := EuclideanSpace ℝ (Fin (n + 1) ⊕ (Fin (m + 1) × Fin (n + 1)))` via
`doldTautVecLin m n x v = (Re v, x ⊗ Im v)`:

1. `DoldTautSubmodule`, `DoldTautFiber`, `doldTautEmbed`, `continuous_doldTautFiber_norm`.
2. Local linear trivializations `doldTautTriv m n i j` over `doldChartSource m n i j`.
3. `FiberBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)` and
   `VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)`.
-/

noncomputable section

open Metric Set Function Topology FiberBundle
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.Dold

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj

/-- Ambient Euclidean space for embedding the tautological rank-2 bundle over `P(m, n)`. -/
abbrev DoldAmbient (m n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n + 1) ⊕ (Fin (m + 1) × Fin (n + 1)))

/-- Isometric real-linear embedding `v ↦ (Re v, x ⊗ Im v)` of `ℂ^{n+1}` into `DoldAmbient m n`. -/
def doldTautVecLin (m n : ℕ) (x : SmoothSphere m) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] DoldAmbient m n where
  toFun v := WithLp.toLp 2 fun idx => match idx with
    | Sum.inl b => (v b).re
    | Sum.inr (a, b) => x.1 a * (v b).im
  map_add' _ _ := by apply PiLp.ext; rintro (b | ⟨a, b⟩) <;> simp [mul_add]
  map_smul' r v := by apply PiLp.ext; rintro (b | ⟨a, b⟩) <;> simp [Complex.real_smul]; ring
  norm_map' v := by
    change ‖WithLp.toLp 2 fun idx : Fin (n + 1) ⊕ (Fin (m + 1) × Fin (n + 1)) =>
      match idx with | Sum.inl b => (v b).re | Sum.inr (a, b) => x.1 a * (v b).im‖ = ‖v‖
    have hx : ∑ a : Fin (m + 1), ‖x.1 a‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere x); rwa [EuclideanSpace.norm_sq_eq, one_pow] at h
    have hsq : ‖WithLp.toLp 2 fun idx : Fin (n + 1) ⊕ (Fin (m + 1) × Fin (n + 1)) =>
        match idx with | Sum.inl b => (v b).re | Sum.inr (a, b) => x.1 a * (v b).im‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have h2 : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), ‖x.1 a * (v b).im‖ ^ 2 =
          ∑ b : Fin (n + 1), (v b).im ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have : ∀ a : Fin (m + 1), ‖x.1 a * (v b).im‖ ^ 2 = ‖x.1 a‖ ^ 2 * (v b).im ^ 2 := fun a => by
          rw [norm_mul, mul_pow, Real.norm_eq_abs (v b).im, sq_abs]
        simp_rw [this, ← Finset.sum_mul, hx, one_mul]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 fun idx : Fin (n + 1) ⊕ (Fin (m + 1) × Fin (n + 1)) =>
      match idx with | Sum.inl b => (v b).re | Sum.inr (a, b) => x.1 a * (v b).im)]

lemma doldTautVecLin_neg_conj (m n : ℕ) (x : SmoothSphere m) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    doldTautVecLin m n (-x) (complexVecConj (n + 1) v) = doldTautVecLin m n x v := by
  apply PiLp.ext; rintro (b | ⟨a, b⟩)
  · simp [doldTautVecLin]
  · change (-x.1 a) * (-(v b).im) = x.1 a * (v b).im; ring

lemma complexVecConj_mem_tautComplexSubmodule_iff (n : ℕ) (q : ComplexProjManifold n)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    complexVecConj (n + 1) v ∈ TautComplexSubmodule n (cpConj n q) ↔
      v ∈ TautComplexSubmodule n q := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
  rw [cpConj_mk, mem_tautComplexSubmodule_iff, mem_tautComplexSubmodule_iff]
  refine ⟨fun ⟨c, hc⟩ => ⟨star c, ?_⟩, fun ⟨c, hc⟩ => ⟨star c, ?_⟩⟩
  · apply PiLp.ext; intro i
    have hi := congrArg (fun u : EuclideanSpace ℂ (Fin (n + 1)) => star (u i)) hc
    simpa [complexSphereConj] using hi
  · apply PiLp.ext; intro i
    have hi := congrArg (fun u : EuclideanSpace ℂ (Fin (n + 1)) => star (u i)) hc
    simpa [complexSphereConj] using hi

/-- The rank-2 real submodule `DoldTautSubmodule m n p ⊆ DoldAmbient m n` over `p ∈ P(m, n)`. -/
def DoldTautSubmodule (m n : ℕ) (p : DoldManifold m n) : Submodule ℝ (DoldAmbient m n) :=
  Quotient.liftOn p (fun xp => Submodule.map (doldTautVecLin m n xp.1).toLinearMap (TautComplexSubmodule n xp.2))
    fun a b h => by
      rcases h with rfl | rfl
      · rfl
      · ext w; simp only [Submodule.mem_map, LinearIsometry.coe_toLinearMap, doldInv]
        constructor
        · rintro ⟨v, hv, rfl⟩
          have hv' : complexVecConj (n + 1) (complexVecConj (n + 1) v) ∈
              TautComplexSubmodule n (cpConj n b.2) := by
            simpa [complexVecConj] using hv
          refine ⟨complexVecConj (n + 1) v,
            (complexVecConj_mem_tautComplexSubmodule_iff n b.2 _).mp hv', ?_⟩
          have h1 := doldTautVecLin_neg_conj m n b.1 (complexVecConj (n + 1) v)
          have h2 : complexVecConj (n + 1) (complexVecConj (n + 1) v) = v := (complexVecConj (n + 1)).left_inv v
          rw [h2] at h1; exact h1.symm
        · rintro ⟨v, hv, rfl⟩
          exact ⟨complexVecConj (n + 1) v, (complexVecConj_mem_tautComplexSubmodule_iff n b.2 v).mpr hv,
            doldTautVecLin_neg_conj m n b.1 v⟩

/-- Fiber of the tautological rank-2 real vector bundle over `DoldManifold m n`. -/
def DoldTautFiber (m n : ℕ) (p : DoldManifold m n) : Type := ↥(DoldTautSubmodule m n p)
instance (m n : ℕ) (p : DoldManifold m n) : NormedAddCommGroup (DoldTautFiber m n p) :=
  inferInstanceAs (NormedAddCommGroup ↥(DoldTautSubmodule m n p))
instance (m n : ℕ) (p : DoldManifold m n) : NormedSpace ℝ (DoldTautFiber m n p) :=
  inferInstanceAs (NormedSpace ℝ ↥(DoldTautSubmodule m n p))

/-- Ambient embedding of the total space into `P(m, n) × DoldAmbient m n`. -/
def doldTautEmbed (m n : ℕ) (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) :
    DoldManifold m n × DoldAmbient m n := (p.1, p.2.1)

instance instTopologicalSpaceDoldTautTotal (m n : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) :=
  TopologicalSpace.induced (doldTautEmbed m n) inferInstance

lemma isInducing_doldTautEmbed (m n : ℕ) : IsInducing (doldTautEmbed m n) := ⟨rfl⟩

/-- Continuous fiber norm on `DoldTautFiber m n`. -/
lemma continuous_doldTautFiber_norm (m n : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) => ‖p.2‖) :=
  continuous_norm.comp (continuous_snd.comp (isInducing_doldTautEmbed m n).continuous)

/-- Well-defined continuous function `|x_i|` on `DoldManifold m n`. -/
def doldAbsCoord (m n : ℕ) (i : Fin (m + 1)) : DoldManifold m n → ℝ :=
  Quotient.lift (fun xp => |xp.1.1 i|) fun _ b h => by
    rcases h with rfl | rfl
    · rfl
    · change |-b.1.1 i| = |b.1.1 i|; exact abs_neg _

lemma continuous_doldAbsCoord (m n : ℕ) (i : Fin (m + 1)) : Continuous (doldAbsCoord m n i) :=
  (isQuotientMap_doldProj m n).continuous_iff.mpr <|
    continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst))

private def doldTautLiftVec (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (xp : SmoothSphere m × ComplexProjManifold n) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  let c : ℂ := ⟨u 0, (xp.1.1 i / |xp.1.1 i|) * u 1⟩
  WithLp.toLp 2 fun b => c * (cpProjector n xp.2 b j / cpProjector n xp.2 j j)

private lemma doldTautLiftVec_mem (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (xp : SmoothSphere m × ComplexProjManifold n) (u : EuclideanSpace ℝ (Fin 2)) :
    doldTautLiftVec m n i j xp u ∈ TautComplexSubmodule n xp.2 := by
  rcases xp with ⟨x, q⟩
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
  by_cases hzj : z.1 j = 0
  · have h0 : doldTautLiftVec m n i j (x, cpProj n z) u = 0 := by
      apply PiLp.ext; intro b
      change _ * ((z.1 b * star (z.1 j)) / (z.1 j * star (z.1 j))) = 0
      simp [hzj]
    rw [h0]; exact (TautComplexSubmodule n (cpProj n z)).zero_mem
  · have heq : doldTautLiftVec m n i j (x, cpProj n z) u =
        (⟨u 0, (x.1 i / |x.1 i|) * u 1⟩ / z.1 j) • z.1 := by
      apply PiLp.ext; intro b
      change _ * ((z.1 b * star (z.1 j)) / (z.1 j * star (z.1 j))) = _ * z.1 b
      rw [mul_div_mul_right _ _ (star_ne_zero.mpr hzj)]; ring
    rw [heq]; exact smul_mem_tautComplexSubmodule n z _

private lemma doldTautLift_desc (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (xp : SmoothSphere m × ComplexProjManifold n) (u : EuclideanSpace ℝ (Fin 2)) :
    doldTautVecLin m n (-xp.1) (doldTautLiftVec m n i j (doldInv m n xp) u) =
      doldTautVecLin m n xp.1 (doldTautLiftVec m n i j xp u) := by
  have hconj : doldTautLiftVec m n i j (doldInv m n xp) u =
      complexVecConj (n + 1) (doldTautLiftVec m n i j xp u) := by
    apply PiLp.ext; intro b
    simp only [doldTautLiftVec, doldInv, complexVecConj_apply, cpProjector_cpConj, star_mul, star_div₀]
    rw [mul_comm (star (cpProjector n xp.2 b j) / star (cpProjector n xp.2 j j))]
    congr 1
    apply Complex.ext
    · rfl
    · change (-xp.1.1 i / |-xp.1.1 i|) * u 1 = -((xp.1.1 i / |xp.1.1 i|) * u 1)
      rw [abs_neg, neg_div, neg_mul]
  rw [hconj]; exact doldTautVecLin_neg_conj m n xp.1 _

private def doldTautLift (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (p : DoldManifold m n) (u : EuclideanSpace ℝ (Fin 2)) : DoldTautFiber m n p :=
  ⟨Quotient.liftOn p (fun xp => doldTautVecLin m n xp.1 (doldTautLiftVec m n i j xp u)) fun _ b h => by
      rcases h with rfl | rfl
      · rfl
      · exact doldTautLift_desc m n i j b u,
    Quotient.inductionOn p fun xp => ⟨doldTautLiftVec m n i j xp u, doldTautLiftVec_mem m n i j xp u, rfl⟩⟩

private def doldToRealTwo (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (p : DoldManifold m n) (w : DoldAmbient m n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w (Sum.inl j), w (Sum.inr (i, j)) / doldAbsCoord m n i p]

/-- Local linear trivialization of `DoldTautFiber m n` over `doldChartSource m n i j`. -/
def doldTautTriv (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin 2))
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) → DoldManifold m n) where
  toFun p := (p.1, doldToRealTwo m n i j p.1 p.2.1)
  invFun q := Bundle.TotalSpace.mk q.1 (doldTautLift m n i j q.1 q.2)
  source := Bundle.TotalSpace.proj ⁻¹' doldChartSource m n i j
  target := doldChartSource m n i j ×ˢ Set.univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    rcases p with ⟨p, w⟩
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    obtain ⟨v, hv, hvw⟩ := w.2
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v).mp hv
    have hxi : x.1 i ≠ 0 := hp.1
    have hzj : z.1 j ≠ 0 := hp.2
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
    change doldTautVecLin m n x (doldTautLiftVec m n i j (x, cpProj n z)
      (doldToRealTwo m n i j (doldProj m n (x, cpProj n z)) w.1)) = w.1
    have hvw' : doldTautVecLin m n x v = w.1 := hvw
    rw [← hvw']
    refine congrArg (doldTautVecLin m n x) (PiLp.ext fun b => ?_)
    have hcoord : (⟨(doldToRealTwo m n i j (doldProj m n (x, cpProj n z)) (doldTautVecLin m n x v)) 0,
        (x.1 i / |x.1 i|) * (doldToRealTwo m n i j (doldProj m n (x, cpProj n z)) (doldTautVecLin m n x v)) 1⟩ : ℂ) = v j := by
      apply Complex.ext
      · rfl
      · change (x.1 i / |x.1 i|) * ((x.1 i * (v j).im) / |x.1 i|) = (v j).im
        have habs : |x.1 i| ≠ 0 := abs_ne_zero.mpr hxi
        field_simp [habs]; rw [sq_abs]
    change (⟨(doldToRealTwo m n i j (doldProj m n (x, cpProj n z)) (doldTautVecLin m n x v)) 0,
        (x.1 i / |x.1 i|) * (doldToRealTwo m n i j (doldProj m n (x, cpProj n z)) (doldTautVecLin m n x v)) 1⟩ : ℂ) *
      ((z.1 b * star (z.1 j)) / (z.1 j * star (z.1 j))) = v b
    rw [hcoord, mul_div_mul_right _ _ (star_ne_zero.mpr hzj), hc]
    change (c * z.1 j) * (z.1 b / z.1 j) = c * z.1 b; field_simp [hzj]
  right_inv' q hq := by
    rcases q with ⟨p, u⟩
    obtain ⟨⟨x, r⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = r := Quotient.mk_surjective r
    have hxi : x.1 i ≠ 0 := hq.1.1; have hzj : z.1 j ≠ 0 := hq.1.2
    refine Prod.ext rfl (PiLp.ext fun k => ?_)
    have hval : doldTautLiftVec m n i j (x, cpProj n z) u j = ⟨u 0, (x.1 i / |x.1 i|) * u 1⟩ := by
      change _ * ((z.1 j * star (z.1 j)) / (z.1 j * star (z.1 j))) = _
      rw [div_self (mul_ne_zero hzj (star_ne_zero.mpr hzj)), mul_one]
    fin_cases k
    · change (doldTautLiftVec m n i j (x, cpProj n z) u j).re = u 0; rw [hval]
    · change (x.1 i * (doldTautLiftVec m n i j (x, cpProj n z) u j).im) / |x.1 i| = u 1
      rw [hval]
      have habs : |x.1 i| ≠ 0 := abs_ne_zero.mpr hxi
      field_simp [habs]; rw [sq_abs]
  open_source := (isOpen_doldChartSource m n i j).preimage
    (continuous_fst.comp (isInducing_doldTautEmbed m n).continuous)
  open_target := (isOpen_doldChartSource m n i j).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) => p.1)
        (Bundle.TotalSpace.proj ⁻¹' doldChartSource m n i j) :=
      (continuous_fst.comp (isInducing_doldTautEmbed m n).continuous).continuousOn
    refine h1.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun k => ?_))
    fin_cases k
    · exact ((EuclideanSpace.proj (Sum.inl j)).continuous.comp
        (continuous_snd.comp (isInducing_doldTautEmbed m n).continuous)).continuousOn
    · refine ((EuclideanSpace.proj (Sum.inr (i, j))).continuous.comp
        (continuous_snd.comp (isInducing_doldTautEmbed m n).continuous)).continuousOn.div
        ((continuous_doldAbsCoord m n i).comp (continuous_fst.comp (isInducing_doldTautEmbed m n).continuous)).continuousOn
        fun p hp => ?_
      obtain ⟨⟨x, r⟩, hxp⟩ : ∃ xp, doldProj m n xp = p.1 := Quotient.mk_surjective p.1
      have hp' : doldProj m n (x, r) ∈ doldChartSource m n i j := hxp.symm ▸ hp
      rw [← hxp]; exact abs_ne_zero.mpr hp'.1
  continuousOn_invFun := by
    rw [(isInducing_doldTautEmbed m n).continuousOn_iff]
    refine continuousOn_fst.prodMk ?_
    let S : Set ((SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2)) :=
      (doldProj m n ⁻¹' doldChartSource m n i j) ×ˢ Set.univ
    have hS_open : IsOpen S := ((isOpen_doldChartSource m n i j).preimage (continuous_doldProj m n)).prod isOpen_univ
    have hlift_cont : ContinuousOn (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
        doldTautVecLin m n xpu.1.1 (doldTautLiftVec m n i j xpu.1 xpu.2)) S := by
      have hc_cont : ContinuousOn (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
          (⟨xpu.2 0, (xpu.1.1.1 i / |xpu.1.1.1 i|) * xpu.2 1⟩ : ℂ)) S := by
        have hxi : ContinuousOn (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
            xpu.1.1.1 i) S :=
          ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousOn
        have him : ContinuousOn (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
            (xpu.1.1.1 i / |xpu.1.1.1 i|) * xpu.2 1) S :=
          (hxi.div (continuous_abs.comp_continuousOn hxi) fun _ h => abs_ne_zero.mpr h.1.1).mul
            ((EuclideanSpace.proj 1).continuous.comp continuous_snd).continuousOn
        exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          (((EuclideanSpace.proj 0).continuous.comp continuous_snd).continuousOn.prodMk him)
      have hv_cont : ∀ b : Fin (n + 1), ContinuousOn
          (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
            doldTautLiftVec m n i j xpu.1 xpu.2 b) S := fun b => by
        have hP : ∀ r c, ContinuousOn (fun xpu : (SmoothSphere m × ComplexProjManifold n) × EuclideanSpace ℝ (Fin 2) =>
            cpProjector n xpu.1.2 r c) S := fun r c =>
          ((continuous_apply c).comp ((continuous_apply r).comp ((continuous_cpProjector n).comp
            (continuous_snd.comp continuous_fst)))).continuousOn
        refine hc_cont.mul ((hP b j).div (hP j j) fun xpu hxpu => ?_)
        obtain ⟨z, hz⟩ : ∃ z, cpProj n z = xpu.1.2 := Quotient.mk_surjective xpu.1.2
        have hj : xpu.1.2 ∈ cpChartSource n j := hxpu.1.2
        rw [← hz] at hj ⊢; exact mul_ne_zero hj (star_ne_zero.mpr hj)
      refine (EuclideanSpace.equiv _ ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun idx => ?_)
      rcases idx with b | ⟨a, b⟩
      · exact Complex.continuous_re.comp_continuousOn (hv_cont b)
      · exact (((EuclideanSpace.proj a).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousOn).mul
          (Complex.continuous_im.comp_continuousOn (hv_cont b))
    intro q hq
    rcases q with ⟨p, u⟩
    have hT_open : IsOpen (doldChartSource m n i j ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (isOpen_doldChartSource m n i j).prod isOpen_univ
    rw [continuousWithinAt_iff_continuousAt (hT_open.mem_nhds hq)]
    obtain ⟨xp, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    have hxpu : (xp, u) ∈ S := ⟨hq.1, mem_univ _⟩
    have hcontAt := (hlift_cont (xp, u) hxpu).continuousAt (hS_open.mem_nhds hxpu)
    rw [continuousAt_def]; intro V hV
    obtain ⟨W, hWsub, hWopen, hmemW⟩ := _root_.mem_nhds_iff.mp (hcontAt hV)
    refine _root_.mem_nhds_iff.mpr ⟨(Prod.map (doldProj m n) id) '' W, ?_,
      (isOpenMap_doldProj m n).prodMap IsOpenMap.id W hWopen, ⟨(xp, u), hmemW, rfl⟩⟩
    rintro _ ⟨⟨xp', u'⟩, hw', rfl⟩; exact hWsub hw'
  baseSet := doldChartSource m n i j
  open_baseSet := isOpen_doldChartSource m n i j
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance instDoldTautTrivIsLinear (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (doldTautTriv m n i j).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun u v => by
        apply PiLp.ext; intro k; fin_cases k
        · rfl
        · change (u.1 (Sum.inr (i, j)) + v.1 (Sum.inr (i, j))) / _ = _ + _; exact add_div _ _ _
      map_smul := fun r v => by
        apply PiLp.ext; intro k; fin_cases k
        · rfl
        · change (r * v.1 (Sum.inr (i, j))) / _ = r * (_ / _); exact mul_div_assoc r _ _ }

instance instFiberBundleDoldTaut (m n : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) where
  totalSpaceMk_isInducing' p := by
    rw [isInducing_iff_nhds]; intro v
    rw [(isInducing_doldTautEmbed m n).nhds_eq_comap, Filter.comap_comap]
    have hcomp : doldTautEmbed m n ∘ Bundle.TotalSpace.mk p = fun w : DoldTautFiber m n p => (p, w.1) := rfl
    rw [hcomp, nhds_prod_eq, Filter.comap_prod]; dsimp only [Function.comp_def, doldTautEmbed]
    rw [Filter.comap_const_of_mem (fun _ ht => mem_of_mem_nhds ht), top_inf_eq]
    exact IsInducing.subtypeVal.nhds_eq_comap (x := (v : ↥(DoldTautSubmodule m n p)))
  trivializationAtlas' := Set.range fun ij : Fin (m + 1) × Fin (n + 1) => doldTautTriv m n ij.1 ij.2
  trivializationAt' p := let ij := Classical.choose (doldAffineChart_exists_mem m n p); doldTautTriv m n ij.1 ij.2
  mem_baseSet_trivializationAt' p := Classical.choose_spec (doldAffineChart_exists_mem m n p)
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

private def mat2ToCLM : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun M := LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun r => ∑ c : Fin 2, M r c * w c
      map_add' := fun _ _ => by apply PiLp.ext; intro r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a _ => by
        apply PiLp.ext; intro r
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two]; ring }
  map_add' _ _ := by ext w r; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a M := by
    ext w r
    change ∑ c : Fin 2, (a * M r c) * w c = a * ∑ c : Fin 2, M r c * w c
    simp only [Fin.sum_univ_two]; ring

instance instVectorBundleDoldTaut (m n : ℕ) :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) where
  trivialization_linear' t ht := by rcases ht.out with ⟨⟨i, j⟩, rfl⟩; infer_instance
  continuousOn_coordChange' t₁ t₂ ht₁ ht₂ := by
    rcases ht₁.out with ⟨⟨i₁, j₁⟩, rfl⟩; rcases ht₂.out with ⟨⟨i₂, j₂⟩, rfl⟩
    let U := doldChartSource m n i₁ j₁ ∩ doldChartSource m n i₂ j₂
    have hU_open : IsOpen U := (isOpen_doldChartSource m n i₁ j₁).inter (isOpen_doldChartSource m n i₂ j₂)
    let rawM : SmoothSphere m × ComplexProjManifold n → (Fin 2 → Fin 2 → ℝ) := fun xp =>
      let φ := cpProjector n xp.2 j₂ j₁ / cpProjector n xp.2 j₁ j₁
      let s₁ := xp.1.1 i₁ / |xp.1.1 i₁|
      let s₂ := xp.1.1 i₂ / |xp.1.1 i₂|
      ![![φ.re, -s₁ * φ.im], ![s₂ * φ.im, (s₁ * s₂) * φ.re]]
    have hrawM_inv : ∀ xp, rawM (doldInv m n xp) = rawM xp := fun xp => by
      let φ := cpProjector n xp.2 j₂ j₁ / cpProjector n xp.2 j₁ j₁
      have hφ : cpProjector n (cpConj n xp.2) j₂ j₁ / cpProjector n (cpConj n xp.2) j₁ j₁ = star φ := by
        rw [cpProjector_cpConj, cpProjector_cpConj, star_div₀]
      have hs1 : (-xp.1).1 i₁ / |(-xp.1).1 i₁| = -(xp.1.1 i₁ / |xp.1.1 i₁|) := by
        change -xp.1.1 i₁ / |-xp.1.1 i₁| = _; rw [abs_neg, neg_div]
      have hs2 : (-xp.1).1 i₂ / |(-xp.1).1 i₂| = -(xp.1.1 i₂ / |xp.1.1 i₂|) := by
        change -xp.1.1 i₂ / |-xp.1.1 i₂| = _; rw [abs_neg, neg_div]
      have hre : (star φ).re = φ.re := Complex.conj_re φ
      have him : (star φ).im = -φ.im := Complex.conj_im φ
      ext r c; dsimp only [rawM, doldInv]; rw [hφ, hre, him, hs1, hs2]
      fin_cases r <;> fin_cases c
      · rfl
      · change -(-(xp.1.1 i₁ / |xp.1.1 i₁|)) * (-φ.im) = -(xp.1.1 i₁ / |xp.1.1 i₁|) * φ.im; ring
      · change (-(xp.1.1 i₂ / |xp.1.1 i₂|)) * (-φ.im) = (xp.1.1 i₂ / |xp.1.1 i₂|) * φ.im; ring
      · change (-(xp.1.1 i₁ / |xp.1.1 i₁|) * -(xp.1.1 i₂ / |xp.1.1 i₂|)) * φ.re =
          ((xp.1.1 i₁ / |xp.1.1 i₁|) * (xp.1.1 i₂ / |xp.1.1 i₂|)) * φ.re; ring
    let M : DoldManifold m n → (Fin 2 → Fin 2 → ℝ) :=
      Quotient.lift rawM fun _ b h => by
        rcases h with rfl | rfl
        · rfl
        · exact hrawM_inv b
    have hM_cont : ContinuousOn M U := by
      have hraw_cont : ContinuousOn rawM (doldProj m n ⁻¹' U) := by
        have hP : ∀ r c, ContinuousOn (fun xp : SmoothSphere m × ComplexProjManifold n =>
            cpProjector n xp.2 r c) (doldProj m n ⁻¹' U) := fun r c =>
          ((continuous_apply c).comp ((continuous_apply r).comp ((continuous_cpProjector n).comp continuous_snd))).continuousOn
        have hφ : ContinuousOn (fun xp : SmoothSphere m × ComplexProjManifold n =>
            cpProjector n xp.2 j₂ j₁ / cpProjector n xp.2 j₁ j₁) (doldProj m n ⁻¹' U) :=
          (hP j₂ j₁).div (hP j₁ j₁) fun xp hxp => by
            obtain ⟨z, hz⟩ : ∃ z, cpProj n z = xp.2 := Quotient.mk_surjective xp.2
            have hj : xp.2 ∈ cpChartSource n j₁ := hxp.1.2
            rw [← hz] at hj ⊢; exact mul_ne_zero hj (star_ne_zero.mpr hj)
        have hs₁ : ContinuousOn (fun xp : SmoothSphere m × ComplexProjManifold n =>
            xp.1.1 i₁ / |xp.1.1 i₁|) (doldProj m n ⁻¹' U) :=
          (((EuclideanSpace.proj i₁).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousOn).div
            ((continuous_abs.comp ((EuclideanSpace.proj i₁).continuous.comp (continuous_subtype_val.comp continuous_fst))).continuousOn)
            fun _ h => abs_ne_zero.mpr h.1.1
        have hs₂ : ContinuousOn (fun xp : SmoothSphere m × ComplexProjManifold n =>
            xp.1.1 i₂ / |xp.1.1 i₂|) (doldProj m n ⁻¹' U) :=
          (((EuclideanSpace.proj i₂).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousOn).div
            ((continuous_abs.comp ((EuclideanSpace.proj i₂).continuous.comp (continuous_subtype_val.comp continuous_fst))).continuousOn)
            fun _ h => abs_ne_zero.mpr h.2.1
        rw [continuousOn_pi]; intro r; rw [continuousOn_pi]; intro c
        fin_cases r <;> fin_cases c
        · exact Complex.continuous_re.comp_continuousOn hφ
        · exact hs₁.neg.mul (Complex.continuous_im.comp_continuousOn hφ)
        · exact hs₂.mul (Complex.continuous_im.comp_continuousOn hφ)
        · exact (hs₁.mul hs₂).mul (Complex.continuous_re.comp_continuousOn hφ)
      intro p hp
      rw [continuousWithinAt_iff_continuousAt (hU_open.mem_nhds hp)]
      obtain ⟨xp, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
      have hcontAt := (hraw_cont xp hp).continuousAt ((hU_open.preimage (continuous_doldProj m n)).mem_nhds hp)
      rw [continuousAt_def]; intro V hV
      obtain ⟨W, hWsub, hWopen, hxpW⟩ := _root_.mem_nhds_iff.mp (hcontAt hV)
      exact _root_.mem_nhds_iff.mpr ⟨doldProj m n '' W, fun _ ⟨w, hw, h⟩ => h ▸ hWsub hw,
        isOpenMap_doldProj m n W hWopen, ⟨xp, hxpW, rfl⟩⟩
    refine (mat2ToCLM.continuous_of_finiteDimensional.comp_continuousOn hM_cont).congr fun p hp => ?_
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    ext w r
    have hcc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z r)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (doldTautTriv m n i₁ j₁) (doldTautTriv m n i₂ j₂) hp w)
    change (Bundle.Trivialization.coordChangeL ℝ (doldTautTriv m n i₁ j₁) (doldTautTriv m n i₂ j₂) _ w) r = _
    rw [hcc]
    have hmul : doldTautLiftVec m n i₁ j₁ (x, q) w j₂ =
        (⟨w 0, (x.1 i₁ / |x.1 i₁|) * w 1⟩ : ℂ) * (cpProjector n q j₂ j₁ / cpProjector n q j₁ j₁) := rfl
    fin_cases r
    · change (doldTautLiftVec m n i₁ j₁ (x, q) w j₂).re = ∑ c : Fin 2, rawM (x, q) 0 c * w c
      rw [hmul, Complex.mul_re, Fin.sum_univ_two]; simp [rawM]; ring
    · change (x.1 i₂ * (doldTautLiftVec m n i₁ j₁ (x, q) w j₂).im) / |x.1 i₂| =
        ∑ c : Fin 2, rawM (x, q) 1 c * w c
      rw [hmul, Complex.mul_im, Fin.sum_univ_two]; simp [rawM]; ring

end SymmetryPhysics.Topology.GeometricBordism.Dold
