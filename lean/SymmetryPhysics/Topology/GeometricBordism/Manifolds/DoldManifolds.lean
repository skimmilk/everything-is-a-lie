/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothComplexProj
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismProduct

/-!
# Smooth Dold Manifolds `P(m, n) = (S^m × ℂℙ^n) / ℤ₂`

Constructs the smooth closed `(m + 2n)`-dimensional Dold manifolds `DoldManifold m n`:

1. **Conjugation involution on `ℂℙ^n`:** `cpConj n : ComplexProjManifold n → ComplexProjManifold n`
   sending `[z] ↦ [conj z]`, compatible with affine charts via `realConjEquiv n`.
2. **Smooth manifold structure on `DoldManifold m n`:** quotient of `S^m × ℂℙ^n` by the free
   involution `(x, [z]) ↦ (-x, [conj z])`, equipped with `CompactSpace`, `T2Space`,
   `ChartedSpace (EuclideanSpace ℝ (Fin (m + 2 * n)))`, `IsManifold (𝓡 (m + 2 * n)) ω` (hence `∞`),
   `BoundarylessManifold (𝓡 (m + 2 * n))`, and `doldHausdorffManifold m n`.
3. **Canonical maps:** base projection `doldBaseProj : P(m, n) → ℝℙ^m`, base section
   `doldZeroIncl : ℝℙ^m → P(m, n)`, step inclusion `doldStepIncl : P(m, n) → P(m, n + 1)`, fiber
   inclusion `doldFiberIncl : ℂℙ^n → P(m, n)`, and `doldZeroHomeomorphRP : P(m, 0) ≃ₜ ℝℙ^m`.
-/

noncomputable section

open Metric Set Function Topology FiberBundle
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.Dold

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj

/-! ### 1. Complex Conjugation Involution on `ℂℙ^n` -/

/-- Componentwise complex conjugation on `ℂ^n` as a real-linear isometry equivalence. -/
def complexVecConj (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 fun i => star (z i)
  invFun z := WithLp.toLp 2 fun i => star (z i)
  map_add' _ _ := by apply PiLp.ext; intro i; simp
  map_smul' r z := by apply PiLp.ext; intro i; simp [Complex.real_smul]
  left_inv z := by apply PiLp.ext; intro i; simp
  right_inv z := by apply PiLp.ext; intro i; simp
  norm_map' z := by
    change ‖WithLp.toLp 2 (fun i : Fin n => star (z i))‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n => star (z i))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin n => star (z i)), norm_nonneg z]

@[simp] lemma complexVecConj_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    complexVecConj n z i = star (z i) := rfl

/-- Complex conjugation on the complex unit sphere `S^{2n+1} ⊂ ℂ^{n+1}`. -/
def complexSphereConj (n : ℕ) (z : ComplexSphere n) : ComplexSphere n :=
  ⟨complexVecConj (n + 1) z.1, by
    rw [Metric.mem_sphere, dist_zero_right, (complexVecConj (n + 1)).norm_map]
    exact norm_eq_of_mem_sphere z⟩

lemma complexSphereConj_involutive (n : ℕ) (z : ComplexSphere n) :
    complexSphereConj n (complexSphereConj n z) = z :=
  Subtype.ext ((complexVecConj (n + 1)).left_inv z.1)

lemma continuous_complexSphereConj (n : ℕ) : Continuous (complexSphereConj n) :=
  ((complexVecConj (n + 1)).continuous.comp continuous_subtype_val).subtype_mk _

/-- Complex conjugation involution `[z] ↦ [conj z]` on `ComplexProjManifold n`. -/
def cpConj (n : ℕ) : ComplexProjManifold n → ComplexProjManifold n :=
  Quotient.lift (fun z => cpProj n (complexSphereConj n z)) fun z w ⟨u, hu⟩ => by
    refine cpProj_eq_iff.mpr ⟨u⁻¹, PiLp.ext fun i => ?_⟩
    have hi : w.1 i = (u : ℂ) * z.1 i :=
      (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v i) hu).symm
    change ((u⁻¹ : Circle) : ℂ) * star (z.1 i) = star (w.1 i)
    rw [hi, star_mul, Circle.coe_inv_eq_conj, RCLike.star_def, mul_comm]

@[simp] lemma cpConj_mk (n : ℕ) (z : ComplexSphere n) :
    cpConj n (cpProj n z) = cpProj n (complexSphereConj n z) := rfl

lemma cpConj_cpConj (n : ℕ) (p : ComplexProjManifold n) : cpConj n (cpConj n p) = p :=
  Quotient.inductionOn p fun z => congrArg (cpProj n) (complexSphereConj_involutive n z)

lemma continuous_cpConj (n : ℕ) : Continuous (cpConj n) :=
  (isQuotientMap_cpProj n).continuous_iff.mpr
    ((continuous_cpProj n).comp (continuous_complexSphereConj n))

lemma cpConj_basepoint (n : ℕ) : cpConj n (cpBasepoint n) = cpBasepoint n := by
  refine cpProj_eq_iff.mpr ⟨1, PiLp.ext fun i => ?_⟩
  simp only [Circle.coe_one, one_smul, complexSphereConj, complexVecConj_apply,
    complexSphereBasepoint]
  by_cases hi : i = 0 <;> simp [hi]

lemma cpConj_mem_cpChartSource_iff (n : ℕ) (j : Fin (n + 1)) (p : ComplexProjManifold n) :
    cpConj n p ∈ cpChartSource n j ↔ p ∈ cpChartSource n j :=
  Quotient.inductionOn p fun z => by
    change star (z.1 j) ≠ 0 ↔ z.1 j ≠ 0
    exact star_ne_zero

lemma cpProjector_cpConj (n : ℕ) (p : ComplexProjManifold n) (a b : Fin (n + 1)) :
    cpProjector n (cpConj n p) a b = star (cpProjector n p a b) :=
  Quotient.inductionOn p fun z => by
    change star (z.1 a) * star (star (z.1 b)) = star (z.1 a * star (z.1 b))
    rw [star_mul, mul_comm]

/-- Real-linear isometry on `ℝ^{2n}` corresponding to `complexVecConj n` via `complexToRealEquiv n`. -/
def realConjEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (complexToRealEquiv n).symm.trans ((complexVecConj n).trans (complexToRealEquiv n))

lemma cpChartToFun_cpConj (n : ℕ) (j : Fin (n + 1)) (p : ComplexProjManifold n) :
    cpChartToFun n j (cpConj n p) = realConjEquiv n (cpChartToFun n j p) :=
  Quotient.inductionOn p fun z => by
    simp only [realConjEquiv, LinearIsometryEquiv.trans_apply]
    change complexToRealEquiv n _ =
      complexToRealEquiv n (complexVecConj n ((complexToRealEquiv n).symm (complexToRealEquiv n _)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    congr 1; apply PiLp.ext; intro k
    change star (z.1 (j.succAbove k)) / star (z.1 j) = star (z.1 (j.succAbove k) / z.1 j)
    rw [star_div₀]

/-! ### 2. Dold Manifolds `P(m, n)` and Their Smooth Atlas -/

/-- The free involution `τ(x, q) = (-x, cpConj q)` on `S^m × ℂℙ^n`. -/
def doldInv (m n : ℕ) (xp : SmoothSphere m × ComplexProjManifold n) :
    SmoothSphere m × ComplexProjManifold n :=
  (-xp.1, cpConj n xp.2)

lemma doldInv_doldInv (m n : ℕ) (xp : SmoothSphere m × ComplexProjManifold n) :
    doldInv m n (doldInv m n xp) = xp :=
  Prod.ext (neg_neg xp.1) (cpConj_cpConj n xp.2)

lemma doldInv_ne (m n : ℕ) (xp : SmoothSphere m × ComplexProjManifold n) :
    doldInv m n xp ≠ xp := fun h =>
  antipodalSphereDiffeomorph_fixedPointFree m xp.1 (congrArg Prod.fst h)

lemma continuous_doldInv (m n : ℕ) : Continuous (doldInv m n) :=
  (continuous_neg.comp continuous_fst).prodMk ((continuous_cpConj n).comp continuous_snd)

/-- Equivalence relation `a ~ b ↔ a = b ∨ a = τ b` on `S^m × ℂℙ^n`. -/
def doldSetoid (m n : ℕ) : Setoid (SmoothSphere m × ComplexProjManifold n) where
  r a b := a = b ∨ a = doldInv m n b
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {a b} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (doldInv_doldInv m n b).symm
      trans := fun {a b c} h₁ h₂ => by
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (doldInv_doldInv m n c) }

/-- The Dold manifold `P(m, n) = (S^m × ℂℙ^n) / ℤ₂`. -/
def DoldManifold (m n : ℕ) : Type := Quotient (doldSetoid m n)

instance (m n : ℕ) : TopologicalSpace (DoldManifold m n) :=
  inferInstanceAs (TopologicalSpace (Quotient (doldSetoid m n)))

/-- Quotient covering projection `S^m × ℂℙ^n → P(m, n)`. -/
def doldProj (m n : ℕ) : SmoothSphere m × ComplexProjManifold n → DoldManifold m n :=
  Quotient.mk (doldSetoid m n)

/-- Basepoint `[e_0, [e_0]] ∈ P(m, n)`. -/
def doldBasepoint (m n : ℕ) : DoldManifold m n :=
  doldProj m n (smoothSphereBasepoint m, cpBasepoint n)

instance (m n : ℕ) : Nonempty (DoldManifold m n) := ⟨doldBasepoint m n⟩
instance (m n : ℕ) : CompactSpace (DoldManifold m n) :=
  inferInstanceAs (CompactSpace (Quotient (doldSetoid m n)))

lemma doldProj_eq_iff {m n : ℕ} {a b : SmoothSphere m × ComplexProjManifold n} :
    doldProj m n a = doldProj m n b ↔ a = b ∨ a = doldInv m n b := Quotient.eq'

lemma doldProj_inv (m n : ℕ) (a : SmoothSphere m × ComplexProjManifold n) :
    doldProj m n (doldInv m n a) = doldProj m n a := doldProj_eq_iff.mpr (Or.inr rfl)

lemma continuous_doldProj (m n : ℕ) : Continuous (doldProj m n) := continuous_quotient_mk'
lemma isQuotientMap_doldProj (m n : ℕ) : IsQuotientMap (doldProj m n) := isQuotientMap_quotient_mk'

lemma doldProj_preimage_image (m n : ℕ) (U : Set (SmoothSphere m × ComplexProjManifold n)) :
    doldProj m n ⁻¹' (doldProj m n '' U) = U ∪ doldInv m n ⁻¹' U := by
  ext a; simp only [mem_preimage, mem_image, mem_union, doldProj_eq_iff]
  constructor
  · rintro ⟨b, hb, rfl | rfl⟩
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (ha | ha)
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨doldInv m n a, ha, Or.inr rfl⟩

lemma isOpenMap_doldProj (m n : ℕ) : IsOpenMap (doldProj m n) := fun U hU => by
  rw [← (isQuotientMap_doldProj m n).isOpen_preimage, doldProj_preimage_image]
  exact hU.union (hU.preimage (continuous_doldInv m n))

instance instT2SpaceDoldManifold (m n : ℕ) : T2Space (DoldManifold m n) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, doldProj m n a = p := Quotient.mk_surjective p
  obtain ⟨b, rfl⟩ : ∃ b, doldProj m n b = q := Quotient.mk_surjective q
  have h1 : a ≠ b := fun h => hpq (congrArg (doldProj m n) h)
  have h2 : a ≠ doldInv m n b := fun h => hpq (doldProj_eq_iff.mpr (Or.inr h))
  have h3 : doldInv m n a ≠ b := fun h => hpq (doldProj_eq_iff.mpr (Or.inr (by rw [← h, doldInv_doldInv])))
  have h4 : doldInv m n a ≠ doldInv m n b := fun h => h1 (by rw [← doldInv_doldInv m n a, h, doldInv_doldInv])
  obtain ⟨U₁, V₁, hU₁, hV₁, haU₁, hbV₁, hd₁⟩ := t2_separation h1
  obtain ⟨U₂, V₂, hU₂, hV₂, haU₂, htbV₂, hd₂⟩ := t2_separation h2
  obtain ⟨U₃, V₃, hU₃, hV₃, htaU₃, hbV₃, hd₃⟩ := t2_separation h3
  obtain ⟨U₄, V₄, hU₄, hV₄, htaU₄, htbV₄, hd₄⟩ := t2_separation h4
  let U := (U₁ ∩ U₂) ∩ doldInv m n ⁻¹' (U₃ ∩ U₄)
  let V := (V₁ ∩ V₃) ∩ doldInv m n ⁻¹' (V₂ ∩ V₄)
  have hU : IsOpen U := (hU₁.inter hU₂).inter ((hU₃.inter hU₄).preimage (continuous_doldInv m n))
  have hV : IsOpen V := (hV₁.inter hV₃).inter ((hV₂.inter hV₄).preimage (continuous_doldInv m n))
  refine ⟨doldProj m n '' U, doldProj m n '' V, isOpenMap_doldProj m n U hU,
    isOpenMap_doldProj m n V hV, ⟨a, ⟨⟨haU₁, haU₂⟩, htaU₃, htaU₄⟩, rfl⟩,
    ⟨b, ⟨⟨hbV₁, hbV₃⟩, htbV₂, htbV₄⟩, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rcases doldProj_eq_iff.mp hxy.symm with rfl | hinv
  · exact Set.disjoint_left.mp hd₁ hx.1.1 hy.1.1
  · exact Set.disjoint_left.mp hd₂ hx.1.2 (hinv ▸ hy.2.1)

/-- Domain of the `(i, j)`-th affine chart on `DoldManifold m n`. -/
def doldChartSource (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) : Set (DoldManifold m n) :=
  {p | Quotient.liftOn p (fun xp => xp.1.1 i ≠ 0 ∧ xp.2 ∈ cpChartSource n j) fun a b h => by
    rcases h with rfl | rfl
    · rfl
    · exact propext ⟨fun ⟨hx, hq⟩ => ⟨neg_ne_zero.mp hx, (cpConj_mem_cpChartSource_iff n j b.2).mp hq⟩,
        fun ⟨hx, hq⟩ => ⟨neg_ne_zero.mpr hx, (cpConj_mem_cpChartSource_iff n j b.2).mpr hq⟩⟩}

lemma isOpen_doldChartSource (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    IsOpen (doldChartSource m n i j) := by
  rw [← (isQuotientMap_doldProj m n).isOpen_preimage]
  exact (isOpen_ne.preimage ((EuclideanSpace.proj i).continuous.comp
    (continuous_subtype_val.comp continuous_fst))).inter
    ((isOpen_cpChartSource n j).preimage continuous_snd)

/-- Forward affine coordinate map on `doldChartSource m n i j`. -/
def doldChartToFun (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    DoldManifold m n → EuclideanSpace ℝ (Fin (m + 2 * n)) :=
  Quotient.lift (fun xp =>
    if 0 < xp.1.1 i then finAddCLE m (2 * n) (rpChartToFun m i (rpProj m xp.1), cpChartToFun n j xp.2)
    else if xp.1.1 i < 0 then finAddCLE m (2 * n) (rpChartToFun m i (rpProj m xp.1), cpChartToFun n j (cpConj n xp.2))
    else 0) fun a b h => by
      rcases h with rfl | rfl
      · rfl
      · change (if 0 < -b.1.1 i then _ else if -b.1.1 i < 0 then _ else _) = _
        have hrp : rpProj m (-b.1) = rpProj m b.1 := rpProj_neg m b.1
        rcases lt_trichotomy (b.1.1 i) 0 with hneg | hzero | hpos
        · rw [if_pos (by linarith : 0 < -b.1.1 i), if_neg (by linarith), if_pos hneg]
          dsimp only [doldInv]; rw [hrp]
        · simp [hzero]
        · rw [if_neg (by linarith), if_pos (by linarith : -b.1.1 i < 0), if_pos hpos]
          dsimp only [doldInv]; rw [hrp, cpConj_cpConj]

/-- Inverse affine coordinate map `ℝ^{m + 2n} → P(m, n)`. -/
def doldChartInvFun (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
    (v : EuclideanSpace ℝ (Fin (m + 2 * n))) : DoldManifold m n :=
  let yw := (finAddCLE m (2 * n)).symm v
  doldProj m n (rpNormLift m i yw.1, cpChartInvFun n j yw.2)

private lemma rpNormLift_pos (m : ℕ) (i : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin m)) :
    0 < (rpNormLift m i y).1 i := by
  change 0 < ‖rpLiftVec m i y‖⁻¹ * rpLiftVec m i y i
  rw [rpLiftVec_apply_self, mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (rpLiftVec_ne_zero m i y))

private lemma rpNormLift_of_pos (m : ℕ) (i : Fin (m + 1)) (x : SmoothSphere m) (hx : 0 < x.1 i) :
    rpNormLift m i (rpChartToFun m i (rpProj m x)) = x := by
  have hxi : x.1 i ≠ 0 := ne_of_gt hx
  have hvec : rpLiftVec m i (rpChartToFun m i (rpProj m x)) = (x.1 i)⁻¹ • x.1 := by
    apply PiLp.ext; intro k
    refine i.succAboveCases (by simp [inv_mul_cancel₀ hxi]) (fun j => by simp [div_eq_inv_mul]) k
  have hnorm : ‖rpLiftVec m i (rpChartToFun m i (rpProj m x))‖ = (x.1 i)⁻¹ := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx, norm_eq_of_mem_sphere x, mul_one]
  apply Subtype.ext
  change ‖rpLiftVec m i (rpChartToFun m i (rpProj m x))‖⁻¹ •
    rpLiftVec m i (rpChartToFun m i (rpProj m x)) = x.1
  rw [hnorm, inv_inv, hvec, smul_smul, mul_inv_cancel₀ hxi, one_smul]

/-- The `(i, j)`-th affine chart `U_{i, j} → ℝ^{m + 2n}` on `DoldManifold m n`. -/
def doldAffineChart (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    OpenPartialHomeomorph (DoldManifold m n) (EuclideanSpace ℝ (Fin (m + 2 * n))) where
  toFun := doldChartToFun m n i j
  invFun := doldChartInvFun m n i j
  source := doldChartSource m n i j
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' v _ :=
    ⟨ne_of_gt (rpNormLift_pos m i _), (cpAffineChart n j).map_target (mem_univ _)⟩
  left_inv' p hp := by
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    rcases lt_or_gt_of_ne hp.1 with hneg | hpos
    · have hpos' : 0 < (-x).1 i := by change 0 < -x.1 i; linarith
      have h1 : doldChartToFun m n i j (doldProj m n (x, q)) =
          finAddCLE m (2 * n) (rpChartToFun m i (rpProj m (-x)), cpChartToFun n j (cpConj n q)) := by
        change (if 0 < x.1 i then _ else if x.1 i < 0 then _ else _) = _
        rw [if_neg (by linarith), if_pos hneg, rpProj_neg]
      rw [doldChartInvFun, h1, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only
      rw [rpNormLift_of_pos m i (-x) hpos']
      change doldProj m n (-x, (cpAffineChart n j).symm ((cpAffineChart n j) (cpConj n q))) = _
      rw [(cpAffineChart n j).left_inv ((cpConj_mem_cpChartSource_iff n j q).mpr hp.2)]
      exact doldProj_inv m n (x, q)
    · have h1 : doldChartToFun m n i j (doldProj m n (x, q)) =
          finAddCLE m (2 * n) (rpChartToFun m i (rpProj m x), cpChartToFun n j q) := by
        change (if 0 < x.1 i then _ else if x.1 i < 0 then _ else _) = _
        rw [if_pos hpos]
      rw [doldChartInvFun, h1, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only
      rw [rpNormLift_of_pos m i x hpos]
      change doldProj m n (x, (cpAffineChart n j).symm ((cpAffineChart n j) q)) = _
      rw [(cpAffineChart n j).left_inv hp.2]
  right_inv' v _ := by
    let yw := (finAddCLE m (2 * n)).symm v
    have hpos : 0 < (rpNormLift m i yw.1).1 i := rpNormLift_pos m i yw.1
    change (if 0 < (rpNormLift m i yw.1).1 i then _ else if _ then _ else _) = v
    rw [if_pos hpos, show rpChartToFun m i (rpProj m (rpNormLift m i yw.1)) = yw.1 from
      rpChart_right_inv m i yw.1, show cpChartToFun n j (cpChartInvFun n j yw.2) = yw.2 from
      (cpAffineChart n j).right_inv (mem_univ _)]
    exact (finAddCLE m (2 * n)).apply_symm_apply v
  open_source := isOpen_doldChartSource m n i j
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hU := isOpen_doldChartSource m n i j
    have hPos : IsOpen {xp : SmoothSphere m × ComplexProjManifold n | 0 < xp.1.1 i ∧ xp.2 ∈ cpChartSource n j} :=
      (isOpen_lt continuous_const ((EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_fst))).inter ((isOpen_cpChartSource n j).preimage continuous_snd)
    have hNeg : IsOpen {xp : SmoothSphere m × ComplexProjManifold n | xp.1.1 i < 0 ∧ xp.2 ∈ cpChartSource n j} :=
      (isOpen_lt ((EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_fst)) continuous_const).inter ((isOpen_cpChartSource n j).preimage continuous_snd)
    have hcomp : ContinuousOn (doldChartToFun m n i j ∘ doldProj m n)
        (doldProj m n ⁻¹' doldChartSource m n i j) := by
      intro xp hxp
      rcases lt_or_gt_of_ne hxp.1 with hneg | hpos
      · have hc : ContinuousOn (fun a : SmoothSphere m × ComplexProjManifold n =>
            finAddCLE m (2 * n) (rpChartToFun m i (rpProj m a.1), cpChartToFun n j (cpConj n a.2)))
            {a | a.1.1 i < 0 ∧ a.2 ∈ cpChartSource n j} :=
          (finAddCLE m (2 * n)).continuous.comp_continuousOn <|
            ((continuousOn_rpChartToFun m i).comp ((continuous_rpProj m).comp continuous_fst).continuousOn
              fun a ha => ne_of_lt ha.1).prodMk
            ((cpAffineChart n j).continuousOn_toFun.comp ((continuous_cpConj n).comp continuous_snd).continuousOn
              fun a ha => (cpConj_mem_cpChartSource_iff n j a.2).mpr ha.2)
        have hat : ContinuousAt (doldChartToFun m n i j ∘ doldProj m n) xp :=
          ((hc xp ⟨hneg, hxp.2⟩).continuousAt (hNeg.mem_nhds ⟨hneg, hxp.2⟩)).congr <| by
            filter_upwards [hNeg.mem_nhds ⟨hneg, hxp.2⟩] with a ha
            change _ = (if 0 < a.1.1 i then _ else if a.1.1 i < 0 then _ else _)
            rw [if_neg (by linarith [ha.1]), if_pos ha.1]
        exact hat.continuousWithinAt
      · have hc : ContinuousOn (fun a : SmoothSphere m × ComplexProjManifold n =>
            finAddCLE m (2 * n) (rpChartToFun m i (rpProj m a.1), cpChartToFun n j a.2))
            {a | 0 < a.1.1 i ∧ a.2 ∈ cpChartSource n j} :=
          (finAddCLE m (2 * n)).continuous.comp_continuousOn <|
            ((continuousOn_rpChartToFun m i).comp ((continuous_rpProj m).comp continuous_fst).continuousOn
              fun a ha => ne_of_gt ha.1).prodMk
            ((cpAffineChart n j).continuousOn_toFun.comp continuous_snd.continuousOn fun a ha => ha.2)
        have hat : ContinuousAt (doldChartToFun m n i j ∘ doldProj m n) xp :=
          ((hc xp ⟨hpos, hxp.2⟩).continuousAt (hPos.mem_nhds ⟨hpos, hxp.2⟩)).congr <| by
            filter_upwards [hPos.mem_nhds ⟨hpos, hxp.2⟩] with a ha
            change _ = (if 0 < a.1.1 i then _ else if a.1.1 i < 0 then _ else _)
            rw [if_pos ha.1]
        exact hat.continuousWithinAt
    intro p hp
    rw [continuousWithinAt_iff_continuousAt (hU.mem_nhds hp)]
    obtain ⟨xp, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    have hcontAt := (hcomp xp hp).continuousAt ((hU.preimage (continuous_doldProj m n)).mem_nhds hp)
    rw [continuousAt_def]; intro V hV
    obtain ⟨W, hWsub, hWopen, hxpW⟩ := _root_.mem_nhds_iff.mp (hcontAt hV)
    exact _root_.mem_nhds_iff.mpr ⟨doldProj m n '' W, fun _ ⟨w, hw, h⟩ => h ▸ hWsub hw,
      isOpenMap_doldProj m n W hWopen, ⟨xp, hxpW, rfl⟩⟩
  continuousOn_invFun :=
    ((continuous_doldProj m n).comp
      (((continuous_rpNormLift m i).comp (continuous_fst.comp (finAddCLE m (2 * n)).symm.continuous)).prodMk
        (((cpAffineChart n j).continuousOn_invFun.comp_continuous
          (continuous_snd.comp (finAddCLE m (2 * n)).symm.continuous) fun _ => mem_univ _)))).continuousOn

lemma doldAffineChart_exists_mem (m n : ℕ) (p : DoldManifold m n) :
    ∃ ij : Fin (m + 1) × Fin (n + 1), p ∈ (doldAffineChart m n ij.1 ij.2).source := by
  obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
  obtain ⟨i, hi⟩ := rpAffineChart_exists_mem m (rpProj m x)
  obtain ⟨j, hj⟩ := cpAffineChart_exists_mem n q
  exact ⟨(i, j), hi, hj⟩

instance instChartedSpaceDoldManifold (m n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (m + 2 * n))) (DoldManifold m n) where
  atlas := Set.range fun ij : Fin (m + 1) × Fin (n + 1) => doldAffineChart m n ij.1 ij.2
  chartAt p := let ij := Classical.choose (doldAffineChart_exists_mem m n p); doldAffineChart m n ij.1 ij.2
  mem_chart_source p := Classical.choose_spec (doldAffineChart_exists_mem m n p)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- `DoldManifold m n` is a real-analytic (hence `C^∞`) `(m + 2n)`-manifold without boundary. -/
instance instIsManifoldDoldManifold (m n : ℕ) :
    IsManifold (𝓡 (m + 2 * n)) ω (DoldManifold m n) := by
  refine isManifold_of_contDiffOn (𝓡 (m + 2 * n)) ω (DoldManifold m n) ?_
  rintro _ _ ⟨⟨i₁, j₁⟩, rfl⟩ ⟨⟨i₂, j₂⟩, rfl⟩
  let fRP := (rpAffineChart m i₁).symm.trans (rpAffineChart m i₂)
  let fCP := (cpAffineChart n j₁).symm.trans (cpAffineChart n j₂)
  have hRP_smooth : ContDiffOn ℝ ω fRP fRP.source := by
    have h1 : rpAffineChart m i₁ ∈ atlas (EuclideanSpace ℝ (Fin m)) (RealProjManifold m) := ⟨i₁, rfl⟩
    have h2 : rpAffineChart m i₂ ∈ atlas (EuclideanSpace ℝ (Fin m)) (RealProjManifold m) := ⟨i₂, rfl⟩
    have h := (StructureGroupoid.compatible (contDiffGroupoid ω (𝓡 m)) h1 h2).1
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, fRP] using h
  have hCP_smooth : ContDiffOn ℝ ω fCP fCP.source := by
    have h1 : cpAffineChart n j₁ ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨j₁, rfl⟩
    have h2 : cpAffineChart n j₂ ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨j₂, rfl⟩
    have h := (StructureGroupoid.compatible (contDiffGroupoid ω (𝓡 (2 * n))) h1 h2).1
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, fCP] using h
  intro v hv
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.comp_id, Function.id_comp] at hv ⊢
  let yw := (finAddCLE m (2 * n)).symm v
  have hsrc : (rpNormLift m i₁ yw.1).1 i₂ ≠ 0 ∧ cpChartInvFun n j₁ yw.2 ∈ cpChartSource n j₂ := hv.2
  have hRP_mem : yw.1 ∈ fRP.source := ⟨mem_univ _, hsrc.1⟩
  have hCP_mem : yw.2 ∈ fCP.source := ⟨mem_univ _, hsrc.2⟩
  have hRP_at : ContDiffAt ℝ ω (fun u => fRP ((finAddCLE m (2 * n)).symm u).1) v :=
    ((hRP_smooth yw.1 hRP_mem).contDiffAt (fRP.open_source.mem_nhds hRP_mem)).comp v
      (contDiffAt_fst.comp v (finAddCLE m (2 * n)).symm.contDiff.contDiffAt)
  have hCP_at : ContDiffAt ℝ ω (fun u => fCP ((finAddCLE m (2 * n)).symm u).2) v :=
    ((hCP_smooth yw.2 hCP_mem).contDiffAt (fCP.open_source.mem_nhds hCP_mem)).comp v
      (contDiffAt_snd.comp v (finAddCLE m (2 * n)).symm.contDiff.contDiffAt)
  have hcoord_cont : Continuous (fun u : EuclideanSpace ℝ (Fin (m + 2 * n)) =>
      (rpNormLift m i₁ ((finAddCLE m (2 * n)).symm u).1).1 i₂) :=
    (EuclideanSpace.proj i₂).continuous.comp (continuous_subtype_val.comp
      ((continuous_rpNormLift m i₁).comp (continuous_fst.comp (finAddCLE m (2 * n)).symm.continuous)))
  rcases lt_or_gt_of_ne hsrc.1 with hneg | hpos
  · have hopen : IsOpen {u | (rpNormLift m i₁ ((finAddCLE m (2 * n)).symm u).1).1 i₂ < 0} :=
      isOpen_lt hcoord_cont continuous_const
    have hsmooth : ContDiffAt ℝ ω (fun u => finAddCLE m (2 * n)
        (fRP ((finAddCLE m (2 * n)).symm u).1, realConjEquiv n (fCP ((finAddCLE m (2 * n)).symm u).2))) v :=
      (finAddCLE m (2 * n)).contDiff.contDiffAt.comp v
        (hRP_at.prodMk ((realConjEquiv n).toContinuousLinearEquiv.contDiff.contDiffAt.comp v hCP_at))
    refine (hsmooth.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen.mem_nhds hneg] with u hu
    change (if 0 < (rpNormLift m i₁ _).1 i₂ then _ else if (rpNormLift m i₁ _).1 i₂ < 0 then _ else _) = _
    rw [if_neg (by linarith), if_pos hu, cpChartToFun_cpConj]; rfl
  · have hopen : IsOpen {u | 0 < (rpNormLift m i₁ ((finAddCLE m (2 * n)).symm u).1).1 i₂} :=
      isOpen_lt continuous_const hcoord_cont
    have hsmooth : ContDiffAt ℝ ω (fun u => finAddCLE m (2 * n)
        (fRP ((finAddCLE m (2 * n)).symm u).1, fCP ((finAddCLE m (2 * n)).symm u).2)) v :=
      (finAddCLE m (2 * n)).contDiff.contDiffAt.comp v (hRP_at.prodMk hCP_at)
    refine (hsmooth.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hopen.mem_nhds hpos] with u hu
    change (if 0 < (rpNormLift m i₁ _).1 i₂ then _ else if _ then _ else _) = _
    rw [if_pos hu]; rfl

instance instBoundarylessDoldManifold (m n : ℕ) :
    BoundarylessManifold (𝓡 (m + 2 * n)) (DoldManifold m n) := inferInstance

/-- Smooth closed Dold manifold `P(m, n)` packaged as a `HausdorffSingularManifold`. -/
def doldHausdorffManifold (m n : ℕ) :
    HausdorffSingularManifold.{0} PUnit.{1} ∞ (𝓡 (m + 2 * n)) where
  M := DoldManifold m n
  f := fun _ => PUnit.unit
  hf := continuous_const

/-! ### 3. Canonical Maps Between `P(m, n)`, `ℝℙ^m`, and `ℂℙ^n` -/

/-- Base bundle projection `π : P(m, n) → ℝℙ^m`, `[x, q] ↦ [x]`. -/
def doldBaseProj (m n : ℕ) : C(DoldManifold m n, RealProjManifold m) :=
  ⟨Quotient.lift (fun xp => rpProj m xp.1) fun a b h => by
      rcases h with rfl | rfl
      · rfl
      · exact rpProj_neg m b.1,
    (isQuotientMap_doldProj m n).continuous_iff.mpr ((continuous_rpProj m).comp continuous_fst)⟩

/-- Base section `j : ℝℙ^m → P(m, n)`, `[x] ↦ [x, [e_0]]`. -/
def doldZeroIncl (m n : ℕ) : C(RealProjManifold m, DoldManifold m n) :=
  ⟨Quotient.lift (fun x => doldProj m n (x, cpBasepoint n)) fun x y h => by
      rcases h with rfl | rfl
      · rfl
      · rw [← doldProj_inv m n (y, cpBasepoint n)]
        dsimp only [doldInv]
        rw [cpConj_basepoint],
    (isQuotientMap_rpProj m).continuous_iff.mpr
      ((continuous_doldProj m n).comp (continuous_id.prodMk continuous_const))⟩

lemma doldBaseProj_comp_zeroIncl (m n : ℕ) (p : RealProjManifold m) :
    doldBaseProj m n (doldZeroIncl m n p) = p :=
  Quotient.inductionOn p fun _ => rfl

/-- Zero-padding map `ℂ^{n+1} → ℂ^{n+2}` inserting `0` at index `0`. -/
def complexZeroCons {n : ℕ} (w : EuclideanSpace ℂ (Fin (n + 1))) : EuclideanSpace ℂ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons (0 : ℂ) fun j => w j)

lemma norm_complexZeroCons {n : ℕ} (w : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖complexZeroCons w‖ = ‖w‖ := by
  have hsq : ‖complexZeroCons w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [complexZeroCons]
  nlinarith [norm_nonneg (complexZeroCons w), norm_nonneg w]

/-- Step inclusion `ℂℙ^n → ℂℙ^{n+1}`, `[z] ↦ [0, z]`. -/
def cpStepIncl (n : ℕ) : C(ComplexProjManifold n, ComplexProjManifold (n + 1)) :=
  ⟨Quotient.lift (fun z : ComplexSphere n => cpProj (n + 1) ⟨complexZeroCons z.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_complexZeroCons]; exact norm_eq_of_mem_sphere z⟩)
    fun z w ⟨u, hu⟩ => cpProj_eq_iff.mpr ⟨u, PiLp.ext fun k => Fin.cases (by simp [complexZeroCons])
      (fun j => congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v j) hu) k⟩,
    (isQuotientMap_cpProj n).continuous_iff.mpr <| (continuous_cpProj (n + 1)).comp <|
      Continuous.subtype_mk ((piToComplexEuclid (n + 2)).continuous.comp <| continuous_pi fun k =>
        Fin.cases continuous_const (fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_subtype_val) k) _⟩

lemma cpStepIncl_cpConj (n : ℕ) (q : ComplexProjManifold n) :
    cpStepIncl n (cpConj n q) = cpConj (n + 1) (cpStepIncl n q) :=
  Quotient.inductionOn q fun z => congrArg (cpProj (n + 1)) (Subtype.ext (PiLp.ext fun k =>
    Fin.cases (by simp [complexZeroCons, complexSphereConj]) (fun _ => rfl) k))

/-- Step inclusion `z_0 : P(m, n) → P(m, n + 1)`, `[x, [z]] ↦ [x, [0, z]]`. -/
def doldStepIncl (m n : ℕ) : C(DoldManifold m n, DoldManifold m (n + 1)) :=
  ⟨Quotient.lift (fun xp => doldProj m (n + 1) (xp.1, cpStepIncl n xp.2)) fun a b h => by
      rcases h with rfl | rfl
      · rfl
      · change doldProj m (n + 1) (-b.1, cpStepIncl n (cpConj n b.2)) = _
        rw [cpStepIncl_cpConj]; exact doldProj_inv m (n + 1) (b.1, cpStepIncl n b.2),
    (isQuotientMap_doldProj m n).continuous_iff.mpr
      ((continuous_doldProj m (n + 1)).comp (continuous_fst.prodMk ((cpStepIncl n).continuous.comp continuous_snd)))⟩

/-- Fiber inclusion `i_fiber : ℂℙ^n → P(m, n)`, `q ↦ [e_0, q]`. -/
def doldFiberIncl (m n : ℕ) : C(ComplexProjManifold n, DoldManifold m n) :=
  ⟨fun q => doldProj m n (smoothSphereBasepoint m, q),
    (continuous_doldProj m n).comp (continuous_const.prodMk continuous_id)⟩

/-- Homeomorphism `P(m, 0) ≃ₜ ℝℙ^m`. -/
def doldZeroHomeomorphRP (m : ℕ) : DoldManifold m 0 ≃ₜ RealProjManifold m where
  toFun := doldBaseProj m 0
  invFun := doldZeroIncl m 0
  left_inv p := Quotient.inductionOn p fun ⟨x, q⟩ => by
    have hq : q = cpBasepoint 0 := cpZeroHomeomorphPUnit.injective rfl
    rw [hq]; rfl
  right_inv := doldBaseProj_comp_zeroIncl m 0
  continuous_toFun := (doldBaseProj m 0).continuous
  continuous_invFun := (doldZeroIncl m 0).continuous


/-- Non-vacuous sanity check: `P(1, 2)` is a compact Hausdorff smooth 5-manifold with
at least two distinct points. -/
theorem doldManifold_sanity :
    Nontrivial (DoldManifold 1 2) ∧
    (doldBaseProj 1 2 (doldZeroIncl 1 2 (rpBasepoint 1)) = rpBasepoint 1) := by
  refine ⟨?_, doldBaseProj_comp_zeroIncl 1 2 (rpBasepoint 1)⟩
  let e0 : ComplexSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e1 : ComplexSphere 2 := ⟨EuclideanSpace.single 1 1, by simp⟩
  refine ⟨doldProj 1 2 (smoothSphereBasepoint 1, cpProj 2 e0),
    doldProj 1 2 (smoothSphereBasepoint 1, cpProj 2 e1), fun h => ?_⟩
  rcases doldProj_eq_iff.mp h with heq | hinv
  · have hq := congrArg Prod.snd heq
    obtain ⟨u, hu⟩ := cpProj_eq_iff.mp hq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) hu
    simp [e0, e1, Circle.coe_ne_zero u] at h0
  · exact antipodalSphereDiffeomorph_fixedPointFree 1 (smoothSphereBasepoint 1)
      (congrArg Prod.fst hinv).symm

end SymmetryPhysics.Topology.GeometricBordism.Dold
