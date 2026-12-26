/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LocalEuclideanHomotopy
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Open Cover, Deformation Retractions, and Degree-2 Attaching Map on `RealProjManifold 2`

This module decomposes the smooth real projective plane `RealProjManifold 2` into the
standard two-set open cover `(rp2U, rp2V)`:
1. `rp2U = rpChartSource 2 2 = {[x] | x_2 ≠ 0}` is homeomorphic to `ℝ²` via `rpAffineChart 2 2`
   and hence contractible.
2. `rp2V = rpChartSource 2 0 ∪ rpChartSource 2 1 = {[x] | x_0 ≠ 0 ∨ x_1 ≠ 0}` has a deformation
   retraction onto `RealProjManifold 1`, which is homeomorphic to `SmoothSphere 1` via the
   algebraic squaring map `sqSphere1 (a, b) = (a² - b², 2ab)`.
3. `rp2U ∩ rp2V` is homeomorphic to `ℝ² \ {0}` and has a deformation retraction onto
   `SmoothSphere 1`.
4. Under these homotopy equivalences, the inclusion `rp2U ∩ rp2V ↪ rp2V` is identified on the nose
   with `sqSphere1 : SmoothSphere 1 → SmoothSphere 1`.
-/

noncomputable section

open CategoryTheory Metric Set Function Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

/-! ### 1. Open Cover `(rp2U, rp2V)` of `RealProjManifold 2` -/

/-- Affine chart neighborhood `U = {[x] ∈ ℝℙ² | x_2 ≠ 0}`. -/
def rp2U : Set (RealProjManifold 2) := rpChartSource 2 2

/-- Complementary open neighborhood `V = {[x] ∈ ℝℙ² | x_0 ≠ 0 ∨ x_1 ≠ 0}`. -/
def rp2V : Set (RealProjManifold 2) := rpChartSource 2 0 ∪ rpChartSource 2 1

lemma isOpen_rp2U : IsOpen rp2U := isOpen_rpChartSource 2 2

lemma isOpen_rp2V : IsOpen rp2V :=
  (isOpen_rpChartSource 2 0).union (isOpen_rpChartSource 2 1)

lemma mem_rp2U_iff (x : SmoothSphere 2) : rpProj 2 x ∈ rp2U ↔ x.1 2 ≠ 0 := Iff.rfl

lemma mem_rp2V_iff (x : SmoothSphere 2) :
    rpProj 2 x ∈ rp2V ↔ x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 := Iff.rfl

lemma rp2U_union_rp2V : rp2U ∪ rp2V = Set.univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  change rpProj 2 x ∈ rp2U ∨ rpProj 2 x ∈ rp2V
  rw [mem_rp2U_iff, mem_rp2V_iff]
  have hx : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  by_contra h
  push Not at h
  apply hx
  ext i
  fin_cases i
  · exact h.2.1
  · exact h.2.2
  · exact h.1

/-- Explicit homeomorphism `rp2U ≃ₜ ℝ²` from the standard affine chart `rpAffineChart 2 2`. -/
def rp2UHomeomorph : ↥rp2U ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := rpChartToFun 2 2 p.1
  invFun y := ⟨rpChartInvFun 2 2 y, by
    change (rpNormLift 2 2 y).1 2 ≠ 0
    have hne : ‖rpLiftVec 2 2 y‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 2 y)
    simp [rpNormLift, hne]⟩
  left_inv p := Subtype.ext (rpChart_left_inv 2 2 p.2)
  right_inv y := rpChart_right_inv 2 2 y
  continuous_toFun := (continuousOn_rpChartToFun 2 2).domRestrict
  continuous_invFun := Continuous.subtype_mk
    ((continuous_rpProj 2).comp (continuous_rpNormLift 2 2)) fun y => by
      change (rpNormLift 2 2 y).1 2 ≠ 0
      have hne : ‖rpLiftVec 2 2 y‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 2 y)
      simp [rpNormLift, hne]

/-- `rp2U` is contractible. -/
lemma rp2U_isContractible : IsContractible ↥rp2U :=
  IsContractible.of_homeomorph rp2UHomeomorph (euclidean_isContractible 2)

/-! ### 2. Algebraic Squaring Homeomorphism `RealProjManifold 1 ≃ₜ SmoothSphere 1` -/

lemma norm_sq_sphere1 (x : SmoothSphere 1) : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
  have h2 := congrArg (· ^ 2) h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
  simpa [sq_abs] using h2

/-- Degree-2 squaring map `(a, b) ↦ (a² - b², 2ab)` on `SmoothSphere 1`. -/
def sqSphere1 (x : SmoothSphere 1) : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![((x.1 0) ^ 2 - (x.1 1) ^ 2), 2 * x.1 0 * x.1 1], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ((x.1 0) ^ 2 - (x.1 1) ^ 2) ^ 2 + (2 * x.1 0 * x.1 1) ^ 2 = 1 := by
      have h := norm_sq_sphere1 x
      nlinarith
    have hnorm : ‖WithLp.toLp 2 ![((x.1 0) ^ 2 - (x.1 1) ^ 2), 2 * x.1 0 * x.1 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((x.1 0) ^ 2 - (x.1 1) ^ 2), 2 * x.1 0 * x.1 1])]⟩

@[simp] lemma sqSphere1_coord0 (x : SmoothSphere 1) :
    (sqSphere1 x).1 0 = (x.1 0) ^ 2 - (x.1 1) ^ 2 := rfl

@[simp] lemma sqSphere1_coord1 (x : SmoothSphere 1) :
    (sqSphere1 x).1 1 = 2 * x.1 0 * x.1 1 := rfl

lemma continuous_sqSphere1 : Continuous sqSphere1 := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun x : SmoothSphere 1 => x.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hc1 : Continuous (fun x : SmoothSphere 1 => x.1 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hc0.pow 2).sub (hc1.pow 2)
  · exact (continuous_const.mul hc0).mul hc1

/-- `sqSphere1` as a morphism in `TopCat.{0}`. -/
def sqSphere1Hom : TopCat.of (SmoothSphere 1) ⟶ TopCat.of (SmoothSphere 1) :=
  TopCat.ofHom ⟨sqSphere1, continuous_sqSphere1⟩

lemma sqSphere1_neg (x : SmoothSphere 1) : sqSphere1 (-x) = sqSphere1 x := by
  apply Subtype.ext; apply PiLp.ext; intro i
  fin_cases i <;> simp [sqSphere1]

lemma sqSphere1_eq_iff {x y : SmoothSphere 1} :
    sqSphere1 x = sqSphere1 y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h0 : (x.1 0) ^ 2 - (x.1 1) ^ 2 = (y.1 0) ^ 2 - (y.1 1) ^ 2 :=
      congrArg (fun z : SmoothSphere 1 => z.1 0) h
    have h1 : 2 * x.1 0 * x.1 1 = 2 * y.1 0 * y.1 1 :=
      congrArg (fun z : SmoothSphere 1 => z.1 1) h
    have hx := norm_sq_sphere1 x
    have hy := norm_sq_sphere1 y
    have ha2 : (x.1 0) ^ 2 = (y.1 0) ^ 2 := by linarith
    have hb2 : (x.1 1) ^ 2 = (y.1 1) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha | ha
    · by_cases h0ne : y.1 0 = 0
      · have hx0 : x.1 0 = 0 := by rw [ha, h0ne]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb | hb
        · left; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [ha, hb]
        · right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [hx0, h0ne, hb]
      · have hb : x.1 1 = y.1 1 := by
          have : 2 * y.1 0 * (x.1 1 - y.1 1) = 0 := by rw [ha] at h1; linarith
          rcases mul_eq_zero.mp this with h2 | hsub
          · exact absurd (by linarith : y.1 0 = 0) h0ne
          · linarith
        left; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [ha, hb]
    · by_cases h0ne : y.1 0 = 0
      · have hx0 : x.1 0 = 0 := by rw [ha, h0ne, neg_zero]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb | hb
        · left; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [hx0, h0ne, hb]
        · right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [hx0, h0ne, hb]
      · have hb : x.1 1 = -y.1 1 := by
          have : 2 * y.1 0 * (x.1 1 + y.1 1) = 0 := by rw [ha] at h1; linarith
          rcases mul_eq_zero.mp this with h2 | hadd
          · exact absurd (by linarith : y.1 0 = 0) h0ne
          · linarith
        right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [ha, hb]
  · rintro (rfl | rfl)
    · rfl
    · exact sqSphere1_neg y

lemma sqSphere1_surjective : Surjective sqSphere1 := by
  intro w
  have hw := norm_sq_sphere1 w
  have hu_le : w.1 0 ≤ 1 := by nlinarith [sq_nonneg (w.1 1)]
  have hu_ge : -1 ≤ w.1 0 := by nlinarith [sq_nonneg (w.1 1)]
  let a : ℝ := Real.sqrt ((1 + w.1 0) / 2)
  let b : ℝ := if 0 ≤ w.1 1 then Real.sqrt ((1 - w.1 0) / 2) else -Real.sqrt ((1 - w.1 0) / 2)
  have ha2 : a ^ 2 = (1 + w.1 0) / 2 := Real.sq_sqrt (by linarith)
  have h1m : (0 : ℝ) ≤ (1 - w.1 0) / 2 := by linarith
  have hb2 : b ^ 2 = (1 - w.1 0) / 2 := by
    dsimp only [b]
    split_ifs
    · exact Real.sq_sqrt h1m
    · rw [neg_sq, Real.sq_sqrt h1m]
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by linarith
  let x : SmoothSphere 1 := ⟨WithLp.toLp 2 ![a, b], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnorm : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact hab_sq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]⟩
  refine ⟨x, Subtype.ext <| PiLp.ext fun i => ?_⟩
  fin_cases i
  · change a ^ 2 - b ^ 2 = w.1 0; linarith
  · change 2 * a * b = w.1 1
    have hprod_sq : (2 * a * b) ^ 2 = (w.1 1) ^ 2 := by
      have : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      rw [this, ha2, hb2]; nlinarith
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    dsimp only [b] at hprod_sq ⊢
    split_ifs at hprod_sq ⊢ with h1
    · have hnn : 0 ≤ 2 * a * Real.sqrt ((1 - w.1 0) / 2) := by positivity
      nlinarith [hprod_sq, hnn, h1]
    · have hle : 2 * a * (-Real.sqrt ((1 - w.1 0) / 2)) ≤ 0 := by
        have : 0 ≤ 2 * a * Real.sqrt ((1 - w.1 0) / 2) := by positivity
        linarith
      nlinarith [hprod_sq, hle, h1]

/-- Explicit homeomorphism `RealProjManifold 1 ≃ₜ SmoothSphere 1` induced by `sqSphere1`. -/
def rp1HomeomorphSphere1 : RealProjManifold 1 ≃ₜ SmoothSphere 1 := by
  let f : RealProjManifold 1 → SmoothSphere 1 :=
    Quotient.lift sqSphere1 fun x y h => sqSphere1_eq_iff.mpr h
  have hf_cont : Continuous f := (isQuotientMap_rpProj 1).continuous_iff.mpr continuous_sqSphere1
  have hf_bij : Bijective f := by
    refine ⟨fun p q hpq => ?_, fun w => ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      exact rpProj_eq_iff.mpr (sqSphere1_eq_iff.mp hpq)
    · obtain ⟨x, rfl⟩ := sqSphere1_surjective w
      exact ⟨rpProj 1 x, rfl⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

@[simp] lemma rp1HomeomorphSphere1_mk (x : SmoothSphere 1) :
    rp1HomeomorphSphere1 (rpProj 1 x) = sqSphere1 x := rfl

/-! ### 3. Deformation Retraction of `rp2V` onto `RealProjManifold 1` -/

/-- Open quotient map from `{x ∈ S² | x_0 ≠ 0 ∨ x_1 ≠ 0}` onto `rp2V`. -/
private def s2V : Set (SmoothSphere 2) := rpProj 2 ⁻¹' rp2V

private def qV : ↥s2V → ↥rp2V := fun x => ⟨rpProj 2 x.1, x.2⟩

private lemma isOpenQuotientMap_qV : IsOpenQuotientMap qV := by
  refine ⟨fun ⟨p, hp⟩ => ?_,
    Continuous.subtype_mk ((continuous_rpProj 2).comp continuous_subtype_val) _,
    fun U hU => ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    exact ⟨⟨x, hp⟩, rfl⟩
  · rw [isOpen_induced_iff] at hU ⊢
    obtain ⟨W, hW, hWU⟩ := hU
    have hWs : IsOpen (W ∩ s2V) := hW.inter (isOpen_rp2V.preimage (continuous_rpProj 2))
    refine ⟨rpProj 2 '' (W ∩ s2V), isOpenMap_rpProj 2 _ hWs, ?_⟩
    ext ⟨p, hp⟩
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨x, ⟨hxW, hxs⟩, hpx⟩
      refine ⟨⟨x, hxs⟩, ?_, Subtype.ext hpx⟩
      rw [← hWU]; exact hxW
    · rintro ⟨⟨x, hxs⟩, hxU, hpx⟩
      rw [← hWU] at hxU
      exact ⟨x, ⟨hxU, hxs⟩, congrArg Subtype.val hpx⟩

/-- First two coordinates `(x_0, x_1) ∈ ℝ²` of a point `x ∈ S²`. -/
private def head2 (x : SmoothSphere 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.1 0, x.1 1]

private lemma head2_ne_zero {x : SmoothSphere 2} (hx : rpProj 2 x ∈ rp2V) : head2 x ≠ 0 := by
  intro h
  rcases hx with h0 | h1
  · exact h0 (by simpa [head2] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
  · exact h1 (by simpa [head2] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

private lemma continuous_head2 : Continuous head2 := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val

/-- Equatorial embedding `S¹ ↪ S²`, `(a, b) ↦ (a, b, 0)`. -/
private def emb1To2 (x : SmoothSphere 1) : SmoothSphere 2 :=
  ⟨WithLp.toLp 2 ![x.1 0, x.1 1, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have h : ‖WithLp.toLp 2 ![x.1 0, x.1 1, 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa using norm_sq_sphere1 x
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 0, x.1 1, 0])]⟩

/-- Inclusion `RealProjManifold 1 ↪ rp2V` sending `[(a, b)] ↦ [(a, b, 0)]`. -/
def rp1ToV : TopCat.of (RealProjManifold 1) ⟶ TopCat.of ↥rp2V := by
  have hemb_mem : ∀ x : SmoothSphere 1, rpProj 2 (emb1To2 x) ∈ rp2V := by
    intro x; rw [mem_rp2V_iff]; by_contra h; push Not at h
    have hx := norm_sq_sphere1 x
    have h0 : x.1 0 = 0 := h.1
    have h1 : x.1 1 = 0 := h.2
    rw [h0, h1] at hx; norm_num at hx
  have hemb_cont : Continuous emb1To2 := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    · exact continuous_const
  let g : RealProjManifold 1 → ↥rp2V :=
    Quotient.lift (fun x => ⟨rpProj 2 (emb1To2 x), hemb_mem x⟩) fun x y h => by
      apply Subtype.ext; apply rpProj_eq_iff.mpr
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [emb1To2]
  exact TopCat.ofHom ⟨g, (isQuotientMap_rpProj 1).continuous_iff.mpr
    (Continuous.subtype_mk ((continuous_rpProj 2).comp hemb_cont) _)⟩

/-- Retraction `rp2V → RealProjManifold 1` sending `[(x_0, x_1, x_2)] ↦ [(x_0, x_1)/‖(x_0, x_1)‖]`. -/
def vToRP1 : TopCat.of ↥rp2V ⟶ TopCat.of (RealProjManifold 1) := by
  classical
  let fRaw : SmoothSphere 2 → RealProjManifold 1 := fun x =>
    if hx : rpProj 2 x ∈ rp2V then
      rpProj 1 ⟨‖head2 x‖⁻¹ • head2 x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (head2_ne_zero hx))]⟩
    else rpBasepoint 1
  have hinv : ∀ x y : SmoothSphere 2, antipodalSetoid 2 x y → fRaw x = fRaw y := by
    intro x y h; rcases h with rfl | rfl
    · rfl
    · have hmem : rpProj 2 (-y) ∈ rp2V ↔ rpProj 2 y ∈ rp2V := by rw [rpProj_neg]
      dsimp only [fRaw]
      by_cases hy : rpProj 2 y ∈ rp2V
      · have hny : rpProj 2 (-y) ∈ rp2V := hmem.mpr hy
        rw [dif_pos hny, dif_pos hy]
        apply rpProj_eq_iff.mpr; right; apply Subtype.ext
        change ‖head2 (-y)‖⁻¹ • head2 (-y) = -(‖head2 y‖⁻¹ • head2 y)
        have hh : head2 (-y) = -head2 y := by apply PiLp.ext; intro i; fin_cases i <;> simp [head2]
        rw [hh, norm_neg, smul_neg]
      · rw [dif_neg (mt hmem.mp hy), dif_neg hy]
  let g : ↥rp2V → RealProjManifold 1 := fun p => Quotient.lift fRaw hinv p.1
  have hg_cont : Continuous g := by
    rw [isOpenQuotientMap_qV.isQuotientMap.continuous_iff]
    have hcomp : g ∘ qV = fun x : ↥s2V =>
        rpProj 1 ⟨‖head2 x.1‖⁻¹ • head2 x.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (head2_ne_zero x.2))]⟩ := by
      funext x; change fRaw x.1 = _; dsimp only [fRaw]; split_ifs with h
      · rfl
      · exact absurd x.2 h
    rw [hcomp]
    refine (continuous_rpProj 1).comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_norm.comp (continuous_head2.comp continuous_subtype_val)).inv₀
      (fun x => norm_ne_zero_iff.mpr (head2_ne_zero x.2))).smul
      (continuous_head2.comp continuous_subtype_val)
  exact TopCat.ofHom ⟨g, hg_cont⟩

lemma rp1ToV_comp_vToRP1 : rp1ToV ≫ vToRP1 = 𝟙 (TopCat.of (RealProjManifold 1)) := by
  classical
  ext p
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  change (if hx : rpProj 2 (emb1To2 x) ∈ rp2V then
    rpProj 1 ⟨‖head2 (emb1To2 x)‖⁻¹ • head2 (emb1To2 x), _⟩ else rpBasepoint 1) = rpProj 1 x
  split_ifs with hx
  · apply rpProj_eq_iff.mpr; left; apply Subtype.ext
    change ‖head2 (emb1To2 x)‖⁻¹ • head2 (emb1To2 x) = x.1
    have hh : head2 (emb1To2 x) = x.1 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [head2, emb1To2]
    have hnx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
    rw [hh, hnx, inv_one, one_smul]
  · exfalso; apply hx
    rw [mem_rp2V_iff]; by_contra h; push Not at h
    have hsq := norm_sq_sphere1 x; have h0 : x.1 0 = 0 := h.1; have h1 : x.1 1 = 0 := h.2
    rw [h0, h1] at hsq; norm_num at hsq

/-- Deformation retraction homotopy `vToRP1 ≫ rp1ToV ≃ 𝟙 rp2V`. -/
def rp2VRetractHomotopy : TopCat.Homotopy (vToRP1 ≫ rp1ToV) (𝟙 (TopCat.of ↥rp2V)) := by
  classical
  let scaleVec (t : unitInterval) (x : SmoothSphere 2) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![x.1 0, x.1 1, (t : ℝ) * x.1 2]
  have hne : ∀ (t : unitInterval) (x : ↥s2V), scaleVec t x.1 ≠ 0 := fun t x h => by
    rcases x.2 with h0 | h1
    · exact h0 (by simpa [scaleVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
    · exact h1 (by simpa [scaleVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)
  let hRaw (t : unitInterval) (x : SmoothSphere 2) : RealProjManifold 2 :=
    if hx : rpProj 2 x ∈ rp2V then
      rpProj 2 ⟨‖scaleVec t x‖⁻¹ • scaleVec t x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne t ⟨x, hx⟩))]⟩
    else rpProj 2 x
  have hmem : ∀ (t : unitInterval) (x : SmoothSphere 2),
      rpProj 2 x ∈ rp2V → hRaw t x ∈ rp2V := fun t x hx => by
    dsimp only [hRaw]; rw [dif_pos hx]
    have hinv : ‖scaleVec t x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hne t ⟨x, hx⟩))
    rcases hx with h0 | h1
    · exact Or.inl (by change ‖scaleVec t x‖⁻¹ * x.1 0 ≠ 0; exact mul_ne_zero hinv h0)
    · exact Or.inr (by change ‖scaleVec t x‖⁻¹ * x.1 1 ≠ 0; exact mul_ne_zero hinv h1)
  have hinv : ∀ (t : unitInterval) (x y : SmoothSphere 2),
      antipodalSetoid 2 x y → hRaw t x = hRaw t y := fun t x y h => by
    rcases h with rfl | rfl
    · rfl
    · have hm : rpProj 2 (-y) ∈ rp2V ↔ rpProj 2 y ∈ rp2V := by rw [rpProj_neg]
      dsimp only [hRaw]
      by_cases hy : rpProj 2 y ∈ rp2V
      · rw [dif_pos (hm.mpr hy), dif_pos hy]
        apply rpProj_eq_iff.mpr; right; apply Subtype.ext
        change ‖scaleVec t (-y)‖⁻¹ • scaleVec t (-y) = -(‖scaleVec t y‖⁻¹ • scaleVec t y)
        have hs : scaleVec t (-y) = -scaleVec t y := by
          apply PiLp.ext; intro i; fin_cases i <;> simp [scaleVec]
        rw [hs, norm_neg, smul_neg]
      · rw [dif_neg (mt hm.mp hy), dif_neg hy, rpProj_neg]
  let Hfun : unitInterval × ↥rp2V → ↥rp2V := fun p =>
    ⟨Quotient.lift (hRaw p.1) (hinv p.1) p.2.1, by
      obtain ⟨x, hx⟩ := Quotient.mk_surjective p.2.1
      have hp : rpProj 2 x ∈ rp2V := by change Quotient.mk _ x ∈ rp2V; rw [hx]; exact p.2.2
      rw [← hx]; exact hmem p.1 x hp⟩
  have hHcont : Continuous Hfun := by
    have hqprod : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) qV) :=
      IsOpenQuotientMap.prodMap (Homeomorph.refl unitInterval).isOpenQuotientMap isOpenQuotientMap_qV
    rw [hqprod.isQuotientMap.continuous_iff]
    have hcomp : Hfun ∘ Prod.map id qV = fun p : unitInterval × ↥s2V =>
        ⟨rpProj 2 ⟨‖scaleVec p.1 p.2.1‖⁻¹ • scaleVec p.1 p.2.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p.1 p.2))]⟩,
          by
            have hm := hmem p.1 p.2.1 p.2.2
            dsimp only [hRaw] at hm
            split_ifs at hm with h
            · exact hm
            · exact absurd p.2.2 h⟩ := by
      funext ⟨t, x⟩; apply Subtype.ext; change hRaw t x.1 = _; dsimp only [hRaw]
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    rw [hcomp]
    have hsc : Continuous (fun p : unitInterval × ↥s2V => scaleVec p.1 p.2.1) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      have hv : Continuous (fun p : unitInterval × ↥s2V => p.2.1.1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hv
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hv
      · exact (continuous_subtype_val.comp continuous_fst).mul
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hv)
    refine Continuous.subtype_mk ((continuous_rpProj 2).comp (Continuous.subtype_mk ?_ _)) _
    exact ((continuous_norm.comp hsc).inv₀
      (fun p => norm_ne_zero_iff.mpr (hne p.1 p.2))).smul hsc
  refine
    { toFun := Hfun
      continuous_toFun := hHcont
      map_zero_left := fun p => ?_
      map_one_left := fun p => ?_ }
  · obtain ⟨⟨x, hx⟩, rfl⟩ := isOpenQuotientMap_qV.surjective p
    have hx' : rpProj 2 x ∈ rp2V := hx
    apply Subtype.ext
    change hRaw 0 x = (rp1ToV (vToRP1 ⟨rpProj 2 x, hx'⟩)).1
    dsimp only [hRaw]; rw [dif_pos hx']
    have hnorm : ‖scaleVec 0 x‖ = ‖head2 x‖ := by
      have hsq : ‖scaleVec 0 x‖ ^ 2 = ‖head2 x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]; simp [scaleVec, head2]
      nlinarith [norm_nonneg (scaleVec 0 x), norm_nonneg (head2 x)]
    change rpProj 2 _ = (rp1ToV (if h : rpProj 2 x ∈ rp2V then rpProj 1 _ else _)).1
    rw [dif_pos hx']
    apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
    fin_cases i
    · change ‖scaleVec 0 x‖⁻¹ * x.1 0 = ‖head2 x‖⁻¹ * x.1 0; rw [hnorm]
    · change ‖scaleVec 0 x‖⁻¹ * x.1 1 = ‖head2 x‖⁻¹ * x.1 1; rw [hnorm]
    · change ‖scaleVec 0 x‖⁻¹ * ((0 : ℝ) * x.1 2) = 0; simp
  · obtain ⟨⟨x, hx⟩, rfl⟩ := isOpenQuotientMap_qV.surjective p
    have hx' : rpProj 2 x ∈ rp2V := hx
    apply Subtype.ext
    change hRaw 1 x = rpProj 2 x
    dsimp only [hRaw]; rw [dif_pos hx']
    have hsc : scaleVec 1 x = x.1 := by apply PiLp.ext; intro i; fin_cases i <;> simp [scaleVec]
    have hnx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
    apply rpProj_eq_iff.mpr; left; apply Subtype.ext
    change ‖scaleVec 1 x‖⁻¹ • scaleVec 1 x = x.1
    rw [hsc, hnx, inv_one, one_smul]

/-- Mod-2 singular homology isomorphism `H_k(rp2V; 𝔽₂) ≅ H_k(S¹; 𝔽₂)`. -/
def HMod2RP2VIsoSphere1 (k : ℕ) :
    (HMod2 k).obj (TopCat.of ↥rp2V) ≅ (HMod2 k).obj (TopCat.of (SmoothSphere 1)) :=
  (HMod2IsoOfHomotopyEquiv vToRP1 rp1ToV rp2VRetractHomotopy
    (by rw [rp1ToV_comp_vToRP1]; exact TopCat.Homotopy.refl _) k) ≪≫
    (HMod2 k).mapIso (homeomorphToTopCatIso rp1HomeomorphSphere1)

/-! ### 4. Intersection `rp2U ∩ rp2V ≃ₜ ℝ² \ {0} ≃ₕ S¹` and Attaching Map Identification -/

/-- Homeomorphism `rp2U ∩ rp2V ≃ₜ puncturedEuclid 2` obtained by restricting `rp2UHomeomorph`. -/
def rp2InterHomeomorphPunctured : ↥(rp2U ∩ rp2V) ≃ₜ ↥(puncturedEuclid 2) where
  toFun p := ⟨rpChartToFun 2 2 p.1, fun h0 => by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective p.1
    have hmem : rpProj 2 x ∈ rp2U ∩ rp2V := by change Quotient.mk _ x ∈ rp2U ∩ rp2V; rw [hx]; exact p.2
    have h2 : x.1 2 ≠ 0 := hmem.1
    rw [← hx] at h0
    have hc0 : x.1 0 / x.1 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have hc1 : x.1 1 / x.1 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    rcases hmem.2 with ha | hb
    · exact ha ((div_eq_zero_iff.mp hc0).resolve_right h2)
    · exact hb ((div_eq_zero_iff.mp hc1).resolve_right h2)⟩
  invFun y := ⟨rpChartInvFun 2 2 y.1, ⟨by
    change (rpNormLift 2 2 y.1).1 2 ≠ 0
    have hne : ‖rpLiftVec 2 2 y.1‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 2 y.1)
    simp [rpNormLift, hne], by
    rw [rpChartInvFun, mem_rp2V_iff]
    have hne : ‖rpLiftVec 2 2 y.1‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 2 y.1)
    by_contra h; push Not at h
    apply y.2; ext i; fin_cases i
    · have h0 : ‖rpLiftVec 2 2 y.1‖⁻¹ * y.1 0 = 0 := by
        have hv : (rpLiftVec 2 2 y.1) 0 = y.1 0 := rpLiftVec_apply_succAbove 2 2 y.1 0
        have := h.1; change ‖rpLiftVec 2 2 y.1‖⁻¹ * (rpLiftVec 2 2 y.1) 0 = 0 at this
        rwa [hv] at this
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hne)
    · have h1 : ‖rpLiftVec 2 2 y.1‖⁻¹ * y.1 1 = 0 := by
        have hv : (rpLiftVec 2 2 y.1) 1 = y.1 1 := rpLiftVec_apply_succAbove 2 2 y.1 1
        have := h.2; change ‖rpLiftVec 2 2 y.1‖⁻¹ * (rpLiftVec 2 2 y.1) 1 = 0 at this
        rwa [hv] at this
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hne)⟩⟩
  left_inv p := Subtype.ext (rpChart_left_inv 2 2 p.2.1)
  right_inv y := Subtype.ext (rpChart_right_inv 2 2 y.1)
  continuous_toFun := Continuous.subtype_mk
    (((continuousOn_rpChartToFun 2 2).mono inter_subset_left).domRestrict) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_rpProj 2).comp ((continuous_rpNormLift 2 2).comp continuous_subtype_val)) _

/-- Inclusion `SmoothSphere 1 ⟶ rp2U ∩ rp2V` sending `(a, b) ↦ [(a, b, 1) / √2]`. -/
def sphere1ToInter : TopCat.of (SmoothSphere 1) ⟶ TopCat.of ↥(rp2U ∩ rp2V) :=
  TopCat.ofHom
    ⟨fun x => rp2InterHomeomorphPunctured.symm ⟨x.1, fun h => by
      have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      rw [h, norm_zero] at hx; norm_num at hx⟩,
      rp2InterHomeomorphPunctured.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

/-- Retraction `rp2U ∩ rp2V ⟶ SmoothSphere 1` via `rp2InterHomeomorphPunctured` and radial
normalization. -/
def interToSphere1 : TopCat.of ↥(rp2U ∩ rp2V) ⟶ TopCat.of (SmoothSphere 1) :=
  TopCat.ofHom
    ⟨fun p =>
      let y := rp2InterHomeomorphPunctured p
      ⟨‖y.1‖⁻¹ • y.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩,
      Continuous.subtype_mk
        (((continuous_norm.comp (continuous_subtype_val.comp
          rp2InterHomeomorphPunctured.continuous)).inv₀
          (fun p => norm_ne_zero_iff.mpr (rp2InterHomeomorphPunctured p).2)).smul
          (continuous_subtype_val.comp rp2InterHomeomorphPunctured.continuous)) _⟩

lemma sphere1ToInter_comp_interToSphere1 :
    sphere1ToInter ≫ interToSphere1 = 𝟙 (TopCat.of (SmoothSphere 1)) := by
  ext x i
  have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
  simp [sphere1ToInter, interToSphere1, hx]

/-- Homotopy equivalence `H_k(rp2U ∩ rp2V; 𝔽₂) ≅ H_k(S¹; 𝔽₂)` via `interToSphere1`. -/
def HMod2RP2InterIsoSphere1 (k : ℕ) :
    (HMod2 k).obj (TopCat.of ↥(rp2U ∩ rp2V)) ≅ (HMod2 k).obj (TopCat.of (SmoothSphere 1)) :=
  (HMod2 k).mapIso (homeomorphToTopCatIso rp2InterHomeomorphPunctured) ≪≫
    HMod2PuncturedEuclidIsoSphere 2 k

lemma HMod2RP2InterIsoSphere1_inv_eq (k : ℕ) :
    (HMod2RP2InterIsoSphere1 k).inv = (HMod2 k).map sphere1ToInter := by
  let j : TopCat.of (SmoothSphere 1) ⟶ TopCat.of ↥(puncturedEuclid 2) :=
    TopCat.ofHom ⟨fun x => ⟨x.1, fun h => by
      have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      rw [h, norm_zero] at hx; norm_num at hx⟩,
      continuous_subtype_val.subtype_mk _⟩
  change (HMod2 k).map j ≫ (HMod2 k).map (homeomorphToTopCatIso rp2InterHomeomorphPunctured).inv =
    (HMod2 k).map sphere1ToInter
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- **Key attaching-map identity:** under the homotopy equivalences
`S¹ ≃ rp2U ∩ rp2V` and `rp2V ≃ ℝℙ¹ ≃ₜ S¹`, the inclusion `rp2U ∩ rp2V ↪ rp2V` is on the nose
the degree-2 squaring map `sqSphere1`. -/
theorem sphere1ToInter_comp_interInclRight_comp_vToRP1 :
    sphere1ToInter ≫ interInclRight rp2U rp2V ≫ vToRP1 ≫
      (homeomorphToTopCatIso rp1HomeomorphSphere1).hom = sqSphere1Hom := by
  classical
  refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
  have hne : ‖rpLiftVec 2 2 x.1‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 2 x.1)
  have hmem : rpProj 2 (rpNormLift 2 2 x.1) ∈ rp2V := (sphere1ToInter x).2.2
  change rp1HomeomorphSphere1 (if h : rpProj 2 (rpNormLift 2 2 x.1) ∈ rp2V then
    rpProj 1 ⟨‖head2 (rpNormLift 2 2 x.1)‖⁻¹ • head2 (rpNormLift 2 2 x.1), _⟩
    else rpBasepoint 1) = sqSphere1 x
  rw [dif_pos hmem, rp1HomeomorphSphere1_mk]
  have hh : head2 (rpNormLift 2 2 x.1) = ‖rpLiftVec 2 2 x.1‖⁻¹ • x.1 := by
    apply PiLp.ext; intro i; fin_cases i
    · have hv0 : (rpLiftVec 2 2 x.1) 0 = x.1 0 := rpLiftVec_apply_succAbove 2 2 x.1 0
      change ‖rpLiftVec 2 2 x.1‖⁻¹ * (rpLiftVec 2 2 x.1) 0 = ‖rpLiftVec 2 2 x.1‖⁻¹ * x.1 0
      rw [hv0]
    · have hv1 : (rpLiftVec 2 2 x.1) 1 = x.1 1 := rpLiftVec_apply_succAbove 2 2 x.1 1
      change ‖rpLiftVec 2 2 x.1‖⁻¹ * (rpLiftVec 2 2 x.1) 1 = ‖rpLiftVec 2 2 x.1‖⁻¹ * x.1 1
      rw [hv1]
  have hnx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
  have hnorm : ‖head2 (rpNormLift 2 2 x.1)‖ = ‖rpLiftVec 2 2 x.1‖⁻¹ := by
    rw [hh, norm_smul, norm_inv, norm_norm, hnx, mul_one]
  congr 1; apply Subtype.ext
  change ‖head2 (rpNormLift 2 2 x.1)‖⁻¹ • head2 (rpNormLift 2 2 x.1) = x.1
  rw [hnorm, inv_inv, hh, smul_smul, mul_inv_cancel₀ hne, one_smul]

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
