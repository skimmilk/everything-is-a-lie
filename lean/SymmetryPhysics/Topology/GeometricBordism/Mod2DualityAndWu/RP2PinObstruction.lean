/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalThetaWitnesses
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2CoveringLift

/-!
# Tangential `Pin⁺` and `SO` Obstructions for the Veronese Embedding of `ℝℙ²`

Proves that the Veronese embedding `veroneseRP2 : ℝℙ² ↪ ℝ⁶` (and any single-flip-framed map
`ℝℙ² → Gr_k(ℝ^N)`) admits neither a tangential `Pin⁺` structure (`= normal Pin⁻`) nor an `SO`
orientation structure:

1. **`sphere2_exists_rpLift`:** stereographic charts `S² \ {±e₃} ≃ₜ ℝ²` and path-connectedness of
   `ℝ² \ {0}` yield a global covering lift `S² → S^M` of any continuous map `S² → ℝℙ^M`.
2. **`rp2NoPinPlusLiftOfSingleFlipFrame`:** any continuous `g : ℝℙ² → Gr_k(ℝ^N)` (`1 ≤ k`)
   framed on `S²` by `F : C(S², Stiefel k N)` with `F(-x) = reflectFirstOrth k • F x` satisfies
   `IsEmpty (NormalThetaStructure (tangentialPinPlusStructure k N m) g)`, via `ι(e₀)² = -1` in
   `Pin⁻(k)` acting freely on `RealSpinorSphere k (m + 1)`.
3. **`rp2NoOrientedLiftOfSingleFlipFrame`:** no single-flip-framed map `ℝℙ² → Gr_k(ℝ^N)` lifts
   to `orientedStructure k N`.
4. **`veroneseRP2_no_tangentialPinPlus`, `veroneseRP2_no_oriented`:** specialization to the
   Veronese embedding `veroneseRP2 : ℝℙ² ↪ ℝ⁶` for all `N ≥ 6` and `m : ℕ`.
-/

noncomputable section

open Set Function Filter Topology Matrix Metric CliffordAlgebra
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

private def s2North : SmoothSphere 2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
private def s2South : SmoothSphere 2 :=
  ⟨WithLp.toLp 2 ![0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

private lemma neg_s2South : -s2South = s2North :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [s2South, s2North])

private lemma neg_s2North : -s2North = s2South := by rw [← neg_s2South, neg_neg]

private def s2Upper : Set (SmoothSphere 2) := {x | x ≠ s2South}
private def s2Lower : Set (SmoothSphere 2) := {x | x ≠ s2North}

/-- Stereographic projection `S² \ {south} ≃ₜ ℝ²`. -/
private def s2UpperHomeo : ↥s2Upper ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := (1 + x.1.1 2)⁻¹ • WithLp.toLp 2 ![x.1.1 0, x.1.1 1]
  invFun y :=
    ⟨⟨(1 + ‖y‖ ^ 2)⁻¹ • WithLp.toLp 2 ![2 * y 0, 2 * y 1, 1 - ‖y‖ ^ 2], by
      have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hy : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      have hsq : ‖(WithLp.toLp 2 ![2 * y 0, 2 * y 1, 1 - ‖y‖ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (1 + ‖y‖ ^ 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination 4 * hy
      have hnorm : ‖(WithLp.toLp 2 ![2 * y 0, 2 * y 1, 1 - ‖y‖ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 + ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * y 0, 2 * y 1, 1 - ‖y‖ ^ 2] : EuclideanSpace ℝ (Fin 3))]
      rw [hnorm, inv_mul_cancel₀ (ne_of_gt hp)]⟩, by
      intro h; have h2 := congrArg (fun z : SmoothSphere 2 => z.1 2) h
      have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
      simp only [PiLp.smul_apply, smul_eq_mul, s2South, Matrix.cons_val] at h2
      have h2' := congrArg ((1 + ‖y‖ ^ 2) * ·) h2
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul] at h2'
      linarith⟩
  left_inv x := by
    have hx : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (norm_eq_of_mem_sphere x.1); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [sq] using this
    have hpos : 0 < 1 + x.1.1 2 := by
      have hge : -1 ≤ x.1.1 2 := by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
      rcases eq_or_lt_of_le hge with h | h
      · exfalso; apply x.2; apply Subtype.ext; ext i
        fin_cases i <;> simp [s2South] <;> nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
      · linarith
    have hd : 1 + x.1.1 2 ≠ 0 := ne_of_gt hpos
    have hny : ‖(1 + x.1.1 2)⁻¹ • (WithLp.toLp 2 ![x.1.1 0, x.1.1 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (1 - x.1.1 2) / (1 + x.1.1 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [sq]; field_simp [hd]; linear_combination hx
    apply Subtype.ext; apply Subtype.ext; ext i
    simp only [PiLp.smul_apply, smul_eq_mul, hny]
    fin_cases i <;> simp <;> field_simp [hd] <;> ring
  right_inv y := by
    have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hd : 1 + ‖y‖ ^ 2 ≠ 0 := ne_of_gt hp
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> field_simp [hd] <;> ring
  continuous_toFun := by
    have hc : ∀ r : Fin 3, Continuous (fun x : ↥s2Upper => x.1.1 r) := fun r =>
      (EuclideanSpace.proj r).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hne : ∀ x : ↥s2Upper, 1 + x.1.1 2 ≠ 0 := fun x => by
      have hx : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2 = 1 := by
        have := congrArg (· ^ 2) (norm_eq_of_mem_sphere x.1); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [sq] using this
      intro h0; apply x.2; apply Subtype.ext; ext i
      fin_cases i <;> simp [s2South] <;> nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
    exact ((continuous_const.add (hc 2)).inv₀ hne).smul <|
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun j => by
        fin_cases j; exact hc 0; exact hc 1
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine ((continuous_const.add (continuous_norm.pow 2)).inv₀ fun y =>
      ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)).smul ?_
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun j => by
      fin_cases j
      · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
      · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous
      · exact continuous_const.sub (continuous_norm.pow 2)

/-- Any continuous map `S² → ℝℙ^M` lifts globally along `rpProj M : S^M → ℝℙ^M`. -/
lemma sphere2_exists_rpLift {M : ℕ} (ψ : C(SmoothSphere 2, RealProjManifold M)) :
    ∃ σ : C(SmoothSphere 2, SmoothSphere M), ∀ x, rpProj M (σ x) = ψ x := by
  have : ContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    (Homeomorph.Set.univ _).contractibleSpace_iff.mp
      ((convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).contractibleSpace ⟨0, trivial⟩)
  have : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) := SimplyConnectedSpace.ofContractible _
  have hU_open : IsOpen s2Upper := isOpen_ne
  have hL_open : IsOpen s2Lower := isOpen_ne
  have hcov : s2Upper ∪ s2Lower = Set.univ := by
    ext x; simp only [s2Upper, s2Lower, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_contra h; push Not at h
    have h2 := congrArg (fun z : SmoothSphere 2 => z.1 2) (h.1.symm.trans h.2)
    simp [s2South, s2North] at h2; norm_num at h2
  let negL : ↥s2Lower ≃ₜ ↥s2Upper :=
    { toFun := fun x => ⟨-x.1, fun h => x.2 (by have := congrArg Neg.neg h; simpa [neg_s2South] using this)⟩
      invFun := fun x => ⟨-x.1, fun h => x.2 (by have := congrArg Neg.neg h; simpa [neg_s2North] using this)⟩
      left_inv := fun x => Subtype.ext (neg_neg x.1)
      right_inv := fun x => Subtype.ext (neg_neg x.1)
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
  let hL : ↥s2Lower ≃ₜ EuclideanSpace ℝ (Fin 2) := negL.trans s2UpperHomeo
  let ψU : C(EuclideanSpace ℝ (Fin 2), RealProjManifold M) :=
    ψ.comp ⟨fun y => (s2UpperHomeo.symm y).1, continuous_subtype_val.comp s2UpperHomeo.symm.continuous⟩
  let ψL : C(EuclideanSpace ℝ (Fin 2), RealProjManifold M) :=
    ψ.comp ⟨fun y => (hL.symm y).1, continuous_subtype_val.comp hL.symm.continuous⟩
  obtain ⟨eU, heU⟩ := rpProj_surjective M (ψU 0)
  obtain ⟨eL, heL⟩ := rpProj_surjective M (ψL 0)
  obtain ⟨σU_raw, ⟨_, hσU_eq⟩, _⟩ := rpProj_existsUnique_lift ψU 0 eU heU
  obtain ⟨σL_raw, ⟨_, hσL_eq⟩, _⟩ := rpProj_existsUnique_lift ψL 0 eL heL
  let σU : C(↥s2Upper, SmoothSphere M) := σU_raw.comp ⟨s2UpperHomeo, s2UpperHomeo.continuous⟩
  let σL : C(↥s2Lower, SmoothSphere M) := σL_raw.comp ⟨hL, hL.continuous⟩
  have hσU : ∀ x : ↥s2Upper, rpProj M (σU x) = ψ x.1 := fun x => by
    have := congrFun hσU_eq (s2UpperHomeo x); simpa [σU, ψU] using this
  have hσL : ∀ x : ↥s2Lower, rpProj M (σL x) = ψ x.1 := fun x => by
    have := congrFun hσL_eq (hL x); simpa [σL, ψL] using this
  have hconn_punct : IsPathConnected ({y : EuclideanSpace ℝ (Fin 2) | y ≠ 0}) := by
    let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hp0 : p0 ≠ 0 := fun h => by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; simp [p0] at this
    refine ⟨p0, hp0, fun y hy => ?_⟩
    have hseg : ∀ (a b : EuclideanSpace ℝ (Fin 2)), (∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0) →
        JoinedIn {z : EuclideanSpace ℝ (Fin 2) | z ≠ 0} a b := fun a b hne =>
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
         continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const)
         source' := by simp
         target' := by simp }, hne⟩
    by_cases hneg : y 1 = 0 ∧ y 0 < 0
    · let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      exact (hseg p0 q fun t h0 => by
        have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
        simp [p0, q] at h00 h01
        have ht0 : (t : ℝ) = 0 := congrArg Subtype.val h01; linarith).trans
        (hseg q y fun t h0 => by
          have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
          have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
          simp [q, hneg.1] at h00 h01
          rcases h00 with ht0 | hy0
          · have : (t : ℝ) = 0 := congrArg Subtype.val ht0; linarith
          · linarith [hneg.2])
    · exact hseg p0 y fun t h0 => by
        have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
        simp [p0] at h00 h01
        rcases h01 with ht0 | hy1
        · have htr : (t : ℝ) = 0 := congrArg Subtype.val ht0; rw [htr] at h00; linarith
        · by_cases ht : (t : ℝ) = 0
          · rw [ht] at h00; linarith
          · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
            have h1mt : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
            have hy0 : y 0 < 0 := by
              rcases lt_trichotomy (y 0) 0 with hlt | heq | hgt
              · exact hlt
              · exfalso; exact hy (PiLp.ext fun r => by fin_cases r; exact heq; exact hy1)
              · nlinarith
            exact hneg ⟨hy1, hy0⟩
  have : ConnectedSpace ↥(s2Upper ∩ s2Lower) := by
    have himg : (fun y : EuclideanSpace ℝ (Fin 2) => (s2UpperHomeo.symm y).1) '' {y | y ≠ 0} = s2Upper ∩ s2Lower := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(s2UpperHomeo.symm y).2, fun h => hy ?_⟩
        have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
        have h0 : (1 + ‖y‖ ^ 2)⁻¹ * (2 * y 0) = 0 := congrArg (fun z : SmoothSphere 2 => z.1 0) h
        have h1 : (1 + ‖y‖ ^ 2)⁻¹ * (2 * y 1) = 0 := congrArg (fun z : SmoothSphere 2 => z.1 1) h
        apply PiLp.ext; intro r; fin_cases r
        · have := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (ne_of_gt hp)); change y 0 = 0; linarith
        · have := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (ne_of_gt hp)); change y 1 = 0; linarith
      · rintro ⟨hxU, hxL⟩
        refine ⟨s2UpperHomeo ⟨x, hxU⟩, fun h0 => hxL ?_, by simp⟩
        have h := congrArg s2UpperHomeo.symm h0
        rw [s2UpperHomeo.symm_apply_apply] at h
        refine (congrArg Subtype.val h).trans (Subtype.ext (PiLp.ext fun r => by
          fin_cases r <;> simp [s2UpperHomeo, s2North]))
    exact isConnected_iff_connectedSpace.mp <| himg ▸ hconn_punct.isConnected.image _
      (continuous_subtype_val.comp s2UpperHomeo.symm.continuous).continuousOn
  let rU : C(↥(s2Upper ∩ s2Lower), SmoothSphere M) :=
    σU.comp ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let rL : C(↥(s2Upper ∩ s2Lower), SmoothSphere M) :=
    σL.comp ⟨fun z => ⟨z.1, z.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hagree : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x (hU : x ∈ s2Upper) (hL' : x ∈ s2Lower), σU ⟨x, hU⟩ = if ε = 1 then σL ⟨x, hL'⟩ else -(σL ⟨x, hL'⟩) := by
    rcases rpProj_lift_eq_or_neg rU rL (fun z => (hσU ⟨z.1, z.2.1⟩).trans (hσL ⟨z.1, z.2.2⟩).symm) with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun x hU hL' => by simpa [rU, rL] using hpos ⟨x, hU, hL'⟩⟩
    · exact ⟨-1, Or.inr rfl, fun x hU hL' => by
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; exact hneg ⟨x, hU, hL'⟩⟩
  rcases hagree with ⟨ε, _, hε⟩
  let σL' : ↥s2Lower → SmoothSphere M := fun x => if ε = 1 then σL x else -(σL x)
  have hσL'_cont : Continuous σL' := by dsimp [σL']; split_ifs; exact σL.continuous; exact continuous_neg.comp σL.continuous
  open Classical in
  let σfun : SmoothSphere 2 → SmoothSphere M := fun x =>
    if h : x ∈ s2Upper then σU ⟨x, h⟩ else σL' ⟨x, by
      have : x ∈ s2Upper ∪ s2Lower := by rw [hcov]; trivial
      exact this.resolve_left h⟩
  have hσ_cont : Continuous σfun := by
    have hU_on : ContinuousOn σfun s2Upper := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact σU.continuous.congr fun x => by simp [σfun, x.2]
    have hL_on : ContinuousOn σfun s2Lower := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hσL'_cont.congr fun x => by
        simp only [Set.domRestrict_apply, σfun]; split_ifs with hU
        · exact (hε x.1 hU x.2).symm
        · rfl
    exact continuousOn_univ.mp (hcov ▸ hU_on.union_of_isOpen hL_on hU_open hL_open)
  refine ⟨⟨σfun, hσ_cont⟩, fun x => ?_⟩
  by_cases hx : x ∈ s2Upper
  · simp only [ContinuousMap.coe_mk, σfun, dif_pos hx]; exact hσU ⟨x, hx⟩
  · simp only [ContinuousMap.coe_mk, σfun, dif_neg hx]
    dsimp [σL']; split_ifs
    · exact hσL _
    · rw [rpProj_neg]; exact hσL _

private instance instConnectedSpaceSmoothSphere2 : ConnectedSpace (SmoothSphere 2) := by
  have : ConnectedSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hU : IsConnected s2Upper := by
    have : s2Upper = Set.range (fun y : EuclideanSpace ℝ (Fin 2) => (s2UpperHomeo.symm y).1) := by
      ext x; exact ⟨fun hx => ⟨s2UpperHomeo ⟨x, hx⟩, by simp⟩, by rintro ⟨y, rfl⟩; exact (s2UpperHomeo.symm y).2⟩
    rw [this]; exact isConnected_range (continuous_subtype_val.comp s2UpperHomeo.symm.continuous)
  have hL : IsConnected s2Lower := by
    have : s2Lower = (fun x : SmoothSphere 2 => -x) '' s2Upper := by
      ext x; exact ⟨fun hx => ⟨-x, fun h => hx (by have := congrArg Neg.neg h; simpa [neg_s2South] using this), neg_neg x⟩,
        by rintro ⟨y, hy, rfl⟩ h; exact hy (by have := congrArg Neg.neg h; simpa [neg_s2North] using this)⟩
    rw [this]; exact hU.image _ continuous_neg.continuousOn
  have hcov : s2Upper ∪ s2Lower = Set.univ := by
    ext x; simp only [s2Upper, s2Lower, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_contra h; push Not at h
    have h2 := congrArg (fun z : SmoothSphere 2 => z.1 2) (h.1.symm.trans h.2)
    simp [s2South, s2North] at h2; norm_num at h2
  have hne : (s2Upper ∩ s2Lower).Nonempty :=
    ⟨smoothSphereBasepoint 2, fun h => by have := congrArg (fun z : SmoothSphere 2 => z.1 0) h; simp [smoothSphereBasepoint, s2South] at this,
      fun h => by have := congrArg (fun z : SmoothSphere 2 => z.1 0) h; simp [smoothSphereBasepoint, s2North] at this⟩
  exact connectedSpace_iff_univ.mpr ⟨⟨smoothSphereBasepoint 2, trivial⟩, hcov ▸ hU.2.union' hne hL.2⟩

/-- **Tangential `Pin⁺` Obstruction on `ℝℙ²`:** No continuous `g : ℝℙ² → Gr_k(ℝ^N)` (`1 ≤ k`)
framed on `S²` by `F` with `F(-x) = reflectFirstOrth k • F x` admits a lift to
`tangentialPinPlusStructure k N m` (`= normalPinMinusStructure k N m`). -/
theorem rp2NoPinPlusLiftOfSingleFlipFrame {k N m : ℕ} (hk : 1 ≤ k)
    (g : C(RealProjManifold 2, Grassmannian k N))
    (F : C(SmoothSphere 2, Stiefel k N))
    (hgr : ∀ x, stiefelToGr (F x) = g (rpProj 2 x))
    (hneg : ∀ x, F (-x) = reflectFirstOrth k • F x) :
    IsEmpty (NormalThetaStructure (tangentialPinPlusStructure k N m) g) := by
  refine ⟨fun s => ?_⟩
  let E := RealSpinorSphere k (m + 1)
  let d : ℕ := Fintype.card (Fin (m + 1) × Finset (Fin k))
  have hd_pos : 1 ≤ d := by
    dsimp [d]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_pos (Nat.succ_pos m) (by positivity)
  let M : ℕ := d - 1
  have hM1 : M + 1 = d := Nat.sub_add_cancel hd_pos
  let eIdx : Fin (m + 1) × Finset (Fin k) ≃ Fin (M + 1) :=
    (Fintype.equivFin (Fin (m + 1) × Finset (Fin k))).trans (finCongr hM1.symm)
  let linIso : EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
    { toFun := fun u => WithLp.toLp 2 fun i => u (eIdx.symm i)
      invFun := fun v => WithLp.toLp 2 fun p => v (eIdx p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => PiLp.ext fun p => by simp
      right_inv := fun v => PiLp.ext fun i => by simp
      norm_map' := fun u => by
        change ‖(WithLp.toLp 2 fun i : Fin (M + 1) => u (eIdx.symm i) : EuclideanSpace ℝ (Fin (M + 1)))‖ = ‖u‖
        have hsq : ‖(WithLp.toLp 2 fun i : Fin (M + 1) => u (eIdx.symm i) : EuclideanSpace ℝ (Fin (M + 1)))‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eIdx]
          exact Finset.sum_congr rfl fun p _ => by simp
        nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin (M + 1) => u (eIdx.symm i) : EuclideanSpace ℝ (Fin (M + 1))), norm_nonneg u] }
  let eSpin : E ≃ₜ SmoothSphere M :=
    { toFun := fun u => ⟨linIso u.1, by rw [mem_sphere_zero_iff_norm, linIso.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2⟩
      invFun := fun v => ⟨linIso.symm v.1, by rw [mem_sphere_zero_iff_norm, linIso.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp v.2⟩
      left_inv := fun u => Subtype.ext (linIso.symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext (linIso.apply_symm_apply v.1)
      continuous_toFun := by exact (linIso.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by exact (linIso.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have heSpin_neg : ∀ u : E, eSpin (-u) = -(eSpin u) := fun u => Subtype.ext (map_neg linIso u.1)
  let L : C(SmoothSphere 2, (normalPinMinusStructure k N m).B) := s.lift.comp ⟨rpProj 2, continuous_rpProj 2⟩
  have hL_map : ∀ x, (normalPinMinusStructure k N m).map (L x) = stiefelToGr (F x) :=
    fun x => (s.map_lift (rpProj 2 x)).trans (hgr x).symm
  have hfib_ex : ∀ x : SmoothSphere 2, ∃ u : E,
      (Quotient.mk _ ⟨F x, u⟩ : (normalPinMinusStructure k N m).B) = L x := fun x => by
    obtain ⟨p, hp⟩ := Quotient.mk_surjective (L x)
    have hgr_eq : p.frame.1 * p.frame.1ᵀ = (F x).1 * (F x).1ᵀ := by
      have := (congrArg (normalPinMinusStructure k N m).map hp).trans (hL_map x)
      exact congrArg Subtype.val this
    let A : Matrix.orthogonalGroup (Fin k) ℝ :=
      ⟨p.frame.1ᵀ * (F x).1, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (by
        calc (p.frame.1ᵀ * (F x).1)ᵀ * (p.frame.1ᵀ * (F x).1)
            = (F x).1ᵀ * (p.frame.1 * p.frame.1ᵀ) * (F x).1 := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = ((F x).1ᵀ * (F x).1) * ((F x).1ᵀ * (F x).1) := by rw [hgr_eq]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(F x).2, Matrix.one_mul])⟩
    have hAF : A • F x = p.frame := Subtype.ext <| by
      change (F x).1 * (p.frame.1ᵀ * (F x).1)ᵀ = p.frame.1
      calc (F x).1 * (p.frame.1ᵀ * (F x).1)ᵀ = ((F x).1 * (F x).1ᵀ) * p.frame.1 := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = p.frame.1 * (p.frame.1ᵀ * p.frame.1) := by rw [← hgr_eq, Matrix.mul_assoc]
        _ = p.frame.1 := by rw [p.frame.2, Matrix.mul_one]
    obtain ⟨g0, hg0⟩ := surjective_pinToOrthogonal false k A
    refine ⟨g0⁻¹ • p.fiber, (Quotient.sound (s := MulAction.orbitRel _ _) ⟨g0⁻¹, ?_⟩).trans hp⟩
    apply principalTotalEquivProd.injective
    exact Prod.ext (by change pinToOrthogonal false k g0⁻¹ • p.frame = F x; rw [map_inv, hg0, ← hAF, inv_smul_smul]) rfl
  have hfib_uniq : ∀ (x : SmoothSphere 2) (u₁ u₂ : E),
      (Quotient.mk _ ⟨F x, u₁⟩ : (normalPinMinusStructure k N m).B) = Quotient.mk _ ⟨F x, u₂⟩ →
      u₁ = u₂ ∨ u₁ = -u₂ := fun x u₁ u₂ h => by
    obtain ⟨g0, hg0⟩ := Quotient.exact h
    have hF : (F x).1 * (pinToOrthogonal false k g0).1ᵀ = (F x).1 :=
      congrArg (fun p : PrincipalTotal _ _ _ _ => p.frame.1) hg0
    have hρ1 : pinToOrthogonal false k g0 = 1 := by
      have hT : (pinToOrthogonal false k g0).1ᵀ = 1 := by
        calc (pinToOrthogonal false k g0).1ᵀ = ((F x).1ᵀ * (F x).1) * (pinToOrthogonal false k g0).1ᵀ := by rw [(F x).2, Matrix.one_mul]
          _ = (F x).1ᵀ * ((F x).1 * (pinToOrthogonal false k g0).1ᵀ) := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [hF, (F x).2]
      exact Subtype.ext (by simpa using congrArg Matrix.transpose hT)
    have hfib : g0 • u₂ = u₁ := congrArg PrincipalTotal.fiber hg0
    rcases (pinToOrthogonal_eq_one_iff false g0).mp hρ1 with rfl | rfl
    · left; simpa [one_smul] using hfib.symm
    · right; rw [← hfib]; apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
      change cliffordRep false k (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => u₂.1 (j, T)) S = -(u₂.1 (j, S)); simp
  let BSpace := (normalPinMinusStructure k N m).B
  have hT2 : T2Space BSpace := (normalPinMinusStructure k N m).t2B
  let Q : Type := {q : SmoothSphere 2 × E // (Quotient.mk _ ⟨F q.1, q.2⟩ : BSpace) = L q.1}
  have hQ_closed : IsClosed {q : SmoothSphere 2 × E | (Quotient.mk _ ⟨F q.1, q.2⟩ : BSpace) = L q.1} :=
    @isClosed_eq BSpace (SmoothSphere 2 × E) _ _ hT2 _ _
      (continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        (F.continuous.comp continuous_fst).prodMk continuous_snd) (L.continuous.comp continuous_fst)
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_closed.isCompact
  let π : Q → SmoothSphere 2 := fun q => q.1.1
  have hπ_cont : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπ_surj : Surjective π := fun x => let ⟨u, hu⟩ := hfib_ex x; ⟨⟨(x, u), hu⟩, rfl⟩
  have hπ_quot : IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
  let ψfun : SmoothSphere 2 → RealProjManifold M := fun x => rpProj M (eSpin (Classical.choose (hfib_ex x)))
  have hψ_fac : ∀ q : Q, rpProj M (eSpin q.1.2) = ψfun (π q) := fun q => by
    rcases hfib_uniq q.1.1 q.1.2 (Classical.choose (hfib_ex q.1.1))
        (q.2.trans (Classical.choose_spec (hfib_ex q.1.1)).symm) with h1 | h2
    · rw [h1]
    · rw [h2, heSpin_neg, rpProj_neg]
  have hψ_cont : Continuous ψfun := by
    rw [hπ_quot.continuous_iff]
    exact ((continuous_rpProj M).comp (eSpin.continuous.comp (continuous_snd.comp continuous_subtype_val))).congr hψ_fac
  obtain ⟨σ_sph, hσ_sph⟩ := sphere2_exists_rpLift ⟨ψfun, hψ_cont⟩
  let σ : C(SmoothSphere 2, E) := ContinuousMap.comp ⟨eSpin.symm, eSpin.symm.continuous⟩ σ_sph
  have hσ_lift : ∀ x : SmoothSphere 2, (Quotient.mk _ ⟨F x, σ x⟩ : (normalPinMinusStructure k N m).B) = L x := fun x => by
    have hrp : rpProj M (eSpin (σ x)) = rpProj M (eSpin (Classical.choose (hfib_ex x))) := by
      simpa [σ] using hσ_sph x
    rcases rpProj_eq_iff.mp hrp with h1 | h2
    · rw [eSpin.injective h1]; exact Classical.choose_spec (hfib_ex x)
    · have hu : σ x = -(Classical.choose (hfib_ex x)) := eSpin.injective (h2.trans (heSpin_neg _).symm)
      rw [hu]; refine (Quotient.sound (s := MulAction.orbitRel _ _) ⟨(-1 : PinMinus k), ?_⟩).trans (Classical.choose_spec (hfib_ex x))
      apply principalTotalEquivProd.injective
      refine Prod.ext (by change pinToOrthogonal false k (-1) • F x = F x; rw [(pinToOrthogonal_eq_one_iff false (-1)).mpr (Or.inr rfl), one_smul])
        (Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
          change cliffordRep false k (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => (Classical.choose (hfib_ex x)).1 (j, T)) S =
            -(Classical.choose (hfib_ex x)).1 (j, S); simp)
  let h : PinMinus k := pinFirstReflect false k hk
  let σneg : C(SmoothSphere 2, SmoothSphere M) := σ_sph.comp ⟨fun x => -x, continuous_neg⟩
  let hσ : C(SmoothSphere 2, SmoothSphere M) :=
    ⟨fun x => eSpin (h • σ x), eSpin.continuous.comp ((continuous_const_smul h).comp σ.continuous)⟩
  have hrp_eq : ∀ x : SmoothSphere 2, rpProj M (σneg x) = rpProj M (hσ x) := fun x => by
    have hq : (Quotient.mk _ ⟨F (-x), σ (-x)⟩ : (normalPinMinusStructure k N m).B) =
        Quotient.mk _ ⟨F (-x), h • σ x⟩ := by
      have hstep1 : (Quotient.mk _ ⟨F (-x), σ (-x)⟩ : (normalPinMinusStructure k N m).B) =
          Quotient.mk _ ⟨F x, σ x⟩ :=
        (hσ_lift (-x)).trans ((congrArg s.lift (rpProj_neg 2 x)).trans (hσ_lift x).symm)
      have hstep2 : (Quotient.mk _ ⟨F (-x), h • σ x⟩ : (normalPinMinusStructure k N m).B) =
          Quotient.mk _ ⟨F x, σ x⟩ :=
        Quotient.sound (s := MulAction.orbitRel _ _) ⟨h, principalTotalEquivProd.injective <|
          Prod.ext (by change pinToOrthogonal false k h • F x = F (-x); rw [pinToOrthogonal_pinFirstReflect, hneg x]) rfl⟩
      exact hstep1.trans hstep2.symm
    have hσneg_eq : σneg x = eSpin (σ (-x)) := (eSpin.apply_symm_apply (σ_sph (-x))).symm
    rw [hσneg_eq]
    rcases hfib_uniq (-x) (σ (-x)) (h • σ x) hq with h1 | h2
    · change rpProj M (eSpin (σ (-x))) = rpProj M (eSpin (h • σ x)); rw [h1]
    · change rpProj M (eSpin (σ (-x))) = rpProj M (eSpin (h • σ x)); rw [h2, heSpin_neg, rpProj_neg]
  have hneg_act : ∀ u : E, (-1 : PinMinus k) • u = -u := fun u => Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change cliffordRep false k (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => u.1 (j, T)) S = -(u.1 (j, S)); simp
  let x₀ := smoothSphereBasepoint 2
  rcases rpProj_lift_eq_or_neg σneg hσ hrp_eq with hpos | hneg'
  · have hstep : ∀ x, σ (-x) = h • σ x := fun x => eSpin.injective (by simpa [σ, σneg, hσ] using hpos x)
    have htwice : σ x₀ = -(σ x₀) := by
      calc σ x₀ = σ (-(-x₀)) := by rw [neg_neg]
        _ = h • (h • σ x₀) := by rw [hstep (-x₀), hstep x₀]
        _ = (h * h) • σ x₀ := (mul_smul h h (σ x₀)).symm
        _ = -(σ x₀) := by rw [pinFirstReflect_sq_neg, hneg_act]
    exact ne_neg_of_mem_unit_sphere ℝ (σ x₀) htwice
  · have hstep : ∀ x, σ (-x) = -(h • σ x) := fun x => eSpin.injective (by simpa [σ, σneg, hσ, heSpin_neg] using hneg' x)
    have hsmul_neg : ∀ u : E, h • (-u) = -(h • u) := fun u => Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
      change cliffordRep false k h.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => (-u).1 (j, T)) S =
        -(cliffordRep false k h.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => u.1 (j, T)) S)
      rw [show ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (-u).1 (j, T)) =
        -((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => u.1 (j, T)) from PiLp.ext fun _ => rfl,
        map_neg]; rfl
    have htwice : σ x₀ = -(σ x₀) := by
      calc σ x₀ = σ (-(-x₀)) := by rw [neg_neg]
        _ = -(h • (-(h • σ x₀))) := by rw [hstep (-x₀), hstep x₀]
        _ = (h * h) • σ x₀ := by rw [hsmul_neg, neg_neg, ← mul_smul]
        _ = -(σ x₀) := by rw [pinFirstReflect_sq_neg, hneg_act]
    exact ne_neg_of_mem_unit_sphere ℝ (σ x₀) htwice

/-- **Non-orientability Obstruction on `ℝℙ²`:** No single-flip-framed map `ℝℙ² → Gr_k(ℝ^N)`
(`1 ≤ k`) admits an `SO(k)` orientation lift. -/
theorem rp2NoOrientedLiftOfSingleFlipFrame {k N : ℕ} (hk : 1 ≤ k)
    (g : C(RealProjManifold 2, Grassmannian k N))
    (F : C(SmoothSphere 2, Stiefel k N))
    (hgr : ∀ x, stiefelToGr (F x) = g (rpProj 2 x))
    (hneg : ∀ x, F (-x) = reflectFirstOrth k • F x) :
    IsEmpty (NormalThetaStructure (orientedStructure k N) g) := by
  refine ⟨fun s => ?_⟩
  let qpos : C(SmoothSphere 2, OrientedGrassmannian k N) := ⟨fun x => Quotient.mk _ (F x), continuous_quotient_mk'.comp F.continuous⟩
  let qneg : C(SmoothSphere 2, OrientedGrassmannian k N) := ⟨fun x => Quotient.mk _ (F (-x)), continuous_quotient_mk'.comp (F.continuous.comp continuous_neg)⟩
  let L : C(SmoothSphere 2, OrientedGrassmannian k N) := s.lift.comp ⟨rpProj 2, continuous_rpProj 2⟩
  have hdet_refl : (reflectFirstOrth k).1.det = -1 := by
    change (Matrix.diagonal fun a : Fin k => if a.1 = 0 then (-1 : ℝ) else 1).det = -1
    rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hk⟩ : Fin k)]
    · simp
    · intro a _ ha; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdisj : ∀ x : SmoothSphere 2, qpos x ≠ qneg x := fun x heq => by
    obtain ⟨B, hB⟩ := Quotient.exact heq
    have hB' : (F x).1 * (reflectFirstOrth k).1ᵀ * B.1ᵀ = (F x).1 := by
      have h1 : B • (reflectFirstOrth k • F x) = F x := hneg x ▸ hB
      exact congrArg Subtype.val h1
    have hmul : (reflectFirstOrth k).1ᵀ * B.1ᵀ = 1 := by
      calc (reflectFirstOrth k).1ᵀ * B.1ᵀ
          = ((F x).1ᵀ * (F x).1) * ((reflectFirstOrth k).1ᵀ * B.1ᵀ) := by rw [(F x).2, Matrix.one_mul]
        _ = (F x).1ᵀ * ((F x).1 * (reflectFirstOrth k).1ᵀ * B.1ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB', (F x).2]
    have hdet := congrArg Matrix.det hmul
    have hdetB : B.1.det = 1 := B.2.2
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hdetB, hdet_refl, Matrix.det_one] at hdet
    norm_num at hdet
  have hcov : ∀ x : SmoothSphere 2, L x = qpos x ∨ L x = qneg x := fun x => by
    obtain ⟨F', hF'⟩ := Quotient.mk_surjective (L x)
    have hgr_eq : F'.1 * F'.1ᵀ = (F x).1 * (F x).1ᵀ := by
      have := (congrArg (orientedStructure k N).map hF').trans ((s.map_lift (rpProj 2 x)).trans (hgr x).symm)
      exact congrArg Subtype.val this
    let A : Matrix.orthogonalGroup (Fin k) ℝ :=
      ⟨F'.1ᵀ * (F x).1, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (by
        calc (F'.1ᵀ * (F x).1)ᵀ * (F'.1ᵀ * (F x).1) = (F x).1ᵀ * (F'.1 * F'.1ᵀ) * (F x).1 := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = ((F x).1ᵀ * (F x).1) * ((F x).1ᵀ * (F x).1) := by rw [hgr_eq]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(F x).2, Matrix.one_mul])⟩
    have hAF : A • F x = F' := Subtype.ext <| by
      change (F x).1 * (F'.1ᵀ * (F x).1)ᵀ = F'.1
      calc (F x).1 * (F'.1ᵀ * (F x).1)ᵀ = ((F x).1 * (F x).1ᵀ) * F'.1 := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = F'.1 * (F'.1ᵀ * F'.1) := by rw [← hgr_eq, Matrix.mul_assoc]
        _ = F'.1 := by rw [F'.2, Matrix.mul_one]
    have hdet_sq : A.1.det ^ 2 = 1 := by
      have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp A.2)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; linarith [sq A.1.det]
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
    · left; rw [← hF']; exact Quotient.sound ⟨⟨A.1, A.2, h1⟩, hAF⟩
    · right; rw [← hF']
      have hdet_prod : (A * reflectFirstOrth k).1.det = 1 := by
        change (A.1 * (reflectFirstOrth k).1).det = 1; rw [Matrix.det_mul, hm1, hdet_refl]; norm_num
      refine Quotient.sound ⟨⟨(A * reflectFirstOrth k).1, (A * reflectFirstOrth k).2, hdet_prod⟩, ?_⟩
      change (A * reflectFirstOrth k) • F (-x) = F'
      rw [hneg x, mul_smul, ← mul_smul (reflectFirstOrth k) (reflectFirstOrth k)]
      have hsq : reflectFirstOrth k * reflectFirstOrth k = 1 := Subtype.ext <| by
        ext a b
        change ((reflectFirstOrth k).1 * (reflectFirstOrth k).1) a b = (1 : Matrix (Fin k) (Fin k) ℝ) a b
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp only [reflectFirstOrth, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
          · simp [reflectFirstOrth, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
        · intro c _ hca; simp [reflectFirstOrth, Matrix.diagonal_apply_ne _ hca.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsq, one_smul, hAF]
  let S : Set (SmoothSphere 2) := {x | L x = qpos x}
  have hS_clopen : IsClopen S := by
    refine ⟨isClosed_eq L.continuous qpos.continuous, ?_⟩
    have hc : Sᶜ = {x | L x = qneg x} := by
      ext x; exact ⟨fun hx => (hcov x).resolve_left hx, fun h h1 => hdisj x (h1.symm.trans h)⟩
    exact isClosed_compl_iff.mp (hc ▸ isClosed_eq L.continuous qneg.continuous)
  let x₀ := smoothSphereBasepoint 2
  rcases isClopen_iff.mp hS_clopen with hE | hU
  · have h1 : L (-x₀) = qneg (-x₀) := (hcov (-x₀)).resolve_left fun h => Set.notMem_empty (-x₀) (hE ▸ h)
    have h2 : L x₀ = qpos x₀ :=
      (congrArg s.lift (rpProj_neg 2 x₀)).symm.trans (h1.trans (by
        change (Quotient.mk _ (F (-(-x₀))) : OrientedGrassmannian k N) = Quotient.mk _ (F x₀); rw [neg_neg]))
    exact Set.notMem_empty x₀ (hE ▸ h2)
  · have h1 : L (-x₀) = qpos (-x₀) := by rw [show (-x₀) ∈ S by rw [hU]; trivial]
    have h2 : L x₀ = qpos x₀ := by rw [show x₀ ∈ S by rw [hU]; trivial]
    exact hdisj x₀ (h2.symm.trans ((congrArg s.lift (rpProj_neg 2 x₀)).symm.trans h1))

/-- **Concrete `Pin⁺` Obstruction on `ℝℙ²`:** The Veronese embedding `veroneseRP2 : ℝℙ² ↪ ℝ⁶`
admits NO tangential `Pin⁺` (`= normal Pin⁻`) structure for any `N ≥ 6` and any `m : ℕ`. -/
theorem veroneseRP2_no_tangentialPinPlus (N m : ℕ) (hN : 2 + 4 ≤ N) :
    IsEmpty (NormalThetaStructure (tangentialPinPlusStructure 4 N m)
      ⟨normalGaussMap 2 veroneseRP2 veroneseRP2_imm hN,
        continuous_normalGaussMap contMDiff_veroneseRP2 veroneseRP2_imm hN⟩) :=
  rp2NoPinPlusLiftOfSingleFlipFrame (by omega) _
    ⟨fun x => padStiefel hN (veroneseNormalFrame x),
      (continuous_padStiefel hN).comp veroneseNormalFrame.continuous⟩
    (fun x => stiefelToGr_veroneseNormalFrame hN x)
    (fun x => by change padStiefel hN (veroneseNormalFrame (-x)) = _; rw [veroneseNormalFrame_neg, padStiefel_smul]; rfl)

/-- **Concrete Non-Orientability of `ℝℙ²`:** The Veronese embedding `veroneseRP2 : ℝℙ² ↪ ℝ⁶`
admits NO `SO(4)` orientation structure for any `N ≥ 6`. -/
theorem veroneseRP2_no_oriented (N : ℕ) (hN : 2 + 4 ≤ N) :
    IsEmpty (NormalThetaStructure (orientedStructure 4 N)
      ⟨normalGaussMap 2 veroneseRP2 veroneseRP2_imm hN,
        continuous_normalGaussMap contMDiff_veroneseRP2 veroneseRP2_imm hN⟩) :=
  rp2NoOrientedLiftOfSingleFlipFrame (by omega) _
    ⟨fun x => padStiefel hN (veroneseNormalFrame x),
      (continuous_padStiefel hN).comp veroneseNormalFrame.continuous⟩
    (fun x => stiefelToGr_veroneseNormalFrame hN x)
    (fun x => by change padStiefel hN (veroneseNormalFrame (-x)) = _; rw [veroneseNormalFrame_neg, padStiefel_smul]; rfl)

end SymmetryPhysics.Topology.GeometricBordism.Theta
