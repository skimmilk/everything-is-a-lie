/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinEmbeddingAndLocalSections

/-!
# Spinor Multiplicity Padding, Projected Norm, and Radial Vertical Deformation

Provides the `Spin(k)`-equivariant linear and spherical machinery for changing real spinor
multiplicity `m → m'` (`m ≤ m'`) in `spinStructure k N m`:

1. **Linear padding and projection (`spinSubInclCLM`, `spinSubProjCLM`, `spinSubProjVec`):**
   isometric inclusion `ℝ^{(m+1) × 2^k} →L[ℝ] ℝ^{(m'+1) × 2^k}` and its `Spin(k)`-equivariant
   orthogonal projection.
2. **Closed embedding on `BSpin` (`spinorPadEmbed`, `spinMultHom`, `spinMultHom_isClosedEmbedding`):**
   `TangentialHom (spinStructure k N m) (spinStructure k N m')` is a closed embedding.
3. **Projected norm and radial deformation (`spinSubNorm`, `normSpinor`, `exists_spinRadial_homotopy`):**
   continuous `Spin(k)`-invariant projected norm on `(spinStructure k N m').B` and straight-line
   vertical homotopy from `{0 < spinSubNorm}` into `Set.range (spinMultHom k N hmm').toFun`,
   fixing `Set.range (spinMultHom k N hmm').toFun` pointwise.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section SpinorPadding

/-- Linear zero-padding inclusion `ℝ^{(m+1) × 2^k} →L[ℝ] ℝ^{(m'+1) × 2^k}` (`m ≤ m'`). -/
def spinSubInclCLM {k m m' : ℕ} (_hmm' : m ≤ m') :
    EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (EuclideanSpace.equiv _ ℝ).symm fun ⟨j, S⟩ =>
        if hj : j.1 < m + 1 then v (⟨j.1, hj⟩, S) else 0
      map_add' := fun u v => PiLp.ext fun ⟨j, S⟩ => by
        change (if hj : j.1 < m + 1 then (u + v) (⟨j.1, hj⟩, S) else 0) =
          (if hj : j.1 < m + 1 then u (⟨j.1, hj⟩, S) else 0) + (if hj : j.1 < m + 1 then v (⟨j.1, hj⟩, S) else 0)
        split_ifs <;> simp
      map_smul' := fun c u => PiLp.ext fun ⟨j, S⟩ => by
        change (if hj : j.1 < m + 1 then (c • u) (⟨j.1, hj⟩, S) else 0) =
          c * (if hj : j.1 < m + 1 then u (⟨j.1, hj⟩, S) else 0)
        split_ifs <;> simp }

/-- Linear projection `ℝ^{(m'+1) × 2^k} →L[ℝ] ℝ^{(m+1) × 2^k}` dropping blocks `j ≥ m + 1`. -/
def spinSubProjCLM {k m m' : ℕ} (hmm' : m ≤ m') :
    EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (EuclideanSpace.equiv _ ℝ).symm fun ⟨j, S⟩ => u (⟨j.1, by omega⟩, S)
      map_add' := fun _ _ => PiLp.ext fun _ => rfl
      map_smul' := fun _ _ => PiLp.ext fun _ => rfl }

lemma norm_spinSubInclCLM {k m m' : ℕ} (hmm' : m ≤ m')
    (v : EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k))) : ‖spinSubInclCLM hmm' v‖ = ‖v‖ := by
  have hsq : ‖spinSubInclCLM hmm' v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    let e : Fin ((m + 1) + ((m' + 1) - (m + 1))) ≃ Fin (m' + 1) := finCongr (Nat.add_sub_of_le (by omega))
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have h2 : ∑ j : Fin ((m' + 1) - (m + 1)), ∑ S : Finset (Fin k),
        ‖spinSubInclCLM hmm' v (e (Fin.natAdd (m + 1) j), S)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun S _ => by
        change ‖if h : (e (Fin.natAdd (m + 1) j)).1 < m + 1 then _ else (0 : ℝ)‖ ^ 2 = 0
        rw [dif_neg (by simp [e]; omega)]; simp
    rw [h2, add_zero]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => by
      change ‖if h : (e (Fin.castAdd _ j)).1 < m + 1 then v (⟨_, h⟩, S) else (0 : ℝ)‖ ^ 2 = ‖v (j, S)‖ ^ 2
      rw [dif_pos (by simp [e]; omega)]; exact congrArg (fun a => ‖v (a, S)‖ ^ 2) (Fin.ext (by simp [e]))
  nlinarith [norm_nonneg (spinSubInclCLM hmm' v), norm_nonneg v]

lemma spinSubProj_comp_incl {k m m' : ℕ} (hmm' : m ≤ m')
    (v : EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k))) :
    spinSubProjCLM hmm' (spinSubInclCLM hmm' v) = v :=
  PiLp.ext fun ⟨j, S⟩ => by change (if hj : j.1 < m + 1 then v (⟨j.1, hj⟩, S) else 0) = v (j, S); rw [dif_pos j.2]

/-- Orthogonal projection `spinSubInclCLM ∘ spinSubProjCLM` onto the first `m + 1` spinor blocks. -/
def spinSubProjVec {k m m' : ℕ} (hmm' : m ≤ m') :
    EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k)) :=
  (spinSubInclCLM hmm').comp (spinSubProjCLM hmm')

lemma spinSubProjVec_apply {k m m' : ℕ} (hmm' : m ≤ m')
    (u : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) (j : Fin (m' + 1)) (S : Finset (Fin k)) :
    spinSubProjVec hmm' u (j, S) = if j.1 < m + 1 then u (j, S) else 0 := by
  change (if hj : j.1 < m + 1 then u (⟨j.1, by omega⟩, S) else 0) = if j.1 < m + 1 then u (j, S) else 0
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj, if_pos hj]
  · rw [dif_neg hj, if_neg hj]

lemma spinSubProjVec_idem {k m m' : ℕ} (hmm' : m ≤ m')
    (u : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) :
    spinSubProjVec hmm' (spinSubProjVec hmm' u) = spinSubProjVec hmm' u := by
  change spinSubInclCLM hmm' (spinSubProjCLM hmm' (spinSubInclCLM hmm' (spinSubProjCLM hmm' u))) = _
  rw [spinSubProj_comp_incl]; rfl

lemma spinSubProjVec_pinAct {k m m' : ℕ} (hmm' : m ≤ m') (g : SpinGroup k)
    (u : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) :
    spinSubProjVec hmm' (pinActRealVec false g.1 u) = pinActRealVec false g.1 (spinSubProjVec hmm' u) := by
  apply PiLp.ext; rintro ⟨j, S⟩; rw [spinSubProjVec_apply]
  change (if j.1 < m + 1 then cliffordRep false k g.1.1 _ S else 0) = cliffordRep false k g.1.1 _ S
  by_cases hj : j.1 < m + 1
  · rw [if_pos hj]
    exact congrArg (fun v => cliffordRep false k g.1.1 v S) (PiLp.ext fun T => by
      change u (j, T) = spinSubProjVec hmm' u (j, T); rw [spinSubProjVec_apply, if_pos hj])
  · rw [if_neg hj, show ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => spinSubProjVec hmm' u (j, T)) = 0
        from PiLp.ext fun T => by change spinSubProjVec hmm' u (j, T) = 0; rw [spinSubProjVec_apply, if_neg hj],
      map_zero]; rfl

lemma norm_spinSubProjVec_le {k m m' : ℕ} (hmm' : m ≤ m')
    (u : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))) : ‖spinSubProjVec hmm' u‖ ≤ ‖u‖ := by
  have hsq : ‖spinSubProjVec hmm' u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ⟨j, S⟩ _ => by rw [spinSubProjVec_apply]; split_ifs <;> [exact le_rfl; exact by simp [sq_nonneg]]
  nlinarith [norm_nonneg (spinSubProjVec hmm' u), norm_nonneg u]

/-- `Spin(k)`-equivariant zero-padding inclusion `RealSpinorSphere k (m + 1) → RealSpinorSphere k (m' + 1)`. -/
def spinorPadEmbed {k m m' : ℕ} (hmm' : m ≤ m') :
    C(RealSpinorSphere k (m + 1), RealSpinorSphere k (m' + 1)) where
  toFun s := ⟨spinSubInclCLM hmm' s.1, by
    rw [mem_sphere_zero_iff_norm, norm_spinSubInclCLM]; exact mem_sphere_zero_iff_norm.mp s.2⟩
  continuous_toFun := Continuous.subtype_mk ((spinSubInclCLM hmm').continuous.comp continuous_subtype_val) _

lemma spinorPadEmbed_smul {k m m' : ℕ} (hmm' : m ≤ m') (g : SpinGroup k)
    (s : RealSpinorSphere k (m + 1)) : spinorPadEmbed hmm' (g • s) = g • spinorPadEmbed hmm' s := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change (if hj : j.1 < m + 1 then cliffordRep false k g.1.1 _ S else 0) = cliffordRep false k g.1.1 _ S
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj]
    exact congrArg (fun u => cliffordRep false k g.1.1 u S) (PiLp.ext fun T => by
      change s.1 (⟨j.1, hj⟩, T) = if h : j.1 < m + 1 then s.1 (⟨j.1, h⟩, T) else 0; rw [dif_pos hj])
  · rw [dif_neg hj, show ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (spinorPadEmbed hmm' s).1 (j, T)) = 0
        from PiLp.ext fun T => by change (if h : j.1 < m + 1 then _ else (0 : ℝ)) = 0; rw [dif_neg hj],
      map_zero]; rfl

lemma spinorPadEmbed_injective {k m m' : ℕ} (hmm' : m ≤ m') :
    Injective (spinorPadEmbed (k := k) hmm') := fun s₁ s₂ h => Subtype.ext <| by
  simpa [spinorPadEmbed, spinSubProj_comp_incl] using congrArg (fun s : RealSpinorSphere k (m' + 1) => spinSubProjCLM hmm' s.1) h

private lemma continuous_soCompSpin (k : ℕ) : Continuous ((soToOrthogonal k).comp (spinToSO k)) :=
  (continuous_soToOrthogonal k).comp (continuous_spinToSO k)

/-- Tangential morphism `spinStructure k N m → spinStructure k N m'` induced by `spinorPadEmbed`. -/
def spinMultHom (k N : ℕ) {m m' : ℕ} (hmm' : m ≤ m') :
    TangentialHom (spinStructure k N m) (spinStructure k N m') :=
  principalTangentialHom (continuous_soCompSpin k) (continuous_soCompSpin k)
    (MonoidHom.id (SpinGroup k)) (fun _ => rfl) (spinorPadEmbed hmm') (spinorPadEmbed_smul hmm')

@[simp] lemma spinMultHom_mk (k N : ℕ) {m m' : ℕ} (hmm' : m ≤ m')
    (p : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N) :
    (spinMultHom k N hmm').toFun (Quotient.mk _ p) =
      (Quotient.mk _ ⟨p.frame, spinorPadEmbed hmm' p.fiber⟩ : (spinStructure k N m').B) := rfl

lemma spinMultHom_injective (k N : ℕ) {m m' : ℕ} (hmm' : m ≤ m') :
    Injective (spinMultHom k N hmm').toFun := fun b₁ b₂ h =>
  Quotient.inductionOn₂ b₁ b₂ (fun p₁ p₂ heq => by
    rw [spinMultHom_mk, spinMultHom_mk] at heq
    obtain ⟨g, hg⟩ := Quotient.exact heq
    exact Quotient.sound ⟨g, principalTotalEquivProd.injective (Prod.ext (congrArg PrincipalTotal.frame hg)
      (spinorPadEmbed_injective hmm' ((spinorPadEmbed_smul hmm' g p₂.fiber).trans (congrArg PrincipalTotal.fiber hg))))⟩) h

lemma spinMultHom_isClosedEmbedding (k N : ℕ) {m m' : ℕ} (hmm' : m ≤ m') :
    Topology.IsClosedEmbedding (spinMultHom k N hmm').toFun :=
  have : CompactSpace (spinStructure k N m).B := inferInstanceAs (CompactSpace (PrincipalClassifyingSpace _ _ _ _))
  have : T2Space (spinStructure k N m').B := (spinStructure k N m').t2B
  (spinMultHom k N hmm').toFun.continuous.isClosedEmbedding (spinMultHom_injective k N hmm')

/-- Continuous `Spin(k)`-invariant projected norm `‖π_sub(s)‖` on `(spinStructure k N m').B`. -/
def spinSubNorm {k N m m' : ℕ} (hmm' : m ≤ m') : C((spinStructure k N m').B, ℝ) where
  toFun := Quotient.lift (fun p => ‖spinSubProjVec hmm' p.fiber.1‖) fun _ p₂ ⟨g, hg⟩ => by
    dsimp only at hg; rw [← hg]
    change ‖spinSubProjVec hmm' (pinActRealVec false g.1 p₂.fiber.1)‖ = ‖spinSubProjVec hmm' p₂.fiber.1‖
    rw [spinSubProjVec_pinAct, norm_pinActRealVec]
  continuous_toFun := ((spinSubProjVec hmm').continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp principalTotalHomeoProd.continuous))).norm.quotient_lift _

lemma spinSubNorm_mem_range {k N m m' : ℕ} (hmm' : m ≤ m') {b : (spinStructure k N m').B}
    (hb : b ∈ Set.range (spinMultHom k N hmm').toFun) : spinSubNorm hmm' b = 1 := by
  rcases hb with ⟨a, rfl⟩
  induction a using Quotient.inductionOn with | h p =>
  rw [spinMultHom_mk]
  change ‖spinSubInclCLM hmm' (spinSubProjCLM hmm' (spinSubInclCLM hmm' p.fiber.1))‖ = 1
  rw [spinSubProj_comp_incl, norm_spinSubInclCLM]; exact mem_sphere_zero_iff_norm.mp p.fiber.2

/-- Normalize a nonzero spinor vector onto `RealSpinorSphere`. -/
def normSpinor {k m : ℕ} (v : EuclideanSpace ℝ (Fin m × Finset (Fin k))) (hv : v ≠ 0) :
    RealSpinorSphere k m :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma pinActRealVec_linear {k m : ℕ} (g : SpinGroup k) (a c : ℝ)
    (u v : EuclideanSpace ℝ (Fin m × Finset (Fin k))) :
    pinActRealVec false g.1 (a • u + c • v) = a • pinActRealVec false g.1 u + c • pinActRealVec false g.1 v := by
  apply PiLp.ext; rintro ⟨j, S⟩
  change cliffordRep false k g.1.1 _ S = a * cliffordRep false k g.1.1 _ S + c * cliffordRep false k g.1.1 _ S
  rw [show ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (a • u + c • v) (j, T)) =
      a • ((EuclideanSpace.equiv _ ℝ).symm fun T => u (j, T)) +
      c • ((EuclideanSpace.equiv _ ℝ).symm fun T => v (j, T)) from PiLp.ext fun _ => rfl,
    map_add, map_smul, map_smul]; rfl

/-- Straight-line vertical deformation from `{0 < spinSubNorm}` into `Set.range (spinMultHom k N hmm')`. -/
theorem exists_spinRadial_homotopy {k N m m' : ℕ} (hmm' : m ≤ m')
    {W : Type*} [TopologicalSpace W] (b : C(W, (spinStructure k N m').B))
    (hpos : ∀ x, 0 < spinSubNorm hmm' (b x)) :
    ∃ H : C(unitInterval × W, (spinStructure k N m').B),
      (∀ x, H (0, x) = b x) ∧
      (∀ t x, (spinStructure k N m').map (H (t, x)) = (spinStructure k N m').map (b x)) ∧
      (∀ t x, b x ∈ Set.range (spinMultHom k N hmm').toFun → H (t, x) = b x) ∧
      (∀ x, H (1, x) ∈ Set.range (spinMultHom k N hmm').toFun) := by
  let Uopen : Set (spinStructure k N m').B := {y | 0 < spinSubNorm hmm' y}
  have hUopen : IsOpen Uopen := isOpen_lt continuous_const (spinSubNorm hmm').continuous
  let Popen : Set (PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m' + 1)) N) := {p | 0 < ‖spinSubProjVec hmm' p.fiber.1‖}
  have hPopen : IsOpen Popen := isOpen_lt continuous_const ((spinSubProjVec hmm').continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp principalTotalHomeoProd.continuous))).norm
  have hne : ∀ (t : unitInterval) (p : Popen),
      (1 - (t : ℝ)) • p.1.fiber.1 + (t : ℝ) • spinSubProjVec hmm' p.1.fiber.1 ≠ 0 := fun t p h0 => by
    have hp := congrArg (spinSubProjVec hmm') h0
    rw [map_add, map_smul, map_smul, spinSubProjVec_idem, ← add_smul, show (1 - (t : ℝ)) + (t : ℝ) = 1 by ring,
      one_smul, map_zero] at hp
    have hpos_p : 0 < ‖spinSubProjVec hmm' p.1.fiber.1‖ := p.2
    exact ne_of_gt hpos_p (by rw [hp, norm_zero])
  let radTotal : unitInterval × Popen → PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m' + 1)) N := fun ⟨t, p⟩ =>
    ⟨p.1.frame, normSpinor ((1 - (t : ℝ)) • p.1.fiber.1 + (t : ℝ) • spinSubProjVec hmm' p.1.fiber.1) (hne t p)⟩
  have hrad_cont : Continuous radTotal := principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    (continuous_fst.comp (principalTotalHomeoProd.continuous.comp (continuous_subtype_val.comp continuous_snd))).prodMk <|
      Continuous.subtype_mk (by
        have hfib : Continuous (fun q : unitInterval × Popen => q.2.1.fiber.1) :=
          continuous_subtype_val.comp (continuous_snd.comp (principalTotalHomeoProd.continuous.comp
            (continuous_subtype_val.comp continuous_snd)))
        have hv : Continuous (fun q : unitInterval × Popen =>
            (1 - (q.1 : ℝ)) • q.2.1.fiber.1 + (q.1 : ℝ) • spinSubProjVec hmm' q.2.1.fiber.1) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hfib).add
            ((continuous_subtype_val.comp continuous_fst).smul ((spinSubProjVec hmm').continuous.comp hfib))
        exact (hv.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q.1 q.2)).smul hv) _
  let qmap : Popen → Uopen := fun p => ⟨Quotient.mk _ p.1, p.2⟩
  have : ContinuousSMul (SpinGroup k) (PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m' + 1)) N) :=
    continuousSMul_principalTotal (continuous_soCompSpin k)
  have hq_open : IsOpenQuotientMap qmap := by
    have hoq := isOpenQuotientMap_orbitRel_mk (G := SpinGroup k)
      (X := PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m' + 1)) N)
    refine ⟨fun ⟨b', hb'⟩ => by obtain ⟨p, rfl⟩ := hoq.surjective b'; exact ⟨⟨p, hb'⟩, rfl⟩,
      Continuous.subtype_mk (hoq.continuous.comp continuous_subtype_val) _, fun V hV => ?_⟩
    have himg : Subtype.val '' (qmap '' V) = Quotient.mk _ '' (Subtype.val '' V) := by
      ext y; constructor
      · rintro ⟨⟨_, _⟩, ⟨⟨p, hp⟩, hpV, heq⟩, rfl⟩
        exact ⟨p, ⟨⟨p, hp⟩, hpV, rfl⟩, congrArg Subtype.val heq⟩
      · rintro ⟨p, ⟨⟨q, hq⟩, hqV, rfl⟩, rfl⟩
        exact ⟨qmap ⟨q, hq⟩, ⟨⟨q, hq⟩, hqV, rfl⟩, rfl⟩
    exact hUopen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
      (himg ▸ hoq.isOpenMap _ (hPopen.isOpenMap_subtype_val V hV))
  have hrad_inv : ∀ (t : unitInterval) (p₁ p₂ : Popen), qmap p₁ = qmap p₂ →
      (Quotient.mk _ (radTotal (t, p₁)) : (spinStructure k N m').B) = Quotient.mk _ (radTotal (t, p₂)) := by
    intro t p₁ p₂ hq; obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hq)
    refine Quotient.sound ⟨g, principalTotalEquivProd.injective (Prod.ext (congrArg PrincipalTotal.frame hg) (Subtype.ext ?_))⟩
    have hfib : p₁.1.fiber.1 = pinActRealVec false g.1 p₂.1.fiber.1 := (congrArg (fun p => p.fiber.1) hg).symm
    change pinActRealVec false g.1 (‖_‖⁻¹ • _) = ‖_‖⁻¹ • _
    have hsm : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin k))),
        pinActRealVec false g.1 (c • u) = c • pinActRealVec false g.1 u := fun c u => by
      simpa using pinActRealVec_linear g c 0 u 0
    rw [hsm, pinActRealVec_linear, ← spinSubProjVec_pinAct, ← hfib]
    congr 1; congr 1; rw [← norm_pinActRealVec false g.1, pinActRealVec_linear, ← spinSubProjVec_pinAct, ← hfib]
  let rawH : unitInterval × Uopen → (spinStructure k N m').B := fun ⟨t, u⟩ =>
    Quotient.mk _ (radTotal (t, (hq_open.surjective u).choose))
  have hrawH_eq : ∀ (t : unitInterval) (p : Popen), rawH (t, qmap p) = Quotient.mk _ (radTotal (t, p)) :=
    fun t p => hrad_inv t _ p (hq_open.surjective (qmap p)).choose_spec
  have hrawH_cont : Continuous rawH := (IsOpenQuotientMap.id.prodMap hq_open).isQuotientMap.continuous_iff.mpr <|
    (continuous_quotient_mk'.comp hrad_cont).congr fun ⟨t, p⟩ => (hrawH_eq t p).symm
  refine ⟨⟨fun q => rawH (q.1, ⟨b q.2, hpos q.2⟩),
      hrawH_cont.comp (continuous_fst.prodMk (Continuous.subtype_mk (b.continuous.comp continuous_snd) _))⟩,
    fun x => ?_, fun t x => ?_, fun t x hmem => ?_, fun x => ?_⟩
  · obtain ⟨p, hp⟩ := hq_open.surjective ⟨b x, hpos x⟩
    change rawH (0, ⟨b x, hpos x⟩) = b x; rw [← hp, hrawH_eq 0 p]
    have hbx : (Quotient.mk _ p.1 : (spinStructure k N m').B) = b x := congrArg Subtype.val hp
    rw [← hbx]
    apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
    change ‖(1 - (0 : ℝ)) • p.1.fiber.1 + (0 : ℝ) • spinSubProjVec hmm' p.1.fiber.1‖⁻¹ • _ = p.1.fiber.1
    simp [mem_sphere_zero_iff_norm.mp p.1.fiber.2]
  · obtain ⟨p, hp⟩ := hq_open.surjective ⟨b x, hpos x⟩
    change (spinStructure k N m').map (rawH (t, ⟨b x, hpos x⟩)) = (spinStructure k N m').map (b x)
    rw [← hp, hrawH_eq t p]
    have hbx : (Quotient.mk _ p.1 : (spinStructure k N m').B) = b x := congrArg Subtype.val hp
    rw [← hbx]; rfl
  · rcases hmem with ⟨a, ha⟩; induction a using Quotient.inductionOn with | h p =>
    rw [spinMultHom_mk] at ha
    have hsp : spinSubProjVec hmm' (spinorPadEmbed hmm' p.fiber).1 = (spinorPadEmbed hmm' p.fiber).1 := by
      change spinSubInclCLM hmm' (spinSubProjCLM hmm' (spinSubInclCLM hmm' p.fiber.1)) = _; rw [spinSubProj_comp_incl]; rfl
    have hp_mem : PrincipalTotal.mk p.frame (spinorPadEmbed hmm' p.fiber) ∈ Popen := by
      change 0 < ‖spinSubProjVec hmm' (spinorPadEmbed hmm' p.fiber).1‖
      rw [hsp, mem_sphere_zero_iff_norm.mp (spinorPadEmbed hmm' p.fiber).2]; norm_num
    have hqeq : qmap ⟨⟨p.frame, spinorPadEmbed hmm' p.fiber⟩, hp_mem⟩ = ⟨b x, hpos x⟩ := Subtype.ext ha
    change rawH (t, ⟨b x, hpos x⟩) = b x; rw [← hqeq, hrawH_eq t _, ← ha]
    apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
    change ‖(1 - (t : ℝ)) • _ + (t : ℝ) • _‖⁻¹ • _ = _
    rw [hsp, ← add_smul, show (1 - (t : ℝ)) + (t : ℝ) = 1 by ring, one_smul,
      mem_sphere_zero_iff_norm.mp (spinorPadEmbed hmm' p.fiber).2, inv_one, one_smul]; rfl
  · obtain ⟨p, hp⟩ := hq_open.surjective ⟨b x, hpos x⟩
    change rawH (1, ⟨b x, hpos x⟩) ∈ Set.range (spinMultHom k N hmm').toFun; rw [← hp, hrawH_eq 1 p]
    let w := spinSubProjCLM hmm' p.1.fiber.1
    have hw0 : w ≠ 0 := fun h0 => ne_of_gt (show 0 < ‖spinSubProjVec hmm' p.1.fiber.1‖ from p.2)
      (by change ‖spinSubInclCLM hmm' w‖ = 0; rw [h0, map_zero, norm_zero])
    refine ⟨Quotient.mk _ ⟨p.1.frame, normSpinor w hw0⟩, ?_⟩
    rw [spinMultHom_mk]
    apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext rfl (Subtype.ext ?_)
    change spinSubInclCLM hmm' (‖w‖⁻¹ • w) =
      ‖(1 - (1 : ℝ)) • p.1.fiber.1 + (1 : ℝ) • spinSubInclCLM hmm' w‖⁻¹ •
        ((1 - (1 : ℝ)) • p.1.fiber.1 + (1 : ℝ) • spinSubInclCLM hmm' w)
    rw [sub_self, zero_smul, zero_add, one_smul, map_smul, norm_spinSubInclCLM]

/-- Concrete non-vacuous sanity check: `spinMultHom 2 4 (0 ≤ 1)` is a closed embedding and
`spinSubNorm` equals `1` on its image. -/
theorem spinorPadding_sanity (b : (spinStructure 2 4 0).B) :
    Topology.IsClosedEmbedding (spinMultHom 2 4 (by omega : 0 ≤ 1)).toFun ∧
    spinSubNorm (by omega : 0 ≤ 1) ((spinMultHom 2 4 (by omega : 0 ≤ 1)).toFun b) = 1 :=
  ⟨spinMultHom_isClosedEmbedding 2 4 (by omega), spinSubNorm_mem_range (by omega) ⟨b, rfl⟩⟩

end SpinorPadding

end SymmetryPhysics.Topology.GeometricBordism.Theta
