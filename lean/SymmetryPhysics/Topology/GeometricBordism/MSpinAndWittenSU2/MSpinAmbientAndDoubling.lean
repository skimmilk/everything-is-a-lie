/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.SpinorPerturbation
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinPi1Stable

/-!
# Ambient-Dimension Stability and Spinor Doubling for `Spin` Bordism

1. **Ambient-dimension stability (`padSpinB`, `spinBordismAmbientHom`, `spinBordismAmbientEquiv`):**
   for `d + k + 2 ≤ N ≤ N'`, zero-row padding `padSpinB hNN'` is a closed embedding yielding
   `Ω_d^{Spin(k, N, m)}(X) ≃+ Ω_d^{Spin(k, N', m)}(X)`.
2. **Spinor doubling (`spinorDoubleEquiv`, `spinDoubleStabHom`, `mem_range_spinDoubleStabHom_iff`):**
   equivariant homeomorphism `RealSpinorSphere k (2 * m + 2) ≃ₜ RealSpinorSphere (k + 1) (m + 1)`
   showing `spinDoubleStabHom` is a closed embedding onto `{b | (map b)_{N, N} = 1}` (`1 ≤ k`)
   and factors `spinStabHom` through `spinMultHom`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.PontryaginThom SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Ambient Dimension Stability `N → N'` -/

section AmbientStability

/-- Padding map `(spinStructure k N m).B → (spinStructure k N' m).B` for `N ≤ N'`. -/
def padSpinB {k N N' m : ℕ} (hNN' : N ≤ N') :
    C((spinStructure k N m).B, (spinStructure k N' m).B) where
  toFun := Quotient.lift (fun p => Quotient.mk _ (PrincipalTotal.mk (padStiefel hNN' p.frame) p.fiber))
    fun _ p₂ ⟨g, hg⟩ => Quotient.sound ⟨g, by
      dsimp only at hg ⊢; rw [← hg]; change PrincipalTotal.mk _ _ = PrincipalTotal.mk _ _
      congr 1; exact (padStiefel_smul hNN' _ p₂.frame).symm⟩
  continuous_toFun := (continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    ((continuous_padStiefel hNN').comp (continuous_fst.comp principalTotalHomeoProd.continuous)).prodMk
      (continuous_snd.comp principalTotalHomeoProd.continuous)).quotient_lift _

lemma stiefelToGr_padStiefel {k N N' : ℕ} (hNN' : N ≤ N') (F : Stiefel k N) :
    stiefelToGr (padStiefel hNN' F) = padGr hNN' (stiefelToGr F) := by
  apply Subtype.ext; ext i j
  change (∑ a : Fin k, (padStiefel hNN' F).1 i a * (padStiefel hNN' F).1 j a) = _
  rw [padGr_apply]; by_cases hi : i.1 < N <;> by_cases hj : j.1 < N
  · rw [dif_pos hi, dif_pos hj]; exact Finset.sum_congr rfl fun a _ => by simp [padStiefel, dif_pos hi, dif_pos hj]
  · rw [dif_pos hi, dif_neg hj]; exact Finset.sum_eq_zero fun a _ => by simp [padStiefel, dif_neg hj]
  · rw [dif_neg hi]; exact Finset.sum_eq_zero fun a _ => by simp [padStiefel, dif_neg hi]
  · rw [dif_neg hi]; exact Finset.sum_eq_zero fun a _ => by simp [padStiefel, dif_neg hi]

lemma map_padSpinB {k N N' m : ℕ} (hNN' : N ≤ N') (b : (spinStructure k N m).B) :
    (spinStructure k N' m).map (padSpinB hNN' b) = padGr hNN' ((spinStructure k N m).map b) :=
  Quotient.inductionOn' b fun p => stiefelToGr_padStiefel hNN' p.frame

lemma padStiefel_injective {k N N' : ℕ} (hNN' : N ≤ N') : Injective (padStiefel (k := k) hNN') := by
  intro F₁ F₂ h; apply Subtype.ext; ext i a
  have := congrFun (congrFun (congrArg Subtype.val h) ⟨i.1, lt_of_lt_of_le i.2 hNN'⟩) a
  simpa [padStiefel, i.2] using this

lemma padSpinB_isClosedEmbedding {k N N' m : ℕ} (hNN' : N ≤ N') :
    Topology.IsClosedEmbedding (padSpinB (k := k) (m := m) hNN') := by
  have _ : CompactSpace (spinStructure k N m).B := inferInstanceAs (CompactSpace (PrincipalClassifyingSpace _ _ _ _))
  refine (padSpinB hNN').continuous.isClosedEmbedding fun b₁ b₂ h => ?_
  induction b₁ using Quotient.inductionOn' with | h p₁ =>
  induction b₂ using Quotient.inductionOn' with | h p₂ =>
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact Quotient.sound ⟨g, principalTotalEquivProd.injective <| Prod.ext
    (padStiefel_injective hNN' (by
      change padStiefel hNN' ((soToOrthogonal k (spinToSO k g)) • p₂.frame) = padStiefel hNN' p₁.frame
      rw [padStiefel_smul]; exact congrArg PrincipalTotal.frame hg))
    (congrArg PrincipalTotal.fiber hg)⟩

lemma mem_range_padSpinB_iff {k N N' m : ℕ} (hNN' : N ≤ N') (b : (spinStructure k N' m).B) :
    b ∈ Set.range (padSpinB (k := k) (m := m) hNN') ↔
      ∀ i : Fin N', N ≤ i.1 → ((spinStructure k N' m).map b).1 i i = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ i hi; rw [map_padSpinB, padGr_apply, dif_neg (not_lt.mpr hi)]
  · intro h0; induction b using Quotient.inductionOn' with | h p =>
    have hrow : ∀ i : Fin N', N ≤ i.1 → ∀ a : Fin k, p.frame.1 i a = 0 := fun i hi a => by
      have hsum : ∑ c : Fin k, p.frame.1 i c * p.frame.1 i c = 0 := h0 i hi
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hsum a (Finset.mem_univ a))
    let F₀ : Stiefel k N := ⟨Matrix.of fun i a => p.frame.1 ⟨i.1, lt_of_lt_of_le i.2 hNN'⟩ a, by
      ext a b; rw [Matrix.mul_apply]; have h1 := congrFun (congrFun p.frame.2 a) b
      rw [Matrix.mul_apply] at h1; rw [← h1]
      let eN : Fin (N + (N' - N)) ≃ Fin N' := finCongr (Nat.add_sub_of_le hNN')
      rw [← eN.sum_comp, Fin.sum_univ_add]
      have hz : ∑ j : Fin (N' - N), p.frame.1ᵀ a (eN (Fin.natAdd N j)) * p.frame.1 (eN (Fin.natAdd N j)) b = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [Matrix.transpose_apply, hrow _ (by simp [eN]) a, zero_mul]
      rw [hz, add_zero]; exact Finset.sum_congr rfl fun j _ => rfl⟩
    have hpad : padStiefel hNN' F₀ = p.frame := Subtype.ext <| by
      ext i a; change (if hi : i.1 < N then p.frame.1 ⟨i.1, lt_of_lt_of_le hi hNN'⟩ a else 0) = p.frame.1 i a
      by_cases hi : i.1 < N <;> [rw [dif_pos hi]; rw [dif_neg hi, hrow i (not_lt.mp hi) a]]
    exact ⟨Quotient.mk _ ⟨F₀, p.fiber⟩, congrArg (Quotient.mk _) (principalTotalEquivProd.injective (Prod.ext hpad rfl))⟩

private lemma padGr_projMat {D N N' : ℕ} (hDN : D ≤ N) (hNN' : N ≤ N')
    (P : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) (i j : Fin N') :
    (if hi : i.1 < N then if hj : j.1 < N then
      (padVec hDN (P (projVec hDN (EuclideanSpace.single (⟨j.1, hj⟩ : Fin N) 1)))) ⟨i.1, hi⟩ else 0 else 0) =
    (padVec (le_trans hDN hNN') (P (projVec (le_trans hDN hNN') (EuclideanSpace.single j 1)))) i := by
  by_cases hi : i.1 < D
  · rw [dif_pos (lt_of_lt_of_le hi hDN), padVec_apply_lt (le_trans hDN hNN') _ hi]
    by_cases hj : j.1 < D
    · rw [dif_pos (lt_of_lt_of_le hj hDN), padVec_apply_lt hDN _ hi,
        projVec_single_lt hDN (show (⟨j.1, lt_of_lt_of_le hj hDN⟩ : Fin N).1 < D from hj),
        projVec_single_lt (le_trans hDN hNN') hj]
    · by_cases hjN : j.1 < N
      · rw [dif_pos hjN, padVec_apply_lt hDN _ hi,
          projVec_single_ge hDN (show D ≤ (⟨j.1, hjN⟩ : Fin N).1 from not_lt.mp hj),
          projVec_single_ge (le_trans hDN hNN') (not_lt.mp hj)]
      · rw [dif_neg hjN, projVec_single_ge (le_trans hDN hNN') (not_lt.mp hj), map_zero]; rfl
  · rw [padVec_apply_ge (le_trans hDN hNN') _ (not_lt.mp hi)]
    split_ifs with hiN hjN
    · exact padVec_apply_ge hDN _ (not_lt.mp hi)
    · rfl
    · rfl

private lemma padGr_injective {k N N' : ℕ} (hNN' : N ≤ N') : Injective (padGr (k := k) hNN') := by
  intro P Q h; apply Subtype.ext; ext i j
  have := congrFun (congrFun (congrArg Subtype.val h) ⟨i.1, lt_of_lt_of_le i.2 hNN'⟩) ⟨j.1, lt_of_lt_of_le j.2 hNN'⟩
  simpa [padGr_apply, i.2, j.2] using this

/-- Push a `Spin(k, N, m)` singular manifold to ambient dimension `N' ≥ N`. -/
def spinManifoldAmbientPad {d k N N' m : ℕ} {hN : d + k ≤ N} (hNN' : N ≤ N') {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold d k N hN (spinStructure k N m) X) :
    ThetaSingularManifold d k N' (le_trans hN hNN') (spinStructure k N' m) X where
  M := s.M; e := s.e; e_smooth := s.e_smooth; e_inj := s.e_inj; e_imm := s.e_imm; f := s.f
  lift := ⟨(padSpinB hNN').comp s.lift.lift, fun x =>
    (map_padSpinB hNN' (s.lift.lift x)).trans <| (congrArg (padGr hNN') (s.lift.map_lift x)).trans <|
      Subtype.ext <| Matrix.ext fun i j => (padGr_apply _ _ _ _).trans (padGr_projMat hN hNN' (normalProj d s.e x) i j)⟩

/-- Ambient-dimension stabilization homomorphism `Ω_d^{Spin(k, N, m)}(X) →+ Ω_d^{Spin(k, N', m)}(X)`. -/
def spinBordismAmbientHom {d k N N' m : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N) (hNN' : N ≤ N')
    (X : Type*) [TopologicalSpace X] :
    ThetaBordismGroup d k N h2 hN2 (spinStructure k N m) X →+
      ThetaBordismGroup d k N' h2 (le_trans hN2 hNN') (spinStructure k N' m) X where
  toFun := Quotient.lift (fun s => ThetaBordismGroup.mk (spinManifoldAmbientPad hNN' s)) fun _ _ ⟨B⟩ =>
    ThetaBordismGroup.sound ⟨⟨B.L, B.L_pos, B.δ, B.δ_pos, B.δ_lt, B.U, B.E, B.E_smooth, B.E_inj, B.E_imm,
      B.tau_bounds, B.slab_compact, B.leftCollar, B.rightCollar, B.leftCollar_E, B.rightCollar_E, B.F,
      B.leftCollar_F, B.rightCollar_F,
      ⟨(padSpinB hNN').comp B.lift.lift, fun z =>
        (map_padSpinB hNN' (B.lift.lift z)).trans <| (congrArg (padGr hNN') (B.lift.map_lift z)).trans <|
          Subtype.ext <| Matrix.ext fun i j => (padGr_apply _ _ _ _).trans (padGr_projMat (by omega) hNN' (normalProj (d + 1) B.E z) i j)⟩,
      fun x r => congrArg (padSpinB hNN') (B.leftCollar_lift x r),
      fun y r => congrArg (padSpinB hNN') (B.rightCollar_lift y r)⟩⟩
  map_zero' := ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 d) PEmpty ∞)
    (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)⟩
  map_add' a b := Quotient.inductionOn₂ a b fun s t => by
    let hpos : 0 < d + k := by omega
    have B₁ : ThetaBordism (by omega) (spinManifoldAmbientPad hNN' (s.sum hpos t))
        ((spinManifoldAmbientPad hNN' s).disjointSum ((spinManifoldAmbientPad hNN' t).shift
          (ThetaSingularManifold.sepShift hpos s t • EuclideanSpace.single ⟨0, hpos⟩ 1))
          (fun x y h => by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k)) => v ⟨0, hpos⟩) h
            simp only [ThetaSingularManifold.shift, spinManifoldAmbientPad, PiLp.add_apply,
              PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
            linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])) :=
      ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 d) (s.M ⊕ t.M) ∞)
        (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
    obtain ⟨B₂⟩ := ThetaBordism.slideSecond h2 (by omega) (spinManifoldAmbientPad hNN' s)
      (spinManifoldAmbientPad hNN' t) (ThetaSingularManifold.sepShift hpos s t)
      (ThetaSingularManifold.sepShift hpos (spinManifoldAmbientPad hNN' s) (spinManifoldAmbientPad hNN' t))
      (fun x y h => by
        change (s.e x) ⟨0, hpos⟩ = (t.e y) ⟨0, hpos⟩ + ThetaSingularManifold.sepShift hpos s t at h
        linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])
      (fun x y h => by
        linarith [ThetaSingularManifold.sepShift_lt hpos (spinManifoldAmbientPad hNN' s) (spinManifoldAmbientPad hNN' t) x y])
    exact ThetaBordismGroup.sound ⟨B₁.trans B₂⟩

/-- `spinBordismAmbientHom` is bijective for `d + k + 2 ≤ N ≤ N'`. -/
theorem spinBordismAmbient_bijective {d k N N' m : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hNN' : N ≤ N') (X : Type*) [TopologicalSpace X] :
    Bijective (spinBordismAmbientHom (d := d) (k := k) (m := m) h2 hN2 hNN' X) := by
  let eP := (padSpinB_isClosedEmbedding (k := k) (m := m) hNN').isEmbedding.toHomeomorph
  constructor
  · intro a b hab; refine Quotient.inductionOn₂ a b (fun s t hab' => ?_) hab
    obtain ⟨B⟩ := ThetaBordismGroup.exact hab'
    have hmemB : ∀ z : B.U, B.lift.lift z ∈ Set.range (padSpinB (k := k) (m := m) hNN') := fun z =>
      (mem_range_padSpinB_iff hNN' (B.lift.lift z)).mpr fun i hi => by
        rw [B.lift.map_lift z]; exact padVec_apply_ge (by omega : d + k + 1 ≤ N') _ (by omega)
    refine ThetaBordismGroup.sound ⟨⟨B.L, B.L_pos, B.δ, B.δ_pos, B.δ_lt, B.U, B.E, B.E_smooth, B.E_inj, B.E_imm,
      B.tau_bounds, B.slab_compact, B.leftCollar, B.rightCollar, B.leftCollar_E, B.rightCollar_E, B.F, B.leftCollar_F, B.rightCollar_F,
      ⟨⟨fun z => eP.symm ⟨B.lift.lift z, hmemB z⟩, eP.symm.continuous.comp (Continuous.subtype_mk B.lift.lift.continuous _)⟩,
        fun z => padGr_injective hNN' <| (map_padSpinB hNN' _).symm.trans <|
          (congrArg (spinStructure k N' m).map (congrArg Subtype.val (eP.apply_symm_apply _))).trans <|
            (B.lift.map_lift z).trans (Subtype.ext <| Matrix.ext fun i j =>
              (padGr_apply _ _ _ _).trans (padGr_projMat (by omega : d + k + 1 ≤ N) hNN' (normalProj (d + 1) B.E z) i j)).symm⟩,
      fun x r => (padSpinB_isClosedEmbedding hNN').injective <| (congrArg Subtype.val (eP.apply_symm_apply _)).trans (B.leftCollar_lift x r),
      fun y r => (padSpinB_isClosedEmbedding hNN').injective <| (congrArg Subtype.val (eP.apply_symm_apply _)).trans (B.rightCollar_lift y r)⟩⟩
  · intro b; refine Quotient.inductionOn b fun s => ?_
    have hmemS : ∀ x : s.M, s.lift.lift x ∈ Set.range (padSpinB (k := k) (m := m) hNN') := fun x =>
      (mem_range_padSpinB_iff hNN' (s.lift.lift x)).mpr fun i hi => by
        rw [s.lift.map_lift x]; exact normalGaussMap_entry_eq_zero_of_ge s.e_imm (by omega) x (by omega) i
    let s₀ : ThetaSingularManifold d k N (by omega) (spinStructure k N m) X :=
      { M := s.M, e := s.e, e_smooth := s.e_smooth, e_inj := s.e_inj, e_imm := s.e_imm, f := s.f
        lift := ⟨⟨fun x => eP.symm ⟨s.lift.lift x, hmemS x⟩, eP.symm.continuous.comp (Continuous.subtype_mk s.lift.lift.continuous _)⟩,
          fun x => padGr_injective hNN' <| (map_padSpinB hNN' _).symm.trans <|
            (congrArg (spinStructure k N' m).map (congrArg Subtype.val (eP.apply_symm_apply _))).trans <|
              (s.lift.map_lift x).trans (Subtype.ext <| Matrix.ext fun i j =>
                (padGr_apply _ _ _ _).trans (padGr_projMat (by omega : d + k ≤ N) hNN' (normalProj d s.e x) i j)).symm⟩ }
    exact ⟨ThetaBordismGroup.mk s₀, ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega)
      (Diffeomorph.refl (𝓡 d) s.M ∞) (fun _ => rfl) (fun _ => rfl)
      (fun x => (congrArg Subtype.val (eP.apply_symm_apply ⟨s.lift.lift x, hmemS x⟩)).symm)⟩⟩

/-- Additive equivalence `Ω_d^{Spin(k, N, m)}(X) ≃+ Ω_d^{Spin(k, N', m)}(X)` for `d + k + 2 ≤ N ≤ N'`. -/
def spinBordismAmbientEquiv {d k N N' m : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hNN' : N ≤ N') (X : Type*) [TopologicalSpace X] :
    ThetaBordismGroup d k N h2 hN2 (spinStructure k N m) X ≃+
      ThetaBordismGroup d k N' h2 (le_trans hN2 hNN') (spinStructure k N' m) X :=
  AddEquiv.ofBijective (spinBordismAmbientHom h2 hN2 hNN' X) (spinBordismAmbient_bijective h2 hN2 hNN' X)

end AmbientStability

/-! ### 2. Spinor Doubling Equivalence and `spinDoubleStabHom` -/

section SpinorDoubling

private def spinorStepLinUpper (k : ℕ) : SpinorSpace k →ₗ[ℝ] SpinorSpace (k + 1) where
  toFun u := (EuclideanSpace.equiv (Finset (Fin (k + 1))) ℝ).symm fun S =>
    if Fin.last k ∈ S then u (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) else 0
  map_add' u v := PiLp.ext fun S => by
    change (if Fin.last k ∈ S then (u + v) _ else 0) = (if Fin.last k ∈ S then u _ else 0) + (if Fin.last k ∈ S then v _ else 0); split_ifs <;> simp
  map_smul' c u := PiLp.ext fun S => by
    change (if Fin.last k ∈ S then (c • u) _ else 0) = c * (if Fin.last k ∈ S then u _ else 0); split_ifs <;> simp

private lemma flipSign_preimage_castSucc' {k : ℕ} (S : Finset (Fin (k + 1))) (i : Fin k) :
    flipSign S (Fin.castSuccEmb i) =
      flipSign (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) i := by
  simp only [flipSign]; congr 1
  refine Finset.card_bij (fun x hx => (⟨x.1, lt_trans (Finset.mem_filter.mp hx).2 i.2⟩ : Fin k))
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (by
      have heq : Fin.castSuccEmb (⟨x.1, lt_trans (Finset.mem_filter.mp hx).2 i.2⟩ : Fin k) = x := Fin.ext rfl
      rw [heq]; exact (Finset.mem_filter.mp hx).1), (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun a : Fin k => a.1) h))
    (fun j hj => ⟨j.castSucc, Finset.mem_filter.mpr
      ⟨Finset.mem_preimage.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)

private lemma cliffordRep_cliffordEmbed_stepUpper (k : ℕ) (a : RealClifford false k) (u : SpinorSpace k) :
    cliffordRep false (k + 1) (cliffordEmbed Fin.castSuccEmb a) (spinorStepLinUpper k u) =
      spinorStepLinUpper k (cliffordRep false k a u) := by
  revert u
  induction a using CliffordAlgebra.induction with
  | algebraMap r => intro u; simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    intro u
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
    apply PiLp.ext; intro S
    change flipSign S (Fin.castSuccEmb i) * _ = if Fin.last k ∈ S then flipSign _ i * _ else 0
    have hne : Fin.last k ≠ Fin.castSuccEmb i := Fin.ne_of_gt i.castSucc_lt_last
    by_cases hL : Fin.last k ∈ S
    · rw [if_pos hL, flipSign_preimage_castSucc' S i]
      have hmem : Fin.castSuccEmb i ∈ S ↔ i ∈ S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) := by
        simp [Finset.mem_preimage]
      by_cases hi : Fin.castSuccEmb i ∈ S
      · rw [if_pos hi, if_pos (hmem.mp hi)]
        change flipSign _ i * (if Fin.last k ∈ S.erase (Fin.castSuccEmb i) then _ else 0) = _
        rw [if_pos (Finset.mem_erase.mpr ⟨hne, hL⟩)]
        exact congrArg (flipSign _ i * u ·) (by ext j; simp [Finset.mem_preimage, Finset.mem_erase])
      · rw [if_neg hi, if_neg (mt hmem.mpr hi)]
        change flipSign _ i * (pinSign false * (if Fin.last k ∈ insert (Fin.castSuccEmb i) S then _ else 0)) = _
        rw [if_pos (Finset.mem_insert_of_mem hL)]
        exact congrArg (fun T => flipSign _ i * (pinSign false * u T)) (by ext j; simp [Finset.mem_preimage, Finset.mem_insert])
    · rw [if_neg hL]
      split_ifs with hi
      · change flipSign S (Fin.castSuccEmb i) * (if Fin.last k ∈ S.erase (Fin.castSuccEmb i) then _ else 0) = 0
        rw [if_neg (fun h => hL (Finset.mem_of_mem_erase h)), mul_zero]
      · change flipSign S (Fin.castSuccEmb i) * (pinSign false * (if Fin.last k ∈ insert (Fin.castSuccEmb i) S then _ else 0)) = 0
        rw [if_neg (fun h => (Finset.mem_insert.mp h).elim hne hL), mul_zero, mul_zero]
  | mul x y ihx ihy => intro u; simp only [map_mul, Module.End.mul_apply, ihy, ihx]
  | add x y ihx ihy => intro u; simp only [map_add, LinearMap.add_apply, ihx, ihy]

private def spinorDoubleIdxEquiv (k m : ℕ) :
    Fin (2 * m + 2) × Finset (Fin k) ≃ Fin (m + 1) × Finset (Fin (k + 1)) where
  toFun p := if h : p.1.1 < m + 1 then (⟨p.1.1, h⟩, p.2.map Fin.castSuccEmb)
    else (⟨p.1.1 - (m + 1), by omega⟩, insert (Fin.last k) (p.2.map Fin.castSuccEmb))
  invFun q := if Fin.last k ∉ q.2 then
      (⟨q.1.1, by omega⟩, q.2.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h))
    else (⟨q.1.1 + (m + 1), by omega⟩, q.2.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h))
  left_inv p := by
    by_cases h : p.1.1 < m + 1
    · have hnot : Fin.last k ∉ p.2.map Fin.castSuccEmb := by simp [Finset.mem_map, Fin.castSucc_ne_last]
      simp only [dif_pos h, if_pos hnot]; ext <;> simp [Finset.mem_preimage, Finset.mem_map]
    · have hmem : Fin.last k ∈ insert (Fin.last k) (p.2.map Fin.castSuccEmb) := Finset.mem_insert_self _ _
      simp only [dif_neg h, if_neg (not_not.mpr hmem)]
      refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
      ext i; simp [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
  right_inv q := by
    by_cases hL : Fin.last k ∉ q.2
    · simp only [if_pos hL, dif_pos q.1.2]
      refine Prod.ext (Fin.ext rfl) ?_
      ext x; refine Fin.lastCases ?_ (fun i => by simp [Finset.mem_map, Finset.mem_preimage]) x
      simp [Finset.mem_map, Fin.castSucc_ne_last, hL]
    · have hge : ¬ q.1.1 + (m + 1) < m + 1 := by omega
      simp only [if_neg hL, dif_neg hge]
      refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
      ext x; refine Fin.lastCases ?_ (fun i => by simp [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage]) x
      simp [Finset.mem_insert, not_not.mp hL]

/-- `Spin(k)`-equivariant homeomorphism `RealSpinorSphere k (2m + 2) ≃ₜ RealSpinorSphere (k + 1) (m + 1)`. -/
def spinorDoubleEquiv (k m : ℕ) :
    RealSpinorSphere k (2 * m + 2) ≃ₜ RealSpinorSphere (k + 1) (m + 1) := by
  let e0 : EuclideanSpace ℝ (Fin (2 * m + 2) × Finset (Fin k)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin (k + 1))) :=
    (EuclideanSpace.equiv _ ℝ).toLinearEquiv.trans
      ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (spinorDoubleIdxEquiv k m)).trans (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv)
  let eL : EuclideanSpace ℝ (Fin (2 * m + 2) × Finset (Fin k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin (k + 1))) :=
    { toLinearEquiv := e0, norm_map' := fun v => by
        have hsq : ‖e0 v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (spinorDoubleIdxEquiv k m)]
          exact Finset.sum_congr rfl fun p _ => by simp [e0]
        nlinarith [norm_nonneg (e0 v), norm_nonneg v] }
  exact
    { toFun := fun s => ⟨eL s.1, by rw [mem_sphere_zero_iff_norm, eL.norm_map]; exact mem_sphere_zero_iff_norm.mp s.2⟩
      invFun := fun s => ⟨eL.symm s.1, by rw [mem_sphere_zero_iff_norm, eL.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp s.2⟩
      left_inv := fun s => Subtype.ext (eL.symm_apply_apply s.1)
      right_inv := fun s => Subtype.ext (eL.apply_symm_apply s.1)
      continuous_toFun := Continuous.subtype_mk (eL.continuous.comp continuous_subtype_val)
        (fun s => by rw [mem_sphere_zero_iff_norm]; change ‖eL s.1‖ = 1; rw [eL.norm_map]; exact mem_sphere_zero_iff_norm.mp s.2)
      continuous_invFun := Continuous.subtype_mk (eL.symm.continuous.comp continuous_subtype_val)
        (fun s => by rw [mem_sphere_zero_iff_norm]; change ‖eL.symm s.1‖ = 1; rw [eL.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp s.2) }

private lemma spinorDoubleEquiv_block (k m : ℕ) (s : RealSpinorSphere k (2 * m + 2)) (j : Fin (m + 1)) :
    ((EuclideanSpace.equiv (Finset (Fin (k + 1))) ℝ).symm fun S => (spinorDoubleEquiv k m s).1 (j, S)) =
      spinorStepLin k ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (⟨j.1, by omega⟩, T)) +
      spinorStepLinUpper k ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (⟨j.1 + (m + 1), by omega⟩, T)) := by
  apply PiLp.ext; intro S
  change s.1 ((spinorDoubleIdxEquiv k m).symm (j, S)) =
    (if Fin.last k ∉ S then _ else 0) + (if Fin.last k ∈ S then _ else 0)
  by_cases hL : Fin.last k ∈ S <;> simp [spinorDoubleIdxEquiv, hL]

lemma spinorDoubleEquiv_smul (k m : ℕ) (g : SpinGroup k) (s : RealSpinorSphere k (2 * m + 2)) :
    spinorDoubleEquiv k m (g • s) = spinEmbed Fin.castSuccEmb g • spinorDoubleEquiv k m s := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  have h1 := congrArg (fun v : SpinorSpace (k + 1) => v S) (spinorDoubleEquiv_block k m (g • s) j)
  have h2 := congrArg (fun v : SpinorSpace (k + 1) =>
      cliffordRep false (k + 1) (cliffordEmbed Fin.castSuccEmb g.1.1) v S)
    (spinorDoubleEquiv_block k m s j)
  rw [map_add, cliffordRep_cliffordEmbed_step, cliffordRep_cliffordEmbed_stepUpper] at h2
  exact h1.trans h2.symm

lemma spinorDoubleEquiv_pad (k m : ℕ) (s : RealSpinorSphere k (m + 1)) :
    spinorDoubleEquiv k m (spinorPadEmbed (by omega : m ≤ 2 * m + 1) s) = spinorStepEmbed le_rfl s := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  have h := congrArg (fun v : SpinorSpace (k + 1) => v S) (spinorDoubleEquiv_block k m (spinorPadEmbed (by omega) s) j)
  have hzero : ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T =>
      (spinorPadEmbed (by omega : m ≤ 2 * m + 1) s).1 (⟨j.1 + (m + 1), by omega⟩, T)) = 0 :=
    PiLp.ext fun T => by simp [spinorPadEmbed, spinSubInclCLM]; omega
  rw [hzero, map_zero, add_zero] at h
  refine h.trans ?_
  change spinorStepLin k _ S = if hj : j.1 < m + 1 then spinorStepLin k _ S else 0
  rw [dif_pos j.2]
  exact congrArg (fun v => spinorStepLin k v S) (PiLp.ext fun T => by
    change (if h : j.1 < m + 1 then s.1 (⟨j.1, h⟩, T) else 0) = s.1 (⟨j.1, j.2⟩, T); rw [dif_pos j.2])

/-- Codimension-1 stabilization morphism `(spinStructure k N (2m + 1)).stabilize → spinStructure (k + 1) (N + 1) m`. -/
def spinDoubleStabHom (k N m : ℕ) :
    TangentialHom (padStructure (spinStructure k N (2 * m + 1)).stabilize le_rfl)
      (spinStructure (k + 1) (N + 1) m) where
  toFun :=
    { toFun := Quotient.lift (fun p => Quotient.mk _
        (PrincipalTotal.mk (stabilizeStiefel le_rfl p.frame) (spinorDoubleEquiv k m p.fiber)))
        fun _ p₂ ⟨g, hg⟩ => Quotient.sound ⟨spinEmbed Fin.castSuccEmb g, by
          dsimp only at hg ⊢; rw [← hg]; change PrincipalTotal.mk _ _ = PrincipalTotal.mk _ _
          congr 1; exact (stabilizeStiefel_smul le_rfl g p₂.frame).symm; exact (spinorDoubleEquiv_smul k m g p₂.fiber).symm⟩
      continuous_toFun := (continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        ((stabilizeStiefel le_rfl).continuous.comp (continuous_fst.comp principalTotalHomeoProd.continuous)).prodMk
          ((spinorDoubleEquiv k m).continuous.comp (continuous_snd.comp principalTotalHomeoProd.continuous))).quotient_lift _ }
  map_comp b := Quotient.inductionOn' b fun p => stiefelToGr_stabilizeStiefel le_rfl p.frame

lemma spinDoubleStabHom_comp_mult (k N m : ℕ) (b : (spinStructure k N m).B) :
    (spinDoubleStabHom k N m).toFun ((spinMultHom k N (by omega : m ≤ 2 * m + 1)).toFun b) =
      (spinStabHom k N (N + 1) m m le_rfl le_rfl).toFun b :=
  Quotient.inductionOn' b fun p =>
    congrArg (Quotient.mk _) (principalTotalEquivProd.injective (Prod.ext rfl (spinorDoubleEquiv_pad k m p.fiber)))

private lemma spinToSO_fix_last_mem_range {k : ℕ} (g : SpinGroup (k + 1))
    (hcol : ∀ a : Fin (k + 1), (spinToSO (k + 1) g).1 a (Fin.last k) = if a = Fin.last k then 1 else 0) :
    ∃ h : SpinGroup k, spinEmbed Fin.castSuccEmb h = g := by
  let A := (spinToSO (k + 1) g).1
  have hAAt : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp (spinToSO (k + 1) g).2.1
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp (spinToSO (k + 1) g).2.1
  have hrow : ∀ a : Fin (k + 1), A (Fin.last k) a = if a = Fin.last k then 1 else 0 := fun a => by
    by_cases ha : a = Fin.last k
    · subst ha; simpa using hcol (Fin.last k)
    · rw [if_neg ha]
      have h1 := congrFun (congrFun hAAt (Fin.last k)) (Fin.last k)
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_castSucc] at h1
      have hll : A (Fin.last k) (Fin.last k) = 1 := by simpa using hcol (Fin.last k)
      simp only [Matrix.transpose_apply, hll, mul_one] at h1
      have hsum : ∑ c : Fin k, A (Fin.last k) c.castSucc * A (Fin.last k) c.castSucc = 0 := by linarith
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).mp hsum j (Finset.mem_univ j))
  let Bmat : Matrix (Fin k) (Fin k) ℝ := fun i j => A i.castSucc j.castSucc
  have hBorth : Bmat ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hAtA i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at h1
    simp only [Matrix.transpose_apply, hrow i.castSucc, if_neg (Fin.castSucc_ne_last i), zero_mul, add_zero, Fin.castSucc_inj] at h1
    exact h1
  have hBdet : Bmat.det = 1 := by
    have hdetA : A.det = 1 := (spinToSO (k + 1) g).2.2
    rw [Matrix.det_succ_column A (Fin.last k), Finset.sum_eq_single (Fin.last k)] at hdetA
    · have hll : A (Fin.last k) (Fin.last k) = 1 := by simpa using hcol (Fin.last k)
      have hsub : A.submatrix (Fin.last k).succAbove (Fin.last k).succAbove = Bmat := by ext i j; simp [Bmat, Fin.succAbove_last]
      rw [hll, hsub, show (Fin.last k : Fin (k + 1)).1 + (Fin.last k : Fin (k + 1)).1 = 2 * k by simp; omega, pow_mul] at hdetA
      norm_num at hdetA; exact hdetA
    · intro i _ hi; dsimp only [A]; rw [hcol i, if_neg hi, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨h₀, hh₀⟩ := surjective_spinToSO k ⟨Bmat, hBorth, hBdet⟩
  have hSO_eq : spinToSO (k + 1) (spinEmbed Fin.castSuccEmb h₀) = spinToSO (k + 1) g := by
    apply Subtype.ext; ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [hcol (Fin.last k), if_pos rfl]
      have h := spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb h₀ (Fin.last k)
        (by rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha)
      simpa using h
    · change (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb h₀)).1 (Fin.last k) j'.castSucc = A (Fin.last k) j'.castSucc
      rw [hrow j'.castSucc, if_neg (Fin.castSucc_ne_last j')]
      exact spinToSO_spinEmbed_apply_notMem_left Fin.castSuccEmb h₀ (by rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha) j'
    · rw [hcol i'.castSucc, if_neg (Fin.castSucc_ne_last i')]
      have h := spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb h₀ i'.castSucc
        (by rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha)
      simpa [Fin.castSucc_ne_last i'] using h
    · change (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb h₀)).1 (Fin.castSuccEmb i') (Fin.castSuccEmb j') = _
      rw [spinToSO_spinEmbed_apply_mem Fin.castSuccEmb h₀ i' j', hh₀]
  rcases (spinToSO_eq_one_iff _).mp (by rw [map_mul, map_inv, hSO_eq, mul_inv_cancel] :
      spinToSO (k + 1) (g * (spinEmbed Fin.castSuccEmb h₀)⁻¹) = 1) with h1 | h1
  · exact ⟨h₀, (eq_of_mul_inv_eq_one h1).symm⟩
  · refine ⟨-h₀, ?_⟩; rw [spinEmbed_neg]
    have hmul : (-(spinEmbed Fin.castSuccEmb h₀)) * (spinEmbed Fin.castSuccEmb h₀)⁻¹ = -1 :=
      Subtype.ext (Subtype.ext (by
        change (-(spinEmbed Fin.castSuccEmb h₀).1.1) * ((spinEmbed Fin.castSuccEmb h₀)⁻¹).1.1 = -1
        rw [neg_mul]
        exact congrArg Neg.neg (congrArg (fun x : SpinGroup (k + 1) => x.1.1) (mul_inv_cancel (spinEmbed Fin.castSuccEmb h₀)))))
    exact (mul_right_cancel (b := (spinEmbed Fin.castSuccEmb h₀)⁻¹) (hmul.trans h1.symm))

lemma stabilizeStiefel_apply_last {k N N' : ℕ} (hNN' : N + 1 ≤ N') (F : Stiefel k N) (i : Fin N') :
    (stabilizeStiefel hNN' F).1 i (Fin.last k) = if i.1 = N then 1 else 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (if i.1 = N then 1 else 0) (fun a' => if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0) (Fin.last k) = _; exact Fin.lastCases_last

lemma stabilizeStiefel_apply_castSucc {k N N' : ℕ} (hNN' : N + 1 ≤ N') (F : Stiefel k N) (i : Fin N') (a' : Fin k) :
    (stabilizeStiefel hNN' F).1 i a'.castSucc = if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (if i.1 = N then 1 else 0) (fun a => if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a else 0) a'.castSucc = _; exact Fin.lastCases_castSucc a'

lemma spinDoubleStabHom_isClosedEmbedding (k N m : ℕ) :
    Topology.IsClosedEmbedding (spinDoubleStabHom k N m).toFun := by
  have _ : CompactSpace (padStructure (spinStructure k N (2 * m + 1)).stabilize le_rfl).B := inferInstanceAs (CompactSpace (PrincipalClassifyingSpace _ _ _ _))
  refine (spinDoubleStabHom k N m).toFun.continuous.isClosedEmbedding fun b₁ b₂ h => ?_
  induction b₁ using Quotient.inductionOn' with | h p₁ =>
  induction b₂ using Quotient.inductionOn' with | h p₂ =>
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hF : soToOrthogonal (k + 1) (spinToSO (k + 1) g) • stabilizeStiefel le_rfl p₂.frame = stabilizeStiefel le_rfl p₁.frame := congrArg PrincipalTotal.frame hg
  have hcol : ∀ a : Fin (k + 1), (spinToSO (k + 1) g).1 a (Fin.last k) = if a = Fin.last k then 1 else 0 := fun a => by
    have hrow := congrFun (congrFun (congrArg Subtype.val hF) (Fin.last N)) a
    change ((stabilizeStiefel le_rfl p₂.frame).1 * (spinToSO (k + 1) g).1ᵀ) (Fin.last N) a = (stabilizeStiefel le_rfl p₁.frame).1 (Fin.last N) a at hrow
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)] at hrow
    · have h1 : (stabilizeStiefel le_rfl p₂.frame).1 (Fin.last N) (Fin.last k) = 1 := by rw [stabilizeStiefel_apply_last]; simp
      have h2 : (stabilizeStiefel le_rfl p₁.frame).1 (Fin.last N) a = if a = Fin.last k then 1 else 0 := by
        refine Fin.lastCases (by rw [stabilizeStiefel_apply_last]; simp) (fun a' => ?_) a
        rw [if_neg (Fin.castSucc_ne_last a'), stabilizeStiefel_apply_castSucc]; simp
      rw [h1, one_mul, Matrix.transpose_apply, h2] at hrow; exact hrow
    · intro c _ hc; obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hc
      rw [stabilizeStiefel_apply_castSucc, dif_neg (by simp), zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  obtain ⟨h₀, rfl⟩ := spinToSO_fix_last_mem_range g hcol
  rw [← stabilizeStiefel_smul le_rfl h₀ p₂.frame] at hF
  have hF0 : soToOrthogonal k (spinToSO k h₀) • p₂.frame = p₁.frame := Subtype.ext <| by
    ext i a; have h := congrFun (congrFun (congrArg Subtype.val hF) i.castSucc) a.castSucc
    rw [stabilizeStiefel_apply_castSucc, stabilizeStiefel_apply_castSucc] at h; simpa [i.2] using h
  have hS : spinorDoubleEquiv k m (h₀ • p₂.fiber) = spinorDoubleEquiv k m p₁.fiber :=
    (spinorDoubleEquiv_smul k m h₀ p₂.fiber).trans (congrArg PrincipalTotal.fiber hg)
  exact Quotient.sound ⟨h₀, principalTotalEquivProd.injective (Prod.ext hF0 ((spinorDoubleEquiv k m).injective hS))⟩

private lemma exists_so_map_unit_to_last {k : ℕ} (hk : 1 ≤ k) (w : Fin (k + 1) → ℝ)
    (hw : ∑ a : Fin (k + 1), w a * w a = 1) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin (k + 1)) ℝ,
      ∀ a : Fin (k + 1), (A.1 *ᵥ w) a = if a = Fin.last k then 1 else 0 := by
  let eL : Fin (k + 1) → ℝ := fun a => if a = Fin.last k then 1 else 0
  by_cases hwe : w = eL
  · refine ⟨1, fun a => by rw [hwe]; simp [eL]⟩
  · let u : Fin (k + 1) → ℝ := fun a => w a - eL a
    have hu_pos : 0 < ∑ a : Fin (k + 1), u a * u a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun h0 => hwe <| funext fun a =>
        sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0.symm a (Finset.mem_univ a)))
    set s := ∑ a : Fin (k + 1), u a * u a
    let H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun a b => (if a = b then 1 else 0) - (2 / s) * u a * u b
    have hHsym : Hᵀ = H := by
      ext a b; change H b a = H a b; dsimp only [H]
      by_cases hab : a = b
      · subst hab; rfl
      · simp [hab, Ne.symm hab]; ring
    have hHmul : H * H = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : ∑ c : Fin (k + 1), ((if a = c then (1 : ℝ) else 0) - 2 / s * u a * u c) *
          ((if c = b then 1 else 0) - 2 / s * u c * u b) =
          (if a = b then 1 else 0) - 4 / s * u a * u b + (4 / s ^ 2) * u a * u b * s := by
        have hexp : ∀ c : Fin (k + 1), ((if a = c then (1 : ℝ) else 0) - 2 / s * u a * u c) *
            ((if c = b then 1 else 0) - 2 / s * u c * u b) =
            (if a = c then (if c = b then 1 else 0) else 0) - (if a = c then 2 / s * u c * u b else 0) -
              (if c = b then 2 / s * u a * u c else 0) + (4 / s ^ 2) * u a * u b * (u c * u c) := fun c => by
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      change _ = if a = b then 1 else 0; rw [h1]; field_simp [hu_pos.ne']; ring
    have hHorth : H ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mpr (by rw [hHsym, hHmul])
    have hHw : ∀ a : Fin (k + 1), (H *ᵥ w) a = eL a := fun a => by
      have huw : ∑ c : Fin (k + 1), u c * w c = s / 2 := by
        have he : ∑ c : Fin (k + 1), eL c * eL c = 1 := by rw [Finset.sum_eq_single (Fin.last k)] <;> simp [eL]
        have hs : s = (∑ c, w c * w c) - 2 * (∑ c, w c * eL c) + ∑ c, eL c * eL c := by
          simp only [s, u, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; ring_nf
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hdot : ∑ c, u c * w c = (∑ c, w c * w c) - ∑ c, w c * eL c := by
          simp only [u, sub_mul, Finset.sum_sub_distrib]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
        linarith [hw, he]
      rw [Matrix.mulVec, dotProduct]
      have hexp : ∀ c : Fin (k + 1), H a c * w c = (if a = c then w c else 0) - (2 / s * u a) * (u c * w c) := fun c => by
        simp only [H]; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [huw]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have : 2 / s * u a * (s / 2) = u a := by field_simp [hu_pos.ne']
      rw [this]; dsimp only [u]; ring
    rcases mul_self_eq_one_iff.mp (by rw [← Matrix.det_mul, hHmul, Matrix.det_one] : H.det * H.det = 1) with hpos | hneg
    · exact ⟨⟨H, hHorth, hpos⟩, hHw⟩
    · let D := (reflectFirstOrth (k + 1)).1
      have hDdet : D.det = -1 := by
        rw [show D = Matrix.diagonal (fun a : Fin (k + 1) => if a.1 = 0 then (-1 : ℝ) else 1) from rfl,
          Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin (k + 1))]
        · simp
        · intro a _ ha; rw [if_neg (show a.1 ≠ 0 from fun h => ha (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨⟨D * H, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨Submonoid.mul_mem _ (reflectFirstOrth (k + 1)).2 hHorth, by rw [Matrix.det_mul, hDdet, hneg]; norm_num⟩⟩, fun a => ?_⟩
      rw [← Matrix.mulVec_mulVec, show H *ᵥ w = eL from funext hHw]
      change (Matrix.diagonal (fun b : Fin (k + 1) => if b.1 = 0 then (-1 : ℝ) else 1) *ᵥ eL) a = eL a
      rw [Matrix.mulVec_diagonal]; by_cases ha : a = Fin.last k
      · subst ha; rw [if_neg (by simp; omega), one_mul]
      · simp [eL, ha]

lemma mem_range_spinDoubleStabHom_iff {k N m : ℕ} (hk : 1 ≤ k) (b : (spinStructure (k + 1) (N + 1) m).B) :
    b ∈ Set.range (spinDoubleStabHom k N m).toFun ↔
      ((spinStructure (k + 1) (N + 1) m).map b).1 (Fin.last N) (Fin.last N) = 1 := by
  constructor
  · rintro ⟨a, rfl⟩; rw [(spinDoubleStabHom k N m).map_comp a]
    change (padGr le_rfl (stabilizeGr ((spinStructure k N (2 * m + 1)).map a))).1 (Fin.last N) (Fin.last N) = 1
    rw [padGr_apply, dif_pos (Fin.last N).2, dif_pos (Fin.last N).2]
    change (stabilizeGr ((spinStructure k N (2 * m + 1)).map a)).1 (Fin.last N) (Fin.last N) = 1
    simp [stabilizeGr]
  · intro h1; induction b using Quotient.inductionOn' with | h p =>
    obtain ⟨A, hAw⟩ := exists_so_map_unit_to_last hk (fun a => p.frame.1 (Fin.last N) a) h1
    obtain ⟨g, hg⟩ := surjective_spinToSO (k + 1) A
    let F' : Stiefel (k + 1) (N + 1) := soToOrthogonal (k + 1) (spinToSO (k + 1) g) • p.frame
    have hlast_row : ∀ a : Fin (k + 1), F'.1 (Fin.last N) a = if a = Fin.last k then 1 else 0 := fun a => by
      change (p.frame.1 * (spinToSO (k + 1) g).1ᵀ) (Fin.last N) a = _
      rw [hg, Matrix.mul_apply]; exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans (hAw a)
    have hlast_col : ∀ i : Fin (N + 1), i.1 < N → F'.1 i (Fin.last k) = 0 := fun i hi => by
      have h1c := congrFun (congrFun F'.2 (Fin.last k)) (Fin.last k)
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_castSucc] at h1c
      simp only [Matrix.transpose_apply, hlast_row (Fin.last k), ↓reduceIte, mul_one] at h1c
      have hsum : ∑ r : Fin N, F'.1 r.castSucc (Fin.last k) * F'.1 r.castSucc (Fin.last k) = 0 := by linarith
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hsum ⟨i.1, hi⟩ (Finset.mem_univ _))
    let F₀ : Stiefel k N := ⟨Matrix.of fun i a => F'.1 i.castSucc a.castSucc, by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
      have h1c := congrFun (congrFun F'.2 a.castSucc) b.castSucc
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at h1c
      simp only [Matrix.transpose_apply, hlast_row a.castSucc, if_neg (Fin.castSucc_ne_last a), zero_mul, add_zero, Fin.castSucc_inj] at h1c
      exact h1c⟩
    have hF' : stabilizeStiefel le_rfl F₀ = F' := Subtype.ext <| by
      ext i a; refine Fin.lastCases ?_ (fun a' => ?_) a
      · rw [stabilizeStiefel_apply_last]; by_cases hi : i.1 < N
        · rw [if_neg (Nat.ne_of_lt hi), hlast_col i hi]
        · have : i = Fin.last N := Fin.ext (by simp; omega); subst this; simp [hlast_row]
      · rw [stabilizeStiefel_apply_castSucc]; by_cases hi : i.1 < N
        · rw [dif_pos hi]; rfl
        · have : i = Fin.last N := Fin.ext (by simp; omega); subst this
          rw [dif_neg (show ¬ (Fin.last N).1 < N by simp), hlast_row a'.castSucc, if_neg (Fin.castSucc_ne_last a')]
    refine ⟨Quotient.mk _ ⟨F₀, (spinorDoubleEquiv k m).symm (g • p.fiber)⟩, Quotient.sound ⟨g, ?_⟩⟩
    change PrincipalTotal.mk _ _ = PrincipalTotal.mk _ _
    rw [hF', (spinorDoubleEquiv k m).apply_symm_apply]; rfl

/-- Concrete non-vacuous sanity check at `(d = 0, k = 2, N = 4, N' = 5, m = 0)`. -/
theorem mspinAmbientAndDoubling_sanity :
    Bijective (spinBordismAmbientEquiv (d := 0) (k := 2) (N := 4) (N' := 5) (m := 0) (by omega) (by omega) (by omega) PUnit.{1}) :=
  (spinBordismAmbientEquiv _ _ _ _).bijective

end SpinorDoubling
end SymmetryPhysics.Topology.GeometricBordism.Theta
