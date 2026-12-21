/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.FullExhaustiveness
import EverythingIsALie.Spacetime.Wigner.OtherOrbitsStrongContinuity

/-!
# Past-Energy (`p₀ < 0`) Wigner `L²` Representations & Exhaustiveness

Constructs exact past-energy (`p₀ < 0`) Wigner `L²` representations of `PoincareCover`, proves
pairwise unitary inequivalence against positive-energy sectors and across past-energy families, and
establishes unconditional past-energy exhaustiveness via the continuous involutive
translation-inversion automorphism `poincareNegTransAut : PoincareCover ≃* PoincareCover`
(`(A, a) ↦ (A, -a)`).
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Translation-Inversion Automorphism `poincareNegTransAut` -/

/-- Exact group automorphism `(A, a) ↦ (A, -a)` of `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`. -/
def poincareNegTransAut : PoincareCover ≃* PoincareCover where
  toFun g := ⟨g.rot, -g.trans⟩
  invFun g := ⟨g.rot, -g.trans⟩
  left_inv g := PoincareCover.ext rfl (neg_neg g.trans)
  right_inv g := PoincareCover.ext rfl (neg_neg g.trans)
  map_mul' g₁ g₂ := PoincareCover.ext rfl (by
    change -(g₁.trans + sl2Act g₁.rot g₂.trans) = -g₁.trans + sl2Act g₁.rot (-g₂.trans)
    rw [sl2Act_neg, neg_add])

lemma poincareNegTransAut_apply (g : PoincareCover) : poincareNegTransAut g = ⟨g.rot, -g.trans⟩ := rfl
@[simp] lemma poincareNegTransAut_symm : poincareNegTransAut.symm = poincareNegTransAut := MulEquiv.ext fun _ => rfl
@[simp] lemma poincareNegTransAut_involutive (g : PoincareCover) : poincareNegTransAut (poincareNegTransAut g) = g := poincareNegTransAut.left_inv g
@[simp] lemma poincareNegTransAut_rot (A : SL2C) : poincareNegTransAut (poincareRot A) = poincareRot A := PoincareCover.ext rfl neg_zero
@[simp] lemma poincareNegTransAut_trans (a : Momentum) : poincareNegTransAut (poincareTrans a) = poincareTrans (-a) := rfl
lemma continuous_poincareNegTransAut : Continuous poincareNegTransAut :=
  poincareCoverHomeo.symm.continuous.comp (continuous_poincareCover_trans.neg.prodMk continuous_poincareCover_rot)

section RepTransfer
variable {H H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

lemma comp_negTransAut_involutive (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) :
    (U.comp (poincareNegTransAut : PoincareCover →* PoincareCover)).comp
      (poincareNegTransAut : PoincareCover →* PoincareCover) = U :=
  MonoidHom.ext fun g => by simp [MonoidHom.comp_apply]
lemma continuous_trans_comp_negTransAut {U : PoincareCover →* (H →ₗᵢ[ℂ] H)}
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    ∀ ψ : H, Continuous fun a : Momentum => (U.comp poincareNegTransAut) (poincareTrans a) ψ :=
  fun ψ => (hU_trans ψ).comp continuous_neg
lemma continuous_rot_comp_negTransAut {U : PoincareCover →* (H →ₗᵢ[ℂ] H)}
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ) :
    ∀ ψ : H, Continuous fun A : SL2C => (U.comp poincareNegTransAut) (poincareRot A) ψ :=
  fun ψ => by simpa [MonoidHom.comp_apply] using hU_rot ψ
lemma continuous_comp_negTransAut {U : PoincareCover →* (H →ₗᵢ[ℂ] H)}
    (hU : ∀ ψ : H, Continuous fun g : PoincareCover => U g ψ) :
    ∀ ψ : H, Continuous fun g : PoincareCover => (U.comp poincareNegTransAut) g ψ :=
  fun ψ => (hU ψ).comp continuous_poincareNegTransAut

/-- Topological irreducibility is invariant under translation inversion `poincareNegTransAut`. -/
theorem isTopologicallyIrreducible_comp_negTransAut [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) :
    IsTopologicallyIrreducible U ↔ IsTopologicallyIrreducible (U.comp poincareNegTransAut) :=
  ⟨fun ⟨hnt, hirr⟩ => ⟨hnt, fun K hKcl hKinv => hirr K hKcl fun g ψ hψ => by
      simpa [MonoidHom.comp_apply] using hKinv (poincareNegTransAut g) ψ hψ⟩,
   fun ⟨hnt, hirr⟩ => ⟨hnt, fun K hKcl hKinv => hirr K hKcl fun g ψ hψ => hKinv (poincareNegTransAut g) ψ hψ⟩⟩

/-- Symmetry of pure unitary equivalence between `PoincareCover` representations. -/
def poincareUnitaryEquiv_symm {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (e : PoincareUnitaryEquiv U₁ U₂) : PoincareUnitaryEquiv U₂ U₁ :=
  ⟨e.1.symm, fun g ψ => e.1.injective (by rw [e.1.apply_symm_apply, e.2 g (e.1.symm ψ), e.1.apply_symm_apply])⟩

/-- Transitivity of pure unitary equivalence between `PoincareCover` representations. -/
def poincareUnitaryEquiv_trans {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)}
    {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)} {U₃ : PoincareCover →* (H₃ →ₗᵢ[ℂ] H₃)}
    (e₁ : PoincareUnitaryEquiv U₁ U₂) (e₂ : PoincareUnitaryEquiv U₂ U₃) : PoincareUnitaryEquiv U₁ U₃ :=
  ⟨e₁.1.trans e₂.1, fun g ψ => by change e₂.1 (e₁.1 (U₁ g ψ)) = U₃ g (e₂.1 (e₁.1 ψ)); rw [e₁.2 g ψ, e₂.2 g (e₁.1 ψ)]⟩

/-- Unitary equivalence commutes canonically with composition by `poincareNegTransAut`. -/
def poincareUnitaryEquiv_comp_negTransAut_iff
    (U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)) (U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)) :
    PoincareUnitaryEquiv U₁ U₂ ≃
      PoincareUnitaryEquiv (U₁.comp poincareNegTransAut) (U₂.comp poincareNegTransAut) where
  toFun e := ⟨e.1, fun g ψ => e.2 (poincareNegTransAut g) ψ⟩
  invFun e := ⟨e.1, fun g ψ => by simpa [MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RepTransfer

/-! ### Section 2: PVM Negation Bridge & SNAG Disjointness Separation -/

private lemma minkDot_neg_right (a p : Momentum) : minkDot a (-p) = minkDot (-a) p := by unfold minkDot; simp
private lemma sl2Act_image_preimage_neg (A : SL2C) (s : Set Momentum) :
    sl2Act A '' (Neg.neg ⁻¹' s) = Neg.neg ⁻¹' (sl2Act A '' s) := by
  rw [sl2Act_image_eq_preimage, sl2Act_image_eq_preimage]; ext p; simp only [Set.mem_preimage, sl2Act_neg]

lemma preimage_neg_regimeMassivePos : Neg.neg ⁻¹' RegimeMassivePos = RegimeMassiveNeg :=
  Set.ext fun p => by simp only [Set.mem_preimage, RegimeMassivePos, RegimeMassiveNeg, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_pos_iff]
lemma preimage_neg_regimeMassiveNeg : Neg.neg ⁻¹' RegimeMassiveNeg = RegimeMassivePos :=
  Set.ext fun p => by simp only [Set.mem_preimage, RegimeMassivePos, RegimeMassiveNeg, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_neg_iff]
lemma preimage_neg_regimeMasslessPos : Neg.neg ⁻¹' RegimeMasslessPos = RegimeMasslessNeg :=
  Set.ext fun p => by simp only [Set.mem_preimage, RegimeMasslessPos, RegimeMasslessNeg, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_pos_iff]
lemma preimage_neg_regimeMasslessNeg : Neg.neg ⁻¹' RegimeMasslessNeg = RegimeMasslessPos :=
  Set.ext fun p => by simp only [Set.mem_preimage, RegimeMasslessPos, RegimeMasslessNeg, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_neg_iff]
lemma preimage_neg_massShellPos (m : ℝ) :
    Neg.neg ⁻¹' {p : Momentum | minkNormSq p = m ^ 2 ∧ 0 < p 0} = {p : Momentum | minkNormSq p = m ^ 2 ∧ p 0 < 0} :=
  Set.ext fun p => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_pos_iff]
lemma preimage_neg_massShellNeg (m : ℝ) :
    Neg.neg ⁻¹' {p : Momentum | minkNormSq p = m ^ 2 ∧ p 0 < 0} = {p : Momentum | minkNormSq p = m ^ 2 ∧ 0 < p 0} :=
  Set.ext fun p => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, minkNormSq_neg, Pi.neg_apply, Left.neg_neg_iff]

section PVMBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pushforward of a covariant momentum PVM along `p ↦ -p`, yielding a covariant momentum PVM
for the translation-inverted representation `U.comp poincareNegTransAut`. -/
def negTransPVM {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U) :
    CovariantMomentumPVM (U.comp poincareNegTransAut) :=
  let base : MomentumPVM H :=
    { E := fun s => P.E (Neg.neg ⁻¹' s)
      idem := fun hs => P.idem (continuous_neg.measurable hs)
      selfAdj := fun hs => P.selfAdj (continuous_neg.measurable hs)
      univ := P.univ, empty := P.empty
      inter := fun hs ht => P.inter (continuous_neg.measurable hs) (continuous_neg.measurable ht)
      sUnion_hasSum := fun f hm hd ψ => by
        rw [Set.preimage_iUnion]
        exact P.sUnion_hasSum (fun n => Neg.neg ⁻¹' f n) (fun n => continuous_neg.measurable (hm n))
          (fun _ _ hij => (hd hij).preimage _) ψ }
  { toMomentumPVM := base
    comm_trans := fun hs a => P.comm_trans (continuous_neg.measurable hs) (-a)
    covariant := fun A {s} hs => by
      have hA : (U.comp poincareNegTransAut) (poincareRot A) = U (poincareRot A) := congr_arg U (poincareNegTransAut_rot A)
      have hA' : (U.comp poincareNegTransAut) (poincareRot A⁻¹) = U (poincareRot A⁻¹) := congr_arg U (poincareNegTransAut_rot A⁻¹)
      rw [hA, hA']; exact (P.covariant A (continuous_neg.measurable hs)).trans (by rw [sl2Act_image_preimage_neg])
    trans_spectral := fun a ψ => by
      have hmeas : base.spectralMeasure ψ = (P.toMomentumPVM.spectralMeasure ψ).map Neg.neg :=
        Measure.ext fun s hs => by
          rw [base.spectralMeasure_apply ψ hs, Measure.map_apply continuous_neg.measurable hs,
            P.toMomentumPVM.spectralMeasure_apply ψ (continuous_neg.measurable hs)]
      rw [hmeas, integral_map continuous_neg.measurable.aemeasurable (continuous_cexp_minkDot a).aestronglyMeasurable]
      simp_rw [minkDot_neg_right]; exact P.trans_spectral (-a) ψ }

/-- **SNAG PVM Negation Bridge:** Pulling back a unitary `PoincareCover` representation along
`poincareNegTransAut` transforms its unique SNAG covariant momentum PVM by `s ↦ Neg.neg ⁻¹' s`. -/
theorem snagCovariantMomentumPVM_comp_negTransAut (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    {s : Set Momentum} (hs : MeasurableSet s) :
    (snagCovariantMomentumPVM (U.comp poincareNegTransAut) (continuous_trans_comp_negTransAut hU_trans)).E s =
    (snagCovariantMomentumPVM U hU_trans).E (Neg.neg ⁻¹' s) :=
  covariantMomentumPVM_unique _ (negTransPVM (snagCovariantMomentumPVM U hU_trans)) hs

lemma snag_regimeMassiveNeg_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    (snagCovariantMomentumPVM U hU_trans).E RegimeMassiveNeg = 1 ↔
    (snagCovariantMomentumPVM (U.comp poincareNegTransAut) (continuous_trans_comp_negTransAut hU_trans)).E RegimeMassivePos = 1 := by
  rw [snagCovariantMomentumPVM_comp_negTransAut U hU_trans
    (show MeasurableSet RegimeMassivePos from measurableSet_wignerRegime .futureMassive), preimage_neg_regimeMassivePos]

lemma snag_regimeMasslessNeg_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessNeg = 1 ↔
    (snagCovariantMomentumPVM (U.comp poincareNegTransAut) (continuous_trans_comp_negTransAut hU_trans)).E RegimeMasslessPos = 1 := by
  rw [snagCovariantMomentumPVM_comp_negTransAut U hU_trans
    (show MeasurableSet RegimeMasslessPos from measurableSet_wignerRegime .futureMassless), preimage_neg_regimeMasslessPos]

/-- PVM cyclicity of a vector is preserved under translation inversion `poincareNegTransAut`. -/
lemma isPVMCyclic_comp_negTransAut_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) (ψ₀ : H) :
    IsPVMCyclic (snagCovariantMomentumPVM U hU_trans).toMomentumPVM ψ₀ ↔
    IsPVMCyclic (snagCovariantMomentumPVM (U.comp poincareNegTransAut)
      (continuous_trans_comp_negTransAut hU_trans)).toMomentumPVM ψ₀ := by
  have hrange :
      (Set.range fun s : {s : Set Momentum // MeasurableSet s} =>
        (snagCovariantMomentumPVM (U.comp poincareNegTransAut) (continuous_trans_comp_negTransAut hU_trans)).E s.1 ψ₀) =
      Set.range fun s : {s : Set Momentum // MeasurableSet s} => (snagCovariantMomentumPVM U hU_trans).E s.1 ψ₀ := by
    ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨⟨s, hs⟩, h⟩ => ⟨⟨Neg.neg ⁻¹' s, continuous_neg.measurable hs⟩,
        h ▸ (congr_arg (fun L : H →L[ℂ] H => L ψ₀) (snagCovariantMomentumPVM_comp_negTransAut U hU_trans hs)).symm⟩,
      fun ⟨⟨s, hs⟩, h⟩ => ⟨⟨Neg.neg ⁻¹' s, continuous_neg.measurable hs⟩, by
        have hneg : Neg.neg ⁻¹' (Neg.neg ⁻¹' s) = s := Set.ext fun p => by simp
        simpa [hneg, h] using congr_arg (fun L : H →L[ℂ] H => L ψ₀)
          (snagCovariantMomentumPVM_comp_negTransAut U hU_trans (continuous_neg.measurable hs))⟩⟩
  simp only [IsPVMCyclic, hrange]

end PVMBridge

/-- **SNAG Disjoint-Support Separation:** Two strongly continuous unitary `PoincareCover`
representations whose unique SNAG momentum PVMs concentrate on disjoint Borel sets (on a nontrivial
Hilbert space) are unitarily inequivalent. -/
theorem not_poincareUnitaryEquiv_of_disjoint_snag {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    {hU₁ : ∀ ψ : H₁, Continuous fun a : Momentum => U₁ (poincareTrans a) ψ}
    {hU₂ : ∀ ψ : H₂, Continuous fun a : Momentum => U₂ (poincareTrans a) ψ}
    {s₁ s₂ : Set Momentum} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hdisj : Disjoint s₁ s₂)
    (h1 : (snagCovariantMomentumPVM U₁ hU₁).E s₁ = 1) (h2 : (snagCovariantMomentumPVM U₂ hU₂).E s₂ = 1) :
    IsEmpty (PoincareUnitaryEquiv U₁ U₂) := ⟨fun ⟨W, hW⟩ => by
  let P₁ := snagCovariantMomentumPVM U₁ hU₁; let P₂ := snagCovariantMomentumPVM U₂ hU₂
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : H₁)
  have hmeas : P₁.toMomentumPVM.spectralMeasure ψ = P₂.toMomentumPVM.spectralMeasure (W ψ) :=
    measure_eq_of_minkFourier_eq fun a => by
      rw [← P₁.trans_spectral a ψ, ← P₂.trans_spectral a (W ψ), ← hW (poincareTrans a) ψ, W.inner_map_map]
  have hev := congr_arg (fun μ : Measure Momentum => μ s₁) hmeas
  rw [P₁.toMomentumPVM.spectralMeasure_apply ψ hs₁, P₂.toMomentumPVM.spectralMeasure_apply (W ψ) hs₁,
    h1, pvm_disjoint_zero P₂ hs₂ hs₁ hdisj.symm h2] at hev
  simp only [one_apply_eq_self, _root_.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ENNReal.ofReal_zero] at hev
  exact (sq_pos_of_pos (norm_pos_iff.mpr hψ)).not_ge (ENNReal.ofReal_eq_zero.mp hev)⟩

/-! ### Section 3: Canonical Past-Energy Wigner `L²` Representations & Pairwise Separation -/

/-- Canonical past-energy (`p₀ < 0`) massive spin-`j / 2` Wigner `L²` representation. -/
def wignerMassiveNegL2Rep {m : ℝ} (hm : 0 < m) (j : ℕ) : PoincareCover →* (WignerMassiveL2 m j →ₗᵢ[ℂ] WignerMassiveL2 m j) :=
  (wignerMassiveL2Rep hm j).comp poincareNegTransAut
/-- Canonical past-energy (`p₀ < 0`) massless helicity-`k / 2` Wigner `L²` representation. -/
def wignerMasslessNegL2Rep (k : ℤ) : PoincareCover →* (WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2) :=
  (wignerMasslessL2Rep k).comp poincareNegTransAut
/-- Canonical past-energy (`p₀ < 0`) massless continuous-spin Wigner `L²` representation. -/
def wignerContinuousSpinNegL2Rep (ρ : ℝ) (ε : Fin 2) : PoincareCover →* (WignerContinuousSpinL2 →ₗᵢ[ℂ] WignerContinuousSpinL2) :=
  (wignerContinuousSpinL2Rep ρ ε).comp poincareNegTransAut

theorem wignerMassiveNegL2Rep_continuous {m : ℝ} (hm : 0 < m) (j : ℕ) (ψ : WignerMassiveL2 m j) :
    Continuous fun g : PoincareCover => wignerMassiveNegL2Rep hm j g ψ :=
  continuous_comp_negTransAut (wignerMassiveL2Rep_continuous hm j) ψ
theorem wignerMasslessNegL2Rep_continuous (k : ℤ) (ψ : WignerMasslessL2) :
    Continuous fun g : PoincareCover => wignerMasslessNegL2Rep k g ψ :=
  continuous_comp_negTransAut (wignerMasslessL2Rep_continuous k) ψ
theorem wignerContinuousSpinNegL2Rep_continuous (ρ : ℝ) (ε : Fin 2) (ψ : WignerContinuousSpinL2) :
    Continuous fun g : PoincareCover => wignerContinuousSpinNegL2Rep ρ ε g ψ :=
  continuous_comp_negTransAut (wignerContinuousSpinL2Rep_strongly_continuous ρ ε) ψ
theorem wignerMassiveNegL2_isTopologicallyIrreducible {m : ℝ} (hm : 0 < m) (j : ℕ) :
    IsTopologicallyIrreducible (wignerMassiveNegL2Rep hm j) :=
  (isTopologicallyIrreducible_comp_negTransAut _).mp (wignerMassiveL2_isTopologicallyIrreducible hm j)
theorem wignerMasslessNegL2_isTopologicallyIrreducible (k : ℤ) :
    IsTopologicallyIrreducible (wignerMasslessNegL2Rep k) :=
  (isTopologicallyIrreducible_comp_negTransAut _).mp (wignerMasslessL2_isTopologicallyIrreducible k)

lemma snag_wignerMassiveL2_regimePos {m : ℝ} (hm : 0 < m) (j : ℕ) :
    (snagCovariantMomentumPVM (wignerMassiveL2Rep hm j)
      (fun ψ => (wignerMassiveL2Rep_continuous hm j ψ).comp continuous_poincareTrans)).E RegimeMassivePos = 1 :=
  (snagCovariantMomentumPVM_massive_eq hm j (measurableSet_wignerRegime .futureMassive)).trans
    (pvm_mono_one (wignerMassiveL2PVM hm j) (measurableSet_momentumOrbit (massiveRep m)) (measurableSet_wignerRegime .futureMassive)
      (fun p hp => by rw [momentumOrbit_massiveRep_pos hm] at hp; exact ⟨by rw [hp.1]; positivity, hp.2⟩) (wignerMassiveL2PVM_orbit hm j))

lemma snag_wignerMasslessL2_regimePos (k : ℤ) :
    (snagCovariantMomentumPVM (wignerMasslessL2Rep k)
      (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)).E RegimeMasslessPos = 1 :=
  (snagCovariantMomentumPVM_massless_eq k (measurableSet_wignerRegime .futureMassless)).trans
    (by change (wignerMasslessL2PVM k).E RegimeMasslessPos = 1; rw [← momentumOrbit_masslessRep]; exact wignerMasslessL2PVM_orbit k)

/-- The SNAG covariant momentum PVM of `wignerContinuousSpinL2Rep ρ ε` concentrates on `RegimeMasslessPos`. -/
theorem snag_wignerContinuousSpinL2_regimePos (ρ : ℝ) (ε : Fin 2) :
    (snagCovariantMomentumPVM (wignerContinuousSpinL2Rep ρ ε)
      (fun ψ => (wignerContinuousSpinL2Rep_strongly_continuous ρ ε ψ).comp continuous_poincareTrans)).E RegimeMasslessPos = 1 := by
  let htrans := fun ψ => (wignerContinuousSpinL2Rep_strongly_continuous ρ ε ψ).comp continuous_poincareTrans
  let P := snagCovariantMomentumPVM (wignerContinuousSpinL2Rep ρ ε) htrans
  have hms : MeasurableSet RegimeMasslessPos := measurableSet_wignerRegime .futureMassless
  have hcompl_zero : P.E RegimeMasslessPosᶜ = 0 := ContinuousLinearMap.ext fun ψ => by
    let ψm : (Fin 3 → ℝ) → ContinuousSpinFiber := (Lp.aestronglyMeasurable ψ).mk ψ
    have hψm_eq : ψ =ᵐ[lorentzNullMeasure] ψm := (Lp.aestronglyMeasurable ψ).ae_eq_mk
    let dens : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖ψm q‖ ^ 2)
    have hdens_m : Measurable dens := (((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
    have hint_ψ : Integrable (fun q => ‖ψm q‖ ^ 2) lorentzNullMeasure :=
      (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun q => ‖ψ q‖ ^ 2) lorentzNullMeasure).congr
        (hψm_eq.mono fun q hq => congr_arg (fun v : ContinuousSpinFiber => ‖v‖ ^ 2) hq)
    let ν : Measure Momentum := Measure.map lightConeVec (lorentzNullMeasure.withDensity dens)
    have hfin_wd : IsFiniteMeasure (lorentzNullMeasure.withDensity dens) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_ψ (ae_of_all _ fun _ => sq_nonneg _)]; exact ENNReal.ofReal_lt_top⟩
    have hfin_ν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    have htrans_coe (a : Momentum) : wignerContinuousSpinL2Rep ρ ε (poincareTrans a) ψ =ᵐ[lorentzNullMeasure]
        fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • ψ q := by
      filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareTrans a) ψ,
        show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
      change (wignerContinuousSpinL2Op ρ ε (poincareTrans a) ψ) q = _
      rw [hq]; dsimp only [wignerCSFiberOp, poincareTrans]; rw [dif_neg hq0, inv_one]
      simp [wignerISO2Spatial, hq0, boostSpatialNull_one, masslessWignerISO2_one, lightConeChart]; rfl
    have hmeas_eq : P.toMomentumPVM.spectralMeasure ψ = ν := measure_eq_of_minkFourier_eq fun a => by
      rw [← P.trans_spectral a ψ,
        integral_map continuous_lightConeVec.measurable.aemeasurable (continuous_cexp_minkDot a).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [htrans_coe a, hψm_eq] with q h1 h2
      rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, ENNReal.toReal_ofReal (sq_nonneg _),
        Complex.real_smul, ← h2, mul_comm]; norm_cast
    have hν0 : ν RegimeMasslessPosᶜ = 0 := by
      rw [Measure.map_apply continuous_lightConeVec.measurable hms.compl,
        withDensity_apply _ (continuous_lightConeVec.measurable hms.compl)]
      have hnull : lorentzNullMeasure (lightConeVec ⁻¹' RegimeMasslessPosᶜ) = 0 :=
        measure_mono_null (t := ({0} : Set (Fin 3 → ℝ)))
          (fun q hq => by by_contra hq0; exact hq (lightConeChart q hq0).2) (by simp)
      rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
    have hspec := congr_arg (fun μ : Measure Momentum => μ RegimeMasslessPosᶜ) hmeas_eq
    rw [P.toMomentumPVM.spectralMeasure_apply ψ hms.compl, hν0] at hspec
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hspec) (sq_nonneg _)))
  have hcompl := pvm_compl P hms; rw [hcompl_zero] at hcompl; exact (sub_eq_zero.mp hcompl.symm).symm

theorem snag_wignerMassiveNegL2_regimeNeg {m : ℝ} (hm : 0 < m) (j : ℕ) :
    (snagCovariantMomentumPVM (wignerMassiveNegL2Rep hm j)
      (fun ψ => (wignerMassiveNegL2Rep_continuous hm j ψ).comp continuous_poincareTrans)).E RegimeMassiveNeg = 1 := by
  have h1 := snagCovariantMomentumPVM_comp_negTransAut (wignerMassiveL2Rep hm j)
    (fun ψ => (wignerMassiveL2Rep_continuous hm j ψ).comp continuous_poincareTrans)
    (show MeasurableSet RegimeMassiveNeg from measurableSet_wignerRegime .pastMassive)
  rw [preimage_neg_regimeMassiveNeg] at h1; exact h1.trans (snag_wignerMassiveL2_regimePos hm j)

theorem snag_wignerMassiveNegL2_shell {m : ℝ} (hm : 0 < m) (j : ℕ) :
    (snagCovariantMomentumPVM (wignerMassiveNegL2Rep hm j)
      (fun ψ => (wignerMassiveNegL2Rep_continuous hm j ψ).comp continuous_poincareTrans)).E
      {p | minkNormSq p = m ^ 2 ∧ p 0 < 0} = 1 := by
  have hms_neg : MeasurableSet {p : Momentum | minkNormSq p = m ^ 2 ∧ p 0 < 0} := by
    rw [← momentumOrbit_massiveRep_neg hm]; exact measurableSet_momentumOrbit _
  have h1 := snagCovariantMomentumPVM_comp_negTransAut (wignerMassiveL2Rep hm j)
    (fun ψ => (wignerMassiveL2Rep_continuous hm j ψ).comp continuous_poincareTrans) hms_neg
  rw [preimage_neg_massShellNeg m, ← momentumOrbit_massiveRep_pos hm] at h1
  exact h1.trans ((snagCovariantMomentumPVM_massive_eq hm j (measurableSet_momentumOrbit (massiveRep m))).trans (wignerMassiveL2PVM_orbit hm j))

theorem snag_wignerMasslessNegL2_regimeNeg (k : ℤ) :
    (snagCovariantMomentumPVM (wignerMasslessNegL2Rep k)
      (fun ψ => (wignerMasslessNegL2Rep_continuous k ψ).comp continuous_poincareTrans)).E RegimeMasslessNeg = 1 := by
  have h1 := snagCovariantMomentumPVM_comp_negTransAut (wignerMasslessL2Rep k)
    (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)
    (show MeasurableSet RegimeMasslessNeg from measurableSet_wignerRegime .pastMassless)
  rw [preimage_neg_regimeMasslessNeg] at h1; exact h1.trans (snag_wignerMasslessL2_regimePos k)

theorem snag_wignerContinuousSpinNegL2_regimeNeg (ρ : ℝ) (ε : Fin 2) :
    (snagCovariantMomentumPVM (wignerContinuousSpinNegL2Rep ρ ε)
      (fun ψ => (wignerContinuousSpinNegL2Rep_continuous ρ ε ψ).comp continuous_poincareTrans)).E RegimeMasslessNeg = 1 := by
  have h1 := snagCovariantMomentumPVM_comp_negTransAut (wignerContinuousSpinL2Rep ρ ε)
    (fun ψ => (wignerContinuousSpinL2Rep_strongly_continuous ρ ε ψ).comp continuous_poincareTrans)
    (show MeasurableSet RegimeMasslessNeg from measurableSet_wignerRegime .pastMassless)
  rw [preimage_neg_regimeMasslessNeg] at h1; exact h1.trans (snag_wignerContinuousSpinL2_regimePos ρ ε)

/-- Parameter uniqueness `(m₁, j₁) = (m₂, j₂)` for past-energy massive `L²` representations. -/
theorem massiveNeg_l2_equiv_imp_eq {m₁ m₂ : ℝ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} {j₁ j₂ : ℕ}
    (e : PoincareUnitaryEquiv (wignerMassiveNegL2Rep hm₁ j₁) (wignerMassiveNegL2Rep hm₂ j₂)) : m₁ = m₂ ∧ j₁ = j₂ :=
  massive_l2_equiv_imp_eq ⟨e.1, fun g ψ => by simpa [wignerMassiveNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩

/-- Helicity uniqueness `k₁ = k₂` for past-energy massless finite-helicity `L²` representations. -/
theorem masslessNeg_l2_equiv_imp_helicity_eq {k₁ k₂ : ℤ}
    (e : PoincareUnitaryEquiv (wignerMasslessNegL2Rep k₁) (wignerMasslessNegL2Rep k₂)) : k₁ = k₂ :=
  massless_l2_equiv_imp_helicity_eq ⟨e.1, fun g ψ => by simpa [wignerMasslessNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩

theorem not_equiv_massivePos_massiveNeg {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (j₁ j₂ : ℕ) :
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveL2Rep hm₁ j₁) (wignerMassiveNegL2Rep hm₂ j₂)) := by
  have : Nontrivial (WignerMassiveL2 m₁ j₁) := (wignerMassiveL2_isTopologicallyIrreducible hm₁ j₁).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .futureMassive) (measurableSet_wignerRegime .pastMassive)
    (six_regimes_partition.1 (by decide)) (snag_wignerMassiveL2_regimePos hm₁ j₁) (snag_wignerMassiveNegL2_regimeNeg hm₂ j₂)
theorem not_equiv_masslessPos_masslessNeg (k₁ k₂ : ℤ) :
    IsEmpty (PoincareUnitaryEquiv (wignerMasslessL2Rep k₁) (wignerMasslessNegL2Rep k₂)) := by
  have : Nontrivial WignerMasslessL2 := (wignerMasslessL2_isTopologicallyIrreducible k₁).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .futureMassless) (measurableSet_wignerRegime .pastMassless)
    (six_regimes_partition.1 (by decide)) (snag_wignerMasslessL2_regimePos k₁) (snag_wignerMasslessNegL2_regimeNeg k₂)
theorem not_equiv_massiveNeg_masslessNeg {m : ℝ} (hm : 0 < m) (j : ℕ) (k : ℤ) :
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveNegL2Rep hm j) (wignerMasslessNegL2Rep k)) := by
  have : Nontrivial (WignerMassiveL2 m j) := (wignerMassiveNegL2_isTopologicallyIrreducible hm j).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .pastMassive) (measurableSet_wignerRegime .pastMassless)
    (six_regimes_partition.1 (by decide)) (snag_wignerMassiveNegL2_regimeNeg hm j) (snag_wignerMasslessNegL2_regimeNeg k)
theorem not_equiv_massivePos_masslessNeg {m : ℝ} (hm : 0 < m) (j : ℕ) (k : ℤ) :
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveL2Rep hm j) (wignerMasslessNegL2Rep k)) := by
  have : Nontrivial (WignerMassiveL2 m j) := (wignerMassiveL2_isTopologicallyIrreducible hm j).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .futureMassive) (measurableSet_wignerRegime .pastMassless)
    (six_regimes_partition.1 (by decide)) (snag_wignerMassiveL2_regimePos hm j) (snag_wignerMasslessNegL2_regimeNeg k)
theorem not_equiv_masslessPos_massiveNeg (k : ℤ) {m : ℝ} (hm : 0 < m) (j : ℕ) :
    IsEmpty (PoincareUnitaryEquiv (wignerMasslessL2Rep k) (wignerMassiveNegL2Rep hm j)) := by
  have : Nontrivial WignerMasslessL2 := (wignerMasslessL2_isTopologicallyIrreducible k).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .futureMassless) (measurableSet_wignerRegime .pastMassive)
    (six_regimes_partition.1 (by decide)) (snag_wignerMasslessL2_regimePos k) (snag_wignerMassiveNegL2_regimeNeg hm j)
theorem not_equiv_continuousSpinPos_continuousSpinNeg (ρ₁ ρ₂ : ℝ) (ε₁ ε₂ : Fin 2) :
    IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ₁ ε₁) (wignerContinuousSpinNegL2Rep ρ₂ ε₂)) := by
  have : Nontrivial WignerContinuousSpinL2 := ⟨⟨continuousSpinWavepacket, 0, continuousSpinWavepacket_ne_zero⟩⟩
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .futureMassless) (measurableSet_wignerRegime .pastMassless)
    (six_regimes_partition.1 (by decide)) (snag_wignerContinuousSpinL2_regimePos ρ₁ ε₁) (snag_wignerContinuousSpinNegL2_regimeNeg ρ₂ ε₂)
theorem not_equiv_massiveNeg_continuousSpinNeg {m : ℝ} (hm : 0 < m) (j : ℕ) (ρ : ℝ) (ε : Fin 2) :
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveNegL2Rep hm j) (wignerContinuousSpinNegL2Rep ρ ε)) := by
  have : Nontrivial (WignerMassiveL2 m j) := (wignerMassiveNegL2_isTopologicallyIrreducible hm j).1
  exact not_poincareUnitaryEquiv_of_disjoint_snag (measurableSet_wignerRegime .pastMassive) (measurableSet_wignerRegime .pastMassless)
    (six_regimes_partition.1 (by decide)) (snag_wignerMassiveNegL2_regimeNeg hm j) (snag_wignerContinuousSpinNegL2_regimeNeg ρ ε)
theorem not_equiv_masslessNeg_continuousSpinNeg (k : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    IsEmpty (PoincareUnitaryEquiv (wignerMasslessNegL2Rep k) (wignerContinuousSpinNegL2Rep ρ ε)) := ⟨fun e =>
  let e' := poincareUnitaryEquiv_symm e
  (not_continuousSpin_massless_poincareRepEquiv hρ ε k).false
    ⟨e'.1, fun g ψ => by simpa [wignerContinuousSpinNegL2Rep, wignerMasslessNegL2Rep, MonoidHom.comp_apply] using e'.2 (poincareNegTransAut g) ψ⟩⟩
theorem not_equiv_continuousSpinNeg_parity (ρ₁ ρ₂ : ℝ) :
    IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ₁ 0) (wignerContinuousSpinNegL2Rep ρ₂ 1)) := ⟨fun e =>
  (not_continuousSpin_parity_equiv ρ₁ ρ₂).false
    ⟨e.1, fun g ψ => by simpa [wignerContinuousSpinNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩⟩

/-! ### Section 4: Unconditional Past-Energy Exhaustiveness & Generic Massless Lift -/

section Exhaustiveness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma poincareUnitaryEquiv_massiveNeg_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) {m : ℝ} (hm : 0 < m) (j : ℕ) :
    Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm j)) ↔
    Nonempty (PoincareUnitaryEquiv (U.comp poincareNegTransAut) (wignerMassiveL2Rep hm j)) :=
  ⟨fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerMassiveNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩,
   fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerMassiveNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩⟩
lemma poincareUnitaryEquiv_masslessNeg_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (k : ℤ) :
    Nonempty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k)) ↔
    Nonempty (PoincareUnitaryEquiv (U.comp poincareNegTransAut) (wignerMasslessL2Rep k)) :=
  ⟨fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerMasslessNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩,
   fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerMasslessNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩⟩
lemma poincareUnitaryEquiv_continuousSpinNeg_iff (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (ρ : ℝ) (ε : Fin 2) :
    Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep ρ ε)) ↔
    Nonempty (PoincareUnitaryEquiv (U.comp poincareNegTransAut) (wignerContinuousSpinL2Rep ρ ε)) :=
  ⟨fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerContinuousSpinNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩,
   fun ⟨e⟩ => ⟨e.1, fun g ψ => by simpa [wignerContinuousSpinNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩⟩

variable [CompleteSpace H]

/-- **Unconditional Past-Energy Massive Wigner Exhaustiveness (Global `(m, j)` Uniqueness):**
Every topologically irreducible strongly continuous unitary `PoincareCover` representation `U` on a
separable complex Hilbert space `H` whose unique SNAG momentum PVM concentrates on `RegimeMassiveNeg`
is unitarily equivalent to `wignerMassiveNegL2Rep hm j` for a globally unique pair `(m, j)`. -/
theorem wigner_massive_neg_exhaustiveness_global [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hneg : (snagCovariantMomentumPVM U hU_trans).E RegimeMassiveNeg = 1) :
    ∃ (m : ℝ) (hm : 0 < m) (j : ℕ),
      (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ p 0 < 0} = 1 → m' = m) ∧
      Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm j)) ∧
      (∀ (m' : ℝ) (hm' : 0 < m') (j' : ℕ), Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm' j')) → m' = m ∧ j' = j) := by
  obtain ⟨m, hm, j, hm_uniq, ⟨⟨W, hW_sys⟩⟩, hglob⟩ := wigner_massive_pos_exhaustiveness_system
    ((isTopologicallyIrreducible_comp_negTransAut U).mp hirr) (continuous_trans_comp_negTransAut hU_trans)
    (continuous_rot_comp_negTransAut hU_rot) ((snag_regimeMassiveNeg_iff U hU_trans).mp hneg)
  refine ⟨m, hm, j, fun m' hm' hshell => hm_uniq m' hm' ?_,
    (poincareUnitaryEquiv_massiveNeg_iff U hm j).mpr ⟨⟨W, isSystemEquiv_intertwine hW_sys⟩⟩,
    fun m' hm' j' h => hglob m' hm' j' ((poincareUnitaryEquiv_massiveNeg_iff U hm' j').mp h)⟩
  have hms : MeasurableSet {p : Momentum | minkNormSq p = m' ^ 2 ∧ 0 < p 0} := by
    rw [← momentumOrbit_massiveRep_pos hm']; exact measurableSet_momentumOrbit _
  rw [snagCovariantMomentumPVM_comp_negTransAut U hU_trans hms, preimage_neg_massShellPos m']; exact hshell

/-- **Unconditional Past-Energy Massive Wigner Exhaustiveness:** Unique rest mass `m > 0` and
unique spin `j / 2` (`j : ℕ`) with `U ≃ wignerMassiveNegL2Rep hm j`. -/
theorem wigner_massive_neg_exhaustiveness [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hneg : (snagCovariantMomentumPVM U hU_trans).E RegimeMassiveNeg = 1) :
    ∃ (m : ℝ) (hm : 0 < m),
      (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ p 0 < 0} = 1 → m' = m) ∧
      ∃! j : ℕ, Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm j)) := by
  obtain ⟨m, hm, j, hm_uniq, heq, hglob⟩ := wigner_massive_neg_exhaustiveness_global hirr hU_trans hU_rot hneg
  exact ⟨m, hm, hm_uniq, j, heq, fun j' h => (hglob m hm j' h).2⟩

/-- **Unconditional Past-Energy Massless Cyclic Exhaustiveness:** Unique helicity `k / 2` (`k : ℤ`)
with `U ≃ wignerMasslessNegL2Rep k`. -/
theorem wigner_massless_neg_cyclic_exhaustiveness
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessNeg = 1)
    (hcyc : ∃ ψ₀ : H, IsPVMCyclic (snagCovariantMomentumPVM U hU_trans).toMomentumPVM ψ₀) :
    ∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k)) := by
  obtain ⟨ψ₀, hψ₀⟩ := hcyc
  obtain ⟨k, hk, hk_uniq⟩ := wigner_massless_pos_cyclic_exhaustiveness
    ((isTopologicallyIrreducible_comp_negTransAut U).mp hirr) (continuous_trans_comp_negTransAut hU_trans)
    (continuous_rot_comp_negTransAut hU_rot) ((snag_regimeMasslessNeg_iff U hU_trans).mp hnull)
    ⟨ψ₀, (isPVMCyclic_comp_negTransAut_iff U hU_trans ψ₀).mp hψ₀⟩
  exact ⟨k, (poincareUnitaryEquiv_masslessNeg_iff U k).mpr hk, fun k' h => hk_uniq k' ((poincareUnitaryEquiv_masslessNeg_iff U k').mp h)⟩

/-- **Generic Past-Energy Massless Classification Transfer:** Any classification of
`U.comp poincareNegTransAut` into finite-helicity (`wignerMasslessL2Rep k`) or continuous-spin
(`wignerContinuousSpinL2Rep ρ ε`, `ρ > 0`) lifts immediately to `U` into `wignerMasslessNegL2Rep k`
or `wignerContinuousSpinNegL2Rep ρ ε`, with automatic helicity uniqueness, mutual exclusion, and
parity uniqueness `ε : Fin 2`. -/
theorem wigner_massless_neg_lift_helper
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessNeg = 1)
    (hpos_class :
      IsTopologicallyIrreducible (U.comp poincareNegTransAut) →
      (∀ ψ : H, Continuous fun a : Momentum => (U.comp poincareNegTransAut) (poincareTrans a) ψ) →
      (∀ ψ : H, Continuous fun A : SL2C => (U.comp poincareNegTransAut) (poincareRot A) ψ) →
      (snagCovariantMomentumPVM (U.comp poincareNegTransAut) (continuous_trans_comp_negTransAut hU_trans)).E RegimeMasslessPos = 1 →
      (∃ k : ℤ, Nonempty (PoincareUnitaryEquiv (U.comp poincareNegTransAut) (wignerMasslessL2Rep k))) ∨
      (∃ (ρ : ℝ) (_ : 0 < ρ) (ε : Fin 2),
        Nonempty (PoincareUnitaryEquiv (U.comp poincareNegTransAut) (wignerContinuousSpinL2Rep ρ ε)))) :
    (∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k))) ∨
    (∃ (ρ : ℝ) (_ : 0 < ρ) (ε : Fin 2),
      Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep ρ ε)) ∧
      (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k))) ∧
      (∀ (ρ' : ℝ) (ε' : Fin 2), Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep ρ' ε')) → ε' = ε)) := by
  rcases hpos_class ((isTopologicallyIrreducible_comp_negTransAut U).mp hirr)
    (continuous_trans_comp_negTransAut hU_trans) (continuous_rot_comp_negTransAut hU_rot)
    ((snag_regimeMasslessNeg_iff U hU_trans).mp hnull) with ⟨k, hk⟩ | ⟨ρ, hρ, ε, hcs⟩
  · left; obtain ⟨ek⟩ := (poincareUnitaryEquiv_masslessNeg_iff U k).mpr hk
    exact ⟨k, ⟨ek⟩, fun k' ⟨ek'⟩ =>
      masslessNeg_l2_equiv_imp_helicity_eq (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm ek') ek)⟩
  · right; obtain ⟨ecs⟩ := (poincareUnitaryEquiv_continuousSpinNeg_iff U ρ ε).mpr hcs
    refine ⟨ρ, hρ, ε, ⟨ecs⟩, fun k => ⟨fun ek =>
      (not_equiv_masslessNeg_continuousSpinNeg k hρ ε).false (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm ek) ecs)⟩, ?_⟩
    rintro ρ' ε' ⟨ecs'⟩; fin_cases ε <;> fin_cases ε'
    · rfl
    · exact False.elim ((not_equiv_continuousSpinNeg_parity ρ ρ').false (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm ecs) ecs'))
    · exact False.elim ((not_equiv_continuousSpinNeg_parity ρ' ρ).false (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm ecs') ecs))
    · rfl

end Exhaustiveness

/-! ### Section 5: Concrete Non-Vacuity Sanity Checks -/

/-- **Concrete Sanity Check (Past-Energy Massive, All Spins):** Instantiates
`wigner_massive_neg_exhaustiveness` directly on `wignerMassiveNegL2Rep hm j` (`m > 0`, `j : ℕ`). -/
theorem wigner_massive_neg_exhaustiveness_sanity {m : ℝ} (hm : 0 < m) (j : ℕ) :
    ∃ (m' : ℝ) (hm' : 0 < m'), m' = m ∧
      (∃! k : ℕ, Nonempty (PoincareUnitaryEquiv (wignerMassiveNegL2Rep hm j) (wignerMassiveNegL2Rep hm' k))) ∧
      Nonempty (PoincareUnitaryEquiv (wignerMassiveNegL2Rep hm j) (wignerMassiveNegL2Rep hm j)) := by
  have : SeparableSpace (WignerMassiveL2 m j) := wignerMassiveL2_separable m j
  obtain ⟨m', hm', hm'_uniq, hspin⟩ := wigner_massive_neg_exhaustiveness
    (wignerMassiveNegL2_isTopologicallyIrreducible hm j)
    (fun ψ => (wignerMassiveNegL2Rep_continuous hm j ψ).comp continuous_poincareTrans)
    (fun ψ => (wignerMassiveNegL2Rep_continuous hm j ψ).comp continuous_poincareRot)
    (snag_wignerMassiveNegL2_regimeNeg hm j)
  exact ⟨m', hm', (hm'_uniq m hm (snag_wignerMassiveNegL2_shell hm j)).symm, hspin,
    ⟨⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩⟩⟩

/-- **Concrete Sanity Check (Past-Energy Massless Cyclic Helicity):** Instantiates
`wigner_massless_neg_cyclic_exhaustiveness` directly on `wignerMasslessNegL2Rep k` (`k : ℤ`). -/
theorem wigner_massless_neg_cyclic_exhaustiveness_sanity (k : ℤ) :
    (∃! j : ℤ, Nonempty (PoincareUnitaryEquiv (wignerMasslessNegL2Rep k) (wignerMasslessNegL2Rep j))) ∧
    Nonempty (PoincareUnitaryEquiv (wignerMasslessNegL2Rep k) (wignerMasslessNegL2Rep k)) := by
  have hcyc_pos : IsPVMCyclic (snagCovariantMomentumPVM (wignerMasslessL2Rep k)
      (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)).toMomentumPVM nullWavepacket := by
    have hEq : (fun s : {s : Set Momentum // MeasurableSet s} =>
        (snagCovariantMomentumPVM (wignerMasslessL2Rep k)
          (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)).E s.1 nullWavepacket) =
        fun s : {s : Set Momentum // MeasurableSet s} => (wignerMasslessL2PVM k).E s.1 nullWavepacket :=
      funext fun s => congr_arg (fun L : WignerMasslessL2 →L[ℂ] WignerMasslessL2 => L nullWavepacket)
        (snagCovariantMomentumPVM_massless_eq k s.2)
    simpa only [IsPVMCyclic, hEq] using wignerMasslessL2PVM_isPVMCyclic k
  have hcyc_neg := (isPVMCyclic_comp_negTransAut_iff (wignerMasslessL2Rep k)
    (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans) nullWavepacket).mp hcyc_pos
  exact ⟨wigner_massless_neg_cyclic_exhaustiveness (wignerMasslessNegL2_isTopologicallyIrreducible k)
    (fun ψ => (wignerMasslessNegL2Rep_continuous k ψ).comp continuous_poincareTrans)
    (fun ψ => (wignerMasslessNegL2Rep_continuous k ψ).comp continuous_poincareRot)
    (snag_wignerMasslessNegL2_regimeNeg k) ⟨nullWavepacket, hcyc_neg⟩,
    ⟨⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩⟩⟩

/-- **Concrete Sanity Check (Positive/Past & Cross-Sector Separation):** Concrete witness that
positive-energy and past-energy Wigner `L²` sectors are pairwise unitarily inequivalent. -/
theorem wigner_past_energy_separation_sanity :
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveL2Rep zero_lt_one 0) (wignerMassiveNegL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareUnitaryEquiv (wignerMasslessL2Rep 0) (wignerMasslessNegL2Rep 0)) ∧
    IsEmpty (PoincareUnitaryEquiv (wignerMassiveNegL2Rep zero_lt_one 0) (wignerMasslessNegL2Rep 0)) ∧
    IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep 1 0) (wignerContinuousSpinNegL2Rep 1 0)) ∧
    IsEmpty (PoincareUnitaryEquiv (wignerMasslessNegL2Rep 0) (wignerContinuousSpinNegL2Rep 1 0)) :=
  ⟨not_equiv_massivePos_massiveNeg zero_lt_one zero_lt_one 0 0, not_equiv_masslessPos_masslessNeg 0 0,
   not_equiv_massiveNeg_masslessNeg zero_lt_one 0 0, not_equiv_continuousSpinPos_continuousSpinNeg 1 1 0 0,
   not_equiv_masslessNeg_continuousSpinNeg 0 zero_lt_one 0⟩

end
end EverythingIsALie.Spacetime.Wigner