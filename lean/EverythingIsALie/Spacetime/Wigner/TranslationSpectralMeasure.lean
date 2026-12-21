/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2Irreducibility
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Covariant Momentum Spectral Measures, Ergodicity, and Single-Orbit Concentration

Taking as a hypothesis a covariant momentum projection-valued measure (`CovariantMomentumPVM`)
linked to spacetime translations by the Stone/SNAG integral formula (`trans_spectral`; existence of
such a PVM via SNAG is not proved here), we prove `0-1` ergodicity, six-regime uniqueness, exact
single-orbit concentration via dyadic bisection, concrete non-vacuity on `WignerMassiveL2` and
`WignerMasslessL2`, and the anti-counterexample ruling out the Dirac-at-zero PVM on massive
representations.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Momentum PVMs, Spectral Measures & Covariant Systems of Imprimitivity -/

section PVM
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pure momentum-space projection-valued measure on a complex Hilbert space `H`. -/
structure MomentumPVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  E : Set Momentum → (H →L[ℂ] H)
  idem : ∀ {s}, MeasurableSet s → E s ∘L E s = E s
  selfAdj : ∀ {s}, MeasurableSet s → ContinuousLinearMap.adjoint (E s) = E s
  univ : E Set.univ = 1
  empty : E ∅ = 0
  inter : ∀ {s t}, MeasurableSet s → MeasurableSet t → E (s ∩ t) = E s ∘L E t
  sUnion_hasSum : ∀ (f : ℕ → Set Momentum), (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → ∀ ψ : H, HasSum (fun n => E (f n) ψ) (E (⋃ n, f n) ψ)

lemma MomentumPVM.inner_apply_self (P : MomentumPVM H) {s : Set Momentum} (hs : MeasurableSet s) (ψ : H) :
    ⟪ψ, P.E s ψ⟫_ℂ = ((‖P.E s ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : P.E s ψ = P.E s (P.E s ψ) := (congr_arg (fun T : H →L[ℂ] H => T ψ) (P.idem hs)).symm
  conv_lhs => rw [h1]
  rw [← ContinuousLinearMap.adjoint_inner_left, P.selfAdj hs, inner_self_eq_norm_sq_to_K]; norm_cast
/-- The finite Borel spectral measure `μ_ψ(s) = ‖E(s) ψ‖²` attached to a PVM `P` and vector `ψ`. -/
def MomentumPVM.spectralMeasure (P : MomentumPVM H) (ψ : H) : Measure Momentum :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (‖P.E s ψ‖ ^ 2)) (by rw [P.empty]; simp) fun f hm hd => by
    have hre {s : Set Momentum} (hs : MeasurableSet s) : Complex.reCLM ((innerSL ℂ ψ) (P.E s ψ)) = ‖P.E s ψ‖ ^ 2 := by
      change (⟪ψ, P.E s ψ⟫_ℂ).re = _; rw [P.inner_apply_self hs ψ, Complex.ofReal_re]
    have hR : HasSum (fun n => ‖P.E (f n) ψ‖ ^ 2) (‖P.E (⋃ n, f n) ψ‖ ^ 2) := by
      simpa only [hre (hm _), hre (MeasurableSet.iUnion hm)] using Complex.reCLM.hasSum ((innerSL ℂ ψ).hasSum (P.sUnion_hasSum f hm hd ψ))
    rw [← hR.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hR.summable]
lemma MomentumPVM.spectralMeasure_apply (P : MomentumPVM H) (ψ : H) {s : Set Momentum} (hs : MeasurableSet s) :
    P.spectralMeasure ψ s = ENNReal.ofReal (‖P.E s ψ‖ ^ 2) := Measure.ofMeasurable_apply s hs
lemma MomentumPVM.spectralMeasure_univ (P : MomentumPVM H) (ψ : H) :
    P.spectralMeasure ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by rw [P.spectralMeasure_apply ψ MeasurableSet.univ, P.univ]; rfl
instance MomentumPVM.isFiniteMeasure_spectralMeasure (P : MomentumPVM H) (ψ : H) :
    IsFiniteMeasure (P.spectralMeasure ψ) := ⟨by rw [P.spectralMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Concrete covariant momentum-space projection-valued measure (Mackey system of imprimitivity)
for a unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`, linked to spacetime translations
by the Stone/SNAG spectral integral `trans_spectral`. -/
structure CovariantMomentumPVM (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) extends MomentumPVM H where
  comm_trans : ∀ {s}, MeasurableSet s → ∀ a : Momentum, E s ∘L (U (poincareTrans a)).toContinuousLinearMap = (U (poincareTrans a)).toContinuousLinearMap ∘L E s
  covariant : ∀ (A : SL2C) {s}, MeasurableSet s → (U (poincareRot A)).toContinuousLinearMap ∘L E s ∘L (U (poincareRot A⁻¹)).toContinuousLinearMap = E (sl2Act A '' s)
  trans_spectral : ∀ (a : Momentum) (ψ : H), ⟪ψ, U (poincareTrans a) ψ⟫_ℂ = ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂(toMomentumPVM.spectralMeasure ψ)
/-- Topological irreducibility of a unitary `PoincareCover` representation on a Hilbert space. -/
def IsTopologicallyIrreducible (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ (K : Submodule ℂ H), IsClosed (K : Set H) → (∀ g : PoincareCover, ∀ ψ ∈ K, U g ψ ∈ K) → K = ⊥ ∨ K = ⊤
/-- A momentum subset is `SL(2, ℂ)`-invariant if every Lorentz element maps it onto itself. -/
def IsSL2CInvariant (s : Set Momentum) : Prop := ∀ A : SL2C, sl2Act A '' s = s
omit [CompleteSpace H] in
private lemma clm_one_ne_zero [Nontrivial H] : (1 : H →L[ℂ] H) ≠ 0 := fun h =>
  let ⟨x, hx⟩ := exists_ne (0 : H); hx (by simpa using congr_arg (fun T : H →L[ℂ] H => T x) h)
variable {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
lemma pvm_union_disjoint {s t : Set Momentum} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    P.E (s ∪ t) = P.E s + P.E t := by
  let f : ℕ → Set Momentum := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hfm : ∀ n, MeasurableSet (f n) := fun n => by match n with | 0 => exact hs | 1 => exact ht | _ + 2 => exact MeasurableSet.empty
  have hfd : Pairwise (Disjoint on f) := fun i j hij => by match i, j with | 0, 1 => exact hd | 1, 0 => exact hd.symm | 0, 0 | 1, 1 => exact absurd rfl hij | _ + 2, _ => exact disjoint_bot_left | _, _ + 2 => exact disjoint_bot_right
  have hU : (⋃ n, f n) = s ∪ t := Set.ext fun p =>
    ⟨fun ⟨_, ⟨n, rfl⟩, hp⟩ => by match n with | 0 => exact Or.inl hp | 1 => exact Or.inr hp | _ + 2 => exact False.elim hp,
     fun h => h.elim (fun hp => Set.mem_iUnion.mpr ⟨0, hp⟩) (fun hp => Set.mem_iUnion.mpr ⟨1, hp⟩)⟩
  refine ContinuousLinearMap.ext fun ψ => (hU ▸ P.sUnion_hasSum f hfm hfd ψ).unique ?_
  simpa [f] using hasSum_sum_of_ne_finset_zero (f := fun n => P.E (f n) ψ) (s := {0, 1}) fun n hn => by match n with | 0 | 1 => simp at hn | _ + 2 => change P.E ∅ ψ = 0; rw [P.empty]; rfl
lemma pvm_compl {s : Set Momentum} (hs : MeasurableSet s) : P.E sᶜ = 1 - P.E s := by
  have h := pvm_union_disjoint P hs hs.compl disjoint_compl_right; rw [Set.union_compl_self, P.univ] at h; exact eq_sub_of_add_eq' h.symm
lemma pvm_mono_one {s t : Set Momentum} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (hs1 : P.E s = 1) : P.E t = 1 := by
  have h := P.inter ht hs; rw [Set.inter_eq_right.mpr hst, hs1] at h; exact ContinuousLinearMap.ext fun x => by simpa using congr_arg (fun L : H →L[ℂ] H => L x) h.symm
lemma pvm_disjoint_zero {s t : Set Momentum} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) (hs1 : P.E s = 1) : P.E t = 0 := by
  have h := P.inter ht hs; rw [hd.symm.inter_eq, P.empty, hs1] at h; exact ContinuousLinearMap.ext fun x => by simpa using congr_arg (fun L : H →L[ℂ] H => L x) h.symm
lemma pvm_iUnion_eq_zero {f : ℕ → Set Momentum} (hm : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) (h0 : ∀ n, P.E (f n) = 0) :
    P.E (⋃ n, f n) = 0 := ContinuousLinearMap.ext fun ψ => by
  have hsum := P.sUnion_hasSum f hm hd ψ
  rw [show (fun n => P.E (f n) ψ) = fun _ => (0 : H) from funext fun n => by rw [h0 n]; rfl] at hsum; exact hsum.unique hasSum_zero
lemma pvm_exists_ne_zero_of_iUnion_eq_one [Nontrivial H] {f : ℕ → Set Momentum} (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Disjoint on f)) (h1 : P.E (⋃ n, f n) = 1) : ∃ n, P.E (f n) ≠ 0 := by
  by_contra h; push Not at h; exact clm_one_ne_zero (H := H) (h1.symm.trans (pvm_iUnion_eq_zero P hm hd h))
lemma pvm_iInter_antitone {f : ℕ → Set Momentum} (hm : ∀ n, MeasurableSet (f n)) (hanti : Antitone f) (h1 : ∀ n, P.E (f n) = 1) :
    P.E (⋂ n, f n) = 1 := by
  classical
  let g : ℕ → Set Momentum := fun n => match n with | 0 => (f 0)ᶜ | k + 1 => f k \ f (k + 1)
  have hgm : ∀ n, MeasurableSet (g n) := fun n => by cases n with | zero => exact (hm 0).compl | succ k => exact (hm k).diff (hm (k + 1))
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases i with
    | zero => cases j with | zero => exact absurd rfl hij | succ k => exact Set.disjoint_left.mpr fun x hx0 hxk => hx0 (hanti (Nat.zero_le k) hxk.1)
    | succ m => cases j with | zero => omega | succ k => exact Set.disjoint_left.mpr fun x hxm hxk => hxm.2 (hanti (by omega) hxk.1)
  have hg0 : ∀ n, P.E (g n) = 0 := fun n => by
    cases n with
    | zero => rw [show g 0 = (f 0)ᶜ from rfl, pvm_compl P (hm 0), h1 0, sub_self]
    | succ k => have hadd := pvm_union_disjoint P (hm (k + 1)) ((hm k).diff (hm (k + 1))) disjoint_sdiff_self_right; rw [Set.union_sdiff_cancel (hanti (Nat.le_succ k)), h1 k, h1 (k + 1)] at hadd; exact add_left_cancel (a := (1 : H →L[ℂ] H)) (by simpa using hadd.symm)
  have hgU : (⋃ n, g n) = (⋂ n, f n)ᶜ := Set.ext fun x =>
    ⟨fun ⟨_, ⟨n, rfl⟩, hxn⟩ hxI => by cases n with | zero => exact hxn (Set.mem_iInter.mp hxI 0) | succ k => exact hxn.2 (Set.mem_iInter.mp hxI (k + 1)),
     fun hx => by have hex : ∃ n, x ∉ f n := by simpa [Set.mem_iInter] using hx
                  cases hm_eq : Nat.find hex with
                  | zero => exact Set.mem_iUnion.mpr ⟨0, by simpa [g, hm_eq] using Nat.find_spec hex⟩
                  | succ k => exact Set.mem_iUnion.mpr ⟨k + 1, ⟨by by_contra hnk; exact Nat.find_min hex (show k < Nat.find hex by omega) hnk, by simpa [hm_eq] using Nat.find_spec hex⟩⟩⟩
  have hc := pvm_compl P (MeasurableSet.iInter hm); rw [← hgU, pvm_iUnion_eq_zero P hgm hgd hg0] at hc; exact (sub_eq_zero.mp hc.symm).symm

/-! ### Section 2: Topological Irreducibility ⇒ `0-1` Ergodicity & Zero-Momentum Triviality -/

lemma poincare_decomp (g : PoincareCover) : g = poincareTrans g.trans * poincareRot g.rot :=
  PoincareCover.ext (one_mul g.rot).symm (by change g.trans = g.trans + sl2Act 1 0; rw [sl2Act_zero, add_zero])
/-- If `s` is measurable and `SL(2, ℂ)`-invariant, then `P.E s` commutes with every `U g`. -/
theorem pvm_comm_of_invariant {s : Set Momentum} (hs : MeasurableSet s) (hinv : IsSL2CInvariant s) (g : PoincareCover) :
    P.E s ∘L (U g).toContinuousLinearMap = (U g).toContinuousLinearMap ∘L P.E s := by
  have hrot (A : SL2C) : (U (poincareRot A)).toContinuousLinearMap ∘L P.E s = P.E s ∘L (U (poincareRot A)).toContinuousLinearMap := by
    have hcov := P.covariant A hs; rw [hinv A] at hcov
    have h1 : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
    exact ContinuousLinearMap.ext fun ψ => by
      have hid : U (poincareRot A⁻¹) (U (poincareRot A) ψ) = ψ := by simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L ψ) (by rw [← map_mul, h1, map_one] : U (poincareRot A⁻¹) * U (poincareRot A) = 1)
      simpa [hid] using congr_arg (fun T : H →L[ℂ] H => T (U (poincareRot A) ψ)) hcov
  rw [poincare_decomp g, map_mul]
  change P.E s ∘L ((U (poincareTrans g.trans)).toContinuousLinearMap ∘L (U (poincareRot g.rot)).toContinuousLinearMap) =
    ((U (poincareTrans g.trans)).toContinuousLinearMap ∘L (U (poincareRot g.rot)).toContinuousLinearMap) ∘L P.E s
  rw [← ContinuousLinearMap.comp_assoc, P.comm_trans hs g.trans, ContinuousLinearMap.comp_assoc, ← hrot g.rot, ← ContinuousLinearMap.comp_assoc]
/-- The range of `P.E s` for any measurable `SL(2, ℂ)`-invariant set `s` is a closed `PoincareCover`-invariant subspace of `H`. -/
theorem pvm_range_closed_invariant {s : Set Momentum} (hs : MeasurableSet s) (hinv : IsSL2CInvariant s) :
    IsClosed (LinearMap.range (P.E s).toLinearMap : Set H) ∧
      ∀ g : PoincareCover, ∀ ψ ∈ LinearMap.range (P.E s).toLinearMap, U g ψ ∈ LinearMap.range (P.E s).toLinearMap := by
  have hmem (ψ : H) : ψ ∈ LinearMap.range (P.E s).toLinearMap ↔ P.E s ψ = ψ :=
    ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact congr_arg (fun T : H →L[ℂ] H => T x) (P.idem hs), fun h => ⟨ψ, h⟩⟩
  exact ⟨by rw [show (LinearMap.range (P.E s).toLinearMap : Set H) = {ψ | P.E s ψ = ψ} from Set.ext hmem]; exact isClosed_eq (P.E s).continuous continuous_id,
    fun g ψ hψ => (hmem _).mpr (by simpa [(hmem ψ).mp hψ] using congr_arg (fun T : H →L[ℂ] H => T ψ) (pvm_comm_of_invariant P hs hinv g))⟩
/-- **`0-1` Ergodicity:** For a topologically irreducible unitary Poincaré representation, every
measurable `SL(2, ℂ)`-invariant Borel set has spectral projection `0` or `1`. -/
theorem pvm_zero_or_one_of_invariant (hirr : IsTopologicallyIrreducible U)
    {s : Set Momentum} (hs : MeasurableSet s) (hinv : IsSL2CInvariant s) : P.E s = 0 ∨ P.E s = 1 := by
  obtain ⟨hcl, hsub⟩ := pvm_range_closed_invariant P hs hinv
  rcases hirr.2 (LinearMap.range (P.E s).toLinearMap) hcl hsub with hbot | htop
  · left; exact ContinuousLinearMap.ext fun ψ => by simpa using (hbot ▸ ⟨ψ, rfl⟩ : P.E s ψ ∈ (⊥ : Submodule ℂ H))
  · right; exact ContinuousLinearMap.ext fun ψ => by obtain ⟨x, rfl⟩ : ψ ∈ LinearMap.range (P.E s).toLinearMap := htop ▸ trivial; exact congr_arg (fun T : H →L[ℂ] H => T x) (P.idem hs)
/-- If a covariant momentum PVM concentrates on `{0}`, then spacetime translations act trivially. -/
theorem trans_trivial_of_concentrated_at_zero (h0 : P.E {0} = 1) (a : Momentum) (ψ : H) : U (poincareTrans a) ψ = ψ := by
  have hae : ∀ᵐ p ∂(P.spectralMeasure ψ), p = 0 := by rw [ae_iff, show {p : Momentum | ¬ p = 0} = ({0} : Set Momentum)ᶜ from rfl, P.spectralMeasure_apply ψ (measurableSet_singleton 0).compl, pvm_compl P (measurableSet_singleton 0), h0, sub_self]; simp
  have hinner : ⟪ψ, U (poincareTrans a) ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [P.trans_spectral a ψ, integral_congr_ae (g := fun _ => (1 : ℂ)) (hae.mono fun p hp => by rw [hp, minkDot_comm, minkDot_zero_left]; simp), integral_const, Complex.real_smul, mul_one, Measure.real, P.spectralMeasure_univ ψ, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hzero : ⟪U (poincareTrans a) ψ - ψ, U (poincareTrans a) ψ - ψ⟫_ℂ = 0 := by
    have hconj : ⟪U (poincareTrans a) ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [← inner_conj_symm, hinner, Complex.conj_ofReal]
    have hnorm : ⟪U (poincareTrans a) ψ, U (poincareTrans a) ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [(U (poincareTrans a)).inner_map_map, inner_self_eq_norm_sq_to_K]; norm_cast
    have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm, hconj, hinner, hself]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
end PVM

/-! ### Section 3: Wigner Six-Regime Partition & Exact Single-Orbit Concentration -/

lemma continuous_minkNormSq : Continuous minkNormSq := by rw [show minkNormSq = fun p : Momentum => p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 from funext minkNormSq_eq]; fun_prop
lemma measurable_minkNormSq : Measurable minkNormSq := continuous_minkNormSq.measurable
lemma continuous_sl2Act_right (A : SL2C) : Continuous (sl2Act A) := by
  rw [show sl2Act A = fun p : Momentum => lorentzMat A *ᵥ p from funext fun p => (lorentzMat_mulVec_eq_sl2Act A p).symm]
  exact continuous_pi fun μ => by unfold Matrix.mulVec dotProduct; exact continuous_finsetSum _ fun ν _ => continuous_const.mul (continuous_apply ν)
lemma sl2Act_image_eq_preimage (A : SL2C) (s : Set Momentum) : sl2Act A '' s = sl2Act A⁻¹ ⁻¹' s :=
  Set.ext fun p => ⟨fun ⟨q, hq, h⟩ => h ▸ by simpa [← sl2Act_mul, inv_mul_cancel, sl2Act_one] using hq, fun hp => ⟨sl2Act A⁻¹ p, hp, by rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]⟩⟩
lemma measurableSet_sl2Act_image (A : SL2C) {s : Set Momentum} (hs : MeasurableSet s) : MeasurableSet (sl2Act A '' s) := by
  rw [sl2Act_image_eq_preimage]; exact (continuous_sl2Act_right A⁻¹).measurable hs
lemma isSL2CInvariant_of_mem_iff {s : Set Momentum} (h : ∀ (A : SL2C) (p : Momentum), sl2Act A p ∈ s ↔ p ∈ s) :
    IsSL2CInvariant s := fun A => by rw [sl2Act_image_eq_preimage]; exact Set.ext fun p => h A⁻¹ p
/-- The six disjoint `SL(2, ℂ)`-invariant Wigner momentum regimes and `SL(2, ℂ)` momentum orbits. -/
def RegimeMassivePos : Set Momentum := {p | 0 < minkNormSq p ∧ 0 < p 0}
def RegimeMassiveNeg : Set Momentum := {p | 0 < minkNormSq p ∧ p 0 < 0}
def RegimeMasslessPos : Set Momentum := {p | minkNormSq p = 0 ∧ 0 < p 0}
def RegimeMasslessNeg : Set Momentum := {p | minkNormSq p = 0 ∧ p 0 < 0}
def RegimeTachyonic : Set Momentum := {p | minkNormSq p < 0}
def RegimeZero : Set Momentum := {0}
def wignerRegime : WignerOrbitType → Set Momentum
  | .futureMassive => RegimeMassivePos | .pastMassive => RegimeMassiveNeg
  | .futureMassless => RegimeMasslessPos | .pastMassless => RegimeMasslessNeg
  | .tachyonic => RegimeTachyonic | .zero => RegimeZero
def momentumOrbit (p₀ : Momentum) : Set Momentum := {p | ∃ A : SL2C, sl2Act A p₀ = p}
lemma mem_wignerRegime_iff (p : Momentum) (t : WignerOrbitType) : p ∈ wignerRegime t ↔ wignerOrbitType p = t := by
  have hzero (hm : minkNormSq p = 0) (h0 : p 0 = 0) : p = 0 := by rw [minkNormSq_eq, h0] at hm; ext i; fin_cases i <;> simp [h0] <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hpos_ne0 (hm : 0 < minkNormSq p) (h0 : p 0 = 0) : False := by rw [minkNormSq_eq, h0] at hm; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  unfold wignerOrbitType; split_ifs with h1 h2 h3 h4 h5
  · cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero] <;> first | exact ⟨h1, h2⟩ | linarith | (intro; linarith) | (rintro rfl; simp [minkNormSq_eq] at h1)
  · have hlt : p 0 < 0 := lt_of_le_of_ne (not_lt.mp h2) (hpos_ne0 h1)
    cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero] <;> first | exact ⟨h1, hlt⟩ | linarith | (intro; linarith) | (rintro rfl; simp [minkNormSq_eq] at h1)
  · cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero] <;> first | exact h3 | linarith | (intro; linarith) | (rintro rfl; simp [minkNormSq_eq] at h3)
  · have h0 : minkNormSq p = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
    cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero] <;> first | exact ⟨h0, h4⟩ | linarith | (intro; linarith) | (rintro rfl; simp at h4)
  · have h0 : minkNormSq p = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
    cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero] <;> first | exact ⟨h0, h5⟩ | linarith | (intro; linarith) | (rintro rfl; simp at h5)
  · have hp0 := hzero (le_antisymm (not_lt.mp h1) (not_lt.mp h3)) (le_antisymm (not_lt.mp h4) (not_lt.mp h5))
    subst hp0; cases t <;> simp [wignerRegime, RegimeMassivePos, RegimeMassiveNeg, RegimeMasslessPos, RegimeMasslessNeg, RegimeTachyonic, RegimeZero, minkNormSq_eq]
lemma measurableSet_wignerRegime (t : WignerOrbitType) : MeasurableSet (wignerRegime t) := by
  cases t
  · exact (isOpen_lt continuous_const continuous_minkNormSq).measurableSet.inter (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  · exact (isOpen_lt continuous_const continuous_minkNormSq).measurableSet.inter (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  · exact (isClosed_eq continuous_minkNormSq continuous_const).measurableSet.inter (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  · exact (isClosed_eq continuous_minkNormSq continuous_const).measurableSet.inter (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  · exact (isOpen_lt continuous_minkNormSq continuous_const).measurableSet
  · exact measurableSet_singleton 0
lemma isSL2CInvariant_wignerRegime (t : WignerOrbitType) : IsSL2CInvariant (wignerRegime t) :=
  isSL2CInvariant_of_mem_iff fun A p => by rw [mem_wignerRegime_iff, mem_wignerRegime_iff, wignerOrbitType_sl2Act]
/-- **Six-Regime Partition Theorem:** The six Wigner momentum regimes are pairwise disjoint,
measurable, `SL(2, ℂ)`-invariant, and partition all of Minkowski momentum space `ℝ^{1,3}`. -/
theorem six_regimes_partition :
    Pairwise (Disjoint on wignerRegime) ∧ (∀ t, MeasurableSet (wignerRegime t)) ∧ (∀ t, IsSL2CInvariant (wignerRegime t)) ∧
    (RegimeMassivePos ∪ RegimeMassiveNeg ∪ RegimeMasslessPos ∪ RegimeMasslessNeg ∪ RegimeTachyonic ∪ RegimeZero = Set.univ) :=
  ⟨fun t₁ t₂ hne => Set.disjoint_left.mpr fun p h1 h2 => hne (((mem_wignerRegime_iff p t₁).mp h1).symm.trans ((mem_wignerRegime_iff p t₂).mp h2)),
   measurableSet_wignerRegime, isSL2CInvariant_wignerRegime, Set.ext fun p => by
     simp only [Set.mem_univ, iff_true, Set.mem_union]; have hp := (mem_wignerRegime_iff p (wignerOrbitType p)).mpr rfl
     cases h : wignerOrbitType p <;> rw [h] at hp <;> simp [wignerRegime] at hp <;> tauto⟩
section Concentration
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
/-- **Six-Regime Uniqueness:** Every topologically irreducible unitary Poincaré representation
with a covariant momentum PVM concentrates on a **unique** Wigner regime. -/
theorem pvm_concentrates_on_unique_regime (hirr : IsTopologicallyIrreducible U) :
    ∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧ ∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0 := by
  have : Nontrivial H := hirr.1; have hpart := six_regimes_partition; have hm := hpart.2.1; have hd := hpart.1
  have hsum : P.E (wignerRegime .futureMassive) + P.E (wignerRegime .pastMassive) + P.E (wignerRegime .futureMassless) +
      P.E (wignerRegime .pastMassless) + P.E (wignerRegime .tachyonic) + P.E (wignerRegime .zero) = 1 := by
    have huniv : wignerRegime .futureMassive ∪ wignerRegime .pastMassive ∪ wignerRegime .futureMassless ∪
        wignerRegime .pastMassless ∪ wignerRegime .tachyonic ∪ wignerRegime .zero = Set.univ := hpart.2.2.2
    rw [← P.univ, ← huniv,
      pvm_union_disjoint P (((((hm .futureMassive).union (hm .pastMassive)).union (hm .futureMassless)).union (hm .pastMassless)).union (hm .tachyonic)) (hm .zero) (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩, hd (by decide)⟩, hd (by decide)⟩),
      pvm_union_disjoint P ((((hm .futureMassive).union (hm .pastMassive)).union (hm .futureMassless)).union (hm .pastMassless)) (hm .tachyonic) (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩, hd (by decide)⟩),
      pvm_union_disjoint P (((hm .futureMassive).union (hm .pastMassive)).union (hm .futureMassless)) (hm .pastMassless) (by simp only [Set.disjoint_union_left]; exact ⟨⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩),
      pvm_union_disjoint P ((hm .futureMassive).union (hm .pastMassive)) (hm .futureMassless) (by simp only [Set.disjoint_union_left]; exact ⟨hd (by decide), hd (by decide)⟩),
      pvm_union_disjoint P (hm .futureMassive) (hm .pastMassive) (hd (by decide))]
  have hex : ∃ t : WignerOrbitType, P.E (wignerRegime t) = 1 := by
    by_contra h; push Not at h
    have hz (t : WignerOrbitType) := (pvm_zero_or_one_of_invariant P hirr (hm t) (hpart.2.2.1 t)).resolve_right (h t)
    rw [hz .futureMassive, hz .pastMassive, hz .futureMassless, hz .pastMassless, hz .tachyonic, hz .zero] at hsum; exact clm_one_ne_zero (H := H) (by simpa using hsum.symm)
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ⟨ht, fun t' ht' => pvm_disjoint_zero P (hm t) (hm t') (hd ht'.symm) ht⟩, fun t' ⟨ht'1, _⟩ => ?_⟩
  by_contra hne; exact clm_one_ne_zero (H := H) (ht'1.symm.trans (pvm_disjoint_zero P (hm t) (hm t') (hd (Ne.symm hne)) ht))
/-- **Dyadic Bisection Level-Set Concentration:** On any `SL(2, ℂ)`-invariant set `S` of full
projection where a measurable `SL(2, ℂ)`-invariant scalar `f > 0`, `P.E` concentrates on a unique level set `f = c` (`c > 0`). -/
theorem pvm_concentrates_on_unique_level (hirr : IsTopologicallyIrreducible U)
    {S : Set Momentum} (hSm : MeasurableSet S) (hSinv : IsSL2CInvariant S) (hS1 : P.E S = 1)
    {f : Momentum → ℝ} (hfm : Measurable f) (hfinv : ∀ A p, f (sl2Act A p) = f p)
    (hfpos : ∀ p ∈ S, 0 < f p) : ∃! c : ℝ, 0 < c ∧ P.E (S ∩ {p | f p = c}) = 1 := by
  classical
  have : Nontrivial H := hirr.1
  have hpre_m (I : Set ℝ) (hI : MeasurableSet I) : MeasurableSet (S ∩ f ⁻¹' I) := hSm.inter (hfm hI)
  have hpre_inv (I : Set ℝ) : IsSL2CInvariant (S ∩ f ⁻¹' I) := isSL2CInvariant_of_mem_iff fun A p => by
    have hSmem : sl2Act A p ∈ S ↔ p ∈ S := by have h := Set.ext_iff.mp (hSinv A⁻¹) p; rw [sl2Act_image_eq_preimage, inv_inv] at h; exact h
    simp only [Set.mem_inter_iff, Set.mem_preimage, hSmem, hfinv]
  have h01 (I : Set ℝ) (hI : MeasurableSet I) := pvm_zero_or_one_of_invariant P hirr (hpre_m I hI) (hpre_inv I)
  let B : ℕ → Set Momentum := fun k => S ∩ f ⁻¹' Set.Ico (k : ℝ) (k + 1 : ℝ)
  have hBd : Pairwise (Disjoint on B) := fun i j hij => Set.disjoint_left.mpr fun p hi hj => by
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hi.2.2, hj.2.1, (show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt h)]
    · linarith [hj.2.2, hi.2.1, (show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt h)]
  have hBU : (⋃ k, B k) = S := Set.ext fun p => ⟨fun ⟨_, ⟨k, rfl⟩, hp⟩ => hp.1, fun hp => Set.mem_iUnion.mpr ⟨⌊f p⌋₊, hp, Nat.floor_le (hfpos p hp).le, Nat.lt_floor_add_one (f p)⟩⟩
  obtain ⟨k₀, hk₀_ne⟩ := pvm_exists_ne_zero_of_iUnion_eq_one P (fun k => hpre_m _ measurableSet_Ico) hBd (by rw [hBU, hS1])
  have hk₀_icc : P.E (S ∩ f ⁻¹' Set.Icc (k₀ : ℝ) (k₀ + 1 : ℝ)) = 1 :=
    pvm_mono_one P (hpre_m _ measurableSet_Ico) (hpre_m _ measurableSet_Icc) (Set.inter_subset_inter_right S (Set.preimage_mono Set.Ico_subset_Icc_self)) ((h01 _ measurableSet_Ico).resolve_left hk₀_ne)
  let step : ℝ × ℝ → ℝ × ℝ := fun ab => if P.E (S ∩ f ⁻¹' Set.Icc ab.1 ((ab.1 + ab.2) / 2)) = 1 then (ab.1, (ab.1 + ab.2) / 2) else ((ab.1 + ab.2) / 2, ab.2)
  let a : ℕ → ℝ := fun n => (step^[n] ((k₀ : ℝ), (k₀ : ℝ) + 1)).1; let b : ℕ → ℝ := fun n => (step^[n] ((k₀ : ℝ), (k₀ : ℝ) + 1)).2
  have hrec (n : ℕ) : a (n + 1) = (step (a n, b n)).1 ∧ b (n + 1) = (step (a n, b n)).2 := by simp [a, b, Function.iterate_succ_apply']
  have hinv_ab : ∀ n, a n ≤ b n ∧ b n - a n = 1 / 2 ^ n ∧ P.E (S ∩ f ⁻¹' Set.Icc (a n) (b n)) = 1 := fun n => by
    induction n with
    | zero => exact ⟨by dsimp [a, b]; linarith, by dsimp [a, b]; ring, hk₀_icc⟩
    | succ n ih =>
      obtain ⟨hle, hlen, hE1⟩ := ih; set mid := (a n + b n) / 2
      by_cases hL : P.E (S ∩ f ⁻¹' Set.Icc (a n) mid) = 1
      · rw [show a (n + 1) = a n by rw [(hrec n).1]; dsimp only [step]; rw [if_pos hL], show b (n + 1) = mid by rw [(hrec n).2]; dsimp only [step]; rw [if_pos hL]]
        exact ⟨by dsimp only [mid]; linarith, by rw [show mid - a n = (b n - a n) / 2 by dsimp [mid]; ring, hlen]; ring, hL⟩
      · have hsplit : S ∩ f ⁻¹' Set.Icc (a n) (b n) = (S ∩ f ⁻¹' Set.Icc (a n) mid) ∪ (S ∩ f ⁻¹' Set.Ioc mid (b n)) := Set.ext fun p => by
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun ⟨hpS, h1, h2⟩ => if hm : f p ≤ mid then Or.inl ⟨hpS, h1, hm⟩ else Or.inr ⟨hpS, lt_of_not_ge hm, h2⟩, fun h => h.elim (fun ⟨hpS, h1, h2⟩ => ⟨hpS, h1, h2.trans (by dsimp [mid]; linarith)⟩) (fun ⟨hpS, h1, h2⟩ => ⟨hpS, (by dsimp [mid]; linarith : a n ≤ mid).trans h1.le, h2⟩)⟩
        have hadd := pvm_union_disjoint P (hpre_m (Set.Icc (a n) mid) measurableSet_Icc) (hpre_m (Set.Ioc mid (b n)) measurableSet_Ioc) (Set.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge h1.2.2 h2.2.1)
        rw [← hsplit, hE1, (h01 _ measurableSet_Icc).resolve_right hL, zero_add] at hadd
        have hR1 := pvm_mono_one P (hpre_m (Set.Ioc mid (b n)) measurableSet_Ioc) (hpre_m (Set.Icc mid (b n)) measurableSet_Icc) (Set.inter_subset_inter_right S (Set.preimage_mono Set.Ioc_subset_Icc_self)) hadd.symm
        rw [show a (n + 1) = mid by rw [(hrec n).1]; dsimp only [step]; rw [if_neg hL], show b (n + 1) = b n by rw [(hrec n).2]; dsimp only [step]; rw [if_neg hL]]
        exact ⟨by dsimp only [mid]; linarith, by rw [show b n - mid = (b n - a n) / 2 by dsimp [mid]; ring, hlen]; ring, hR1⟩
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n => by have := (hinv_ab n).1; rw [(hrec n).1]; dsimp [step]; split_ifs <;> linarith
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n => by have := (hinv_ab n).1; rw [(hrec n).2]; dsimp [step]; split_ifs <;> linarith
  let c : ℝ := ⨆ n, a n
  have hc_mem (n : ℕ) : a n ≤ c ∧ c ≤ b n := ⟨le_ciSup ⟨b 0, by rintro _ ⟨k, rfl⟩; exact (hinv_ab k).1.trans (hb_anti (Nat.zero_le k))⟩ n, ciSup_le fun m => (ha_mono (le_max_left m n)).trans ((hinv_ab (max m n)).1.trans (hb_anti (le_max_right m n)))⟩
  have hI_eq : (⋂ n, (S ∩ f ⁻¹' Set.Icc (a n) (b n))) = S ∩ {p | f p = c} := Set.ext fun p =>
    ⟨fun hp => ⟨(Set.mem_iInter.mp hp 0).1, by
        by_contra hne; have hpos : 0 < |f p - c| := abs_pos.mpr (sub_ne_zero.mpr hne); obtain ⟨N, hN⟩ := exists_nat_gt (1 / |f p - c|)
        have h2N : 1 / |f p - c| < (2 : ℝ) ^ N := hN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))
        have hsmall : 1 / (2 : ℝ) ^ N < |f p - c| := by rw [div_lt_iff₀ (by positivity)] at h2N ⊢; linarith
        have hpN := (Set.mem_iInter.mp hp N).2; have hdist : |f p - c| ≤ b N - a N := abs_le.mpr ⟨by linarith [hpN.1, (hc_mem N).2], by linarith [hpN.2, (hc_mem N).1]⟩
        linarith [(hinv_ab N).2.1]⟩, fun ⟨hpS, hfc⟩ => Set.mem_iInter.mpr fun n => ⟨hpS, by rw [Set.mem_preimage, hfc]; exact hc_mem n⟩⟩
  have hc_E1 : P.E (S ∩ {p | f p = c}) = 1 := hI_eq ▸ pvm_iInter_antitone P (fun n => hpre_m _ measurableSet_Icc) (fun m n hmn => Set.inter_subset_inter_right S (Set.preimage_mono (Set.Icc_subset_Icc (ha_mono hmn) (hb_anti hmn)))) (fun n => (hinv_ab n).2.2)
  have hc_pos : 0 < c := lt_of_le_of_ne ((Nat.cast_nonneg k₀).trans (hc_mem 0).1) fun hc0 => by
    have hempty : S ∩ {p | f p = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hpS, hfc⟩ => (hfpos p hpS).ne' (hfc.trans hc0.symm)
    rw [hempty, P.empty] at hc_E1; exact clm_one_ne_zero (H := H) hc_E1.symm
  refine ⟨c, ⟨hc_pos, hc_E1⟩, fun c' ⟨_, hc'1⟩ => ?_⟩; by_contra hne
  exact clm_one_ne_zero (H := H) (hc'1.symm.trans (pvm_disjoint_zero P (hpre_m {c} (measurableSet_singleton c)) (hpre_m {c'} (measurableSet_singleton c')) (Set.disjoint_left.mpr fun p h1 h2 => hne (h2.2.symm.trans h1.2)) hc_E1))
end Concentration
/-! #### Orbit Identifications & Single-Orbit Concentration -/

lemma momentumOrbit_massiveRep_pos {m : ℝ} (hm : 0 < m) : momentumOrbit (massiveRep m) = {p | minkNormSq p = m ^ 2 ∧ 0 < p 0} := by
  ext p; simp only [momentumOrbit, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ ⟨by rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, massiveRep], sl2Act_preserves_future_causal A (by simp [minkNormSq_eq, massiveRep]; positivity) (by simpa [massiveRep] using hm)⟩,
    fun ⟨hn, hp0⟩ => by simpa [hn, Real.sqrt_sq hm.le] using sl2Act_futureMassive_transitive (by rw [hn]; positivity) hp0⟩
lemma momentumOrbit_massiveRep_neg {m : ℝ} (hm : 0 < m) : momentumOrbit (massiveRep (-m)) = {p | minkNormSq p = m ^ 2 ∧ p 0 < 0} := by
  ext p; simp only [momentumOrbit, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ ⟨by rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, massiveRep], sl2Act_preserves_past_causal A (by simp [minkNormSq_eq, massiveRep]; positivity) (by simpa [massiveRep] using hm)⟩,
    fun ⟨hn, hp0⟩ => by simpa [hn, Real.sqrt_sq hm.le] using sl2Act_pastMassive_transitive (by rw [hn]; positivity) hp0⟩
lemma momentumOrbit_masslessRep : momentumOrbit masslessRep = RegimeMasslessPos := by
  ext p; simp only [momentumOrbit, RegimeMasslessPos, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ ⟨by rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, masslessRep], sl2Act_preserves_future_causal A (by simp [minkNormSq_eq, masslessRep]) (by simp [masslessRep])⟩, fun ⟨hn, hp0⟩ => sl2Act_futureMassless_transitive hn hp0⟩
lemma momentumOrbit_neg_masslessRep : momentumOrbit (-masslessRep) = RegimeMasslessNeg := by
  ext p; simp only [momentumOrbit, RegimeMasslessNeg, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ ⟨by rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, masslessRep], sl2Act_preserves_past_causal A (by simp [minkNormSq_eq, masslessRep]) (by simp [masslessRep])⟩, fun ⟨hn, hp0⟩ => sl2Act_pastMassless_transitive hn hp0⟩
lemma momentumOrbit_tachyonicRep {μ : ℝ} (hμ : 0 < μ) : momentumOrbit (tachyonicRep μ) = {p | minkNormSq p = -(μ ^ 2)} := by
  ext p; simp only [momentumOrbit, Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hA⟩ => hA ▸ by rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, tachyonicRep],
    fun hn => (show Real.sqrt (-minkNormSq p) = μ by rw [hn, neg_neg, Real.sqrt_sq hμ.le]) ▸ sl2Act_tachyonic_transitive (by rw [hn]; nlinarith [sq_pos_of_pos hμ])⟩
lemma momentumOrbit_zero : momentumOrbit 0 = RegimeZero := by
  ext p; simp only [momentumOrbit, RegimeZero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ => h ▸ sl2Act_zero _, by rintro rfl; exact ⟨1, sl2Act_zero 1⟩⟩
lemma orbitRep_idempotent (p : Momentum) : orbitRep (orbitRep p) = orbitRep p :=
  let ⟨A, hA⟩ := sl2Act_orbit_transitivity p; (orbitRep_sl2Act A (orbitRep p)).symm.trans (congr_arg orbitRep hA)
lemma orbitRep_massiveRep_pos {m : ℝ} (hm : 0 < m) : orbitRep (massiveRep m) = massiveRep m := by simp [orbitRep, wignerOrbitType, minkNormSq_eq, massiveRep, sq_pos_of_pos hm, hm, Real.sqrt_sq hm.le]
lemma orbitRep_massiveRep_neg {m : ℝ} (hm : 0 < m) : orbitRep (massiveRep (-m)) = massiveRep (-m) := by simp [orbitRep, wignerOrbitType, minkNormSq_eq, massiveRep, sq_pos_of_pos hm, not_lt.mpr (neg_nonpos.mpr hm.le), Real.sqrt_sq hm.le]
lemma orbitRep_masslessRep : orbitRep masslessRep = masslessRep := by simp [orbitRep, wignerOrbitType, minkNormSq_eq, masslessRep]
lemma orbitRep_neg_masslessRep : orbitRep (-masslessRep) = -masslessRep := by simp [orbitRep, wignerOrbitType, minkNormSq_eq, masslessRep]; norm_num
lemma orbitRep_tachyonicRep {μ : ℝ} (hμ : 0 < μ) : orbitRep (tachyonicRep μ) = tachyonicRep μ := by simp [orbitRep, wignerOrbitType, minkNormSq_eq, tachyonicRep, sq_pos_of_pos hμ, not_lt.mpr (sq_nonneg μ), Real.sqrt_sq hμ.le]
lemma orbitRep_zero : orbitRep 0 = 0 := by simp [orbitRep, wignerOrbitType, minkNormSq_eq]
lemma momentumOrbit_eq_of_same_rep {p q : Momentum} (h : orbitRep p = orbitRep q) :
    momentumOrbit p = momentumOrbit q := Set.ext fun _ => by simp only [momentumOrbit, Set.mem_ofPred_eq, sl2Act_same_orbit_iff, h]
lemma measurableSet_momentumOrbit (p₀ : Momentum) : MeasurableSet (momentumOrbit p₀) := by
  rw [momentumOrbit_eq_of_same_rep (orbitRep_idempotent p₀).symm]; unfold orbitRep
  cases h : wignerOrbitType p₀
  · rw [momentumOrbit_massiveRep_pos (Real.sqrt_pos.mpr ((mem_wignerRegime_iff p₀ .futureMassive).mpr h).1)]; exact (isClosed_eq continuous_minkNormSq continuous_const).measurableSet.inter (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  · rw [momentumOrbit_massiveRep_neg (Real.sqrt_pos.mpr ((mem_wignerRegime_iff p₀ .pastMassive).mpr h).1)]; exact (isClosed_eq continuous_minkNormSq continuous_const).measurableSet.inter (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  · rw [momentumOrbit_masslessRep]; exact measurableSet_wignerRegime .futureMassless
  · rw [momentumOrbit_neg_masslessRep]; exact measurableSet_wignerRegime .pastMassless
  · rw [momentumOrbit_tachyonicRep (Real.sqrt_pos.mpr (neg_pos.mpr ((mem_wignerRegime_iff p₀ .tachyonic).mpr h)))]; exact (isClosed_eq continuous_minkNormSq continuous_const).measurableSet
  · rw [momentumOrbit_zero]; exact measurableSet_singleton 0

section SingleOrbit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
/-- Unique rest mass `m > 0` when the spectral measure concentrates on `RegimeMassivePos`. -/
theorem pvm_massivePos_unique_mass (hirr : IsTopologicallyIrreducible U) (h1 : P.E RegimeMassivePos = 1) :
    ∃! m : ℝ, 0 < m ∧ P.E {p | minkNormSq p = m ^ 2 ∧ 0 < p 0} = 1 := by
  obtain ⟨c, ⟨hc, hc1⟩, huniq⟩ := pvm_concentrates_on_unique_level P hirr (S := RegimeMassivePos) (measurableSet_wignerRegime .futureMassive) (isSL2CInvariant_wignerRegime .futureMassive) h1 measurable_minkNormSq sl2Act_preserves_minkNormSq (fun _ hp => hp.1)
  have hset (m : ℝ) (hm : 0 < m) : RegimeMassivePos ∩ {p | minkNormSq p = m ^ 2} = {p | minkNormSq p = m ^ 2 ∧ 0 < p 0} := Set.ext fun p => ⟨fun ⟨⟨_, hp0⟩, hs⟩ => ⟨hs, hp0⟩, fun ⟨hs, hp0⟩ => ⟨⟨by rw [hs]; positivity, hp0⟩, hs⟩⟩
  exact ⟨Real.sqrt c, ⟨Real.sqrt_pos.mpr hc, by rw [← hset _ (Real.sqrt_pos.mpr hc), Real.sq_sqrt hc.le]; exact hc1⟩, fun m ⟨hm, hm1⟩ => by rw [← huniq (m ^ 2) ⟨sq_pos_of_pos hm, by rwa [hset m hm]⟩, Real.sqrt_sq hm.le]⟩
/-- Unique rest mass `m > 0` when the spectral measure concentrates on `RegimeMassiveNeg`. -/
theorem pvm_massiveNeg_unique_mass (hirr : IsTopologicallyIrreducible U) (h1 : P.E RegimeMassiveNeg = 1) :
    ∃! m : ℝ, 0 < m ∧ P.E {p | minkNormSq p = m ^ 2 ∧ p 0 < 0} = 1 := by
  obtain ⟨c, ⟨hc, hc1⟩, huniq⟩ := pvm_concentrates_on_unique_level P hirr (S := RegimeMassiveNeg) (measurableSet_wignerRegime .pastMassive) (isSL2CInvariant_wignerRegime .pastMassive) h1 measurable_minkNormSq sl2Act_preserves_minkNormSq (fun _ hp => hp.1)
  have hset (m : ℝ) (hm : 0 < m) : RegimeMassiveNeg ∩ {p | minkNormSq p = m ^ 2} = {p | minkNormSq p = m ^ 2 ∧ p 0 < 0} := Set.ext fun p => ⟨fun ⟨⟨_, hp0⟩, hs⟩ => ⟨hs, hp0⟩, fun ⟨hs, hp0⟩ => ⟨⟨by rw [hs]; positivity, hp0⟩, hs⟩⟩
  exact ⟨Real.sqrt c, ⟨Real.sqrt_pos.mpr hc, by rw [← hset _ (Real.sqrt_pos.mpr hc), Real.sq_sqrt hc.le]; exact hc1⟩, fun m ⟨hm, hm1⟩ => by rw [← huniq (m ^ 2) ⟨sq_pos_of_pos hm, by rwa [hset m hm]⟩, Real.sqrt_sq hm.le]⟩
/-- Unique spacelike parameter `μ > 0` when the spectral measure concentrates on `RegimeTachyonic`. -/
theorem pvm_tachyonic_unique_mass (hirr : IsTopologicallyIrreducible U) (h1 : P.E RegimeTachyonic = 1) :
    ∃! μ : ℝ, 0 < μ ∧ P.E {p | minkNormSq p = -(μ ^ 2)} = 1 := by
  obtain ⟨c, ⟨hc, hc1⟩, huniq⟩ := pvm_concentrates_on_unique_level P hirr (S := RegimeTachyonic) (measurableSet_wignerRegime .tachyonic) (isSL2CInvariant_wignerRegime .tachyonic) h1 (f := fun p => -minkNormSq p) measurable_minkNormSq.neg (fun A p => by simp [sl2Act_preserves_minkNormSq]) (fun _ hp => neg_pos.mpr hp)
  have hset (μ : ℝ) (hμ : 0 < μ) : RegimeTachyonic ∩ {p | -minkNormSq p = μ ^ 2} = {p | minkNormSq p = -(μ ^ 2)} := Set.ext fun p => by simp only [RegimeTachyonic, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ => by linarith, fun h => ⟨by linarith [sq_pos_of_pos hμ], by linarith⟩⟩
  exact ⟨Real.sqrt c, ⟨Real.sqrt_pos.mpr hc, by rw [← hset _ (Real.sqrt_pos.mpr hc), Real.sq_sqrt hc.le]; exact hc1⟩, fun μ ⟨hμ, hμ1⟩ => by rw [← huniq (μ ^ 2) ⟨sq_pos_of_pos hμ, by rwa [hset μ hμ]⟩, Real.sqrt_sq hμ.le]⟩
/-- **Single-Orbit Concentration Theorem:** Every topologically irreducible unitary `PoincareCover`
representation equipped with a covariant momentum PVM concentrates on a **unique** `SL(2, ℂ)` orbit
`momentumOrbit p₀` with canonical representative `orbitRep p₀ = p₀`. -/
theorem pvm_concentrates_on_single_orbit (hirr : IsTopologicallyIrreducible U) :
    (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (∀ p₀ q₀ : Momentum, P.E (momentumOrbit p₀) = 1 → P.E (momentumOrbit q₀) ≠ 0 → momentumOrbit q₀ = momentumOrbit p₀) := by
  have : Nontrivial H := hirr.1
  have huniq_orb : ∀ p₀ q₀ : Momentum, P.E (momentumOrbit p₀) = 1 → P.E (momentumOrbit q₀) ≠ 0 → momentumOrbit q₀ = momentumOrbit p₀ := fun p₀ q₀ hp1 hqne => by
    by_contra hne; exact hqne (pvm_disjoint_zero P (measurableSet_momentumOrbit p₀) (measurableSet_momentumOrbit q₀)
      (Set.disjoint_left.mpr fun x hxp hxq => hne (momentumOrbit_eq_of_same_rep (((sl2Act_same_orbit_iff q₀ x).mp hxq).trans ((sl2Act_same_orbit_iff p₀ x).mp hxp).symm))) hp1)
  have hex : ∃ p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1 := by
    obtain ⟨t, ⟨ht1, _⟩, _⟩ := pvm_concentrates_on_unique_regime P hirr
    cases t with
    | futureMassive  => obtain ⟨m, ⟨hm, hm1⟩, _⟩ := pvm_massivePos_unique_mass P hirr ht1; exact ⟨massiveRep m, orbitRep_massiveRep_pos hm, by rwa [momentumOrbit_massiveRep_pos hm]⟩
    | pastMassive    => obtain ⟨m, ⟨hm, hm1⟩, _⟩ := pvm_massiveNeg_unique_mass P hirr ht1; exact ⟨massiveRep (-m), orbitRep_massiveRep_neg hm, by rwa [momentumOrbit_massiveRep_neg hm]⟩
    | futureMassless => exact ⟨masslessRep, orbitRep_masslessRep, by rwa [momentumOrbit_masslessRep]⟩
    | pastMassless   => exact ⟨-masslessRep, orbitRep_neg_masslessRep, by rwa [momentumOrbit_neg_masslessRep]⟩
    | tachyonic      => obtain ⟨μ, ⟨hμ, hμ1⟩, _⟩ := pvm_tachyonic_unique_mass P hirr ht1; exact ⟨tachyonicRep μ, orbitRep_tachyonicRep hμ, by rwa [momentumOrbit_tachyonicRep hμ]⟩
    | zero           => exact ⟨0, orbitRep_zero, by rwa [momentumOrbit_zero]⟩
  obtain ⟨p₀, hp₀_rep, hp₀_E1⟩ := hex
  refine ⟨⟨p₀, ⟨hp₀_rep, hp₀_E1⟩, fun q₀ ⟨hq₀_rep, hq₀_E1⟩ => ?_⟩, huniq_orb⟩
  have hmem : q₀ ∈ momentumOrbit p₀ := (huniq_orb p₀ q₀ hp₀_E1 (hq₀_E1 ▸ clm_one_ne_zero)) ▸ (⟨1, sl2Act_one q₀⟩ : q₀ ∈ momentumOrbit q₀)
  have hrep := (sl2Act_same_orbit_iff p₀ q₀).mp hmem; rw [hp₀_rep, hq₀_rep] at hrep; exact hrep.symm
end SingleOrbit

/-! ### Section 4: Concrete `L²` Non-Vacuity & Anti-Counterexample Verification -/

section L2IndicatorPVM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure (Fin 3 → ℝ)}
omit [InnerProductSpace ℂ E] in
private lemma memLp_indicator_lp {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) (ψ : Lp E 2 μ) : MemLp (t.indicator ψ) 2 μ :=
  ⟨(Lp.aestronglyMeasurable ψ).indicator ht, (eLpNorm_mono_ae (ae_of_all _ fun q => by by_cases hq : q ∈ t <;> simp [Set.indicator, hq])).trans_lt (Lp.eLpNorm_lt_top ψ)⟩
private def indMulCLM (μ : Measure (Fin 3 → ℝ)) (t : Set (Fin 3 → ℝ)) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  open Classical in if ht : MeasurableSet t then LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_indicator_lp ht ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext (by filter_upwards [(memLp_indicator_lp ht (ψ₁ + ψ₂)).coeFn_toLp, (memLp_indicator_lp ht ψ₁).coeFn_toLp, (memLp_indicator_lp ht ψ₂).coeFn_toLp, Lp.coeFn_add ψ₁ ψ₂, Lp.coeFn_add ((memLp_indicator_lp ht ψ₁).toLp _) ((memLp_indicator_lp ht ψ₂).toLp _)] with q h12 h1 h2 ha1 ha2; rw [h12, ha2, Pi.add_apply, h1, h2]; by_cases hq : q ∈ t <;> [exact (by simp only [Set.indicator_of_mem hq]; exact ha1); simp [Set.indicator_of_notMem hq]])
      map_smul' := fun c ψ => Lp.ext (by filter_upwards [(memLp_indicator_lp ht (c • ψ)).coeFn_toLp, (memLp_indicator_lp ht ψ).coeFn_toLp, Lp.coeFn_smul c ψ, Lp.coeFn_smul c ((memLp_indicator_lp ht ψ).toLp _)] with q h1 h2 hs1 hs2; rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2]; by_cases hq : q ∈ t <;> [exact (by simp only [Set.indicator_of_mem hq]; exact hs1); simp [Set.indicator_of_notMem hq]]) }
    1 (fun ψ => by rw [one_mul]; change ‖(memLp_indicator_lp ht ψ).toLp _‖ ≤ ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top ψ).ne (eLpNorm_mono_ae (ae_of_all _ fun q => by by_cases hq : q ∈ t <;> simp [Set.indicator, hq])))
  else 0
private lemma indMulCLM_coeFn {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) (ψ : Lp E 2 μ) :
    indMulCLM (E := E) μ t ψ =ᵐ[μ] t.indicator ψ := by simp only [indMulCLM, ht, ↓reduceDIte]; exact (memLp_indicator_lp ht ψ).coeFn_toLp
private lemma lp_norm_sq_eq_integral (ψ : Lp E 2 μ) : ‖ψ‖ ^ 2 = ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ψ ψ); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
private lemma indMulCLM_sUnion_hasSum (f : ℕ → Set (Fin 3 → ℝ)) (hm : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) (ψ : Lp E 2 μ) :
    HasSum (fun n => indMulCLM (E := E) μ (f n) ψ) (indMulCLM (E := E) μ (⋃ n, f n) ψ) := by
  classical
  have hcoe_sum (s : Finset ℕ) : (∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ : Lp E 2 μ) =ᵐ[μ] (⋃ n ∈ s, f n).indicator ψ := by
    induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with q hq; simpa using hq
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; filter_upwards [Lp.coeFn_add (indMulCLM (E := E) μ (f a) ψ) (∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ), indMulCLM_coeFn (hm a) ψ, ih] with q hadd hfa hs
      rw [hadd, Pi.add_apply, hfa, hs]; by_cases hqa : q ∈ f a
      · have hnot : q ∉ ⋃ n ∈ s, f n := by simp only [Set.mem_iUnion, not_exists]; intro n hn hqn; exact Set.disjoint_left.mp (hd (show a ≠ n from fun h => ha (h ▸ hn))) hqa hqn
        simp [Set.indicator, hqa, hnot]
      · by_cases hqs : q ∈ ⋃ n ∈ s, f n <;> simp [Set.indicator, hqa, hqs]
  have hnorm_sq (s : Finset ℕ) : ‖(∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ) - indMulCLM (E := E) μ (⋃ n, f n) ψ‖ ^ 2 = ∫ q, ((⋃ n, f n) \ ⋃ n ∈ s, f n).indicator (fun q => ‖ψ q‖ ^ 2) q ∂μ := by
    rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ) (indMulCLM (E := E) μ (⋃ n, f n) ψ), hcoe_sum s, indMulCLM_coeFn (MeasurableSet.iUnion hm) ψ] with q hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; by_cases hU : q ∈ ⋃ n, f n
    · by_cases hS : q ∈ ⋃ n ∈ s, f n <;> simp [Set.indicator, hU, hS]
    · have hS : q ∉ ⋃ n ∈ s, f n := fun h => hU (let ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion.mpr ⟨n, hn⟩); simp [Set.indicator, hU, hS]
  have hint_ψ : Integrable (fun q => ‖ψ q‖ ^ 2) μ := by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun N q => ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n).indicator (fun q => ‖ψ q‖ ^ 2) q
  have hFm (s : Finset ℕ) : MeasurableSet ((⋃ n, f n) \ ⋃ n ∈ s, f n) := (MeasurableSet.iUnion hm).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => hm n)
  have htend_F : Filter.Tendsto (fun N => ∫ q, F N q ∂μ) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ)) (fun q => ‖ψ q‖ ^ 2)
      (fun N => hint_ψ.aestronglyMeasurable.indicator (hFm (Finset.range N))) hint_ψ
      (fun N => ae_of_all _ fun q => by dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq, Real.norm_of_nonneg (sq_nonneg _)]); exact (by rw [Set.indicator_of_notMem hq, norm_zero]; exact sq_nonneg _)])
      (ae_of_all _ fun q => by
        by_cases hq : q ∈ ⋃ n, f n
        · obtain ⟨m, hm_q⟩ := Set.mem_iUnion.mp hq; exact tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN => Set.indicator_of_notMem (fun h => h.2 (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hm_q)) _
        · exact tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem (fun h => hq h.1) _).symm)
  change Filter.Tendsto (fun s : Finset ℕ => ∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ) Filter.atTop (nhds (indMulCLM (E := E) μ (⋃ n, f n) ψ))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_F) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨Finset.range N, fun s hs => ?_⟩; rw [dist_eq_norm]
  have hle : ‖(∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ) - indMulCLM (E := E) μ (⋃ n, f n) ψ‖ ^ 2 ≤ ∫ q, F N q ∂μ := by
    rw [hnorm_sq s]; have hsub : ((⋃ n, f n) \ ⋃ n ∈ s, f n) ⊆ ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) := Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left hs)
    exact integral_mono (hint_ψ.indicator (hFm s)) (hint_ψ.indicator (hFm _)) fun q => by
      dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ s, f n <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hsub hq)]; (rw [Set.indicator_of_notMem hq]; by_cases hq2 : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq2]; exact sq_nonneg _); rw [Set.indicator_of_notMem hq2]])]
  have hlt : ∫ q, F N q ∂μ < ε ^ 2 := by
    have hnn : 0 ≤ ∫ q, F N q ∂μ := integral_nonneg fun q => by dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq]; exact sq_nonneg _); exact (by rw [Set.indicator_of_notMem hq]; exact le_rfl)]
    have h1 := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  nlinarith [norm_nonneg ((∑ n ∈ s, indMulCLM (E := E) μ (f n) ψ) - indMulCLM (E := E) μ (⋃ n, f n) ψ)]
/-- Unified constructor for covariant momentum PVMs on `L²(ℝ³, μ; E)` (including `trans_spectral`). -/
private def l2ChartPVM [CompleteSpace E] {U : PoincareCover →* (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)}
    (chart : (Fin 3 → ℝ) → Momentum) (hchart : Measurable chart)
    (boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    (fiber : PoincareCover → (Fin 3 → ℝ) → (E →ₗ[ℂ] E))
    (hU_coe : ∀ g (ψ : Lp E 2 μ), U g ψ =ᵐ[μ] fun q => fiber g q (ψ (boost g.rot⁻¹ q)))
    (hU_trans : ∀ a (ψ : Lp E 2 μ), U (poincareTrans a) ψ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) • ψ q) : CovariantMomentumPVM U :=
  let base : MomentumPVM (Lp E 2 μ) :=
    { E := fun s => indMulCLM (E := E) μ (chart ⁻¹' s)
      idem := fun {s} hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulCLM_coeFn (hchart hs) (indMulCLM (E := E) μ (chart ⁻¹' s) ψ), indMulCLM_coeFn (hchart hs) ψ] with q h1 h2; change (indMulCLM (E := E) μ (chart ⁻¹' s) (indMulCLM (E := E) μ (chart ⁻¹' s) ψ)) q = (indMulCLM (E := E) μ (chart ⁻¹' s) ψ) q; rw [h1, h2]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq, h2])
      selfAdj := fun {s} hs => ((ContinuousLinearMap.eq_adjoint_iff (indMulCLM (E := E) μ (chart ⁻¹' s)) (indMulCLM (E := E) μ (chart ⁻¹' s))).mpr fun ψ φ => by rw [L2.inner_def, L2.inner_def]; exact integral_congr_ae (by filter_upwards [indMulCLM_coeFn (hchart hs) ψ, indMulCLM_coeFn (hchart hs) φ] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq])).symm
      univ := ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulCLM_coeFn MeasurableSet.univ ψ] with q hq; simpa [Set.indicator] using hq)
      empty := ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulCLM_coeFn MeasurableSet.empty ψ, Lp.coeFn_zero E 2 μ] with q hq h0; change (indMulCLM (E := E) μ ∅ ψ) q = (0 : Lp E 2 μ) q; rw [hq, h0]; simp)
      inter := fun {s t} hs ht => ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulCLM_coeFn ((hchart hs).inter (hchart ht)) ψ, indMulCLM_coeFn (hchart hs) (indMulCLM (E := E) μ (chart ⁻¹' t) ψ), indMulCLM_coeFn (hchart ht) ψ] with q h12 h1 h2; change (indMulCLM (E := E) μ (chart ⁻¹' s ∩ chart ⁻¹' t) ψ) q = (indMulCLM (E := E) μ (chart ⁻¹' s) (indMulCLM (E := E) μ (chart ⁻¹' t) ψ)) q; rw [h12, h1]; by_cases hq1 : q ∈ chart ⁻¹' s <;> by_cases hq2 : q ∈ chart ⁻¹' t <;> simp [Set.indicator, hq1, hq2, h2])
      sUnion_hasSum := fun f hm' hd ψ => by rw [Set.preimage_iUnion]; exact indMulCLM_sUnion_hasSum _ (fun j => hchart (hm' j)) (fun _ _ hij => (hd hij).preimage _) ψ }
  { toMomentumPVM := base
    comm_trans := fun {s} hs a => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := hchart hs; let t := chart ⁻¹' s; filter_upwards [indMulCLM_coeFn hts (U (poincareTrans a) ψ), hU_trans a ψ, hU_trans a (indMulCLM (E := E) μ t ψ), indMulCLM_coeFn hts ψ] with q h1 h2 h3 h4
      change (indMulCLM (E := E) μ t (U (poincareTrans a) ψ)) q = (U (poincareTrans a) (indMulCLM (E := E) μ t ψ)) q
      rw [h1, h3, h4]; by_cases hq : q ∈ t <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h2]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, smul_zero]])
    covariant := fun A {s} hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := hchart hs; have htAs := hchart (measurableSet_sl2Act_image A hs); let t := chart ⁻¹' s; let tA := chart ⁻¹' (sl2Act A '' s); let φ := indMulCLM (E := E) μ t (U (poincareRot A⁻¹) ψ)
      have hinv_id : U (poincareRot A) (U (poincareRot A⁻¹) ψ) = ψ := by
        have h1 : poincareRot A * poincareRot A⁻¹ = 1 := PoincareCover.ext (mul_inv_cancel A) (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ => L ψ) (by rw [← map_mul, h1, map_one] : U (poincareRot A) * U (poincareRot A⁻¹) = 1)
      filter_upwards [hU_coe (poincareRot A) φ, (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (indMulCLM_coeFn hts (U (poincareRot A⁻¹) ψ)), hU_coe (poincareRot A) (U (poincareRot A⁻¹) ψ), indMulCLM_coeFn htAs ψ, hchart_cov A] with q h1 h2 h3 h4 hcov_q
      change (U (poincareRot A) φ) q = (indMulCLM (E := E) μ tA ψ) q; rw [h1, h4]; simp only [Function.comp_apply] at h2
      have hbm : boost A⁻¹ q ∈ t ↔ q ∈ tA := by simp only [t, tA, Set.mem_preimage, hcov_q, sl2Act_image_eq_preimage]
      change fiber (poincareRot A) q (φ (boost A⁻¹ q)) = tA.indicator ψ q; rw [h2]; change fiber (poincareRot A) q (t.indicator (U (poincareRot A⁻¹) ψ) (boost A⁻¹ q)) = tA.indicator ψ q
      by_cases hq : q ∈ tA
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hbm.mpr hq)]; have h3' : fiber (poincareRot A) q ((U (poincareRot A⁻¹) ψ) (boost A⁻¹ q)) = (U (poincareRot A) (U (poincareRot A⁻¹) ψ)) q := h3.symm; rw [h3']; exact congr_arg (fun χ : Lp E 2 μ => χ q) hinv_id
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hbm.mp h)), map_zero])
    trans_spectral := fun a ψ => by
      let ψm : (Fin 3 → ℝ) → E := (Lp.aestronglyMeasurable ψ).mk ψ; have hψm_eq : ψ =ᵐ[μ] ψm := (Lp.aestronglyMeasurable ψ).ae_eq_mk
      let ρ : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖ψm q‖ ^ 2)
      have hρ_m : Measurable ρ := (((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      have hint_ψ : Integrable (fun q => ‖ψm q‖ ^ 2) μ := (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun q => ‖ψ q‖ ^ 2) μ).congr (hψm_eq.mono fun q hq => congr_arg (fun v : E => ‖v‖ ^ 2) hq)
      have hmeas_eq : base.spectralMeasure ψ = Measure.map chart (μ.withDensity ρ) := Measure.ext fun s hs => by
        rw [base.spectralMeasure_apply ψ hs, Measure.map_apply hchart hs, withDensity_apply _ (hchart hs), ← ofReal_integral_eq_lintegral_ofReal hint_ψ.integrableOn (ae_of_all _ fun _ => sq_nonneg _), ← integral_indicator (hchart hs)]
        congr 1; rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_; filter_upwards [indMulCLM_coeFn (hchart hs) ψ, hψm_eq] with q h1 h2; rw [h1]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq, h2]
      have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))
      rw [hmeas_eq, integral_map hchart.aemeasurable hcont_exp.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hρ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [hU_trans a ψ, hψm_eq] with q h1 h2; rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2, mul_comm]; norm_cast }
end L2IndicatorPVM

private lemma continuous_massShellChart_val' {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)
/-- Explicit covariant momentum PVM for the massive spin-`j` (`n = 2j`) `L²` Wigner representation. -/
def wignerMassiveL2PVM {m : ℝ} (hm : 0 < m) (n : ℕ) : CovariantMomentumPVM (wignerMassiveL2Rep hm n) :=
  l2ChartPVM (fun q => (massShellChart hm q).1) (continuous_massShellChart_val' hm).measurable (boostSpatial hm) (measurePreserving_boostSpatial hm)
    (fun A => ae_of_all _ fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]; rfl) (fun g q => (wignerFiberUnitary hm n g q).toLinearMap) (wignerMassiveL2Op_coeFn hm n)
    (fun a ψ => (wignerMassiveL2Op_coeFn hm n (poincareTrans a) ψ).mono fun q hq => by change (wignerMassiveL2Op hm n (poincareTrans a) ψ) q = _; rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one])
/-- The massive `L²` covariant PVM concentrates on `{p | p² = m², p₀ > 0}`. -/
theorem wignerMassiveL2PVM_orbit {m : ℝ} (hm : 0 < m) (n : ℕ) : (wignerMassiveL2PVM hm n).E (momentumOrbit (massiveRep m)) = 1 := by
  have hpre : (fun q => (massShellChart hm q).1) ⁻¹' (momentumOrbit (massiveRep m)) = Set.univ := Set.ext fun q => by simp only [Set.mem_preimage, Set.mem_univ, iff_true, momentumOrbit_massiveRep_pos hm, Set.mem_ofPred_eq]; exact (massShellChart hm q).2
  change indMulCLM (E := SpinHilb n) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' momentumOrbit (massiveRep m)) = 1; rw [hpre]; exact (wignerMassiveL2PVM hm n).univ
private def massiveSpinBasis0 (n : ℕ) : SpinHilb n := WithLp.toLp 2 (Pi.single 0 (1 : ℂ))
private lemma massiveWave_memLp {m : ℝ} (hm : 0 < m) (n : ℕ) : MemLp (fun q => ((gaussianWaveFn q).ofLp 0) • massiveSpinBasis0 n) 2 (lorentzInvMeasure m) := by
  have he₀ : ‖massiveSpinBasis0 n‖ = 1 := by
    have hsq : ‖massiveSpinBasis0 n‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin (n + 1)) (fun j _ hj => by simp [massiveSpinBasis0, hj]) (by simp)]; simp [massiveSpinBasis0]
    nlinarith [norm_nonneg (massiveSpinBasis0 n)]
  exact ⟨(((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable (gaussianWaveFn_memLp hm).aestronglyMeasurable).smul aestronglyMeasurable_const,
    by rw [eLpNorm_congr_norm_ae (g := gaussianWaveFn) (ae_of_all _ fun q => by rw [norm_smul, he₀, mul_one, gaussianWaveFn_norm]; simp only [gaussianWaveFn, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])]; exact (gaussianWaveFn_memLp hm).eLpNorm_lt_top⟩
/-- Topological irreducibility of `wignerMassiveL2Rep hm n`. -/
theorem wignerMassiveL2_isTopologicallyIrreducible {m : ℝ} (hm : 0 < m) (n : ℕ) : IsTopologicallyIrreducible (wignerMassiveL2Rep hm n) := by
  have hne : (massiveWave_memLp hm n).toLp _ ≠ 0 := fun h0 => gaussianWavepacket_ne_zero hm (Lp.ext (by
    filter_upwards [(gaussianWaveFn_memLp hm).coeFn_toLp, (massiveWave_memLp hm n).coeFn_toLp, Lp.coeFn_zero (SpinHilb n) 2 (lorentzInvMeasure m), Lp.coeFn_zero (SpinHilb 0) 2 (lorentzInvMeasure m)] with q h1 h2 h3 h4
    have hc : (gaussianWaveFn q).ofLp 0 = 0 := by simpa [massiveSpinBasis0] using congr_arg (fun v : SpinHilb n => v.ofLp 0) (by rw [← h2, h0, h3]; rfl : ((gaussianWaveFn q).ofLp 0) • massiveSpinBasis0 n = 0)
    change (gaussianWavepacket hm) q = (0 : WignerMassiveL2 m 0) q; unfold gaussianWavepacket; rw [h1, h4]; ext i; fin_cases i; exact hc))
  exact ⟨⟨⟨(massiveWave_memLp hm n).toLp _, 0, hne⟩⟩, fun K hK hinv => by have : IsClosed (K : Set (WignerMassiveL2 m n)) := hK; exact wignerMassiveL2_irreducible hm n K hinv⟩
/-- **Anti-Counterexample Theorem:** No covariant momentum PVM for a massive `L²` Wigner
representation can concentrate on `{0}` (ruling out the trivial Dirac-at-zero PVM). -/
theorem diracZero_not_covariantMomentumPVM_massive {m : ℝ} (hm : 0 < m) (n : ℕ)
    (P : CovariantMomentumPVM (wignerMassiveL2Rep hm n)) : P.E {0} ≠ 1 := fun h0 => by
  let a : Momentum := ![0, 1, 0, 0]; let ψ := (massiveWave_memLp hm n).toLp _
  have htriv := trans_trivial_of_concentrated_at_zero P h0 a ψ
  have hae : ∀ᵐ q ∂(lorentzInvMeasure m), Complex.exp (I * (-(q 0 : ℂ))) = 1 := by
    filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans a) ψ, (massiveWave_memLp hm n).coeFn_toLp] with q h1 h2
    have hEq := congr_arg (fun v : SpinHilb n => v.ofLp 0) ((congr_arg (fun χ : WignerMassiveL2 m n => χ q) htriv).symm.trans h1)
    simp only [wignerFiberUnitary, poincareTrans, inv_one, boostSpatial_one, id_eq, wignerRotSU2_one, map_one, LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hEq
    have hq2 : (ψ q).ofLp 0 = (Real.exp (-(∑ i : Fin 3, q i ^ 2)) : ℂ) := by dsimp only [ψ]; rw [h2]; simp [massiveSpinBasis0, gaussianWaveFn]
    have hdot : minkDot a (massShellChart hm q).1 = -(q 0) := by unfold minkDot; simp [a, show (massShellChart hm q).1 1 = q 0 from massShellChart_succ hm q 0]
    change (ψ q).ofLp 0 = Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) * (ψ q).ofLp 0 at hEq
    rw [hq2, hdot, Complex.ofReal_neg] at hEq
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hEq.symm.trans (one_mul _).symm)
  have hvol : ∀ᵐ q ∂(volume : Measure (Fin 3 → ℝ)), Complex.exp (I * (-(q 0 : ℂ))) = 1 :=
    ((ae_withDensity_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mp hae).mono fun q hq => hq (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  have hne : (Metric.ball (![Real.pi / 2, 0, 0] : Fin 3 → ℝ) (Real.pi / 4) ∩ {q | Complex.exp (I * (-(q 0 : ℂ))) = 1}).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    exact (Metric.measure_ball_pos (volume : Measure (Fin 3 → ℝ)) _ (by linarith [Real.pi_pos])).ne' (measure_mono_null (fun q hq hEq => Set.notMem_empty q (hem ▸ ⟨hq, hEq⟩)) (ae_iff.mp hvol))
  obtain ⟨q, hqB, hqE⟩ := hne
  have hdist : |q 0 - Real.pi / 2| < Real.pi / 4 := by rw [← Real.dist_eq]; exact (dist_pi_lt_iff (by linarith [Real.pi_pos])).mp (Metric.mem_ball.mp hqB) 0
  have hsin : 0 < Real.sin (q 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hdist).1, Real.pi_pos]) (by linarith [(abs_lt.mp hdist).2, Real.pi_pos])
  have him := congr_arg Complex.im hqE; rw [← Complex.ofReal_neg, mul_comm I, Complex.exp_ofReal_mul_I_im] at him; simp at him; linarith
/-- Explicit covariant momentum PVM for the massless helicity-`(k/2)` `L²` Wigner representation. -/
def wignerMasslessL2PVM (k : ℤ) : CovariantMomentumPVM (wignerMasslessL2Rep k) :=
  l2ChartPVM lightConeVec continuous_lightConeVec.measurable boostSpatialNull measurePreserving_boostSpatialNull
    (fun A => (ae_iff.mpr (by simp) : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0).mono fun q hq0 => by simpa [lightConeChart, sl2ActLightCone] using congr_arg Subtype.val (lightConeChart_boostSpatialNull A⁻¹ hq0))
    (fun g q => LinearMap.mulLeft ℂ (wignerMasslessMultiplier k g q)) (wignerMasslessL2Op_coeFn k)
    (fun a ψ => by filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans a) ψ, (ae_iff.mpr (by simp) : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0)] with q hq hq0; change (wignerMasslessL2Op k (poincareTrans a) ψ) q = _; rw [hq]; simp [wignerMasslessMultiplier, poincareTrans, hq0, wignerPhaseCircle_one, lightConeChart])
/-- The massless `L²` covariant PVM concentrates on `{p | p² = 0, p₀ > 0}`. -/
theorem wignerMasslessL2PVM_orbit (k : ℤ) : (wignerMasslessL2PVM k).E (momentumOrbit masslessRep) = 1 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    have hts := continuous_lightConeVec.measurable (measurableSet_momentumOrbit masslessRep)
    filter_upwards [indMulCLM_coeFn hts ψ, (ae_iff.mpr (by simp) : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0)] with q h1 hq0
    change (indMulCLM (E := ℂ) lorentzNullMeasure (lightConeVec ⁻¹' momentumOrbit masslessRep) ψ) q = ψ q
    rw [h1]; simp [Set.indicator_of_mem (show q ∈ lightConeVec ⁻¹' momentumOrbit masslessRep by rw [Set.mem_preimage, momentumOrbit_masslessRep]; exact (lightConeChart q hq0).2)])
/-- Topological irreducibility of `wignerMasslessL2Rep k`. -/
theorem wignerMasslessL2_isTopologicallyIrreducible (k : ℤ) : IsTopologicallyIrreducible (wignerMasslessL2Rep k) :=
  ⟨⟨⟨nullWavepacket, 0, nullWavepacket_ne_zero⟩⟩, fun K hK hinv => by have : IsClosed (K : Set WignerMasslessL2) := hK; exact wignerMasslessL2_irreducible k K hinv⟩

/-! ### Section 5: Master Theorem -/

/-- **Master Theorem for Covariant Momentum Spectral Measures & Single-Orbit Concentration.** -/
theorem wigner_translation_spectral_measure_master {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (P : CovariantMomentumPVM U),
      IsTopologicallyIrreducible U → ∀ s : Set Momentum, MeasurableSet s → IsSL2CInvariant s → P.E s = 0 ∨ P.E s = 1) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (P : CovariantMomentumPVM U),
      IsTopologicallyIrreducible U → ∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧ ∀ t', t' ≠ t → P.E (wignerRegime t') = 0) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (P : CovariantMomentumPVM U),
      IsTopologicallyIrreducible U → ∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (IsTopologicallyIrreducible (wignerMassiveL2Rep hm n) ∧ (wignerMassiveL2PVM hm n).E (momentumOrbit (massiveRep m)) = 1 ∧
      ∀ P : CovariantMomentumPVM (wignerMassiveL2Rep hm n), P.E {0} ≠ 1) ∧
    (IsTopologicallyIrreducible (wignerMasslessL2Rep k) ∧ (wignerMasslessL2PVM k).E (momentumOrbit masslessRep) = 1) :=
  ⟨fun _ P hirr _ hs hinv => pvm_zero_or_one_of_invariant P hirr hs hinv,
   fun _ P hirr => pvm_concentrates_on_unique_regime P hirr,
   fun _ P hirr => (pvm_concentrates_on_single_orbit P hirr).1,
   ⟨wignerMassiveL2_isTopologicallyIrreducible hm n, wignerMassiveL2PVM_orbit hm n, diracZero_not_covariantMomentumPVM_massive hm n⟩,
   ⟨wignerMasslessL2_isTopologicallyIrreducible k, wignerMasslessL2PVM_orbit k⟩⟩

end
end EverythingIsALie.Spacetime.Wigner