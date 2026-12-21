/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Lagrangian-to-Observables Compiler for Arbitrary Generations, Texture Masks, and Seesaw Rank

Compiles structural symmetry inputs into output-side `paramsOn`, `predictionsOn`, and `volume = 0`
theorems on top of `Parameter.lean` and `ParameterBridge.lean`: arbitrary-`N_g` symmetric Majorana
texture masks, `U(1)_F`/flavon charge-to-mask generators, arbitrary-`(N_g, n_R)` low-rank Type-I
seesaw bounds, and a concrete `N_g = 3` phase-invariant observable witness.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
noncomputable section

private lemma finrank_real_complex : Module.finrank ℝ ℂ = 2 := by
  rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]; simp [Module.finrank_prod]
private lemma exp_neg_arg_mul_eq_norm (z : ℂ) : Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
  rw [show Complex.I * ((-z.arg : ℝ) : ℂ) = -(z.arg * Complex.I) by push_cast; ring]
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]; rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
private lemma card_diag_eq (α : Type*) [Fintype α] [DecidableEq α] : (Finset.univ.filter fun p : α × α => p.1 = p.2).card = Fintype.card α :=
  (Finset.card_bij (fun (a : α) _ => (a, a)) (fun _ _ => by simp) (fun _ _ _ _ h => (Prod.mk.inj h).1)
    (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm
private lemma two_mul_card_strictLT (α : Type*) [Fintype α] [LinearOrder α] :
    2 * (Finset.univ.filter fun p : α × α => p.1 < p.2).card + Fintype.card α = Fintype.card α * Fintype.card α := by
  set hi := Finset.univ.filter fun p : α × α => p.1 < p.2; set lo := Finset.univ.filter fun p : α × α => p.2 < p.1
  set dg := Finset.univ.filter fun p : α × α => p.1 = p.2
  have hlo : lo.card = hi.card := Finset.card_bij (fun p _ => p.swap) (fun _ hp => by simpa [lo, hi] using hp)
    (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ⟨p.swap, by simpa [lo, hi] using hp, Prod.swap_swap p⟩)
  have hun : (hi ∪ lo) ∪ dg = Finset.univ := by
    ext ⟨a, b⟩; simp only [hi, lo, dg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)
  have hd1 : Disjoint hi lo := Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (hi ∪ lo) dg := Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> exact lt_irrefl _ ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
  have htot := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hlo, card_diag_eq, Finset.card_univ, Fintype.card_prod] at htot; omega

/-! ## 1. Arbitrary-`N_g` Symmetric Majorana Mass-Matrix & Texture-Mask Compiler -/

def upperTri (N_g : ℕ) : Finset (Fin N_g × Fin N_g) := Finset.univ.filter fun p => p.1 ≤ p.2
theorem two_mul_card_upperTri (N_g : ℕ) : 2 * (upperTri N_g).card = N_g * (N_g + 1) := by
  set hi := Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 < p.2; set dg := Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 = p.2
  have hU : upperTri N_g = hi ∪ dg := by ext p; simp [upperTri, hi, dg, le_iff_lt_or_eq]
  have hd : Disjoint hi dg := Finset.disjoint_left.mpr fun _ h1 h2 => lt_irrefl _ ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
  have hlt := two_mul_card_strictLT (Fin N_g); rw [Fintype.card_fin] at hlt
  rw [hU, Finset.card_union_of_disjoint hd, card_diag_eq, Fintype.card_fin]; nlinarith
def IsSymmMask {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : Prop := ∀ i j, mask i j = mask j i
def zeroEntries {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : Finset (Fin N_g × Fin N_g) := (upperTri N_g).filter fun p => mask p.1 p.2 = true
def allowedEntries {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : Finset (Fin N_g × Fin N_g) := (upperTri N_g).filter fun p => mask p.1 p.2 = false
def zeroCount {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : ℕ := (zeroEntries mask).card
def AllowedMajorana (N_g : ℕ) (mask : Fin N_g → Fin N_g → Bool) : Set (Matrix (Fin N_g) (Fin N_g) ℂ) := {M | M.transpose = M ∧ ∀ i j, mask i j = true → M i j = 0}
def rephase {N_g : ℕ} (φ : Fin N_g → ℝ) (M : Matrix (Fin N_g) (Fin N_g) ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ := Matrix.of fun i j => Complex.exp (Complex.I * ((φ i + φ j : ℝ) : ℂ)) * M i j
theorem rephase_mem_allowedMajorana {N_g : ℕ} {mask : Fin N_g → Fin N_g → Bool} (φ : Fin N_g → ℝ) {M : Matrix (Fin N_g) (Fin N_g) ℂ} (hM : M ∈ AllowedMajorana N_g mask) :
    rephase φ M ∈ AllowedMajorana N_g mask :=
  ⟨by ext i j; have hsym : M j i = M i j := congrFun (congrFun hM.1 i) j; simp [rephase, hsym, add_comm], fun i j hij => by simp [rephase, hM.2 i j hij]⟩
def IsPhaseInvariant {N_g m : ℕ} (Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs m) : Prop := ∀ φ M, Φ (rephase φ M) = Φ M
def IsPhaseInvariantSet {N_g : ℕ} (Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)) : Prop := ∀ φ M, M ∈ Ω → rephase φ M ∈ Ω
def phaseIncidence {N_g : ℕ} (P : Finset (Fin N_g × Fin N_g)) : (Fin N_g → ℝ) →ₗ[ℝ] (P → ℝ) :=
  { toFun := fun φ e => φ e.1.1 + φ e.1.2, map_add' := fun _ _ => by funext e; simp [add_add_add_comm], map_smul' := fun _ _ => by funext e; simp [mul_add] }
def IsPhaseFixing {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) (P : Finset (Fin N_g × Fin N_g)) : Prop := P ⊆ allowedEntries mask ∧ Function.Surjective (phaseIncidence P)
def majoranaParamBound (N_g : ℕ) (mask : Fin N_g → Fin N_g → Bool) (p : ℕ) : ℕ := N_g * (N_g + 1) - p - 2 * zeroCount mask

/-- **Exact Phase-Quotient Factorization:** Every matrix in `AllowedMajorana N_g mask` rephases
into a continuous `ℝ`-linear chart of dimension `N_g*(N_g+1) - P.card - 2*zeroCount mask`. -/
theorem allowedMajorana_phase_quotient_factor {N_g : ℕ} {mask : Fin N_g → Fin N_g → Bool}
    (_hSymm : IsSymmMask mask) {P : Finset (Fin N_g × Fin N_g)} (hFix : IsPhaseFixing mask P) :
    ∃ g : (Fin (majoranaParamBound N_g mask P.card) → ℝ) →L[ℝ] Matrix (Fin N_g) (Fin N_g) ℂ,
      ∀ M ∈ AllowedMajorana N_g mask, ∃ φ v, rephase φ M = g v := by
  set hi : Finset (Fin N_g × Fin N_g) := Finset.univ.filter fun p => p.1 < p.2; set Z := zeroEntries mask
  let L : Matrix (Fin N_g) (Fin N_g) ℂ →ₗ[ℝ] ((hi → ℂ) × ((Z → ℂ) × (P → ℝ))) :=
    { toFun := fun M => (fun q => M q.1.1 q.1.2 - M q.1.2 q.1.1, (fun q => M q.1.1 q.1.2, fun q => (M q.1.1 q.1.2).im))
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp; ring) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp))
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp [Complex.real_smul]; ring) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)) }
  have hLsurj : Function.Surjective L := fun ⟨u, v, w⟩ => by
    let up (i j : Fin N_g) : ℂ := if hZ : (i, j) ∈ Z then v ⟨(i, j), hZ⟩ else if hP : (i, j) ∈ P then (w ⟨(i, j), hP⟩ : ℂ) * Complex.I else 0
    refine ⟨Matrix.of fun i j => if hlt : j < i then up j i - u ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩ else up i j,
      Prod.ext (funext fun q => by have hlt := (Finset.mem_filter.mp q.2).2; simp [L, hlt, lt_asymm hlt])
        (Prod.ext (funext fun q => by simp [L, up, not_lt.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2]) (funext fun q => ?_))⟩
    have hA := hFix.1 q.2
    have hNotZ : q.1 ∉ Z := fun hZ => by have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hZ).2; simp [h1] at h2
    simp [L, up, not_lt.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2, hNotZ]
  have hDim : Module.finrank ℝ (Fin (majoranaParamBound N_g mask P.card) → ℝ) = Module.finrank ℝ (LinearMap.ker L) := by
    have hRN := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top] at hRN
    have hMat : Module.finrank ℝ (Matrix (Fin N_g) (Fin N_g) ℂ) = 2 * (N_g * N_g) := by
      change Module.finrank ℝ (Fin N_g → Fin N_g → ℂ) = _
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_real_complex]; ring
    have hT : Module.finrank ℝ ((hi → ℂ) × ((Z → ℂ) × (P → ℝ))) = 2 * hi.card + 2 * zeroCount mask + P.card := by
      simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul, Module.finrank_self, finrank_real_complex]; change hi.card * 2 + (zeroCount mask * 2 + P.card * 1) = _; ring
    have hlt : 2 * hi.card + N_g = N_g * N_g := by simpa [hi, Fintype.card_fin] using two_mul_card_strictLT (Fin N_g)
    have hPcard : P.card ≤ (upperTri N_g).card - zeroCount mask := by
      have h1 : (allowedEntries mask).card + zeroCount mask = (upperTri N_g).card := by
        unfold allowedEntries zeroCount zeroEntries
        simpa only [Bool.not_eq_false] using Finset.card_filter_add_card_filter_not (s := upperTri N_g) (p := fun p => mask p.1 p.2 = false)
      have := Finset.card_le_card hFix.1; omega
    have hU := two_mul_card_upperTri N_g; have hN : N_g * (N_g + 1) = N_g * N_g + N_g := by ring
    simp only [Module.finrank_fin_fun]; unfold majoranaParamBound; omega
  let eK : (Fin (majoranaParamBound N_g mask P.card) → ℝ) ≃ₗ[ℝ] LinearMap.ker L := LinearEquiv.ofFinrankEq _ _ hDim
  refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.ker L).subtype.comp eK.toLinearMap), fun M hM => ?_⟩
  obtain ⟨φ, hφ⟩ := hFix.2 (fun e : P => -Complex.arg (M e.1.1 e.1.2)); set M' := rephase φ M; have hM' := rephase_mem_allowedMajorana φ hM
  have hKer : M' ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    refine Prod.ext (funext fun q => by have hs : M' q.1.1 q.1.2 = M' q.1.2 q.1.1 := congrFun (congrFun hM'.1 q.1.2) q.1.1; simp [L, hs])
      (Prod.ext (funext fun q => by have hz : M' q.1.1 q.1.2 = 0 := hM'.2 _ _ (Finset.mem_filter.mp q.2).2; simp [L, hz])
        (funext fun q => by
          have hφq : φ q.1.1 + φ q.1.2 = -Complex.arg (M q.1.1 q.1.2) := congrFun hφ q
          have hval : M' q.1.1 q.1.2 = (‖M q.1.1 q.1.2‖ : ℂ) := by simp only [M', rephase, Matrix.of_apply, hφq]; exact exp_neg_arg_mul_eq_norm _
          simp [L, hval]))
  exact ⟨φ, eK.symm ⟨M', hKer⟩, by change M' = ((eK (eK.symm ⟨M', hKer⟩)) : Matrix (Fin N_g) (Fin N_g) ℂ); rw [LinearEquiv.apply_symm_apply]⟩

/-- **General Texture-Mask Output-Side Parameter Bound (`texture_mask_paramsOn_le`).** -/
theorem texture_mask_paramsOn_le {N_g m : ℕ} {mask : Fin N_g → Fin N_g → Bool} (hSymm : IsSymmMask mask)
    {P : Finset (Fin N_g × Fin N_g)} (hFix : IsPhaseFixing mask P) {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs m}
    (hInv : IsPhaseInvariant Φ) {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hD : D ⊆ AllowedMajorana N_g mask) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ majoranaParamBound N_g mask P.card := by
  obtain ⟨g, hg⟩ := allowedMajorana_phase_quotient_factor hSymm hFix
  refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => g ⁻¹' Ω, fun _ => Φ ∘ g,
    fun _ => hDiff.comp g.differentiableOn (mapsTo_preimage g Ω), ?_⟩
  rintro _ ⟨M, hMD, rfl⟩; obtain ⟨φ, v, hv⟩ := hg M (hD hMD)
  exact mem_iUnion.2 ⟨(), v, by show g v ∈ Ω; rw [← hv]; exact hΩInv φ M (hDΩ hMD), by simp only [Function.comp_apply, ← hv, hInv φ M]⟩

theorem texture_mask_predictionsOn_ge {N_g m : ℕ} {mask : Fin N_g → Fin N_g → Bool} (hSymm : IsSymmMask mask) {P : Finset (Fin N_g × Fin N_g)} (hFix : IsPhaseFixing mask P)
    {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs m} (hInv : IsPhaseInvariant Φ) {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hD : D ⊆ AllowedMajorana N_g mask) (hDΩ : D ⊆ Ω) : m - majoranaParamBound N_g mask P.card ≤ predictionsOn Φ D := by
  have := texture_mask_paramsOn_le hSymm hFix hInv hΩInv hDiff hD hDΩ; unfold predictionsOn; omega
theorem texture_mask_volume_zero {N_g m : ℕ} {mask : Fin N_g → Fin N_g → Bool} (hSymm : IsSymmMask mask) {P : Finset (Fin N_g × Fin N_g)} (hFix : IsPhaseFixing mask P)
    {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs m} (hInv : IsPhaseInvariant Φ) {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hD : D ⊆ AllowedMajorana N_g mask) (hDΩ : D ⊆ Ω) (hlt : majoranaParamBound N_g mask P.card < m) : volume (Φ '' D) = 0 :=
  volume_image_eq_zero_of_predictionsOn_pos (by have := texture_mask_predictionsOn_ge hSymm hFix hInv hΩInv hDiff hD hDΩ; omega)

/-! ### Automatic `N_g = 3` Texture-Mask Instantiations -/

private def mask6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 3 → Fin 3 → Bool
  | 0, 0 => b0 | 0, 1 => b1 | 0, 2 => b2 | 1, 0 => b1 | 1, 1 => b3 | 1, 2 => b4 | 2, 0 => b2 | 2, 1 => b4 | 2, 2 => b5

private def goodTriples3 : List (Finset (Fin 3 × Fin 3)) :=
  [{(0, 0), (1, 1), (2, 2)}, {(0, 1), (0, 2), (1, 2)}, {(0, 2), (0, 0), (1, 1)}, {(1, 2), (1, 1), (0, 0)},
   {(0, 1), (0, 0), (2, 2)}, {(1, 2), (2, 2), (0, 0)}, {(0, 1), (1, 1), (2, 2)}, {(0, 2), (2, 2), (1, 1)}]

private lemma goodTriples3_surj : ∀ P ∈ goodTriples3, Function.Surjective (phaseIncidence P) ∧ P.card = 3 := by
  have h2 : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ e : Fin 3 × Fin 3, e = (i, j) ∨ e = (j, i) →
      Function.Surjective (phaseIncidence ({e, (j, j), (k, k)} : Finset (Fin 3 × Fin 3))) := fun i j k hij hik hjk e he b => by
    let be := b ⟨e, by simp⟩; let bjj := b ⟨(j, j), by simp⟩; let bkk := b ⟨(k, k), by simp⟩
    refine ⟨fun t => if t = j then bjj / 2 else if t = k then bkk / 2 else be - bjj / 2, funext fun ⟨x, hx⟩ => ?_⟩
    rcases (by simpa using hx : x = e ∨ x = (j, j) ∨ x = (k, k)) with rfl | rfl | rfl
    · rcases he with rfl | rfl <;> simp [phaseIncidence, hij, hik, be, bjj]
    · simp [phaseIncidence, bjj]
    · simp [phaseIncidence, hjk.symm, bkk]
  intro P hP; simp only [goodTriples3, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun b => ⟨fun i => b ⟨(i, i), by fin_cases i <;> decide⟩ / 2, funext fun ⟨e, he⟩ => by
      rcases (by simpa using he : e = (0, 0) ∨ e = (1, 1) ∨ e = (2, 2)) with rfl | rfl | rfl <;> simp [phaseIncidence]⟩, by decide⟩
  · refine ⟨fun b => ?_, by decide⟩
    let b01 := b ⟨(0, 1), by decide⟩; let b02 := b ⟨(0, 2), by decide⟩; let b12 := b ⟨(1, 2), by decide⟩
    refine ⟨![(b01 + b02 - b12) / 2, (b01 + b12 - b02) / 2, (b02 + b12 - b01) / 2], funext fun ⟨e, he⟩ => by
      rcases (by simpa using he : e = (0, 1) ∨ e = (0, 2) ∨ e = (1, 2)) with rfl | rfl | rfl <;> simp [phaseIncidence, b01, b02, b12] <;> ring⟩
  · exact ⟨h2 2 0 1 (by decide) (by decide) (by decide) (0, 2) (Or.inr rfl), by decide⟩
  · exact ⟨h2 2 1 0 (by decide) (by decide) (by decide) (1, 2) (Or.inr rfl), by decide⟩
  · exact ⟨h2 1 0 2 (by decide) (by decide) (by decide) (0, 1) (Or.inr rfl), by decide⟩
  · exact ⟨h2 1 2 0 (by decide) (by decide) (by decide) (1, 2) (Or.inl rfl), by decide⟩
  · exact ⟨h2 0 1 2 (by decide) (by decide) (by decide) (0, 1) (Or.inl rfl), by decide⟩
  · exact ⟨h2 0 2 1 (by decide) (by decide) (by decide) (0, 2) (Or.inl rfl), by decide⟩
private theorem exists_goodTriple_of_mask6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    zeroCount (mask6 b0 b1 b2 b3 b4 b5) ≤ 2 → ∃ P ∈ goodTriples3, P ⊆ allowedEntries (mask6 b0 b1 b2 b3 b4 b5) := by decide
theorem exists_phaseFixing_fin3_of_zeroCount_le_two (mask : Fin 3 → Fin 3 → Bool) (hz : zeroCount mask ≤ 2) :
    ∃ P : Finset (Fin 3 × Fin 3), IsPhaseFixing mask P ∧ P.card = 3 := by
  let m' := mask6 (mask 0 0) (mask 0 1) (mask 0 2) (mask 1 1) (mask 1 2) (mask 2 2)
  have hEqU : ∀ p ∈ upperTri 3, mask p.1 p.2 = m' p.1 p.2 := fun ⟨i, j⟩ hp => by
    have hle : i ≤ j := (Finset.mem_filter.mp hp).2; fin_cases i <;> fin_cases j <;> simp_all [m', mask6]
  have hZ : zeroEntries mask = zeroEntries m' := Finset.filter_congr fun p hp => by rw [hEqU p hp]
  have hA : allowedEntries mask = allowedEntries m' := Finset.filter_congr fun p hp => by rw [hEqU p hp]
  obtain ⟨P, hPg, hPsub⟩ := exists_goodTriple_of_mask6 _ _ _ _ _ _ (by unfold zeroCount at *; rwa [← hZ])
  have ⟨hSurj, hCard⟩ := goodTriples3_surj P hPg; exact ⟨P, ⟨hA ▸ hPsub, hSurj⟩, hCard⟩

/-- **Automatic `N_g = 3` Texture-Mask Theorem (`fin3_texture_mask_automatic`).** -/
theorem fin3_texture_mask_automatic {Φ : Matrix (Fin 3) (Fin 3) ℂ → Obs 9}
    (hInv : IsPhaseInvariant Φ) {Ω : Set (Matrix (Fin 3) (Fin 3) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) :
    (∀ mask, IsSymmMask mask → zeroCount mask = 0 → ∀ D, D ⊆ AllowedMajorana 3 mask → D ⊆ Ω → paramsOn Φ D ≤ 9) ∧
    (∀ mask, IsSymmMask mask → zeroCount mask = 1 → ∀ D, D ⊆ AllowedMajorana 3 mask → D ⊆ Ω → paramsOn Φ D ≤ 7 ∧ 2 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (∀ mask, IsSymmMask mask → zeroCount mask = 2 → ∀ D, D ⊆ AllowedMajorana 3 mask → D ⊆ Ω → paramsOn Φ D ≤ 5 ∧ 4 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (∀ mask P, IsSymmMask mask → zeroCount mask = 3 → IsPhaseFixing mask P → P.card = 3 →
      ∀ D, D ⊆ AllowedMajorana 3 mask → D ⊆ Ω → paramsOn Φ D ≤ 3 ∧ 6 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) := by
  have hLe2 : ∀ mask, IsSymmMask mask → zeroCount mask ≤ 2 → ∀ D, D ⊆ AllowedMajorana 3 mask → D ⊆ Ω → paramsOn Φ D ≤ 9 - 2 * zeroCount mask := by
    intro mask hS hz D hD hDΩ; obtain ⟨P, hP, hPc⟩ := exists_phaseFixing_fin3_of_zeroCount_le_two mask hz
    have hp := texture_mask_paramsOn_le hS hP hInv hΩInv hDiff hD hDΩ; unfold majoranaParamBound at hp; omega
  refine ⟨fun mask hS hz D hD hDΩ => by have := hLe2 mask hS (by omega) D hD hDΩ; omega,
    fun mask hS hz D hD hDΩ => by have := hLe2 mask hS (by omega) D hD hDΩ; exact ⟨by omega, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩,
    fun mask hS hz D hD hDΩ => by have := hLe2 mask hS (by omega) D hD hDΩ; exact ⟨by omega, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩,
    fun mask P hS hz hP hPc D hD hDΩ => by
      have hp := texture_mask_paramsOn_le hS hP hInv hΩInv hDiff hD hDΩ; simp only [majoranaParamBound, hPc, hz] at hp
      exact ⟨hp, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩⟩

/-! ## 2. Gauge-Charge → Texture-Mask Automatic Generator (`u1FlavorMask`, `u1FlavonMask`) -/

def u1FlavorMask {N_g : ℕ} (qL : Fin N_g → ℤ) (qH : ℤ) (i j : Fin N_g) : Bool := decide (qL i + qL j + 2 * qH ≠ 0)
theorem u1FlavorMask_symm {N_g : ℕ} (qL : Fin N_g → ℤ) (qH : ℤ) : IsSymmMask (u1FlavorMask qL qH) := fun _ _ => by simp [u1FlavorMask, add_comm]
def u1FlavonMask {N_g : ℕ} (qL : Fin N_g → ℤ) (qH qPhi : ℤ) (i j : Fin N_g) : Bool :=
  decide (qL i + qL j + 2 * qH ≠ 0 ∧ qL i + qL j + 2 * qH ≠ qPhi ∧ qL i + qL j + 2 * qH ≠ -qPhi)
theorem u1FlavonMask_symm {N_g : ℕ} (qL : Fin N_g → ℤ) (qH qPhi : ℤ) : IsSymmMask (u1FlavonMask qL qH qPhi) := fun _ _ => by simp [u1FlavonMask, add_comm]

theorem u1Flavor_charge_prediction_bound {N_g m : ℕ} (qL : Fin N_g → ℤ) (qH : ℤ) {P : Finset (Fin N_g × Fin N_g)}
    (hFix : IsPhaseFixing (u1FlavorMask qL qH) P) {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs m} (hInv : IsPhaseInvariant Φ)
    {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hD : D ⊆ AllowedMajorana N_g (u1FlavorMask qL qH)) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ majoranaParamBound N_g (u1FlavorMask qL qH) P.card ∧
    m - majoranaParamBound N_g (u1FlavorMask qL qH) P.card ≤ predictionsOn Φ D ∧
    (majoranaParamBound N_g (u1FlavorMask qL qH) P.card < m → volume (Φ '' D) = 0) :=
  ⟨texture_mask_paramsOn_le (u1FlavorMask_symm qL qH) hFix hInv hΩInv hDiff hD hDΩ,
   texture_mask_predictionsOn_ge (u1FlavorMask_symm qL qH) hFix hInv hΩInv hDiff hD hDΩ,
   texture_mask_volume_zero (u1FlavorMask_symm qL qH) hFix hInv hΩInv hDiff hD hDΩ⟩

theorem u1_charge_concrete_compilations {Φ : Matrix (Fin 3) (Fin 3) ℂ → Obs 9}
    (hInv : IsPhaseInvariant Φ) {Ω : Set (Matrix (Fin 3) (Fin 3) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) :
    (zeroCount (u1FlavorMask ![1, 1, 1] 0) = 6 ∧ ∀ D, D ⊆ AllowedMajorana 3 (u1FlavorMask ![1, 1, 1] 0) → D ⊆ Ω → paramsOn Φ D = 0 ∧ predictionsOn Φ D = 9 ∧ volume (Φ '' D) = 0) ∧
    (zeroCount (u1FlavorMask ![0, 1, -1] 0) = 4 ∧ ∀ D, D ⊆ AllowedMajorana 3 (u1FlavorMask ![0, 1, -1] 0) → D ⊆ Ω → paramsOn Φ D ≤ 2 ∧ 7 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (zeroCount (u1FlavonMask ![2, 0, 0] 0 2) = 1 ∧ ∀ D, D ⊆ AllowedMajorana 3 (u1FlavonMask ![2, 0, 0] 0 2) → D ⊆ Ω → paramsOn Φ D ≤ 7 ∧ 2 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (zeroCount (u1FlavonMask ![3, 1, -1] 0 2) = 2 ∧ u1FlavonMask ![3, 1, -1] 0 2 0 0 = true ∧ u1FlavonMask ![3, 1, -1] 0 2 0 1 = true ∧
      ∀ D, D ⊆ AllowedMajorana 3 (u1FlavonMask ![3, 1, -1] 0 2) → D ⊆ Ω → paramsOn Φ D ≤ 5 ∧ 4 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (zeroCount (u1FlavonMask ![0, 1, -1] 0 1) = 2 ∧ u1FlavonMask ![0, 1, -1] 0 1 1 1 = true ∧ u1FlavonMask ![0, 1, -1] 0 1 2 2 = true ∧
      ∀ D, D ⊆ AllowedMajorana 3 (u1FlavonMask ![0, 1, -1] 0 1) → D ⊆ Ω → paramsOn Φ D ≤ 5 ∧ 4 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) := by
  have hAuto := fin3_texture_mask_automatic hInv hΩInv hDiff
  refine ⟨⟨by decide, fun D hD hDΩ => ?_⟩, ⟨by decide, fun D hD hDΩ => ?_⟩, ⟨by decide, hAuto.2.1 _ (u1FlavonMask_symm _ _ _) (by decide)⟩,
    ⟨by decide, by decide, by decide, hAuto.2.2.1 _ (u1FlavonMask_symm _ _ _) (by decide)⟩,
    ⟨by decide, by decide, by decide, hAuto.2.2.1 _ (u1FlavonMask_symm _ _ _) (by decide)⟩⟩
  · have hFix0 : IsPhaseFixing (u1FlavorMask ![1, 1, 1] 0) ∅ := ⟨Finset.empty_subset _, fun _ => ⟨0, funext fun e => False.elim (Finset.notMem_empty _ e.2)⟩⟩
    have hB := u1Flavor_charge_prediction_bound ![1, 1, 1] 0 hFix0 hInv hΩInv hDiff hD hDΩ
    have hz : zeroCount (u1FlavorMask ![1, 1, 1] 0) = 6 := by decide
    simp only [majoranaParamBound, Finset.card_empty, hz] at hB
    exact ⟨Nat.eq_zero_of_le_zero hB.1, by unfold predictionsOn; omega, hB.2.2 (by decide)⟩
  · have hFix2 : IsPhaseFixing (u1FlavorMask ![0, 1, -1] 0) {(0, 0), (1, 2)} :=
      ⟨by decide, fun b => ⟨![b ⟨(0, 0), by decide⟩ / 2, b ⟨(1, 2), by decide⟩, 0], funext fun ⟨e, he⟩ => by
        rcases (by simpa using he : e = (0, 0) ∨ e = (1, 2)) with rfl | rfl <;> simp [phaseIncidence]⟩⟩
    have hB := u1Flavor_charge_prediction_bound ![0, 1, -1] 0 hFix2 hInv hΩInv hDiff hD hDΩ
    have hz : zeroCount (u1FlavorMask ![0, 1, -1] 0) = 4 := by decide
    have hc : ({(0, 0), (1, 2)} : Finset (Fin 3 × Fin 3)).card = 2 := by decide
    simp only [majoranaParamBound, hc, hz] at hB; exact ⟨hB.1, hB.2.1, hB.2.2 (by decide)⟩

/-! ## 3. Arbitrary-`(N_g, n_R)` Low-Rank Type-I Seesaw Compiler -/

def seesawMass {N_g n_R : ℕ} (Y : Matrix (Fin n_R) (Fin N_g) ℂ) (M_R : Matrix (Fin n_R) (Fin n_R) ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ := Y.transpose * M_R⁻¹ * Y
theorem seesawMass_transpose {N_g n_R : ℕ} (Y : Matrix (Fin n_R) (Fin N_g) ℂ) {M_R : Matrix (Fin n_R) (Fin n_R) ℂ} (hSym : M_R.transpose = M_R) :
    (seesawMass Y M_R).transpose = seesawMass Y M_R := by simp only [seesawMass, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hSym, Matrix.mul_assoc]
theorem seesawMass_rank_le {N_g n_R : ℕ} (Y : Matrix (Fin n_R) (Fin N_g) ℂ) (M_R : Matrix (Fin n_R) (Fin n_R) ℂ) : (seesawMass Y M_R).rank ≤ n_R :=
  ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans ((Matrix.rank_le_card_width Y.transpose).trans_eq (Fintype.card_fin n_R))
theorem seesawMass_det_eq_zero {N_g n_R : ℕ} (hlt : n_R < N_g) (Y : Matrix (Fin n_R) (Fin N_g) ℂ) (M_R : Matrix (Fin n_R) (Fin n_R) ℂ) : (seesawMass Y M_R).det = 0 := by
  by_contra hne
  have h1 : (seesawMass Y M_R * (seesawMass Y M_R)⁻¹).rank = N_g := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne), Matrix.rank_one, Fintype.card_fin]
  have h2 := Matrix.rank_mul_le_left (seesawMass Y M_R) (seesawMass Y M_R)⁻¹; have h3 := seesawMass_rank_le Y M_R; omega
theorem seesawMass_nullity_ge {N_g n_R : ℕ} (Y : Matrix (Fin n_R) (Fin N_g) ℂ) (M_R : Matrix (Fin n_R) (Fin n_R) ℂ) :
    N_g - n_R ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (seesawMass Y M_R))) := by
  have hRN := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (seesawMass Y M_R))
  have hRk : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (seesawMass Y M_R))) ≤ n_R := seesawMass_rank_le Y M_R
  simp only [Module.finrank_fin_fun] at hRN; omega
def SymmRankLe (N_g n_R : ℕ) : Set (Matrix (Fin N_g) (Fin N_g) ℂ) := {M | M.transpose = M ∧ M.rank ≤ n_R}
theorem seesawMass_mem_symmRankLe {N_g n_R : ℕ} (Y : Matrix (Fin n_R) (Fin N_g) ℂ) {M_R : Matrix (Fin n_R) (Fin n_R) ℂ} (hSym : M_R.transpose = M_R) :
    seesawMass Y M_R ∈ SymmRankLe N_g n_R := ⟨seesawMass_transpose Y hSym, seesawMass_rank_le Y M_R⟩
def seesawParamBound (N_g n_R : ℕ) : ℕ := 2 * n_R * N_g - n_R * (n_R - 1) - N_g

/-- **Symmetric Principal-Minor Schur Decomposition:** Any complex symmetric `M` of rank `r` has
an invertible `r × r` principal minor `A = M_{I, I}` and satisfies `M = Rᵀ A⁻¹ R` (`R = M_{I, ·}`). -/
theorem symm_principal_minor_schur {N_g : ℕ} {M : Matrix (Fin N_g) (Fin N_g) ℂ} (hSym : M.transpose = M) :
    ∃ I : Finset (Fin N_g), I.card = M.rank ∧ (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val).det ≠ 0 ∧
      M = (M.submatrix (Subtype.val : I → Fin N_g) id).transpose *
            (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val)⁻¹ * (M.submatrix (Subtype.val : I → Fin N_g) id) := by
  let col : Fin N_g → (Fin N_g → ℂ) := fun j i => M i j
  have hSymE : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hSym i) j
  have hspan : Submodule.span ℂ (Set.range col) = LinearMap.range (Matrix.mulVecLin M) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, funext fun i => by simp [col, Matrix.mulVec_single]⟩
    · rintro _ ⟨x, rfl⟩; rw [show M.mulVecLin x = ∑ j, x j • col j from funext fun i => by simp [col, Matrix.mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hsSub, hspS, hlinS⟩ := exists_linearIndependent ℂ (Set.range col)
  have hsFin : s.Finite := (Set.finite_range col).subset hsSub; choose idx hidx using fun x : s => hsSub x.2
  let I : Finset (Fin N_g) := hsFin.toFinset.attach.image fun x => idx ⟨x.1, hsFin.mem_toFinset.mp x.2⟩
  have hcolI : ∀ j ∈ I, col j ∈ s := fun j hj => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj; rw [hidx]; exact hsFin.mem_toFinset.mp x.2
  have hInjI : Function.Injective (fun j : I => col j.1) := fun j₁ j₂ hEq => by
    dsimp only at hEq; obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp j₁.2; obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp j₂.2
    have h1 : col j₁.1 = x₁.1 := by rw [← hx₁, hidx]
    have h2 : col j₂.1 = x₂.1 := by rw [← hx₂, hidx]
    exact Subtype.ext (by rw [← hx₁, ← hx₂, show x₁ = x₂ from Subtype.ext (by rw [← h1, ← h2, hEq])])
  have hlinI : LinearIndependent ℂ (fun j : I => col j.1) := hlinS.comp (fun j : I => ⟨col j.1, hcolI j.1 j.2⟩) (fun _ _ h => hInjI (congrArg Subtype.val h))
  have hspanI : Submodule.span ℂ (Set.range fun j : I => col j.1) = LinearMap.range (Matrix.mulVecLin M) := by
    rw [← hspan, ← hspS]; congr 1; ext v; constructor
    · rintro ⟨j, rfl⟩; exact hcolI j.1 j.2
    · intro hv; let x : hsFin.toFinset := ⟨v, hsFin.mem_toFinset.mpr hv⟩
      exact ⟨⟨idx ⟨x.1, hsFin.mem_toFinset.mp x.2⟩, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩⟩, hidx _⟩
  have hcard : I.card = M.rank := by have hfr := finrank_span_eq_card hlinI; rw [hspanI, Fintype.card_coe] at hfr; exact hfr.symm
  have hColCoeff : ∀ k : Fin N_g, ∃ α : I → ℂ, ∀ j : Fin N_g, M j k = ∑ i : I, M j i.1 * α i := fun k => by
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (by rw [hspanI, ← hspan]; exact Submodule.subset_span ⟨k, rfl⟩)
    exact ⟨fun i => f i, fun j => by have hj := congrFun (by simpa [Finsupp.sum_fintype] using hf) j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hj; simpa [mul_comm] using hj.symm⟩
  set A := M.submatrix (Subtype.val : I → Fin N_g) Subtype.val; set R := M.submatrix (Subtype.val : I → Fin N_g) id
  have hDet : A.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hEq; set v := v₁ - v₂; have hv0 : A *ᵥ v = 0 := by simp [v, Matrix.mulVec_sub, hEq]
    let vext : Fin N_g → ℂ := fun j => if h : j ∈ I then v ⟨j, h⟩ else 0
    have hSumExt : ∀ k : Fin N_g, (M *ᵥ vext) k = ∑ j : I, M k j.1 * v j := fun k => by
      simp only [Matrix.mulVec, dotProduct, vext]
      rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj => by simp [hj]), ← Finset.sum_attach I]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hMvAll : ∀ k : Fin N_g, (M *ᵥ vext) k = 0 := fun k => by
      obtain ⟨α, hα⟩ := hColCoeff k
      have hrow : ∀ j, M k j = ∑ i : I, α i * M i.1 j := fun j => by rw [hSymE j k, hα j]; exact Finset.sum_congr rfl fun i _ => by rw [hSymE i.1 j, mul_comm]
      calc (M *ᵥ vext) k = ∑ j, M k j * vext j := rfl
        _ = ∑ j, (∑ i : I, α i * M i.1 j) * vext j := Finset.sum_congr rfl fun j _ => by rw [hrow j]
        _ = ∑ i : I, α i * (M *ᵥ vext) i.1 := by simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [(hSumExt i.1).trans (congrFun hv0 i)]; simp
    have hComb : ∑ j : I, v j • col j.1 = 0 := funext fun k => by
      have hk := (hSumExt k).symm.trans (hMvAll k); simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]; simpa [mul_comm] using hk
    exact funext fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlinI v hComb j)
  choose α hα using hColCoeff; let X : Matrix I (Fin N_g) ℂ := Matrix.of fun i k => α k i
  have hM_RX : M = R.transpose * X := by
    ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.submatrix_apply, id_eq, X, Matrix.of_apply]
    rw [hα k j]; exact Finset.sum_congr rfl fun i _ => by rw [hSymE i.1 j]
  have hR_AX : R = A * X := by
    ext i k; have h := congrFun (congrFun hM_RX i.1) k; simp only [Matrix.mul_apply, Matrix.transpose_apply, R, A, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [h]; exact Finset.sum_congr rfl fun j _ => by rw [hSymE j.1 i.1]
  have hX : X = A⁻¹ * R := by rw [hR_AX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mul]
  exact ⟨I, hcard, hDet, by rw [Matrix.mul_assoc, ← hX, ← hM_RX]⟩

private lemma differentiable_det_pi {α : Type*} [Fintype α] [DecidableEq α] : Differentiable ℝ (fun A : α → α → ℂ => (Matrix.of A).det) := by
  rw [show (fun A : α → α → ℂ => (Matrix.of A).det) = fun A => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, A (σ i) i from
    funext fun A => by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).fun_mul ?_
  refine Finset.univ.induction_on (by simp [differentiable_const]) fun i _ his ih => by
    simp only [Finset.prod_insert his]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℂ) i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => α → ℂ) (σ i))).differentiable).fun_mul ih
private lemma differentiable_adjugate_pi {α : Type*} [Fintype α] [DecidableEq α] (i j : α) :
    Differentiable ℝ (fun A : α → α → ℂ => (Matrix.of A).adjugate i j) := by
  rw [show (fun A : α → α → ℂ => (Matrix.of A).adjugate i j) = (fun B : α → α → ℂ => (Matrix.of B).det) ∘
        (fun A : α → α → ℂ => fun a b => if a = j then (Pi.single i (1 : ℂ) : α → ℂ) b else A a b) from funext fun A => by
    rw [Function.comp_apply, Matrix.adjugate_apply]; congr 1; ext a b
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self]
    · simp [ha]]
  refine differentiable_det_pi.comp (differentiable_pi.mpr fun a => differentiable_pi.mpr fun b => by
    by_cases ha : a = j <;> [simp [ha, differentiable_const]; (simp only [ha, ↓reduceIte]; exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℂ) b).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => α → ℂ) a)).differentiable)])
private lemma seesaw_arith {N_g k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N_g) :
    k * (k - 1) ≤ 2 * k * N_g ∧ N_g ≤ 2 * k * N_g - k * (k - 1) ∧ 2 * k * N_g - k * (k - 1) - N_g ≤ N_g ^ 2 ∧
      N_g ^ 2 - (2 * k * N_g - k * (k - 1) - N_g) = (N_g - k) ^ 2 + (N_g - k) := by
  have h0 : k * (k - 1) ≤ k * N_g := Nat.mul_le_mul_left _ (by omega); have h0' : 2 * k * N_g = k * N_g + k * N_g := by ring
  have h1 : k * (k - 1) ≤ 2 * k * N_g := by omega
  have h2 : N_g ≤ 2 * k * N_g - k * (k - 1) := by have : N_g ≤ k * N_g := Nat.le_mul_of_pos_left N_g (by omega); omega
  have h3 : 2 * k * N_g - k * (k - 1) - N_g ≤ N_g ^ 2 := by zify [hk1, hkN, h1, h2]; nlinarith
  exact ⟨h1, h2, h3, by zify [hk1, hkN, h1, h2, h3]; nlinarith⟩
private lemma diag_schur_cancel {N_g : ℕ} {I : Finset (Fin N_g)} (Dφ : Matrix (Fin N_g) (Fin N_g) ℂ) (DφI : Matrix I I ℂ)
    (R : Matrix I (Fin N_g) ℂ) (A : Matrix I I ℂ) (hDφ : Dφ.transpose = Dφ) (hDφI : DφI.transpose = DφI)
    (hL : DφI * DφI⁻¹ = 1) (hR : DφI⁻¹ * DφI = 1) :
    (DφI * R * Dφ).transpose * (DφI⁻¹ * A⁻¹ * DφI⁻¹) * (DφI * R * Dφ) = Dφ * (R.transpose * A⁻¹ * R) * Dφ := by
  simp only [Matrix.transpose_mul, hDφ, hDφI, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc DφI DφI⁻¹, hL, Matrix.one_mul, ← Matrix.mul_assoc DφI⁻¹ DφI, hR, Matrix.one_mul]

private lemma seesaw_chart_paramDim_le {N_g n_R : ℕ} (hle : n_R ≤ N_g)
    {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs (N_g ^ 2)} (hInv : IsPhaseInvariant Φ)
    {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (I : Finset (Fin N_g)) (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n_R) :
    paramDim (Φ '' {M : Matrix (Fin N_g) (Fin N_g) ℂ | M ∈ Ω ∧ M.transpose = M ∧
      (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val).det ≠ 0 ∧
      M = (M.submatrix (Subtype.val : I → Fin N_g) id).transpose *
            (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val)⁻¹ * (M.submatrix (Subtype.val : I → Fin N_g) id)}) ≤
      seesawParamBound N_g n_R := by
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega); let i0 : I := ⟨hIne.choose, hIne.choose_spec⟩
  set r := I.card; set offI : Finset (I × I) := Finset.univ.filter fun p => p.1.1 < p.2.1
  set realB : Finset (Fin N_g) := Finset.univ.filter fun k => k ∉ I
  have hOffCard : 2 * offI.card + r = r * r := by have h := two_mul_card_strictLT I; rwa [Fintype.card_coe] at h
  have hRealB : realB.card + r = N_g := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N_g))) (p := fun k => k ∉ I)
    have h2 : (Finset.univ.filter fun k : Fin N_g => ¬ k ∉ I) = I := by ext k; simp
    rwa [h2, Finset.card_univ, Fintype.card_fin] at h1
  let L : (I → Fin N_g → ℂ) →ₗ[ℝ] ((offI → ℂ) × ((I → ℝ) × (realB → ℝ))) :=
    { toFun := fun R => (fun q => R q.1.1 q.1.2.1 - R q.1.2 q.1.1.1, (fun i => (R i i.1).im, fun k => (R i0 k.1).im))
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp; ring) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp))
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp [Complex.real_smul]; ring) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)) }
  have hLsurj : Function.Surjective L := fun ⟨u, v, w⟩ => by
    refine ⟨fun i k => if hk : k ∈ I then let j : I := ⟨k, hk⟩
        if hEq : i = j then (v i : ℂ) * Complex.I else if hlt : i.1 < j.1 then u ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩ else 0
      else if hc : i = i0 then (w ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ : ℂ) * Complex.I else 0,
      Prod.ext (funext fun q => ?_) (Prod.ext (funext fun _ => by simp [L]) (funext fun k => by simp [L, (Finset.mem_filter.mp k.2).2]))⟩
    have hlt : q.1.1.1 < q.1.2.1 := (Finset.mem_filter.mp q.2).2; have hne : q.1.1 ≠ q.1.2 := fun h => lt_irrefl _ (h ▸ hlt)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, q.1.1.2, q.1.2.2, ↓reduceDIte, hne, hne.symm, hlt, lt_asymm hlt, sub_zero]
  have hKerDim : Module.finrank ℝ (LinearMap.ker L) ≤ seesawParamBound N_g n_R := by
    have hRN := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top] at hRN
    have hE : Module.finrank ℝ (I → Fin N_g → ℂ) = 2 * r * N_g := by
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, finrank_real_complex]; ring
    have hT : Module.finrank ℝ ((offI → ℂ) × ((I → ℝ) × (realB → ℝ))) = 2 * offI.card + r + realB.card := by
      simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, Module.finrank_self, finrank_real_complex]; ring
    have hrr : r * (r - 1) + r = r * r := by cases r with | zero => simp | succ k => simp [Nat.mul_succ]
    have hBound : Module.finrank ℝ (LinearMap.ker L) = 2 * r * N_g - r * (r - 1) - N_g := by omega
    have ha1 := seesaw_arith hI1 (hIn.trans hle); have ha2 := seesaw_arith (hI1.trans hIn) hle
    rw [hBound]; unfold seesawParamBound; zify [hI1, hI1.trans hIn, ha1.1, ha1.2.1, ha2.1, ha2.2.1]; nlinarith
  let d := Module.finrank ℝ (LinearMap.ker L)
  let eK : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker L := (Module.finBasis ℝ (LinearMap.ker L)).equivFun.symm
  let RCLM : (Fin d → ℝ) →L[ℝ] (I → Fin N_g → ℂ) := LinearMap.toContinuousLinearMap ((LinearMap.ker L).subtype.comp eK.toLinearMap)
  let ACLM : (Fin d → ℝ) →L[ℝ] (I → I → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun v i j => RCLM v i j.1, map_add' := fun _ _ => by funext i j; simp, map_smul' := fun _ _ => by funext i j; simp [Complex.real_smul] }
  let schur : (Fin d → ℝ) → Matrix (Fin N_g) (Fin N_g) ℂ := fun v => (Matrix.of (RCLM v)).transpose * (Matrix.of (ACLM v))⁻¹ * Matrix.of (RCLM v)
  let domS : Set (Fin d → ℝ) := {v | (Matrix.of (ACLM v)).det ≠ 0 ∧ schur v ∈ Ω}
  have hSchurDiff : DifferentiableOn ℝ schur domS := fun v hv => by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b => ?_)
    have hR : ∀ i k, DifferentiableAt ℝ (fun u => RCLM u i k) v := fun i k =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N_g => ℂ) k).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Fin N_g → ℂ) i).comp RCLM)).differentiableAt
    have hDetA : DifferentiableAt ℝ (fun u => (Matrix.of (ACLM u)).det) v := differentiable_det_pi.differentiableAt.comp v ACLM.differentiableAt
    have hAinvE : ∀ i j, DifferentiableAt ℝ (fun u => (Matrix.of (ACLM u))⁻¹ i j) v := fun i j => by
      rw [show (fun u => (Matrix.of (ACLM u))⁻¹ i j) = fun u => ((Matrix.of (ACLM u)).det)⁻¹ * (Matrix.of (ACLM u)).adjugate i j from
        funext fun u => by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
      exact (hDetA.inv hv.1).mul ((differentiable_adjugate_pi i j).differentiableAt.comp v ACLM.differentiableAt)
    rw [show (fun u => schur u a b) = fun u => ∑ j : I, (∑ i : I, RCLM u i a * (Matrix.of (ACLM u))⁻¹ i j) * RCLM u j b from
      funext fun u => by simp [schur, Matrix.mul_apply, Matrix.transpose_apply]]
    exact DifferentiableAt.fun_sum fun j _ => (DifferentiableAt.fun_sum fun i _ => (hR i a).mul (hAinvE i j)).mul (hR j b)
  refine paramDim_le_of_sweptBy (SweptBy.mono_dim (r := d)
    ⟨Unit, inferInstance, fun _ => domS, fun _ => Φ ∘ schur, fun _ => hDiff.comp hSchurDiff fun _ hv => hv.2, ?_⟩ hKerDim)
  rintro _ ⟨M, ⟨hMΩ, hSymM, hDetM, hSchurM⟩, rfl⟩
  let φ : Fin N_g → ℝ := fun k => if k ∈ I then -(Complex.arg (M k k)) / 2 else -Complex.arg (M i0.1 k) - (-(Complex.arg (M i0.1 i0.1)) / 2)
  set M' := rephase φ M; let R' : I → Fin N_g → ℂ := fun i k => M' i.1 k
  have hR'ker : R' ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]; refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
    · have hs : M q.1.2.1 q.1.1.1 = M q.1.1.1 q.1.2.1 := congrFun (congrFun hSymM q.1.1.1) q.1.2.1
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, R', M', rephase, Matrix.of_apply, hs, add_comm (φ q.1.2.1), sub_self]; rfl
    · have hφi : φ i.1 + φ i.1 = -Complex.arg (M i.1 i.1) := by simp [φ, i.2]
      have hval : M' i.1 i.1 = (‖M i.1 i.1‖ : ℂ) := by simp only [M', rephase, Matrix.of_apply, hφi]; exact exp_neg_arg_mul_eq_norm _
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, R', hval, Complex.ofReal_im]; rfl
    · have hφk : φ i0.1 + φ k.1 = -Complex.arg (M i0.1 k.1) := by simp [φ, (Finset.mem_filter.mp k.2).2, i0.2]
      have hval : M' i0.1 k.1 = (‖M i0.1 k.1‖ : ℂ) := by simp only [M', rephase, Matrix.of_apply, hφk]; exact exp_neg_arg_mul_eq_norm _
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, R', hval, Complex.ofReal_im]; rfl
  set v : Fin d → ℝ := eK.symm ⟨R', hR'ker⟩
  have hR'v : RCLM v = R' := by change ((eK (eK.symm ⟨R', hR'ker⟩)) : I → Fin N_g → ℂ) = R'; rw [LinearEquiv.apply_symm_apply]
  let Dφ : Matrix (Fin N_g) (Fin N_g) ℂ := Matrix.diagonal fun k => Complex.exp (Complex.I * ((φ k : ℝ) : ℂ))
  let DφI : Matrix I I ℂ := Matrix.diagonal fun i => Complex.exp (Complex.I * ((φ i.1 : ℝ) : ℂ))
  have hM'diag : M' = Dφ * M * Dφ := by ext i j; simp [M', rephase, Dφ]; rw [mul_add, Complex.exp_add]; ring
  have hR'diag : Matrix.of (RCLM v) = DφI * (M.submatrix (Subtype.val : I → Fin N_g) id) * Dφ := by
    rw [hR'v]; ext i j; simp [R', M', rephase, DφI, Dφ]; rw [mul_add, Complex.exp_add]; ring
  have hA'eq : Matrix.of (ACLM v) = DφI * (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val) * DφI := by
    ext i j; simpa [ACLM, DφI, Dφ, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hR'diag i) j.1
  have hDetDφI : DφI.det ≠ 0 := by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  have hDetA' : (Matrix.of (ACLM v)).det ≠ 0 := by rw [hA'eq, Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hDetDφI hDetM) hDetDφI
  have hSchurEq : schur v = M' := by
    have hAinv : (Matrix.of (ACLM v))⁻¹ = DφI⁻¹ * (M.submatrix (Subtype.val : I → Fin N_g) Subtype.val)⁻¹ * DφI⁻¹ := by
      rw [hA'eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    dsimp only [schur]; rw [hR'diag, hAinv, diag_schur_cancel Dφ DφI _ _ (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)
      (Matrix.mul_nonsing_inv DφI (isUnit_iff_ne_zero.mpr hDetDφI)) (Matrix.nonsing_inv_mul DφI (isUnit_iff_ne_zero.mpr hDetDφI)), ← hSchurM, ← hM'diag]
  exact mem_iUnion.2 ⟨(), v, ⟨hDetA', hSchurEq ▸ hΩInv φ M hMΩ⟩, by simp only [Function.comp_apply, hSchurEq, M', hInv φ M]⟩

/-- **Arbitrary-`(N_g, n_R)` Low-Rank Seesaw Output-Side Theorem (`seesaw_rank_deficit_paramsOn`).** -/
theorem seesaw_rank_deficit_paramsOn {N_g n_R : ℕ} (hle : n_R ≤ N_g)
    {Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs (N_g ^ 2)} (hInv : IsPhaseInvariant Φ)
    {Ω : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hΩInv : IsPhaseInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (Matrix (Fin N_g) (Fin N_g) ℂ)} (hD : D ⊆ SymmRankLe N_g n_R) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ seesawParamBound N_g n_R ∧ (N_g - n_R) ^ 2 ≤ predictionsOn Φ D ∧
    (1 ≤ n_R → (N_g - n_R) ^ 2 + (N_g - n_R) ≤ predictionsOn Φ D) ∧ (n_R < N_g → volume (Φ '' D) = 0) := by
  let ChartIdx := Option {I : Finset (Fin N_g) // 1 ≤ I.card ∧ I.card ≤ n_R}
  let piece : ChartIdx → Set (Matrix (Fin N_g) (Fin N_g) ℂ) := fun idx => match idx with
    | none => {M | M = 0}
    | some I => {M | M ∈ Ω ∧ M.transpose = M ∧ (M.submatrix (Subtype.val : I.1 → Fin N_g) Subtype.val).det ≠ 0 ∧
        M = (M.submatrix (Subtype.val : I.1 → Fin N_g) id).transpose *
              (M.submatrix (Subtype.val : I.1 → Fin N_g) Subtype.val)⁻¹ * (M.submatrix (Subtype.val : I.1 → Fin N_g) id)}
  have hPiece : ∀ idx : ChartIdx, paramDim (Φ '' piece idx) ≤ seesawParamBound N_g n_R := fun idx => by
    cases idx with
    | none => exact paramDim_le_of_sweptBy (SweptBy.mono_dim (r := 0)
        ⟨Unit, inferInstance, fun _ => univ, fun _ _ => Φ 0, fun _ => differentiableOn_const _,
          by rintro _ ⟨_, rfl, rfl⟩; exact mem_iUnion.2 ⟨(), 0, mem_univ _, rfl⟩⟩ (Nat.zero_le _))
    | some I => exact seesaw_chart_paramDim_le hle hInv hΩInv hDiff I.1 I.2.1 I.2.2
  have hUnion : Φ '' D ⊆ ⋃ idx : ChartIdx, Φ '' piece idx := by
    rintro _ ⟨M, hMD, rfl⟩
    by_cases h0 : M.rank = 0
    · exact mem_iUnion.2 ⟨none, M, by
        have hbot : LinearMap.range (Matrix.mulVecLin M) = ⊥ := Submodule.finrank_eq_zero.mp h0
        ext i j; have h1 : Matrix.mulVecLin M (Pi.single j 1) ∈ (⊥ : Submodule ℂ (Fin N_g → ℂ)) := hbot ▸ ⟨Pi.single j 1, rfl⟩
        simpa [Matrix.mulVec_single] using congrFun ((Submodule.mem_bot ℂ).mp h1) i, rfl⟩
    · obtain ⟨I, hCard, hDet, hSchur⟩ := symm_principal_minor_schur (hD hMD).1
      exact mem_iUnion.2 ⟨some ⟨I, by omega, hCard.trans_le (hD hMD).2⟩, M, ⟨hDΩ hMD, (hD hMD).1, hDet, hSchur⟩, rfl⟩
  have hPar : paramsOn Φ D ≤ seesawParamBound N_g n_R := (paramDim_mono hUnion).trans (paramDim_iUnion_le _ hPiece)
  have hPred1 : 1 ≤ n_R → (N_g - n_R) ^ 2 + (N_g - n_R) ≤ predictionsOn Φ D := fun hn1 => by
    have hEq := (seesaw_arith hn1 hle).2.2.2; unfold predictionsOn seesawParamBound at *; omega
  have hPred0 : (N_g - n_R) ^ 2 ≤ predictionsOn Φ D := by
    by_cases hn1 : 1 ≤ n_R
    · have := hPred1 hn1; omega
    · have hn0 : n_R = 0 := (by omega); subst hn0; simp only [seesawParamBound, Nat.sub_zero] at hPar ⊢; unfold predictionsOn; omega
  exact ⟨hPar, hPred0, hPred1, fun hlt => volume_image_eq_zero_of_predictionsOn_pos (by have := pow_pos (Nat.sub_pos_of_lt hlt) 2; omega)⟩
/-! ## 4. Non-Vacuous `N_g = 3` Observable Witness and Master Compiler Theorem -/
def majoranaInvObs9 (M : Matrix (Fin 3) (Fin 3) ℂ) : Obs 9 :=
  ![Complex.normSq (M 0 0), Complex.normSq (M 0 1), Complex.normSq (M 0 2), Complex.normSq (M 1 1), Complex.normSq (M 1 2), Complex.normSq (M 2 2),
    (M 0 0 * star (M 0 2) * star (M 0 2) * M 2 2).im, (M 1 1 * star (M 1 2) * star (M 1 2) * M 2 2).im, (M 0 1 * star (M 0 2) * star (M 1 2) * M 2 2).im]
theorem majoranaInvObs9_phaseInvariant : IsPhaseInvariant majoranaInvObs9 := by
  intro φ M
  have hConj : ∀ x : ℝ, star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) :=
    fun x => by change (starRingEnd ℂ) _ = _; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hNS : ∀ i j, Complex.normSq (rephase φ M i j) = Complex.normSq (M i j) := fun i j => by
    simp only [rephase, Matrix.of_apply, map_mul]
    rw [Complex.normSq_eq_norm_sq, show Complex.I * ((φ i + φ j : ℝ) : ℂ) = ((φ i + φ j : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]; simp
  have hQ : ∀ a b c d : Fin 3, rephase φ M a b * star (rephase φ M a c) * star (rephase φ M b d) * rephase φ M c d =
      M a b * star (M a c) * star (M b d) * M c d := fun a b c d => by
    simp only [rephase, Matrix.of_apply, star_mul', hConj]
    have hE : Complex.exp (Complex.I * ((φ a + φ b : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(φ a + φ c) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(φ b + φ d) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((φ c + φ d : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    linear_combination (M a b * star (M a c) * star (M b d) * M c d) * hE
  funext k; fin_cases k <;> simp only [majoranaInvObs9, hNS, hQ 0 0 2 2, hQ 1 1 2 2, hQ 0 1 2 2]
theorem majoranaInvObs9_differentiable : Differentiable ℝ majoranaInvObs9 := by
  have hE : ∀ i j : Fin 3, Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) := fun i j =>
    (LinearMap.toContinuousLinearMap { toFun := fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).differentiable
  have hNS : ∀ i j : Fin 3, Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℂ => Complex.normSq (M i j)) := fun i j =>
    ((Complex.reCLM.differentiable.comp (hE i j)).fun_mul (Complex.reCLM.differentiable.comp (hE i j))).fun_add
      ((Complex.imCLM.differentiable.comp (hE i j)).fun_mul (Complex.imCLM.differentiable.comp (hE i j)))
  have hS : ∀ i j : Fin 3, Differentiable ℝ (fun M : Matrix (Fin 3) (Fin 3) ℂ => star (M i j)) := fun i j => Complex.conjCLE.differentiable.comp (hE i j)
  refine differentiable_pi.mpr fun k => ?_; fin_cases k <;>
    first | exact hNS _ _ | exact Complex.imCLM.differentiable.comp ((((hE _ _).fun_mul (hS _ _)).fun_mul (hS _ _)).fun_mul (hE _ _))

/-- **Master Compiler Theorem (`lagrangian_to_observables_compiler_master`).** -/
theorem lagrangian_to_observables_compiler_master :
    (IsPhaseInvariant majoranaInvObs9 ∧ Differentiable ℝ majoranaInvObs9) ∧
    (paramsOn majoranaInvObs9 (AllowedMajorana 3 (u1FlavorMask ![1, 1, 1] 0)) = 0 ∧
      paramsOn majoranaInvObs9 (AllowedMajorana 3 (u1FlavorMask ![0, 1, -1] 0)) ≤ 2 ∧
      paramsOn majoranaInvObs9 (AllowedMajorana 3 (u1FlavonMask ![2, 0, 0] 0 2)) ≤ 7 ∧
      paramsOn majoranaInvObs9 (AllowedMajorana 3 (u1FlavonMask ![3, 1, -1] 0 2)) ≤ 5 ∧
      paramsOn majoranaInvObs9 (AllowedMajorana 3 (u1FlavonMask ![0, 1, -1] 0 1)) ≤ 5 ∧
      volume (majoranaInvObs9 '' AllowedMajorana 3 (u1FlavonMask ![3, 1, -1] 0 2)) = 0 ∧
      volume (majoranaInvObs9 '' AllowedMajorana 3 (u1FlavonMask ![0, 1, -1] 0 1)) = 0) ∧
    (paramsOn majoranaInvObs9 (SymmRankLe 3 2) ≤ 7 ∧ 2 ≤ predictionsOn majoranaInvObs9 (SymmRankLe 3 2) ∧
      volume (majoranaInvObs9 '' SymmRankLe 3 2) = 0 ∧ paramsOn majoranaInvObs9 (SymmRankLe 3 1) ≤ 3 ∧
      6 ≤ predictionsOn majoranaInvObs9 (SymmRankLe 3 1) ∧ volume (majoranaInvObs9 '' SymmRankLe 3 1) = 0) ∧
    (∀ (N_g n_R : ℕ), n_R < N_g → ∀ (Y : Matrix (Fin n_R) (Fin N_g) ℂ) (M_R : Matrix (Fin n_R) (Fin n_R) ℂ),
        (seesawMass Y M_R).rank ≤ n_R ∧ (seesawMass Y M_R).det = 0 ∧
        N_g - n_R ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (seesawMass Y M_R)))) ∧
    (∀ (N_g n_R : ℕ), n_R ≤ N_g → ∀ (Φ : Matrix (Fin N_g) (Fin N_g) ℂ → Obs (N_g ^ 2)),
        IsPhaseInvariant Φ → Differentiable ℝ Φ →
        paramsOn Φ (SymmRankLe N_g n_R) ≤ 2 * n_R * N_g - n_R * (n_R - 1) - N_g ∧
        (N_g - n_R) ^ 2 ≤ predictionsOn Φ (SymmRankLe N_g n_R) ∧ (n_R < N_g → volume (Φ '' SymmRankLe N_g n_R) = 0)) := by
  have hInv := majoranaInvObs9_phaseInvariant; have hDiff := majoranaInvObs9_differentiable
  have hΩInv : IsPhaseInvariantSet (univ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := fun _ _ _ => mem_univ _
  have hC := u1_charge_concrete_compilations hInv hΩInv hDiff.differentiableOn
  have hS2 := seesaw_rank_deficit_paramsOn (N_g := 3) (n_R := 2) (by decide) hInv hΩInv hDiff.differentiableOn Subset.rfl (subset_univ _)
  have hS1 := seesaw_rank_deficit_paramsOn (N_g := 3) (n_R := 1) (by decide) hInv hΩInv hDiff.differentiableOn Subset.rfl (subset_univ _)
  exact ⟨⟨hInv, hDiff⟩,
    ⟨(hC.1.2 _ Subset.rfl (subset_univ _)).1, (hC.2.1.2 _ Subset.rfl (subset_univ _)).1, (hC.2.2.1.2 _ Subset.rfl (subset_univ _)).1,
     (hC.2.2.2.1.2.2.2 _ Subset.rfl (subset_univ _)).1, (hC.2.2.2.2.2.2.2 _ Subset.rfl (subset_univ _)).1,
     (hC.2.2.2.1.2.2.2 _ Subset.rfl (subset_univ _)).2.2, (hC.2.2.2.2.2.2.2 _ Subset.rfl (subset_univ _)).2.2⟩,
    ⟨hS2.1, hS2.2.2.1 (by decide), hS2.2.2.2 (by decide), hS1.1, hS1.2.2.1 (by decide), hS1.2.2.2 (by decide)⟩,
    fun _ _ hlt Y M_R => ⟨seesawMass_rank_le Y M_R, seesawMass_det_eq_zero hlt Y M_R, seesawMass_nullity_ge Y M_R⟩,
    fun _ _ hle Φ hP hD => let h := seesaw_rank_deficit_paramsOn hle hP (fun _ _ _ => mem_univ _) hD.differentiableOn Subset.rfl (subset_univ _); ⟨h.1, h.2.1, h.2.2.2⟩⟩
end
end EverythingIsALie.Foundations.Translators