/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterDoubledStep

/-!
# Doubled-Graph `L²(μ_C)` Master Inequality and Cauchy–Schwarz Wrapper

Combines `gaussianMeasureOfCov_wick_prod_even`, `wick_graph_matching_le`, and `weighted_hafnian_le`
to prove the `(M, Λ₀)`-uniform `L²(μ_C)` bound `wick_graph_sum_L2_le` and its Cauchy–Schwarz
expectation wrapper `abs_integral_mul_wick_graph_sum_le` for any `IsSmoothPoly`-integrable weight.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Elementary `L²` Cauchy–Schwarz inequality on any measure space. -/
theorem abs_integral_mul_le_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A X : α → ℝ} (hA2 : Integrable (fun φ => (A φ) ^ 2) μ)
    (hX2 : Integrable (fun φ => (X φ) ^ 2) μ)
    (hAX : Integrable (fun φ => A φ * X φ) μ)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h1 : ∫ φ, (A φ) ^ 2 ∂μ ≤ B₁ ^ 2) (h2 : ∫ φ, (X φ) ^ 2 ∂μ ≤ B₂ ^ 2) :
    |∫ φ, A φ * X φ ∂μ| ≤ B₁ * B₂ := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → |∫ φ, A φ * X φ ∂μ| ≤ (B₁ + ε) * (B₂ + ε) := fun ε hε => by
    have hp1 : 0 < B₁ + ε := by linarith
    have hp2 : 0 < B₂ + ε := by linarith
    set t : ℝ := (B₂ + ε) / (B₁ + ε)
    have ht : 0 < t := div_pos hp2 hp1
    have hpt : ∀ φ, |A φ * X φ| ≤ (t / 2) * (A φ) ^ 2 + (t⁻¹ / 2) * (X φ) ^ 2 := fun φ => by
      have hsq : 0 ≤ (t * |A φ| - |X φ|) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (|A φ| * |X φ|) ≤ t ^ 2 * (A φ) ^ 2 + (X φ) ^ 2 := by
        nlinarith [sq_abs (A φ), sq_abs (X φ)]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
      have hL : 2 * t * (|A φ| * |X φ|) / (2 * t) = |A φ * X φ| := by
        rw [abs_mul]; field_simp [ht.ne']
      have hR : (t ^ 2 * (A φ) ^ 2 + (X φ) ^ 2) / (2 * t) =
          (t / 2) * (A φ) ^ 2 + (t⁻¹ / 2) * (X φ) ^ 2 := by field_simp [ht.ne']
      linarith
    have hdom : Integrable (fun φ => (t / 2) * (A φ) ^ 2 + (t⁻¹ / 2) * (X φ) ^ 2) μ :=
      (hA2.const_mul _).add (hX2.const_mul _)
    calc |∫ φ, A φ * X φ ∂μ|
        ≤ ∫ φ, |A φ * X φ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, ((t / 2) * (A φ) ^ 2 + (t⁻¹ / 2) * (X φ) ^ 2) ∂μ :=
          integral_mono hAX.abs hdom hpt
      _ = (t / 2) * ∫ φ, (A φ) ^ 2 ∂μ + (t⁻¹ / 2) * ∫ φ, (X φ) ^ 2 ∂μ := by
          rw [integral_add (hA2.const_mul _) (hX2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (t / 2) * B₁ ^ 2 + (t⁻¹ / 2) * B₂ ^ 2 := by gcongr
      _ ≤ (t / 2) * (B₁ + ε) ^ 2 + (t⁻¹ / 2) * (B₂ + ε) ^ 2 := by gcongr <;> linarith
      _ = (B₁ + ε) * (B₂ + ε) := by dsimp only [t]; field_simp [hp1.ne', hp2.ne']; ring
  by_contra hlt
  push Not at hlt
  set δ : ℝ := |∫ φ, A φ * X φ ∂μ| - B₁ * B₂
  have hδ : 0 < δ := by linarith
  set ε : ℝ := min 1 (δ / (2 * (B₁ + B₂ + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / (2 * (B₁ + B₂ + 1)) := min_le_right _ _
  have hbad := hle_eps ε hε
  have hmul_ε : ε * (B₁ + B₂ + 1) ≤ δ / 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (B₁ + B₂ + 1))).mp hε2
    linarith
  have hsq_ε : ε ^ 2 ≤ ε := by nlinarith
  linarith

private def finDbl {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin (n + n)) : α :=
  if h : i.1 < n then f ⟨i.1, h⟩ else f ⟨i.1 - n, by omega⟩

private def finDblPair {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin (n + n)) : α :=
  if h : i.1 < n then f ⟨i.1, h⟩ else g ⟨i.1 - n, by omega⟩

private def finDblIdx {m n : ℕ} (f : Fin m → Fin n) (i : Fin (m + m)) : Fin (n + n) :=
  if h : i.1 < m then Fin.castAdd n (f ⟨i.1, h⟩) else Fin.natAdd n (f ⟨i.1 - m, by omega⟩)

private theorem finDbl_castAdd {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    finDbl f (Fin.castAdd n i) = f i := by simp [finDbl, i.2]

private theorem finDbl_natAdd {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    finDbl f (Fin.natAdd n i) = f i := by simp [finDbl]

private theorem finDbl_addNat {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    finDbl f (Fin.addNat i n) = f i := by
  have : ¬ (i.1 + n < n) := by omega
  simp [finDbl, this]

private theorem finDblPair_castAdd {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin n) :
    finDblPair f g (Fin.castAdd n i) = f i := by simp [finDblPair, i.2]

private theorem finDblPair_natAdd {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin n) :
    finDblPair f g (Fin.natAdd n i) = g i := by simp [finDblPair]

private theorem finDblPair_addNat {α : Type*} {n : ℕ} (f g : Fin n → α) (i : Fin n) :
    finDblPair f g (Fin.addNat i n) = g i := by
  have : ¬ (i.1 + n < n) := by omega
  simp [finDblPair, this]

private theorem finDblIdx_castAdd {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    finDblIdx f (Fin.castAdd m i) = Fin.castAdd n (f i) := by simp [finDblIdx, i.2]

private theorem finDblIdx_natAdd {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    finDblIdx f (Fin.natAdd m i) = Fin.natAdd n (f i) := by simp [finDblIdx]

private theorem finDblIdx_addNat {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    finDblIdx f (Fin.addNat i m) = Fin.natAdd n (f i) := by
  have : ¬ (i.1 + m < m) := by omega
  simp [finDblIdx, this]

private theorem finDbl_finDblIdx {α : Type*} {m n : ℕ} (g : Fin n → α) (f : Fin m → Fin n)
    (i : Fin (m + m)) : finDbl g (finDblIdx f i) = finDbl (g ∘ f) i := by
  unfold finDbl finDblIdx
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; simp at h2
  · exfalso; simp at h3
  · congr 1; exact Fin.ext (by simp)

private theorem card_filter_finDblIdx {m n : ℕ} (f : Fin m → Fin n) (w : Fin (n + n)) :
    (Finset.univ.filter fun i : Fin (m + m) => finDblIdx f i = w).card =
      finDbl (fun v => (Finset.univ.filter fun i : Fin m => f i = v).card) w := by
  by_cases hw : w.1 < n
  · set v : Fin n := ⟨w.1, hw⟩
    have hweq : w = Fin.castAdd n v := Fin.ext rfl
    rw [hweq, finDbl_castAdd]
    symm
    refine Finset.card_bij (fun i _ => Fin.castAdd m i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [finDblIdx_castAdd, (Finset.mem_filter.mp hi).2]⟩)
      (fun _ _ _ _ h => Fin.castAdd_injective m m h)
      (fun i hi => by
        have hie := (Finset.mem_filter.mp hi).2
        by_cases him : i.1 < m
        · have hi_eq : i = Fin.castAdd m ⟨i.1, him⟩ := Fin.ext rfl
          rw [hi_eq, finDblIdx_castAdd] at hie
          exact ⟨⟨i.1, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castAdd_injective n n hie⟩, hi_eq.symm⟩
        · exfalso
          have hval := congrArg Fin.val hie
          simp [finDblIdx, him] at hval; omega)
  · set v : Fin n := ⟨w.1 - n, by omega⟩
    have hweq : w = Fin.natAdd n v := Fin.ext (by simp [v]; omega)
    rw [hweq, finDbl_natAdd]
    symm
    refine Finset.card_bij (fun i _ => Fin.natAdd m i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [finDblIdx_natAdd, (Finset.mem_filter.mp hi).2]⟩)
      (fun _ _ _ _ h => Fin.natAdd_injective m m h)
      (fun i hi => by
        have hie := (Finset.mem_filter.mp hi).2
        by_cases him : i.1 < m
        · exfalso
          have hval := congrArg Fin.val hie
          simp [finDblIdx, him] at hval; omega
        · have hi_eq : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_eq, finDblIdx_natAdd] at hie
          exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.natAdd_injective n n hie⟩, hi_eq.symm⟩)

/-- **Doubled-Graph `L²(μ_C)` Master Inequality (`wick_graph_sum_L2_le`):**
squares a site-summed Wick integrand `X(φ)` on `nV` vertices with `nE` fixed loopless edges,
optional local weights `locW`, and `nLegs` Wick legs (`deg_E + deg_Wick + hasLoc ≤ 4` everywhere),
and bounds `∫ (X φ)^2 ∂μ_C` uniformly in `(M, Λ₀)`. -/
theorem wick_graph_sum_L2_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    {nV nE nLegs : ℕ}
    (sqV : Fin nV → ℤ × ℤ) (hsqV : ∀ v, sqV v ∈ Λ₀)
    (uE wE : Fin nE → Fin nV) (hE_ne : ∀ e, uE e ≠ wE e)
    (KE : Fin nE → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hasLoc : Fin nV → Bool) (locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hloc_one : ∀ v, hasLoc v = false → ∀ x, locW v x = 1)
    (vert : Fin nLegs → Fin nV)
    (hdeg : ∀ v : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = v ∨ wE e = v).card +
        legDeg vert v + (if hasLoc v then 1 else 0) ≤ 4) :
    let nLegSq : ℤ × ℤ → ℕ := fun Δ => (Finset.univ.filter fun a : Fin nLegs => sqV (vert a) = Δ).card
    let X : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun φ =>
      ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
        if ∀ v : Fin nV, sqOf M (x v).1 = sqV v then
          (∏ v : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW v (x v)) *
          (∏ e : Fin nE, KE e (x (uE e)) (x (wE e))) *
          (∏ v : Fin nV, wickPoly (legDeg vert v) (C (x v) (x v)) (φ (x v)))
        else 0
    ∫ φ, (X φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤
      ((∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) *
        (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
        (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) *
        (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs) ^ 2 := by
  intro nLegSq X
  have hm1 : 1 ≤ m := by linarith
  let Ω₀ := unionUnitSquares M Λ₀
  let sqV2 : Fin (nV + nV) → ℤ × ℤ := finDbl sqV
  let locW2 : Fin (nV + nV) → ↥Ω₀ → ℝ := finDbl locW
  let hasLoc2 : Fin (nV + nV) → Bool := finDbl hasLoc
  let uE2 : Fin (nE + nE) → Fin (nV + nV) := finDblIdx uE
  let wE2 : Fin (nE + nE) → Fin (nV + nV) := finDblIdx wE
  let KE2 : Fin (nE + nE) → ↥Ω₀ → ↥Ω₀ → ℝ := finDbl KE
  let eLegs : Fin (2 * nLegs) ≃ Fin (nLegs + nLegs) := finCongr (two_mul nLegs)
  let vert2 : Fin (2 * nLegs) → Fin (nV + nV) := fun a => finDblIdx vert (eLegs a)
  have hsqV2_mem : ∀ w : Fin (nV + nV), sqV2 w ∈ Λ₀ := fun w => by
    unfold sqV2 finDbl; split_ifs <;> exact hsqV _
  have hE2_ne : ∀ e : Fin (nE + nE), uE2 e ≠ wE2 e := fun e => by
    unfold uE2 wE2 finDblIdx
    split_ifs
    · exact fun h => hE_ne _ (Fin.castAdd_injective nV nV h)
    · exact fun h => hE_ne _ (Fin.natAdd_injective nV nV h)
  have hloc2_one : ∀ w : Fin (nV + nV), hasLoc2 w = false → ∀ x, locW2 w x = 1 := fun w hw x => by
    dsimp only [hasLoc2, locW2, finDbl] at hw ⊢
    split_ifs at hw ⊢ <;> exact hloc_one _ hw x
  have hleg2 : ∀ w : Fin (nV + nV), legDeg vert2 w = finDbl (legDeg vert) w := fun w => by
    unfold legDeg
    have hbij : (Finset.univ.filter fun a : Fin (2 * nLegs) => vert2 a = w).card =
        (Finset.univ.filter fun b : Fin (nLegs + nLegs) => finDblIdx vert b = w).card :=
      Finset.card_bij (fun a _ => eLegs a)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => eLegs.injective h)
        (fun b hb => ⟨eLegs.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [vert2]; rw [eLegs.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2⟩,
          eLegs.apply_symm_apply b⟩)
    rw [hbij, card_filter_finDblIdx]
  have hdeg2 : ∀ w : Fin (nV + nV),
      (Finset.univ.filter fun e : Fin (nE + nE) => uE2 e = w ∨ wE2 e = w).card +
        legDeg vert2 w + (if hasLoc2 w then 1 else 0) ≤ 4 := fun w => by
    have hc1 : (Finset.univ.filter fun e : Fin (nE + nE) => uE2 e = w ∨ wE2 e = w).card =
        finDbl (fun i => (Finset.univ.filter fun e : Fin nE => uE e = i ∨ wE e = i).card) w := by
      by_cases hw : w.1 < nV
      · set v : Fin nV := ⟨w.1, hw⟩
        have hweq : w = Fin.castAdd nV v := Fin.ext rfl
        rw [hweq, finDbl_castAdd]; symm
        refine Finset.card_bij (fun e _ => Fin.castAdd nE e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases (Finset.mem_filter.mp he).2 with h | h
            · left; rw [show uE2 (Fin.castAdd nE e) = Fin.castAdd nV (uE e) from finDblIdx_castAdd uE e, h]
            · right; rw [show wE2 (Fin.castAdd nE e) = Fin.castAdd nV (wE e) from finDblIdx_castAdd wE e, h]⟩)
          (fun _ _ _ _ h => Fin.castAdd_injective nE nE h)
          (fun e he => by
            have hee := (Finset.mem_filter.mp he).2
            by_cases hem : e.1 < nE
            · have he_eq : e = Fin.castAdd nE ⟨e.1, hem⟩ := Fin.ext rfl
              rw [he_eq] at hee
              have hdisj : uE ⟨e.1, hem⟩ = v ∨ wE ⟨e.1, hem⟩ = v := by
                rcases hee with h | h
                · left; dsimp only [uE2] at h; rw [finDblIdx_castAdd] at h; exact Fin.castAdd_injective nV nV h
                · right; dsimp only [wE2] at h; rw [finDblIdx_castAdd] at h; exact Fin.castAdd_injective nV nV h
              exact ⟨⟨e.1, hem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩, he_eq.symm⟩
            · exfalso
              rcases hee with h | h <;> (have := congrArg Fin.val h; simp [uE2, wE2, finDblIdx, hem] at this; omega))
      · set v : Fin nV := ⟨w.1 - nV, by omega⟩
        have hweq : w = Fin.natAdd nV v := Fin.ext (by simp [v]; omega)
        rw [hweq, finDbl_natAdd]; symm
        refine Finset.card_bij (fun e _ => Fin.natAdd nE e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases (Finset.mem_filter.mp he).2 with h | h
            · left; rw [show uE2 (Fin.natAdd nE e) = Fin.natAdd nV (uE e) from finDblIdx_natAdd uE e, h]
            · right; rw [show wE2 (Fin.natAdd nE e) = Fin.natAdd nV (wE e) from finDblIdx_natAdd wE e, h]⟩)
          (fun _ _ _ _ h => Fin.natAdd_injective nE nE h)
          (fun e he => by
            have hee := (Finset.mem_filter.mp he).2
            by_cases hem : e.1 < nE
            · exfalso
              rcases hee with h | h <;> (have := congrArg Fin.val h; simp [uE2, wE2, finDblIdx, hem] at this; omega)
            · have he_eq : e = Fin.natAdd nE ⟨e.1 - nE, by omega⟩ := Fin.ext (by simp; omega)
              rw [he_eq] at hee
              have hdisj : uE ⟨e.1 - nE, by omega⟩ = v ∨ wE ⟨e.1 - nE, by omega⟩ = v := by
                rcases hee with h | h
                · left; dsimp only [uE2] at h; rw [finDblIdx_natAdd] at h; exact Fin.natAdd_injective nV nV h
                · right; dsimp only [wE2] at h; rw [finDblIdx_natAdd] at h; exact Fin.natAdd_injective nV nV h
              exact ⟨⟨e.1 - nE, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩, he_eq.symm⟩)
    rw [hc1, hleg2]
    by_cases hw : w.1 < nV
    · have hweq : w = Fin.castAdd nV ⟨w.1, hw⟩ := Fin.ext rfl
      rw [hweq, finDbl_castAdd, finDbl_castAdd, show hasLoc2 (Fin.castAdd nV ⟨w.1, hw⟩) = hasLoc ⟨w.1, hw⟩ from finDbl_castAdd hasLoc _]
      exact hdeg _
    · have hweq : w = Fin.natAdd nV ⟨w.1 - nV, by omega⟩ := Fin.ext (by simp; omega)
      rw [hweq, finDbl_natAdd, finDbl_natAdd, show hasLoc2 (Fin.natAdd nV ⟨w.1 - nV, by omega⟩) = hasLoc ⟨w.1 - nV, by omega⟩ from finDbl_natAdd hasLoc _]
      exact hdeg _
  -- Step 1: Expand `∫ (X φ)^2 ∂μ_C` via `gaussianMeasureOfCov_wick_prod_even`
  have hsq_int : ∫ φ, (X φ) ^ 2 ∂gaussianMeasureOfCov C hC =
      ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution nLegs => ∀ a, vert2 a ≠ vert2 (σ.1 a)),
        ∑ x : Fin (nV + nV) → ↥Ω₀,
          if ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w then
            (∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (x w)) *
            (∏ e : Fin (nE + nE), KE2 e (x (uE2 e)) (x (wE2 e))) *
            matchingWeight (fun a b => C (x (vert2 a)) (x (vert2 b))) σ
          else 0 := by
    let ePair : (Fin nV → ↥Ω₀) × (Fin nV → ↥Ω₀) ≃ (Fin (nV + nV) → ↥Ω₀) :=
      { toFun := fun p => finDblPair p.1 p.2
        invFun := fun x => (fun v => x (Fin.castAdd nV v), fun v => x (Fin.natAdd nV v))
        left_inv := fun p => Prod.ext (funext fun v => finDblPair_castAdd p.1 p.2 v)
          (funext fun v => finDblPair_natAdd p.1 p.2 v)
        right_inv := fun x => funext fun w => by
          dsimp only [finDblPair]
          split_ifs with hw
          · congr 1
          · congr 1; exact Fin.ext (by simp; omega) }
    have hX2 : ∀ φ : ↥Ω₀ → ℝ, (X φ) ^ 2 =
        ∑ x : Fin (nV + nV) → ↥Ω₀,
          if ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w then
            ((∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (x w)) *
              (∏ e : Fin (nE + nE), KE2 e (x (uE2 e)) (x (wE2 e)))) *
            (∏ w : Fin (nV + nV), wickPoly (legDeg vert2 w) (C (x w) (x w)) (φ (x w)))
          else 0 := fun φ => by
      rw [sq, show X φ * X φ = ∑ p : (Fin nV → ↥Ω₀) × (Fin nV → ↥Ω₀),
          (if ∀ v, sqOf M (p.1 v).1 = sqV v then
            (∏ v, ((M : ℝ)⁻¹) ^ 2 * locW v (p.1 v)) * (∏ e, KE e (p.1 (uE e)) (p.1 (wE e))) *
            (∏ v, wickPoly (legDeg vert v) (C (p.1 v) (p.1 v)) (φ (p.1 v))) else 0) *
          (if ∀ v, sqOf M (p.2 v).1 = sqV v then
            (∏ v, ((M : ℝ)⁻¹) ^ 2 * locW v (p.2 v)) * (∏ e, KE e (p.2 (uE e)) (p.2 (wE e))) *
            (∏ v, wickPoly (legDeg vert v) (C (p.2 v) (p.2 v)) (φ (p.2 v))) else 0) by
        dsimp only [X]; rw [Fintype.sum_prod_type, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _]
      refine Fintype.sum_equiv ePair _ _ fun p => ?_
      have heP : ∀ w, ePair p w = finDblPair p.1 p.2 w := fun _ => rfl
      have hcond : ((∀ v, sqOf M (p.1 v).1 = sqV v) ∧ (∀ v, sqOf M (p.2 v).1 = sqV v)) ↔
          (∀ w : Fin (nV + nV), sqOf M (ePair p w).1 = sqV2 w) :=
        ⟨fun ⟨h1, h2⟩ w => by
            rw [heP]; unfold finDblPair sqV2 finDbl
            split_ifs
            · exact h1 _
            · exact h2 _,
          fun h => ⟨fun v => by simpa [heP, sqV2, finDblPair_castAdd, finDbl_castAdd] using h (Fin.castAdd nV v),
            fun v => by simpa [heP, sqV2, finDblPair_addNat, finDbl_addNat] using h (Fin.addNat v nV)⟩⟩
      by_cases hc : (∀ v, sqOf M (p.1 v).1 = sqV v) ∧ (∀ v, sqOf M (p.2 v).1 = sqV v)
      · rw [if_pos hc.1, if_pos hc.2, if_pos (hcond.mp hc)]
        have hp1 : (∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (ePair p w)) =
            (∏ v : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW v (p.1 v)) *
            (∏ v : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW v (p.2 v)) := by
          rw [Fin.prod_univ_add]
          simp [heP, locW2, finDblPair_castAdd, finDblPair_addNat, finDbl_castAdd, finDbl_addNat]
        have hp2 : (∏ e : Fin (nE + nE), KE2 e (ePair p (uE2 e)) (ePair p (wE2 e))) =
            (∏ e : Fin nE, KE e (p.1 (uE e)) (p.1 (wE e))) *
            (∏ e : Fin nE, KE e (p.2 (uE e)) (p.2 (wE e))) := by
          rw [Fin.prod_univ_add]
          simp [heP, KE2, uE2, wE2, finDbl_castAdd, finDbl_addNat, finDblIdx_castAdd, finDblIdx_addNat,
            finDblPair_castAdd, finDblPair_addNat]
        have hp3 : (∏ w : Fin (nV + nV), wickPoly (legDeg vert2 w) (C (ePair p w) (ePair p w)) (φ (ePair p w))) =
            (∏ v : Fin nV, wickPoly (legDeg vert v) (C (p.1 v) (p.1 v)) (φ (p.1 v))) *
            (∏ v : Fin nV, wickPoly (legDeg vert v) (C (p.2 v) (p.2 v)) (φ (p.2 v))) := by
          rw [Fin.prod_univ_add]
          simp [heP, hleg2, finDblPair_castAdd, finDblPair_addNat, finDbl_castAdd, finDbl_addNat]
        rw [hp1, hp2, hp3]; ring
      · rw [if_neg fun h => hc (hcond.mpr h)]
        by_cases h1 : ∀ v, sqOf M (p.1 v).1 = sqV v
        · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    simp_rw [hX2]
    rw [integral_finsetSum Finset.univ (fun x _ => by
      by_cases hc : ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w
      · simp_rw [if_pos hc]
        have hsp : IsSmoothPoly (fun φ : ↥Ω₀ → ℝ =>
            ((∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (x w)) *
              (∏ e : Fin (nE + nE), KE2 e (x (uE2 e)) (x (wE2 e)))) *
            (∏ w : Fin (nV + nV), wickPoly (legDeg vert2 w) (C (x w) (x w)) (φ (x w)))) :=
          (IsSmoothPoly.finsetProd Finset.univ fun w _ =>
            isSmoothPoly_wickPoly_eval (legDeg vert2 w) (C (x w) (x w)) (x w)).const_mul _
        exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
      · simp_rw [if_neg hc]; exact integrable_zero _ _ _)]
    have hwick : ∀ x : Fin (nV + nV) → ↥Ω₀,
        ∫ φ, (if ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w then
          ((∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (x w)) *
            (∏ e : Fin (nE + nE), KE2 e (x (uE2 e)) (x (wE2 e)))) *
          (∏ w : Fin (nV + nV), wickPoly (legDeg vert2 w) (C (x w) (x w)) (φ (x w)))
        else 0) ∂gaussianMeasureOfCov C hC =
        ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution nLegs => ∀ a, vert2 a ≠ vert2 (σ.1 a)),
          if ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w then
            (∏ w : Fin (nV + nV), ((M : ℝ)⁻¹) ^ 2 * locW2 w (x w)) *
            (∏ e : Fin (nE + nE), KE2 e (x (uE2 e)) (x (wE2 e))) *
            matchingWeight (fun a b => C (x (vert2 a)) (x (vert2 b))) σ
          else 0 := fun x => by
      by_cases hc : ∀ w : Fin (nV + nV), sqOf M (x w).1 = sqV2 w
      · simp_rw [if_pos hc]
        rw [integral_const_mul, gaussianMeasureOfCov_wick_prod_even C hC x nLegs vert2, Finset.mul_sum]
      · simp_rw [if_neg hc]; rw [integral_zero, Finset.sum_const_zero]
    simp_rw [hwick]; exact Finset.sum_comm
  -- Step 2: Product squaring identities for `locW2`, `KE2`, and `α`
  let Gsq : Fin (2 * nLegs) → Fin (2 * nLegs) → ℝ := fun a b =>
    (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) (sqV2 (vert2 b)) : ℝ))
  have hloc_sq : (∏ w ∈ Finset.univ.filter (fun w : Fin (nV + nV) => hasLoc2 w = true),
        sqLocL4 M Λ₀ (sqV2 w) (locW2 w)) =
      (∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) ^ 2 := by
    rw [show (∏ w ∈ Finset.univ.filter (fun w : Fin (nV + nV) => hasLoc2 w = true),
          sqLocL4 M Λ₀ (sqV2 w) (locW2 w)) =
        ∏ w : Fin (nV + nV), if hasLoc2 w = true then sqLocL4 M Λ₀ (sqV2 w) (locW2 w) else 1 by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one], Fin.prod_univ_add, sq]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      exact Finset.prod_congr (by ext v; simp [hasLoc2, finDbl_castAdd]) fun v _ => by
        simp [sqV2, locW2, finDbl_castAdd]
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      exact Finset.prod_congr (by ext v; simp [hasLoc2, finDbl_addNat]) fun v _ => by
        simp [sqV2, locW2, finDbl_addNat]
  have hE_sq : (∏ e : Fin (nE + nE), sqPairL4 M Λ₀ (sqV2 (uE2 e)) (sqV2 (wE2 e)) (KE2 e)) =
      (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ^ 2 := by
    rw [Fin.prod_univ_add, sq]
    congr 1
    · exact Finset.prod_congr rfl fun e _ => by
        simp [sqV2, uE2, wE2, KE2, finDbl_castAdd, finDblIdx_castAdd]
    · exact Finset.prod_congr rfl fun e _ => by
        simp [sqV2, uE2, wE2, KE2, finDbl_addNat, finDblIdx_addNat]
  -- Step 3: Sum over `σ` via `weighted_hafnian_le`
  have hsq_vert2 : ∀ a : Fin (2 * nLegs), sqV2 (vert2 a) = finDbl (sqV ∘ vert) (eLegs a) := fun a =>
    finDbl_finDblIdx sqV vert (eLegs a)
  let α : Fin (2 * nLegs) → ℝ := fun a => (nLegSq (sqV2 (vert2 a)) : ℝ)
  have hα_pos : ∀ a : Fin (2 * nLegs), 0 < α a := fun a => by
    dsimp only [α, nLegSq]; rw [hsq_vert2 a]
    unfold finDbl; split_ifs with h
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨⟨(eLegs a).1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨⟨(eLegs a).1 - nLegs, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hα_prod : (∏ a : Fin (2 * nLegs), α a) = (∏ i : Fin nLegs, (nLegSq (sqV (vert i)) : ℝ)) ^ 2 := by
    have h1 : (∏ a : Fin (2 * nLegs), α a) =
        ∏ b : Fin (nLegs + nLegs), (nLegSq (finDbl (sqV ∘ vert) b) : ℝ) :=
      Fintype.prod_equiv eLegs _ _ fun a => by dsimp only [α]; rw [hsq_vert2 a]
    rw [h1, Fin.prod_univ_add, sq]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [finDbl_castAdd]
    · exact Finset.prod_congr rfl fun i _ => by simp [finDbl_addNat]
  have hrow : ∀ a : Fin (2 * nLegs), ∑ b : Fin (2 * nLegs), Gsq a b / (α a * α b) ≤
      50 * freeGreenSqL4Const / Real.sqrt m := fun a => by
    rw [(Finset.sum_fiberwise_of_maps_to (fun b _ => hsqV2_mem (vert2 b)) _).symm]
    have hcnt2 : ∀ Δ ∈ Λ₀,
        (Finset.univ.filter fun b : Fin (2 * nLegs) => sqV2 (vert2 b) = Δ).card = 2 * nLegSq Δ := fun Δ _ => by
      have h1 : (Finset.univ.filter fun b : Fin (2 * nLegs) => sqV2 (vert2 b) = Δ).card =
          (Finset.univ.filter fun b : Fin (nLegs + nLegs) => finDbl (sqV ∘ vert) b = Δ).card :=
        Finset.card_bij (fun b _ => eLegs b)
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hsq_vert2 b]; exact (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h => eLegs.injective h)
          (fun b hb => ⟨eLegs.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hsq_vert2, eLegs.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2⟩,
            eLegs.apply_symm_apply b⟩)
      rw [h1, two_mul]
      have hdisj : Disjoint ((Finset.univ.filter fun i : Fin nLegs => sqV (vert i) = Δ).image (Fin.castAdd nLegs))
          ((Finset.univ.filter fun i : Fin nLegs => sqV (vert i) = Δ).image (Fin.natAdd nLegs)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hj⟩ := Finset.mem_image.mp h2
          have := congrArg Fin.val hj; simp at this; omega
      have hu : (Finset.univ.filter fun b : Fin (nLegs + nLegs) => finDbl (sqV ∘ vert) b = Δ) =
          (Finset.univ.filter fun i : Fin nLegs => sqV (vert i) = Δ).image (Fin.castAdd nLegs) ∪
          (Finset.univ.filter fun i : Fin nLegs => sqV (vert i) = Δ).image (Fin.natAdd nLegs) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        by_cases hb : b.1 < nLegs
        · have hbe : b = Fin.castAdd nLegs ⟨b.1, hb⟩ := Fin.ext rfl
          rw [hbe, finDbl_castAdd]; dsimp only [Function.comp_apply]
          constructor
          · intro h; exact Or.inl ⟨⟨b.1, hb⟩, h, rfl⟩
          · rintro (⟨j, hj, hji⟩ | ⟨j, _, hji⟩)
            · have := Fin.castAdd_injective nLegs nLegs hji; rwa [← this]
            · exfalso; have := congrArg Fin.val hji; simp at this; omega
        · have hbe : b = Fin.natAdd nLegs ⟨b.1 - nLegs, by omega⟩ := Fin.ext (by simp; omega)
          rw [hbe, finDbl_natAdd]; dsimp only [Function.comp_apply]
          constructor
          · intro h; exact Or.inr ⟨⟨b.1 - nLegs, by omega⟩, h, rfl⟩
          · rintro (⟨j, _, hji⟩ | ⟨j, hj, hji⟩)
            · exfalso; have := congrArg Fin.val hji; simp at this; omega
            · have := Fin.natAdd_injective nLegs nLegs hji; rwa [← this]
      rw [hu, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective nLegs nLegs),
        Finset.card_image_of_injective _ (Fin.natAdd_injective nLegs nLegs)]
    have hΔ_le : ∀ Δ ∈ Λ₀,
        (∑ b ∈ Finset.univ.filter (fun b : Fin (2 * nLegs) => sqV2 (vert2 b) = Δ),
          Gsq a b / (α a * α b)) ≤
        2 * (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ)) := fun Δ hΔ => by
      by_cases h0 : nLegSq Δ = 0
      · have hemp : Finset.univ.filter (fun b : Fin (2 * nLegs) => sqV2 (vert2 b) = Δ) = ∅ :=
          Finset.card_eq_zero.mp (by rw [hcnt2 Δ hΔ, h0, mul_zero])
        rw [hemp, Finset.sum_empty]; positivity [freeGreenSqL4Const_pos.le]
      · have hpos : (0 : ℝ) < (nLegSq Δ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have h1le : (1 : ℝ) ≤ α a := by
          have h1 : 1 ≤ nLegSq (sqV2 (vert2 a)) := Nat.pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mp (hα_pos a).ne')
          exact Nat.one_le_cast.mpr h1
        have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin (2 * nLegs) => sqV2 (vert2 b) = Δ),
            Gsq a b / (α a * α b) =
            (freeGreenSqL4Const / Real.sqrt m * Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ))) /
              (α a * (nLegSq Δ : ℝ)) := fun b hb => by simp only [Gsq, α, (Finset.mem_filter.mp hb).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcnt2 Δ hΔ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [show 2 * (nLegSq Δ : ℝ) *
            (freeGreenSqL4Const / Real.sqrt m * Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ)) /
              (α a * (nLegSq Δ : ℝ))) =
            (2 * (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ))) /
              α a by field_simp [hpos.ne', (hα_pos a).ne']]
        exact div_le_self (by positivity [freeGreenSqL4Const_pos.le]) h1le
    calc _ ≤ ∑ Δ ∈ Λ₀, 2 * (freeGreenSqL4Const / Real.sqrt m) *
              Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ)) := Finset.sum_le_sum hΔ_le
      _ = 2 * (freeGreenSqL4Const / Real.sqrt m) *
            ∑ Δ ∈ Λ₀, Real.exp (-(m / 8) * (gridDist (sqV2 (vert2 a)) Δ : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (freeGreenSqL4Const / Real.sqrt m) * 25 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_gridDist_le (by linarith : (1 : ℝ) ≤ m / 8) Λ₀ _)
            (by positivity [freeGreenSqL4Const_pos.le])
      _ = 50 * freeGreenSqL4Const / Real.sqrt m := by ring
  have hS_nn : 0 ≤ 50 * freeGreenSqL4Const / Real.sqrt m := by positivity [freeGreenSqL4Const_pos.le]
  have hsum_σ : (∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution nLegs => ∀ a, vert2 a ≠ vert2 (σ.1 a)),
        matchingWeight Gsq σ) ≤
      (∏ i : Fin nLegs, (nLegSq (sqV (vert i)) : ℝ)) ^ 2 *
        (50 * freeGreenSqL4Const / Real.sqrt m) ^ nLegs := by
    calc _ ≤ ∑ σ : FPFInvolution nLegs, matchingWeight Gsq σ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
            matchingWeight_nonneg (fun _ _ => by positivity [freeGreenSqL4Const_pos.le]) σ
      _ ≤ (∏ a : Fin (2 * nLegs), α a) * (50 * freeGreenSqL4Const / Real.sqrt m) ^ nLegs :=
          weighted_hafnian_le (fun _ _ => by positivity [freeGreenSqL4Const_pos.le]) hα_pos hS_nn hrow
      _ = _ := by rw [hα_prod]
  calc ∫ φ, (X φ) ^ 2 ∂gaussianMeasureOfCov C hC
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution nLegs => ∀ a, vert2 a ≠ vert2 (σ.1 a)),
          ((∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) ^ 2) *
          ((∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ^ 2) *
          matchingWeight Gsq σ := by
        rw [hsq_int]
        refine Finset.sum_le_sum fun σ hσ => ?_
        have hm := wick_graph_matching_le hM hm1 hmδ Λ₀ C hC_entry sqV2 hsqV2_mem uE2 wE2 hE2_ne KE2
          hasLoc2 locW2 hloc2_one vert2 σ (Finset.mem_filter.mp hσ).2 hdeg2
        rwa [hloc_sq, hE_sq] at hm
    _ = ((∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) ^ 2) *
        ((∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ^ 2) *
        ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution nLegs => ∀ a, vert2 a ≠ vert2 (σ.1 a)),
          matchingWeight Gsq σ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) ^ 2) *
        ((∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) ^ 2) *
        ((∏ i : Fin nLegs, (nLegSq (sqV (vert i)) : ℝ)) ^ 2 *
          (50 * freeGreenSqL4Const / Real.sqrt m) ^ nLegs) :=
        mul_le_mul_of_nonneg_left hsum_σ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ((∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) *
          (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
          (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) *
          (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm nLegs 2, pow_mul, Real.sq_sqrt hS_nn]
        ring

/-- **Cauchy–Schwarz Expectation Wrapper (`abs_integral_mul_wick_graph_sum_le`):**
combines `abs_integral_mul_le_of_sq_le` and `wick_graph_sum_L2_le` against any `IsSmoothPoly`
weight `A` with `∫ (A φ)^2 ∂μ_C ≤ B^2`. -/
theorem abs_integral_mul_wick_graph_sum_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    {A : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hA_sp : IsSmoothPoly A)
    {B : ℝ} (hB : 0 ≤ B) (hA2_le : ∫ φ, (A φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤ B ^ 2)
    {nV nE nLegs : ℕ}
    (sqV : Fin nV → ℤ × ℤ) (hsqV : ∀ v, sqV v ∈ Λ₀)
    (uE wE : Fin nE → Fin nV) (hE_ne : ∀ e, uE e ≠ wE e)
    (KE : Fin nE → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hasLoc : Fin nV → Bool) (locW : Fin nV → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hloc_one : ∀ v, hasLoc v = false → ∀ x, locW v x = 1)
    (vert : Fin nLegs → Fin nV)
    (hdeg : ∀ v : Fin nV,
      (Finset.univ.filter fun e : Fin nE => uE e = v ∨ wE e = v).card +
        legDeg vert v + (if hasLoc v then 1 else 0) ≤ 4) :
    let nLegSq : ℤ × ℤ → ℕ := fun Δ => (Finset.univ.filter fun a : Fin nLegs => sqV (vert a) = Δ).card
    let X : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun φ =>
      ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
        if ∀ v : Fin nV, sqOf M (x v).1 = sqV v then
          (∏ v : Fin nV, ((M : ℝ)⁻¹) ^ 2 * locW v (x v)) *
          (∏ e : Fin nE, KE e (x (uE e)) (x (wE e))) *
          (∏ v : Fin nV, wickPoly (legDeg vert v) (C (x v) (x v)) (φ (x v)))
        else 0
    |∫ φ, A φ * X φ ∂gaussianMeasureOfCov C hC| ≤
      B *
      (∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) *
      (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
      (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) *
      (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs := by
  intro nLegSq X
  have hX_sp : IsSmoothPoly X := IsSmoothPoly.finsetSum Finset.univ fun x _ => by
    by_cases hc : ∀ v : Fin nV, sqOf M (x v).1 = sqV v
    · simp_rw [if_pos hc]
      exact (IsSmoothPoly.finsetProd Finset.univ fun v _ =>
        isSmoothPoly_wickPoly_eval (legDeg vert v) (C (x v) (x v)) (x v)).const_mul _
    · simp_rw [if_neg hc]; exact isSmoothPoly_const 0
  have hA2_int : Integrable (fun φ => (A φ) ^ 2) (gaussianMeasureOfCov C hC) :=
    HasPolyBound.integrable ((hA_sp.pow 2).contDiff 0).continuous (hA_sp.pow 2).hasPolyBound C hC
  have hX2_int : Integrable (fun φ => (X φ) ^ 2) (gaussianMeasureOfCov C hC) :=
    HasPolyBound.integrable ((hX_sp.pow 2).contDiff 0).continuous (hX_sp.pow 2).hasPolyBound C hC
  have hAX_int : Integrable (fun φ => A φ * X φ) (gaussianMeasureOfCov C hC) :=
    HasPolyBound.integrable ((hA_sp.mul hX_sp).contDiff 0).continuous (hA_sp.mul hX_sp).hasPolyBound C hC
  have hX2_le := wick_graph_sum_L2_le hM hm8 hmδ Λ₀ C hC hC_entry sqV hsqV uE wE hE_ne KE
    hasLoc locW hloc_one vert hdeg
  have hB2_nn : 0 ≤ (∏ v ∈ Finset.univ.filter (fun v : Fin nV => hasLoc v = true), sqLocL4 M Λ₀ (sqV v) (locW v)) *
      (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
      (∏ a : Fin nLegs, (nLegSq (sqV (vert a)) : ℝ)) *
      (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ nLegs :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun _ _ => sqLocL4_nonneg ..)
      (Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..))
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
      (pow_nonneg (Real.sqrt_nonneg _) _)
  have hcs := abs_integral_mul_le_of_sq_le hA2_int hX2_int hAX_int hB hB2_nn hA2_le hX2_le
  simpa only [mul_assoc] using hcs

end

end SymmetryPhysics.QFT2D.Phi42D
