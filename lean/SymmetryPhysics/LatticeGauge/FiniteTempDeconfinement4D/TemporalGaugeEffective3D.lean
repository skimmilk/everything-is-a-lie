/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNGinibreMonotonicity

/-!
# Exact Temporal-Gauge Reduction to the 3D Effective `ℤ_N` Spin Model

Establishes the exact temporal-gauge reduction from 4D `ℤ_N` (`N ≥ 2`) lattice gauge theory at
`β_s = 0` on `S¹_{N_τ} × Λ_3` (`N_τ ≥ 1`, including `N_τ = 1`) to a 3D ferromagnetic `ℤ_N`
effective spin model with single-edge weight
`effEdgeWeight Nτ N β Δ = ∑_{B : ZMod Nτ → ZMod N} ∏_t w_β(δ_{t, -1} Δ + B(t + 1) - B(t))`:

1. **Exact Frustration Ratio Bound (`effEdgeWeight_div_zero_le`):**
   for EVERY `N_τ ≥ 1`, `N ≥ 2`, `β ≥ 0`, and `Δ ≠ 0` in `ZMod N`,
   `effEdgeWeight Nτ N β Δ / effEdgeWeight Nτ N β 0 ≤ ηEff Nτ N β`
   where `ηEff Nτ N β := (1 + (N - 1) exp(-β (1 - cos(2π / N))))^{N_τ} - 1`.
2. **Unified Temporal-Gauge Reduction (`temporalGauge_reduction_general`):**
   exact integration of all spatial links and non-Polyakov temporal links on any finite 3D spatial
   graph `(V, E)` with arbitrary pinned boundary subset.
3. **Instantiations Combined with Ginibre `β_s = 0` Lower Bounds:**
   - `freeExpect_polyakovTwoPt_re_ge_spinFree3D` (free BC on `B_L`),
   - `coldExpect_polyakovLoop_re_ge_spinCold3D` (cold BC `ω_0` on `B_L`),
   - `perExpect_polyakovTwoPt_re_ge_spinFree3D` (periodic BC on `(ZMod L)^3`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

/-! ### 1. Effective 1D-Chain Edge Weight & Exact Frustration Ratio `η_eff(N_τ, N, β)` -/

section EffectiveEdgeWeight

/-- Exact 1D temporal-cylinder edge weight obtained by integrating out the `N_τ` spatial links
on a single spatial edge in temporal gauge (`Δ = σ_x - σ_y ∈ ZMod N`). -/
def effEdgeWeight (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (Δ : ZMod N) : ℝ :=
  ∑ B : ZMod Nτ → ZMod N,
    ∏ t : ZMod Nτ, znPlaqWeight N β ((if t = (-1 : ZMod Nτ) then Δ else 0) + B (t + 1) - B t)

lemma effEdgeWeight_pos (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (Δ : ZMod N) :
    0 < effEdgeWeight Nτ N β Δ :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => znPlaqWeight_pos _ _ _) Finset.univ_nonempty

/-- Explicit `N_τ`- and `N`-dependent frustration ratio upper bound
`η_eff(N_τ, N, β) = (1 + (N - 1) exp(-β (1 - cos(2π / N))))^{N_τ} - 1`. -/
def etaEff (Nτ N : ℕ) (β : ℝ) : ℝ :=
  (1 + ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) ^ Nτ - 1

lemma etaEff_nonneg (Nτ N : ℕ) (β : ℝ) : 0 ≤ etaEff Nτ N β := by
  unfold etaEff
  have h1 : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ)))) := by
    have : 0 ≤ ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ)))) := by positivity
    linarith
  have h2 : (1 : ℝ) ≤ (1 + ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) ^ Nτ :=
    one_le_pow₀ h1
  linarith

lemma effEdgeWeight_zero_ge (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) :
    (N : ℝ) * (Real.exp β) ^ Nτ ≤ effEdgeWeight Nτ N β 0 := by
  unfold effEdgeWeight
  let constSet : Finset (ZMod Nτ → ZMod N) := Finset.univ.image (fun (c : ZMod N) (_ : ZMod Nτ) => c)
  have hSub : ∑ B ∈ constSet, ∏ t : ZMod Nτ,
        znPlaqWeight N β ((if t = (-1 : ZMod Nτ) then (0 : ZMod N) else 0) + B (t + 1) - B t) ≤
      ∑ B : ZMod Nτ → ZMod N, ∏ t : ZMod Nτ,
        znPlaqWeight N β ((if t = (-1 : ZMod Nτ) then (0 : ZMod N) else 0) + B (t + 1) - B t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => (znPlaqWeight_pos _ _ _).le
  refine le_trans ?_ hSub
  rw [Finset.sum_image (fun c₁ _ c₂ _ h => congrFun h 0)]
  have hEach : ∀ c : ZMod N,
      (∏ t : ZMod Nτ, znPlaqWeight N β ((if t = (-1 : ZMod Nτ) then (0 : ZMod N) else 0) + c - c)) =
      (Real.exp β) ^ Nτ := fun c => by
    simp [znPlaqWeight, znCos_zero, ZMod.card]
  simp_rw [hEach]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- **Exact Frustration Ratio Bound (`∀ N_τ ≥ 1, N ≥ 2, β ≥ 0, Δ ≠ 0`):**
`effEdgeWeight Nτ N β Δ / effEdgeWeight Nτ N β 0 ≤ etaEff Nτ N β`. -/
theorem effEdgeWeight_div_zero_le {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) {Δ : ZMod N} (hΔ : Δ ≠ 0) :
    effEdgeWeight Nτ N β Δ / effEdgeWeight Nτ N β 0 ≤ etaEff Nτ N β := by
  have hZ0pos : 0 < effEdgeWeight Nτ N β 0 := effEdgeWeight_pos Nτ N β 0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDenLB := effEdgeWeight_zero_ge Nτ N β
  -- Map `B ↦ (B 0, d_B)` injects into `ZMod N × {d ≠ 0}`
  let stepD : (ZMod Nτ → ZMod N) → (ZMod Nτ → ZMod N) :=
    fun B t => (if t = (-1 : ZMod Nτ) then Δ else 0) + B (t + 1) - B t
  have hNeZero : ∀ B : ZMod Nτ → ZMod N, stepD B ≠ 0 := fun B h0 => by
    have hSum : ∑ t : ZMod Nτ, stepD B t = Δ := by
      simp only [stepD, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hShift : ∑ x : ZMod Nτ, B (x + 1) = ∑ x : ZMod Nτ, B x :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod Nτ)) B
      rw [hShift]; abel
    rw [h0] at hSum; simp at hSum; exact hΔ hSum.symm
  have hInj : Function.Injective (fun B : ZMod Nτ → ZMod N => (B 0, stepD B)) := fun B₁ B₂ hEq => by
    rcases Prod.mk.inj hEq with ⟨h0, hD⟩
    have hNat : ∀ k : ℕ, B₁ (k : ZMod Nτ) = B₂ (k : ZMod Nτ) := fun k => by
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hStep := congrFun hD (k : ZMod Nτ)
        dsimp only [stepD] at hStep
        rw [Nat.cast_add, Nat.cast_one]
        rw [ih] at hStep
        exact add_left_cancel (sub_left_inj.mp hStep)
    funext t
    rw [← ZMod.natCast_zmod_val t]; exact hNat t.val
  let S_nz : Finset (ZMod N × (ZMod Nτ → ZMod N)) :=
    Finset.univ.filter fun p => p.2 ≠ 0
  have hUpper : effEdgeWeight Nτ N β Δ ≤
      ∑ p ∈ S_nz, ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t) := by
    unfold effEdgeWeight
    have hEqImg : (∑ B : ZMod Nτ → ZMod N, ∏ t : ZMod Nτ, znPlaqWeight N β (stepD B t)) =
        ∑ p ∈ Finset.univ.image (fun B => (B 0, stepD B)), ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t) :=
      (Finset.sum_image (f := fun p : ZMod N × (ZMod Nτ → ZMod N) =>
        ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) (fun _ _ _ _ h => hInj h)).symm
    rw [hEqImg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => (znPlaqWeight_pos _ _ _).le)
    rcases Finset.mem_image.mp hp with ⟨B, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeZero B⟩
  have hSumNz : (∑ p ∈ S_nz, ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) =
      (N : ℝ) * ((∑ a : ZMod N, znPlaqWeight N β a) ^ Nτ - (Real.exp β) ^ Nτ) := by
    have hSplit : (∑ p : ZMod N × (ZMod Nτ → ZMod N), ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) =
        (∑ p ∈ S_nz, ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) +
        ∑ p ∈ Finset.univ.filter (fun p : ZMod N × (ZMod Nτ → ZMod N) => p.2 = 0),
          ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t) := by
      simpa [S_nz] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : ZMod N × (ZMod Nτ → ZMod N) => p.2 ≠ 0)
        (fun p => ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t))).symm
    have hAll : (∑ p : ZMod N × (ZMod Nτ → ZMod N), ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) =
        (N : ℝ) * (∑ a : ZMod N, znPlaqWeight N β a) ^ Nτ := by
      rw [Fintype.sum_prod_type]; dsimp only
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1
      rw [← Fintype.prod_sum (fun (_ : ZMod Nτ) (a : ZMod N) => znPlaqWeight N β a)]
      simp [ZMod.card]
    have hZero : (∑ p ∈ Finset.univ.filter (fun p : ZMod N × (ZMod Nτ → ZMod N) => p.2 = 0),
          ∏ t : ZMod Nτ, znPlaqWeight N β (p.2 t)) =
        (N : ℝ) * (Real.exp β) ^ Nτ := by
      have hImg : Finset.univ.filter (fun p : ZMod N × (ZMod Nτ → ZMod N) => p.2 = 0) =
          Finset.univ.image (fun c : ZMod N => (c, (0 : ZMod Nτ → ZMod N))) := by
        ext ⟨c, d⟩; simp [eq_comm]
      rw [hImg, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      simp [znPlaqWeight, znCos_zero, ZMod.card]
    linarith
  have hSingleSum : ∑ a : ZMod N, znPlaqWeight N β a ≤
      Real.exp β * (1 + ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) := by
    rw [← Finset.add_sum_erase Finset.univ (fun a => znPlaqWeight N β a) (Finset.mem_univ (0 : ZMod N))]
    have h0 : znPlaqWeight N β 0 = Real.exp β := by simp [znPlaqWeight, znCos_zero]
    have hRest : ∑ a ∈ Finset.univ.erase (0 : ZMod N), znPlaqWeight N β a ≤
        ((N - 1 : ℕ) : ℝ) * (Real.exp β * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) := by
      have hCard : (Finset.univ.erase (0 : ZMod N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      calc ∑ a ∈ Finset.univ.erase (0 : ZMod N), znPlaqWeight N β a
          ≤ ∑ _a ∈ Finset.univ.erase (0 : ZMod N),
              Real.exp β * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ)))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
            rw [← Real.exp_add, znPlaqWeight]
            refine Real.exp_le_exp.mpr ?_
            have hCos := znCos_le_cos_two_pi_div hN hne
            nlinarith
        _ = ((N - 1 : ℕ) : ℝ) * (Real.exp β * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) := by
            rw [Finset.sum_const, hCard, nsmul_eq_mul]
    rw [h0]; linarith
  have hNumBound : effEdgeWeight Nτ N β Δ ≤
      (N : ℝ) * (Real.exp β) ^ Nτ * etaEff Nτ N β := by
    have hPow : (∑ a : ZMod N, znPlaqWeight N β a) ^ Nτ ≤
        (Real.exp β) ^ Nτ *
          (1 + ((N - 1 : ℕ) : ℝ) * Real.exp (-β * (1 - Real.cos (2 * Real.pi / (N : ℝ))))) ^ Nτ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (znPlaqWeight_pos _ _ _).le) hSingleSum Nτ
    unfold etaEff
    nlinarith [hUpper, hSumNz, hNpos]
  rw [div_le_iff₀ hZ0pos, mul_comm]
  exact hNumBound.trans (mul_le_mul_of_nonneg_right hDenLB (etaEff_nonneg Nτ N β))

end EffectiveEdgeWeight

/-! ### 2. Unified 4D-to-3D Temporal-Gauge Reduction Theorem -/

section GeneralTemporalGauge

/-- **General Temporal-Gauge Integration Identity (`∀ N_τ ≥ 1, N ≥ 1`):**
On any finite spatial vertex set `V` with free subset `V_free ⊆ V` and finite spatial edge set `E`
(with active subset `E_free ⊆ E` containing every edge touching `V_free`), integrating out all
spatial links `A_space : ZMod N_τ × E_free → ZMod N` and non-Polyakov temporal links reduces
the `β_s = 0` expectation of any Polyakov-loop function `F(Φ)` identically to the 3D effective
spin model with edge weight `effEdgeWeight Nτ N β`. -/
theorem temporalGauge_reduction_general {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ)
    (src dst : E → V) (Vfree : Finset V) (Efree : Finset E)
    (hEdgeActive : ∀ e : E, src e ∈ Vfree ∨ dst e ∈ Vfree → e ∈ Efree)
    (F : (V → ZMod N) → ℝ) :
    let extendT : ({ v // v ∈ Vfree } × ZMod Nτ → ZMod N) → ZMod Nτ → V → ZMod N :=
      fun At t v => if h : v ∈ Vfree then At (⟨v, h⟩, t) else 0
    let extendS : ({ e // e ∈ Efree } × ZMod Nτ → ZMod N) → ZMod Nτ → E → ZMod N :=
      fun As t e => if h : e ∈ Efree then As (⟨e, h⟩, t) else 0
    let W4D : ({ v // v ∈ Vfree } × ZMod Nτ → ZMod N) → ({ e // e ∈ Efree } × ZMod Nτ → ZMod N) → ℝ :=
      fun At As => ∏ e : E, ∏ t : ZMod Nτ,
        znPlaqWeight N β (extendT At t (src e) + extendS As (t + 1) e -
          extendT At t (dst e) - extendS As t e)
    let Φ : ({ v // v ∈ Vfree } × ZMod Nτ → ZMod N) → (V → ZMod N) :=
      fun At v => ∑ t : ZMod Nτ, extendT At t v
    let extendSpin : ({ v // v ∈ Vfree } → ZMod N) → (V → ZMod N) :=
      fun σ v => if h : v ∈ Vfree then σ ⟨v, h⟩ else 0
    let W3D : ({ v // v ∈ Vfree } → ZMod N) → ℝ :=
      fun σ => ∏ e ∈ Efree, effEdgeWeight Nτ N β (extendSpin σ (src e) - extendSpin σ (dst e))
    (∑ At, ∑ As, F (Φ At) * W4D At As) / (∑ At, ∑ As, W4D At As) =
      (∑ σ : { v // v ∈ Vfree } → ZMod N, F (extendSpin σ) * W3D σ) /
        (∑ σ : { v // v ∈ Vfree } → ZMod N, W3D σ) := by
  intro extendT extendS W4D Φ extendSpin W3D
  -- Temporal gauge function `g(t, v) = ∑_{j < t.val} A_time(j, v)`
  let gFun : ({ v // v ∈ Vfree } × ZMod Nτ → ZMod N) → ZMod Nτ → V → ZMod N :=
    fun At t v => ∑ j ∈ Finset.range t.val, extendT At (j : ZMod Nτ) v
  have hgStep : ∀ (At : { v // v ∈ Vfree } × ZMod Nτ → ZMod N) (t : ZMod Nτ) (v : V),
      extendT At t v + gFun At t v - gFun At (t + 1) v =
        if t = (-1 : ZMod Nτ) then Φ At v else 0 := fun At t v => by
    have hLt : t.val < Nτ := ZMod.val_lt t
    by_cases hLast : t.val + 1 = Nτ
    · have htNeg : t = (-1 : ZMod Nτ) := by
        have h1 : t + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, hLast, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h1
      rw [if_pos htNeg, htNeg, neg_add_cancel]
      have hg0 : gFun At 0 v = 0 := by simp [gFun]
      rw [hg0, sub_zero]
      have hSumRange : ∑ j ∈ Finset.range Nτ, extendT At (j : ZMod Nτ) v = Φ At v := by
        unfold Φ
        rw [← Fin.sum_univ_eq_sum_range (fun j => extendT At (j : ZMod Nτ) v)]
        refine (Equiv.sum_comp (ZMod.finEquiv Nτ).toEquiv.symm
          (fun k : Fin Nτ => extendT At (k.val : ZMod Nτ) v)).symm.trans ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        have hVal : (((ZMod.finEquiv Nτ).toEquiv.symm s : Fin Nτ) : ℕ) = s.val := by
          cases Nτ with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl
        rw [hVal, ZMod.natCast_zmod_val]
      have hRng : Finset.range Nτ = Finset.range (t.val + 1) := congrArg Finset.range hLast.symm
      rw [← hSumRange, hRng, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← htNeg]
      dsimp only [gFun]; abel
    · have htNe : t ≠ (-1 : ZMod Nτ) := fun h => by
        have h1 : t + 1 = 0 := by rw [h, neg_add_cancel]
        have hCast : ((t.val + 1 : ℕ) : ZMod Nτ) = 0 := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]; exact h1
        have h2 : (t.val + 1) % Nτ = 0 := by
          have := congrArg ZMod.val hCast
          rwa [ZMod.val_natCast, ZMod.val_zero] at this
        have h3 : t.val + 1 < Nτ := by omega
        rw [Nat.mod_eq_of_lt h3] at h2; omega
      rw [if_neg htNe]
      have hValSucc : (t + 1).val = t.val + 1 := by
        have hCast : t + 1 = ((t.val + 1 : ℕ) : ZMod Nτ) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [gFun]
      rw [hValSucc, Finset.sum_range_succ, ZMod.natCast_zmod_val]; abel
  -- For fixed `At`, sum over `As` factors into `const_out * W3D (Φ At)`
  let cOut : ℝ := (Real.exp β) ^ (Nτ * (Finset.univ \ Efree).card)
  have hInnerSum : ∀ At : { v // v ∈ Vfree } × ZMod Nτ → ZMod N,
      (∑ As : { e // e ∈ Efree } × ZMod Nτ → ZMod N, W4D At As) =
        cOut * ∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ At (src e) - Φ At (dst e)) := fun At => by
    let shiftAs : ({ e // e ∈ Efree } × ZMod Nτ → ZMod N) ≃ ({ e // e ∈ Efree } × ZMod Nτ → ZMod N) :=
      { toFun := fun As p => As p + gFun At p.2 (src p.1.1) - gFun At p.2 (dst p.1.1)
        invFun := fun B p => B p - gFun At p.2 (src p.1.1) + gFun At p.2 (dst p.1.1)
        left_inv := fun As => funext fun p => by dsimp only; abel
        right_inv := fun B => funext fun p => by dsimp only; abel }
    rw [← Equiv.sum_comp shiftAs.symm (fun As => W4D At As)]
    have hTerm : ∀ B : { e // e ∈ Efree } × ZMod Nτ → ZMod N,
        W4D At (shiftAs.symm B) = cOut *
          ∏ e ∈ Efree, ∏ t : ZMod Nτ, znPlaqWeight N β
            ((if t = (-1 : ZMod Nτ) then Φ At (src e) - Φ At (dst e) else 0) +
              (if h : e ∈ Efree then B (⟨e, h⟩, t + 1) else 0) -
              (if h : e ∈ Efree then B (⟨e, h⟩, t) else 0)) := fun B => by
      dsimp only [W4D]
      rw [← Finset.prod_sdiff (Finset.subset_univ Efree)]
      congr 1
      · have hEachOut : ∀ e ∈ (Finset.univ : Finset E) \ Efree,
            (∏ t : ZMod Nτ, znPlaqWeight N β (extendT At t (src e) +
              extendS (shiftAs.symm B) (t + 1) e - extendT At t (dst e) -
              extendS (shiftAs.symm B) t e)) = (Real.exp β) ^ Nτ := fun e he => by
          have heNot : e ∉ Efree := (Finset.mem_sdiff.mp he).2
          have hSrcNot : src e ∉ Vfree := fun h => heNot (hEdgeActive e (Or.inl h))
          have hDstNot : dst e ∉ Vfree := fun h => heNot (hEdgeActive e (Or.inr h))
          simp [extendT, extendS, heNot, hSrcNot, hDstNot, znPlaqWeight, znCos_zero, ZMod.card]
        rw [Finset.prod_congr rfl hEachOut, Finset.prod_const, ← pow_mul]
      · refine Finset.prod_congr rfl fun e he => Finset.prod_congr rfl fun t _ => ?_
        congr 1
        simp only [extendS, dif_pos he, shiftAs, Equiv.coe_fn_symm_mk]
        have h1 := hgStep At t (src e)
        have h2 := hgStep At t (dst e)
        by_cases ht : t = (-1 : ZMod Nτ)
        · rw [if_pos ht] at h1 h2 ⊢; linear_combination h1 - h2
        · rw [if_neg ht] at h1 h2 ⊢; linear_combination h1 - h2
    simp_rw [hTerm, ← Finset.mul_sum]; congr 1
    let eCur : ({ e // e ∈ Efree } × ZMod Nτ → ZMod N) ≃ ({ e // e ∈ Efree } → (ZMod Nτ → ZMod N)) :=
      Equiv.curry _ _ _
    rw [← Equiv.sum_comp eCur.symm]
    have hProd : (∑ f : { e // e ∈ Efree } → (ZMod Nτ → ZMod N),
        ∏ e : { e // e ∈ Efree }, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if t = (-1 : ZMod Nτ) then Φ At (src e.1) - Φ At (dst e.1) else 0) + f e (t + 1) - f e t)) =
        ∏ e : { e // e ∈ Efree }, effEdgeWeight Nτ N β (Φ At (src e.1) - Φ At (dst e.1)) :=
      (Fintype.prod_sum fun (e : { e // e ∈ Efree }) (b : ZMod Nτ → ZMod N) =>
        ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if t = (-1 : ZMod Nτ) then Φ At (src e.1) - Φ At (dst e.1) else 0) + b (t + 1) - b t)).symm
    have hSubProd : ∀ f : { e // e ∈ Efree } → (ZMod Nτ → ZMod N),
        (∏ e ∈ Efree, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if t = (-1 : ZMod Nτ) then Φ At (src e) - Φ At (dst e) else 0) +
            (if h : e ∈ Efree then eCur.symm f (⟨e, h⟩, t + 1) else 0) -
            (if h : e ∈ Efree then eCur.symm f (⟨e, h⟩, t) else 0))) =
        ∏ e : { e // e ∈ Efree }, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if t = (-1 : ZMod Nτ) then Φ At (src e.1) - Φ At (dst e.1) else 0) + f e (t + 1) - f e t) :=
      fun f => by
        rw [← Finset.prod_coe_sort Efree]
        refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun t _ => by
          simp [eCur, e.2]
    simp_rw [hSubProd, hProd]
    exact Finset.prod_coe_sort Efree (fun e => effEdgeWeight Nτ N β (Φ At (src e) - Φ At (dst e)))
  -- Now reparametrize `At` into `(σ : Vfree → ZMod N) × (At|_{t ≠ -1})`
  let Trest := { t : ZMod Nτ // t ≠ (-1 : ZMod Nτ) }
  let eTime : (({ v // v ∈ Vfree } → ZMod N) × ({ v // v ∈ Vfree } × Trest → ZMod N)) ≃
      ({ v // v ∈ Vfree } × ZMod Nτ → ZMod N) :=
    { toFun := fun p q =>
        if h : q.2 = (-1 : ZMod Nτ) then
          p.1 q.1 - ∑ r : Trest, p.2 (q.1, r)
        else p.2 (q.1, ⟨q.2, h⟩)
      invFun := fun At =>
        (fun v => ∑ t : ZMod Nτ, At (v, t), fun q => At (q.1, q.2.1))
      left_inv := fun ⟨σ, r⟩ => Prod.ext
        (funext fun v => by
          dsimp only
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-1 : ZMod Nτ)), dif_pos rfl]
          have hSumR : (∑ t ∈ Finset.univ.erase (-1 : ZMod Nτ),
              if h : t = (-1 : ZMod Nτ) then σ v - ∑ s : Trest, r (v, s) else r (v, ⟨t, h⟩)) =
              ∑ s : Trest, r (v, s) := by
            refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
              (fun t ht => by simp [(Finset.mem_erase.mp ht).1])
          rw [hSumR]; abel)
        (funext fun ⟨v, s⟩ => by simp [s.2])
      right_inv := fun At => funext fun ⟨v, t⟩ => by
        by_cases ht : t = (-1 : ZMod Nτ)
        · subst ht; simp only [↓reduceDIte]
          rw [← Finset.add_sum_erase Finset.univ (fun s => At (v, s)) (Finset.mem_univ (-1 : ZMod Nτ))]
          have hSumR : ∑ s : Trest, At (v, s.1) = ∑ s ∈ Finset.univ.erase (-1 : ZMod Nτ), At (v, s) :=
            (Finset.sum_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl)).symm
          rw [hSumR]; abel
        · simp [ht] }
  have hPhiTime : ∀ (σ : { v // v ∈ Vfree } → ZMod N) (r : { v // v ∈ Vfree } × Trest → ZMod N),
      Φ (eTime (σ, r)) = extendSpin σ := fun σ r => funext fun v => by
    unfold Φ extendT extendSpin
    by_cases hv : v ∈ Vfree
    · simp only [dif_pos hv]
      have h1 := congrFun (congrArg Prod.fst (eTime.left_inv (σ, r))) ⟨v, hv⟩
      exact h1
    · simp [hv]
  have hSumNum : (∑ At, ∑ As, F (Φ At) * W4D At As) =
      (cOut * (Fintype.card ({ v // v ∈ Vfree } × Trest → ZMod N) : ℝ)) *
        ∑ σ : { v // v ∈ Vfree } → ZMod N, F (extendSpin σ) * W3D σ := by
    have h1 : ∀ At, (∑ As, F (Φ At) * W4D At As) =
        cOut * (F (Φ At) * ∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ At (src e) - Φ At (dst e))) := fun At => by
      rw [← Finset.mul_sum, hInnerSum At]; ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [← Equiv.sum_comp eTime, Fintype.sum_prod_type]
    have h2 : ∑ σ : { v // v ∈ Vfree } → ZMod N,
        ∑ r : { v // v ∈ Vfree } × Trest → ZMod N,
          F (Φ (eTime (σ, r))) * ∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ (eTime (σ, r)) (src e) - Φ (eTime (σ, r)) (dst e)) =
        (Fintype.card ({ v // v ∈ Vfree } × Trest → ZMod N) : ℝ) *
          ∑ σ : { v // v ∈ Vfree } → ZMod N, F (extendSpin σ) * W3D σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hC : ∀ r, F (Φ (eTime (σ, r))) *
          ∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ (eTime (σ, r)) (src e) - Φ (eTime (σ, r)) (dst e)) =
          F (extendSpin σ) * W3D σ := fun r => by rw [hPhiTime σ r]
      rw [Finset.sum_congr rfl fun r _ => hC r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2]; ring
  have hSumDen : (∑ At, ∑ As, W4D At As) =
      (cOut * (Fintype.card ({ v // v ∈ Vfree } × Trest → ZMod N) : ℝ)) *
        ∑ σ : { v // v ∈ Vfree } → ZMod N, W3D σ := by
    simp_rw [hInnerSum, ← Finset.mul_sum]
    rw [← Equiv.sum_comp eTime, Fintype.sum_prod_type]
    have h2 : ∑ σ : { v // v ∈ Vfree } → ZMod N,
        ∑ r : { v // v ∈ Vfree } × Trest → ZMod N,
          ∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ (eTime (σ, r)) (src e) - Φ (eTime (σ, r)) (dst e)) =
        (Fintype.card ({ v // v ∈ Vfree } × Trest → ZMod N) : ℝ) *
          ∑ σ : { v // v ∈ Vfree } → ZMod N, W3D σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hC : ∀ r, (∏ e ∈ Efree, effEdgeWeight Nτ N β (Φ (eTime (σ, r)) (src e) - Φ (eTime (σ, r)) (dst e))) =
          W3D σ := fun r => by rw [hPhiTime σ r]
      rw [Finset.sum_congr rfl fun r _ => hC r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2]; ring
  have hFactorNe : cOut * (Fintype.card ({ v // v ∈ Vfree } × Trest → ZMod N) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hSumNum, hSumDen, mul_div_mul_left _ _ hFactorNe]

end GeneralTemporalGauge

/-! ### 3. Canonical 3D Effective Spin Model on `[0, M)^3` & Reduction Corollaries -/

section Box3EffectiveSpinModel

/-- Site of the canonical 3D box `[0, M)^3`. -/
abbrev Box3Site (M : ℕ) := Fin 3 → Fin M

/-- Directed interior edge of `[0, M)^3`: `(x, i)` with `(x i).val + 1 < M`. -/
abbrev Box3Edge (M : ℕ) := { p : Box3Site M × Fin 3 // (p.1 p.2).val + 1 < M }

/-- Source vertex of a `Box3Edge M`. -/
def Box3Edge.src {M : ℕ} (e : Box3Edge M) : Box3Site M := e.1.1

/-- Destination vertex `x + e_i` of a `Box3Edge M`. -/
def Box3Edge.dst {M : ℕ} (e : Box3Edge M) : Box3Site M :=
  Function.update e.1.1 e.1.2 ⟨(e.1.1 e.1.2).val + 1, e.2⟩

/-- Boundary predicate on `[0, M)^3`: some coordinate equals `0` or `M - 1`. -/
def isBox3Boundary (M : ℕ) (x : Box3Site M) : Prop :=
  ∃ i : Fin 3, (x i).val = 0 ∨ (x i).val + 1 = M

instance instDecidableIsBox3Boundary (M : ℕ) (x : Box3Site M) : Decidable (isBox3Boundary M x) := by
  unfold isBox3Boundary; infer_instance

/-- 3D effective spin configuration weight on `[0, M)^3`. -/
def spinWeight3D (Nτ N M : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (σ : Box3Site M → ZMod N) : ℝ :=
  ∏ e : Box3Edge M, effEdgeWeight Nτ N β (σ e.src - σ e.dst)

lemma spinWeight3D_pos (Nτ N M : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (σ : Box3Site M → ZMod N) :
    0 < spinWeight3D Nτ N M β σ :=
  Finset.prod_pos fun _ _ => effEdgeWeight_pos _ _ _ _

/-- Free-BC 3D effective spin expectation on `[0, M)^3`. -/
def spinFreeExpect3D (Nτ N M : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ)
    (F : (Box3Site M → ZMod N) → ℝ) : ℝ :=
  (∑ σ : Box3Site M → ZMod N, F σ * spinWeight3D Nτ N M β σ) /
    (∑ σ : Box3Site M → ZMod N, spinWeight3D Nτ N M β σ)

/-- Cold-BC (`σ|_{\partial} = 0`) 3D effective spin expectation on `[0, M)^3`. -/
def spinColdExpect3D (Nτ N M : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ)
    (F : (Box3Site M → ZMod N) → ℝ) : ℝ :=
  (∑ σ ∈ (Finset.univ : Finset (Box3Site M → ZMod N)).filter (fun σ => ∀ x, isBox3Boundary M x → σ x = 0),
      F σ * spinWeight3D Nτ N M β σ) /
    (∑ σ ∈ (Finset.univ : Finset (Box3Site M → ZMod N)).filter (fun σ => ∀ x, isBox3Boundary M x → σ x = 0),
      spinWeight3D Nτ N M β σ)

/-- Canonical bijection between `spatialBox L = [-L, L]^3` and `Box3Site (2 * L + 1)`. -/
def spatialBoxEquivBox3 (L : ℕ) : { x : SpatialSite // x ∈ spatialBox L } ≃ Box3Site (2 * L + 1) where
  toFun x i := ⟨(x.1 i + L).toNat, by have := mem_spatialBox_iff.mp x.2 i; omega⟩
  invFun s := ⟨fun i => ((s i).val : ℤ) - (L : ℤ), mem_spatialBox_iff.mpr fun i => by
    have := (s i).isLt; omega⟩
  left_inv x := Subtype.ext (funext fun i => by
    have := mem_spatialBox_iff.mp x.2 i; dsimp only; omega)
  right_inv s := funext fun i => Fin.ext (by have := (s i).isLt; dsimp only; omega)

/-- Canonical bijection between `TorusSite L = (ZMod L)^3` and `Box3Site L` (`L ≥ 1`). -/
def torusSiteEquivBox3 (L : ℕ) [NeZero L] : TorusSite L ≃ Box3Site L where
  toFun x i := ⟨(x i).val, ZMod.val_lt (x i)⟩
  invFun s i := ((s i).val : ZMod L)
  left_inv x := funext fun i => ZMod.natCast_zmod_val (x i)
  right_inv s := funext fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (s i).isLt])

end Box3EffectiveSpinModel

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
