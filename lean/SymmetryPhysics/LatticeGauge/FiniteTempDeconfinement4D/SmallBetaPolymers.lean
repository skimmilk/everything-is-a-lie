/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerClusterExpansion
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaAdjacency

/-!
# Small-`β` Constants & Surface-Polymer Definitions

Defines the explicit small-`β` confinement coupling threshold `betaConf(N)`, per-plaquette
contraction factor `qConf(N, β)`, lower bound on the Polyakov-loop correlation decay rate
`smallBetaDecayRateLowerBound(N_τ, N, β)`, and the surface-polymer data (`SurfPoly`, `surfSupp`,
`surfActivity`, `surfIncompat`, `closedPolys`, `openClusters`, `exclPolys`) connecting the `ℤ_N`
character expansion to `PolymerClusterExpansion.lean`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

/-! ### 1. Explicit Small-`β` Threshold `betaConf(N)` & Correlation Decay-Rate Lower Bound -/

section SmallBetaConstants

/-- Explicit small-`β` confinement coupling threshold for 4D finite-temperature `ℤ_N` LGT (`N ≥ 2`),
uniform in `N_τ ≥ 1` and spatial box size `L`. -/
def betaConf (N : ℕ) : ℝ :=
  Real.log (1 + 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)))

lemma betaConf_pos {N : ℕ} (hN : 2 ≤ N) : 0 < betaConf N := by
  unfold betaConf
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h1 : (1 : ℝ) < 1 + 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
    have : (0 : ℝ) < 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by positivity
    linarith
  exact Real.log_pos h1

lemma exp_sub_one_le_of_le_betaConf {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : β ≤ betaConf N) :
    Real.exp β - 1 ≤ 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hPos : (0 : ℝ) < 1 + 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by positivity
  have hExp : Real.exp β ≤ 1 + 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
    calc Real.exp β ≤ Real.exp (betaConf N) := Real.exp_le_exp.mpr hβ
      _ = 1 + 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := Real.exp_log hPos
  linarith

/-- Per-plaquette small-`β` contraction factor `q_conf(N, β) = 2²⁴ e (N - 1) (e^β - 1)`. -/
def qConf (N : ℕ) (β : ℝ) : ℝ :=
  (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) * (Real.exp β - 1)

lemma qConf_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ qConf N β := by
  unfold qConf
  have h1 : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ]
  positivity

lemma qConf_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) : 0 < qConf N β := by
  unfold qConf
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h1 : 0 < Real.exp β - 1 := by linarith [Real.one_lt_exp_iff.mpr hβ]
  positivity

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
    simpa using this
  have h6 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 6
  rw [← Real.exp_nat_mul] at h6
  norm_num at h6
  linarith

lemma qConf_le_half {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : β ≤ betaConf N) : qConf N β ≤ 1 / 2 := by
  unfold qConf
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hSub := exp_sub_one_le_of_le_betaConf hN hβ
  have hE : Real.exp 1 ≤ 3 := exp_one_le_three
  calc (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) * (Real.exp β - 1)
      ≤ (2 ^ 24 : ℝ) * 3 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) := by
        have hA : (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) ≤ (2 ^ 24 : ℝ) * 3 * ((N - 1 : ℕ) : ℝ) := by
          gcongr
        have hB : 0 ≤ (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) := by positivity
        have hC : 0 ≤ 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) := by positivity
        calc (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) * (Real.exp β - 1)
            ≤ (2 ^ 24 : ℝ) * Real.exp 1 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hSub hB
          _ ≤ (2 ^ 24 : ℝ) * 3 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hA hC
    _ = 3 / 1024 := by field_simp [hNm1.ne']; norm_num
    _ ≤ 1 / 2 := by norm_num

/-- Explicit lower bound `m_conf(β, N_τ, N) = N_τ · (-log(qConf(N, β)))` on the spatial
exponential decay rate of the Polyakov-loop two-point correlation function, scaling linearly in
`N_τ` and as `N_τ |log β|` as `β → 0⁺`. (Dividing by `N_τ` gives `-log(qConf(N, β))`, a lower
bound on the effective area-law decay rate per unit temporal length.) -/
def smallBetaDecayRateLowerBound (Nτ N : ℕ) (β : ℝ) : ℝ :=
  (Nτ : ℝ) * (-Real.log (qConf N β))

lemma smallBetaDecayRateLowerBound_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N)
    {β : ℝ} (h0 : 0 < β) (h1 : β ≤ betaConf N) : 0 < smallBetaDecayRateLowerBound Nτ N β := by
  unfold smallBetaDecayRateLowerBound
  have hNτ : (0 : ℝ) < (Nτ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nτ))
  have hqPos := qConf_pos hN h0
  have hqLt : qConf N β < 1 := lt_of_le_of_lt (qConf_le_half hN h1) (by norm_num)
  have hLogNeg : Real.log (qConf N β) < 0 := Real.log_neg hqPos hqLt
  nlinarith

lemma qConf_pow_eq_exp_neg_decayRateLowerBound {Nτ N : ℕ} (hN : 2 ≤ N) {β : ℝ} (h0 : 0 < β) (d : ℕ) :
    (qConf N β) ^ (Nτ * d) = Real.exp (-smallBetaDecayRateLowerBound Nτ N β * (d : ℝ)) := by
  have hqPos := qConf_pos hN h0
  unfold smallBetaDecayRateLowerBound
  rw [show -((Nτ : ℝ) * -Real.log (qConf N β)) * (d : ℝ) = ((Nτ * d : ℕ) : ℝ) * Real.log (qConf N β) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log hqPos]

end SmallBetaConstants

/-! ### 2. Surface Polymers -/

section SurfacePolymers

variable {Plaq Link : Type*} [DecidableEq Plaq] [DecidableEq Link]

/-- A finite charged surface: a finite set of `(plaquette, nonzero ZMod N charge)` pairs. -/
abbrev SurfPoly (Plaq : Type*) (N : ℕ) := Finset (Plaq × ZMod N)

/-- Underlying plaquette support of a charged surface. -/
def surfSupp {N : ℕ} (γ : SurfPoly Plaq N) : Finset Plaq := γ.image Prod.fst

/-- Complex activity `∏_{(p, k) ∈ γ} r_k(β)` of a charged surface. -/
def surfActivity (N : ℕ) [NeZero N] (β : ℝ) (γ : SurfPoly Plaq N) : ℂ :=
  ∏ x ∈ γ, (znPlaqRatio N β x.2 : ℂ)

/-- Reflexive, symmetric polymer incompatibility on `SurfPoly Plaq N`. -/
def surfIncompat (nbrs : Plaq → Finset Plaq) {N : ℕ} (γ₁ γ₂ : SurfPoly Plaq N) : Prop :=
  γ₁ = γ₂ ∨ ∃ p₁ ∈ surfSupp γ₁, ∃ p₂ ∈ surfSupp γ₂, p₁ = p₂ ∨ p₂ ∈ nbrs p₁

instance instDecidableSurfIncompat (nbrs : Plaq → Finset Plaq) {N : ℕ} :
    DecidableRel (surfIncompat nbrs (N := N)) := fun _ _ => by unfold surfIncompat; infer_instance

lemma surfIncompat_refl (nbrs : Plaq → Finset Plaq) {N : ℕ} (γ : SurfPoly Plaq N) :
    surfIncompat nbrs γ γ := Or.inl rfl

lemma surfIncompat_symm {nbrs : Plaq → Finset Plaq} (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    {N : ℕ} (γ₁ γ₂ : SurfPoly Plaq N) (h : surfIncompat nbrs γ₁ γ₂) : surfIncompat nbrs γ₂ γ₁ := by
  rcases h with rfl | ⟨p₁, hp1, p₂, hp2, hEq | hAdj⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p₂, hp2, p₁, hp1, Or.inl hEq.symm⟩
  · exact Or.inr ⟨p₂, hp2, p₁, hp1, Or.inr ((hSymm p₁ p₂).mp hAdj)⟩

/-- Validity of a charged surface inside `Pset`: every entry lies in `Pset`, carries nonzero charge,
and each plaquette appears at most once. -/
def IsValidSurf {N : ℕ} (Pset : Finset Plaq) (γ : SurfPoly Plaq N) : Prop :=
  (∀ x ∈ γ, x.1 ∈ Pset ∧ x.2 ≠ 0) ∧ ∀ x ∈ γ, ∀ y ∈ γ, x.1 = y.1 → x.2 = y.2

instance instDecidableIsValidSurf {N : ℕ} (Pset : Finset Plaq) (γ : SurfPoly Plaq N) :
    Decidable (IsValidSurf Pset γ) := by unfold IsValidSurf; infer_instance

lemma card_surfSupp_eq {N : ℕ} {Pset : Finset Plaq} {γ : SurfPoly Plaq N} (hV : IsValidSurf Pset γ) :
    (surfSupp γ).card = γ.card :=
  Finset.card_image_of_injOn fun x hx y hy hEq => Prod.ext hEq (hV.2 x hx y hy hEq)

omit [DecidableEq Plaq] in
lemma norm_surfActivity_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {Pset : Finset Plaq} {γ : SurfPoly Plaq N} (hV : IsValidSurf Pset γ) :
    ‖surfActivity N β γ‖ ≤ (Real.exp β - 1) ^ γ.card := by
  unfold surfActivity
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun x hx => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_znPlaqRatio_le_exp_sub_one hN hβ (hV.1 x hx).2

/-- Closed connected surface polymers supported in `Pset` satisfying `∂γ = 0` on `Lfree`. -/
def closedPolys (nbrs : Plaq → Finset Plaq) (Pset : Finset Plaq) (Lfree : Finset Link)
    (inc : Plaq → Link → ℤ) (N : ℕ) [NeZero N] : Finset (SurfPoly Plaq N) := by
  classical
  exact (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.filter fun γ =>
    γ.Nonempty ∧ IsValidSurf Pset γ ∧
    (∀ p ∈ surfSupp γ, ∀ q ∈ surfSupp γ, Relation.ReflTransGen (adjIn nbrs (surfSupp γ)) p q) ∧
    (∀ e ∈ Lfree, ∑ x ∈ γ, (inc x.1 e : ZMod N) * x.2 = 0)

/-- Open source clusters touching `P_J` and satisfying `∂κ₀ + J = 0` on `Lfree`. -/
def openClusters (nbrs : Plaq → Finset Plaq) (Pset : Finset Plaq) (Lfree : Finset Link)
    (inc : Plaq → Link → ℤ) (P_J : Finset Plaq) (N : ℕ) [NeZero N] (J : Link → ZMod N) :
    Finset (SurfPoly Plaq N) := by
  classical
  exact (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.filter fun κ₀ =>
    IsValidSurf Pset κ₀ ∧
    (∀ p ∈ surfSupp κ₀, ∃ r ∈ surfSupp κ₀, r ∈ P_J ∧
      Relation.ReflTransGen (adjIn nbrs (surfSupp κ₀)) r p) ∧
    (∀ e ∈ Lfree, (∑ x ∈ κ₀, (inc x.1 e : ZMod N) * x.2) + J e = 0)

/-- Closed polymers incompatible with the source region `P_J` or an open cluster `κ₀`. -/
def exclPolys (nbrs : Plaq → Finset Plaq) {N : ℕ}
    (Λ : Finset (SurfPoly Plaq N)) (P_J : Finset Plaq) (κ₀ : SurfPoly Plaq N) :
    Finset (SurfPoly Plaq N) :=
  Λ.filter fun γ => (∃ q ∈ surfSupp γ, q ∈ P_J) ∨
    (∃ p ∈ surfSupp κ₀, ∃ q ∈ surfSupp γ, p = q ∨ q ∈ nbrs p)

end SurfacePolymers

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
