/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11Haar
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11GKCore

/-!
# Canonical Admissible `(𝔰𝔲(1, 1), U(1))`-Module on `U(1)`-Finite Vectors

Given ANY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SU(1, 1)`, proves automatic Gårding smoothness of `SU11KFinite U` and packages `H, Ep, Em` into
the canonical admissible `(𝔰𝔲(1, 1), U(1))`-module `su11IrredToGKModule U hU hirr`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology SU11HaarScope
open scoped Matrix InnerProductSpace ContDiff SU11HaarScope
noncomputable section

section SU11GKConstruction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebraic `U(1)`-finite subspace `H_K = span_ℂ (⋃ k, su11WeightSpace U k)` of `(H, U)`. -/
def SU11KFinite (U : SU11 →* (H →ₗᵢ[ℂ] H)) : Submodule ℂ H :=
  Submodule.span ℂ (⋃ k : ℤ, (su11WeightSpace U k : Set H))

/-- The Gårding smooth subspace spanned by all `gardingOp su11Haar SU11.subtype U Φ u` with
`Φ ∈ C_c^∞(Mat2, ℂ)`. -/
def SU11GardingSmooth (U : SU11 →* (H →ₗᵢ[ℂ] H)) : Submodule ℂ H :=
  Submodule.span ℂ {w : H | ∃ (Φ : Mat2 → ℂ) (u : H),
    ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ w = gardingOp su11Haar SU11.subtype U Φ u}

lemma su11GardingSmooth_hasDerivAt (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    {γ : ℝ → SU11} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (γ t).1)
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (γ t).1) X 0)
    {v : H} (hv : v ∈ SU11GardingSmooth U) :
    (∀ t₀ : ℝ, HasDerivAt (fun t : ℝ => U (γ t) v) (U (γ t₀) (oneParamDeriv U γ v)) t₀) ∧
    oneParamDeriv U γ v ∈ SU11GardingSmooth U := by
  have hmain : ∀ w ∈ SU11GardingSmooth U,
      ∃ dw ∈ SU11GardingSmooth U, ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ => U (γ t) w) (U (γ t₀) dw) t₀ := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨Φ, u, hΦ_cd, hΦ_supp, rfl⟩
      refine ⟨gardingOp su11Haar SU11.subtype U (matLeftDeriv X Φ) u,
        Submodule.subset_span ⟨matLeftDeriv X Φ, u, contDiff_matLeftDeriv X hΦ_cd,
          hasCompactSupport_matLeftDeriv X hΦ_supp, rfl⟩,
        fun t₀ => hasDerivAt_gardingOp_curve su11Haar SU11.subtype isClosedEmbedding_su11ToMat2
          U hU hγ0 hγ_add hγ_cd hγ_deriv hΦ_cd hΦ_supp u t₀⟩
    · refine ⟨0, Submodule.zero_mem _, fun t₀ => ?_⟩
      simp only [map_zero]; exact hasDerivAt_const t₀ (0 : H)
    · rintro x y _ _ ⟨dx, hdx_m, hdx⟩ ⟨dy, hdy_m, hdy⟩
      refine ⟨dx + dy, Submodule.add_mem _ hdx_m hdy_m, fun t₀ => ?_⟩
      simp only [map_add]; exact (hdx t₀).fun_add (hdy t₀)
    · rintro c x _ ⟨dx, hdx_m, hdx⟩
      refine ⟨c • dx, Submodule.smul_mem _ c hdx_m, fun t₀ => ?_⟩
      simp only [map_smul]; exact (hdx t₀).const_smul c
  obtain ⟨dw, hdw_m, hdw⟩ := hmain v hv
  have hdw_eq : oneParamDeriv U γ v = dw := by
    have h0 := hdw 0; rw [hγ0, map_one] at h0; exact h0.deriv
  rw [hdw_eq]; exact ⟨hdw, hdw_m⟩

lemma su11GardingSmooth_hasDerivAt_zero (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    {γ : ℝ → SU11} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (γ t).1)
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (γ t).1) X 0)
    {v : H} (hv : v ∈ SU11GardingSmooth U) :
    HasDerivAt (fun t : ℝ => U (γ t) v) (oneParamDeriv U γ v) 0 := by
  have h := (su11GardingSmooth_hasDerivAt U hU hγ0 hγ_add hγ_cd hγ_deriv hv).1 0
  rw [hγ0, map_one] at h; exact h

/-- `oneParamDeriv U γ` packaged as a `ℂ`-linear endomorphism of `SU11GardingSmooth U`. -/
def su11DerivLM (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    {γ : ℝ → SU11} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (γ t).1)
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (γ t).1) X 0) :
    SU11GardingSmooth U →ₗ[ℂ] SU11GardingSmooth U where
  toFun v := ⟨oneParamDeriv U γ v.1, (su11GardingSmooth_hasDerivAt U hU hγ0 hγ_add hγ_cd hγ_deriv v.2).2⟩
  map_add' u v := Subtype.ext <| by
    have hu := su11GardingSmooth_hasDerivAt_zero U hU hγ0 hγ_add hγ_cd hγ_deriv u.2
    have hv := su11GardingSmooth_hasDerivAt_zero U hU hγ0 hγ_add hγ_cd hγ_deriv v.2
    have hsum : HasDerivAt (fun t : ℝ => U (γ t) (u.1 + v.1)) (oneParamDeriv U γ u.1 + oneParamDeriv U γ v.1) 0 := by
      simpa only [map_add] using hu.fun_add hv
    exact hsum.deriv
  map_smul' c v := Subtype.ext <| by
    have hv := su11GardingSmooth_hasDerivAt_zero U hU hγ0 hγ_add hγ_cd hγ_deriv v.2
    have hsm : HasDerivAt (fun t : ℝ => U (γ t) (c • v.1)) (c • oneParamDeriv U γ v.1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => c • U (γ t) v.1) (c • oneParamDeriv U γ v.1) 0 :=
        ((c • (1 : H →L[ℂ] H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
      simpa only [map_smul] using h1
    exact hsm.deriv

/-- Automatic Gårding smoothness of every `U(1)`-finite vector in an irreducible `SU(1, 1)` rep. -/
theorem su11KFinite_le_gardingSmooth (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) :
    SU11KFinite U ≤ SU11GardingSmooth U := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨_, ⟨k, rfl⟩, hw⟩
  have : FiniteDimensional ℂ (su11WeightSpace U k) := (su11_irred_weightSpace_finrank_le_one U hU hirr k).1
  have hpres : ∀ (ε : ℝ) (hε : 0 < ε) (x : H), x ∈ su11WeightSpace U k →
      gardingOp su11Haar SU11.subtype U (fun A => (matBump ε hε A : ℂ)) x ∈ su11WeightSpace U k := by
    intro ε hε x hx θ
    have hinv : (su11Rot θ)⁻¹ = su11Rot (-θ) :=
      (eq_inv_of_mul_eq_one_right (by rw [← su11Rot_add, add_neg_cancel, su11Rot_zero])).symm
    have hΦc : Continuous (fun A : Mat2 => (matBump ε hε A : ℂ)) :=
      Complex.continuous_ofReal.comp (contDiff_matBump ε hε).continuous
    have hΦs : HasCompactSupport (fun A : Mat2 => (matBump ε hε A : ℂ)) :=
      (hasCompactSupport_matBump ε hε).comp_left Complex.ofReal_zero
    have hcomm := gardingOp_comm_K su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU
      hΦc hΦs (k := su11Rot θ) (su11Rot_unitary θ)
      (by rw [hinv]; exact su11Haar_map_mul_right_rot (-θ))
      (fun A => congr_arg Complex.ofReal (matBump_conj_unitary ε hε _ A (su11Rot_unitary θ))) x
    rw [hcomm, hx θ]
    exact (gardingOpLM su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU hΦc hΦs).map_smul _ _
  obtain ⟨ε, hε, c, hΨ_cd, hΨ_supp, _, hrepr⟩ :=
    exists_garding_repr_of_finDim su11Haar SU11.subtype isClosedEmbedding_su11ToMat2
      U hU (su11WeightSpace U k) hpres
  obtain ⟨u, _, hu⟩ := hrepr w hw
  exact Submodule.subset_span ⟨fun A => ((c * matBump ε hε A : ℝ) : ℂ), u, hΨ_cd, hΨ_supp, hu.symm⟩

/-- Exact `𝔰𝔲(1, 1)` bracket relations on `SU11GardingSmooth U`. -/
lemma su11GardingSmooth_brackets (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (v : SU11GardingSmooth U) :
    let dR := su11DerivLM U hU su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt
    let dB1 := su11DerivLM U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt
    let dB2 := su11DerivLM U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
    dR (dB1 v) - dB1 (dR v) = dB2 v ∧
    dR (dB2 v) - dB2 (dR v) = -dB1 v ∧
    dB1 (dB2 v) - dB2 (dB1 v) = (-4 : ℂ) • dR v := by
  have hcomm_gen (γ₁ γ₂ γ₃ : ℝ → SU11) (X₁ X₂ X₃ : Mat2) (c : ℝ)
      (h10 : γ₁ 0 = 1) (h1a : ∀ s t, γ₁ (s + t) = γ₁ s * γ₁ t)
      (h1c : ContDiff ℝ ∞ fun t => matOfSL2C (γ₁ t).1) (h1d : HasDerivAt (fun t => matOfSL2C (γ₁ t).1) X₁ 0)
      (h20 : γ₂ 0 = 1) (h2a : ∀ s t, γ₂ (s + t) = γ₂ s * γ₂ t)
      (h2c : ContDiff ℝ ∞ fun t => matOfSL2C (γ₂ t).1) (h2d : HasDerivAt (fun t => matOfSL2C (γ₂ t).1) X₂ 0)
      (h30 : γ₃ 0 = 1) (h3a : ∀ s t, γ₃ (s + t) = γ₃ s * γ₃ t)
      (h3c : ContDiff ℝ ∞ fun t => matOfSL2C (γ₃ t).1) (h3d : HasDerivAt (fun t => matOfSL2C (γ₃ t).1) X₃ 0)
      (hbr : matComm X₁ X₂ = c • X₃) :
      let D₁ := su11DerivLM U hU h10 h1a h1c h1d
      let D₂ := su11DerivLM U hU h20 h2a h2c h2d
      let D₃ := su11DerivLM U hU h30 h3a h3c h3d
      D₁ (D₂ v) - D₂ (D₁ v) = (c : ℂ) • D₃ v := by
    dsimp only
    let D₁ := su11DerivLM U hU h10 h1a h1c h1d
    let D₂ := su11DerivLM U hU h20 h2a h2c h2d
    let D₃ := su11DerivLM U hU h30 h3a h3c h3d
    have hker : ∀ w (hw : w ∈ SU11GardingSmooth U),
        D₁ (D₂ ⟨w, hw⟩) - D₂ (D₁ ⟨w, hw⟩) = (c : ℂ) • D₃ ⟨w, hw⟩ := fun w hw =>
      Submodule.span_induction
        (by
          rintro _ ⟨Φ, u, hΦ_cd, hΦ_supp, rfl⟩
          apply Subtype.ext
          change oneParamDeriv U γ₁ (oneParamDeriv U γ₂ (gardingOp su11Haar SU11.subtype U Φ u)) -
              oneParamDeriv U γ₂ (oneParamDeriv U γ₁ (gardingOp su11Haar SU11.subtype U Φ u)) =
            (c : ℂ) • oneParamDeriv U γ₃ (gardingOp su11Haar SU11.subtype U Φ u)
          rw [oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h20 h2a h2c h2d hΦ_cd hΦ_supp u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h10 h1a h1c h1d
              (contDiff_matLeftDeriv X₂ hΦ_cd) (hasCompactSupport_matLeftDeriv X₂ hΦ_supp) u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h10 h1a h1c h1d hΦ_cd hΦ_supp u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h20 h2a h2c h2d
              (contDiff_matLeftDeriv X₁ hΦ_cd) (hasCompactSupport_matLeftDeriv X₁ hΦ_supp) u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h30 h3a h3c h3d hΦ_cd hΦ_supp u]
          have hsub : gardingOp su11Haar SU11.subtype U (matLeftDeriv X₁ (matLeftDeriv X₂ Φ)) u -
              gardingOp su11Haar SU11.subtype U (matLeftDeriv X₂ (matLeftDeriv X₁ Φ)) u =
              gardingOp su11Haar SU11.subtype U
                (fun A => matLeftDeriv X₁ (matLeftDeriv X₂ Φ) A - matLeftDeriv X₂ (matLeftDeriv X₁ Φ) A) u := by
            simp only [gardingOp, sub_smul]
            exact (integral_sub
              (integrable_garding_integrand su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU
                (contDiff_matLeftDeriv X₁ (contDiff_matLeftDeriv X₂ hΦ_cd)).continuous
                (hasCompactSupport_matLeftDeriv X₁ (hasCompactSupport_matLeftDeriv X₂ hΦ_supp)) u)
              (integrable_garding_integrand su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU
                (contDiff_matLeftDeriv X₂ (contDiff_matLeftDeriv X₁ hΦ_cd)).continuous
                (hasCompactSupport_matLeftDeriv X₂ (hasCompactSupport_matLeftDeriv X₁ hΦ_supp)) u)).symm
          rw [hsub, show (fun A => matLeftDeriv X₁ (matLeftDeriv X₂ Φ) A - matLeftDeriv X₂ (matLeftDeriv X₁ Φ) A) =
              fun A => (c : ℂ) * matLeftDeriv X₃ Φ A from funext fun A => by
                rw [matLeftDeriv_comm X₁ X₂ hΦ_cd A, hbr, matLeftDeriv_smul_left],
            gardingOp_smul_phi])
        (by change D₁ (D₂ 0) - D₂ (D₁ 0) = (c : ℂ) • D₃ 0; simp)
        (fun a b ha hb iha ihb => by
          have hadd : (⟨a + b, Submodule.add_mem _ ha hb⟩ : SU11GardingSmooth U) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hadd, map_add, map_add, map_add, map_add, map_add, smul_add]
          calc _ = (D₁ (D₂ ⟨a, ha⟩) - D₂ (D₁ ⟨a, ha⟩)) + (D₁ (D₂ ⟨b, hb⟩) - D₂ (D₁ ⟨b, hb⟩)) := by abel
            _ = _ := by rw [iha, ihb])
        (fun a x hx ihx => by
          have hsm : (⟨a • x, Submodule.smul_mem _ a hx⟩ : SU11GardingSmooth U) = a • ⟨x, hx⟩ := rfl
          rw [hsm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ihx, smul_comm]) hw
    exact hker v.1 v.2
  refine ⟨?_, ?_, ?_⟩
  · simpa using hcomm_gen su11Rot su11Boost su11BoostY su11MatRot su11MatB1 su11MatB2 1
      su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt
      su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt
      su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
      (by rw [one_smul]; exact matComm_su11MatRot_B1)
  · simpa using hcomm_gen su11Rot su11BoostY su11Boost su11MatRot su11MatB2 su11MatB1 (-1)
      su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt
      su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
      su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt matComm_su11MatRot_B2
  · simpa using hcomm_gen su11Boost su11BoostY su11Rot su11MatB1 su11MatB2 su11MatRot (-4)
      su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt
      su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
      su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt matComm_su11MatB1_B2

/-- Exact weight-shift property on `su11WeightSpace U k`: `H` acts by `k/2`, `Ep` maps into
`su11WeightSpace U (k + 2)`, and `Em` maps into `su11WeightSpace U (k - 2)`. -/
lemma su11WeightSpace_ladder_mem (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) {k : ℤ} {w : H} (hw : w ∈ su11WeightSpace U k) :
    (-I) • oneParamDeriv U su11Rot w = (((k : ℝ) / 2 : ℝ) : ℂ) • w ∧
    ((1 / 2 : ℂ) • (oneParamDeriv U su11Boost w - I • oneParamDeriv U su11BoostY w)) ∈ su11WeightSpace U (k + 2) ∧
    ((1 / 2 : ℂ) • (oneParamDeriv U su11Boost w + I • oneParamDeriv U su11BoostY w)) ∈ su11WeightSpace U (k - 2) := by
  have hw_sm : w ∈ SU11GardingSmooth U :=
    su11KFinite_le_gardingSmooth U hU hirr (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hw⟩))
  have hH : (-I) • oneParamDeriv U su11Rot w = (((k : ℝ) / 2 : ℝ) : ℂ) • w := by
    have hcurve : (fun θ : ℝ => U (su11Rot θ) w) = fun θ => Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • w :=
      funext hw
    have hd : HasDerivAt (fun θ : ℝ => Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • w)
        ((I * (((k : ℝ) / 2 : ℝ) : ℂ)) • w) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) (I * (((k : ℝ) / 2 : ℝ) : ℂ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((k : ℝ) / 2)).ofReal_comp.const_mul I
      simpa [Complex.exp_zero] using h1.cexp.smul_const w
    have hrot : oneParamDeriv U su11Rot w = (I * (((k : ℝ) / 2 : ℝ) : ℂ)) • w := by
      unfold oneParamDeriv; rw [hcurve]; exact hd.deriv
    rw [hrot, smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hconj_boost (θ : ℝ) :
      U (su11Rot θ) (oneParamDeriv U su11Boost w) =
        Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) •
          (((Real.cos θ : ℝ) : ℂ) • oneParamDeriv U su11Boost w +
            ((Real.sin θ : ℝ) : ℂ) • oneParamDeriv U su11BoostY w) := by
    let γθ : ℝ → SU11 := fun t => su11Rot θ * su11Boost t * su11Rot (-θ)
    have hγθ0 : γθ 0 = 1 := by simp [γθ, su11Boost_zero, ← su11Rot_add, su11Rot_zero]
    have hγθ_add (s t : ℝ) : γθ (s + t) = γθ s * γθ t := by
      simp only [γθ, su11Boost_add]
      have hi : su11Rot (-θ) * su11Rot θ = 1 := by rw [← su11Rot_add, neg_add_cancel, su11Rot_zero]
      calc su11Rot θ * (su11Boost s * su11Boost t) * su11Rot (-θ)
          = su11Rot θ * su11Boost s * (su11Rot (-θ) * su11Rot θ) * su11Boost t * su11Rot (-θ) := by rw [hi]; group
        _ = _ := by group
    have hγθ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (γθ t).1 := by
      have heq : (fun t : ℝ => matOfSL2C (γθ t).1) = fun t =>
          matMul (matMul (matOfSL2C (su11Rot θ).1) (matOfSL2C (su11Boost t).1)) (matOfSL2C (su11Rot (-θ)).1) :=
        funext fun t => by simp only [γθ, Subgroup.coe_mul, matOfSL2C_mul]
      rw [heq]; exact (matRightMulCLM _).contDiff.comp ((matLeftMulCLM _).contDiff.comp su11Boost_contDiff)
    have hγθ_mat : HasDerivAt (fun t : ℝ => matOfSL2C (γθ t).1)
        (Real.cos θ • su11MatB1 + Real.sin θ • su11MatB2) 0 := by
      have heq : (fun t : ℝ => matOfSL2C (γθ t).1) = fun t =>
          matMul (matMul (matOfSL2C (su11Rot θ).1) (matOfSL2C (su11Boost t).1)) (matOfSL2C (su11Rot (-θ)).1) :=
        funext fun t => by simp only [γθ, Subgroup.coe_mul, matOfSL2C_mul]
      rw [heq]
      have hderiv := ((matRightMulCLM (matOfSL2C (su11Rot (-θ)).1)).comp
        (matLeftMulCLM (matOfSL2C (su11Rot θ).1))).hasFDerivAt.comp_hasDerivAt 0 su11Boost_hasDerivAt
      have hmat_eq : ((matRightMulCLM (matOfSL2C (su11Rot (-θ)).1)).comp
          (matLeftMulCLM (matOfSL2C (su11Rot θ).1))) su11MatB1 =
          Real.cos θ • su11MatB1 + Real.sin θ • su11MatB2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matLeftMulCLM, matRightMulCLM, matMul, matOfSL2C, su11Rot, su11MatB1, su11MatB2,
            Complex.real_smul, ← Complex.exp_add]
        · rw [show (θ : ℂ) / 2 * I + -(-(θ : ℂ) / 2 * I) = (θ : ℂ) * I by ring, Complex.exp_mul_I]
        · rw [show -((θ : ℂ) / 2 * I) + -(θ : ℂ) / 2 * I = (-(θ : ℂ)) * I by ring,
            Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      rwa [← hmat_eq]
    let Dθ := su11DerivLM U hU hγθ0 hγθ_add hγθ_cd hγθ_mat
    let DB1 := su11DerivLM U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt
    let DB2 := su11DerivLM U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
    have hγθ_lin : ∀ x (hx : x ∈ SU11GardingSmooth U),
        Dθ ⟨x, hx⟩ = ((Real.cos θ : ℝ) : ℂ) • DB1 ⟨x, hx⟩ + ((Real.sin θ : ℝ) : ℂ) • DB2 ⟨x, hx⟩ := fun x hx =>
      Submodule.span_induction
        (by
          rintro _ ⟨Φ, u, hΦ_cd, hΦ_supp, rfl⟩
          apply Subtype.ext
          change oneParamDeriv U γθ (gardingOp su11Haar SU11.subtype U Φ u) =
            ((Real.cos θ : ℝ) : ℂ) • oneParamDeriv U su11Boost (gardingOp su11Haar SU11.subtype U Φ u) +
            ((Real.sin θ : ℝ) : ℂ) • oneParamDeriv U su11BoostY (gardingOp su11Haar SU11.subtype U Φ u)
          rw [oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU hγθ0 hγθ_add hγθ_cd hγθ_mat hΦ_cd hΦ_supp u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt hΦ_cd hΦ_supp u,
            oneParamDeriv_gardingOp su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt hΦ_cd hΦ_supp u]
          have h1c : Continuous fun A : Mat2 => ((Real.cos θ : ℝ) : ℂ) * matLeftDeriv su11MatB1 Φ A :=
            continuous_const.mul (contDiff_matLeftDeriv su11MatB1 hΦ_cd).continuous
          have h1s : HasCompactSupport fun A : Mat2 => ((Real.cos θ : ℝ) : ℂ) * matLeftDeriv su11MatB1 Φ A :=
            (hasCompactSupport_matLeftDeriv su11MatB1 hΦ_supp).mul_left
          have h2c : Continuous fun A : Mat2 => ((Real.sin θ : ℝ) : ℂ) * matLeftDeriv su11MatB2 Φ A :=
            continuous_const.mul (contDiff_matLeftDeriv su11MatB2 hΦ_cd).continuous
          have h2s : HasCompactSupport fun A : Mat2 => ((Real.sin θ : ℝ) : ℂ) * matLeftDeriv su11MatB2 Φ A :=
            (hasCompactSupport_matLeftDeriv su11MatB2 hΦ_supp).mul_left
          rw [show matLeftDeriv (Real.cos θ • su11MatB1 + Real.sin θ • su11MatB2) Φ =
              fun A => ((Real.cos θ : ℝ) : ℂ) * matLeftDeriv su11MatB1 Φ A +
                ((Real.sin θ : ℝ) : ℂ) * matLeftDeriv su11MatB2 Φ A from
            funext fun A => by rw [matLeftDeriv_add_left, matLeftDeriv_smul_left, matLeftDeriv_smul_left],
            gardingOp_add_phi su11Haar SU11.subtype isClosedEmbedding_su11ToMat2 U hU h1c h1s h2c h2s u,
            gardingOp_smul_phi, gardingOp_smul_phi])
        (by change Dθ 0 = ((Real.cos θ : ℝ) : ℂ) • DB1 0 + ((Real.sin θ : ℝ) : ℂ) • DB2 0; simp)
        (fun a b ha hb iha ihb => by
          have hadd : (⟨a + b, Submodule.add_mem _ ha hb⟩ : SU11GardingSmooth U) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hadd, map_add, map_add, map_add, iha, ihb, smul_add, smul_add]; abel)
        (fun c a ha iha => by
          have hsm : (⟨c • a, Submodule.smul_mem _ c ha⟩ : SU11GardingSmooth U) = c • ⟨a, ha⟩ := rfl
          rw [hsm, map_smul, map_smul, map_smul, iha, smul_add, smul_comm c, smul_comm c]) hx
    have hL : HasDerivAt (fun t : ℝ => U (su11Rot θ) (U (su11Boost t) w))
        (U (su11Rot θ) (oneParamDeriv U su11Boost w)) 0 :=
      ((U (su11Rot θ)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (su11GardingSmooth_hasDerivAt_zero U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt hw_sm)
    have hR : HasDerivAt (fun t : ℝ => U (su11Rot θ) (U (su11Boost t) w))
        (Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • oneParamDeriv U γθ w) 0 := by
      have hfun : (fun t : ℝ => U (su11Rot θ) (U (su11Boost t) w)) =
          fun t => Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • U (γθ t) w := funext fun t => by
        rw [← map_smul, ← hw θ]
        change (U (su11Rot θ) * U (su11Boost t)) w = (U (γθ t) * U (su11Rot θ)) w
        rw [← map_mul, ← map_mul]; congr 1
        simp only [γθ, mul_assoc, ← su11Rot_add, neg_add_cancel, su11Rot_zero, mul_one]
      rw [hfun]
      exact (su11GardingSmooth_hasDerivAt_zero U hU hγθ0 hγθ_add hγθ_cd hγθ_mat hw_sm).const_smul _
    rw [hL.unique hR]
    change Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) • (Dθ ⟨w, hw_sm⟩).1 = _
    rw [congr_arg Subtype.val (hγθ_lin w hw_sm)]; rfl
  have hconj_boostY (θ : ℝ) :
      U (su11Rot θ) (oneParamDeriv U su11BoostY w) =
        Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) •
          (((-(Real.sin θ) : ℝ) : ℂ) • oneParamDeriv U su11Boost w +
            ((Real.cos θ : ℝ) : ℂ) • oneParamDeriv U su11BoostY w) := by
    have hY : oneParamDeriv U su11BoostY w =
        Complex.exp (-(I * (((k : ℝ) / 2 * (Real.pi / 2) : ℝ) : ℂ))) •
          U (su11Rot (Real.pi / 2)) (oneParamDeriv U su11Boost w) := by
      have h0 := hconj_boost (Real.pi / 2)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h0
      simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, zero_add] at h0
      rw [h0, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    calc U (su11Rot θ) (oneParamDeriv U su11BoostY w)
        = Complex.exp (-(I * (((k : ℝ) / 2 * (Real.pi / 2) : ℝ) : ℂ))) •
            U (su11Rot (θ + Real.pi / 2)) (oneParamDeriv U su11Boost w) := by
          conv_lhs => rw [hY]
          rw [map_smul]; congr 1
          change (U (su11Rot θ) * U (su11Rot (Real.pi / 2))) _ = _; rw [← map_mul, ← su11Rot_add]
      _ = Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) •
            (((-(Real.sin θ) : ℝ) : ℂ) • oneParamDeriv U su11Boost w +
              ((Real.cos θ : ℝ) : ℂ) • oneParamDeriv U su11BoostY w) := by
          rw [hconj_boost (θ + Real.pi / 2), smul_smul, ← Complex.exp_add,
            Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
          congr 2; push_cast; ring
  refine ⟨hH, fun θ => ?_, fun θ => ?_⟩
  · rw [map_smul, map_sub, map_smul, hconj_boost θ, hconj_boostY θ]
    have hphase : Complex.exp (I * (((((k + 2 : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) =
        Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) * (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hphase]
    set z : ℂ := Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))
    set c : ℂ := ((Real.cos θ : ℝ) : ℂ); set s : ℂ := ((Real.sin θ : ℝ) : ℂ)
    set b1 : H := oneParamDeriv U su11Boost w; set b2 : H := oneParamDeriv U su11BoostY w
    have hneg_s : ((-(Real.sin θ) : ℝ) : ℂ) = -s := Complex.ofReal_neg _
    have hc1 : (1 / 2 : ℂ) * (z * c) - (1 / 2 : ℂ) * (I * (z * (-s))) = z * (c + s * I) * (1 / 2 : ℂ) := by ring
    have hc2 : (1 / 2 : ℂ) * (z * s) - (1 / 2 : ℂ) * (I * (z * c)) = -(z * (c + s * I) * (1 / 2 : ℂ) * I) := by
      linear_combination (1 / 2 : ℂ) * z * s * Complex.I_sq
    calc (1 / 2 : ℂ) • (z • (c • b1 + s • b2) - I • z • (((-(Real.sin θ) : ℝ) : ℂ) • b1 + c • b2))
        = ((1 / 2 : ℂ) * (z * c) - (1 / 2 : ℂ) * (I * (z * (-s)))) • b1 +
          ((1 / 2 : ℂ) * (z * s) - (1 / 2 : ℂ) * (I * (z * c))) • b2 := by
            rw [hneg_s]; module
      _ = (z * (c + s * I) * (1 / 2 : ℂ)) • b1 + (-(z * (c + s * I) * (1 / 2 : ℂ) * I)) • b2 := by rw [hc1, hc2]
      _ = (z * (c + s * I)) • (1 / 2 : ℂ) • (b1 - I • b2) := by module
  · rw [map_smul, map_add, map_smul, hconj_boost θ, hconj_boostY θ]
    have hphase : Complex.exp (I * (((((k - 2 : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) =
        Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ)) * (((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin,
        show Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * I = Complex.exp ((-(θ : ℂ)) * I) by
          rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hphase]
    set z : ℂ := Complex.exp (I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))
    set c : ℂ := ((Real.cos θ : ℝ) : ℂ); set s : ℂ := ((Real.sin θ : ℝ) : ℂ)
    set b1 : H := oneParamDeriv U su11Boost w; set b2 : H := oneParamDeriv U su11BoostY w
    have hneg_s : ((-(Real.sin θ) : ℝ) : ℂ) = -s := Complex.ofReal_neg _
    have hc1 : (1 / 2 : ℂ) * (z * c) + (1 / 2 : ℂ) * (I * (z * (-s))) = z * (c - s * I) * (1 / 2 : ℂ) := by ring
    have hc2 : (1 / 2 : ℂ) * (z * s) + (1 / 2 : ℂ) * (I * (z * c)) = z * (c - s * I) * (1 / 2 : ℂ) * I := by
      linear_combination (1 / 2 : ℂ) * z * s * Complex.I_sq
    calc (1 / 2 : ℂ) • (z • (c • b1 + s • b2) + I • z • (((-(Real.sin θ) : ℝ) : ℂ) • b1 + c • b2))
        = ((1 / 2 : ℂ) * (z * c) + (1 / 2 : ℂ) * (I * (z * (-s)))) • b1 +
          ((1 / 2 : ℂ) * (z * s) + (1 / 2 : ℂ) * (I * (z * c))) • b2 := by
            rw [hneg_s]; module
      _ = (z * (c - s * I) * (1 / 2 : ℂ)) • b1 + (z * (c - s * I) * (1 / 2 : ℂ) * I) • b2 := by rw [hc1, hc2]
      _ = (z * (c - s * I)) • (1 / 2 : ℂ) • (b1 + I • b2) := by module

private lemma su11KFinite_rot_eigen_iff (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (k : ℤ) {v : H} (hv : v ∈ SU11KFinite U) :
    (-I) • oneParamDeriv U su11Rot v = (((k : ℝ) / 2 : ℝ) : ℂ) • v ↔ v ∈ su11WeightSpace U k := by
  let dR := su11DerivLM U hU su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt
  have hsm : SU11KFinite U ≤ SU11GardingSmooth U := su11KFinite_le_gardingSmooth U hU hirr
  constructor
  · intro hHv
    have hdecomp : ∃ (s : Finset ℤ) (w : ℤ → H), (∀ j ∈ s, w j ∈ su11WeightSpace U j) ∧ v = ∑ j ∈ s, w j :=
      Submodule.span_induction (p := fun y _ => ∃ (s : Finset ℤ) (w : ℤ → H),
          (∀ j ∈ s, w j ∈ su11WeightSpace U j) ∧ y = ∑ j ∈ s, w j)
        (by rintro y ⟨_, ⟨j, rfl⟩, hy⟩; exact ⟨{j}, fun _ => y, by simpa using hy, by simp⟩)
        ⟨∅, fun _ => 0, by simp, by simp⟩
        (by rintro a b _ _ ⟨sa, wa, hwa, rfl⟩ ⟨sb, wb, hwb, rfl⟩
            refine ⟨sa ∪ sb, fun j => (if j ∈ sa then wa j else 0) + (if j ∈ sb then wb j else 0),
              fun j _ => Submodule.add_mem _ (by split_ifs with h; exact hwa j h; exact Submodule.zero_mem _)
                (by split_ifs with h; exact hwb j h; exact Submodule.zero_mem _), ?_⟩
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
              Finset.union_inter_cancel_right])
        (by rintro c a _ ⟨sa, wa, hwa, rfl⟩
            exact ⟨sa, fun j => c • wa j, fun j hj => Submodule.smul_mem _ c (hwa j hj), Finset.smul_sum⟩) hv
    obtain ⟨s, w, hw_mem, rfl⟩ := hdecomp
    have hact : (-I) • oneParamDeriv U su11Rot (∑ j ∈ s, w j) =
        ∑ j ∈ s, (((j : ℝ) / 2 : ℝ) : ℂ) • w j := by
      let f : ℤ → SU11GardingSmooth U := fun j =>
        if hj : j ∈ s then ⟨w j, hsm (Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, hw_mem j hj⟩))⟩ else 0
      have hsum_val : (∑ j ∈ s, f j : SU11GardingSmooth U).1 = ∑ j ∈ s, w j := by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun j hj => by simp [f, hj]
      have h1 : ((-I) • dR (∑ j ∈ s, f j) : SU11GardingSmooth U).1 =
          ∑ j ∈ s, (((j : ℝ) / 2 : ℝ) : ℂ) • w j := by
        rw [map_sum, Finset.smul_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j hj => ?_
        change (-I) • oneParamDeriv U su11Rot (f j).1 = _
        simp only [f, dif_pos hj]
        exact (su11WeightSpace_ladder_mem U hU hirr (hw_mem j hj)).1
      change (-I) • oneParamDeriv U su11Rot (∑ j ∈ s, f j).1 = _ at h1
      rwa [hsum_val] at h1
    rw [hact] at hHv
    have hzero : ∀ j ∈ s, j ≠ k → w j = 0 := fun j hj hjk => by
      have hin : ⟪w j, ∑ m ∈ s, (((m : ℝ) / 2 : ℝ) : ℂ) • w m⟫_ℂ =
          ⟪w j, (((k : ℝ) / 2 : ℝ) : ℂ) • ∑ m ∈ s, w m⟫_ℂ := congr_arg (⟪w j, ·⟫_ℂ) hHv
      rw [inner_sum, inner_smul_right, inner_sum] at hin
      have hL : ∑ m ∈ s, ⟪w j, (((m : ℝ) / 2 : ℝ) : ℂ) • w m⟫_ℂ = (((j : ℝ) / 2 : ℝ) : ℂ) * ⟪w j, w j⟫_ℂ := by
        rw [Finset.sum_eq_single j (fun m hm hmj => by
            rw [inner_smul_right, su11WeightSpace_orth (Ne.symm hmj) (hw_mem j hj) (hw_mem m hm), mul_zero])
          (fun h => absurd hj h), inner_smul_right]
      have hR : ∑ m ∈ s, ⟪w j, w m⟫_ℂ = ⟪w j, w j⟫_ℂ :=
        Finset.sum_eq_single j (fun m hm hmj => su11WeightSpace_orth (Ne.symm hmj) (hw_mem j hj) (hw_mem m hm))
          (fun h => absurd hj h)
      rw [hL, hR] at hin
      have hne : ((((j : ℝ) / 2 : ℝ) : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := fun h0 => hjk <| by
        have hr := Complex.ofReal_injective (sub_eq_zero.mp h0)
        exact_mod_cast (by linarith : (j : ℝ) = (k : ℝ))
      exact inner_self_eq_zero (𝕜 := ℂ) |>.mp ((mul_eq_zero.mp (by linear_combination hin)).resolve_left hne)
    by_cases hks : k ∈ s
    · rw [Finset.sum_eq_single k (fun j hj hjk => hzero j hj hjk) (fun h => absurd hks h)]
      exact hw_mem k hks
    · rw [Finset.sum_eq_zero fun j hj => hzero j hj (fun h => hks (h ▸ hj))]
      exact Submodule.zero_mem _
  · intro hwk; exact (su11WeightSpace_ladder_mem U hU hirr hwk).1

/-- **Canonical Admissible `(𝔰𝔲(1, 1), U(1))`-Module on `SU11KFinite U`:**
Built unconditionally from ANY strongly continuous topologically irreducible unitary
representation `(H, U)` of `SU(1, 1)`. -/
def su11IrredToGKModule (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) :
    SU11UnitaryGKModule (SU11KFinite U) :=
  let hsm : SU11KFinite U ≤ SU11GardingSmooth U := su11KFinite_le_gardingSmooth U hU hirr
  let dR := su11DerivLM U hU su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt
  let dB1 := su11DerivLM U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt
  let dB2 := su11DerivLM U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt
  let Hsm : SU11GardingSmooth U →ₗ[ℂ] SU11GardingSmooth U := (-I) • dR
  let Epsm : SU11GardingSmooth U →ₗ[ℂ] SU11GardingSmooth U := (1 / 2 : ℂ) • (dB1 - I • dB2)
  let Emsm : SU11GardingSmooth U →ₗ[ℂ] SU11GardingSmooth U := (1 / 2 : ℂ) • (dB1 + I • dB2)
  let mkOp (L : SU11GardingSmooth U →ₗ[ℂ] SU11GardingSmooth U)
      (hL : ∀ (k : ℤ) (x : H) (hx : x ∈ su11WeightSpace U k),
        (L ⟨x, hsm (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hx⟩))⟩).1 ∈ SU11KFinite U) :
      SU11KFinite U →ₗ[ℂ] SU11KFinite U :=
    let hpres : ∀ v : SU11KFinite U, (L ⟨v.1, hsm v.2⟩).1 ∈ SU11KFinite U := fun v =>
      Submodule.span_induction
        (by rintro x ⟨_, ⟨k, rfl⟩, hx⟩; exact hL k x hx)
        (by change (L 0).1 ∈ SU11KFinite U; rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b ha hb iha ihb => by
          have hadd : (⟨a + b, hsm (Submodule.add_mem _ ha hb)⟩ : SU11GardingSmooth U) = ⟨a, hsm ha⟩ + ⟨b, hsm hb⟩ := rfl
          rw [hadd, map_add]; exact Submodule.add_mem _ iha ihb)
        (fun c a ha iha => by
          have hsc : (⟨c • a, hsm (Submodule.smul_mem _ c ha)⟩ : SU11GardingSmooth U) = c • ⟨a, hsm ha⟩ := rfl
          rw [hsc, map_smul]; exact Submodule.smul_mem _ c iha) v.2
    { toFun := fun v => ⟨(L ⟨v.1, hsm v.2⟩).1, hpres v⟩
      map_add' := fun u v => Subtype.ext <| by
        change (L (⟨u.1, hsm u.2⟩ + ⟨v.1, hsm v.2⟩)).1 = (L ⟨u.1, hsm u.2⟩).1 + (L ⟨v.1, hsm v.2⟩).1
        exact congr_arg Subtype.val (map_add L _ _)
      map_smul' := fun c v => Subtype.ext <| by
        change (L (c • ⟨v.1, hsm v.2⟩)).1 = c • (L ⟨v.1, hsm v.2⟩).1
        exact congr_arg Subtype.val (map_smul L c _) }
  let Hop := mkOp Hsm fun k x hx => by
    change (-I) • oneParamDeriv U su11Rot x ∈ SU11KFinite U
    rw [(su11WeightSpace_ladder_mem U hU hirr hx).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hx⟩))
  let Epop := mkOp Epsm fun k x hx =>
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨k + 2, (su11WeightSpace_ladder_mem U hU hirr hx).2.1⟩)
  let Emop := mkOp Emsm fun k x hx =>
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨k - 2, (su11WeightSpace_ladder_mem U hU hirr hx).2.2⟩)
  { H := Hop
    Ep := Epop
    Em := Emop
    H_herm := fun u v => by
      change ⟪u.1, (-I) • oneParamDeriv U su11Rot v.1⟫_ℂ = ⟪(-I) • oneParamDeriv U su11Rot u.1, v.1⟫_ℂ
      have hu := su11GardingSmooth_hasDerivAt_zero U hU su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt (hsm u.2)
      have hv := su11GardingSmooth_hasDerivAt_zero U hU su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt (hsm v.2)
      rw [inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg,
        inner_deriv_skew U su11Rot_zero hu hv]; ring
    Ep_adj := fun u v => by
      change ⟪u.1, (1 / 2 : ℂ) • (oneParamDeriv U su11Boost v.1 - I • oneParamDeriv U su11BoostY v.1)⟫_ℂ =
        -⟪(1 / 2 : ℂ) • (oneParamDeriv U su11Boost u.1 + I • oneParamDeriv U su11BoostY u.1), v.1⟫_ℂ
      have hu1 := su11GardingSmooth_hasDerivAt_zero U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt (hsm u.2)
      have hv1 := su11GardingSmooth_hasDerivAt_zero U hU su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt (hsm v.2)
      have hu2 := su11GardingSmooth_hasDerivAt_zero U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt (hsm u.2)
      have hv2 := su11GardingSmooth_hasDerivAt_zero U hU su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt (hsm v.2)
      have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_left, inner_add_left, inner_smul_left,
        inner_deriv_skew U su11Boost_zero hu1 hv1, inner_deriv_skew U su11BoostY_zero hu2 hv2,
        Complex.conj_I, hhalf]; ring
    comm_H_Ep := fun v => Subtype.ext <| by
      let x : SU11GardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Hsm (Epsm x) - Epsm (Hsm x)).1 = (Epsm x).1; refine congr_arg Subtype.val ?_
      have hbr := su11GardingSmooth_brackets U hU x
      have h1 : dR (dB1 x) = dB1 (dR x) + dB2 x := eq_add_of_sub_eq' hbr.1
      have h2 : dR (dB2 x) = dB2 (dR x) - dB1 x := by rw [eq_add_of_sub_eq' hbr.2.1]; abel
      have hi2 : (-I) * (1 / 2 : ℂ) * I = (1 / 2 : ℂ) := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
      simp only [Hsm, Epsm, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]; rw [h1, h2]
      calc (1 / 2 : ℂ) • ((-I) • (dB1 (dR x) + dB2 x) - I • (-I) • (dB2 (dR x) - dB1 x)) -
            (-I) • (1 / 2 : ℂ) • (dB1 (dR x) - I • dB2 (dR x))
          = ((-I) * (1 / 2 : ℂ) * I) • dB1 x + ((-I) * (1 / 2 : ℂ)) • dB2 x := by module
        _ = (1 / 2 : ℂ) • (dB1 x - I • dB2 x) := by rw [hi2]; module
    comm_H_Em := fun v => Subtype.ext <| by
      let x : SU11GardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Hsm (Emsm x) - Emsm (Hsm x)).1 = (-Emsm x).1; refine congr_arg Subtype.val ?_
      have hbr := su11GardingSmooth_brackets U hU x
      have h1 : dR (dB1 x) = dB1 (dR x) + dB2 x := eq_add_of_sub_eq' hbr.1
      have h2 : dR (dB2 x) = dB2 (dR x) - dB1 x := by rw [eq_add_of_sub_eq' hbr.2.1]; abel
      have hi2 : (-I) * (1 / 2 : ℂ) * I = (1 / 2 : ℂ) := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
      simp only [Hsm, Emsm, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add]; rw [h1, h2]
      calc (1 / 2 : ℂ) • ((-I) • (dB1 (dR x) + dB2 x) + I • (-I) • (dB2 (dR x) - dB1 x)) -
            (-I) • (1 / 2 : ℂ) • (dB1 (dR x) + I • dB2 (dR x))
          = (-((-I) * (1 / 2 : ℂ) * I)) • dB1 x + ((-I) * (1 / 2 : ℂ)) • dB2 x := by module
        _ = -((1 / 2 : ℂ) • (dB1 x + I • dB2 x)) := by rw [hi2]; module
    comm_Ep_Em := fun v => Subtype.ext <| by
      let x : SU11GardingSmooth U := ⟨v.1, hsm v.2⟩
      change (Epsm (Emsm x) - Emsm (Epsm x)).1 = ((2 : ℂ) • Hsm x).1; refine congr_arg Subtype.val ?_
      have h3 : dB1 (dB2 x) = dB2 (dB1 x) + (-4 : ℂ) • dR x := eq_add_of_sub_eq' (su11GardingSmooth_brackets U hU x).2.2
      simp only [Hsm, Epsm, Emsm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map_smul, map_add, map_sub]; rw [h3]; module
    weight_span := eq_top_iff.mpr fun v _ =>
      Submodule.span_induction
        (p := fun x hx => (⟨x, hx⟩ : SU11KFinite U) ∈ Submodule.span ℂ
          {w : SU11KFinite U | ∃ k : ℤ, Hop w = (((k : ℝ) / 2 : ℝ) : ℂ) • w})
        (by rintro y ⟨_, ⟨k, rfl⟩, hy⟩
            exact Submodule.subset_span ⟨k, Subtype.ext (su11WeightSpace_ladder_mem U hU hirr hy).1⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ iha ihb => Submodule.add_mem _ iha ihb)
        (fun c _ _ iha => Submodule.smul_mem _ c iha) v.2
    weight_finDim := fun k => by
      have : FiniteDimensional ℂ (su11WeightSpace U k) := (su11_irred_weightSpace_finrank_le_one U hU hirr k).1
      let f : LinearMap.ker (Hop - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)) →ₗ[ℂ] su11WeightSpace U k :=
        { toFun := fun v => ⟨v.1.1, (su11KFinite_rot_eigen_iff U hU hirr k v.1.2).mp (congr_arg Subtype.val (sub_eq_zero.mp v.2))⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact FiniteDimensional.of_injective f fun u v huv =>
        Subtype.ext (Subtype.ext (congr_arg (Subtype.val : su11WeightSpace U k → H) huv)) }

lemma su11IrredToGKModule_weightSpace_iff (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (k : ℤ) (v : SU11KFinite U) :
    v ∈ (su11IrredToGKModule U hU hirr).weightSpace k ↔ v.1 ∈ su11WeightSpace U k := by
  rw [(su11IrredToGKModule U hU hirr).mem_weightSpace]
  exact ⟨fun hv => (su11KFinite_rot_eigen_iff U hU hirr k v.2).mp (congr_arg Subtype.val hv),
    fun hv => Subtype.ext ((su11KFinite_rot_eigen_iff U hU hirr k v.2).mpr hv)⟩

lemma su11IrredToGKModule_Ep_add_Em (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (v : SU11KFinite U) :
    ((su11IrredToGKModule U hU hirr).Ep v + (su11IrredToGKModule U hU hirr).Em v).1 =
      oneParamDeriv U su11Boost v.1 := by
  change (1 / 2 : ℂ) • (oneParamDeriv U su11Boost v.1 - I • oneParamDeriv U su11BoostY v.1) +
    (1 / 2 : ℂ) • (oneParamDeriv U su11Boost v.1 + I • oneParamDeriv U su11BoostY v.1) = _
  module

lemma su11IrredToGKModule_hasDerivAt_boost (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (v : SU11KFinite U) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (su11Boost t) v.1)
      (U (su11Boost t₀) ((su11IrredToGKModule U hU hirr).Ep v + (su11IrredToGKModule U hU hirr).Em v).1) t₀ := by
  rw [su11IrredToGKModule_Ep_add_Em]
  exact (su11GardingSmooth_hasDerivAt U hU su11Boost_zero su11Boost_add su11Boost_contDiff
    su11Boost_hasDerivAt (su11KFinite_le_gardingSmooth U hU hirr v.2)).1 t₀

end SU11GKConstruction

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
