/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracBoostKMS4D

/-!
# Master Bundle: 4D Free Massive Dirac Bisognano–Wichmann Theorem, Fermionic Klein Twist, Twisted Haag Wedge Duality & `β = 2π` Boost KMS Condition

Bundles the complete, unconditional (`m > 0`) 4D free massive Dirac Bisognano–Wichmann theorem,
together with explicit `m = 1` non-vacuity witnesses:

1. **Spin-½ Klein Twist & Modular Involution:**
   With the `SL(2, ℂ)` lift `rotX1PiSL2C = !![0, I; I, 0]` of the `π`-rotation around `x¹`,
   canonical Dirac CPT `freeDiracCPT hm` (`u = I`), and vacuum-normalized fermionic Klein twist
   `Z = (1 + i(-1)^F)/(1 + i)` (`1` on even sectors including `Ω`, `-i` on odd sectors):
   - `Z Ω = Ω`, `J Ω = Ω`, `J = Z Θ piRotX1`, `J² = 1`, `(Θ ∘ piRotX1)² = 1`,
   - `Z² = (-1)^F`, `Θ² = (-1)^F`, `piRotX1² = (-1)^F` (all equal `-1` on odd fermionic sectors),
   - `Δ^{it} = U(Λ₁(-2π t))` and `J Δ^{it} = Δ^{it} J`.
2. **One-Particle Dirac Bisognano–Wichmann & Twisted Wedge Duality:**
   For the genuine 1-particle Tomita involution `s₁(h₁ + i h₂) = h₁ - i h₂` on `K(W_R) + i K(W_R)`,
   `closure(graph(s₁₀)) = graph(s₁) = graph(J₁ · δ₁^{1/2})` with unique polar decomposition,
   exact twisted duality `K(W_R)' = J₁ K(W_R) = Z₁ K(W_L)` and `K(W_R)^⊥_ℝ = K(W_L)`, and
   explicit failure of untwisted `Θ₁ piRotX1₁`.
3. **Full Fermionic CAR & Von Neumann Bisognano–Wichmann & Twisted Haag Wedge Duality:**
   The genuine Tomita operators `S_{𝒜_CAR}(A Ω) = A† Ω` (`A ∈ 𝒜_CAR(W_R)`) and
   `S_{ℛ_CAR}(A Ω) = A† Ω` (`A ∈ ℛ_CAR(W_R) = 𝒜_CAR(W_R)''`) have identical graph closures equal
   to `graph(J · Δ^{1/2})` with unique polar decomposition, geometric modular action
   `J ℛ_CAR(W_R) J = Z ℛ_CAR(W_L) Z*` and `α_t(ℛ_CAR(W_R)) = ℛ_CAR(W_R)`, twisted locality
   `Z 𝒜_CAR(W_L) Z* ⊆ 𝒜_CAR(W_R)'`, explicit untwisted non-commutativity, and full 4D fermionic
   twisted Haag wedge duality `ℛ_CAR(W_R)' = Z ℛ_CAR(W_L) Z*` and `ℛ_CAR(W_L)' = Z ℛ_CAR(W_R) Z*`.
4. **Fermionic `β = 2π` Boost KMS Condition (Even & Odd Operators, No Extra Minus Sign):**
   For all `A, B ∈ ℛ_CAR(W_R)` (including odd smeared Dirac fields `ψ_α(f), ψ_α†(f)`), the vacuum
   correlator `t ↦ ⟪Ω, A α_t(B) Ω⟫_ℂ` extends analytically to `0 ≤ Im z ≤ 2π` with
   `F(t + 2π i) = ⟪Ω, α_t(B) A Ω⟫_ℂ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- **Master Theorem: 4D Free Massive Dirac Bisognano–Wichmann, Fermionic Klein Twist,
Twisted Haag Wedge Duality, and `β = 2π` Boost KMS Condition (`m > 0`).** -/
theorem dirac_bisognano_wichmann_4d_master {m : ℝ} (hm : 0 < m) :
    -- (1) Vacuum-normalized Klein twist `Z`, spin-½ squares, and `J = Z Θ piRotX1` involution
    (diracKleinTwistFock m (fermionicFockVac m) = fermionicFockVac m ∧
     diracWedgeConjFock hm (fermionicFockVac m) = fermionicFockVac m ∧
     (∀ Ψ, diracWedgeConjFock hm (diracWedgeConjFock hm Ψ) = Ψ) ∧
     (∀ Ψ, diracKleinTwistFock m (diracKleinTwistFock m Ψ) = fermionParityOp m Ψ) ∧
     (∀ Ψ, freeDiracCPT hm (freeDiracCPT hm Ψ) = fermionParityOp m Ψ) ∧
     (∀ Ψ, diracPiRotX1Fock hm (diracPiRotX1Fock hm Ψ) = fermionParityOp m Ψ) ∧
     (∀ Ψ, freeDiracCPT hm (diracPiRotX1Fock hm (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) = Ψ) ∧
     (∀ t Ψ, diracWedgeConjFock hm (diracFockDeltaIt hm t Ψ) = diracFockDeltaIt hm t (diracWedgeConjFock hm Ψ))) ∧
    -- (2) 1-particle Dirac Bisognano–Wichmann & twisted wedge duality (plus failure of untwisted `Θ₁ piRotX1₁`)
    (diracOneParticleTomitaGraph hm =
      { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
        ∃ hd : p.1 ∈ diracDeltaOneHalfDomain hm,
          diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨p.1, hd⟩) = p.2 } ∧
     closure (diracOneParticleTomitaGraph0 hm) = diracOneParticleTomitaGraph hm ∧
     (diracSympCompl (diracWedgeRealSubspace hm) : Set _) =
       diracWedgeConjOneParticle hm '' (diracWedgeRealSubspace hm : Set _) ∧
     (diracSympCompl (diracWedgeRealSubspace hm) : Set _) =
       diracKleinTwistOneParticle m '' (diracLeftWedgeRealSubspace hm : Set _) ∧
     diracRealOrthCompl (diracWedgeRealSubspace hm) = diracLeftWedgeRealSubspace hm ∧
     (∀ h ∈ diracWedgeRealSubspace hm, h ≠ 0 →
       0 < (⟪h, diracOneParticleCPT m (diracPiRotX1OneParticle hm h)⟫_ℂ).im ∧
       diracOneParticleCPT m (diracPiRotX1OneParticle hm h) ∉ diracSympCompl (diracWedgeRealSubspace hm))) ∧
    -- (3) Full Fock-space CAR & von Neumann Bisognano–Wichmann + polar uniqueness
    (closure (carTomitaGraph hm) =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm,
          diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } ∧
     closure (carVNTomitaGraph hm) =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm,
          diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } ∧
     (∀ (B : diracFockDeltaHalfDomain hm →ₗ[ℂ] FermionicFockHilbert m)
        (J' : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m),
        (∀ u v, ⟪B u, v.1⟫_ℂ = ⟪u.1, B v⟫_ℂ) →
        (∀ u, 0 ≤ (⟪u.1, B u⟫_ℂ).re) →
        (∀ y z, (∀ u, ⟪B u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) → ∃ hy, B ⟨y, hy⟩ = z) →
        (∀ u, J' (B u) = diracWedgeConjFock hm (diracFockDeltaHalf hm u)) →
        (∀ u, B u = diracFockDeltaHalf hm u) ∧ (∀ Ψ, J' Ψ = diracWedgeConjFock hm Ψ))) ∧
    -- (4) Geometric modular action, twisted locality, untwisted non-commutativity & full twisted Haag wedge duality
    ((∀ A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m,
        A ∈ carVNAlgR hm ↔ diracConjByJ hm A ∈ kleinConj m '' carVNAlgL hm) ∧
     (∀ (t : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m),
        A ∈ carVNAlgR hm ↔ diracBoostAut hm t A ∈ carVNAlgR hm) ∧
     carAlgLTwisted hm ⊆ diracOpCommutant (carAlgR hm) ∧
     diracOpCommutant (carVNAlgR hm) = kleinConj m '' carVNAlgL hm ∧
     diracOpCommutant (carVNAlgL hm) = kleinConj m '' carVNAlgR hm) ∧
    -- (5) Fermionic `β = 2π` boost KMS condition on `0 ≤ Im z ≤ 2π` (all even & odd operators, `+` sign)
    (∀ {A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m},
      A ∈ carVNAlgR hm → B ∈ carVNAlgR hm →
      ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
        ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
        (∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac m, A (diracBoostAut hm t B (fermionicFockVac m))⟫_ℂ) ∧
        (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
          ⟪fermionicFockVac m, diracBoostAut hm t B (A (fermionicFockVac m))⟫_ℂ)) := by
  have h1 := diracOneParticle_bisognano_wichmann hm
  have h1d := diracOneParticle_twisted_wedge_duality hm
  have hbw := dirac_car_bisognano_wichmann hm
  have hmod := dirac_modular_action_vn hm
  have hhd := dirac_twisted_haag_wedge_duality_4d hm
  exact ⟨⟨diracKleinTwistFock_vac m, diracWedgeConjFock_vac hm, diracWedgeConjFock_involutive hm,
      diracKleinTwistFock_sq m, freeDiracCPT_sq_eq_fermionParity hm, diracPiRotX1Fock_sq hm,
      freeDiracCPT_piRotX1_sq hm, diracWedgeConjFock_comm_fockDeltaIt hm⟩,
    ⟨h1.1, h1.2, h1d.1, h1d.2.1, h1d.2.2.1, h1d.2.2.2⟩,
    ⟨hbw.1, hbw.2, fun B J' hsym hpos hsa heq => diracFock_polar_unique hm B J' hsym hpos (fun h => hsa _ _ h) heq⟩,
    ⟨hmod.1, hmod.2, carAlgLTwisted_subset_commutant_carAlgR hm, hhd.1, hhd.2⟩,
    fun hA hB => dirac_boost_kms_vn_4d hm hA hB⟩

private lemma hilbert_kms_zero_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Xadj : H →L[ℂ] H) (hXadj : X.adjoint = Xadj) (Ω : H) (hpos : 0 < ‖X Ω‖) :
    ⟪Ω, Xadj (X Ω)⟫_ℂ ≠ 0 := by
  rw [← hXadj, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

private lemma norm_fermiCreateCLM_vac (m : ℝ) (v : Lp ℂ 2 (diracModeMeasure m)) :
    ‖fermiCreateCLM m v (fermionicFockVac m)‖ = ‖v‖ := by
  have hsq : (‖fermiCreateCLM m v (fermionicFockVac m)‖ ^ 2 : ℂ) = (‖v‖ ^ 2 : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fermiCreateCLM m v (fermionicFockVac m))
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    have h3 : ⟪fermiCreateCLM m v (fermionicFockVac m), fermiCreateCLM m v (fermionicFockVac m)⟫_ℂ = ⟪v, v⟫_ℂ :=
      (congr_arg₂ (inner ℂ) (fermiCreateCLM_embed m v (diracVac m)) (fermiCreateCLM_embed m v (diracVac m))).trans
        ((fermionicDomEmbed_inner m _ _).trans (fockInner_create_vac_create_vac (diracModeMeasure m) false v v))
    rw [RCLike.ofReal_eq_complex_ofReal] at h1 h2
    simpa [Complex.ofReal_pow] using h1.symm.trans (h3.trans h2)
  have hsqR : ‖fermiCreateCLM m v (fermionicFockVac m)‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective (by simpa using hsq)
  nlinarith [norm_nonneg (fermiCreateCLM m v (fermionicFockVac m)), norm_nonneg v]

private lemma norm_diracFieldCLM_vac {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    ‖diracFieldCLM hm α f (fermionicFockVac m)‖ = ‖diracVMode hm α f‖ := by
  have ha0 : fermiAnnihilCLM m (diracUMode hm α (conjTestFn f)) (fermionicFockVac m) = 0 :=
    (fermiAnnihilCLM_embed m _ (diracVac m)).trans
      ((congr_arg (fermionicDomEmbed m) (annihilOp_vac (diracModeMeasure m) false _)).trans (map_zero _))
  have heq : diracFieldCLM hm α f (fermionicFockVac m) = fermiCreateCLM m (diracVMode hm α f) (fermionicFockVac m) :=
    (congr_arg (· + fermiCreateCLM m (diracVMode hm α f) (fermionicFockVac m)) ha0).trans (zero_add _)
  exact (congr_arg norm heq).trans (norm_fermiCreateCLM_vac m (diracVMode hm α f))

private lemma norm_diracFieldAdjCLM_conj_vac {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    ‖diracFieldAdjCLM hm α (conjTestFn f) (fermionicFockVac m)‖ = ‖diracUMode hm α f‖ := by
  have ha0 : fermiAnnihilCLM m (diracVMode hm α (conjTestFn f)) (fermionicFockVac m) = 0 :=
    (fermiAnnihilCLM_embed m _ (diracVac m)).trans
      ((congr_arg (fermionicDomEmbed m) (annihilOp_vac (diracModeMeasure m) false _)).trans (map_zero _))
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have heq : diracFieldAdjCLM hm α (conjTestFn f) (fermionicFockVac m) =
      fermiCreateCLM m (diracUMode hm α f) (fermionicFockVac m) :=
    (congr_arg (fermiCreateCLM m (diracUMode hm α (conjTestFn (conjTestFn f))) (fermionicFockVac m) + ·) ha0).trans
      ((add_zero _).trans (congr_arg (fun g => fermiCreateCLM m (diracUMode hm α g) (fermionicFockVac m)) hcc))
  exact (congr_arg norm heq).trans (norm_fermiCreateCLM_vac m (diracUMode hm α f))

private lemma norm_fourierOnShell_trans {m : ℝ} (hm : 0 < m) (a : Momentum) (h : TestFn4D) (q : Fin 3 → ℝ) :
    ‖fourierOnShell hm (poincareTestAct (poincareTrans a) h) q‖ = ‖fourierOnShell hm h q‖ := by
  unfold fourierOnShell fourier4D
  have heq : (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) *
        poincareTestAct (poincareTrans a) h x) =
      Complex.exp (I * (minkDot (onShellFourMom hm q) a : ℂ)) *
        ∫ y : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) y : ℂ)) * h y := by
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun x =>
      Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * poincareTestAct (poincareTrans a) h x) (-a)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hact : poincareTestAct (poincareTrans a) h (y - (-a)) = h y := by
      simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
    have hdot : minkDot (onShellFourMom hm q) (y - (-a)) =
        minkDot (onShellFourMom hm q) a + minkDot (onShellFourMom hm q) y := by
      unfold minkDot; simp only [sub_neg_eq_add, Pi.add_apply]; ring
    rw [hact, hdot]; push_cast; rw [mul_add, Complex.exp_add]; ring
  rw [heq, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_diracMode_trans {m : ℝ} (hm : 0 < m) (a : Momentum) (α : Fin 4) (f : TestFn4D) :
    ‖diracVMode hm α (poincareTestAct (poincareTrans a) f)‖ = ‖diracVMode hm α f‖ ∧
    ‖diracUMode hm α (poincareTestAct (poincareTrans a) f)‖ = ‖diracUMode hm α f‖ := by
  have hnorm_of_ae (u v : Lp ℂ 2 (diracModeMeasure m)) (hae : ∀ᵐ x ∂diracModeMeasure m, ‖u x‖ = ‖v x‖) :
      ‖u‖ = ‖v‖ := by
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
      exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    nlinarith [norm_nonneg u, norm_nonneg v]
  refine ⟨hnorm_of_ae _ _ ?_, hnorm_of_ae _ _ ?_⟩
  · filter_upwards [(memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)).coeFn_toLp,
      (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x hx1 hx2
    change ‖(memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)).toLp _ x‖ =
      ‖(memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).toLp _ x‖
    rw [hx1, hx2]; unfold diracSectorFn; split_ifs
    · rw [norm_mul, norm_mul, norm_fourierOnShell_trans hm a f x.2.2]
    · rfl
  · filter_upwards [(memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)).coeFn_toLp,
      (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x hx1 hx2
    change ‖(memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)).toLp _ x‖ =
      ‖(memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).toLp _ x‖
    rw [hx1, hx2]; unfold diracSectorFn; split_ifs
    · rw [norm_mul, norm_mul, norm_fourierOnShell_trans hm a f x.2.2]
    · rfl

private lemma exists_rightWedge_nonzero_dirac_witness {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      Function.support f₀ ⊆ rightWedge ∧
      0 < ‖diracFieldCLM hm 0 f₀ (fermionicFockVac m)‖ ∧
      0 < ‖diracFieldAdjCLM hm 0 (conjTestFn f₀) (fermionicFockVac m)‖ := by
  obtain ⟨f_ball, hball, hpos_f, hpos_adj⟩ := (freeDirac_reeh_schlieder_unit_ball_witness hm).2.2
  let a : Momentum := ![0, 2, 0, 0]
  let f₀ : TestFn4D := poincareTestAct (poincareTrans a) f_ball
  have hsupp : Function.support f₀ ⊆ rightWedge := fun x hx => by
    have hfx : f_ball (x - a) ≠ 0 := by simpa [f₀, poincareTestAct_apply, poincareTrans, sl2Act_one] using hx
    have hlt : ‖x - a‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hball hfx
    have h0 : |x 0| < 1 := by
      have hle := norm_le_pi_norm (x - a) (0 : Fin 4)
      have hxa0 : ‖(x - a) 0‖ = |x 0| := by simp [a, Real.norm_eq_abs]
      linarith
    have h1 : |x 1 - 2| < 1 := by
      have hle := norm_le_pi_norm (x - a) (1 : Fin 4)
      have hxa1 : ‖(x - a) 1‖ = |x 1 - 2| := by simp [a, Real.norm_eq_abs]
      linarith
    rw [abs_lt] at h1
    change |x 0| < x 1; linarith
  have hv_eq : fermionicDomEquiv m (diracVac m) =
      ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ := Subtype.ext rfl
  have hf_ball_eq : diracFieldCLM hm 0 f_ball (fermionicFockVac m) =
      ((freeDiracWightmanField hm).field 0 f_ball
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ : FermionicFockHilbert m) :=
    (diracFieldCLM_eq_domainOp hm 0 f_ball (diracVac m)).trans
      (congr_arg (fun w => (diracDomainOp hm 0 f_ball w : FermionicFockHilbert m)) hv_eq)
  have hadj_ball_eq : diracFieldAdjCLM hm 0 (conjTestFn f_ball) (fermionicFockVac m) =
      ((freeDiracWightmanField hm).fieldAdj 0 f_ball
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ : FermionicFockHilbert m) :=
    (diracFieldAdjCLM_conj_eq_domainOp hm 0 f_ball (diracVac m)).trans
      (congr_arg (fun w => (diracAdjDomainOp hm 0 f_ball w : FermionicFockHilbert m)) hv_eq)
  have htr := norm_diracMode_trans hm a 0 f_ball
  have hf₀_norm : ‖diracFieldCLM hm 0 f₀ (fermionicFockVac m)‖ =
      ‖((freeDiracWightmanField hm).field 0 f_ball
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ : FermionicFockHilbert m)‖ :=
    (norm_diracFieldCLM_vac hm 0 f₀).trans <|
      htr.1.trans ((norm_diracFieldCLM_vac hm 0 f_ball).symm.trans (congr_arg norm hf_ball_eq))
  have hadj₀_norm : ‖diracFieldAdjCLM hm 0 (conjTestFn f₀) (fermionicFockVac m)‖ =
      ‖((freeDiracWightmanField hm).fieldAdj 0 f_ball
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ : FermionicFockHilbert m)‖ :=
    (norm_diracFieldAdjCLM_conj_vac hm 0 f₀).trans <|
      htr.2.trans ((norm_diracFieldAdjCLM_conj_vac hm 0 f_ball).symm.trans (congr_arg norm hadj_ball_eq))
  exact ⟨f₀, hsupp, hf₀_norm.symm ▸ hpos_f, hadj₀_norm.symm ▸ hpos_adj⟩

private lemma fermionParityOp_carFieldOp_vac (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    fermionParityOp m (carFieldOp m h (fermionicFockVac m)) = -(carFieldOp m h (fermionicFockVac m)) := by
  have hPvac : fermionParityOp m (fermionicFockVac m) = fermionicFockVac m :=
    lp.ext (funext fun n => by
      cases n with
      | zero => change ((-1 : ℂ) ^ 0) • fermionicFockVac m 0 = fermionicFockVac m 0; simp
      | succ k =>
        have hv : fermionicFockVac m (k + 1) = 0 := by simp [fermionicFockVac, diracVac, fockVac]
        change ((-1 : ℂ) ^ (k + 1)) • fermionicFockVac m (k + 1) = fermionicFockVac m (k + 1)
        rw [hv, smul_zero])
  have hanti := congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m =>
    T (fermionicFockVac m)) (carFieldOp_anticomm_parity m h)
  exact hanti.trans (congr_arg Neg.neg (congr_arg (carFieldOp m h) hPvac))

private lemma diracWedgeSelfDualMode_ne_zero {m : ℝ} (hm : 0 < m) {f₀ : TestFn4D}
    (hf₀_pos : 0 < ‖diracFieldCLM hm 0 f₀ (fermionicFockVac m)‖) :
    diracWedgeSelfDualMode hm 0 f₀ ≠ 0 := by
  intro h0
  have hv0 : diracVMode hm 0 f₀ = 0 := by
    have hinner : ⟪diracVMode hm 0 f₀, diracWedgeSelfDualMode hm 0 f₀⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    have horth : ⟪diracVMode hm 0 f₀, diracUMode hm 0 (conjTestFn f₀)⟫_ℂ = 0 :=
      inner_diracModeLp_diff (by decide) (memLp_vSpinor_mul_fourierOnShell hm f₀ 0)
        (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f₀) 0)
    unfold diracWedgeSelfDualMode at hinner
    rw [inner_add_right, horth, add_zero, inner_self_eq_zero] at hinner; exact hinner
  have hn0 : ‖diracFieldCLM hm 0 f₀ (fermionicFockVac m)‖ = 0 :=
    (norm_diracFieldCLM_vac hm 0 f₀).trans (by rw [hv0, norm_zero])
  linarith

private lemma carFieldOp_vac_ne_zero {m : ℝ} (hm : 0 < m) {h₀ : Lp ℂ 2 (diracModeMeasure m)} (hh₀ : h₀ ≠ 0) :
    carFieldOp m h₀ (fermionicFockVac m) ≠ 0 := by
  intro h0
  have hn : ‖carFieldOp m h₀ (fermionicFockVac m)‖ = ‖h₀‖ * ‖fermionicFockVac m‖ :=
    carFieldOp_norm_apply m h₀ (fermionicFockVac m)
  have hvac_n : ‖fermionicFockVac m‖ = 1 := (freeDiracRealSpectralField hm).Ω_norm
  rw [h0, norm_zero, hvac_n, mul_one] at hn
  exact hh₀ (norm_eq_zero.mp hn.symm)

private lemma dirac_kms_F0_ne_zero {m : ℝ} (hm : 0 < m) {f₀ : TestFn4D} {F : ℂ → ℂ}
    (hlo : ∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac m,
      diracFieldAdjCLM hm 0 f₀ (diracBoostAut hm t (diracFieldCLM hm 0 f₀) (fermionicFockVac m))⟫_ℂ)
    (hf₀_pos : 0 < ‖diracFieldCLM hm 0 f₀ (fermionicFockVac m)‖) : F 0 ≠ 0 := by
  have h0 : F 0 = ⟪fermionicFockVac m, diracFieldAdjCLM hm 0 f₀ (diracFieldCLM hm 0 f₀ (fermionicFockVac m))⟫_ℂ :=
    (congr_arg F Complex.ofReal_zero.symm).trans <|
      (hlo 0).trans <| congr_arg (inner ℂ (fermionicFockVac m)) <|
        congr_arg (diracFieldAdjCLM hm 0 f₀) <|
          congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T (fermionicFockVac m))
            (diracBoostAut_zero_param hm (diracFieldCLM hm 0 f₀))
  rw [h0]
  exact hilbert_kms_zero_ne_zero (diracFieldCLM hm 0 f₀) (diracFieldAdjCLM hm 0 f₀)
    (diracFieldCLM_adjoint hm 0 f₀) (fermionicFockVac m) hf₀_pos

/-- **Explicit `m = 1` Non-Vacuity Witness:**
Constructs a concrete test function `f₀` supported inside `rightWedge`, a nonzero 1-particle
vector `h₀ ∈ K(W_R)`, and an odd 1-particle Fock state `Ψ₁ = B(h₀) Ω ≠ 0` witnessing:
1. `0 < ‖ψ_0(f₀) Ω‖` and `0 < ‖ψ_0†(conjTestFn f₀) Ω‖` (with `supp (conjTestFn f₀) ⊆ rightWedge`);
2. `Z² Ψ₁ = Θ² Ψ₁ = piRotX1² Ψ₁ = -Ψ₁ ≠ Ψ₁` while `J² Ψ₁ = Ψ₁`, `Z Ω = Ω`, `J Ω = Ω`;
3. explicit failure of untwisted wedge commutativity (`A₀ B₀ ≠ B₀ A₀`, `⟪Ω, [A₀, B₀] Ω⟫ ≠ 0`)
   versus exact twisted commutativity (`A₀ (Z B₀ Z*) = (Z B₀ Z*) A₀`);
4. nontrivial odd-operator `β = 2π` boost KMS function `F` with `F(0) = ‖ψ_0(f₀) Ω‖² ≠ 0`. -/
theorem dirac_bisognano_wichmann_4d_witness_m1 :
    ∃ (f₀ : TestFn4D) (h₀ : Lp ℂ 2 (diracModeMeasure 1)) (Ψ₁ : FermionicFockHilbert 1)
      (A₀ B₀ : FermionicFockHilbert 1 →L[ℂ] FermionicFockHilbert 1) (F : ℂ → ℂ),
      Function.support f₀ ⊆ rightWedge ∧
      0 < ‖diracFieldCLM zero_lt_one 0 f₀ (fermionicFockVac 1)‖ ∧
      0 < ‖diracFieldAdjCLM zero_lt_one 0 (conjTestFn f₀) (fermionicFockVac 1)‖ ∧
      h₀ ∈ diracWedgeRealSubspace zero_lt_one ∧ h₀ ≠ 0 ∧ Ψ₁ ≠ 0 ∧
      diracKleinTwistFock 1 (diracKleinTwistFock 1 Ψ₁) = -Ψ₁ ∧
      freeDiracCPT zero_lt_one (freeDiracCPT zero_lt_one Ψ₁) = -Ψ₁ ∧
      diracPiRotX1Fock zero_lt_one (diracPiRotX1Fock zero_lt_one Ψ₁) = -Ψ₁ ∧
      diracWedgeConjFock zero_lt_one (diracWedgeConjFock zero_lt_one Ψ₁) = Ψ₁ ∧
      A₀ ∈ carAlgR zero_lt_one ∧ B₀ ∈ carAlgL zero_lt_one ∧
      A₀.comp B₀ ≠ B₀.comp A₀ ∧
      ⟪fermionicFockVac 1, (A₀.comp B₀ - B₀.comp A₀) (fermionicFockVac 1)⟫_ℂ ≠ 0 ∧
      A₀.comp (kleinConj 1 B₀) = (kleinConj 1 B₀).comp A₀ ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac 1,
        diracFieldAdjCLM zero_lt_one 0 f₀ (diracBoostAut zero_lt_one t (diracFieldCLM zero_lt_one 0 f₀) (fermionicFockVac 1))⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) = ⟪fermionicFockVac 1,
        diracBoostAut zero_lt_one t (diracFieldCLM zero_lt_one 0 f₀) (diracFieldAdjCLM zero_lt_one 0 f₀ (fermionicFockVac 1))⟫_ℂ) ∧
      F 0 ≠ 0 :=
  Exists.elim (exists_rightWedge_nonzero_dirac_witness (zero_lt_one : (0 : ℝ) < 1)) fun f₀ hf₀ =>
  let h₀ := diracWedgeSelfDualMode zero_lt_one 0 f₀
  have hh₀_mem : h₀ ∈ diracWedgeRealSubspace zero_lt_one :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, f₀, hf₀.1, rfl⟩)
  have hh₀_ne : h₀ ≠ 0 := diracWedgeSelfDualMode_ne_zero zero_lt_one hf₀.2.1
  let A₀ := carFieldOp 1 h₀
  let B₀ := carFieldOp 1 (diracOneParticleCPT 1 (diracPiRotX1OneParticle zero_lt_one h₀))
  let Ψ₁ := A₀ (fermionicFockVac 1)
  have hpar_Ψ₁ : fermionParityOp 1 Ψ₁ = -Ψ₁ := fermionParityOp_carFieldOp_vac 1 h₀
  have hnc_all : A₀ ∈ carAlgR zero_lt_one ∧ B₀ ∈ carAlgL zero_lt_one ∧
      A₀.comp B₀ ≠ B₀.comp A₀ ∧
      ⟪fermionicFockVac 1, (A₀.comp B₀ - B₀.comp A₀) (fermionicFockVac 1)⟫_ℂ ≠ 0 :=
    dirac_untwisted_wedge_noncomm zero_lt_one hh₀_mem hh₀_ne
  Exists.elim (dirac_boost_kms_field_4d zero_lt_one 0 0 hf₀.1 hf₀.1) fun F hF =>
    ⟨f₀, h₀, Ψ₁, A₀, B₀, F, hf₀.1, hf₀.2.1, hf₀.2.2, hh₀_mem, hh₀_ne,
      carFieldOp_vac_ne_zero zero_lt_one hh₀_ne,
      (diracKleinTwistFock_sq 1 Ψ₁).trans hpar_Ψ₁,
      (freeDiracCPT_sq_eq_fermionParity zero_lt_one Ψ₁).trans hpar_Ψ₁,
      (diracPiRotX1Fock_sq zero_lt_one Ψ₁).trans hpar_Ψ₁,
      diracWedgeConjFock_involutive zero_lt_one Ψ₁,
      hnc_all.1, hnc_all.2.1, hnc_all.2.2.1, hnc_all.2.2.2,
      (carAlgLTwisted_subset_commutant_carAlgR zero_lt_one ⟨B₀, hnc_all.2.1, rfl⟩ A₀ hnc_all.1).symm,
      hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2, dirac_kms_F0_ne_zero zero_lt_one hF.2.2.2.1 hf₀.2.1⟩

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
