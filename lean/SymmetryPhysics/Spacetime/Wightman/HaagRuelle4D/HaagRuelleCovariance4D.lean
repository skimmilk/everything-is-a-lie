/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleConvergence4D

/-!
# Poincaré Covariance of 4D Haag–Ruelle Asymptotic States & `S`-Matrix Invariance

Proves exact covariance of the 4D Haag–Ruelle asymptotic `in`/`out` scattering states and
invariance of the scattering matrix elements:

1. **Lorentz Invariance of Mass-Shell Filters (`isMassShellFilter_poincareRot`):**
   For every `A : SL2C` (rotations and boosts), `poincareTestAct (poincareRot A) h` preserves
   `IsMassShellFilter m M`.
2. **Spacetime Translation Covariance & `S`-Matrix Invariance (`haagRuelle_trans_cov`,
   `haagRuelleSMatrixElem_trans_inv`):**
   For every translation `a : Momentum`, arbitrary spinor representation `ρ`, and arbitrary `n`:
   `F.U (poincareTrans a) (haagRuelleOut ... g) = haagRuelleOut ... (g_trans a)` (and for `In`),
   and every `S`-matrix element `haagRuelleSMatrixElem` is strictly translation-invariant.
3. **Scalar Time-Preserving Poincaré (`ℝ⁴ ⋊ SU(2)`) Covariance for All `n`
   (`haagRuelle_scalar_spatial_cov`):**
   For scalar fields (`ρ = scalarSpinorRep`) and every `gP : PoincareCover` whose `SL(2, ℂ)` part
   preserves the time coordinate (`IsSpatialRotation gP.rot`), all `n`-particle `out`/`in` states
   transform covariantly under `F.U gP`.
4. **Full `PoincareCover` Covariance (Including Lorentz Boosts) on 1-Particle States
   (`haagRuelleOneParticle_poincare_cov`):**
   For every `gP : PoincareCover` (arbitrary boost, rotation, and translation) and arbitrary spinor
   representation `ρ`, the 1-particle Haag–Ruelle states transform covariantly under `F.U gP` via
   `ρ.toRealRep gP.rot⁻¹` and `g.poincareAct hm gP`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Lorentz Invariance of Mass-Shell Filters & Time-Preserving Packet Covariance -/

/-- Predicate characterizing spatial rotations (`A ∈ SU(2) ⊂ SL(2, ℂ)`), which preserve the
coordinate time component `x 0` under `sl2Act A⁻¹`. -/
def IsSpatialRotation (A : SL2C) : Prop :=
  ∀ x : Momentum, (sl2Act A⁻¹ x) 0 = x 0

lemma isSpatialRotation_one : IsSpatialRotation (1 : SL2C) := fun x => by
  rw [inv_one, sl2Act_one]

/-- `sl2Act A` preserves `Spacetime.WightmanTube.ClosedForwardCone` for every `A : SL2C`. -/
private lemma sl2Act_mem_closedForwardCone (A : SL2C) {p : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    sl2Act A p ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  have hqeq (v : Momentum) : minkowskiQuad v = minkNormSq v := by
    unfold minkowskiQuad minkNormSq minkDot; ring
  have hnorm : 0 ≤ minkNormSq p := by rw [← hqeq]; exact hp.2
  have hnorm' : 0 ≤ minkNormSq (sl2Act A p) := by rwa [sl2Act_preserves_minkNormSq]
  refine ⟨?_, by rw [hqeq]; exact hnorm'⟩
  rcases eq_or_lt_of_le hp.1 with h0 | hpos
  · have hp0 : p = 0 := by
      have hsq : minkNormSq p = p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
        unfold minkNormSq minkDot; ring
      have hsum : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 0 := by rw [← h0] at hsq; linarith
      ext μ; fin_cases μ
      · exact h0.symm
      · change p 1 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      · change p 2 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      · change p 3 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    rw [hp0, sl2Act_zero]; rfl
  · exact (sl2Act_preserves_future_causal A hnorm hpos).le

/-- For every `A : SL2C` (rotations and boosts), `poincareTestAct (poincareRot A) h` preserves
`IsMassShellFilter m M`. -/
theorem isMassShellFilter_poincareRot {m M : ℝ} (A : SL2C) {h : TestFn4D}
    (hh : IsMassShellFilter m M h) :
    IsMassShellFilter m M (poincareTestAct (poincareRot A) h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [minkFourierPos_poincareTestAct_rot, sl2Act_zero]; exact hh.1
  · intro p hp
    rw [minkFourierPos_poincareTestAct_rot]
    refine hh.2.1 (sl2Act A⁻¹ p) ⟨sl2Act_mem_closedForwardCone A⁻¹ hp.1, ?_⟩
    rw [sl2Act_preserves_minkNormSq]; exact hp.2
  · intro p hp
    rw [minkFourierPos_poincareTestAct_rot]
    have hneg : sl2Act A⁻¹ (-p) = -(sl2Act A⁻¹ p) := map_neg (sl2ActCLE A⁻¹) p
    rw [hneg]
    exact hh.2.2 (sl2Act A⁻¹ p) (sl2Act_mem_closedForwardCone A⁻¹ hp)

private lemma mulTwoOmega_poincareAct_of_spatial {m : ℝ} (hm : 0 < m) (gP : PoincareCover)
    (hrot : IsSpatialRotation gP.rot) (g : MomProfile3D) :
    (g.mulTwoOmega hm).poincareAct hm gP = (g.poincareAct hm gP).mulTwoOmega hm := by
  have hfn : ((g.mulTwoOmega hm).poincareAct hm gP).fn = ((g.poincareAct hm gP).mulTwoOmega hm).fn := by
    funext q
    dsimp only [MomProfile3D.poincareAct, MomProfile3D.mulTwoOmega, MomProfile3D.mulSmooth]
    have hω : omegaMass m (boostSpatial hm gP.rot⁻¹ q) = omegaMass m q := by
      have h1 : onShellFourMom hm (boostSpatial hm gP.rot⁻¹ q) = sl2Act gP.rot⁻¹ (onShellFourMom hm q) := by
        unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
      have h2 := congr_fun h1 0
      rw [onShellFourMom_zero, hrot (onShellFourMom hm q), onShellFourMom_zero] at h2
      exact h2
    rw [hω]; ring
  cases h1 : (g.mulTwoOmega hm).poincareAct hm gP
  cases h2 : (g.poincareAct hm gP).mulTwoOmega hm
  simp only [h1, h2] at hfn
  subst hfn; rfl

lemma poincareTestAct_covTimeSmearedPacket_of_spatial {m : ℝ} (hm : 0 < m) (gP : PoincareCover)
    (hrot : IsSpatialRotation gP.rot) (χ : TimeWindow1D) (t : ℝ) (g : MomProfile3D) :
    poincareTestAct gP (covTimeSmearedPacket hm χ t g) =
      covTimeSmearedPacket hm χ (t + gP.trans 0) (g.poincareAct hm gP) := by
  ext x
  rw [poincareTestAct_apply, covTimeSmearedPacket, covTimeSmearedPacket,
    timeSmearedPacket_apply, timeSmearedPacket_apply]
  have h0 : (sl2Act gP.rot⁻¹ (x - gP.trans)) 0 - t = x 0 - (t + gP.trans 0) := by
    rw [hrot (x - gP.trans)]; simp [Pi.sub_apply]; ring
  rw [h0, kgWavePacket_poincare_cov hm gP (g.mulTwoOmega hm) x,
    mulTwoOmega_poincareAct_of_spatial hm gP hrot g]

lemma poincareTestAct_haagRuelleOpFn_of_spatial {m : ℝ} (hm : 0 < m) (gP : PoincareCover)
    (hrot : IsSpatialRotation gP.rot) (h : TestFn4D) (χ : TimeWindow1D) (t : ℝ) (g : MomProfile3D) :
    poincareTestAct gP (haagRuelleOpFn hm h χ t g) =
      haagRuelleOpFn hm (poincareTestAct (poincareRot gP.rot) h) χ (t + gP.trans 0) (g.poincareAct hm gP) := by
  unfold haagRuelleOpFn
  rw [poincareTestAct_schwartzConv4D, poincareTestAct_covTimeSmearedPacket_of_spatial hm gP hrot χ t g]

/-! ### Section 2: Spacetime Translation Covariance & `S`-Matrix Translation Invariance -/

lemma haagRuelleApproxState_trans {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (a : Momentum) (t : ℝ) :
    F.U (poincareTrans a) (haagRuelleApproxState F hm b α h χ g t) =
      haagRuelleApproxState F hm b α h χ (fun i => (g i).poincareAct hm (poincareTrans a)) (t + a 0) := by
  unfold haagRuelleApproxState
  rw [wordApply_trans F a]
  congr 2
  rw [List.map_ofFn]
  congr 1; funext i
  have hrot1 : poincareTestAct (poincareRot (1 : SL2C)) (h i) = h i := by
    ext x; simp [poincareTestAct_apply, poincareRot, inv_one, sl2Act_one]
  simpa [poincareTrans, hrot1] using
    congr_arg (fun f => (b i, α i, f))
      (poincareTestAct_haagRuelleOpFn_of_spatial hm (poincareTrans a) isSpatialRotation_one (h i) (χ i) t (g i))

/-- **Translation Covariance of 4D Haag–Ruelle Asymptotic `out`/`in` States (`haagRuelle_trans_cov`):**
For every spacetime translation `a : Momentum`, arbitrary spinor representation `ρ`, and arbitrary `n`,
`F.U (poincareTrans a)` acts on `haagRuelleOut` and `haagRuelleIn` by shifting each momentum profile
`g i ↦ (g i).poincareAct hm (poincareTrans a)`. -/
theorem haagRuelle_trans_cov {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D)
    (a : Momentum) :
    F.U (poincareTrans a) (haagRuelleOut F.toPureWightmanField4D hm b α h χ g) =
      haagRuelleOut F.toPureWightmanField4D hm b α h χ (fun i => (g i).poincareAct hm (poincareTrans a)) ∧
    F.U (poincareTrans a) (haagRuelleIn F.toPureWightmanField4D hm b α h χ g) =
      haagRuelleIn F.toPureWightmanField4D hm b α h χ (fun i => (g i).poincareAct hm (poincareTrans a)) := by
  have hshift_top : Tendsto (fun t : ℝ => t + a 0) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (a 0) tendsto_id
  have hshift_bot : Tendsto (fun t : ℝ => t + a 0) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot (a 0) tendsto_id
  constructor
  · have h1 := ((F.U (poincareTrans a)).continuous.tendsto _).comp
      (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b α h hh χ g)
    have h2 := (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b α h hh χ
      (fun i => (g i).poincareAct hm (poincareTrans a))).comp hshift_top
    have h1' : Tendsto (fun t : ℝ => haagRuelleApproxState F.toPureWightmanField4D hm b α h χ
        (fun i => (g i).poincareAct hm (poincareTrans a)) (t + a 0)) atTop
        (𝓝 (F.U (poincareTrans a) (haagRuelleOut F.toPureWightmanField4D hm b α h χ g))) :=
      h1.congr fun t => haagRuelleApproxState_trans F.toPureWightmanField4D hm b α h χ g a t
    exact tendsto_nhds_unique h1' h2
  · have h1 := ((F.U (poincareTrans a)).continuous.tendsto _).comp
      (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b α h hh χ g)
    have h2 := (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b α h hh χ
      (fun i => (g i).poincareAct hm (poincareTrans a))).comp hshift_bot
    have h1' : Tendsto (fun t : ℝ => haagRuelleApproxState F.toPureWightmanField4D hm b α h χ
        (fun i => (g i).poincareAct hm (poincareTrans a)) (t + a 0)) atBot
        (𝓝 (F.U (poincareTrans a) (haagRuelleIn F.toPureWightmanField4D hm b α h χ g))) :=
      h1.congr fun t => haagRuelleApproxState_trans F.toPureWightmanField4D hm b α h χ g a t
    exact tendsto_nhds_unique h1' h2

/-- **Spacetime Translation Invariance of the `S`-Matrix (`haagRuelleSMatrixElem_trans_inv`):**
Every scattering matrix element `haagRuelleSMatrixElem` is strictly invariant under simultaneous
spacetime translations of all `in` and `out` profiles. -/
theorem haagRuelleSMatrixElem_trans_inv {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d) (h₁ : Fin n₁ → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d) (h₂ : Fin n₂ → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D)
    (a : Momentum) :
    haagRuelleSMatrixElem F.toPureWightmanField4D hm
      b₁ α₁ h₁ χ₁ (fun i => (g₁ i).poincareAct hm (poincareTrans a))
      b₂ α₂ h₂ χ₂ (fun j => (g₂ j).poincareAct hm (poincareTrans a)) =
    haagRuelleSMatrixElem F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ b₂ α₂ h₂ χ₂ g₂ := by
  unfold haagRuelleSMatrixElem
  rw [← (haagRuelle_trans_cov F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ a).1,
      ← (haagRuelle_trans_cov F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂ a).2]
  exact (F.U (poincareTrans a)).inner_map_map _ _

/-! ### Section 3: Spatial Rotation (`ℝ⁴ ⋊ SU(2)`) Covariance & 1-Particle Full Poincaré Covariance -/

private lemma evalPureStarWord_poincare_scalar {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D scalarSpinorRep H) (gP : PoincareCover) :
    ∀ {n : ℕ} (b : Fin n → Bool) (f : Fin n → TestFn4D),
      F.U gP (evalPureStarWord F (List.ofFn fun i => (b i, (0 : Fin 1), f i)) : H) =
        (evalPureStarWord F (List.ofFn fun i => (b i, (0 : Fin 1), poincareTestAct gP (f i))) : H)
  | 0, _, _ => by simpa [evalPureStarWord] using F.Ω_inv gP
  | n + 1, b, f => by
    let tail := evalPureStarWord F (List.ofFn fun i : Fin n => (b i.succ, (0 : Fin 1), f i.succ))
    have ih := evalPureStarWord_poincare_scalar F gP (fun i => b i.succ) (fun i => f i.succ)
    have hdom : (⟨F.U gP (tail : H), F.domain_poincare_inv gP tail.2⟩ : F.domain) =
        evalPureStarWord F (List.ofFn fun i : Fin n => (b i.succ, (0 : Fin 1), poincareTestAct gP (f i.succ))) :=
      Subtype.ext ih
    simp only [List.ofFn_succ, evalPureStarWord]
    cases hb : b 0
    · change F.U gP (F.field 0 (f 0) tail : H) = _
      rw [F.poincare_covariant gP 0 (f 0) tail, hdom]
      simp [scalarSpinorRep, SpinorRep.toRealRep, Matrix.one_apply, pureFieldOrAdj]
    · change F.U gP (F.fieldAdj 0 (f 0) tail : H) = _
      rw [F.fieldAdj_poincare_covariant gP 0 (f 0) tail, hdom]
      simp [scalarSpinorRep, SpinorRep.toRealRep, Matrix.one_apply, pureFieldOrAdj]

/-- **Scalar `ℝ⁴ ⋊ SU(2)` Covariance (`haagRuelle_scalar_spatial_cov`):**
For any scalar field (`ρ = scalarSpinorRep`) and any time-preserving Poincaré element `gP`
(`IsSpatialRotation gP.rot`), both `haagRuelleOut` and `haagRuelleIn` transform covariantly
under `F.U gP`. -/
theorem haagRuelle_scalar_spatial_cov {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D scalarSpinorRep H)
    (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D)
    (gP : PoincareCover) (hrot : IsSpatialRotation gP.rot) :
    F.U gP (haagRuelleOut F.toPureWightmanField4D hm b (fun _ => 0) h χ g) =
      haagRuelleOut F.toPureWightmanField4D hm b (fun _ => 0)
        (fun i => poincareTestAct (poincareRot gP.rot) (h i)) χ
        (fun i => (g i).poincareAct hm gP) ∧
    F.U gP (haagRuelleIn F.toPureWightmanField4D hm b (fun _ => 0) h χ g) =
      haagRuelleIn F.toPureWightmanField4D hm b (fun _ => 0)
        (fun i => poincareTestAct (poincareRot gP.rot) (h i)) χ
        (fun i => (g i).poincareAct hm gP) := by
  have happrox (t : ℝ) :
      F.U gP (haagRuelleApproxState F.toPureWightmanField4D hm b (fun _ => 0) h χ g t) =
        haagRuelleApproxState F.toPureWightmanField4D hm b (fun _ => 0)
          (fun i => poincareTestAct (poincareRot gP.rot) (h i)) χ
          (fun i => (g i).poincareAct hm gP) (t + gP.trans 0) := by
    unfold haagRuelleApproxState
    rw [evalPureStarWord_poincare_scalar F.toPureWightmanField4D gP]
    congr 3; funext i
    rw [poincareTestAct_haagRuelleOpFn_of_spatial hm gP hrot]
  have hh' : ∀ i, IsMassShellFilter m M (poincareTestAct (poincareRot gP.rot) (h i)) :=
    fun i => isMassShellFilter_poincareRot gP.rot (hh i)
  have hshift_top : Tendsto (fun t : ℝ => t + gP.trans 0) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (gP.trans 0) tendsto_id
  have hshift_bot : Tendsto (fun t : ℝ => t + gP.trans 0) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot (gP.trans 0) tendsto_id
  constructor
  · exact tendsto_nhds_unique
      ((((F.U gP).continuous.tendsto _).comp
        (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b (fun _ => 0) h hh χ g)).congr happrox)
      ((tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b (fun _ => 0) _ hh' χ _).comp hshift_top)
  · exact tendsto_nhds_unique
      ((((F.U gP).continuous.tendsto _).comp
        (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b (fun _ => 0) h hh χ g)).congr happrox)
      ((tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b (fun _ => 0) _ hh' χ _).comp hshift_bot)

/-- **Full `PoincareCover` Covariance (Including Lorentz Boosts) of 1-Particle Haag–Ruelle States:**
For every `gP : PoincareCover` (arbitrary boost, rotation, and translation) and any spinor
representation `ρ`, the 1-particle state `haagRuelleOneParticle F hm false α h χ g` transforms
covariantly under `F.U gP` via `ρ.toRealRep gP.rot⁻¹` and `g.poincareAct hm gP`. -/
theorem haagRuelleOneParticle_poincare_cov {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m M : ℝ} (hm : 0 < m)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M)
    (α : Fin d) {h : TestFn4D} (hh : IsMassShellFilter m M h)
    (χ : TimeWindow1D) (g : MomProfile3D) (gP : PoincareCover) :
    F.U gP (haagRuelleOneParticle F.toPureWightmanField4D hm false α h χ g) =
      ∑ β : Fin d, (ρ.toRealRep gP.rot⁻¹ α β) •
        haagRuelleOneParticle F.toPureWightmanField4D hm false β
          (poincareTestAct (poincareRot gP.rot) h) χ (g.poincareAct hm gP) := by
  unfold haagRuelleOneParticle haagRuelleOpFn
  change F.U gP (F.field α (schwartzConv4D h (covTimeSmearedPacket hm χ 0 g)) ⟨F.Ω, F.Ω_mem_domain⟩ : H) = _
  rw [F.poincare_covariant gP α _ ⟨F.Ω, F.Ω_mem_domain⟩]
  have hΩ_dom : (⟨F.U gP F.Ω, F.domain_poincare_inv gP F.Ω_mem_domain⟩ : F.domain) = ⟨F.Ω, F.Ω_mem_domain⟩ :=
    Subtype.ext (F.Ω_inv gP)
  rw [hΩ_dom, poincareTestAct_schwartzConv4D]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  have hh' := isMassShellFilter_poincareRot gP.rot hh
  refine filtered_op_vac_eq_of_onShell_eq F hiso false β hh' fun p hp => ?_
  have hpeq : p = onShellFourMom hm (spatialVec p) := by
    ext μ; fin_cases μ
    · change p 0 = onShellFourMom hm (spatialVec p) 0
      rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy spatialVec
      have hnorm : minkNormSq p = p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
        unfold minkNormSq minkDot; ring
      have hsq : p 0 ^ 2 = (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) + m ^ 2 := by linarith [hp.2]
      rw [show m ^ 2 + ∑ j : Fin 3, (p j.succ) ^ 2 = p 0 ^ 2 by simp [Fin.sum_univ_three]; linarith,
        Real.sqrt_sq hp.1.le]
    · simp [onShellFourMom_one, spatialVec]
    · simp [onShellFourMom_two, spatialVec]
    · simp [onShellFourMom_three, spatialVec]
  rw [hpeq]
  set q := spatialVec p
  have hcomp : poincareTestAct gP (covTimeSmearedPacket hm χ 0 g) =
      poincareTestAct (poincareTrans gP.trans) (poincareTestAct (poincareRot gP.rot) (covTimeSmearedPacket hm χ 0 g)) := by
    ext x; simp [poincareTestAct_apply, poincareTrans, poincareRot, sl2Act_one]
  rw [hcomp, minkFourierPos_poincareTestAct_trans, minkFourierPos_poincareTestAct_rot]
  have hshell : sl2Act gP.rot⁻¹ (onShellFourMom hm q) = onShellFourMom hm (boostSpatial hm gP.rot⁻¹ q) := by
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
  rw [hshell, minkFourierPos_covTimeSmearedPacket_onShell, minkFourierPos_covTimeSmearedPacket_onShell]
  have hsym : minkDot (onShellFourMom hm q) gP.trans = minkDot gP.trans (onShellFourMom hm q) := by
    unfold minkDot; ring
  dsimp only [MomProfile3D.poincareAct]
  rw [hsym]; ring

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
