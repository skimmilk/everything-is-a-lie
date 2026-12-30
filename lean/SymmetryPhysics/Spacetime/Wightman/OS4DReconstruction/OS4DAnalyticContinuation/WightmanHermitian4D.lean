/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.RegStateInner4D

/-!
# Tube Conjugation Symmetry and Hermiticity of `osWightmanDist`

Proves the Hermiticity axiom for the reconstructed 4D scalar Wightman distributions
`osWightmanDist E`:

1. `star_tubeLaplace_wickOfRightPolytube`: complex-conjugation / coordinate-reversal identity
   `star (tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d w y)) =
    tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (rev (star w)) (rev (-y)))`.
2. `osWightmanDist_hermitian`: for every `n : ℕ` and `f : Fin n → TestFn4D`,
   `star (osWightmanDist E n (prodSchwartz f)) =
    osWightmanDist E n (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-- **Conjugation / Reversal Symmetry of `tubeLaplace`:**
`star (tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d w y))` equals
`tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (rev (star w)) (rev (-y)))`. -/
theorem star_tubeLaplace_wickOfRightPolytube (E : OS1975SchwingerSystem4D) (d : ℕ)
    {w : Fin d → ℂ} (hw : w ∈ RightPolytube (Fin d)) (y : Fin d → Fin 3 → ℝ) :
    star (tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d w y)) =
      tubeLaplace d (osWightmanDiff4D E d)
        (wickOfRightPolytube d (fun j => star (w (Fin.rev j))) (fun j => -y (Fin.rev j))) := by
  have hreal (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) :
      star (tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (fun j => (τ j : ℂ)) y)) =
        tubeLaplace d (osWightmanDiff4D E d)
          (wickOfRightPolytube d (fun j => (τ (Fin.rev j) : ℂ)) (fun j => -y (Fin.rev j))) := by
    have hbump (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
        star (bumpConvTube4D E d (fun _ => ε) (fun _ => hε) (fun j => (τ j : ℂ)) y) =
          bumpConvTube4D E d (fun _ => ε) (fun _ => hε)
            (fun j => (τ (Fin.rev j) : ℂ)) (fun j => -y (Fin.rev j)) := by
      rw [← inner_osVac_regStateShift4D_eq_bumpConv E d hε hε1 (s := 1) (by simp) 0 (fun j => by simpa using hτ j) y]
      rw [Complex.star_def, inner_conj_symm]
      obtain ⟨w₀, hlen, heq0, hget⟩ := regStateShift4D_ofReal_word E d hε hε1 zero_lt_one 0 τ hτ y
      rw [Complex.ofReal_one] at heq0
      rw [heq0, osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul, one_mul]
      let c (k : Fin (d + 1)) : Momentum := timeReflect4D (regShiftCenter d ε 1 0 τ y (Fin.rev k))
      have htot : (osWordReflect w₀.1 ++ orderedNil.1.map Subtype.val).length = d + 1 := by
        simp [osWordReflect, orderedNil, hlen]
      have hpt : ∀ k : Fin (osWordReflect w₀.1 ++ orderedNil.1.map Subtype.val).length,
          (osWordReflect w₀.1 ++ orderedNil.1.map Subtype.val)[k.1]'k.2 =
            euclidTransTestFn (c (k.cast htot)) (gevreyBump4D ε hε) := fun k => by
        have hk_lt : k.1 < d + 1 := htot ▸ k.2
        have hrl : (osWordReflect w₀.1 ++ orderedNil.1.map Subtype.val)[k.1]'k.2 =
            thetaTestFn (w₀.1[(Fin.rev (⟨k.1, hk_lt⟩ : Fin (d + 1))).1]'(by omega)).1 := by
          simp only [orderedNil, List.map_nil, List.append_nil, osWordReflect, List.getElem_map, List.getElem_reverse]
          have hidx : w₀.1.length - 1 - k.1 = (Fin.rev (⟨k.1, hk_lt⟩ : Fin (d + 1))).1 := by
            simp [Fin.val_rev, hlen]
          exact congrArg (fun p : Fin w₀.1.length => thetaTestFn (w₀.1[p.1]'p.2).1)
            (show (⟨w₀.1.length - 1 - k.1, by omega⟩ : Fin w₀.1.length) = ⟨(Fin.rev (⟨k.1, hk_lt⟩ : Fin (d + 1))).1, by omega⟩
              from Fin.ext hidx)
        rw [hrl, hget (Fin.rev ⟨k.1, hk_lt⟩), thetaTestFn_euclidTrans, thetaTestFn_gevreyBump4D]; rfl
      have hmem : prodSchwartz (fun k => euclidTransTestFn (c k) (gevreyBump4D ε hε)) ∈ ZeroAtCoincidences (d + 1) :=
        prodSchwartz_mem_zeroAtCoincidences_of_len_eq htot
          (orderedReflectAppend_mem_zeroAtCoincidences w₀ orderedNil) hpt
      have heval : evalOrderedPair E.S w₀ orderedNil =
          E.S (d + 1) ⟨prodSchwartz (fun k => euclidTransTestFn (c k) (gevreyBump4D ε hε)), hmem⟩ :=
        evalS0List_eq_of_len_eq E.S htot _ _ _ hmem hpt
      rw [heval]
      refine schwinger_shiftedBumps_eq_bumpConv E (fun _ => ε) (fun _ => hε) c (fun j => τ (Fin.rev j))
        (fun j => hτ (Fin.rev j)) (fun j => -y (Fin.rev j)) (fun j => ?_) (fun j b => ?_) hmem
      · simp only [c, timeReflect4D, Matrix.cons_val_zero]
        have hd := regShiftCenter_diff_time d ε 1 0 τ y (Fin.rev j)
        have hs1 : (Fin.rev j).succ = Fin.rev j.castSucc := Fin.ext (by simp [Fin.val_rev]; omega)
        have hs0 : (Fin.rev j).castSucc = Fin.rev j.succ := Fin.ext (by simp [Fin.val_rev])
        rw [hs1, hs0] at hd; linarith
      · simp only [c]
        have htr (v : Momentum) : timeReflect4D v b.succ = v b.succ := by fin_cases b <;> rfl
        rw [htr, htr]
        have hd := regShiftCenter_diff_space d ε 1 0 τ y (Fin.rev j) b
        have hs1 : (Fin.rev j).succ = Fin.rev j.castSucc := Fin.ext (by simp [Fin.val_rev]; omega)
        have hs0 : (Fin.rev j).castSucc = Fin.rev j.succ := Fin.ext (by simp [Fin.val_rev])
        rw [hs1, hs0] at hd; change _ = -y (Fin.rev j) b; linarith
    let seq (n : ℕ) : Fin (d + 1) → ℝ := fun _ => 1 / ((n : ℝ) + 1)
    have hseq_pos (n : ℕ) (k : Fin (d + 1)) : 0 < seq n k := by dsimp only [seq]; positivity
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : Fin (d + 1) → ℝ)) :=
      tendsto_pi_nhds.mpr fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim1 := (continuous_star.tendsto _).comp
      (tendsto_bumpConvTube4D E d (w := fun j => (τ j : ℂ)) (fun j => by simpa using hτ j) y hseq_pos hseq_lim)
    have hlim2 := tendsto_bumpConvTube4D E d (w := fun j => (τ (Fin.rev j) : ℂ))
      (fun j => by simpa using hτ (Fin.rev j)) (fun j => -y (Fin.rev j)) hseq_pos hseq_lim
    have hcongr : ∀ n : ℕ, star (bumpConvTube4D E d (seq n) (hseq_pos n) (fun j => (τ j : ℂ)) y) =
        bumpConvTube4D E d (seq n) (hseq_pos n) (fun j => (τ (Fin.rev j) : ℂ)) (fun j => -y (Fin.rev j)) :=
      fun n => hbump (1 / ((n : ℝ) + 1)) (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    exact tendsto_nhds_unique (hlim1.congr hcongr) hlim2
  have hRP_open : IsOpen (RightPolytube (Fin d)) := by
    rw [show RightPolytube (Fin d) = ⋂ j : Fin d, {w | 0 < (w j).re} by ext; simp [RightPolytube]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  let F (z : Fin d → ℂ) : ℂ :=
    star (tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (fun j => star (z j)) y))
  let G (z : Fin d → ℂ) : ℂ :=
    tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (fun j => z (Fin.rev j)) (fun j => -y (Fin.rev j)))
  have hF : DifferentiableOn ℂ F (RightPolytube (Fin d)) := by
    have hinner : F = fun z => ⟪tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d (fun j => star (z j)) y), (1 : ℂ)⟫_ℂ :=
      funext fun z => by simp [F]
    rw [hinner]
    refine differentiableOn_inner_comp_star (U := RightPolytube (Fin d))
      (g := fun z => tubeLaplace d (osWightmanDiff4D E d) (wickOfRightPolytube d z y))
      (fun z hz j => by simpa using hz j) ?_ hRP_open (1 : ℂ)
    exact (differentiableOn_tubeLaplace d (osWightmanDiff4D E d)).comp
      (fun z _ => (hasFDerivAt_wickOfRightPolytube d z y).differentiableAt.differentiableWithinAt)
      fun z hz => wickOfRightPolytube_mem_forwardTube hz y
  have hG : DifferentiableOn ℂ G (RightPolytube (Fin d)) := by
    have hrev : Differentiable ℂ (fun z : Fin d → ℂ => fun j : Fin d => z (Fin.rev j)) :=
      differentiable_pi.mpr fun j => differentiable_apply (Fin.rev j)
    have hwk : Differentiable ℂ (fun z : Fin d → ℂ => wickOfRightPolytube d (fun j => z (Fin.rev j)) (fun j => -y (Fin.rev j))) :=
      Differentiable.comp (fun z => (hasFDerivAt_wickOfRightPolytube d z _).differentiableAt) hrev
    exact (differentiableOn_tubeLaplace d (osWightmanDiff4D E d)).comp hwk.differentiableOn
      fun z hz => wickOfRightPolytube_mem_forwardTube (fun j => hz (Fin.rev j)) _
  have heq := eqOn_rightPolytube_of_posReal hF hG fun τ hτ => by
    dsimp only [F, G]
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact hreal τ hτ
  simpa [F, G] using heq (show (fun j => star (w j)) ∈ RightPolytube (Fin d) from fun j => by simpa using hw j)

private def revNegDiffEquiv (m : ℕ) : (Fin m → Momentum) ≃ᵐ (Fin m → Momentum) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Momentum) (Fin.revPerm (n := m))).trans
    (MeasurableEquiv.neg (Fin m → Momentum))

private lemma revNegDiffEquiv_apply (m : ℕ) (ξ : Fin m → Momentum) (j : Fin m) :
    revNegDiffEquiv m ξ j = -ξ (Fin.rev j) := by
  change -(Equiv.piCongrLeft (fun _ : Fin m => Momentum) (Fin.revPerm (n := m)) ξ j) = -ξ (Fin.rev j)
  rw [Equiv.piCongrLeft_apply_eq_cast]; rfl

private lemma measurePreserving_revNegDiffEquiv (m : ℕ) :
    MeasurePreserving (revNegDiffEquiv m) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Momentum) (Fin.revPerm (n := m))) volume volume := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure Momentum)) (Fin.revPerm (n := m))
  exact (Measure.measurePreserving_neg (volume : Measure (Fin m → Momentum))).comp h1

private lemma star_diffMarginal_prodSchwartz {m : ℕ} (f : Fin (m + 1) → TestFn4D) (ξ : Fin m → Momentum) :
    star (diffMarginal m (prodSchwartz f) (revNegDiffEquiv m ξ)) =
      diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) ξ := by
  rw [diffMarginal_apply_integral, diffMarginal_apply_integral]
  rw [Complex.star_def, ← integral_conj]
  let S : Momentum := ∑ j : Fin m, ξ j
  rw [← MeasureTheory.integral_add_right_eq_self _ S]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (starRingEnd ℂ) (∏ k : Fin (m + 1), f k (((diffCoordEquiv m).symm (u + S, revNegDiffEquiv m ξ)) k)) =
    ∏ k : Fin (m + 1), conjTestFn (f (Fin.rev k)) (((diffCoordEquiv m).symm (u, ξ)) k)
  rw [map_prod]
  refine (Fintype.prod_equiv (Fin.revPerm (n := m + 1)) _ _ fun k => ?_).symm
  simp only [Fin.revPerm_apply, conjTestFn_apply, Complex.star_def]
  refine congrArg (starRingEnd ℂ) (congrArg (⇑(f (Fin.rev k))) ?_)
  symm
  change (u + S) + ∑ j : Fin m, (if j.1 < (Fin.rev k).1 then revNegDiffEquiv m ξ j else 0) =
    u + ∑ j : Fin m, (if j.1 < k.1 then ξ j else 0)
  simp_rw [revNegDiffEquiv_apply]
  have hsum_rev : (∑ j : Fin m, if j.1 < (Fin.rev k).1 then -(ξ (Fin.rev j)) else 0) =
      ∑ j : Fin m, if k.1 ≤ j.1 then -(ξ j) else 0 := by
    refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun j => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hiff : j.1 < m + 1 - (k.1 + 1) ↔ k.1 ≤ m - (j.1 + 1) := by omega
    by_cases h : k.1 ≤ m - (j.1 + 1)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hsum_rev, add_assoc]
  congr 1
  dsimp only [S]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : j.1 < k.1
  · have hnge : ¬ k.1 ≤ j.1 := by omega
    simp [hlt, hnge]
  · have hge : k.1 ≤ j.1 := by omega
    simp [hlt, hge]

/-- **Hermiticity of `osWightmanDist E`:**
For every `n : ℕ` and `f : Fin n → TestFn4D`,
`star (osWightmanDist E n (prodSchwartz f)) = osWightmanDist E n (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))`. -/
theorem osWightmanDist_hermitian (E : OS1975SchwingerSystem4D) {n : ℕ} (f : Fin n → TestFn4D) :
    star (osWightmanDist E n (prodSchwartz f)) =
      osWightmanDist E n (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) := by
  cases n with
  | zero =>
    have hf1 : f = Fin.elim0 := funext fun i => Fin.elim0 i
    have hf2 : (fun k : Fin 0 => conjTestFn (f (Fin.rev k))) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hf2, hf1, osWightmanDist_norm_zero, E.norm_zero, star_one]
  | succ m =>
    have hW1 : osWightmanDist E (m + 1) (prodSchwartz f) =
        osWightmanDiff4D E m (diffMarginal m (prodSchwartz f)) := rfl
    have hW2 : osWightmanDist E (m + 1) (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) =
        osWightmanDiff4D E m (diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))) := rfl
    rw [hW1, hW2]
    have hlim1 : Tendsto (fun δ : ℝ =>
        star (∫ ξ : Fin m → Momentum,
          diffMarginal m (prodSchwartz f) ξ *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m))))
        (𝓝[>] (0 : ℝ)) (𝓝 (star (osWightmanDiff4D E m (diffMarginal m (prodSchwartz f))))) :=
      (continuous_star.tendsto _).comp
        (tendsto_tubeLaplace_schwartz_e0 (osWightmanDiff4D_forwardConeSupport E m) (diffMarginal m (prodSchwartz f)))
    have hlim2 : Tendsto (fun δ : ℝ =>
        ∫ ξ : Fin m → Momentum,
          diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) ξ *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (osWightmanDiff4D E m (diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))))) :=
      tendsto_tubeLaplace_schwartz_e0 (osWightmanDiff4D_forwardConeSupport E m)
        (diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k))))
    have heq_δ (δ : ℝ) (hδ : 0 < δ) :
        star (∫ ξ : Fin m → Momentum,
          diffMarginal m (prodSchwartz f) ξ *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m))) =
        ∫ ξ : Fin m → Momentum,
          diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) ξ *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m)) := by
      rw [Complex.star_def, ← integral_conj]
      rw [← (measurePreserving_revNegDiffEquiv m).integral_comp' (g := fun ξ =>
        (starRingEnd ℂ) (diffMarginal m (prodSchwartz f) ξ *
          tubeLaplace m (osWightmanDiff4D E m)
            (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m))))]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [map_mul, ← Complex.star_def, star_diffMarginal_prodSchwartz]
      refine congrArg (_ * ·) ?_
      have hwick1 : ofRealConfig (revNegDiffEquiv m ξ) + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m) =
          wickOfRightPolytube m (fun j => (δ : ℂ) - I * (((revNegDiffEquiv m ξ) j 0 : ℝ) : ℂ))
            (fun j a => (revNegDiffEquiv m ξ) j a.succ) := by
        have h1 := wickOfRightPolytube_sub_imag m (fun _ => δ) (fun j => (revNegDiffEquiv m ξ) j 0)
          (fun j a => (revNegDiffEquiv m ξ) j a.succ)
        rw [h1]
        have hj : joinTimeSpace4D m (fun j => (revNegDiffEquiv m ξ) j 0)
            (fun j a => (revNegDiffEquiv m ξ) j a.succ) = revNegDiffEquiv m ξ := by
          ext j μ; refine Fin.cases ?_ (fun a => ?_) μ
          · exact joinTimeSpace4D_apply_zero _ _ j
          · exact joinTimeSpace4D_apply_succ _ _ j a
        rw [hj]; congr 1; ext j μ; fin_cases μ <;> simp [ofRealConfig, ofRealVec, timeUnitConfig]; ring
      rw [hwick1, star_tubeLaplace_wickOfRightPolytube E m (fun j => by simp [hδ])]
      refine congrArg (tubeLaplace m (osWightmanDiff4D E m)) ?_
      ext j μ
      refine Fin.cases ?_ (fun a => ?_) μ
      · simp only [wickOfRightPolytube, revNegDiffEquiv_apply, Fin.rev_rev, Pi.neg_apply, ofRealConfig, ofRealVec,
          timeUnitConfig, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Complex.ofReal_neg,
          map_sub, map_mul, map_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_one, mul_one]
        ring_nf; rw [Complex.I_sq]; ring
      · fin_cases a <;> simp [wickOfRightPolytube, revNegDiffEquiv_apply, ofRealConfig, ofRealVec, timeUnitConfig]
    have hlim1' : Tendsto (fun δ : ℝ =>
        ∫ ξ : Fin m → Momentum,
          diffMarginal m (prodSchwartz fun k => conjTestFn (f (Fin.rev k))) ξ *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig ξ + ((δ : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ)) (𝓝 (star (osWightmanDiff4D E m (diffMarginal m (prodSchwartz f))))) :=
      hlim1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => heq_δ δ hδ)
    exact tendsto_nhds_unique hlim1' hlim2

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
