/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPoint

/-!
# `(m + 1)`-Point `CPT` Symmetry, OS Laplace–Fourier Bridge, and Unconditional `n = 2` Discharge

1. **Exact `(m + 1)`-Point `CPT` / Total-Reversal Symmetry (`dirHDTemperedWightman_total_reversal`):**
   assuming BOTH `SO(2)` invariance of `dirHDTemperedTube D` on `ForwardTube2D m` AND Jost-point
   total-reversal symmetry `bhwExtend2D (dirHDTemperedTube D) (totalReversal2D m (jostToMink2D ξ)) =
   bhwExtend2D (dirHDTemperedTube D) (jostToMink2D ξ)` on `IsJostPoint2D m`, proves exact reversal
   invariance on every configuration whose difference tuples lie in `ExtendedTube2D m`.
2. **OS Laplace–Fourier Tempered-Distribution Bridge (`DirHDNPointOSLaplaceRep hm hlam k`):**
   packages a finite-order tempered forward-cone distribution `data : DirHDTemperedNPointData k`
   (arbitrary `derivOrder : ℕ`, matching Osterwalder–Schrader 1975 Theorem 4.1 via the
   Schwartz/Vladimirov orthant structure theorem on `Γ_+^k ≅ [0, ∞)^{2k}`), `SO(2)` invariance of
   `dirHDTemperedTube data`, and exact Euclidean Schwinger matching on all strictly time-ordered
   `TestFnR2` tuples.
3. **Unconditional `k = 1` (`n = 2`) Discharge (`dirHDTwoPointOSLaplaceRep`):**
   discharges `DirHDNPointOSLaplaceRep hm hlam 1` unconditionally for ALL interacting `m > 0, lam ≥ 0`
   (with `derivOrder = 0` and exact match to `dirHDWightman2 hm hlam`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section TemperedNPointBridge

/-- **Exact `(m + 1)`-Point `CPT` / Total-Reversal Symmetry** on configurations whose difference
tuples lie inside `ExtendedTube2D m` (covering all right-spacelike 2D Jost configurations),
assuming BOTH `SO(2)` invariance (`hso2`) AND Jost-point total-reversal invariance (`hrev_jost`):
`dirHDTemperedWightman D (fun i => f (Fin.rev i)) = dirHDTemperedWightman D f`. -/
theorem dirHDTemperedWightman_total_reversal {m : ℕ} (D : DirHDTemperedNPointData m)
    (hso2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → dirHDTemperedTube D (rot2DCVec m (θ : ℂ) ζ) = dirHDTemperedTube D ζ)
    (hrev_jost : ∀ ξ : Fin m → ℝ × ℝ, IsJostPoint2D m ξ →
      bhwExtend2D (dirHDTemperedTube D) (totalReversal2D m (jostToMink2D ξ)) =
        bhwExtend2D (dirHDTemperedTube D) (jostToMink2D ξ))
    (f : Fin (m + 1) → TestFnR2)
    (hsep : ∀ x : Fin (m + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (f i).toFun) →
      (fun k : Fin m => (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
        (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) ∈ ExtendedTube2D m) :
    dirHDTemperedWightman D (fun i => f (Fin.rev i)) = dirHDTemperedWightman D f := by
  have heval (g : Fin (m + 1) → TestFnR2)
      (hg : ∀ x : Fin (m + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
        (fun k : Fin m => (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
          (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) ∈ ExtendedTube2D m) :
      dirHDTemperedWightman D g =
        ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (dirHDTemperedTube D) (fun k : Fin m =>
            (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
              (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) := by
    let S : Set (Fin (m + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
    have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
    let Φ : (Fin (m + 1) → ℝ × ℝ) × ℝ → (Fin m → ℂ × ℂ) := fun q k =>
      (((q.2 : ℝ) : ℂ) + I * (((q.1 k.succ).1 - (q.1 k.castSucc).1 : ℝ) : ℂ),
        (((q.1 k.succ).2 - (q.1 k.castSucc).2 : ℝ) : ℂ))
    have hΦ_cont : Continuous Φ := continuous_pi fun k => by unfold Φ; fun_prop
    have hU_open : IsOpen (Φ ⁻¹' ExtendedTube2D m) := (isOpen_extendedTube2D m).preimage hΦ_cont
    have hS0 : S ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ Φ ⁻¹' ExtendedTube2D m := by
      rintro ⟨x, ε⟩ ⟨hx, hε0⟩
      rw [Set.mem_singleton_iff] at hε0; subst hε0
      have h0 : Φ (x, 0) = fun k : Fin m =>
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) := by
        funext k; simp [Φ]
      change Φ (x, 0) ∈ ExtendedTube2D m; rw [h0]; exact hg x fun i => hx i (Set.mem_univ i)
    obtain ⟨U, V, _, hV_op, hSU, h0V, hUV⟩ := generalized_tube_lemma hS_comp isCompact_singleton hU_open hS0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_op 0 (h0V (Set.mem_singleton 0))
    let ε₀ : ℝ := r / 2
    have hε₀ : 0 < ε₀ := half_pos hr
    have hSε : S ×ˢ Set.Icc 0 ε₀ ⊆ Φ ⁻¹' ExtendedTube2D m := fun ⟨x, ε⟩ ⟨hx, hε⟩ =>
      hUV ⟨hSU hx, hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.1]
        have hle : ε ≤ ε₀ := hε.2; dsimp only [ε₀] at hle; linarith)⟩
    have hBHW_cont : ContinuousOn (fun q : (Fin (m + 1) → ℝ × ℝ) × ℝ => bhwExtend2D (dirHDTemperedTube D) (Φ q))
        (S ×ˢ Set.Icc 0 ε₀) :=
      (bhwExtend2D_differentiableOn (dirHDTemperedTube_differentiableOn D) hso2).continuousOn.comp
        hΦ_cont.continuousOn fun q hq => hSε hq
    obtain ⟨M, hM⟩ := (hS_comp.prod isCompact_Icc).exists_bound_of_continuousOn hBHW_cont
    let M' : ℝ := max M 0
    obtain ⟨N, hN⟩ := exists_nat_gt ε₀⁻¹
    have hε_le (n : ℕ) : (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1) ≤ ε₀ := by
      have hpos : 0 < ((n + N : ℕ) : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos, mul_comm, ← div_le_iff₀ hε₀, one_div]
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hLHS := (dirHDTemperedWightman_boundary_value D g).comp (tendsto_add_atTop_nat N)
    have hbd_int : Integrable (fun x : Fin (m + 1) → ℝ × ℝ => (∏ i : Fin (m + 1), |(g i).toFun (x i)|) * M') volume :=
      (Integrable.fintype_prod fun i =>
        ((g i).continuous.abs).integrable_of_hasCompactSupport ((g i).hasCompactSupport.comp_left abs_zero)).mul_const M'
    have hRHS : Tendsto (fun n : ℕ => ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (dirHDTemperedTube D) (Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1))))
        atTop (𝓝 (∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (dirHDTemperedTube D) (fun k : Fin m =>
            (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
              (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))))) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x => (∏ i : Fin (m + 1), |(g i).toFun (x i)|) * M')
        (fun n => by
          have htube (x : Fin (m + 1) → ℝ × ℝ) : Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1)) ∈ ForwardTube2D m := fun k => by
            change |(((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ).im| <
              (((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)).re
            simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
            positivity
          have hcont : Continuous (fun x : Fin (m + 1) → ℝ × ℝ => (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
              dirHDTemperedTube D (Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1)))) := by
            have h1 := (dirHDTemperedTube_differentiableOn D).continuousOn.comp_continuous
              (hΦ_cont.comp (continuous_id.prodMk continuous_const)) fun x => htube x
            exact (continuous_finsetProd Finset.univ fun i _ =>
              Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).mul h1
          exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun x => by
            dsimp only
            rw [bhwExtend2D_eq_on_tube (dirHDTemperedTube_differentiableOn D) hso2 (htube x)]))
        hbd_int
        (fun n => ae_of_all _ fun x => by
          by_cases hx : x ∈ S
          · rw [norm_mul, norm_prod]
            have hf_n : (∏ i : Fin (m + 1), ‖((g i).toFun (x i) : ℂ)‖) = ∏ i : Fin (m + 1), |(g i).toFun (x i)| :=
              Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
            rw [hf_n]
            exact mul_le_mul_of_nonneg_left
              ((hM (x, 1 / (((n + N : ℕ) : ℝ) + 1)) ⟨hx, by positivity, hε_le n⟩).trans (le_max_left _ _))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          · have h0 : (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) = 0 := by
              have : ∃ i, x i ∉ tsupport (g i).toFun := by
                by_contra hall; push Not at hall; exact hx fun i _ => hall i
              rcases this with ⟨i, hi⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
            have h0' : (∏ i : Fin (m + 1), |(g i).toFun (x i)|) = 0 := by
              have : ∃ i, x i ∉ tsupport (g i).toFun := by
                by_contra hall; push Not at hall; exact hx fun i _ => hall i
              rcases this with ⟨i, hi⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
            simp [h0, h0'])
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ S
          · have h0_eq : Φ (x, 0) = fun k : Fin m =>
                (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
                  (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) := by funext k; simp [Φ]
            have hεt : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
            have hpt : Tendsto (fun n : ℕ => bhwExtend2D (dirHDTemperedTube D) (Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1))))
                atTop (𝓝 (bhwExtend2D (dirHDTemperedTube D) (Φ (x, 0)))) :=
              (hBHW_cont.continuousWithinAt ⟨hx, le_rfl, hε₀.le⟩).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (tendsto_const_nhds.prodMk_nhds hεt)
                  (Eventually.of_forall fun n => ⟨hx, by positivity, hε_le n⟩))
            rw [h0_eq] at hpt; exact tendsto_const_nhds.mul hpt
          · have h0 : (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) = 0 := by
              have : ∃ i, x i ∉ tsupport (g i).toFun := by
                by_contra hall; push Not at hall; exact hx fun i _ => hall i
              rcases this with ⟨i, hi⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
            simp [h0])
    have hmatch (n : ℕ) : (∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
          dirHDTemperedTube D (fun k => ((((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) +
            I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)))) =
        ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (dirHDTemperedTube D) (Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1))) :=
      integral_congr_ae (ae_of_all _ fun x => by
        have htube : Φ (x, 1 / (((n + N : ℕ) : ℝ) + 1)) ∈ ForwardTube2D m := fun k => by
          change |(((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ).im| <
            (((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)).re
          simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
          positivity
        dsimp only; rw [bhwExtend2D_eq_on_tube (dirHDTemperedTube_differentiableOn D) hso2 htube])
    exact tendsto_nhds_unique (hLHS.congr hmatch) hRHS
  have hsep_rev : ∀ x : Fin (m + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (f (Fin.rev i)).toFun) →
      (fun k : Fin m => (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
        (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) ∈ ExtendedTube2D m := by
    intro x hx
    let y : Fin (m + 1) → ℝ × ℝ := fun i => x (Fin.rev i)
    have hy : ∀ i, y i ∈ tsupport (f i).toFun := fun i => by simpa [y] using hx (Fin.rev i)
    have hmem := totalReversal2D_maps_extendedTube2D m (hsep y hy)
    convert hmem using 1
    funext k
    have hs1 : (Fin.rev k).succ = Fin.rev k.castSucc := by ext; simp [Fin.val_rev]; omega
    have hs2 : (Fin.rev k).castSucc = Fin.rev k.succ := by ext; simp [Fin.val_rev]
    dsimp only [totalReversal2D, y]
    rw [hs1, hs2, Fin.rev_rev, Fin.rev_rev]
    apply Prod.ext <;> (simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
  rw [heval (fun i => f (Fin.rev i)) hsep_rev, heval f hsep]
  let e : (Fin (m + 1) → ℝ × ℝ) ≃ᵐ (Fin (m + 1) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ × ℝ) Fin.revPerm
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => (volume : Measure (ℝ × ℝ))) Fin.revPerm
  rw [← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hex (i : Fin (m + 1)) : e x i = x (Fin.rev i) := by
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) => ℝ × ℝ) Fin.revPerm x (Fin.rev i)
    change Equiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ × ℝ) Fin.revPerm x i = x (Fin.rev i)
    rwa [show Fin.revPerm (Fin.rev i) = i from Fin.rev_rev i] at h
  have hprod_eq : (∏ i : Fin (m + 1), ((f (Fin.rev i)).toFun (e x i) : ℂ)) =
      ∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ) := by
    simp_rw [hex]
    exact Equiv.prod_comp Fin.revPerm fun i => ((f i).toFun (x i) : ℂ)
  rw [hprod_eq]
  by_cases hx : ∀ i : Fin (m + 1), x i ∈ tsupport (f i).toFun
  · congr 1
    have harg : (fun k : Fin m => (I * (((e x k.succ).1 - (e x k.castSucc).1 : ℝ) : ℂ),
          (((e x k.succ).2 - (e x k.castSucc).2 : ℝ) : ℂ))) =
        totalReversal2D m (fun k : Fin m => (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
          (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) := by
      funext k
      have hs1 : (Fin.rev k).succ = Fin.rev k.castSucc := by ext; simp [Fin.val_rev]; omega
      have hs2 : (Fin.rev k).castSucc = Fin.rev k.succ := by ext; simp [Fin.val_rev]
      dsimp only [totalReversal2D]; rw [hex, hex, ← hs1, ← hs2]
      apply Prod.ext <;> (simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
    rw [harg]
    exact bhwExtend2D_total_reversal_symmetry (dirHDTemperedTube_differentiableOn D) hso2 hrev_jost (hsep x hx)
  · push Not at hx; rcases hx with ⟨i, hi⟩
    have h0 : (∏ j : Fin (m + 1), ((f j).toFun (x j) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
    simp [h0]

/-! ### 2. OS Laplace–Fourier Tempered-Distribution Interface & Unconditional `n = 2` Discharge -/

/-- **Explicit OS Laplace–Fourier Tempered-Distribution Representation Interface** for
`(k + 1)`-point continuum Half-Dirichlet `φ⁴₂` (`m > 0, lam ≥ 0`): packages a finite-order
tempered forward-cone distribution `data : DirHDTemperedNPointData k` (arbitrary `derivOrder : ℕ`,
covering all tempered distributions supported in `Γ_+^k` per Osterwalder–Schrader 1975 Theorem 4.1
and the Schwartz/Vladimirov orthant structure theorem), `SO(2)` invariance of `dirHDTemperedTube data`
on `ForwardTube2D k`, and exact Euclidean Schwinger matching on all strictly time-ordered
`TestFnR2` tuples.

* **Unconditionally discharged at `k = 1` (`n = 2`)** for ALL interacting `m > 0, lam ≥ 0`
  (`dirHDTwoPointOSLaplaceRep`, with `derivOrder = 0`).
* **Conditional for `k ≥ 2` (`n ≥ 3`):** isolates the OS 1975 Theorem 4.1 multi-variable nuclear
  Laplace–Fourier representation step beyond the unconditional `E0'` growth and multi-cut
  `H ≥ |P|` tubes proved in `ContinuumHDGeneralWightmanOSGrowth`. -/
structure DirHDNPointOSLaplaceRep {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) where
  data : DirHDTemperedNPointData k
  so2_invariant : ∀ (θ : ℝ) (ζ : Fin k → ℂ × ℂ), ζ ∈ ForwardTube2D k →
    rot2DCVec k (θ : ℂ) ζ ∈ ForwardTube2D k →
      dirHDTemperedTube data (rot2DCVec k (θ : ℂ) ζ) = dirHDTemperedTube data ζ
  euclid_match : ∀ g : Fin (k + 1) → TestFnR2,
    (∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
      ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1) →
    ((phi4R2HDSchwinger m hm lam hlam (k + 1) g : ℝ) : ℂ) =
      ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        dirHDTemperedTube data (fun j : Fin k =>
          ((((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ)))

private lemma phi4R2HDSchwinger_zero_at {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (g : Fin n → TestFnR2) (i₀ : Fin n) (h0 : g i₀ = 0) :
    phi4R2HDSchwinger m hm lam hlam n g = 0 := by
  have h1 := phi4R2HDSchwinger_update_sub hm hlam g i₀ 0 0
  have hupd : Function.update g i₀ 0 = g := by
    funext i; by_cases hi : i = i₀
    · subst hi; simp [h0]
    · simp [hi]
  have h00 : (0 : TestFnR2) - 0 = 0 := by ext x; simp
  rw [h00, hupd] at h1
  linarith

private lemma dirHDTwoPoint_euclid_kernel_match {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (g : Fin 2 → TestFnR2)
    (hord : ∀ x : Fin 2 → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) → (x 0).1 < (x 1).1) :
    ((phi4R2HDSchwinger m hm lam hlam 2 g : ℝ) : ℂ) =
      ∫ x : Fin 2 → ℝ × ℝ, (∏ i : Fin 2, ((g i).toFun (x i) : ℂ)) *
        dirHDTwoPointKernel hm hlam ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) := by
  by_cases hne0 : (tsupport (g 0).toFun).Nonempty
  · by_cases hne1 : (tsupport (g 1).toFun).Nonempty
    · let S₀ : Set (ℝ × ℝ) := tsupport (g 0).toFun
      let S₁ : Set (ℝ × ℝ) := tsupport (g 1).toFun
      have hc₀ : IsCompact (Prod.fst '' S₀) := (g 0).hasCompactSupport.image continuous_fst
      have hc₁ : IsCompact (Prod.fst '' S₁) := (g 1).hasCompactSupport.image continuous_fst
      let a : ℝ := sSup (Prod.fst '' S₀)
      let b : ℝ := sInf (Prod.fst '' S₁)
      obtain ⟨x₀, hx₀S, hx₀a⟩ := hc₀.sSup_mem (hne0.image Prod.fst)
      obtain ⟨x₁, hx₁S, hx₁b⟩ := hc₁.sInf_mem (hne1.image Prod.fst)
      have hab : a < b := by
        dsimp only [a, b]; rw [← hx₀a, ← hx₁b]
        exact hord ![x₀, x₁] fun i => by fin_cases i <;> simpa
      let c : ℝ := (a + b) / 2
      let δ : ℝ := (b - a) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let g₀' : TestFnR2 := (g 0).translate (-c, 0)
      let g₁' : TestFnR2 := (g 1).translate (-c, 0)
      have hg₀_supp : ∀ x : ℝ × ℝ, -δ < x.1 → g₀'.toFun x = 0 := fun x hx => by
        dsimp only [g₀']; rw [TestFnR2.translate_toFun]
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hle : (x - (-c, 0)).1 ≤ a := le_csSup hc₀.bddAbove ⟨_, hmem, rfl⟩
        simp only [Prod.fst_sub, sub_neg_eq_add] at hle
        dsimp only [c, δ] at hle hx; linarith
      have hg₁_supp : ∀ y : ℝ × ℝ, y.1 < δ → g₁'.toFun y = 0 := fun y hy => by
        dsimp only [g₁']; rw [TestFnR2.translate_toFun]
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hge : b ≤ (y - (-c, 0)).1 := csInf_le hc₁.bddBelow ⟨_, hmem, rfl⟩
        simp only [Prod.fst_sub, sub_neg_eq_add] at hge
        dsimp only [c, δ] at hge hy; linarith
      let p₀ : PosTestFnR2 :=
        { fn := g₀'.reflect1
          posSupp := fun x hx => by
            rw [TestFnR2.reflect1_toFun]; exact hg₀_supp (-x.1, x.2) (by dsimp only; linarith) }
      let p₁ : PosTestFnR2 :=
        { fn := g₁'
          posSupp := fun y hy => hg₁_supp y (by linarith) }
      have hS_tr : phi4R2HDSchwinger m hm lam hlam 2 g =
          phi4R2HDSchwinger m hm lam hlam 2
            ![p₀.fn.reflect1, ((p₁.translateSpace 0).translateTime 0 le_rfl).fn] := by
        rw [← phi4R2HDSchwinger_translate hm hlam (-c, 0) 2 g]
        congr 1; funext i; fin_cases i
        · ext x; simp [p₀, g₀', TestFnR2.reflect1_toFun]
        · ext x; simp [p₁, g₁', PosTestFnR2.translateTime, PosTestFnR2.translateSpace]
      rw [hS_tr, dirHDWightman2_euclid_match hm hlam p₀ p₁ le_rfl 0]
      let ν := dirHDWightmanMeasure2 hm hlam
      have : SigmaFinite ν := sigmaFinite_dirHDWightmanMeasure2 hm hlam
      -- Express `star (euclidLF p₀.fn z) * euclidLF p₁.fn z` as a position-space integral over `Fin 2 → ℝ × ℝ`
      have hprod_z (z : ℂ) :
          coneExpKernel (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) z * starRingEnd ℂ (euclidLF p₀.fn z) * euclidLF p₁.fn z =
            ∫ x : Fin 2 → ℝ × ℝ, (((g₀'.toFun (x 0) : ℂ) * (g₁'.toFun (x 1) : ℂ))) *
              coneExpKernel ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) z := by
        have h0c : coneExpKernel (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) z = 1 := by unfold coneExpKernel; simp
        rw [h0c, one_mul]
        have hL0 : starRingEnd ℂ (euclidLF p₀.fn z) =
            ∫ u : ℝ × ℝ, ((g₀'.toFun u : ℂ) * coneExpKernel (-((u.1 : ℝ) : ℂ), -((u.2 : ℝ) : ℂ)) z) := by
          unfold euclidLF; rw [← integral_conj]
          let eR : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
          have hmpR : MeasurePreserving eR volume volume := by
            rw [Measure.volume_eq_prod]
            exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
          rw [← hmpR.integral_comp' (f := eR)]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          change starRingEnd ℂ (((g₀'.reflect1.toFun (-u.1, u.2) : ℝ) : ℂ) *
              coneExpKernel (((-u.1 : ℝ) : ℂ), ((u.2 : ℝ) : ℂ)) z) = _
          rw [TestFnR2.reflect1_toFun, neg_neg, map_mul, Complex.conj_ofReal]
          congr 1; unfold coneExpKernel; rw [← Complex.exp_conj]
          congr 1; simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        have hL1 : euclidLF p₁.fn z =
            ∫ v : ℝ × ℝ, ((g₁'.toFun v : ℂ) * coneExpKernel (((v.1 : ℝ) : ℂ), ((v.2 : ℝ) : ℂ)) z) := rfl
        rw [hL0, hL1]
        have hfin2 := integral_fintype_prod_eq_prod (ι := Fin 2)
          (μ := fun _ : Fin 2 => (volume : Measure (ℝ × ℝ)))
          (f := fun i : Fin 2 => fun y : ℝ × ℝ =>
            if i = 0 then (g₀'.toFun y : ℂ) * coneExpKernel (-((y.1 : ℝ) : ℂ), -((y.2 : ℝ) : ℂ)) z
            else (g₁'.toFun y : ℂ) * coneExpKernel (((y.1 : ℝ) : ℂ), ((y.2 : ℝ) : ℂ)) z)
        simp only [Fin.prod_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hfin2
        rw [← hfin2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have hsum : (-(((x 0).1 : ℝ) : ℂ), -(((x 0).2 : ℝ) : ℂ)) + ((((x 1).1 : ℝ) : ℂ), (((x 1).2 : ℝ) : ℂ)) =
            ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) := by
          apply Prod.ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
        rw [← hsum, coneExpKernel_add]; ring
      let F : ℂ → (Fin 2 → ℝ × ℝ) → ℂ := fun z x =>
        ((g₀'.toFun (x 0) : ℂ) * (g₁'.toFun (x 1) : ℂ)) *
          coneExpKernel ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) z
      have hF_joint : Integrable (Function.uncurry F) (ν.prod (volume : Measure (Fin 2 → ℝ × ℝ))) := by
        have hx_l1 : Integrable (fun x : Fin 2 → ℝ × ℝ => |g₀'.toFun (x 0)| * |g₁'.toFun (x 1)|)
            (volume : Measure (Fin 2 → ℝ × ℝ)) := by
          have hi0 : Integrable (fun y : ℝ × ℝ => |g₀'.toFun y|) volume :=
            g₀'.continuous.abs.integrable_of_hasCompactSupport (g₀'.hasCompactSupport.comp_left abs_zero)
          have hi1 : Integrable (fun y : ℝ × ℝ => |g₁'.toFun y|) volume :=
            g₁'.continuous.abs.integrable_of_hasCompactSupport (g₁'.hasCompactSupport.comp_left abs_zero)
          exact (Integrable.fintype_prod (ι := Fin 2)
            (f := fun i y => if i = 0 then |g₀'.toFun y| else |g₁'.toFun y|)
            (fun i => by fin_cases i <;> simpa)).congr (ae_of_all _ fun x => by simp [Fin.prod_univ_two])
        have hdom := (dirHDWightmanMeasure2_integrable_exp_neg hm hlam (by positivity : 0 < 2 * δ)).mul_prod hx_l1
        have hcontF : Continuous (Function.uncurry F) := by
          unfold Function.uncurry F coneExpKernel
          refine ((Complex.continuous_ofReal.comp (g₀'.continuous.comp ((continuous_apply 0).comp continuous_snd))).mul
            (Complex.continuous_ofReal.comp (g₁'.continuous.comp ((continuous_apply 1).comp continuous_snd)))).mul ?_
          fun_prop
        refine hdom.mono' hcontF.aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dirHDWightmanMeasure2_ae_cone hm hlam)] with ⟨z, x⟩ hz
        dsimp only [Function.uncurry, F]
        by_cases hx0 : (x 0).1 ≤ -δ
        · by_cases hx1 : δ ≤ (x 1).1
          · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            have hker : ‖coneExpKernel ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) z‖ ≤
                Real.exp (-(2 * δ) * z.re) := by
              unfold coneExpKernel; rw [Complex.norm_exp]
              refine Real.exp_le_exp.mpr ?_
              have hre : (-((((x 1).1 - (x 0).1 : ℝ) : ℂ)) * (z.re : ℂ) +
                  I * ((((x 1).2 - (x 0).2 : ℝ) : ℂ)) * (z.im : ℂ)).re = -((x 1).1 - (x 0).1) * z.re := by
                simp [Complex.add_re, Complex.mul_re]
              rw [hre]; nlinarith [show 0 ≤ z.re from (abs_nonneg _).trans hz]
            calc |g₀'.toFun (x 0)| * |g₁'.toFun (x 1)| *
                  ‖coneExpKernel ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) z‖
                ≤ |g₀'.toFun (x 0)| * |g₁'.toFun (x 1)| * Real.exp (-(2 * δ) * z.re) :=
                  mul_le_mul_of_nonneg_left hker (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              _ = Real.exp (-(2 * δ) * z.re) * (|g₀'.toFun (x 0)| * |g₁'.toFun (x 1)|) := by ring
          · push Not at hx1
            simp [hg₁_supp (x 1) hx1]
        · push Not at hx0
          simp [hg₀_supp (x 0) hx0]
      change ∫ z, coneExpKernel (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) z * starRingEnd ℂ (euclidLF p₀.fn z) * euclidLF p₁.fn z ∂ν = _
      simp_rw [hprod_z]
      rw [integral_integral_swap hF_joint]
      let v : ℝ × ℝ := (-c, 0)
      let eT : (Fin 2 → ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ × ℝ) :=
        MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight v
      have hmpT : MeasurePreserving eT volume volume := by
        refine ⟨eT.measurable, ?_⟩
        change Measure.map (fun x i => x i + v) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
        rw [Measure.pi_map_pi fun _ => (measurable_add_const v).aemeasurable]
        congr 1; funext _; exact (measurePreserving_add_right volume v).map_eq
      rw [← hmpT.integral_comp' (f := eT)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [F, dirHDTwoPointKernel, ν]
      rw [integral_const_mul, Fin.prod_univ_two]
      have h0e : g₀'.toFun (eT x 0) = (g 0).toFun (x 0) := by
        change ((g 0).translate (-c, 0)).toFun (x 0 + (-c, 0)) = _; rw [TestFnR2.translate_toFun]; simp
      have h1e : g₁'.toFun (eT x 1) = (g 1).toFun (x 1) := by
        change ((g 1).translate (-c, 0)).toFun (x 1 + (-c, 0)) = _; rw [TestFnR2.translate_toFun]; simp
      have hd1 : (eT x 1).1 - (eT x 0).1 = (x 1).1 - (x 0).1 := by
        change ((x 1 + (-c, 0)).1 - (x 0 + (-c, 0)).1) = _; simp
      have hd2 : (eT x 1).2 - (eT x 0).2 = (x 1).2 - (x 0).2 := by
        change ((x 1 + (-c, 0)).2 - (x 0 + (-c, 0)).2) = _; simp
      rw [h0e, h1e, hd1, hd2]
    · rw [Set.not_nonempty_iff_eq_empty] at hne1
      have hg1 : g 1 = 0 := by
        ext y; exact image_eq_zero_of_notMem_tsupport (by simp [hne1])
      rw [phi4R2HDSchwinger_zero_at hm hlam g 1 hg1, Complex.ofReal_zero]
      symm; refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      simp [Fin.prod_univ_two, hg1]
  · rw [Set.not_nonempty_iff_eq_empty] at hne0
    have hg0 : g 0 = 0 := by
      ext y; exact image_eq_zero_of_notMem_tsupport (by simp [hne0])
    rw [phi4R2HDSchwinger_zero_at hm hlam g 0 hg0, Complex.ofReal_zero]
    symm; refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    simp [Fin.prod_univ_two, hg0]

/-- **Unconditional Discharge at `k = 1` (`n = 2`)** for ALL interacting `m > 0, lam ≥ 0`:
every Half-Dirichlet continuum `φ⁴₂` theory unconditionally satisfies `DirHDNPointOSLaplaceRep hm hlam 1`
(with `derivOrder = 0`), and its reconstructed smeared 2-point Wightman distribution equals
`dirHDWightman2 hm hlam`. -/
def dirHDTwoPointOSLaplaceRep {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    DirHDNPointOSLaplaceRep hm hlam 1 where
  data :=
    { derivOrder := 0
      ν := (dirHDWightmanMeasure2 hm hlam).map (fun z : ℂ => fun _ : Fin 1 => z)
      coneSupp := by
        have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
        have hms : MeasurableSet {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} := by
          rw [show {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} =
              ⋂ k : Fin 1, {p : Fin 1 → ℂ | |(p k).im| ≤ (p k).re} by ext; simp]
          exact MeasurableSet.iInter fun k => measurableSet_le
            ((Complex.continuous_im.comp (continuous_apply k)).abs.measurable)
            (Complex.continuous_re.comp (continuous_apply k)).measurable
        exact (ae_map_iff hm1.aemeasurable hms).mpr ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz _ => hz)
      deg := 6
      tempered := by
        have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
        have hmf : Measurable (fun p : Fin 1 → ℂ => ∏ k : Fin 1, (1 + (p k).re)⁻¹ ^ 6) :=
          Finset.measurable_prod Finset.univ fun k _ =>
            (measurable_const.add (Complex.continuous_re.comp (continuous_apply k)).measurable).inv.pow_const 6
        rw [integrable_map_measure hmf.aestronglyMeasurable hm1.aemeasurable]
        simpa [Function.comp_def, Fin.prod_univ_one] using dirHDWightmanMeasure2_integrable_inv_pow6 hm hlam
      ρ := fun _ => 1
      ρ_meas := aestronglyMeasurable_const
      ρ_bound := 1
      ρ_bound_nonneg := zero_le_one
      ρ_le := ae_of_all _ fun _ => by simp }
  so2_invariant := fun θ ζ hζ hθ => by
    have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
    have heq (η : Fin 1 → ℂ × ℂ) :
        tubeDerivPoly 0 η * (∫ p : Fin 1 → ℂ, (1 : ℂ) * ∏ k : Fin 1, coneExpKernel (η k) (p k)
          ∂((dirHDWightmanMeasure2 hm hlam).map (fun z : ℂ => fun _ : Fin 1 => z))) =
        dirHDTwoPointKernel hm hlam (η 0) := by
      rw [tubeDerivPoly_zero, one_mul, integral_map hm1.aemeasurable (by
        simp only [one_mul]
        exact (continuous_finsetProd Finset.univ
          (f := fun k (p : Fin 1 → ℂ) => coneExpKernel (η k) (p k)) fun k _ => by
            unfold coneExpKernel; fun_prop).aestronglyMeasurable)]
      simp only [one_mul, Fin.prod_univ_one]; rfl
    change tubeDerivPoly 0 (rot2DCVec 1 (θ : ℂ) ζ) *
        (∫ p : Fin 1 → ℂ, (1 : ℂ) * ∏ k : Fin 1, coneExpKernel (rot2DCVec 1 (θ : ℂ) ζ k) (p k) ∂_) =
      tubeDerivPoly 0 ζ *
        (∫ p : Fin 1 → ℂ, (1 : ℂ) * ∏ k : Fin 1, coneExpKernel (ζ k) (p k) ∂_)
    rw [heq, heq]
    exact dirHDTwoPointKernel_so2_invariant hm hlam θ (hζ 0) (hθ 0)
  euclid_match := fun g hord => by
    have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
    have htube_eq (η : Fin 1 → ℂ × ℂ) :
        tubeDerivPoly 0 η * (∫ p : Fin 1 → ℂ, (1 : ℂ) * ∏ k : Fin 1, coneExpKernel (η k) (p k)
          ∂((dirHDWightmanMeasure2 hm hlam).map (fun z : ℂ => fun _ : Fin 1 => z))) =
        dirHDTwoPointKernel hm hlam (η 0) := by
      rw [tubeDerivPoly_zero, one_mul, integral_map hm1.aemeasurable (by
        simp only [one_mul]
        exact (continuous_finsetProd Finset.univ
          (f := fun k (p : Fin 1 → ℂ) => coneExpKernel (η k) (p k)) fun k _ => by
            unfold coneExpKernel; fun_prop).aestronglyMeasurable)]
      simp only [one_mul, Fin.prod_univ_one]; rfl
    rw [dirHDTwoPoint_euclid_kernel_match hm hlam g fun x hx => hord x hx 0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [dirHDTemperedTube]
    rw [htube_eq]; rfl

theorem dirHDTwoPointOSLaplaceRep_wightman_eq {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f g : TestFnR2) :
    dirHDTemperedWightman (dirHDTwoPointOSLaplaceRep hm hlam).data ![f, g] =
      dirHDWightman2 hm hlam f g := by
  rw [dirHDTemperedWightman_zero_order _ rfl]
  unfold dirHDTwoPointOSLaplaceRep dirHDWightman2; dsimp only
  have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
  simp only [one_mul]
  rw [integral_map hm1.aemeasurable (continuous_nPointMinkFourier ![f, g]).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [nPointMinkFourier]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vertexMom, Fin.val_zero, lt_self_iff_false,
    ↓reduceDIte, zero_lt_one, zero_sub, Fin.val_one, sub_zero, Nat.succ_pos]
  rw [minkFourier_conj]

end TemperedNPointBridge

end

end SymmetryPhysics.QFT2D.Phi42D
