/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplace

/-!
# Multivariable Real-Slice Identity Theorem on Convex Open Domains

Proves the complex-analytic uniqueness principle for Banach-space-valued holomorphic functions
on open convex subsets of `Fin m → ℂ` and `LCIdx d → ℂ`:

1. `multivar_eqOn_of_realBox`: two `ℂ`-differentiable functions on an open convex set
   `Ω ⊆ (Fin m → ℂ)` that agree on a non-empty real box around `x₀ ∈ Ω` agree on all of `Ω`.
2. `lc_eqOn_of_realBox`: lightcone-coordinate version for `Ω ⊆ (LCIdx d → ℂ)` agreeing on
   `tubeToLC (τ, y)` for all real `(τ, y)` near `(τ₀, y₀)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- 1D real-interval identity theorem on an open ball in `ℂ`. -/
private lemma eqOn_ball_of_realInterval {f g : ℂ → E} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (Metric.ball (x₀ : ℂ) δ))
    (hg : DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) δ))
    (heq : ∀ x : ℝ, |x - x₀| < δ → f (x : ℂ) = g (x : ℂ)) :
    Set.EqOn f g (Metric.ball (x₀ : ℂ) δ) := by
  have hfreq : ∃ᶠ z in nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ, f z = g z := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let t : ℝ := x₀ + min (ε / 2) (δ / 2)
    refine ⟨(t : ℂ), hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have : t - x₀ = min (ε / 2) (δ / 2) := by dsimp [t]; ring
      rw [this, abs_of_pos (lt_min (half_pos hε) (half_pos hδ))]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · apply heq t
      have : t - x₀ = min (ε / 2) (δ / 2) := by dsimp [t]; ring
      rw [this, abs_of_pos (lt_min (half_pos hε) (half_pos hδ))]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      have hreal : t = x₀ := Complex.ofReal_injective h0
      have : 0 < min (ε / 2) (δ / 2) := lt_min (half_pos hε) (half_pos hδ)
      dsimp [t] at hreal; linarith
  exact (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (x₀ : ℂ) δ).isPreconnected
    (Metric.mem_ball_self hδ) hfreq

/-- Multivariable identity theorem on a product polydisc from a real box. -/
private lemma eqOn_polydisc_of_realBox {m : ℕ} {f g : (Fin m → ℂ) → E} {x₀ : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i - (x₀ i : ℂ)‖ < δ})
    (hg : DifferentiableOn ℂ g {z | ∀ i, ‖z i - (x₀ i : ℂ)‖ < δ})
    (heq : ∀ x : Fin m → ℝ, (∀ i, |x i - x₀ i| < δ) → f (fun i => (x i : ℂ)) = g (fun i => (x i : ℂ))) :
    ∀ z : Fin m → ℂ, (∀ i, ‖z i - (x₀ i : ℂ)‖ < δ) → f z = g z := by
  have hstep : ∀ k : ℕ, k ≤ m →
      ∀ z : Fin m → ℂ, (∀ i, ‖z i - (x₀ i : ℂ)‖ < δ) →
        (∀ i : Fin m, k ≤ i.1 → ∃ r : ℝ, z i = (r : ℂ)) → f z = g z := by
    intro k
    induction k with
    | zero =>
      intro _ z hz hreal
      choose r hr using fun i : Fin m => hreal i (Nat.zero_le _)
      have hz_eq : z = fun i => (r i : ℂ) := funext hr
      rw [hz_eq]
      refine heq r fun i => ?_
      have hi := hz i; rw [hr i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hi
      exact hi
    | succ k ih =>
      intro hkm z hz hreal
      let i0 : Fin m := ⟨k, by omega⟩
      let slice : ℂ → (Fin m → ℂ) := fun u => Function.update z i0 u
      have hslice_mem : ∀ u ∈ Metric.ball (x₀ i0 : ℂ) δ, slice u ∈ {w | ∀ i, ‖w i - (x₀ i : ℂ)‖ < δ} := by
        intro u hu i
        by_cases hi : i = i0
        · subst hi; simpa [slice, Metric.mem_ball, dist_eq_norm] using hu
        · simpa [slice, Function.update_of_ne hi] using hz i
      have hslice_diff : Differentiable ℂ slice :=
        differentiable_pi.mpr fun i => by
          by_cases hi : i = i0
          · subst hi; simp [slice]
          · simp [slice, Function.update_of_ne hi, differentiable_const]
      have hf1 : DifferentiableOn ℂ (f ∘ slice) (Metric.ball (x₀ i0 : ℂ) δ) :=
        hf.comp hslice_diff.differentiableOn hslice_mem
      have hg1 : DifferentiableOn ℂ (g ∘ slice) (Metric.ball (x₀ i0 : ℂ) δ) :=
        hg.comp hslice_diff.differentiableOn hslice_mem
      have hreal_slice : ∀ x : ℝ, |x - x₀ i0| < δ → (f ∘ slice) (x : ℂ) = (g ∘ slice) (x : ℂ) := by
        intro x hx
        refine ih (by omega) (slice (x : ℂ)) (hslice_mem (x : ℂ) (by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx))
          fun i hi => ?_
        by_cases hEq : i = i0
        · subst hEq; exact ⟨x, by simp [slice]⟩
        · have hgt : k + 1 ≤ i.1 := by
            have : i.1 ≠ k := fun h => hEq (Fin.ext h)
            omega
          simpa [slice, Function.update_of_ne hEq] using hreal i hgt
      have hres := eqOn_ball_of_realInterval hδ hf1 hg1 hreal_slice (by
        simpa [Metric.mem_ball, dist_eq_norm] using hz i0)
      simpa [slice, Function.update_eq_self] using hres
  intro z hz
  exact hstep m le_rfl z hz fun i hi => absurd hi (not_le.mpr i.2)

/-- **Multivariable Identity Theorem on an Open Convex Set from a Real Box:**
if `f, g : (Fin m → ℂ) → E` are `ℂ`-differentiable on an open convex set `Ω` containing the
real point `x₀`, and `f = g` on all real points `x` near `x₀`, then `f = g` on all of `Ω`. -/
theorem multivar_eqOn_of_realBox {m : ℕ} {Ω : Set (Fin m → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {f g : (Fin m → ℂ) → E} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    {x₀ : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hball : {z : Fin m → ℂ | ∀ i, ‖z i - (x₀ i : ℂ)‖ < δ} ⊆ Ω)
    (heq : ∀ x : Fin m → ℝ, (∀ i, |x i - x₀ i| < δ) → f (fun i => (x i : ℂ)) = g (fun i => (x i : ℂ))) :
    Set.EqOn f g Ω := by
  have hpoly : ∀ z : Fin m → ℂ, (∀ i, ‖z i - (x₀ i : ℂ)‖ < δ) → f z = g z :=
    eqOn_polydisc_of_realBox hδ (hf.mono hball) (hg.mono hball) heq
  intro z hz
  let z₀ : Fin m → ℂ := fun i => (x₀ i : ℂ)
  let γ : ℂ → (Fin m → ℂ) := fun t => z₀ + t • (z - z₀)
  have hγ_diff : Differentiable ℂ γ :=
    (differentiable_const z₀).add (differentiable_id.smul_const (z - z₀))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ (t : ℂ) ∈ Ω := fun t ht => by
    have hmem0 : z₀ ∈ Ω := hball fun i => by simp [z₀, hδ]
    have hconv := hΩ_conv hmem0 hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heqγ : γ (t : ℂ) = (1 - t) • z₀ + t • z := by
      ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [heqγ]; exact hconv
  let U : Set ℂ := γ ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage hγ_diff.continuous
  have hIcc_sub : (fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  have h0_mem : (0 : ℂ) ∈ U := hseg 0 ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℂ) ∈ U := hseg 1 ⟨zero_le_one, le_rfl⟩
  let V : Set ℂ := connectedComponentIn U 0
  have hV_open : IsOpen V := hU_open.connectedComponentIn
  have hV_pre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hIcc_conn : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have h1_mem_V : (1 : ℂ) ∈ V :=
    hIcc_conn.subset_connectedComponentIn (⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩) hIcc_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hV_sub : V ⊆ U := connectedComponentIn_subset U 0
  have hf1 : DifferentiableOn ℂ (f ∘ γ) V := hf.comp hγ_diff.differentiableOn (fun t ht => hV_sub ht)
  have hg1 : DifferentiableOn ℂ (g ∘ γ) V := hg.comp hγ_diff.differentiableOn (fun t ht => hV_sub ht)
  have hnear0 : (f ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (g ∘ γ) := by
    have hcont : ContinuousAt γ 0 := hγ_diff.continuous.continuousAt
    have hopen_p : IsOpen {w : Fin m → ℂ | ∀ i, ‖w i - z₀ i‖ < δ} := by
      have : {w : Fin m → ℂ | ∀ i, ‖w i - z₀ i‖ < δ} = Metric.ball z₀ δ := by
        ext w; simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq]
        rw [pi_norm_lt_iff hδ]; rfl
      rw [this]; exact Metric.isOpen_ball
    filter_upwards [hcont.preimage_mem_nhds (hopen_p.mem_nhds fun i => by simp [γ, hδ])] with t ht
    exact hpoly (γ t) ht
  have h0_mem_V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0_mem
  have heq_V := (hf1.analyticOnNhd hV_open).eqOn_of_preconnected_of_eventuallyEq
    (hg1.analyticOnNhd hV_open) hV_pre h0_mem_V hnear0
  have h1 := heq_V h1_mem_V
  simpa [γ] using h1

/-- **Lightcone Identity Theorem on an Open Convex Set from a Real `(τ, y)` Box:**
if `F, G : (LCIdx d → ℂ) → E` are `ℂ`-differentiable on an open convex `Ω ⊆ (LCIdx d → ℂ)`
and agree on `tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))` for all `(τ, y)` near `(τ₀, y₀)` with
`tubeToLC (τ₀, y₀) ∈ Ω`, then `F = G` on all of `Ω`. -/
theorem lc_eqOn_of_realBox {d : ℕ} {Ω : Set (LCIdx d → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {F G : (LCIdx d → ℂ) → E} (hF : DifferentiableOn ℂ F Ω) (hG : DifferentiableOn ℂ G Ω)
    {τ₀ y₀ : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ))) ∈ Ω)
    (heq : ∀ τ y : Fin d → ℝ, (∀ j, |τ j - τ₀ j| < δ ∧ |y j - y₀ j| < δ) →
      F (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))) = G (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))))) :
    Set.EqOn F G Ω := by
  let L : (Fin (d + d) → ℂ) →L[ℂ] (LCIdx d → ℂ) :=
    ContinuousLinearMap.pi fun ι : LCIdx d =>
      let pτ : (Fin (d + d) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd d ι.1)
      let py : (Fin (d + d) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd d ι.1)
      if ι.2 then ((2 : ℂ)⁻¹) • (pτ + I • py) else ((2 : ℂ)⁻¹) • (pτ - I • py)
  have hL_real (τ y : Fin d → ℝ) :
      L (Fin.append (fun j => (τ j : ℂ)) (fun j => (y j : ℂ))) =
        tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))) := by
    ext ⟨j, b⟩
    have h1 : Fin.append (fun j => (τ j : ℂ)) (fun j => (y j : ℂ)) (Fin.castAdd d j) = (τ j : ℂ) :=
      Fin.append_left _ _ j
    have h2 : Fin.append (fun j => (τ j : ℂ)) (fun j => (y j : ℂ)) (Fin.natAdd d j) = (y j : ℂ) :=
      Fin.append_right _ _ j
    cases b <;>
    · simp only [L, tubeToLC, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.pi_apply,
        FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.proj_apply, h1, h2,
        smul_eq_mul, div_eq_inv_mul]
  let Linv : (LCIdx d → ℂ) →L[ℂ] (Fin (d + d) → ℂ) :=
    ContinuousLinearMap.pi fun idx : Fin (d + d) =>
      if h : idx.1 < d then
        let j : Fin d := ⟨idx.1, h⟩
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LCIdx d => ℂ) (j, false) +
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LCIdx d => ℂ) (j, true)
      else
        let j : Fin d := ⟨idx.1 - d, by omega⟩
        I • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LCIdx d => ℂ) (j, false) -
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LCIdx d => ℂ) (j, true))
  have hL_Linv (w : LCIdx d → ℂ) : L (Linv w) = w := by
    ext ⟨j, b⟩
    have hj1 : (Fin.castAdd d j).1 < d := j.2
    have hj2 : ¬ (Fin.natAdd d j).1 < d := by simp
    have hcast1 : (⟨(Fin.castAdd d j).1, hj1⟩ : Fin d) = j := Fin.ext rfl
    have hcast2 : (⟨(Fin.natAdd d j).1 - d, by omega⟩ : Fin d) = j := Fin.ext (by simp)
    cases b
    · simp only [L, Linv, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.pi_apply,
        FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.proj_apply,
        hj1, hj2, ↓reduceDIte, smul_eq_mul]
      rw [hcast1, hcast2]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [L, Linv, ↓reduceIte, ContinuousLinearMap.pi_apply,
        FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.proj_apply,
        hj1, hj2, ↓reduceDIte, smul_eq_mul]
      rw [hcast1, hcast2]; ring_nf; rw [Complex.I_sq]; ring
  let Ω' : Set (Fin (d + d) → ℂ) := L ⁻¹' Ω
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage L.continuous
  have hΩ'_conv : Convex ℝ Ω' := hΩ_conv.linear_preimage (L.toLinearMap.restrictScalars ℝ)
  let x₀ : Fin (d + d) → ℝ := Fin.append τ₀ y₀
  have hx₀_mem : (fun i => (x₀ i : ℂ)) ∈ Ω' := by
    change L (fun i => (x₀ i : ℂ)) ∈ Ω
    have heq0 : (fun i => (x₀ i : ℂ)) = Fin.append (fun j => (τ₀ j : ℂ)) (fun j => (y₀ j : ℂ)) := by
      ext i
      by_cases hi : i.1 < d
      · have heqi : i = Fin.castAdd d ⟨i.1, hi⟩ := Fin.ext rfl
        rw [heqi]; simp only [x₀, Fin.append_left]
      · have heqi : i = Fin.natAdd d ⟨i.1 - d, by omega⟩ := Fin.ext (by simp; omega)
        rw [heqi]; simp only [x₀, Fin.append_right]
    rw [heq0, hL_real]; exact hmem
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ'_open (fun i => (x₀ i : ℂ)) hx₀_mem
  let δ' : ℝ := min δ δ₁
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  have hball' : {z : Fin (d + d) → ℂ | ∀ i, ‖z i - (x₀ i : ℂ)‖ < δ'} ⊆ Ω' := fun z hz => by
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ₁]
    intro i; exact (hz i).trans_le (min_le_right _ _)
  have heq' : ∀ x : Fin (d + d) → ℝ, (∀ i, |x i - x₀ i| < δ') →
      (F ∘ L) (fun i => (x i : ℂ)) = (G ∘ L) (fun i => (x i : ℂ)) := fun x hx => by
    let τ : Fin d → ℝ := fun j => x (Fin.castAdd d j)
    let y : Fin d → ℝ := fun j => x (Fin.natAdd d j)
    have hx_eq : (fun i => (x i : ℂ)) = Fin.append (fun j => (τ j : ℂ)) (fun j => (y j : ℂ)) := by
      ext i
      by_cases hi : i.1 < d
      · have heqi : i = Fin.castAdd d ⟨i.1, hi⟩ := Fin.ext rfl
        rw [heqi]; simp only [τ, Fin.append_left]
      · have heqi : i = Fin.natAdd d ⟨i.1 - d, by omega⟩ := Fin.ext (by simp; omega)
        rw [heqi]; simp only [y, Fin.append_right]
    simp only [Function.comp_apply, hx_eq, hL_real]
    refine heq τ y fun j => ⟨?_, ?_⟩
    · have h1 := (hx (Fin.castAdd d j)).trans_le (min_le_left _ _)
      simpa only [τ, x₀, Fin.append_left] using h1
    · have h2 := (hx (Fin.natAdd d j)).trans_le (min_le_left _ _)
      simpa only [y, x₀, Fin.append_right] using h2
  have hmain := multivar_eqOn_of_realBox hΩ'_open hΩ'_conv
    (hF.comp L.differentiable.differentiableOn fun _ hz => hz)
    (hG.comp L.differentiable.differentiableOn fun _ hz => hz) hδ' hball' heq'
  intro w hw
  have hLw : Linv w ∈ Ω' := by change L (Linv w) ∈ Ω; rw [hL_Linv]; exact hw
  have := hmain hLw
  simpa [Function.comp_apply, hL_Linv] using this

end

end SymmetryPhysics.QFT2D.Phi42D
