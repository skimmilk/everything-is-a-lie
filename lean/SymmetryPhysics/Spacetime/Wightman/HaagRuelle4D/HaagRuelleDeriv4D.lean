/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleInner4D

/-!
# Strong Time Differentiability & Cook `O((1 + |t|)^{-3/2})` Derivative Bound

Establishes strong time differentiability and Cook's integrable derivative decay for the 4D
Haag–Ruelle approximating states:

1. **Multilinear Continuity (`tendsto_evalPureStarWord`, `tendsto_haagRuelleOpFn_deriv`,
   `continuous_haagRuelleOpFn`):**
   Joint continuity of `evalPureStarWord` on `Fin n → TestFn4D` and Fréchet-space differentiability
   and continuity of `t ↦ haagRuelleOpFn hm h χ t g`.
2. **Strong Time Differentiability (`hasDerivAt_haagRuelleApproxState`):**
   `t ↦ haagRuelleApproxState F hm b α h χ g t` is strongly differentiable in `H` everywhere on `ℝ`
   with derivative `∑ i, haagRuelleApproxState ... (Function.update χ i (χ i).negDeriv) g t`.
3. **Cook's Method `O((1 + |t|)^{-3/2})` Derivative Bound (`haagRuelleApproxState_deriv_bound`):**
   Each differentiated slot has zero 1-particle state (`filtered_packet_deriv_vac_eq_zero`), so
   every crossing 2-block vanishes and `‖(d/dt) Φ(t)‖ ≤ C (1 + |t|)^{-3/2}` for all `t ∈ ℝ`,
   unconditionally for all smooth compactly supported momentum profiles `g_1, …, g_n : MomProfile3D`.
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

private lemma evalPureStarWord_slot_sub {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (u₁ u₂ : Fin n → TestFn4D) (i₀ : Fin n),
      (∀ j, j ≠ i₀ → u₁ j = u₂ j) →
      (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₁ j)) : H) -
      (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₂ j)) : H) =
      (evalPureStarWord F (List.ofFn fun j => (b j, α j, if j = i₀ then u₁ i₀ - u₂ i₀ else u₁ j)) : H)
  | 0, _, _, _, _, i₀, _ => i₀.elim0
  | n + 1, b, α, u₁, u₂, i₀, hagree => by
    revert hagree
    refine Fin.cases ?_ (fun i' => ?_) i₀
    · intro hagree
      have htail : (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₁ j.succ)) =
          (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₂ j.succ)) :=
        congr_arg List.ofFn (funext fun j => by congr 2; exact hagree j.succ (Fin.succ_ne_zero j))
      have htail2 : (List.ofFn fun j : Fin n => (b j.succ, α j.succ,
          if j.succ = (0 : Fin (n + 1)) then u₁ 0 - u₂ 0 else u₁ j.succ)) =
          (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₁ j.succ)) :=
        congr_arg List.ofFn (funext fun j => by simp [Fin.succ_ne_zero])
      simp only [List.ofFn_succ, evalPureStarWord, htail, htail2, ↓reduceIte]
      cases b 0 <;> simp [pureFieldOrAdj, map_sub]
    · intro hagree
      have h0 : u₁ 0 = u₂ 0 := hagree 0 (Fin.succ_ne_zero i').symm
      have ih := evalPureStarWord_slot_sub F (fun j => b j.succ) (fun j => α j.succ)
        (fun j => u₁ j.succ) (fun j => u₂ j.succ) i'
        (fun j hj => hagree j.succ (fun h => hj (Fin.succ_injective _ h)))
      have hsub_dom : evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₁ j.succ)) -
          evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₂ j.succ)) =
          evalPureStarWord F (List.ofFn fun j : Fin n =>
            (b j.succ, α j.succ, if j = i' then u₁ i'.succ - u₂ i'.succ else u₁ j.succ)) :=
        Subtype.ext ih
      simp only [List.ofFn_succ, evalPureStarWord, h0, (Fin.succ_ne_zero i').symm, ↓reduceIte]
      have hmap : (pureFieldOrAdj F (b 0) (α 0) (u₂ 0)
          (evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₁ j.succ))) : H) -
          (pureFieldOrAdj F (b 0) (α 0) (u₂ 0)
          (evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₂ j.succ))) : H) =
          (pureFieldOrAdj F (b 0) (α 0) (u₂ 0)
          (evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₁ j.succ)) -
           evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u₂ j.succ))) : H) := by
        cases b 0 <;> simp [pureFieldOrAdj, map_sub]
      rw [hmap, hsub_dom]
      congr 4; funext j; simp [Fin.succ_inj]

private lemma evalPureStarWord_slot_smul {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (u : Fin n → TestFn4D) (i₀ : Fin n) (c : ℂ),
      c • (evalPureStarWord F (List.ofFn fun j => (b j, α j, u j)) : H) =
      (evalPureStarWord F (List.ofFn fun j => (b j, α j, if j = i₀ then c • u i₀ else u j)) : H)
  | 0, _, _, _, i₀, _ => i₀.elim0
  | n + 1, b, α, u, i₀, c => by
    refine Fin.cases ?_ (fun i' => ?_) i₀
    · have htail : (List.ofFn fun j : Fin n => (b j.succ, α j.succ,
          if j.succ = (0 : Fin (n + 1)) then c • u 0 else u j.succ)) =
          (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u j.succ)) :=
        congr_arg List.ofFn (funext fun j => by simp [Fin.succ_ne_zero])
      simp only [List.ofFn_succ, evalPureStarWord, htail, ↓reduceIte]
      cases b 0 <;> simp [pureFieldOrAdj, map_smul]
    · have ih := evalPureStarWord_slot_smul F (fun j => b j.succ) (fun j => α j.succ)
        (fun j => u j.succ) i' c
      have hdom : c • evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u j.succ)) =
          evalPureStarWord F (List.ofFn fun j : Fin n =>
            (b j.succ, α j.succ, if j = i' then c • u i'.succ else u j.succ)) :=
        Subtype.ext ih
      simp only [List.ofFn_succ, evalPureStarWord, (Fin.succ_ne_zero i').symm, ↓reduceIte]
      have hmap : c • (pureFieldOrAdj F (b 0) (α 0) (u 0)
          (evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u j.succ))) : H) =
          (pureFieldOrAdj F (b 0) (α 0) (u 0)
          (c • evalPureStarWord F (List.ofFn fun j : Fin n => (b j.succ, α j.succ, u j.succ))) : H) := by
        cases b 0 <;> simp [pureFieldOrAdj, map_smul]
      rw [hmap, hdom]
      congr 4; funext j; simp [Fin.succ_inj]

private lemma evalPureStarWord_telescope {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (u₁ u₂ : Fin n → TestFn4D) :
    (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₁ j)) : H) -
    (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₂ j)) : H) =
    ∑ i : Fin n,
      (evalPureStarWord F (List.ofFn fun j : Fin n =>
        (b j, α j, if j.1 < i.1 then u₂ j else if j = i then u₁ i - u₂ i else u₁ j)) : H) := by
  let hyb (m : ℕ) : Fin n → TestFn4D := fun j => if j.1 < m then u₂ j else u₁ j
  let v (m : ℕ) : H := (evalPureStarWord F (List.ofFn fun j => (b j, α j, hyb m j)) : H)
  have hv0 : v 0 = (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₁ j)) : H) := by simp [v, hyb]
  have hvn : v n = (evalPureStarWord F (List.ofFn fun j => (b j, α j, u₂ j)) : H) := by
    dsimp only [v, hyb]; congr 3; funext j; simp [j.isLt]
  have htel : v 0 - v n = ∑ i : Fin n, (v i.1 - v (i.1 + 1)) := by
    have hsum : ∀ k : ℕ, v 0 - v k = ∑ m ∈ Finset.range k, (v m - v (m + 1)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel
    rw [hsum n, ← Fin.sum_univ_eq_sum_range (fun m => v m - v (m + 1)) n]
  rw [← hv0, ← hvn, htel]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstep := evalPureStarWord_slot_sub F b α (hyb i.1) (hyb (i.1 + 1)) i fun j hj => by
    have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
    dsimp only [hyb]; split_ifs <;> first | rfl | omega
  rw [hstep]; congr 3; funext j
  dsimp only [hyb]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
    by_cases hlt : j.1 < i.1 <;> simp [hji, hlt]

lemma tendsto_evalPureStarWord {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    {ι : Type*} {l : Filter ι} {u : ι → Fin n → TestFn4D} {v : Fin n → TestFn4D}
    (hu : ∀ j : Fin n, Tendsto (fun x => u x j) l (𝓝 (v j))) :
    Tendsto (fun x => (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, u x j)) : H))
      l (𝓝 (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, v j)) : H)) := by
  obtain ⟨⟨s, C₀, hC₀, hbd⟩, _⟩ := evalPureStarWord_joint_bound F b α
  let p := s.sup (schwartzSeminormFamily ℂ Momentum ℂ)
  have hp_zero (j : Fin n) : Tendsto (fun x => p (u x j - v j)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_ev (km : ℕ × ℕ) : ∀ᶠ x in l, SchwartzMap.seminorm ℂ km.1 km.2 (u x j - v j) < ε / 2 :=
      ((schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds (fun x => u x j) (v j)).mp (hu j) km (ε / 2) (half_pos hε)
    filter_upwards [(Filter.eventually_all_finset s).mpr fun km _ => h_ev km] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)]
    have hle : p (u x j - v j) ≤ ε / 2 :=
      Seminorm.finset_sup_apply_le (half_pos hε).le fun km hkm => (hx km hkm).le
    linarith
  have hp_bd (j : Fin n) : ∀ᶠ x in l, p (u x j) ≤ p (v j) + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp (hp_zero j)) 1 zero_lt_one] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p _)] at hx
    have htri : p (u x j) ≤ p (u x j - v j) + p (v j) := by
      simpa [sub_add_cancel] using map_add_le_add p (u x j - v j) (v j)
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun x => C₀ * ∑ i : Fin n, p (u x i - v i) *
      ∏ j ∈ Finset.univ.erase i, (p (v j) + 1)) ?_ ?_
  · filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).mpr fun j _ => hp_bd j] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), evalPureStarWord_telescope F.toPureWightmanField4D b α (u x) v]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hself : (if i.1 < i.1 then v i else if i = i then u x i - v i else u x i) = u x i - v i := by simp
    rw [hself]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j hj => ?_) (apply_nonneg _ _)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hlt : j.1 < i.1
    · simp only [hlt, ↓reduceIte]; linarith
    · simp only [hlt, hji, ↓reduceIte]; exact hx j (Finset.mem_univ j)
  · have hsum : Tendsto (fun x => ∑ i : Fin n, p (u x i - v i) * ∏ j ∈ Finset.univ.erase i, (p (v j) + 1)) l (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (hp_zero i).mul_const (∏ j ∈ Finset.univ.erase i, (p (v j) + 1))
    simpa using hsum.const_mul C₀

lemma tendsto_haagRuelleOpFn_deriv {m : ℝ} (hm : 0 < m) (h : TestFn4D) (χ : TimeWindow1D)
    (t : ℝ) (g : MomProfile3D) :
    Tendsto (fun δ : ℝ => ((δ⁻¹ : ℝ) : ℂ) •
        (haagRuelleOpFn hm h χ (t + δ) g - haagRuelleOpFn hm h χ t g))
      (𝓝[≠] 0) (𝓝 (haagRuelleOpFn hm h χ.negDeriv t g)) := by
  have h1 := ((schwartzConv4DCLM h).continuous.continuousAt.tendsto).comp
    (tendsto_timeSmearedPacket_deriv hm χ t (g.mulTwoOmega hm))
  rw [schwartzConv4DCLM_apply] at h1
  refine h1.congr fun δ => ?_
  dsimp only [Function.comp_def, haagRuelleOpFn, covTimeSmearedPacket]
  rw [map_smul, map_sub, schwartzConv4DCLM_apply, schwartzConv4DCLM_apply]

lemma continuous_haagRuelleOpFn {m : ℝ} (hm : 0 < m) (h : TestFn4D) (χ : TimeWindow1D)
    (g : MomProfile3D) :
    Continuous fun t : ℝ => haagRuelleOpFn hm h χ t g := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := tendsto_haagRuelleOpFn_deriv hm h χ t g
  have h0 : Tendsto (fun δ : ℝ => ((δ : ℝ) : ℂ) •
      (((δ⁻¹ : ℝ) : ℂ) • (haagRuelleOpFn hm h χ (t + δ) g - haagRuelleOpFn hm h χ t g)))
      (𝓝[≠] 0) (𝓝 (0 : TestFn4D)) := by
    have hc : Tendsto (fun δ : ℝ => ((δ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hc.smul hd
  have hsub : Tendsto (fun δ : ℝ => haagRuelleOpFn hm h χ (t + δ) g - haagRuelleOpFn hm h χ t g)
      (𝓝[≠] 0) (𝓝 (0 : TestFn4D)) := by
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : δ ≠ 0 := hδ
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ', Complex.ofReal_one, one_smul]
  have hadd : Tendsto (fun δ : ℝ => haagRuelleOpFn hm h χ (t + δ) g)
      (𝓝[≠] 0) (𝓝 (haagRuelleOpFn hm h χ t g)) := by
    simpa using hsub.add_const (haagRuelleOpFn hm h χ t g)
  have hnhds : Tendsto (fun δ : ℝ => haagRuelleOpFn hm h χ (t + δ) g)
      (𝓝 0) (𝓝 (haagRuelleOpFn hm h χ t g)) := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hadd hs)
    refine Filter.mem_of_superset hU fun δ hδU => ?_
    by_cases hδ0 : δ = 0
    · subst hδ0; simpa [add_zero] using mem_of_mem_nhds hs
    · exact hUsub ⟨hδU, hδ0⟩
  have hshift : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_sub_right t).tendsto t
  exact (hnhds.comp hshift).congr fun s => by simp [add_sub_cancel]

/-- **Strong Time Differentiability of Haag–Ruelle Approximating States (`hasDerivAt_haagRuelleApproxState`):**
For every `t : ℝ`, `haagRuelleApproxState` has strong derivative
`∑ i : Fin n, haagRuelleApproxState ... (Function.update χ i (χ i).negDeriv) g t` in `H`. -/
theorem hasDerivAt_haagRuelleApproxState {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (t : ℝ) :
    HasDerivAt (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g)
      (∑ i : Fin n, haagRuelleApproxState F.toPureWightmanField4D hm b α h
        (Function.update χ i (χ i).negDeriv) g t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let u (s : ℝ) (j : Fin n) : TestFn4D := haagRuelleOpFn hm (h j) (χ j) s (g j)
  let hyb (δ : ℝ) (i j : Fin n) : TestFn4D :=
    if j.1 < i.1 then u t j
    else if j = i then ((δ⁻¹ : ℝ) : ℂ) • (u (t + δ) i - u t i)
    else u (t + δ) j
  let lim_slot (i j : Fin n) : TestFn4D :=
    haagRuelleOpFn hm (h j) (Function.update χ i (χ i).negDeriv j) t (g j)
  have heq : ∀ δ : ℝ, δ⁻¹ • (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g (t + δ) -
      haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g t) =
      ∑ i : Fin n, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, hyb δ i j)) : H) := fun δ => by
    change δ⁻¹ • ((evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, u (t + δ) j)) : H) -
      (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, u t j)) : H)) = _
    rw [evalPureStarWord_telescope F.toPureWightmanField4D b α (u (t + δ)) (u t), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show δ⁻¹ • (evalPureStarWord F.toPureWightmanField4D _ : H) =
        ((δ⁻¹ : ℝ) : ℂ) • (evalPureStarWord F.toPureWightmanField4D _ : H) from (Complex.coe_smul _ _).symm,
      evalPureStarWord_slot_smul F.toPureWightmanField4D b α _ i ((δ⁻¹ : ℝ) : ℂ)]
    congr 3; funext j; dsimp only [hyb]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [heq]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hlim_eq : haagRuelleApproxState F.toPureWightmanField4D hm b α h (Function.update χ i (χ i).negDeriv) g t =
      (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, lim_slot i j)) : H) := rfl
  rw [hlim_eq]
  refine tendsto_evalPureStarWord F b α fun j => ?_
  dsimp only [hyb, lim_slot]
  by_cases hlt : j.1 < i.1
  · have hne : j ≠ i := fun h => by subst h; omega
    simp only [hlt, ↓reduceIte, Function.update_of_ne hne]
    exact tendsto_const_nhds
  · by_cases hji : j = i
    · subst hji
      simp only [hlt, ↓reduceIte, Function.update_self]
      exact tendsto_haagRuelleOpFn_deriv hm (h j) (χ j) t (g j)
    · simp only [hlt, hji, ↓reduceIte, Function.update_of_ne hji]
      have hc := ((continuous_haagRuelleOpFn hm (h j) (χ j) (g j)).comp (continuous_const_add t)).tendsto 0
      simpa [Function.comp_def, u] using hc.mono_left nhdsWithin_le_nhds

/-- **Cook's Method `O((1 + |t|)^{-3/2})` Derivative Bound (`haagRuelleApproxState_deriv_bound`):**
Unconditionally in any 4D local bosonic Wightman theory with isolated mass shell `0 < m < M` and
unique vacuum, the time derivative of `haagRuelleApproxState` decays as `O((1 + |t|)^{-3/2})` for
all smooth compactly supported momentum profiles `g_1, …, g_n : MomProfile3D`. -/
theorem haagRuelleApproxState_deriv_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖∑ i : Fin n, haagRuelleApproxState F.toPureWightmanField4D hm b α h
        (Function.update χ i (χ i).negDeriv) g t‖ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
  have hslot (i : Fin n) : ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ t : ℝ,
      ‖haagRuelleApproxState F.toPureWightmanField4D hm b α h
        (Function.update χ i (χ i).negDeriv) g t‖ ≤ Ci * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
    let χ' := Function.update χ i (χ i).negDeriv
    obtain ⟨C, hC_nn, hC⟩ := haagRuelleApproxState_inner_bound_eq F hcomm hm hmM hiso hvac
      b α h hh χ' g b α h hh χ' g
    have hperm0 : (∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b j) (α j) (h j) (χ' j) (g j),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b (σ j)) (α (σ j)) (h (σ j)) (χ' (σ j)) (g (σ j))⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi0 : haagRuelleOneParticle F.toPureWightmanField4D hm (b i) (α i) (h i) (χ' i) (g i) = 0 := by
        dsimp only [haagRuelleOneParticle, haagRuelleOpFn, χ']; rw [Function.update_self]
        exact filtered_packet_deriv_vac_eq_zero F hm hiso (b i) (α i) (hh i) (χ i) (g i) 0
      rw [hi0, inner_zero_left]
    refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun t => ?_⟩
    have hsq : ‖haagRuelleApproxState F.toPureWightmanField4D hm b α h χ' g t‖ ^ 2 ≤
        C * (1 + |t|) ^ (-3 : ℝ) := by
      have h1 := hC t
      rw [hperm0, sub_zero, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)] at h1
      exact h1
    have hpos : 0 < 1 + |t| := by positivity
    have hsq_eq : (Real.sqrt C * (1 + |t|) ^ (-(3 : ℝ) / 2)) ^ 2 = C * (1 + |t|) ^ (-3 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hC_nn, ← Real.rpow_natCast ((1 + |t|) ^ (-(3 : ℝ) / 2)) 2,
        ← Real.rpow_mul hpos.le]
      congr 2; norm_num
    rw [← hsq_eq] at hsq
    nlinarith [norm_nonneg (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ' g t),
      mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg hpos.le (-(3 : ℝ) / 2))]
  choose Ci hCi_nn hCi using hslot
  refine ⟨∑ i : Fin n, Ci i, Finset.sum_nonneg fun i _ => hCi_nn i, fun t => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hCi i t)

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
