/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.OSHilbert.DwR2OSHilbert
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSStrongContinuity

/-!
# Strong Continuity of the Double-Well `φ⁴₂` Transfer Semigroup `T_t` and Spatial Unitary Group `U_a`

Establishes infinite-volume `L^∞`-equicontinuity of `dwR2SchwingerSym` from
`doubleWell_schwinger_sub_abs_le_of_le` and proves strong continuity on `DwR2OSHilbert`:

1. `dwR2SchwingerSym_sub_abs_le`: infinite-volume `L^∞`-equicontinuity bound;
2. `dwR2SpaceCLM_strong_continuous`: `a ↦ U_a u` is continuous on `ℝ` for every `u`;
3. `dwR2TransferCLM_strong_continuous`: `t ↦ T_t u` is continuous on `{t : ℝ // 0 ≤ t}` for every `u`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Infinite-volume `ℝ²` `L^∞`-equicontinuity bound for `dwR2SchwingerSym`. -/
theorem dwR2SchwingerSym_sub_abs_le {rad : ℕ} (hrad : 1 ≤ rad)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    {n : ℕ} (f g : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn rad) (hg : ∀ i, (g i).SupportedIn rad)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i, (f i).supNorm ≤ M) (hgM : ∀ i, (g i).supNorm ≤ M) :
    |dwR2SchwingerSym m hm lam hlam σ hσ n f - dwR2SchwingerSym m hm lam hlam σ hσ n g| ≤
      if n = 0 then 0 else
        Real.sqrt (2 * dwMomentConst m lam σ rad 2) *
          Real.sqrt (2 * dwMomentConst m lam σ rad (2 * (n - 1)) * (n - 1 : ℝ) * M ^ (2 * (n - 1)) + 1) *
          (∑ i : Fin n, (f i - g i).supNorm) :=
  le_of_tendsto ((tendsto_dwTorusSchwingerSym_subseq m hm lam hlam σ hσ n f).sub
      (tendsto_dwTorusSchwingerSym_subseq m hm lam hlam σ hσ n g)).abs
    ((dw_eventually_pow2_subseq_ge m hm lam hlam σ hσ (2 * rad + 2)).mono fun j hj =>
      doubleWell_schwinger_sub_abs_le_of_le hrad hj hm hlam hσ
        (Measure.le_intro fun _ _ _ => by
          rw [Measure.smul_apply, smul_eq_mul]
          exact le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        f g hf hg hM hfM hgM)

private lemma dw_supportedIn_translate_of_le_one {f : TestFnR2} {rad : ℕ} (hf : f.SupportedIn rad)
    {a : ℝ × ℝ} (ha1 : |a.1| ≤ 1) (ha2 : |a.2| ≤ 1) :
    (f.translate a).SupportedIn (rad + 1) := fun x hx => by
  simp only [TestFnR2.translate_toFun]
  have h1 := abs_le.mp ha1; have h2 := abs_le.mp ha2
  have hcast : ((rad + 1 : ℕ) : ℝ) = (rad : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hx
  refine hf (x.1 - a.1, x.2 - a.2) ?_
  rcases hx with h | h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

private lemma tendsto_dwR2ListSchwingerSym_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    (L : List TestFnR2) (a : Fin L.length → ℝ → ℝ × ℝ) (ha : ∀ i, Tendsto (a i) (𝓝 0) (𝓝 (0, 0))) :
    Tendsto (fun s : ℝ => dwR2SchwingerSym m hm lam hlam σ hσ L.length (fun i => (L.get i).translate (a i s)))
      (𝓝 0) (𝓝 (dwR2ListSchwingerSym m hm lam hlam σ hσ L)) := by
  let rad₀ : ℕ := max 1 (Finset.univ.sup fun i : Fin L.length => (L.get i).suppRadius)
  let rad : ℕ := rad₀ + 1
  have hrad : 1 ≤ rad := by omega
  let M : ℝ := ∑ i : Fin L.length, (L.get i).supNorm
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (L.get i).supNorm_nonneg
  have hf_supp : ∀ i : Fin L.length, (L.get i).SupportedIn rad := fun i =>
    (L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
      (Finset.mem_univ i)) (le_trans (le_max_right _ _) (Nat.le_succ rad₀)))
  have hf_M : ∀ i : Fin L.length, (L.get i).supNorm ≤ M := fun i =>
    Finset.single_le_sum (f := fun j : Fin L.length => (L.get j).supNorm)
      (fun j _ => (L.get j).supNorm_nonneg) (Finset.mem_univ i)
  have hev_small : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin L.length, |(a i s).1| ≤ 1 ∧ |(a i s).2| ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    have h1 := (ha i).eventually (Metric.ball_mem_nhds (0, 0) zero_lt_one)
    exact h1.mono fun s hs => by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hs
      exact ⟨hs.1.le, hs.2.le⟩
  let C : ℝ := if L.length = 0 then 0 else
    Real.sqrt (2 * dwMomentConst m lam σ rad 2) *
      Real.sqrt (2 * dwMomentConst m lam σ rad (2 * (L.length - 1)) * (L.length - 1 : ℝ) * M ^ (2 * (L.length - 1)) + 1)
  have hbd : ∀ᶠ s in 𝓝 (0 : ℝ),
      |dwR2SchwingerSym m hm lam hlam σ hσ L.length (fun i => (L.get i).translate (a i s)) -
        dwR2ListSchwingerSym m hm lam hlam σ hσ L| ≤
        C * ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm := by
    filter_upwards [hev_small] with s hs
    have hfa : ∀ i : Fin L.length, ((L.get i).translate (a i s)).SupportedIn rad := fun i =>
      dw_supportedIn_translate_of_le_one
        ((L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
          (Finset.mem_univ i)) (le_max_right _ _))) (hs i).1 (hs i).2
    have hfa_M : ∀ i : Fin L.length, ((L.get i).translate (a i s)).supNorm ≤ M := fun i => by
      rw [TestFnR2.supNorm_translate]; exact hf_M i
    have hle := dwR2SchwingerSym_sub_abs_le hrad m hm lam hlam σ hσ
      (fun i => (L.get i).translate (a i s)) (fun i => L.get i) hfa hf_supp hM hfa_M hf_M
    unfold dwR2ListSchwingerSym; dsimp only [C]
    split_ifs at hle ⊢ <;> linarith
  have hsum_zero : Tendsto (fun s : ℝ => C * ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm)
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm)
        (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => (tendsto_translate_supNorm (L.get i)).comp (ha i)
    simpa using h1.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hbd.mono fun s hs => by simpa [Real.norm_eq_abs] using hs) hsum_zero

private lemma dwR2OSBilinFun_spaceShift_tendsto (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    Tendsto (fun a : ℝ => dwR2OSBilinFun m hm lam hlam σ hσ (posPolySpaceShift a P) P)
      (𝓝 0) (𝓝 (dwR2OSBilinFun m hm lam hlam σ hσ P P)) := by
  have hexp : ∀ a : ℝ, dwR2OSBilinFun m hm lam hlam σ hσ (posPolySpaceShift a P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * dwR2ListSchwingerSym m hm lam hlam σ hσ
          (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun a => by
    unfold dwR2OSBilinFun posPolySpaceShift
    simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold dwR2OSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i a => if i.1 < l₁.length then (0, a) else (0, 0)
  have hshift_tend : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · exact (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds tendsto_id
    · exact tendsto_const_nhds
  have hcongr : ∀ a : ℝ, dwR2ListSchwingerSym m hm lam hlam σ hσ
      (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dwR2SchwingerSym m hm lam hlam σ hσ L.length (fun i => (L.get i).translate (shift i a)) := fun a => by
    unfold dwR2ListSchwingerSym
    have hlen : (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).length = L.length := by
      simp [L]
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2),
        (∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) →
        dwR2SchwingerSym m hm lam hlam σ hσ n₁ f₁ = dwR2SchwingerSym m hm lam hlam σ hσ n₂ f₂ := by
      intro n₁ n₂ h f₁ f₂ hf; subst h; congr 1; funext i; exact hf i
    refine hcast hlen _ _ fun i => ?_
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · have hi1 : i.1 < ((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1).length := by simp [hi]
      have hi2 : i.1 < (l₁.map fun f => f.fn.reflect1).length := by simp [hi]
      dsimp only [L, shift]; simp only [Fin.val_cast]; rw [if_pos hi, List.getElem_append_left hi1, List.getElem_append_left hi2]
      simp only [List.getElem_map]; ext x; simp [PosTestFnR2.translateSpace]
    · have hi1 : ¬ i.1 < ((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1).length := by simp [hi]
      have hi2 : ¬ i.1 < (l₁.map fun f => f.fn.reflect1).length := by simp [hi]
      dsimp only [L, shift]; simp only [Fin.val_cast]; rw [if_neg hi, List.getElem_append_right (Nat.le_of_not_lt hi1),
        List.getElem_append_right (Nat.le_of_not_lt hi2)]
      simp only [List.length_map, List.getElem_map, TestFnR2.translate_zero]
  simp_rw [hcongr]
  exact tendsto_dwR2ListSchwingerSym_translate m hm lam hlam σ hσ L shift hshift_tend

private lemma dwR2OSBilinFun_timeShift_tendsto (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    Tendsto (fun t : {t : ℝ // 0 ≤ t} => dwR2OSBilinFun m hm lam hlam σ hσ (posPolyTimeShift t.1 t.2 P) P)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 (dwR2OSBilinFun m hm lam hlam σ hσ P P)) := by
  have hexp : ∀ t : {t : ℝ // 0 ≤ t}, dwR2OSBilinFun m hm lam hlam σ hσ (posPolyTimeShift t.1 t.2 P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * dwR2ListSchwingerSym m hm lam hlam σ hσ
          (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun t => by
    unfold dwR2OSBilinFun posPolyTimeShift
    simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold dwR2OSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i s => if i.1 < l₁.length then (-s, 0) else (0, 0)
  have hshift_tend : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    · exact tendsto_const_nhds
  have hcongr : ∀ t : {t : ℝ // 0 ≤ t}, dwR2ListSchwingerSym m hm lam hlam σ hσ
      (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dwR2SchwingerSym m hm lam hlam σ hσ L.length (fun i => (L.get i).translate (shift i t.1)) := fun t => by
    unfold dwR2ListSchwingerSym
    have hlen : (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).length = L.length := by
      simp [L]
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2),
        (∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) →
        dwR2SchwingerSym m hm lam hlam σ hσ n₁ f₁ = dwR2SchwingerSym m hm lam hlam σ hσ n₂ f₂ := by
      intro n₁ n₂ h f₁ f₂ hf; subst h; congr 1; funext i; exact hf i
    refine hcast hlen _ _ fun i => ?_
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · have hi1 : i.1 < ((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1).length := by simp [hi]
      have hi2 : i.1 < (l₁.map fun f => f.fn.reflect1).length := by simp [hi]
      dsimp only [L, shift]; simp only [Fin.val_cast]; rw [if_pos hi, List.getElem_append_left hi1, List.getElem_append_left hi2]
      simp only [List.getElem_map]
      ext x; simp only [TestFnR2.reflect1_toFun, TestFnR2.translate_toFun, PosTestFnR2.translateTime]
      congr 1; exact Prod.ext (by dsimp; ring) rfl
    · have hi1 : ¬ i.1 < ((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1).length := by simp [hi]
      have hi2 : ¬ i.1 < (l₁.map fun f => f.fn.reflect1).length := by simp [hi]
      dsimp only [L, shift]; simp only [Fin.val_cast]; rw [if_neg hi, List.getElem_append_right (Nat.le_of_not_lt hi1),
        List.getElem_append_right (Nat.le_of_not_lt hi2)]
      simp only [List.length_map, List.getElem_map, TestFnR2.translate_zero]
  simp_rw [hcongr]
  exact (tendsto_dwR2ListSchwingerSym_translate m hm lam hlam σ hσ L shift hshift_tend).comp
    (continuous_subtype_val.tendsto ⟨0, le_rfl⟩)

/-- **Strong Continuity of the Spatial Translation Unitary Group `U_a` on `DwR2OSHilbert`.** -/
theorem dwR2SpaceCLM_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    Continuous (fun a : ℝ => dwR2SpaceCLM m hm lam hlam σ hσ a u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun a : ℝ => dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P))
        (𝓝 0) (𝓝 (dwR2OSMk m hm lam hlam σ hσ P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ a : ℝ, ‖dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P) -
        dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 =
        2 * (dwR2OSBilinFun m hm lam hlam σ hσ P P -
          dwR2OSBilinFun m hm lam hlam σ hσ (posPolySpaceShift a P) P) := fun a => by
      rw [norm_sub_sq_real, dwR2SpaceCLM_norm, dwR2SpaceCLM_mk, dwR2OSMk_norm_sq, dwR2OSMk_inner]; ring
    have hsq_tend : Tendsto (fun a : ℝ => ‖dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P) -
        dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hsq]
      simpa using (((tendsto_const_nhds (x := dwR2OSBilinFun m hm lam hlam σ hσ P P)).sub
        (dwR2OSBilinFun_spaceShift_tendsto m hm lam hlam σ hσ P)).const_mul 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have h0 : Tendsto (fun a : ℝ => dwR2SpaceCLM m hm lam hlam σ hσ a u) (𝓝 0) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (dwR2OSMk_denseRange m hm lam hlam σ hσ u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h1 : dist (dwR2SpaceCLM m hm lam hlam σ hσ a u)
        (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, dwR2SpaceCLM_norm, ← dist_eq_norm]; exact hP
    have h2 : dist (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P))
        (dwR2OSMk m hm lam hlam σ hσ P) < ε / 3 := hδP ha
    have h3 : dist (dwR2OSMk m hm lam hlam σ hσ P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (dwR2SpaceCLM m hm lam hlam σ hσ a u)
        (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P)) u,
      dist_triangle (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P))
        (dwR2OSMk m hm lam hlam σ hσ P) u]
  rw [continuous_iff_continuousAt]; intro a₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm, show a = a₀ + (a - a₀) by ring, dwR2SpaceCLM_add, ContinuousLinearMap.comp_apply,
    show dwR2SpaceCLM m hm lam hlam σ hσ a₀ (dwR2SpaceCLM m hm lam hlam σ hσ (a - a₀) u) -
        dwR2SpaceCLM m hm lam hlam σ hσ a₀ u =
      dwR2SpaceCLM m hm lam hlam σ hσ a₀ (dwR2SpaceCLM m hm lam hlam σ hσ (a - a₀) u - u) by rw [map_sub],
    dwR2SpaceCLM_norm, ← dist_eq_norm]
  exact hδ0 (by simpa [Real.dist_eq] using ha)

/-- **Strong Continuity of the Transfer Semigroup `T_t` on `DwR2OSHilbert`.** -/
theorem dwR2TransferCLM_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    Continuous (fun t : {t : ℝ // 0 ≤ t} => dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun t : {t : ℝ // 0 ≤ t} => dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (dwR2OSMk m hm lam hlam σ hσ P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ t : {t : ℝ // 0 ≤ t},
        ‖dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P) -
          dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 ≤
        2 * (dwR2OSBilinFun m hm lam hlam σ hσ P P -
          dwR2OSBilinFun m hm lam hlam σ hσ (posPolyTimeShift t.1 t.2 P) P) := fun t => by
      rw [norm_sub_sq_real, dwR2TransferCLM_mk, dwR2OSMk_inner]
      have hcontr : ‖dwR2OSMk m hm lam hlam σ hσ (posPolyTimeShift t.1 t.2 P)‖ ^ 2 ≤
          ‖dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 := by
        rw [← dwR2TransferCLM_mk m hm lam hlam σ hσ t.2 P]
        exact pow_le_pow_left₀ (norm_nonneg _) (dwR2TransferCLM_norm_le m hm lam hlam σ hσ t.2 _) 2
      have hnormP := dwR2OSMk_norm_sq m hm lam hlam σ hσ P
      linarith
    have hsq_tend : Tendsto (fun t : {t : ℝ // 0 ≤ t} =>
        ‖dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P) -
          dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2) (𝓝 ⟨0, le_rfl⟩) (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hle
        (by simpa using (((tendsto_const_nhds (x := dwR2OSBilinFun m hm lam hlam σ hσ P P)).sub
          (dwR2OSBilinFun_timeShift_tendsto m hm lam hlam σ hσ P)).const_mul 2))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have h0 : Tendsto (fun t : {t : ℝ // 0 ≤ t} => dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 u)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (dwR2OSMk_denseRange m hm lam hlam σ hσ u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 : dist (dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 u)
        (dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (dwR2TransferCLM_norm_le m hm lam hlam σ hσ t.2 _).trans_lt (by simpa [dist_eq_norm] using hP)
    have h2 := hδP ht
    have h3 : dist (dwR2OSMk m hm lam hlam σ hσ P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 u)
      (dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P)) u,
      dist_triangle (dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 (dwR2OSMk m hm lam hlam σ hσ P))
      (dwR2OSMk m hm lam hlam σ hσ P) u]
  rw [continuous_iff_continuousAt]; intro t₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdt : |t.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
  have hcongr_T : ∀ {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂), s₁ = s₂ →
      dwR2TransferCLM m hm lam hlam σ hσ s₁ hs₁ = dwR2TransferCLM m hm lam hlam σ hσ s₂ hs₂ := by
    intro s₁ s₂ hs₁ hs₂ h; subst h; rfl
  rcases le_total t₀.1 t.1 with hle | hle
  · have hsub_nn : 0 ≤ t.1 - t₀.1 := sub_nonneg.mpr hle
    have hT : dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2 u =
        dwR2TransferCLM m hm lam hlam σ hσ t₀.1 t₀.2
          (dwR2TransferCLM m hm lam hlam σ hσ (t.1 - t₀.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← dwR2TransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t.2 (add_nonneg t₀.2 hsub_nn) (by ring))
    rw [dist_eq_norm, hT, ← map_sub]
    have hdist0 : dist (⟨t.1 - t₀.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hsub_nn] using hdt
    exact (dwR2TransferCLM_norm_le m hm lam hlam σ hσ t₀.2 _).trans_lt
      (by simpa [dist_eq_norm] using hδ0 hdist0)
  · have hsub_nn : 0 ≤ t₀.1 - t.1 := sub_nonneg.mpr hle
    have hT : dwR2TransferCLM m hm lam hlam σ hσ t₀.1 t₀.2 u =
        dwR2TransferCLM m hm lam hlam σ hσ t.1 t.2
          (dwR2TransferCLM m hm lam hlam σ hσ (t₀.1 - t.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← dwR2TransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t₀.2 (add_nonneg t.2 hsub_nn) (by ring))
    rw [dist_comm, dist_eq_norm, hT, ← map_sub]
    have hdist0 : dist (⟨t₀.1 - t.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn] using hdt
    exact (dwR2TransferCLM_norm_le m hm lam hlam σ hσ t.2 _).trans_lt
      (by simpa [dist_eq_norm] using hδ0 hdist0)

end

end SymmetryPhysics.QFT2D.Phi42D
