/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSHilbert

/-!
# Strong Continuity of the `φ⁴₂` Transfer Semigroup `T_t` and Spatial Unitary Group `U_a`

Establishes infinite-volume `L^∞`-equicontinuity of `phi4R2Schwinger` from
`torusSchwinger_sub_abs_le` (`SchwingerEquicont`), `supNorm`-continuity of `ℝ²` translations on
compactly supported `TestFnR2`, and strong continuity of:

1. `phi4R2SpaceCLM_strong_continuous`: `a ↦ U_a u` on `ℝ` for every `u ∈ Phi4R2OSHilbert`;
2. `phi4R2TransferCLM_strong_continuous`: `t ↦ T_t u` on `{t : ℝ // 0 ≤ t}` for every
   `u ∈ Phi4R2OSHilbert`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma eventually_pow2_subseq_ge' (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, N ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
  (eventually_ge_atTop N).mono fun j hj =>
    hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)

/-- Infinite-volume `ℝ²` `L^∞`-equicontinuity bound inherited from `torusSchwinger_sub_abs_le`. -/
theorem phi4R2Schwinger_sub_abs_le {R : ℕ} (hR : 1 ≤ R)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {n : ℕ}
    (f g : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) (hg : ∀ i, (g i).SupportedIn R)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i, (f i).supNorm ≤ M) (hgM : ∀ i, (g i).supNorm ≤ M) :
    |phi4R2Schwinger m hm lam hlam n f - phi4R2Schwinger m hm lam hlam n g| ≤
      if n = 0 then 0 else
        (n : ℝ) * Real.sqrt (phiMomentConst m lam R 2) *
          Real.sqrt (phiMomentConst m lam R (2 * (n - 1)) * (n - 1 : ℝ) * M ^ (2 * (n - 1)) + 1) *
          (∑ i : Fin n, (f i - g i).supNorm) :=
  le_of_tendsto ((tendsto_torusSchwinger_subseq m hm lam hlam n f).sub
      (tendsto_torusSchwinger_subseq m hm lam hlam n g)).abs
    ((eventually_pow2_subseq_ge' m hm lam hlam (2 * R + 2)).mono fun _ hj =>
      torusSchwinger_sub_abs_le hR hj hm hlam f g hf hg hM hfM hgM)

private lemma supportedIn_translate_of_le_one {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R)
    {a : ℝ × ℝ} (ha1 : |a.1| ≤ 1) (ha2 : |a.2| ≤ 1) :
    (f.translate a).SupportedIn (R + 1) := fun x hx => by
  simp only [TestFnR2.translate_toFun]
  have h1 := abs_le.mp ha1; have h2 := abs_le.mp ha2
  have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hx
  refine hf (x.1 - a.1, x.2 - a.2) ?_
  rcases hx with h | h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Compactly supported test functions are continuous under `ℝ²` translation in `supNorm`. -/
theorem tendsto_translate_supNorm (f : TestFnR2) :
    Tendsto (fun a : ℝ × ℝ => (f.translate a - f).supNorm) (𝓝 (0, 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have huc : UniformContinuous f.toFun := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (f.translate a - f).supNorm_nonneg]
  refine ((f.translate a - f).supNorm_le fun x => ?_).trans_lt (half_lt_self hε)
  simp only [TestFnR2.sub_toFun, TestFnR2.translate_toFun]
  have hdist : dist (x.1 - a.1, x.2 - a.2) x < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at ha ⊢
    simpa only [sub_zero, sub_sub_cancel_left, abs_neg] using ha
  exact (by simpa [Real.dist_eq] using hδ_uc hdist : |f.toFun (x.1 - a.1, x.2 - a.2) - f.toFun x| < ε / 2).le

private lemma tendsto_phi4R2ListSchwinger_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (L : List TestFnR2) (a : Fin L.length → ℝ → ℝ × ℝ) (ha : ∀ i, Tendsto (a i) (𝓝 0) (𝓝 (0, 0))) :
    Tendsto (fun s : ℝ => phi4R2Schwinger m hm lam hlam L.length (fun i => (L.get i).translate (a i s)))
      (𝓝 0) (𝓝 (phi4R2ListSchwinger m hm lam hlam L)) := by
  let R₀ : ℕ := max 1 (Finset.univ.sup fun i : Fin L.length => (L.get i).suppRadius)
  let R : ℕ := R₀ + 1
  have hR : 1 ≤ R := by omega
  let M : ℝ := ∑ i : Fin L.length, (L.get i).supNorm
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (L.get i).supNorm_nonneg
  have hf_supp : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i =>
    (L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
      (Finset.mem_univ i)) (le_trans (le_max_right _ _) (Nat.le_succ R₀)))
  have hf_M : ∀ i : Fin L.length, (L.get i).supNorm ≤ M := fun i =>
    Finset.single_le_sum (f := fun j : Fin L.length => (L.get j).supNorm)
      (fun j _ => (L.get j).supNorm_nonneg) (Finset.mem_univ i)
  have hev_small : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin L.length, |(a i s).1| ≤ 1 ∧ |(a i s).2| ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    have h1 := ((ha i).eventually (Metric.ball_mem_nhds (0, 0) zero_lt_one))
    exact h1.mono fun s hs => by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hs
      exact ⟨hs.1.le, hs.2.le⟩
  let C : ℝ := if L.length = 0 then 0 else
    (L.length : ℝ) * Real.sqrt (phiMomentConst m lam R 2) *
      Real.sqrt (phiMomentConst m lam R (2 * (L.length - 1)) * (L.length - 1 : ℝ) * M ^ (2 * (L.length - 1)) + 1)
  have hbd : ∀ᶠ s in 𝓝 (0 : ℝ),
      |phi4R2Schwinger m hm lam hlam L.length (fun i => (L.get i).translate (a i s)) -
        phi4R2ListSchwinger m hm lam hlam L| ≤ C * ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm := by
    filter_upwards [hev_small] with s hs
    have hfa : ∀ i : Fin L.length, ((L.get i).translate (a i s)).SupportedIn R := fun i =>
      supportedIn_translate_of_le_one
        ((L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
          (Finset.mem_univ i)) (le_max_right _ _))) (hs i).1 (hs i).2
    have hfa_M : ∀ i : Fin L.length, ((L.get i).translate (a i s)).supNorm ≤ M := fun i => by
      rw [TestFnR2.supNorm_translate]; exact hf_M i
    have hle := phi4R2Schwinger_sub_abs_le hR m hm lam hlam (fun i => (L.get i).translate (a i s))
      (fun i => L.get i) hfa hf_supp hM hfa_M hf_M
    unfold phi4R2ListSchwinger; dsimp only [C]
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

private lemma phi4R2OSBilinFun_spaceShift_tendsto (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    Tendsto (fun a : ℝ => phi4R2OSBilinFun m hm lam hlam (posPolySpaceShift a P) P)
      (𝓝 0) (𝓝 (phi4R2OSBilinFun m hm lam hlam P P)) := by
  have hexp : ∀ a : ℝ, phi4R2OSBilinFun m hm lam hlam (posPolySpaceShift a P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * phi4R2ListSchwinger m hm lam hlam
          (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun a => by
    unfold phi4R2OSBilinFun posPolySpaceShift
    simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold phi4R2OSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i a => if i.1 < l₁.length then (0, a) else (0, 0)
  have hshift_tend : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · exact (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds tendsto_id
    · exact tendsto_const_nhds
  have hcongr : ∀ a : ℝ, phi4R2ListSchwinger m hm lam hlam
      (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      phi4R2Schwinger m hm lam hlam L.length (fun i => (L.get i).translate (shift i a)) := fun a => by
    unfold phi4R2ListSchwinger
    have hlen : (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).length = L.length := by
      simp [L]
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2),
        (∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) →
        phi4R2Schwinger m hm lam hlam n₁ f₁ = phi4R2Schwinger m hm lam hlam n₂ f₂ := by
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
  exact tendsto_phi4R2ListSchwinger_translate m hm lam hlam L shift hshift_tend

private lemma phi4R2OSBilinFun_timeShift_tendsto (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    Tendsto (fun t : {t : ℝ // 0 ≤ t} => phi4R2OSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 (phi4R2OSBilinFun m hm lam hlam P P)) := by
  have hexp : ∀ t : {t : ℝ // 0 ≤ t}, phi4R2OSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * phi4R2ListSchwinger m hm lam hlam
          (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun t => by
    unfold phi4R2OSBilinFun posPolyTimeShift
    simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold phi4R2OSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i s => if i.1 < l₁.length then (-s, 0) else (0, 0)
  have hshift_tend : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    · exact tendsto_const_nhds
  have hcongr : ∀ t : {t : ℝ // 0 ≤ t}, phi4R2ListSchwinger m hm lam hlam
      (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      phi4R2Schwinger m hm lam hlam L.length (fun i => (L.get i).translate (shift i t.1)) := fun t => by
    unfold phi4R2ListSchwinger
    have hlen : (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).length = L.length := by
      simp [L]
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2),
        (∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) →
        phi4R2Schwinger m hm lam hlam n₁ f₁ = phi4R2Schwinger m hm lam hlam n₂ f₂ := by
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
  exact (tendsto_phi4R2ListSchwinger_translate m hm lam hlam L shift hshift_tend).comp
    (continuous_subtype_val.tendsto ⟨0, le_rfl⟩)

/-- **Strong Continuity of the Spatial Translation Unitary Group `U_a` on `Phi4R2OSHilbert`:**
for every `u ∈ Phi4R2OSHilbert m hm lam hlam`, `a ↦ U_a u` is continuous on `ℝ`. -/
theorem phi4R2SpaceCLM_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    Continuous (fun a : ℝ => phi4R2SpaceCLM m hm lam hlam a u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun a : ℝ => phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P))
        (𝓝 0) (𝓝 (phi4R2OSMk m hm lam hlam P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ a : ℝ, ‖phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P) -
        phi4R2OSMk m hm lam hlam P‖ ^ 2 =
        2 * (phi4R2OSBilinFun m hm lam hlam P P -
          phi4R2OSBilinFun m hm lam hlam (posPolySpaceShift a P) P) := fun a => by
      rw [norm_sub_sq_real, phi4R2SpaceCLM_norm, phi4R2SpaceCLM_mk, phi4R2OSMk_norm_sq, phi4R2OSMk_inner]; ring
    have hsq_tend : Tendsto (fun a : ℝ => ‖phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P) -
        phi4R2OSMk m hm lam hlam P‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hsq]
      simpa using (((tendsto_const_nhds (x := phi4R2OSBilinFun m hm lam hlam P P)).sub
        (phi4R2OSBilinFun_spaceShift_tendsto m hm lam hlam P)).const_mul 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have h0 : Tendsto (fun a : ℝ => phi4R2SpaceCLM m hm lam hlam a u) (𝓝 0) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (phi4R2OSMk_denseRange m hm lam hlam u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h1 : dist (phi4R2SpaceCLM m hm lam hlam a u) (phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, phi4R2SpaceCLM_norm, ← dist_eq_norm]; exact hP
    have h2 : dist (phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)) (phi4R2OSMk m hm lam hlam P) < ε / 3 := hδP ha
    have h3 : dist (phi4R2OSMk m hm lam hlam P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (phi4R2SpaceCLM m hm lam hlam a u) (phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)) u,
      dist_triangle (phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)) (phi4R2OSMk m hm lam hlam P) u]
  rw [continuous_iff_continuousAt]; intro a₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm, show a = a₀ + (a - a₀) by ring, phi4R2SpaceCLM_add, ContinuousLinearMap.comp_apply,
    show phi4R2SpaceCLM m hm lam hlam a₀ (phi4R2SpaceCLM m hm lam hlam (a - a₀) u) -
        phi4R2SpaceCLM m hm lam hlam a₀ u =
      phi4R2SpaceCLM m hm lam hlam a₀ (phi4R2SpaceCLM m hm lam hlam (a - a₀) u - u) by rw [map_sub],
    phi4R2SpaceCLM_norm, ← dist_eq_norm]
  exact hδ0 (by simpa [Real.dist_eq] using ha)

/-- **Strong Continuity of the Transfer Semigroup `T_t` on `Phi4R2OSHilbert`:**
for every `u ∈ Phi4R2OSHilbert m hm lam hlam`, `t ↦ T_t u` is continuous on `{t : ℝ // 0 ≤ t}`. -/
theorem phi4R2TransferCLM_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    Continuous (fun t : {t : ℝ // 0 ≤ t} => phi4R2TransferCLM m hm lam hlam t.1 t.2 u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun t : {t : ℝ // 0 ≤ t} => phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (phi4R2OSMk m hm lam hlam P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ t : {t : ℝ // 0 ≤ t},
        ‖phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P) -
          phi4R2OSMk m hm lam hlam P‖ ^ 2 ≤
        2 * (phi4R2OSBilinFun m hm lam hlam P P -
          phi4R2OSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P) := fun t => by
      rw [norm_sub_sq_real, phi4R2TransferCLM_mk, phi4R2OSMk_inner]
      have hcontr : ‖phi4R2OSMk m hm lam hlam (posPolyTimeShift t.1 t.2 P)‖ ^ 2 ≤
          ‖phi4R2OSMk m hm lam hlam P‖ ^ 2 := by
        rw [← phi4R2TransferCLM_mk m hm lam hlam t.2 P]
        exact pow_le_pow_left₀ (norm_nonneg _) (phi4R2TransferCLM_norm_le m hm lam hlam t.2 _) 2
      have hnormP := phi4R2OSMk_norm_sq m hm lam hlam P
      linarith
    have hsq_tend : Tendsto (fun t : {t : ℝ // 0 ≤ t} =>
        ‖phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P) -
          phi4R2OSMk m hm lam hlam P‖ ^ 2) (𝓝 ⟨0, le_rfl⟩) (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hle
        (by simpa using (((tendsto_const_nhds (x := phi4R2OSBilinFun m hm lam hlam P P)).sub
          (phi4R2OSBilinFun_timeShift_tendsto m hm lam hlam P)).const_mul 2))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have h0 : Tendsto (fun t : {t : ℝ // 0 ≤ t} => phi4R2TransferCLM m hm lam hlam t.1 t.2 u)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (phi4R2OSMk_denseRange m hm lam hlam u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 : dist (phi4R2TransferCLM m hm lam hlam t.1 t.2 u)
        (phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (phi4R2TransferCLM_norm_le m hm lam hlam t.2 _).trans_lt (by simpa [dist_eq_norm] using hP)
    have h2 := hδP ht
    have h3 : dist (phi4R2OSMk m hm lam hlam P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (phi4R2TransferCLM m hm lam hlam t.1 t.2 u)
      (phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P)) u,
      dist_triangle (phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2OSMk m hm lam hlam P))
      (phi4R2OSMk m hm lam hlam P) u]
  rw [continuous_iff_continuousAt]; intro t₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdt : |t.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
  have hcongr_T : ∀ {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂), s₁ = s₂ →
      phi4R2TransferCLM m hm lam hlam s₁ hs₁ = phi4R2TransferCLM m hm lam hlam s₂ hs₂ := by
    intro s₁ s₂ hs₁ hs₂ h; subst h; rfl
  rcases le_total t₀.1 t.1 with hle | hle
  · have hsub_nn : 0 ≤ t.1 - t₀.1 := sub_nonneg.mpr hle
    have hT : phi4R2TransferCLM m hm lam hlam t.1 t.2 u =
        phi4R2TransferCLM m hm lam hlam t₀.1 t₀.2 (phi4R2TransferCLM m hm lam hlam (t.1 - t₀.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← phi4R2TransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t.2 (add_nonneg t₀.2 hsub_nn) (by ring))
    rw [dist_eq_norm, hT, ← map_sub]
    have hdist0 : dist (⟨t.1 - t₀.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hsub_nn] using hdt
    exact (phi4R2TransferCLM_norm_le m hm lam hlam t₀.2 _).trans_lt
      (by simpa [dist_eq_norm] using hδ0 hdist0)
  · have hsub_nn : 0 ≤ t₀.1 - t.1 := sub_nonneg.mpr hle
    have hT : phi4R2TransferCLM m hm lam hlam t₀.1 t₀.2 u =
        phi4R2TransferCLM m hm lam hlam t.1 t.2 (phi4R2TransferCLM m hm lam hlam (t₀.1 - t.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← phi4R2TransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t₀.2 (add_nonneg t.2 hsub_nn) (by ring))
    rw [dist_comm, dist_eq_norm, hT, ← map_sub]
    have hdist0 : dist (⟨t₀.1 - t.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn] using hdt
    exact (phi4R2TransferCLM_norm_le m hm lam hlam t.2 _).trans_lt
      (by simpa [dist_eq_norm] using hδ0 hdist0)

end

end SymmetryPhysics.QFT2D.Phi42D
