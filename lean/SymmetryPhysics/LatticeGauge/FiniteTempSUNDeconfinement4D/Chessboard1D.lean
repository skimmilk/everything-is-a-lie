/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.ChessboardStripMaps

/-!
# Heterogeneous 1D Chessboard Inequality on `S¹_{N_τ} × (ZMod (2 * M))³`

Proves `sunTorus_chessboard_1d_hetero`: for any `M ≥ 1`, axis `a : Fin 3`, arbitrary `β_t, β_s ∈ ℝ`,
and bounded nonnegative measurable unit-strip observables `H : Fin (2 * M) → SUNTorusConfig → ℝ`,
`𝔼[∏_i H_i (torusStripMap a i U)]^{2 M} ≤ ∏_c 𝔼[∏_i H_c (torusStripMap a i U)]`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

private lemma mod_sub_add_mod' {n : ℕ} (hn : 0 < n) (k d : ℕ) (hd : d < n) :
    ((k + d) % n + n - k % n) % n = d := by
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : (k + d) % n = (k % n + d) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  rw [h1]
  by_cases hsum : k % n + d < n
  · rw [Nat.mod_eq_of_lt hsum, show k % n + d + n - k % n = d + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hlt : k % n + d - n < n := by omega
    rw [show k % n + d = (k % n + d - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show k % n + d - n + n - k % n = d by omega, Nat.mod_eq_of_lt hd]

private lemma mod_add_sub_cancel' {n : ℕ} (hn : 0 < n) (k i : ℕ) (hi : i < n) :
    (k + (i + n - k % n) % n) % n = i := by
  have hk : k % n < n := Nat.mod_lt k hn
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hle : k % n ≤ i
  · have hlt : i - k % n < n := by omega
    rw [show i + n - k % n = (i - k % n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show k % n + (i - k % n) = i by omega, Nat.mod_eq_of_lt hi]
  · have hlt : i + n - k % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show k % n + (i + n - k % n) = i + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem sunTorus_chessboard_1d_normalized {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M)
    (a : Fin 3) (βt βs : ℝ) (H : Fin (2 * M) → SUNTorusConfig Nτ (2 * M) N → ℝ)
    {B : ℝ} (_hB : 0 ≤ B)
    (hHm : ∀ i, Measurable (H i)) (hHnn : ∀ i U, 0 ≤ H i U) (hHbd : ∀ i U, H i U ≤ B)
    (hHsup : ∀ i U V, (∀ e, linkInUnitStrip a e → U e = V e) → H i U = H i V)
    (hNorm : ∀ c : Fin (2 * M),
      haveI : NeZero (2 * M) := ⟨by omega⟩
      sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ i : Fin (2 * M), H c (torusStripMap a i.1 U)) = 1)
    (f : Fin (2 * M) → Fin (2 * M)) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ i : Fin (2 * M), H (f i) (torusStripMap a i.1 U)) ≤ 1 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  let K := 2 * M
  have hK0 : 0 < K := by omega
  let idx : ℕ → Fin K := fun r => ⟨r % K, Nat.mod_lt r hK0⟩
  let V : (Fin K → Fin K) → ℝ := fun g =>
    sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, H (g i) (torusStripMap a i.1 U))
  have hVnn : ∀ g, 0 ≤ V g := fun g => by
    unfold V sunPerExpectR
    exact div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Finset.prod_nonneg fun i _ => hHnn _ _)) (sunPerZ_pos Nτ K N βt βs).le
  have hreflect : ∀ (g : Fin K → Fin K) (k : ℕ),
      let gR : Fin K → Fin K := fun i =>
        let d := (i.1 + K - k % K) % K
        if d < M then g (idx (k + d)) else g (idx (k + (K - 1 - d)))
      let gL : Fin K → Fin K := fun i =>
        let d := (i.1 + K - k % K) % K
        if d < M then g (idx (k + (K - 1 - d))) else g (idx (k + d))
      (V g) ^ 2 ≤ V gR * V gL := fun g k => by
    dsimp only
    set gR : Fin K → Fin K := fun i =>
      let d := (i.1 + K - k % K) % K
      if d < M then g (idx (k + d)) else g (idx (k + (K - 1 - d)))
    set gL : Fin K → Fin K := fun i =>
      let d := (i.1 + K - k % K) % K
      if d < M then g (idx (k + (K - 1 - d))) else g (idx (k + d))
    let wrap : SUNTorusConfig Nτ K N → SUNTorusConfig Nτ K N :=
      fun U => if k % 2 = 1 then torusStripReflect0 a U else U
    have hwrap_m : Measurable wrap := by
      dsimp only [wrap]; split_ifs
      · exact (torusStripReflect0 a).measurable
      · exact measurable_id
    let F : SUNTorusConfig Nτ K N → ℝ := fun U =>
      ∏ j : Fin M, H (g (idx (k + j.1))) (wrap (torusStripMap a j.1 U))
    let G : SUNTorusConfig Nτ K N → ℝ := fun U =>
      ∏ j : Fin M, H (g (idx (k + (K - 1 - j.1)))) (wrap (torusStripMap a j.1 U))
    have hFm : Measurable F := Finset.measurable_prod _ fun j _ =>
      (hHm _).comp (hwrap_m.comp (torusStripMap a j.1).measurable)
    have hGm : Measurable G := Finset.measurable_prod _ fun j _ =>
      (hHm _).comp (hwrap_m.comp (torusStripMap a j.1).measurable)
    have hFb : ∀ U, |F U| ≤ B ^ M := fun U => by
      dsimp only [F]; rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => hHnn _ _)]
      exact (Finset.prod_le_prod (fun _ _ => hHnn _ _) fun _ _ => hHbd _ _).trans_eq (by simp)
    have hGb : ∀ U, |G U| ≤ B ^ M := fun U => by
      dsimp only [G]; rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => hHnn _ _)]
      exact (Finset.prod_le_prod (fun _ _ => hHnn _ _) fun _ _ => hHbd _ _).trans_eq (by simp)
    have hFsup : ∀ U V, (∀ e, linkInClosedPosHalf a e → U e = V e) → F U = F V := fun U V hUV =>
      Finset.prod_congr rfl fun j _ => hHsup _ _ _ fun e he => by
        dsimp only [wrap]; split_ifs
        · exact unitStrip_preserved_under_reflect0 hM a (unitStrip_preserved_under_stripMap hM a j.2 hUV) e he
        · exact unitStrip_preserved_under_stripMap hM a j.2 hUV e he
    have hGsup : ∀ U V, (∀ e, linkInClosedPosHalf a e → U e = V e) → G U = G V := fun U V hUV =>
      Finset.prod_congr rfl fun j _ => hHsup _ _ _ fun e he => by
        dsimp only [wrap]; split_ifs
        · exact unitStrip_preserved_under_reflect0 hM a (unitStrip_preserved_under_stripMap hM a j.2 hUV) e he
        · exact unitStrip_preserved_under_stripMap hM a j.2 hUV e he
    have hcs := siteRP_cauchy_schwarz hM a βt βs hFm hGm hFb hGb hFsup hGsup
    have hpos : ∀ (j : Fin M) (U : SUNTorusConfig Nτ K N),
        wrap (torusStripMap a j.1 (shiftTorusConfig a (k : ZMod K) U)) = torusStripMap a (k + j.1) U := fun j U => by
      dsimp only [wrap]; by_cases hko : k % 2 = 1
      · rw [if_pos hko]; exact torusStripReflect0_stripMap_shift_odd a hko j.1 U
      · rw [if_neg hko]; exact torusStripMap_shift_even a (by omega) j.1 U
    have hneg : ∀ (j : Fin M) (U : SUNTorusConfig Nτ K N),
        wrap (torusStripMap a j.1 (siteReflectConfig a (shiftTorusConfig a (k : ZMod K) U))) =
          torusStripMap a (k + (K - 1 - j.1)) U := fun j U => by
      rw [torusStripMap_siteReflect hM a (by omega)]
      dsimp only [wrap]; by_cases hko : k % 2 = 1
      · rw [if_pos hko]; exact torusStripReflect0_stripMap_shift_odd a hko (K - 1 - j.1) U
      · rw [if_neg hko]; exact torusStripMap_shift_even a (by omega) (K - 1 - j.1) U
    have hsplit : ∀ (h : Fin K → Fin K) (U : SUNTorusConfig Nτ K N),
        (∏ j : Fin M, H (h (idx (k + j.1))) (torusStripMap a (k + j.1) U)) *
        (∏ j : Fin M, H (h (idx (k + (K - 1 - j.1)))) (torusStripMap a (k + (K - 1 - j.1)) U)) =
        ∏ i : Fin K, H (h i) (torusStripMap a i.1 U) := fun h U => by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun i => (i.1 + K - k % K) % K < M)]
      congr 1
      · refine Finset.prod_nbij (fun j : Fin M => idx (k + j.1))
          (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; rw [mod_sub_add_mod' hK0 k j.1 (by omega)]; exact j.2)
          (fun u _ v _ huv => by
            have h1 := congrArg (fun x : Fin K => (x.1 + K - k % K) % K) huv
            dsimp only [idx] at h1
            rw [mod_sub_add_mod' hK0 k u.1 (by omega), mod_sub_add_mod' hK0 k v.1 (by omega)] at h1
            exact Fin.ext h1)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨(i.1 + K - k % K) % K, hi⟩, Finset.mem_univ _, Fin.ext (mod_add_sub_cancel' hK0 k i.1 i.2)⟩)
          (fun j _ => by rw [torusStripMap_mod hM])
      · refine Finset.prod_nbij (fun j : Fin M => idx (k + (K - 1 - j.1)))
          (fun j _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, idx]
            rw [mod_sub_add_mod' hK0 k (K - 1 - j.1) (by omega)]; omega)
          (fun u _ v _ huv => by
            have h1 := congrArg (fun x : Fin K => (x.1 + K - k % K) % K) huv
            dsimp only [idx] at h1
            rw [mod_sub_add_mod' hK0 k (K - 1 - u.1) (by omega), mod_sub_add_mod' hK0 k (K - 1 - v.1) (by omega)] at h1
            exact Fin.ext (by omega))
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            have hdlt : (i.1 + K - k % K) % K < K := Nat.mod_lt _ hK0
            refine ⟨⟨K - 1 - (i.1 + K - k % K) % K, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only [idx]; rw [show K - 1 - (K - 1 - (i.1 + K - k % K) % K) = (i.1 + K - k % K) % K by omega]
            exact mod_add_sub_cancel' hK0 k i.1 i.2)
          (fun j _ => by rw [torusStripMap_mod hM])
    have hFG : sunPerExpectR Nτ K N βt βs (fun U => F U * G (siteReflectConfig a U)) = V g := by
      rw [← sunPerExpectR_shift a (k : ZMod K) βt βs]
      unfold V sunPerExpectR; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only [F, G]; simp_rw [hpos, hneg, hsplit g U]
    have hFF : sunPerExpectR Nτ K N βt βs (fun U => F U * F (siteReflectConfig a U)) = V gR := by
      rw [← sunPerExpectR_shift a (k : ZMod K) βt βs]
      unfold V sunPerExpectR; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only [F]; simp_rw [hpos, hneg]; rw [← hsplit gR U]; congr 1; congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [gR, idx]; rw [mod_sub_add_mod' hK0 k j.1 (by omega), if_pos j.2]
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [gR, idx]; rw [mod_sub_add_mod' hK0 k (K - 1 - j.1) (by omega), if_neg (by omega),
          show K - 1 - (K - 1 - j.1) = j.1 by omega]
    have hGG : sunPerExpectR Nτ K N βt βs (fun U => G U * G (siteReflectConfig a U)) = V gL := by
      rw [← sunPerExpectR_shift a (k : ZMod K) βt βs]
      unfold V sunPerExpectR; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only [G]; simp_rw [hpos, hneg]; rw [← hsplit gL U]; congr 1; congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [gL, idx]; rw [mod_sub_add_mod' hK0 k j.1 (by omega), if_pos j.2]
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [gL, idx]; rw [mod_sub_add_mod' hK0 k (K - 1 - j.1) (by omega), if_neg (by omega)]
    rw [hFG, hFF, hGG] at hcs; exact hcs
  classical
  have hne : (Finset.univ : Finset (Fin K → Fin K)).Nonempty := ⟨fun _ => ⟨0, hK0⟩, Finset.mem_univ _⟩
  obtain ⟨f_any, _, hf_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K → Fin K)) V hne
  let Mmax : ℝ := V f_any
  have hle_M : ∀ g, V g ≤ Mmax := fun g => hf_max g (Finset.mem_univ g)
  suffices hM1 : Mmax ≤ 1 from (hle_M f).trans hM1
  by_contra hMgt; push Not at hMgt
  have hMpos : 0 < Mmax := by linarith
  let S_max : Finset (Fin K → Fin K) := Finset.univ.filter fun g => V g = Mmax
  have hS_ne : S_max.Nonempty := ⟨f_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let hasRun (g : Fin K → Fin K) (r : ℕ) : Prop :=
    r ≤ K ∧ ∃ k : Fin K, ∀ j < r, g ⟨(k.1 + j) % K, Nat.mod_lt _ hK0⟩ = g k
  have hrun1 : ∀ g : Fin K → Fin K, 1 ∈ (Finset.range (K + 1)).filter fun r => hasRun g r := fun g =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨0, hK0⟩, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simp⟩
  let runLen (g : Fin K → Fin K) : ℕ :=
    ((Finset.range (K + 1)).filter fun r => hasRun g r).max' ⟨1, hrun1 g⟩
  obtain ⟨f₀, hf₀_mem, hf₀_max⟩ := Finset.exists_max_image S_max runLen hS_ne
  have hf₀_V : V f₀ = Mmax := (Finset.mem_filter.mp hf₀_mem).2
  set r := runLen f₀
  have hr_mem : r ∈ (Finset.range (K + 1)).filter fun s => hasRun f₀ s := Finset.max'_mem _ _
  have hr_ge1 : 1 ≤ r := Finset.le_max' _ 1 (hrun1 f₀)
  obtain ⟨hr_leK, k, hk_run⟩ := (Finset.mem_filter.mp hr_mem).2
  have hcs := hreflect f₀ k.1
  dsimp only at hcs
  set fR : Fin K → Fin K := fun i =>
    let d := (i.1 + K - k.1 % K) % K
    if d < M then f₀ ⟨(k.1 + d) % K, Nat.mod_lt _ hK0⟩
    else f₀ ⟨(k.1 + (K - 1 - d)) % K, Nat.mod_lt _ hK0⟩
  set fL : Fin K → Fin K := fun i =>
    let d := (i.1 + K - k.1 % K) % K
    if d < M then f₀ ⟨(k.1 + (K - 1 - d)) % K, Nat.mod_lt _ hK0⟩
    else f₀ ⟨(k.1 + d) % K, Nat.mod_lt _ hK0⟩
  rw [hf₀_V] at hcs
  by_cases hrh : M ≤ r
  · have hfR_const : ∀ i : Fin K, fR i = f₀ k := fun i => by
      dsimp only [fR]; set d := (i.1 + K - k.1 % K) % K
      have hdlt : d < K := Nat.mod_lt _ hK0
      split_ifs with hlt
      · exact hk_run d (lt_of_lt_of_le hlt hrh)
      · exact hk_run (K - 1 - d) (by omega)
    have hVfR : V fR = 1 := by dsimp only [V]; simp_rw [hfR_const]; exact hNorm (f₀ k)
    rw [hVfR, one_mul] at hcs; have := hle_M fL; nlinarith
  · push Not at hrh
    have hVfR_eq : V fR = Mmax := by
      have h1 := hle_M fR; have h2 := hle_M fL; have h3 := hVnn fR; have h4 := hVnn fL
      nlinarith
    have hfR_in : fR ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVfR_eq⟩
    have h2r_run : hasRun fR (2 * r) := by
      refine ⟨by omega, ⟨(k.1 + (K - r)) % K, Nat.mod_lt _ hK0⟩, fun j hj => ?_⟩
      have hbase : fR ⟨(k.1 + (K - r)) % K, Nat.mod_lt _ hK0⟩ = f₀ k := by
        dsimp only [fR]; rw [mod_sub_add_mod' hK0 k.1 (K - r) (by omega), if_neg (by omega)]
        exact hk_run (K - 1 - (K - r)) (by omega)
      rw [hbase]; dsimp only [fR]
      have hmod1 : (((k.1 + (K - r)) % K + j) % K) = (k.1 + (K - r + j) % K) % K := by
        rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
      have hmod2 : ((((k.1 + (K - r)) % K + j) % K) + K - k.1 % K) % K = (K - r + j) % K := by
        rw [hmod1, mod_sub_add_mod' hK0 k.1 ((K - r + j) % K) (Nat.mod_lt _ hK0)]
      simp only [hmod2]
      by_cases hjr : j < r
      · simp only [Nat.mod_eq_of_lt (by omega : K - r + j < K),
          show ¬ (K - r + j < M) by omega, ↓reduceIte]
        exact hk_run (K - 1 - (K - r + j)) (by omega)
      · have hmod3 : (K - r + j) % K = j - r := by
          rw [show K - r + j = (j - r) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod3, show j - r < M by omega, ↓reduceIte]
        exact hk_run (j - r) (by omega)
    have h2r_le : 2 * r ≤ runLen fR :=
      Finset.le_max' _ (2 * r) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2r_run⟩)
    have hle_r := hf₀_max fR hfR_in
    omega

/-- **Heterogeneous 1D Chessboard Inequality on `S¹_{N_τ} × (ZMod (2 * M))³`:**
for any `M ≥ 1`, axis `a : Fin 3`, arbitrary `β_t, β_s ∈ ℝ`, and bounded nonnegative measurable
unit-strip observables `H : Fin (2 * M) → SUNTorusConfig → ℝ`,
`𝔼[∏_i H_i (stripMap a i U)]^{2M} ≤ ∏_c 𝔼[∏_i H_c (stripMap a i U)]`. -/
theorem sunTorus_chessboard_1d_hetero {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M)
    (a : Fin 3) (βt βs : ℝ) (H : Fin (2 * M) → SUNTorusConfig Nτ (2 * M) N → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hHm : ∀ i, Measurable (H i)) (hHnn : ∀ i U, 0 ≤ H i U) (hHbd : ∀ i U, H i U ≤ B)
    (hHsup : ∀ i U V, (∀ e, linkInUnitStrip a e → U e = V e) → H i U = H i V) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    (sunPerExpectR Nτ (2 * M) N βt βs (fun U => ∏ i : Fin (2 * M), H i (torusStripMap a i.1 U))) ^ (2 * M) ≤
      ∏ c : Fin (2 * M), sunPerExpectR Nτ (2 * M) N βt βs
        (fun U => ∏ i : Fin (2 * M), H c (torusStripMap a i.1 U)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  let K := 2 * M
  have hK0 : 0 < K := by omega
  obtain ⟨Wmax, hWmax⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := K) N βt βs).continuousOn
  have hIntProd : ∀ (G : Fin K → SUNTorusConfig Nτ K N → ℝ) (BG : ℝ), 0 ≤ BG →
      (∀ i, Measurable (G i)) → (∀ i U, 0 ≤ G i U) → (∀ i U, G i U ≤ BG) →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * ∏ i : Fin K, G i (torusStripMap a i.1 U))
        (μSUNTorus Nτ K N) := fun G BG hBG hGm hGnn hGbd =>
    Integrable.of_bound
      ((continuous_sunTorusAnisoWeight N βt βs).measurable.mul
        (Finset.measurable_prod _ fun i _ => (hGm i).comp (torusStripMap a i.1).measurable)).aestronglyMeasurable
      (max Wmax 0 * BG ^ K)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => hGnn _ _)]
        have h1 : |sunTorusAnisoWeight N βt βs U| ≤ max Wmax 0 :=
          (show |sunTorusAnisoWeight N βt βs U| ≤ Wmax by
            simpa [Real.norm_eq_abs] using hWmax U (Set.mem_univ _)).trans (le_max_left _ _)
        have h2 : ∏ i : Fin K, G i (torusStripMap a i.1 U) ≤ BG ^ K :=
          (Finset.prod_le_prod (fun _ _ => hGnn _ _) fun _ _ => hGbd _ _).trans_eq (by simp [K])
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => hGnn _ _) (le_max_right _ _))
  have hstep : ∀ ε : ℝ, 0 < ε →
      (sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, H i (torusStripMap a i.1 U))) ^ K ≤
        ∏ c : Fin K, sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, (H c (torusStripMap a i.1 U) + ε)) := fun ε hε => by
    let Hε : Fin K → SUNTorusConfig Nτ K N → ℝ := fun c U => H c U + ε
    let Eε : Fin K → ℝ := fun c =>
      sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Hε c (torusStripMap a i.1 U))
    have hEε_pos : ∀ c, 0 < Eε c := fun c => by
      have hge : ε ^ K ≤ Eε c := by
        unfold Eε sunPerExpectR
        have hZ := sunPerZ_pos Nτ K N βt βs
        rw [le_div_iff₀ hZ]
        have h1 : ε ^ K * sunPerZ Nτ K N βt βs =
            ∫ U, sunTorusAnisoWeight N βt βs U * ε ^ K ∂(μSUNTorus Nτ K N) := by
          rw [integral_mul_const, mul_comm]; rfl
        rw [h1]
        exact integral_mono ((integrable_pi_suN (continuous_sunTorusAnisoWeight N βt βs)).mul_const _)
          (hIntProd (fun _ => Hε c) (B + ε) (by linarith) (fun _ => (hHm c).add measurable_const)
            (fun _ U => by dsimp [Hε]; linarith [hHnn c U]) (fun _ U => by dsimp [Hε]; linarith [hHbd c U]))
          fun U => mul_le_mul_of_nonneg_left
            ((by simp [K] : ε ^ K = ∏ _i : Fin K, ε).trans_le
              (Finset.prod_le_prod (fun _ _ => hε.le) fun i _ => by dsimp [Hε]; linarith [hHnn c (torusStripMap a i.1 U)]))
            (sunTorusAnisoWeight_pos N βt βs U).le
      exact lt_of_lt_of_le (pow_pos hε K) hge
    let sc : Fin K → ℝ := fun c => (Eε c) ^ (-(1 / (K : ℝ)))
    have hsc_pos : ∀ c, 0 < sc c := fun c => Real.rpow_pos_of_pos (hEε_pos c) _
    have hsc_pow : ∀ c, (sc c) ^ K = (Eε c)⁻¹ := fun c => by
      dsimp only [sc]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hEε_pos c).le, neg_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hK0.ne'), Real.rpow_neg_one]
    let Ht : Fin K → SUNTorusConfig Nτ K N → ℝ := fun c U => sc c * Hε c U
    have hnorm : ∀ c, sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Ht c (torusStripMap a i.1 U)) = 1 := fun c => by
      have hfac : (fun U => sunTorusAnisoWeight N βt βs U * ∏ i : Fin K, Ht c (torusStripMap a i.1 U)) =
          fun U => (sc c) ^ K * (sunTorusAnisoWeight N βt βs U * ∏ i : Fin K, Hε c (torusStripMap a i.1 U)) :=
        funext fun U => by
          dsimp only [Ht]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      unfold sunPerExpectR; rw [hfac, integral_const_mul, mul_div_assoc, hsc_pow c]
      exact inv_mul_cancel₀ (hEε_pos c).ne'
    let Bmax := (Finset.univ.sup' ⟨⟨0, hK0⟩, Finset.mem_univ _⟩ sc) * (B + ε)
    have hBmax : 0 ≤ Bmax := mul_nonneg (le_trans (hsc_pos ⟨0, hK0⟩).le (Finset.le_sup' sc (Finset.mem_univ _))) (by linarith)
    have hle1 := sunTorus_chessboard_1d_normalized hM a βt βs Ht hBmax
      (fun c => measurable_const.mul ((hHm c).add measurable_const))
      (fun c U => mul_nonneg (hsc_pos c).le (by dsimp [Hε]; linarith [hHnn c U]))
      (fun c U => mul_le_mul (Finset.le_sup' sc (Finset.mem_univ c)) (by dsimp [Hε]; linarith [hHbd c U])
        (by dsimp [Hε]; linarith [hHnn c U]) (le_trans (hsc_pos c).le (Finset.le_sup' sc (Finset.mem_univ c))))
      (fun c U V hUV => by dsimp only [Ht, Hε]; rw [hHsup c U V hUV]) hnorm id
    have hfac_id : sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Ht i (torusStripMap a i.1 U)) =
        (∏ c : Fin K, sc c) * sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Hε i (torusStripMap a i.1 U)) := by
      have h1 : (fun U => sunTorusAnisoWeight N βt βs U * ∏ i : Fin K, Ht i (torusStripMap a i.1 U)) =
          fun U => (∏ c : Fin K, sc c) * (sunTorusAnisoWeight N βt βs U * ∏ i : Fin K, Hε i (torusStripMap a i.1 U)) :=
        funext fun U => by dsimp only [Ht]; rw [Finset.prod_mul_distrib]; ring
      unfold sunPerExpectR; rw [h1, integral_const_mul, mul_div_assoc]
    dsimp only [id_eq] at hle1; rw [hfac_id] at hle1
    have hprod_pos : 0 < ∏ c : Fin K, Eε c := Finset.prod_pos fun c _ => hEε_pos c
    have hpow_le : (sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Hε i (torusStripMap a i.1 U))) ^ K ≤
        ∏ c : Fin K, Eε c := by
      have hnn : 0 ≤ (∏ c : Fin K, sc c) *
          sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Hε i (torusStripMap a i.1 U)) :=
        mul_nonneg (Finset.prod_nonneg fun c _ => (hsc_pos c).le)
          (div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
            (Finset.prod_nonneg fun i _ => by dsimp [Hε]; linarith [hHnn i (torusStripMap a i.1 U)]))
            (sunPerZ_pos Nτ K N βt βs).le)
      have h1 := pow_le_pow_left₀ hnn hle1 K
      rw [mul_pow, ← Finset.prod_pow, one_pow] at h1
      simp_rw [hsc_pow] at h1; rw [Finset.prod_inv_distrib] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_one] at h2
    have hmono : sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, H i (torusStripMap a i.1 U)) ≤
        sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, Hε i (torusStripMap a i.1 U)) := by
      unfold sunPerExpectR
      refine div_le_div_of_nonneg_right (integral_mono (hIntProd H B hB hHm hHnn hHbd)
        (hIntProd Hε (B + ε) (by linarith) (fun i => (hHm i).add measurable_const)
          (fun i U => by dsimp [Hε]; linarith [hHnn i U]) (fun i U => by dsimp [Hε]; linarith [hHbd i U]))
        fun U => mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i _ => hHnn i _) fun i _ => by dsimp [Hε]; linarith)
          (sunTorusAnisoWeight_pos N βt βs U).le) (sunPerZ_pos Nτ K N βt βs).le
    have hnn0 : 0 ≤ sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, H i (torusStripMap a i.1 U)) :=
      div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
        (Finset.prod_nonneg fun i _ => hHnn i _)) (sunPerZ_pos Nτ K N βt βs).le
    exact (pow_le_pow_left₀ hnn0 hmono K).trans hpow_le
  have hlim_c : ∀ c : Fin K,
      Tendsto (fun n : ℕ => sunPerExpectR Nτ K N βt βs
          (fun U => ∏ i : Fin K, (H c (torusStripMap a i.1 U) + ((n : ℝ) + 1)⁻¹)))
        atTop (nhds (sunPerExpectR Nτ K N βt βs (fun U => ∏ i : Fin K, H c (torusStripMap a i.1 U)))) := fun c => by
    unfold sunPerExpectR
    refine Tendsto.div_const ?_ _
    refine tendsto_integral_of_dominated_convergence (fun _ => max Wmax 0 * (B + 1) ^ K)
      (fun n => ((continuous_sunTorusAnisoWeight N βt βs).measurable.mul
        (Finset.measurable_prod _ fun i _ => ((hHm c).comp (torusStripMap a i.1).measurable).add measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun U => ?_) (Filter.Eventually.of_forall fun U => ?_)
    · have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hW : |sunTorusAnisoWeight N βt βs U| ≤ max Wmax 0 :=
        (show |sunTorusAnisoWeight N βt βs U| ≤ Wmax by
          simpa [Real.norm_eq_abs] using hWmax U (Set.mem_univ _)).trans (le_max_left _ _)
      have hPnn : 0 ≤ ∏ i : Fin K, (H c (torusStripMap a i.1 U) + ((n : ℝ) + 1)⁻¹) :=
        Finset.prod_nonneg fun i _ => by linarith [hHnn c (torusStripMap a i.1 U), show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]
      have hPbd : (∏ i : Fin K, (H c (torusStripMap a i.1 U) + ((n : ℝ) + 1)⁻¹)) ≤ (B + 1) ^ K :=
        (Finset.prod_le_prod (g := fun _ : Fin K => B + 1)
          (fun i _ => by linarith [hHnn c (torusStripMap a i.1 U), show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])
          (fun i _ => by linarith [hHbd c (torusStripMap a i.1 U)])).trans_eq (by simp [K])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPnn]
      exact mul_le_mul hW hPbd hPnn (le_max_right _ _)
    · have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun i _ => by
        simpa [add_zero] using (tendsto_const_nhds (x := H c (torusStripMap a i.1 U))).add hinv0)
  exact ge_of_tendsto (tendsto_finsetProd Finset.univ fun c _ => hlim_c c)
    (Filter.Eventually.of_forall fun n => hstep (((n : ℝ) + 1)⁻¹) (by positivity))

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
