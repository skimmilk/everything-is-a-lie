/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.UnconditionalPhi4R2SO2

/-!
# Exact `φ⁴₂` Spatial Scaling Identity and `PosPolyR2` Clustering Reduction

Establishes two foundational structural reductions for the continuum weak-coupling `φ⁴₂` mass gap
on `ℝ²` (`phi4R2HDSchwinger`):

1. **Exact Spatial Scaling (`TestFnR2.scale`, `dirHDSchwinger_scale`, `phi4R2HDSchwinger_scale`,
   `phi4R2HDSchwinger_rescale_to_mass`):**
   for every `m > 0`, `lam ≥ 0`, `s > 0`, and `f : Fin n → TestFnR2`,
   `phi4R2HDSchwinger (m / s) _ (lam / s²) _ n (fun i => (f i).scale s hs) = (s²) ^ n * phi4R2HDSchwinger m hm lam hlam n f`.
   In particular, every point `(m, lam)` in the weak-coupling cone `0 ≤ lam ≤ m² / m₀²` rescales
   exactly to mass `m₀` with coupling `lam' = lam * (m₀ / m)² ≤ 1`, transferring exponential
   clustering rate `μ₀` at `m₀` to rate `μ₀ * (m / m₀)` at `m`.
2. **`PosPolyR2` Reduction (`dirHDInfOSBilinFun_connected_decay_of_list_decay`,
   `dirHDInfListSchwinger_connected_decay_of_large_t`):**
   reduces the `PosPolyR2` connected exponential clustering hypothesis of
   `unconditional_phi4_2d_R2_os_realtime_master` to separated large-`t` monomial clustering
   `|S(l₁ ++ τ_t l₂) - S(l₁) S(l₂)| ≤ C * exp (-μ * t)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology ContDiff
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Spatial Scaling on `TestFnR2` -/

/-- Spatial dilation `x ↦ f(x / s)` on `TestFnR2` for `s > 0`. -/
def TestFnR2.scale (s : ℝ) (hs : 0 < s) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (x.1 / s, x.2 / s)
  contDiff := f.contDiff.comp ((contDiff_fst.div_const s).prodMk (contDiff_snd.div_const s))
  hasCompactSupport := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := fun x => (x.1 / s, x.2 / s)
        invFun := fun x => (s * x.1, s * x.2)
        left_inv := fun x => Prod.ext (mul_div_cancel₀ _ hs.ne') (mul_div_cancel₀ _ hs.ne')
        right_inv := fun x => Prod.ext (mul_div_cancel_left₀ _ hs.ne') (mul_div_cancel_left₀ _ hs.ne')
        continuous_toFun := (continuous_fst.div_const s).prodMk (continuous_snd.div_const s)
        continuous_invFun := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd) }
    exact f.hasCompactSupport.comp_homeomorph e

@[simp] theorem TestFnR2.scale_toFun (s : ℝ) (hs : 0 < s) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.scale s hs).toFun x = f.toFun (x.1 / s, x.2 / s) := rfl

theorem TestFnR2.scale_translate (s : ℝ) (hs : 0 < s) (a : ℝ × ℝ) (f : TestFnR2) :
    (f.translate a).scale s hs = (f.scale s hs).translate (s * a.1, s * a.2) := by
  ext x
  simp only [TestFnR2.scale_toFun, TestFnR2.translate_toFun]
  congr 1; ext <;> (field_simp [hs.ne']; try ring)

theorem dirPullback_scale (s : ℝ) (hs : 0 < s) (L : ℝ) (f : TestFnR2) :
    dirPullback 0 (0, 0) (s * L) (f.scale s hs) = dirPullback 0 (0, 0) L f := by
  funext u
  unfold dirPullback unitToDirSquare euclidIsom rot2D
  simp only [TestFnR2.scale_toFun, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, add_zero]
  congr 1; ext <;> (field_simp [hs.ne']; try ring)

/-! ### 2. Exact `φ⁴₂` Scaling Identity for `dirHDSchwinger` and `phi4R2HDSchwinger` -/

private lemma phiDirUnit_heq_scale {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ = m₂)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg : g₁ = g₂)
    (hm₁g : Measurable g₁) (hi₁ : IntegrableOn g₁ unitSquare volume)
    (hs₁ : IntegrableOn (fun x => (g₁ x) ^ 2) unitSquare volume)
    (hm₂g : Measurable g₂) (hi₂ : IntegrableOn g₂ unitSquare volume)
    (hs₂ : IntegrableOn (fun x => (g₂ x) ^ 2) unitSquare volume) :
    phiDirUnit m₁ hm₁ hm₁g hi₁ hs₁ = phiDirUnit m₂ hm₂ hm₂g hi₂ hs₂ := by
  subst hm; subst hg; rfl

/-- Exact spatial scaling of finite-volume continuum Half-Dirichlet Schwinger functions on
centered axis-aligned squares `dirSquare 0 (0, 0) L`. -/
theorem dirHDSchwinger_scale {m lam L s : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam) (hL : 0 < L) (hs : 0 < s)
    (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwinger (m / s) (div_pos hm hs) (lam / s ^ 2) (div_nonneg hlam (sq_nonneg s))
        0 (0, 0) (s * L) (mul_pos hs hL) n (fun i => (f i).scale s hs) =
      (s ^ 2) ^ n * dirHDSchwinger m hm lam hlam 0 (0, 0) L hL n f := by
  have hm_eq : s * L * (m / s) = L * m := by field_simp [hs.ne']
  have hlam_eq : (s * L) ^ 2 * (lam / s ^ 2) = L ^ 2 * lam := by field_simp [hs.ne']
  have hZ_eq : dirHDPartition (m / s) (div_pos hm hs) (s * L) (mul_pos hs hL) (lam / s ^ 2) =
      dirHDPartition m hm L hL lam := by
    unfold dirHDPartition
    have hact : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a = b →
        dirHDActionUnit a ha = dirHDActionUnit b hb := fun a b ha hb h => by subst h; rfl
    have hμ : gffMeasure (2 * (s * L * (m / s))) (by positivity) = gffMeasure (2 * (L * m)) (by positivity) := by
      congr 1; linarith
    rw [hlam_eq, hact _ _ _ _ hm_eq, hμ]
  have hmeas_eq : dirHDMeasure (m / s) (div_pos hm hs) (s * L) (mul_pos hs hL) (lam / s ^ 2)
        (div_nonneg hlam (sq_nonneg s)) = dirHDMeasure m hm L hL lam hlam := by
    unfold dirHDMeasure
    have hact : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a = b →
        dirHDActionUnit a ha = dirHDActionUnit b hb := fun a b ha hb h => by subst h; rfl
    have hμ : gffMeasure (2 * (s * L * (m / s))) (by positivity) = gffMeasure (2 * (L * m)) (by positivity) := by
      congr 1; linarith
    rw [hZ_eq, hlam_eq, hact _ _ _ _ hm_eq, hμ]
  have hphi_eq : ∀ (i : Fin n) (ξ : GFFSample),
      phiDirSquare (m / s) (div_pos hm hs) 0 (0, 0) (s * L) (mul_pos hs hL) ((f i).scale s hs) ξ =
        s ^ 2 * phiDirSquare m hm 0 (0, 0) L hL (f i) ξ := by
    intro i ξ
    unfold phiDirSquare
    have hu := congrFun (phiDirUnit_heq_scale (mul_pos (mul_pos hs hL) (div_pos hm hs)) (mul_pos hL hm)
      hm_eq (dirPullback_scale s hs L (f i))
      (measurable_dirPullback 0 (0, 0) (s * L) ((f i).scale s hs))
      (integrableOn_dirPullback 0 (0, 0) (s * L) ((f i).scale s hs)).1
      (integrableOn_dirPullback 0 (0, 0) (s * L) ((f i).scale s hs)).2
      (measurable_dirPullback 0 (0, 0) L (f i))
      (integrableOn_dirPullback 0 (0, 0) L (f i)).1
      (integrableOn_dirPullback 0 (0, 0) L (f i)).2) ξ
    rw [hu]; ring
  unfold dirHDSchwinger
  rw [hmeas_eq]
  simp_rw [hphi_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact integral_const_mul _ _

/-- Cofinality of the rescaled square sequence `k ↦ dirSquare 0 (0, 0) (s * (k + 1))`. -/
theorem isCofinal_dirSquare_scale_seq {s : ℝ} (hs : 0 < s) :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k : ℕ => dirSquare 0 (0, 0) (s * ((k : ℝ) + 1))) := by
  intro R hR
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / s)
  refine ⟨N, fun k hk x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hRlt : R < s * ((k : ℝ) + 1) / 2 := by
    have h1 : 2 * R < (N : ℝ) * s := (div_lt_iff₀ hs).mp hN
    nlinarith
  have hx1 := abs_lt.mp ((le_max_left _ _).trans hx |>.trans_lt hRlt)
  have hx2 := abs_lt.mp ((le_max_right _ _).trans hx |>.trans_lt hRlt)
  refine ⟨x, ⟨⟨by linarith [hx1.1], hx1.2⟩, ⟨by linarith [hx2.1], hx2.2⟩⟩, ?_⟩
  unfold euclidIsom rot2D; ext <;> simp

/-- **Exact Spatial Scaling of Infinite-Volume `phi4R2HDSchwinger`:**
for every `m > 0`, `lam ≥ 0`, `s > 0`, and `f : Fin n → TestFnR2`,
`phi4R2HDSchwinger (m / s) _ (lam / s²) _ n (fun i => (f i).scale s hs) = (s²) ^ n * phi4R2HDSchwinger m hm lam hlam n f`. -/
theorem phi4R2HDSchwinger_scale {m lam s : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam) (hs : 0 < s)
    (n : ℕ) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger (m / s) (div_pos hm hs) (lam / s ^ 2) (div_nonneg hlam (sq_nonneg s))
        n (fun i => (f i).scale s hs) =
      (s ^ 2) ^ n * phi4R2HDSchwinger m hm lam hlam n f := by
  have h1 := phi4R2HDSchwinger_tendsto_of_cofinal (div_pos hm hs) (div_nonneg hlam (sq_nonneg s))
    (Λ := fun k : ℕ => dirSquare 0 (0, 0) (s * ((k : ℝ) + 1)))
    (fun k => ⟨0, (0, 0), s * ((k : ℝ) + 1), by positivity, rfl⟩)
    (isCofinal_dirSquare_scale_seq hs) n (fun i => (f i).scale s hs)
  have h2 := (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam
    (Λ := fun k : ℕ => dirSquare 0 (0, 0) ((k : ℝ) + 1))
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩)
    (isCofinal_dirSquare_seq 0 (0, 0)) n f).const_mul ((s ^ 2) ^ n)
  have heq : (fun k : ℕ => dirHDSchwingerSet (m / s) (div_pos hm hs) (lam / s ^ 2) (div_nonneg hlam (sq_nonneg s))
        (dirSquare 0 (0, 0) (s * ((k : ℝ) + 1))) n (fun i => (f i).scale s hs)) =
      fun k : ℕ => (s ^ 2) ^ n * dirHDSchwingerSet m hm lam hlam
        (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n f := funext fun k => by
    rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
    exact dirHDSchwinger_scale hm hlam (by positivity) hs n f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Rescale `phi4R2HDSchwinger` at any `(m, lam)` to reference mass `m₀` with coupling `lam * (m₀ / m)²`. -/
theorem phi4R2HDSchwinger_rescale_to_mass {m m₀ lam : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) (hlam : 0 ≤ lam)
    (n : ℕ) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n f =
      ((m₀ / m) ^ 2) ^ n *
        phi4R2HDSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
          n (fun i => (f i).scale (m / m₀) (div_pos hm hm₀)) := by
  have hs : 0 < m / m₀ := div_pos hm hm₀
  have h := phi4R2HDSchwinger_scale hm hlam hs n f
  have hm_eq : m / (m / m₀) = m₀ := by field_simp [hm.ne', hm₀.ne']
  have hlam_eq : lam / (m / m₀) ^ 2 = lam * (m₀ / m) ^ 2 := by field_simp [hm.ne', hm₀.ne']
  have hcongr : ∀ {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂),
      a₁ = a₂ → b₁ = b₂ → ∀ g, phi4R2HDSchwinger a₁ ha₁ b₁ hb₁ n g = phi4R2HDSchwinger a₂ ha₂ b₂ hb₂ n g := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb g; subst ha; subst hb; rfl
  rw [hcongr (div_pos hm hs) hm₀ (div_nonneg hlam (sq_nonneg _)) (mul_nonneg hlam (sq_nonneg _)) hm_eq hlam_eq] at h
  rw [h, ← mul_assoc, ← mul_pow]
  have hinv : (m₀ / m) ^ 2 * (m / m₀) ^ 2 = 1 := by field_simp [hm.ne', hm₀.ne']
  rw [hinv, one_pow, one_mul]

/-- List-indexed form of `phi4R2HDSchwinger_rescale_to_mass`. -/
theorem dirHDInfListSchwinger_rescale_to_mass {m m₀ lam : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) (hlam : 0 ≤ lam)
    (l : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam l =
      ((m₀ / m) ^ 2) ^ l.length *
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
          (l.map (TestFnR2.scale (m / m₀) (div_pos hm hm₀))) := by
  have h := phi4R2HDSchwinger_rescale_to_mass hm hm₀ hlam l.length (fun i => l.get i)
  change phi4R2HDSchwinger m hm lam hlam l.length (fun i => l.get i) =
    ((m₀ / m) ^ 2) ^ l.length *
      phi4R2HDSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
        (l.map (TestFnR2.scale (m / m₀) (div_pos hm hm₀))).length
        (fun i => (l.map (TestFnR2.scale (m / m₀) (div_pos hm hm₀))).get i)
  rw [h]
  congr 1
  have hlen : (l.map (TestFnR2.scale (m / m₀) (div_pos hm hm₀))).length = l.length := List.length_map _
  have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (g₁ : Fin k₁ → TestFnR2) (g₂ : Fin k₂ → TestFnR2),
      (∀ i : Fin k₁, g₁ i = g₂ (Fin.cast hk i)) →
      phi4R2HDSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) k₁ g₁ =
        phi4R2HDSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) k₂ g₂ := by
    intro k₁ k₂ hk g₁ g₂ hfg; subst hk; congr 1; funext i; exact hfg i
  exact hcast _ _ hlen.symm _ _ fun i => by simp

/-! ### 3. Transfer of Connected Exponential Clustering Under Scaling and Lifting to `PosPolyR2` -/

/-- Rescaling transfers connected exponential list-clustering at reference mass `m₀` (rate `μ₀`)
to `(m, lam)` (rate `μ₀ * (m / m₀)`). -/
theorem dirHDInfListSchwinger_connected_decay_of_rescale {m m₀ lam μ₀ : ℝ}
    (hm : 0 < m) (hm₀ : 0 < m₀) (hlam : 0 ≤ lam)
    (hdec : ∀ l₁ l₂ : List TestFnR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t →
      |dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
          (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) l₁ *
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) l₂| ≤
        C * Real.exp (-μ₀ * t)) :
    ∀ l₁ l₂ : List TestFnR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t →
      |dirHDInfListSchwinger m hm lam hlam (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂| ≤
        C * Real.exp (-(μ₀ * (m / m₀)) * t) := by
  intro l₁ l₂
  have hs : 0 < m / m₀ := div_pos hm hm₀
  let s₁ := l₁.map (TestFnR2.scale (m / m₀) hs)
  let s₂ := l₂.map (TestFnR2.scale (m / m₀) hs)
  obtain ⟨C₀, hC₀, hC₀_le⟩ := hdec s₁ s₂
  refine ⟨((m₀ / m) ^ 2) ^ (l₁.length + l₂.length) * C₀, by positivity, fun t ht => ?_⟩
  rw [dirHDInfListSchwinger_rescale_to_mass hm hm₀ hlam (l₁ ++ l₂.map (TestFnR2.translate (t, 0))),
    dirHDInfListSchwinger_rescale_to_mass hm hm₀ hlam l₁,
    dirHDInfListSchwinger_rescale_to_mass hm hm₀ hlam l₂]
  have hlen : (l₁ ++ l₂.map (TestFnR2.translate (t, 0))).length = l₁.length + l₂.length := by simp
  have hmap : (l₁ ++ l₂.map (TestFnR2.translate (t, 0))).map (TestFnR2.scale (m / m₀) hs) =
      s₁ ++ s₂.map (TestFnR2.translate (m / m₀ * t, 0)) := by
    simp only [s₁, s₂, List.map_append, List.map_map]; congr 1
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply]
    simpa [mul_zero] using TestFnR2.scale_translate (m / m₀) hs (t, 0) g
  rw [hlen, hmap, pow_add]
  set A : ℝ := ((m₀ / m) ^ 2) ^ l₁.length * ((m₀ / m) ^ 2) ^ l₂.length
  have hA : 0 ≤ A := by positivity
  rw [show A * dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
        (s₁ ++ s₂.map (TestFnR2.translate (m / m₀ * t, 0))) -
      ((m₀ / m) ^ 2) ^ l₁.length *
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) s₁ *
      (((m₀ / m) ^ 2) ^ l₂.length *
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) s₂) =
      A * (dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _))
          (s₁ ++ s₂.map (TestFnR2.translate (m / m₀ * t, 0))) -
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) s₁ *
        dirHDInfListSchwinger m₀ hm₀ (lam * (m₀ / m) ^ 2) (mul_nonneg hlam (sq_nonneg _)) s₂) by dsimp only [A]; ring,
    abs_mul, abs_of_nonneg hA]
  have hstep := mul_le_mul_of_nonneg_left (hC₀_le (m / m₀ * t) (mul_nonneg hs.le ht)) hA
  refine hstep.trans_eq ?_
  dsimp only [A]
  rw [show -μ₀ * (m / m₀ * t) = -(μ₀ * (m / m₀)) * t by ring]; ring

/-- Reduces exponential connected decay for all `t ≥ 0` to all `t ≥ T₀` (absorbing bounded
small-`t` values into the constant `C`). -/
theorem dirHDInfListSchwinger_connected_decay_of_large_t {m lam μ : ℝ}
    (hm : 0 < m) (hlam : 0 ≤ lam) (l₁ l₂ : List TestFnR2)
    {T₀ C₀ : ℝ} (_hT₀ : 0 ≤ T₀) (hC₀ : 0 ≤ C₀)
    (hdec : ∀ t : ℝ, T₀ ≤ t →
      |dirHDInfListSchwinger m hm lam hlam (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂| ≤
        C₀ * Real.exp (-μ * t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |dirHDInfListSchwinger m hm lam hlam (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂| ≤
        C * Real.exp (-μ * t) := by
  have hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let R₁ : ℕ := (l₁.map TestFnR2.suppRadius).foldr max 1
  let R₂ : ℕ := (l₂.map TestFnR2.suppRadius).foldr max 1
  let R : ℕ := max R₁ (R₂ + ⌈T₀⌉₊ + 1)
  let M : ℝ := (l₁.map TestFnR2.supNorm).prod * (l₂.map TestFnR2.supNorm).prod *
      dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (fun _ => TestFnR2.smoothBumpR2 R) +
    |dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂|
  have hM_nn : 0 ≤ M := by
    have hprod_nn : ∀ l : List TestFnR2, 0 ≤ (l.map TestFnR2.supNorm).prod := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg a.supNorm_nonneg ih
    have hS_nn : 0 ≤ dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (fun _ => TestFnR2.smoothBumpR2 R) :=
      dirHDInfSchwinger_nonneg_of_nonneg hMB _ (fun _ x => TestFnR2.smoothBumpR2_nonneg R x)
    exact add_nonneg (mul_nonneg (mul_nonneg (hprod_nn l₁) (hprod_nn l₂)) hS_nn) (abs_nonneg _)
  let C : ℝ := max C₀ (M * Real.exp (|μ| * T₀))
  refine ⟨C, le_trans hC₀ (le_max_left _ _), fun t ht => ?_⟩
  by_cases hbig : T₀ ≤ t
  · exact (hdec t hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hbig
    have hrad_le : ∀ {l : List TestFnR2} {g : TestFnR2}, g ∈ l →
        g.suppRadius ≤ (l.map TestFnR2.suppRadius).foldr max 1 := by
      intro l g hg; induction l with
      | nil => cases hg
      | cons a tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact le_max_left _ _
        · exact (ih hmem).trans (le_max_right _ _)
    let L := l₁ ++ l₂.map (TestFnR2.translate (t, 0))
    have hsuppL : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i => by
      have hmem : L.get i ∈ L := List.get_mem L i
      rcases List.mem_append.mp hmem with h1 | h2
      · exact (L.get i).supportedIn_of_le ((hrad_le h1).trans (le_max_left _ _))
      · rcases List.mem_map.mp h2 with ⟨g, hg, hge⟩
        rw [← hge]
        intro x hx
        simp only [TestFnR2.translate_toFun, sub_zero]
        have hgR : g.suppRadius ≤ R₂ := hrad_le hg
        have hTceil : T₀ ≤ (⌈T₀⌉₊ : ℝ) := Nat.le_ceil T₀
        have hR_ge : (g.suppRadius : ℝ) + T₀ ≤ (R : ℝ) := by
          have h1 : R₂ + ⌈T₀⌉₊ + 1 ≤ R := le_max_right _ _
          have h2 : (g.suppRadius : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hgR
          have h3 : ((R₂ + ⌈T₀⌉₊ + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
          push_cast at h3; linarith
        refine g.supportedIn_suppRadius (x.1 - t, x.2) ?_
        rcases hx with h1 | h2 | h3 | h4
        · left; linarith
        · right; left; linarith
        · right; right; left; linarith
        · right; right; right; linarith
    have hbdL := dirHDInfSchwinger_abs_le_prod_supNorm hMB (fun i : Fin L.length => L.get i) hsuppL
    have hprodL : ∏ i : Fin L.length, (L.get i).supNorm =
        (l₁.map TestFnR2.supNorm).prod * (l₂.map TestFnR2.supNorm).prod := by
      rw [← List.prod_ofFn]
      have hof : List.ofFn (fun i : Fin L.length => (L.get i).supNorm) = L.map TestFnR2.supNorm := by
        refine List.ext_get (by simp) fun n hn₁ hn₂ => by simp
      rw [hof]
      simp only [L, List.map_append, List.prod_append, List.map_map]; congr 1
      have htr_sup : ∀ g : TestFnR2, (g.translate (t, 0)).supNorm = g.supNorm := fun g =>
        le_antisymm (TestFnR2.supNorm_le _ fun x => g.abs_le_supNorm _)
          (TestFnR2.supNorm_le _ fun x => by
            have := (g.translate (t, 0)).abs_le_supNorm (x.1 + t, x.2)
            simpa [TestFnR2.translate_toFun] using this)
      congr 1; exact List.map_congr_left fun g _ => by simp [htr_sup g]
    have hlenL : L.length = l₁.length + l₂.length := by simp [L]
    have hS_eq : dirHDInfSchwinger m hm lam hlam L.length (fun _ => TestFnR2.smoothBumpR2 R) =
        dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (fun _ => TestFnR2.smoothBumpR2 R) := by
      have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂),
          dirHDInfSchwinger m hm lam hlam k₁ (fun _ => TestFnR2.smoothBumpR2 R) =
            dirHDInfSchwinger m hm lam hlam k₂ (fun _ => TestFnR2.smoothBumpR2 R) := by
        intro k₁ k₂ hk; subst hk; rfl
      exact hcast hlenL
    have hbd_M : |dirHDInfListSchwinger m hm lam hlam L -
        dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂| ≤ M := by
      refine (abs_sub _ _).trans ?_
      have h1 : |dirHDInfListSchwinger m hm lam hlam L| ≤
          (l₁.map TestFnR2.supNorm).prod * (l₂.map TestFnR2.supNorm).prod *
            dirHDInfSchwinger m hm lam hlam (l₁.length + l₂.length) (fun _ => TestFnR2.smoothBumpR2 R) := by
        change |dirHDInfSchwinger m hm lam hlam L.length (fun i => L.get i)| ≤ _
        rw [← hprodL, ← hS_eq]; exact hbdL
      exact add_le_add_left h1 _
    have hexp_ge : 1 ≤ Real.exp (|μ| * T₀) * Real.exp (-μ * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 : -|μ| ≤ -μ := by linarith [le_abs_self μ]
      have h2 : -|μ| * t ≤ -μ * t := mul_le_mul_of_nonneg_right h1 ht
      have h3 : |μ| * t ≤ |μ| * T₀ := mul_le_mul_of_nonneg_left hbig.le (abs_nonneg μ)
      linarith
    calc |dirHDInfListSchwinger m hm lam hlam L -
          dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂|
        ≤ M * 1 := by linarith
      _ ≤ M * (Real.exp (|μ| * T₀) * Real.exp (-μ * t)) := mul_le_mul_of_nonneg_left hexp_ge hM_nn
      _ = (M * Real.exp (|μ| * T₀)) * Real.exp (-μ * t) := by ring
      _ ≤ C * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Lifting List-Monomial Clustering to All `PosPolyR2`:**
if every pair of test-function lists `(l₁, l₂)` satisfies exponential connected clustering at rate
`μ`, then every `P : PosPolyR2` satisfies the exact hypothesis of
`unconditional_phi4_2d_R2_os_realtime_master`. -/
theorem dirHDInfOSBilinFun_connected_decay_of_list_decay {m lam μ : ℝ}
    (hm : 0 < m) (hlam : 0 ≤ lam)
    (hdec : ∀ l₁ l₂ : List TestFnR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |dirHDInfListSchwinger m hm lam hlam (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm lam hlam l₁ * dirHDInfListSchwinger m hm lam hlam l₂| ≤
        C * Real.exp (-μ * t)) :
    ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (dirHDVacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t) := by
  have hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  intro P
  choose Cf hCf_nn hCf_le using hdec
  let C : ℝ := ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support,
    |P l₁ * P l₂| * Cf (l₁.map fun f => f.fn.reflect1) (l₂.map PosTestFnR2.fn)
  refine ⟨C, Finset.sum_nonneg fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
    mul_nonneg (abs_nonneg _) (hCf_nn _ _), fun t ht => ?_⟩
  have hB_eq : dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) =
      ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ *
        dirHDInfListSchwinger m hm lam hlam
          ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0))) := by
    have hshift : ∀ Q : PosPolyR2, dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q) =
        ∑ l₁ ∈ P.support, ∑ l₂ ∈ Q.support, P l₁ * Q l₂ *
          dirHDInfListSchwinger m hm lam hlam
            ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0))) := by
      intro Q
      refine Finsupp.induction_linear Q ?_ ?_ ?_
      · simp [dirHDInfOSBilinFun]
      · intro Q₁ Q₂ h₁ h₂
        have hB_add : dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q₁ + posPolyTimeShift t ht Q₂) =
            dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q₁) +
              dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q₂) := by
          unfold dirHDInfOSBilinFun
          rw [← Finsupp.sum_add]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          dsimp only
          rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
        rw [map_add, hB_add, h₁, h₂]
        have hsum_add : ∀ R : PosPolyR2,
            ∑ l₁ ∈ P.support, ∑ l₂ ∈ R.support, P l₁ * R l₂ *
              dirHDInfListSchwinger m hm lam hlam
                ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0))) =
            ∑ l₁ ∈ P.support, R.sum (fun l₂ c₂ => P l₁ * c₂ *
              dirHDInfListSchwinger m hm lam hlam
                ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0)))) :=
          fun _ => rfl
        rw [hsum_add Q₁, hsum_add Q₂, hsum_add (Q₁ + Q₂), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)]
      · intro l c
        simp only [posPolyTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        unfold dirHDInfOSBilinFun
        change ∑ l₁ ∈ P.support, (Finsupp.single (l.map (PosTestFnR2.translateTime t ht)) c).sum (fun l₂ c₂ =>
            P l₁ * c₂ * dirHDInfListSchwinger m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)) =
          ∑ l₁ ∈ P.support, (Finsupp.single l c).sum (fun l₂ c₂ =>
            P l₁ * c₂ * dirHDInfListSchwinger m hm lam hlam
              ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0))))
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring), List.map_map, List.map_map]
        rfl
    exact hshift P
  have hvac_eq : dirHDVacuumExp m hm lam hlam P =
      ∑ l ∈ P.support, P l * dirHDInfListSchwinger m hm lam hlam (l.map PosTestFnR2.fn) := by
    simp [dirHDVacuumExp, dirHDInfOSBilinFun, posPolyOne, Finsupp.sum]
  have hvac_refl : ∀ l : List PosTestFnR2,
      dirHDInfListSchwinger m hm lam hlam (l.map fun f => f.fn.reflect1) =
        dirHDInfListSchwinger m hm lam hlam (l.map PosTestFnR2.fn) := fun l => by
    have h1 := dirHDInfSchwinger_reflect1 hMB (fun i : Fin l.length => (l.get i).fn)
    unfold dirHDInfListSchwinger
    have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (g₁ : Fin k₁ → TestFnR2) (g₂ : Fin k₂ → TestFnR2),
        (∀ i : Fin k₁, g₁ i = g₂ (Fin.cast hk i)) →
        dirHDInfSchwinger m hm lam hlam k₁ g₁ = dirHDInfSchwinger m hm lam hlam k₂ g₂ := by
      intro k₁ k₂ hk g₁ g₂ hfg; subst hk; congr 1; funext i; exact hfg i
    calc dirHDInfSchwinger m hm lam hlam (l.map fun f => f.fn.reflect1).length
            (fun i => (l.map fun f => f.fn.reflect1).get i)
        = dirHDInfSchwinger m hm lam hlam l.length (fun i => (l.get i).fn.reflect1) :=
          hcast (List.length_map _) _ _ fun i => by simp
      _ = dirHDInfSchwinger m hm lam hlam l.length (fun i => (l.get i).fn) := h1
      _ = dirHDInfSchwinger m hm lam hlam (l.map PosTestFnR2.fn).length
            (fun i => (l.map PosTestFnR2.fn).get i) :=
          hcast (List.length_map _).symm _ _ fun i => by simp
  have hsq_eq : (dirHDVacuumExp m hm lam hlam P) ^ 2 =
      ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ *
        (dirHDInfListSchwinger m hm lam hlam (l₁.map fun f => f.fn.reflect1) *
         dirHDInfListSchwinger m hm lam hlam (l₂.map PosTestFnR2.fn)) := by
    rw [hvac_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
    rw [hvac_refl l₁]; ring
  rw [hB_eq, hsq_eq, ← Finset.sum_sub_distrib]
  calc |∑ l₁ ∈ P.support, ((∑ l₂ ∈ P.support, P l₁ * P l₂ *
          dirHDInfListSchwinger m hm lam hlam
            ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0)))) -
        ∑ l₂ ∈ P.support, P l₁ * P l₂ *
          (dirHDInfListSchwinger m hm lam hlam (l₁.map fun f => f.fn.reflect1) *
           dirHDInfListSchwinger m hm lam hlam (l₂.map PosTestFnR2.fn)))|
      ≤ ∑ l₁ ∈ P.support, |∑ l₂ ∈ P.support, P l₁ * P l₂ *
          (dirHDInfListSchwinger m hm lam hlam
            ((l₁.map fun f => f.fn.reflect1) ++ (l₂.map PosTestFnR2.fn).map (TestFnR2.translate (t, 0))) -
          dirHDInfListSchwinger m hm lam hlam (l₁.map fun f => f.fn.reflect1) *
          dirHDInfListSchwinger m hm lam hlam (l₂.map PosTestFnR2.fn))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l₁ _ => ?_)
        rw [← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun l₂ _ => by ring
    _ ≤ ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, |P l₁ * P l₂| *
          (Cf (l₁.map fun f => f.fn.reflect1) (l₂.map PosTestFnR2.fn) * Real.exp (-μ * t)) :=
        Finset.sum_le_sum fun l₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l₂ _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hCf_le _ _ t ht) (abs_nonneg _))
    _ = C * Real.exp (-μ * t) := by
        dsimp only [C]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l₂ _ => by ring

/-! ### 4. Concrete Non-Vacuous Sanity Check -/

/-- Concrete scaling sanity check: rescaling `(m = 2, lam = 4)` by `s = 2` to `(m = 1, lam = 1)`
multiplies the 2-point Schwinger function by `2⁴ = 16`, strictly positive on `smoothBumpR2 1`. -/
theorem phi4R2HDSchwinger_scale_sanity_witness :
    phi4R2HDSchwinger 1 zero_lt_one 1 zero_le_one 2
        (fun _ => (TestFnR2.smoothBumpR2 1).scale 2 (by norm_num)) =
      16 * phi4R2HDSchwinger 2 (by norm_num) 4 (by norm_num) 2 (fun _ => TestFnR2.smoothBumpR2 1) ∧
    0 < phi4R2HDSchwinger 1 zero_lt_one 1 zero_le_one 2
        (fun _ => (TestFnR2.smoothBumpR2 1).scale 2 (by norm_num)) := by
  have h := phi4R2HDSchwinger_scale (m := 2) (lam := 4) (s := 2) (by norm_num) (by norm_num) (by norm_num)
    2 (fun _ => TestFnR2.smoothBumpR2 1)
  have hcongr : ∀ {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂),
      a₁ = a₂ → b₁ = b₂ → ∀ g, phi4R2HDSchwinger a₁ ha₁ b₁ hb₁ 2 g = phi4R2HDSchwinger a₂ ha₂ b₂ hb₂ 2 g := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb g; subst ha; subst hb; rfl
  have heq := hcongr (div_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)) zero_lt_one
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg 2)) zero_le_one (by norm_num) (by norm_num)
    (fun _ => (TestFnR2.smoothBumpR2 1).scale 2 (by norm_num))
  rw [heq] at h
  have h16 : ((2 : ℝ) ^ 2) ^ 2 = 16 := by norm_num
  rw [h16] at h
  refine ⟨h, ?_⟩
  rw [h]
  exact mul_pos (by norm_num) (phi4R2HDSchwinger_twoPoint_pos (by norm_num) (by norm_num))

end

end SymmetryPhysics.QFT2D.Phi42D
