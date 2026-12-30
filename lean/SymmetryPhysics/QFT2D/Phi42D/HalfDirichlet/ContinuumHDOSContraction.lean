/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSBase

/-!
# Continuum Half-Dirichlet `φ⁴₂` OS Spatial Isometry, Time Symmetry, and Contraction Bound

Establishes the operator-level bilinear estimates for `dirHDInfOSBilinForm` on `PosPolyR2`
(parameterized explicitly by `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`):

1. **Spatial Translation Isometry (`dirHDInfOSBilinForm_spaceShift`):**
   `B(σ_a P, σ_a Q) = B(P, Q)` for every `a ∈ ℝ`.
2. **Positive-Time Shift Symmetry (`dirHDInfOSBilinForm_timeShift_symm`):**
   `B(τ_t P, Q) = B(P, τ_t Q)` for every `t ≥ 0`.
3. **Finite-Volume Euclidean Upper Bound & OS Contraction Bound
   (`dirHDInfOSBilinForm_timeShift_contraction`):**
   proves `dirHDOSBilinFun L P P ≤ E_L(P)` via `dirTimeReflect` invariance of `dirHDMeasure`,
   passes `L = k + 1 → ∞` to obtain an `s`-independent Euclidean upper bound `B(τ_s P, τ_s P) ≤ E(P)`,
   and deduces `B(τ_t P, τ_t P) ≤ B(P, P)` by iterated OS Cauchy–Schwarz.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-- Spatial translation preserves the infinite-volume Half-Dirichlet OS inner product. -/
theorem dirHDInfOSBilinForm_spaceShift {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) (P Q : PosPolyR2) :
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm (posPolySpaceShift a P) (posPolySpaceShift a Q) =
      (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm P Q := by
  change dirHDInfOSBilinFun m hm lam hlam (posPolySpaceShift a P) (posPolySpaceShift a Q) =
    dirHDInfOSBilinFun m hm lam hlam P Q
  unfold dirHDInfOSBilinFun posPolySpaceShift; simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only; rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  have heq : ((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++
      (l₂.map (PosTestFnR2.translateSpace a)).map PosTestFnR2.fn =
      (((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).map (TestFnR2.translate (0, a))) := by
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1; exact List.map_congr_left fun f _ => by ext x; simp [PosTestFnR2.translateSpace]
  rw [heq, dirHDInfListSchwinger_map_translate hMB]

/-- Positive-time shift `τ_t` (`t ≥ 0`) is symmetric for the Half-Dirichlet OS bilinear form. -/
theorem dirHDInfOSBilinForm_timeShift_symm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) (P Q : PosPolyR2) :
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm (posPolyTimeShift t ht P) Q =
      (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm P (posPolyTimeShift t ht Q) := by
  change dirHDInfOSBilinFun m hm lam hlam (posPolyTimeShift t ht P) Q =
    dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q)
  unfold dirHDInfOSBilinFun posPolyTimeShift; simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only; rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  rw [← dirHDInfListSchwinger_map_translate hMB (t, 0)
    (((l₁.map (PosTestFnR2.translateTime t ht)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)]
  congr 1; rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun f _ => by
    ext x; simp only [Function.comp_apply, TestFnR2.translate_toFun, TestFnR2.reflect1_toFun,
      PosTestFnR2.translateTime]; congr 1; ext <;> dsimp <;> ring

private def dirTimeReflectMeasEquiv : GFFSample ≃ᵐ GFFSample where
  toFun := dirTimeReflect
  invFun := dirTimeReflect
  left_inv := dirTimeReflect_involutive
  right_inv := dirTimeReflect_involutive
  measurable_toFun := measurable_dirTimeReflect
  measurable_invFun := measurable_dirTimeReflect

private lemma dirHDOSBilinFun_le_euclid (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (L : ℝ) (hL : 0 < L) (P : PosPolyR2) :
    dirHDOSBilinFun m hm lam hlam L hL P P ≤
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * dirHDListSchwinger m hm lam hlam L hL (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let μ := gffMeasure (2 * (L * m)) (by positivity)
  let μHD := dirHDMeasure m hm L hL lam hlam
  let φ_fn : TestFnR2 → GFFSample → ℝ := fun f => phiDirSquare m hm 0 (0, 0) L hL f
  let mon : List PosTestFnR2 → GFFSample → ℝ := fun l ω => (l.map fun f => φ_fn f.fn ω).prod
  let F : GFFSample → ℝ := fun ω => P.sum fun l c => c * mon l ω
  have hlist_prod : ∀ (Ls : List TestFnR2) (ω : GFFSample),
      (Ls.map fun g => φ_fn g ω).prod = ∏ i : Fin Ls.length, φ_fn (Ls.get i) ω := fun Ls ω => by
    induction Ls with
    | nil => simp
    | cons a rest ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact (Fin.prod_univ_succ (f := fun i : Fin (rest.length + 1) => φ_fn ((a :: rest).get i) ω)).symm
  have hmon_tr : ∀ l : List PosTestFnR2,
      (fun ω => mon l (dirTimeReflect ω)) =ᵐ[μ] fun ω => ((l.map fun f => f.fn.reflect1).map fun g => φ_fn g ω).prod := fun l => by
    induction l with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons f rest ih =>
      filter_upwards [phiDirSquare_dirTimeReflect_ae m hm L hL f.fn, ih] with ω hf hr
      dsimp only [mon, φ_fn] at hr ⊢; simp only [List.map_cons, List.prod_cons]; rw [hf, hr]
  have hint_euclid_pair : ∀ l₁ l₂ : List PosTestFnR2,
      Integrable (fun ω => P l₁ * P l₂ * (mon l₁ ω * mon l₂ ω)) μHD ∧
      ∫ ω, P l₁ * P l₂ * (mon l₁ ω * mon l₂ ω) ∂μHD =
        P l₁ * P l₂ * dirHDListSchwinger m hm lam hlam L hL (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn) := fun l₁ l₂ => by
    let Ls := l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn
    have hpeq : ∀ ω, mon l₁ ω * mon l₂ ω = ∏ i : Fin Ls.length, φ_fn (Ls.get i) ω := fun ω => by
      rw [← hlist_prod Ls ω]; simp [Ls, mon, List.map_append, List.map_map, Function.comp_def]
    simp_rw [hpeq]
    exact ⟨(integrable_prod_phiDirSquare_dirHDMeasure m hm L hL hlam 0 (0, 0) (fun i => Ls.get i)).const_mul _,
      integral_const_mul _ _⟩
  have hint_tr_pair : ∀ l₁ l₂ : List PosTestFnR2,
      Integrable (fun ω => P l₁ * P l₂ * (mon l₁ (dirTimeReflect ω) * mon l₂ ω)) μHD ∧
      ∫ ω, P l₁ * P l₂ * (mon l₁ (dirTimeReflect ω) * mon l₂ ω) ∂μHD =
        P l₁ * P l₂ * dirHDListSchwinger m hm lam hlam L hL ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun l₁ l₂ => by
    let Ls := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
    have hae : (fun ω => mon l₁ (dirTimeReflect ω) * mon l₂ ω) =ᵐ[μHD] fun ω => ∏ i : Fin Ls.length, φ_fn (Ls.get i) ω :=
      ae_dirHD_of_ae_gff m hm L hL hlam ((hmon_tr l₁).mono fun ω h1 => by
        dsimp only at h1 ⊢; rw [h1, ← hlist_prod Ls ω]; simp [Ls, mon, List.map_append, List.map_map, Function.comp_def])
    have hintL := integrable_prod_phiDirSquare_dirHDMeasure m hm L hL hlam 0 (0, 0) (fun i => Ls.get i)
    refine ⟨(hintL.congr hae.symm).const_mul _, ?_⟩
    rw [integral_const_mul, integral_congr_ae hae]; rfl
  have hexp_sq : (fun ω => (F ω) ^ 2) = fun ω => ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ * (mon l₁ ω * mon l₂ ω) :=
    funext fun ω => by
      dsimp only [F, Finsupp.sum]; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hexp_tr : (fun ω => F (dirTimeReflect ω) * F ω) = fun ω =>
      ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ * (mon l₁ (dirTimeReflect ω) * mon l₂ ω) := funext fun ω => by
    dsimp only [F, Finsupp.sum]; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hint_sq : Integrable (fun ω => (F ω) ^ 2) μHD := by
    rw [hexp_sq]; exact integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => (hint_euclid_pair l₁ l₂).1
  have hint_tr : Integrable (fun ω => F (dirTimeReflect ω) * F ω) μHD := by
    rw [hexp_tr]; exact integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => (hint_tr_pair l₁ l₂).1
  have hmp_HD : MeasurePreserving dirTimeReflect μHD μHD := by
    refine ⟨measurable_dirTimeReflect, ?_⟩
    have hT := measurePreserving_dirTimeReflect (L * m) hLm
    have hm_e : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))
    ext s hs; rw [Measure.map_apply measurable_dirTimeReflect hs]
    dsimp only [μHD, dirHDMeasure]; simp only [Measure.smul_apply, smul_eq_mul]; congr 1
    rw [withDensity_apply _ (measurable_dirTimeReflect hs), withDensity_apply _ hs]
    have hcomp := setLIntegral_map (μ := μ) hs hm_e measurable_dirTimeReflect
    rw [hT.map_eq] at hcomp; rw [hcomp]
    refine lintegral_congr_ae (ae_restrict_of_ae ((dirHDActionUnit_comp_timeReflect (L * m) hLm).mono fun ω hω => ?_))
    dsimp only at hω ⊢; rw [hω]
  have hint_sq_tr : Integrable (fun ω => (F (dirTimeReflect ω)) ^ 2) μHD :=
    (hmp_HD.integrable_comp_emb (f := dirTimeReflectMeasEquiv) dirTimeReflectMeasEquiv.measurableEmbedding
      (g := fun ω => (F ω) ^ 2)).mpr hint_sq
  have hint_avg : Integrable (fun ω => ((F (dirTimeReflect ω)) ^ 2 + (F ω) ^ 2) / 2) μHD :=
    (hint_sq_tr.add hint_sq).div_const 2
  have htr_eq : ∫ ω, (F (dirTimeReflect ω)) ^ 2 ∂μHD = ∫ ω, (F ω) ^ 2 ∂μHD :=
    hmp_HD.integral_comp' (f := dirTimeReflectMeasEquiv) (fun ω => (F ω) ^ 2)
  have hle : ∫ ω, F (dirTimeReflect ω) * F ω ∂μHD ≤ ∫ ω, (F ω) ^ 2 ∂μHD := by
    have hmono := integral_mono hint_tr hint_avg fun ω => by
      dsimp only; nlinarith [sq_nonneg (F (dirTimeReflect ω) - F ω)]
    rw [integral_div, integral_add hint_sq_tr hint_sq, htr_eq] at hmono; linarith
  have hLHS : ∫ ω, F (dirTimeReflect ω) * F ω ∂μHD = dirHDOSBilinFun m hm lam hlam L hL P P := by
    rw [hexp_tr, integral_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => (hint_tr_pair l₁ l₂).1]
    unfold dirHDOSBilinFun Finsupp.sum; refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [integral_finsetSum _ fun l₂ _ => (hint_tr_pair l₁ l₂).1]
    exact Finset.sum_congr rfl fun l₂ _ => (hint_tr_pair l₁ l₂).2
  have hRHS : ∫ ω, (F ω) ^ 2 ∂μHD = P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
      c₁ * c₂ * dirHDListSchwinger m hm lam hlam L hL (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn) := by
    rw [hexp_sq, integral_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun l₂ _ => (hint_euclid_pair l₁ l₂).1]
    unfold Finsupp.sum; refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [integral_finsetSum _ fun l₂ _ => (hint_euclid_pair l₁ l₂).1]
    exact Finset.sum_congr rfl fun l₂ _ => (hint_euclid_pair l₁ l₂).2
  linarith

/-- **OS Contraction Bound (`B(τ_t P, τ_t P) ≤ B(P, P)`):**
proved via the `s`-independent Euclidean upper bound `B(τ_s P, τ_s P) ≤ E(P)` and iterated OS
Cauchy–Schwarz under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`. -/
theorem dirHDInfOSBilinForm_timeShift_contraction {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm (posPolyTimeShift t ht P) (posPolyTimeShift t ht P) ≤
      (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm P P := by
  set B := (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
  have hSymm := (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
  have hPos : ∀ Q : PosPolyR2, 0 ≤ B Q Q := (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos
  let E : PosPolyR2 → ℝ := fun Q => Q.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * dirHDInfListSchwinger m hm lam hlam (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn)
  have hle_E : ∀ Q : PosPolyR2, B Q Q ≤ E Q := fun Q => by
    have hsq : ∀ k : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((k : ℝ) + 1)) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
    have hlimL : Tendsto (fun k : ℕ => dirHDOSBilinFun m hm lam hlam ((k : ℝ) + 1) (by positivity) Q Q)
        atTop (𝓝 (B Q Q)) := by
      change Tendsto _ atTop (𝓝 (dirHDInfOSBilinFun m hm lam hlam Q Q))
      unfold dirHDOSBilinFun dirHDInfOSBilinFun Finsupp.sum
      refine tendsto_finsetSum _ fun l₁ _ => tendsto_finsetSum _ fun l₂ _ => Tendsto.const_mul _ ?_
      exact (dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) _ _).congr fun k =>
        dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((k : ℝ) + 1) (by positivity) _ _
    have hlimR : Tendsto (fun k : ℕ => Q.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
        c₁ * c₂ * dirHDListSchwinger m hm lam hlam ((k : ℝ) + 1) (by positivity) (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn))
        atTop (𝓝 (E Q)) := by
      dsimp only [E]; unfold Finsupp.sum
      refine tendsto_finsetSum _ fun l₁ _ => tendsto_finsetSum _ fun l₂ _ => Tendsto.const_mul _ ?_
      exact (dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) _ _).congr fun k =>
        dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((k : ℝ) + 1) (by positivity) _ _
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun k =>
      dirHDOSBilinFun_le_euclid m hm lam hlam ((k : ℝ) + 1) (by positivity) Q)
  have hE_shift : ∀ (s : ℝ) (hs : 0 ≤ s), E (posPolyTimeShift s hs P) = E P := fun s hs => by
    dsimp only [E]; unfold posPolyTimeShift; simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    dsimp only; rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    dsimp only; congr 1
    have heq : (l₁.map (PosTestFnR2.translateTime s hs)).map PosTestFnR2.fn ++
        (l₂.map (PosTestFnR2.translateTime s hs)).map PosTestFnR2.fn =
        (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn).map (TestFnR2.translate (s, 0)) := by
      rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]; rfl
    rw [heq, dirHDInfListSchwinger_map_translate hMB]
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s),
      (B (posPolyTimeShift s hs P) (posPolyTimeShift s hs P)) ^ 2 ≤
        B P P * B (posPolyTimeShift (2 * s) (by positivity) P) (posPolyTimeShift (2 * s) (by positivity) P) := fun s hs => by
    have heq : B (posPolyTimeShift s hs P) (posPolyTimeShift s hs P) =
        B P (posPolyTimeShift (2 * s) (by positivity) P) := by
      rw [dirHDInfOSBilinForm_timeShift_symm hMB hs P (posPolyTimeShift s hs P)]
      have h2 : posPolyTimeShift s hs (posPolyTimeShift s hs P) = posPolyTimeShift (2 * s) (by positivity) P := by
        simpa [two_mul] using (congrArg (fun L : PosPolyR2 →ₗ[ℝ] PosPolyR2 => L P) (posPolyTimeShift_add hs hs)).symm
      rw [h2]
    rw [heq]; exact bilinForm_cauchy_schwarz B hSymm hPos P _
  have hiter : ∀ n : ℕ, (B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P)) ^ (2 ^ n) ≤
      (B P P) ^ (2 ^ n - 1) * B (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)
        (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub_eq : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by have := Nat.one_le_pow n 2 (by norm_num); omega
      have hshift2 : posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) =
          posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) := by congr 1; ring
      have hsq := pow_le_pow_left₀ (pow_nonneg (hPos _) _) ih 2
      rw [← pow_mul, ← show 2 ^ (n + 1) = 2 ^ n * 2 by ring] at hsq
      refine hsq.trans ?_; rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
      calc (B P P) ^ (2 * (2 ^ n - 1)) * (B (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)
            (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)) ^ 2
          ≤ (B P P) ^ (2 * (2 ^ n - 1)) * (B P P * B (posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) P)
              (posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) P)) :=
            mul_le_mul_of_nonneg_left (hstep _ (by positivity)) (pow_nonneg (hPos _) _)
        _ = (B P P) ^ (2 * (2 ^ n - 1) + 1) * B (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P)
              (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P) := by
            rw [hshift2, pow_succ (B P P)]; ring
        _ = (B P P) ^ (2 ^ (n + 1) - 1) * B (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P)
              (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P) := by rw [hsub_eq]
  rcases eq_or_lt_of_le (hPos P) with h0 | hpos
  · have h1 := hstep t ht; rw [← h0, zero_mul] at h1
    linarith [sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))]
  · by_contra hgt; push Not at hgt
    let r : ℝ := B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P) / B P P
    have hr1 : 1 < r := (one_lt_div hpos).mpr hgt
    obtain ⟨n, hn⟩ := exists_nat_gt ((E P / B P P) / (r - 1))
    have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ (2 ^ n) := by
      have h1 : 1 + ((2 ^ n : ℕ) : ℝ) * (r - 1) ≤ (1 + (r - 1)) ^ (2 ^ n) := one_add_mul_le_pow (by linarith) (2 ^ n)
      have h2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [add_sub_cancel] at h1; nlinarith
    have hupper : r ^ (2 ^ n) ≤ E P / B P P := by
      dsimp only [r]; rw [div_pow, div_le_div_iff₀ (pow_pos hpos _) hpos]
      have hMn := (hle_E (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)).trans_eq (hE_shift _ (by positivity))
      have hpow_split : (B P P) ^ (2 ^ n) = (B P P) ^ (2 ^ n - 1) * B P P := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
      have hstep1 := (hiter n).trans (mul_le_mul_of_nonneg_left hMn (pow_nonneg hpos.le _))
      rw [hpow_split]; nlinarith [hstep1, hpos]
    linarith [(div_lt_iff₀ (by linarith : 0 < r - 1)).mp hn]

end

end SymmetryPhysics.QFT2D.Phi42D
