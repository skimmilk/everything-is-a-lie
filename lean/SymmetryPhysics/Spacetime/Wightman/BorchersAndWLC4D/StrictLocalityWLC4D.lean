/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.MultiFieldBackground4D

/-!
# Word-Specific Jost WLC from Strict Pairwise Swap & Vacuum CPT Reversal

Establishes the single-word analytic continuation bridge used by both Jost's theorem under
`StrictRightStatisticsLocality` and the Borchers shared-CPT theorem for single-`ψ` insertions:

1. `wightmanExt_jost_wlc_of_word_swap`: if every distinct pair of slots `(i, j)` in a fixed mixed
   word `(b, α)` satisfies right-statistics commutation/anticommutation on `StrictSpacelikeSeparated`
   test functions, then `wightmanExt F b α` obeys pointwise Jost WLC at every real Jost point.
2. `weakLocalCommutativity_of_strictLocality`: `StrictRightStatisticsLocality F → WeakLocalCommutativity4D F`.
3. `wightmanVac_cpt_of_word_jost`: any fixed mixed word `(b, α)` obeying pointwise Jost WLC at all
   real Jost points satisfies the full distributional vacuum CPT reversal identity for all test
   functions `f : Fin (m + 1) → TestFn4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

private def applyWordAux {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : List (Bool × Fin d × TestFn4D) → F.domain → F.domain
  | [], ψ => ψ
  | (b, α, f) :: l, ψ => pureFieldOrAdj F b α f (applyWordAux F l ψ)

private lemma applyWordAux_eval {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (l : List (Bool × Fin d × TestFn4D)) :
    applyWordAux F l ⟨F.Ω, F.Ω_mem_domain⟩ = evalPureStarWord F l := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨b, α, f⟩; simp only [applyWordAux, evalPureStarWord, ih]

private lemma applyWordAux_reverse_of_pairwise_swap {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ (l : List (Bool × Fin d × TestFn4D)),
      l.Pairwise (fun p q => ∀ u : F.domain,
        pureFieldOrAdj F p.1 p.2.1 p.2.2 (pureFieldOrAdj F q.1 q.2.1 q.2.2 u) =
          ((-1 : ℂ) ^ ρ.parity) •
            pureFieldOrAdj F q.1 q.2.1 q.2.2 (pureFieldOrAdj F p.1 p.2.1 p.2.2 u)) →
      ∀ u : F.domain,
        applyWordAux F l u =
          ((-1 : ℂ) ^ (ρ.parity * (l.length * (l.length - 1) / 2))) •
            applyWordAux F l.reverse u
  | [], _, u => by simp [applyWordAux]
  | p :: l', hl, u => by
    rw [List.pairwise_cons] at hl
    have hmove : ∀ (v : List (Bool × Fin d × TestFn4D)),
        (∀ q ∈ v, ∀ w : F.domain,
          pureFieldOrAdj F p.1 p.2.1 p.2.2 (pureFieldOrAdj F q.1 q.2.1 q.2.2 w) =
            ((-1 : ℂ) ^ ρ.parity) •
              pureFieldOrAdj F q.1 q.2.1 q.2.2 (pureFieldOrAdj F p.1 p.2.1 p.2.2 w)) →
        ∀ w : F.domain,
          applyWordAux F (p :: v) w =
            (((-1 : ℂ) ^ ρ.parity) ^ v.length) • applyWordAux F (v ++ [p]) w := by
      intro v; induction v with
      | nil => intro _ w; simp [applyWordAux]
      | cons q v' ihv =>
        intro hq w
        simp only [applyWordAux, List.length_cons, List.cons_append]
        rw [hq q List.mem_cons_self]
        have ih' := ihv (fun r hr => hq r (List.mem_cons_of_mem _ hr)) w
        simp only [applyWordAux] at ih'
        rw [ih', map_smul, smul_smul, pow_succ']
    have h1 : applyWordAux F (p :: l') u = pureFieldOrAdj F p.1 p.2.1 p.2.2 (applyWordAux F l' u) := rfl
    rw [h1, applyWordAux_reverse_of_pairwise_swap F l' hl.2 u, map_smul]
    have h2 := hmove l'.reverse (fun q hq => hl.1 q (List.mem_reverse.mp hq)) u
    simp only [applyWordAux, List.length_reverse] at h2
    rw [h2, smul_smul, List.reverse_cons, List.length_cons, Nat.add_sub_cancel, ← pow_mul, ← pow_add]
    congr 2
    have htri : l'.length * (l'.length - 1) / 2 + l'.length = (l'.length + 1) * l'.length / 2 := by
      cases hvlen : l'.length with
      | zero => simp
      | succ k =>
        rcases Nat.even_mul_pred_self (k + 1) with ⟨t, ht⟩
        simp only [Nat.add_sub_cancel] at ht
        have h1' : (k + 1) * k / 2 = t := by omega
        have h2' : (k + 1 + 1) * (k + 1) / 2 = t + (k + 1) := by
          have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          omega
        simp [h1', h2']
    rw [← mul_add, htri]

private def centeredBump4DB (c : Momentum) {r : ℝ} (hr : 0 < r) : TestFn4D :=
  (schwartzCompCLE (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u : Momentum => fun _ : Fin 1 => u
      invFun := fun y : Fin 1 → Momentum => y 0
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by rw [Fin.eq_zero i] })
    (unitBumpSchwartz 1 r hr)).compSubConstCLM ℂ c

private lemma centeredBump4DB_zero (c : Momentum) {r : ℝ} (hr : 0 < r) {u : Momentum}
    (hu : r ≤ ‖u - c‖) : centeredBump4DB c hr u = 0 := by
  change unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u - c) = 0
  exact unitBumpSchwartz_eq_zero_of_norm_ge hr (by simpa [Pi.norm_def] using hu)

private lemma centeredBump4DB_tsupport (c : Momentum) {r : ℝ} (hr : 0 < r) :
    tsupport (centeredBump4DB c hr : Momentum → ℂ) ⊆ Metric.closedBall c r :=
  closure_minimal (fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
    exact hu (centeredBump4DB_zero c hr hgt.le)) isClosed_closedBall

private lemma centeredBump4DB_integral (c : Momentum) {r : ℝ} (hr : 0 < r) :
    ∫ u : Momentum, centeredBump4DB c hr u = 1 := by
  have hmp := (volume_preserving_funUnique (Fin 1) Momentum).symm (MeasurableEquiv.funUnique (Fin 1) Momentum)
  change ∫ u : Momentum, unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u - c) = 1
  rw [MeasureTheory.integral_sub_right_eq_self (fun u => unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u)) c]
  have h1 := hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Momentum).symm.measurableEmbedding
    (unitBumpSchwartz 1 r hr)
  rw [show (fun u : Momentum => unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u)) =
      fun u => unitBumpSchwartz 1 r hr ((MeasurableEquiv.funUnique (Fin 1) Momentum).symm u) from
      funext fun u => congrArg (unitBumpSchwartz 1 r hr) (funext fun i => by fin_cases i; rfl), h1]
  exact integral_unitBumpSchwartz hr

private lemma centeredBump4DB_real_nonneg (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    0 ≤ (centeredBump4DB c hr u).re ∧ centeredBump4DB c hr u = ((centeredBump4DB c hr u).re : ℂ) := by
  have hnn : 0 ≤ (centeredBump4DB c hr u).re := unitBumpSchwartz_re_nonneg hr _
  have hnorm : ‖centeredBump4DB c hr u‖ = (centeredBump4DB c hr u).re := unitBumpSchwartz_norm_eq_re hr _
  have him : (centeredBump4DB c hr u).im = 0 := by
    have hsq := Complex.normSq_apply (centeredBump4DB c hr u)
    rw [Complex.normSq_eq_norm_sq, hnorm] at hsq; nlinarith [sq_nonneg (centeredBump4DB c hr u).im]
  exact ⟨hnn, Complex.ext rfl (by simp [him])⟩

private lemma jost_diff_spacelike_b {m : ℕ} {ξ : Fin m → Momentum} (hξ : IsJostPoint m ξ)
    {x : Fin (m + 1) → Momentum} (hx : ∀ j : Fin m, x j.succ - x j.castSucc = ξ j)
    {i j : Fin (m + 1)} (hij : i ≠ j) : (x i - x j) ∈ SpacelikeSet := by
  have hlt_case (a b : Fin (m + 1)) (hab : a < b) : (x b - x a) ∈ SpacelikeSet := by
    have htel : x b - x a = ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < b.1 then ξ r else 0 := by
      have hrec : ∀ k (hk : k ≤ m), a.1 ≤ k →
          x ⟨k, Nat.lt_succ_of_le hk⟩ - x a = ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < k then ξ r else 0 := by
        intro k hk hak; induction k with
        | zero => rw [show a = ⟨0, Nat.zero_lt_succ m⟩ from Fin.ext (Nat.le_zero.mp hak)]; simp
        | succ k ih =>
          by_cases heq : a.1 = k + 1
          · rw [show a = ⟨k + 1, Nat.lt_succ_of_le hk⟩ from Fin.ext heq, sub_self]
            symm; exact Finset.sum_eq_zero fun r _ => if_neg (by dsimp; omega)
          · have hsplit (r : Fin m) :
                (if a.1 ≤ r.1 ∧ r.1 < k + 1 then ξ r else 0) =
                  (if a.1 ≤ r.1 ∧ r.1 < k then ξ r else 0) + if r = ⟨k, by omega⟩ then ξ r else 0 := by
              by_cases hr : r = ⟨k, by omega⟩
              · subst hr; simp [show a.1 ≤ k by omega]
              · rw [if_neg hr, add_zero]; have : r.1 ≠ k := fun h => hr (Fin.ext h)
                split_ifs <;> first | rfl | omega
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            rw [← ih (by omega) (by omega), ← hx ⟨k, by omega⟩]
            change x ⟨k + 1, by omega⟩ - x a = (x ⟨k, by omega⟩ - x a) + (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)
            abel
      exact hrec b.1 (by omega) (Fin.le_of_lt hab)
    let c : Fin m → ℝ := fun r => if a.1 ≤ r.1 ∧ r.1 < b.1 then 1 else 0
    have hsum : ∑ r : Fin m, c r • ξ r = x b - x a := by
      rw [htel]; exact Finset.sum_congr rfl fun r _ => by dsimp [c]; split_ifs <;> simp
    have hq := hξ c (fun r => by dsimp [c]; split_ifs <;> norm_num) ⟨⟨a.1, by omega⟩, by simp [c, Fin.lt_def.mp hab]⟩
    rw [hsum] at hq; change minkNormSq (x b - x a) < 0; rwa [minkNormSq_eq]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · change minkNormSq (x i - x j) < 0
    rw [show minkNormSq (x i - x j) = minkNormSq (x j - x i) by simp [minkNormSq_eq]; ring]
    exact hlt_case i j hlt
  · exact hlt_case j i hgt

/-- **Word-Specific Jost WLC from Strict Pairwise Swap:**
If every pair of distinct slots `(i, j)` in a fixed mixed word `(b, α)` satisfies right-statistics
commutation/anticommutation on `StrictSpacelikeSeparated` test functions, then `wightmanExt F b α`
satisfies pointwise Jost WLC at every real Jost point `ξ₀`. -/
theorem wightmanExt_jost_wlc_of_word_swap {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    (hswap : ∀ i j : Fin (m + 1), i ≠ j → ∀ (f g : TestFn4D), StrictSpacelikeSeparated f g →
      ∀ u : F.domain,
        pureFieldOrAdj F.toPureWightmanField4D (b i) (α i) f
          (pureFieldOrAdj F.toPureWightmanField4D (b j) (α j) g u) =
          ((-1 : ℂ) ^ ρ.parity) •
            pureFieldOrAdj F.toPureWightmanField4D (b j) (α j) g
              (pureFieldOrAdj F.toPureWightmanField4D (b i) (α i) f u))
    (ξ₀ : Fin m → Momentum) (hξ₀ : IsJostPoint m ξ₀) :
    wightmanExt F b α (ofRealConfig ξ₀) =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
          (ofRealConfig (-revRealConfig ξ₀)) := by
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let α_rev : Fin (m + 1) → Fin d := fun k => α (Fin.rev k)
  let x₀ : Fin (m + 1) → Momentum := (diffCoordEquiv m).symm (0, ξ₀)
  have hx₀_diff : (fun j : Fin m => x₀ j.succ - x₀ j.castSucc) = ξ₀ :=
    congr_arg Prod.snd ((diffCoordEquiv m).apply_symm_apply (0, ξ₀))
  let π₂ : (Fin (m + 1) → Momentum) → (Fin m → Momentum) := fun x j => x j.succ - x j.castSucc
  have hπ₂_cont : Continuous π₂ := continuous_snd.comp (diffCoordEquiv m).continuous
  let U_jost : Set (Fin (m + 1) → Momentum) :=
    π₂ ⁻¹' { ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m }
  have hU_jost_open : IsOpen U_jost := (isOpen_realPoints_extendedTube m).preimage hπ₂_cont
  have hx₀_jost : x₀ ∈ U_jost := by
    change ofRealConfig (π₂ x₀) ∈ Spacetime.WightmanTube.ExtendedTube m
    rw [show π₂ x₀ = ξ₀ from hx₀_diff]; exact (mem_extendedTube_iff_isJostPoint ξ₀).mpr hξ₀
  have hU_sep_open : IsOpen { x : Fin (m + 1) → Momentum | ∀ i j : Fin (m + 1), i ≠ j → (x i - x j) ∈ SpacelikeSet } := by
    have hsp_open : IsOpen SpacelikeSet := isOpen_lt (by unfold minkNormSq minkDot; fun_prop) continuous_const
    rw [show { x : Fin (m + 1) → Momentum | ∀ i j : Fin (m + 1), i ≠ j → (x i - x j) ∈ SpacelikeSet } =
      ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j), (fun x : Fin (m + 1) → Momentum => x i - x j) ⁻¹' SpacelikeSet by ext x; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      hsp_open.preimage ((continuous_apply i).sub (continuous_apply j))
  obtain ⟨R, hR_pos, hball_both⟩ := Metric.isOpen_iff.mp (hU_jost_open.inter hU_sep_open) x₀
    ⟨hx₀_jost, fun i j hij => jost_diff_spacelike_b hξ₀ (congr_fun hx₀_diff) hij⟩
  have hrev_diff (x : Fin (m + 1) → Momentum) : π₂ (fun k => x (Fin.rev k)) = -revRealConfig (π₂ x) := by
    funext j
    have h1 : (Fin.rev j.succ : Fin (m + 1)) = (Fin.rev j).castSucc := by ext; simp [Fin.rev]
    have h2 : (Fin.rev j.castSucc : Fin (m + 1)) = (Fin.rev j).succ := by ext; simp [Fin.rev]; omega
    change x (Fin.rev j.succ) - x (Fin.rev j.castSucc) = -(x (Fin.rev j).succ - x (Fin.rev j).castSucc)
    rw [h1, h2]; abel
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, _, _, _⟩ := wightmanExt_bhw_package F hρ b_rev
  let G1 : (Fin (m + 1) → Momentum) → ℂ := fun x => wightmanExt F b α (ofRealConfig (π₂ x))
  let G2 : (Fin (m + 1) → Momentum) → ℂ := fun x => wightmanExt F b_rev α_rev (ofRealConfig (-revRealConfig (π₂ x)))
  let G : (Fin (m + 1) → Momentum) → ℂ := fun x => G1 x - σ * G2 x
  have hG1_contOn : ContinuousOn G1 (Metric.ball x₀ R) :=
    (hdh1 α).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn fun x hx => (hball_both hx).1
  have hG2_contOn : ContinuousOn G2 (Metric.ball x₀ R) :=
    (hdh2 α_rev).continuousOn.comp
      ((continuous_ofRealConfig m).comp (((revRealConfigCLE m).continuous.comp hπ₂_cont).neg)).continuousOn
      fun x hx => by
        rw [ofRealConfig_neg]
        exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube
          ((mem_extendedTube_iff_isJostPoint _).mp (hball_both hx).1))
  have hG_contOn : ContinuousOn G (Metric.ball x₀ R) := hG1_contOn.sub (continuousOn_const.mul hG2_contOn)
  have hG_int_zero : ∀ r : ℝ, (hr : 0 < r) → r < R / 2 →
      ∫ x : Fin (m + 1) → Momentum, prodSchwartz (fun k => centeredBump4DB (x₀ k) hr) x * G x = 0 := by
    intro r hr hrR
    let bump1 (k : Fin (m + 1)) : TestFn4D := centeredBump4DB (x₀ k) hr
    have hsep_pair : ∀ i j : Fin (m + 1), i ≠ j → StrictSpacelikeSeparated (bump1 i) (bump1 j) := by
      intro i j hij u hu v hv
      have hu_le : ‖u - x₀ i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using centeredBump4DB_tsupport (x₀ i) hr hu
      have hv_le : ‖v - x₀ j‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using centeredBump4DB_tsupport (x₀ j) hr hv
      let y : Fin (m + 1) → Momentum := Function.update (Function.update x₀ i u) j v
      have hy_ball : y ∈ Metric.ball x₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR_pos]; intro k; change ‖y k - x₀ k‖ < R
        by_cases hkj : k = j
        · subst hkj; simp only [y, Function.update_self]; linarith
        · by_cases hki : k = i
          · subst hki; simp only [y, Function.update_of_ne hij, Function.update_self]; linarith
          · simp only [y, Function.update_of_ne hkj, Function.update_of_ne hki, sub_self, norm_zero]; exact hR_pos
      have hy_sep := (hball_both hy_ball).2 i j hij
      rwa [show y i = u by simp [y, Function.update_of_ne hij], show y j = v by simp [y]] at hy_sep
    have hword_rev : wightmanDist F b α (prodSchwartz bump1) =
        σ * wightmanDist F b_rev α_rev (prodSchwartz fun k => bump1 (Fin.rev k)) := by
      rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz]
      let l : List (Bool × Fin d × TestFn4D) := List.ofFn fun k : Fin (m + 1) => (b k, α k, bump1 k)
      have hl_pw : l.Pairwise (fun p q => ∀ u : F.domain,
          pureFieldOrAdj F.toPureWightmanField4D p.1 p.2.1 p.2.2 (pureFieldOrAdj F.toPureWightmanField4D q.1 q.2.1 q.2.2 u) =
            ((-1 : ℂ) ^ ρ.parity) •
              pureFieldOrAdj F.toPureWightmanField4D q.1 q.2.1 q.2.2 (pureFieldOrAdj F.toPureWightmanField4D p.1 p.2.1 p.2.2 u)) := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        simp only [l, List.length_ofFn] at hi hj; simp only [l, List.getElem_ofFn]
        have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ ⟨j, hj⟩ := Fin.ne_of_lt (show (⟨i, hi⟩ : Fin (m + 1)) < ⟨j, hj⟩ from hij)
        exact hswap ⟨i, hi⟩ ⟨j, hj⟩ hne (bump1 ⟨i, hi⟩) (bump1 ⟨j, hj⟩) (hsep_pair ⟨i, hi⟩ ⟨j, hj⟩ hne)
      have hl_rev : l.reverse = List.ofFn fun k : Fin (m + 1) => (b_rev k, α_rev k, bump1 (Fin.rev k)) := by
        refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
        rw [List.getElem_reverse]; simp only [l, List.length_ofFn, List.getElem_ofFn, b_rev, α_rev]
        rw [show (⟨m + 1 - 1 - i, by omega⟩ : Fin (m + 1)) = Fin.rev ⟨i, by simpa [l] using h1⟩ from by ext; simp [Fin.rev]]
      have hrev_vec := applyWordAux_reverse_of_pairwise_swap F.toPureWightmanField4D l hl_pw ⟨F.Ω, F.Ω_mem_domain⟩
      simp only [applyWordAux_eval] at hrev_vec
      rw [show l.length = m + 1 by simp [l], Nat.add_sub_cancel, hl_rev] at hrev_vec
      change ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D l : H)⟫_ℂ = _
      rw [hrev_vec, Submodule.coe_smul_of_tower, inner_smul_right]
    have htsupp1 : tsupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) ⊆ Metric.closedBall x₀ r :=
      closure_minimal (fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
        intro k; by_contra hgt; push Not at hgt
        exact hx (Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4DB_zero (x₀ k) hr hgt.le))) isClosed_closedBall
    have htsupp1_jost : tsupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) ⊆ { x | IsJostPoint m (π₂ x) } :=
      fun x hx => (mem_extendedTube_iff_isJostPoint _).mp (hball_both (Metric.closedBall_subset_ball (by linarith) (htsupp1 hx))).1
    have hcomp1 : HasCompactSupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) (subset_closure.trans htsupp1)
    let x₀_rev : Fin (m + 1) → Momentum := fun k => x₀ (Fin.rev k)
    have htsupp2 : tsupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) ⊆
        Metric.closedBall x₀_rev r :=
      closure_minimal (fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
        intro k; by_contra hgt; push Not at hgt
        exact hx (Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4DB_zero (x₀ (Fin.rev k)) hr hgt.le))) isClosed_closedBall
    have htsupp2_jost : tsupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) ⊆
        { x | IsJostPoint m (π₂ x) } := fun x hx => by
      have hxr : (fun k => x (Fin.rev k)) ∈ Metric.closedBall x₀ r := by
        have h := htsupp2 hx; rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le] at h ⊢
        intro k; simpa [x₀_rev, Fin.rev_rev] using h (Fin.rev k)
      have hj := (mem_extendedTube_iff_isJostPoint _).mp (hball_both (Metric.closedBall_subset_ball (by linarith) hxr)).1
      change IsJostPoint m (π₂ x)
      rw [show π₂ x = -revRealConfig (π₂ (fun k => x (Fin.rev k))) by simpa [Fin.rev_rev] using hrev_diff (fun k => x (Fin.rev k))]
      exact (mem_extendedTube_iff_isJostPoint _).mp
        (by rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hj))
    have hcomp2 : HasCompactSupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀_rev r) (subset_closure.trans htsupp2)
    rw [wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ b α hcomp1 htsupp1_jost,
      wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ b_rev α_rev hcomp2 htsupp2_jost] at hword_rev
    have hchg : (∫ x : Fin (m + 1) → Momentum, prodSchwartz (fun k => bump1 (Fin.rev k)) x *
          wightmanExt F b_rev α_rev (ofRealConfig (π₂ x))) =
        ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x * G2 x := by
      have hemb : MeasurableEmbedding (revRealConfig (m := m + 1)) :=
        (revRealConfigCLE (m + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      rw [← (measurePreserving_revRealConfig (m + 1)).integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hp : prodSchwartz (fun k => bump1 (Fin.rev k)) (revRealConfig x) = prodSchwartz bump1 x :=
        Equiv.prod_comp Fin.revPerm fun k => bump1 k (x k)
      dsimp only; rw [hp, show π₂ (revRealConfig x) = -revRealConfig (π₂ x) from hrev_diff x]
    rw [hchg, ← integral_const_mul] at hword_rev
    have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : prodSchwartz bump1 x = 0 := by
      by_contra hne; exact hx (htsupp1 (subset_closure hne))
    have hint1 : Integrable (fun x => prodSchwartz bump1 x * G1 x) volume :=
      integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith)) (prodSchwartz bump1).continuous hzero_out hG1_contOn
    have hint2 : Integrable (fun x => σ * (prodSchwartz bump1 x * G2 x)) volume :=
      (integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith)) (prodSchwartz bump1).continuous hzero_out hG2_contOn).const_mul σ
    rw [show (fun x : Fin (m + 1) → Momentum => prodSchwartz bump1 x * G x) =
      fun x => prodSchwartz bump1 x * G1 x - σ * (prodSchwartz bump1 x * G2 x) from funext fun x => by dsimp only [G]; ring,
      integral_sub hint1 hint2, hword_rev, sub_self]
  suffices hG0 : G x₀ = 0 by simpa only [G, G1, G2, show π₂ x₀ = ξ₀ from hx₀_diff] using sub_eq_zero.mp hG0
  by_contra hne
  set ε : ℝ := ‖G x₀‖ / 2; have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hG_near⟩ := Metric.continuousAt_iff.mp
    (hG_contOn.continuousAt (Metric.ball_mem_nhds x₀ hR_pos)) ε hε_pos
  let r : ℝ := min (R / 4) (δ / 2); have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  let bump1 (k : Fin (m + 1)) : TestFn4D := centeredBump4DB (x₀ k) hr_pos
  have hint_prod1 : ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x = 1 := by
    change ∫ x : Fin (m + 1) → Momentum, ∏ k : Fin (m + 1), bump1 k (x k) = 1
    rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun k _ => centeredBump4DB_integral (x₀ k) hr_pos
  have hbump_re (x : Fin (m + 1) → Momentum) :
      0 ≤ (prodSchwartz bump1 x).re ∧ ‖prodSchwartz bump1 x‖ = (prodSchwartz bump1 x).re := by
    have hprod_real : prodSchwartz bump1 x = ((∏ k : Fin (m + 1), (bump1 k (x k)).re : ℝ) : ℂ) := by
      change (∏ k : Fin (m + 1), bump1 k (x k)) = _
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ => (centeredBump4DB_real_nonneg (x₀ k) hr_pos (x k)).2
    have hnn : 0 ≤ ∏ k : Fin (m + 1), (bump1 k (x k)).re :=
      Finset.prod_nonneg fun k _ => (centeredBump4DB_real_nonneg (x₀ k) hr_pos (x k)).1
    rw [hprod_real, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hnn]; exact ⟨hnn, rfl⟩
  have hbump_supp (x : Fin (m + 1) → Momentum) (hx : r ≤ ‖x - x₀‖) : prodSchwartz bump1 x = 0 := by
    have hex : ∃ k : Fin (m + 1), r ≤ ‖x k - x₀ k‖ := by
      by_contra hall; push Not at hall
      exact (not_le_of_gt ((pi_norm_lt_iff hr_pos).mpr fun k => by simpa [Pi.sub_apply] using hall k)) hx
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4DB_zero (x₀ k) hr_pos hk)
  have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : prodSchwartz bump1 x = 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hbump_supp x hx.le
  have hint_prodG : Integrable (fun x : Fin (m + 1) → Momentum => prodSchwartz bump1 x * G x) volume :=
    integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)))
      (prodSchwartz bump1).continuous hzero_out hG_contOn
  have hdiff_eq : -G x₀ = ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x * (G x - G x₀) := by
    have hsub := integral_sub hint_prodG ((schwartz_config_integrable (prodSchwartz bump1)).mul_const (G x₀))
    simp_rw [← mul_sub] at hsub
    rw [hsub, hG_int_zero r hr_pos ((min_le_left _ _).trans_lt (by linarith)), integral_mul_const, hint_prod1, one_mul, zero_sub]
  have hnorm_le : ‖G x₀‖ ≤ ε := by
    rw [← norm_neg, hdiff_eq]; refine (norm_integral_le_integral_norm _).trans ?_
    have hre_int : Integrable (fun x : Fin (m + 1) → Momentum => (prodSchwartz bump1 x).re * ε) volume :=
      (Complex.reCLM.integrable_comp (schwartz_config_integrable (prodSchwartz bump1))).mul_const ε
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hre_int (ae_of_all _ fun x => ?_)).trans_eq ?_
    · dsimp only; rw [norm_mul, (hbump_re x).2]
      by_cases hx : r ≤ ‖x - x₀‖
      · rw [hbump_supp x hx]; simp
      · push Not at hx
        have hnear : ‖G x - G x₀‖ < ε := by
          simpa [dist_eq_norm] using hG_near (by rw [dist_eq_norm]; exact hx.trans ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
        exact mul_le_mul_of_nonneg_left hnear.le (hbump_re x).1
    · rw [integral_mul_const]
      have hre1 : ∫ x : Fin (m + 1) → Momentum, (prodSchwartz bump1 x).re = 1 := by
        have := congrArg Complex.re hint_prod1
        rw [Complex.one_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (schwartz_config_integrable (prodSchwartz bump1))] at this
        exact this
      rw [hre1, one_mul]
  have hpos : 0 < ‖G x₀‖ := norm_pos_iff.mpr hne
  dsimp only [ε] at hnorm_le; linarith

/-- Strict right-statistics locality (`StrictRightStatisticsLocality F`) implies `WeakLocalCommutativity4D F`. -/
theorem weakLocalCommutativity_of_strictLocality {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : StrictRightStatisticsLocality F) :
    WeakLocalCommutativity4D F :=
  fun b α ξ hξ => wightmanExt_jost_wlc_of_word_swap F hρ b α
    (fun i j _ f g hsep u => hloc (b i) (b j) (α i) (α j) f g hsep u) ξ hξ

/-- **Single-Word Vacuum CPT Reversal from Pointwise Jost WLC:**
If a fixed mixed word `(b, α)` obeys pointwise Jost WLC at all real Jost points, then its vacuum
expectation value satisfies the exact distributional CPT reversal identity for all test functions
`f : Fin (m + 1) → TestFn4D`. -/
theorem wightmanVac_cpt_of_word_jost {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    (hwlc : ∀ ξ : Fin m → Momentum, IsJostPoint m ξ →
      wightmanExt F b α (ofRealConfig ξ) =
        ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
          wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
            (ofRealConfig (-revRealConfig ξ)))
    (f : Fin (m + 1) → TestFn4D) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
              (List.ofFn fun k => (b (Fin.rev k), β k,
                SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
                  (f (Fin.rev k)))) : H)⟫_ℂ := by
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  obtain ⟨hdh1, hft1, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, hft2, _, hpt2⟩ := wightmanExt_bhw_package F hρ b_rev
  have hext : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
      wightmanExt F b α z =
        σ * ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanExt F b_rev β (revConfig z) := by
    have hdiff_rhs : DifferentiableOn ℂ (fun w : Fin m → (Fin 4 → ℂ) =>
        σ * ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanExt F b_rev β (revConfig w)) (Spacetime.WightmanTube.ExtendedTube m) :=
      (DifferentiableOn.fun_sum fun β _ =>
        ((hdh2 β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
          revConfig_mem_extendedTube hw).const_mul _).const_mul σ
    refine extendedTube_eqOn_of_jost (hdh1 α) hdiff_rhs fun ξ hξ => ?_
    rw [hwlc ξ hξ, ofRealConfig_neg,
      hpt2 (ofRealConfig (revRealConfig ξ)) (revRealConfig_mem_extendedTube hξ) (fun k => α (Fin.rev k))]
    rfl
  have hdiff_cpt (φ_s : SchwartzConfig m) :
      wightmanDiffDist F b α φ_s =
        cptPhaseScalar ρ ^ (m + 1) *
          ∑ β : Fin (m + 1) → Fin d,
            (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
              wightmanDiffDist F b_rev β (revSchwartz m φ_s) := by
    by_cases hcase : Even ρ.parity ∨ Even (m + 1)
    · rw [cptPhaseScalar_pow_eq_jostSign_of_even_or_even ρ hcase, Nat.add_sub_cancel]
      have hsch1 : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
          φ_s x * wightmanExt F b α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
          (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b α φ_s)) :=
        (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b α) φ_s).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
            integral_congr_ae (ae_of_all _ fun x => by
              dsimp only; rw [hft1 α _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
      have hsch2 (β : Fin (m + 1) → Fin d) : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
          revSchwartz m φ_s x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
          (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b_rev β (revSchwartz m φ_s))) :=
        (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b_rev β) (revSchwartz m φ_s)).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
            integral_congr_ae (ae_of_all _ fun x => by
              dsimp only; rw [hft2 β _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
      have hhemb : MeasurableEmbedding (revRealConfig (m := m)) :=
        (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      refine tendsto_nhds_unique hsch1
        (((tendsto_finsetSum Finset.univ fun β _ => (hsch2 β).const_mul _).const_mul σ).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_))
      have hint_b (β : Fin (m + 1) → Fin d) :
          Integrable (fun x : Fin m → Momentum =>
            revSchwartz m φ_s x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m))) volume := by
        obtain ⟨C, P, Q, hC, hbd⟩ := tubeLaplace_poly_growth (wightmanDiffDist_fourierSupport F b_rev β)
        let K_ε : ℝ := C * (1 + (min 1 ε)⁻¹) ^ Q * (2 : ℝ) ^ P * (1 + ε) ^ P
        have hcont : Continuous fun x : Fin m → Momentum =>
            wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) :=
          (hdh2 β).continuousOn.comp_continuous ((continuous_ofRealConfig m).add continuous_const) fun x =>
            Spacetime.WightmanTube.forwardTube_subset_extendedTube m
              (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
        have hdom : Integrable (fun x : Fin m → Momentum =>
            K_ε * (‖revSchwartz m φ_s x‖ + ‖x‖ ^ P * ‖revSchwartz m φ_s x‖)) volume :=
          ((schwartz_config_integrable (revSchwartz m φ_s)).norm.add
            (schwartz_config_integrable_pow_mul (revSchwartz m φ_s) P)).const_mul K_ε
        refine hdom.mono' ((revSchwartz m φ_s).continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        set z_x := ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)
        have hz_x := ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε
        have hnorm_z : ‖z_x‖ ≤ ‖x‖ + ε := (norm_add_le _ _).trans (add_le_add
          ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k => (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
            simpa [ofRealConfig, ofRealVec] using (norm_le_pi_norm (x k) μ).trans (norm_le_pi_norm x k))
          ((pi_norm_le_iff_of_nonneg hε.le).mpr fun k => (pi_norm_le_iff_of_nonneg hε.le).mpr fun μ => by
            fin_cases μ <;> simp [ofRealConfig, ofRealVec, timeUnitConfig, abs_of_pos hε, hε.le]))
        have hmarg : (configConeMargin z_x)⁻¹ ≤ (min 1 ε)⁻¹ := inv_anti₀ (lt_min zero_lt_one hε) (by
          unfold configConeMargin; by_cases hm0 : m = 0
          · simp [hm0]
          · simp only [dif_neg hm0]; refine Finset.le_inf' _ _ fun k _ => ?_
            rw [show imVec (z_x k) = ![ε, 0, 0, 0] by ext μ; fin_cases μ <;> simp [z_x, imVec, ofRealConfig, ofRealVec, timeUnitConfig]]
            simp [coneMargin])
        have h1' : (1 + ‖z_x‖) ^ P ≤ (1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
          have hle : 1 + ‖z_x‖ ≤ (1 + ε) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
          calc (1 + ‖z_x‖) ^ P ≤ ((1 + ε) * (1 + ‖x‖)) ^ P := pow_le_pow_left₀ (by positivity) hle P
            _ = (1 + ε) ^ P * (1 + ‖x‖) ^ P := mul_pow _ _ P
            _ ≤ (1 + ε) ^ P * ((2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) :=
                mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow ‖x‖ (norm_nonneg x) P) (by positivity)
            _ = _ := by ring
        have hW_bd : ‖wightmanExt F b_rev β z_x‖ ≤ K_ε * (1 + ‖x‖ ^ P) := by
          rw [hft2 β z_x hz_x]
          have hmarg_nn : 0 ≤ 1 + (configConeMargin z_x)⁻¹ := by linarith [inv_pos.mpr (configConeMargin_pos hz_x)]
          calc ‖tubeLaplace m (wightmanDiffDist F b_rev β) z_x‖
              ≤ C * (1 + ‖z_x‖) ^ P * (1 + (configConeMargin z_x)⁻¹) ^ Q := hbd z_x hz_x
            _ ≤ C * ((1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) * (1 + (min 1 ε)⁻¹) ^ Q :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1' hC) (pow_le_pow_left₀ hmarg_nn (by linarith) Q)
                  (pow_nonneg hmarg_nn Q) (mul_nonneg hC (by positivity))
            _ = K_ε * (1 + ‖x‖ ^ P) := by dsimp only [K_ε]; ring
        calc ‖revSchwartz m φ_s x‖ * ‖wightmanExt F b_rev β z_x‖
            ≤ ‖revSchwartz m φ_s x‖ * (K_ε * (1 + ‖x‖ ^ P)) := mul_le_mul_of_nonneg_left hW_bd (norm_nonneg _)
          _ = K_ε * (‖revSchwartz m φ_s x‖ + ‖x‖ ^ P * ‖revSchwartz m φ_s x‖) := by ring
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun β _ => (hint_b β).const_mul _, ← integral_const_mul,
        ← (measurePreserving_revRealConfig m).integral_comp hhemb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [revSchwartz_apply]
      have hrev_x : revRealConfig (revRealConfig x) = x := by funext k; simp [revRealConfig]
      have hz_mem := Spacetime.WightmanTube.forwardTube_subset_extendedTube m
        (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
      have hz_rev : revConfig (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) =
          ofRealConfig (revRealConfig x) + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m) := by
        funext k; simp [revConfig, ofRealConfig, revRealConfig, timeUnitConfig]
      rw [hrev_x, hext _ hz_mem, hz_rev, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcase
      rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 b α φ_s]
      simp_rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 _ _ (revSchwartz m φ_s)]; simp
  have hprod : cptRevSchwartz (m + 1) (prodSchwartz f) =
      prodSchwartz (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))) := by
    ext x; rw [cptRevSchwartz_apply]
    change (∏ k : Fin (m + 1), f k (-x (Fin.rev k))) = ∏ k : Fin (m + 1), f (Fin.rev k) (-x k)
    simpa [Fin.rev_rev] using (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => f k (-x (Fin.rev k))).symm
  have hm_eq := hdiff_cpt (diffMarginal m (prodSchwartz f))
  simp_rw [← diffMarginal_cptRevSchwartz, ← wightmanDiffDist_marginal, hprod, wightmanDist_prodSchwartz] at hm_eq
  exact hm_eq

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
