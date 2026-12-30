/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.MixedSpinorBHW

/-!
# Right-Statistics Word Reversal & Real Jost-Region Integral Representation

Provides the analytic and operator-algebraic bridge from `StandardWightmanField4D` + operator
locality to pointwise Weak Local Commutativity on real Jost configurations:

1. **Right-Statistics Locality & CPT Phase (`RightStatisticsLocality`, `cptPhaseScalar`,
   `cptRevSchwartz`, `diffMarginal_cptRevSchwartz`):**
   Unifies Bose commutation (`Even ρ.parity`) and Fermi anticommutation (`Odd ρ.parity`), establishes
   `cptPhaseScalar ρ ^ n = (-1)^(ρ.parity * (n * (n - 1) / 2))` whenever `Even ρ.parity ∨ Even n`,
   and proves `diffMarginal m (cptRevSchwartz (m + 1) Φ) = revSchwartz m (diffMarginal m Φ)`.
2. **Pairwise Spacelike Reversal (`evalPureStarWord_reverse_of_pairwise_spacelike`):**
   Reversing any pairwise spacelike-separated mixed Borchers word multiplies `evalPureStarWord` by
   `(-1)^(ρ.parity * (l.length * (l.length - 1) / 2))`.
3. **Integral Formula for `diffMarginal` & Real Jost-Region Representation (`diffMarginal_eq_integral`,
   `wightmanDist_eq_integral_wightmanExt_of_jost_support`):**
   Shows `diffMarginal m Φ ξ = ∫ u, Φ ((diffCoordEquiv m).symm (u, ξ))` and proves that for every
   compactly supported `Φ : SchwartzConfig (m + 1)` supported inside the open set of Jost
   configurations, `wightmanDist F b α Φ = ∫ x, Φ x * wightmanExt F b α (ofRealConfig (diff x))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Right-Statistics Operator Locality, CPT Phase & Reversal Maps -/

/-- Right-statistics all-pair operator locality for `F : StandardWightmanField4D ρ H`:
commutation (`[A, B] = 0`) for integer spin (`Even ρ.parity`) and anticommutation (`{A, B} = 0`)
for half-integer spin (`Odd ρ.parity`), for all pairs of fields and adjoints. -/
def RightStatisticsLocality {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  (Even ρ.parity → PureStarOpSpacelikeComm F.toPureWightmanField4D) ∧
  (Odd ρ.parity → PureStarOpSpacelikeAnticomm F.toPureWightmanField4D)

/-- Per-field CPT phase scalar: `1` for integer spin (`Even ρ.parity`), `I` for half-integer spin
(`Odd ρ.parity`). -/
def cptPhaseScalar {d : ℕ} (ρ : SpinorRep d) : ℂ :=
  if Even ρ.parity then 1 else I

lemma cptPhaseScalar_sq {d : ℕ} (ρ : SpinorRep d) :
    cptPhaseScalar ρ ^ 2 = (-1 : ℂ) ^ ρ.parity := by
  unfold cptPhaseScalar
  by_cases h : Even ρ.parity
  · rw [if_pos h, one_pow, h.neg_one_pow]
  · have hodd : Odd ρ.parity := Nat.not_even_iff_odd.mp h
    rw [if_neg h, Complex.I_sq, hodd.neg_one_pow]

lemma cptPhaseScalar_star {d : ℕ} (ρ : SpinorRep d) :
    star (cptPhaseScalar ρ) = (-1 : ℂ) ^ ρ.parity * cptPhaseScalar ρ := by
  unfold cptPhaseScalar
  by_cases h : Even ρ.parity
  · rw [if_pos h, h.neg_one_pow]; simp
  · have hodd : Odd ρ.parity := Nat.not_even_iff_odd.mp h
    rw [if_neg h, hodd.neg_one_pow]; simp

lemma cptPhaseScalar_mul_star {d : ℕ} (ρ : SpinorRep d) :
    star (cptPhaseScalar ρ) * cptPhaseScalar ρ = 1 := by
  unfold cptPhaseScalar
  split_ifs <;> simp

lemma cptPhaseScalar_pow_eq_jostSign_of_even_or_even {d : ℕ} (ρ : SpinorRep d) {n : ℕ}
    (h : Even ρ.parity ∨ Even n) :
    cptPhaseScalar ρ ^ n = (-1 : ℂ) ^ (ρ.parity * (n * (n - 1) / 2)) := by
  rcases h with hev | ⟨k, rfl⟩
  · unfold cptPhaseScalar; rw [if_pos hev, one_pow]
    exact (hev.mul_right _).neg_one_pow.symm
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, pow_mul, cptPhaseScalar_sq, ← pow_mul]
    by_cases hp : Even ρ.parity
    · rw [(hp.mul_right _).neg_one_pow, (hp.mul_right _).neg_one_pow]
    · have htri : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
        rw [mul_assoc, Nat.mul_div_right _ (by omega)]
      rw [htri]
      have hpar : Even (ρ.parity * (k * (2 * k - 1))) ↔ Even (ρ.parity * k) := by
        cases k with
        | zero => simp
        | succ k' =>
          have hodd2 : Odd (2 * (k' + 1) - 1) := ⟨k', by omega⟩
          have hnot : ¬ Even (2 * (k' + 1) - 1) := Nat.not_even_iff_odd.mpr hodd2
          simp [Nat.even_mul, hnot]
      by_cases he : Even (ρ.parity * k)
      · rw [he.neg_one_pow, (hpar.mpr he).neg_one_pow]
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow,
          (Nat.not_even_iff_odd.mp (mt hpar.mp he)).neg_one_pow]

/-- Coordinate negation-and-reversal `(cptRevConfigCLE n x) k = -x (Fin.rev k)`. -/
def cptRevConfigCLE (n : ℕ) : (Fin n → Momentum) ≃L[ℝ] (Fin n → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x k => -x (Fin.rev k)
      invFun := fun x k => -x (Fin.rev k)
      map_add' := fun x y => by funext k; dsimp only [Pi.add_apply]; abel
      map_smul' := fun r x => by funext k; simp
      left_inv := fun x => by funext k; simp
      right_inv := fun x => by funext k; simp }

/-- Pullback `(cptRevSchwartz n Φ) x = Φ (fun k => -x (Fin.rev k))` on `SchwartzConfig n`. -/
def cptRevSchwartz (n : ℕ) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  schwartzCompCLE (cptRevConfigCLE n)

lemma cptRevSchwartz_apply {n : ℕ} (Φ : SchwartzConfig n) (x : Fin n → Momentum) :
    cptRevSchwartz n Φ x = Φ (fun k => -x (Fin.rev k)) := rfl

lemma diffMarginal_cptRevSchwartz {m : ℕ} (Φ : SchwartzConfig (m + 1)) :
    diffMarginal m (cptRevSchwartz (m + 1) Φ) = revSchwartz m (diffMarginal m Φ) := by
  let L₁ : SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig m :=
    (diffMarginal m).comp (cptRevSchwartz (m + 1)).toContinuousLinearMap
  let L₂ : SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig m :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (revRealConfigCLE m)).comp (diffMarginal m)
  suffices h : ∀ (T : SchwartzConfig m →L[ℂ] ℂ), T (L₁ Φ) = T (L₂ Φ) by
    by_contra hne
    have hex : ∃ p, L₁ Φ p ≠ L₂ Φ p := by
      by_contra hall; push Not at hall; exact hne (by ext p; exact hall p)
    rcases hex with ⟨p, hp⟩
    let ev : SchwartzConfig m →L[ℂ] ℂ :=
      ⟨{ toFun := fun ψ => ψ p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
       continuous_of_schwartz_bound
         { toFun := fun ψ => ψ p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
         0 1 zero_le_one fun ψ => by
           have h0 := SchwartzMap.le_seminorm ℂ 0 0 ψ p
           simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
           change ‖ψ p‖ ≤ _
           linarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 0) ψ]⟩
    exact hp (h ev)
  intro T
  have heq : T.comp L₁ = T.comp L₂ := temperedDist_ext_prodSchwartz fun f => by
    change T (diffMarginal m (cptRevSchwartz (m + 1) (prodSchwartz f))) =
      T (revSchwartz m (diffMarginal m (prodSchwartz f)))
    have hprod : cptRevSchwartz (m + 1) (prodSchwartz f) =
        prodSchwartz (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))) := by
      ext x; rw [cptRevSchwartz_apply]
      change (∏ k : Fin (m + 1), f k (-x (Fin.rev k))) =
        ∏ k : Fin (m + 1), f (Fin.rev k) (-x k)
      simpa [Fin.rev_rev] using
        (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => f k (-x (Fin.rev k))).symm
    rw [hprod, diffMarginal_prodSchwartz_eq_diffConvSchwartz,
      diffMarginal_prodSchwartz_eq_diffConvSchwartz, diffConvSchwartz_neg_rev]
  exact congr_arg (fun U : SchwartzConfig (m + 1) →L[ℂ] ℂ => U Φ) heq

/-! ### Section 2: Pairwise Spacelike Reversal of Mixed Borchers Words -/

private def applyPureWord {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : List (Bool × Fin d × TestFn4D) → F.domain → F.domain
  | [], ψ => ψ
  | (b, α, f) :: l, ψ => pureFieldOrAdj F b α f (applyPureWord F l ψ)

private lemma applyPureWord_eval {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (l : List (Bool × Fin d × TestFn4D)) :
    applyPureWord F l ⟨F.Ω, F.Ω_mem_domain⟩ = evalPureStarWord F l := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨b, α, f⟩; simp only [applyPureWord, evalPureStarWord, ih]

private lemma pureFieldOrAdj_swap_of_rightStat {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hloc : RightStatisticsLocality F)
    (b₁ b₂ : Bool) (α β : Fin d) (f g : TestFn4D) (hsep : SpacelikeSeparated f g) (ψ : F.domain) :
    pureFieldOrAdj F.toPureWightmanField4D b₁ α f (pureFieldOrAdj F.toPureWightmanField4D b₂ β g ψ) =
      ((-1 : ℂ) ^ ρ.parity) •
        pureFieldOrAdj F.toPureWightmanField4D b₂ β g (pureFieldOrAdj F.toPureWightmanField4D b₁ α f ψ) := by
  by_cases hev : Even ρ.parity
  · rw [hev.neg_one_pow, one_smul]
    exact sub_eq_zero.mp (hloc.1 hev b₁ b₂ α β f g hsep ψ)
  · have hodd : Odd ρ.parity := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (hloc.2 hodd b₁ b₂ α β f g hsep ψ)

private lemma applyPureWord_cons_move_back {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hloc : RightStatisticsLocality F)
    (p : Bool × Fin d × TestFn4D) :
    ∀ (l : List (Bool × Fin d × TestFn4D)),
      (∀ q ∈ l, SpacelikeSeparated p.2.2 q.2.2) →
      ∀ ψ : F.domain,
        applyPureWord F.toPureWightmanField4D (p :: l) ψ =
          (((-1 : ℂ) ^ ρ.parity) ^ l.length) •
            applyPureWord F.toPureWightmanField4D (l ++ [p]) ψ
  | [], _, ψ => by simp [applyPureWord]
  | q :: l', hsep, ψ => by
    rcases p with ⟨b₁, α, f⟩; rcases q with ⟨b₂, β, g⟩
    have hsep_q : SpacelikeSeparated f g := hsep (b₂, β, g) (by simp)
    have hsep_l' : ∀ r ∈ l', SpacelikeSeparated f r.2.2 := fun r hr => hsep r (by simp [hr])
    simp only [applyPureWord, List.length_cons, List.cons_append]
    rw [pureFieldOrAdj_swap_of_rightStat F hloc b₁ b₂ α β f g hsep_q]
    have ih := applyPureWord_cons_move_back F hloc (b₁, α, f) l' hsep_l' ψ
    simp only [applyPureWord] at ih
    rw [ih, map_smul, smul_smul, pow_succ']

/-- **Reversal Law for Pairwise Spacelike-Separated Mixed Borchers Words:**
Under `RightStatisticsLocality F`, reversing a pairwise spacelike-separated word `l` multiplies
`evalPureStarWord F l` by `(-1)^(ρ.parity * (l.length * (l.length - 1) / 2))`. -/
theorem evalPureStarWord_reverse_of_pairwise_spacelike {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hloc : RightStatisticsLocality F)
    (l : List (Bool × Fin d × TestFn4D))
    (hl : l.Pairwise fun p q => SpacelikeSeparated p.2.2 q.2.2) :
    evalPureStarWord F.toPureWightmanField4D l =
      ((-1 : ℂ) ^ (ρ.parity * (l.length * (l.length - 1) / 2))) •
        evalPureStarWord F.toPureWightmanField4D l.reverse := by
  have hgen : ∀ (v : List (Bool × Fin d × TestFn4D)),
      v.Pairwise (fun p q => SpacelikeSeparated p.2.2 q.2.2) →
      ∀ ψ : F.domain,
        applyPureWord F.toPureWightmanField4D v ψ =
          ((-1 : ℂ) ^ (ρ.parity * (v.length * (v.length - 1) / 2))) •
            applyPureWord F.toPureWightmanField4D v.reverse ψ := by
    intro v hv
    induction v with
    | nil => intro ψ; simp [applyPureWord]
    | cons p v' ih =>
      intro ψ
      rw [List.pairwise_cons] at hv
      have hrev_sep : ∀ q ∈ v'.reverse, SpacelikeSeparated p.2.2 q.2.2 := fun q hq =>
        hv.1 q (List.mem_reverse.mp hq)
      have h1 : applyPureWord F.toPureWightmanField4D (p :: v') ψ =
          pureFieldOrAdj F.toPureWightmanField4D p.1 p.2.1 p.2.2
            (applyPureWord F.toPureWightmanField4D v' ψ) := rfl
      rw [h1, ih hv.2 ψ, map_smul]
      have h2 := applyPureWord_cons_move_back F hloc p v'.reverse hrev_sep ψ
      simp only [applyPureWord, List.length_reverse] at h2
      rw [h2, smul_smul, List.reverse_cons, List.length_cons, Nat.add_sub_cancel, ← pow_mul, ← pow_add]
      congr 2
      have htri : v'.length * (v'.length - 1) / 2 + v'.length = (v'.length + 1) * v'.length / 2 := by
        cases hvlen : v'.length with
        | zero => simp
        | succ k =>
          have hev : Even ((k + 1) * k) := Nat.even_mul_pred_self (k + 1)
          rcases hev with ⟨t, ht⟩
          have h1' : (k + 1) * k / 2 = t := by omega
          have h2' : (k + 1 + 1) * (k + 1) / 2 = t + (k + 1) := by
            have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            omega
          simp [h1', h2']
      rw [← mul_add, htri]
  simpa only [applyPureWord_eval] using hgen l hl ⟨F.Ω, F.Ω_mem_domain⟩

/-! ### Section 3: Integral Formula for `diffMarginal` & Real Jost-Region Representation -/

/-- Helper: if `φ` is continuous and vanishes outside a compact set `K ⊆ U` (`U` open), and `g` is
continuous on `U`, then `x ↦ φ x * g x` is integrable on `E` (for any finite-dimensional `E`). -/
lemma integrable_compactSupport_mul_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {φ g : E → ℂ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ_cont : Continuous φ) (hφ_zero : ∀ x, x ∉ K → φ x = 0) (hg_cont : ContinuousOn g U) :
    Integrable (fun x => φ x * g x) μ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ_cont.continuousOn.mul (hg_cont.mono hKU))
  have hcont_all : Continuous fun x => φ x * g x := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxU : x ∈ U
    · exact hφ_cont.continuousAt.mul (hg_cont.continuousAt (hU.mem_nhds hxU))
    · have hev : (fun y => φ y * g y) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hxU (hKU hxK))
          fun y hy => by dsimp only; rw [hφ_zero y hy, zero_mul]
      exact continuousAt_const.congr hev.symm
  exact ((integrableOn_const (hs := hK.measure_lt_top.ne) (C := max M 0)).integrable_indicator
    hK.measurableSet).mono' hcont_all.aestronglyMeasurable (ae_of_all _ fun x => by
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]; exact (hM x hxK).trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hxK, hφ_zero x hxK, zero_mul, norm_zero])

lemma diffMarginal_eq_integral {m : ℕ} (Φ : SchwartzConfig (m + 1)) (ξ : Fin m → Momentum) :
    diffMarginal m Φ ξ = ∫ u : Momentum, Φ ((diffCoordEquiv m).symm (u, ξ)) := by
  let Ψ : SchwartzMap (Momentum × (Fin m → Momentum)) ℂ :=
    schwartzCompCLE (diffCoordEquiv m).symm Φ
  let g : (Fin m → Momentum) → ℂ := fun ζ => ∫ u : Momentum, Ψ (u, ζ)
  have hdom_u : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Momentum) (ζ : Fin m → Momentum),
      ‖Ψ (u, ζ)‖ ≤ C * ((1 + ‖u‖) ^ 8)⁻¹ := by
    let B : ℝ := (2 : ℝ) ^ 8 * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ 8 0 Ψ)
    refine ⟨B, by positivity, fun u ζ => ?_⟩
    have hpos : 0 < (1 + ‖u‖) ^ 8 := pow_pos (by linarith [norm_nonneg u]) 8
    have hle_norm : ‖u‖ ≤ ‖(u, ζ)‖ := le_max_left ‖u‖ ‖ζ‖
    have h1 : (1 + ‖u‖) ^ 8 * ‖Ψ (u, ζ)‖ ≤ B := by
      have hpow : (1 + ‖u‖) ^ 8 ≤ (2 : ℝ) ^ 8 * (1 + ‖(u, ζ)‖ ^ 8) :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 8).trans
          (one_add_pow_le_two_pow ‖(u, ζ)‖ (norm_nonneg _) 8)
      calc (1 + ‖u‖) ^ 8 * ‖Ψ (u, ζ)‖
          ≤ (2 : ℝ) ^ 8 * (1 + ‖(u, ζ)‖ ^ 8) * ‖Ψ (u, ζ)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ 8 * (‖(u, ζ)‖ ^ 0 * ‖iteratedFDeriv ℝ 0 Ψ (u, ζ)‖ +
              ‖(u, ζ)‖ ^ 8 * ‖iteratedFDeriv ℝ 0 Ψ (u, ζ)‖) := by
            simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]; ring
        _ ≤ B := mul_le_mul_of_nonneg_left
            (add_le_add (SchwartzMap.le_seminorm ℂ 0 0 Ψ (u, ζ)) (SchwartzMap.le_seminorm ℂ 8 0 Ψ (u, ζ))) (by positivity)
    exact (le_mul_inv_iff₀ hpos).mpr (by linarith)
  rcases hdom_u with ⟨C_u, _, hC_u⟩
  have hint_w : Integrable (fun u : Momentum => ((1 + ‖u‖) ^ 8)⁻¹) volume := by
    have h1 := integrable_inv_poly_volume 1
    have hmp := volume_preserving_funUnique (Fin 1) Momentum
    exact (hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) Momentum).measurableEmbedding).mp
      (h1.congr (ae_of_all _ fun p => by simp))
  have hg_cont : Continuous g :=
    MeasureTheory.continuous_of_dominated (bound := fun u : Momentum => C_u * ((1 + ‖u‖) ^ 8)⁻¹)
      (fun ζ => (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun ζ => ae_of_all _ fun u => hC_u u ζ) (hint_w.const_mul C_u)
      (ae_of_all _ fun u => Ψ.continuous.comp (continuous_const.prodMk continuous_id))
  have hΨ_int : Integrable (fun p : Momentum × (Fin m → Momentum) => Ψ p) (volume.prod volume) := by
    have hmp := (measurePreserving_diffCoordEquiv m).symm (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv
    exact (hmp.integrable_comp_emb (diffCoordEquiv m).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
      (schwartz_config_integrable Φ)
  have hg_int : Integrable g volume := hΨ_int.integral_prod_right
  have hfourier_eq (p : Fin m → Momentum) :
      (∫ ζ : Fin m → Momentum, g ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) =
        nPointMinkFourierPos m (diffMarginal m Φ) p := by
    have hprod_int : Integrable (fun q : Momentum × (Fin m → Momentum) =>
        Ψ q * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (q.2 j) : ℂ))) (volume.prod volume) :=
      hΨ_int.norm.mono' (Ψ.continuous.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
        (ae_of_all _ fun q => by
          rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hstep1 : (∫ ζ : Fin m → Momentum, g ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) =
        ∫ q : Momentum × (Fin m → Momentum),
          Ψ q * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (q.2 j) : ℂ)) ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod_symm _ hprod_int]
      exact integral_congr_ae (ae_of_all _ fun ζ => (MeasureTheory.integral_mul_const _ _).symm)
    rw [hstep1]
    have hemb : MeasurableEmbedding (diffCoordEquiv m) :=
      (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← (measurePreserving_diffCoordEquiv m).integral_comp hemb]
    have hfn (x : Fin (m + 1) → Momentum) :
        Ψ (diffCoordEquiv m x) * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) ((diffCoordEquiv m x).2 j) : ℂ)) =
          Φ x * Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ)) := by
      have hψx : Ψ (diffCoordEquiv m x) = Φ x := by
        change Φ ((diffCoordEquiv m).symm (diffCoordEquiv m x)) = Φ x; simp
      have hsum := congrArg Complex.ofReal (sum_minkowskiBilin_diffMom p x)
      simp only [Complex.ofReal_sum] at hsum; rw [hψx, hsum]; rfl
    simp_rw [hfn]
    change nPointMinkFourierPos (m + 1) Φ (diffMom m p) = _
    rw [← nPointMinkFourierPosCLE_apply, ← nPointMinkFourierPosCLE_apply]
    change _ = nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  let D : (Fin m → Momentum) → ℂ := fun ζ => diffMarginal m Φ ζ - g ζ
  have hD_cont : Continuous D := (diffMarginal m Φ).continuous.sub hg_cont
  have hD_int : Integrable D volume := (schwartz_config_integrable (diffMarginal m Φ)).sub hg_int
  have hD_pair (φ : SchwartzConfig m) : ∫ ζ : Fin m → Momentum, φ ζ * D ζ = 0 := by
    let ψ : SchwartzConfig m := (nPointMinkFourierPosCLE m).symm φ
    have hφ_eq (ζ : Fin m → Momentum) :
        φ ζ = ∫ p : Fin m → Momentum, ψ p * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (ζ j) (p j) : ℂ)) := by
      have h := congr_fun (congr_arg DFunLike.coe (ContinuousLinearEquiv.apply_symm_apply (nPointMinkFourierPosCLE m) φ)) ζ
      rw [← h, nPointMinkFourierPosCLE_apply]; rfl
    have hswap_int : Integrable (fun q : (Fin m → Momentum) × (Fin m → Momentum) =>
        D q.1 * (ψ q.2 * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (q.2 j) (q.1 j) : ℂ)))) (volume.prod volume) :=
      (hD_int.norm.mul_prod (schwartz_config_integrable ψ).norm).mono'
        ((hD_cont.comp continuous_fst).aestronglyMeasurable.mul
          (((ψ.continuous.comp continuous_snd).mul (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun j _ => Complex.continuous_ofReal.comp
              (by unfold minkowskiBilin minkDot; fun_prop))))).aestronglyMeasurable))
        (ae_of_all _ fun q => by
          rw [norm_mul, norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have h1 : (∫ ζ : Fin m → Momentum, φ ζ * D ζ) =
        ∫ ζ : Fin m → Momentum, ∫ p : Fin m → Momentum,
          D ζ * (ψ p * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) := by
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      dsimp only
      rw [mul_comm, hφ_eq ζ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      congr 3; congr 1; exact Finset.sum_congr rfl fun j _ => by simp [minkowskiBilin, minkDot]; ring
    rw [h1, MeasureTheory.integral_integral_swap hswap_int]
    refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hfac : (fun ζ : Fin m → Momentum =>
        D ζ * (ψ p * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ)))) =
        fun ζ => ψ p * (diffMarginal m Φ ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ)) -
          g ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) := funext fun ζ => by
      dsimp only [D]; ring
    rw [hfac, integral_const_mul]
    have hi1 : Integrable (fun ζ : Fin m → Momentum =>
        diffMarginal m Φ ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) volume :=
      (schwartz_config_integrable (diffMarginal m Φ)).norm.mono'
        ((diffMarginal m Φ).continuous.aestronglyMeasurable.mul (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun j _ => Complex.continuous_ofReal.comp
            (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
        (ae_of_all _ fun ζ => by rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hi2 : Integrable (fun ζ : Fin m → Momentum =>
        g ζ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ζ j) : ℂ))) volume :=
      hg_int.norm.mono'
        (hg_cont.aestronglyMeasurable.mul (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun j _ => Complex.continuous_ofReal.comp
            (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
        (ae_of_all _ fun ζ => by rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [integral_sub hi1 hi2, hfourier_eq p]
    change ψ p * (nPointMinkFourierPos m (diffMarginal m Φ) p - nPointMinkFourierPos m (diffMarginal m Φ) p) = 0
    rw [sub_self, mul_zero]
  suffices hD0 : D ξ = 0 from sub_eq_zero.mp hD0
  by_contra hne
  set ε : ℝ := ‖D ξ‖ / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hD_near⟩ := Metric.continuousAt_iff.mp (hD_cont.continuousAt (x := ξ)) ε hε_pos
  let r : ℝ := δ / 2; have hr_pos : 0 < r := half_pos hδ_pos
  let bump : SchwartzConfig m := (unitBumpSchwartz m r hr_pos).compSubConstCLM ℂ ξ
  have hbump_apply (ζ : Fin m → Momentum) : bump ζ = unitBumpSchwartz m r hr_pos (ζ - ξ) := rfl
  have hint_bump : ∫ ζ : Fin m → Momentum, bump ζ = 1 := by
    simp_rw [hbump_apply]
    rw [MeasureTheory.integral_sub_right_eq_self (fun u => unitBumpSchwartz m r hr_pos u) ξ,
      integral_unitBumpSchwartz hr_pos]
  have hdiff_eq : -D ξ = ∫ ζ : Fin m → Momentum, bump ζ * (D ζ - D ξ) := by
    have hp1 : Integrable (fun ζ => bump ζ * D ζ) volume :=
      (hD_int.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 bump)).mono'
        (bump.continuous.mul hD_cont).aestronglyMeasurable
        (ae_of_all _ fun ζ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (by simpa using SchwartzMap.le_seminorm ℂ 0 0 bump ζ) (norm_nonneg _))
    have hsub := integral_sub hp1 ((schwartz_config_integrable bump).mul_const (D ξ))
    simp_rw [← mul_sub] at hsub
    rw [hsub, hD_pair bump, integral_mul_const, hint_bump, one_mul, zero_sub]
  have hnorm_le : ‖D ξ‖ ≤ ε := by
    rw [← norm_neg, hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hre_int : Integrable (fun ζ : Fin m → Momentum => (bump ζ).re * ε) volume :=
      (Complex.reCLM.integrable_comp (schwartz_config_integrable bump)).mul_const ε
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hre_int (ae_of_all _ fun ζ => ?_)).trans_eq ?_
    · dsimp only
      rw [norm_mul, hbump_apply, unitBumpSchwartz_norm_eq_re hr_pos]
      by_cases hζ : r ≤ ‖ζ - ξ‖
      · rw [unitBumpSchwartz_eq_zero_of_norm_ge hr_pos hζ]; simp
      · push Not at hζ
        have hnear : ‖D ζ - D ξ‖ < ε := by
          simpa [dist_eq_norm] using hD_near (by rw [dist_eq_norm]; exact hζ.trans (half_lt_self hδ_pos))
        exact mul_le_mul_of_nonneg_left hnear.le (unitBumpSchwartz_re_nonneg hr_pos _)
    · rw [integral_mul_const]
      have hre1 : ∫ ζ : Fin m → Momentum, (bump ζ).re = 1 := by
        have := congrArg Complex.re hint_bump
        rw [Complex.one_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (schwartz_config_integrable bump)] at this
        exact this
      rw [hre1, one_mul]
  have hpos : 0 < ‖D ξ‖ := norm_pos_iff.mpr hne
  dsimp only [ε] at hnorm_le; linarith

/-- **Real Jost-Region Integral Representation of `wightmanDist F b α`:**
For any compactly supported `Φ : SchwartzConfig (m + 1)` supported inside
`{ x | IsJostPoint m (fun j => x j.succ - x j.castSucc) }`,
`wightmanDist F b α Φ = ∫ x, Φ x * wightmanExt F b α (ofRealConfig (fun j => x j.succ - x j.castSucc))`. -/
theorem wightmanDist_eq_integral_wightmanExt_of_jost_support {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    {Φ : SchwartzConfig (m + 1)} (hΦ_comp : HasCompactSupport (Φ : (Fin (m + 1) → Momentum) → ℂ))
    (hΦ_jost : tsupport (Φ : (Fin (m + 1) → Momentum) → ℂ) ⊆
      { x : Fin (m + 1) → Momentum | IsJostPoint m (fun j : Fin m => x j.succ - x j.castSucc) }) :
    wightmanDist F b α Φ =
      ∫ x : Fin (m + 1) → Momentum,
        Φ x * wightmanExt F b α (ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc)) := by
  let K : Set (Fin (m + 1) → Momentum) := tsupport (Φ : (Fin (m + 1) → Momentum) → ℂ)
  let π₂ : (Fin (m + 1) → Momentum) → (Fin m → Momentum) := fun x j => x j.succ - x j.castSucc
  have hπ₂_cont : Continuous π₂ := continuous_snd.comp (diffCoordEquiv m).continuous
  let K_diff : Set (Fin m → Momentum) := π₂ '' K
  have hK_diff_comp : IsCompact K_diff := hΦ_comp.image hπ₂_cont
  have hsupp_sub : tsupport (diffMarginal m Φ : (Fin m → Momentum) → ℂ) ⊆ K_diff := by
    refine closure_minimal (fun ξ hξ => ?_) hK_diff_comp.isClosed
    by_contra hnot; refine hξ ?_; rw [diffMarginal_eq_integral]
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    have hmem : (diffCoordEquiv m).symm (u, ξ) ∉ K := fun huK => by
      refine hnot ⟨(diffCoordEquiv m).symm (u, ξ), huK, ?_⟩
      change (diffCoordEquiv m ((diffCoordEquiv m).symm (u, ξ))).2 = ξ
      rw [(diffCoordEquiv m).apply_symm_apply]
    by_contra hne; exact hmem (subset_closure hne)
  have hK_diff_ext : K_diff ⊆ { ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m } := by
    rintro _ ⟨x, hxK, rfl⟩; exact (mem_extendedTube_iff_isJostPoint _).mpr (hΦ_jost hxK)
  have hdm_comp : HasCompactSupport (diffMarginal m Φ : (Fin m → Momentum) → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact hK_diff_comp (subset_closure.trans hsupp_sub)
  obtain ⟨hdh, hft, _, _⟩ := wightmanExt_bhw_package F hρ b
  rw [wightmanDiffDist_marginal,
    temperedDist_eq_integral_of_compactSupport_extendedTube
      (wightmanDiffDist_fourierSupport F b α) (hdh α).continuousOn (hft α) hdm_comp
      (hsupp_sub.trans hK_diff_ext)]
  simp_rw [diffMarginal_eq_integral Φ]
  have hprod_int : Integrable (fun q : Momentum × (Fin m → Momentum) =>
      Φ ((diffCoordEquiv m).symm q) * wightmanExt F b α (ofRealConfig q.2)) (volume.prod volume) :=
    integrable_compactSupport_mul_continuousOn
      (hΦ_comp.image (diffCoordEquiv m).continuous)
      ((isOpen_extendedTube m).preimage ((continuous_ofRealConfig m).comp continuous_snd))
      (fun q ⟨x, hxK, hqx⟩ => by rw [← hqx]; exact (mem_extendedTube_iff_isJostPoint _).mpr (hΦ_jost hxK))
      (Φ.continuous.comp (diffCoordEquiv m).symm.continuous)
      (fun q hq => by by_contra hne; exact hq ⟨(diffCoordEquiv m).symm q, subset_closure hne, (diffCoordEquiv m).apply_symm_apply q⟩)
      ((hdh α).continuousOn.comp ((continuous_ofRealConfig m).comp continuous_snd).continuousOn fun _ h => h)
  have hemb : MeasurableEmbedding (diffCoordEquiv m) :=
    (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  calc (∫ ξ : Fin m → Momentum,
          (∫ u : Momentum, Φ ((diffCoordEquiv m).symm (u, ξ))) * wightmanExt F b α (ofRealConfig ξ))
      = ∫ ξ : Fin m → Momentum, ∫ u : Momentum,
          Φ ((diffCoordEquiv m).symm (u, ξ)) * wightmanExt F b α (ofRealConfig ξ) :=
        integral_congr_ae (ae_of_all _ fun ξ => (MeasureTheory.integral_mul_const _ _).symm)
    _ = ∫ q : Momentum × (Fin m → Momentum),
          Φ ((diffCoordEquiv m).symm q) * wightmanExt F b α (ofRealConfig q.2) ∂(volume.prod volume) :=
        (MeasureTheory.integral_prod_symm _ hprod_int).symm
    _ = ∫ x : Fin (m + 1) → Momentum,
          Φ x * wightmanExt F b α (ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc)) := by
        rw [← (measurePreserving_diffCoordEquiv m).integral_comp hemb]
        exact integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [(diffCoordEquiv m).symm_apply_apply]; rfl)

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
