/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.JostSchroerCommutator

/-!
# 4D Jost–Schroer Theorem: `c`-Number Commutator on `F.domain` and All-`n` Free-Field Characterization

Completes the 4D Jost–Schroer free-field characterization (`m > 0`) for any local Hermitian scalar
`StandardWightmanField4D scalarSpinorRep H` with unique translation-invariant vacuum whose 2-point
Wightman distribution coincides with that of the 4D free massive Klein–Gordon field:

1. **Operator `c`-Number Commutator on `F.domain` (`jost_schroer_commutator_domain`):**
   Upgrades `jost_schroer_commutator_vacuum_compact` to `[φ(f), φ(g)] = (W₂(f, g) - W₂(g, f)) • id`
   on all of `F.domain` for compactly supported `f, g` via Reeh–Schlieder cyclicity
   (`standardWightman_reeh_schlieder_star_cyclicity`), and extends to all `f, g : TestFn4D` via
   `dense_hasCompactSupport_testFn4D`.
2. **Exact All-`n` Wick Recursion & Full Free-Field Equivalence (`jost_schroer_wick_recursion`,
   `jost_schroer_all_n_wightmanDist_eq`, `jost_schroer_master_4d`):**
   Proves the exact Wick contraction recursion for every `n`-point vacuum expectation value and
   deduces equality of the full Minkowski Wightman distributions
   `wightmanDist F (fun _ : Fin n => false) (fun _ => 0) =`
   `  wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)`
   for EVERY `n : ℕ` (including `n ≥ 5`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: `c`-Number Commutator on All of `F.domain` via Reeh–Schlieder -/

private lemma jost_schroer_commutator_domain_compact {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F)
    {f g : TestFn4D} (hf_c : HasCompactSupport (⇑f)) (hg_c : HasCompactSupport (⇑g))
    (u : F.domain) :
    F.field 0 f (F.field 0 g u) - F.field 0 g (F.field 0 f u) = freeScalarCommConst hm f g • u := by
  let C : F.domain →ₗ[ℂ] F.domain :=
    (F.field 0 f).comp (F.field 0 g) - (F.field 0 g).comp (F.field 0 f) -
      freeScalarCommConst hm f g • LinearMap.id
  let Cadj : F.domain →ₗ[ℂ] F.domain :=
    (F.field 0 (conjTestFn g)).comp (F.field 0 (conjTestFn f)) -
      (F.field 0 (conjTestFn f)).comp (F.field 0 (conjTestFn g)) -
      star (freeScalarCommConst hm f g) • LinearMap.id
  have hC_adj (x y : F.domain) : ⟪(C x : H), (y : H)⟫_ℂ = ⟪(x : H), (Cadj y : H)⟫_ℂ := by
    have hadj (h : TestFn4D) (a b : F.domain) :
        ⟪(F.field 0 h a : H), (b : H)⟫_ℂ = ⟪(a : H), (F.field 0 (conjTestFn h) b : H)⟫_ℂ := by
      rw [F.field_adj_inner 0 h a b, hHerm]
    change ⟪(F.field 0 f (F.field 0 g x) : H) - (F.field 0 g (F.field 0 f x) : H) -
        freeScalarCommConst hm f g • (x : H), (y : H)⟫_ℂ =
      ⟪(x : H), (F.field 0 (conjTestFn g) (F.field 0 (conjTestFn f) y) : H) -
        (F.field 0 (conjTestFn f) (F.field 0 (conjTestFn g) y) : H) -
        star (freeScalarCommConst hm f g) • (y : H)⟫_ℂ
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right,
      inner_smul_right, hadj f, hadj g, hadj g, hadj f]
    simp
  obtain ⟨Rf, hRf⟩ := hf_c.isCompact.isBounded.subset_closedBall (0 : Momentum)
  obtain ⟨Rg, hRg⟩ := hg_c.isCompact.isBounded.subset_closedBall (0 : Momentum)
  let R : ℝ := max (max Rf Rg) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let 𝒪' : Set Momentum := Metric.ball (![0, 2 * R + 3, 0, 0] : Momentum) 1
  have hdense := standardWightman_reeh_schlieder_star_cyclicity F Metric.isOpen_ball
    ⟨![0, 2 * R + 3, 0, 0], Metric.mem_ball_self one_pos⟩
  have hsp_of (h_fn : TestFn4D) (hh : Function.support (⇑h_fn) ⊆ Metric.closedBall 0 R)
      (k_fn : TestFn4D) (hk : Function.support (⇑k_fn) ⊆ 𝒪') : SpacelikeSeparated h_fn k_fn :=
    fun x y hx hy => spacelike_closedBall_unitBall hR_nn x (hh hx) y (hk hy)
  have hf_b : Function.support (⇑f) ⊆ Metric.closedBall 0 R :=
    subset_closure.trans (hRf.trans (Metric.closedBall_subset_closedBall ((le_max_left Rf Rg).trans (le_max_left _ 0))))
  have hg_b : Function.support (⇑g) ⊆ Metric.closedBall 0 R :=
    subset_closure.trans (hRg.trans (Metric.closedBall_subset_closedBall ((le_max_right Rf Rg).trans (le_max_left _ 0))))
  have hcf_b : Function.support (⇑(conjTestFn f)) ⊆ Metric.closedBall 0 R :=
    fun x hx => hf_b (by simpa [conjTestFn_apply] using hx)
  have hcg_b : Function.support (⇑(conjTestFn g)) ⊆ Metric.closedBall 0 R :=
    fun x hx => hg_b (by simpa [conjTestFn_apply] using hx)
  have hcomm_op (f₁ g₁ : TestFn4D) (hf₁ : Function.support (⇑f₁) ⊆ Metric.closedBall 0 R)
      (hg₁ : Function.support (⇑g₁) ⊆ Metric.closedBall 0 R) (c : ℂ)
      (b : Bool) (k_fn : TestFn4D) (hk : Function.support (⇑k_fn) ⊆ 𝒪') (x : F.domain) :
      (((F.field 0 f₁).comp (F.field 0 g₁) - (F.field 0 g₁).comp (F.field 0 f₁) -
          c • LinearMap.id : F.domain →ₗ[ℂ] F.domain)
        (pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn x)) =
      pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn
        (((F.field 0 f₁).comp (F.field 0 g₁) - (F.field 0 g₁).comp (F.field 0 f₁) -
            c • LinearMap.id : F.domain →ₗ[ℂ] F.domain) x) := by
    have h1 (y : F.domain) : F.field 0 f₁ (pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn y) =
        pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn (F.field 0 f₁ y) :=
      sub_eq_zero.mp (hloc false b 0 0 f₁ k_fn (hsp_of f₁ hf₁ k_fn hk) y)
    have h2 (y : F.domain) : F.field 0 g₁ (pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn y) =
        pureFieldOrAdj F.toPureWightmanField4D b 0 k_fn (F.field 0 g₁ y) :=
      sub_eq_zero.mp (hloc false b 0 0 g₁ k_fn (hsp_of g₁ hg₁ k_fn hk) y)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, h1, h2]
  have hC_vac : C ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := Subtype.ext (sub_eq_zero.mpr
    (jost_schroer_commutator_vacuum_compact hm hHerm hloc hW2 huniq hf_c hg_c))
  have hC_word : ∀ w : List (Bool × Fin 1 × TestFn4D), (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') →
      C (evalPureStarWord F.toPureWightmanField4D w) = 0 := by
    intro w hw; induction w with
    | nil => exact hC_vac
    | cons p ps ih =>
      rcases p with ⟨b, α, k_fn⟩; rw [Fin.eq_zero α]; simp only [evalPureStarWord]
      rw [hcomm_op f g hf_b hg_b _ b k_fn (hw _ List.mem_cons_self),
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), map_zero]
  have hCadj_vac : Cadj ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
    apply Subtype.ext; refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [← inner_conj_symm, ← hC_adj (evalPureStarWord F.toPureWightmanField4D w) ⟨F.Ω, F.Ω_mem_domain⟩,
      hC_word w hw, ZeroMemClass.coe_zero, inner_zero_left, map_zero]
  have hCadj_word : ∀ w : List (Bool × Fin 1 × TestFn4D), (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') →
      Cadj (evalPureStarWord F.toPureWightmanField4D w) = 0 := by
    intro w hw; induction w with
    | nil => exact hCadj_vac
    | cons p ps ih =>
      rcases p with ⟨b, α, k_fn⟩; rw [Fin.eq_zero α]; simp only [evalPureStarWord]
      rw [hcomm_op (conjTestFn g) (conjTestFn f) hcg_b hcf_b _ b k_fn (hw _ List.mem_cons_self),
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), map_zero]
  have hCu : C u = 0 := by
    apply Subtype.ext; refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hC_adj u (evalPureStarWord F.toPureWightmanField4D w),
      hCadj_word w hw, ZeroMemClass.coe_zero, inner_zero_right]
  exact sub_eq_zero.mp hCu

/-- **Jost–Schroer `c`-Number Commutator on All of `F.domain` (All `f, g : TestFn4D`):**
For any local Hermitian scalar `StandardWightmanField4D` with unique translation-invariant vacuum
and 2-point distribution equal to the 4D free massive Klein–Gordon 2-point distribution (`m > 0`),
`[φ(f), φ(g)] u = (W₂(f, g) - W₂(g, f)) • u` for all `f, g : TestFn4D` and all `u : F.domain`. -/
theorem jost_schroer_commutator_domain {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) (f g : TestFn4D) (u : F.domain) :
    F.field 0 f (F.field 0 g u) - F.field 0 g (F.field 0 f u) = freeScalarCommConst hm f g • u := by
  have hstep1 : ∀ f₁ g₁ : TestFn4D, HasCompactSupport (⇑g₁) →
      F.field 0 f₁ (F.field 0 g₁ u) - F.field 0 g₁ (F.field 0 f₁ u) = freeScalarCommConst hm f₁ g₁ • u := by
    intro f₁ g₁ hg₁; apply Subtype.ext
    refine sub_eq_zero.mp (eq_zero_of_inner_domain_eq_zero F fun χ => ?_)
    rw [inner_sub_right, sub_eq_zero]
    have hc_l : Continuous fun h : TestFn4D =>
        ⟪(χ : H), (F.field 0 h (F.field 0 g₁ u) - F.field 0 g₁ (F.field 0 h u) : H)⟫_ℂ := by
      have heq : (fun h : TestFn4D =>
          ⟪(χ : H), (F.field 0 h (F.field 0 g₁ u) - F.field 0 g₁ (F.field 0 h u) : H)⟫_ℂ) =
          fun h => ⟪(χ : H), (F.field 0 h (F.field 0 g₁ u) : H)⟫_ℂ -
            ⟪(F.fieldAdj 0 (conjTestFn g₁) χ : H), (F.field 0 h u : H)⟫_ℂ := funext fun h => by
        rw [inner_sub_right, ← inner_conj_symm (χ : H) (F.field 0 g₁ _ : H),
          F.field_adj_inner 0 g₁, inner_conj_symm]
      rw [heq]; exact (F.field_weak_continuous 0 χ _).sub (F.field_weak_continuous 0 _ u)
    have hc_r : Continuous fun h : TestFn4D => ⟪(χ : H), freeScalarCommConst hm h g₁ • (u : H)⟫_ℂ := by
      have heq : (fun h : TestFn4D => ⟪(χ : H), freeScalarCommConst hm h g₁ • (u : H)⟫_ℂ) =
          fun h => (⟪F.Ω, (F.field 0 h (F.field 0 g₁ ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ -
            ⟪(F.fieldAdj 0 (conjTestFn g₁) ⟨F.Ω, F.Ω_mem_domain⟩ : H),
              (F.field 0 h ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ) * ⟪(χ : H), (u : H)⟫_ℂ := funext fun h => by
        rw [inner_smul_right]; congr 1; unfold freeScalarCommConst
        rw [← jost_schroer_twoPoint_eq hm hW2 h g₁, ← jost_schroer_twoPoint_eq hm hW2 g₁ h,
          ← inner_conj_symm F.Ω (F.field 0 g₁ _ : H)]
        have hadj := F.field_adj_inner 0 g₁ (F.field 0 h ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩
        rw [hadj, inner_conj_symm]
      rw [heq]
      exact ((F.field_weak_continuous 0 ⟨F.Ω, F.Ω_mem_domain⟩ _).sub
        (F.field_weak_continuous 0 _ ⟨F.Ω, F.Ω_mem_domain⟩)).mul continuous_const
    exact congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hc_l hc_r fun h hh => by
      have := jost_schroer_commutator_domain_compact hm hHerm hloc hW2 huniq hh hg₁ u
      simpa using congr_arg (fun z : F.domain => ⟪(χ : H), (z : H)⟫_ℂ) this) f₁
  apply Subtype.ext; refine sub_eq_zero.mp (eq_zero_of_inner_domain_eq_zero F fun χ => ?_)
  rw [inner_sub_right, sub_eq_zero]
  have hc_l : Continuous fun h : TestFn4D =>
      ⟪(χ : H), (F.field 0 f (F.field 0 h u) - F.field 0 h (F.field 0 f u) : H)⟫_ℂ := by
    have heq : (fun h : TestFn4D =>
        ⟪(χ : H), (F.field 0 f (F.field 0 h u) - F.field 0 h (F.field 0 f u) : H)⟫_ℂ) =
        fun h => ⟪(F.fieldAdj 0 (conjTestFn f) χ : H), (F.field 0 h u : H)⟫_ℂ -
          ⟪(χ : H), (F.field 0 h (F.field 0 f u) : H)⟫_ℂ := funext fun h => by
      rw [inner_sub_right, ← inner_conj_symm (χ : H) (F.field 0 f _ : H),
        F.field_adj_inner 0 f, inner_conj_symm]
    rw [heq]; exact (F.field_weak_continuous 0 _ u).sub (F.field_weak_continuous 0 χ _)
  have hc_r : Continuous fun h : TestFn4D => ⟪(χ : H), freeScalarCommConst hm f h • (u : H)⟫_ℂ := by
    have heq : (fun h : TestFn4D => ⟪(χ : H), freeScalarCommConst hm f h • (u : H)⟫_ℂ) =
        fun h => (⟪(F.fieldAdj 0 (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ : H),
            (F.field 0 h ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ -
          ⟪F.Ω, (F.field 0 h (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ) * ⟪(χ : H), (u : H)⟫_ℂ := funext fun h => by
      rw [inner_smul_right]; congr 1; unfold freeScalarCommConst
      rw [← jost_schroer_twoPoint_eq hm hW2 f h, ← jost_schroer_twoPoint_eq hm hW2 h f,
        ← inner_conj_symm F.Ω (F.field 0 f _ : H)]
      have hadj := F.field_adj_inner 0 f (F.field 0 h ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩
      rw [hadj, inner_conj_symm]
    rw [heq]
    exact ((F.field_weak_continuous 0 _ ⟨F.Ω, F.Ω_mem_domain⟩).sub
      (F.field_weak_continuous 0 ⟨F.Ω, F.Ω_mem_domain⟩ _)).mul continuous_const
  exact congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hc_l hc_r fun h hh => by
    have := hstep1 f h hh
    simpa using congr_arg (fun z : F.domain => ⟪(χ : H), (z : H)⟫_ℂ) this) g

/-! ### Section 2: Exact All-`n` Wick Recursion and Free-Field Distribution Equality -/

/-- Evaluate a scalar field word `l : List TestFn4D` on the vacuum `F.Ω`. -/
def evalScalarWord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D scalarSpinorRep H) : List TestFn4D → F.domain
  | [] => ⟨F.Ω, F.Ω_mem_domain⟩
  | f :: l => F.field 0 f (evalScalarWord F l)

lemma evalScalarWord_ofFn_eq_evalPureStarWord {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D scalarSpinorRep H) {n : ℕ} (f : Fin n → TestFn4D) :
    evalScalarWord F (List.ofFn f) =
      evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (false, (0 : Fin 1), f k)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ, evalScalarWord, evalPureStarWord, pureFieldOrAdj,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun i => f i.succ)]

/-- Commuting `φ⁻(f)` past a scalar field word produces the exact Wick contraction sum. -/
lemma jost_schroer_negFreq_word {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) (f : TestFn4D) (l : List TestFn4D) :
    F.field 0 (negFreqProj hm f) (evalScalarWord F l) =
      ∑ k : Fin l.length, freeScalarW2 hm (conjTestFn f) (l.get k) • evalScalarWord F (l.eraseIdx k.1) := by
  induction l with
  | nil => simp [evalScalarWord, jost_schroer_negFreq_vac hm hHerm hW2 f]
  | cons g ls ih =>
    simp only [evalScalarWord]
    have hcomm := jost_schroer_commutator_domain hm hHerm hloc hW2 huniq (negFreqProj hm f) g (evalScalarWord F ls)
    rw [freeScalarCommConst_negFreq_left hm f g] at hcomm
    have hstep : F.field 0 (negFreqProj hm f) (F.field 0 g (evalScalarWord F ls)) =
        freeScalarW2 hm (conjTestFn f) g • evalScalarWord F ls +
          F.field 0 g (F.field 0 (negFreqProj hm f) (evalScalarWord F ls)) := by
      rw [eq_add_of_sub_eq hcomm, add_comm]
    rw [hstep, ih, map_sum]
    have hlen : (g :: ls).length = ls.length + 1 := rfl
    symm
    refine (Fin.sum_univ_succ (n := ls.length) (f := fun k : Fin (ls.length + 1) =>
      freeScalarW2 hm (conjTestFn f) ((g :: ls).get k) • evalScalarWord F ((g :: ls).eraseIdx k.1))).trans ?_
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl

/-- Exact all-`n` Wick recursion for any field satisfying the Jost–Schroer hypotheses. -/
theorem jost_schroer_wick_recursion {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) (f : TestFn4D) (l : List TestFn4D) :
    ⟪F.Ω, (evalScalarWord F (f :: l) : H)⟫_ℂ =
      ∑ k : Fin l.length, freeScalarW2 hm (conjTestFn f) (l.get k) *
        ⟪F.Ω, (evalScalarWord F (l.eraseIdx k.1) : H)⟫_ℂ := by
  simp only [evalScalarWord]
  rw [jost_schroer_freq_split hm hHerm hloc hW2 f (evalScalarWord F l), Submodule.coe_add, inner_add_right]
  have hpos_zero : ⟪F.Ω, (F.field 0 (posFreqProj hm f) (evalScalarWord F l) : H)⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have hadj := F.field_adj_inner 0 (posFreqProj hm f) (evalScalarWord F l) ⟨F.Ω, F.Ω_mem_domain⟩
    rw [hadj, hHerm, jost_schroer_conj_posFreq_vac hm hHerm hW2 f, ZeroMemClass.coe_zero,
      inner_zero_right, map_zero]
  rw [hpos_zero, zero_add, jost_schroer_negFreq_word hm hHerm hloc hW2 huniq f l,
    AddSubmonoidClass.coe_finsetSum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Submodule.coe_smul, inner_smul_right]

/-- **4D Jost–Schroer All-`n` Wightman Distribution Equality (Including `n ≥ 5`):**
Every local Hermitian scalar `StandardWightmanField4D` with unique translation-invariant vacuum
whose 2-point distribution equals the 4D free massive Klein–Gordon 2-point distribution (`m > 0`)
has ALL `n`-point Wightman distributions identically equal to those of the 4D free massive scalar
field `freeScalarStandardWightmanField hm`, for every `n : ℕ`. -/
theorem jost_schroer_all_n_wightmanDist_eq {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) (n : ℕ) :
    wightmanDist F (fun _ : Fin n => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0) := by
  have hfree_herm : ∀ f : TestFn4D, (freeScalarStandardWightmanField hm).fieldAdj 0 f =
      (freeScalarStandardWightmanField hm).field 0 f := fun _ => rfl
  have hfree_loc : PureStarOpSpacelikeComm (freeScalarStandardWightmanField hm).toPureWightmanField4D :=
    freeScalarPureWightmanField_star_comm hm
  have hfree_uniq : HasUniqueTranslationVacuum (freeScalarStandardWightmanField hm) :=
    hasUniqueTranslationVacuum_of_spatial (freeScalar_unique_spatial_translation_vacuum hm)
  have hlist : ∀ N : ℕ, ∀ l : List TestFn4D, l.length ≤ N →
      ⟪F.Ω, (evalScalarWord F l : H)⟫_ℂ =
        ⟪(freeScalarStandardWightmanField hm).Ω,
          (evalScalarWord (freeScalarStandardWightmanField hm) l : BosonicFockHilbert m)⟫_ℂ := by
    intro N; induction N with
    | zero =>
      intro l hl
      cases l with
      | nil =>
        simp only [evalScalarWord, inner_self_eq_norm_sq_to_K, F.Ω_norm,
          (freeScalarStandardWightmanField hm).Ω_norm]
      | cons _ _ => simp at hl
    | succ N ih =>
      intro l hl
      cases l with
      | nil =>
        simp only [evalScalarWord, inner_self_eq_norm_sq_to_K, F.Ω_norm,
          (freeScalarStandardWightmanField hm).Ω_norm]
      | cons f ls =>
        rw [jost_schroer_wick_recursion hm hHerm hloc hW2 huniq f ls,
          jost_schroer_wick_recursion hm hfree_herm hfree_loc rfl hfree_uniq f ls]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine ih (ls.eraseIdx k.1) ?_
        rw [List.length_eraseIdx_of_lt k.2]; simp only [List.length_cons] at hl; omega
  refine temperedDist_ext_prodSchwartz fun f => ?_
  rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz,
    ← evalScalarWord_ofFn_eq_evalPureStarWord F f,
    ← evalScalarWord_ofFn_eq_evalPureStarWord (freeScalarStandardWightmanField hm) f]
  exact hlist n (List.ofFn f) (by simp)

/-- **4D Jost–Schroer Free-Field Characterization Master Theorem (`m > 0`):**
For any local Hermitian scalar `StandardWightmanField4D` with unique translation-invariant vacuum
whose 2-point distribution coincides with that of the 4D free massive Klein–Gordon field (`m > 0`):
1. `(□ + m²) φ(f) = 0` on all of `F.domain` (`jost_schroer_kg_domain`),
2. `[φ(f), φ(g)] = (W₂(f, g) - W₂(g, f)) • id` on all of `F.domain` (`jost_schroer_commutator_domain`),
3. All `n`-point Minkowski Wightman distributions coincide with those of
   `freeScalarStandardWightmanField hm` for every `n : ℕ` (including `n ≥ 5`)
   (`jost_schroer_all_n_wightmanDist_eq`). -/
theorem jost_schroer_master_4d {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) :
    (∀ f : TestFn4D, F.field 0 (kgSchwartz m f) = 0) ∧
    (∀ (f g : TestFn4D) (u : F.domain),
      F.field 0 f (F.field 0 g u) - F.field 0 g (F.field 0 f u) = freeScalarCommConst hm f g • u) ∧
    (∀ n : ℕ,
      wightmanDist F (fun _ : Fin n => false) (fun _ => 0) =
        wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin n => false) (fun _ => 0)) :=
  ⟨jost_schroer_kg_domain hm hHerm hloc hW2,
   jost_schroer_commutator_domain hm hHerm hloc hW2 huniq,
   jost_schroer_all_n_wightmanDist_eq hm hHerm hloc hW2 huniq⟩

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
