/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersReehSchliederAndJost4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersPartitionOfUnity4D
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersWordSwap4D

/-!
# 4D Borchers Mutual Locality & Self-Locality Theorems (Same-Parity Core)

Proves the analytic core of the 4D Borchers theorem on top of `StandardWightmanField4D`:

1. **`borchers_mutual_locality_same_parity`:**
   If `φ` is local and vacuum-cyclic on `bg`, and `ψ₁, ψ₂` have the same spin-statistics parity as
   `φ` and are relatively local to `φ`, then `ψ₁` and `ψ₂` are mutually spacelike local
   (`RelativelyLocal4D ψ₁ ψ₂`).
2. **`borchers_self_locality_same_parity`:**
   Every same-parity field `ψ` relatively local to a cyclic local field `φ` is itself spacelike
   local (`RelativelyLocal4D ψ ψ`).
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

section BorchersMutualLocality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

/-- **Borchers Mutual Locality Theorem (Same-Parity Form):**
If `φ` is local and vacuum-cyclic on `bg`, and `ψ₁, ψ₂` have the same spin-statistics parity as
`φ` and are relatively local to `φ`, then `ψ₁` and `ψ₂` are mutually spacelike local
(`RelativelyLocal4D ψ₁ ψ₂`). -/
theorem borchers_mutual_locality_same_parity {d₁ d₂ d₃ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂} {ρ₃ : SpinorRep d₃}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    (ψ₁ : FieldOnBackground4D bg ρ₂) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar₁ : Even ρ₁.parity ↔ Even ρ₂.parity) (hrel₁ : RelativelyLocal4D φ ψ₁)
    (ψ₂ : FieldOnBackground4D bg ρ₃) (hρ₃ : IsHolomorphicSpinorRep ρ₃)
    (hpar₂ : Even ρ₁.parity ↔ Even ρ₃.parity) (hrel₂ : RelativelyLocal4D φ ψ₂) :
    RelativelyLocal4D ψ₁ ψ₂ := by
  let Fφ := φ.toStandardWightmanField4D hcyc
  let φ12 := directSumFieldOnBg φ ψ₁ hpar₁
  let hcyc12 := (directSumStandardField φ hcyc ψ₁ hpar₁).vacuum_cyclic
  let Φ₃ := directSumStandardField φ12 hcyc12 ψ₂ hpar₂
  have hρ12 := isHolomorphicSpinorRep_directSum hρ₁ hρ₂ hpar₁
  have hρ3 := isHolomorphicSpinorRep_directSum hρ12 hρ₃ hpar₂
  have hwlc₃ : WeakLocalCommutativity4D Φ₃ :=
    (borchers_shared_cpt_three_fields φ hρ₁ hcyc hloc ψ₁ hρ₂ hpar₁ hrel₁ ψ₂ hρ₃ hpar₂ hrel₂).2
  set σ : ℂ := (-1 : ℂ) ^ (ρ₂.parity * ρ₃.parity)
  have hσ_eq : σ = (-1 : ℂ) ^ ρ₁.parity := by
    have h23 : Even ρ₂.parity ↔ Even ρ₃.parity := hpar₁.symm.trans hpar₂
    calc σ = (-1 : ℂ) ^ ρ₂.parity := parity_eq_same h23
      _ = (-1 : ℂ) ^ ρ₁.parity := by
          by_cases h : Even ρ₁.parity
          · rw [(hpar₁.mp h).neg_one_pow, h.neg_one_pow]
          · rw [(Nat.not_even_iff_odd.mp (mt hpar₁.mpr h)).neg_one_pow,
              (Nat.not_even_iff_odd.mp h).neg_one_pow]
  have hσ_real : starRingEnd ℂ σ = σ := by
    rw [hσ_eq]; by_cases h : Even ρ₁.parity
    · rw [h.neg_one_pow, map_one]
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, map_neg, map_one]
  have hσ_sq : σ * σ = 1 := by
    rw [hσ_eq, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let ι₁ : Fin d₁ → Fin ((d₁ + d₂) + d₃) := fun i => finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))
  let ι₂ : Fin d₂ → Fin ((d₁ + d₂) + d₃) := fun j => finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j)))
  let ι₃ : Fin d₃ → Fin ((d₁ + d₂) + d₃) := fun k => finSumFinEquiv (Sum.inr k)
  have hop₁ (b : Bool) (i : Fin d₁) (f : TestFn4D) (u : bg.domain) :
      pureFieldOrAdj Φ₃.toPureWightmanField4D b (ι₁ i) f u = φ.op b i f u := by
    cases b <;>
      (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, FieldOnBackground4D.op, Φ₃, φ12, ι₁,
        directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
        FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hop₂ (b : Bool) (j : Fin d₂) (f : TestFn4D) (u : bg.domain) :
      pureFieldOrAdj Φ₃.toPureWightmanField4D b (ι₂ j) f u = ψ₁.op b j f u := by
    cases b <;>
      (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, FieldOnBackground4D.op, Φ₃, φ12, ι₂,
        directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
        FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hop₃ (b : Bool) (k : Fin d₃) (f : TestFn4D) (u : bg.domain) :
      pureFieldOrAdj Φ₃.toPureWightmanField4D b (ι₃ k) f u = ψ₂.op b k f u := by
    cases b <;>
      (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, FieldOnBackground4D.op, Φ₃, φ12, ι₃,
        directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
        FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  -- Core Step 1: On small balls `ball y₀ (δ/2)` and `ball z₀ (δ/2)` around any spacelike `(y₀, z₀)`,
  -- the graded commutator `[ψ₁(f), ψ₂(g)]_±` annihilates the vacuum `Ω`.
  have hvac_local : ∀ (y₀ z₀ : Momentum), (y₀ - z₀) ∈ SpacelikeSet →
      ∃ δ > 0, ∀ (b₁ b₂ : Bool) (α : Fin d₂) (β : Fin d₃) (f g : TestFn4D),
        Function.support f ⊆ Metric.ball y₀ (δ / 2) → Function.support g ⊆ Metric.ball z₀ (δ / 2) →
        (ψ₁.op b₁ α f (ψ₂.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩) : H) -
          σ • (ψ₂.op b₂ β g (ψ₁.op b₁ α f ⟨bg.Ω, bg.Ω_mem_domain⟩) : H) = 0 := by
    intro y₀ z₀ hsp
    obtain ⟨δ, hδ_pos, hjost_all⟩ := exists_jost_points_both_orders hsp
    refine ⟨δ, hδ_pos, fun b₁ b₂ α β f g hf hg => ?_⟩
    set Ψ : H := (ψ₁.op b₁ α f (ψ₂.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩) : H) -
      σ • (ψ₂.op b₂ β g (ψ₁.op b₁ α f ⟨bg.Ω, bg.Ω_mem_domain⟩) : H)
    refine eq_zero_of_orth_dense_span Fφ.vacuum_cyclic ?_
    rintro _ ⟨w, _, rfl⟩
    let k : ℕ := w.length
    let bw : Fin k → Bool := fun j => w[j.1].1
    let αw : Fin k → Fin d₁ := fun j => w[j.1].2.1
    let gw : Fin k → TestFn4D := fun j => w[j.1].2.2
    have hw_fn : w = List.ofFn fun j : Fin k => (bw j, αw j, gw j) :=
      List.ext_getElem (by simp [k]) fun j _ _ => by simp [bw, αw, gw]
    rw [hw_fn]
    obtain ⟨x, hx_jost⟩ := hjost_all k
    have hball_sub (c : Momentum) {h : TestFn4D} (hh : Function.support h ⊆ Metric.ball c (δ / 2)) :
        tsupport (h : Momentum → ℂ) ⊆ Metric.ball c δ :=
      (closure_minimal (hh.trans Metric.ball_subset_closedBall) isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (half_lt_self hδ_pos))
    refine multiBall_reeh_schlieder_orth_zero Fφ bw αw
      (fun j => Metric.ball (x (Fin.rev j)) (δ / 2))
      (fun _ => Metric.isOpen_ball)
      (fun j => ⟨x (Fin.rev j), Metric.mem_ball_self (half_pos hδ_pos)⟩) Ψ (fun h hh => ?_) gw
    rw [← inner_conj_symm, map_eq_zero, inner_sub_right, inner_smul_right, sub_eq_zero]
    let w_h : BorchersWord d₁ := List.ofFn fun j : Fin k => (bw j, αw j, h j)
    let D : BorchersWord d₁ := wlcAdjWord w_h
    have hD_len : D.length = k := by simp [D, wlcAdjWord, w_h]
    have hinner_D (u : bg.domain) :
        ⟪(evalPureStarWord Fφ.toPureWightmanField4D w_h : H), (u : H)⟫_ℂ =
          ⟪bg.Ω, (applyFieldWord φ D u : H)⟫_ℂ := by
      have haux : ∀ (l : BorchersWord d₁) (u : bg.domain),
          ⟪(evalPureStarWord Fφ.toPureWightmanField4D l : H), (u : H)⟫_ℂ =
            ⟪bg.Ω, (applyFieldWord φ (wlcAdjWord l) u : H)⟫_ℂ := by
        intro l; induction l with
        | nil => intro u; rfl
        | cons p l' ih =>
          intro u; rcases p with ⟨b, i, h0⟩
          have h1 : (evalPureStarWord Fφ.toPureWightmanField4D ((b, i, h0) :: l') : H) =
              (φ.op b i h0 (evalPureStarWord Fφ.toPureWightmanField4D l') : H) := by
            simp only [evalPureStarWord]; cases b <;> rfl
          have happ : ∀ (l₁ l₂ : BorchersWord d₁) (v : bg.domain),
              applyFieldWord φ (l₁ ++ l₂) v = applyFieldWord φ l₁ (applyFieldWord φ l₂ v) := by
            intro l₁ l₂ v; induction l₁ with
            | nil => rfl
            | cons q l₁' ih1 => rcases q with ⟨bq, iq, hq⟩; simp only [List.cons_append, applyFieldWord, ih1]
          rw [h1]
          exact (φ.op_adj_inner b i h0 (evalPureStarWord Fφ.toPureWightmanField4D l') u).trans
            (by rw [ih]; simp only [wlcAdjWord, List.reverse_cons, List.map_append, List.map_singleton, happ]; rfl)
      exact haux w_h u
    rw [hinner_D, hinner_D]
    let b3 : Fin (k + 2) → Bool := fun i =>
      if hi : i.1 < k then !(bw (Fin.rev ⟨i.1, hi⟩)) else if i.1 = k then b₁ else b₂
    let α3 : Fin (k + 2) → Fin ((d₁ + d₂) + d₃) := fun i =>
      if hi : i.1 < k then ι₁ (αw (Fin.rev ⟨i.1, hi⟩)) else if i.1 = k then ι₂ α else ι₃ β
    let f3 : Fin (k + 2) → TestFn4D := fun i =>
      if hi : i.1 < k then conjTestFn (h (Fin.rev ⟨i.1, hi⟩)) else if i.1 = k then f else g
    have hf3_tsupp (i : Fin (k + 2)) : tsupport (f3 i : Momentum → ℂ) ⊆
        if hi : i.1 < k then Metric.ball (x ⟨i.1, hi⟩) δ else if i.1 = k then Metric.ball y₀ δ else Metric.ball z₀ δ := by
      dsimp only [f3]; split_ifs with h1 h2
      · have hts : tsupport (conjTestFn (h (Fin.rev ⟨i.1, h1⟩)) : Momentum → ℂ) =
            tsupport (h (Fin.rev ⟨i.1, h1⟩) : Momentum → ℂ) :=
          congr_arg closure (Set.ext fun z => by simp [Function.mem_support, conjTestFn_apply])
        rw [hts]
        have hh' := hh (Fin.rev ⟨i.1, h1⟩); rw [Fin.rev_rev] at hh'
        exact hball_sub (x ⟨i.1, h1⟩) hh'
      · exact hball_sub y₀ hf
      · exact hball_sub z₀ hg
    have hf3_cball (i : Fin (k + 2)) : tsupport (f3 i : Momentum → ℂ) ⊆
        Metric.closedBall (if hi : i.1 < k then x ⟨i.1, hi⟩ else if i.1 = k then y₀ else z₀) δ := by
      refine (hf3_tsupp i).trans ?_; split_ifs <;> exact Metric.ball_subset_closedBall
    have hcomp3 : HasCompactSupport (prodSchwartz f3 : (Fin (k + 2) → Momentum) → ℂ) := by
      let c0 : Fin (k + 2) → Momentum := fun i => if hi : i.1 < k then x ⟨i.1, hi⟩ else if i.1 = k then y₀ else z₀
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c0 δ) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ_pos.le]
      intro i; have hfi : f3 i (z i) ≠ 0 := fun h0 => hz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      simpa [Metric.mem_closedBall, dist_eq_norm, c0] using hf3_cball i (subset_tsupport _ hfi)
    have hjost3 : tsupport (prodSchwartz f3 : (Fin (k + 2) → Momentum) → ℂ) ⊆
        { z : Fin (k + 2) → Momentum | IsJostPoint (k + 1) (fun j : Fin (k + 1) => z j.succ - z j.castSucc) } := by
      intro z hz
      have hzi (i : Fin (k + 2)) : z i ∈ tsupport (f3 i : Momentum → ℂ) := by
        have hcont : Continuous (fun w' : Fin (k + 2) → Momentum => w' i) := continuous_apply i
        exact hcont.closure_preimage_subset (Function.support (f3 i : Momentum → ℂ))
          (closure_mono (s := Function.support (prodSchwartz f3 : (Fin (k + 2) → Momentum) → ℂ))
            (t := (fun w' : Fin (k + 2) → Momentum => w' i) ⁻¹' Function.support (f3 i : Momentum → ℂ))
            (fun w' hw' h0 => hw' (Finset.prod_eq_zero (Finset.mem_univ i) h0)) hz)
      have hx' : ∀ j : Fin k, z ⟨j.1, by omega⟩ ∈ Metric.ball (x j) δ := fun j => by
        simpa [j.2] using hf3_tsupp ⟨j.1, by omega⟩ (hzi ⟨j.1, by omega⟩)
      have hy' : z ⟨k, by omega⟩ ∈ Metric.ball y₀ δ := by
        simpa using hf3_tsupp ⟨k, by omega⟩ (hzi ⟨k, by omega⟩)
      have hz' : z ⟨k + 1, by omega⟩ ∈ Metric.ball z₀ δ := by
        simpa using hf3_tsupp ⟨k + 1, by omega⟩ (hzi ⟨k + 1, by omega⟩)
      have hcfg := (hx_jost (fun j => z ⟨j.1, by omega⟩) (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩) hx' hy' hz').1
      have hzeq : (fun i : Fin (k + 2) => if hi : i.1 < k then z ⟨i.1, by omega⟩
          else if i.1 = k then z ⟨k, by omega⟩ else z ⟨k + 1, by omega⟩) = z := funext fun i => by
        by_cases h1 : i.1 < k
        · simp only [dif_pos h1]
        · by_cases h2 : i.1 = k
          · simp only [dif_neg h1, if_pos h2]; exact congr_arg z (Fin.ext h2.symm)
          · simp only [dif_neg h1, if_neg h2]; exact congr_arg z (Fin.ext (by dsimp; omega))
      change IsJostPoint (k + 1) (fun j : Fin (k + 1) => z j.succ - z j.castSucc)
      have hdiff_eq : (fun j : Fin (k + 1) => z j.succ - z j.castSucc) =
          (fun j : Fin (k + 1) =>
            (if hi : j.succ.1 < k then z ⟨j.succ.1, by omega⟩
              else if j.succ.1 = k then z ⟨k, by omega⟩ else z ⟨k + 1, by omega⟩) -
            (if hi : j.castSucc.1 < k then z ⟨j.castSucc.1, by omega⟩
              else if j.castSucc.1 = k then z ⟨k, by omega⟩ else z ⟨k + 1, by omega⟩)) :=
        funext fun j => by rw [congr_fun hzeq j.succ, congr_fun hzeq j.castSucc]
      rw [hdiff_eq]; exact hcfg
    have hsep3 (i j : Fin (k + 2)) (hij : i ≠ j) : StrictSpacelikeSeparated (f3 i) (f3 j) := by
      intro u hu v hv
      have hball_u := hf3_tsupp i hu; have hball_v := hf3_tsupp j hv
      let c0 : Fin (k + 2) → Momentum := fun r => if hr : r.1 < k then x ⟨r.1, hr⟩ else if r.1 = k then y₀ else z₀
      let z : Fin (k + 2) → Momentum := Function.update (Function.update c0 i u) j v
      have hz_mem (r : Fin (k + 2)) : z r ∈ Metric.ball (c0 r) δ := by
        by_cases hrj : r = j
        · subst hrj; simp only [z, Function.update_self]; dsimp only [c0]; split_ifs at hball_v ⊢ <;> exact hball_v
        · by_cases hri : r = i
          · subst hri; simp only [z, Function.update_of_ne hij, Function.update_self]
            dsimp only [c0]; split_ifs at hball_u ⊢ <;> exact hball_u
          · simp only [z, Function.update_of_ne hrj, Function.update_of_ne hri]; exact Metric.mem_ball_self hδ_pos
      have hsp_all := (hx_jost (fun r => z ⟨r.1, by omega⟩) (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩)
        (fun r => by simpa [c0, r.2] using hz_mem ⟨r.1, by omega⟩)
        (by simpa [c0] using hz_mem ⟨k, by omega⟩)
        (by simpa [c0] using hz_mem ⟨k + 1, by omega⟩)).2.2 i j hij
      have hzeq : (fun r : Fin (k + 2) => if hr : r.1 < k then z ⟨r.1, by omega⟩
          else if r.1 = k then z ⟨k, by omega⟩ else z ⟨k + 1, by omega⟩) = z := funext fun r => by
        by_cases h1 : r.1 < k
        · simp only [dif_pos h1]
        · by_cases h2 : r.1 = k
          · simp only [dif_neg h1, if_pos h2]; exact congr_arg z (Fin.ext h2.symm)
          · simp only [dif_neg h1, if_neg h2]; exact congr_arg z (Fin.ext (by dsimp; omega))
      rw [hzeq, show z i = u by simp [z, Function.update_of_ne hij], show z j = v by simp [z]] at hsp_all
      exact hsp_all
    have hD_ofFn : D = List.ofFn fun i : Fin k => (!(bw (Fin.rev i)), αw (Fin.rev i), conjTestFn (h (Fin.rev i))) := by
      refine List.ext_getElem (by simp [D, wlcAdjWord, w_h]) fun i h1 h2 => ?_
      simp only [D, wlcAdjWord, w_h, List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      have hidx : (⟨k - 1 - i, by omega⟩ : Fin k) = Fin.rev ⟨i, by simp [D, wlcAdjWord, w_h] at h1; omega⟩ :=
        Fin.ext (by dsimp [Fin.rev]; omega)
      exact Prod.ext (congr_arg (fun j => !(bw j)) hidx)
        (Prod.ext (congr_arg αw hidx) (congr_arg (fun j => conjTestFn (h j)) hidx))
    have hev_fwd : evalPureStarWord Φ₃.toPureWightmanField4D (List.ofFn fun i => (b3 i, α3 i, f3 i)) =
        applyFieldWord φ D (ψ₁.op b₁ α f (ψ₂.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩)) := by
      have hsplit : (List.ofFn fun i : Fin (k + 2) => (b3 i, α3 i, f3 i)) =
          (D.map fun p => (p.1, ι₁ p.2.1, p.2.2)) ++ [(b₁, ι₂ α, f), (b₂, ι₃ β, g)] := by
        refine List.ext_getElem (by simp [hD_len]) fun i h1 h2 => ?_
        simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp [hD_len, hi]), List.getElem_map]
          simp only [hD_ofFn, List.getElem_ofFn, b3, α3, f3, hi, ↓reduceDIte]
        · rw [List.getElem_append_right (by simp [hD_len]; omega)]
          simp only [List.length_map, hD_len]
          by_cases hik : i = k
          · subst hik; simp [b3, α3, f3]
          · have hi1 : i - k = 1 := by omega
            simp [b3, α3, f3, hi, hik, hi1]
      rw [hsplit]
      have haux : ∀ (l : BorchersWord d₁),
          evalPureStarWord Φ₃.toPureWightmanField4D
            ((l.map fun p => (p.1, ι₁ p.2.1, p.2.2)) ++ [(b₁, ι₂ α, f), (b₂, ι₃ β, g)]) =
            applyFieldWord φ l (ψ₁.op b₁ α f (ψ₂.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩)) := by
        intro l; induction l with
        | nil =>
          simp only [List.map_nil, List.nil_append, evalPureStarWord, applyFieldWord]
          exact (hop₂ b₁ α f _).trans (congr_arg (ψ₁.op b₁ α f) (hop₃ b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩))
        | cons p l' ih =>
          rcases p with ⟨bp, ip, hp⟩
          simp only [List.map_cons, List.cons_append, evalPureStarWord, applyFieldWord, ih]
          exact hop₁ bp ip hp _
      exact haux D
    have hev_rev : evalPureStarWord Φ₃.toPureWightmanField4D
          (List.ofFn fun i => (b3 (Fin.rev i), α3 (Fin.rev i), f3 (Fin.rev i))) =
        ψ₂.op b₂ β g (ψ₁.op b₁ α f (applyFieldWord φ D.reverse ⟨bg.Ω, bg.Ω_mem_domain⟩)) := by
      have hsplit : (List.ofFn fun i : Fin (k + 2) => (b3 (Fin.rev i), α3 (Fin.rev i), f3 (Fin.rev i))) =
          (b₂, ι₃ β, g) :: (b₁, ι₂ α, f) :: (D.reverse.map fun p => (p.1, ι₁ p.2.1, p.2.2)) := by
        refine List.ext_getElem (by simp [hD_len]) fun i h1 h2 => ?_
        simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
        rcases i with _ | _ | i'
        · simp [b3, α3, f3, Fin.rev]
        · simp [b3, α3, f3, Fin.rev]
        · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_reverse]
          have hrev_lt : (Fin.rev ⟨i' + 2, h1⟩).1 < k := by simp [Fin.rev]; omega
          simp only [b3, α3, f3, hrev_lt, ↓reduceDIte, hD_ofFn, List.getElem_ofFn, List.length_ofFn]
          have hfin : (⟨(Fin.rev ⟨i' + 2, h1⟩).1, hrev_lt⟩ : Fin k) = ⟨k - 1 - i', by omega⟩ :=
            Fin.ext (by dsimp [Fin.rev]; omega)
          exact Prod.ext (congr_arg (fun j => !(bw (Fin.rev j))) hfin)
            (Prod.ext (congr_arg (fun j => ι₁ (αw (Fin.rev j))) hfin)
              (congr_arg (fun j => conjTestFn (h (Fin.rev j))) hfin))
      rw [hsplit]
      have haux : ∀ (l : BorchersWord d₁),
          evalPureStarWord Φ₃.toPureWightmanField4D (l.map fun p => (p.1, ι₁ p.2.1, p.2.2)) =
            applyFieldWord φ l ⟨bg.Ω, bg.Ω_mem_domain⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons p l' ih =>
          rcases p with ⟨bp, ip, hp⟩
          simp only [List.map_cons, evalPureStarWord, applyFieldWord, ih]
          exact hop₁ bp ip hp _
      simp only [evalPureStarWord]
      exact (hop₃ b₂ β g _).trans (congr_arg (ψ₂.op b₂ β g)
        ((hop₂ b₁ α f _).trans (congr_arg (ψ₁.op b₁ α f) (haux D.reverse))))
    have hwlc_eq := wightmanDist_prodSchwartz_rev_of_wlc_jost Φ₃ hρ3 hwlc₃ b3 α3 f3 hcomp3 hjost3
    rw [hev_fwd, hev_rev] at hwlc_eq
    have hD_pw : D.Pairwise (fun p q => StrictSpacelikeSeparated p.2.2 q.2.2) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      rw [hD_len] at hi hj
      have hi_eq : (D[i]'(by omega)).2.2 = f3 ⟨i, by omega⟩ := by
        simp only [hD_ofFn, List.getElem_ofFn, f3, hi, ↓reduceDIte]
      have hj_eq : (D[j]'(by omega)).2.2 = f3 ⟨j, by omega⟩ := by
        simp only [hD_ofFn, List.getElem_ofFn, f3, hj, ↓reduceDIte]
      rw [hi_eq, hj_eq]; exact hsep3 ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.ne_of_lt (by simpa using hij))
    have hD_sep_f : ∀ p ∈ D, StrictSpacelikeSeparated p.2.2 f := fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp; rw [hD_len] at hi
      have hi_eq : (D[i]'(by omega)).2.2 = f3 ⟨i, by omega⟩ := by
        simp only [hD_ofFn, List.getElem_ofFn, f3, hi, ↓reduceDIte]
      rw [hi_eq]; simpa [f3] using hsep3 ⟨i, by omega⟩ ⟨k, by omega⟩ (Fin.ne_of_lt (by simpa using hi))
    have hD_sep_g : ∀ p ∈ D, StrictSpacelikeSeparated p.2.2 g := fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp; rw [hD_len] at hi
      have hi_eq : (D[i]'(by omega)).2.2 = f3 ⟨i, by omega⟩ := by
        simp only [hD_ofFn, List.getElem_ofFn, f3, hi, ↓reduceDIte]
      rw [hi_eq]; simpa [f3] using hsep3 ⟨i, by omega⟩ ⟨k + 1, by omega⟩ (Fin.ne_of_lt (by simpa using Nat.lt_succ_of_lt hi))
    have hrev_D := applyFieldWord_reverse_self hloc D hD_pw ⟨bg.Ω, bg.Ω_mem_domain⟩
    have hrev_D_inv : applyFieldWord φ D.reverse ⟨bg.Ω, bg.Ω_mem_domain⟩ =
        ((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) • applyFieldWord φ D ⟨bg.Ω, bg.Ω_mem_domain⟩ := by
      rw [hD_len] at hrev_D
      have h1 := congr_arg (((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) • ·) hrev_D
      have hsq : ((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) * ((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [smul_smul, hsq, one_smul] at h1; exact h1.symm
    rw [hrev_D_inv, map_smul, map_smul,
      applyFieldWord_swap_op hrel₁ b₁ α f D hD_sep_f, map_smul,
      applyFieldWord_swap_op hrel₂ b₂ β g D hD_sep_g,
      hD_len, parity_eq_same hpar₁, parity_eq_same hpar₂, smul_smul, smul_smul,
      Submodule.coe_smul_of_tower, inner_smul_right, ← mul_assoc] at hwlc_eq
    have hwlc_eq' : ⟪bg.Ω, (applyFieldWord φ D (ψ₁.op b₁ α f (ψ₂.op b₂ β g ⟨bg.Ω, bg.Ω_mem_domain⟩)) : H)⟫_ℂ =
        (((-1 : ℂ) ^ (ρ₁.parity * ((k + 2) * (k + 1) / 2))) *
          (((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) *
            (((-1 : ℂ) ^ ρ₁.parity) ^ k * ((-1 : ℂ) ^ ρ₁.parity) ^ k))) *
          ⟪bg.Ω, (applyFieldWord φ D (ψ₂.op b₂ β g (ψ₁.op b₁ α f ⟨bg.Ω, bg.Ω_mem_domain⟩)) : H)⟫_ℂ := by
      have hp3 : (directSumSpinorRep (directSumSpinorRep ρ₁ ρ₂ hpar₁) ρ₃ hpar₂).parity = ρ₁.parity := rfl
      have hΩ3 : Φ₃.Ω = bg.Ω := rfl
      rw [hp3, hΩ3] at hwlc_eq
      exact hwlc_eq.trans (by ring)
    have hsign : ((-1 : ℂ) ^ (ρ₁.parity * ((k + 2) * (k + 1) / 2))) *
        (((-1 : ℂ) ^ (ρ₁.parity * (k * (k - 1) / 2))) *
          (((-1 : ℂ) ^ ρ₁.parity) ^ k * ((-1 : ℂ) ^ ρ₁.parity) ^ k)) = σ := by
      have hkk : (((-1 : ℂ) ^ ρ₁.parity) ^ k) * (((-1 : ℂ) ^ ρ₁.parity) ^ k) = 1 := by
        rw [← mul_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_pow]
      rw [hkk, mul_one, ← pow_add, ← mul_add, hσ_eq]
      have hsum : (k + 2) * (k + 1) / 2 + k * (k - 1) / 2 = k * (k + 1) + 1 := by
        cases k with
        | zero => norm_num
        | succ m =>
          rcases Nat.even_mul_pred_self (m + 1) with ⟨t, ht⟩
          simp only [Nat.add_sub_cancel] at ht
          have h1' : (m + 1) * m / 2 = t := by omega
          have h2' : (m + 3) * (m + 2) / 2 = t + 2 * m + 3 := by
            have : (m + 3) * (m + 2) = (m + 1) * m + 2 * (2 * m + 3) := by ring
            omega
          have h3' : (m + 1) * (m + 2) = 2 * t + 2 * m + 2 := by
            have : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
            omega
          rw [Nat.add_sub_cancel, show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
          omega
      rw [hsum, mul_add, mul_one, pow_add]
      have hev : Even (k * (k + 1)) := by
        rcases Nat.even_or_odd k with hk | hk
        · exact hk.mul_right _
        · exact (hk.add_odd odd_one).mul_left _
      rw [(hev.mul_left ρ₁.parity).neg_one_pow, one_mul]
    rw [hsign] at hwlc_eq'; exact hwlc_eq'
  -- Core Step 2: Reeh–Schlieder separating property upgrades `Ω` to ALL `u ∈ bg.domain`.
  have hop_local : ∀ (y₀ z₀ : Momentum), (y₀ - z₀) ∈ SpacelikeSet →
      ∃ δ > 0, ∀ (b₁ b₂ : Bool) (α : Fin d₂) (β : Fin d₃) (f g : TestFn4D),
        Function.support f ⊆ Metric.ball y₀ (δ / 2) → Function.support g ⊆ Metric.ball z₀ (δ / 2) →
        ∀ u : bg.domain,
          (ψ₁.op b₁ α f (ψ₂.op b₂ β g u) : H) - σ • (ψ₂.op b₂ β g (ψ₁.op b₁ α f u) : H) = 0 := by
    intro y₀ z₀ hsp
    obtain ⟨δ, hδ_pos, hvac⟩ := hvac_local y₀ z₀ hsp
    refine ⟨δ, hδ_pos, fun b₁ b₂ α β f g hf hg u => ?_⟩
    have hbd : Bornology.IsBounded (Metric.closedBall y₀ (δ / 2) ∪ Metric.closedBall z₀ (δ / 2)) :=
      (Metric.isBounded_closedBall).union Metric.isBounded_closedBall
    obtain ⟨𝒪, h𝒪_open, ⟨c, hc⟩, h𝒪_sp⟩ := exists_spacelike_open_ball_of_bounded hbd
    obtain ⟨r', hr'_pos, hball_𝒪⟩ := Metric.isOpen_iff.mp h𝒪_open c hc
    have hball_sp : ∀ a ∈ Metric.ball c r',
        ∀ b ∈ Metric.closedBall y₀ (δ / 2) ∪ Metric.closedBall z₀ (δ / 2), (a - b) ∈ SpacelikeSet :=
      fun a ha b hb => by
        have h := h𝒪_sp b hb a (hball_𝒪 ha)
        change minkNormSq (a - b) < 0
        rw [show a - b = -(b - a) by abel, minkNormSq_neg]; exact h
    have hdense_ball := standardWightman_reeh_schlieder_star_cyclicity Fφ Metric.isOpen_ball
      ⟨c, Metric.mem_ball_self (half_pos hr'_pos)⟩
    refine eq_zero_of_orth_dense_span hdense_ball ?_
    rintro _ ⟨w, hw_supp, rfl⟩
    have hts_f : tsupport (f : Momentum → ℂ) ⊆ Metric.closedBall y₀ (δ / 2) :=
      closure_minimal (hf.trans Metric.ball_subset_closedBall) isClosed_closedBall
    have hts_g : tsupport (g : Momentum → ℂ) ⊆ Metric.closedBall z₀ (δ / 2) :=
      closure_minimal (hg.trans Metric.ball_subset_closedBall) isClosed_closedBall
    have hw_sep_f : ∀ p ∈ w, StrictSpacelikeSeparated p.2.2 (conjTestFn f) := fun p hp a ha b hb => by
      have ha' : a ∈ Metric.ball c r' :=
        (closure_minimal ((hw_supp p hp).trans Metric.ball_subset_closedBall) isClosed_closedBall |>.trans
          (Metric.closedBall_subset_ball (half_lt_self hr'_pos))) ha
      have hb' : b ∈ Metric.closedBall y₀ (δ / 2) ∪ Metric.closedBall z₀ (δ / 2) :=
        Or.inl (hts_f (by
          have hts : tsupport (conjTestFn f : Momentum → ℂ) = tsupport (f : Momentum → ℂ) :=
            congr_arg closure (Set.ext fun z => by simp [Function.mem_support, conjTestFn_apply])
          rwa [hts] at hb))
      exact hball_sp a ha' b hb'
    have hw_sep_g : ∀ p ∈ w, StrictSpacelikeSeparated p.2.2 (conjTestFn g) := fun p hp a ha b hb => by
      have ha' : a ∈ Metric.ball c r' :=
        (closure_minimal ((hw_supp p hp).trans Metric.ball_subset_closedBall) isClosed_closedBall |>.trans
          (Metric.closedBall_subset_ball (half_lt_self hr'_pos))) ha
      have hb' : b ∈ Metric.closedBall y₀ (δ / 2) ∪ Metric.closedBall z₀ (δ / 2) :=
        Or.inr (hts_g (by
          have hts : tsupport (conjTestFn g : Momentum → ℂ) = tsupport (g : Momentum → ℂ) :=
            congr_arg closure (Set.ext fun z => by simp [Function.mem_support, conjTestFn_apply])
          rwa [hts] at hb))
      exact hball_sp a ha' b hb'
    have h1 : ⟪(ψ₁.op b₁ α f (ψ₂.op b₂ β g u) : H), (evalPureStarWord Fφ.toPureWightmanField4D w : H)⟫_ℂ =
        ⟪(u : H), (ψ₂.op (!b₂) β (conjTestFn g) (ψ₁.op (!b₁) α (conjTestFn f)
          (evalPureStarWord φ.toPureWightmanField4D w)) : H)⟫_ℂ :=
      (ψ₁.op_adj_inner b₁ α f _ _).trans (ψ₂.op_adj_inner b₂ β g _ _)
    have h2 : ⟪(ψ₂.op b₂ β g (ψ₁.op b₁ α f u) : H), (evalPureStarWord Fφ.toPureWightmanField4D w : H)⟫_ℂ =
        ⟪(u : H), (ψ₁.op (!b₁) α (conjTestFn f) (ψ₂.op (!b₂) β (conjTestFn g)
          (evalPureStarWord φ.toPureWightmanField4D w)) : H)⟫_ℂ :=
      (ψ₂.op_adj_inner b₂ β g _ _).trans (ψ₁.op_adj_inner b₁ α f _ _)
    rw [inner_sub_left, inner_smul_left, h1, h2, ← inner_smul_right, ← inner_sub_right]
    have hcomm_adj : (ψ₂.op (!b₂) β (conjTestFn g) (ψ₁.op (!b₁) α (conjTestFn f)
          (evalPureStarWord φ.toPureWightmanField4D w)) : H) -
        (starRingEnd ℂ σ) • (ψ₁.op (!b₁) α (conjTestFn f) (ψ₂.op (!b₂) β (conjTestFn g)
          (evalPureStarWord φ.toPureWightmanField4D w)) : H) = 0 := by
      rw [hσ_real, ← applyFieldWord_vac φ w,
        applyFieldWord_swap_op hrel₁ (!b₁) α (conjTestFn f) w hw_sep_f, map_smul,
        applyFieldWord_swap_op hrel₂ (!b₂) β (conjTestFn g) w hw_sep_g,
        applyFieldWord_swap_op hrel₂ (!b₂) β (conjTestFn g) w hw_sep_g, map_smul,
        applyFieldWord_swap_op hrel₁ (!b₁) α (conjTestFn f) w hw_sep_f,
        parity_eq_same hpar₁, parity_eq_same hpar₂, smul_smul, smul_smul]
      have h1' : (((-1 : ℂ) ^ ρ₁.parity) ^ w.length) * (((-1 : ℂ) ^ ρ₁.parity) ^ w.length) = 1 := by
        rw [← mul_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_pow]
      rw [h1', one_smul, one_smul]
      have hvac_adj : (ψ₁.op (!b₁) α (conjTestFn f) (ψ₂.op (!b₂) β (conjTestFn g) ⟨bg.Ω, bg.Ω_mem_domain⟩) : H) -
          σ • (ψ₂.op (!b₂) β (conjTestFn g) (ψ₁.op (!b₁) α (conjTestFn f) ⟨bg.Ω, bg.Ω_mem_domain⟩) : H) = 0 :=
        hvac (!b₁) (!b₂) α β (conjTestFn f) (conjTestFn g)
          (by simpa [Function.support, conjTestFn_apply] using hf)
          (by simpa [Function.support, conjTestFn_apply] using hg)
      have hdom_eq : ψ₂.op (!b₂) β (conjTestFn g) (ψ₁.op (!b₁) α (conjTestFn f) ⟨bg.Ω, bg.Ω_mem_domain⟩) =
          σ • ψ₁.op (!b₁) α (conjTestFn f) (ψ₂.op (!b₂) β (conjTestFn g) ⟨bg.Ω, bg.Ω_mem_domain⟩) := by
        apply Subtype.ext
        have h2' := congr_arg (σ • ·) (sub_eq_zero.mp hvac_adj)
        rw [smul_smul, hσ_sq, one_smul] at h2'; exact h2'.symm
      have hlin : ∀ (l : BorchersWord d₁) (x : bg.domain),
          applyFieldWord φ l (σ • x) = σ • applyFieldWord φ l x := by
        intro l x; induction l with
        | nil => rfl
        | cons p l' ih => rcases p with ⟨bp, ip, hp⟩; simp only [applyFieldWord, ih, map_smul]
      rw [hdom_eq, hlin, Submodule.coe_smul_of_tower, sub_self]
    rw [hcomm_adj, inner_zero_right]
  -- Core Step 3: Partition of unity (`strictSpacelike_bilinear_eq_zero_of_local_balls`).
  intro b₁ b₂ α β f g hsep u
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower]
  refine sub_eq_zero.mp (eq_zero_of_orth_dense_span (by rw [Submodule.span_eq]; exact bg.domain_dense) ?_)
  intro v hv
  rw [← inner_conj_symm, map_eq_zero]
  let vdom : bg.domain := ⟨v, hv⟩
  let B : TestFn4D →ₗ[ℂ] TestFn4D →ₗ[ℂ] ℂ :=
    { toFun := fun f' =>
        { toFun := fun g' =>
            ⟪(vdom : H), (ψ₁.op b₁ α f' (ψ₂.op b₂ β g' u) : H) - σ • (ψ₂.op b₂ β g' (ψ₁.op b₁ α f' u) : H)⟫_ℂ
          map_add' := fun g₁ g₂ => by
            have h2 (x : bg.domain) : ψ₂.op b₂ β (g₁ + g₂) x = ψ₂.op b₂ β g₁ x + ψ₂.op b₂ β g₂ x := by
              cases b₂ <;> simp [FieldOnBackground4D.op, map_add]
            rw [h2, h2, map_add, Submodule.coe_add, Submodule.coe_add, smul_add,
              show ∀ a b c d : H, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by abel, inner_add_right]
          map_smul' := fun c g' => by
            have h2 (x : bg.domain) : ψ₂.op b₂ β (c • g') x = c • ψ₂.op b₂ β g' x := by
              cases b₂ <;> simp [FieldOnBackground4D.op, map_smul]
            rw [h2, h2, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
              smul_comm σ c, ← smul_sub, inner_smul_right]; rfl }
      map_add' := fun f₁ f₂ => LinearMap.ext fun g' => by
        have h1 (x : bg.domain) : ψ₁.op b₁ α (f₁ + f₂) x = ψ₁.op b₁ α f₁ x + ψ₁.op b₁ α f₂ x := by
          cases b₁ <;> simp [FieldOnBackground4D.op, map_add]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [h1, h1, map_add, Submodule.coe_add, Submodule.coe_add, smul_add,
          show ∀ a b c d : H, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by abel, inner_add_right]
      map_smul' := fun c f' => LinearMap.ext fun g' => by
        have h1 (x : bg.domain) : ψ₁.op b₁ α (c • f') x = c • ψ₁.op b₁ α f' x := by
          cases b₁ <;> simp [FieldOnBackground4D.op, map_smul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [h1, h1, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          smul_comm σ c, ← smul_sub, inner_smul_right]; rfl }
  have hB_cont : Continuous fun p : TestFn4D × TestFn4D => B p.1 p.2 := by
    have heq : (fun p : TestFn4D × TestFn4D => B p.1 p.2) = fun p =>
        ⟪(ψ₁.op (!b₁) α (conjTestFn p.1) vdom : H), (ψ₂.op b₂ β p.2 u : H)⟫_ℂ -
          σ * ⟪(ψ₂.op (!b₂) β (conjTestFn p.2) vdom : H), (ψ₁.op b₁ α p.1 u : H)⟫_ℂ := funext fun p => by
      change ⟪(vdom : H), _ - _⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right]
      have ha1 : ⟪(vdom : H), (ψ₁.op b₁ α p.1 (ψ₂.op b₂ β p.2 u) : H)⟫_ℂ =
          ⟪(ψ₁.op (!b₁) α (conjTestFn p.1) vdom : H), (ψ₂.op b₂ β p.2 u : H)⟫_ℂ := by
        rw [← inner_conj_symm, ψ₁.op_adj_inner, inner_conj_symm]
      have ha2 : ⟪(vdom : H), (ψ₂.op b₂ β p.2 (ψ₁.op b₁ α p.1 u) : H)⟫_ℂ =
          ⟪(ψ₂.op (!b₂) β (conjTestFn p.2) vdom : H), (ψ₁.op b₁ α p.1 u : H)⟫_ℂ := by
        rw [← inner_conj_symm, ψ₂.op_adj_inner, inner_conj_symm]
      rw [ha1, ha2]
    rw [heq]
    have h1 := ((ψ₁.op_domain_continuous (!b₁) α vdom).comp continuous_conjTestFn).comp
      (continuous_fst : Continuous (Prod.fst : TestFn4D × TestFn4D → TestFn4D))
    have h2 := (ψ₂.op_domain_continuous b₂ β u).comp
      (continuous_snd : Continuous (Prod.snd : TestFn4D × TestFn4D → TestFn4D))
    have h3 := ((ψ₂.op_domain_continuous (!b₂) β vdom).comp continuous_conjTestFn).comp
      (continuous_snd : Continuous (Prod.snd : TestFn4D × TestFn4D → TestFn4D))
    have h4 := (ψ₁.op_domain_continuous b₁ α u).comp
      (continuous_fst : Continuous (Prod.fst : TestFn4D × TestFn4D → TestFn4D))
    exact (h1.inner h2).sub (continuous_const.mul (h3.inner h4))
  exact strictSpacelike_bilinear_eq_zero_of_local_balls B hB_cont (fun y₀ z₀ hsp => by
    obtain ⟨δ, hδ_pos, hloc_δ⟩ := hop_local y₀ z₀ hsp
    exact ⟨δ / 2, half_pos hδ_pos, fun f' g' hf' hg' => by
      change ⟪(vdom : H), _⟫_ℂ = 0
      rw [hloc_δ b₁ b₂ α β f' g' hf' hg' u, inner_zero_right]⟩) hsep

/-- **Borchers Self-Locality Theorem (Same-Parity Form):**
Every same-parity field `ψ` relatively local to a cyclic local field `φ` is itself spacelike local. -/
theorem borchers_self_locality_same_parity {d₁ d₂ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    (ψ : FieldOnBackground4D bg ρ₂) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (hrel : RelativelyLocal4D φ ψ) :
    RelativelyLocal4D ψ ψ :=
  borchers_mutual_locality_same_parity φ hρ₁ hcyc hloc ψ hρ₂ hpar hrel ψ hρ₂ hpar hrel

end BorchersMutualLocality
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
