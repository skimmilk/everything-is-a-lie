/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleBlockDecay4D

/-!
# Haag–Ruelle Finite-Time States and Bosonic Fock Inner-Product Asymptotics

Defines the quasi-local creation-like states `haagRuelleApproxState` (acting directly on
`F.domain` via time-smeared mass-shell-filtered field operators) and proves the master
inner-product asymptotic expansion (`haagRuelleApproxState_inner_bound_eq` and
`haagRuelleApproxState_inner_bound_ne`):

- For equal particle numbers (`n₁ = n₂`):
  `‖⟪Ψ₁(t), Ψ₂(t)⟫_ℂ - ∑ σ : Equiv.Perm (Fin n), ∏ i, ⟪Φ₁(1, i), Φ₁(2, σ i)⟫_ℂ‖ ≤ C * (1 + |t|)^{-3}`.
- For unequal particle numbers (`n₁ ≠ n₂`):
  `‖⟪Ψ₁(t), Ψ₂(t)⟫_ℂ‖ ≤ C * (1 + |t|)^{-3/2}`.

This single theorem simultaneously yields:
1. Cook's `O((1 + |t|)^{-3/2})` derivative bound (by plugging in `χ.negDeriv` in one slot,
   making every permutation term vanish);
2. Bosonic Fock inner products and particle-number orthogonality of asymptotic `in`/`out` states;
3. Filter/window independence and Borchers-class `S`-matrix equality via 4-term `‖Ψ₁ - Ψ₂‖² → 0`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Quasi-Local Haag–Ruelle Operators and Finite-Time States -/

/-- Mass-shell-filtered, time-smeared test function `h * F_t^{cov}(g)`. -/
def haagRuelleOpFn {m : ℝ} (hm : 0 < m) (h : TestFn4D) (χ : TimeWindow1D) (t : ℝ)
    (g : MomProfile3D) : TestFn4D :=
  schwartzConv4D h (covTimeSmearedPacket hm χ t g)

/-- One-particle Haag–Ruelle state `B(F_0^{cov}(g)) Ω` (time-independent by `filtered_packet_vac_const`). -/
def haagRuelleOneParticle {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    (b : Bool) (α : Fin d) (h : TestFn4D) (χ : TimeWindow1D) (g : MomProfile3D) : H :=
  (pureFieldOrAdj F b α (haagRuelleOpFn hm h χ 0 g) ⟨F.Ω, F.Ω_mem_domain⟩ : H)

/-- Finite-time `n`-particle Haag–Ruelle approximating state `B_1(F_{1,t}) ⋯ B_n(F_{n,t}) Ω`. -/
def haagRuelleApproxState {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) (t : ℝ) : H :=
  (evalPureStarWord F (List.ofFn fun j => (b j, α j, haagRuelleOpFn hm (h j) (χ j) t (g j))) : H)

/-! ### Section 2: Crossing 2-Pairings vs Permutations -/

/-- A partition of `Fin (n + n)` is a crossing 2-pairing if every block has size 2 and consists
of one left index `< n` and one right index `≥ n`. -/
private def IsCrossingPairPartition (n : ℕ) (P : Finpartition (Finset.univ : Finset (Fin (n + n)))) : Prop :=
  ∀ S ∈ P.parts, ∃ i j : Fin n, S = {Fin.castAdd n i.rev, Fin.natAdd n j}

/-- Canonical crossing 2-pairing associated to a permutation `σ : Equiv.Perm (Fin n)`. -/
private def permToCrossingPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin (n + n))) where
  parts := Finset.univ.image fun i : Fin n => ({Fin.castAdd n i.rev, Fin.natAdd n (σ i)} : Finset (Fin (n + n)))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hS₂
    have hi : i₁ ≠ i₂ := fun heq => hne (by subst heq; rfl)
    dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hi (Fin.rev_injective (Fin.castAdd_injective n n h))
    · have := congr_arg Fin.val h; simp at this; omega
    · have := congr_arg Fin.val h; simp at this; omega
    · exact hi (σ.injective (Fin.natAdd_injective n n h))
  sup_parts := by
    ext x; simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    by_cases hx : x.1 < n
    · let i : Fin n := (⟨x.1, hx⟩ : Fin n).rev
      refine ⟨{Fin.castAdd n i.rev, Fin.natAdd n (σ i)}, ⟨i, rfl⟩, ?_⟩
      rw [Finset.mem_insert]; left; ext; simp [i]
    · let j : Fin n := ⟨x.1 - n, by omega⟩
      refine ⟨{Fin.castAdd n (σ.symm j).rev, Fin.natAdd n (σ (σ.symm j))}, ⟨σ.symm j, rfl⟩, ?_⟩
      simp only [Equiv.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton]
      right; ext; simp [j]; omega
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i heq
    exact Finset.notMem_empty _ (heq ▸ Finset.mem_insert_self (Fin.castAdd n i.rev) _)

private lemma permToCrossingPartition_isCrossing {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsCrossingPairPartition n (permToCrossingPartition σ) := by
  intro S hS
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨i, σ i, rfl⟩

private lemma permToCrossingPartition_injective {n : ℕ} :
    Function.Injective (permToCrossingPartition (n := n)) := by
  intro σ₁ σ₂ heq
  ext i
  have hmem : ({Fin.castAdd n i.rev, Fin.natAdd n (σ₁ i)} : Finset (Fin (n + n))) ∈
      (permToCrossingPartition σ₂).parts := by
    rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hmem
  have hcast : Fin.castAdd n i'.rev ∈ ({Fin.castAdd n i.rev, Fin.natAdd n (σ₁ i)} : Finset (Fin (n + n))) := by
    rw [← hi']; exact Finset.mem_insert_self ..
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcast
  have hii' : i' = i := by
    rcases hcast with h | h
    · exact Fin.rev_injective (Fin.castAdd_injective n n h)
    · exfalso; have := congr_arg Fin.val h; simp at this; omega
  rw [hii'] at hi'
  have hnat : Fin.natAdd n (σ₂ i) ∈ ({Fin.castAdd n i.rev, Fin.natAdd n (σ₁ i)} : Finset (Fin (n + n))) := by
    rw [← hi']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnat
  rcases hnat with h | h
  · exfalso; have := congr_arg Fin.val h; simp at this; omega
  · exact congr_arg Fin.val (Fin.natAdd_injective n n h).symm

private lemma isCrossingPairPartition_eq_perm {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + n)))} (hP : IsCrossingPairPartition n P) :
    ∃ σ : Equiv.Perm (Fin n), P = permToCrossingPartition σ := by
  classical
  have hex (i : Fin n) : ∃ j : Fin n, P.part (Fin.castAdd n i.rev) =
      {Fin.castAdd n i.rev, Fin.natAdd n j} := by
    obtain ⟨i', j, hS⟩ := hP _ ((P.part_mem).mpr (Finset.mem_univ (Fin.castAdd n i.rev)))
    have hm := (P.mem_part_self).mpr (Finset.mem_univ (Fin.castAdd n i.rev))
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · have hii : i = i' := Fin.rev_injective (Fin.castAdd_injective n n h)
      exact ⟨j, hii ▸ hS⟩
    · exfalso; have := congr_arg Fin.val h; simp at this; omega
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have hmem1 : Fin.natAdd n (f i₁) ∈ P.part (Fin.castAdd n i₁.rev) := by
      rw [hf i₁]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem2 : Fin.natAdd n (f i₁) ∈ P.part (Fin.castAdd n i₂.rev) := by
      rw [hfeq, hf i₂]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hpeq : P.part (Fin.castAdd n i₁.rev) =
        P.part (Fin.castAdd n i₂.rev) := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (P.supIndep.pairwiseDisjoint ((P.part_mem).mpr (Finset.mem_univ _))
          ((P.part_mem).mpr (Finset.mem_univ _)) hne) hmem1 hmem2
    have h1 : Fin.castAdd n i₁.rev ∈ P.part (Fin.castAdd n i₂.rev) := by
      rw [← hpeq]; exact (P.mem_part_self).mpr (Finset.mem_univ _)
    rw [hf i₂, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact Fin.rev_injective (Fin.castAdd_injective n n h)
    · exfalso; have := congr_arg Fin.val h; simp at this; omega
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨σ, Finpartition.ext ?_⟩
  ext S; simp only [permToCrossingPartition, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hS
    obtain ⟨i, j, rfl⟩ := hP S hS
    have hpeq : P.part (Fin.castAdd n i.rev) = {Fin.castAdd n i.rev, Fin.natAdd n j} :=
      P.eq_of_mem_parts ((P.part_mem).mpr (Finset.mem_univ _)) hS
        ((P.mem_part_self).mpr (Finset.mem_univ _)) (Finset.mem_insert_self ..)
    rw [hf i] at hpeq
    exact ⟨i, hpeq⟩
  · rintro ⟨i, rfl⟩
    change {Fin.castAdd n i.rev, Fin.natAdd n (f i)} ∈ P.parts
    rw [← hf i]; exact (P.part_mem).mpr (Finset.mem_univ _)

/-! ### Section 3: Master Inner-Product Asymptotics (`n₁ = n₂` and `n₁ ≠ n₂`) -/

/-- Helper rewriting `⟪Ψ₁(t), Ψ₂(t)⟫_ℂ` as a single `(n₁ + n₂)`-point vacuum expectation value. -/
private lemma inner_haagRuelleApproxState_eq_word {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m) {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d) (h₁ : Fin n₁ → TestFn4D)
    (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d) (h₂ : Fin n₂ → TestFn4D)
    (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D) (t : ℝ) :
    let B : Fin (n₁ + n₂) → Bool := Fin.append (fun i => !(b₁ i.rev)) b₂
    let A : Fin (n₁ + n₂) → Fin d := Fin.append (fun i => α₁ i.rev) α₂
    let H_f : Fin (n₁ + n₂) → TestFn4D := Fin.append (fun i => conjTestFn (h₁ i.rev)) h₂
    let G_f : Fin (n₁ + n₂) → TestFn4D := Fin.append
      (fun i => conjTestFn (covTimeSmearedPacket hm (χ₁ i.rev) t (g₁ i.rev)))
      (fun j => covTimeSmearedPacket hm (χ₂ j) t (g₂ j))
    ⟪haagRuelleApproxState F hm b₁ α₁ h₁ χ₁ g₁ t, haagRuelleApproxState F hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ =
      ⟪F.Ω, (evalPureStarWord F (List.ofFn fun j => (B j, A j, schwartzConv4D (H_f j) (G_f j))) : H)⟫_ℂ := by
  intro B A H_f G_f
  unfold haagRuelleApproxState
  rw [← wordApply_vac, inner_wordApply_adj, ← wordApply_vac, ← wordApply_append, wordApply_vac]
  refine congrArg (fun L => ⟪F.Ω, (evalPureStarWord F L : H)⟫_ℂ) ?_
  have hL : wordAdj (List.ofFn fun j : Fin n₁ => (b₁ j, α₁ j, haagRuelleOpFn hm (h₁ j) (χ₁ j) t (g₁ j))) =
      List.ofFn fun i : Fin n₁ => (!(b₁ i.rev), α₁ i.rev,
        schwartzConv4D (conjTestFn (h₁ i.rev)) (conjTestFn (covTimeSmearedPacket hm (χ₁ i.rev) t (g₁ i.rev)))) := by
    unfold wordAdj
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map,
      List.length_ofFn, haagRuelleOpFn, conjTestFn_schwartzConv4D]
    have hidx : (⟨n₁ - 1 - i, by simp at h1; omega⟩ : Fin n₁) = Fin.rev ⟨i, by simpa using h2⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    rw [hidx]
  rw [hL]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < n₁ + n₂ := by simpa using h2
  by_cases hlt : j < n₁
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn]
    have heq : (⟨j, hj⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨j, hlt⟩ := Fin.ext rfl
    rw [heq]; simp only [B, A, H_f, G_f, Fin.append_left]
  · have hge : n₁ ≤ j := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn, List.getElem_ofFn]
    have heq : (⟨j, hj⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨j - n₁, by omega⟩ := Fin.ext (by simp; omega)
    rw [heq]; simp only [B, A, H_f, G_f, Fin.append_right, haagRuelleOpFn, List.length_ofFn]

/-- **Master Equal-Number Inner-Product Asymptotics (`O((1 + |t|)^{-3})`):**
For any `n` and two sequences of mass-shell-filtered Haag–Ruelle operators, the difference between
`⟪Ψ₁(t), Ψ₂(t)⟫_ℂ` and the bosonic Fock inner product `∑ σ, ∏ i, ⟪Φ₁(1, i), Φ₁(2, σ i)⟫_ℂ`
decays as `O((1 + |t|)^{-3})`. -/
theorem haagRuelleApproxState_inner_bound_eq {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ}
    (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
    (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖⟪haagRuelleApproxState F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ t,
          haagRuelleApproxState F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ -
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
          ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
           haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ‖ ≤
        C * (1 + |t|) ^ (-3 : ℝ) := by
  classical
  have hgap := hasMassGap_of_isolatedMassShell F.U F.U_trans_cont hm hmM hiso
  let B : Fin (n + n) → Bool := Fin.append (fun i => !(b₁ i.rev)) b₂
  let A : Fin (n + n) → Fin d := Fin.append (fun i => α₁ i.rev) α₂
  let H_f : Fin (n + n) → TestFn4D := Fin.append (fun i => conjTestFn (h₁ i.rev)) h₂
  let G_f : ℝ → Fin (n + n) → TestFn4D := fun t => Fin.append
    (fun i => conjTestFn (covTimeSmearedPacket hm (χ₁ i.rev) t (g₁ i.rev)))
    (fun j => covTimeSmearedPacket hm (χ₂ j) t (g₂ j))
  have hG_fam (j : Fin (n + n)) : IsHaagRuellePacketFamily (fun t => G_f t j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [G_f, Fin.append_left]
      exact isHaagRuellePacketFamily_conj (isHaagRuellePacketFamily_covTimeSmeared hm (χ₁ i.rev) (g₁ i.rev))
    · simp only [G_f, Fin.append_right]
      exact isHaagRuellePacketFamily_covTimeSmeared hm (χ₂ i) (g₂ i)
  -- Vanishing of every singleton block
  have hsing_zero (j : Fin (n + n)) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {j} = 0 := by
    rw [truncatedBlockIntegral_singleton]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [B, A, H_f, G_f, Fin.append_left, ← conjTestFn_schwartzConv4D]
      rw [filtered_op_adj_vac_eq_zero F (b₁ i.rev) (α₁ i.rev) (hh₁ i.rev), inner_zero_right]
    · simp only [B, A, H_f, G_f, Fin.append_right]
      exact inner_vac_filtered_op_vac_eq_zero F (b₂ i) (α₂ i) (hh₂ i) _
  -- Evaluation of every pair block {a, b₀} with a < b₀
  have hpair_sameL {i₁ i₂ : Fin n} (h12 : Fin.castAdd n i₁ < Fin.castAdd n i₂) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {Fin.castAdd n i₁, Fin.castAdd n i₂} = 0 := by
    rw [truncatedBlockIntegral_pair F B A H_f (G_f t) h12, hsing_zero, hsing_zero, mul_zero, sub_zero]
    simp only [B, A, H_f, G_f, Fin.append_left, ← conjTestFn_schwartzConv4D]
    rw [filtered_op_adj_vac_eq_zero F (b₁ i₂.rev) (α₁ i₂.rev) (hh₁ i₂.rev), inner_zero_right]
  have hpair_sameR {i₁ i₂ : Fin n} (h12 : Fin.natAdd n i₁ < Fin.natAdd n i₂) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {Fin.natAdd n i₁, Fin.natAdd n i₂} = 0 := by
    rw [truncatedBlockIntegral_pair F B A H_f (G_f t) h12, hsing_zero, hsing_zero, mul_zero, sub_zero]
    simp only [B, A, H_f, G_f, Fin.append_right]
    rw [filtered_op_adj_vac_eq_zero F (b₂ i₁) (α₂ i₁) (hh₂ i₁), inner_zero_left]
  have hpair_cross (i j : Fin n) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {Fin.castAdd n i.rev, Fin.natAdd n j} =
      ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
       haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ j) (α₂ j) (h₂ j) (χ₂ j) (g₂ j)⟫_ℂ := by
    have hlt : Fin.castAdd n i.rev < Fin.natAdd n j := by show i.rev.1 < n + j.1; omega
    rw [truncatedBlockIntegral_pair F B A H_f (G_f t) hlt, hsing_zero, hsing_zero, mul_zero, sub_zero]
    simp only [B, A, H_f, G_f, Fin.append_left, Fin.append_right, Fin.rev_rev, Bool.not_not,
      ← conjTestFn_schwartzConv4D]
    have hcc : conjTestFn (conjTestFn (schwartzConv4D (h₁ i) (covTimeSmearedPacket hm (χ₁ i) t (g₁ i)))) =
        schwartzConv4D (h₁ i) (covTimeSmearedPacket hm (χ₁ i) t (g₁ i)) := by ext z; simp [conjTestFn_apply]
    rw [hcc, filtered_packet_vac_const F hm hiso (b₁ i) (α₁ i) (hh₁ i) (χ₁ i) (g₁ i) t,
      filtered_packet_vac_const F hm hiso (b₂ j) (α₂ j) (hh₂ j) (χ₂ j) (g₂ j) t]
    rfl
  -- Crossing partitions sum to the exact Fock inner product
  have hcross_sum (t : ℝ) :
      (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (n + n))))).filter
        (IsCrossingPairPartition n),
          ∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ := by
    refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => permToCrossingPartition σ)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, permToCrossingPartition_isCrossing σ⟩)
      (fun σ₁ _ σ₂ _ h => permToCrossingPartition_injective h)
      (fun P hP => by
        obtain ⟨σ, rfl⟩ := isCrossingPairPartition_eq_perm (Finset.mem_filter.mp hP).2
        exact ⟨σ, Finset.mem_univ σ, rfl⟩)
      (fun σ _ => ?_)).symm
    dsimp only [permToCrossingPartition]
    rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun i _ => (hpair_cross i (σ i) t).symm
    · intro i₁ _ i₂ _ heq
      have hm : Fin.castAdd n i₁.rev ∈ ({Fin.castAdd n i₂.rev, Fin.natAdd n (σ i₂)} : Finset (Fin (n + n))) := by
        dsimp only at heq; rw [← heq]; exact Finset.mem_insert_self ..
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Fin.rev_injective (Fin.castAdd_injective n n h)
      · exfalso; have := congr_arg Fin.val h; simp at this; omega
  -- Every non-crossing partition decays as O((1 + |t|)^{-3})
  have hnoncross_bd (P : Finpartition (Finset.univ : Finset (Fin (n + n))))
      (hnot : ¬ IsCrossingPairPartition n P) :
      ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ t : ℝ,
        ‖∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S‖ ≤
          C_P * (1 + |t|) ^ (-3 : ℝ) := by
    by_cases h1 : ∃ S ∈ P.parts, S.card = 1
    · obtain ⟨S, hS, hSc⟩ := h1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc
      refine ⟨0, le_rfl, fun t => ?_⟩
      rw [Finset.prod_eq_zero hS (hsing_zero a t), norm_zero, zero_mul]
    push Not at h1
    have hge2 : ∀ S ∈ P.parts, 2 ≤ S.card := fun S hS => by
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun he =>
        P.bot_notMem (by rw [Finset.bot_eq_empty, ← he]; exact hS))
      have hne1 : S.card ≠ 1 := h1 S hS
      omega
    by_cases hall2 : ∀ S ∈ P.parts, S.card = 2
    · -- All blocks have size 2, yet P is not crossing => some block is same-side => vanishes!
      have hsame : ∃ S ∈ P.parts, ∀ t : ℝ, truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S = 0 := by
        unfold IsCrossingPairPartition at hnot; push Not at hnot
        obtain ⟨S, hS, hSnot⟩ := hnot
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hall2 S hS)
        refine ⟨{x, y}, hS, fun t => ?_⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
          · have hx' : x = Fin.castAdd n ⟨x.1, hx⟩ := Fin.ext rfl
            have hy' : y = Fin.castAdd n ⟨y.1, hy⟩ := Fin.ext rfl
            rw [hx', hy'] at hlt ⊢; exact hpair_sameL hlt t
          · exfalso
            let i : Fin n := (⟨x.1, hx⟩ : Fin n).rev
            let j : Fin n := ⟨y.1 - n, by omega⟩
            refine hSnot i j ?_
            have hx' : x = Fin.castAdd n i.rev := by ext; simp [i]
            have hy' : y = Fin.natAdd n j := by ext; simp [j]; omega
            rw [hx', hy']
          · exfalso; have : x.1 < y.1 := hlt; omega
          · have hx' : x = Fin.natAdd n ⟨x.1 - n, by omega⟩ := Fin.ext (by simp; omega)
            have hy' : y = Fin.natAdd n ⟨y.1 - n, by omega⟩ := Fin.ext (by simp; omega)
            rw [hx', hy'] at hlt ⊢; exact hpair_sameR hlt t
        · rw [Finset.pair_comm]
          by_cases hy : y.1 < n <;> by_cases hx : x.1 < n
          · have hy' : y = Fin.castAdd n ⟨y.1, hy⟩ := Fin.ext rfl
            have hx' : x = Fin.castAdd n ⟨x.1, hx⟩ := Fin.ext rfl
            rw [hy', hx'] at hgt ⊢; exact hpair_sameL hgt t
          · exfalso
            let i : Fin n := (⟨y.1, hy⟩ : Fin n).rev
            let j : Fin n := ⟨x.1 - n, by omega⟩
            refine hSnot i j ?_
            have hy' : y = Fin.castAdd n i.rev := by ext; simp [i]
            have hx' : x = Fin.natAdd n j := by ext; simp [j]; omega
            rw [hy', hx', Finset.pair_comm]
          · exfalso; have : y.1 < x.1 := hgt; omega
          · have hy' : y = Fin.natAdd n ⟨y.1 - n, by omega⟩ := Fin.ext (by simp; omega)
            have hx' : x = Fin.natAdd n ⟨x.1 - n, by omega⟩ := Fin.ext (by simp; omega)
            rw [hy', hx'] at hgt ⊢; exact hpair_sameR hgt t
      obtain ⟨S, hS, hS0⟩ := hsame
      refine ⟨0, le_rfl, fun t => ?_⟩
      rw [Finset.prod_eq_zero hS (hS0 t), norm_zero, zero_mul]
    · -- At least one block has card ≥ 3; by parity of 2n, ∑ (S.card - 2) ≥ 2!
      push Not at hall2
      obtain ⟨S₀, hS₀, hS₀_ne2⟩ := hall2
      have hS₀_ge3 : 3 ≤ S₀.card := by have := hge2 S₀ hS₀; omega
      have hsum_card : ∑ S ∈ P.parts, S.card = n + n := by
        have h := P.sum_card_parts; simpa [Finset.card_univ] using h
      have hsum_exc : 2 ≤ ∑ S ∈ P.parts, (S.card - 2) := by
        have h1 : 1 ≤ ∑ S ∈ P.parts, (S.card - 2) :=
          le_trans (by omega : 1 ≤ S₀.card - 2)
            (Finset.single_le_sum (f := fun S : Finset (Fin (n + n)) => S.card - 2) (fun _ _ => Nat.zero_le _) hS₀)
        have h2 : ∑ S ∈ P.parts, (S.card - 2) + 2 * P.parts.card = n + n := by
          have hadd : ∀ S ∈ P.parts, (S.card - 2) + 2 = S.card := fun S hS => Nat.sub_add_cancel (hge2 S hS)
          calc ∑ S ∈ P.parts, (S.card - 2) + 2 * P.parts.card
              = ∑ S ∈ P.parts, ((S.card - 2) + 2) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ S ∈ P.parts, S.card := Finset.sum_congr rfl hadd
            _ = n + n := hsum_card
        omega
      choose C_S hCS_nn hCS using fun S : P.parts =>
        truncatedBlockIntegral_decay F hcomm hm hgap hvac B A H_f G_f hG_fam S.1 (hge2 S.1 S.2)
      refine ⟨∏ S ∈ P.parts.attach, C_S S, Finset.prod_nonneg fun S _ => hCS_nn S, fun t => ?_⟩
      rw [norm_prod, ← Finset.prod_attach P.parts]
      have h1 : ∏ S ∈ P.parts.attach, ‖truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S.1‖ ≤
          (∏ S ∈ P.parts.attach, C_S S) *
          (1 + |t|) ^ (∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2)) := by
        calc _ ≤ ∏ S ∈ P.parts.attach, (C_S S * (1 + |t|) ^ (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2)) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun S _ => hCS S t)
          _ = (∏ S ∈ P.parts.attach, C_S S) *
                ∏ S ∈ P.parts.attach, (1 + |t|) ^ (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) := Finset.prod_mul_distrib
          _ = _ := by rw [Real.rpow_sum_of_pos (by positivity)]
      have hexp : ∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) ≤ -3 := by
        have hsum_real : ∑ S ∈ P.parts.attach, ((S.1.card : ℝ) - 2) = ((∑ S ∈ P.parts, (S.card - 2) : ℕ) : ℝ) := by
          rw [Nat.cast_sum, ← Finset.sum_attach P.parts]
          exact Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sub (hge2 S.1 S.2)]; push_cast; rfl
        have hpull : ∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) =
            -(3 / 2 : ℝ) * ∑ S ∈ P.parts.attach, ((S.1.card : ℝ) - 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, hsum_real]
        have h2r : (2 : ℝ) ≤ ((∑ S ∈ P.parts, (S.card - 2) : ℕ) : ℝ) := by exact_mod_cast hsum_exc
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hexp)
        (Finset.prod_nonneg fun S _ => hCS_nn S))
  let NC := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (n + n))))).filter
    (fun P => ¬ IsCrossingPairPartition n P)
  choose C_NC hCNC_nn hCNC using fun P : NC => hnoncross_bd P.1 (Finset.mem_filter.mp P.2).2
  refine ⟨∑ P ∈ NC.attach, C_NC P, Finset.sum_nonneg fun P _ => hCNC_nn P, fun t => ?_⟩
  rw [inner_haagRuelleApproxState_eq_word, word_schwartzConv4D_eq_sum_finpartition F B A H_f (G_f t)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (n + n)))))
    (IsCrossingPairPartition n) (fun P => ∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S)
  rw [← hsplit, hcross_sum t, add_sub_cancel_left, ← Finset.sum_attach NC, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => hCNC P t)

/-- **Master Unequal-Number Inner-Product Asymptotics (`O((1 + |t|)^{-3/2})`):**
For `n₁ ≠ n₂`, `‖⟪Ψ₁(t), Ψ₂(t)⟫_ℂ‖ ≤ C * (1 + |t|)^{-3/2}`. -/
theorem haagRuelleApproxState_inner_bound_ne {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d) (h₁ : Fin n₁ → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d) (h₂ : Fin n₂ → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖⟪haagRuelleApproxState F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ t,
          haagRuelleApproxState F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ‖ ≤
        C * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
  classical
  have hgap := hasMassGap_of_isolatedMassShell F.U F.U_trans_cont hm hmM hiso
  let B : Fin (n₁ + n₂) → Bool := Fin.append (fun i => !(b₁ i.rev)) b₂
  let A : Fin (n₁ + n₂) → Fin d := Fin.append (fun i => α₁ i.rev) α₂
  let H_f : Fin (n₁ + n₂) → TestFn4D := Fin.append (fun i => conjTestFn (h₁ i.rev)) h₂
  let G_f : ℝ → Fin (n₁ + n₂) → TestFn4D := fun t => Fin.append
    (fun i => conjTestFn (covTimeSmearedPacket hm (χ₁ i.rev) t (g₁ i.rev)))
    (fun j => covTimeSmearedPacket hm (χ₂ j) t (g₂ j))
  have hG_fam (j : Fin (n₁ + n₂)) : IsHaagRuellePacketFamily (fun t => G_f t j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [G_f, Fin.append_left]
      exact isHaagRuellePacketFamily_conj (isHaagRuellePacketFamily_covTimeSmeared hm (χ₁ i.rev) (g₁ i.rev))
    · simp only [G_f, Fin.append_right]
      exact isHaagRuellePacketFamily_covTimeSmeared hm (χ₂ i) (g₂ i)
  have hsing_zero (j : Fin (n₁ + n₂)) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {j} = 0 := by
    rw [truncatedBlockIntegral_singleton]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [B, A, H_f, G_f, Fin.append_left, ← conjTestFn_schwartzConv4D]
      rw [filtered_op_adj_vac_eq_zero F (b₁ i.rev) (α₁ i.rev) (hh₁ i.rev), inner_zero_right]
    · simp only [B, A, H_f, G_f, Fin.append_right]
      exact inner_vac_filtered_op_vac_eq_zero F (b₂ i) (α₂ i) (hh₂ i) _
  have hpair_sameL {i₁ i₂ : Fin n₁} (h12 : Fin.castAdd n₂ i₁ < Fin.castAdd n₂ i₂) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {Fin.castAdd n₂ i₁, Fin.castAdd n₂ i₂} = 0 := by
    rw [truncatedBlockIntegral_pair F B A H_f (G_f t) h12, hsing_zero, hsing_zero, mul_zero, sub_zero]
    simp only [B, A, H_f, G_f, Fin.append_left, ← conjTestFn_schwartzConv4D]
    rw [filtered_op_adj_vac_eq_zero F (b₁ i₂.rev) (α₁ i₂.rev) (hh₁ i₂.rev), inner_zero_right]
  have hpair_sameR {i₁ i₂ : Fin n₂} (h12 : Fin.natAdd n₁ i₁ < Fin.natAdd n₁ i₂) (t : ℝ) :
      truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {Fin.natAdd n₁ i₁, Fin.natAdd n₁ i₂} = 0 := by
    rw [truncatedBlockIntegral_pair F B A H_f (G_f t) h12, hsing_zero, hsing_zero, mul_zero, sub_zero]
    simp only [B, A, H_f, G_f, Fin.append_right]
    rw [filtered_op_adj_vac_eq_zero F (b₂ i₁) (α₂ i₁) (hh₂ i₁), inner_zero_left]
  have hP_bd (P : Finpartition (Finset.univ : Finset (Fin (n₁ + n₂)))) :
      ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ t : ℝ,
        ‖∏ S ∈ P.parts, truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S‖ ≤
          C_P * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
    by_cases h1 : ∃ S ∈ P.parts, S.card = 1
    · obtain ⟨S, hS, hSc⟩ := h1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc
      refine ⟨0, le_rfl, fun t => ?_⟩
      rw [Finset.prod_eq_zero hS (hsing_zero a t), norm_zero, zero_mul]
    push Not at h1
    have hge2 : ∀ S ∈ P.parts, 2 ≤ S.card := fun S hS => by
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun he =>
        P.bot_notMem (by rw [Finset.bot_eq_empty, ← he]; exact hS))
      have hne1 : S.card ≠ 1 := h1 S hS; omega
    by_cases hall2 : ∀ S ∈ P.parts, S.card = 2
    · -- Since n₁ ≠ n₂, some 2-block cannot cross the cut => same-side => vanishes!
      have hnot_all_cross : ¬ ∀ S ∈ P.parts, ∃ i : Fin n₁, ∃ j : Fin n₂, S = {Fin.castAdd n₂ i, Fin.natAdd n₁ j} := by
        intro hcross
        have hcard1 : P.parts.card = n₁ := by
          have hbij : P.parts.card = (Finset.univ : Finset (Fin n₁)).card := by
            refine Finset.card_bij (fun S hS => (hcross S hS).choose)
              (fun _ _ => Finset.mem_univ _) (fun S₁ hS₁ S₂ hS₂ heq => ?_) (fun i _ => ?_)
            · let i₁ := (hcross S₁ hS₁).choose
              have h1 := (hcross S₁ hS₁).choose_spec.choose_spec
              have h2 := (hcross S₂ hS₂).choose_spec.choose_spec
              have hm1 : Fin.castAdd n₂ i₁ ∈ S₁ := by rw [h1]; exact Finset.mem_insert_self ..
              have hm2 : Fin.castAdd n₂ i₁ ∈ S₂ := by
                rw [h2, Finset.mem_insert]; left; exact congr_arg (Fin.castAdd n₂) heq
              exact P.eq_of_mem_parts hS₁ hS₂ hm1 hm2
            · refine ⟨P.part (Fin.castAdd n₂ i), (P.part_mem).mpr (Finset.mem_univ _), ?_⟩
              have hm := (P.mem_part_self).mpr (Finset.mem_univ (Fin.castAdd n₂ i))
              have hSeq := (hcross _ ((P.part_mem).mpr (Finset.mem_univ (Fin.castAdd n₂ i)))).choose_spec.choose_spec
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact (Fin.castAdd_injective n₁ n₂ h).symm
              · exfalso; have := congr_arg Fin.val h; simp at this; omega
          simpa using hbij
        have hcard2 : P.parts.card = n₂ := by
          have hbij : P.parts.card = (Finset.univ : Finset (Fin n₂)).card := by
            refine Finset.card_bij (fun S hS => (hcross S hS).choose_spec.choose)
              (fun _ _ => Finset.mem_univ _) (fun S₁ hS₁ S₂ hS₂ heq => ?_) (fun j _ => ?_)
            · let j₁ := (hcross S₁ hS₁).choose_spec.choose
              have h1 := (hcross S₁ hS₁).choose_spec.choose_spec
              have h2 := (hcross S₂ hS₂).choose_spec.choose_spec
              have hm1 : Fin.natAdd n₁ j₁ ∈ S₁ := by rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hm2 : Fin.natAdd n₁ j₁ ∈ S₂ := by rw [h2, ← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact P.eq_of_mem_parts hS₁ hS₂ hm1 hm2
            · refine ⟨P.part (Fin.natAdd n₁ j), (P.part_mem).mpr (Finset.mem_univ _), ?_⟩
              have hm := (P.mem_part_self).mpr (Finset.mem_univ (Fin.natAdd n₁ j))
              have hSeq := (hcross _ ((P.part_mem).mpr (Finset.mem_univ (Fin.natAdd n₁ j)))).choose_spec.choose_spec
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exfalso; have := congr_arg Fin.val h; simp at this; omega
              · exact (Fin.natAdd_injective n₂ n₁ h).symm
          simpa using hbij
        exact hne (hcard1.symm.trans hcard2)
      push Not at hnot_all_cross
      obtain ⟨S, hS, hSnot⟩ := hnot_all_cross
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hall2 S hS)
      refine ⟨0, le_rfl, fun t => ?_⟩
      have hS0 : truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) {x, y} = 0 := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · by_cases hx : x.1 < n₁ <;> by_cases hy : y.1 < n₁
          · have hx' : x = Fin.castAdd n₂ ⟨x.1, hx⟩ := Fin.ext rfl
            have hy' : y = Fin.castAdd n₂ ⟨y.1, hy⟩ := Fin.ext rfl
            rw [hx', hy'] at hlt ⊢; exact hpair_sameL hlt t
          · exfalso; refine hSnot ⟨x.1, hx⟩ ⟨y.1 - n₁, by omega⟩ ?_
            exact congrArg₂ (fun a b => ({a, b} : Finset _)) (Fin.ext rfl) (Fin.ext (by simp; omega))
          · exfalso; have : x.1 < y.1 := hlt; omega
          · have hx' : x = Fin.natAdd n₁ ⟨x.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
            have hy' : y = Fin.natAdd n₁ ⟨y.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
            rw [hx', hy'] at hlt ⊢; exact hpair_sameR hlt t
        · rw [Finset.pair_comm]
          by_cases hy : y.1 < n₁ <;> by_cases hx : x.1 < n₁
          · have hy' : y = Fin.castAdd n₂ ⟨y.1, hy⟩ := Fin.ext rfl
            have hx' : x = Fin.castAdd n₂ ⟨x.1, hx⟩ := Fin.ext rfl
            rw [hy', hx'] at hgt ⊢; exact hpair_sameL hgt t
          · exfalso; refine hSnot ⟨y.1, hy⟩ ⟨x.1 - n₁, by omega⟩ ?_
            rw [Finset.pair_comm]
            exact congrArg₂ (fun a b => ({a, b} : Finset _)) (Fin.ext rfl) (Fin.ext (by simp; omega))
          · exfalso; have : y.1 < x.1 := hgt; omega
          · have hy' : y = Fin.natAdd n₁ ⟨y.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
            have hx' : x = Fin.natAdd n₁ ⟨x.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
            rw [hy', hx'] at hgt ⊢; exact hpair_sameR hgt t
      rw [Finset.prod_eq_zero hS hS0, norm_zero, zero_mul]
    · push Not at hall2
      obtain ⟨S₀, hS₀, hS₀_ne2⟩ := hall2
      have hS₀_ge3 : 3 ≤ S₀.card := by have := hge2 S₀ hS₀; omega
      have hsum_exc : 1 ≤ ∑ S ∈ P.parts, (S.card - 2) :=
        le_trans (by omega : 1 ≤ S₀.card - 2)
          (Finset.single_le_sum (f := fun S : Finset (Fin (n₁ + n₂)) => S.card - 2) (fun _ _ => Nat.zero_le _) hS₀)
      choose C_S hCS_nn hCS using fun S : P.parts =>
        truncatedBlockIntegral_decay F hcomm hm hgap hvac B A H_f G_f hG_fam S.1 (hge2 S.1 S.2)
      refine ⟨∏ S ∈ P.parts.attach, C_S S, Finset.prod_nonneg fun S _ => hCS_nn S, fun t => ?_⟩
      rw [norm_prod, ← Finset.prod_attach P.parts]
      have h1 : ∏ S ∈ P.parts.attach, ‖truncatedBlockIntegral F.toPureWightmanField4D B A H_f (G_f t) S.1‖ ≤
          (∏ S ∈ P.parts.attach, C_S S) *
          (1 + |t|) ^ (∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2)) := by
        calc _ ≤ ∏ S ∈ P.parts.attach, (C_S S * (1 + |t|) ^ (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2)) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun S _ => hCS S t)
          _ = (∏ S ∈ P.parts.attach, C_S S) *
                ∏ S ∈ P.parts.attach, (1 + |t|) ^ (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) := Finset.prod_mul_distrib
          _ = _ := by rw [Real.rpow_sum_of_pos (by positivity)]
      have hexp : ∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) ≤ -(3 : ℝ) / 2 := by
        have hsum_real : ∑ S ∈ P.parts.attach, ((S.1.card : ℝ) - 2) = ((∑ S ∈ P.parts, (S.card - 2) : ℕ) : ℝ) := by
          rw [Nat.cast_sum, ← Finset.sum_attach P.parts]
          exact Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sub (hge2 S.1 S.2)]; push_cast; rfl
        have hpull : ∑ S ∈ P.parts.attach, (-(3 : ℝ) * ((S.1.card : ℝ) - 2) / 2) =
            -(3 / 2 : ℝ) * ∑ S ∈ P.parts.attach, ((S.1.card : ℝ) - 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, hsum_real]
        have h1r : (1 : ℝ) ≤ ((∑ S ∈ P.parts, (S.card - 2) : ℕ) : ℝ) := by exact_mod_cast hsum_exc
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hexp)
        (Finset.prod_nonneg fun S _ => hCS_nn S))
  choose C_P hCP_nn hCP using hP_bd
  refine ⟨∑ P : Finpartition (Finset.univ : Finset (Fin (n₁ + n₂))), C_P P,
    Finset.sum_nonneg fun P _ => hCP_nn P, fun t => ?_⟩
  rw [inner_haagRuelleApproxState_eq_word, word_schwartzConv4D_eq_sum_finpartition F B A H_f (G_f t),
    Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => hCP P t)

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
