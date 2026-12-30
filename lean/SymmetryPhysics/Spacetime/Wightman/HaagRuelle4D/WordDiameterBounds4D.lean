/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.SchwartzCutoff4D

/-!
# Borchers Word Algebra, Spacelike Partitioning, and Diameter-Only Norm Bounds

Develops `wordApply`, `wordAdj`, pairwise spacelike word commutation and stable list partitioning
(`word_comm_of_pairwise_spacelike`, `word_partition_eq_append_of_spacelike`), and translation-
invariant diameter-only polynomial norm and cutoff-difference bounds
(`evalPureStarWord_diameter_and_cutoff_bounds`).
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

/-! ### Section 2: Word Algebra, Spacelike Commutation, and Diameter Norm Bounds -/

/-- Apply a `ReconWord d` to any domain vector `ψ : F.domain`. -/
def wordApply {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : ReconWord d → F.domain → F.domain
  | [], ψ => ψ
  | (b, α, f) :: w, ψ => pureFieldOrAdj F b α f (wordApply F w ψ)

lemma wordApply_vac {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (w : ReconWord d) :
    wordApply F w ⟨F.Ω, F.Ω_mem_domain⟩ = evalPureStarWord F w := by
  induction w with
  | nil => rfl
  | cons p w ih => rcases p with ⟨b, α, f⟩; simp [wordApply, evalPureStarWord, ih]

lemma wordApply_append {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (w₁ w₂ : ReconWord d) (ψ : F.domain) :
    wordApply F (w₁ ++ w₂) ψ = wordApply F w₁ (wordApply F w₂ ψ) := by
  induction w₁ with
  | nil => rfl
  | cons p w₁ ih => rcases p with ⟨b, α, f⟩; simp [wordApply, ih]

/-- Formal `*-adjoint` of a Borchers word (reverses order, flips `b`, conjugates test functions). -/
def wordAdj {d : ℕ} (w : ReconWord d) : ReconWord d :=
  (w.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)).reverse

lemma inner_wordApply_adj {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (w : ReconWord d) (ψ χ : F.domain) :
    ⟪(wordApply F w ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (wordApply F (wordAdj w) χ : H)⟫_ℂ := by
  induction w generalizing χ with
  | nil => simp [wordApply, wordAdj]
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    have hadj : ∀ v u : F.domain,
        ⟪(pureFieldOrAdj F b α f v : H), (u : H)⟫_ℂ =
          ⟪(v : H), (pureFieldOrAdj F (!b) α (conjTestFn f) u : H)⟫_ℂ := fun v u => by
      cases b
      · exact F.field_adj_inner α f v u
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (v : H))]; congr 1
        have h1 := F.field_adj_inner α (conjTestFn f) u v
        have hcc : conjTestFn (conjTestFn f) = f := by ext z; simp [conjTestFn_apply]
        rw [hcc] at h1; exact h1.symm
    simp only [wordApply, wordAdj, List.map_cons, List.reverse_cons, wordApply_append]
    rw [hadj, ih]; rfl

lemma wordApply_trans {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (a : Momentum) (w : ReconWord d) :
    F.U (poincareTrans a) (evalPureStarWord F w : H) =
      (evalPureStarWord F (w.map fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) : H) := by
  induction w with
  | nil => simpa [evalPureStarWord] using F.Ω_inv (poincareTrans a)
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    have hdom : (⟨F.U (poincareTrans a) (evalPureStarWord F w : H),
        F.domain_poincare_inv (poincareTrans a) (evalPureStarWord F w).2⟩ : F.domain) =
        evalPureStarWord F (w.map fun q => (q.1, q.2.1, poincareTestAct (poincareTrans a) q.2.2)) :=
      Subtype.ext ih
    have hrot : (poincareTrans a).rot⁻¹ = 1 := by simp [poincareTrans]
    simp only [evalPureStarWord, List.map_cons]
    cases b
    · change F.U (poincareTrans a) (F.field α f (evalPureStarWord F w) : H) = _
      rw [F.poincare_covariant (poincareTrans a) α f (evalPureStarWord F w), hrot, hdom]
      simp [Matrix.one_apply, pureFieldOrAdj]
    · change F.U (poincareTrans a) (F.fieldAdj α f (evalPureStarWord F w) : H) = _
      rw [F.fieldAdj_poincare_covariant (poincareTrans a) α f (evalPureStarWord F w), hrot, hdom]
      simp [Matrix.one_apply, pureFieldOrAdj]

/-- Strict bosonic all-pair operator locality on `F.domain`: all field/adjoint pairs commute
whenever the topological supports `tsupport f₁` and `tsupport f₂` are spacelike separated. -/
def StrictPureStarOpSpacelikeComm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : Prop :=
  ∀ (b₁ b₂ : Bool) (α₁ α₂ : Fin d) (f₁ f₂ : TestFn4D),
    (∀ x ∈ tsupport (f₁ : Momentum → ℂ), ∀ y ∈ tsupport (f₂ : Momentum → ℂ),
      (x - y) ∈ SpacelikeSet) →
    ∀ ψ : F.domain,
      pureFieldOrAdj F b₁ α₁ f₁ (pureFieldOrAdj F b₂ α₂ f₂ ψ) -
        pureFieldOrAdj F b₂ α₂ f₂ (pureFieldOrAdj F b₁ α₁ f₁ ψ) = 0

lemma strictPureStarOpSpacelikeComm_of_pureStar {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : PureWightmanField4D ρ H} (hcomm : PureStarOpSpacelikeComm F) :
    StrictPureStarOpSpacelikeComm F :=
  fun b₁ b₂ α₁ α₂ f₁ f₂ hsep =>
    hcomm b₁ b₂ α₁ α₂ f₁ f₂ fun x y hx hy => hsep x (subset_closure hx) y (subset_closure hy)

/-- Pairwise strictly spacelike separated words commute on `F.domain`. -/
lemma word_comm_of_pairwise_spacelike {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F) :
    ∀ (w₁ w₂ : ReconWord d),
      (∀ p ∈ w₁, ∀ q ∈ w₂, ∀ x ∈ tsupport (p.2.2 : Momentum → ℂ), ∀ y ∈ tsupport (q.2.2 : Momentum → ℂ),
        (x - y) ∈ SpacelikeSet) →
      ∀ ψ : F.domain, wordApply F (w₁ ++ w₂) ψ = wordApply F (w₂ ++ w₁) ψ
  | [], _, _, _ => by simp
  | (b₁, α₁, f₁) :: w₁, w₂, hsep, ψ => by
    have h1 : ∀ q ∈ w₂, ∀ x ∈ tsupport (f₁ : Momentum → ℂ), ∀ y ∈ tsupport (q.2.2 : Momentum → ℂ),
        (x - y) ∈ SpacelikeSet := fun q hq => hsep _ (List.mem_cons_self ..) q hq
    have hstep : ∀ (u : ReconWord d),
        (∀ q ∈ u, ∀ x ∈ tsupport (f₁ : Momentum → ℂ), ∀ y ∈ tsupport (q.2.2 : Momentum → ℂ),
          (x - y) ∈ SpacelikeSet) → ∀ χ : F.domain,
        pureFieldOrAdj F b₁ α₁ f₁ (wordApply F u χ) = wordApply F u (pureFieldOrAdj F b₁ α₁ f₁ χ) := by
      intro u hu; induction u with
      | nil => intro _; rfl
      | cons q u ihu =>
        rcases q with ⟨b₂, α₂, f₂⟩; intro χ
        simp only [wordApply]
        rw [sub_eq_zero.mp (hcomm b₁ b₂ α₁ α₂ f₁ f₂ (hu _ (List.mem_cons_self ..)) (wordApply F u χ)),
          ihu (fun r hr => hu r (List.mem_cons_of_mem _ hr))]
    simp only [List.cons_append, wordApply]
    rw [word_comm_of_pairwise_spacelike F hcomm w₁ w₂ (fun p hp q hq => hsep p (List.mem_cons_of_mem _ hp) q hq) ψ,
      wordApply_append, hstep w₂ h1]
    exact (wordApply_append F w₂ ((b₁, α₁, f₁) :: w₁) ψ).symm

/-- Stable partition of a list into `true`-tagged prefix and `false`-tagged suffix preserves
`wordApply` whenever all `true` items are strictly spacelike separated from all `false` items. -/
lemma word_partition_eq_append_of_spacelike {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F) :
    ∀ (l : List ((Bool × Fin d × TestFn4D) × Bool)),
      (∀ p ∈ l, ∀ q ∈ l, p.2 = true → q.2 = false →
        ∀ x ∈ tsupport (p.1.2.2 : Momentum → ℂ), ∀ y ∈ tsupport (q.1.2.2 : Momentum → ℂ),
          (x - y) ∈ SpacelikeSet) →
      ∀ ψ : F.domain,
        wordApply F (l.map Prod.fst) ψ =
          wordApply F ((l.filter (·.2)).map Prod.fst ++ (l.filter (!·.2)).map Prod.fst) ψ
  | [], _, _ => rfl
  | (a, tag) :: l, hsep, ψ => by
    have hsep_l : ∀ p ∈ l, ∀ q ∈ l, p.2 = true → q.2 = false →
        ∀ x ∈ tsupport (p.1.2.2 : Momentum → ℂ), ∀ y ∈ tsupport (q.1.2.2 : Momentum → ℂ),
          (x - y) ∈ SpacelikeSet :=
      fun p hp q hq => hsep p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have ih := word_partition_eq_append_of_spacelike F hcomm l hsep_l ψ
    cases tag
    · -- tag = false: move `a` past all `true`-tagged elements in `l`
      have hcomm_a : ∀ p ∈ (l.filter (·.2)).map Prod.fst,
          ∀ x ∈ tsupport (a.2.2 : Momentum → ℂ), ∀ y ∈ tsupport (p.2.2 : Momentum → ℂ),
            (x - y) ∈ SpacelikeSet := by
        intro p hp
        obtain ⟨⟨p', pt⟩, hmem, rfl⟩ := List.mem_map.mp hp
        have hmem' := List.mem_filter.mp hmem
        have hsp := hsep (p', pt) (List.mem_cons_of_mem _ hmem'.1) (a, false) (List.mem_cons_self ..) hmem'.2 rfl
        intro x hx y hy
        change minkNormSq (x - y) < 0
        have hsq : minkNormSq (x - y) = minkNormSq (y - x) := by
          rw [minkNormSq_eq, minkNormSq_eq]; simp only [Pi.sub_apply]; ring
        rw [hsq]
        exact hsp y hy x hx
      simp only [List.map_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        wordApply, ih]
      have hswap := word_comm_of_pairwise_spacelike F hcomm [a] ((l.filter (·.2)).map Prod.fst)
        (fun p hp q hq => by rw [List.mem_singleton.mp hp]; exact hcomm_a q hq)
        (wordApply F ((l.filter (!·.2)).map Prod.fst) ψ)
      simpa [wordApply, wordApply_append] using hswap
    · -- tag = true: stays at head
      simp only [List.map_cons, List.filter_cons, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append, wordApply, ih]

/-- Telescoping multilinearity bound for `evalPureStarWord` changing test functions `f` to `g`. -/
private lemma evalPureStarWord_telescope_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) :
    ∃ (s : Finset (ℕ × ℕ)) (C₀ : ℝ), 0 ≤ C₀ ∧
      (∀ f : Fin k → TestFn4D,
        ‖(evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, f j)) : H)‖ ≤
          C₀ * ∏ j : Fin k, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f j)) ∧
      (∀ f g : Fin k → TestFn4D,
        ‖(evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, f j)) : H) -
         (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, g j)) : H)‖ ≤
          C₀ * ∑ i : Fin k,
            (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f i - g i) *
              ∏ j ∈ Finset.univ.erase i,
                max ((s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f j))
                    ((s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (g j))) := by
  obtain ⟨⟨s, C₀, hC₀, hbd⟩, _⟩ := evalPureStarWord_joint_bound F b α
  let p := s.sup (schwartzSeminormFamily ℂ Momentum ℂ)
  refine ⟨s, C₀, hC₀, hbd, fun f g => ?_⟩
  let hyb (m : ℕ) : Fin k → TestFn4D := fun j => if j.1 < m then g j else f j
  let v (m : ℕ) : H := (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, hyb m j)) : H)
  have hv0 : v 0 = (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, f j)) : H) := by
    simp [v, hyb]
  have hvk : v k = (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b j, α j, g j)) : H) := by
    dsimp only [v, hyb]; congr 3; funext j; simp [j.isLt]
  have htel : v 0 - v k = ∑ i : Fin k, (v i.1 - v (i.1 + 1)) := by
    have hsum : ∀ n : ℕ, v 0 - v n = ∑ m ∈ Finset.range n, (v m - v (m + 1)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; abel
    rw [hsum k, ← Fin.sum_univ_eq_sum_range (fun m => v m - v (m + 1)) k]
  have hslot (i : Fin k) :
      v i.1 - v (i.1 + 1) =
        (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j : Fin k => (b j, α j, if j = i then f i - g i else hyb i.1 j)) : H) := by
    have hlin : ∀ {n : ℕ} (b' : Fin n → Bool) (α' : Fin n → Fin d) (u₁ u₂ : Fin n → TestFn4D)
        (i₀ : Fin n), (∀ j, j ≠ i₀ → u₁ j = u₂ j) →
        (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b' j, α' j, u₁ j)) : H) -
        (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j => (b' j, α' j, u₂ j)) : H) =
        (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b' j, α' j, if j = i₀ then u₁ i₀ - u₂ i₀ else u₁ j)) : H) := by
      intro n; induction n with
      | zero => intro _ _ _ _ i₀; exact i₀.elim0
      | succ n ihn =>
        intro b' α' u₁ u₂ i₀
        refine Fin.cases ?_ (fun i' => ?_) i₀
        · intro hagree
          have htail : (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₁ j.succ)) =
              (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₂ j.succ)) := by
            congr 1; funext j; congr 2; exact hagree j.succ (Fin.succ_ne_zero j)
          have htail2 : (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ,
              if j.succ = (0 : Fin (n + 1)) then u₁ 0 - u₂ 0 else u₁ j.succ)) =
              (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₁ j.succ)) :=
            congr_arg List.ofFn (funext fun j => by simp [Fin.succ_ne_zero])
          simp only [List.ofFn_succ, evalPureStarWord, htail, htail2, ↓reduceIte]
          cases b' 0 <;> simp [pureFieldOrAdj, map_sub]
        · intro hagree
          have h0 : u₁ 0 = u₂ 0 := hagree 0 (Fin.succ_ne_zero i').symm
          have ih_t := ihn (fun j => b' j.succ) (fun j => α' j.succ) (fun j => u₁ j.succ)
            (fun j => u₂ j.succ) i' (fun j hj => hagree j.succ (fun h => hj (Fin.succ_injective _ h)))
          have hsub_dom : evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₁ j.succ)) -
              evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₂ j.succ)) =
              evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n =>
                (b' j.succ, α' j.succ, if j = i' then u₁ i'.succ - u₂ i'.succ else u₁ j.succ)) :=
            Subtype.ext ih_t
          simp only [List.ofFn_succ, evalPureStarWord, h0, (Fin.succ_ne_zero i').symm, ↓reduceIte]
          have hmap : (pureFieldOrAdj F.toPureWightmanField4D (b' 0) (α' 0) (u₂ 0)
              (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₁ j.succ))) : H) -
              (pureFieldOrAdj F.toPureWightmanField4D (b' 0) (α' 0) (u₂ 0)
              (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₂ j.succ))) : H) =
              (pureFieldOrAdj F.toPureWightmanField4D (b' 0) (α' 0) (u₂ 0)
              (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₁ j.succ)) -
               evalPureStarWord F.toPureWightmanField4D (List.ofFn fun j : Fin n => (b' j.succ, α' j.succ, u₂ j.succ))) : H) := by
            cases b' 0 <;> simp [pureFieldOrAdj, map_sub]
          rw [hmap, hsub_dom]
          congr 4; funext j; simp [Fin.succ_inj]
    have h1 := hlin b α (hyb i.1) (hyb (i.1 + 1)) i fun j hj => by
      have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
      dsimp only [hyb]; split_ifs <;> first | rfl | omega
    have hi1 : hyb i.1 i = f i := by simp [hyb]
    have hi2 : hyb (i.1 + 1) i = g i := by simp [hyb]
    simpa [v, hi1, hi2] using h1
  rw [← hv0, ← hvk, htel]
  calc ‖∑ i : Fin k, (v i.1 - v (i.1 + 1))‖
      ≤ ∑ i : Fin k, ‖v i.1 - v (i.1 + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin k, C₀ * (p (f i - g i) * ∏ j ∈ Finset.univ.erase i, max (p (f j)) (p (g j))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hslot i]
        refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j hj => ?_) (apply_nonneg _ _)
        rw [if_neg (Finset.ne_of_mem_erase hj)]; dsimp only [hyb]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = C₀ * ∑ i : Fin k, p (f i - g i) * ∏ j ∈ Finset.univ.erase i, max (p (f j)) (p (g j)) :=
        (Finset.mul_sum _ _ _).symm

/-- Diameter-only norm and cutoff-difference bounds for translated Borchers words. -/
theorem evalPureStarWord_diameter_and_cutoff_bounds {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) :
    ∃ deg : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D r : ℝ} (hr : 0 < r),
      0 ≤ D → 3 ≤ r → (∀ i j : Fin k, ‖x i - x j‖ ≤ D) →
      ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) : H)‖ ≤ C * (1 + D) ^ deg ∧
      ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (cutoffTestFn4D hr (h j)))) : H)‖ ≤
        C * (1 + D) ^ deg ∧
      ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) : H) -
       (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (cutoffTestFn4D hr (h j)))) : H)‖ ≤
        C * (1 + D) ^ deg * r⁻¹ ^ M := by
  obtain ⟨s, C₀, hC₀, hbd, htel⟩ := evalPureStarWord_telescope_bound F b α
  let K : ℕ := s.sup Prod.fst
  let p := s.sup (schwartzSeminormFamily ℂ Momentum ℂ)
  have hsum_dom : ∀ (t : Finset (ℕ × ℕ)) (f' : TestFn4D),
      (t.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f' ≤ ∑ km ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 f' := by
    intro t f'; induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  have htrans_sem (y : Momentum) (f' : TestFn4D) :
      p (poincareTestAct (poincareTrans y) f') ≤
        (∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 f' +
          SchwartzMap.seminorm ℂ 0 km.2 f')) * (1 + ‖y‖) ^ K := by
    refine (hsum_dom s _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun km hkm => ?_
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hpow1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ K := one_le_pow₀ h1
    have hpow2 : ‖y‖ ^ km.1 ≤ (1 + ‖y‖) ^ K :=
      (pow_le_pow_left₀ (norm_nonneg y) (by linarith) km.1).trans
        (pow_le_pow_right₀ h1 (Finset.le_sup (f := Prod.fst) hkm))
    calc SchwartzMap.seminorm ℂ km.1 km.2 (poincareTestAct (poincareTrans y) f')
        ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 f' +
            ‖y‖ ^ km.1 * SchwartzMap.seminorm ℂ 0 km.2 f') := seminorm_poincareTrans_le km.1 km.2 y f'
      _ ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 f' * (1 + ‖y‖) ^ K +
            (1 + ‖y‖) ^ K * SchwartzMap.seminorm ℂ 0 km.2 f') :=
          mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (apply_nonneg _ _) hpow1)
            (mul_le_mul_of_nonneg_right hpow2 (apply_nonneg _ _))) (by positivity)
      _ = _ := by ring
  have hcut_unif (j : Fin k) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
      (∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j) +
        SchwartzMap.seminorm ℂ 0 km.2 (h j))) ≤ A ∧
      (∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (cutoffTestFn4D hr (h j)) +
        SchwartzMap.seminorm ℂ 0 km.2 (cutoffTestFn4D hr (h j)))) ≤ A := by
    have h1 (km : ℕ × ℕ) : ∃ B ≥ 0, ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
        SchwartzMap.seminorm ℂ km.1 km.2 (cutoffTestFn4D hr (h j)) +
        SchwartzMap.seminorm ℂ 0 km.2 (cutoffTestFn4D hr (h j)) ≤ B := by
      obtain ⟨B1, hB1, h1⟩ := seminorm_cutoffTestFn4D_le km.1 km.2 (h j)
      obtain ⟨B2, hB2, h2⟩ := seminorm_cutoffTestFn4D_le 0 km.2 (h j)
      exact ⟨B1 + B2, by linarith, fun hr hr3 => add_le_add (h1 hr hr3) (h2 hr hr3)⟩
    choose B hB_nn hB using h1
    let A0 := ∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j) + SchwartzMap.seminorm ℂ 0 km.2 (h j))
    let A1 := ∑ km ∈ s, (2 : ℝ) ^ km.1 * B km
    refine ⟨max A0 A1, le_trans (Finset.sum_nonneg fun km _ => by positivity) (le_max_left _ _), fun hr hr3 =>
      ⟨le_max_left _ _, (Finset.sum_le_sum fun km _ => mul_le_mul_of_nonneg_left (hB km hr hr3) (by positivity)).trans (le_max_right _ _)⟩⟩
  choose A hA_nn hA using hcut_unif
  refine ⟨k * K, fun M => ?_⟩
  have hdiff_unif (j : Fin k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
      (∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j - cutoffTestFn4D hr (h j)) +
        SchwartzMap.seminorm ℂ 0 km.2 (h j - cutoffTestFn4D hr (h j)))) ≤ B * r⁻¹ ^ M := by
    have h1 (km : ℕ × ℕ) : ∃ C1 ≥ 0, ∀ {r : ℝ} (hr : 0 < r), 3 ≤ r →
        SchwartzMap.seminorm ℂ km.1 km.2 (h j - cutoffTestFn4D hr (h j)) +
        SchwartzMap.seminorm ℂ 0 km.2 (h j - cutoffTestFn4D hr (h j)) ≤ C1 * r⁻¹ ^ M := by
      obtain ⟨C1, hC1, hd1⟩ := seminorm_sub_cutoffTestFn4D_le km.1 km.2 M (h j)
      obtain ⟨C2, hC2, hd2⟩ := seminorm_sub_cutoffTestFn4D_le 0 km.2 M (h j)
      exact ⟨C1 + C2, by linarith, fun hr hr3 => by linarith [hd1 hr hr3, hd2 hr hr3]⟩
    choose C1 hC1_nn hC1 using h1
    refine ⟨∑ km ∈ s, (2 : ℝ) ^ km.1 * C1 km,
      Finset.sum_nonneg fun km _ => mul_nonneg (pow_nonneg (by norm_num) _) (hC1_nn km),
      fun {r} hr hr3 => ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun km _ => by
      have := mul_le_mul_of_nonneg_left (hC1 km hr hr3) (show (0 : ℝ) ≤ (2 : ℝ) ^ km.1 by positivity)
      linarith
  choose B hB_nn hB using hdiff_unif
  let C_norm : ℝ := C₀ * ∏ j : Fin k, A j
  let C_diff : ℝ := C₀ * ∑ i : Fin k, B i * ∏ j ∈ Finset.univ.erase i, A j
  refine ⟨max C_norm C_diff, le_trans (mul_nonneg hC₀ (Finset.prod_nonneg fun j _ => hA_nn j)) (le_max_left _ _),
    fun x {D r} hr hD hr3 hdiam => ?_⟩
  cases k with
  | zero =>
    simp only [List.ofFn_zero, sub_self, norm_zero, zero_mul, pow_zero, mul_one]
    have hΩ : ‖(evalPureStarWord F.toPureWightmanField4D [] : H)‖ ≤ C_norm := by
      have := hbd (fun i : Fin 0 => i.elim0)
      simpa [C_norm] using this
    exact ⟨hΩ.trans (le_max_left _ _), hΩ.trans (le_max_left _ _),
      mul_nonneg (le_trans (mul_nonneg hC₀ (Finset.prod_nonneg fun j _ => hA_nn j)) (le_max_left _ _))
        (pow_nonneg (inv_nonneg.mpr hr.le) M)⟩
  | succ k' =>
    let a₀ : Momentum := x 0
    have hshift_eq (f : Fin (k' + 1) → TestFn4D) :
        (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (f j))) : H) =
        F.U (poincareTrans a₀) (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j - a₀)) (f j))) : H) := by
      rw [wordApply_trans]; congr 2
      rw [List.map_ofFn]; congr 1; funext j; simp only [Function.comp_def]; congr 2
      ext y; simp [poincareTestAct_apply, poincareTrans, sl2Act_one, sub_sub]
    have hnorm_sh (f : Fin (k' + 1) → TestFn4D) :
        ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (f j))) : H)‖ =
        ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j - a₀)) (f j))) : H)‖ := by
      rw [hshift_eq f, (F.U _).norm_map]
    have hdiff_sh (f g : Fin (k' + 1) → TestFn4D) :
        ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (f j))) : H) -
         (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (g j))) : H)‖ =
        ‖(evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j - a₀)) (f j))) : H) -
         (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j - a₀)) (g j))) : H)‖ := by
      rw [hshift_eq f, hshift_eq g, ← map_sub, (F.U _).norm_map]
    have hpow_le (j : Fin (k' + 1)) : (1 + ‖x j - a₀‖) ^ K ≤ (1 + D) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith [hdiam j 0]) K
    have hp_h (j : Fin (k' + 1)) : p (poincareTestAct (poincareTrans (x j - a₀)) (h j)) ≤ A j * (1 + D) ^ K :=
      (htrans_sem (x j - a₀) (h j)).trans (mul_le_mul (hA j hr hr3).1 (hpow_le j) (by positivity) (hA_nn j))
    have hp_c (j : Fin (k' + 1)) :
        p (poincareTestAct (poincareTrans (x j - a₀)) (cutoffTestFn4D hr (h j))) ≤ A j * (1 + D) ^ K :=
      (htrans_sem (x j - a₀) _).trans (mul_le_mul (hA j hr hr3).2 (hpow_le j) (by positivity) (hA_nn j))
    have hp_d (j : Fin (k' + 1)) :
        p (poincareTestAct (poincareTrans (x j - a₀)) (h j) -
           poincareTestAct (poincareTrans (x j - a₀)) (cutoffTestFn4D hr (h j))) ≤
          B j * r⁻¹ ^ M * (1 + D) ^ K := by
      have hlin : poincareTestAct (poincareTrans (x j - a₀)) (h j) -
          poincareTestAct (poincareTrans (x j - a₀)) (cutoffTestFn4D hr (h j)) =
          poincareTestAct (poincareTrans (x j - a₀)) (h j - cutoffTestFn4D hr (h j)) := by
        ext y; simp [poincareTestAct_apply]
      rw [hlin]
      exact (htrans_sem (x j - a₀) _).trans (mul_le_mul (hB j hr hr3) (hpow_le j)
        (pow_nonneg (by linarith [norm_nonneg (x j - a₀)]) K) (mul_nonneg (hB_nn j) (pow_nonneg (inv_nonneg.mpr hr.le) M)))
    have hprod_eq (c : Fin (k' + 1) → ℝ) : ∏ j : Fin (k' + 1), (c j * (1 + D) ^ K) =
        (∏ j, c j) * (1 + D) ^ ((k' + 1) * K) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm K]
    refine ⟨?_, ?_, ?_⟩
    · rw [hnorm_sh h]
      refine (hbd _).trans ((mul_le_mul_of_nonneg_left
        ((Finset.prod_le_prod (fun j _ => apply_nonneg _ _) (fun j _ => hp_h j)).trans_eq (hprod_eq A)) hC₀).trans ?_)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hnorm_sh (fun j => cutoffTestFn4D hr (h j))]
      refine (hbd _).trans ((mul_le_mul_of_nonneg_left
        ((Finset.prod_le_prod (fun j _ => apply_nonneg _ _) (fun j _ => hp_c j)).trans_eq (hprod_eq A)) hC₀).trans ?_)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hdiff_sh h (fun j => cutoffTestFn4D hr (h j))]
      refine (htel _ _).trans ?_
      have hterm (i : Fin (k' + 1)) :
          p (poincareTestAct (poincareTrans (x i - a₀)) (h i) -
             poincareTestAct (poincareTrans (x i - a₀)) (cutoffTestFn4D hr (h i))) *
            ∏ j ∈ Finset.univ.erase i,
              max (p (poincareTestAct (poincareTrans (x j - a₀)) (h j)))
                  (p (poincareTestAct (poincareTrans (x j - a₀)) (cutoffTestFn4D hr (h j)))) ≤
          (B i * ∏ j ∈ Finset.univ.erase i, A j) * (1 + D) ^ ((k' + 1) * K) * r⁻¹ ^ M := by
        have hpr : ∏ j ∈ Finset.univ.erase i,
              max (p (poincareTestAct (poincareTrans (x j - a₀)) (h j)))
                  (p (poincareTestAct (poincareTrans (x j - a₀)) (cutoffTestFn4D hr (h j)))) ≤
            (∏ j ∈ Finset.univ.erase i, A j) * (1 + D) ^ (k' * K) := by
          refine (Finset.prod_le_prod (fun _ _ => le_trans (apply_nonneg _ _) (le_max_left _ _))
            fun j _ => max_le (hp_h j) (hp_c j)).trans_eq ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, mul_comm K]
        calc _ ≤ (B i * r⁻¹ ^ M * (1 + D) ^ K) * ((∏ j ∈ Finset.univ.erase i, A j) * (1 + D) ^ (k' * K)) :=
              mul_le_mul (hp_d i) hpr (Finset.prod_nonneg fun _ _ => le_trans (apply_nonneg _ _) (le_max_left _ _))
                (mul_nonneg (mul_nonneg (hB_nn i) (pow_nonneg (inv_nonneg.mpr hr.le) M)) (pow_nonneg (by linarith) K))
          _ = (B i * ∏ j ∈ Finset.univ.erase i, A j) * ((1 + D) ^ K * (1 + D) ^ (k' * K)) * r⁻¹ ^ M := by ring
          _ = (B i * ∏ j ∈ Finset.univ.erase i, A j) * (1 + D) ^ ((k' + 1) * K) * r⁻¹ ^ M := by
              rw [← pow_add, show K + k' * K = (k' + 1) * K by ring]
      calc C₀ * ∑ i : Fin (k' + 1), _ ≤ C₀ * ∑ i : Fin (k' + 1),
              (B i * ∏ j ∈ Finset.univ.erase i, A j) * (1 + D) ^ ((k' + 1) * K) * r⁻¹ ^ M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) hC₀
        _ = C_diff * (1 + D) ^ ((k' + 1) * K) * r⁻¹ ^ M := by
            dsimp only [C_diff]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ max C_norm C_diff * (1 + D) ^ ((k' + 1) * K) * r⁻¹ ^ M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)


end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
