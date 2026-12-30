/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzBumpDensity
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardWightmanAxioms

/-!
# General 4D Reeh–Schlieder Theorem from Standard Textbook Wightman Axioms

Derives the full 4D Reeh–Schlieder cyclicity and separability theorems directly from
`StandardWightmanField4D` (with zero `htemp` or `hglob_dense` hypotheses):

1. **Discharging Global Translated-Word Density (`standardWightman_global_translated_star_dense`,
   `standardWightman_global_translated_pure_dense`):**
   Combines `dense_span_smallBall_translates_testFn4D` with multilinear joint continuity
   (`evalPureStarWord_joint_bound`) to deduce global translated-word density for any nonempty open
   `𝒪 ⊆ ℝ⁴` directly from global vacuum cyclicity over `TestFn4D`.
2. **General 4D Reeh–Schlieder Cyclicity:**
   - **Fields and adjoints (`standardWightman_reeh_schlieder_star_cyclicity`):** For every
     `F : StandardWightmanField4D ρ H` and every nonempty open `𝒪 ⊆ ℝ⁴`,
     `localPureStarFieldMonomials F.toPureWightmanField4D 𝒪` has dense span in `H`.
   - **Fields only (`standardWightman_reeh_schlieder_pure_cyclicity`):** When the pure-field
     monomials `localPureFieldMonomials F.toPureWightmanField4D Set.univ` (fields only, without
     adjoints) are globally cyclic, `localPureFieldMonomials F.toPureWightmanField4D 𝒪` has dense
     span in `H` for every nonempty open `𝒪 ⊆ ℝ⁴`.
3. **General 4D Reeh–Schlieder Separability:**
   - **Bounded operators (`standardWightman_reeh_schlieder_bounded_separability`):** Any bounded
     operator `A : H →L[ℂ] H` weakly commuting or anticommuting with the local `*-algebra`
     `𝒜*(𝒪')` (fields and adjoints) on a nonempty open `𝒪'` satisfies `A Ω = 0 → A = 0`.
   - **Unbounded local fields (`standardWightman_reeh_schlieder_field_separability_of_pure_locality`,
     `standardWightman_reeh_schlieder_star_field_separability`):** Under operator spacelike
     commutativity or anticommutativity, a smeared field operator supported spacelike to a nonempty
     open `𝒪'` that annihilates `Ω` vanishes identically on `F.domain`.
4. **Master Theorem (`standardWightman_reeh_schlieder_master`):** Bundles local `*-algebra`
   cyclicity, bounded-operator separability, unbounded field separability, and the pure-field
   specialization into a single theorem for every `StandardWightmanField4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Discharging `hglob_dense` from Global Vacuum Cyclicity over `TestFn4D` -/

private lemma support_poincareTrans_ball_subset {𝒪 : Set Momentum} {x₀ : Momentum} {R : ℝ}
    (hball : Metric.ball x₀ R ⊆ 𝒪) {f : TestFn4D} (hf : Function.support f ⊆ Metric.ball x₀ (R / 2))
    {c : Momentum} (hc : ‖c‖ < R / 2) :
    Function.support (poincareTestAct (poincareTrans c) f) ⊆ 𝒪 := by
  intro x hx
  have hfx : f (x - c) ≠ 0 := by
    simpa [poincareTestAct_apply, poincareTrans, sl2Act_one] using hx
  have hxc : ‖x - c - x₀‖ < R / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hf hfx
  exact hball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    calc ‖x - x₀‖ = ‖(x - c - x₀) + c‖ := by congr 1; abel
      _ ≤ ‖x - c - x₀‖ + ‖c‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add hxc hc
      _ = R := add_halves R))

private lemma multilinear_mem_span_of_mem_span {H : Type*} [AddCommGroup H] [Module ℂ H]
    (S : Set TestFn4D) :
    ∀ {n : ℕ} (M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H)
      (g : Fin n → TestFn4D), (∀ k, g k ∈ Submodule.span ℂ S) →
      M g ∈ Submodule.span ℂ { v : H | ∃ h : Fin n → TestFn4D, (∀ k, h k ∈ S) ∧ v = M h }
  | 0, M, g, _ => Submodule.subset_span ⟨g, fun k => Fin.elim0 k, rfl⟩
  | n + 1, M, g, hg => by
    let P : TestFn4D → Prop := fun x =>
      M (Fin.cons x (fun k : Fin n => g k.succ)) ∈
        Submodule.span ℂ { v : H | ∃ h : Fin (n + 1) → TestFn4D, (∀ k, h k ∈ S) ∧ v = M h }
    have hP0 : P 0 := by
      dsimp only [P]
      have h0 : M (Fin.cons 0 (fun k : Fin n => g k.succ)) = 0 := M.map_coord_zero 0 rfl
      rw [h0]; exact Submodule.zero_mem _
    have hPadd : ∀ x y, P x → P y → P (x + y) := fun x y hx hy => by
      dsimp only [P] at hx hy ⊢
      have h := M.map_update_add (Fin.cons 0 (fun k : Fin n => g k.succ)) 0 x y
      simp only [Fin.update_cons_zero] at h
      rw [h]; exact Submodule.add_mem _ hx hy
    have hPsmul : ∀ (c : ℂ) x, P x → P (c • x) := fun c x hx => by
      dsimp only [P] at hx ⊢
      have h := M.map_update_smul (Fin.cons 0 (fun k : Fin n => g k.succ)) 0 c x
      simp only [Fin.update_cons_zero] at h
      rw [h]; exact Submodule.smul_mem _ c hx
    have hPmem : ∀ x ∈ S, P x := fun x hx => by
      dsimp only [P]
      let Mx : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H :=
        { toFun := fun y => M (Fin.cons x y)
          map_update_add' := fun {hdec} y j a b => by
            cases Subsingleton.elim hdec (instDecidableEqFin n)
            have h := M.map_update_add (Fin.cons x y) j.succ a b
            have hupd (z : TestFn4D) : Function.update (Fin.cons x y : Fin (n + 1) → TestFn4D) j.succ z =
                Fin.cons x (Function.update y j z) := by
              funext k; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun i => ?_) k
              by_cases hi : i = j
              · subst hi; simp
              · simp [Function.update_of_ne hi, Function.update_of_ne ((Fin.succ_injective n).ne hi)]
            simpa only [hupd] using h
          map_update_smul' := fun {hdec} y j c a => by
            cases Subsingleton.elim hdec (instDecidableEqFin n)
            have h := M.map_update_smul (Fin.cons x y) j.succ c a
            have hupd (z : TestFn4D) : Function.update (Fin.cons x y : Fin (n + 1) → TestFn4D) j.succ z =
                Fin.cons x (Function.update y j z) := by
              funext k; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun i => ?_) k
              by_cases hi : i = j
              · subst hi; simp
              · simp [Function.update_of_ne hi, Function.update_of_ne ((Fin.succ_injective n).ne hi)]
            simpa only [hupd] using h }
      have ih := multilinear_mem_span_of_mem_span S Mx (fun k => g k.succ) (fun k => hg k.succ)
      refine Submodule.span_mono ?_ ih
      rintro _ ⟨h', hh', rfl⟩
      exact ⟨Fin.cons x h', Fin.cases hx hh', rfl⟩
    have hres : P (g 0) :=
      Submodule.span_induction hPmem hP0 (fun x y _ _ => hPadd x y) (fun c x _ => hPsmul c x) (hg 0)
    dsimp only [P] at hres
    rwa [show Fin.cons (g 0) (fun k : Fin n => g k.succ) = g from Fin.cons_self_tail g] at hres

private lemma evalPureStarWord_mem_closure_translated {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (g : Fin n → TestFn4D) :
    (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, g k)) : H) ∈
      closure (Submodule.span ℂ
        { v : H | ∃ (f : Fin n → TestFn4D) (a : Fin n → Momentum),
          (∀ k, Function.support (f k) ⊆ 𝒪) ∧
          (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε →
            Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
          v = (evalPureStarWord F.toPureWightmanField4D
            (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } :
        Set H) := by
  obtain ⟨x₀, R, hR, hball, hdense_S⟩ := dense_span_smallBall_translates_testFn4D h𝒪_open h𝒪_ne
  set S : Set TestFn4D := { h : TestFn4D | ∃ (f : TestFn4D) (a : Momentum),
    Function.support f ⊆ Metric.ball x₀ (R / 2) ∧ h = poincareTestAct (poincareTrans a) f }
  let M := evalPureStarWordMLM F.toPureWightmanField4D b α
  have hM_cont : Continuous M := (evalPureStarWord_joint_bound F b α).2
  have hdense_pi : Dense (Set.univ.pi fun _ : Fin n => (Submodule.span ℂ S : Set TestFn4D)) :=
    dense_pi Set.univ fun _ _ => hdense_S
  have hg_cl : g ∈ closure (Set.univ.pi fun _ : Fin n => (Submodule.span ℂ S : Set TestFn4D)) := by
    rw [hdense_pi.closure_eq]; trivial
  have himg_mem : M g ∈ closure (M '' (Set.univ.pi fun _ : Fin n => (Submodule.span ℂ S : Set TestFn4D))) :=
    image_closure_subset_closure_image hM_cont (Set.mem_image_of_mem M hg_cl)
  rw [← evalPureStarWordMLM_apply]
  refine closure_mono ?_ himg_mem
  rintro _ ⟨u, hu, rfl⟩
  have hspan_u := multilinear_mem_span_of_mem_span S M u (fun k => hu k trivial)
  refine Submodule.span_mono ?_ hspan_u
  rintro _ ⟨h, hh, rfl⟩
  choose f a hf_supp hh_eq using hh
  refine ⟨f, a, fun k x hx => hball (Metric.ball_subset_ball (half_le_self hR.le) (hf_supp k hx)),
    ⟨R / 2, half_pos hR, fun k c hc => support_poincareTrans_ball_subset hball (hf_supp k) hc⟩, ?_⟩
  rw [evalPureStarWordMLM_apply]
  congr 2; congr 1; funext k; rw [hh_eq k]

/-- Discharges `hglob_dense` for mixed words (fields and adjoints) directly from `F.vacuum_cyclic`. -/
theorem standardWightman_global_translated_star_dense {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε →
          Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } :
      Set H) := by
  set T : Submodule ℂ H := Submodule.span ℂ
    { v : H | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ 𝒪) ∧
      (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε →
        Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
      v = (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) }
  have hsub : localPureStarFieldMonomials F.toPureWightmanField4D Set.univ ⊆ (T.topologicalClosure : Set H) := by
    rintro _ ⟨w, _, rfl⟩
    let n : ℕ := w.length
    let b : Fin n → Bool := fun k => (w.get k).1
    let α : Fin n → Fin d := fun k => (w.get k).2.1
    let g : Fin n → TestFn4D := fun k => (w.get k).2.2
    have hw : w = List.ofFn fun k : Fin n => (b k, α k, g k) := (List.ofFn_get w).symm
    rw [hw]
    have hcl := evalPureStarWord_mem_closure_translated F h𝒪_open h𝒪_ne b α g
    exact closure_mono (Submodule.span_mono (by
      rintro v ⟨f, a, hf, hε, hv⟩; exact ⟨n, b, α, f, a, hf, hε, hv⟩)) hcl
  have hspan_sub : (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ) : Set H) ⊆
      (T.topologicalClosure : Set H) :=
    Submodule.span_le.mpr hsub
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [← SetLike.coe_set_eq, Submodule.top_coe]
  exact Set.eq_univ_of_subset
    ((isClosed_closure (s := (T : Set H))).closure_subset_iff.mpr hspan_sub)
    F.vacuum_cyclic.closure_eq

/-- Discharges `hglob_dense` for pure-field words (fields only, without adjoints) from global
pure-field vacuum cyclicity. -/
theorem standardWightman_global_translated_pure_dense {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hpure_cyclic : Dense (Submodule.span ℂ
      (localPureFieldMonomials F.toPureWightmanField4D Set.univ) : Set H))
    {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε →
          Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k => (false, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } :
      Set H) := by
  set T : Submodule ℂ H := Submodule.span ℂ
    { v : H | ∃ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ 𝒪) ∧
      (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε →
        Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
      v = (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k => (false, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) }
  have hsub : localPureFieldMonomials F.toPureWightmanField4D Set.univ ⊆ (T.topologicalClosure : Set H) := by
    rintro _ ⟨l, _, rfl⟩
    let n : ℕ := l.length
    let α : Fin n → Fin d := fun k => (l.get k).1
    let g : Fin n → TestFn4D := fun k => (l.get k).2
    have hl : l.map (fun p => (false, p.1, p.2)) = List.ofFn fun k : Fin n => (false, α k, g k) := by
      refine List.ext_getElem (by simp [n]) fun i h1 h2 => ?_
      simp [α, g]
    rw [hl]
    have hcl := evalPureStarWord_mem_closure_translated F h𝒪_open h𝒪_ne (fun _ => false) α g
    exact closure_mono (Submodule.span_mono (by
      rintro v ⟨f, a, hf, hε, hv⟩; exact ⟨n, α, f, a, hf, hε, hv⟩)) hcl
  have hspan_sub : (Submodule.span ℂ (localPureFieldMonomials F.toPureWightmanField4D Set.univ) : Set H) ⊆
      (T.topologicalClosure : Set H) :=
    Submodule.span_le.mpr hsub
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← SetLike.coe_set_eq, Submodule.top_coe]
  exact Set.eq_univ_of_subset
    ((isClosed_closure (s := (T : Set H))).closure_subset_iff.mpr hspan_sub)
    hpure_cyclic.closure_eq

/-! ### Section 2: General 4D Reeh–Schlieder Cyclicity (Fields-and-Adjoints & Fields-Only) -/

/-- **General 4D Reeh–Schlieder Cyclicity (Fields and Adjoints `𝒜*(𝒪) Ω`):**
For every `F : StandardWightmanField4D ρ H` and every nonempty open spacetime region `𝒪 ⊆ ℝ⁴`,
the local field `*-algebra` polynomial subspace `localPureStarFieldMonomials F 𝒪` (fields and
adjoints) is dense in `H`, with zero extra `htemp` or `hglob_dense` hypotheses. -/
theorem standardWightman_reeh_schlieder_star_cyclicity {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) : Set H) :=
  pureWightman_reeh_schlieder_star_cyclicity_of_tempered F.toPureWightmanField4D
    (fun _ b α f _ => shiftedGapWordVec_tempered F b α f)
    (standardWightman_global_translated_star_dense F h𝒪_open h𝒪_ne)

/-- **General 4D Reeh–Schlieder Cyclicity (Fields Only `𝒜(𝒪) Ω`):**
For every `F : StandardWightmanField4D ρ H` whose pure-field polynomial subspace (fields only,
without adjoints) is globally cyclic over `TestFn4D`, `localPureFieldMonomials F 𝒪` is dense in
`H` for every nonempty open spacetime region `𝒪 ⊆ ℝ⁴`. -/
theorem standardWightman_reeh_schlieder_pure_cyclicity {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hpure_cyclic : Dense (Submodule.span ℂ
      (localPureFieldMonomials F.toPureWightmanField4D Set.univ) : Set H))
    {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ (localPureFieldMonomials F.toPureWightmanField4D 𝒪) : Set H) :=
  pureWightman_reeh_schlieder_cyclicity_of_tempered F.toPureWightmanField4D
    (fun _ α f _ => shiftedGapWordVec_tempered F (fun _ => false) α f)
    (standardWightman_global_translated_pure_dense F hpure_cyclic h𝒪_open h𝒪_ne)

/-! ### Section 3: General 4D Reeh–Schlieder Separability (Bounded & Unbounded Operators) -/

/-- **General 4D Reeh–Schlieder Separability (Bounded Operators Weakly Commuting/Anticommuting with
`𝒜*(𝒪')`):**
For any `F : StandardWightmanField4D ρ H` and any nonempty open region `𝒪' ⊆ ℝ⁴`, any bounded
operator `A : H →L[ℂ] H` with `A F.Ω = 0` that weakly commutes or anticommutes with every local
field and adjoint operator smeared in `𝒪'` satisfies `A = 0` on all of `H`. -/
theorem standardWightman_reeh_schlieder_bounded_separability {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {𝒪' : Set Momentum} (h𝒪'_open : IsOpen 𝒪')
    (h𝒪'_ne : 𝒪'.Nonempty) (A : H →L[ℂ] H) (hAΩ : A F.Ω = 0)
    (hcomm : ∀ (b : Bool) (α : Fin d) (g : TestFn4D), Function.support g ⊆ 𝒪' →
      (∀ u v : F.domain,
        ⟪(v : H), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : H)⟫_ℂ =
          ⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : H), A (u : H)⟫_ℂ) ∨
      (∀ u v : F.domain,
        ⟪(v : H), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : H)⟫_ℂ =
          -⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : H), A (u : H)⟫_ℂ)) :
    A = 0 := by
  have hdense := standardWightman_reeh_schlieder_star_cyclicity F h𝒪'_open h𝒪'_ne
  have hword : ∀ w : List (Bool × Fin d × TestFn4D), (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') →
      A (evalPureStarWord F.toPureWightmanField4D w : H) = 0 := by
    intro w hw
    induction w with
    | nil => exact hAΩ
    | cons p ps ih =>
      rcases p with ⟨b, α, g⟩
      have hps : A (evalPureStarWord F.toPureWightmanField4D ps : H) = 0 :=
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
      have hinner : ∀ v : F.domain,
          ⟪(v : H), A (pureFieldOrAdj F.toPureWightmanField4D b α g
            (evalPureStarWord F.toPureWightmanField4D ps) : H)⟫_ℂ = 0 := fun v => by
        rcases hcomm b α g (hw _ List.mem_cons_self) with hc | ha
        · rw [hc, hps, inner_zero_right]
        · rw [ha, hps, inner_zero_right, neg_zero]
      have hzero : ⟪A (pureFieldOrAdj F.toPureWightmanField4D b α g
          (evalPureStarWord F.toPureWightmanField4D ps) : H),
          A (pureFieldOrAdj F.toPureWightmanField4D b α g
          (evalPureStarWord F.toPureWightmanField4D ps) : H)⟫_ℂ = 0 :=
        congr_fun (Continuous.ext_on F.domain_dense (continuous_id.inner continuous_const)
          continuous_const fun v hv => hinner ⟨v, hv⟩) _
      exact inner_self_eq_zero.mp hzero
  have hspan : ∀ v ∈ Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪'),
      A v = 0 := fun v hv =>
    Submodule.span_induction (by rintro _ ⟨w, hw, rfl⟩; exact hword w hw) (map_zero A)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [map_smul, hx, smul_zero]) hv
  exact ContinuousLinearMap.ext fun ψ =>
    (isClosed_eq A.continuous continuous_const).closure_subset
      (closure_mono hspan (hdense.closure_eq.symm ▸ Set.mem_univ ψ))

private lemma pureFieldOrAdj_evalPureStarWord_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H)
    (hloc : PureStarOpSpacelikeComm F ∨ PureStarOpSpacelikeAnticomm F)
    {𝒪 𝒪' : Set Momentum} (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    (b : Bool) (α : Fin d) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : pureFieldOrAdj F b α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0)
    (w : List (Bool × Fin d × TestFn4D)) (hw : ∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') :
    pureFieldOrAdj F b α f (evalPureStarWord F w) = 0 := by
  induction w with
  | nil => exact hvac
  | cons p ps ih =>
    rcases p with ⟨b', β, g⟩
    have hsep : SpacelikeSeparated f g := fun x y hx hy =>
      hsp x (hsupp hx) y (hw _ List.mem_cons_self hy)
    simp only [evalPureStarWord]
    rcases hloc with hc | ha
    · rw [sub_eq_zero.mp (hc b b' α β f g hsep _),
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), map_zero]
    · rw [eq_neg_of_add_eq_zero_left (ha b b' α β f g hsep _),
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), map_zero, neg_zero]

/-- **General 4D Reeh–Schlieder Separability (Unbounded `*-Algebra` Field Operators):**
Under all-pair spacelike commutativity (`PureStarOpSpacelikeComm`) or anticommutativity
(`PureStarOpSpacelikeAnticomm`), for any regions `𝒪, 𝒪'` with `𝒪'` nonempty open and strictly
spacelike-separated from `𝒪`, any smeared field or adjoint operator `pureFieldOrAdj F b α f`
supported in `𝒪` that annihilates `F.Ω` vanishes identically on `F.domain`. -/
theorem standardWightman_reeh_schlieder_star_field_separability {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D ∨
            PureStarOpSpacelikeAnticomm F.toPureWightmanField4D)
    {𝒪 𝒪' : Set Momentum} (h𝒪'_open : IsOpen 𝒪') (h𝒪'_ne : 𝒪'.Nonempty)
    (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    (b : Bool) (α : Fin d) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) :
    pureFieldOrAdj F.toPureWightmanField4D b α f = 0 := by
  have hdense := standardWightman_reeh_schlieder_star_cyclicity F h𝒪'_open h𝒪'_ne
  have hsupp_conj : Function.support (conjTestFn f) ⊆ 𝒪 := fun x hx =>
    hsupp (by simpa [conjTestFn_apply] using hx)
  have hadj (u v : F.domain) :
      ⟪(pureFieldOrAdj F.toPureWightmanField4D b α f u : H), (v : H)⟫_ℂ =
        ⟪(u : H), (pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn f) v : H)⟫_ℂ := by
    cases b
    · exact F.field_adj_inner α f u v
    · have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
      have h := F.field_adj_inner α (conjTestFn f) v u
      rw [hcc] at h
      rw [← inner_conj_symm, ← inner_conj_symm (x := (u : H))]
      exact congr_arg (starRingEnd ℂ) h.symm
  have hvac_adj : pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
    apply Subtype.ext
    refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨w, hw, rfl⟩
    have hfw := pureFieldOrAdj_evalPureStarWord_zero F.toPureWightmanField4D hloc hsp b α hsupp hvac w hw
    have ha := hadj (evalPureStarWord F.toPureWightmanField4D w) ⟨F.Ω, F.Ω_mem_domain⟩
    rw [hfw, ZeroMemClass.coe_zero, inner_zero_left] at ha
    rw [← inner_conj_symm, ← ha, map_zero]
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_orth_dense_span hdense ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [hadj ψ (evalPureStarWord F.toPureWightmanField4D w),
    pureFieldOrAdj_evalPureStarWord_zero F.toPureWightmanField4D hloc hsp (!b) α hsupp_conj hvac_adj w hw,
    ZeroMemClass.coe_zero, inner_zero_right]

/-- **General 4D Reeh–Schlieder Separability from `PureOpSpacelikeComm ∨ PureOpSpacelikeAnticomm`:**
When `localPureFieldMonomials F Set.univ` (fields only) is globally cyclic and `𝒪'` is a nonempty
open region strictly spacelike-separated from `𝒪`, `F.fieldAdj α (conjTestFn f) Ω = 0` forces
`F.field α f = 0` on `F.domain` (using only `PureOpSpacelikeComm ∨ PureOpSpacelikeAnticomm`). -/
theorem standardWightman_reeh_schlieder_field_separability_of_pure_locality {d : ℕ}
    {ρ : SpinorRep d} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hloc : PureOpSpacelikeComm F.toPureWightmanField4D ∨
            PureOpSpacelikeAnticomm F.toPureWightmanField4D)
    (hpure_cyclic : Dense (Submodule.span ℂ
      (localPureFieldMonomials F.toPureWightmanField4D Set.univ) : Set H))
    {𝒪 𝒪' : Set Momentum} (h𝒪'_open : IsOpen 𝒪') (h𝒪'_ne : 𝒪'.Nonempty)
    (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    {α : Fin d} {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac_adj : F.fieldAdj α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0) :
    F.field α f = 0 := by
  have hdense := standardWightman_reeh_schlieder_pure_cyclicity F hpure_cyclic h𝒪'_open h𝒪'_ne
  have hsp_pair : ∀ g : TestFn4D, Function.support g ⊆ 𝒪' → SpacelikeSeparated g (conjTestFn f) :=
    fun g hg x y hx hy => by
      have hxy := hsp y (hsupp (by simpa [conjTestFn_apply] using hy)) x (hg hx)
      change minkNormSq (x - y) < 0
      rwa [show minkNormSq (x - y) = minkNormSq (y - x) by simp [minkNormSq_eq]; ring]
  have hkill : ∀ l : List (Fin d × TestFn4D), (∀ p ∈ l, Function.support p.2 ⊆ 𝒪') →
      F.fieldAdj α (conjTestFn f) (evalPureStarWord F.toPureWightmanField4D
        (l.map fun p => (false, p.1, p.2))) = 0 := by
    intro l hl
    induction l with
    | nil => exact hvac_adj
    | cons p ps ih =>
      simp only [List.map_cons, evalPureStarWord, pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte]
      rcases hloc with hc | ha
      · rw [(sub_eq_zero.mp (hc p.1 α p.2 (conjTestFn f) (hsp_pair p.2 (hl p List.mem_cons_self)) _)).symm,
          ih fun q hq => hl q (List.mem_cons_of_mem p hq), map_zero]
      · rw [eq_neg_of_add_eq_zero_right (ha p.1 α p.2 (conjTestFn f) (hsp_pair p.2 (hl p List.mem_cons_self)) _),
          ih fun q hq => hl q (List.mem_cons_of_mem p hq), map_zero, neg_zero]
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_orth_dense_span hdense ?_)
  rintro _ ⟨l, hl, rfl⟩
  rw [F.field_adj_inner α f ψ, hkill l hl, ZeroMemClass.coe_zero, inner_zero_right]

/-! ### Section 4: General 4D Reeh–Schlieder Master Theorem -/

/-- **General 4D Reeh–Schlieder Master Theorem from Standard Textbook Wightman Axioms:**
For every `F : StandardWightmanField4D ρ H` (assuming only SNAG forward-cone spectrum, invariant
vacuum, dense Poincaré-invariant domain, adjoint-paired covariant fields, weak Schwartz continuity
on `domain`, and global vacuum cyclicity of the field `*-algebra` over `TestFn4D`) and every
nonempty open spacetime region `𝒪 ⊆ ℝ⁴`:
1. **Local `*-Algebra` Cyclicity (fields and adjoints):**
   `localPureStarFieldMonomials F 𝒪` has dense span in `H` (zero `htemp` or `hglob_dense`
   hypotheses).
2. **Bounded-Operator Separability:** Any `A : H →L[ℂ] H` with `A Ω = 0` that weakly commutes or
   anticommutes with `𝒜*(𝒪)` on `F.domain` satisfies `A = 0`.
3. **Unbounded `*-Algebra` Field Separability:** Under all-pair spacelike commutativity or
   anticommutativity, if `𝒪'` is a nonempty open region strictly spacelike-separated from `𝒪`,
   then `pureFieldOrAdj F b α f Ω = 0 → pureFieldOrAdj F b α f = 0` on `F.domain` for every
   `f` supported in `𝒪`.
4. **Pure-Field Specialization (fields only):** If `localPureFieldMonomials F Set.univ` is globally
   cyclic, then `localPureFieldMonomials F 𝒪` has dense span in `H`; and under
   `PureOpSpacelikeComm ∨ PureOpSpacelikeAnticomm` with spacelike-separated nonempty open `𝒪'`,
   `F.fieldAdj α (conjTestFn f) Ω = 0 → F.field α f = 0` on `F.domain`. -/
theorem standardWightman_reeh_schlieder_master {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {𝒪 : Set Momentum} (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) : Set H) ∧
    (∀ A : H →L[ℂ] H, A F.Ω = 0 →
      (∀ (b : Bool) (α : Fin d) (g : TestFn4D), Function.support g ⊆ 𝒪 →
        (∀ u v : F.domain,
          ⟪(v : H), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : H)⟫_ℂ =
            ⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : H), A (u : H)⟫_ℂ) ∨
        (∀ u v : F.domain,
          ⟪(v : H), A (pureFieldOrAdj F.toPureWightmanField4D b α g u : H)⟫_ℂ =
            -⟪(pureFieldOrAdj F.toPureWightmanField4D (!b) α (conjTestFn g) v : H), A (u : H)⟫_ℂ)) →
      A = 0) ∧
    ((PureStarOpSpacelikeComm F.toPureWightmanField4D ∨
      PureStarOpSpacelikeAnticomm F.toPureWightmanField4D) →
      ∀ (𝒪' : Set Momentum), IsOpen 𝒪' → 𝒪'.Nonempty →
        (∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet) →
        ∀ (b : Bool) (α : Fin d) (f : TestFn4D), Function.support f ⊆ 𝒪 →
          pureFieldOrAdj F.toPureWightmanField4D b α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 →
          pureFieldOrAdj F.toPureWightmanField4D b α f = 0) ∧
    (Dense (Submodule.span ℂ (localPureFieldMonomials F.toPureWightmanField4D Set.univ) : Set H) →
      Dense (Submodule.span ℂ (localPureFieldMonomials F.toPureWightmanField4D 𝒪) : Set H) ∧
      ((PureOpSpacelikeComm F.toPureWightmanField4D ∨
        PureOpSpacelikeAnticomm F.toPureWightmanField4D) →
        ∀ (𝒪' : Set Momentum), IsOpen 𝒪' → 𝒪'.Nonempty →
          (∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet) →
          ∀ (α : Fin d) (f : TestFn4D), Function.support f ⊆ 𝒪 →
            F.fieldAdj α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 →
            F.field α f = 0)) :=
  ⟨standardWightman_reeh_schlieder_star_cyclicity F h𝒪_open h𝒪_ne,
   fun A hAΩ hcomm => standardWightman_reeh_schlieder_bounded_separability F h𝒪_open h𝒪_ne A hAΩ hcomm,
   fun hloc _ h𝒪'_open h𝒪'_ne hsp b α _ hsupp hvac =>
     standardWightman_reeh_schlieder_star_field_separability F hloc h𝒪'_open h𝒪'_ne hsp b α hsupp hvac,
   fun hpure =>
     ⟨standardWightman_reeh_schlieder_pure_cyclicity F hpure h𝒪_open h𝒪_ne,
      fun hloc _ h𝒪'_open h𝒪'_ne hsp _ _ hsupp hvac_adj =>
        standardWightman_reeh_schlieder_field_separability_of_pure_locality
          F hloc hpure h𝒪'_open h𝒪'_ne hsp hsupp hvac_adj⟩⟩

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
