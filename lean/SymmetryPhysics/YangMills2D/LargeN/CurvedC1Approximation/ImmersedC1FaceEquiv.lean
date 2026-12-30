/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1Subdivision

/-!
# Face-Orbit Bijection and Automatic Euler Formula for Immersed `C¹` Loops

Instantiates `permOrbit_subdivision` on `FineInscribedData.dartChain` to prove, for EVERY
`γ : GenericImmersedC1Loop` with `K ≥ 1` crossings and EVERY fine admissible inscribed polygon `P`:
1. Exact edge/dart partition of `P.Edge` by `D.fwdChain` (`edge_mem_fwdChain_unique`,
   `dartChain_nodup`, `dartChain_disjoint`, `dartChain_cover`).
2. Step and jump compatibility (`dartChain_step` via `P.φ_original_vertex` at degree-2 original
   vertices, `dartChain_jump` via `D.crossing_σ_match` and `γ.toPlaneGraph_σ_at_crossing` at
   degree-4 crossing vertices).
3. Canonical face bijection `D.faceEquiv : (γ.toPlaneGraph hne).Face ≃ P.toStraightLineGraph.Face`
   with exact flatMap orbit-list and cyclic-rotation identities.
4. **Automatic Euler's formula** `(K : ℤ) - (2 * K : ℤ) + (Nat.card (γ.toPlaneGraph hne).Face : ℤ) = 2`
   for `γ.toPlaneGraph hne` (`euler_planar_toPlaneGraph`).
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

namespace FineInscribedData

variable {γ : GenericImmersedC1Loop} {hne : γ.crossings ≠ []}
  {n : ℕ} {α : ℝ} {P : GenericPolygonalLoop}

/-! ### 1. Exact Edge/Dart Partition of `P.Edge` by `fwdChain` and `dartChain` -/

private lemma edge_ext {e₁ e₂ : P.Edge} (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨u₁, k₁⟩; rcases e₂ with ⟨u₂, k₂⟩
  dsimp only at h1 h2; subst h1; exact congrArg (Sigma.mk u₁) (Fin.ext h2)

lemma fwdChain_getElem_zero (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    (D.fwdChain r)[0]'(List.length_pos_iff.mpr (D.fwdChain_ne_nil r)) =
      (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) := rfl

lemma fwdChain_head (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    (D.fwdChain r).head (D.fwdChain_ne_nil r) =
      (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) := rfl

lemma fwdChain_getLast (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    (D.fwdChain r).getLast (D.fwdChain_ne_nil r) =
      (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
  unfold fwdChain; simp

lemma fwdChain_getElem_mid (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < D.arcSteps r) :
    (D.fwdChain r)[k]'(by rw [D.fwdChain_length]; omega) =
      (⟨⟨((D.crSeg r).1 + k) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩,
        ⟨0, Nat.succ_pos _⟩⟩, true) := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [fwdChain, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]

lemma fwdChain_getElem_last (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) :
    (D.fwdChain r)[D.arcSteps r]'(by rw [D.fwdChain_length]; omega) =
      (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
  have h := D.fwdChain_getLast r
  rw [List.getLast_eq_getElem] at h
  simpa only [D.fwdChain_length, Nat.add_sub_cancel] using h

lemma fwdChain_snd_true (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) {x : P.Edge × Bool} (hx : x ∈ D.fwdChain r) :
    x.2 = true := by
  unfold fwdChain at hx; simp at hx
  rcases hx with rfl | ⟨_, _, rfl⟩ | rfl <;> rfl

lemma mem_fwdChain_iff (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) (x : P.Edge × Bool) :
    x ∈ D.fwdChain r ↔
      x = (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < D.arcSteps r ∧
        x = (⟨⟨((D.crSeg r).1 + j) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩,
          ⟨0, Nat.succ_pos _⟩⟩, true)) ∨
      x = (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
  unfold fwdChain; simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩ | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j + 1, by omega, by have := (D.arcSteps_spec r).1; omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | ⟨j, hj1, hj2, rfl⟩ | rfl)
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨j - 1, by omega, ?_⟩)
      exact Prod.ext (edge_ext (Fin.ext (by simp [Nat.sub_add_cancel hj1])) rfl) rfl
    · exact Or.inr (Or.inr rfl)

lemma fwdChain_nodup (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) : (D.fwdChain r).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha : a.1 < D.arcSteps r + 1 := lt_of_lt_of_eq a.2 (D.fwdChain_length r)
  have hb : b.1 < D.arcSteps r + 1 := lt_of_lt_of_eq b.2 (D.fwdChain_length r)
  by_contra hne_ab
  have hlt : a.1 ≠ b.1 := fun h => hne_ab (Fin.ext h)
  -- Compare `seg` and `sub` indices for `0`, `1 ≤ k < L`, and `L`:
  have hget_seg : ∀ k : Fin (D.fwdChain r).length,
      ((D.fwdChain r)[k.1]'k.2).1.1 =
        ⟨((D.crSeg r).1 + k.1) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩ ∧
      ((D.fwdChain r)[k.1]'k.2).1.2.1 = if k.1 = 0 then 1 else 0 := by
    intro k
    have hk : k.1 < D.arcSteps r + 1 := lt_of_lt_of_eq k.2 (D.fwdChain_length r)
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, add_zero, Nat.mod_eq_of_lt (D.crSeg r).2]
      have h0 : (D.fwdChain r)[k.1]'k.2 =
          (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) := by
        simpa only [hk0] using D.fwdChain_getElem_zero r
      rw [h0]; exact ⟨rfl, rfl⟩
    · by_cases hkl : k.1 = D.arcSteps r
      · have hne0 : k.1 ≠ 0 := hk0
        simp only [hne0, ↓reduceIte]
        have hg := D.fwdChain_getElem_last r
        have h1 : ((D.fwdChain r)[k.1]'k.2) = (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
          simpa only [hkl] using hg
        rw [h1]; exact ⟨by rw [hkl, (D.arcSteps_spec r).2.2.2.2], rfl⟩
      · have hg := D.fwdChain_getElem_mid r (k := k.1) (by omega) (by omega)
        simp only [hk0, ↓reduceIte]; rw [hg]; exact ⟨rfl, rfl⟩
  have hseg_eq : (((D.crSeg r).1 + a.1) % P.numVertices) = (((D.crSeg r).1 + b.1) % P.numVertices) :=
    congrArg Fin.val ((hget_seg a).1.symm.trans ((congrArg (fun x : P.Edge × Bool => x.1.1) hab).trans (hget_seg b).1))
  have hsub_eq : (if a.1 = 0 then 1 else 0) = (if b.1 = 0 then 1 else 0) :=
    (hget_seg a).2.symm.trans ((congrArg (fun x : P.Edge × Bool => x.1.2.1) hab).trans (hget_seg b).2)
  have hsp := D.arcSteps_spec r
  -- `a.1 = 0 ↔ b.1 = 0`, so both `a.1, b.1 ∈ [1, arcSteps r]`, hence `|a.1 - b.1| < arcSteps r < m`!
  have ha0_iff : a.1 = 0 ↔ b.1 = 0 := by split_ifs at hsub_eq with h1 h2 <;> simp_all
  have ha_pos : 1 ≤ a.1 := by
    by_contra h0; have h1 : a.1 = 0 := by omega
    exact hlt (by have h2 : b.1 = 0 := ha0_iff.mp h1; omega)
  have hb_pos : 1 ≤ b.1 := by
    by_contra h0; have h1 : b.1 = 0 := by omega
    exact hlt (by have h2 : a.1 = 0 := ha0_iff.mpr h1; omega)
  have hmod : (a.1 : ℤ) ≡ (b.1 : ℤ) [ZMOD (P.numVertices : ℤ)] := by
    have h1 : (((D.crSeg r).1 + a.1 : ℕ) : ℤ) ≡ (((D.crSeg r).1 + b.1 : ℕ) : ℤ) [ZMOD (P.numVertices : ℤ)] := by
      exact_mod_cast hseg_eq
    push_cast at h1; exact Int.ModEq.add_left_cancel' (D.crSeg r).1 h1
  have hnat : a.1 % P.numVertices = b.1 % P.numVertices := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hlt hnat

/-- Every polygonal edge `e : P.Edge` appears in a UNIQUE `D.fwdChain r`. -/
lemma edge_mem_fwdChain_unique (D : FineInscribedData γ hne n α P) (e : P.Edge) :
    ∃! r : Fin (2 * γ.crossings.length), (e, true) ∈ D.fwdChain r := by
  rcases e with ⟨u, k⟩
  obtain ⟨⟨r₀, j₀⟩, hju, huniq⟩ := D.seg_partition u
  by_cases hj0 : j₀.1 = 0
  · have hu_eq : u = D.crSeg r₀ := by
      rw [← hju]; apply Fin.ext; simp [hj0, Nat.mod_eq_of_lt (D.crSeg r₀).2]
    have hk2 : k.1 < 2 := lt_of_lt_of_eq k.2 (by rw [hu_eq, D.numSub_crSeg])
    by_cases hk0 : k.1 = 0
    · -- `(⟨crSeg r₀, 0⟩, true)` is the LAST element of `fwdChain (finPrev r₀)`!
      refine ⟨finPrev D.h2K_pos r₀, ?_, ?_⟩
      · dsimp only; rw [D.mem_fwdChain_iff]; right; right; rw [finNext_finPrev]
        exact Prod.ext (edge_ext hu_eq hk0) rfl
      · intro r hr
        rcases (D.mem_fwdChain_iff r _).mp hr with h1 | ⟨j, hj1, hj2, h2⟩ | h3
        · exfalso; have := congrArg (fun x : P.Edge × Bool => x.1.2.1) h1; simp [hk0] at this
        · exfalso
          have hseg := congrArg (fun x : P.Edge × Bool => x.1.1) h2
          exact D.intermediate_uncrossed r hj1 hj2 r₀ (hseg.symm.trans hu_eq)
        · have hseg := congrArg (fun x : P.Edge × Bool => x.1.1) h3
          have heq_r : finNext D.h2K_pos r = r₀ := D.crSeg_injective (hseg.symm.trans hu_eq)
          rw [← finPrev_finNext D.h2K_pos r, heq_r]
    · -- `(⟨crSeg r₀, 1⟩, true)` is the FIRST element of `fwdChain r₀`!
      have hk1 : k.1 = 1 := by omega
      refine ⟨r₀, ?_, ?_⟩
      · dsimp only; rw [D.mem_fwdChain_iff]; left
        exact Prod.ext (edge_ext hu_eq hk1) rfl
      · intro r hr
        rcases (D.mem_fwdChain_iff r _).mp hr with h1 | ⟨_, _, _, h2⟩ | h3
        · exact D.crSeg_injective ((congrArg (fun x : P.Edge × Bool => x.1.1) h1).symm.trans hu_eq)
        · exfalso; have := congrArg (fun x : P.Edge × Bool => x.1.2.1) h2; simp [hk1] at this
        · exfalso; have := congrArg (fun x : P.Edge × Bool => x.1.2.1) h3; simp [hk1] at this
  · -- Intermediate uncrossed segment `1 ≤ j₀.1 < arcSteps r₀`: `k.1 = 0`, unique chain `r₀`!
    have huncr : ∀ q, u ≠ D.crSeg q := fun q => hju ▸ D.intermediate_uncrossed r₀ (by omega) j₀.2 q
    have hk0 : k.1 = 0 := by have := lt_of_lt_of_eq k.2 (D.numSub_uncrossed huncr); omega
    refine ⟨r₀, ?_, ?_⟩
    · dsimp only; rw [D.mem_fwdChain_iff]; right; left
      refine ⟨j₀.1, by omega, j₀.2, Prod.ext (edge_ext hju.symm hk0) rfl⟩
    · intro r hr
      rcases (D.mem_fwdChain_iff r _).mp hr with h1 | ⟨j, _, hj2, h2⟩ | h3
      · exfalso; exact huncr r (congrArg (fun x : P.Edge × Bool => x.1.1) h1)
      · have hseg : (⟨((D.crSeg r).1 + j) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩ : Fin P.numVertices) = u :=
          (congrArg (fun x : P.Edge × Bool => x.1.1) h2).symm
        exact congrArg Sigma.fst (huniq ⟨r, ⟨j, hj2⟩⟩ hseg)
      · exfalso; exact huncr (finNext D.h2K_pos r) (congrArg (fun x : P.Edge × Bool => x.1.1) h3)

lemma dartChain_nodup (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) : (D.dartChain d).Nodup := by
  rcases d with ⟨r, b⟩; cases b
  · dsimp only [dartChain]
    exact List.Nodup.map P.toStraightLineGraph.α.injective (List.nodup_reverse.mpr (D.fwdChain_nodup r))
  · exact D.fwdChain_nodup r

lemma dartChain_disjoint (D : FineInscribedData γ hne n α P)
    {d₁ d₂ : Fin (2 * γ.crossings.length) × Bool} (hne_d : d₁ ≠ d₂) :
    List.Disjoint (D.dartChain d₁) (D.dartChain d₂) := by
  intro x hx₁ hx₂
  rcases d₁ with ⟨r₁, b₁⟩; rcases d₂ with ⟨r₂, b₂⟩
  cases b₁ <;> cases b₂
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨y₂, hy₂, hα⟩
    have hy_eq : y₁ = y₂ := P.toStraightLineGraph.α.injective hα.symm
    rw [List.mem_reverse] at hy₁ hy₂; subst hy_eq
    have hy_t : y₁.2 = true := D.fwdChain_snd_true r₁ hy₁
    have hy_eq' : y₁ = (y₁.1, true) := Prod.ext rfl hy_t
    rw [hy_eq'] at hy₁ hy₂
    obtain ⟨_, _, hu⟩ := D.edge_mem_fwdChain_unique y₁.1
    exact hne_d (Prod.ext ((hu r₁ hy₁).trans (hu r₂ hy₂).symm) rfl)
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rw [List.mem_reverse] at hy₁
    have h1 := D.fwdChain_snd_true r₁ hy₁
    have h2 := D.fwdChain_snd_true r₂ hx₂
    change (!y₁.2) = true at h2; rw [h1] at h2; cases h2
  · dsimp only [dartChain] at hx₁ hx₂
    rcases List.mem_map.mp hx₂ with ⟨y₂, hy₂, rfl⟩
    rw [List.mem_reverse] at hy₂
    have h1 := D.fwdChain_snd_true r₁ hx₁
    have h2 := D.fwdChain_snd_true r₂ hy₂
    change (!y₂.2) = true at h1; rw [h2] at h1; cases h1
  · have hx_t : x.2 = true := D.fwdChain_snd_true r₁ hx₁
    have hx_eq : x = (x.1, true) := Prod.ext rfl hx_t
    rw [hx_eq] at hx₁ hx₂
    obtain ⟨_, _, hu⟩ := D.edge_mem_fwdChain_unique x.1
    exact hne_d (Prod.ext ((hu r₁ hx₁).trans (hu r₂ hx₂).symm) rfl)

lemma dartChain_cover (D : FineInscribedData γ hne n α P) (x : P.Edge × Bool) :
    ∃ d : Fin (2 * γ.crossings.length) × Bool, x ∈ D.dartChain d := by
  rcases x with ⟨e, b⟩
  obtain ⟨r, hr, _⟩ := D.edge_mem_fwdChain_unique e
  cases b
  · refine ⟨(r, false), ?_⟩
    dsimp only [dartChain]
    exact List.mem_map.mpr ⟨(e, true), List.mem_reverse.mpr hr, rfl⟩
  · exact ⟨(r, true), hr⟩

/-! ### 2. `φ`-Step Compatibility Inside Chains and `φ`-Jump Compatibility at Crossings -/

lemma fwdChain_step (D : FineInscribedData γ hne n α P)
    (r : Fin (2 * γ.crossings.length)) (k : ℕ) (hk : k + 1 < (D.fwdChain r).length) :
    P.toStraightLineGraph.φ ((D.fwdChain r)[k]'(by omega)) = (D.fwdChain r)[k + 1]'hk := by
  have hk_lt : k < D.arcSteps r := by rw [D.fwdChain_length] at hk; omega
  set m := P.numVertices
  set u : Fin m := ⟨((D.crSeg r).1 + (k + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩
  have hprev_u : P.prevIdx u = ⟨((D.crSeg r).1 + k) % m, Nat.mod_lt _ P.numVertices_pos⟩ := by
    apply Fin.ext; dsimp only [GenericPolygonalLoop.prevIdx, finPrev, u]
    have hmod : (((D.crSeg r).1 + (k + 1)) % m + m - 1) % m = ((D.crSeg r).1 + k) % m := by
      have hm_pos := P.numVertices_pos
      have h1 : (((D.crSeg r).1 + (k + 1)) % m + (m - 1)) % m = (((D.crSeg r).1 + (k + 1)) + (m - 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show ((D.crSeg r).1 + (k + 1)) % m + m - 1 = ((D.crSeg r).1 + (k + 1)) % m + (m - 1) by omega, h1,
        show (D.crSeg r).1 + (k + 1) + (m - 1) = (D.crSeg r).1 + k + m by omega, Nat.add_mod_right]
    exact hmod
  have hφ := (P.φ_original_vertex u).1
  have hleft : (D.fwdChain r)[k]'(by omega) =
      (⟨P.prevIdx u, ⟨P.numSub (P.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hp_eq : P.prevIdx u = D.crSeg r := by
        rw [hprev_u]; apply Fin.ext; simpa using Nat.mod_eq_of_lt (D.crSeg r).2
      have hsub_eq : P.numSub (P.prevIdx u) - 1 = 1 := by rw [hp_eq, D.numSub_crSeg]
      rw [D.fwdChain_getElem_zero]
      exact Prod.ext (edge_ext hp_eq.symm hsub_eq.symm) rfl
    · rw [D.fwdChain_getElem_mid r (by omega) hk_lt]
      have hsub1 : P.numSub (P.prevIdx u) = 1 :=
        D.numSub_uncrossed (fun q => hprev_u ▸ D.intermediate_uncrossed r (by omega) hk_lt q)
      have hsub_eq : P.numSub (P.prevIdx u) - 1 = 0 := by rw [hsub1]
      exact Prod.ext (edge_ext hprev_u.symm hsub_eq.symm) rfl
  have hright : (D.fwdChain r)[k + 1]'hk = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) := by
    by_cases hkl : k + 1 = D.arcSteps r
    · have hu_eq : u = D.crSeg (finNext D.h2K_pos r) := by
        dsimp only [u]; rw [hkl]; exact (D.arcSteps_spec r).2.2.2.2
      have hg := D.fwdChain_getElem_last r
      have h1 : (D.fwdChain r)[k + 1]'hk = (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
        simpa only [hkl] using hg
      rw [h1, hu_eq]
    · exact D.fwdChain_getElem_mid r (by omega) (by omega)
  rw [hleft, hright]; exact hφ

lemma dartChain_step (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) (k : ℕ) (hk : k + 1 < (D.dartChain d).length) :
    P.toStraightLineGraph.φ ((D.dartChain d)[k]'(by omega)) = (D.dartChain d)[k + 1]'hk := by
  rcases d with ⟨r, b⟩; cases b
  · simp only [dartChain, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    set L := D.fwdChain r
    have hlen : k + 1 < L.length := by simpa using hk
    have hidx : (L.reverse.map P.toStraightLineGraph.α)[k]'(by simp; omega) =
        P.toStraightLineGraph.α (L[L.length - 1 - k]'(by omega)) := by
      rw [List.getElem_map, List.getElem_reverse]
    have hidx1 : (L.reverse.map P.toStraightLineGraph.α)[k + 1]'hk =
        P.toStraightLineGraph.α (L[L.length - 1 - (k + 1)]'(by omega)) := by
      rw [List.getElem_map, List.getElem_reverse]
    rw [hidx, hidx1]
    set j := L.length - 1 - (k + 1)
    have hj : j + 1 < L.length := by omega
    have hstep := D.fwdChain_step r j hj
    have hj1 : L.length - 1 - k = j + 1 := by omega
    simp only [hj1]
    -- Since `G.φ d_j = d_{j+1}` at the degree-2 vertex `tgt d_j = src d_{j+1}`, `G.φ (G.α d_{j+1}) = G.α d_j`!
    -- Indeed `G.φ = G.σ * G.α`, and at degree-2 `G.σ` is an involution (`G.σ (G.σ x) = x`)!
    have hσ_inv : P.toStraightLineGraph.σ (L[j + 1]'hj) = P.toStraightLineGraph.α (L[j]'(by omega)) := by
      set u : Fin P.numVertices := (L[j + 1]'hj).1.1
      have hφ2 := (P.φ_original_vertex u).2
      -- Match `(L[j+1], true)` with `d_fwd` and `L[j]` with `d_prev`:
      have hLj1 : L[j + 1]'hj = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) := by
        by_cases hlast : j + 1 = D.arcSteps r
        · have h1 : (D.fwdChain r)[j + 1]'hj = (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true) := by
            simpa only [hlast] using D.fwdChain_getElem_last r
          have hs : (L[j + 1]'hj).1.2.1 = 0 := congrArg (fun x : P.Edge × Bool => x.1.2.1) h1
          have hb : (L[j + 1]'hj).2 = true := congrArg Prod.snd h1
          exact Prod.ext (edge_ext rfl hs) hb
        · have hlt : j + 1 < D.arcSteps r := by rw [D.fwdChain_length] at hj; omega
          have h1 := D.fwdChain_getElem_mid r (k := j + 1) (by omega) hlt
          have hs : (L[j + 1]'hj).1.2.1 = 0 := congrArg (fun x : P.Edge × Bool => x.1.2.1) h1
          have hb : (L[j + 1]'hj).2 = true := congrArg Prod.snd h1
          exact Prod.ext (edge_ext rfl hs) hb
      have hLj_eq : P.toStraightLineGraph.φ (L[j]'(by omega)) = (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true) :=
        hstep.trans hLj1
      have h1 := (P.φ_original_vertex u).1
      have hLj_is_prev : L[j]'(by omega) =
          (⟨P.prevIdx u, ⟨P.numSub (P.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true) :=
        P.toStraightLineGraph.φ.injective (hLj_eq.trans h1.symm)
      rw [hLj1, hLj_is_prev]
      exact hφ2
    change P.toStraightLineGraph.σ (P.toStraightLineGraph.α (P.toStraightLineGraph.α (L[j + 1]'hj))) = _
    have hαα : P.toStraightLineGraph.α (P.toStraightLineGraph.α (L[j + 1]'hj)) = L[j + 1]'hj := by
      cases h : L[j + 1]'hj with | mk e b => cases b <;> rfl
    rw [hαα]; exact hσ_inv
  · exact D.fwdChain_step r k hk

lemma dartChain_jump (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) :
    P.toStraightLineGraph.φ ((D.dartChain d).getLast (D.dartChain_ne_nil d)) =
      (D.dartChain ((γ.toPlaneGraph hne).φ d)).head (D.dartChain_ne_nil _) := by
  set Gγ := γ.toPlaneGraph hne
  set Gn := P.toStraightLineGraph
  -- Map each dart of `Gγ` to its outgoing endpoint dart at `Gγ.dartVertex d` in `Gn`:
  let outDart : Fin (2 * γ.crossings.length) × Bool → P.Edge × Bool := fun a =>
    (D.dartChain a).head (D.dartChain_ne_nil a)
  have hout_true : ∀ r, outDart (r, true) = (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) :=
    fun _ => rfl
  have hout_false : ∀ r, outDart (r, false) = (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, false) := fun r => by
    simp only [outDart, dartChain, Bool.false_eq_true, ↓reduceIte,
      List.head_map, List.head_reverse, D.fwdChain_getLast]; rfl
  have hlast_eq : ∀ a : Fin (2 * γ.crossings.length) × Bool,
      Gn.α ((D.dartChain a).getLast (D.dartChain_ne_nil a)) = outDart (Gγ.α a) := by
    intro ⟨r, b⟩; cases b
    · simp only [dartChain, Bool.false_eq_true, ↓reduceIte,
        List.getLast_map, List.getLast_reverse, D.fwdChain_head]
      exact (hout_true r).symm
    · simp only [dartChain, ↓reduceIte, D.fwdChain_getLast]; exact (hout_false r).symm
  -- Goal is `Gn.σ (Gn.α (last (dartChain d))) = outDart (Gγ.σ (Gγ.α d))`, i.e., `Gn.σ (outDart a) = outDart (Gγ.σ a)`!
  change Gn.σ (Gn.α ((D.dartChain d).getLast (D.dartChain_ne_nil d))) = outDart (Gγ.σ (Gγ.α d))
  rw [hlast_eq d]
  set a := Gγ.α d
  set v := Gγ.dartVertex a
  set c := γ.crossings[v.1]'v.2
  have hc : c ∈ γ.crossings := List.getElem_mem v.2
  have hD_ne : cross2 (γ.vel c.1) (γ.vel c.2) ≠ 0 := (γ.crossings_spec c hc).2.2.2.2
  set r₁ := γ.paramIdx ((γ.mem_crossingParams_iff c.1).mpr ⟨c, hc, Or.inl rfl⟩)
  set r₂ := γ.paramIdx ((γ.mem_crossingParams_iff c.2).mpr ⟨c, hc, Or.inr rfl⟩)
  set d1p : Fin (2 * γ.crossings.length) × Bool := (r₁, true)
  set d1m : Fin (2 * γ.crossings.length) × Bool := (finPrev D.h2K_pos r₁, false)
  set d2p : Fin (2 * γ.crossings.length) × Bool := (r₂, true)
  set d2m : Fin (2 * γ.crossings.length) × Bool := (finPrev D.h2K_pos r₂, false)
  have hσγ := γ.toPlaneGraph_σ_at_crossing hne v
  have hσn := D.crossing_σ_match v
  have ho1p : outDart d1p = (⟨D.crSeg r₁, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) := hout_true r₁
  have ho2p : outDart d2p = (⟨D.crSeg r₂, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) := hout_true r₂
  have ho1m : outDart d1m = (⟨D.crSeg r₁, ⟨0, Nat.succ_pos _⟩⟩, false) := by
    rw [hout_false, finNext_finPrev]
  have ho2m : outDart d2m = (⟨D.crSeg r₂, ⟨0, Nat.succ_pos _⟩⟩, false) := by
    rw [hout_false, finNext_finPrev]
  have ha_cases : a = d1p ∨ a = d2p ∨ a = d1m ∨ a = d2m := by
    have hv_a : Gγ.dartVertex a = v := rfl
    rcases a with ⟨e, b⟩; cases b
    · have hsp := γ.crossingIdx_spec (finNext D.h2K_pos e)
      change γ.crossingIdx (finNext D.h2K_pos e) = v at hv_a
      rw [hv_a] at hsp
      rcases hsp with h1 | h2
      · right; right; left; dsimp only [d1m]
        exact Prod.ext (by rw [← finPrev_finNext D.h2K_pos e, γ.tau_injective (h1.trans (γ.tau_paramIdx _).symm)]) rfl
      · right; right; right; dsimp only [d2m]
        exact Prod.ext (by rw [← finPrev_finNext D.h2K_pos e, γ.tau_injective (h2.trans (γ.tau_paramIdx _).symm)]) rfl
    · have hsp := γ.crossingIdx_spec e
      change γ.crossingIdx e = v at hv_a
      rw [hv_a] at hsp
      rcases hsp with h1 | h2
      · left
        exact Prod.ext (γ.tau_injective (h1.trans (γ.tau_paramIdx ((γ.mem_crossingParams_iff c.1).mpr ⟨c, hc, Or.inl rfl⟩)).symm)) rfl
      · right; left
        exact Prod.ext (γ.tau_injective (h2.trans (γ.tau_paramIdx ((γ.mem_crossingParams_iff c.2).mpr ⟨c, hc, Or.inr rfl⟩)).symm)) rfl
  rcases lt_or_gt_of_ne hD_ne with hneg | hpos
  · have h1 := hσγ.2 hneg; have h2 := hσn.2 hneg
    rcases ha_cases with ha | ha | ha | ha <;> rw [ha]
    · rw [h1.2.2.2, ho1p, ho2p]; exact h2.2.2.2
    · rw [h1.2.2.1, ho2p, ho1m]; exact h2.2.2.1
    · rw [h1.2.1, ho1m, ho2m]; exact h2.2.1
    · rw [h1.1, ho2m, ho1p]; exact h2.1
  · have h1 := hσγ.1 hpos; have h2 := hσn.1 hpos
    rcases ha_cases with ha | ha | ha | ha <;> rw [ha]
    · rw [h1.2.2.2, ho1p, ho2m]; exact h2.2.2.2
    · rw [h1.1, ho2p, ho1p]; exact h2.1
    · rw [h1.2.1, ho1m, ho2p]; exact h2.2.1
    · rw [h1.2.2.1, ho2m, ho1m]; exact h2.2.2.1

/-! ### 3. Canonical Face Bijection, Automatic Euler Formula, and Canonical-Walk Rotation -/

/-- Canonical face bijection `(γ.toPlaneGraph hne).Face ≃ P.toStraightLineGraph.Face` induced by
`permOrbit_subdivision`. -/
def faceEquiv (D : FineInscribedData γ hne n α P) :
    (γ.toPlaneGraph hne).Face ≃ P.toStraightLineGraph.Face :=
  Classical.choose (permOrbit_subdivision (γ.toPlaneGraph hne).φ P.toStraightLineGraph.φ
    D.dartChain D.dartChain_ne_nil D.dartChain_nodup (fun _ _ h => D.dartChain_disjoint h)
    D.dartChain_cover D.dartChain_step D.dartChain_jump)

lemma faceEquiv_spec (D : FineInscribedData γ hne n α P) :
    (∀ d, D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ d) =
      permOrbitMk P.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d))) ∧
    (∀ d, permOrbitList P.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) =
      (permOrbitList (γ.toPlaneGraph hne).φ d).flatMap D.dartChain) ∧
    (∀ d x, permOrbitMk P.toStraightLineGraph.φ x =
        permOrbitMk P.toStraightLineGraph.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) →
      ∃ A B, (permOrbitList (γ.toPlaneGraph hne).φ d).flatMap D.dartChain = A ++ B ∧
        permOrbitList P.toStraightLineGraph.φ x = B ++ A) :=
  Classical.choose_spec (permOrbit_subdivision (γ.toPlaneGraph hne).φ P.toStraightLineGraph.φ
    D.dartChain D.dartChain_ne_nil D.dartChain_nodup (fun _ _ h => D.dartChain_disjoint h)
    D.dartChain_cover D.dartChain_step D.dartChain_jump)

end FineInscribedData

/-- **Automatic Euler's Formula for `γ.toPlaneGraph hne`:**
for EVERY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` crossings,
`Nat.card (γ.toPlaneGraph hne).Face = K + 2`, hence
`(Fintype.card (Fin K) : ℤ) - (Fintype.card (Fin (2 * K)) : ℤ) + (Nat.card (γ.toPlaneGraph hne).Face : ℤ) = 2`! -/
theorem euler_planar_toPlaneGraph (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []) :
    Nat.card (γ.toPlaneGraph hne).Face = γ.crossings.length + 2 ∧
    (Fintype.card (Fin γ.crossings.length) : ℤ) - (Fintype.card (Fin (2 * γ.crossings.length)) : ℤ) +
      (Nat.card (γ.toPlaneGraph hne).Face : ℤ) = 2 := by
  set c_gap : ℝ := 1 / (2 * ((γ.crossingParams.length + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c_gap := by positivity
  obtain ⟨v_max, N₀, hv_max, hN₀, hgen⟩ := γ.exists_inscribedPolygon_generic hc_pos
  obtain ⟨_, _, α, _, _, hadm⟩ := γ.exists_admissible_shift N₀ (by omega)
  obtain ⟨P, hn_eq, hvert, hseg_inj, hcr_iff, hsign, hdist, hV, hE, hF⟩ := hgen N₀ le_rfl α hadm
  let D : γ.FineInscribedData hne N₀ α P :=
    { hn_eq, hvert, hseg_inj, hcr_iff, hsign, v_max, hv_max, hdist,
      hcard_V := hV, hcard_E := hE, hcard_F := hF }
  have hcard_F : Nat.card (γ.toPlaneGraph hne).Face = γ.crossings.length + 2 := by
    rw [Nat.card_congr D.faceEquiv, hF]
  exact ⟨hcard_F, by rw [Fintype.card_fin, Fintype.card_fin, hcard_F]; omega⟩

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
