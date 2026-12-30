/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Finite Torus Dual-Edge Combinatorics and Connected-Contour Counting

Pure finite combinatorics on the periodic grid `T²_N = Fin N × Fin N`:

1. **Dual edges & 4-way orientation partition (`DualEdge`, `dualEdgeOrient`, `exists_orient_subset`):**
   every dual-edge set `Γ` on `T²_N` has a single-orientation subset `Γ₀ ⊆ Γ` with
   `4 * Γ₀.card ≥ Γ.card`.
2. **Connected dual-edge counting (`card_connected_dual_le`):** via DFS spanning-tree closed walks,
   at most `64 ^ m` connected dual-edge subsets of size `m ≥ 1` contain a fixed dual edge `e₀`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped BigOperators

/-- An undirected dual edge separating two adjacent unit cells on `T²_N = Fin N × Fin N`.
`isVert = false` separates `(i, j)` and `(i + 1, j)`; `isVert = true` separates `(i, j)` and
`(i, j + 1)`. -/
@[ext]
structure DualEdge (N : ℕ) where
  isVert : Bool
  base : Fin N × Fin N
  deriving DecidableEq

instance instFintypeDualEdge (N : ℕ) : Fintype (DualEdge N) :=
  Fintype.ofEquiv (Bool × (Fin N × Fin N))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.isVert, e.base)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Successor mod `N` on `Fin N`. -/
def finSuccMod {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i)⟩

/-- Predecessor mod `N` on `Fin N`. -/
def finPredMod {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i)⟩

/-- First adjacent cell of a dual edge on `T²_N`. -/
def DualEdge.cellA {N : ℕ} (e : DualEdge N) : Fin N × Fin N := e.base

/-- Second adjacent cell of a dual edge on `T²_N`. -/
def DualEdge.cellB {N : ℕ} (e : DualEdge N) : Fin N × Fin N :=
  if e.isVert then (e.base.1, finSuccMod e.base.2) else (finSuccMod e.base.1, e.base.2)

/-- The 4-way domino orientation partition of `DualEdge N`:
`0` = even-col horizontal, `1` = odd-col horizontal, `2` = even-row vertical, `3` = odd-row vertical. -/
def dualEdgeOrient {N : ℕ} (e : DualEdge N) : Fin 4 :=
  if !e.isVert then
    if e.base.1.1 % 2 = 0 then 0 else 1
  else
    if e.base.2.1 % 2 = 0 then 2 else 3

/-- Pigeonhole orientation selection: any dual-edge set `Γ` has a single-orientation subset `Γ₀ ⊆ Γ`
with `4 * Γ₀.card ≥ Γ.card`. -/
theorem exists_orient_subset {N : ℕ} (Γ : Finset (DualEdge N)) :
    ∃ o : Fin 4, Γ.card ≤ 4 * (Γ.filter fun e => dualEdgeOrient e = o).card := by
  have hsum : ∑ o : Fin 4, (Γ.filter fun e => dualEdgeOrient e = o).card = Γ.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun e ha hb =>
      hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
    congr 1; ext e; simp
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [Fin.sum_univ_four] at hsum
  omega

/-- The two dual-lattice endpoints of a dual edge on `T²_N`. -/
def dualVert {N : ℕ} (e : DualEdge N) (b : Bool) : Fin N × Fin N :=
  if e.isVert then
    if b then (finSuccMod e.base.1, finSuccMod e.base.2) else (e.base.1, finSuccMod e.base.2)
  else
    if b then (finSuccMod e.base.1, finSuccMod e.base.2) else (finSuccMod e.base.1, e.base.2)

/-- Two dual edges on `T²_N` are adjacent iff they share a dual-lattice vertex. -/
def DualEdgeAdj {N : ℕ} (e₁ e₂ : DualEdge N) : Prop :=
  ∃ b₁ b₂ : Bool, dualVert e₁ b₁ = dualVert e₂ b₂

instance instDecidableRelDualEdgeAdj (N : ℕ) : DecidableRel (@DualEdgeAdj N) :=
  fun _ _ => inferInstanceAs (Decidable (∃ _ _ : Bool, _))

theorem dualEdgeAdj_refl {N : ℕ} (e : DualEdge N) : DualEdgeAdj e e := ⟨false, false, rfl⟩

theorem dualEdgeAdj_symm {N : ℕ} {e₁ e₂ : DualEdge N} (h : DualEdgeAdj e₁ e₂) : DualEdgeAdj e₂ e₁ :=
  let ⟨b₁, b₂, heq⟩ := h; ⟨b₂, b₁, heq.symm⟩

/-- Explicit enumeration of the 4 dual edges incident to a dual vertex `v` on `T²_N`. -/
def dualVertEdge {N : ℕ} (v : Fin N × Fin N) (d : Fin 4) : DualEdge N :=
  match d.1 with
  | 0 => ⟨false, (finPredMod v.1, v.2)⟩
  | 1 => ⟨false, (finPredMod v.1, finPredMod v.2)⟩
  | 2 => ⟨true, (v.1, finPredMod v.2)⟩
  | _ => ⟨true, (finPredMod v.1, finPredMod v.2)⟩

private lemma finPredMod_finSuccMod {N : ℕ} (i : Fin N) : finPredMod (finSuccMod i) = i := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
  ext; dsimp [finPredMod, finSuccMod]
  have hi := i.2
  by_cases h1 : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 + N - 1 = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = N := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- Explicit 8-element neighborhood parametrization covering all `DualEdgeAdj e e'`. -/
def dualEdgeNbr {N : ℕ} (e : DualEdge N) (d : Fin 8) : DualEdge N :=
  dualVertEdge (dualVert e (decide (4 ≤ d.1))) ⟨d.1 % 4, Nat.mod_lt _ (by omega)⟩

theorem exists_dualEdgeNbr_of_adj {N : ℕ} {e₁ e₂ : DualEdge N} (h : DualEdgeAdj e₁ e₂) :
    ∃ d : Fin 8, dualEdgeNbr e₁ d = e₂ := by
  rcases h with ⟨b₁, b₂, heq⟩
  have hcover : ∀ (v : Fin N × Fin N) (e : DualEdge N) (b : Bool), dualVert e b = v →
      ∃ k : Fin 4, dualVertEdge v k = e := fun v e b hvb => by
    subst hvb; rcases e with ⟨iv, ⟨x, y⟩⟩
    cases iv <;> cases b
    · refine ⟨0, ?_⟩; ext <;> simp [dualVertEdge, dualVert, finPredMod_finSuccMod]
    · refine ⟨1, ?_⟩; ext <;> simp [dualVertEdge, dualVert, finPredMod_finSuccMod]
    · refine ⟨2, ?_⟩; ext <;> simp [dualVertEdge, dualVert, finPredMod_finSuccMod]
    · refine ⟨3, ?_⟩; ext <;> simp [dualVertEdge, dualVert, finPredMod_finSuccMod]
  obtain ⟨k, hk⟩ := hcover (dualVert e₁ b₁) e₂ b₂ heq.symm
  cases b₁
  · refine ⟨⟨k.1, by omega⟩, ?_⟩
    dsimp only [dualEdgeNbr]
    have hlt : ¬ (4 ≤ k.1) := by omega
    simp only [hlt, decide_false, Nat.mod_eq_of_lt k.2]; exact hk
  · refine ⟨⟨k.1 + 4, by omega⟩, ?_⟩
    dsimp only [dualEdgeNbr]
    have hge : 4 ≤ k.1 + 4 := by omega
    have hmod : (k.1 + 4) % 4 = k.1 := by omega
    simp only [hge, decide_true, hmod]; exact hk

/-- Connectedness of a finite dual-edge set `Γ` on `T²_N` via `DualEdgeAdj` paths inside `Γ`. -/
def IsConnectedDual {N : ℕ} (Γ : Finset (DualEdge N)) : Prop :=
  ∀ e₁ ∈ Γ, ∀ e₂ ∈ Γ, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ DualEdgeAdj a b) e₁ e₂

/-- Boundary of a cell set `S ⊆ T²_N`: dual edges with one cell in `S` and one cell outside `S`. -/
def torusBoundary {N : ℕ} (S : Finset (Fin N × Fin N)) : Finset (DualEdge N) :=
  Finset.univ.filter fun e => decide (e.cellA ∈ S) ≠ decide (e.cellB ∈ S)

private lemma exists_closed_walk_of_connected {N : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → ∀ (Γ : Finset (DualEdge N)) (e₀ : DualEdge N),
      e₀ ∈ Γ → Γ.card = m → IsConnectedDual Γ →
      ∃ w : ℕ → DualEdge N,
        w 0 = e₀ ∧ w (2 * (m - 1)) = e₀ ∧
        (∀ i < 2 * (m - 1), DualEdgeAdj (w i) (w (i + 1))) ∧
        (∀ i ≤ 2 * (m - 1), w i ∈ Γ) ∧
        (∀ e ∈ Γ, ∃ i ≤ 2 * (m - 1), w i = e) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m' ih =>
    intro _ Γ e₀ he₀ hcard hconn
    by_cases hm' : m' = 0
    · subst hm'
      refine ⟨fun _ => e₀, rfl, rfl, fun _ hi => by omega, fun _ _ => he₀, fun e he => ?_⟩
      have hsingle : Γ = {e₀} := Finset.card_eq_one.mp hcard |>.elim fun x hx => by
        subst hx; rw [Finset.mem_singleton.mp he₀]
      rw [hsingle, Finset.mem_singleton] at he
      exact ⟨0, le_rfl, he.symm⟩
    · have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm'
      classical
      let R : DualEdge N → DualEdge N → Prop := fun a b => a ∈ Γ ∧ b ∈ Γ ∧ DualEdgeAdj a b
      have hreach_rt : ∀ e, Relation.ReflTransGen R e₀ e →
          ∃ k : ℕ, ∃ p : ℕ → DualEdge N, p 0 = e₀ ∧ p k = e ∧ ∀ i < k, R (p i) (p (i + 1)) := by
        intro e hrt
        induction hrt with
        | refl => exact ⟨0, fun _ => e₀, rfl, rfl, fun _ h => by omega⟩
        | @tail b c _ hbc ihp =>
          obtain ⟨k, p, hp0, hpk, hstep⟩ := ihp
          refine ⟨k + 1, fun i => if i ≤ k then p i else c, by simp [hp0], by simp, fun i hi => ?_⟩
          by_cases hik : i < k
          · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]; exact hstep i hik
          · have heqi : i = k := by omega
            rw [heqi]; simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, hpk]; exact hbc
      have hreach : ∀ e ∈ Γ, ∃ k : ℕ, ∃ p : ℕ → DualEdge N,
          p 0 = e₀ ∧ p k = e ∧ ∀ i < k, R (p i) (p (i + 1)) := fun e he => hreach_rt e (hconn e₀ he₀ e he)
      let dist : DualEdge N → ℕ := fun e =>
        if he : e ∈ Γ then Nat.find (hreach e he) else 0
      obtain ⟨u, huΓ, hu_max⟩ := Γ.exists_max_image dist ⟨e₀, he₀⟩
      have hdu_pos : 0 < dist u := by
        have hne : (Γ.erase e₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem he₀, hcard]; omega
        obtain ⟨v, hv⟩ := hne
        have hvΓ : v ∈ Γ := Finset.mem_of_mem_erase hv
        have hve0 : v ≠ e₀ := Finset.ne_of_mem_erase hv
        have hdv : 0 < dist v := by
          dsimp only [dist]; rw [dif_pos hvΓ]
          by_contra h0; have h0' : Nat.find (hreach v hvΓ) = 0 := by omega
          obtain ⟨p, hp0, hpv, _⟩ := Nat.find_spec (hreach v hvΓ)
          rw [h0', hp0] at hpv; exact hve0 hpv.symm
        exact lt_of_lt_of_le hdv (hu_max v hvΓ)
      have hu_ne : u ≠ e₀ := fun heq => by
        rw [heq] at hdu_pos; dsimp only [dist] at hdu_pos; rw [dif_pos he₀] at hdu_pos
        have h0 : Nat.find (hreach e₀ he₀) ≤ 0 := Nat.find_min' (hreach e₀ he₀)
          ⟨fun _ => e₀, rfl, rfl, fun _ h => by omega⟩
        omega
      let Γ' := Γ.erase u
      have he₀' : e₀ ∈ Γ' := Finset.mem_erase.mpr ⟨hu_ne.symm, he₀⟩
      have hcard' : Γ'.card = m' := by rw [Finset.card_erase_of_mem huΓ, hcard]; omega
      have hconn' : IsConnectedDual Γ' := by
        have hto0 : ∀ v ∈ Γ', Relation.ReflTransGen (fun a b => a ∈ Γ' ∧ b ∈ Γ' ∧ DualEdgeAdj a b) e₀ v := fun v hv' => by
          have hvΓ : v ∈ Γ := Finset.mem_of_mem_erase hv'
          have hvu : v ≠ u := Finset.ne_of_mem_erase hv'
          obtain ⟨p, hp0, hpv, hstep⟩ := Nat.find_spec (hreach v hvΓ)
          set k := Nat.find (hreach v hvΓ)
          have hp_mem : ∀ i ≤ k, p i ∈ Γ' := fun i hi => by
            have hiΓ : p i ∈ Γ := by
              by_cases h0 : i = 0
              · subst h0; rwa [hp0]
              · exact (hstep (i - 1) (by omega)).2.1 |> fun h => by rwa [show i - 1 + 1 = i by omega] at h
            refine Finset.mem_erase.mpr ⟨fun hpu => ?_, hiΓ⟩
            by_cases hik : i = k
            · subst hik; rw [hpv] at hpu; exact hvu hpu
            · have hdu_le : dist u ≤ i := by
                dsimp only [dist]; rw [dif_pos huΓ]
                exact Nat.find_min' (hreach u huΓ) ⟨p, hp0, hpu, fun j hj => hstep j (by omega)⟩
              have hdv_eq : dist v = k := by dsimp only [dist]; rw [dif_pos hvΓ]
              have := hu_max v hvΓ
              omega
          have hwalk : ∀ i ≤ k, Relation.ReflTransGen (fun a b => a ∈ Γ' ∧ b ∈ Γ' ∧ DualEdgeAdj a b) e₀ (p i) := by
            intro i; induction i with
            | zero => intro _; rw [hp0]
            | succ j ihj =>
              intro hj
              exact (ihj (by omega)).tail ⟨hp_mem j (by omega), hp_mem (j + 1) hj, (hstep j (by omega)).2.2⟩
          rw [← hpv]; exact hwalk k le_rfl
        intro e₁ he₁ e₂ he₂
        have hsym : ∀ a b, Relation.ReflTransGen (fun x y => x ∈ Γ' ∧ y ∈ Γ' ∧ DualEdgeAdj x y) a b →
            Relation.ReflTransGen (fun x y => x ∈ Γ' ∧ y ∈ Γ' ∧ DualEdgeAdj x y) b a := fun a b h => by
          induction h with
          | refl => exact .refl
          | tail _ hxy ihs => exact .head ⟨hxy.2.1, hxy.1, dualEdgeAdj_symm hxy.2.2⟩ ihs
        exact (hsym e₀ e₁ (hto0 e₁ he₁)).trans (hto0 e₂ he₂)
      obtain ⟨pu, hpu0, hpu_end, hpu_step⟩ := Nat.find_spec (hreach u huΓ)
      set ku := Nat.find (hreach u huΓ)
      have hku_pos : 1 ≤ ku := by
        have : dist u = ku := by dsimp only [dist]; rw [dif_pos huΓ]
        omega
      let v := pu (ku - 1)
      have hv_ne : v ≠ u := fun heq => by
        have hlt : ku ≤ ku - 1 := Nat.find_min' (hreach u huΓ) ⟨pu, hpu0, heq, fun j hj => hpu_step j (by omega)⟩
        omega
      have hvΓ' : v ∈ Γ' := Finset.mem_erase.mpr ⟨hv_ne, (hpu_step (ku - 1) (by omega)).1⟩
      have hvu_adj : DualEdgeAdj v u := by
        have := (hpu_step (ku - 1) (by omega)).2.2
        rwa [show ku - 1 + 1 = ku by omega, hpu_end] at this
      obtain ⟨w', hw'0, hw'end, hw'step, hw'mem, hw'cov⟩ := ih hm'_pos Γ' e₀ he₀' hcard' hconn'
      obtain ⟨t, ht_le, hwt⟩ := hw'cov v hvΓ'
      let w : ℕ → DualEdge N := fun i =>
        if i ≤ t then w' i
        else if i = t + 1 then u
        else w' (i - 2)
      refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [w]; rw [if_pos (Nat.zero_le t), hw'0]
      · dsimp only [w]
        have h1 : ¬ (2 * (m' + 1 - 1) ≤ t) := by omega
        have h2 : ¬ (2 * (m' + 1 - 1) = t + 1) := by omega
        rw [if_neg h1, if_neg h2, show 2 * (m' + 1 - 1) - 2 = 2 * (m' - 1) by omega, hw'end]
      · intro i hi
        dsimp only [w]
        by_cases h1 : i < t
        · rw [if_pos (by omega), if_pos (by omega)]; exact hw'step i (by omega)
        · by_cases h2 : i = t
          · subst h2; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, hwt]; exact hvu_adj
          · by_cases h3 : i = t + 1
            · subst h3; rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
                show t + 1 + 1 - 2 = t by omega, hwt]; exact dualEdgeAdj_symm hvu_adj
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                show i + 1 - 2 = (i - 2) + 1 by omega]
              exact hw'step (i - 2) (by omega)
      · intro i hi; dsimp only [w]
        split_ifs with h1 h2
        · exact Finset.mem_of_mem_erase (hw'mem i (by omega))
        · exact huΓ
        · exact Finset.mem_of_mem_erase (hw'mem (i - 2) (by omega))
      · intro e he
        by_cases heu : e = u
        · subst heu; refine ⟨t + 1, by omega, ?_⟩; dsimp only [w]; rw [if_neg (by omega), if_pos rfl]
        · obtain ⟨j, hj_le, hwj⟩ := hw'cov e (Finset.mem_erase.mpr ⟨heu, he⟩)
          by_cases hjt : j ≤ t
          · exact ⟨j, by omega, by dsimp only [w]; rw [if_pos hjt, hwj]⟩
          · exact ⟨j + 2, by omega, by dsimp only [w]; rw [if_neg (by omega), if_neg (by omega), show j + 2 - 2 = j by omega, hwj]⟩

open Classical in
/-- **Connected Dual-Edge Counting Bound:**
for every `e₀ : DualEdge N` and `m ≥ 1`, at most `64 ^ m` connected dual-edge subsets of size `m`
contain `e₀`. -/
theorem card_connected_dual_le {N : ℕ} (e₀ : DualEdge N) {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun Γ : Finset (DualEdge N) =>
      e₀ ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ).card ≤ 64 ^ m := by
  let walkOf : (Fin (2 * (m - 1)) → Fin 8) → ℕ → DualEdge N := fun code i =>
    Nat.rec e₀ (fun k prev => if hk : k < 2 * (m - 1) then dualEdgeNbr prev (code ⟨k, hk⟩) else prev) i
  let decode : (Fin (2 * (m - 1)) → Fin 8) → Finset (DualEdge N) := fun code =>
    (Finset.range (2 * (m - 1) + 1)).image (walkOf code)
  have hsub : (Finset.univ.filter fun Γ : Finset (DualEdge N) =>
      e₀ ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ) ⊆ Finset.univ.image decode := by
    intro Γ hΓ
    rcases (Finset.mem_filter.mp hΓ).2 with ⟨he₀, hcard, hconn⟩
    obtain ⟨w, hw0, _, hwstep, hwmem, hwcov⟩ := exists_closed_walk_of_connected m hm Γ e₀ he₀ hcard hconn
    choose d hd using fun i : Fin (2 * (m - 1)) => exists_dualEdgeNbr_of_adj (hwstep i.1 i.2)
    have hweq : ∀ i ≤ 2 * (m - 1), walkOf d i = w i := by
      intro i; induction i with
      | zero => intro _; exact hw0.symm
      | succ k ihk =>
        intro hk
        change (if hk' : k < 2 * (m - 1) then dualEdgeNbr (walkOf d k) (d ⟨k, hk'⟩) else walkOf d k) = w (k + 1)
        rw [dif_pos (by omega), ihk (by omega)]
        exact hd ⟨k, by omega⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
    ext e; simp only [decode, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [hweq i (by omega)]; exact hwmem i (by omega)
    · intro he; obtain ⟨i, hi, rfl⟩ := hwcov e he
      exact ⟨i, by omega, hweq i hi⟩
  calc (Finset.univ.filter fun Γ : Finset (DualEdge N) =>
        e₀ ∈ Γ ∧ Γ.card = m ∧ IsConnectedDual Γ).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * (m - 1)) → Fin 8)).card := Finset.card_image_le
    _ = 8 ^ (2 * (m - 1)) := by simp [Fintype.card_pi]
    _ = 64 ^ (m - 1) := by rw [pow_mul]; norm_num
    _ ≤ 64 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

end SymmetryPhysics.QFT2D.Phi42D
