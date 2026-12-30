/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterWick
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterPolymerBridge

/-!
# Single-Square Faà di Bruno Expansion and Shifted Wick Decomposition

Proves the exact Faà di Bruno formula for iterated partial derivatives of a single-square
quartic Boltzmann weight `bulkW M m Λ₀ lam Δ` and the unified two-term variance-shift expansion
of `wick4Deriv r (v + h) t`:

1. **Derivatives of `W_4` (`wick4Deriv`, `hasDerivAt_wick4Deriv`, `coordDeriv_bulkW`):**
   `wick4Deriv r` vanishes for `r ≥ 5` and satisfies `HasDerivAt (wick4Deriv r c) (wick4Deriv (r + 1) c t) t`.
2. **Combinatorial partitions of degree `≤ 4` (`FaaPart`, `faaPartList`, `faaPartList_length_le`):**
   each `P ∈ faaPartList d` assigns `Fin d` surjectively onto `Fin P.nVert` with block sizes
   `1 ≤ P.deg v ≤ 4`, and `(faaPartList d).length ≤ Nat.factorial d`.
3. **Single-square Faà di Bruno formula (`iterCoordDeriv_bulkW_eq_faaSum`):**
   expands `iterCoordDeriv (List.ofFn zs) (bulkW Δ) φ` into `bulkW Δ φ` times a sum over
   `P ∈ faaPartList d` of unconstrained vertex-site products `∏ v, ∑ x ∈ Δ, ...`.
4. **Unified two-term shift expansion (`wick4Deriv_shift_split`):**
   for `1 ≤ r ≤ 4`, expands `wick4Deriv r (v + h) t` into two `v`-Wick terms with
   `|shiftCoeff r b| ≤ 24` and `r + shiftWickDeg r b + shiftHPow r b ≤ 4`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Single-Square Vertex Weight and Boltzmann Derivative -/

/-- Single-site quartic vertex factor `(-lam) * δ² * W_4^{(r)}(G_free(0), φ x)`. -/
def sqVertWeight (M : ℕ) (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    (r : ℕ) (x : ↥(unionUnitSquares M Λ₀)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  (-lam) * ((M : ℝ)⁻¹) ^ 2 * wick4Deriv r (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x)

theorem differentiableAt_sqVertWeight (M : ℕ) (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    (r : ℕ) (x : ↥(unionUnitSquares M Λ₀)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    DifferentiableAt ℝ (sqVertWeight M m lam r x) φ :=
  (differentiableAt_wick4Deriv_eval r _ x φ).const_mul _

theorem coordDeriv_sqVertWeight (M : ℕ) (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    (r : ℕ) (x z : ↥(unionUnitSquares M Λ₀)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv z (sqVertWeight M m lam r x) φ =
      if z = x then sqVertWeight M m lam (r + 1) x φ else 0 := by
  unfold sqVertWeight
  rw [coordDeriv_const_mul (differentiableAt_wick4Deriv_eval r _ x φ),
    coordDeriv_wick4Deriv_eval]
  split_ifs <;> ring

theorem coordDeriv_bulkW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (Δ : ℤ × ℤ) {z : ↥(unionUnitSquares M Λ₀)} (hz : sqOf M z.1 = Δ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv z (bulkW M m Λ₀ lam Δ) φ =
      bulkW M m Λ₀ lam Δ φ * sqVertWeight M m lam 1 z φ := by
  have hsq_diff : DifferentiableAt ℝ (fun ψ => -lam * sqActionHD M m Λ₀ Δ ψ) φ :=
    (((isSmoothPoly_sqActionHD M m Λ₀ Δ).const_mul (-lam)).contDiff 1).differentiable (by decide) φ
  unfold bulkW
  rw [coordDeriv_exp hsq_diff,
    coordDeriv_const_mul (((isSmoothPoly_sqActionHD M m Λ₀ Δ).contDiff 1).differentiable (by decide) φ)]
  unfold sqActionHD
  rw [coordDeriv_const_mul (DifferentiableAt.fun_sum fun x _ => by
    by_cases hx : sqOf M x.1 = Δ
    · simp_rw [if_pos hx]; exact differentiableAt_wick4Deriv_eval 0 _ x φ
    · simp_rw [if_neg hx]; exact differentiableAt_const 0)]
  have hcd_sum : coordDeriv z (fun ψ : ↥(unionUnitSquares M Λ₀) → ℝ =>
      ∑ x : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0) φ =
      ∑ x : ↥(unionUnitSquares M Λ₀), coordDeriv z (fun ψ =>
        if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0) φ :=
    coordDeriv_finsetSum Finset.univ
      (F := fun x ψ => if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0)
      (fun x _ => by
        by_cases hx : sqOf M x.1 = Δ
        · simp_rw [if_pos hx]; exact differentiableAt_wick4Deriv_eval 0 _ x φ
        · simp_rw [if_neg hx]; exact differentiableAt_const 0) z
  rw [hcd_sum]
  have hsum : (∑ x : ↥(unionUnitSquares M Λ₀),
      coordDeriv z (fun ψ => if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (ψ x) else 0) φ) =
      wick4Deriv 1 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ z) := by
    rw [Finset.sum_eq_single z]
    · simp_rw [if_pos hz]
      have h := coordDeriv_wick4Deriv_eval 0 (freeLatticeGreen (M : ℝ)⁻¹ m 0) z z φ
      simpa [wick4Deriv] using h
    · intro x _ hxz
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]
        have h := coordDeriv_wick4Deriv_eval 0 (freeLatticeGreen (M : ℝ)⁻¹ m 0) x z φ
        simpa [wick4Deriv, hxz.symm] using h
      · simp_rw [if_neg hx]; unfold coordDeriv; simp
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [hsum]; unfold sqVertWeight; ring

/-! ### 2. Combinatorial Degree-`≤ 4` Partitions (`FaaPart`, `faaPartList`) -/

/-- A surjective assignment of `Fin d` into `Fin nVert` with block sizes `1 ≤ deg v ≤ 4`. -/
structure FaaPart (d : ℕ) where
  nVert : ℕ
  assign : Fin d → Fin nVert
  deg_pos : ∀ v : Fin nVert, 1 ≤ (Finset.univ.filter fun a : Fin d => assign a = v).card
  deg_le_four : ∀ v : Fin nVert, (Finset.univ.filter fun a : Fin d => assign a = v).card ≤ 4

/-- Block size (number of tree-edge incidences) at vertex `v` of `P : FaaPart d`. -/
def FaaPart.deg {d : ℕ} (P : FaaPart d) (v : Fin P.nVert) : ℕ :=
  (Finset.univ.filter fun a : Fin d => P.assign a = v).card

theorem FaaPart.sum_deg {d : ℕ} (P : FaaPart d) :
    ∑ v : Fin P.nVert, P.deg v = d := by
  unfold FaaPart.deg
  have h := Finset.card_eq_sum_card_fiberwise (f := P.assign) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

theorem FaaPart.nVert_le {d : ℕ} (P : FaaPart d) : P.nVert ≤ d := by
  calc P.nVert = ∑ _v : Fin P.nVert, (1 : ℕ) := by simp
    _ ≤ ∑ v : Fin P.nVert, P.deg v := Finset.sum_le_sum fun v _ => P.deg_pos v
    _ = d := P.sum_deg

/-- Empty partition of `Fin 0`. -/
def faaPartEmpty : FaaPart 0 where
  nVert := 0
  assign := Fin.elim0
  deg_pos := fun v => Fin.elim0 v
  deg_le_four := fun v => Fin.elim0 v

/-- Extend `P : FaaPart d` to `FaaPart (d + 1)` by placing `Fin.last d` in a new singleton vertex. -/
def FaaPart.addNew {d : ℕ} (P : FaaPart d) : FaaPart (d + 1) where
  nVert := P.nVert + 1
  assign := Fin.snoc (α := fun _ => Fin (P.nVert + 1)) (fun a => (P.assign a).castSucc) (Fin.last P.nVert)
  deg_pos := fun v => by
    by_cases hv : v = Fin.last P.nVert
    · subst hv
      exact Finset.card_pos.mpr ⟨Fin.last d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · have hvlt : v.1 < P.nVert := lt_of_le_of_ne (Fin.is_le v) (fun h => hv (Fin.ext h))
      have hveq : v = (⟨v.1, hvlt⟩ : Fin P.nVert).castSucc := Fin.ext rfl
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (P.deg_pos ⟨v.1, hvlt⟩)
      exact Finset.card_pos.mpr ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.snoc_castSucc, hveq, (Finset.mem_filter.mp ha).2]⟩⟩
  deg_le_four := fun v => by
    by_cases hv : v = Fin.last P.nVert
    · subst hv
      have hfilt : Finset.univ.filter (fun a : Fin (d + 1) =>
          Fin.snoc (α := fun _ => Fin (P.nVert + 1)) (fun x => (P.assign x).castSucc) (Fin.last P.nVert) a =
            Fin.last P.nVert) = {Fin.last d} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases ha : a = Fin.last d
        · subst ha; simp
        · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun h => ha (Fin.ext h))
          have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
          rw [haeq, Fin.snoc_castSucc]
          exact ⟨fun h => absurd h (Fin.castSucc_ne_last _), fun h => absurd h (Fin.castSucc_ne_last _)⟩
      rw [hfilt, Finset.card_singleton]; omega
    · have hvlt : v.1 < P.nVert := lt_of_le_of_ne (Fin.is_le v) (fun h => hv (Fin.ext h))
      have hveq : v = (⟨v.1, hvlt⟩ : Fin P.nVert).castSucc := Fin.ext rfl
      have hcard : (Finset.univ.filter (fun a : Fin (d + 1) =>
          Fin.snoc (α := fun _ => Fin (P.nVert + 1)) (fun x => (P.assign x).castSucc) (Fin.last P.nVert) a = v)).card =
          P.deg ⟨v.1, hvlt⟩ := by
        unfold FaaPart.deg
        symm
        refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Fin.snoc_castSucc, hveq, (Finset.mem_filter.mp ha).2]⟩
        · intro a _ b _ h; exact Fin.castSucc_injective _ h
        · intro a ha
          have ha_ne : a ≠ Fin.last d := fun h => hv (by simpa [h] using (Finset.mem_filter.mp ha).2.symm)
          have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun h => ha_ne (Fin.ext h))
          have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
          have hmem := (Finset.mem_filter.mp ha).2
          rw [haeq, Fin.snoc_castSucc, hveq] at hmem
          exact ⟨⟨a.1, halt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_injective _ hmem⟩, haeq.symm⟩
      rw [hcard]; exact P.deg_le_four ⟨v.1, hvlt⟩

theorem FaaPart.addNew_deg_last {d : ℕ} (P : FaaPart d) :
    P.addNew.deg (Fin.last P.nVert) = 1 := by
  unfold FaaPart.deg FaaPart.addNew; dsimp only
  have hfilt : Finset.univ.filter (fun a : Fin (d + 1) =>
      Fin.snoc (α := fun _ => Fin (P.nVert + 1)) (fun x => (P.assign x).castSucc) (Fin.last P.nVert) a =
        Fin.last P.nVert) = {Fin.last d} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases ha : a = Fin.last d
    · subst ha; simp
    · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun h => ha (Fin.ext h))
      have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
      rw [haeq, Fin.snoc_castSucc]
      exact ⟨fun h => absurd h (Fin.castSucc_ne_last _), fun h => absurd h (Fin.castSucc_ne_last _)⟩
  rw [hfilt, Finset.card_singleton]

theorem FaaPart.addNew_deg_castSucc {d : ℕ} (P : FaaPart d) (v : Fin P.nVert) :
    P.addNew.deg v.castSucc = P.deg v := by
  unfold FaaPart.deg FaaPart.addNew; dsimp only
  symm
  refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.snoc_castSucc, (Finset.mem_filter.mp ha).2]⟩
  · intro a _ b _ h; exact Fin.castSucc_injective _ h
  · intro a ha
    have ha_ne : a ≠ Fin.last d := fun h => Fin.castSucc_ne_last v (by simpa [h] using (Finset.mem_filter.mp ha).2.symm)
    have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun h => ha_ne (Fin.ext h))
    have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
    have hmem := (Finset.mem_filter.mp ha).2
    rw [haeq, Fin.snoc_castSucc] at hmem
    exact ⟨⟨a.1, halt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_injective _ hmem⟩, haeq.symm⟩

private theorem card_filter_snoc_eq {d n : ℕ} (f : Fin d → Fin n) (v₀ v : Fin n) :
    (Finset.univ.filter (fun a : Fin (d + 1) =>
        Fin.snoc (α := fun _ => Fin n) f v₀ a = v)).card =
      (Finset.univ.filter (fun a : Fin d => f a = v)).card + if v = v₀ then 1 else 0 := by
  have hsplit : Finset.univ.filter (fun a : Fin (d + 1) =>
        Fin.snoc (α := fun _ => Fin n) f v₀ a = v) =
      (Finset.univ.filter (fun a : Fin d => f a = v)).image Fin.castSucc ∪
        if v = v₀ then {Fin.last d} else ∅ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    by_cases ha : a = Fin.last d
    · subst ha; simp only [Fin.snoc_last]
      constructor
      · intro h; right; rw [if_pos h.symm]; exact Finset.mem_singleton_self _
      · rintro (⟨b, _, hb⟩ | h)
        · exact absurd hb (Fin.castSucc_ne_last b)
        · by_cases hvv : v = v₀
          · exact hvv.symm
          · rw [if_neg hvv] at h; exact (Finset.notMem_empty _ h).elim
    · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun h => ha (Fin.ext h))
      have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
      rw [haeq, Fin.snoc_castSucc]
      constructor
      · intro h; left; exact ⟨⟨a.1, halt⟩, h, rfl⟩
      · rintro (⟨b, hb, hba⟩ | h)
        · rwa [Fin.castSucc_injective _ hba] at hb
        · by_cases hvv : v = v₀
          · rw [if_pos hvv, Finset.mem_singleton] at h; exact absurd h (Fin.castSucc_ne_last _)
          · rw [if_neg hvv] at h; exact (Finset.notMem_empty _ h).elim
  have hdisj : Disjoint ((Finset.univ.filter (fun a : Fin d => f a = v)).image Fin.castSucc)
      (if v = v₀ then {Fin.last d} else ∅) := by
    split_ifs
    · rw [Finset.disjoint_singleton_right]; simp [Fin.castSucc_ne_last]
    · exact Finset.disjoint_empty_right _
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
  split_ifs <;> simp

/-- Extend `P : FaaPart d` to `FaaPart (d + 1)` by joining `Fin.last d` into an existing vertex `v`
with `P.deg v < 4`. -/
def FaaPart.addTo {d : ℕ} (P : FaaPart d) (v₀ : Fin P.nVert) (hv₀ : P.deg v₀ < 4) : FaaPart (d + 1) where
  nVert := P.nVert
  assign := Fin.snoc (α := fun _ => Fin P.nVert) P.assign v₀
  deg_pos := fun v => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (P.deg_pos v)
    exact Finset.card_pos.mpr ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.snoc_castSucc]; exact (Finset.mem_filter.mp ha).2⟩⟩
  deg_le_four := fun v => by
    rw [card_filter_snoc_eq]
    by_cases hvv : v = v₀
    · subst hvv; rw [if_pos rfl]; exact hv₀
    · rw [if_neg hvv, add_zero]; exact P.deg_le_four v

theorem FaaPart.addTo_deg {d : ℕ} (P : FaaPart d) (v₀ : Fin P.nVert) (hv₀ : P.deg v₀ < 4)
    (v : Fin P.nVert) :
    (P.addTo v₀ hv₀).deg v = P.deg v + if v = v₀ then 1 else 0 :=
  card_filter_snoc_eq P.assign v₀ v

/-- List of all Faà di Bruno partitions of `Fin d` into nonempty blocks of size `≤ 4`. -/
def faaPartList : (d : ℕ) → List (FaaPart d)
  | 0 => [faaPartEmpty]
  | d + 1 => (faaPartList d).flatMap fun P =>
      P.addNew :: (List.finRange P.nVert).filterMap fun v =>
        if hv : P.deg v < 4 then some (P.addTo v hv) else none

theorem faaPartList_length_le : ∀ d : ℕ, (faaPartList d).length ≤ Nat.factorial d
  | 0 => by simp [faaPartList]
  | d + 1 => by
    simp only [faaPartList, List.length_flatMap, Nat.factorial_succ]
    have hstep : ∀ P ∈ faaPartList d,
        (P.addNew :: (List.finRange P.nVert).filterMap fun v =>
          if hv : P.deg v < 4 then some (P.addTo v hv) else none).length ≤ d + 1 := fun P _ => by
      simp only [List.length_cons]
      have hfm : ((List.finRange P.nVert).filterMap fun v =>
          if hv : P.deg v < 4 then some (P.addTo v hv) else none).length ≤ (List.finRange P.nVert).length :=
        List.length_filterMap_le _ _
      rw [List.length_finRange] at hfm
      have := P.nVert_le; omega
    calc ((faaPartList d).map fun P => (P.addNew :: (List.finRange P.nVert).filterMap fun v =>
            if hv : P.deg v < 4 then some (P.addTo v hv) else none).length).sum
        ≤ ((faaPartList d).map fun _ => d + 1).sum := by
          have haux : ∀ (L : List (FaaPart d)), (∀ P ∈ L, (P.addNew :: (List.finRange P.nVert).filterMap fun v =>
              if hv : P.deg v < 4 then some (P.addTo v hv) else none).length ≤ d + 1) →
              (L.map fun P => (P.addNew :: (List.finRange P.nVert).filterMap fun v =>
                if hv : P.deg v < 4 then some (P.addTo v hv) else none).length).sum ≤
                (L.map fun _ => d + 1).sum := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a l ih =>
              intro hs
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hs a (List.mem_cons_self ..))
                (ih fun P hP => hs P (List.mem_cons_of_mem _ hP))
          exact haux (faaPartList d) hstep
      _ = (faaPartList d).length * (d + 1) := by simp
      _ ≤ d.factorial * (d + 1) := Nat.mul_le_mul_right _ (faaPartList_length_le d)
      _ = (d + 1) * d.factorial := Nat.mul_comm _ _

/-! ### 3. Exact Single-Square Faà di Bruno Formula -/

/-- Vertex-summed weight of a single block `v` of partition `P : FaaPart d` for site tuple `zs`. -/
def faaVertTerm (M : ℕ) (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ) (Δ : ℤ × ℤ)
    {d : ℕ} (zs : Fin d → ↥(unionUnitSquares M Λ₀)) (P : FaaPart d) (v : Fin P.nVert)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∑ x : ↥(unionUnitSquares M Λ₀),
    if sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs a = x then
      sqVertWeight M m lam (P.deg v) x φ
    else 0

private theorem differentiableAt_faaVertTerm (M : ℕ) (m : ℝ) {Λ₀ : Finset (ℤ × ℤ)} (lam : ℝ)
    (Δ : ℤ × ℤ) {d : ℕ} (zs : Fin d → ↥(unionUnitSquares M Λ₀)) (P : FaaPart d) (v : Fin P.nVert)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    DifferentiableAt ℝ (faaVertTerm M m lam Δ zs P v) φ := by
  unfold faaVertTerm
  refine DifferentiableAt.fun_sum fun x _ => ?_
  by_cases h : sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs a = x
  · simp_rw [if_pos h]; exact differentiableAt_sqVertWeight M m lam (P.deg v) x φ
  · simp_rw [if_neg h]; exact differentiableAt_const 0

private theorem differentiableAt_listSum {ι α : Type*} [Fintype ι]
    (L : List α) (F : α → (ι → ℝ) → ℝ) (φ : ι → ℝ)
    (hF : ∀ a ∈ L, DifferentiableAt ℝ (F a) φ) :
    DifferentiableAt ℝ (fun ψ => (L.map fun a => F a ψ).sum) φ := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact differentiableAt_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a (List.mem_cons_self ..)).add (ih fun b hb => hF b (List.mem_cons_of_mem _ hb))

private theorem coordDeriv_listSum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (L : List α) (F : α → (ι → ℝ) → ℝ) (z : ι) (φ : ι → ℝ)
    (hF : ∀ a ∈ L, DifferentiableAt ℝ (F a) φ) :
    coordDeriv z (fun ψ => (L.map fun a => F a ψ).sum) φ =
      (L.map fun a => coordDeriv z (F a) φ).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; unfold coordDeriv; simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [coordDeriv_add (hF a (List.mem_cons_self ..))
      (differentiableAt_listSum l F φ fun b hb => hF b (List.mem_cons_of_mem _ hb)),
      ih fun b hb => hF b (List.mem_cons_of_mem _ hb)]

/-- **Single-Square Faà di Bruno Formula (`iterCoordDeriv_bulkW_eq_faaSum`):**
for any `d` sites `zs : Fin d → ↥Ω₀` all lying in unit square `Δ`,
`iterCoordDeriv (List.ofFn zs) (bulkW Δ) φ` equals `bulkW Δ φ` times the sum over `P ∈ faaPartList d`
of `∏ v : Fin P.nVert, faaVertTerm ... zs P v φ`. -/
theorem iterCoordDeriv_bulkW_eq_faaSum (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (Δ : ℤ × ℤ) :
    ∀ (d : ℕ) (zs : Fin d → ↥(unionUnitSquares M Λ₀)),
      (∀ a : Fin d, sqOf M (zs a).1 = Δ) →
      ∀ φ : ↥(unionUnitSquares M Λ₀) → ℝ,
        iterCoordDeriv (List.ofFn zs) (bulkW M m Λ₀ lam Δ) φ =
          bulkW M m Λ₀ lam Δ φ *
            ((faaPartList d).map fun P => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs P v φ).sum
  | 0, zs, _, φ => by simp [faaPartList, faaPartEmpty, iterCoordDeriv]
  | d + 1, zs, hzs, φ => by
    let zs' : Fin d → ↥(unionUnitSquares M Λ₀) := fun a => zs a.castSucc
    let z : ↥(unionUnitSquares M Λ₀) := zs (Fin.last d)
    have hzΔ : sqOf M z.1 = Δ := hzs (Fin.last d)
    have hofFn : List.ofFn zs = List.ofFn zs' ++ [z] := List.ofFn_succ_last (f := zs)
    rw [hofFn, iterCoordDeriv_append]
    change coordDeriv z (iterCoordDeriv (List.ofFn zs') (bulkW M m Λ₀ lam Δ)) φ = _
    have hIH : iterCoordDeriv (List.ofFn zs') (bulkW M m Λ₀ lam Δ) =
        fun ψ => bulkW M m Λ₀ lam Δ ψ *
          ((faaPartList d).map fun P => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v ψ).sum :=
      funext fun ψ => iterCoordDeriv_bulkW_eq_faaSum M m Λ₀ lam Δ d zs' (fun a => hzs a.castSucc) ψ
    rw [hIH]
    have hW_diff : DifferentiableAt ℝ (bulkW M m Λ₀ lam Δ) φ :=
      DifferentiableAt.exp ((((isSmoothPoly_sqActionHD M m Λ₀ Δ).const_mul (-lam)).contDiff 1).differentiable (by decide) φ)
    have hprod_diff : ∀ P : FaaPart d,
        DifferentiableAt ℝ (fun ψ => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v ψ) φ := fun P => by
      have haux : ∀ (s : Finset (Fin P.nVert)),
          DifferentiableAt ℝ (fun ψ => ∏ v ∈ s, faaVertTerm M m lam Δ zs' P v ψ) φ := fun s => by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (differentiableAt_faaVertTerm M m lam Δ zs' P a φ).mul ih
      exact haux Finset.univ
    have hsum_diff : DifferentiableAt ℝ
        (fun ψ => ((faaPartList d).map fun P => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v ψ).sum) φ :=
      differentiableAt_listSum (faaPartList d) _ φ fun P _ => hprod_diff P
    rw [coordDeriv_mul hW_diff hsum_diff, coordDeriv_bulkW M m Λ₀ lam Δ hzΔ φ,
      coordDeriv_listSum (faaPartList d) _ z φ fun P _ => hprod_diff P,
      mul_assoc, ← mul_add]
    congr 1
    -- For each `P : FaaPart d`, match `sqVertWeight 1 z * prod P + coordDeriv z (prod P)` to `P.addNew` + `P.addTo`s
    have hterm_P : ∀ P : FaaPart d,
        sqVertWeight M m lam 1 z φ * (∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v φ) +
          coordDeriv z (fun ψ => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v ψ) φ =
        ((P.addNew :: (List.finRange P.nVert).filterMap fun v =>
          if hv : P.deg v < 4 then some (P.addTo v hv) else none).map fun P' =>
            ∏ v : Fin P'.nVert, faaVertTerm M m lam Δ zs P' v φ).sum := fun P => by
      simp only [List.map_cons, List.sum_cons]
      congr 1
      · -- `P.addNew` term
        change _ = ∏ v : Fin (P.nVert + 1), faaVertTerm M m lam Δ zs P.addNew v φ
        rw [Fin.prod_univ_castSucc (n := P.nVert), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun v _ => ?_
          unfold faaVertTerm
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : (sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs' a = x) ↔
              (sqOf M x.1 = Δ ∧ ∀ a : Fin (d + 1), P.addNew.assign a = v.castSucc → zs a = x) := by
            refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h a ha => ?_⟩
            · by_cases hal : a = Fin.last d
              · subst hal; simp [FaaPart.addNew] at ha
                exact absurd ha.symm (Fin.castSucc_ne_last v)
              · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun he => hal (Fin.ext he))
                have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
                rw [haeq] at ha ⊢
                simp only [FaaPart.addNew, Fin.snoc_castSucc, Fin.castSucc_inj] at ha
                exact h ⟨a.1, halt⟩ ha
            · exact h a.castSucc (by simp [FaaPart.addNew, ha])
          split_ifs with h1 h2 h3
          · rw [P.addNew_deg_castSucc v]
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h3) h1
          · rfl
        · unfold faaVertTerm
          rw [Finset.sum_eq_single z]
          · have hcond : sqOf M z.1 = Δ ∧ ∀ a : Fin (d + 1), P.addNew.assign a = Fin.last P.nVert → zs a = z := by
              refine ⟨hzΔ, fun a ha => ?_⟩
              by_cases hal : a = Fin.last d
              · subst hal; rfl
              · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun he => hal (Fin.ext he))
                have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
                rw [haeq] at ha; simp only [FaaPart.addNew, Fin.snoc_castSucc] at ha
                exact absurd ha (Fin.castSucc_ne_last _)
            rw [if_pos hcond, P.addNew_deg_last]
          · intro x _ hxz
            refine if_neg fun h => hxz (h.2 (Fin.last d) (by simp [FaaPart.addNew])).symm
          · intro h; exact absurd (Finset.mem_univ z) h
      · -- `P.addTo v hv` terms
        rw [coordDeriv_finsetProd Finset.univ _ z φ fun v _ => differentiableAt_faaVertTerm M m lam Δ zs' P v φ]
        have hderiv_v : ∀ v : Fin P.nVert,
            coordDeriv z (faaVertTerm M m lam Δ zs' P v) φ *
              ∏ u ∈ Finset.univ.erase v, faaVertTerm M m lam Δ zs' P u φ =
            if hv : P.deg v < 4 then
              ∏ u : Fin (P.addTo v hv).nVert, faaVertTerm M m lam Δ zs (P.addTo v hv) u φ
            else 0 := fun v => by
          have hcd_v : coordDeriv z (faaVertTerm M m lam Δ zs' P v) φ =
              ∑ x : ↥(unionUnitSquares M Λ₀),
                if sqOf M x.1 = Δ ∧ (∀ a : Fin d, P.assign a = v → zs' a = x) ∧ z = x then
                  sqVertWeight M m lam (P.deg v + 1) x φ
                else 0 := by
            unfold faaVertTerm
            rw [coordDeriv_finsetSum Finset.univ (F := fun x ψ =>
              if sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs' a = x then
                sqVertWeight M m lam (P.deg v) x ψ else 0) (fun x _ => by
              by_cases hc : sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs' a = x
              · simp_rw [if_pos hc]; exact differentiableAt_sqVertWeight M m lam (P.deg v) x φ
              · simp_rw [if_neg hc]; exact differentiableAt_const 0)]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hc : sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = v → zs' a = x
            · simp_rw [if_pos hc]
              rw [coordDeriv_sqVertWeight]
              by_cases hzx : z = x
              · rw [if_pos hzx, if_pos ⟨hc.1, hc.2, hzx⟩]
              · rw [if_neg hzx, if_neg fun h => hzx h.2.2]
            · simp_rw [if_neg hc]
              have hnot : ¬ (sqOf M x.1 = Δ ∧ (∀ a : Fin d, P.assign a = v → zs' a = x) ∧ z = x) :=
                fun h => hc ⟨h.1, h.2.1⟩
              rw [if_neg hnot]; unfold coordDeriv; simp
          by_cases hv : P.deg v < 4
          · rw [dif_pos hv]
            change _ = ∏ u : Fin P.nVert, faaVertTerm M m lam Δ zs (P.addTo v hv) u φ
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
            congr 1
            · rw [hcd_v]; unfold faaVertTerm
              refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : (sqOf M x.1 = Δ ∧ (∀ a : Fin d, P.assign a = v → zs' a = x) ∧ z = x) ↔
                  (sqOf M x.1 = Δ ∧ ∀ a : Fin (d + 1), (P.addTo v hv).assign a = v → zs a = x) := by
                refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ a ha => ?_, fun h => ⟨fun a ha => ?_, ?_⟩⟩
                · by_cases hal : a = Fin.last d
                  · subst hal; exact h2
                  · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun he => hal (Fin.ext he))
                    have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
                    rw [haeq] at ha ⊢
                    simp only [FaaPart.addTo, Fin.snoc_castSucc] at ha
                    exact h1 ⟨a.1, halt⟩ ha
                · exact h a.castSucc (by simp [FaaPart.addTo, ha])
                · exact h (Fin.last d) (by simp [FaaPart.addTo])
              split_ifs with h1 h2 h3
              · rw [P.addTo_deg v hv v, if_pos rfl]
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h3) h1
              · rfl
            · refine Finset.prod_congr rfl fun u hu => ?_
              have huv : u ≠ v := (Finset.mem_erase.mp hu).1
              unfold faaVertTerm
              refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : (sqOf M x.1 = Δ ∧ ∀ a : Fin d, P.assign a = u → zs' a = x) ↔
                  (sqOf M x.1 = Δ ∧ ∀ a : Fin (d + 1), (P.addTo v hv).assign a = u → zs a = x) := by
                refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h a ha => ?_⟩
                · by_cases hal : a = Fin.last d
                  · subst hal; simp [FaaPart.addTo] at ha; exact absurd ha.symm huv
                  · have halt : a.1 < d := lt_of_le_of_ne (Fin.is_le a) (fun he => hal (Fin.ext he))
                    have haeq : a = (⟨a.1, halt⟩ : Fin d).castSucc := Fin.ext rfl
                    rw [haeq] at ha ⊢
                    simp only [FaaPart.addTo, Fin.snoc_castSucc] at ha
                    exact h ⟨a.1, halt⟩ ha
                · exact h a.castSucc (by simp [FaaPart.addTo, ha])
              split_ifs with h1 h2 h3
              · rw [P.addTo_deg v hv u, if_neg huv, add_zero]
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h3) h1
              · rfl
          · rw [dif_neg hv]
            have hdeg4 : P.deg v = 4 := le_antisymm (P.deg_le_four v) (Nat.le_of_not_lt hv)
            have h0 : coordDeriv z (faaVertTerm M m lam Δ zs' P v) φ = 0 := by
              rw [hcd_v]; refine Finset.sum_eq_zero fun x _ => ?_
              split_ifs
              · rw [hdeg4]; simp [sqVertWeight, wick4Deriv]
              · rfl
            rw [h0, zero_mul]
        rw [Finset.sum_congr rfl fun v _ => hderiv_v v]
        have hsum_finRange : ∀ (L : List (Fin P.nVert)),
            ((L.filterMap fun v => if hv : P.deg v < 4 then some (P.addTo v hv) else none).map
              fun P' => ∏ u : Fin P'.nVert, faaVertTerm M m lam Δ zs P' u φ).sum =
            (L.map fun v => if hv : P.deg v < 4 then
              ∏ u : Fin (P.addTo v hv).nVert, faaVertTerm M m lam Δ zs (P.addTo v hv) u φ else 0).sum := by
          intro L; induction L with
          | nil => simp
          | cons v l ih =>
            by_cases hv : P.deg v < 4 <;> simp [hv, ih]
        rw [hsum_finRange (List.finRange P.nVert)]
        rw [← Fin.sum_univ_def]
    -- Combine `hterm_P` across `faaPartList d`
    have hcombine : ∀ (L : List (FaaPart d)),
        sqVertWeight M m lam 1 z φ * (L.map fun P => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v φ).sum +
          (L.map fun P => coordDeriv z (fun ψ => ∏ v : Fin P.nVert, faaVertTerm M m lam Δ zs' P v ψ) φ).sum =
        ((L.flatMap fun P => P.addNew :: (List.finRange P.nVert).filterMap fun v =>
          if hv : P.deg v < 4 then some (P.addTo v hv) else none).map fun P' =>
            ∏ v : Fin P'.nVert, faaVertTerm M m lam Δ zs P' v φ).sum := fun L => by
      induction L with
      | nil => simp
      | cons P l ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        have h1 := hterm_P P
        simp only [List.map_cons, List.sum_cons] at h1
        linarith
    exact hcombine (faaPartList d)

end

end SymmetryPhysics.QFT2D.Phi42D
