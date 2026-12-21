/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoGroupLattice3DBase

/-!
# 3+1D Discrete Abelian 2-Group Lattice Gauge Theory on `T³(Lx, Ly, Lz)`: Cohomology & Sector Count

Proves the complete cohomological classification of 2-group flat bundles on `T³(Lx, Ly, Lz)`
(`Lx, Ly, Lz ≥ 2`) for `(G = ℤ₂³, A = ℤ₂, β_c)`:

1. **Exact Solvability of `d₂ b = f`:** Proves `∑ q, d₂ b q = 0` and constructs `bSol f` solving
   `d₂ (bSol f) = f` whenever `∑ q, f q = 0`.
2. **Exact Second Cohomology `H²(T³; ℤ₂) ≃ ℤ₂³`:** Constructs the 3 surface holonomies `hol2`,
   canonical representative `canonFlat2`, and explicit 4-step 1-cochain gauge fixing `gaugePot2`
   proving `w = canonFlat2 (hol2 w) + d₁ (gaugePot2 w)` for every 2-cocycle `w` (`d₂ w = 0`).
3. **Global Postnikov Obstruction & Gauge-Fixing Shift `zetaFix`:** Proves
   `∑ q, betaCube c g q = c * detMat (hol1Mat g)` (`(∃ b, IsFlat2G c g b) ↔ c * detMat (hol1Mat g) = 0`)
   and proves that under every vertex gauge shift `S_{v, i}^c`, `hol2 (b + zetaFix c g)` shifts
   exactly by `deltaV v (0, 0, 0) • shiftVec c (hol1Mat g) i`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.ToricCode3DZN

section Cohomology2AndObstruction
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-! ### 1. Global 3-Cube Sum Identity and Solvability of `d₂ b = f` -/

private lemma sum_zmod_add_shift {L : ℕ} [NeZero L] (f : ZMod L → ZMod 2) :
    ∑ t : ZMod L, (f (t + 1) - f t) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ t : ZMod L, f (t + 1)) = ∑ t : ZMod L, f t :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [h, sub_self]

/-- **Global 3-Cube Sum Identity:** `∑ q, d₂ b q = 0` for every 2-cochain `b` on `T³`. -/
theorem sum_d2_eq_zero (b : C2 Lx Ly Lz) : ∑ q : Q Lx Ly Lz, d2 b q = 0 := by
  unfold d2; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ c : V Lx Ly Lz, b (step μ c, μ)) = ∑ c : V Lx Ly Lz, b (c, μ) :=
    Fintype.sum_equiv ⟨step μ, stepBack μ, stepBack_step_eq μ, step_stepBack_eq μ⟩ _ _ fun _ => rfl
  rw [hshift, sub_self]

private def pref2 {L : ℕ} (g : ZMod L → ZMod 2) (t : ZMod L) : ZMod 2 :=
  ∑ i ∈ Finset.range t.val, g (i : ZMod L)

private lemma pref2_step {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ZMod L → ZMod 2) (t : ZMod L) :
    g t + (pref2 g (t + 1) + pref2 g t) = if t = -1 then ∑ u : ZMod L, g u else 0 := by
  have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one'']; omega
  by_cases hlt : t.val + 1 < L
  · have hval : (t + 1).val = t.val + 1 := by rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hne : t ≠ -1 := fun h => by
      have h0 : (t + 1).val = 0 := by simp [h]
      omega
    rw [if_neg hne]; unfold pref2
    rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]; ring_nf; simp [z2_two]
  · have hlt' := ZMod.val_lt t
    have heq : t.val + 1 = L := by omega
    have ht1 : t + 1 = 0 := by
      have hcast : ((t.val + 1 : ℕ) : ZMod L) = 0 := by rw [heq, ZMod.natCast_self]
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
    have htneg : t = -1 := eq_neg_of_add_eq_zero_left ht1
    rw [if_pos htneg, ht1]; unfold pref2
    rw [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_add, add_comm]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val t]
    rw [← Finset.sum_range_succ, heq]
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      have hfin : (∑ u : ZMod (n + 1), g (u.val : ZMod (n + 1))) = ∑ u : ZMod (n + 1), g u :=
        Finset.sum_congr rfl fun u _ => by rw [ZMod.natCast_zmod_val]
      rw [← hfin]; exact (Fin.sum_univ_eq_sum_range (fun i => g (i : ZMod (n + 1))) (n + 1)).symm

private lemma pref2_step' {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ZMod L → ZMod 2) (t : ZMod L) :
    pref2 g (t + 1) + pref2 g t = g t + if t = -1 then ∑ u : ZMod L, g u else 0 :=
  z2_add_eq_iff.mp (by rw [add_comm]; exact pref2_step hL g t)

/-- Explicit 2-cochain primitive `bSol f` solving `d₂ (bSol f) = f` whenever `∑ q, f q = 0`. -/
def bSol (f : C3 Lx Ly Lz) : C2 Lx Ly Lz
  | ((x, y, z), 2) => pref2 (fun z' => f (x, y, z')) z
  | ((x, y, z), 1) => if z = -1 then pref2 (fun y' => ∑ z' : ZMod Lz, f (x, y', z')) y else 0
  | ((x, y, z), 0) =>
      if z = -1 ∧ y = -1 then pref2 (fun x' => ∑ y' : ZMod Ly, ∑ z' : ZMod Lz, f (x', y', z')) x else 0

theorem d2_bSol (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (f : C3 Lx Ly Lz)
    (hsum : ∑ q : Q Lx Ly Lz, f q = 0) : d2 (bSol f) = f := by
  have htot : (∑ x : ZMod Lx, ∑ y : ZMod Ly, ∑ z : ZMod Lz, f (x, y, z)) = 0 := by
    simpa only [Fintype.sum_prod_type] using hsum
  funext ⟨x, y, z⟩
  simp only [d2, Fin.sum_univ_three, step, bSol, z2_sub_eq_add]
  rw [pref2_step' hLz (fun z' => f (x, y, z')) z]
  by_cases hz : z = -1
  · subst hz; simp only [↓reduceIte, true_and]
    rw [pref2_step' hLy (fun y' => ∑ z', f (x, y', z')) y]
    by_cases hy : y = -1
    · subst hy; simp only [↓reduceIte]
      rw [pref2_step' hLx (fun x' => ∑ y', ∑ z', f (x', y', z')) x, htot, ite_self, add_zero]
      ring_nf; simp [z2_two]
    · simp only [if_neg hy, zero_add]; ring_nf; simp [z2_two]
  · simp [hz]

/-- **Exact Solvability Criterion:** `d₂ b = f` has a solution on `T³` iff `∑ q, f q = 0`. -/
theorem exists_d2_eq_iff (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (f : C3 Lx Ly Lz) :
    (∃ b : C2 Lx Ly Lz, d2 b = f) ↔ ∑ q : Q Lx Ly Lz, f q = 0 :=
  ⟨fun ⟨b, hb⟩ => hb ▸ sum_d2_eq_zero b, fun h => ⟨bSol f, d2_bSol hLx hLy hLz f h⟩⟩

/-! ### 2. Exact Second Cohomology `H²(T³; ℤ₂) ≃ ℤ₂³` via 4-Step Gauge Fixing -/

/-- The three non-contractible 2-cycle surface holonomies `hol2 : C²(T³; ℤ₂) → ℤ₂³`. -/
def hol2X (w : C2 Lx Ly Lz) : ZMod 2 := ∑ y : ZMod Ly, ∑ z : ZMod Lz, w ((0, y, z), 0)
def hol2Y (w : C2 Lx Ly Lz) : ZMod 2 := ∑ x : ZMod Lx, ∑ z : ZMod Lz, w ((x, 0, z), 1)
def hol2Z (w : C2 Lx Ly Lz) : ZMod 2 := ∑ x : ZMod Lx, ∑ y : ZMod Ly, w ((x, y, 0), 2)
def hol2 (w : C2 Lx Ly Lz) : Vec3 := (hol2X w, hol2Y w, hol2Z w)

/-- Canonical representative 2-cocycle `canonFlat2 m` with surface holonomies `m ∈ ℤ₂³`. -/
def canonFlat2 (m : Vec3) : C2 Lx Ly Lz
  | ((_, y, z), 0) => if y = -1 ∧ z = -1 then m.1 else 0
  | ((x, _, z), 1) => if x = -1 ∧ z = -1 then m.2.1 else 0
  | ((x, y, _), 2) => if x = -1 ∧ y = -1 then m.2.2 else 0

lemma hol2_add (w₁ w₂ : C2 Lx Ly Lz) : hol2 (w₁ + w₂) = hol2 w₁ + hol2 w₂ := by
  simp only [hol2, hol2X, hol2Y, hol2Z, Pi.add_apply, Finset.sum_add_distrib, Prod.mk_add_mk]

lemma hol2_smul (r : ZMod 2) (w : C2 Lx Ly Lz) : hol2 (r • w) = r • hol2 w := by
  simp only [hol2, hol2X, hol2Y, hol2Z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Prod.smul_mk]

lemma hol2_d1 (a : C1 Lx Ly Lz) : hol2 (d1 a) = 0 := by
  have hzero : ∀ {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (f g : ZMod L₁ → ZMod L₂ → ZMod 2),
      (∑ i : ZMod L₁, ∑ j : ZMod L₂, ((f (i + 1) j - f i j) - (g i (j + 1) - g i j))) = 0 := by
    intro L₁ L₂ _ _ f g
    have h1 : ∀ i, (∑ j : ZMod L₂, ((f (i + 1) j - f i j) - (g i (j + 1) - g i j))) =
        ∑ j : ZMod L₂, (f (i + 1) j - f i j) := fun i => by
      rw [Finset.sum_sub_distrib, sum_zmod_add_shift (g i), sub_zero]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => sum_zmod_add_shift (fun i => f i j)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
      unfold d1 plaqDirs step; ring).trans (hzero (fun y z => a ((0, y, z), 2)) (fun y z => a ((0, y, z), 1)))
  · change hol2Y (d1 a) = 0
    rw [show hol2Y (d1 a) = -∑ x : ZMod Lx, ∑ z : ZMod Lz,
        ((a ((x + 1, 0, z), 2) - a ((x, 0, z), 2)) - (a ((x, 0, z + 1), 0) - a ((x, 0, z), 0))) by
      unfold hol2Y; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ => by unfold d1 plaqDirs step; ring]
    rw [hzero (fun x z => a ((x, 0, z), 2)) (fun x z => a ((x, 0, z), 0)), neg_zero]
  · exact (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      unfold d1 plaqDirs step; ring).trans (hzero (fun x y => a ((x, y, 0), 1)) (fun x y => a ((x, y, 0), 0)))

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma d2_canonFlat2 (m : Vec3) : d2 (canonFlat2 (Lx := Lx) (Ly := Ly) (Lz := Lz) m) = 0 := by
  funext ⟨x, y, z⟩; simp [d2, Fin.sum_univ_three, step, canonFlat2]

lemma hol2_canonFlat2 (m : Vec3) : hol2 (canonFlat2 (Lx := Lx) (Ly := Ly) (Lz := Lz) m) = m := by
  rcases m with ⟨mx, my, mz⟩
  have h1 : ∀ {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (v : ZMod 2),
      (∑ a : ZMod L₁, ∑ b : ZMod L₂, if a = -1 ∧ b = -1 then v else 0) = v := fun v => by
    rw [Finset.sum_eq_single (-1) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
    simp
  exact Prod.ext (h1 mx) (Prod.ext (h1 my) (h1 mz))

private lemma zmod_const_of_step2 {L : ℕ} [NeZero L] {α : Type*} (f : ZMod L → α)
    (h : ∀ t, f (t + 1) = f t) (t : ZMod L) : f t = f 0 := by
  have hn : ∀ n : ℕ, f (n : ZMod L) = f 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  simpa [ZMod.natCast_zmod_val] using hn t.val

/-- Explicit 4-step 1-cochain primitive `gaugePot2 w` gauge-fixing any 2-cocycle `w` (`d₂ w = 0`)
to `canonFlat2 (hol2 w)`. -/
def gaugePot2Step1 (w : C2 Lx Ly Lz) : C1 Lx Ly Lz
  | ((x, y, z), 0) => pref2 (fun y' => w ((x, y', z), 2)) y
  | _ => 0
def gaugePot2Step2 (w1 : C2 Lx Ly Lz) : C1 Lx Ly Lz
  | ((x, y, z), 1) => if y = -1 then pref2 (fun x' => w1 ((x', -1, z), 2)) x else 0
  | _ => 0
def gaugePot2Step3 (w2 : C2 Lx Ly Lz) : C1 Lx Ly Lz
  | ((x, y, z), 2) => pref2 (fun x' => w2 ((x', 0, z), 1)) x + pref2 (fun y' => w2 ((x, y', z), 0)) y
  | _ => 0
def gaugePot2Step4 (w3 : C2 Lx Ly Lz) : C1 Lx Ly Lz
  | ((x, _, z), 0) => if x = -1 then pref2 (fun z' => w3 ((-1, 0, z'), 1)) z else 0
  | ((_, y, z), 1) => if y = -1 then pref2 (fun z' => w3 ((0, -1, z'), 0)) z else 0
  | _ => 0
def gaugePot2 (w : C2 Lx Ly Lz) : C1 Lx Ly Lz :=
  let a1 := gaugePot2Step1 w; let w1 := w + d1 a1; let a2 := gaugePot2Step2 w1; let w2 := w1 + d1 a2
  let a3 := gaugePot2Step3 w2; a1 + a2 + a3 + gaugePot2Step4 (w2 + d1 a3)

/-- **Exact 2-Form Spanning-Tree Gauge Fixing (`H²(T³; ℤ₂) ≃ ℤ₂³`):**
every 2-cocycle `w` (`d₂ w = 0`) on `T³(Lx, Ly, Lz)` satisfies
`w = canonFlat2 (hol2 w) + d₁ (gaugePot2 w)`. -/
theorem cocycle2_eq_canonFlat2_add_d1 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {w : C2 Lx Ly Lz} (hw : d2 w = 0) :
    w = canonFlat2 (hol2 w) + d1 (gaugePot2 w) := by
  let a1 := gaugePot2Step1 w; let w1 := w + d1 a1; let a2 := gaugePot2Step2 w1; let w2 := w1 + d1 a2
  let a3 := gaugePot2Step3 w2; let w3 := w2 + d1 a3; let a4 := gaugePot2Step4 w3; let w4 := w3 + d1 a4
  have hw2_d2 : d2 w2 = 0 := by simp [w2, w1, d2_add, hw, d2_comp_d1]
  have hw1_2 : ∀ x y z, w1 ((x, y, z), 2) = if y = -1 then ∑ y' : ZMod Ly, w ((x, y', z), 2) else 0 := fun x y z => by
    simp only [w1, Pi.add_apply, d1, plaqDirs, step, a1, gaugePot2Step1, add_zero, sub_zero, z2_sub_eq_add]
    rw [add_comm (pref2 _ y) (pref2 _ (y + 1))]; exact pref2_step hLy (fun y' => w ((x, y', z), 2)) y
  have hw2_2_aux : ∀ x y z, w2 ((x, y, z), 2) =
      if x = -1 ∧ y = -1 then ∑ x' : ZMod Lx, ∑ y' : ZMod Ly, w ((x', y', z), 2) else 0 := fun x y z => by
    simp only [w2, Pi.add_apply, d1, plaqDirs, step, a2, gaugePot2Step2, zero_add, sub_zero, z2_sub_eq_add]
    by_cases hy : y = -1
    · subst hy; simp only [↓reduceIte, and_true]
      rw [← Finset.sum_congr rfl fun x' _ => show w1 ((x', -1, z), 2) = ∑ y', w ((x', y', z), 2) by simp [hw1_2]]
      exact pref2_step hLx (fun x' => w1 ((x', -1, z), 2)) x
    · simp [hw1_2, hy]
  have hw_sliceZ : ∀ z, (∑ x : ZMod Lx, ∑ y : ZMod Ly, w ((x, y, z), 2)) = hol2Z w := fun z =>
    zmod_const_of_step2 (fun z' => ∑ x, ∑ y, w ((x, y, z'), 2)) (fun z' => by
      have h0 : ∑ x : ZMod Lx, ∑ y : ZMod Ly, d2 w (x, y, z') = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => congrFun hw (x, y, z')
      simp only [d2, Fin.sum_univ_three, step, Finset.sum_add_distrib] at h0
      have hx0 : (∑ x : ZMod Lx, ∑ y : ZMod Ly, (w ((x + 1, y, z'), 0) - w ((x, y, z'), 0))) = 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun _ _ => sum_zmod_add_shift _
      have hy0 : (∑ x : ZMod Lx, ∑ y : ZMod Ly, (w ((x, y + 1, z'), 1) - w ((x, y, z'), 1))) = 0 :=
        Finset.sum_eq_zero fun _ _ => sum_zmod_add_shift _
      rw [hx0, hy0, zero_add, zero_add] at h0; simp only [Finset.sum_sub_distrib] at h0; exact sub_eq_zero.mp h0) z
  have hw2_2 : ∀ x y z, w2 ((x, y, z), 2) = if x = -1 ∧ y = -1 then hol2Z w else 0 := fun x y z => by rw [hw2_2_aux, hw_sliceZ]
  have hw3_2 : ∀ x y z, w3 ((x, y, z), 2) = if x = -1 ∧ y = -1 then hol2Z w else 0 := fun x y z => by
    simp [w3, d1, plaqDirs, a3, gaugePot2Step3, hw2_2]
  have hw2_div2d : ∀ x y z,
      (w2 ((x + 1, y, z), 0) - w2 ((x, y, z), 0)) + (w2 ((x, y + 1, z), 1) - w2 ((x, y, z), 1)) = 0 := fun x y z => by
    have h := congrFun hw2_d2 (x, y, z); simp only [d2, Fin.sum_univ_three, step, hw2_2, sub_self, add_zero] at h; exact h
  have hw3_0 : ∀ x y z, w3 ((x, y, z), 0) = if y = -1 then ∑ y' : ZMod Ly, w2 ((0, y', z), 0) else 0 := fun x y z => by
    have hval : w3 ((x, y, z), 0) = if y = -1 then ∑ y' : ZMod Ly, w2 ((x, y', z), 0) else 0 := by
      simp only [w3, Pi.add_apply, d1, plaqDirs, step, a3, gaugePot2Step3, zero_add, sub_zero, z2_sub_eq_add]
      rw [← pref2_step hLy (fun y' => w2 ((x, y', z), 0)) y]; ring_nf; simp [z2_two]
    have hconst : (∑ y' : ZMod Ly, w2 ((x, y', z), 0)) = ∑ y' : ZMod Ly, w2 ((0, y', z), 0) :=
      zmod_const_of_step2 (fun x' => ∑ y' : ZMod Ly, w2 ((x', y', z), 0)) (fun x' => by
        have h0 : ∑ y' : ZMod Ly, ((w2 ((x' + 1, y', z), 0) - w2 ((x', y', z), 0)) +
            (w2 ((x', y' + 1, z), 1) - w2 ((x', y', z), 1))) = 0 := Finset.sum_eq_zero fun y' _ => hw2_div2d x' y' z
        rw [Finset.sum_add_distrib, sum_zmod_add_shift (fun y' => w2 ((x', y', z), 1)), add_zero,
          Finset.sum_sub_distrib] at h0; exact sub_eq_zero.mp h0) x
    rw [hval, hconst]
  have hw3_1 : ∀ x y z, w3 ((x, y, z), 1) = if x = -1 then ∑ x' : ZMod Lx, w2 ((x', 0, z), 1) else 0 := fun x y z => by
    have hdiff : w2 ((x, y, z), 1) + w2 ((x, 0, z), 1) =
        pref2 (fun y' => w2 ((x + 1, y', z), 0)) y + pref2 (fun y' => w2 ((x, y', z), 0)) y := by
      have hnat : ∀ n : ℕ, w2 ((x, (n : ZMod Ly), z), 1) + w2 ((x, 0, z), 1) =
          ∑ i ∈ Finset.range n, (w2 ((x + 1, (i : ZMod Ly), z), 0) + w2 ((x, (i : ZMod Ly), z), 0)) := fun n => by
        induction n with
        | zero => simp [z2_add_self]
        | succ n ih =>
          rw [Finset.sum_range_succ, Nat.cast_succ, ← ih]
          have hd := hw2_div2d x (n : ZMod Ly) z; simp only [z2_sub_eq_add] at hd
          exact z2_eq_of_add_eq_zero (by
            calc (w2 ((x, ↑n + 1, z), 1) + w2 ((x, 0, z), 1)) +
                  (w2 ((x, ↑n, z), 1) + w2 ((x, 0, z), 1) + (w2 ((x + 1, ↑n, z), 0) + w2 ((x, ↑n, z), 0)))
                = (w2 ((x + 1, ↑n, z), 0) + w2 ((x, ↑n, z), 0) + (w2 ((x, ↑n + 1, z), 1) + w2 ((x, ↑n, z), 1))) +
                  2 * w2 ((x, 0, z), 1) := by ring
              _ = 0 := by rw [hd, z2_two]; simp)
      simpa [pref2, Finset.sum_add_distrib, ZMod.natCast_zmod_val] using hnat y.val
    simp only [w3, Pi.add_apply, d1, plaqDirs, step, a3, gaugePot2Step3, add_zero, sub_zero, z2_sub_eq_add]
    rw [← pref2_step hLx (fun x' => w2 ((x', 0, z), 1)) x]
    exact z2_eq_of_add_eq_zero (by
      have hre : (w2 ((x, y, z), 1) + w2 ((x, 0, z), 1)) +
          (pref2 (fun y' => w2 ((x + 1, y', z), 0)) y + pref2 (fun y' => w2 ((x, y', z), 0)) y) = 0 := by rw [hdiff, z2_add_self]
      calc _ = ((w2 ((x, y, z), 1) + w2 ((x, 0, z), 1)) +
            (pref2 (fun y' => w2 ((x + 1, y', z), 0)) y + pref2 (fun y' => w2 ((x, y', z), 0)) y)) +
            2 * (pref2 (fun x' => w2 ((x', 0, z), 1)) x + pref2 (fun x' => w2 ((x', 0, z), 1)) (x + 1)) := by ring
        _ = 0 := by rw [hre, z2_two]; simp)
  have hhol_w3 : hol2 w3 = hol2 w := by simp only [w3, w2, w1, hol2_add, hol2_d1, add_zero]
  have hw4_eq : w4 = canonFlat2 (hol2 w) := by
    funext ⟨⟨x, y, z⟩, d⟩; match d with
    | 0 =>
      simp only [w4, Pi.add_apply, d1, plaqDirs, step, a4, gaugePot2Step4, add_zero, sub_zero, z2_sub_eq_add, canonFlat2, hol2]
      by_cases hy : y = -1
      · subst hy; simp only [↓reduceIte, true_and]
        have hsum : (∑ z' : ZMod Lz, w3 ((0, -1, z'), 0)) = hol2X w := by
          have hx : hol2X w3 = hol2X w := congrArg Prod.fst hhol_w3
          rw [← hx]; unfold hol2X; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single (-1 : ZMod Ly) (fun y' _ hy' => by simp [hw3_0, hy']) (by simp)]
        rw [show w3 ((x, -1, z), 0) = w3 ((0, -1, z), 0) by simp [hw3_0],
          add_comm (pref2 _ z) (pref2 _ (z + 1)), pref2_step hLz (fun z' => w3 ((0, -1, z'), 0)) z, hsum]
      · simp [hw3_0, hy]
    | 1 =>
      simp only [w4, Pi.add_apply, d1, plaqDirs, step, a4, gaugePot2Step4, zero_add, sub_zero, z2_sub_eq_add, canonFlat2, hol2]
      by_cases hx : x = -1
      · subst hx; simp only [↓reduceIte, true_and]
        have hsum : (∑ z' : ZMod Lz, w3 ((-1, 0, z'), 1)) = hol2Y w := by
          have hy : hol2Y w3 = hol2Y w := congrArg (fun t => t.2.1) hhol_w3
          rw [← hy]; unfold hol2Y; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single (-1 : ZMod Lx) (fun x' _ hx' => by simp [hw3_1, hx']) (by simp)]
        rw [show w3 ((-1, y, z), 1) = w3 ((-1, 0, z), 1) by simp [hw3_1],
          pref2_step hLz (fun z' => w3 ((-1, 0, z'), 1)) z, hsum]
      · simp [hw3_1, hx]
    | 2 => simp only [w4, Pi.add_apply, d1, plaqDirs, step, a4, gaugePot2Step4, z2_sub_eq_add, hw3_2, canonFlat2, hol2]; ring_nf; simp [z2_two]
  have hchain : w4 = w + d1 (gaugePot2 w) := by simp only [w4, w3, w2, w1, gaugePot2, d1_add, a1, a2, a3, a4]; abel
  funext p
  have hp : w p + d1 (gaugePot2 w) p = canonFlat2 (hol2 w) p := by
    simpa only [Pi.add_apply] using congrFun (hchain.symm.trans hw4_eq) p
  simp only [Pi.add_apply]; rw [add_comm (canonFlat2 (hol2 w) p)]; exact z2_add_eq_iff.mp hp

/-! ### 3. Global Postnikov Obstruction and `zetaFix` Gauge-Transformation Law -/

/-- Holonomy matrix `hol1Mat g : HolMat` and canonical flat `ℤ₂³` connection `canonFlat1 H`. -/
def hol1Vec (a : C1 Lx Ly Lz) : Vec3 := (holX a, holY a, holZ a)
def hol1Mat (g : Cfg1 Lx Ly Lz) : HolMat := (hol1Vec (g 0), hol1Vec (g 1), hol1Vec (g 2))
def canonFlat1 (H : HolMat) : Cfg1 Lx Ly Lz
  | 0 => canonFlat H.1.1 H.1.2.1 H.1.2.2
  | 1 => canonFlat H.2.1.1 H.2.1.2.1 H.2.1.2.2
  | 2 => canonFlat H.2.2.1 H.2.2.2.1 H.2.2.2.2

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma isFlat1_canonFlat1 (H : HolMat) : IsFlat1 (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) := by
  intro i; match i with | 0 | 1 | 2 => exact d1_canonFlat _ _ _

lemma hol1Mat_canonFlat1 (H : HolMat) :
    hol1Mat (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) = H := by
  rcases H with ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
  simp [hol1Mat, hol1Vec, canonFlat1, holX_canonFlat, holY_canonFlat, holZ_canonFlat]

lemma hol1Vec_add_d0 (a : C1 Lx Ly Lz) (lam : C0 Lx Ly Lz) : hol1Vec (a + d0 lam) = hol1Vec a := by
  simp [hol1Vec, holX_add, holY_add, holZ_add, holX_d0, holY_d0, holZ_d0]
lemma hol1Mat_shift1Comp (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam : C0 Lx Ly Lz) :
    hol1Mat (shift1Comp g i lam) = hol1Mat g := by
  match i with | 0 | 1 | 2 => simp [hol1Mat, shift1Comp, hol1Vec_add_d0]

/-- Exact 2-cycle holonomy of the cup product of two canonical flat 1-cocycles equals `crossVec`. -/
theorem hol2_cup11_canonFlat (u v : Vec3) :
    hol2 (cup11 (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) u.1 u.2.1 u.2.2)
      (canonFlat v.1 v.2.1 v.2.2)) = crossVec u v := by
  unfold hol2 hol2X hol2Y hol2Z cup11 plaqDirs step canonFlat crossVec
  simp [Finset.sum_add_distrib]

/-- For ANY two flat 1-cocycles `a, b`, `hol2 (cup11 a b) = crossVec (hol1Vec a) (hol1Vec b)`. -/
theorem hol2_cup11_of_flat (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {a b : C1 Lx Ly Lz} (ha : d1 a = 0) (hb : d1 b = 0) :
    hol2 (cup11 a b) = crossVec (hol1Vec a) (hol1Vec b) := by
  let ac := canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) (holX a) (holY a) (holZ a)
  let bc := canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) (holX b) (holY b) (holZ b)
  have hfa : a = ac + d0 (gaugePot a) := flat_eq_canonFlat_add_d0 hLx hLy hLz ha
  have hfb : b = bc + d0 (gaugePot b) := flat_eq_canonFlat_add_d0 hLx hLy hLz hb
  have hd1a : d1 (cup01 (gaugePot a) b) = cup11 (d0 (gaugePot a)) b := by
    rw [d1_cup01, hb]; funext p; simp [cup02]
  have hd1b : d1 (cup10 ac (gaugePot b)) = cup11 ac (d0 (gaugePot b)) := by
    rw [d1_cup10, d1_canonFlat]; funext p; simp [cup20]
  have heq : cup11 a b = cup11 ac bc + d1 (cup10 ac (gaugePot b)) + d1 (cup01 (gaugePot a) b) := by
    conv_lhs => arg 1; rw [hfa]
    rw [cup11_add_left, hd1a]; conv_lhs => arg 1; arg 2; rw [hfb]
    rw [cup11_add_right, hd1b]
  rw [heq, hol2_add, hol2_add, hol2_d1, hol2_d1, add_zero, add_zero]
  exact hol2_cup11_canonFlat (hol1Vec a) (hol1Vec b)

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
/-- Exact evaluation of `betaCube c (canonFlat1 H)` on every 3-cube `q` of `T³`:
supported solely on the corner cube `(-1, -1, -1)` with value `c * detMat H`. -/
theorem betaCube_canonFlat1 (c : ZMod 2) (H : HolMat) (q : Q Lx Ly Lz) :
    betaCube c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) q =
      if q = (-1, -1, -1) then c * detMat H else 0 := by
  rcases q with ⟨x, y, z⟩
  simp only [betaCube, cup12, cup11, canonFlat1, Fin.sum_univ_three, plaqDirs, step, canonFlat,
    Pi.smul_apply, smul_eq_mul, Prod.mk.injEq, detMat]
  by_cases hx : x = -1 <;> by_cases hy : y = -1 <;> by_cases hz : z = -1 <;>
    simp only [hx, hy, hz, ↓reduceIte, mul_zero, zero_mul, add_zero, and_self, and_false, false_and]
  all_goals ring

/-- Exact 3-step 0-form gauge-fixing shift `zetaFix c g` reducing any flat `g` to `canonFlat1 (hol1Mat g)`. -/
def zetaFix (c : ZMod 2) (g : Cfg1 Lx Ly Lz) : C2 Lx Ly Lz :=
  let gc := canonFlat1 (hol1Mat g)
  c • (cup02 (gaugePot (g 0)) (cup11 (g 1) (g 2)) +
       cup11 (cup10 (gc 0) (gaugePot (g 1))) (g 2) +
       cup20 (cup11 (gc 0) (gc 1)) (gaugePot (g 2)))

lemma gaugePot_canonFlat (a b d : ZMod 2) :
    gaugePot (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b d) = 0 := by
  have hsum0 : ∀ {L : ℕ} [NeZero L] (t : ZMod L) (v : ZMod 2),
      (∑ i ∈ Finset.range t.val, if (i : ZMod L) = -1 then v else 0) = 0 := fun {L} _ t v =>
    Finset.sum_eq_zero fun i hi => if_neg fun heq => by
      have hlt := ZMod.val_lt t; have hi' := Finset.mem_range.mp hi
      have h1 : ((i : ZMod L) + 1).val = 0 := by rw [heq, neg_add_cancel, ZMod.val_zero]
      have h3 : ((i : ZMod L) + 1).val = i + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
      omega
  funext ⟨x, y, z⟩
  change (∑ i ∈ Finset.range x.val, if (i : ZMod Lx) = -1 then a else 0) +
    (∑ i ∈ Finset.range y.val, if (i : ZMod Ly) = -1 then b else 0) +
    (∑ i ∈ Finset.range z.val, if (i : ZMod Lz) = -1 then d else 0) = 0
  rw [hsum0 x a, hsum0 y b, hsum0 z d, add_zero, add_zero]

lemma zetaFix_canonFlat1 (c : ZMod 2) (H : HolMat) :
    zetaFix c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) = 0 := by
  unfold zetaFix
  rw [show gaugePot (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H 0) = 0 from gaugePot_canonFlat _ _ _,
      show gaugePot (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H 1) = 0 from gaugePot_canonFlat _ _ _,
      show gaugePot (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H 2) = 0 from gaugePot_canonFlat _ _ _]
  funext ⟨v, d⟩; simp [cup02, cup11, cup10, cup20]

/-- On every flat `g`, `d₂ (zetaFix c g) = betaCube c g + betaCube c (canonFlat1 (hol1Mat g))`. -/
theorem d2_zetaFix (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (c : ZMod 2) {g : Cfg1 Lx Ly Lz} (hg : IsFlat1 g) :
    d2 (zetaFix c g) = betaCube c g + betaCube c (canonFlat1 (hol1Mat g)) := by
  set gc := canonFlat1 (hol1Mat g)
  have hgc : IsFlat1 gc := isFlat1_canonFlat1 (hol1Mat g)
  have h0 : g 0 = gc 0 + d0 (gaugePot (g 0)) := flat_eq_canonFlat_add_d0 hLx hLy hLz (hg 0)
  have h1 : g 1 = gc 1 + d0 (gaugePot (g 1)) := flat_eq_canonFlat_add_d0 hLx hLy hLz (hg 1)
  have h2 : g 2 = gc 2 + d0 (gaugePot (g 2)) := flat_eq_canonFlat_add_d0 hLx hLy hLz (hg 2)
  have ht0 : d2 (cup02 (gaugePot (g 0)) (cup11 (g 1) (g 2))) = cup12 (d0 (gaugePot (g 0))) (cup11 (g 1) (g 2)) := by
    funext q; rw [d2_cup02, d2_cup11, hg 1, hg 2, cup21_zero_left, cup12_zero_right]; simp
  have ht1 : d2 (cup11 (cup10 (gc 0) (gaugePot (g 1))) (g 2)) = cup12 (gc 0) (cup11 (d0 (gaugePot (g 1))) (g 2)) := by
    rw [d2_cup11, d1_cup10, hgc 0, hg 2, cup20_zero_left, zero_add, cup12_zero_right, add_zero, ← cup12_cup11_eq_cup21_cup11]
  have ht2 : d2 (cup20 (cup11 (gc 0) (gc 1)) (gaugePot (g 2))) = cup12 (gc 0) (cup11 (gc 1) (d0 (gaugePot (g 2)))) := by
    funext q; rw [d2_cup20, d2_cup11, hgc 0, hgc 1, cup21_zero_left, cup12_zero_right, cup12_cup11_eq_cup21_cup11]; simp
  have hsum : cup12 (g 0) (cup11 (g 1) (g 2)) + cup12 (gc 0) (cup11 (gc 1) (gc 2)) =
      cup12 (d0 (gaugePot (g 0))) (cup11 (g 1) (g 2)) +
      cup12 (gc 0) (cup11 (d0 (gaugePot (g 1))) (g 2)) +
      cup12 (gc 0) (cup11 (gc 1) (d0 (gaugePot (g 2)))) := by
    conv_lhs => arg 1; rw [h0]
    rw [cup12_add_left]; conv_lhs => arg 1; arg 1; rw [h1]
    rw [cup11_add_left, cup12_add_right]; conv_lhs => arg 1; arg 1; arg 1; rw [h2]
    rw [cup11_add_right, cup12_add_right]
    funext q; simp only [Pi.add_apply]; ring_nf; simp [z2_two]
  unfold zetaFix; change d2 (c • _) = _
  rw [d2_smul_z2, d2_add, d2_add, ht0, ht1, ht2, betaCube, betaCube, ← smul_add]
  exact congrArg (c • ·) hsum.symm

/-- **Exact Global Postnikov Obstruction on `T³`:** for every flat `g`,
`∑ q, betaCube c g q = c * detMat (hol1Mat g)`. -/
theorem sum_betaCube_eq_det (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (c : ZMod 2) {g : Cfg1 Lx Ly Lz} (hg : IsFlat1 g) :
    ∑ q : Q Lx Ly Lz, betaCube c g q = c * detMat (hol1Mat g) := by
  have hd := congrArg (fun f : C3 Lx Ly Lz => ∑ q, f q) (d2_zetaFix hLx hLy hLz c hg)
  rw [sum_d2_eq_zero] at hd
  simp only [Pi.add_apply, Finset.sum_add_distrib, betaCube_canonFlat1, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hd
  exact z2_eq_of_add_eq_zero hd.symm

/-- **Exact 2-Group Flatness Obstruction Criterion:** a flat `ℤ₂³` connection `g` lifts to a
flat 2-group configuration `(g, b)` iff its Postnikov determinant `c * detMat (hol1Mat g)` vanishes. -/
theorem exists_flat2G_iff (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (c : ZMod 2) {g : Cfg1 Lx Ly Lz} (hg : IsFlat1 g) :
    (∃ b : C2 Lx Ly Lz, IsFlat2G c g b) ↔ c * detMat (hol1Mat g) = 0 := by
  simp only [IsFlat2G, hg, true_and, exists_d2_eq_iff hLx hLy hLz, sum_betaCube_eq_det hLx hLy hLz c hg]

/-- The three Postnikov global-gauge shift vectors in `H²(T³; ℤ₂) ≃ ℤ₂³`. -/
def shiftVec (c : ZMod 2) (H : HolMat) : Fin 3 → Vec3
  | 0 => c • crossVec H.2.1 H.2.2
  | 1 => c • crossVec H.1 H.2.2
  | 2 => c • crossVec H.1 H.2.1

private lemma d0_eq_zero_const {f : C0 Lx Ly Lz} (hf : d0 f = 0) (v : V Lx Ly Lz) :
    f v = f (0, 0, 0) := by
  rcases v with ⟨x, y, z⟩
  have hx : ∀ x' y' z', f (x' + 1, y', z') = f (x', y', z') := fun x' y' z' =>
    sub_eq_zero.mp (congrFun hf ((x', y', z'), 0))
  have hy : ∀ x' y' z', f (x', y' + 1, z') = f (x', y', z') := fun x' y' z' =>
    sub_eq_zero.mp (congrFun hf ((x', y', z'), 1))
  have hz : ∀ x' y' z', f (x', y', z' + 1) = f (x', y', z') := fun x' y' z' =>
    sub_eq_zero.mp (congrFun hf ((x', y', z'), 2))
  rw [zmod_const_of_step2 (fun z' => f (x, y, z')) (fun z' => hz x y z') z,
      zmod_const_of_step2 (fun y' => f (x, y', 0)) (fun y' => hy x y' 0) y,
      zmod_const_of_step2 (fun x' => f (x', 0, 0)) (fun x' => hx x' 0 0) x]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma gaugePot_zero_origin (a : C1 Lx Ly Lz) : gaugePot a (0, 0, 0) = 0 := by
  change (∑ i ∈ Finset.range (0 : ZMod Lx).val, a (((i : ZMod Lx), 0, 0), 0)) +
    (∑ i ∈ Finset.range (0 : ZMod Ly).val, a ((0, (i : ZMod Ly), 0), 1)) +
    (∑ i ∈ Finset.range (0 : ZMod Lz).val, a ((0, 0, (i : ZMod Lz)), 2)) = 0
  simp

private lemma gaugePot_add_d0 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {a : C1 Lx Ly Lz} (ha : d1 a = 0) (lam : C0 Lx Ly Lz) :
    gaugePot (a + d0 lam) = gaugePot a + lam + (fun _ => lam (0, 0, 0)) := by
  have hd : d0 (gaugePot (a + d0 lam) + gaugePot a + lam) = 0 := by
    have h1 := flat_eq_canonFlat_add_d0 hLx hLy hLz ha
    have h2 := flat_eq_canonFlat_add_d0 hLx hLy hLz (by rw [IsFlat, d1_add_d0]; exact ha : IsFlat (a + d0 lam))
    rw [holX_add, holX_d0, holY_add, holY_d0, holZ_add, holZ_d0, add_zero, add_zero, add_zero] at h2
    rw [d0_add, d0_add]; funext e
    have he1 := congrFun h1 e; have he2 := congrFun h2 e
    simp only [Pi.add_apply, Pi.zero_apply] at he1 he2 ⊢
    have hsub : (canonFlat (holX a) (holY a) (holZ a) e + d0 (gaugePot (a + d0 lam)) e) +
        (canonFlat (holX a) (holY a) (holZ a) e + d0 (gaugePot a) e + d0 lam e) = 0 := by
      rw [← he2, ← he1, z2_add_self]
    calc d0 (gaugePot (a + d0 lam)) e + d0 (gaugePot a) e + d0 lam e
        = ((canonFlat (holX a) (holY a) (holZ a) e + d0 (gaugePot (a + d0 lam)) e) +
          (canonFlat (holX a) (holY a) (holZ a) e + d0 (gaugePot a) e + d0 lam e)) -
          2 * canonFlat (holX a) (holY a) (holZ a) e := by ring
      _ = 0 := by rw [hsub, z2_two]; simp
  funext v
  have hc := d0_eq_zero_const hd v
  simp only [Pi.add_apply, gaugePot_zero_origin, zero_add] at hc
  exact z2_add_eq_iff.mp (by simpa [add_assoc] using hc)

/-- **Exact 2-Group `zetaFix` Gauge-Shift Law:** under any single-vertex 0-form gauge shift
`S_{v, i}^c`, `hol2 (b + zetaFix c g)` shifts by `deltaV v (0, 0, 0) • shiftVec c (hol1Mat g) i`. -/
theorem hol2_zetaFix_shift (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) {g : Cfg1 Lx Ly Lz} (hg : IsFlat1 g) :
    hol2 (zetaComp c g i (deltaV v) + zetaFix c (shift1Comp g i (deltaV v)) + zetaFix c g) =
      deltaV v (0, 0, 0) • shiftVec c (hol1Mat g) i := by
  set gc : Cfg1 Lx Ly Lz := canonFlat1 (hol1Mat g)
  have hgc : IsFlat1 gc := isFlat1_canonFlat1 (hol1Mat g)
  have h0 : g 0 = gc 0 + d0 (gaugePot (g 0)) := flat_eq_canonFlat_add_d0 hLx hLy hLz (hg 0)
  have h1 : g 1 = gc 1 + d0 (gaugePot (g 1)) := flat_eq_canonFlat_add_d0 hLx hLy hLz (hg 1)
  have hhol_eq : hol1Mat (shift1Comp g i (deltaV v)) = hol1Mat g := hol1Mat_shift1Comp g i (deltaV v)
  let k : ZMod 2 := deltaV v (0, 0, 0)
  match i with
  | 0 =>
    have hgp : gaugePot (g 0 + d0 (deltaV v)) = gaugePot (g 0) + deltaV v + (fun _ => k) :=
      gaugePot_add_d0 hLx hLy hLz (hg 0) (deltaV v)
    have hcomb : zetaComp c g 0 (deltaV v) + zetaFix c (shift1Comp g 0 (deltaV v)) + zetaFix c g =
        (c * k) • cup11 (g 1) (g 2) := by
      unfold zetaComp zetaFix; rw [hhol_eq]
      simp only [shift1Comp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        hgp, cup02_add_left, ← smul_add]
      have hkc : cup02 (fun _ => k) (cup11 (g 1) (g 2)) = k • cup11 (g 1) (g 2) := by
        funext p; simp [cup02]
      rw [hkc]; funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; simp [z2_two]
    rw [hcomb, hol2_smul, hol2_cup11_of_flat hLx hLy hLz (hg 1) (hg 2)]
    simp only [shiftVec, hol1Mat, k, mul_smul]; exact smul_comm _ _ _
  | 1 =>
    have hgp : gaugePot (g 1 + d0 (deltaV v)) = gaugePot (g 1) + deltaV v + (fun _ => k) :=
      gaugePot_add_d0 hLx hLy hLz (hg 1) (deltaV v)
    have hd1_w : d1 (cup01 (fun w => gaugePot (g 0) w * deltaV v w) (g 2)) =
        cup11 (cup10 (d0 (gaugePot (g 0))) (deltaV v)) (g 2) +
          cup02 (gaugePot (g 0)) (cup11 (d0 (deltaV v)) (g 2)) := by
      rw [d1_cup01, d0_mul_eq, cup11_add_left, cup11_cup01_eq_cup02_cup11, hg 2]
      funext p; simp [cup02]
    have hcomb : zetaComp c g 1 (deltaV v) + zetaFix c (shift1Comp g 1 (deltaV v)) + zetaFix c g =
        c • d1 (cup01 (fun w => gaugePot (g 0) w * deltaV v w) (g 2)) +
          (c * k) • cup11 (gc 0) (g 2) := by
      unfold zetaComp zetaFix; rw [hhol_eq]
      simp only [shift1Comp, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
        hgp, cup11_add_left, cup02_add_right, cup10_add_right, ← smul_add]
      rw [hd1_w]; conv_lhs => arg 2; arg 1; arg 1; rw [h0]
      rw [cup10_add_left, cup11_add_left]
      have hkc : cup11 (cup10 (gc 0) (fun _ => k)) (g 2) = k • cup11 (gc 0) (g 2) := by
        funext ⟨w, d⟩; simp only [cup11, cup10, Pi.smul_apply, smul_eq_mul]; ring
      rw [hkc]; funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gc]
      ring_nf; simp [z2_two]
    rw [hcomb, hol2_add, hol2_smul, hol2_d1, smul_zero, zero_add, hol2_smul,
      hol2_cup11_of_flat hLx hLy hLz (hgc 0) (hg 2)]
    have hgc0 : hol1Vec (gc 0) = (hol1Mat g).1 := by
      simp [gc, canonFlat1, hol1Vec, holX_canonFlat, holY_canonFlat, holZ_canonFlat]
    rw [hgc0]; simp only [shiftVec, hol1Mat, k, mul_smul]; exact smul_comm _ _ _
  | 2 =>
    have hgp : gaugePot (g 2 + d0 (deltaV v)) = gaugePot (g 2) + deltaV v + (fun _ => k) :=
      gaugePot_add_d0 hLx hLy hLz (hg 2) (deltaV v)
    have hd1_a : d1 (cup01 (gaugePot (g 0)) (cup10 (g 1) (deltaV v))) =
        cup20 (cup11 (d0 (gaugePot (g 0))) (g 1)) (deltaV v) +
          cup02 (gaugePot (g 0)) (cup11 (g 1) (d0 (deltaV v))) := by
      rw [d1_cup01, d1_cup10, hg 1, cup11_cup10_eq_cup20_cup11, cup20_zero_left, zero_add]
    have hd1_b : d1 (cup10 (gc 0) (fun w => gaugePot (g 1) w * deltaV v w)) =
        cup20 (cup11 (gc 0) (d0 (gaugePot (g 1)))) (deltaV v) +
          cup11 (cup10 (gc 0) (gaugePot (g 1))) (d0 (deltaV v)) := by
      rw [d1_cup10, hgc 0, cup20_zero_left, zero_add, d0_mul_eq, cup11_add_right,
        cup11_cup10_eq_cup20_cup11]
      have hassoc : cup11 (gc 0) (cup01 (gaugePot (g 1)) (d0 (deltaV v))) =
          cup11 (cup10 (gc 0) (gaugePot (g 1))) (d0 (deltaV v)) := by
        funext ⟨w, d⟩; simp only [cup11, cup10, cup01]; ring
      rw [hassoc]
    have hcomb : zetaComp c g 2 (deltaV v) + zetaFix c (shift1Comp g 2 (deltaV v)) + zetaFix c g =
        c • d1 (cup01 (gaugePot (g 0)) (cup10 (g 1) (deltaV v))) +
        c • d1 (cup10 (gc 0) (fun w => gaugePot (g 1) w * deltaV v w)) +
        (c * k) • cup11 (gc 0) (gc 1) := by
      unfold zetaComp zetaFix; rw [hhol_eq]
      simp only [shift1Comp, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        hgp, cup11_add_right, cup02_add_right, cup20_add_right, ← smul_add]
      rw [hd1_a, hd1_b]; conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [h0]
      rw [cup11_add_left, cup20_add_left]; conv_lhs => arg 2; arg 1; arg 1; arg 1; arg 1; rw [h1]
      rw [cup11_add_right, cup20_add_left]
      have hkc : cup20 (cup11 (gc 0) (gc 1)) (fun _ => k) = k • cup11 (gc 0) (gc 1) := by
        funext p; simp only [cup20, Pi.smul_apply, smul_eq_mul]; ring
      rw [hkc]; funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gc]
      ring_nf; simp [z2_two]
    rw [hcomb, hol2_add, hol2_add, hol2_smul, hol2_smul, hol2_d1, hol2_d1, smul_zero,
      zero_add, zero_add, hol2_smul, hol2_cup11_of_flat hLx hLy hLz (hgc 0) (hgc 1)]
    have hgc0 : hol1Vec (gc 0) = (hol1Mat g).1 := by simp [gc, canonFlat1, hol1Vec, holX_canonFlat, holY_canonFlat, holZ_canonFlat]
    have hgc1 : hol1Vec (gc 1) = (hol1Mat g).2.1 := by simp [gc, canonFlat1, hol1Vec, holX_canonFlat, holY_canonFlat, holZ_canonFlat]
    rw [hgc0, hgc1]; simp only [shiftVec, k, mul_smul]; exact smul_comm _ _ _

end Cohomology2AndObstruction

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
