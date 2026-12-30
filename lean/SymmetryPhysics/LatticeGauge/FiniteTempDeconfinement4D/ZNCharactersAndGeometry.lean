/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# `ℤ_N` Characters, `S¹_{N_τ} × ℤ³` Lattice Geometry, and Frontier Cluster Counting

Provides the foundational algebraic and geometric primitives for 4D finite-temperature `ℤ_N`
(`N ≥ 2`) Wilson lattice gauge theory on `S¹_{N_τ} × ℤ³` (`N_τ ≥ 1`):
1. `ℤ_N` characters `znChar`, cosine action `znCos`, Wilson weight `znPlaqWeight`, exact
   orthogonality (`sum_znChar_mul`, `sum_znCos_mul`), and discrete excitation gap
   (`znCos_le_cos_two_pi_div`, `one_sub_cos_two_pi_div_pos`).
2. 4D finite-temperature lattice `S¹_{N_τ} × ℤ³` (`FTLink`, `FTPlaq`, `plaqField`,
   `polyakovPhase`, `polyakovLoop`), exact temporal-plaquette sum identity
   (`sum_tempPlaq_eq_polyakovPhase_sub`), and global `ℤ_N` center symmetry (`centerShiftGlobal`).
3. Polymorphic Klarner–Peierls frontier cluster counting bound (`card_frontierClusters_le`)
   for any finite-degree symmetric graph, used in both small-`β` 4D plaquette polymer counting
   and large-`β` 3D edge Peierls contour counting.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Finset

/-! ### 1. `ℤ_N` Characters, Cosine Action, and Plaquette Boltzmann Weight -/

section ZNCharacters

/-- Angle `2π a / N ∈ [0, 2π)` associated to `a : ZMod N`. -/
noncomputable def znAngle (N : ℕ) (a : ZMod N) : ℝ :=
  2 * Real.pi * (a.val : ℝ) / (N : ℝ)

/-- Real cosine `cos(2π a / N)` on `ZMod N`. -/
noncomputable def znCos (N : ℕ) (a : ZMod N) : ℝ :=
  Real.cos (znAngle N a)

/-- Unitary `ℤ_N` character `exp(2π i a / N) ∈ ℂ`. -/
noncomputable def znChar (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp (Complex.I * (znAngle N a : ℂ))

/-- Wilson/clock single-plaquette Boltzmann weight `exp(β cos(2π a / N))`. -/
noncomputable def znPlaqWeight (N : ℕ) (β : ℝ) (a : ZMod N) : ℝ :=
  Real.exp (β * znCos N a)

lemma znAngle_zero (N : ℕ) [NeZero N] : znAngle N 0 = 0 := by
  simp [znAngle]

lemma znCos_zero (N : ℕ) [NeZero N] : znCos N 0 = 1 := by
  simp [znCos, znAngle_zero]

lemma znChar_zero (N : ℕ) [NeZero N] : znChar N 0 = 1 := by
  simp [znChar, znAngle_zero]

lemma znChar_re (N : ℕ) (a : ZMod N) : (znChar N a).re = znCos N a := by
  unfold znChar znCos
  rw [mul_comm Complex.I _, Complex.exp_mul_I]
  simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

lemma znChar_im (N : ℕ) (a : ZMod N) : (znChar N a).im = Real.sin (znAngle N a) := by
  unfold znChar
  rw [mul_comm Complex.I _, Complex.exp_mul_I]
  simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

lemma norm_znChar (N : ℕ) (a : ZMod N) : ‖znChar N a‖ = 1 := by
  unfold znChar
  rw [mul_comm Complex.I _]
  exact Complex.norm_exp_ofReal_mul_I (znAngle N a)

lemma znChar_eq_exp_nat (N : ℕ) [NeZero N] (n : ℕ) :
    znChar N (n : ZMod N) =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hMod : ((n : ZMod N).val : ℕ) = n % N := ZMod.val_natCast N n
  have hDiv : (n : ℕ) = N * (n / N) + n % N := (Nat.div_add_mod n N).symm
  have hDiff : 2 * Real.pi * (n : ℝ) / (N : ℝ) - znAngle N (n : ZMod N) =
      ((n / N : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold znAngle; rw [hMod]
    have hCast : (n : ℝ) = (N : ℝ) * ((n / N : ℕ) : ℝ) + ((n % N : ℕ) : ℝ) := by
      exact_mod_cast hDiv
    field_simp [hNpos]; linarith
  have hEq : 2 * Real.pi * (n : ℝ) / (N : ℝ) =
      znAngle N (n : ZMod N) + ((n / N : ℕ) : ℝ) * (2 * Real.pi) := by linarith
  unfold znChar
  rw [hEq, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hMul : Complex.I * (((n / N : ℕ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
      ((n / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, hMul, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma znChar_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    znChar N (a + b) = znChar N a * znChar N b := by
  have ha : (a.val : ZMod N) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod N) = b := ZMod.natCast_zmod_val b
  rw [← ha, ← hb, ← Nat.cast_add, znChar_eq_exp_nat]
  rw [show znChar N (a.val : ZMod N) = Complex.exp (Complex.I * (znAngle N a : ℂ)) by rw [ha]; rfl]
  rw [show znChar N (b.val : ZMod N) = Complex.exp (Complex.I * (znAngle N b : ℂ)) by rw [hb]; rfl]
  rw [← Complex.exp_add]
  congr 1; unfold znAngle; push_cast; ring

lemma znChar_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    znChar N (-a) = starRingEnd ℂ (znChar N a) := by
  have h1 : znChar N a * znChar N (-a) = 1 := by
    rw [← znChar_add, add_neg_cancel, znChar_zero]
  have h2 : znChar N a * starRingEnd ℂ (znChar N a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_znChar]; simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

lemma znChar_sub (N : ℕ) [NeZero N] (a b : ZMod N) :
    znChar N (a - b) = znChar N a * starRingEnd ℂ (znChar N b) := by
  rw [sub_eq_add_neg, znChar_add, znChar_neg]

lemma znCos_neg (N : ℕ) [NeZero N] (a : ZMod N) : znCos N (-a) = znCos N a := by
  rw [← znChar_re, znChar_neg, Complex.conj_re, znChar_re]

lemma znPlaqWeight_pos (N : ℕ) (β : ℝ) (a : ZMod N) : 0 < znPlaqWeight N β a :=
  Real.exp_pos _

lemma znPlaqWeight_neg (N : ℕ) [NeZero N] (β : ℝ) (a : ZMod N) :
    znPlaqWeight N β (-a) = znPlaqWeight N β a := by
  simp [znPlaqWeight, znCos_neg]

lemma znChar_sum {ι : Type*} (N : ℕ) [NeZero N] (s : Finset ι) (f : ι → ZMod N) :
    znChar N (∑ i ∈ s, f i) = ∏ i ∈ s, znChar N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [znChar_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, znChar_add, ih]

lemma znChar_eq_one_iff {N : ℕ} [NeZero N] {a : ZMod N} : znChar N a = 1 ↔ a = 0 := by
  constructor
  · intro h
    have hRe : Real.cos (znAngle N a) = 1 := by
      rw [← znCos, ← znChar_re, h, Complex.one_re]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hAng0 : 0 ≤ znAngle N a := by unfold znAngle; positivity
    have hAngLt : znAngle N a < 2 * Real.pi := by
      unfold znAngle; rw [div_lt_iff₀ hNpos]
      have hcast : (a.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt a)
      nlinarith [Real.pi_pos]
    have hZero : znAngle N a = 0 := by
      by_contra hne
      have hPos : 0 < znAngle N a := lt_of_le_of_ne hAng0 (Ne.symm hne)
      have hLt1 : Real.cos (znAngle N a) < 1 := by
        rcases le_or_gt (znAngle N a) Real.pi with hle | hgt
        · rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hPos.le, hle⟩ hPos
        · rw [← Real.cos_two_pi_sub (znAngle N a), ← Real.cos_zero]
          exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    unfold znAngle at hZero
    have hVal0 : (a.val : ℝ) = 0 := by
      have hmul : 2 * Real.pi * (a.val : ℝ) = 0 :=
        (div_eq_zero_iff.mp hZero).resolve_right (ne_of_gt hNpos)
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    exact (ZMod.val_eq_zero a).mp (Nat.cast_eq_zero.mp hVal0)
  · rintro rfl; exact znChar_zero N

lemma znChar_inj {N : ℕ} [NeZero N] {a b : ZMod N} : znChar N a = znChar N b ↔ a = b := by
  constructor
  · intro h
    have hSub : znChar N (a - b) = 1 := by
      rw [znChar_sub, h, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_znChar]; simp
    exact sub_eq_zero.mp (znChar_eq_one_iff.mp hSub)
  · rintro rfl; rfl

lemma znChar_one_ne_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : znChar N 1 ≠ 1 := by
  intro h
  have h10 : (1 : ZMod N) = 0 := znChar_eq_one_iff.mp h
  have hVal := congrArg ZMod.val h10
  have : Fact (1 < N) := ⟨by omega⟩
  simp at hVal

/-- Exact character orthogonality on `ZMod N`: `∑_{a : ZMod N} χ(k * a) = N · δ_{k, 0}`. -/
theorem sum_znChar_mul {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ a : ZMod N, znChar N (k * a) = if k = 0 then (N : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [znChar_zero, ZMod.card]
  · have hShift : znChar N k * ∑ a : ZMod N, znChar N (k * a) = ∑ a : ZMod N, znChar N (k * a) := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod N, znChar N k * znChar N (k * a)
          = ∑ a : ZMod N, znChar N (k * (a + 1)) := Finset.sum_congr rfl fun a _ => by
            rw [← znChar_add]; congr 1; ring
        _ = ∑ a : ZMod N, znChar N (k * a) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun a => znChar N (k * a))
    have hne : znChar N k - 1 ≠ 0 := sub_ne_zero.mpr (mt znChar_eq_one_iff.mp hk)
    exact mul_left_cancel₀ hne (by linear_combination hShift)

/-- Real cosine orthogonality on `ZMod N`: `∑_{a : ZMod N} cos(2π k a / N) = N · δ_{k, 0}`. -/
theorem sum_znCos_mul {N : ℕ} [NeZero N] (k : ZMod N) :
    ∑ a : ZMod N, znCos N (k * a) = if k = 0 then (N : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_znChar_mul k)
  rw [Complex.re_sum] at h
  simp_rw [znChar_re] at h
  split_ifs at h ⊢ <;> simpa using h

/-- Strict cosine gap for every nonzero element `a ≠ 0` of `ZMod N` (`N ≥ 2`). -/
theorem znCos_le_cos_two_pi_div {N : ℕ} [NeZero N] (hN : 2 ≤ N) {a : ZMod N} (ha : a ≠ 0) :
    znCos N a ≤ Real.cos (2 * Real.pi / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hStepPos : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
  have hValPos : 1 ≤ a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)
  have hAngGe : 2 * Real.pi / (N : ℝ) ≤ znAngle N a := by
    unfold znAngle
    have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hValPos
    rw [div_le_div_iff_of_pos_right hNpos]; nlinarith [Real.pi_pos]
  have hAngLe : znAngle N a ≤ 2 * Real.pi - 2 * Real.pi / (N : ℝ) := by
    unfold znAngle
    have h2 : (a.val : ℝ) ≤ (N : ℝ) - 1 := by
      have hcast : (a.val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt a)
      linarith
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hStepLe : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  unfold znCos
  rcases le_or_gt (znAngle N a) Real.pi with hle | hgt
  · exact Real.strictAntiOn_cos.antitoneOn ⟨hStepPos, hStepLe⟩
      ⟨le_trans hStepPos hAngGe, hle⟩ hAngGe
  · rw [← Real.cos_two_pi_sub (znAngle N a)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hStepPos, hStepLe⟩
      ⟨by linarith, by linarith⟩ (by linarith)

/-- Strict positivity of the discrete excitation gap `1 - cos(2π / N)` for all `N ≥ 2`. -/
theorem one_sub_cos_two_pi_div_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < 1 - Real.cos (2 * Real.pi / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hPos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  have hLe : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
  have hLt : Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hPos.le, hLe⟩ hPos
  linarith

end ZNCharacters

/-! ### 2. 4D Finite-Temperature Lattice Geometry `S¹_{N_τ} × ℤ³` -/

section LatticeGeometry

/-- Spatial lattice site `x ∈ ℤ³`. -/
abbrev SpatialSite := Fin 3 → ℤ

/-- Unit step `+e_i` on `ℤ³`. -/
def step3 (x : SpatialSite) (i : Fin 3) : SpatialSite :=
  Function.update x i (x i + 1)

/-- Unit step `-e_i` on `ℤ³`. -/
def unstep3 (x : SpatialSite) (i : Fin 3) : SpatialSite :=
  Function.update x i (x i - 1)

lemma step3_unstep3 (x : SpatialSite) (i : Fin 3) : step3 (unstep3 x i) i = x := by
  funext j; by_cases h : j = i <;> simp [step3, unstep3, h]

lemma unstep3_step3 (x : SpatialSite) (i : Fin 3) : unstep3 (step3 x i) i = x := by
  funext j; by_cases h : j = i <;> simp [step3, unstep3, h]

lemma step3_comm (x : SpatialSite) (i j : Fin 3) :
    step3 (step3 x i) j = step3 (step3 x j) i := by
  funext k
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simp [step3]
    · simp [step3, hkj]
  · by_cases hkj : k = j
    · subst hkj; simp [step3, hki]
    · simp [step3, hki, hkj]

/-- Spatial `ℓ¹` distance on `ℤ³`. -/
def l1Dist3 (x y : SpatialSite) : ℕ :=
  ∑ i : Fin 3, (x i - y i).natAbs

/-- Spatial `ℓ∞` distance on `ℤ³`. -/
def linfDist3 (x y : SpatialSite) : ℕ :=
  Finset.univ.sup fun i : Fin 3 => (x i - y i).natAbs

lemma linfDist3_le_iff {x y : SpatialSite} {R : ℕ} :
    linfDist3 x y ≤ R ↔ ∀ i : Fin 3, (x i - y i).natAbs ≤ R := by
  simp [linfDist3, Finset.sup_le_iff]

/-- Centered spatial cube `B_L = [-L, L]^3 ⊂ ℤ³`. -/
noncomputable def spatialBox (L : ℕ) : Finset SpatialSite :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(L : ℤ)) (L : ℤ)

/-- Interior `B_L^∘ = (-L, L)^3 ⊂ ℤ³` of the centered spatial cube `B_L`. -/
noncomputable def spatialBoxInt (L : ℕ) : Finset SpatialSite :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Ioo (-(L : ℤ)) (L : ℤ)

lemma mem_spatialBox_iff {L : ℕ} {x : SpatialSite} :
    x ∈ spatialBox L ↔ ∀ i : Fin 3, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [spatialBox, Fintype.mem_piFinset]

lemma mem_spatialBoxInt_iff {L : ℕ} {x : SpatialSite} :
    x ∈ spatialBoxInt L ↔ ∀ i : Fin 3, -(L : ℤ) < x i ∧ x i < (L : ℤ) := by
  simp [spatialBoxInt, Fintype.mem_piFinset]

lemma spatialBoxInt_subset_spatialBox (L : ℕ) : spatialBoxInt L ⊆ spatialBox L := fun _ hx =>
  mem_spatialBox_iff.mpr fun i =>
    ⟨(mem_spatialBoxInt_iff.mp hx i).1.le, (mem_spatialBoxInt_iff.mp hx i).2.le⟩

lemma spatialBox_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : spatialBox L₁ ⊆ spatialBox L₂ := fun _ hx =>
  mem_spatialBox_iff.mpr fun i => by have hi := mem_spatialBox_iff.mp hx i; omega

lemma spatialBoxInt_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : spatialBoxInt L₁ ⊆ spatialBoxInt L₂ :=
  fun _ hx => mem_spatialBoxInt_iff.mpr fun i => by
    have hi := mem_spatialBoxInt_iff.mp hx i; omega

lemma zero_mem_spatialBox (L : ℕ) : (0 : SpatialSite) ∈ spatialBox L :=
  mem_spatialBox_iff.mpr fun _ => by simp

lemma zero_mem_spatialBoxInt {L : ℕ} (hL : 1 ≤ L) : (0 : SpatialSite) ∈ spatialBoxInt L :=
  mem_spatialBoxInt_iff.mpr fun _ => by simp; omega

/-- Three unordered spatial planes in `ℤ³`. -/
inductive SpatialPlane : Type
  | xy | xz | yz
  deriving DecidableEq

instance : Fintype SpatialPlane where
  elems := {.xy, .xz, .yz}
  complete x := by cases x <;> simp

/-- First coordinate direction of a spatial plane. -/
def SpatialPlane.dir1 : SpatialPlane → Fin 3
  | .xy => 0
  | .xz => 0
  | .yz => 1

/-- Second coordinate direction of a spatial plane (`dir1 < dir2`). -/
def SpatialPlane.dir2 : SpatialPlane → Fin 3
  | .xy => 1
  | .xz => 2
  | .yz => 2

lemma SpatialPlane.dir1_ne_dir2 (pl : SpatialPlane) : pl.dir1 ≠ pl.dir2 := by
  cases pl <;> decide

/-- Directed links of the 4D finite-temperature lattice `S¹_{N_τ} × ℤ³`. -/
inductive FTLink (Nτ : ℕ) : Type
  | time (t : ZMod Nτ) (x : SpatialSite) : FTLink Nτ
  | space (t : ZMod Nτ) (x : SpatialSite) (i : Fin 3) : FTLink Nτ
  deriving DecidableEq

/-- Elementary plaquettes of `S¹_{N_τ} × ℤ³`: temporal `(t, x, i)` and spatial `(t, x, pl)`. -/
inductive FTPlaq (Nτ : ℕ) : Type
  | temp (t : ZMod Nτ) (x : SpatialSite) (i : Fin 3) : FTPlaq Nτ
  | space (t : ZMod Nτ) (x : SpatialSite) (pl : SpatialPlane) : FTPlaq Nτ
  deriving DecidableEq

/-- Oriented `ℤ_N` plaquette field strength on `S¹_{N_τ} × ℤ³`. -/
def plaqField {Nτ N : ℕ} (A : FTLink Nτ → ZMod N) : FTPlaq Nτ → ZMod N
  | .temp t x i =>
      A (.time t x) + A (.space (t + 1) x i) - A (.time t (step3 x i)) - A (.space t x i)
  | .space t x pl =>
      A (.space t x pl.dir1) + A (.space t (step3 x pl.dir1) pl.dir2) -
        A (.space t (step3 x pl.dir2) pl.dir1) - A (.space t x pl.dir2)

/-- Polyakov loop phase `Φ(x) = ∑_{t ∈ ZMod N_τ} A_{(t, x), \hat{0}} ∈ ZMod N`. -/
def polyakovPhase {Nτ N : ℕ} [NeZero Nτ] (A : FTLink Nτ → ZMod N) (x : SpatialSite) : ZMod N :=
  ∑ t : ZMod Nτ, A (.time t x)

/-- Polyakov loop `P(x) = ∏_{t ∈ ZMod N_τ} exp(2π i A_{(t, x), \hat{0}} / N) ∈ ℂ`. -/
noncomputable def polyakovLoop {Nτ N : ℕ} [NeZero Nτ] (A : FTLink Nτ → ZMod N)
    (x : SpatialSite) : ℂ :=
  znChar N (polyakovPhase A x)

lemma polyakovLoop_eq_prod {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (A : FTLink Nτ → ZMod N) (x : SpatialSite) :
    polyakovLoop A x = ∏ t : ZMod Nτ, znChar N (A (.time t x)) :=
  znChar_sum N Finset.univ (fun t => A (.time t x))

/-- **Exact Temporal-Plaquette Sum Identity (`∀ N_τ ≥ 1`, including `N_τ = 1`):**
summing the `N_τ` temporal plaquettes over the periodic Euclidean time circle `S¹_{N_τ}` above
any spatial edge `(x, x + e_i)` telescopes the spatial links identically to `0`, leaving
`Φ(x) - Φ(x + e_i)`. -/
theorem sum_tempPlaq_eq_polyakovPhase_sub {Nτ N : ℕ} [NeZero Nτ]
    (A : FTLink Nτ → ZMod N) (x : SpatialSite) (i : Fin 3) :
    ∑ t : ZMod Nτ, plaqField A (.temp t x i) =
      polyakovPhase A x - polyakovPhase A (step3 x i) := by
  simp only [plaqField, polyakovPhase, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hShift : ∑ t : ZMod Nτ, A (.space (t + 1) x i) = ∑ t : ZMod Nτ, A (.space t x i) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod Nτ)) (fun t => A (.space t x i))
  rw [hShift]; abel

/-- Global `ℤ_N` center transformation `T_k`: shifts every temporal link on time slice `t = 0`
by `+k` and leaves all other links unchanged. -/
def centerShiftGlobal {Nτ N : ℕ} (k : ZMod N) (A : FTLink Nτ → ZMod N) : FTLink Nτ → ZMod N
  | .time t x => A (.time t x) + if t = 0 then k else 0
  | .space t x i => A (.space t x i)

lemma centerShiftGlobal_zero {Nτ N : ℕ} (A : FTLink Nτ → ZMod N) :
    centerShiftGlobal (0 : ZMod N) A = A := by
  funext e; cases e <;> simp [centerShiftGlobal]

lemma centerShiftGlobal_add {Nτ N : ℕ} (k₁ k₂ : ZMod N) (A : FTLink Nτ → ZMod N) :
    centerShiftGlobal k₁ (centerShiftGlobal k₂ A) = centerShiftGlobal (k₁ + k₂) A := by
  funext e; cases e with
  | time t x => by_cases h : t = 0 <;> simp [centerShiftGlobal, h]; abel
  | space t x i => simp [centerShiftGlobal]

/-- Exact invariance of EVERY plaquette (temporal and spatial) under the `ℤ_N` center shift `T_k`. -/
theorem plaqField_centerShiftGlobal {Nτ N : ℕ} (k : ZMod N)
    (A : FTLink Nτ → ZMod N) (p : FTPlaq Nτ) :
    plaqField (centerShiftGlobal k A) p = plaqField A p := by
  cases p with
  | temp t x i => simp only [plaqField, centerShiftGlobal]; abel
  | space t x pl => rfl

/-- Exact covariance of the Polyakov loop phase under `T_k`: `Φ(T_k A, x) = Φ(A, x) + k`. -/
theorem polyakovPhase_centerShiftGlobal {Nτ N : ℕ} [NeZero Nτ] (k : ZMod N)
    (A : FTLink Nτ → ZMod N) (x : SpatialSite) :
    polyakovPhase (centerShiftGlobal k A) x = polyakovPhase A x + k := by
  simp only [polyakovPhase, centerShiftGlobal, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Exact covariance of the Polyakov loop under `T_k`: `P(T_k A, x) = ω^k P(A, x)`. -/
theorem polyakovLoop_centerShiftGlobal {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (A : FTLink Nτ → ZMod N) (x : SpatialSite) :
    polyakovLoop (centerShiftGlobal k A) x = znChar N k * polyakovLoop A x := by
  rw [polyakovLoop, polyakovPhase_centerShiftGlobal, znChar_add, mul_comm]; rfl

end LatticeGeometry

/-! ### 3. Polymorphic Klarner–Peierls Frontier Cluster Counting -/

section FrontierCounting

/-- Induced adjacency on a finite vertex set `S` given a neighbor map `nbrs : V → Finset V`. -/
def adjIn {V : Type*} (nbrs : V → Finset V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ v ∈ nbrs u

/-- Finite subsets `S ⊆ U` of size `m` whose every element is reachable in `S` from frontier `F`. -/
noncomputable def frontierClusters {V : Type*} [DecidableEq V] (nbrs : V → Finset V)
    (U F : Finset V) (m : ℕ) : Finset (Finset V) := by
  classical
  exact U.powerset.filter fun S =>
    S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn nbrs S) p q

lemma mem_frontierClusters_iff {V : Type*} [DecidableEq V] {nbrs : V → Finset V}
    {U F S : Finset V} {m : ℕ} :
    S ∈ frontierClusters nbrs U F m ↔
      S ⊆ U ∧ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn nbrs S) p q := by
  classical simp [frontierClusters]

/-- **Universal Klarner–Peierls Frontier Cluster Counting Bound:**
In any graph `(V, nbrs)` of maximum degree `≤ D`, the number of `m`-element subsets `S ⊆ U`
every element of which is reachable in `S` from a frontier `F` is at most `2^|F| · (2^D)^m`. -/
theorem card_frontierClusters_le {V : Type*} [DecidableEq V] {nbrs : V → Finset V} {D : ℕ}
    (hDeg : ∀ v : V, (nbrs v).card ≤ D) (U : Finset V) :
    ∀ (m : ℕ) (F : Finset V), (frontierClusters nbrs U F m).card ≤ 2 ^ F.card * (2 ^ D) ^ m
  | 0, F => by
    classical
    calc (frontierClusters nbrs U F 0).card
        ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card fun S hS =>
          Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_frontierClusters_iff.mp hS).2.1)
      _ ≤ 2 ^ F.card * (2 ^ D) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset V), G.card = k →
        (frontierClusters nbrs U G (m + 1)).card ≤ 2 ^ k * (2 ^ D) ^ (m + 1) from
      hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG
      have hEmp : frontierClusters nbrs U G (m + 1) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
          rcases mem_frontierClusters_iff.mp hS with ⟨_, hCardS, hReach⟩
          rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
          rcases hReach q hq with ⟨p, _, hpG, _⟩
          rw [Finset.card_eq_zero.mp hG] at hpG
          exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG
      rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r
      have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (frontierClusters nbrs U G (m + 1)).filter (fun S => r ∈ S)
      set C0 := (frontierClusters nbrs U G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (frontierClusters nbrs U G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (frontierClusters nbrs U G (m + 1)).card
            = ∑ _S ∈ frontierClusters nbrs U G (m + 1), 1 := by simp
          _ = ∑ S ∈ frontierClusters nbrs U G (m + 1),
                ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
              Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ D) ^ (m + 1) :=
        le_trans (Finset.card_le_card fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩
          rcases mem_frontierClusters_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
          refine mem_frontierClusters_iff.mpr ⟨hSubU, hCard, fun q hq => ?_⟩
          rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩
          exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩)
          (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ D) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClusters nbrs U (G' ∪ nbrs r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩
          rcases mem_frontierClusters_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
          refine mem_frontierClusters_iff.mpr
            ⟨(Finset.erase_subset r S).trans hSubU,
              by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩
          rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ nbrs r ∧
                Relation.ReflTransGen (adjIn nbrs (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl =>
              intro hne
              exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩,
                Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har
                exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩,
                  Finset.mem_union_right _ hac.2.2, .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩
                exact ⟨p, hp, hpF,
                  hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩,
                    Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset V => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          have hr1 := (Finset.mem_filter.mp hS₁).2
          have hr2 := (Finset.mem_filter.mp hS₂).2
          dsimp only at hEq
          rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, hEq]
        have hCardLe : C1.card ≤ (frontierClusters nbrs U (G' ∪ nbrs r) m).card :=
          Finset.card_le_card_of_injOn (fun S => S.erase r) hMaps hInj
        have hUnionCard : (G' ∪ nbrs r).card ≤ k + D :=
          (Finset.card_union_le G' (nbrs r)).trans (by rw [hG'Card]; exact Nat.add_le_add_left (hDeg r) k)
        calc C1.card ≤ (frontierClusters nbrs U (G' ∪ nbrs r) m).card := hCardLe
          _ ≤ 2 ^ (G' ∪ nbrs r).card * (2 ^ D) ^ m := card_frontierClusters_le hDeg U m (G' ∪ nbrs r)
          _ ≤ 2 ^ (k + D) * (2 ^ D) ^ m :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hUnionCard)
          _ = 2 ^ k * (2 ^ D) ^ (m + 1) := by rw [pow_add, pow_succ]; ring
      calc (frontierClusters nbrs U G (m + 1)).card = C1.card + C0.card := hSplit
        _ ≤ 2 ^ k * (2 ^ D) ^ (m + 1) + 2 ^ k * (2 ^ D) ^ (m + 1) := Nat.add_le_add hC1 hC0
        _ = 2 ^ (k + 1) * (2 ^ D) ^ (m + 1) := by rw [pow_succ]; ring

end FrontierCounting

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
