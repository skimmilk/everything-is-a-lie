/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DZNBase

/-!
# 3+1D `ℤ_N` Toric Code Cohomology & Exact `N³`-Fold Topological Ground-State Degeneracy

Proves on every periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`N ≥ 2`, `Lx, Ly, Lz ≥ 2`):

1. **Exact 3D Spanning-Tree Gauge Fixing over `ZMod N`:** Every flat `ℤ_N` connection `A`
   (`d1 A = 0`) satisfies `A = canonFlat (holX A) (holY A) (holZ A) + d0 (gaugePot A)`.
2. **Exact First Cohomology `H¹(T³; ℤ_N) ≃ (ℤ_N)³`:** Constructs the canonical `ZMod N`-linear
   isomorphism `h1Torus3DEquiv : ker(d1) / im(d0) ≃ₗ[ZMod N] (ZMod N × ZMod N × ZMod N)` via the
   3 non-contractible Wilson-line holonomies and proves `Fintype.card (H1Torus3D N Lx Ly Lz) = N ^ 3`.
3. **Volume-Independent `N³`-Fold Topological GSD:** Characterizes `groundSpace3DZN` as states
   supported on flat connections depending solely on `(holX A, holY A, holZ A)` and proves
   `Module.finrank ℂ (groundSpace3DZN N Lx Ly Lz) = N ^ 3`.
-/

namespace EverythingIsALie.TQFT.ToricCode3DZN

/-! ### 1. Cycle Holonomies and 3D Spanning-Tree Gauge Fixing over `ZMod N` -/

/-- Holonomies around the 3 non-contractible 1-cycles of `T³(Lx, Ly, Lz)`. -/
def holX {N Lx Ly Lz : ℕ} [NeZero Lx] (A : Cfg3D N Lx Ly Lz) : ZMod N :=
  ∑ x : ZMod Lx, A ((x, 0, 0), 0)
def holY {N Lx Ly Lz : ℕ} [NeZero Ly] (A : Cfg3D N Lx Ly Lz) : ZMod N :=
  ∑ y : ZMod Ly, A ((0, y, 0), 1)
def holZ {N Lx Ly Lz : ℕ} [NeZero Lz] (A : Cfg3D N Lx Ly Lz) : ZMod N :=
  ∑ z : ZMod Lz, A ((0, 0, z), 2)

/-- Canonical flat `ℤ_N` connection with cycle holonomies `(a, b, c) ∈ (ZMod N)³`. -/
def canonFlat {N Lx Ly Lz : ℕ} (a b c : ZMod N) : Cfg3D N Lx Ly Lz
  | ((x, _, _), 0) => if x = -1 then a else 0
  | ((_, y, _), 1) => if y = -1 then b else 0
  | ((_, _, z), 2) => if z = -1 then c else 0

private lemma zmod_const_of_step {L : ℕ} [NeZero L] {α : Type*} (f : ZMod L → α)
    (hstep : ∀ t : ZMod L, f (t + 1) = f t) (t : ZMod L) : f t = f 0 := by
  have hnat : ∀ n : ℕ, f (n : ZMod L) = f 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  simpa [ZMod.natCast_zmod_val] using hnat t.val

private lemma sum_zmod_sub_shift {N L : ℕ} [NeZero L] (g : ZMod L → ZMod N) :
    (∑ t : ZMod L, (g (t + 1) - g t)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ t : ZMod L, g (t + 1)) = ∑ t : ZMod L, g t :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [h, sub_self]

lemma holX_add {N Lx Ly Lz : ℕ} [NeZero Lx] (A B : Cfg3D N Lx Ly Lz) :
    holX (A + B) = holX A + holX B := by simp [holX, Finset.sum_add_distrib]
lemma holY_add {N Lx Ly Lz : ℕ} [NeZero Ly] (A B : Cfg3D N Lx Ly Lz) :
    holY (A + B) = holY A + holY B := by simp [holY, Finset.sum_add_distrib]
lemma holZ_add {N Lx Ly Lz : ℕ} [NeZero Lz] (A B : Cfg3D N Lx Ly Lz) :
    holZ (A + B) = holZ A + holZ B := by simp [holZ, Finset.sum_add_distrib]
lemma holX_smul {N Lx Ly Lz : ℕ} [NeZero Lx] (r : ZMod N) (A : Cfg3D N Lx Ly Lz) :
    holX (r • A) = r * holX A := by simp [holX, Finset.mul_sum]
lemma holY_smul {N Lx Ly Lz : ℕ} [NeZero Ly] (r : ZMod N) (A : Cfg3D N Lx Ly Lz) :
    holY (r • A) = r * holY A := by simp [holY, Finset.mul_sum]
lemma holZ_smul {N Lx Ly Lz : ℕ} [NeZero Lz] (r : ZMod N) (A : Cfg3D N Lx Ly Lz) :
    holZ (r • A) = r * holZ A := by simp [holZ, Finset.mul_sum]

lemma holX_d0 {N Lx Ly Lz : ℕ} [NeZero Lx] (lam : V Lx Ly Lz → ZMod N) : holX (d0 lam) = 0 :=
  sum_zmod_sub_shift fun x => lam (x, 0, 0)
lemma holY_d0 {N Lx Ly Lz : ℕ} [NeZero Ly] (lam : V Lx Ly Lz → ZMod N) : holY (d0 lam) = 0 :=
  sum_zmod_sub_shift fun y => lam (0, y, 0)
lemma holZ_d0 {N Lx Ly Lz : ℕ} [NeZero Lz] (lam : V Lx Ly Lz → ZMod N) : holZ (d0 lam) = 0 :=
  sum_zmod_sub_shift fun z => lam (0, 0, z)

lemma d1_canonFlat {N Lx Ly Lz : ℕ} (a b c : ZMod N) :
    d1 (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = 0 := by
  funext ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> simp only [d1, plaqDirs, step, canonFlat, Pi.zero_apply] <;> ring

lemma holX_canonFlat {N Lx Ly Lz : ℕ} [NeZero Lx] (a b c : ZMod N) :
    holX (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = a := by simp [holX, canonFlat]
lemma holY_canonFlat {N Lx Ly Lz : ℕ} [NeZero Ly] (a b c : ZMod N) :
    holY (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = b := by simp [holY, canonFlat]
lemma holZ_canonFlat {N Lx Ly Lz : ℕ} [NeZero Lz] (a b c : ZMod N) :
    holZ (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = c := by simp [holZ, canonFlat]

private def prefixSum {N L : ℕ} (g : ZMod L → ZMod N) (t : ZMod L) : ZMod N :=
  ∑ i ∈ Finset.range t.val, g (i : ZMod L)

private lemma zmod_prefixSum_step {N L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (g : ZMod L → ZMod N) (t : ZMod L) :
    g t - (prefixSum g (t + 1) - prefixSum g t) = if t = -1 then ∑ u : ZMod L, g u else 0 := by
  have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one'']; omega
  by_cases hlt : t.val + 1 < L
  · have hval : (t + 1).val = t.val + 1 := by rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hne : t ≠ -1 := fun h => by
      have h0 : (t + 1).val = 0 := by simp [h]
      omega
    rw [if_neg hne]; unfold prefixSum
    rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]; ring
  · have hlt' := ZMod.val_lt t
    have heq : t.val + 1 = L := by omega
    have ht1 : t + 1 = 0 := by
      have hcast : ((t.val + 1 : ℕ) : ZMod L) = 0 := by rw [heq, ZMod.natCast_self]
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
    have htneg : t = -1 := eq_neg_of_add_eq_zero_left ht1
    rw [if_pos htneg, ht1]; unfold prefixSum
    rw [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, zero_sub, sub_neg_eq_add, add_comm]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val t]
    rw [← Finset.sum_range_succ, heq]
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      have hfin : (∑ u : ZMod (n + 1), g (u.val : ZMod (n + 1))) = ∑ u : ZMod (n + 1), g u :=
        Finset.sum_congr rfl fun u _ => by rw [ZMod.natCast_zmod_val]
      rw [← hfin]; exact (Fin.sum_univ_eq_sum_range (fun i => g (i : ZMod (n + 1))) (n + 1)).symm

/-- Explicit 3D spanning-tree gauge potential integrating `A` along `x`, then `y`, then `z`. -/
def gaugePot {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) : V Lx Ly Lz → ZMod N
  | (x, y, z) =>
    prefixSum (fun x' => A ((x', 0, 0), 0)) x +
    prefixSum (fun y' => A ((x, y', 0), 1)) y +
    prefixSum (fun z' => A ((x, y, z'), 2)) z

private lemma sum_eq_of_curl_zero {N L : ℕ} [NeZero L] (a b c : ZMod L → ZMod N)
    (h : ∀ t, a t + b t - a (t + 1) - c t = 0) : (∑ t : ZMod L, b t) = ∑ t : ZMod L, c t := by
  have hsum : ∑ t : ZMod L, (a t + b t - a (t + 1) - c t) = 0 := Finset.sum_eq_zero fun t _ => h t
  have hre : (∑ t : ZMod L, b t) - (∑ t : ZMod L, c t) =
      (∑ t : ZMod L, (a t + b t - a (t + 1) - c t)) + ∑ t : ZMod L, (a (t + 1) - a t) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, sum_zmod_sub_shift, add_zero] at hre
  exact sub_eq_zero.mp hre

/-- **3D Spanning-Tree Gauge Fixing over `ZMod N`:** every flat `ℤ_N` connection on `T³` is gauge
equivalent to `canonFlat (holX A) (holY A) (holZ A)` via `gaugePot A`. -/
theorem flat_eq_canonFlat_add_d0 {N Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {A : Cfg3D N Lx Ly Lz} (hA : IsFlat A) :
    A = canonFlat (holX A) (holY A) (holZ A) + d0 (gaugePot A) := by
  let A' : Cfg3D N Lx Ly Lz := A - d0 (gaugePot A)
  have hA' : ∀ p, d1 A' p = 0 := fun p => by
    have := congrFun (d1_sub_d0 A (gaugePot A)) p; rw [hA] at this; exact this
  have hfl : ∀ p, d1 A p = 0 := fun p => congrFun hA p
  have hz_hol : ∀ x y, (∑ z' : ZMod Lz, A ((x, y, z'), 2)) = holZ A := fun x y => by
    rw [zmod_const_of_step (fun y' => ∑ z', A ((x, y', z'), 2))
      (fun y' => sum_eq_of_curl_zero (fun z' => A ((x, y', z'), 1))
        (fun z' => A ((x, y' + 1, z'), 2)) (fun z' => A ((x, y', z'), 2))
        (fun z' => hfl ((x, y', z'), 0))) y,
      zmod_const_of_step (fun x' => ∑ z', A ((x', 0, z'), 2))
      (fun x' => sum_eq_of_curl_zero (fun z' => A ((x', 0, z'), 0))
        (fun z' => A ((x' + 1, 0, z'), 2)) (fun z' => A ((x', 0, z'), 2))
        (fun z' => by have h := hfl ((x', 0, z'), 1); simp only [d1, plaqDirs, step] at h; linear_combination -h)) x]
    rfl
  have hy_hol : ∀ x, (∑ y' : ZMod Ly, A ((x, y', 0), 1)) = holY A := fun x =>
    zmod_const_of_step (fun x' => ∑ y', A ((x', y', 0), 1))
      (fun x' => sum_eq_of_curl_zero (fun y' => A ((x', y', 0), 0))
        (fun y' => A ((x' + 1, y', 0), 1)) (fun y' => A ((x', y', 0), 1))
        (fun y' => hfl ((x', y', 0), 2))) x
  have hA'2 : ∀ x y z, A' ((x, y, z), 2) = if z = -1 then holZ A else 0 := fun x y z => by
    have hred : A' ((x, y, z), 2) = A ((x, y, z), 2) -
        (prefixSum (fun z' => A ((x, y, z'), 2)) (z + 1) -
          prefixSum (fun z' => A ((x, y, z'), 2)) z) := by
      simp only [A', Pi.sub_apply, d0, step, gaugePot]; ring
    rw [hred, zmod_prefixSum_step hLz (fun z' => A ((x, y, z'), 2)) z, hz_hol]
  have hA'1 : ∀ x y z, A' ((x, y, z), 1) = if y = -1 then holY A else 0 := fun x y z => by
    rw [zmod_const_of_step (fun z' => A' ((x, y, z'), 1)) (fun z' => by
      have hf := hA' ((x, y, z'), 0); simp only [d1, plaqDirs, step, hA'2] at hf; linear_combination -hf) z]
    have hp0 : ∀ g : ZMod Lz → ZMod N, prefixSum g 0 = 0 := fun g => by simp [prefixSum, ZMod.val_zero]
    have hred : A' ((x, y, 0), 1) = A ((x, y, 0), 1) -
        (prefixSum (fun y' => A ((x, y', 0), 1)) (y + 1) -
          prefixSum (fun y' => A ((x, y', 0), 1)) y) := by
      simp only [A', Pi.sub_apply, d0, step, gaugePot, hp0, add_zero]; ring
    rw [hred, zmod_prefixSum_step hLy (fun y' => A ((x, y', 0), 1)) y, hy_hol]
  have hA'0 : ∀ x y z, A' ((x, y, z), 0) = if x = -1 then holX A else 0 := fun x y z => by
    rw [zmod_const_of_step (fun z' => A' ((x, y, z'), 0)) (fun z' => by
      have hf := hA' ((x, y, z'), 1); simp only [d1, plaqDirs, step, hA'2] at hf; linear_combination hf) z,
      zmod_const_of_step (fun y' => A' ((x, y', 0), 0)) (fun y' => by
      have hf := hA' ((x, y', 0), 2); simp only [d1, plaqDirs, step, hA'1] at hf; linear_combination -hf) y]
    have hp0Y : ∀ g : ZMod Ly → ZMod N, prefixSum g 0 = 0 := fun g => by simp [prefixSum, ZMod.val_zero]
    have hp0Z : ∀ g : ZMod Lz → ZMod N, prefixSum g 0 = 0 := fun g => by simp [prefixSum, ZMod.val_zero]
    have hred : A' ((x, 0, 0), 0) = A ((x, 0, 0), 0) -
        (prefixSum (fun x' => A ((x', 0, 0), 0)) (x + 1) -
          prefixSum (fun x' => A ((x', 0, 0), 0)) x) := by
      simp only [A', Pi.sub_apply, d0, step, gaugePot, hp0Y, hp0Z, add_zero]
    rw [hred, zmod_prefixSum_step hLx (fun x' => A ((x', 0, 0), 0)) x]; rfl
  have hA'eq : A' = canonFlat (holX A) (holY A) (holZ A) := by
    funext ⟨⟨x, y, z⟩, d⟩; fin_cases d
    · exact hA'0 x y z
    · exact hA'1 x y z
    · exact hA'2 x y z
  calc A = A' + d0 (gaugePot A) := (sub_add_cancel _ _).symm
    _ = canonFlat (holX A) (holY A) (holZ A) + d0 (gaugePot A) := by rw [hA'eq]

/-! ### 2. Exact First Cohomology `H¹(T³; ℤ_N) ≃ (ZMod N)³` -/

/-- `d0` valued in `ker(d1)` (`im(d0) ⊆ ker(d1)`). -/
def d0IntoKer (N Lx Ly Lz : ℕ) :
    (V Lx Ly Lz → ZMod N) →ₗ[ZMod N] LinearMap.ker (d1Lin N Lx Ly Lz) where
  toFun lam := ⟨d0 lam, d1_comp_d0 lam⟩
  map_add' _ _ := Subtype.ext (d0_add _ _)
  map_smul' _ _ := Subtype.ext (d0_smul _ _)

/-- First cohomology group `H¹(T³; ℤ_N) = ker(d1) / im(d0)`. -/
abbrev H1Torus3D (N Lx Ly Lz : ℕ) :=
  LinearMap.ker (d1Lin N Lx Ly Lz) ⧸ LinearMap.range (d0IntoKer N Lx Ly Lz)

/-- Canonical `ZMod N`-linear isomorphism `H¹(T³; ℤ_N) ≃ₗ[ZMod N] (ZMod N)³` via `(holX, holY, holZ)`. -/
def h1Torus3DEquiv {N Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    H1Torus3D N Lx Ly Lz ≃ₗ[ZMod N] (ZMod N × ZMod N × ZMod N) :=
  let holMap : LinearMap.ker (d1Lin N Lx Ly Lz) →ₗ[ZMod N] (ZMod N × ZMod N × ZMod N) :=
    { toFun := fun A => (holX A.1, holY A.1, holZ A.1)
      map_add' := fun _ _ => Prod.ext (holX_add _ _) (Prod.ext (holY_add _ _) (holZ_add _ _))
      map_smul' := fun _ _ => Prod.ext (holX_smul _ _) (Prod.ext (holY_smul _ _) (holZ_smul _ _)) }
  let toF : H1Torus3D N Lx Ly Lz →ₗ[ZMod N] (ZMod N × ZMod N × ZMod N) :=
    Submodule.liftQ _ holMap fun _ hA => by
      rcases LinearMap.mem_range.mp hA with ⟨lam, rfl⟩
      simp [holMap, d0IntoKer, holX_d0, holY_d0, holZ_d0]
  { toFun := toF
    map_add' := toF.map_add
    map_smul' := toF.map_smul
    invFun := fun t => Submodule.Quotient.mk ⟨canonFlat t.1 t.2.1 t.2.2, d1_canonFlat _ _ _⟩
    left_inv := fun q => Submodule.Quotient.induction_on _ q fun ⟨A, hA⟩ => by
      change (Submodule.Quotient.mk
        (⟨canonFlat (holX A) (holY A) (holZ A), d1_canonFlat _ _ _⟩ : LinearMap.ker (d1Lin N Lx Ly Lz)) :
          H1Torus3D N Lx Ly Lz) =
        Submodule.Quotient.mk (⟨A, hA⟩ : LinearMap.ker (d1Lin N Lx Ly Lz))
      rw [Submodule.Quotient.eq]
      refine ⟨-gaugePot A, Subtype.ext ?_⟩
      change d0 (-gaugePot A) = canonFlat (holX A) (holY A) (holZ A) - A
      rw [d0_neg]
      have hfix := flat_eq_canonFlat_add_d0 hLx hLy hLz hA
      linear_combination hfix
    right_inv := fun ⟨a, b, c⟩ => by
      change (holX (canonFlat a b c), holY (canonFlat a b c), holZ (canonFlat a b c)) = (a, b, c)
      rw [holX_canonFlat, holY_canonFlat, holZ_canonFlat] }

/-- Exact cohomology cardinality `|H¹(T³; ℤ_N)| = N ^ 3`. -/
theorem card_h1Torus3D {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Nat.card (H1Torus3D N Lx Ly Lz) = N ^ 3 := by
  rw [Nat.card_congr (h1Torus3DEquiv (N := N) hLx hLy hLz).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]; ring

theorem fintype_card_h1Torus3D {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]
    [Fintype (H1Torus3D N Lx Ly Lz)] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Fintype.card (H1Torus3D N Lx Ly Lz) = N ^ 3 := by
  rw [Fintype.card_congr (h1Torus3DEquiv (N := N) hLx hLy hLz).toEquiv]
  simp [ZMod.card]; ring

/-! ### 3. Homological Ground States and Exact `N³`-Fold Topological GSD -/

section GroundStateDegeneracy
variable {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Unnormalized homological ground-state vector supported on flat connections with holonomies `(a,b,c)`. -/
def gsVec3DZN (a b c : ZMod N) : Hilb3D N Lx Ly Lz :=
  open Classical in fun A => if IsFlat A ∧ holX A = a ∧ holY A = b ∧ holZ A = c then 1 else 0

theorem gsVec3DZN_mem_groundSpace (a b c : ZMod N) :
    gsVec3DZN (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c ∈ groundSpace3DZN N Lx Ly Lz := by
  classical
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun v => funext fun A => ?_, fun p => funext fun A => ?_⟩
  · have hinv : ∀ k : ZMod N, gsVec3DZN a b c (A - d0 (Pi.single v k)) = gsVec3DZN a b c A := fun k => by
      have hsub : A - d0 (Pi.single v k) = A + d0 (-Pi.single v k) := by rw [d0_neg, sub_eq_add_neg]
      simp only [gsVec3DZN, hsub, IsFlat, d1_add_d0, holX_add, holX_d0, holY_add, holY_d0,
        holZ_add, holZ_d0, add_zero]
    simp only [starProj_apply, hinv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hN]
  · simp only [plaqProj_apply, gsVec3DZN]
    by_cases hfl : IsFlat A ∧ holX A = a ∧ holY A = b ∧ holZ A = c
    · have hp : d1 A p = 0 := congrFun hfl.1 p
      rw [if_pos hfl, if_pos hp]
    · rw [if_neg hfl]; split_ifs <;> rfl

/-- Every ground-state vector is invariant under arbitrary `ℤ_N` local gauge transformations. -/
theorem groundSpace3DZN_gauge_inv {ψ : Hilb3D N Lx Ly Lz} (hψ : ψ ∈ groundSpace3DZN N Lx Ly Lz)
    (lam : V Lx Ly Lz → ZMod N) (A : Cfg3D N Lx Ly Lz) : ψ (A - d0 lam) = ψ A := by
  have hshift : ∀ (v : V Lx Ly Lz) (k : ZMod N), starShift v k ψ = ψ := fun v k => by
    calc starShift v k ψ = starShift v k (starProj N Lx Ly Lz v ψ) := by rw [hψ.1 v]
      _ = (starShift v k * starProj N Lx Ly Lz v) ψ := rfl
      _ = starProj N Lx Ly Lz v ψ := by rw [starShift_mul_starProj]
      _ = ψ := hψ.1 v
  have hlam : lam = ∑ v : V Lx Ly Lz, Pi.single v (lam v) := by
    funext w; rw [Finset.sum_apply, Finset.sum_eq_single w
      (fun v _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp)]; simp
  have hd0sum : d0 lam = ∑ v : V Lx Ly Lz, d0 (Pi.single v (lam v)) := by
    conv_lhs => rw [hlam]
    exact map_sum (d0Lin N Lx Ly Lz) (fun v => Pi.single v (lam v)) Finset.univ
  have hprod : ketShift (d0 lam) ψ = ψ := by
    rw [hd0sum, ← noncommProd_ketShift]
    have hind : ∀ S : Finset (V Lx Ly Lz),
        S.noncommProd (fun v => ketShift (d0 (Pi.single v (lam v))))
          (ketShift_pairwise_comm S _) ψ = ψ := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [Finset.noncommProd_empty]
      | insert v S hv ih =>
        rw [Finset.noncommProd_insert_of_notMem S v _ _ hv, Module.End.mul_apply, ih]
        exact hshift v (lam v)
    exact hind Finset.univ
  exact congrFun hprod A

theorem groundSpace3DZN_gauge_inv_add {ψ : Hilb3D N Lx Ly Lz} (hψ : ψ ∈ groundSpace3DZN N Lx Ly Lz)
    (lam : V Lx Ly Lz → ZMod N) (A : Cfg3D N Lx Ly Lz) : ψ (A + d0 lam) = ψ A := by
  simpa [d0_neg, sub_neg_eq_add] using groundSpace3DZN_gauge_inv hψ (-lam) A

/-- Explicit characterization of `groundSpace3DZN`: supported on flat connections and depending
solely on the 3 non-contractible cycle holonomies `(holX A, holY A, holZ A)`. -/
theorem mem_groundSpace3DZN_iff (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (ψ : Hilb3D N Lx Ly Lz) :
    ψ ∈ groundSpace3DZN N Lx Ly Lz ↔
      (∀ A, ¬ IsFlat A → ψ A = 0) ∧
      (∀ A, IsFlat A → ψ A = ψ (canonFlat (holX A) (holY A) (holZ A))) := by
  constructor
  · intro hψ
    refine ⟨fun A hnot => ?_, fun A hflat => ?_⟩
    · have hex : ∃ p, d1 A p ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot (funext hall)
      rcases hex with ⟨p, hp⟩
      have hbp := congrFun (hψ.2 p) A; simp [plaqProj_apply, hp] at hbp; exact hbp.symm
    · conv_lhs => rw [flat_eq_canonFlat_add_d0 hLx hLy hLz hflat]
      exact groundSpace3DZN_gauge_inv_add hψ (gaugePot A) _
  · rintro ⟨hsupp, hhol⟩
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    refine ⟨fun v => funext fun A => ?_, fun p => funext fun A => ?_⟩
    · have hinv : ∀ k : ZMod N, ψ (A - d0 (Pi.single v k)) = ψ A := fun k => by
        have hsub : A - d0 (Pi.single v k) = A + d0 (-Pi.single v k) := by rw [d0_neg, sub_eq_add_neg]
        by_cases hfl : IsFlat A
        · have hfl' : IsFlat (A - d0 (Pi.single v k)) := by rw [IsFlat, d1_sub_d0]; exact hfl
          rw [hhol _ hfl', hhol _ hfl, hsub, holX_add, holX_d0, holY_add, holY_d0, holZ_add,
            holZ_d0, add_zero, add_zero, add_zero]
        · have hfl' : ¬ IsFlat (A - d0 (Pi.single v k)) := by rw [IsFlat, d1_sub_d0]; exact hfl
          rw [hsupp _ hfl', hsupp _ hfl]
      simp only [starProj_apply, hinv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hN]
    · simp only [plaqProj_apply]; split_ifs with hp
      · rfl
      · exact (hsupp A fun hfl => hp (congrFun hfl p)).symm

/-- Explicit `ℂ`-linear isomorphism `groundSpace3DZN N Lx Ly Lz ≃ₗ[ℂ] ((ZMod N)³ → ℂ)`. -/
def groundSpaceEquiv3DZN (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    groundSpace3DZN N Lx Ly Lz ≃ₗ[ℂ] (ZMod N × ZMod N × ZMod N → ℂ) where
  toFun ψ t := ψ.1 (canonFlat t.1 t.2.1 t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ t : ZMod N × ZMod N × ZMod N, c t • gsVec3DZN t.1 t.2.1 t.2.2,
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (gsVec3DZN_mem_groundSpace _ _ _)⟩
  left_inv ψ := by
    classical
    rcases (mem_groundSpace3DZN_iff hLx hLy hLz ψ.1).mp ψ.2 with ⟨hsupp, hhol⟩
    apply Subtype.ext; funext A; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hfl : IsFlat A
    · rw [Finset.sum_eq_single (holX A, holY A, holZ A)
        (fun ⟨a, b, c⟩ _ hne => by
          simp only [gsVec3DZN]
          rw [if_neg fun h => hne (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm h.2.2.2.symm)), mul_zero])
        (by simp)]
      simp [gsVec3DZN, hfl, (hhol A hfl).symm]
    · rw [hsupp A hfl, Finset.sum_eq_zero]
      intro t _; simp [gsVec3DZN, hfl]
  right_inv c := by
    classical
    funext ⟨a, b, c'⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (a, b, c')
      (fun ⟨a', b', c''⟩ _ hne => by
        simp only [gsVec3DZN, holX_canonFlat, holY_canonFlat, holZ_canonFlat]
        rw [if_neg fun h => hne (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm h.2.2.2.symm)), mul_zero])
      (by simp)]
    simp [gsVec3DZN, d1_canonFlat, holX_canonFlat, holY_canonFlat, holZ_canonFlat]

/-- **Exact `N³`-Fold Topological Ground-State Degeneracy:**
`Module.finrank ℂ (groundSpace3DZN N Lx Ly Lz) = N ^ 3`, completely independent of `Lx, Ly, Lz ≥ 2`. -/
theorem finrank_groundSpace3DZN (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace3DZN N Lx Ly Lz) = N ^ 3 := by
  rw [(groundSpaceEquiv3DZN (N := N) hLx hLy hLz).finrank_eq, Module.finrank_pi]
  simp [ZMod.card]; ring

end GroundStateDegeneracy

end EverythingIsALie.TQFT.ToricCode3DZN
