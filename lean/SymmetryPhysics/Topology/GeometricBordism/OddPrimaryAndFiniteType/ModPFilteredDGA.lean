/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Filtered Mod-`p` DGAs, Spectral Sequence Pages, Differentials, and Signed Leibniz Rule

Core construction of the multiplicative mod-`p` spectral sequence of a decreasingly filtered
differential graded `ZMod p`-algebra `(A, d, ·, F)` with `F^0 A^n = A^n`, `F^{p+1} A^n ≤ F^p A^n`,
`d(F^p A^n) ≤ F^p A^{n+1}`, `F^{p₁} A^{n₁} · F^{p₂} A^{n₂} ≤ F^{p₁+p₂} A^{n₁+n₂}`, finite
filtration length `F^{n+1} A^n = 0`, and signed graded Leibniz rule
`d(x · y) = (dx) · y + (-1)^m x · (dy)`.

## Main Definitions and Theorems

1. `FilteredModPDGA p` and its total cohomology `Cohomology`, `filtCohomology`, `AssocGraded`.
2. Cycles `Z r p n`, boundaries `B r p n`, denominators `denom r p n`, pages `Page r p n`
   and `E r p q := Page r p (p + q)`.
3. Differentials `diff r p n`, `diff_comp_diff` (`d_r ∘ d_r = 0`), and `pageSuccEquiv`.
4. Induced products `pageMul`, `eMul`, and the signed Leibniz rule `diff_pageMul`.
-/

noncomputable section

universe u

namespace SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS

/-- Degree transport along an equality of natural numbers. -/
def degCast {A : ℕ → Type u} {m n : ℕ} (h : m = n) (x : A m) : A n := h ▸ x

/-- A decreasingly filtered differential graded `ZMod p`-algebra with finite filtration length
`F^{n+1} A^n = 0` and signed graded Leibniz rule. -/
structure FilteredModPDGA (p : ℕ) where
  A : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (A n)]
  [instMod : ∀ n, Module (ZMod p) (A n)]
  d : ∀ n, A n →ₗ[ZMod p] A (n + 1)
  d_d : ∀ n (x : A n), d (n + 1) (d n x) = 0
  mul : ∀ {m n}, A m →ₗ[ZMod p] A n →ₗ[ZMod p] A (m + n)
  F : ℕ → ∀ n, Submodule (ZMod p) (A n)
  F_zero : ∀ n, F 0 n = ⊤
  F_antitone : ∀ s n, F (s + 1) n ≤ F s n
  F_d : ∀ s n (x : A n), x ∈ F s n → d n x ∈ F s (n + 1)
  F_mul : ∀ s₁ s₂ {m n} (x : A m) (y : A n),
    x ∈ F s₁ m → y ∈ F s₂ n → mul x y ∈ F (s₁ + s₂) (m + n)
  F_finite : ∀ n, F (n + 1) n = ⊥
  leibniz : ∀ {m n} (x : A m) (y : A n),
    d (m + n) (mul x y) =
      degCast (Nat.add_right_comm m 1 n) (mul (d m x) y) + (-1 : ZMod p) ^ m • mul x (d n y)

attribute [instance] FilteredModPDGA.instAdd FilteredModPDGA.instMod

namespace FilteredModPDGA

variable {p : ℕ} (C : FilteredModPDGA.{u} p)

/-! ### 1. Degree Casts, Filtration, and Total Cohomology -/

def castA {m n : ℕ} (h : m = n) : C.A m ≃ₗ[ZMod p] C.A n := by
  subst h; exact LinearEquiv.refl (ZMod p) _

@[simp] lemma castA_rfl {n : ℕ} (x : C.A n) : C.castA rfl x = x := rfl
lemma castA_eq_degCast {m n : ℕ} (h : m = n) (x : C.A m) : C.castA h x = degCast h x := by subst h; rfl
lemma castA_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (x : C.A k) :
    C.castA h₂ (C.castA h₁ x) = C.castA (h₁.trans h₂) x := by subst h₁; subst h₂; rfl
lemma castA_d {m n : ℕ} (h : m = n) (x : C.A m) :
    C.d n (C.castA h x) = C.castA (congrArg (· + 1) h) (C.d m x) := by subst h; rfl
lemma castA_mem_F {s m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.F s m) :
    C.castA h x ∈ C.F s n := by subst h; exact hx
lemma castA_leibniz {m n : ℕ} (x : C.A m) (y : C.A n) :
    C.d (m + n) (C.mul x y) =
      C.castA (Nat.add_right_comm m 1 n) (C.mul (C.d m x) y) + (-1 : ZMod p) ^ m • C.mul x (C.d n y) := by
  rw [C.leibniz, C.castA_eq_degCast]

lemma F_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (n : ℕ) : C.F s₂ n ≤ C.F s₁ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (C.F_antitone (s₁ + k) n).trans ih

lemma F_eq_bot_of_lt {s n : ℕ} (h : n < s) : C.F s n = ⊥ :=
  le_bot_iff.mp ((C.F_le h n).trans (le_of_eq (C.F_finite n)))

lemma eq_zero_of_mem_F_of_lt {s n : ℕ} (h : n < s) {x : C.A n} (hx : x ∈ C.F s n) : x = 0 := by
  rw [C.F_eq_bot_of_lt h, Submodule.mem_bot] at hx; exact hx

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

def cocycles (n : ℕ) : Submodule (ZMod p) (C.A n) := LinearMap.ker (C.d n)

def coboundaries (n : ℕ) : Submodule (ZMod p) (C.cocycles n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((C.d m).codRestrict (C.cocycles (m + 1)) (C.d_d m))

abbrev Cohomology (n : ℕ) : Type u := C.cocycles n ⧸ C.coboundaries n
def cohomologyMk (n : ℕ) : C.cocycles n →ₗ[ZMod p] C.Cohomology n := (C.coboundaries n).mkQ

def filtCohomology (s n : ℕ) : Submodule (ZMod p) (C.Cohomology n) :=
  Submodule.map (C.cohomologyMk n) (Submodule.comap (C.cocycles n).subtype (C.F s n))

lemma filtCohomology_zero (n : ℕ) : C.filtCohomology 0 n = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, by simp [C.F_zero], rfl⟩

lemma filtCohomology_antitone (s n : ℕ) : C.filtCohomology (s + 1) n ≤ C.filtCohomology s n :=
  Submodule.map_mono (Submodule.comap_mono (C.F_antitone s n))

lemma filtCohomology_finite (n : ℕ) : C.filtCohomology (n + 1) n = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := Subtype.ext (C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self n) hz)
  simp [hz0]

abbrev AssocGraded (s q : ℕ) : Type u :=
  C.filtCohomology s (s + q) ⧸
    Submodule.comap (C.filtCohomology s (s + q)).subtype (C.filtCohomology (s + 1) (s + q))

/-! ### 2. Cycles `Z_r`, Boundaries `B_r`, Denominators, and Pages `E_r` -/

def Z (r s n : ℕ) : Submodule (ZMod p) (C.A n) :=
  C.F s n ⊓ Submodule.comap (C.d n) (C.F (s + r) (n + 1))

def B (r s n : ℕ) : Submodule (ZMod p) (C.A n) :=
  match n with | 0 => ⊥ | m + 1 => C.F s (m + 1) ⊓ Submodule.map (C.d m) (C.F (s - r) m)

def denom (r s n : ℕ) : Submodule (ZMod p) (C.A n) :=
  match r with | 0 => C.F (s + 1) n | k + 1 => C.Z k (s + 1) n ⊔ C.B k s n

lemma Z_zero (s n : ℕ) : C.Z 0 s n = C.F s n := by
  ext x; exact ⟨fun h => h.1, fun h => ⟨h, by simpa using C.F_d s n x h⟩⟩
lemma Z_antitone_r {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (s n : ℕ) : C.Z r₂ s n ≤ C.Z r₁ s n :=
  inf_le_inf_left _ (Submodule.comap_mono (C.F_le (Nat.add_le_add_left h s) (n + 1)))
lemma Z_shift_le (r s n : ℕ) : C.Z r (s + 1) n ≤ C.Z (r + 1) s n := fun _ hx =>
  ⟨C.F_antitone s n hx.1, by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hx.2⟩
lemma B_monotone_r {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (s n : ℕ) : C.B r₁ s n ≤ C.B r₂ s n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact inf_le_inf_left _ (Submodule.map_mono (C.F_le (Nat.sub_le_sub_left h s) m))
lemma B_d_eq_zero {r s n : ℕ} {b : C.A n} (hb : b ∈ C.B r s n) : C.d n b = 0 := by
  cases n with
  | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
  | succ m => rcases hb with ⟨_, u, _, rfl⟩; exact C.d_d m u
lemma B_le_Z (r₁ r₂ s n : ℕ) : C.B r₁ s n ≤ C.Z r₂ s n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro x ⟨hxF, u, _, rfl⟩
    exact ⟨hxF, show C.d (m + 1) (C.d m u) ∈ C.F (s + r₂) (m + 2) by
      rw [C.d_d m u]; exact (C.F _ _).zero_mem⟩
lemma denom_le_Z (r s n : ℕ) : C.denom r s n ≤ C.Z r s n := by
  cases r with
  | zero => rw [denom, Z_zero]; exact C.F_antitone s n
  | succ k => exact sup_le (C.Z_shift_le k s n) (C.B_le_Z k (k + 1) s n)
lemma castA_mem_Z {r s m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.Z r s m) :
    C.castA h x ∈ C.Z r s n := by subst h; exact hx
lemma castA_mem_B {r s m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.B r s m) :
    C.castA h x ∈ C.B r s n := by subst h; exact hx

def denomInZ (r s n : ℕ) : Submodule (ZMod p) (C.Z r s n) :=
  Submodule.comap (C.Z r s n).subtype (C.denom r s n)
abbrev Page (r s n : ℕ) : Type u := C.Z r s n ⧸ C.denomInZ r s n
abbrev E (r s q : ℕ) : Type u := C.Page r s (s + q)
def pageMk (r s n : ℕ) : C.Z r s n →ₗ[ZMod p] C.Page r s n := (C.denomInZ r s n).mkQ
lemma pageMk_eq_zero_iff {r s n : ℕ} (x : C.Z r s n) :
    C.pageMk r s n x = 0 ↔ x.1 ∈ C.denom r s n := Submodule.Quotient.mk_eq_zero _
def pageCast (r : ℕ) {s₁ n₁ s₂ n₂ : ℕ} (hs : s₁ = s₂) (hn : n₁ = n₂) :
    C.Page r s₁ n₁ ≃ₗ[ZMod p] C.Page r s₂ n₂ := by subst hs; subst hn; exact LinearEquiv.refl (ZMod p) _
@[simp] lemma pageCast_rfl (r s n : ℕ) (x : C.Page r s n) : C.pageCast r rfl rfl x = x := rfl
lemma pageCast_mk (r : ℕ) {s₁ n₁ s₂ n₂ : ℕ} (hs : s₁ = s₂) (hn : n₁ = n₂) (x : C.Z r s₁ n₁) :
    C.pageCast r hs hn (C.pageMk r s₁ n₁ x) =
      C.pageMk r s₂ n₂ ⟨C.castA hn x.1, by subst hs; exact C.castA_mem_Z hn x.2⟩ := by subst hs; subst hn; rfl

/-! ### 3. Differentials `d_r`, `d_r ∘ d_r = 0`, and `E_{r+1} ≃ ker d_r / im d_r` -/

lemma d_mem_Z {r s n : ℕ} {x : C.A n} (hx : x ∈ C.Z r s n) : C.d n x ∈ C.Z r (s + r) (n + 1) :=
  ⟨hx.2, show C.d (n + 1) (C.d n x) ∈ C.F (s + r + r) (n + 2) by
    rw [C.d_d n x]; exact (C.F _ _).zero_mem⟩

lemma d_mem_denom {r s n : ℕ} {x : C.A n} (hx : x ∈ C.denom r s n) :
    C.d n x ∈ C.denom r (s + r) (n + 1) := by
  cases r with
  | zero => simpa [denom] using C.F_d (s + 1) n x hx
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨z, hz, b, hb, rfl⟩
    rw [map_add, C.B_d_eq_zero hb, add_zero]
    refine Submodule.mem_sup_right ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hz.2, z, ?_, rfl⟩
    have hsub : s + (k + 1) - k = s + 1 := by omega
    rw [hsub]; exact hz.1

def diff (r s n : ℕ) : C.Page r s n →ₗ[ZMod p] C.Page r (s + r) (n + 1) :=
  Submodule.mapQ (C.denomInZ r s n) (C.denomInZ r (s + r) (n + 1))
    ((C.d n).restrict fun _ hx => C.d_mem_Z hx) (fun _ hx => C.d_mem_denom hx)

@[simp] lemma diff_mk (r s n : ℕ) (x : C.Z r s n) :
    C.diff r s n (C.pageMk r s n x) = C.pageMk r (s + r) (n + 1) ⟨C.d n x.1, C.d_mem_Z x.2⟩ := rfl

theorem diff_comp_diff (r s n : ℕ) (x : C.Page r s n) :
    C.diff r (s + r) (n + 1) (C.diff r s n x) = 0 := by
  refine Quotient.inductionOn' x fun z => ?_
  change C.pageMk r _ _ ⟨C.d (n + 1) (C.d n z.1), _⟩ = 0
  rw [pageMk_eq_zero_iff]; simp [C.d_d n z.1]

def dPage (r s q : ℕ) (hr : r ≤ q + 1) : C.E r s q →ₗ[ZMod p] C.E r (s + r) (q + 1 - r) :=
  (C.pageCast r rfl (by omega : s + q + 1 = (s + r) + (q + 1 - r))).toLinearMap.comp
    (C.diff r s (s + q))

def incomingRange (r s n : ℕ) : Submodule (ZMod p) (C.Page r s n) :=
  if h : r ≤ s ∧ 1 ≤ n then
    LinearMap.range ((C.pageCast r (Nat.sub_add_cancel h.1) (Nat.sub_add_cancel h.2)).toLinearMap.comp
      (C.diff r (s - r) (n - 1)))
  else ⊥

lemma incomingRange_le_ker_diff (r s n : ℕ) : C.incomingRange r s n ≤ LinearMap.ker (C.diff r s n) := by
  unfold incomingRange; split_ifs with h
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Quotient.inductionOn' y fun z => ?_
    change C.diff r s n (C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ z))) = 0
    rw [diff_mk, pageCast_mk, diff_mk, pageMk_eq_zero_iff]
    change C.d n (C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) z.1)) ∈ _
    rw [castA_d, C.d_d (n - 1) z.1, map_zero]; exact (C.denom r (s + r) (n + 1)).zero_mem
  · exact bot_le

lemma mem_ker_diff_iff (r s n : ℕ) (z : C.Z r s n) :
    C.pageMk r s n z ∈ LinearMap.ker (C.diff r s n) ↔
      ∃ x ∈ C.Z (r + 1) s n, ∃ w ∈ C.denom r s n, z.1 = x + w := by
  rw [LinearMap.mem_ker, diff_mk, pageMk_eq_zero_iff]
  change C.d n z.1 ∈ C.denom r (s + r) (n + 1) ↔ _
  constructor
  · intro hdz; cases r with
    | zero => exact ⟨z.1, ⟨z.2.1, by simpa [denom] using hdz⟩, 0, (C.denom 0 s n).zero_mem, (add_zero _).symm⟩
    | succ k =>
      rcases Submodule.mem_sup.mp hdz with ⟨u, hu, b, ⟨hbF, y, hyF, rfl⟩, hsum⟩
      rw [show s + (k + 1) - k = s + 1 by omega] at hyF
      have hy : y ∈ C.Z k (s + 1) n :=
        ⟨hyF, show C.d n y ∈ C.F (s + 1 + k) (n + 1) by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbF⟩
      refine ⟨z.1 - y, ⟨(C.F s n).sub_mem z.2.1 (C.F_antitone s n hy.1), ?_⟩,
        y, Submodule.mem_sup_left hy, (sub_add_cancel z.1 y).symm⟩
      change C.d n (z.1 - y) ∈ C.F (s + (k + 2)) (n + 1)
      rw [map_sub, ← hsum, add_sub_cancel_right]
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hu.1
  · rintro ⟨x, hx, w, hw, hzw⟩; rw [hzw, map_add]
    have hdx : C.d n x ∈ C.denom r (s + r) (n + 1) := by
      cases r with
      | zero => simpa [denom] using hx.2
      | succ k =>
        exact Submodule.mem_sup_left ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hx.2,
          show C.d (n + 1) (C.d n x) ∈ C.F (s + (k + 1) + 1 + k) (n + 2) by
            rw [C.d_d n x]; exact (C.F _ _).zero_mem⟩
    exact (C.denom r (s + r) (n + 1)).add_mem hdx (C.d_mem_denom hw)

private lemma mem_denom_succ_of_mem_sup_B (r s n : ℕ) {z : C.A n} (hz : z ∈ C.Z (r + 1) s n)
    (hsplit : z ∈ C.denom r s n ⊔ C.B r s n) : z ∈ C.denom (r + 1) s n := by
  cases r with
  | zero =>
    rcases Submodule.mem_sup.mp hsplit with ⟨u, hu, b, hb, hzu⟩
    exact Submodule.mem_sup.mpr ⟨u, by rw [Z_zero]; exact hu, b, hb, hzu⟩
  | succ k =>
    rcases Submodule.mem_sup.mp hsplit with ⟨u, hu, b, hb, hzu⟩
    rcases Submodule.mem_sup.mp hu with ⟨v, hv, b', hb', rfl⟩
    have hbb : b' + b ∈ C.B (k + 1) s n :=
      (C.B (k + 1) s n).add_mem (C.B_monotone_r (Nat.le_succ k) s n hb') hb
    have hdv : C.d n v = C.d n z := by rw [← hzu, add_assoc, map_add, C.B_d_eq_zero hbb, add_zero]
    have hvZ : v ∈ C.Z (k + 1) (s + 1) n :=
      ⟨hv.1, show C.d n v ∈ C.F (s + 1 + (k + 1)) (n + 1) by
        rw [hdv]; simpa [Nat.add_assoc, Nat.add_comm 1 (k + 1)] using hz.2⟩
    exact Submodule.mem_sup.mpr ⟨v, hvZ, b' + b, hbb, by rw [← add_assoc, hzu]⟩

private lemma mem_incomingRange_iff (r s n : ℕ) (z : C.Z (r + 1) s n) :
    C.pageMk r s n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩ ∈ C.incomingRange r s n ↔
      z.1 ∈ C.denom (r + 1) s n := by
  constructor
  · intro hin; unfold incomingRange at hin; split_ifs at hin with h
    · rcases hin with ⟨y, hy⟩
      refine Quotient.inductionOn' y (fun w hw => ?_) hy
      have hdwZ : C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.Z r s n := by
        have := C.castA_mem_Z (Nat.sub_add_cancel h.2) (C.d_mem_Z w.2)
        rwa [Nat.sub_add_cancel h.1] at this
      have hdiff : z.1 - C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.denom r s n := by
        change C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ w)) = _ at hw
        rw [diff_mk, pageCast_mk] at hw
        have h0 : C.pageMk r s n (⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩ -
            ⟨C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1), hdwZ⟩) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hw.symm
        exact (C.pageMk_eq_zero_iff _).mp h0
      have hdwB : C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.B r s n := by
        cases n with
        | zero => omega
        | succ m => exact ⟨by have := w.2.2; rwa [Nat.sub_add_cancel h.1] at this, w.1, w.2.1, rfl⟩
      exact C.mem_denom_succ_of_mem_sup_B r s n z.2 (by
        rw [show z.1 = (z.1 - C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1)) +
          C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) from (sub_add_cancel _ _).symm]
        exact Submodule.add_mem_sup hdiff hdwB)
    · rw [Submodule.mem_bot, pageMk_eq_zero_iff] at hin
      exact C.mem_denom_succ_of_mem_sup_B r s n z.2 (Submodule.mem_sup_left hin)
  · intro hden
    rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
    have hu_den : u ∈ C.denom r s n := by
      cases r with
      | zero => exact hu.1
      | succ k => exact Submodule.mem_sup_left (C.Z_antitone_r (Nat.le_succ k) (s + 1) n hu)
    have hmk_eq : C.pageMk r s n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩ =
        C.pageMk r s n ⟨b, C.B_le_Z r r s n hb⟩ := by
      rw [← sub_eq_zero, ← map_sub, pageMk_eq_zero_iff]
      change z.1 - b ∈ C.denom r s n
      rw [← hzu, add_sub_cancel_right]; exact hu_den
    rw [hmk_eq]
    cases n with
    | zero =>
      rw [B, Submodule.mem_bot] at hb
      have h0 : (⟨b, C.B_le_Z r r s 0 hb⟩ : C.Z r s 0) = 0 := Subtype.ext hb
      rw [h0, map_zero]; exact (C.incomingRange r s 0).zero_mem
    | succ m =>
      by_cases hs : r ≤ s
      · unfold incomingRange; rw [dif_pos ⟨hs, Nat.succ_pos m⟩]
        rcases hb with ⟨hbF, w, hwF, rfl⟩
        have hwZ : w ∈ C.Z r (s - r) m := ⟨hwF, by rwa [Nat.sub_add_cancel hs]⟩
        refine ⟨C.pageMk r (s - r) m ⟨w, hwZ⟩, ?_⟩
        change C.pageCast r (Nat.sub_add_cancel hs) rfl
          (C.diff r (s - r) m (C.pageMk r (s - r) m ⟨w, hwZ⟩)) = _
        rw [diff_mk, pageCast_mk]; congr 1
      · have hle : s < r := Nat.lt_of_not_ge hs
        have hb_prev : b ∈ C.denom r s (m + 1) := by
          cases r with
          | zero => omega
          | succ k =>
            have h1 : s - (k + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hle)
            have h2 : s - k = 0 := Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp hle)
            exact Submodule.mem_sup_right (by simpa [B, h1, h2] using hb)
        rw [(C.pageMk_eq_zero_iff ⟨b, C.B_le_Z r r s (m + 1) hb⟩).mpr hb_prev]
        exact (C.incomingRange r s (m + 1)).zero_mem

def pageSuccIncl (r s n : ℕ) : C.Z (r + 1) s n →ₗ[ZMod p] LinearMap.ker (C.diff r s n) where
  toFun z := ⟨C.pageMk r s n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩,
    (C.mem_ker_diff_iff r s n _).mpr ⟨z.1, z.2, 0, (C.denom r s n).zero_mem, (add_zero _).symm⟩⟩
  map_add' z₁ z₂ := Subtype.ext (map_add (C.pageMk r s n)
    ⟨z₁.1, C.Z_antitone_r (Nat.le_succ r) s n z₁.2⟩ ⟨z₂.1, C.Z_antitone_r (Nat.le_succ r) s n z₂.2⟩)
  map_smul' c z := Subtype.ext (map_smul (C.pageMk r s n) c ⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩)

def pageSuccMap (r s n : ℕ) :
    C.Page (r + 1) s n →ₗ[ZMod p]
      LinearMap.ker (C.diff r s n) ⧸
        Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n) :=
  Submodule.liftQ (C.denomInZ (r + 1) s n)
    ((Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n)).mkQ.comp (C.pageSuccIncl r s n))
    fun z hz => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact show C.pageMk r s n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) s n z.2⟩ ∈ C.incomingRange r s n from
        (C.mem_incomingRange_iff r s n z).mpr hz

/-- Canonical isomorphism `Page (r + 1) s n ≃ₗ ker (diff r s n) / incomingRange r s n`. -/
def pageSuccEquiv (r s n : ℕ) :
    C.Page (r + 1) s n ≃ₗ[ZMod p]
      LinearMap.ker (C.diff r s n) ⧸
        Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n) := by
  refine LinearEquiv.ofBijective (C.pageSuccMap r s n) ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
  · refine Quotient.inductionOn' x₁ (fun z₁ => Quotient.inductionOn' x₂ (fun z₂ h => ?_)) h
    change C.pageSuccMap r s n (C.pageMk (r + 1) s n z₁) = C.pageSuccMap r s n (C.pageMk (r + 1) s n z₂) at h
    have hsub : C.pageSuccMap r s n (C.pageMk (r + 1) s n (z₁ - z₂)) = 0 := by rw [map_sub, map_sub, sub_eq_zero]; exact h
    have hq : (Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n)).mkQ
        (C.pageSuccIncl r s n (z₁ - z₂)) = 0 := hsub
    have hin : C.pageMk r s n ⟨(z₁ - z₂).1, C.Z_antitone_r (Nat.le_succ r) s n (z₁ - z₂).2⟩ ∈ C.incomingRange r s n :=
      (Submodule.Quotient.mk_eq_zero (Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n))).mp hq
    have hden := (C.mem_incomingRange_iff r s n (z₁ - z₂)).mp hin
    have h0 : C.pageMk (r + 1) s n z₁ - C.pageMk (r + 1) s n z₂ = 0 := by
      rw [← map_sub]; exact (C.pageMk_eq_zero_iff (z₁ - z₂)).mpr hden
    exact sub_eq_zero.mp h0
  · refine Quotient.inductionOn' y fun ⟨q, hq⟩ => Quotient.inductionOn' q (fun z hz => ?_) hq
    rcases (C.mem_ker_diff_iff r s n z).mp hz with ⟨x, hx, w, hw, hzw⟩
    refine ⟨C.pageMk (r + 1) s n ⟨x, hx⟩, ?_⟩
    let I := Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n)
    change I.mkQ (C.pageSuccIncl r s n ⟨x, hx⟩) = I.mkQ ⟨C.pageMk r s n z, hz⟩
    congr 1; apply Subtype.ext
    change C.pageMk r s n ⟨x, C.Z_antitone_r (Nat.le_succ r) s n hx⟩ = C.pageMk r s n z
    rw [← sub_eq_zero, ← map_sub, pageMk_eq_zero_iff]
    change x - z.1 ∈ C.denom r s n
    rw [hzw, sub_add_cancel_left]; exact (C.denom r s n).neg_mem hw

lemma pageSuccEquiv_mk (r s n : ℕ) (z : C.Z (r + 1) s n) :
    C.pageSuccEquiv r s n (C.pageMk (r + 1) s n z) =
      (Submodule.comap (LinearMap.ker (C.diff r s n)).subtype (C.incomingRange r s n)).mkQ
        (C.pageSuccIncl r s n z) := rfl

/-! ### 4. Multiplicative Structure and Signed Leibniz Rule -/

lemma mul_mem_Z {r s₁ n₁ s₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.Z r s₁ n₁) (hy : y ∈ C.Z r s₂ n₂) : C.mul x y ∈ C.Z r (s₁ + s₂) (n₁ + n₂) := by
  refine ⟨C.F_mul s₁ s₂ x y hx.1 hy.1, ?_⟩
  change C.d (n₁ + n₂) (C.mul x y) ∈ C.F (s₁ + s₂ + r) (n₁ + n₂ + 1)
  rw [C.castA_leibniz x y]
  exact (C.F _ _).add_mem
    (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (s₁ + r) s₂ (C.d n₁ x) y hx.2 hy.1)))
    ((C.F _ _).smul_mem _ (C.F_le (by omega) _ (C.F_mul s₁ (s₂ + r) x (C.d n₂ y) hx.1 hy.2)))

private lemma mul_mem_denom_left {r s₁ n₁ s₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.denom r s₁ n₁) (hy : y ∈ C.Z r s₂ n₂) :
    C.mul x y ∈ C.denom r (s₁ + s₂) (n₁ + n₂) := by
  cases r with
  | zero => exact C.F_le (by omega) _ (C.F_mul (s₁ + 1) s₂ x y hx hy.1)
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, b, hb, rfl⟩
    rw [map_add, LinearMap.add_apply]
    refine (C.denom (k + 1) (s₁ + s₂) (n₁ + n₂)).add_mem ?_ ?_
    · refine Submodule.mem_sup_left ⟨C.F_le (by omega) _ (C.F_mul (s₁ + 1) s₂ u y hu.1 hy.1), ?_⟩
      change C.d (n₁ + n₂) (C.mul u y) ∈ C.F (s₁ + s₂ + 1 + k) (n₁ + n₂ + 1)
      rw [C.castA_leibniz u y]
      exact (C.F _ _).add_mem
        (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (s₁ + 1 + k) s₂ (C.d n₁ u) y hu.2 hy.1)))
        ((C.F _ _).smul_mem _ (C.F_le (by omega) _ (C.F_mul (s₁ + 1) (s₂ + (k + 1)) u (C.d n₂ y) hu.1 hy.2)))
    · cases n₁ with
      | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
      | succ m₁ =>
        rcases hb with ⟨hbF, v, hvF, rfl⟩
        have hcast : m₁ + 1 + n₂ = m₁ + n₂ + 1 := Nat.add_right_comm m₁ 1 n₂
        have hleib := C.castA_leibniz v y
        have h1 : C.mul (C.d m₁ v) y =
            C.castA hcast.symm (C.d (m₁ + n₂) (C.mul v y)) -
              (-1 : ZMod p) ^ m₁ • C.castA hcast.symm (C.mul v (C.d n₂ y)) := by
          have h2 : C.castA hcast.symm (C.d (m₁ + n₂) (C.mul v y)) =
              C.mul (C.d m₁ v) y + (-1 : ZMod p) ^ m₁ • C.castA hcast.symm (C.mul v (C.d n₂ y)) := by
            have := congrArg (C.castA hcast.symm) hleib
            rwa [map_add, map_smul, C.castA_trans, C.castA_rfl] at this
          rw [h2, add_sub_cancel_right]
        rw [h1]
        have hvdy : C.mul v (C.d n₂ y) ∈ C.F (s₁ + s₂ + 1) (m₁ + n₂ + 1) :=
          C.F_le (by omega) _ (C.F_mul (s₁ - k) (s₂ + (k + 1)) v (C.d n₂ y) hvF hy.2)
        have hdF : C.d (m₁ + n₂) (C.mul v y) ∈ C.F (s₁ + s₂) (m₁ + n₂ + 1) := by
          rw [hleib]; exact (C.F _ _).add_mem
            (C.castA_mem_F hcast (C.F_mul s₁ s₂ (C.d m₁ v) y hbF hy.1))
            ((C.F _ _).smul_mem _ (C.F_antitone _ _ hvdy))
        have hB' : C.d (m₁ + n₂) (C.mul v y) ∈ C.B k (s₁ + s₂) (m₁ + n₂ + 1) :=
          ⟨hdF, C.mul v y, C.F_le (by omega) _ (C.F_mul (s₁ - k) s₂ v y hvF hy.1), rfl⟩
        have hZ' : C.mul v (C.d n₂ y) ∈ C.Z k (s₁ + s₂ + 1) (m₁ + n₂ + 1) := by
          refine ⟨hvdy, ?_⟩
          change C.d (m₁ + (n₂ + 1)) (C.mul v (C.d n₂ y)) ∈ C.F (s₁ + s₂ + 1 + k) (m₁ + (n₂ + 1) + 1)
          rw [C.castA_leibniz v (C.d n₂ y), C.d_d n₂ y, map_zero, smul_zero, add_zero]
          exact C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul s₁ (s₂ + (k + 1)) (C.d m₁ v) (C.d n₂ y) hbF hy.2))
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (C.castA_mem_B hcast.symm hB'))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left (C.castA_mem_Z hcast.symm hZ')))

private lemma mul_mem_denom_right {r s₁ n₁ s₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.Z r s₁ n₁) (hy : y ∈ C.denom r s₂ n₂) :
    C.mul x y ∈ C.denom r (s₁ + s₂) (n₁ + n₂) := by
  cases r with
  | zero => exact C.F_le (by omega) _ (C.F_mul s₁ (s₂ + 1) x y hx.1 hy)
  | succ k =>
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, b, hb, rfl⟩
    rw [map_add]
    refine (C.denom (k + 1) (s₁ + s₂) (n₁ + n₂)).add_mem ?_ ?_
    · refine Submodule.mem_sup_left ⟨C.F_le (by omega) _ (C.F_mul s₁ (s₂ + 1) x u hx.1 hu.1), ?_⟩
      change C.d (n₁ + n₂) (C.mul x u) ∈ C.F (s₁ + s₂ + 1 + k) (n₁ + n₂ + 1)
      rw [C.castA_leibniz x u]
      exact (C.F _ _).add_mem
        (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (s₁ + (k + 1)) (s₂ + 1) (C.d n₁ x) u hx.2 hu.1)))
        ((C.F _ _).smul_mem _ (C.F_le (by omega) _ (C.F_mul s₁ (s₂ + 1 + k) x (C.d n₂ u) hx.1 hu.2)))
    · cases n₂ with
      | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
      | succ m₂ =>
        rcases hb with ⟨hbF, v, hvF, rfl⟩
        have hleib := C.castA_leibniz x v
        have hsol : C.mul x (C.d m₂ v) =
            (-1 : ZMod p) ^ n₁ • C.d (n₁ + m₂) (C.mul x v) -
              (-1 : ZMod p) ^ n₁ • C.castA (Nat.add_right_comm n₁ 1 m₂) (C.mul (C.d n₁ x) v) := by
          rw [hleib, smul_add, smul_smul, neg_one_pow_mul_self (p := p) n₁, one_smul, add_sub_cancel_left]
        rw [hsol]
        have hdxv : C.castA (Nat.add_right_comm n₁ 1 m₂) (C.mul (C.d n₁ x) v) ∈
            C.Z k (s₁ + s₂ + 1) (n₁ + m₂ + 1) := by
          refine ⟨C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul (s₁ + (k + 1)) (s₂ - k) (C.d n₁ x) v hx.2 hvF)), ?_⟩
          change C.d (n₁ + m₂ + 1) (C.castA _ _) ∈ C.F (s₁ + s₂ + 1 + k) (n₁ + m₂ + 2)
          rw [C.castA_d, C.castA_leibniz (C.d n₁ x) v, C.d_d n₁ x, map_zero, LinearMap.zero_apply,
            map_zero, zero_add, map_smul]
          exact (C.F _ _).smul_mem _ (C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul (s₁ + (k + 1)) s₂ (C.d n₁ x) (C.d m₂ v) hx.2 hbF)))
        have hdF : C.d (n₁ + m₂) (C.mul x v) ∈ C.F (s₁ + s₂) (n₁ + m₂ + 1) := by
          rw [hleib]; exact (C.F _ _).add_mem (C.F_antitone _ _ hdxv.1)
            ((C.F _ _).smul_mem _ (C.F_mul s₁ s₂ x (C.d m₂ v) hx.1 hbF))
        have hBterm : C.d (n₁ + m₂) (C.mul x v) ∈ C.B k (s₁ + s₂) (n₁ + m₂ + 1) :=
          ⟨hdF, C.mul x v, C.F_le (by omega) _ (C.F_mul s₁ (s₂ - k) x v hx.1 hvF), rfl⟩
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right hBterm))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left hdxv))

/-- Induced product `Page r s₁ n₁ →ₗ Page r s₂ n₂ →ₗ Page r (s₁ + s₂) (n₁ + n₂)`. -/
def pageMul (r : ℕ) {s₁ n₁ s₂ n₂ : ℕ} :
    C.Page r s₁ n₁ →ₗ[ZMod p] C.Page r s₂ n₂ →ₗ[ZMod p] C.Page r (s₁ + s₂) (n₁ + n₂) :=
  Submodule.liftQ (C.denomInZ r s₁ n₁)
    { toFun := fun x => Submodule.liftQ (C.denomInZ r s₂ n₂)
        { toFun := fun y => C.pageMk r (s₁ + s₂) (n₁ + n₂) ⟨C.mul x.1 y.1, C.mul_mem_Z x.2 y.2⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun c y => by
            change C.pageMk r _ _ _ = c • C.pageMk r _ _ _
            rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (fun y hy => by
          rw [LinearMap.mem_ker]; change C.pageMk r _ _ _ = 0
          rw [pageMk_eq_zero_iff]; exact C.mul_mem_denom_right x.2 hy)
      map_add' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ => by
        change C.pageMk r _ _ _ = C.pageMk r _ _ _ + C.pageMk r _ _ _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ => by
        change C.pageMk r _ _ _ = c • C.pageMk r _ _ _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (fun x hx => LinearMap.ext fun y => Quotient.inductionOn' y fun y => by
      change C.pageMk r _ _ _ = 0; rw [pageMk_eq_zero_iff]; exact C.mul_mem_denom_left hx y.2)

@[simp] lemma pageMul_mk (r : ℕ) {s₁ n₁ s₂ n₂ : ℕ} (x : C.Z r s₁ n₁) (y : C.Z r s₂ n₂) :
    C.pageMul r (C.pageMk r s₁ n₁ x) (C.pageMk r s₂ n₂ y) =
      C.pageMk r (s₁ + s₂) (n₁ + n₂) ⟨C.mul x.1 y.1, C.mul_mem_Z x.2 y.2⟩ := rfl

/-- Induced product in Serre `(s, q)` bidegrees. -/
def eMul (r : ℕ) {s₁ q₁ s₂ q₂ : ℕ} :
    C.E r s₁ q₁ →ₗ[ZMod p] C.E r s₂ q₂ →ₗ[ZMod p] C.E r (s₁ + s₂) (q₁ + q₂) where
  toFun x := (C.pageCast r rfl (by omega : (s₁ + q₁) + (s₂ + q₂) = (s₁ + s₂) + (q₁ + q₂))).toLinearMap.comp (C.pageMul r x)
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

/-- Signed Leibniz rule on every page `E_r`:
`d_r(x · y) = d_r(x) · y + (-1)^{n₁} x · d_r(y)`. -/
theorem diff_pageMul (r : ℕ) {s₁ n₁ s₂ n₂ : ℕ} (x : C.Page r s₁ n₁) (y : C.Page r s₂ n₂) :
    C.diff r (s₁ + s₂) (n₁ + n₂) (C.pageMul r x y) =
      C.pageCast r (Nat.add_right_comm s₁ r s₂) (Nat.add_right_comm n₁ 1 n₂)
          (C.pageMul r (C.diff r s₁ n₁ x) y) +
        (-1 : ZMod p) ^ n₁ • C.pageCast r (Nat.add_assoc s₁ s₂ r).symm rfl
          (C.pageMul r x (C.diff r s₂ n₂ y)) := by
  refine Quotient.inductionOn' x fun x => Quotient.inductionOn' y fun y => ?_
  change C.diff r _ _ (C.pageMul r (C.pageMk r _ _ x) (C.pageMk r _ _ y)) =
    C.pageCast r _ _ (C.pageMul r (C.diff r _ _ (C.pageMk r _ _ x)) (C.pageMk r _ _ y)) +
      (-1 : ZMod p) ^ n₁ • C.pageCast r _ _ (C.pageMul r (C.pageMk r _ _ x) (C.diff r _ _ (C.pageMk r _ _ y)))
  rw [pageMul_mk, diff_mk, diff_mk, diff_mk, pageMul_mk, pageMul_mk, pageCast_mk, pageCast_mk,
    ← map_smul, ← map_add]
  congr 1; exact Subtype.ext (C.castA_leibniz x.1 y.1)

end FilteredModPDGA
end SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
