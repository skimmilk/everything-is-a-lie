/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Filtered Mod-2 DGAs, Spectral Sequence Pages, Differentials, and Products

Core construction of the multiplicative mod-2 spectral sequence of a decreasingly filtered
differential graded `𝔽₂`-algebra `(A, d, ·, F)` with `F^0 A^n = A^n`, `F^{p+1} A^n ≤ F^p A^n`,
`d(F^p A^n) ≤ F^p A^{n+1}`, `F^{p₁} A^{n₁} · F^{p₂} A^{n₂} ≤ F^{p₁+p₂} A^{n₁+n₂}`, and finite
filtration length `F^{n+1} A^n = 0`.

## Main Definitions and Theorems

1. `FilteredMod2DGA` and its total cohomology `Cohomology`, `filtCohomology`, `AssocGraded`.
2. Cycles `Z r p n`, boundaries `B r p n`, denominators `denom r p n`, pages `Page r p n`
   and `E r p q := Page r p (p + q)`.
3. Differentials `diff r p n`, `diff_comp_diff` (`d_r ∘ d_r = 0`), and the page-to-page
   homology isomorphism `pageSuccEquiv : Page (r + 1) p n ≃ₗ ker d_r / im d_r`.
4. Induced products `pageMul` and `eMul`, and the mod-2 Leibniz rule `diff_pageMul`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS

/-- Degree transport along an equality of natural numbers. -/
def degCast {A : ℕ → Type u} {m n : ℕ} (h : m = n) (x : A m) : A n := h ▸ x

/-- A decreasingly filtered differential graded `𝔽₂`-algebra with finite filtration length
`F^{n+1} A^n = 0` in each total degree `n`. -/
structure FilteredMod2DGA where
  A : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (A n)]
  [instMod : ∀ n, Module (ZMod 2) (A n)]
  d : ∀ n, A n →ₗ[ZMod 2] A (n + 1)
  d_d : ∀ n (x : A n), d (n + 1) (d n x) = 0
  mul : ∀ {m n}, A m →ₗ[ZMod 2] A n →ₗ[ZMod 2] A (m + n)
  F : ℕ → ∀ n, Submodule (ZMod 2) (A n)
  F_zero : ∀ n, F 0 n = ⊤
  F_antitone : ∀ p n, F (p + 1) n ≤ F p n
  F_d : ∀ p n (x : A n), x ∈ F p n → d n x ∈ F p (n + 1)
  F_mul : ∀ p₁ p₂ {m n} (x : A m) (y : A n),
    x ∈ F p₁ m → y ∈ F p₂ n → mul x y ∈ F (p₁ + p₂) (m + n)
  F_finite : ∀ n, F (n + 1) n = ⊥
  leibniz : ∀ {m n} (x : A m) (y : A n),
    d (m + n) (mul x y) = degCast (Nat.add_right_comm m 1 n) (mul (d m x) y) + mul x (d n y)

attribute [instance] FilteredMod2DGA.instAdd FilteredMod2DGA.instMod

namespace FilteredMod2DGA

variable (C : FilteredMod2DGA.{u})

/-! ### 1. Degree Casts, Filtration, and Total Cohomology -/

/-- Canonical `ZMod 2`-linear equivalence transporting `C.A` along equal degrees. -/
def castA {m n : ℕ} (h : m = n) : C.A m ≃ₗ[ZMod 2] C.A n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma castA_rfl {n : ℕ} (x : C.A n) : C.castA rfl x = x := rfl
lemma castA_eq_degCast {m n : ℕ} (h : m = n) (x : C.A m) : C.castA h x = degCast h x := by subst h; rfl
lemma castA_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (x : C.A k) :
    C.castA h₂ (C.castA h₁ x) = C.castA (h₁.trans h₂) x := by subst h₁; subst h₂; rfl
lemma castA_d {m n : ℕ} (h : m = n) (x : C.A m) :
    C.d n (C.castA h x) = C.castA (congrArg (· + 1) h) (C.d m x) := by subst h; rfl
lemma castA_mem_F {p m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.F p m) :
    C.castA h x ∈ C.F p n := by subst h; exact hx
lemma castA_leibniz {m n : ℕ} (x : C.A m) (y : C.A n) :
    C.d (m + n) (C.mul x y) =
      C.castA (Nat.add_right_comm m 1 n) (C.mul (C.d m x) y) + C.mul x (C.d n y) := by
  rw [C.leibniz, C.castA_eq_degCast]

lemma F_le {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) (n : ℕ) : C.F p₂ n ≤ C.F p₁ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (C.F_antitone (p₁ + k) n).trans ih

lemma F_eq_bot_of_lt {p n : ℕ} (h : n < p) : C.F p n = ⊥ :=
  le_bot_iff.mp ((C.F_le h n).trans (le_of_eq (C.F_finite n)))

lemma eq_zero_of_mem_F_of_lt {p n : ℕ} (h : n < p) {x : C.A n} (hx : x ∈ C.F p n) : x = 0 := by
  rw [C.F_eq_bot_of_lt h, Submodule.mem_bot] at hx; exact hx

lemma zmod2_sub_eq_add {n : ℕ} (x y : C.A n) : x - y = x + y := by
  rw [sub_eq_add_neg]; congr 1
  have h2 : y + y = 0 := by
    have : ((1 : ZMod 2) + 1) • y = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    simpa [add_smul] using this
  exact neg_eq_of_add_eq_zero_right h2

lemma zmod2_add_self {n : ℕ} (x : C.A n) : x + x = 0 := by rw [← C.zmod2_sub_eq_add, sub_self]

/-- `n`-cocycles of `C`. -/
def cocycles (n : ℕ) : Submodule (ZMod 2) (C.A n) := LinearMap.ker (C.d n)

/-- `n`-coboundaries inside `C.cocycles n`. -/
def coboundaries (n : ℕ) : Submodule (ZMod 2) (C.cocycles n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((C.d m).codRestrict (C.cocycles (m + 1)) (C.d_d m))

/-- Total cohomology `H^n(C)`. -/
abbrev Cohomology (n : ℕ) : Type u := C.cocycles n ⧸ C.coboundaries n
/-- Quotient projection `Z^n(C) →ₗ H^n(C)`. -/
def cohomologyMk (n : ℕ) : C.cocycles n →ₗ[ZMod 2] C.Cohomology n := (C.coboundaries n).mkQ

/-- Filtration `F^p H^n(C)` induced by `F^p A^n ∩ ker d`. -/
def filtCohomology (p n : ℕ) : Submodule (ZMod 2) (C.Cohomology n) :=
  Submodule.map (C.cohomologyMk n) (Submodule.comap (C.cocycles n).subtype (C.F p n))

lemma filtCohomology_zero (n : ℕ) : C.filtCohomology 0 n = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, by simp [C.F_zero], rfl⟩

lemma filtCohomology_antitone (p n : ℕ) : C.filtCohomology (p + 1) n ≤ C.filtCohomology p n :=
  Submodule.map_mono (Submodule.comap_mono (C.F_antitone p n))

lemma filtCohomology_finite (n : ℕ) : C.filtCohomology (n + 1) n = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := Subtype.ext (C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self n) hz)
  simp [hz0]

/-- Associated graded module `F^p H^{p+q}(C) / F^{p+1} H^{p+q}(C)`. -/
abbrev AssocGraded (p q : ℕ) : Type u :=
  C.filtCohomology p (p + q) ⧸
    Submodule.comap (C.filtCohomology p (p + q)).subtype (C.filtCohomology (p + 1) (p + q))

/-! ### 2. Cycles `Z_r`, Boundaries `B_r`, Denominators, and Pages `E_r` -/

/-- `r`-cycles `Z_r^p(n) = { x ∈ F^p A^n | d x ∈ F^{p+r} A^{n+1} }`. -/
def Z (r p n : ℕ) : Submodule (ZMod 2) (C.A n) :=
  C.F p n ⊓ Submodule.comap (C.d n) (C.F (p + r) (n + 1))

/-- `r`-boundaries `B_r^p(n) = F^p A^n ∩ d(F^{p-r} A^{n-1})` (and `⊥` for `n = 0`). -/
def B (r p n : ℕ) : Submodule (ZMod 2) (C.A n) :=
  match n with | 0 => ⊥ | m + 1 => C.F p (m + 1) ⊓ Submodule.map (C.d m) (C.F (p - r) m)

/-- Denominator submodule: `F^{p+1} A^n` at `r = 0`, and `Z_{r-1}^{p+1}(n) ⊔ B_{r-1}^p(n)` at `r ≥ 1`. -/
def denom (r p n : ℕ) : Submodule (ZMod 2) (C.A n) :=
  match r with | 0 => C.F (p + 1) n | k + 1 => C.Z k (p + 1) n ⊔ C.B k p n

lemma Z_zero (p n : ℕ) : C.Z 0 p n = C.F p n := by
  ext x; exact ⟨fun h => h.1, fun h => ⟨h, by simpa using C.F_d p n x h⟩⟩
lemma Z_antitone_r {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p n : ℕ) : C.Z r₂ p n ≤ C.Z r₁ p n :=
  inf_le_inf_left _ (Submodule.comap_mono (C.F_le (Nat.add_le_add_left h p) (n + 1)))
lemma Z_shift_le (r p n : ℕ) : C.Z r (p + 1) n ≤ C.Z (r + 1) p n := fun _ hx =>
  ⟨C.F_antitone p n hx.1, by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hx.2⟩
lemma B_monotone_r {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p n : ℕ) : C.B r₁ p n ≤ C.B r₂ p n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact inf_le_inf_left _ (Submodule.map_mono (C.F_le (Nat.sub_le_sub_left h p) m))
lemma B_d_eq_zero {r p n : ℕ} {b : C.A n} (hb : b ∈ C.B r p n) : C.d n b = 0 := by
  cases n with
  | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
  | succ m => rcases hb with ⟨_, u, _, rfl⟩; exact C.d_d m u
lemma B_le_Z (r₁ r₂ p n : ℕ) : C.B r₁ p n ≤ C.Z r₂ p n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro x ⟨hxF, u, _, rfl⟩
    exact ⟨hxF, show C.d (m + 1) (C.d m u) ∈ C.F (p + r₂) (m + 2) by
      rw [C.d_d m u]; exact (C.F _ _).zero_mem⟩
lemma denom_le_Z (r p n : ℕ) : C.denom r p n ≤ C.Z r p n := by
  cases r with
  | zero => rw [denom, Z_zero]; exact C.F_antitone p n
  | succ k => exact sup_le (C.Z_shift_le k p n) (C.B_le_Z k (k + 1) p n)
lemma castA_mem_Z {r p m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.Z r p m) :
    C.castA h x ∈ C.Z r p n := by subst h; exact hx
lemma castA_mem_B {r p m n : ℕ} (h : m = n) {x : C.A m} (hx : x ∈ C.B r p m) :
    C.castA h x ∈ C.B r p n := by subst h; exact hx

/-- Denominator inside `Z r p n`. -/
def denomInZ (r p n : ℕ) : Submodule (ZMod 2) (C.Z r p n) :=
  Submodule.comap (C.Z r p n).subtype (C.denom r p n)
/-- Spectral sequence page in filtration `p` and total degree `n`. -/
abbrev Page (r p n : ℕ) : Type u := C.Z r p n ⧸ C.denomInZ r p n
/-- Spectral sequence page in Serre `(p, q)` bidegree (total degree `p + q`). -/
abbrev E (r p q : ℕ) : Type u := C.Page r p (p + q)
/-- Quotient projection `Z_r^p(n) →ₗ Page r p n`. -/
def pageMk (r p n : ℕ) : C.Z r p n →ₗ[ZMod 2] C.Page r p n := (C.denomInZ r p n).mkQ
lemma pageMk_eq_zero_iff {r p n : ℕ} (x : C.Z r p n) :
    C.pageMk r p n x = 0 ↔ x.1 ∈ C.denom r p n := Submodule.Quotient.mk_eq_zero _
/-- Canonical equivalence transporting `Page r` along equal `(p, n)`. -/
def pageCast (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) :
    C.Page r p₁ n₁ ≃ₗ[ZMod 2] C.Page r p₂ n₂ := by subst hp; subst hn; exact LinearEquiv.refl (ZMod 2) _
@[simp] lemma pageCast_rfl (r p n : ℕ) (x : C.Page r p n) : C.pageCast r rfl rfl x = x := rfl
lemma pageCast_mk (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (x : C.Z r p₁ n₁) :
    C.pageCast r hp hn (C.pageMk r p₁ n₁ x) =
      C.pageMk r p₂ n₂ ⟨C.castA hn x.1, by subst hp; exact C.castA_mem_Z hn x.2⟩ := by subst hp; subst hn; rfl

/-! ### 3. Differentials `d_r`, `d_r ∘ d_r = 0`, and `E_{r+1} ≃ ker d_r / im d_r` -/

lemma d_mem_Z {r p n : ℕ} {x : C.A n} (hx : x ∈ C.Z r p n) : C.d n x ∈ C.Z r (p + r) (n + 1) :=
  ⟨hx.2, show C.d (n + 1) (C.d n x) ∈ C.F (p + r + r) (n + 2) by
    rw [C.d_d n x]; exact (C.F _ _).zero_mem⟩

lemma d_mem_denom {r p n : ℕ} {x : C.A n} (hx : x ∈ C.denom r p n) :
    C.d n x ∈ C.denom r (p + r) (n + 1) := by
  cases r with
  | zero => simpa [denom] using C.F_d (p + 1) n x hx
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨z, hz, b, hb, rfl⟩
    rw [map_add, C.B_d_eq_zero hb, add_zero]
    refine Submodule.mem_sup_right ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hz.2, z, ?_, rfl⟩
    have hsub : p + (k + 1) - k = p + 1 := by omega
    rw [hsub]; exact hz.1

/-- Spectral sequence differential `d_r : Page r p n →ₗ Page r (p + r) (n + 1)`. -/
def diff (r p n : ℕ) : C.Page r p n →ₗ[ZMod 2] C.Page r (p + r) (n + 1) :=
  Submodule.mapQ (C.denomInZ r p n) (C.denomInZ r (p + r) (n + 1))
    ((C.d n).restrict fun _ hx => C.d_mem_Z hx) (fun _ hx => C.d_mem_denom hx)

@[simp] lemma diff_mk (r p n : ℕ) (x : C.Z r p n) :
    C.diff r p n (C.pageMk r p n x) = C.pageMk r (p + r) (n + 1) ⟨C.d n x.1, C.d_mem_Z x.2⟩ := rfl

theorem diff_comp_diff (r p n : ℕ) (x : C.Page r p n) :
    C.diff r (p + r) (n + 1) (C.diff r p n x) = 0 := by
  refine Quotient.inductionOn' x fun z => ?_
  change C.pageMk r _ _ ⟨C.d (n + 1) (C.d n z.1), _⟩ = 0
  rw [pageMk_eq_zero_iff]; simp [C.d_d n z.1]

/-- Differential in `(p, q)` Serre bidegrees when `r ≤ q + 1`. -/
def dPage (r p q : ℕ) (hr : r ≤ q + 1) : C.E r p q →ₗ[ZMod 2] C.E r (p + r) (q + 1 - r) :=
  (C.pageCast r rfl (by omega : p + q + 1 = (p + r) + (q + 1 - r))).toLinearMap.comp
    (C.diff r p (p + q))

/-- Image of the incoming `d_r` arriving at `Page r p n`. -/
def incomingRange (r p n : ℕ) : Submodule (ZMod 2) (C.Page r p n) :=
  if h : r ≤ p ∧ 1 ≤ n then
    LinearMap.range ((C.pageCast r (Nat.sub_add_cancel h.1) (Nat.sub_add_cancel h.2)).toLinearMap.comp
      (C.diff r (p - r) (n - 1)))
  else ⊥

lemma incomingRange_le_ker_diff (r p n : ℕ) : C.incomingRange r p n ≤ LinearMap.ker (C.diff r p n) := by
  unfold incomingRange; split_ifs with h
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Quotient.inductionOn' y fun z => ?_
    change C.diff r p n (C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ z))) = 0
    rw [diff_mk, pageCast_mk, diff_mk, pageMk_eq_zero_iff]
    change C.d n (C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) z.1)) ∈ _
    rw [castA_d, C.d_d (n - 1) z.1, map_zero]; exact (C.denom r (p + r) (n + 1)).zero_mem
  · exact bot_le

lemma mem_ker_diff_iff (r p n : ℕ) (z : C.Z r p n) :
    C.pageMk r p n z ∈ LinearMap.ker (C.diff r p n) ↔
      ∃ x ∈ C.Z (r + 1) p n, ∃ w ∈ C.denom r p n, z.1 = x + w := by
  rw [LinearMap.mem_ker, diff_mk, pageMk_eq_zero_iff]
  change C.d n z.1 ∈ C.denom r (p + r) (n + 1) ↔ _
  constructor
  · intro hdz; cases r with
    | zero => exact ⟨z.1, ⟨z.2.1, by simpa [denom] using hdz⟩, 0, (C.denom 0 p n).zero_mem, (add_zero _).symm⟩
    | succ k =>
      rcases Submodule.mem_sup.mp hdz with ⟨u, hu, b, ⟨hbF, y, hyF, rfl⟩, hsum⟩
      rw [show p + (k + 1) - k = p + 1 by omega] at hyF
      have hy : y ∈ C.Z k (p + 1) n :=
        ⟨hyF, show C.d n y ∈ C.F (p + 1 + k) (n + 1) by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hbF⟩
      refine ⟨z.1 + y, ⟨(C.F p n).add_mem z.2.1 (C.F_antitone p n hy.1), ?_⟩,
        y, Submodule.mem_sup_left hy, by rw [add_assoc, C.zmod2_add_self, add_zero]⟩
      change C.d n (z.1 + y) ∈ C.F (p + (k + 2)) (n + 1)
      rw [map_add, ← hsum, add_assoc, C.zmod2_add_self, add_zero]
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hu.1
  · rintro ⟨x, hx, w, hw, hzw⟩; rw [hzw, map_add]
    have hdx : C.d n x ∈ C.denom r (p + r) (n + 1) := by
      cases r with
      | zero => simpa [denom] using hx.2
      | succ k =>
        exact Submodule.mem_sup_left ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hx.2,
          show C.d (n + 1) (C.d n x) ∈ C.F (p + (k + 1) + 1 + k) (n + 2) by
            rw [C.d_d n x]; exact (C.F _ _).zero_mem⟩
    exact (C.denom r (p + r) (n + 1)).add_mem hdx (C.d_mem_denom hw)

private lemma mem_denom_succ_of_mem_sup_B (r p n : ℕ) {z : C.A n} (hz : z ∈ C.Z (r + 1) p n)
    (hsplit : z ∈ C.denom r p n ⊔ C.B r p n) : z ∈ C.denom (r + 1) p n := by
  cases r with
  | zero =>
    rcases Submodule.mem_sup.mp hsplit with ⟨u, hu, b, hb, hzu⟩
    exact Submodule.mem_sup.mpr ⟨u, by rw [Z_zero]; exact hu, b, hb, hzu⟩
  | succ k =>
    rcases Submodule.mem_sup.mp hsplit with ⟨u, hu, b, hb, hzu⟩
    rcases Submodule.mem_sup.mp hu with ⟨v, hv, b', hb', rfl⟩
    have hbb : b' + b ∈ C.B (k + 1) p n :=
      (C.B (k + 1) p n).add_mem (C.B_monotone_r (Nat.le_succ k) p n hb') hb
    have hdv : C.d n v = C.d n z := by rw [← hzu, add_assoc, map_add, C.B_d_eq_zero hbb, add_zero]
    have hvZ : v ∈ C.Z (k + 1) (p + 1) n :=
      ⟨hv.1, show C.d n v ∈ C.F (p + 1 + (k + 1)) (n + 1) by
        rw [hdv]; simpa [Nat.add_assoc, Nat.add_comm 1 (k + 1)] using hz.2⟩
    exact Submodule.mem_sup.mpr ⟨v, hvZ, b' + b, hbb, by rw [← add_assoc, hzu]⟩

private lemma mem_incomingRange_iff (r p n : ℕ) (z : C.Z (r + 1) p n) :
    C.pageMk r p n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩ ∈ C.incomingRange r p n ↔
      z.1 ∈ C.denom (r + 1) p n := by
  constructor
  · intro hin; unfold incomingRange at hin; split_ifs at hin with h
    · rcases hin with ⟨y, hy⟩
      refine Quotient.inductionOn' y (fun w hw => ?_) hy
      have hdwZ : C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.Z r p n := by
        have := C.castA_mem_Z (Nat.sub_add_cancel h.2) (C.d_mem_Z w.2)
        rwa [Nat.sub_add_cancel h.1] at this
      have hdiff : z.1 + C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.denom r p n := by
        change C.pageCast r _ _ (C.diff r _ _ (C.pageMk r _ _ w)) = _ at hw
        rw [diff_mk, pageCast_mk] at hw
        have h0 : C.pageMk r p n (⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩ -
            ⟨C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1), hdwZ⟩) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hw.symm
        simpa [C.zmod2_sub_eq_add] using (C.pageMk_eq_zero_iff _).mp h0
      have hdwB : C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) ∈ C.B r p n := by
        cases n with
        | zero => omega
        | succ m => exact ⟨by have := w.2.2; rwa [Nat.sub_add_cancel h.1] at this, w.1, w.2.1, rfl⟩
      exact C.mem_denom_succ_of_mem_sup_B r p n z.2 (by
        rw [show z.1 = (z.1 + C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1)) +
          C.castA (Nat.sub_add_cancel h.2) (C.d (n - 1) w.1) by rw [add_assoc, C.zmod2_add_self, add_zero]]
        exact Submodule.add_mem_sup hdiff hdwB)
    · rw [Submodule.mem_bot, pageMk_eq_zero_iff] at hin
      exact C.mem_denom_succ_of_mem_sup_B r p n z.2 (Submodule.mem_sup_left hin)
  · intro hden
    rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
    have hu_den : u ∈ C.denom r p n := by
      cases r with
      | zero => exact hu.1
      | succ k => exact Submodule.mem_sup_left (C.Z_antitone_r (Nat.le_succ k) (p + 1) n hu)
    have hmk_eq : C.pageMk r p n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩ =
        C.pageMk r p n ⟨b, C.B_le_Z r r p n hb⟩ := by
      rw [← sub_eq_zero, ← map_sub, pageMk_eq_zero_iff]
      change z.1 - b ∈ C.denom r p n
      rw [C.zmod2_sub_eq_add, ← hzu, add_assoc, C.zmod2_add_self, add_zero]; exact hu_den
    rw [hmk_eq]
    cases n with
    | zero =>
      rw [B, Submodule.mem_bot] at hb
      have h0 : (⟨b, C.B_le_Z r r p 0 hb⟩ : C.Z r p 0) = 0 := Subtype.ext hb
      rw [h0, map_zero]; exact (C.incomingRange r p 0).zero_mem
    | succ m =>
      by_cases hp : r ≤ p
      · unfold incomingRange; rw [dif_pos ⟨hp, Nat.succ_pos m⟩]
        rcases hb with ⟨hbF, w, hwF, rfl⟩
        have hwZ : w ∈ C.Z r (p - r) m := ⟨hwF, by rwa [Nat.sub_add_cancel hp]⟩
        refine ⟨C.pageMk r (p - r) m ⟨w, hwZ⟩, ?_⟩
        change C.pageCast r (Nat.sub_add_cancel hp) rfl
          (C.diff r (p - r) m (C.pageMk r (p - r) m ⟨w, hwZ⟩)) = _
        rw [diff_mk, pageCast_mk]; congr 1
      · have hle : p < r := Nat.lt_of_not_ge hp
        have hb_prev : b ∈ C.denom r p (m + 1) := by
          cases r with
          | zero => omega
          | succ k =>
            have h1 : p - (k + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hle)
            have h2 : p - k = 0 := Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp hle)
            exact Submodule.mem_sup_right (by simpa [B, h1, h2] using hb)
        rw [(C.pageMk_eq_zero_iff ⟨b, C.B_le_Z r r p (m + 1) hb⟩).mpr hb_prev]
        exact (C.incomingRange r p (m + 1)).zero_mem

/-- Canonical inclusion `Z_{r+1}^p(n) →ₗ ker (diff r p n)`. -/
def pageSuccIncl (r p n : ℕ) : C.Z (r + 1) p n →ₗ[ZMod 2] LinearMap.ker (C.diff r p n) where
  toFun z := ⟨C.pageMk r p n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩,
    (C.mem_ker_diff_iff r p n _).mpr ⟨z.1, z.2, 0, (C.denom r p n).zero_mem, (add_zero _).symm⟩⟩
  map_add' z₁ z₂ := Subtype.ext (map_add (C.pageMk r p n)
    ⟨z₁.1, C.Z_antitone_r (Nat.le_succ r) p n z₁.2⟩
    ⟨z₂.1, C.Z_antitone_r (Nat.le_succ r) p n z₂.2⟩)
  map_smul' c z := Subtype.ext (map_smul (C.pageMk r p n) c
    ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩)

/-- Canonical linear map `Page (r + 1) p n →ₗ ker (diff r p n) / incomingRange r p n`. -/
def pageSuccMap (r p n : ℕ) :
    C.Page (r + 1) p n →ₗ[ZMod 2]
      LinearMap.ker (C.diff r p n) ⧸
        Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n) :=
  Submodule.liftQ (C.denomInZ (r + 1) p n)
    ((Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n)).mkQ.comp
      (C.pageSuccIncl r p n))
    fun z hz => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact show C.pageMk r p n ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p n z.2⟩ ∈ C.incomingRange r p n from
        (C.mem_incomingRange_iff r p n z).mpr hz

/-- Canonical isomorphism `Page (r + 1) p n ≃ₗ ker (diff r p n) / incomingRange r p n`. -/
def pageSuccEquiv (r p n : ℕ) :
    C.Page (r + 1) p n ≃ₗ[ZMod 2]
      LinearMap.ker (C.diff r p n) ⧸
        Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n) := by
  refine LinearEquiv.ofBijective (C.pageSuccMap r p n) ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
  · refine Quotient.inductionOn' x₁ (fun z₁ => Quotient.inductionOn' x₂ (fun z₂ h => ?_)) h
    change C.pageSuccMap r p n (C.pageMk (r + 1) p n z₁) = C.pageSuccMap r p n (C.pageMk (r + 1) p n z₂) at h
    have hsub : C.pageSuccMap r p n (C.pageMk (r + 1) p n (z₁ - z₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; exact h
    have hq : (Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n)).mkQ
        (C.pageSuccIncl r p n (z₁ - z₂)) = 0 := hsub
    have hin : C.pageMk r p n ⟨(z₁ - z₂).1, C.Z_antitone_r (Nat.le_succ r) p n (z₁ - z₂).2⟩ ∈
        C.incomingRange r p n :=
      (Submodule.Quotient.mk_eq_zero (Submodule.comap (LinearMap.ker (C.diff r p n)).subtype
        (C.incomingRange r p n))).mp hq
    have hden := (C.mem_incomingRange_iff r p n (z₁ - z₂)).mp hin
    have h0 : C.pageMk (r + 1) p n z₁ - C.pageMk (r + 1) p n z₂ = 0 := by
      rw [← map_sub]; exact (C.pageMk_eq_zero_iff (z₁ - z₂)).mpr hden
    exact sub_eq_zero.mp h0
  · refine Quotient.inductionOn' y fun ⟨q, hq⟩ => Quotient.inductionOn' q (fun z hz => ?_) hq
    rcases (C.mem_ker_diff_iff r p n z).mp hz with ⟨x, hx, w, hw, hzw⟩
    refine ⟨C.pageMk (r + 1) p n ⟨x, hx⟩, ?_⟩
    let I := Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n)
    change I.mkQ (C.pageSuccIncl r p n ⟨x, hx⟩) = I.mkQ ⟨C.pageMk r p n z, hz⟩
    congr 1; apply Subtype.ext
    change C.pageMk r p n ⟨x, C.Z_antitone_r (Nat.le_succ r) p n hx⟩ = C.pageMk r p n z
    rw [← sub_eq_zero, ← map_sub, pageMk_eq_zero_iff]
    change x - z.1 ∈ C.denom r p n
    rw [C.zmod2_sub_eq_add, hzw, ← add_assoc, C.zmod2_add_self, zero_add]; exact hw

lemma pageSuccEquiv_mk (r p n : ℕ) (z : C.Z (r + 1) p n) :
    C.pageSuccEquiv r p n (C.pageMk (r + 1) p n z) =
      (Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n)).mkQ
        (C.pageSuccIncl r p n z) := rfl

/-! ### 4. Multiplicative Structure and Mod-2 Leibniz Rule -/

lemma mul_mem_Z {r p₁ n₁ p₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.Z r p₁ n₁) (hy : y ∈ C.Z r p₂ n₂) : C.mul x y ∈ C.Z r (p₁ + p₂) (n₁ + n₂) := by
  refine ⟨C.F_mul p₁ p₂ x y hx.1 hy.1, ?_⟩
  change C.d (n₁ + n₂) (C.mul x y) ∈ C.F (p₁ + p₂ + r) (n₁ + n₂ + 1)
  rw [C.castA_leibniz x y]
  exact (C.F _ _).add_mem
    (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (p₁ + r) p₂ (C.d n₁ x) y hx.2 hy.1)))
    (C.F_le (by omega) _ (C.F_mul p₁ (p₂ + r) x (C.d n₂ y) hx.1 hy.2))

private lemma mul_mem_denom_left {r p₁ n₁ p₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.denom r p₁ n₁) (hy : y ∈ C.Z r p₂ n₂) :
    C.mul x y ∈ C.denom r (p₁ + p₂) (n₁ + n₂) := by
  cases r with
  | zero => exact C.F_le (by omega) _ (C.F_mul (p₁ + 1) p₂ x y hx hy.1)
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, b, hb, rfl⟩
    rw [map_add, LinearMap.add_apply]
    refine (C.denom (k + 1) (p₁ + p₂) (n₁ + n₂)).add_mem ?_ ?_
    · refine Submodule.mem_sup_left ⟨C.F_le (by omega) _ (C.F_mul (p₁ + 1) p₂ u y hu.1 hy.1), ?_⟩
      change C.d (n₁ + n₂) (C.mul u y) ∈ C.F (p₁ + p₂ + 1 + k) (n₁ + n₂ + 1)
      rw [C.castA_leibniz u y]
      exact (C.F _ _).add_mem
        (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (p₁ + 1 + k) p₂ (C.d n₁ u) y hu.2 hy.1)))
        (C.F_le (by omega) _ (C.F_mul (p₁ + 1) (p₂ + (k + 1)) u (C.d n₂ y) hu.1 hy.2))
    · cases n₁ with
      | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
      | succ m₁ =>
        rcases hb with ⟨hbF, v, hvF, rfl⟩
        have hcast : m₁ + 1 + n₂ = m₁ + n₂ + 1 := Nat.add_right_comm m₁ 1 n₂
        have hleib := C.castA_leibniz v y
        have h1 : C.mul (C.d m₁ v) y =
            C.castA hcast.symm (C.d (m₁ + n₂) (C.mul v y)) +
              C.castA hcast.symm (C.mul v (C.d n₂ y)) := by
          have h2 : C.castA hcast.symm (C.d (m₁ + n₂) (C.mul v y)) =
              C.mul (C.d m₁ v) y + C.castA hcast.symm (C.mul v (C.d n₂ y)) := by
            have := congrArg (C.castA hcast.symm) hleib
            rwa [map_add, C.castA_trans, C.castA_rfl] at this
          rw [h2, add_assoc (C.mul (C.d m₁ v) y), C.zmod2_add_self, add_zero]
        rw [h1]
        have hvdy : C.mul v (C.d n₂ y) ∈ C.F (p₁ + p₂ + 1) (m₁ + n₂ + 1) :=
          C.F_le (by omega) _ (C.F_mul (p₁ - k) (p₂ + (k + 1)) v (C.d n₂ y) hvF hy.2)
        have hdF : C.d (m₁ + n₂) (C.mul v y) ∈ C.F (p₁ + p₂) (m₁ + n₂ + 1) := by
          rw [hleib]; exact (C.F _ _).add_mem
            (C.castA_mem_F hcast (C.F_mul p₁ p₂ (C.d m₁ v) y hbF hy.1)) (C.F_antitone _ _ hvdy)
        have hB' : C.d (m₁ + n₂) (C.mul v y) ∈ C.B k (p₁ + p₂) (m₁ + n₂ + 1) :=
          ⟨hdF, C.mul v y, C.F_le (by omega) _ (C.F_mul (p₁ - k) p₂ v y hvF hy.1), rfl⟩
        have hZ' : C.mul v (C.d n₂ y) ∈ C.Z k (p₁ + p₂ + 1) (m₁ + n₂ + 1) := by
          refine ⟨hvdy, ?_⟩
          change C.d (m₁ + (n₂ + 1)) (C.mul v (C.d n₂ y)) ∈ C.F (p₁ + p₂ + 1 + k) (m₁ + (n₂ + 1) + 1)
          rw [C.castA_leibniz v (C.d n₂ y), C.d_d n₂ y, map_zero, add_zero]
          exact C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul p₁ (p₂ + (k + 1)) (C.d m₁ v) (C.d n₂ y) hbF hy.2))
        exact Submodule.add_mem _ (Submodule.mem_sup_right (C.castA_mem_B hcast.symm hB'))
          (Submodule.mem_sup_left (C.castA_mem_Z hcast.symm hZ'))

private lemma mul_mem_denom_right {r p₁ n₁ p₂ n₂ : ℕ} {x : C.A n₁} {y : C.A n₂}
    (hx : x ∈ C.Z r p₁ n₁) (hy : y ∈ C.denom r p₂ n₂) :
    C.mul x y ∈ C.denom r (p₁ + p₂) (n₁ + n₂) := by
  cases r with
  | zero => exact C.F_le (by omega) _ (C.F_mul p₁ (p₂ + 1) x y hx.1 hy)
  | succ k =>
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, b, hb, rfl⟩
    rw [map_add]
    refine (C.denom (k + 1) (p₁ + p₂) (n₁ + n₂)).add_mem ?_ ?_
    · refine Submodule.mem_sup_left ⟨C.F_le (by omega) _ (C.F_mul p₁ (p₂ + 1) x u hx.1 hu.1), ?_⟩
      change C.d (n₁ + n₂) (C.mul x u) ∈ C.F (p₁ + p₂ + 1 + k) (n₁ + n₂ + 1)
      rw [C.castA_leibniz x u]
      exact (C.F _ _).add_mem
        (C.castA_mem_F _ (C.F_le (by omega) _ (C.F_mul (p₁ + (k + 1)) (p₂ + 1) (C.d n₁ x) u hx.2 hu.1)))
        (C.F_le (by omega) _ (C.F_mul p₁ (p₂ + 1 + k) x (C.d n₂ u) hx.1 hu.2))
    · cases n₂ with
      | zero => rw [B, Submodule.mem_bot] at hb; simp [hb]
      | succ m₂ =>
        rcases hb with ⟨hbF, v, hvF, rfl⟩
        have hleib := C.castA_leibniz x v
        rw [show C.mul x (C.d m₂ v) =
            C.d (n₁ + m₂) (C.mul x v) + C.castA (Nat.add_right_comm n₁ 1 m₂) (C.mul (C.d n₁ x) v) by
              rw [hleib, add_comm (C.castA _ _), add_assoc, C.zmod2_add_self, add_zero]]
        have hdxv : C.castA (Nat.add_right_comm n₁ 1 m₂) (C.mul (C.d n₁ x) v) ∈
            C.Z k (p₁ + p₂ + 1) (n₁ + m₂ + 1) := by
          refine ⟨C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul (p₁ + (k + 1)) (p₂ - k) (C.d n₁ x) v hx.2 hvF)), ?_⟩
          change C.d (n₁ + m₂ + 1) (C.castA _ _) ∈ C.F (p₁ + p₂ + 1 + k) (n₁ + m₂ + 2)
          rw [C.castA_d, C.castA_leibniz (C.d n₁ x) v, C.d_d n₁ x, map_zero, LinearMap.zero_apply,
            map_zero, zero_add]
          exact C.castA_mem_F _ (C.F_le (by omega) _
            (C.F_mul (p₁ + (k + 1)) p₂ (C.d n₁ x) (C.d m₂ v) hx.2 hbF))
        have hdF : C.d (n₁ + m₂) (C.mul x v) ∈ C.F (p₁ + p₂) (n₁ + m₂ + 1) := by
          rw [hleib]; exact (C.F _ _).add_mem (C.F_antitone _ _ hdxv.1)
            (C.F_mul p₁ p₂ x (C.d m₂ v) hx.1 hbF)
        have hBterm : C.d (n₁ + m₂) (C.mul x v) ∈ C.B k (p₁ + p₂) (n₁ + m₂ + 1) :=
          ⟨hdF, C.mul x v, C.F_le (by omega) _ (C.F_mul p₁ (p₂ - k) x v hx.1 hvF), rfl⟩
        exact Submodule.add_mem _ (Submodule.mem_sup_right hBterm) (Submodule.mem_sup_left hdxv)

/-- Induced product `Page r p₁ n₁ →ₗ Page r p₂ n₂ →ₗ Page r (p₁ + p₂) (n₁ + n₂)`. -/
def pageMul (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} :
    C.Page r p₁ n₁ →ₗ[ZMod 2] C.Page r p₂ n₂ →ₗ[ZMod 2] C.Page r (p₁ + p₂) (n₁ + n₂) :=
  Submodule.liftQ (C.denomInZ r p₁ n₁)
    { toFun := fun x => Submodule.liftQ (C.denomInZ r p₂ n₂)
        { toFun := fun y => C.pageMk r (p₁ + p₂) (n₁ + n₂) ⟨C.mul x.1 y.1, C.mul_mem_Z x.2 y.2⟩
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

@[simp] lemma pageMul_mk (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} (x : C.Z r p₁ n₁) (y : C.Z r p₂ n₂) :
    C.pageMul r (C.pageMk r p₁ n₁ x) (C.pageMk r p₂ n₂ y) =
      C.pageMk r (p₁ + p₂) (n₁ + n₂) ⟨C.mul x.1 y.1, C.mul_mem_Z x.2 y.2⟩ := rfl

/-- Induced product in Serre `(p, q)` bidegrees. -/
def eMul (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} :
    C.E r p₁ q₁ →ₗ[ZMod 2] C.E r p₂ q₂ →ₗ[ZMod 2] C.E r (p₁ + p₂) (q₁ + q₂) where
  toFun x := (C.pageCast r rfl (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂))).toLinearMap.comp
    (C.pageMul r x)
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

/-- Mod-2 Leibniz rule on every page `E_r`: `d_r(x · y) = d_r(x) · y + x · d_r(y)`. -/
theorem diff_pageMul (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.diff r (p₁ + p₂) (n₁ + n₂) (C.pageMul r x y) =
      C.pageCast r (Nat.add_right_comm p₁ r p₂) (Nat.add_right_comm n₁ 1 n₂)
          (C.pageMul r (C.diff r p₁ n₁ x) y) +
        C.pageCast r (Nat.add_assoc p₁ p₂ r).symm rfl
          (C.pageMul r x (C.diff r p₂ n₂ y)) := by
  refine Quotient.inductionOn' x fun x => Quotient.inductionOn' y fun y => ?_
  change C.diff r _ _ (C.pageMul r (C.pageMk r _ _ x) (C.pageMk r _ _ y)) =
    C.pageCast r _ _ (C.pageMul r (C.diff r _ _ (C.pageMk r _ _ x)) (C.pageMk r _ _ y)) +
      C.pageCast r _ _ (C.pageMul r (C.pageMk r _ _ x) (C.diff r _ _ (C.pageMk r _ _ y)))
  rw [pageMul_mk, diff_mk, diff_mk, diff_mk, pageMul_mk, pageMul_mk, pageCast_mk, pageCast_mk,
    ← map_add]
  congr 1; exact Subtype.ext (C.castA_leibniz x.1 y.1)

end FilteredMod2DGA
end SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
