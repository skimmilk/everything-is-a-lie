/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SU2LevelKMTC

/-!
# Cappelli–Itzykson–Zuber Modular Invariants of `SU(2)_k` (`A` & `D` Series) & Doubled SymTFT Bridge

Formalizes the modular-invariant partition function problem of Cappelli–Itzykson–Zuber (1987) for
`SU(2)_k` at every integer level `k ≥ 1`, directly on top of the Kac–Peterson `S`-matrix and
topological-twist `T`-matrix from `SU2LevelKVerlinde.lean` and `SU2LevelKMTC.lean`:

1. **Physical CIZ Modular Invariants & Exact `T`-Commutation Characterization (`IsCIZModularInvariant`):**
   A nonnegative integer matrix `M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ` with `M 0 0 = 1`,
   `[M, S_k] = 0`, and `[M, T_k] = 0`. Proves `[M, T_k] = 0` holds if and only if every nonzero
   entry `(a, b)` matches spins: `θ_a = θ_b`, equivalently `4(k + 2) ∣ (a(a + 2) - b(b + 2))`.
2. **Doubled `SU(2)_k ⊠ SU(2)_k̄` SymTFT Bosonic Boundary Bridge (`isCIZModularInvariant_gives_symtft_boundary`):**
   Every CIZ modular invariant defines a bosonic modular-invariant boundary vector `L_M(a, b) = M_{a,b}`
   for the doubled SymTFT `SU(2)_k ⊠ SU(2)_k̄` satisfying vacuum normalization `L_M(0, 0) = 1`,
   boson selection `θ_a θ_b* = 1`, `S ⊗ S*`-invariance, and the exact quantum-dimension sum rule
   `∑_{a,b} M_{a,b} d_a d_b = D_k²`.
3. **Infinite `A_{k+1}` & `D`-Series Families (`cizA`, `cizDEven`, `cizDOdd`):**
   Proves modular invariance for the diagonal `A_{k+1}` series for all `k ≥ 1`, the even-`k`
   simple-current `ℤ₂` orbifold `D_{2r+2}` at all `k = 4r` (`r ≥ 1`), and the simple-current
   automorphism `D_{2r+3}` at all `k = 4r + 2` (`r ≥ 1`), together with distinctness from `A_{k+1}`.
-/

namespace EverythingIsALie.TQFT.SU2LevelK

open scoped Matrix BigOperators

/-! ### 1. Total Quantum Dimension Squared, Real Sine Matrix, & Simple-Current Involution -/

/-- Total quantum dimension squared `D_k² = ∑_a d_a²` of `SU(2)_k`. -/
noncomputable def su2kTotalDimSq (k : ℕ) : ℝ :=
  ∑ a : Fin (k + 1), su2kDim k a ^ 2

theorem su2kTotalDimSq_eq {k : ℕ} (hk : 1 ≤ k) :
    su2kTotalDimSq k = ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) :=
  sum_su2kDim_sq hk

theorem su2kTotalDimSq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < su2kTotalDimSq k := by
  rw [su2kTotalDimSq_eq hk]
  have hs : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := sin_su2k_zero_pos hk
  positivity

theorem su2kS_zero_mul_zero {k : ℕ} (hk : 1 ≤ k) (a b : Fin (k + 1)) :
    su2kS k 0 a * su2kS k 0 b = ((su2kDim k a * su2kDim k b / su2kTotalDimSq k : ℝ) : ℂ) := by
  have hs0 : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 := (sin_su2k_zero_pos hk).ne'
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
    Real.mul_self_sqrt (by positivity)
  have hreal :
      (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2))) *
        (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi * ((b.1 : ℝ) + 1) / ((k : ℝ) + 2))) =
      su2kDim k a * su2kDim k b / su2kTotalDimSq k := by
    rw [su2kTotalDimSq_eq hk, su2kDim, su2kDim]
    have hmul :
        (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2))) *
          (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi * ((b.1 : ℝ) + 1) / ((k : ℝ) + 2))) =
        (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2))) *
          (Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) *
            Real.sin (Real.pi * ((b.1 : ℝ) + 1) / ((k : ℝ) + 2))) := by ring
    rw [hmul, hsq]
    field_simp [hs0, hK.ne']
  have hC := congrArg ((↑) : ℝ → ℂ) hreal
  simpa [su2kS, Matrix.of_apply, Complex.ofReal_mul] using hC

/-- Unnormalized real sine matrix `sin(π (a + 1)(b + 1) / (k + 2))` of `SU(2)_k`. -/
noncomputable def su2kSin (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b =>
    Real.sin (Real.pi * (((a.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2))

theorem su2kSin_symm (k : ℕ) : (su2kSin k)ᵀ = su2kSin k := by
  ext a b; simp only [Matrix.transpose_apply, su2kSin, Matrix.of_apply]; ring_nf

theorem su2kS_eq_scale_sin (k : ℕ) (a b : Fin (k + 1)) :
    su2kS k a b = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((su2kSin k a b : ℝ) : ℂ) :=
  rfl

/-- Commuting with `su2kS k` over `ℂ` follows from commuting with `su2kSin k` over `ℝ`. -/
theorem comm_su2kS_of_comm_su2kSin_real (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (h : A * su2kSin k = su2kSin k * A) :
    A.map ((↑) : ℝ → ℂ) * su2kS k = su2kS k * A.map ((↑) : ℝ → ℂ) := by
  ext a b
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.mul_apply, Matrix.map_apply] at hab ⊢
  simp_rw [su2kS_eq_scale_sin]
  have hL : ∑ x : Fin (k + 1), ((A a x : ℝ) : ℂ) *
      (((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((su2kSin k x b : ℝ) : ℂ)) =
      ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) *
        ((∑ x : Fin (k + 1), A a x * su2kSin k x b : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  have hR : ∑ x : Fin (k + 1),
      (((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((su2kSin k a x : ℝ) : ℂ)) *
        ((A x b : ℝ) : ℂ) =
      ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) *
        ((∑ x : Fin (k + 1), su2kSin k a x * A x b : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  rw [hL, hR, hab]

theorem comm_su2kS_of_comm_su2kSin (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (h : M.map (Nat.cast : ℕ → ℝ) * su2kSin k = su2kSin k * M.map (Nat.cast : ℕ → ℝ)) :
    M.map (Nat.cast : ℕ → ℂ) * su2kS k = su2kS k * M.map (Nat.cast : ℕ → ℂ) := by
  have hmap : (M.map (Nat.cast : ℕ → ℝ)).map ((↑) : ℝ → ℂ) = M.map (Nat.cast : ℕ → ℂ) := by
    ext a b; simp
  simpa [hmap] using comm_su2kS_of_comm_su2kSin_real k (M.map (Nat.cast : ℕ → ℝ)) h

/-- Commutation of symmetric matrices reduces to symmetry of their product. -/
theorem comm_of_symm_mul_symm {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    {A B : Matrix n n R} (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : (A * B)ᵀ = A * B) :
    A * B = B * A := by
  calc A * B = (A * B)ᵀ := hAB.symm
    _ = Bᵀ * Aᵀ := Matrix.transpose_mul A B
    _ = B * A := by rw [hA, hB]

/-- If `M_R = ∑_i V_i V_iᵀ` and `su2kSin k` acts on `V_i` via a symmetric matrix `A`, then
`[M, su2kS k] = 0`. -/
theorem comm_su2kS_of_outer_symm {k m : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (V : Fin m → Fin (k + 1) → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Aᵀ = A)
    (hM : ∀ a b : Fin (k + 1), (M a b : ℝ) = ∑ i : Fin m, V i a * V i b)
    (hact : ∀ i : Fin m, ∀ a : Fin (k + 1),
      ∑ c : Fin (k + 1), su2kSin k a c * V i c = ∑ j : Fin m, A i j * V j a) :
    M.map (Nat.cast : ℕ → ℂ) * su2kS k = su2kS k * M.map (Nat.cast : ℕ → ℂ) := by
  refine comm_su2kS_of_comm_su2kSin k M ?_
  have hMsym : (M.map (Nat.cast : ℕ → ℝ))ᵀ = M.map (Nat.cast : ℕ → ℝ) := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.map_apply, hM]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hSM : ∀ a b : Fin (k + 1),
      (su2kSin k * M.map (Nat.cast : ℕ → ℝ)) a b =
        ∑ i : Fin m, ∑ j : Fin m, A i j * V j a * V i b := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.map_apply, hM]
    calc ∑ c : Fin (k + 1), su2kSin k a c * ∑ i : Fin m, V i c * V i b
        = ∑ c : Fin (k + 1), ∑ i : Fin m, (su2kSin k a c * V i c) * V i b := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin m, ∑ c : Fin (k + 1), (su2kSin k a c * V i c) * V i b := Finset.sum_comm
      _ = ∑ i : Fin m, (∑ c : Fin (k + 1), su2kSin k a c * V i c) * V i b := by
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin m, (∑ j : Fin m, A i j * V j a) * V i b := by
            exact Finset.sum_congr rfl fun i _ => by rw [hact i a]
      _ = ∑ i : Fin m, ∑ j : Fin m, A i j * V j a * V i b := by
            exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  refine (comm_of_symm_mul_symm (su2kSin_symm k) hMsym ?_).symm
  ext a b
  rw [Matrix.transpose_apply, hSM b a, hSM a b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hAji : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  rw [hAji]; ring

/-- If `[N, su2kS k] = 0`, `M_R = N_R - w wᵀ`, and `w` is an eigenvector of `su2kSin k`, then
`[M, su2kS k] = 0`. -/
theorem comm_su2kS_of_sub_rankOne_eigenvector {k : ℕ}
    (M N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (w : Fin (k + 1) → ℝ) (lam : ℝ)
    (hN : N.map (Nat.cast : ℕ → ℂ) * su2kS k = su2kS k * N.map (Nat.cast : ℕ → ℂ))
    (hMN : ∀ a b : Fin (k + 1), (M a b : ℝ) = (N a b : ℝ) - w a * w b)
    (heig : ∀ a : Fin (k + 1), ∑ c : Fin (k + 1), su2kSin k a c * w c = lam * w a) :
    M.map (Nat.cast : ℕ → ℂ) * su2kS k = su2kS k * M.map (Nat.cast : ℕ → ℂ) := by
  let WR : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun a b => w a * w b
  have hWR_symm : WRᵀ = WR := by ext a b; simp [WR, mul_comm]
  have hWS_R : WR * su2kSin k = su2kSin k * WR := by
    refine (comm_of_symm_mul_symm (su2kSin_symm k) hWR_symm ?_).symm
    ext a b
    simp only [Matrix.transpose_apply, Matrix.mul_apply, WR, Matrix.of_apply]
    have h1 : ∀ x y : Fin (k + 1),
        ∑ c : Fin (k + 1), su2kSin k x c * (w c * w y) = lam * w x * w y := fun x y => by
      calc ∑ c : Fin (k + 1), su2kSin k x c * (w c * w y)
          = (∑ c : Fin (k + 1), su2kSin k x c * w c) * w y := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
        _ = lam * w x * w y := by rw [heig x]
    rw [h1 b a, h1 a b]; ring
  have hW_comm := comm_su2kS_of_comm_su2kSin_real k WR hWS_R
  have hM_eq : M.map (Nat.cast : ℕ → ℂ) = N.map (Nat.cast : ℕ → ℂ) - WR.map ((↑) : ℝ → ℂ) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, WR, Matrix.of_apply]
    simpa [Complex.ofReal_sub] using congrArg ((↑) : ℝ → ℂ) (hMN a b)
  rw [hM_eq, Matrix.sub_mul, Matrix.mul_sub, hN, hW_comm]

/-- Simple-current `ℤ₂` involution `a ↦ k - a` on `Fin (k + 1)`. -/
def su2kFlip (k : ℕ) (a : Fin (k + 1)) : Fin (k + 1) :=
  ⟨k - a.1, by omega⟩

@[simp] theorem su2kFlip_val (k : ℕ) (a : Fin (k + 1)) : (su2kFlip k a).1 = k - a.1 := rfl

theorem su2kFlip_involutive (k : ℕ) (a : Fin (k + 1)) : su2kFlip k (su2kFlip k a) = a := by
  ext; simp only [su2kFlip_val]; omega

theorem su2kSin_flip_left (k : ℕ) (a b : Fin (k + 1)) :
    su2kSin k (su2kFlip k a) b = (-1 : ℝ) ^ b.1 * su2kSin k a b := by
  simp only [su2kSin, Matrix.of_apply, su2kFlip_val]
  have hK : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hsub : ((k - a.1 : ℕ) : ℝ) = (k : ℝ) - (a.1 : ℝ) := Nat.cast_sub (by omega)
  have harg : Real.pi * ((((k - a.1 : ℕ) : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
      (Real.pi - Real.pi * (((a.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2)) +
        (b.1 : ℕ) * Real.pi := by
    rw [hsub]; field_simp [hK]; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_sub, mul_comm]

theorem su2kS_flip_left (k : ℕ) (a b : Fin (k + 1)) :
    su2kS k (su2kFlip k a) b = (-1 : ℂ) ^ b.1 * su2kS k a b := by
  simp only [su2kS_eq_scale_sin, su2kSin_flip_left]
  push_cast; ring

theorem su2kS_flip_right (k : ℕ) (a b : Fin (k + 1)) :
    su2kS k a (su2kFlip k b) = (-1 : ℂ) ^ a.1 * su2kS k a b := by
  have h1 : su2kS k a (su2kFlip k b) = su2kS k (su2kFlip k b) a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) (su2kFlip k b)) a
  have h2 : su2kS k b a = su2kS k a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) a) b
  rw [h1, su2kS_flip_left, h2]

/-! ### 2. Physical CIZ Modular Invariants & Exact `T`-Commutation Characterization -/

/-- A Cappelli–Itzykson–Zuber (1987) physical modular invariant at level `k`: a nonnegative integer
matrix `M` with unique vacuum `M 0 0 = 1` commuting with both `su2kS k` and `su2kT k`. -/
def IsCIZModularInvariant (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) : Prop :=
  M 0 0 = 1 ∧
  M.map (Nat.cast : ℕ → ℂ) * su2kS k = su2kS k * M.map (Nat.cast : ℕ → ℂ) ∧
  M.map (Nat.cast : ℕ → ℂ) * su2kT k = su2kT k * M.map (Nat.cast : ℕ → ℂ)

/-- Exact spin-matching divisibility criterion: `θ_a = θ_b` iff
`4(k + 2) ∣ (a(a + 2) - b(b + 2))`. -/
theorem su2kTwist_eq_iff (k : ℕ) (a b : Fin (k + 1)) :
    su2kTwist k a = su2kTwist k b ↔
      (4 * ((k : ℤ) + 2)) ∣ ((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2)) := by
  unfold su2kTwist
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdenR : (4 * ((k : ℝ) + 2)) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    have hC : (2 * Real.pi * Complex.I : ℂ) *
        ((((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) *
        ((((b.1 * (b.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) + (n : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast, Complex.ofReal_intCast]
      linear_combination hn
    have hR : ((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) =
        ((b.1 * (b.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) + (n : ℝ) := by
      exact_mod_cast mul_left_cancel₀ h2piI hC
    have hmul : ((a.1 * (a.1 + 2) : ℕ) : ℝ) - ((b.1 * (b.1 + 2) : ℕ) : ℝ) =
        (4 * ((k : ℝ) + 2)) * (n : ℝ) := by
      field_simp [hdenR] at hR; linarith
    refine ⟨n, ?_⟩
    have hZ : (((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2) : ℤ) : ℝ) =
        ((4 * ((k : ℤ) + 2) * n : ℤ) : ℝ) := by
      push_cast; push_cast at hmul; linarith
    exact_mod_cast hZ
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hR : (((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2) : ℤ) : ℝ) =
        ((4 * ((k : ℤ) + 2) * n : ℤ) : ℝ) := by exact_mod_cast hn
    have hdiv : ((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) =
        ((b.1 * (b.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) + (n : ℝ) := by
      push_cast at hR ⊢; field_simp [hdenR]; linarith
    have hdivC : ((((a.1 * (a.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) : ℝ) : ℂ) =
        ((((b.1 * (b.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2)) : ℝ) : ℂ) + (n : ℂ) := by
      exact_mod_cast hdiv
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] at hdivC
    linear_combination (2 * Real.pi * Complex.I : ℂ) * hdivC

/-- `[M, T_k] = 0` holds iff every nonzero entry `(a, b)` of `M` satisfies `θ_a = θ_b`. -/
theorem comm_su2kT_iff_twist (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    M.map (Nat.cast : ℕ → ℂ) * su2kT k = su2kT k * M.map (Nat.cast : ℕ → ℂ) ↔
      ∀ a b : Fin (k + 1), M a b ≠ 0 → su2kTwist k a = su2kTwist k b := by
  have hentry : ∀ a b : Fin (k + 1),
      (M.map (Nat.cast : ℕ → ℂ) * su2kT k) a b = (M a b : ℂ) * su2kTwist k b ∧
      (su2kT k * M.map (Nat.cast : ℕ → ℂ)) a b = su2kTwist k a * (M a b : ℂ) := by
    intro a b
    constructor
    · simp only [su2kT, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
      simp
    · simp only [su2kT, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp
  constructor
  · intro h a b hne
    have hab := congrFun (congrFun h a) b
    rw [(hentry a b).1, (hentry a b).2] at hab
    have hM0 : (M a b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_left_cancel₀ hM0 (by linear_combination -hab)
  · intro h
    ext a b
    rw [(hentry a b).1, (hentry a b).2]
    by_cases h0 : M a b = 0
    · simp [h0]
    · rw [h a b h0, mul_comm]

/-- `[M, T_k] = 0` holds iff every nonzero entry `(a, b)` of `M` satisfies
`4(k + 2) ∣ (a(a + 2) - b(b + 2))`. -/
theorem comm_su2kT_iff_dvd (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    M.map (Nat.cast : ℕ → ℂ) * su2kT k = su2kT k * M.map (Nat.cast : ℕ → ℂ) ↔
      ∀ a b : Fin (k + 1), M a b ≠ 0 →
        (4 * ((k : ℤ) + 2)) ∣ ((a.1 : ℤ) * ((a.1 : ℤ) + 2) - (b.1 : ℤ) * ((b.1 : ℤ) + 2)) := by
  rw [comm_su2kT_iff_twist]
  exact forall₂_congr fun a b => imp_congr_right fun _ => su2kTwist_eq_iff k a b

/-! ### 3. Doubled `SU(2)_k ⊠ SU(2)_k̄` SymTFT Bosonic Boundary Bridge -/

/-- Boundary multiplicity vector `L_M(a, b) = M_{a,b}` of a modular invariant in `SU(2)_k ⊠ SU(2)_k̄`. -/
def cizBoundaryVec (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (ab : Fin (k + 1) × Fin (k + 1)) : ℕ :=
  M ab.1 ab.2

/-- **Doubled `SU(2)_k ⊠ SU(2)_k̄` SymTFT Bosonic Boundary Bridge:**
Every physical CIZ modular invariant `M` defines a bosonic, `(S ⊗ S*)`-invariant boundary vector
`L_M(a, b) = M_{a,b}` with `L_M(0, 0) = 1` and exact quantum-dimension sum rule
`∑_{a, b} M_{a,b} d_a d_b = D_k²`. -/
theorem isCIZModularInvariant_gives_symtft_boundary {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ} (hM : IsCIZModularInvariant k M) :
    cizBoundaryVec k M (0, 0) = 1 ∧
    (∀ a b : Fin (k + 1), cizBoundaryVec k M (a, b) ≠ 0 →
      su2kTwist k a * star (su2kTwist k b) = 1) ∧
    (∀ a b : Fin (k + 1),
      ∑ c : Fin (k + 1), ∑ d : Fin (k + 1),
        (su2kS k a c * star (su2kS k b d)) * (cizBoundaryVec k M (c, d) : ℂ) =
          (cizBoundaryVec k M (a, b) : ℂ)) ∧
    ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      (cizBoundaryVec k M (a, b) : ℝ) * su2kDim k a * su2kDim k b = su2kTotalDimSq k := by
  rcases hM with ⟨h00, hS, hT⟩
  have hSconj : su2kS k * M.map (Nat.cast : ℕ → ℂ) * (su2kS k)ᴴ = M.map (Nat.cast : ℕ → ℂ) := by
    rw [su2kS_conjTranspose, ← hS, Matrix.mul_assoc, su2kS_sq hk, Matrix.mul_one]
  have hSinv : ∀ a b : Fin (k + 1),
      ∑ c : Fin (k + 1), ∑ d : Fin (k + 1),
        (su2kS k a c * star (su2kS k b d)) * (M c d : ℂ) = (M a b : ℂ) := by
    intro a b
    have hab := congrFun (congrFun hSconj a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at hab
    rw [← hab]
    trans ∑ d : Fin (k + 1), ∑ c : Fin (k + 1),
        (su2kS k a c * star (su2kS k b d)) * (M c d : ℂ)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
  refine ⟨h00, ?_, hSinv, ?_⟩
  · intro a b hne
    have htw := (comm_su2kT_iff_twist k M).mp hT a b hne
    rw [htw]; exact su2kTwist_mul_star k b
  · have h0 := hSinv 0 0
    simp only [cizBoundaryVec, h00, Nat.cast_one] at h0 ⊢
    have hterm : ∀ c d : Fin (k + 1),
        (su2kS k 0 c * star (su2kS k 0 d)) * (M c d : ℂ) =
          (((M c d : ℝ) * su2kDim k c * su2kDim k d / su2kTotalDimSq k : ℝ) : ℂ) := by
      intro c d
      rw [su2kS_star_eq, su2kS_zero_mul_zero hk c d]
      push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_sum] at h0
    have hR : ∑ c : Fin (k + 1), ∑ d : Fin (k + 1),
        (M c d : ℝ) * su2kDim k c * su2kDim k d / su2kTotalDimSq k = 1 := by
      exact_mod_cast h0
    have hDpos : 0 < su2kTotalDimSq k := su2kTotalDimSq_pos hk
    simp_rw [← Finset.sum_div] at hR
    exact (div_eq_one_iff_eq hDpos.ne').mp hR

/-! ### 4. Infinite `A_{k+1}` Diagonal Series (All `k ≥ 1`) -/

/-- The diagonal `A_{k+1}` modular invariant `M_{a,b} = δ_{a,b}` for `SU(2)_k`. -/
def cizA (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ := 1

@[simp] theorem cizA_map_complex (k : ℕ) :
    (cizA k).map (Nat.cast : ℕ → ℂ) = 1 := by
  ext a b; simp [cizA, Matrix.one_apply]

/-- **`A_{k+1}` Diagonal Modular Invariants:** `cizA k` is a physical CIZ modular invariant for all `k ≥ 1`. -/
theorem isCIZModularInvariant_A {k : ℕ} (_hk : 1 ≤ k) :
    IsCIZModularInvariant k (cizA k) := by
  refine ⟨by simp [cizA], ?_, ?_⟩
  · simp [cizA_map_complex]
  · simp [cizA_map_complex]

/-! ### 5. Infinite `D`-Series Simple-Current `ℤ₂` Orbifolds (All Even `k ≥ 4`) -/

/-- The `D_{2r+2}` simple-current `ℤ₂` orbifold modular invariant at level `k = 4r` (`r ≥ 1`):
`Z_{D_{2r+2}} = |χ_0 + χ_{4r}|² + |χ_2 + χ_{4r-2}|² + ⋯ + 2|χ_{2r}|²`. -/
def cizDEven (r : ℕ) : Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) ℕ :=
  Matrix.of fun a b =>
    if Even a.1 ∧ Even b.1 then
      (if a = b then 1 else 0) + (if a.1 + b.1 = 4 * r then 1 else 0)
    else 0

theorem cizDEven_symm (r : ℕ) : (cizDEven r)ᵀ = cizDEven r := by
  ext a b
  simp only [Matrix.transpose_apply, cizDEven, Matrix.of_apply]
  by_cases h : Even a.1 ∧ Even b.1
  · have h' : Even b.1 ∧ Even a.1 := ⟨h.2, h.1⟩
    rw [if_pos h', if_pos h]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab, add_comm]
  · have h' : ¬ (Even b.1 ∧ Even a.1) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
    rw [if_neg h', if_neg h]

theorem cizDEven_ne_A {r : ℕ} (hr : 1 ≤ r) : cizDEven r ≠ cizA (4 * r) := by
  intro h
  have h0 := congrFun (congrFun h 0) ⟨4 * r, by omega⟩
  have hne : (0 : Fin (4 * r + 1)) ≠ ⟨4 * r, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  have hev : Even (4 * r) := ⟨2 * r, by omega⟩
  simp [cizDEven, cizA, hne, hev] at h0

/-- **`D_{2r+2}` Modular Invariants (All `k = 4r`, `r ≥ 1`):** `cizDEven r` is a physical CIZ
modular invariant at level `4r`. -/
theorem isCIZModularInvariant_DEven {r : ℕ} (hr : 1 ≤ r) :
    IsCIZModularInvariant (4 * r) (cizDEven r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cizDEven, show 0 ≠ 4 * r by omega]
  · have hM_symm : ((cizDEven r).map (Nat.cast : ℕ → ℂ))ᵀ = (cizDEven r).map (Nat.cast : ℕ → ℂ) := by
      ext a b
      simpa [Matrix.transpose_apply, Matrix.map_apply] using
        congrArg (Nat.cast : ℕ → ℂ) (congrFun (congrFun (cizDEven_symm r) a) b)
    have hMS_eval : ∀ a b : Fin (4 * r + 1),
        ((cizDEven r).map (Nat.cast : ℕ → ℂ) * su2kS (4 * r)) a b =
          if Even a.1 ∧ Even b.1 then 2 * su2kS (4 * r) a b else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      by_cases ha : Even a.1
      · have hrow : ∀ c : Fin (4 * r + 1),
            ((cizDEven r a c : ℕ) : ℂ) =
              (if c = a then 1 else 0) + (if c = su2kFlip (4 * r) a then 1 else 0) := by
          intro c
          simp only [cizDEven, Matrix.of_apply]
          have heq1 : (a = c) ↔ (c = a) := eq_comm
          have heq2 : (a.1 + c.1 = 4 * r) ↔ (c = su2kFlip (4 * r) a) := by
            constructor
            · intro h; exact Fin.ext (by simp [su2kFlip]; omega)
            · intro h; have := congrArg Fin.val h; simp [su2kFlip] at this; omega
          by_cases hc : Even c.1
          · simp only [ha, hc, and_self, ↓reduceIte, heq1, heq2]; push_cast; rfl
          · have hc1 : c ≠ a := fun h => hc (h ▸ ha)
            have hc2 : c ≠ su2kFlip (4 * r) a := by
              intro h
              rcases ha with ⟨u, hu⟩
              apply hc
              have hval : c.1 = 4 * r - a.1 := by simpa [su2kFlip] using congrArg Fin.val h
              exact ⟨2 * r - u, by omega⟩
            simp [hc, hc1, hc2]
        simp_rw [Matrix.map_apply, hrow, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, su2kS_flip_left]
        by_cases hb : Even b.1
        · rcases hb with ⟨v, hv⟩
          have hpow : (-1 : ℂ) ^ b.1 = 1 := by rw [hv, ← two_mul, pow_mul]; norm_num
          simp [ha, show Even b.1 from ⟨v, hv⟩, hpow]; ring
        · have hodd : Odd b.1 := Nat.not_even_iff_odd.mp hb
          rcases hodd with ⟨v, hv⟩
          have hpow : (-1 : ℂ) ^ b.1 = -1 := by rw [hv, pow_succ, pow_mul]; norm_num
          simp [ha, hb, hpow]
      · simp only [ha, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [cizDEven, ha]
    refine comm_of_symm_mul_symm hM_symm (su2kS_symm (4 * r)) ?_
    ext a b
    rw [Matrix.transpose_apply, hMS_eval b a, hMS_eval a b]
    have hsym : su2kS (4 * r) b a = su2kS (4 * r) a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm (4 * r)) a) b
    rw [hsym]; by_cases ha : Even a.1 <;> by_cases hb : Even b.1 <;> simp [ha, hb]
  · rw [comm_su2kT_iff_dvd]
    intro a b hne
    simp only [cizDEven, Matrix.of_apply] at hne
    by_cases hev : Even a.1 ∧ Even b.1
    · rw [if_pos hev] at hne
      by_cases hab : a = b
      · subst hab; simp
      · have hsum : a.1 + b.1 = 4 * r := by
          by_contra hsum; simp [hab, hsum] at hne
        rcases hev.1 with ⟨u, hu⟩
        refine ⟨(u : ℤ) - (r : ℤ), ?_⟩
        have hb : (b.1 : ℤ) = 4 * (r : ℤ) - (a.1 : ℤ) := by omega
        have ha : (a.1 : ℤ) = 2 * (u : ℤ) := by omega
        rw [hb, ha]; push_cast; ring
    · simp [hev] at hne

/-- The `D_{2r+3}` simple-current automorphism modular invariant at level `k = 4r + 2` (`r ≥ 1`):
fixes even labels `a` and swaps odd labels `a ↔ (4r + 2) - a`. -/
def cizDOdd (r : ℕ) : Matrix (Fin (4 * r + 3)) (Fin (4 * r + 3)) ℕ :=
  Matrix.of fun a b =>
    if Even a.1 then (if b = a then 1 else 0)
    else (if a.1 + b.1 = 4 * r + 2 then 1 else 0)

theorem cizDOdd_symm (r : ℕ) : (cizDOdd r)ᵀ = cizDOdd r := by
  ext a b
  simp only [Matrix.transpose_apply, cizDOdd, Matrix.of_apply]
  by_cases ha : Even a.1
  · by_cases hb : Even b.1
    · simp [ha, hb, eq_comm]
    · have hne1 : b ≠ a := fun h => hb (h ▸ ha)
      have hne2 : b.1 + a.1 ≠ 4 * r + 2 := by
        rcases ha with ⟨u, hu⟩
        rcases Nat.not_even_iff_odd.mp hb with ⟨v, hv⟩
        omega
      simp [ha, hb, hne1, hne2]
  · by_cases hb : Even b.1
    · have hne1 : a ≠ b := fun h => ha (h ▸ hb)
      have hne2 : a.1 + b.1 ≠ 4 * r + 2 := by
        rcases hb with ⟨u, hu⟩
        rcases Nat.not_even_iff_odd.mp ha with ⟨v, hv⟩
        omega
      simp [ha, hb, hne1, hne2]
    · simp [ha, hb, add_comm]

theorem cizDOdd_ne_A {r : ℕ} (hr : 1 ≤ r) : cizDOdd r ≠ cizA (4 * r + 2) := by
  intro h
  let a : Fin (4 * r + 2 + 1) := ⟨1, by omega⟩
  let b : Fin (4 * r + 2 + 1) := ⟨4 * r + 1, by omega⟩
  have h0 := congrFun (congrFun h a) b
  have hL : cizDOdd r a b = 1 := by
    have hodd : ¬ Even (1 : ℕ) := by decide
    have hsum : 1 + (4 * r + 1) = 4 * r + 2 := by omega
    simp [cizDOdd, a, b, hodd, hsum]
  have hR : cizA (4 * r + 2) a b = 0 := by
    have hne : a ≠ b := fun heq => by
      have hv : (1 : ℕ) = 4 * r + 1 := congrArg Fin.val heq
      omega
    simp [cizA, hne]
  omega

/-- **`D_{2r+3}` Modular Invariants (All `k = 4r + 2`, `r ≥ 1`):** `cizDOdd r` is a physical CIZ
modular invariant at level `4r + 2`. -/
theorem isCIZModularInvariant_DOdd {r : ℕ} (_hr : 1 ≤ r) :
    IsCIZModularInvariant (4 * r + 2) (cizDOdd r) := by
  refine ⟨by simp [cizDOdd], ?_, ?_⟩
  · have hM_symm : ((cizDOdd r).map (Nat.cast : ℕ → ℂ))ᵀ = (cizDOdd r).map (Nat.cast : ℕ → ℂ) := by
      ext a b
      simpa [Matrix.transpose_apply, Matrix.map_apply] using
        congrArg (Nat.cast : ℕ → ℂ) (congrFun (congrFun (cizDOdd_symm r) a) b)
    have hMS_eval : ∀ a b : Fin (4 * r + 3),
        ((cizDOdd r).map (Nat.cast : ℕ → ℂ) * su2kS (4 * r + 2)) a b =
          if ¬ Even a.1 ∧ ¬ Even b.1 then -su2kS (4 * r + 2) a b else su2kS (4 * r + 2) a b := by
      intro a b
      rw [Matrix.mul_apply]
      by_cases ha : Even a.1
      · have hrow : ∀ c : Fin (4 * r + 3),
            ((cizDOdd r a c : ℕ) : ℂ) = if c = a then 1 else 0 := fun c => by
          simp only [cizDOdd, Matrix.of_apply, ha, ↓reduceIte]; split_ifs <;> simp
        simp_rw [Matrix.map_apply, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        simp [ha]
      · have hrow : ∀ c : Fin (4 * r + 3),
            ((cizDOdd r a c : ℕ) : ℂ) = if c = su2kFlip (4 * r + 2) a then 1 else 0 := by
          intro c
          simp only [cizDOdd, Matrix.of_apply, ha, ↓reduceIte]
          have heq : (a.1 + c.1 = 4 * r + 2) ↔ (c = su2kFlip (4 * r + 2) a) := by
            constructor
            · intro h; exact Fin.ext (by simp [su2kFlip]; omega)
            · intro h; have := congrArg Fin.val h; simp [su2kFlip] at this; omega
          simp only [heq]; split_ifs <;> simp
        simp_rw [Matrix.map_apply, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, su2kS_flip_left]
        by_cases hb : Even b.1
        · rcases hb with ⟨v, hv⟩
          have hpow : (-1 : ℂ) ^ b.1 = 1 := by rw [hv, ← two_mul, pow_mul]; norm_num
          simp [ha, show Even b.1 from ⟨v, hv⟩, hpow]
        · rcases Nat.not_even_iff_odd.mp hb with ⟨v, hv⟩
          have hpow : (-1 : ℂ) ^ b.1 = -1 := by rw [hv, pow_succ, pow_mul]; norm_num
          simp [ha, hb, hpow]
    refine comm_of_symm_mul_symm hM_symm (su2kS_symm (4 * r + 2)) ?_
    ext a b
    rw [Matrix.transpose_apply, hMS_eval b a, hMS_eval a b]
    have hsym : su2kS (4 * r + 2) b a = su2kS (4 * r + 2) a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm (4 * r + 2)) a) b
    rw [hsym]; by_cases ha : Even a.1 <;> by_cases hb : Even b.1 <;> simp [ha, hb]
  · rw [comm_su2kT_iff_dvd]
    intro a b hne
    simp only [cizDOdd, Matrix.of_apply] at hne
    by_cases ha : Even a.1
    · simp only [ha, ↓reduceIte] at hne
      have hab : b = a := by by_contra h; simp [h] at hne
      subst hab; simp
    · simp only [ha, ↓reduceIte] at hne
      have hsum : a.1 + b.1 = 4 * r + 2 := by by_contra h; simp [h] at hne
      rcases Nat.not_even_iff_odd.mp ha with ⟨u, hu⟩
      refine ⟨(u : ℤ) - (r : ℤ), ?_⟩
      have hb : (b.1 : ℤ) = 4 * (r : ℤ) + 2 - (a.1 : ℤ) := by omega
      have haZ : (a.1 : ℤ) = 2 * (u : ℤ) + 1 := by omega
      rw [hb, haZ]; push_cast; ring

end EverythingIsALie.TQFT.SU2LevelK
