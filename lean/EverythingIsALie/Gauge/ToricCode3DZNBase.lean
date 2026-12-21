/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 3+1D `ℤ_N` Lattice Gauge Theory / 3D Toric Code on `T³(Lx, Ly, Lz)`: Cochain Complex & Hamiltonian

Constructs the all-`N` (`N ≥ 2`) 3+1D `ℤ_N` lattice gauge theory on an arbitrary periodic cubic
3-torus `T³(Lx, Ly, Lz)` (`Lx, Ly, Lz ≥ 2`):

1. **Cubical Cochain Complex over `ZMod N`:** vertices `V`, oriented edges `E`, oriented plaquettes
   `P`, and 3-cubes `Q`, with discrete coboundary `d0`, plaquette holonomy `d1`, and 3-cube
   divergence `d2`, proving exact gauge invariance `d1 (d0 lam) = 0` and the exact 3-cube Bianchi
   identity `d2 (d1 A) = 0`.
2. **Weyl–Heisenberg Shift/Clock Algebra:** primitive `N`-th root of unity `ω_N`, additive
   character `chi N`, unitary link-shift operators `ketShift c`, unitary link-clock operators
   `clockOp c`, and the exact commutation law `clockOp c * ketShift d = chi N (dot c d) • (ketShift d * clockOp c)`.
3. **Commuting Projector Hamiltonian:** vertex gauge-shift unitaries `starShift v k`, global Gauss
   law `∏_v starShift v k = 1`, Hermitian orthogonal projectors `starProj v` and `plaqProj p`, full
   pairwise commutativity `[starProj v, plaqProj p] = 0`, and `H_3D_ZN = -∑_v starProj v - ∑_p plaqProj p`.
-/

namespace EverythingIsALie.Gauge.ToricCode3DZN

/-! ### 1. 3D Periodic Torus Geometry & Cochain Complex over `ZMod N` -/

/-- Vertices of the periodic cubic 3-torus `T³(Lx, Ly, Lz)`. -/
abbrev V (Lx Ly Lz : ℕ) := ZMod Lx × ZMod Ly × ZMod Lz
/-- Oriented edges `E = V × Fin 3` (`0 = x`, `1 = y`, `2 = z`). -/
abbrev E (Lx Ly Lz : ℕ) := V Lx Ly Lz × Fin 3
/-- Oriented plaquettes `P = V × Fin 3` indexed by outward normal (`0 = yz`, `1 = zx`, `2 = xy`). -/
abbrev P (Lx Ly Lz : ℕ) := V Lx Ly Lz × Fin 3
/-- 3-cubes `Q = V` indexed by base vertex. -/
abbrev Q (Lx Ly Lz : ℕ) := V Lx Ly Lz
/-- `ℤ_N` link gauge-field configurations on `T³(Lx, Ly, Lz)`. -/
abbrev Cfg3D (N Lx Ly Lz : ℕ) := E Lx Ly Lz → ZMod N
/-- Many-body Hilbert space `(ℂ^N)^⊗|E|` realized as `Cfg3D N Lx Ly Lz → ℂ`. -/
abbrev Hilb3D (N Lx Ly Lz : ℕ) := Cfg3D N Lx Ly Lz → ℂ
/-- Linear operators on `Hilb3D N Lx Ly Lz`. -/
abbrev Op3D (N Lx Ly Lz : ℕ) := Module.End ℂ (Hilb3D N Lx Ly Lz)

lemma op3D_ext {N Lx Ly Lz : ℕ} {T₁ T₂ : Op3D N Lx Ly Lz}
    (h : ∀ (ψ : Hilb3D N Lx Ly Lz) (A : Cfg3D N Lx Ly Lz), T₁ ψ A = T₂ ψ A) : T₁ = T₂ :=
  LinearMap.ext fun ψ => funext (h ψ)

/-- Forward lattice step by `+1` in direction `μ ∈ {0, 1, 2}`. -/
def step {Lx Ly Lz : ℕ} : Fin 3 → V Lx Ly Lz → V Lx Ly Lz
  | 0, (x, y, z) => (x + 1, y, z)
  | 1, (x, y, z) => (x, y + 1, z)
  | 2, (x, y, z) => (x, y, z + 1)

/-- Backward lattice step by `-1` in direction `μ ∈ {0, 1, 2}`. -/
def stepBack {Lx Ly Lz : ℕ} : Fin 3 → V Lx Ly Lz → V Lx Ly Lz
  | 0, (x, y, z) => (x - 1, y, z)
  | 1, (x, y, z) => (x, y - 1, z)
  | 2, (x, y, z) => (x, y, z - 1)

/-- Cyclic right-handed tangent directions `(d₁, d₂)` for a plaquette with normal `d`. -/
def plaqDirs : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2) | 1 => (2, 0) | 2 => (0, 1)

lemma step_comm {Lx Ly Lz : ℕ} (μ ν : Fin 3) (v : V Lx Ly Lz) :
    step μ (step ν v) = step ν (step μ v) := by
  rcases v with ⟨x, y, z⟩; fin_cases μ <;> fin_cases ν <;> simp [step]
lemma zmod_one_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
lemma zmod_add_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := fun h =>
  zmod_one_ne_zero hL (by simpa using congrArg (· - x) h)
lemma step_ne_self {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (μ : Fin 3) (v : V Lx Ly Lz) :
    step μ v ≠ v := by
  rcases v with ⟨x, y, z⟩; fin_cases μ <;> simp [step,
    zmod_add_one_ne_self hLx, zmod_add_one_ne_self hLy, zmod_add_one_ne_self hLz]

/-- Discrete exterior derivative / gauge transformation `(d0 lam)(v, μ) = lam(v + e_μ) - lam(v)`. -/
def d0 {N Lx Ly Lz : ℕ} (lam : V Lx Ly Lz → ZMod N) : Cfg3D N Lx Ly Lz :=
  fun ⟨v, μ⟩ => lam (step μ v) - lam v

/-- Discrete curl / oriented plaquette holonomy
`d1 A (v, d) = A(v, d₁) + A(v + e_{d₁}, d₂) - A(v + e_{d₂}, d₁) - A(v, d₂)`. -/
def d1 {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) : P Lx Ly Lz → ZMod N
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    A (v, d₁) + A (step d₁ v, d₂) - A (step d₂ v, d₁) - A (v, d₂)

/-- Discrete divergence / oriented 3-cube boundary sum
`d2 F c = ∑_{μ : Fin 3} (F(c + e_μ, μ) - F(c, μ))`. -/
def d2 {N Lx Ly Lz : ℕ} (F : P Lx Ly Lz → ZMod N) : Q Lx Ly Lz → ZMod N :=
  fun c => ∑ μ : Fin 3, (F (step μ c, μ) - F (c, μ))

lemma d0_zero {N Lx Ly Lz : ℕ} : d0 (0 : V Lx Ly Lz → ZMod N) = 0 := by
  funext ⟨v, μ⟩; simp [d0]
lemma d0_add {N Lx Ly Lz : ℕ} (f g : V Lx Ly Lz → ZMod N) : d0 (f + g) = d0 f + d0 g :=
  funext fun ⟨v, μ⟩ => by simp only [d0, Pi.add_apply]; ring
lemma d0_neg {N Lx Ly Lz : ℕ} (f : V Lx Ly Lz → ZMod N) : d0 (-f) = -d0 f :=
  funext fun ⟨v, μ⟩ => by simp only [d0, Pi.neg_apply]; ring
lemma d0_sub {N Lx Ly Lz : ℕ} (f g : V Lx Ly Lz → ZMod N) : d0 (f - g) = d0 f - d0 g :=
  funext fun ⟨v, μ⟩ => by simp only [d0, Pi.sub_apply]; ring
lemma d0_smul {N Lx Ly Lz : ℕ} (r : ZMod N) (f : V Lx Ly Lz → ZMod N) : d0 (r • f) = r • d0 f :=
  funext fun ⟨v, μ⟩ => by simp only [d0, Pi.smul_apply, smul_eq_mul]; ring
lemma d0_const {N Lx Ly Lz : ℕ} (k : ZMod N) : d0 (fun _ : V Lx Ly Lz => k) = 0 :=
  funext fun ⟨v, μ⟩ => by simp [d0]
lemma d1_zero {N Lx Ly Lz : ℕ} : d1 (0 : Cfg3D N Lx Ly Lz) = 0 := by
  funext ⟨v, d⟩; simp [d1]
lemma d1_add {N Lx Ly Lz : ℕ} (A B : Cfg3D N Lx Ly Lz) : d1 (A + B) = d1 A + d1 B :=
  funext fun ⟨v, d⟩ => by simp only [d1, Pi.add_apply]; ring
lemma d1_sub {N Lx Ly Lz : ℕ} (A B : Cfg3D N Lx Ly Lz) : d1 (A - B) = d1 A - d1 B :=
  funext fun ⟨v, d⟩ => by simp only [d1, Pi.sub_apply]; ring
lemma d1_smul {N Lx Ly Lz : ℕ} (r : ZMod N) (A : Cfg3D N Lx Ly Lz) : d1 (r • A) = r • d1 A :=
  funext fun ⟨v, d⟩ => by simp only [d1, Pi.smul_apply, smul_eq_mul]; ring
lemma d2_add {N Lx Ly Lz : ℕ} (F G : P Lx Ly Lz → ZMod N) : d2 (F + G) = d2 F + d2 G := by
  funext c; simp only [d2, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact Gauge Invariance (`d₁ ∘ d₀ = 0`):** every plaquette holonomy vanishes on pure gauges. -/
theorem d1_comp_d0 {N Lx Ly Lz : ℕ} (lam : V Lx Ly Lz → ZMod N) : d1 (d0 lam) = 0 := by
  funext ⟨v, d⟩; simp only [d1, d0, Pi.zero_apply]
  rw [step_comm (plaqDirs d).1 (plaqDirs d).2 v]; ring

/-- **Exact 3-Cube Bianchi Identity (`d₂ ∘ d₁ = 0`):** the oriented sum of the 6 plaquette
holonomies around every 3-cube vanishes identically in `ZMod N`. -/
theorem d2_comp_d1 {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) : d2 (d1 A) = 0 := by
  funext ⟨x, y, z⟩; simp only [d2, Fin.sum_univ_three, d1, plaqDirs, step, Pi.zero_apply]; ring

/-- `d0` and `d1` as `ZMod N`-linear maps. -/
def d0Lin (N Lx Ly Lz : ℕ) : (V Lx Ly Lz → ZMod N) →ₗ[ZMod N] Cfg3D N Lx Ly Lz where
  toFun := d0; map_add' := d0_add; map_smul' := d0_smul
def d1Lin (N Lx Ly Lz : ℕ) : Cfg3D N Lx Ly Lz →ₗ[ZMod N] (P Lx Ly Lz → ZMod N) where
  toFun := d1; map_add' := d1_add; map_smul' := d1_smul

/-- Flat `ℤ_N` gauge connections (`d1 A = 0`). -/
abbrev IsFlat {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) : Prop := d1 A = 0
lemma d1_add_d0 {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) (lam : V Lx Ly Lz → ZMod N) :
    d1 (A + d0 lam) = d1 A := by rw [d1_add, d1_comp_d0, add_zero]
lemma d1_sub_d0 {N Lx Ly Lz : ℕ} (A : Cfg3D N Lx Ly Lz) (lam : V Lx Ly Lz → ZMod N) :
    d1 (A - d0 lam) = d1 A := by rw [d1_sub, d1_comp_d0, sub_zero]

/-! ### 2. Primitive `N`-th Root of Unity, Inner Product, and Shift/Clock Algebra -/

/-- Primitive `N`-th root of unity `ω_N = exp(2πi / N)`. -/
noncomputable def omega (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
/-- Canonical additive character `χ_N(a) = ω_N^{a.val}` on `ZMod N`. -/
noncomputable def chi (N : ℕ) (a : ZMod N) : ℂ := (omega N) ^ a.val

lemma omega_pow_nat (N : ℕ) (k : ℕ) :
    (omega N) ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) := by
  rw [omega, ← Complex.exp_nat_mul]
lemma omega_pow_card {N : ℕ} [NeZero N] : (omega N) ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [omega_pow_nat, mul_div_cancel₀ _ hN, Complex.exp_two_pi_mul_I]

lemma omega_pow_eq_one_iff {N : ℕ} [NeZero N] {k : ℕ} (hk : k < N) :
    (omega N) ^ k = 1 ↔ k = 0 := by
  constructor
  · intro h; rw [omega_pow_nat, Complex.exp_eq_one_iff] at h; rcases h with ⟨m, hm⟩
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI <| by
      calc (k : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I)
          = (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hkm : (k : ℂ) = (m : ℂ) * (N : ℂ) := by rw [← div_mul_cancel₀ (k : ℂ) hN, h1]
    have hkmZ : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast hkm
    have hkN : (k : ℤ) < (N : ℤ) := by exact_mod_cast hk
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    have hm0 : m = 0 := by nlinarith
    subst hm0; omega
  · rintro rfl; simp

lemma omega_ne_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : omega N ≠ 1 := by
  simpa using (omega_pow_eq_one_iff (N := N) (k := 1) (by omega)).not.mpr one_ne_zero
lemma omega_pow_mod {N : ℕ} [NeZero N] (k : ℕ) : (omega N) ^ (k % N) = (omega N) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k N]
  rw [pow_add, pow_mul, omega_pow_card, one_pow, one_mul]
lemma chi_zero {N : ℕ} [NeZero N] : chi N 0 = 1 := by simp [chi, ZMod.val_zero]
lemma chi_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : chi N 1 = omega N := by
  have : Fact (1 < N) := ⟨by omega⟩; simp [chi, ZMod.val_one]
lemma chi_add {N : ℕ} [NeZero N] (a b : ZMod N) : chi N (a + b) = chi N a * chi N b := by
  unfold chi; rw [ZMod.val_add, omega_pow_mod, pow_add]
lemma chi_eq_one_iff {N : ℕ} [NeZero N] (a : ZMod N) : chi N a = 1 ↔ a = 0 := by
  unfold chi; rw [omega_pow_eq_one_iff (ZMod.val_lt a), ZMod.val_eq_zero]
lemma star_omega (N : ℕ) : star (omega N) = (omega N)⁻¹ := by
  rw [omega, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [mul_div_assoc, map_ofNat]; ring
lemma star_chi {N : ℕ} [NeZero N] (a : ZMod N) : star (chi N a) = chi N (-a) := by
  have h1 : chi N a * chi N (-a) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero]
  rw [eq_inv_of_mul_eq_one_right h1, chi, star_pow, star_omega, inv_pow]
lemma star_chi_mul_chi {N : ℕ} [NeZero N] (a : ZMod N) : star (chi N a) * chi N a = 1 := by
  rw [star_chi, ← chi_add, neg_add_cancel, chi_zero]

lemma sum_chi_mul {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ k : ZMod N, chi N (k * a) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero, ZMod.card]
  · rw [if_neg ha]
    have hshift : (∑ k : ZMod N, chi N (k * a)) = chi N a * ∑ k : ZMod N, chi N (k * a) := by
      calc (∑ k : ZMod N, chi N (k * a))
          = ∑ k : ZMod N, chi N ((k + 1) * a) :=
            (Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl).symm
        _ = ∑ k : ZMod N, (chi N a * chi N (k * a)) :=
            Finset.sum_congr rfl fun k _ => by rw [add_mul, one_mul, chi_add, mul_comm]
        _ = chi N a * ∑ k : ZMod N, chi N (k * a) := (Finset.mul_sum _ _ _).symm
    have hne : chi N a - 1 ≠ 0 := sub_ne_zero.mpr ((chi_eq_one_iff a).not.mpr ha)
    exact (mul_eq_zero.mp (by linear_combination -hshift : (chi N a - 1) * _ = 0)).resolve_left hne

lemma sum_chi {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ∑ k : ZMod N, chi N k = 0 := by
  have h := sum_chi_mul (N := N) (1 : ZMod N)
  simp only [mul_one, zmod_one_ne_zero hN, ↓reduceIte] at h; exact h

/-- Single-edge basis configuration `basisCfg e` equal to `1` on `e` and `0` elsewhere. -/
def basisCfg {N Lx Ly Lz : ℕ} (e : E Lx Ly Lz) : Cfg3D N Lx Ly Lz := Pi.single e (1 : ZMod N)
/-- `ℤ_N` pairing `dot a b = ∑_e a e * b e`. -/
def dot {N Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (a b : Cfg3D N Lx Ly Lz) : ZMod N := ∑ e : E Lx Ly Lz, a e * b e
/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_A conj(ψ A) * φ A` on `Hilb3D`. -/
def innerProd {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (ψ φ : Hilb3D N Lx Ly Lz) : ℂ := ∑ A : Cfg3D N Lx Ly Lz, star (ψ A) * φ A

/-- Unitary ket-shift operator `|A⟩ ↦ |A + c⟩`, acting as `(ketShift c ψ) A = ψ (A - c)`. -/
def ketShift {N Lx Ly Lz : ℕ} (c : Cfg3D N Lx Ly Lz) : Op3D N Lx Ly Lz where
  toFun ψ A := ψ (A - c); map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma ketShift_apply {N Lx Ly Lz : ℕ} (c : Cfg3D N Lx Ly Lz)
    (ψ : Hilb3D N Lx Ly Lz) (A : Cfg3D N Lx Ly Lz) : ketShift c ψ A = ψ (A - c) := rfl
lemma ketShift_zero {N Lx Ly Lz : ℕ} : ketShift (0 : Cfg3D N Lx Ly Lz) = 1 :=
  op3D_ext fun ψ A => by simp [ketShift]
lemma ketShift_mul {N Lx Ly Lz : ℕ} (c₁ c₂ : Cfg3D N Lx Ly Lz) :
    ketShift c₁ * ketShift c₂ = ketShift (c₁ + c₂) :=
  op3D_ext fun ψ A => by simp [Module.End.mul_apply, ketShift, sub_sub]
lemma ketShift_comm {N Lx Ly Lz : ℕ} (c₁ c₂ : Cfg3D N Lx Ly Lz) :
    ketShift c₁ * ketShift c₂ = ketShift c₂ * ketShift c₁ := by
  rw [ketShift_mul, ketShift_mul, add_comm]
lemma ketShift_pow {N Lx Ly Lz : ℕ} (c : Cfg3D N Lx Ly Lz) (m : ℕ) :
    ketShift c ^ m = ketShift (m • c) := by
  induction m with
  | zero => simp [ketShift_zero]
  | succ m ih => rw [pow_succ, ih, ketShift_mul, succ_nsmul]
lemma ketShift_pow_card {N Lx Ly Lz : ℕ} (c : Cfg3D N Lx Ly Lz) : ketShift c ^ N = 1 := by
  rw [ketShift_pow]
  have h0 : N • c = 0 := funext fun e => by simp [nsmul_eq_mul]
  rw [h0, ketShift_zero]
lemma ketShift_pairwise_comm {N Lx Ly Lz : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Cfg3D N Lx Ly Lz) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => ketShift (f i)) :=
  fun i _ j _ _ => ketShift_comm (f i) (f j)
lemma noncommProd_ketShift {N Lx Ly Lz : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Cfg3D N Lx Ly Lz) :
    S.noncommProd (fun i => ketShift (f i)) (ketShift_pairwise_comm S f) =
      ketShift (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.sum_empty, ketShift_zero]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, Finset.sum_insert ha, ih, ketShift_mul]

section DotLemmas
variable {N Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

lemma dot_comm (a b : Cfg3D N Lx Ly Lz) : dot a b = dot b a :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_zero_left (b : Cfg3D N Lx Ly Lz) : dot 0 b = 0 := by simp [dot]
lemma dot_add_left (a₁ a₂ b : Cfg3D N Lx Ly Lz) : dot (a₁ + a₂) b = dot a₁ b + dot a₂ b := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (a b₁ b₂ : Cfg3D N Lx Ly Lz) : dot a (b₁ + b₂) = dot a b₁ + dot a b₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_sub_right (a b₁ b₂ : Cfg3D N Lx Ly Lz) : dot a (b₁ - b₂) = dot a b₁ - dot a b₂ := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
lemma dot_nsmul_left (m : ℕ) (a b : Cfg3D N Lx Ly Lz) :
    dot (m • a) b = (m : ZMod N) * dot a b := by simp [dot, Finset.mul_sum, mul_assoc]
lemma dot_basisCfg_left (e : E Lx Ly Lz) (b : Cfg3D N Lx Ly Lz) : dot (basisCfg e) b = b e := by
  unfold dot basisCfg
  rw [Finset.sum_eq_single e (fun e' _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]; simp
lemma dot_basisCfg_right (a : Cfg3D N Lx Ly Lz) (e : E Lx Ly Lz) : dot a (basisCfg e) = a e := by
  rw [dot_comm, dot_basisCfg_left]

/-- Unitary link-clock operator `(clockOp c ψ) A = χ_N(c · A) ψ A`. -/
noncomputable def clockOp (c : Cfg3D N Lx Ly Lz) : Op3D N Lx Ly Lz where
  toFun ψ A := chi N (dot c A) * ψ A
  map_add' ψ φ := by funext A; simp [mul_add]
  map_smul' r ψ := by funext A; simp; ring
lemma clockOp_apply (c : Cfg3D N Lx Ly Lz) (ψ : Hilb3D N Lx Ly Lz) (A : Cfg3D N Lx Ly Lz) :
    clockOp c ψ A = chi N (dot c A) * ψ A := rfl

end DotLemmas

/-- Unitary vertex gauge-shift operator `A_v(k)` acting as `|A⟩ ↦ |A + d0(δ_v k)⟩`. -/
def starShift {N Lx Ly Lz : ℕ} (v : V Lx Ly Lz) (k : ZMod N) : Op3D N Lx Ly Lz :=
  ketShift (d0 (Pi.single v k))
lemma starShift_zero {N Lx Ly Lz : ℕ} (v : V Lx Ly Lz) : starShift (N := N) v 0 = 1 := by
  simp [starShift, d0_zero, ketShift_zero]
lemma starShift_mul {N Lx Ly Lz : ℕ} (v : V Lx Ly Lz) (k₁ k₂ : ZMod N) :
    starShift v k₁ * starShift v k₂ = starShift v (k₁ + k₂) := by
  rw [starShift, starShift, ketShift_mul, ← d0_add, ← Pi.single_add]; rfl
lemma starShift_comm {N Lx Ly Lz : ℕ} (u v : V Lx Ly Lz) (k₁ k₂ : ZMod N) :
    starShift u k₁ * starShift v k₂ = starShift v k₂ * starShift u k₁ := ketShift_comm _ _

/-- Plaquette zero-flux projector `(plaqProj p ψ) A = if d1 A p = 0 then ψ A else 0`. -/
def plaqProj (N Lx Ly Lz : ℕ) (p : P Lx Ly Lz) : Op3D N Lx Ly Lz where
  toFun ψ A := if d1 A p = 0 then ψ A else 0
  map_add' ψ φ := by funext A; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r ψ := by
    funext A; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma plaqProj_apply {N Lx Ly Lz : ℕ} (p : P Lx Ly Lz)
    (ψ : Hilb3D N Lx Ly Lz) (A : Cfg3D N Lx Ly Lz) :
    plaqProj N Lx Ly Lz p ψ A = if d1 A p = 0 then ψ A else 0 := rfl
theorem plaqProj_sq {N Lx Ly Lz : ℕ} (p : P Lx Ly Lz) :
    plaqProj N Lx Ly Lz p * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p :=
  op3D_ext fun ψ A => by simp only [Module.End.mul_apply, plaqProj_apply]; split_ifs <;> rfl
theorem plaqProj_comm {N Lx Ly Lz : ℕ} (p q : P Lx Ly Lz) :
    plaqProj N Lx Ly Lz p * plaqProj N Lx Ly Lz q =
      plaqProj N Lx Ly Lz q * plaqProj N Lx Ly Lz p :=
  op3D_ext fun ψ A => by simp only [Module.End.mul_apply, plaqProj_apply]; split_ifs <;> rfl
theorem starShift_plaqProj_comm {N Lx Ly Lz : ℕ} (v : V Lx Ly Lz) (k : ZMod N) (p : P Lx Ly Lz) :
    starShift v k * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p * starShift v k :=
  op3D_ext fun ψ A => by
    simp only [Module.End.mul_apply, starShift, ketShift_apply, plaqProj_apply]
    rw [congrFun (d1_sub_d0 A (Pi.single v k)) p]

/-- For `Lx, Ly, Lz ≥ 2`, `d0 (Pi.single v k)` shifts the 3 outgoing edges at `v` by `-k`,
the 3 incoming edges at `v` by `+k`, and leaves all other edges unchanged. -/
theorem d0_single_vertex_cases {N Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (v : V Lx Ly Lz) (k : ZMod N) (u : V Lx Ly Lz) (μ : Fin 3) :
    d0 (Pi.single v k) (u, μ) = if u = v then -k else if step μ u = v then k else 0 := by
  unfold d0
  by_cases huv : u = v
  · subst huv; simp [Pi.single_eq_of_ne (step_ne_self hLx hLy hLz μ u)]
  · by_cases hs : step μ u = v
    · subst hs; simp [huv]
    · simp [huv, hs]

section Algebra
variable {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]

lemma innerProd_conj_symm (ψ φ : Hilb3D N Lx Ly Lz) :
    star (innerProd ψ φ) = innerProd φ ψ := by
  unfold innerProd; rw [star_sum]; refine Finset.sum_congr rfl fun A _ => by simp [mul_comm]
lemma innerProd_add_left (ψ₁ ψ₂ φ : Hilb3D N Lx Ly Lz) :
    innerProd (ψ₁ + ψ₂) φ = innerProd ψ₁ φ + innerProd ψ₂ φ := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]
lemma innerProd_sub_left (ψ₁ ψ₂ φ : Hilb3D N Lx Ly Lz) :
    innerProd (ψ₁ - ψ₂) φ = innerProd ψ₁ φ - innerProd ψ₂ φ := by
  simp [innerProd, sub_mul, Finset.sum_sub_distrib]
lemma innerProd_neg_left (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (-ψ) φ = -innerProd ψ φ := by simp [innerProd, Finset.sum_neg_distrib]
lemma innerProd_sum_left {ι : Type*} (S : Finset ι) (f : ι → Hilb3D N Lx Ly Lz)
    (φ : Hilb3D N Lx Ly Lz) :
    innerProd (∑ i ∈ S, f i) φ = ∑ i ∈ S, innerProd (f i) φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProd_add_left, ih]
lemma innerProd_add_right (ψ φ₁ φ₂ : Hilb3D N Lx Ly Lz) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]
lemma innerProd_sub_right (ψ φ₁ φ₂ : Hilb3D N Lx Ly Lz) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]
lemma innerProd_neg_right (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd ψ (-φ) = -innerProd ψ φ := by simp [innerProd, Finset.sum_neg_distrib]
lemma innerProd_smul_right (c : ℂ) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd_smul_left (c : ℂ) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (c • ψ) φ = star c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd_zero_right (ψ : Hilb3D N Lx Ly Lz) : innerProd ψ 0 = 0 := by simp [innerProd]
lemma innerProd_sum_right {ι : Type*} (S : Finset ι) (ψ : Hilb3D N Lx Ly Lz)
    (f : ι → Hilb3D N Lx Ly Lz) :
    innerProd ψ (∑ i ∈ S, f i) = ∑ i ∈ S, innerProd ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [innerProd_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProd_add_right, ih]

lemma innerProd_self_re_nonneg (ψ : Hilb3D N Lx Ly Lz) : 0 ≤ (innerProd ψ ψ).re := by
  unfold innerProd; rw [Complex.re_sum]
  refine Finset.sum_nonneg fun A _ => ?_
  have h : (star (ψ A) * ψ A).re = (ψ A).re ^ 2 + (ψ A).im ^ 2 := by simp [Complex.mul_re]; ring
  rw [h]; positivity

lemma innerProd_self_eq_zero_iff (ψ : Hilb3D N Lx Ly Lz) : innerProd ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h; have hre : (innerProd ψ ψ).re = 0 := by rw [h]; rfl
    unfold innerProd at hre; rw [Complex.re_sum] at hre
    have hterm : ∀ A : Cfg3D N Lx Ly Lz, 0 ≤ (star (ψ A) * ψ A).re := fun A => by
      have : (star (ψ A) * ψ A).re = (ψ A).re ^ 2 + (ψ A).im ^ 2 := by simp [Complex.mul_re]; ring
      rw [this]; positivity
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => hterm A)).mp hre
    funext A; have hA := hall A (Finset.mem_univ A)
    have hsq : (ψ A).re ^ 2 + (ψ A).im ^ 2 = 0 := by
      have : (star (ψ A) * ψ A).re = (ψ A).re ^ 2 + (ψ A).im ^ 2 := by simp [Complex.mul_re]; ring
      linarith
    change ψ A = 0; exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  · rintro rfl; simp [innerProd]

lemma innerProd_self_re_pos {ψ : Hilb3D N Lx Ly Lz} (hψ : ψ ≠ 0) :
    0 < (innerProd ψ ψ).re := by
  refine lt_of_le_of_ne (innerProd_self_re_nonneg ψ) fun h0 => hψ ?_
  have him : (innerProd ψ ψ).im = 0 := by
    unfold innerProd; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun A _ => by simp [Complex.mul_im]; ring
  exact (innerProd_self_eq_zero_iff ψ).mp (Complex.ext h0.symm him)

lemma innerProd_ketShift_left (c : Cfg3D N Lx Ly Lz) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (ketShift c ψ) φ = innerProd ψ (ketShift (-c) φ) := by
  unfold innerProd ketShift; simp only [LinearMap.coe_mk, AddHom.coe_mk, sub_neg_eq_add]
  exact Fintype.sum_equiv (Equiv.subRight c) _ _ fun A => by simp

lemma innerProd_ketShift_unitary (c : Cfg3D N Lx Ly Lz) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (ketShift c ψ) (ketShift c φ) = innerProd ψ φ := by
  rw [innerProd_ketShift_left, ← Module.End.mul_apply, ketShift_mul, neg_add_cancel, ketShift_zero]
  rfl

lemma clockOp_zero : clockOp (0 : Cfg3D N Lx Ly Lz) = 1 :=
  op3D_ext fun ψ A => by simp [clockOp, dot_zero_left, chi_zero]
lemma clockOp_mul (c₁ c₂ : Cfg3D N Lx Ly Lz) : clockOp c₁ * clockOp c₂ = clockOp (c₁ + c₂) :=
  op3D_ext fun ψ A => by simp only [Module.End.mul_apply, clockOp_apply, dot_add_left, chi_add]; ring
lemma clockOp_comm (c₁ c₂ : Cfg3D N Lx Ly Lz) : clockOp c₁ * clockOp c₂ = clockOp c₂ * clockOp c₁ := by
  rw [clockOp_mul, clockOp_mul, add_comm]
lemma clockOp_pow (c : Cfg3D N Lx Ly Lz) (m : ℕ) : clockOp c ^ m = clockOp (m • c) := by
  induction m with
  | zero => simp [clockOp_zero]
  | succ m ih => rw [pow_succ, ih, clockOp_mul, succ_nsmul]
lemma clockOp_pow_card (c : Cfg3D N Lx Ly Lz) : clockOp c ^ N = 1 := by
  rw [clockOp_pow]; have h0 : N • c = 0 := funext fun e => by simp [nsmul_eq_mul]
  rw [h0, clockOp_zero]

lemma innerProd_clockOp_unitary (c : Cfg3D N Lx Ly Lz) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (clockOp c ψ) (clockOp c φ) = innerProd ψ φ := by
  unfold innerProd; refine Finset.sum_congr rfl fun A _ => ?_
  simp only [clockOp_apply, star_mul]
  calc star (ψ A) * star (chi N (dot c A)) * (chi N (dot c A) * φ A)
      = (star (chi N (dot c A)) * chi N (dot c A)) * (star (ψ A) * φ A) := by ring
    _ = star (ψ A) * φ A := by rw [star_chi_mul_chi, one_mul]

/-- **Generalized Weyl–Heisenberg Commutation Law:**
`clockOp c * ketShift d = χ_N(c · d) • (ketShift d * clockOp c)`. -/
theorem clockOp_mul_ketShift (c d : Cfg3D N Lx Ly Lz) :
    clockOp c * ketShift d = chi N (dot c d) • (ketShift d * clockOp c) :=
  op3D_ext fun ψ A => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      clockOp_apply, ketShift_apply]
    have hadd : dot c d + dot c (A - d) = dot c A := by rw [← dot_add_right, add_sub_cancel]
    calc chi N (dot c A) * ψ (A - d)
        = chi N (dot c d + dot c (A - d)) * ψ (A - d) := by rw [hadd]
      _ = chi N (dot c d) * (chi N (dot c (A - d)) * ψ (A - d)) := by rw [chi_add]; ring

theorem ketShift_mul_clockOp (c d : Cfg3D N Lx Ly Lz) :
    ketShift d * clockOp c = chi N (-dot c d) • (clockOp c * ketShift d) := by
  rw [clockOp_mul_ketShift, smul_smul, ← chi_add, neg_add_cancel, chi_zero, one_smul]

/-! ### 3. Star Projectors, Global Gauss Law, and Commuting Projector Hamiltonian -/

lemma starShift_unitary (v : V Lx Ly Lz) (k : ZMod N) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (starShift v k ψ) (starShift v k φ) = innerProd ψ φ := innerProd_ketShift_unitary _ _ _

omit [NeZero N] in
/-- **Global Gauss's Law on `T³`:** `∏_{v ∈ V} A_v(k) = 1` for every `k : ZMod N`. -/
theorem prod_starShift (k : ZMod N) :
    Finset.univ.noncommProd (fun v : V Lx Ly Lz => starShift (N := N) v k)
      (ketShift_pairwise_comm Finset.univ fun v => d0 (Pi.single v k)) = 1 := by
  change Finset.univ.noncommProd (fun v => ketShift (d0 (Pi.single v k))) _ = 1
  rw [noncommProd_ketShift]
  have hsum : (∑ v : V Lx Ly Lz, d0 (Pi.single v k)) = 0 := by
    funext ⟨u, μ⟩; simp only [Finset.sum_apply, d0, Finset.sum_sub_distrib, Pi.zero_apply]
    have h1 : ∀ w : V Lx Ly Lz, (∑ v : V Lx Ly Lz, (Pi.single v k) w) = k := fun w => by
      rw [Finset.sum_eq_single w (fun v _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp)]; simp
    rw [h1 (step μ u), h1 u, sub_self]
  rw [hsum, ketShift_zero]

/-- Vertex Gauss-law projector `starProj v = (1 / N) ∑_{k : ZMod N} A_v(k)`. -/
noncomputable def starProj (N Lx Ly Lz : ℕ) [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (v : V Lx Ly Lz) : Op3D N Lx Ly Lz :=
  ((1 : ℂ) / (N : ℂ)) • ∑ k : ZMod N, starShift v k

lemma starProj_apply (v : V Lx Ly Lz) (ψ : Hilb3D N Lx Ly Lz) (A : Cfg3D N Lx Ly Lz) :
    starProj N Lx Ly Lz v ψ A =
      ((1 : ℂ) / (N : ℂ)) * ∑ k : ZMod N, ψ (A - d0 (Pi.single v k)) := by
  simp [starProj, starShift, ketShift]

lemma starShift_mul_starProj (v : V Lx Ly Lz) (k : ZMod N) :
    starShift v k * starProj N Lx Ly Lz v = starProj N Lx Ly Lz v := by
  unfold starProj; rw [mul_smul_comm, Finset.mul_sum]; congr 1
  simp_rw [starShift_mul]; exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl

lemma starProj_mul_starShift (v : V Lx Ly Lz) (k : ZMod N) :
    starProj N Lx Ly Lz v * starShift v k = starProj N Lx Ly Lz v := by
  have hcomm : starProj N Lx Ly Lz v * starShift v k = starShift v k * starProj N Lx Ly Lz v := by
    unfold starProj; rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k' _ => starShift_comm v v k' k
  rw [hcomm, starShift_mul_starProj]

theorem starProj_sq (v : V Lx Ly Lz) :
    starProj N Lx Ly Lz v * starProj N Lx Ly Lz v = starProj N Lx Ly Lz v := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  conv_lhs => arg 1; rw [starProj]
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun k _ => starShift_mul_starProj v k,
    Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul,
    show (1 : ℂ) / (N : ℂ) * (N : ℂ) = 1 by field_simp [hN], one_smul]

theorem starProj_comm (u v : V Lx Ly Lz) :
    starProj N Lx Ly Lz u * starProj N Lx Ly Lz v =
      starProj N Lx Ly Lz v * starProj N Lx Ly Lz u := by
  unfold starProj
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.sum_mul]
  congr 1; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => starShift_comm u v k₂ k₁

theorem innerProd_starProj (v : V Lx Ly Lz) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (starProj N Lx Ly Lz v ψ) φ = innerProd ψ (starProj N Lx Ly Lz v φ) := by
  simp only [starProj, LinearMap.smul_apply, LinearMap.sum_apply, innerProd_smul_left,
    innerProd_smul_right, innerProd_sum_left, innerProd_sum_right]
  have hc : star ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / (N : ℂ) := by simp
  rw [hc]; congr 1
  have hstep : ∀ k : ZMod N, innerProd (starShift v k ψ) φ = innerProd ψ (starShift v (-k) φ) :=
    fun k => by rw [starShift, innerProd_ketShift_left, ← d0_neg, ← Pi.single_neg]; rfl
  exact (Finset.sum_congr rfl fun k _ => hstep k).trans
    (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun _ => rfl)

theorem innerProd_plaqProj (p : P Lx Ly Lz) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (plaqProj N Lx Ly Lz p ψ) φ = innerProd ψ (plaqProj N Lx Ly Lz p φ) := by
  unfold innerProd; refine Finset.sum_congr rfl fun A _ => ?_
  simp only [plaqProj_apply]; split_ifs <;> simp

/-- **Exact Star–Plaquette Commutativity:** `[starProj v, plaqProj p] = 0` for all `v, p`. -/
theorem starProj_plaqProj_comm (v : V Lx Ly Lz) (p : P Lx Ly Lz) :
    starProj N Lx Ly Lz v * plaqProj N Lx Ly Lz p =
      plaqProj N Lx Ly Lz p * starProj N Lx Ly Lz v := by
  unfold starProj; rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ => starShift_plaqProj_comm v k p

/-- The 3+1D `ℤ_N` lattice gauge theory / 3D Toric Code projector Hamiltonian
`H_3D_ZN = -∑_v starProj v - ∑_p plaqProj p`. -/
noncomputable def H_3D_ZN (N Lx Ly Lz : ℕ) [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    Op3D N Lx Ly Lz :=
  -(∑ v : V Lx Ly Lz, starProj N Lx Ly Lz v) - (∑ p : P Lx Ly Lz, plaqProj N Lx Ly Lz p)

/-- Ground-state energy `E₀ = -(|V| + |P|) = -4 Lx Ly Lz`. -/
def groundEnergy3DZN (Lx Ly Lz : ℕ) : ℝ := -(4 * (Lx : ℝ) * Ly * Lz)

/-- Ground-state subspace `{ψ | (∀ v, starProj v ψ = ψ) ∧ (∀ p, plaqProj p ψ = ψ)}`. -/
def groundSpace3DZN (N Lx Ly Lz : ℕ) [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    Submodule ℂ (Hilb3D N Lx Ly Lz) where
  carrier := {ψ | (∀ v, starProj N Lx Ly Lz v ψ = ψ) ∧ (∀ p, plaqProj N Lx Ly Lz p ψ = ψ)}
  add_mem' hψ hφ := ⟨fun v => by rw [map_add, hψ.1 v, hφ.1 v],
    fun p => by rw [map_add, hψ.2 p, hφ.2 p]⟩
  zero_mem' := ⟨fun _ => map_zero _, fun _ => map_zero _⟩
  smul_mem' _ _ hψ := ⟨fun v => by rw [map_smul, hψ.1 v], fun p => by rw [map_smul, hψ.2 p]⟩

omit [NeZero N] in
lemma card_V_eq : Fintype.card (V Lx Ly Lz) = Lx * Ly * Lz := by simp [V, ZMod.card]; ring
omit [NeZero N] in
lemma card_P_eq : Fintype.card (P Lx Ly Lz) = 3 * (Lx * Ly * Lz) := by simp [P, V, ZMod.card]; ring

lemma comm_H_3D_ZN (T : Op3D N Lx Ly Lz)
    (hA : ∀ v, T * starProj N Lx Ly Lz v = starProj N Lx Ly Lz v * T)
    (hB : ∀ p, T * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p * T) :
    T * H_3D_ZN N Lx Ly Lz = H_3D_ZN N Lx Ly Lz * T := by
  have hS : T * ∑ v : V Lx Ly Lz, starProj N Lx Ly Lz v =
      (∑ v : V Lx Ly Lz, starProj N Lx Ly Lz v) * T := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => hA v
  have hP : T * ∑ p : P Lx Ly Lz, plaqProj N Lx Ly Lz p =
      (∑ p : P Lx Ly Lz, plaqProj N Lx Ly Lz p) * T := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => hB p
  refine op3D_ext fun ψ A => ?_
  have h1 := congrFun (LinearMap.congr_fun hS ψ) A
  have h2 := congrFun (LinearMap.congr_fun hP ψ) A
  simp only [H_3D_ZN, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    map_sub, map_neg, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢
  rw [h1, h2]

theorem H_3D_ZN_groundSpace {ψ : Hilb3D N Lx Ly Lz} (hψ : ψ ∈ groundSpace3DZN N Lx Ly Lz) :
    H_3D_ZN N Lx Ly Lz ψ = (groundEnergy3DZN Lx Ly Lz : ℂ) • ψ := by
  simp only [H_3D_ZN, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    hψ.1, hψ.2, Finset.sum_const, Finset.card_univ, card_V_eq, card_P_eq, groundEnergy3DZN]
  ext A; simp; ring

theorem innerProd_H_3D_ZN (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (H_3D_ZN N Lx Ly Lz ψ) φ = innerProd ψ (H_3D_ZN N Lx Ly Lz φ) := by
  simp only [H_3D_ZN, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    innerProd_sub_left, innerProd_neg_left, innerProd_sum_left,
    innerProd_sub_right, innerProd_neg_right, innerProd_sum_right]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun v _ => innerProd_starProj v ψ φ
  · exact Finset.sum_congr rfl fun p _ => innerProd_plaqProj p ψ φ

end Algebra

end EverythingIsALie.Gauge.ToricCode3DZN
