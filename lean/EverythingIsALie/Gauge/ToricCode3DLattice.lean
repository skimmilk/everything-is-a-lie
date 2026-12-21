/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# 3D Periodic Cubic Torus Lattice, Pauli Algebra, Stabilizers, and Discrete Bianchi Identities

Constructs the periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`Lx, Ly, Lz ≥ 2`), the edge Hilbert space
`Hilb Lx Ly Lz := (E Lx Ly Lz → ZMod 2) → ℂ`, multi-edge Pauli operators `flipOp` / `phaseOp`,
discrete coboundary `d0` and magnetic flux `flux`, star operators `A_v = ∏_{e ∈ star v} X_e`,
plaquette operators `B_p = ∏_{e ∈ ∂p} Z_e`, exact stabilizer commutativity, global Gauss
constraint `∏_v A_v = 1`, local 3-cube Bianchi identity `∏_{p ∈ ∂c} B_p = 1`, global 2-slice
constraints `∏_{p ∈ slice} B_p = 1`, and the 3D Toric Code Hamiltonian `H_3D`.
-/

namespace EverythingIsALie.Gauge.ToricCode3D

/-! ### 1. 3D Torus Lattice, Finite Hilbert Space, and Pauli Operator Algebra -/

/-- Vertices of the periodic cubic 3-torus `T³(Lx, Ly, Lz)`. -/
abbrev V (Lx Ly Lz : ℕ) := ZMod Lx × ZMod Ly × ZMod Lz
/-- Oriented edges `E = V × Fin 3` (`0 = x`, `1 = y`, `2 = z`). -/
abbrev E (Lx Ly Lz : ℕ) := V Lx Ly Lz × Fin 3
/-- Plaquettes `P = V × Fin 3` by normal direction (`0 = yz`, `1 = xz`, `2 = xy`). -/
abbrev P (Lx Ly Lz : ℕ) := V Lx Ly Lz × Fin 3
/-- `ℤ₂` gauge-field configurations on edges of `T³(Lx, Ly, Lz)`. -/
abbrev Config (Lx Ly Lz : ℕ) := E Lx Ly Lz → ZMod 2
/-- Quantum Hilbert space `(ℂ²)^⊗|E|` realized as functions `Config → ℂ`. -/
abbrev Hilb (Lx Ly Lz : ℕ) := Config Lx Ly Lz → ℂ
/-- Linear operators on `Hilb Lx Ly Lz`. -/
abbrev Op (Lx Ly Lz : ℕ) := Module.End ℂ (Hilb Lx Ly Lz)

/-- Parity sign `(-1)^b ∈ {1, -1} ⊂ ℂ` for `b : ZMod 2`. -/
def signZ2 (b : ZMod 2) : ℂ := if b = 0 then 1 else -1
/-- Single-edge bit-flip vector with `1` on edge `e` and `0` elsewhere. -/
def basisFlip {Lx Ly Lz : ℕ} (e : E Lx Ly Lz) : Config Lx Ly Lz := Pi.single e (1 : ZMod 2)
/-- `ℤ₂` dot product `a · b = ∑_e a_e b_e`. -/
def dot {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (a b : Config Lx Ly Lz) : ZMod 2 := ∑ e : E Lx Ly Lz, a e * b e
/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_s star (ψ s) * φ s`. -/
def innerProd {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (ψ φ : Hilb Lx Ly Lz) : ℂ := ∑ s : Config Lx Ly Lz, star (ψ s) * φ s

lemma op_ext {Lx Ly Lz : ℕ} {A B : Op Lx Ly Lz}
    (h : ∀ (ψ : Hilb Lx Ly Lz) (s : Config Lx Ly Lz), A ψ s = B ψ s) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
lemma zmod2_two : (2 : ZMod 2) = 0 := rfl
lemma zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all
lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
lemma signZ2_zero : signZ2 0 = 1 := rfl
lemma signZ2_one : signZ2 1 = -1 := by simp [signZ2]
lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [signZ2, zmod2_add_self]
lemma signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
lemma star_signZ2 (a : ZMod 2) : star (signZ2 a) = signZ2 a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
lemma config_add_self {Lx Ly Lz : ℕ} (s : Config Lx Ly Lz) : s + s = 0 :=
  funext fun e => zmod2_add_self (s e)
lemma config_add_cancel_right {Lx Ly Lz : ℕ} (a b : Config Lx Ly Lz) : a + b + b = a := by
  rw [add_assoc, config_add_self, add_zero]
lemma zmod_one_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
lemma zmod_add_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := fun h =>
  zmod_one_ne_zero hL (by simpa using congrArg (· - x) h)
lemma zmod_sub_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x : ZMod L) : x - 1 ≠ x := fun h =>
  zmod_one_ne_zero hL (by
    have h' : (-1 : ZMod L) = 0 := by simpa using congrArg (· - x) h
    simpa using congrArg (-·) h')
lemma zmod_const_of_step {L : ℕ} [NeZero L] {α : Type*} (f : ZMod L → α)
    (hstep : ∀ t : ZMod L, f (t + 1) = f t) (t : ZMod L) : f t = f 0 := by
  have hnat : ∀ n : ℕ, f (n : ZMod L) = f 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  simpa [ZMod.natCast_zmod_val] using hnat t.val
lemma sum_zmod_cancel {L : ℕ} [NeZero L] (g : ZMod L → ZMod 2) :
    (∑ t : ZMod L, g t) + ∑ t : ZMod L, g (t + 1) = 0 := by
  have h : (∑ t : ZMod L, g (t + 1)) = ∑ t : ZMod L, g t :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => rfl
  rw [h, zmod2_add_self]

lemma sum_basisFlip_apply {Lx Ly Lz : ℕ} (S : Finset (E Lx Ly Lz)) (e : E Lx Ly Lz) :
    (∑ e' ∈ S, basisFlip e') e = if e ∈ S then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases he : e ∈ S
  · rw [if_pos he, Finset.sum_eq_single e
      (fun e' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (fun h => absurd he h)]
    simp [basisFlip]
  · rw [if_neg he, Finset.sum_eq_zero]
    intro e' he'; exact Pi.single_eq_of_ne (fun h => he (by subst h; exact he')) _

/-- Multi-edge Pauli-`X` operator `∏_{e ∈ supp c} X_e`: `(flipOp c ψ)(s) = ψ(s + c)`. -/
def flipOp {Lx Ly Lz : ℕ} (c : Config Lx Ly Lz) : Op Lx Ly Lz where
  toFun ψ s := ψ (s + c); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Local Pauli `X_e` on edge `e`. -/
def pauliX {Lx Ly Lz : ℕ} (e : E Lx Ly Lz) : Op Lx Ly Lz := flipOp (basisFlip e)

lemma pauliX_apply {Lx Ly Lz : ℕ} (e : E Lx Ly Lz) (ψ : Hilb Lx Ly Lz) (s : Config Lx Ly Lz) :
    pauliX e ψ s = ψ (s + basisFlip e) := rfl
lemma flipOp_zero {Lx Ly Lz : ℕ} : flipOp (0 : Config Lx Ly Lz) = 1 :=
  op_ext fun ψ s => by simp [flipOp]
lemma flipOp_mul {Lx Ly Lz : ℕ} (c₁ c₂ : Config Lx Ly Lz) :
    flipOp c₁ * flipOp c₂ = flipOp (c₁ + c₂) :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, flipOp, add_assoc]
lemma flipOp_sq {Lx Ly Lz : ℕ} (c : Config Lx Ly Lz) : flipOp c * flipOp c = 1 := by
  rw [flipOp_mul, config_add_self, flipOp_zero]
lemma flipOp_comm {Lx Ly Lz : ℕ} (c₁ c₂ : Config Lx Ly Lz) :
    flipOp c₁ * flipOp c₂ = flipOp c₂ * flipOp c₁ := by
  rw [flipOp_mul, flipOp_mul, add_comm]
lemma flipOp_pairwise_comm {Lx Ly Lz : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Config Lx Ly Lz) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => flipOp (f i)) :=
  fun i _ j _ _ => flipOp_comm (f i) (f j)
lemma noncommProd_flipOp {Lx Ly Lz : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Config Lx Ly Lz) :
    S.noncommProd (fun i => flipOp (f i)) (flipOp_pairwise_comm S f) =
      flipOp (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.sum_empty, flipOp_zero]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, Finset.sum_insert ha, ih, flipOp_mul]

section DotAndPhase
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

lemma dot_comm (a b : Config Lx Ly Lz) : dot a b = dot b a :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_zero_left (b : Config Lx Ly Lz) : dot 0 b = 0 := by simp [dot]
lemma dot_add_left (a₁ a₂ b : Config Lx Ly Lz) : dot (a₁ + a₂) b = dot a₁ b + dot a₂ b := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (a b₁ b₂ : Config Lx Ly Lz) : dot a (b₁ + b₂) = dot a b₁ + dot a b₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_sum_left {ι : Type*} (S : Finset ι) (f : ι → Config Lx Ly Lz) (b : Config Lx Ly Lz) :
    dot (∑ i ∈ S, f i) b = ∑ i ∈ S, dot (f i) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih]
lemma dot_basisFlip_left (e : E Lx Ly Lz) (b : Config Lx Ly Lz) : dot (basisFlip e) b = b e := by
  unfold dot basisFlip
  rw [Finset.sum_eq_single e (fun e' _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]
  simp
lemma dot_basisFlip_right (a : Config Lx Ly Lz) (e : E Lx Ly Lz) : dot a (basisFlip e) = a e := by
  rw [dot_comm, dot_basisFlip_left]

/-- Multi-edge Pauli-`Z` operator `∏_{e ∈ supp c} Z_e`: `(phaseOp c ψ)(s) = (-1)^{c · s} ψ(s)`. -/
def phaseOp (c : Config Lx Ly Lz) : Op Lx Ly Lz where
  toFun ψ s := signZ2 (dot c s) * ψ s
  map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' r ψ := by funext s; simp; ring

/-- Local Pauli `Z_e` on edge `e`. -/
def pauliZ (e : E Lx Ly Lz) : Op Lx Ly Lz := phaseOp (basisFlip e)

lemma pauliZ_apply (e : E Lx Ly Lz) (ψ : Hilb Lx Ly Lz) (s : Config Lx Ly Lz) :
    pauliZ e ψ s = signZ2 (s e) * ψ s := by simp [pauliZ, phaseOp, dot_basisFlip_left]
lemma phaseOp_zero : phaseOp (0 : Config Lx Ly Lz) = 1 :=
  op_ext fun ψ s => by simp [phaseOp, dot_zero_left, signZ2_zero]
lemma phaseOp_mul (c₁ c₂ : Config Lx Ly Lz) : phaseOp c₁ * phaseOp c₂ = phaseOp (c₁ + c₂) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, phaseOp, LinearMap.coe_mk, AddHom.coe_mk, dot_add_left,
      signZ2_add]; ring
lemma phaseOp_sq (c : Config Lx Ly Lz) : phaseOp c * phaseOp c = 1 := by
  rw [phaseOp_mul, config_add_self, phaseOp_zero]
lemma phaseOp_comm (c₁ c₂ : Config Lx Ly Lz) :
    phaseOp c₁ * phaseOp c₂ = phaseOp c₂ * phaseOp c₁ := by
  rw [phaseOp_mul, phaseOp_mul, add_comm]

lemma flipOp_mul_phaseOp (c d : Config Lx Ly Lz) :
    flipOp c * phaseOp d = signZ2 (dot c d) • (phaseOp d * flipOp c) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      flipOp, phaseOp, LinearMap.coe_mk, AddHom.coe_mk, dot_add_right, signZ2_add, dot_comm c d]
    ring
lemma flipOp_phaseOp_comm {c d : Config Lx Ly Lz} (h : dot c d = 0) :
    flipOp c * phaseOp d = phaseOp d * flipOp c := by
  rw [flipOp_mul_phaseOp, h, signZ2_zero, one_smul]
lemma flipOp_phaseOp_anticomm {c d : Config Lx Ly Lz} (h : dot c d = 1) :
    flipOp c * phaseOp d = -(phaseOp d * flipOp c) :=
  op_ext fun ψ s => by rw [flipOp_mul_phaseOp, h, signZ2_one]; simp
lemma phaseOp_flipOp_anticomm {c d : Config Lx Ly Lz} (h : dot c d = 1) :
    phaseOp d * flipOp c = -(flipOp c * phaseOp d) := by
  rw [flipOp_phaseOp_anticomm h, neg_neg]

lemma phaseOp_pairwise_comm {ι : Type*} (S : Finset ι) (f : ι → Config Lx Ly Lz) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => phaseOp (f i)) :=
  fun i _ j _ _ => phaseOp_comm (f i) (f j)
lemma noncommProd_phaseOp {ι : Type*} (S : Finset ι) (f : ι → Config Lx Ly Lz) :
    S.noncommProd (fun i => phaseOp (f i)) (phaseOp_pairwise_comm S f) =
      phaseOp (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.sum_empty, phaseOp_zero]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, Finset.sum_insert ha, ih, phaseOp_mul]

lemma innerProd_flipOp_left (c : Config Lx Ly Lz) (ψ φ : Hilb Lx Ly Lz) :
    innerProd (flipOp c ψ) φ = innerProd ψ (flipOp c φ) := by
  unfold innerProd flipOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ s : Config Lx Ly Lz, star (ψ (s + c)) * φ s
      = ∑ s : Config Lx Ly Lz, star (ψ (s + c + c)) * φ (s + c) :=
          (Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl).symm
    _ = ∑ s : Config Lx Ly Lz, star (ψ s) * φ (s + c) := by simp [config_add_cancel_right]
lemma innerProd_phaseOp_left (c : Config Lx Ly Lz) (ψ φ : Hilb Lx Ly Lz) :
    innerProd (phaseOp c ψ) φ = innerProd ψ (phaseOp c φ) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [phaseOp, LinearMap.coe_mk, AddHom.coe_mk, star_mul', star_signZ2]; ring
lemma innerProd_neg_right (ψ φ : Hilb Lx Ly Lz) : innerProd ψ (-φ) = -innerProd ψ φ := by
  simp [innerProd, Finset.sum_neg_distrib]

end DotAndPhase

/-! ### 2. Cubical Cochains, Stabilizers `A_v`, `B_p`, Bianchi Identities, and Hamiltonian -/

/-- Forward lattice step by `+1` in direction `d ∈ {0, 1, 2}`. -/
def step {Lx Ly Lz : ℕ} : Fin 3 → V Lx Ly Lz → V Lx Ly Lz
  | 0, (x, y, z) => (x + 1, y, z)
  | 1, (x, y, z) => (x, y + 1, z)
  | 2, (x, y, z) => (x, y, z + 1)

/-- Backward lattice step by `-1` in direction `d ∈ {0, 1, 2}`. -/
def stepBack {Lx Ly Lz : ℕ} : Fin 3 → V Lx Ly Lz → V Lx Ly Lz
  | 0, (x, y, z) => (x - 1, y, z)
  | 1, (x, y, z) => (x, y - 1, z)
  | 2, (x, y, z) => (x, y, z - 1)

/-- Ordered pair of tangent directions `(d₁, d₂)` for a plaquette with normal `d`. -/
def plaqDirs : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

lemma step_stepBack {Lx Ly Lz : ℕ} (d : Fin 3) (v : V Lx Ly Lz) :
    step d (stepBack d v) = v := by
  rcases v with ⟨x, y, z⟩; fin_cases d <;> simp [step, stepBack]
lemma stepBack_step {Lx Ly Lz : ℕ} (d : Fin 3) (v : V Lx Ly Lz) :
    stepBack d (step d v) = v := by
  rcases v with ⟨x, y, z⟩; fin_cases d <;> simp [step, stepBack]
lemma step_eq_iff {Lx Ly Lz : ℕ} (d : Fin 3) (u v : V Lx Ly Lz) :
    step d u = v ↔ u = stepBack d v :=
  ⟨fun h => by rw [← h, stepBack_step], fun h => by rw [h, step_stepBack]⟩
lemma step_comm {Lx Ly Lz : ℕ} (d₁ d₂ : Fin 3) (v : V Lx Ly Lz) :
    step d₁ (step d₂ v) = step d₂ (step d₁ v) := by
  rcases v with ⟨x, y, z⟩; fin_cases d₁ <;> fin_cases d₂ <;> simp [step]
lemma step_ne_self {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (d : Fin 3) (v : V Lx Ly Lz) :
    step d v ≠ v := by
  rcases v with ⟨x, y, z⟩; fin_cases d <;> simp [step,
    zmod_add_one_ne_self hLx, zmod_add_one_ne_self hLy, zmod_add_one_ne_self hLz]
lemma stepBack_ne_self {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (d : Fin 3) (v : V Lx Ly Lz) :
    stepBack d v ≠ v := by
  rcases v with ⟨x, y, z⟩; fin_cases d <;> simp [stepBack,
    zmod_sub_one_ne_self hLx, zmod_sub_one_ne_self hLy, zmod_sub_one_ne_self hLz]

/-- Discrete coboundary (gauge transformation) `(d₀ f)(v, d) = f(v) + f(v + e_d)`. -/
def d0 {Lx Ly Lz : ℕ} (f : V Lx Ly Lz → ZMod 2) : Config Lx Ly Lz :=
  fun ⟨v, d⟩ => f v + f (step d v)

/-- Discrete curl (magnetic flux) through plaquette `p = (v, d)`. -/
def flux {Lx Ly Lz : ℕ} (s : Config Lx Ly Lz) : P Lx Ly Lz → ZMod 2
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    s (v, d₁) + s (step d₁ v, d₂) + s (step d₂ v, d₁) + s (v, d₂)

lemma d0_add {Lx Ly Lz : ℕ} (f g : V Lx Ly Lz → ZMod 2) : d0 (f + g) = d0 f + d0 g :=
  funext fun ⟨v, d⟩ => by simp only [d0, Pi.add_apply]; ring
lemma flux_add {Lx Ly Lz : ℕ} (s t : Config Lx Ly Lz) (p : P Lx Ly Lz) :
    flux (s + t) p = flux s p + flux t p := by
  rcases p with ⟨v, d⟩; simp only [flux, Pi.add_apply]; ring
lemma flux_d0 {Lx Ly Lz : ℕ} (f : V Lx Ly Lz → ZMod 2) (p : P Lx Ly Lz) :
    flux (d0 f) p = 0 := by
  rcases p with ⟨v, d⟩; simp only [flux, d0]
  rw [step_comm (plaqDirs d).1 (plaqDirs d).2 v]
  calc (f v + f (step (plaqDirs d).1 v)) +
        (f (step (plaqDirs d).1 v) + f (step (plaqDirs d).2 (step (plaqDirs d).1 v))) +
        (f (step (plaqDirs d).2 v) + f (step (plaqDirs d).2 (step (plaqDirs d).1 v))) +
        (f v + f (step (plaqDirs d).2 v))
      = 2 * (f v + f (step (plaqDirs d).1 v) + f (step (plaqDirs d).2 v) +
          f (step (plaqDirs d).2 (step (plaqDirs d).1 v))) := by ring
    _ = 0 := by simp [zmod2_two]

/-- The 6 edges incident to vertex `v`: `(v, d)` and `(v - e_d, d)` for `d ∈ {0, 1, 2}`. -/
def starEdges {Lx Ly Lz : ℕ} (v : V Lx Ly Lz) : Finset (E Lx Ly Lz) :=
  Finset.univ.biUnion fun d : Fin 3 => {(v, d), (stepBack d v, d)}
/-- Star indicator vector `starVec v = d₀ (δ_v)`. -/
def starVec {Lx Ly Lz : ℕ} (v : V Lx Ly Lz) : Config Lx Ly Lz := d0 (Pi.single v (1 : ZMod 2))
/-- Star (Gauss-law) operator `A_v = ∏_{e ∈ star v} X_e`. -/
def starOp {Lx Ly Lz : ℕ} (v : V Lx Ly Lz) : Op Lx Ly Lz := flipOp (starVec v)

/-- The 4 boundary edges of plaquette `p = (v, d)`. -/
def plaqEdges {Lx Ly Lz : ℕ} : P Lx Ly Lz → Finset (E Lx Ly Lz)
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    {(v, d₁), (step d₁ v, d₂), (step d₂ v, d₁), (v, d₂)}
/-- Plaquette boundary vector `plaqVec p = ∑_{e ∈ ∂p} e`. -/
def plaqVec {Lx Ly Lz : ℕ} : P Lx Ly Lz → Config Lx Ly Lz
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    basisFlip (v, d₁) + basisFlip (step d₁ v, d₂) +
      basisFlip (step d₂ v, d₁) + basisFlip (v, d₂)

/-- The 6 boundary faces of the 3-cube at base vertex `c`. -/
def cubeFaces {Lx Ly Lz : ℕ} (c : V Lx Ly Lz) : Finset (P Lx Ly Lz) :=
  Finset.univ.biUnion fun d : Fin 3 => {(c, d), (step d c, d)}

section Stabilizers
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Plaquette (zero-flux) operator `B_p = ∏_{e ∈ ∂p} Z_e`. -/
def plaqOp (p : P Lx Ly Lz) : Op Lx Ly Lz := phaseOp (plaqVec p)

/-- Global `yz`-, `xz`-, and `xy`-plaquette slices at fixed coordinate. -/
def sliceYZ (x₀ : ZMod Lx) : Finset (P Lx Ly Lz) :=
  Finset.univ.image fun yz : ZMod Ly × ZMod Lz => ((x₀, yz.1, yz.2), (0 : Fin 3))
def sliceXZ (y₀ : ZMod Ly) : Finset (P Lx Ly Lz) :=
  Finset.univ.image fun xz : ZMod Lx × ZMod Lz => ((xz.1, y₀, xz.2), (1 : Fin 3))
def sliceXY (z₀ : ZMod Lz) : Finset (P Lx Ly Lz) :=
  Finset.univ.image fun xy : ZMod Lx × ZMod Ly => ((xy.1, xy.2, z₀), (2 : Fin 3))

lemma dot_plaqVec_right (s : Config Lx Ly Lz) (p : P Lx Ly Lz) :
    dot s (plaqVec p) = flux s p := by
  rcases p with ⟨v, d⟩; simp only [plaqVec, flux, dot_add_right, dot_basisFlip_right]
lemma dot_plaqVec_left (p : P Lx Ly Lz) (s : Config Lx Ly Lz) :
    dot (plaqVec p) s = flux s p := by rw [dot_comm, dot_plaqVec_right]
lemma plaqOp_apply (p : P Lx Ly Lz) (ψ : Hilb Lx Ly Lz) (s : Config Lx Ly Lz) :
    plaqOp p ψ s = signZ2 (flux s p) * ψ s := by simp [plaqOp, phaseOp, dot_plaqVec_left]

theorem starEdges_card (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (v : V Lx Ly Lz) :
    (starEdges v).card = 6 := by
  unfold starEdges; rw [Finset.card_biUnion]
  · have hpair : ∀ d : Fin 3, ({(v, d), (stepBack d v, d)} : Finset (E Lx Ly Lz)).card = 2 :=
      fun d => Finset.card_pair fun h =>
        stepBack_ne_self hLx hLy hLz d v (congrArg Prod.fst h).symm
    simp [hpair]
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e he₁ he₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;> exact hne (congrArg Prod.snd h)

theorem starOp_eq_prod_pauliX (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (v : V Lx Ly Lz) :
    starOp v = (starEdges v).noncommProd pauliX (flipOp_pairwise_comm (starEdges v) basisFlip) := by
  change flipOp (starVec v) = (starEdges v).noncommProd (fun e => flipOp (basisFlip e)) _
  rw [noncommProd_flipOp]; congr 1; funext ⟨u, d⟩
  rw [sum_basisFlip_apply]; unfold starVec d0
  have hmem : (u, d) ∈ starEdges v ↔ u = v ∨ step d u = v := by
    simp only [starEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, step_eq_iff]
    exact ⟨by rintro ⟨d', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp,
      by rintro (rfl | rfl); exact ⟨d, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨d, Or.inr ⟨rfl, rfl⟩⟩⟩
  by_cases huv : u = v
  · subst huv; have hne : step d u ≠ u := step_ne_self hLx hLy hLz d u
    simp [hmem, Pi.single_eq_of_ne hne]
  · by_cases hs : step d u = v
    · subst hs; simp [hmem, Pi.single_eq_of_ne huv]
    · simp [hmem, huv, hs]

theorem plaqEdges_card (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (p : P Lx Ly Lz) :
    (plaqEdges p).card = 4 := by
  rcases p with ⟨v, d⟩
  have hne : (plaqDirs d).1 ≠ (plaqDirs d).2 := by fin_cases d <;> decide
  have hs1 := step_ne_self hLx hLy hLz (plaqDirs d).1 v
  have hs2 := step_ne_self hLx hLy hLz (plaqDirs d).2 v
  unfold plaqEdges
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne]
  · simp [hs1, hne.symm]
  · simp [hne, Ne.symm hs2]

theorem plaqOp_eq_prod_pauliZ (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (p : P Lx Ly Lz) :
    plaqOp p = (plaqEdges p).noncommProd pauliZ (phaseOp_pairwise_comm (plaqEdges p) basisFlip) := by
  change phaseOp (plaqVec p) = (plaqEdges p).noncommProd (fun e => phaseOp (basisFlip e)) _
  rw [noncommProd_phaseOp]; congr 1
  rcases p with ⟨v, d⟩
  have hne : (plaqDirs d).1 ≠ (plaqDirs d).2 := by fin_cases d <;> decide
  have hs1 := step_ne_self hLx hLy hLz (plaqDirs d).1 v
  have hs2 := step_ne_self hLx hLy hLz (plaqDirs d).2 v
  unfold plaqEdges plaqVec
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [hne]
  · simp [hs1, hne.symm]
  · simp [hne, Ne.symm hs2]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem starOp_sq (v : V Lx Ly Lz) : starOp v * starOp v = 1 := flipOp_sq _
theorem plaqOp_sq (p : P Lx Ly Lz) : plaqOp p * plaqOp p = 1 := phaseOp_sq _
omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem starOp_comm (v v' : V Lx Ly Lz) : starOp v * starOp v' = starOp v' * starOp v :=
  flipOp_comm _ _
theorem plaqOp_comm (p p' : P Lx Ly Lz) : plaqOp p * plaqOp p' = plaqOp p' * plaqOp p :=
  phaseOp_comm _ _
theorem starOp_plaqOp_comm (v : V Lx Ly Lz) (p : P Lx Ly Lz) :
    starOp v * plaqOp p = plaqOp p * starOp v :=
  flipOp_phaseOp_comm (by rw [dot_plaqVec_right]; exact flux_d0 _ p)

theorem prod_starOp :
    Finset.univ.noncommProd (starOp (Lx := Lx) (Ly := Ly) (Lz := Lz))
      (flipOp_pairwise_comm Finset.univ starVec) = 1 := by
  change Finset.univ.noncommProd (fun v => flipOp (starVec v)) _ = 1
  rw [noncommProd_flipOp]; convert flipOp_zero (Lx := Lx) (Ly := Ly) (Lz := Lz)
  funext ⟨u, d⟩
  simp only [Finset.sum_apply, starVec, d0, Finset.sum_add_distrib, Pi.zero_apply]
  have h1 : ∀ w : V Lx Ly Lz, (∑ v : V Lx Ly Lz, (Pi.single v (1 : ZMod 2)) w) = 1 := fun w => by
    rw [Finset.sum_eq_single w (fun v _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp)]
    simp
  rw [h1 u, h1 (step d u), zmod2_add_self]

theorem cubeFaces_card (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (c : V Lx Ly Lz) :
    (cubeFaces c).card = 6 := by
  unfold cubeFaces; rw [Finset.card_biUnion]
  · have hpair : ∀ d : Fin 3, ({(c, d), (step d c, d)} : Finset (P Lx Ly Lz)).card = 2 :=
      fun d => Finset.card_pair fun h =>
        step_ne_self hLx hLy hLz d c (congrArg Prod.fst h).symm
    simp [hpair]
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;> exact hne (congrArg Prod.snd h)

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma mem_cubeFaces_base (c : V Lx Ly Lz) (d : Fin 3) : (c, d) ∈ cubeFaces c := by
  simp [cubeFaces]

private lemma prod_plaqOp_eq_one_of_flux_sum {S : Finset (P Lx Ly Lz)}
    (hflux : ∀ s : Config Lx Ly Lz, ∑ p ∈ S, flux s p = 0) :
    S.noncommProd plaqOp (phaseOp_pairwise_comm S plaqVec) = 1 := by
  change S.noncommProd (fun p => phaseOp (plaqVec p)) _ = 1
  rw [noncommProd_phaseOp]; convert phaseOp_zero (Lx := Lx) (Ly := Ly) (Lz := Lz)
  funext e
  have he := hflux (basisFlip e)
  simp_rw [← dot_plaqVec_left, ← dot_sum_left, dot_basisFlip_right] at he
  exact he

/-- **Discrete Bianchi Identity (`∇ · B = 0`) on every 3-cube `c`:** `∏_{p ∈ ∂c} B_p = 1`. -/
theorem prod_plaqOp_cube (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (c : V Lx Ly Lz) :
    (cubeFaces c).noncommProd plaqOp (phaseOp_pairwise_comm (cubeFaces c) plaqVec) = 1 := by
  refine prod_plaqOp_eq_one_of_flux_sum fun s => ?_
  unfold cubeFaces; rw [Finset.sum_biUnion]
  · have hpair : ∀ d : Fin 3,
        ∑ p ∈ ({(c, d), (step d c, d)} : Finset (P Lx Ly Lz)), flux s p =
          flux s (c, d) + flux s (step d c, d) := fun d =>
      Finset.sum_pair fun h => step_ne_self hLx hLy hLz d c (congrArg Prod.fst h).symm
    simp_rw [hpair, Fin.sum_univ_three]
    rcases c with ⟨x, y, z⟩; simp only [flux, plaqDirs, step]
    calc (s ((x, y, z), 1) + s ((x, y + 1, z), 2) + s ((x, y, z + 1), 1) + s ((x, y, z), 2) +
          (s ((x + 1, y, z), 1) + s ((x + 1, y + 1, z), 2) +
            s ((x + 1, y, z + 1), 1) + s ((x + 1, y, z), 2))) +
        (s ((x, y, z), 0) + s ((x + 1, y, z), 2) + s ((x, y, z + 1), 0) + s ((x, y, z), 2) +
          (s ((x, y + 1, z), 0) + s ((x + 1, y + 1, z), 2) +
            s ((x, y + 1, z + 1), 0) + s ((x, y + 1, z), 2))) +
        (s ((x, y, z), 0) + s ((x + 1, y, z), 1) + s ((x, y + 1, z), 0) + s ((x, y, z), 1) +
          (s ((x, y, z + 1), 0) + s ((x + 1, y, z + 1), 1) +
            s ((x, y + 1, z + 1), 0) + s ((x, y, z + 1), 1)))
        = 2 * (s ((x, y, z), 0) + s ((x, y + 1, z), 0) + s ((x, y, z + 1), 0) +
            s ((x, y + 1, z + 1), 0) + s ((x, y, z), 1) + s ((x + 1, y, z), 1) +
            s ((x, y, z + 1), 1) + s ((x + 1, y, z + 1), 1) + s ((x, y, z), 2) +
            s ((x + 1, y, z), 2) + s ((x, y + 1, z), 2) + s ((x + 1, y + 1, z), 2)) := by ring
      _ = 0 := by simp [zmod2_two]
  · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;> exact hne (congrArg Prod.snd h)

private lemma sum_torus_curl_zero {M N : ℕ} [NeZero M] [NeZero N]
    (f g : ZMod M → ZMod N → ZMod 2) :
    ∑ p : ZMod M × ZMod N, (f p.1 p.2 + g (p.1 + 1) p.2 + f p.1 (p.2 + 1) + g p.1 p.2) = 0 := by
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : (∑ m : ZMod M, ∑ n : ZMod N, f m n) +
      ∑ m : ZMod M, ∑ n : ZMod N, f m (n + 1) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => sum_zmod_cancel (f m)
  have h2 : (∑ m : ZMod M, ∑ n : ZMod N, g (m + 1) n) +
      ∑ m : ZMod M, ∑ n : ZMod N, g m n = 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := g), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun n _ => by rw [add_comm]; exact sum_zmod_cancel (fun m => g m n)
  linear_combination h1 + h2

/-- Global 2-slice plaquette constraints: `∏_{p ∈ slice} B_p = 1` on every `yz`, `xz`, `xy` slice. -/
theorem prod_plaqOp_sliceYZ (x₀ : ZMod Lx) :
    (sliceYZ (Ly := Ly) (Lz := Lz) x₀).noncommProd plaqOp
      (phaseOp_pairwise_comm (sliceYZ x₀) plaqVec) = 1 :=
  prod_plaqOp_eq_one_of_flux_sum fun s => by
    unfold sliceYZ
    rw [Finset.sum_image (fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
    exact sum_torus_curl_zero (fun y z => s ((x₀, y, z), 1)) (fun y z => s ((x₀, y, z), 2))

theorem prod_plaqOp_sliceXZ (y₀ : ZMod Ly) :
    (sliceXZ (Lx := Lx) (Lz := Lz) y₀).noncommProd plaqOp
      (phaseOp_pairwise_comm (sliceXZ y₀) plaqVec) = 1 :=
  prod_plaqOp_eq_one_of_flux_sum fun s => by
    unfold sliceXZ
    rw [Finset.sum_image (fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
    exact sum_torus_curl_zero (fun x z => s ((x, y₀, z), 0)) (fun x z => s ((x, y₀, z), 2))

theorem prod_plaqOp_sliceXY (z₀ : ZMod Lz) :
    (sliceXY (Lx := Lx) (Ly := Ly) z₀).noncommProd plaqOp
      (phaseOp_pairwise_comm (sliceXY z₀) plaqVec) = 1 :=
  prod_plaqOp_eq_one_of_flux_sum fun s => by
    unfold sliceXY
    rw [Finset.sum_image (fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
    exact sum_torus_curl_zero (fun x y => s ((x, y, z₀), 0)) (fun x y => s ((x, y, z₀), 1))

/-- The 3D Toric Code Hamiltonian `H_3D = -∑_v A_v - ∑_p B_p`. -/
def H_3D (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz] : Op Lx Ly Lz :=
  -(∑ v : V Lx Ly Lz, starOp v) - ∑ p : P Lx Ly Lz, plaqOp p

/-- Ground-state energy `E₀ = -4 Lx Ly Lz` (`|V| = Lx Ly Lz`, `|P| = 3 Lx Ly Lz`). -/
def groundEnergy3D (Lx Ly Lz : ℕ) : ℝ := -(4 * (Lx : ℝ) * Ly * Lz)

/-- Exact stabilizer ground-state subspace `{ψ | ∀ v, A_v ψ = ψ ∧ ∀ p, B_p ψ = ψ}`. -/
def groundSpace3D (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    Submodule ℂ (Hilb Lx Ly Lz) where
  carrier := {ψ | (∀ v, starOp v ψ = ψ) ∧ (∀ p, plaqOp p ψ = ψ)}
  add_mem' := fun ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ =>
    ⟨fun v => by rw [map_add, ha1, ha2], fun p => by rw [map_add, hb1, hb2]⟩
  zero_mem' := ⟨fun v => map_zero _, fun p => map_zero _⟩
  smul_mem' := fun r _ ⟨ha, hb⟩ =>
    ⟨fun v => by rw [map_smul, ha], fun p => by rw [map_smul, hb]⟩

lemma card_V_eq : Fintype.card (V Lx Ly Lz) = Lx * Ly * Lz := by
  simp [V, ZMod.card]; ring
lemma card_P_eq : Fintype.card (P Lx Ly Lz) = 3 * (Lx * Ly * Lz) := by
  simp [P, V, ZMod.card]; ring

/-- Every state in `groundSpace3D` is an eigenstate of `H_3D` with energy `-4 Lx Ly Lz`. -/
theorem H_3D_groundSpace (ψ : Hilb Lx Ly Lz) (hψ : ψ ∈ groundSpace3D Lx Ly Lz) :
    H_3D Lx Ly Lz ψ = (groundEnergy3D Lx Ly Lz : ℂ) • ψ := by
  rcases hψ with ⟨hA, hB⟩
  unfold H_3D groundEnergy3D
  funext s
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, Pi.sub_apply,
    Pi.neg_apply, hA, hB, Finset.sum_const, Finset.card_univ, card_V_eq, card_P_eq,
    Pi.smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]; push_cast; ring

end Stabilizers

end EverythingIsALie.Gauge.ToricCode3D
