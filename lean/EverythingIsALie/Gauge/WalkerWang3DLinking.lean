/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.WalkerWang3DBase

/-!
# 3+1D Abelian Walker–Wang Linking Identities & Dual 2-Cycle Decomposition on `T³(Lx, Ly, Lz)`

Provides the exact algebraic and geometric identities driving the 3+1D Abelian Walker–Wang
braided plaquette operators on arbitrary periodic cubic 3-tori `T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`):

1. **Dual 2-Cycle Decomposition (`exists_bdry3_of_bdry2_zero`):** Every `f : P → M` with
   `bdry2 f = 0` decomposes as `canonSlice (hol2X f) (hol2Y f) (hol2Z f) + bdry3 q`.
2. **Primal Cubic-Lattice Linking Pairings (`rhatK`, `rhatU`, `bCup`, `adjUL`, `adjUR`):**
   - Left and right adjoint formulas `R̂_U(∂₂ f, c) = ∏_p R̂(f(p), adjUL c p)` and
     `R̂_U(c, ∂₂ f) = ∏_p R̂(adjUR c p, f(p))` with exact two-vertex identity
     `adjUL c p + adjUR c p = div c v₁(p) - div c v₂(p)`.
   - Exact primal cubic linking identity `R̂_K(f, g) * R̂_K(g, f) = B_cup(π ∘ g, ∂₂(π ∘ f)) * R̂_U(∂₂ f, ∂₂ g)`.
   - Exact invariance under 3-cube boundaries (`rhatK_bdry3_left`, `bCup_bdry3_left`) and exact
     2-torus slice pairing (`bCup_canonSlice_canonCycle`).
-/

namespace EverythingIsALie.Gauge.WalkerWang3D

open EverythingIsALie.Gauge.ToricCode3DZN

/-! ### 1. Dual 2-Cycle Decomposition (`ker(∂₂) = im(∂₃) ⊕ M³`) -/

section DualCoCycles
variable {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ}

def hol2X [NeZero Lx] (f : P Lx Ly Lz → M) : M := ∑ x : ZMod Lx, f ((x, -1, -1), 0)
def hol2Y [NeZero Ly] (f : P Lx Ly Lz → M) : M := ∑ y : ZMod Ly, f ((-1, y, -1), 1)
def hol2Z [NeZero Lz] (f : P Lx Ly Lz → M) : M := ∑ z : ZMod Lz, f ((-1, -1, z), 2)

/-- Canonical 2-torus slice 2-chain supported on the three coordinate 2-tori `x, y, z = -1`. -/
def canonSlice (ax ay az : M) : P Lx Ly Lz → M
  | ((x, _, _), 0) => if x = -1 then ax else 0
  | ((_, y, _), 1) => if y = -1 then ay else 0
  | ((_, _, z), 2) => if z = -1 then az else 0

lemma bdry2_canonSlice (ax ay az : M) :
    bdry2 (canonSlice (Lx := Lx) (Ly := Ly) (Lz := Lz) ax ay az) = 0 := by
  funext ⟨⟨x, y, z⟩, μ⟩; fin_cases μ <;> simp only [bdry2, plaqDirs, stepBack, canonSlice, Pi.zero_apply] <;> abel

private lemma sum_eq_of_bdry2_zero {L : ℕ} [NeZero L] (a b c : ZMod L → M)
    (h : ∀ t, a t - a (t - 1) + b t - c t = 0) : (∑ t : ZMod L, b t) = ∑ t : ZMod L, c t := by
  have hre : (∑ t : ZMod L, b t) - (∑ t : ZMod L, c t) =
      (∑ t : ZMod L, (a t - a (t - 1) + b t - c t)) - ∑ t : ZMod L, (a t - a (t - 1)) := by
    simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by abel
  rw [Finset.sum_eq_zero fun t _ => h t, sum_zmod_sub_back, sub_self] at hre; exact sub_eq_zero.mp hre

/-- Every `f : P → M` with `bdry2 f = 0` on `T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`) decomposes as
`canonSlice (hol2X f) (hol2Y f) (hol2Z f) + bdry3 q`. -/
theorem exists_bdry3_of_bdry2_zero [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) {f : P Lx Ly Lz → M} (hf : bdry2 f = 0) :
    ∃ q : V Lx Ly Lz → M, f = canonSlice (hol2X f) (hol2Y f) (hol2Z f) + bdry3 q := by
  let q : V Lx Ly Lz → M := fun (x, y, z) =>
    -(prefSum (fun x' => f ((x', -1, -1), 0)) (x + 1) +
      prefSum (fun y' => f ((x, y', -1), 1)) (y + 1) +
      prefSum (fun z' => f ((x, y, z'), 2)) (z + 1))
  let f' : P Lx Ly Lz → M := f + bdry3 q
  have hf' : ∀ e, bdry2 f' e = 0 := fun e => congrFun (by rw [bdry2_add, hf, bdry2_bdry3, add_zero] : bdry2 f' = 0) e
  have hfl : ∀ e, bdry2 f e = 0 := fun e => congrFun hf e
  have hz_hol : ∀ x y, (∑ z' : ZMod Lz, f ((x, y, z'), 2)) = hol2Z f := fun x y => by
    have hY : ∀ x' y', (∑ z' : ZMod Lz, f ((x', y', z'), 2)) = ∑ z', f ((x', y' - 1, z'), 2) := fun x' y' =>
      (sum_eq_of_bdry2_zero (fun z' => f ((x', y', z'), 1)) (fun z' => f ((x', y' - 1, z'), 2))
        (fun z' => f ((x', y', z'), 2)) fun z' => by
          have h := hfl ((x', y', z'), 0); simp only [bdry2, plaqDirs, stepBack] at h
          calc _ = -(f ((x', y', z'), 2) - f ((x', y' - 1, z'), 2) + f ((x', y', z' - 1), 1) - f ((x', y', z'), 1)) := by abel
            _ = 0 := by rw [h, neg_zero]).symm
    have hX : ∀ x', (∑ z' : ZMod Lz, f ((x', -1, z'), 2)) = ∑ z', f ((x' - 1, -1, z'), 2) := fun x' =>
      (sum_eq_of_bdry2_zero (fun z' => f ((x', -1, z'), 0)) (fun z' => f ((x' - 1, -1, z'), 2))
        (fun z' => f ((x', -1, z'), 2)) fun z' => by simpa [bdry2, plaqDirs, stepBack] using hfl ((x', -1, z'), 1)).symm
    rw [zmod_const_of_back (fun y' => ∑ z', f ((x, y', z'), 2)) (hY x) y,
      ← zmod_const_of_back (fun y' => ∑ z', f ((x, y', z'), 2)) (hY x) (-1),
      zmod_const_of_back (fun x' => ∑ z', f ((x', -1, z'), 2)) hX x,
      ← zmod_const_of_back (fun x' => ∑ z', f ((x', -1, z'), 2)) hX (-1)]; rfl
  have hy_hol : ∀ x, (∑ y' : ZMod Ly, f ((x, y', -1), 1)) = hol2Y f := fun x => by
    have hX : ∀ x', (∑ y' : ZMod Ly, f ((x', y', -1), 1)) = ∑ y', f ((x' - 1, y', -1), 1) := fun x' =>
      (sum_eq_of_bdry2_zero (fun y' => f ((x', y', -1), 0)) (fun y' => f ((x' - 1, y', -1), 1))
        (fun y' => f ((x', y', -1), 1)) fun y' => by
          have h := hfl ((x', y', -1), 2); simp only [bdry2, plaqDirs, stepBack] at h
          calc _ = -(f ((x', y', -1), 1) - f ((x' - 1, y', -1), 1) + f ((x', y' - 1, -1), 0) - f ((x', y', -1), 0)) := by abel
            _ = 0 := by rw [h, neg_zero]).symm
    rw [zmod_const_of_back (fun x' => ∑ y', f ((x', y', -1), 1)) hX x,
      ← zmod_const_of_back (fun x' => ∑ y', f ((x', y', -1), 1)) hX (-1)]; rfl
  have hp0Z : ∀ g : ZMod Lz → M, prefSum g ((-1 : ZMod Lz) + 1) = 0 := fun g => by simp [prefSum, ZMod.val_zero]
  have hp0Y : ∀ g : ZMod Ly → M, prefSum g ((-1 : ZMod Ly) + 1) = 0 := fun g => by simp [prefSum, ZMod.val_zero]
  have hf'2 : ∀ x y z, f' ((x, y, z), 2) = if z = -1 then hol2Z f else 0 := fun x y z => by
    rw [show f' ((x, y, z), 2) = f ((x, y, z), 2) + (prefSum (fun z' => f ((x, y, z'), 2)) z -
        prefSum (fun z' => f ((x, y, z'), 2)) (z + 1)) by simp only [f', Pi.add_apply, bdry3, stepBack, q, sub_add_cancel]; abel,
      prefSum_step hLz (fun z' => f ((x, y, z'), 2)) z, hz_hol]
  have hf'1 : ∀ x y z, f' ((x, y, z), 1) = if y = -1 then hol2Y f else 0 := fun x y z => by
    have hZ : ∀ z' : ZMod Lz, f' ((x, y, z'), 1) = f' ((x, y, z' - 1), 1) := fun z' => by
      have h := hf' ((x, y, z'), 0); simp only [bdry2, plaqDirs, stepBack, hf'2, sub_self, zero_add] at h
      exact (sub_eq_zero.mp h).symm
    rw [zmod_const_of_back (fun z' => f' ((x, y, z'), 1)) hZ z,
      ← zmod_const_of_back (fun z' => f' ((x, y, z'), 1)) hZ (-1),
      show f' ((x, y, -1), 1) = f ((x, y, -1), 1) + (prefSum (fun y' => f ((x, y', -1), 1)) y -
        prefSum (fun y' => f ((x, y', -1), 1)) (y + 1)) by simp only [f', Pi.add_apply, bdry3, stepBack, q, sub_add_cancel, hp0Z]; abel,
      prefSum_step hLy (fun y' => f ((x, y', -1), 1)) y, hy_hol]
  have hf'0 : ∀ x y z, f' ((x, y, z), 0) = if x = -1 then hol2X f else 0 := fun x y z => by
    have hZ : ∀ z' : ZMod Lz, f' ((x, y, z'), 0) = f' ((x, y, z' - 1), 0) := fun z' => by
      have h := hf' ((x, y, z'), 1); simp only [bdry2, plaqDirs, stepBack, hf'2] at h
      have h0 : f' ((x, y, z'), 0) - f' ((x, y, z' - 1), 0) = 0 := by
        calc f' ((x, y, z'), 0) - f' ((x, y, z' - 1), 0)
            = f' ((x, y, z'), 0) - f' ((x, y, z' - 1), 0) + (if z' = -1 then hol2Z f else 0) -
                (if z' = -1 then hol2Z f else 0) := by abel
          _ = 0 := h
      exact sub_eq_zero.mp h0
    have hY : ∀ y' : ZMod Ly, f' ((x, y', -1), 0) = f' ((x, y' - 1, -1), 0) := fun y' => by
      have h := hf' ((x, y', -1), 2); simp only [bdry2, plaqDirs, stepBack, hf'1, sub_self, zero_add] at h
      exact (sub_eq_zero.mp h).symm
    rw [zmod_const_of_back (fun z' => f' ((x, y, z'), 0)) hZ z,
      ← zmod_const_of_back (fun z' => f' ((x, y, z'), 0)) hZ (-1),
      zmod_const_of_back (fun y' => f' ((x, y', -1), 0)) hY y,
      ← zmod_const_of_back (fun y' => f' ((x, y', -1), 0)) hY (-1),
      show f' ((x, -1, -1), 0) = f ((x, -1, -1), 0) + (prefSum (fun x' => f ((x', -1, -1), 0)) x -
        prefSum (fun x' => f ((x', -1, -1), 0)) (x + 1)) by simp only [f', Pi.add_apply, bdry3, stepBack, q, sub_add_cancel, hp0Z, hp0Y]; abel,
      prefSum_step hLx (fun x' => f ((x', -1, -1), 0)) x]; rfl
  have hf'eq : f' = canonSlice (hol2X f) (hol2Y f) (hol2Z f) := by
    funext ⟨⟨x, y, z⟩, d⟩; fin_cases d
    · exact hf'0 x y z
    · exact hf'1 x y z
    · exact hf'2 x y z
  refine ⟨-q, ?_⟩; rw [bdry3_neg, ← hf'eq]; simp [f']

end DualCoCycles

/-! ### 2. Exact Cubic-Lattice Linking Pairings `K`, `U`, `adjUL`, & `adjUR` -/

/-- Transverse edge piercing plaquette `p = (v, d)` from behind: `e_⊥(p) = (v - e_d, d)`. -/
def pierceEdge {Lx Ly Lz : ℕ} (p : P Lx Ly Lz) : E Lx Ly Lz := (stepBack p.2 p.1, p.2)

/-- Forward-shifted transverse edge `e_+(p)` dual to `pierceEdge`. -/
def shift2Edge {Lx Ly Lz : ℕ} : P Lx Ly Lz → E Lx Ly Lz
  | ((x, y, z), 0) => ((x, y + 1, z + 1), 0)
  | ((x, y, z), 1) => ((x + 1, y, z + 1), 1)
  | ((x, y, z), 2) => ((x + 1, y + 1, z), 2)

/-- The two local zero-divergence guard vertices `(v₁(p), v₂(p))` of plaquette `p`. -/
def guardVerts {Lx Ly Lz : ℕ} : P Lx Ly Lz → V Lx Ly Lz × V Lx Ly Lz
  | ((x, y, z), 0) => ((x, y, z), (x, y + 1, z + 1))
  | ((x, y, z), 1) => ((x + 1, y, z), (x, y, z + 1))
  | ((x, y, z), 2) => ((x + 1, y + 1, z), (x, y, z))

/-- Left and right adjoints of the cubic `∪₁` pairing against `bdry2`. -/
def adjUL {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (c : E Lx Ly Lz → M) (p : P Lx Ly Lz) : M :=
  div c (guardVerts p).1 + c (pierceEdge p) - c (shift2Edge p)

def adjUR {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (c : E Lx Ly Lz → M) (p : P Lx Ly Lz) : M :=
  -div c (guardVerts p).2 + c (shift2Edge p) - c (pierceEdge p)

lemma adjUL_add_adjUR {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (c : E Lx Ly Lz → M) (p : P Lx Ly Lz) :
    adjUL c p + adjUR c p = div c (guardVerts p).1 - div c (guardVerts p).2 := by simp only [adjUL, adjUR]; abel
lemma adjUL_map {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {Lx Ly Lz : ℕ} (φ : M →+ M')
    (c : E Lx Ly Lz → M) (p : P Lx Ly Lz) : adjUL (fun e => φ (c e)) p = φ (adjUL c p) := by
  simp [adjUL, div_map, map_add, map_sub]
lemma bdry2_single_pierceEdge {M : Type*} [AddCommGroup M] {Lx Ly Lz : ℕ} (p : P Lx Ly Lz) (a : M) :
    bdry2 (Pi.single p a) (pierceEdge p) = 0 := by
  rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> simp [bdry2, pierceEdge, plaqDirs, stepBack]

lemma prod_V_shift {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (dx : ZMod Lx) (dy : ZMod Ly) (dz : ZMod Lz) (h : V Lx Ly Lz → ℂ) :
    (∏ v : V Lx Ly Lz, h (v.1 + dx, v.2.1 + dy, v.2.2 + dz)) = ∏ v : V Lx Ly Lz, h v :=
  Fintype.prod_equiv
    { toFun := fun v => (v.1 + dx, v.2.1 + dy, v.2.2 + dz)
      invFun := fun v => (v.1 - dx, v.2.1 - dy, v.2.2 - dz)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp } _ _ fun _ => rfl

lemma prod_P_eq {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz] (F : P Lx Ly Lz → ℂ) :
    (∏ p : P Lx Ly Lz, F p) = ∏ v : V Lx Ly Lz, (F (v, 0) * F (v, 1) * F (v, 2)) := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun v _ => by simp [Fin.prod_univ_three, mul_assoc]

abbrev FVec {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
    (L : FreeLift 𝒜) := Fin L.rank → ℤ

section LinkingPairings
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜) {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Cubic linking pairing `R̂_K(f, g) = ∏_p R̂(f(p), (∂₂ g)(e_⊥(p)))`. -/
def rhatK (f g : P Lx Ly Lz → FVec L) : ℂ := ∏ p : P Lx Ly Lz, L.rhat (f p) (bdry2 g (pierceEdge p))
/-- Reversed cubic linking pairing `R̂_K'(f, g) = ∏_p R̂((∂₂ f)(e_⊥(p)), g(p))`. -/
def rhatKRev (f g : P Lx Ly Lz → FVec L) : ℂ := ∏ p : P Lx Ly Lz, L.rhat (bdry2 f (pierceEdge p)) (g p)
/-- Braiding cup pairing `B_cup(f, c) = ∏_p B(f(p), c(e_⊥(p)))`. -/
def bCup (f : P Lx Ly Lz → A) (c : E Lx Ly Lz → A) : ℂ := ∏ p : P Lx Ly Lz, 𝒜.braid (f p) (c (pierceEdge p))

/-- Primal cubic `∪₁` half-braiding pairing `R̂_U(c₁, c₂)`. -/
def rhatU (c₁ c₂ : E Lx Ly Lz → FVec L) : ℂ :=
  ∏ v : V Lx Ly Lz,
    star (L.rhat (c₁ (v, 0)) (c₂ ((v.1 + 1, v.2.1, v.2.2), 1))) *
    L.rhat (c₁ (v, 0)) (c₂ ((v.1 + 1, v.2.1, v.2.2 - 1), 2)) *
    L.rhat (c₁ (v, 1)) (c₂ ((v.1, v.2.1 + 1, v.2.2), 0)) *
    star (L.rhat (c₁ (v, 1)) (c₂ ((v.1, v.2.1, v.2.2 - 1), 2))) *
    star (L.rhat (c₁ (v, 2)) (c₂ (v, 0))) *
    L.rhat (c₁ (v, 2)) (c₂ ((v.1, v.2.1 - 1, v.2.2), 1))

lemma norm_rhatU (c₁ c₂ : E Lx Ly Lz → FVec L) : ‖rhatU L c₁ c₂‖ = 1 := by simp [rhatU, L.norm_rhat]
lemma rhatU_mul_star (c₁ c₂ : E Lx Ly Lz → FVec L) : rhatU L c₁ c₂ * star (rhatU L c₁ c₂) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, norm_rhatU L c₁ c₂] using Complex.mul_conj (rhatU L c₁ c₂)
lemma rhatU_add_left (a₁ a₂ b : E Lx Ly Lz → FVec L) : rhatU L (a₁ + a₂) b = rhatU L a₁ b * rhatU L a₂ b := by
  simp only [rhatU, Pi.add_apply, L.rhat_add_left, star_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring
lemma rhatU_add_right (a b₁ b₂ : E Lx Ly Lz → FVec L) : rhatU L a (b₁ + b₂) = rhatU L a b₁ * rhatU L a b₂ := by
  simp only [rhatU, Pi.add_apply, L.rhat_add_right, star_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring
lemma rhatU_neg_left (a b : E Lx Ly Lz → FVec L) : rhatU L (-a) b = star (rhatU L a b) := by
  simp only [rhatU, Pi.neg_apply, L.rhat_neg_left, star_prod, star_mul, star_star]
  exact Finset.prod_congr rfl fun _ _ => by ring
lemma rhatU_neg_right (a b : E Lx Ly Lz → FVec L) : rhatU L a (-b) = star (rhatU L a b) := by
  simp only [rhatU, Pi.neg_apply, L.rhat_neg_right, star_prod, star_mul, star_star]
  exact Finset.prod_congr rfl fun _ _ => by ring
lemma rhatU_sub_left (a₁ a₂ b : E Lx Ly Lz → FVec L) : rhatU L (a₁ - a₂) b = rhatU L a₁ b * star (rhatU L a₂ b) := by
  rw [sub_eq_add_neg, rhatU_add_left, rhatU_neg_left]
lemma rhatU_sub_right (a b₁ b₂ : E Lx Ly Lz → FVec L) : rhatU L a (b₁ - b₂) = rhatU L a b₁ * star (rhatU L a b₂) := by
  rw [sub_eq_add_neg, rhatU_add_right, rhatU_neg_right]
lemma rhatU_zero_left (b : E Lx Ly Lz → FVec L) : rhatU L 0 b = 1 := by simp [rhatU, L.rhat_zero_left]
lemma rhatU_zero_right (a : E Lx Ly Lz → FVec L) : rhatU L a 0 = 1 := by simp [rhatU, L.rhat_zero_right]
lemma rhatU_ker_ker {k₁ k₂ : E Lx Ly Lz → FVec L} (h₁ : ∀ e, L.pi (k₁ e) = 0)
    (h₂ : ∀ e, L.pi (k₂ e) = 0) : rhatU L k₁ k₂ = 1 := by simp [rhatU, L.rhat_ker_ker _ _ (h₁ _) (h₂ _)]

lemma rhatK_add_left (f₁ f₂ g : P Lx Ly Lz → FVec L) : rhatK L (f₁ + f₂) g = rhatK L f₁ g * rhatK L f₂ g := by
  simp [rhatK, L.rhat_add_left, Finset.prod_mul_distrib]
lemma rhatK_add_right (f g₁ g₂ : P Lx Ly Lz → FVec L) : rhatK L f (g₁ + g₂) = rhatK L f g₁ * rhatK L f g₂ := by
  simp [rhatK, bdry2_add, L.rhat_add_right, Finset.prod_mul_distrib]
lemma rhatK_single_self (p : P Lx Ly Lz) (x : FVec L) : rhatK L (Pi.single p x) (Pi.single p x) = 1 := by
  unfold rhatK; refine Finset.prod_eq_one fun q _ => ?_
  by_cases hq : q = p
  · subst hq; rw [bdry2_single_pierceEdge, L.rhat_zero_right]
  · simp [Pi.single_eq_of_ne hq, L.rhat_zero_left]
lemma bCup_add_left (f₁ f₂ : P Lx Ly Lz → A) (c : E Lx Ly Lz → A) :
    bCup (𝒜 := 𝒜) (f₁ + f₂) c = bCup (𝒜 := 𝒜) f₁ c * bCup (𝒜 := 𝒜) f₂ c := by
  simp [bCup, 𝒜.braid_add_left', Finset.prod_mul_distrib]
lemma bCup_add_right (f : P Lx Ly Lz → A) (c₁ c₂ : E Lx Ly Lz → A) :
    bCup (𝒜 := 𝒜) f (c₁ + c₂) = bCup (𝒜 := 𝒜) f c₁ * bCup (𝒜 := 𝒜) f c₂ := by
  simp [bCup, 𝒜.braid_add_right, Finset.prod_mul_distrib]
lemma bCup_single_left (p : P Lx Ly Lz) (a : A) (c : E Lx Ly Lz → A) :
    bCup (𝒜 := 𝒜) (Pi.single p a) c = 𝒜.braid a (c (pierceEdge p)) := by
  unfold bCup; rw [Finset.prod_eq_single p (fun q _ hq => by simp [Pi.single_eq_of_ne hq, 𝒜.braid_zero_left]) (by simp)]; simp

private lemma prod_rhat_shift_l (dx : ZMod Lx) (dy : ZMod Ly) (dz : ZMod Lz)
    (a b : V Lx Ly Lz → FVec L) :
    (∏ v : V Lx Ly Lz, L.rhat (a (v.1 - dx, v.2.1 - dy, v.2.2 - dz)) (b v)) =
      ∏ v : V Lx Ly Lz, L.rhat (a v) (b (v.1 + dx, v.2.1 + dy, v.2.2 + dz)) := by
  rw [← prod_V_shift dx dy dz (fun v => L.rhat (a (v.1 - dx, v.2.1 - dy, v.2.2 - dz)) (b v))]
  exact Finset.prod_congr rfl fun ⟨_, _, _⟩ _ => by simp

private lemma prod_rhat_shift_r (dx : ZMod Lx) (dy : ZMod Ly) (dz : ZMod Lz)
    (a b : V Lx Ly Lz → FVec L) :
    (∏ v : V Lx Ly Lz, L.rhat (a v) (b (v.1 + dx, v.2.1 + dy, v.2.2 + dz))) =
      ∏ v : V Lx Ly Lz, L.rhat (a (v.1 - dx, v.2.1 - dy, v.2.2 - dz)) (b v) :=
  (prod_rhat_shift_l L dx dy dz a b).symm

/-- Exact left-adjoint formula `R̂_U(∂₂ f, c) = ∏_p R̂(f(p), adjUL c p)`. -/
theorem rhatU_bdry2_left (f : P Lx Ly Lz → FVec L) (c : E Lx Ly Lz → FVec L) :
    rhatU L (bdry2 f) c = ∏ p : P Lx Ly Lz, L.rhat (f p) (adjUL c p) := by
  unfold rhatU
  simp only [bdry2, plaqDirs, stepBack, L.rhat_add_left, L.rhat_sub_left, star_mul,
    ← L.rhat_neg_right, neg_neg, Finset.prod_mul_distrib]
  have h1 := prod_rhat_shift_l L 0 1 0 (fun v => f (v, 2)) (fun v => c ((v.1 + 1, v.2.1, v.2.2), 1))
  have h2 := prod_rhat_shift_l L 0 0 1 (fun v => f (v, 1)) (fun v => -c ((v.1 + 1, v.2.1, v.2.2), 1))
  have h3 := prod_rhat_shift_l L 0 1 0 (fun v => f (v, 2)) (fun v => -c ((v.1 + 1, v.2.1, v.2.2 - 1), 2))
  have h4 := prod_rhat_shift_l L 0 0 1 (fun v => f (v, 1)) (fun v => c ((v.1 + 1, v.2.1, v.2.2 - 1), 2))
  have h5 := prod_rhat_shift_l L 0 0 1 (fun v => f (v, 0)) (fun v => -c ((v.1, v.2.1 + 1, v.2.2), 0))
  have h6 := prod_rhat_shift_l L 1 0 0 (fun v => f (v, 2)) (fun v => c ((v.1, v.2.1 + 1, v.2.2), 0))
  have h7 := prod_rhat_shift_l L 0 0 1 (fun v => f (v, 0)) (fun v => c ((v.1, v.2.1, v.2.2 - 1), 2))
  have h8 := prod_rhat_shift_l L 1 0 0 (fun v => f (v, 2)) (fun v => -c ((v.1, v.2.1, v.2.2 - 1), 2))
  have h9 := prod_rhat_shift_l L 1 0 0 (fun v => f (v, 1)) (fun v => c (v, 0))
  have h10 := prod_rhat_shift_l L 0 1 0 (fun v => f (v, 0)) (fun v => -c (v, 0))
  have h11 := prod_rhat_shift_l L 1 0 0 (fun v => f (v, 1)) (fun v => -c ((v.1, v.2.1 - 1, v.2.2), 1))
  have h12 := prod_rhat_shift_l L 0 1 0 (fun v => f (v, 0)) (fun v => c ((v.1, v.2.1 - 1, v.2.2), 1))
  simp only [sub_zero, add_zero, add_sub_cancel_right] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, prod_P_eq]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hr : ∀ (x a1 a2 a3 a4 a5 a6 a7 a8 : FVec L),
      L.rhat x a1 * L.rhat x a2 * L.rhat x a3 * L.rhat x a4 * L.rhat x a5 * L.rhat x a6 * L.rhat x a7 * L.rhat x a8 =
        L.rhat x (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) := fun _ _ _ _ _ _ _ _ _ => by simp only [L.rhat_add_right]
  have h0 : L.rhat (f (v, 0)) (c ((v.1, v.2.1 + 1, v.2.2), 0)) * L.rhat (f (v, 0)) (-c ((v.1, v.2.1 + 1, v.2.2 + 1), 0)) *
      L.rhat (f (v, 0)) (-c ((v.1, v.2.1, v.2.2 - 1), 2)) * L.rhat (f (v, 0)) (c (v, 2)) *
      L.rhat (f (v, 0)) (-c ((v.1, v.2.1 + 1, v.2.2), 0)) * L.rhat (f (v, 0)) (c (v, 0)) *
      L.rhat (f (v, 0)) (c (v, 1)) * L.rhat (f (v, 0)) (-c ((v.1, v.2.1 - 1, v.2.2), 1)) =
      L.rhat (f (v, 0)) (adjUL c (v, 0)) := by
    rw [hr]; congr 1; simp only [adjUL, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack]; abel
  have h1' : L.rhat (f (v, 1)) (-c ((v.1 + 1, v.2.1, v.2.2 + 1), 1)) * L.rhat (f (v, 1)) (c ((v.1 + 1, v.2.1, v.2.2), 1)) *
      L.rhat (f (v, 1)) (c ((v.1 + 1, v.2.1, v.2.2), 2)) * L.rhat (f (v, 1)) (-c ((v.1 + 1, v.2.1, v.2.2 - 1), 2)) *
      L.rhat (f (v, 1)) (-c (v, 0)) * L.rhat (f (v, 1)) (c ((v.1 + 1, v.2.1, v.2.2), 0)) *
      L.rhat (f (v, 1)) (c ((v.1, v.2.1 - 1, v.2.2), 1)) * L.rhat (f (v, 1)) (-c ((v.1 + 1, v.2.1 - 1, v.2.2), 1)) =
      L.rhat (f (v, 1)) (adjUL c (v, 1)) := by
    rw [hr]; congr 1; simp only [adjUL, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack, add_sub_cancel_right]; abel
  have h2' : L.rhat (f (v, 2)) (-c ((v.1 + 1, v.2.1, v.2.2), 1)) * L.rhat (f (v, 2)) (c ((v.1 + 1, v.2.1 + 1, v.2.2), 1)) *
      L.rhat (f (v, 2)) (c ((v.1 + 1, v.2.1, v.2.2 - 1), 2)) * L.rhat (f (v, 2)) (-c ((v.1 + 1, v.2.1 + 1, v.2.2 - 1), 2)) *
      L.rhat (f (v, 2)) (c ((v.1 + 1, v.2.1 + 1, v.2.2), 0)) * L.rhat (f (v, 2)) (-c ((v.1, v.2.1 + 1, v.2.2), 0)) *
      L.rhat (f (v, 2)) (-c ((v.1 + 1, v.2.1, v.2.2 - 1), 2)) * L.rhat (f (v, 2)) (c ((v.1, v.2.1, v.2.2 - 1), 2)) =
      L.rhat (f (v, 2)) (adjUL c (v, 2)) := by
    rw [hr]; congr 1; simp only [adjUL, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack, add_sub_cancel_right]; abel
  rw [← h0, ← h1', ← h2']; ring

/-- Exact right-adjoint formula `R̂_U(c, ∂₂ f) = ∏_p R̂(adjUR c p, f(p))`. -/
theorem rhatU_bdry2_right (c : E Lx Ly Lz → FVec L) (f : P Lx Ly Lz → FVec L) :
    rhatU L c (bdry2 f) = ∏ p : P Lx Ly Lz, L.rhat (adjUR c p) (f p) := by
  unfold rhatU
  simp only [bdry2, plaqDirs, stepBack, L.rhat_add_right, L.rhat_sub_right, star_mul,
    ← L.rhat_neg_left, neg_neg, Finset.prod_mul_distrib]
  have h1 := prod_rhat_shift_r L 1 0 0 (fun v => -c (v, 0)) (fun v => f (v, 0))
  have h2 := prod_rhat_shift_r L 1 0 (-1) (fun v => c (v, 0)) (fun v => f (v, 0))
  have h4 := prod_rhat_shift_r L 1 0 0 (fun v => c (v, 0)) (fun v => f (v, 2))
  have h5 := prod_rhat_shift_r L 1 0 (-1) (fun v => c (v, 0)) (fun v => f (v, 1))
  have h6 := prod_rhat_shift_r L 0 0 (-1) (fun v => -c (v, 0)) (fun v => f (v, 1))
  have h7 := prod_rhat_shift_r L 1 (-1) (-1) (fun v => c (v, 0)) (fun v => f (v, 0))
  have h8 := prod_rhat_shift_r L 1 0 (-1) (fun v => -c (v, 0)) (fun v => f (v, 0))
  have h9 := prod_rhat_shift_r L 0 1 0 (fun v => c (v, 1)) (fun v => f (v, 2))
  have h11 := prod_rhat_shift_r L 0 1 (-1) (fun v => c (v, 1)) (fun v => f (v, 1))
  have h12 := prod_rhat_shift_r L 0 1 0 (fun v => -c (v, 1)) (fun v => f (v, 1))
  have h13 := prod_rhat_shift_r L 0 0 (-1) (fun v => -c (v, 1)) (fun v => f (v, 1))
  have h14 := prod_rhat_shift_r L (-1) 0 (-1) (fun v => c (v, 1)) (fun v => f (v, 1))
  have h15 := prod_rhat_shift_r L 0 (-1) (-1) (fun v => -c (v, 1)) (fun v => f (v, 0))
  have h16 := prod_rhat_shift_r L 0 0 (-1) (fun v => c (v, 1)) (fun v => f (v, 0))
  have h17 := prod_rhat_shift_r L 0 (-1) 0 (fun v => c (v, 2)) (fun v => f (v, 2))
  have h18 := prod_rhat_shift_r L 0 0 (-1) (fun v => -c (v, 2)) (fun v => f (v, 1))
  have h19 := prod_rhat_shift_r L 0 (-1) 0 (fun v => c (v, 2)) (fun v => f (v, 0))
  have h20 := prod_rhat_shift_r L 0 (-1) (-1) (fun v => -c (v, 2)) (fun v => f (v, 0))
  have h21 := prod_rhat_shift_r L (-1) (-1) 0 (fun v => c (v, 2)) (fun v => f (v, 2))
  have h22 := prod_rhat_shift_r L 0 (-1) 0 (fun v => -c (v, 2)) (fun v => f (v, 2))
  simp only [add_zero, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg] at h1 h2 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  simp only [add_sub_cancel_right]
  rw [h1, h2, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    prod_P_eq]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hl : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 x : FVec L),
      L.rhat a1 x * L.rhat a2 x * L.rhat a3 x * L.rhat a4 x * L.rhat a5 x * L.rhat a6 x * L.rhat a7 x * L.rhat a8 x =
        L.rhat (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) x := fun _ _ _ _ _ _ _ _ _ => by simp only [L.rhat_add_left]
  have h0 : L.rhat (-c ((v.1 - 1, v.2.1, v.2.2), 0)) (f (v, 0)) * L.rhat (c ((v.1 - 1, v.2.1, v.2.2 + 1), 0)) (f (v, 0)) *
      L.rhat (c ((v.1 - 1, v.2.1 + 1, v.2.2 + 1), 0)) (f (v, 0)) * L.rhat (-c ((v.1 - 1, v.2.1, v.2.2 + 1), 0)) (f (v, 0)) *
      L.rhat (-c ((v.1, v.2.1 + 1, v.2.2 + 1), 1)) (f (v, 0)) * L.rhat (c ((v.1, v.2.1, v.2.2 + 1), 1)) (f (v, 0)) *
      L.rhat (c ((v.1, v.2.1 + 1, v.2.2), 2)) (f (v, 0)) * L.rhat (-c ((v.1, v.2.1 + 1, v.2.2 + 1), 2)) (f (v, 0)) =
      L.rhat (adjUR c (v, 0)) (f (v, 0)) := by
    rw [hl]; congr 1; simp only [adjUR, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack, add_sub_cancel_right]; abel
  have h1' : L.rhat (c ((v.1 - 1, v.2.1, v.2.2 + 1), 0)) (f (v, 1)) * L.rhat (-c ((v.1, v.2.1, v.2.2 + 1), 0)) (f (v, 1)) *
      L.rhat (c ((v.1, v.2.1 - 1, v.2.2 + 1), 1)) (f (v, 1)) * L.rhat (-c ((v.1, v.2.1 - 1, v.2.2), 1)) (f (v, 1)) *
      L.rhat (-c ((v.1, v.2.1, v.2.2 + 1), 1)) (f (v, 1)) * L.rhat (c ((v.1 + 1, v.2.1, v.2.2 + 1), 1)) (f (v, 1)) *
      L.rhat (-c ((v.1, v.2.1, v.2.2 + 1), 2)) (f (v, 1)) * L.rhat (c (v, 2)) (f (v, 1)) =
      L.rhat (adjUR c (v, 1)) (f (v, 1)) := by
    rw [hl]; congr 1; simp only [adjUR, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack, add_sub_cancel_right]; abel
  have h2' : L.rhat (-c (v, 0)) (f (v, 2)) * L.rhat (c ((v.1 - 1, v.2.1, v.2.2), 0)) (f (v, 2)) *
      L.rhat (c ((v.1, v.2.1 - 1, v.2.2), 1)) (f (v, 2)) * L.rhat (-c (v, 1)) (f (v, 2)) *
      L.rhat (-c (v, 2)) (f (v, 2)) * L.rhat (c ((v.1, v.2.1 + 1, v.2.2), 2)) (f (v, 2)) *
      L.rhat (c ((v.1 + 1, v.2.1 + 1, v.2.2), 2)) (f (v, 2)) * L.rhat (-c ((v.1, v.2.1 + 1, v.2.2), 2)) (f (v, 2)) =
      L.rhat (adjUR c (v, 2)) (f (v, 2)) := by
    rw [hl]; congr 1; simp only [adjUR, guardVerts, pierceEdge, shift2Edge, div, Fin.sum_univ_three, stepBack]; abel
  rw [← h0, ← h1', ← h2']; ring

lemma rhatU_bdry2_single_left (p : P Lx Ly Lz) (x : FVec L) (c : E Lx Ly Lz → FVec L) :
    rhatU L (bdry2 (Pi.single p x)) c = L.rhat x (adjUL c p) := by
  rw [rhatU_bdry2_left, Finset.prod_eq_single p (fun q _ hq => by simp [Pi.single_eq_of_ne hq, L.rhat_zero_left]) (by simp)]; simp

lemma rhatU_bdry2_single_right (c : E Lx Ly Lz → FVec L) (p : P Lx Ly Lz) (x : FVec L) :
    rhatU L c (bdry2 (Pi.single p x)) = L.rhat (adjUR c p) x := by
  rw [rhatU_bdry2_right, Finset.prod_eq_single p (fun q _ hq => by simp [Pi.single_eq_of_ne hq, L.rhat_zero_right]) (by simp)]; simp

private lemma rhatK_shift_eq_rev (f g : P Lx Ly Lz → FVec L) :
    (∏ p : P Lx Ly Lz, L.rhat (f p) (bdry2 g (shift2Edge p))) = rhatKRev L f g := by
  rw [rhatKRev, prod_P_eq, prod_P_eq]
  simp only [bdry2, plaqDirs, stepBack, pierceEdge, shift2Edge, L.rhat_add_left, L.rhat_sub_left,
    L.rhat_add_right, L.rhat_sub_right, ← L.rhat_neg_left, Finset.prod_mul_distrib,
    add_sub_cancel_right]
  have s1 := prod_rhat_shift_r L 0 1 1 (fun v => f (v, 0)) (fun v => g (v, 2))
  have s2 := prod_rhat_shift_r L 0 0 1 (fun v => -f (v, 0)) (fun v => g (v, 2))
  have s3 := prod_rhat_shift_r L 0 1 0 (fun v => f (v, 0)) (fun v => g (v, 1))
  have s4 := prod_rhat_shift_r L 0 1 1 (fun v => -f (v, 0)) (fun v => g (v, 1))
  have s5 := prod_rhat_shift_r L 1 0 1 (fun v => f (v, 1)) (fun v => g (v, 0))
  have s6 := prod_rhat_shift_r L 1 0 0 (fun v => -f (v, 1)) (fun v => g (v, 0))
  have s7 := prod_rhat_shift_r L 0 0 1 (fun v => f (v, 1)) (fun v => g (v, 2))
  have s8 := prod_rhat_shift_r L 1 0 1 (fun v => -f (v, 1)) (fun v => g (v, 2))
  have s9 := prod_rhat_shift_r L 1 1 0 (fun v => f (v, 2)) (fun v => g (v, 1))
  have s10 := prod_rhat_shift_r L 0 1 0 (fun v => -f (v, 2)) (fun v => g (v, 1))
  have s11 := prod_rhat_shift_r L 1 0 0 (fun v => f (v, 2)) (fun v => g (v, 0))
  have s12 := prod_rhat_shift_r L 1 1 0 (fun v => -f (v, 2)) (fun v => g (v, 0))
  simp only [add_zero, sub_zero] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => by ring

/-- **Exact Primal Cubic Linking Identity:**
`R̂_K(f, g) * R̂_K(g, f) = B_cup(π ∘ g, ∂₂(π ∘ f)) * R̂_U(∂₂ f, ∂₂ g)`. -/
theorem rhatK_symm_mul (f g : P Lx Ly Lz → FVec L) :
    rhatK L f g * rhatK L g f = bCup (𝒜 := 𝒜) (fun p => L.pi (g p)) (bdry2 (fun p => L.pi (f p))) *
      rhatU L (bdry2 f) (bdry2 g) := by
  have hb : bCup (𝒜 := 𝒜) (fun p => L.pi (g p)) (bdry2 (fun p => L.pi (f p))) =
      rhatK L g f * rhatKRev L f g := by
    simp only [bCup, rhatK, rhatKRev, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [bdry2_map, ← L.rhat_symm_mul]
  have hu : rhatU L (bdry2 f) (bdry2 g) = rhatK L f g * star (rhatKRev L f g) := by
    rw [rhatU_bdry2_left, ← rhatK_shift_eq_rev]
    simp only [adjUL, div_bdry2, Pi.zero_apply, zero_add, L.rhat_sub_right, Finset.prod_mul_distrib,
      star_prod, rhatK]
  have hrev : rhatKRev L f g * star (rhatKRev L f g) = 1 := by
    have hn : ‖rhatKRev L f g‖ = 1 := by simp [rhatKRev, L.norm_rhat]
    simpa [Complex.star_def, Complex.normSq_eq_norm_sq, hn] using Complex.mul_conj (rhatKRev L f g)
  rw [hb, hu]
  calc rhatK L f g * rhatK L g f = rhatK L f g * rhatK L g f * (rhatKRev L f g * star (rhatKRev L f g)) := by rw [hrev, mul_one]
    _ = rhatK L g f * rhatKRev L f g * (rhatK L f g * star (rhatKRev L f g)) := by ring

lemma rhatK_bdry3_left (q : V Lx Ly Lz → FVec L) (g : P Lx Ly Lz → FVec L) :
    rhatK L (bdry3 q) g = 1 := by
  rw [rhatK, prod_P_eq]
  simp only [bdry3, pierceEdge, stepBack, L.rhat_sub_left, ← L.rhat_neg_right, Finset.prod_mul_distrib]
  have s0 := prod_rhat_shift_l L 1 0 0 q (fun v => -bdry2 g ((v.1 - 1, v.2.1, v.2.2), 0))
  have s1 := prod_rhat_shift_l L 0 1 0 q (fun v => -bdry2 g ((v.1, v.2.1 - 1, v.2.2), 1))
  have s2 := prod_rhat_shift_l L 0 0 1 q (fun v => -bdry2 g ((v.1, v.2.1, v.2.2 - 1), 2))
  simp only [add_zero, sub_zero, add_sub_cancel_right] at s0 s1 s2
  rw [s0, s1, s2]; simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ => ?_
  have hd := congrFun (div_bdry2 g) v; simp only [div, Fin.sum_univ_three, stepBack, Pi.zero_apply] at hd
  have hsum : bdry2 g ((v.1 - 1, v.2.1, v.2.2), 0) + -bdry2 g (v, 0) +
      (bdry2 g ((v.1, v.2.1 - 1, v.2.2), 1) + -bdry2 g (v, 1)) +
      (bdry2 g ((v.1, v.2.1, v.2.2 - 1), 2) + -bdry2 g (v, 2)) = 0 := by
    calc _ = -(bdry2 g (v, 0) - bdry2 g ((v.1 - 1, v.2.1, v.2.2), 0) +
              (bdry2 g (v, 1) - bdry2 g ((v.1, v.2.1 - 1, v.2.2), 1)) +
              (bdry2 g (v, 2) - bdry2 g ((v.1, v.2.1, v.2.2 - 1), 2))) := by abel
      _ = 0 := by rw [hd, neg_zero]
  have hc : L.rhat (q v) (bdry2 g ((v.1 - 1, v.2.1, v.2.2), 0)) * L.rhat (q v) (-bdry2 g (v, 0)) *
      (L.rhat (q v) (bdry2 g ((v.1, v.2.1 - 1, v.2.2), 1)) * L.rhat (q v) (-bdry2 g (v, 1))) *
      (L.rhat (q v) (bdry2 g ((v.1, v.2.1, v.2.2 - 1), 2)) * L.rhat (q v) (-bdry2 g (v, 2))) = 1 := by
    simp only [← L.rhat_add_right, hsum, L.rhat_zero_right]
  exact hc

lemma bCup_bdry3_left (q : V Lx Ly Lz → A) {c : E Lx Ly Lz → A} (hc : div c = 0) :
    bCup (𝒜 := 𝒜) (bdry3 q) c = 1 := by
  rw [bCup, prod_P_eq]
  simp only [bdry3, pierceEdge, stepBack, 𝒜.braid_sub_left, ← 𝒜.braid_neg_right, Finset.prod_mul_distrib]
  have sh : ∀ (dx : ZMod Lx) (dy : ZMod Ly) (dz : ZMod Lz) (b : V Lx Ly Lz → A),
      (∏ v : V Lx Ly Lz, 𝒜.braid (q (v.1 - dx, v.2.1 - dy, v.2.2 - dz)) (b v)) =
        ∏ v : V Lx Ly Lz, 𝒜.braid (q v) (b (v.1 + dx, v.2.1 + dy, v.2.2 + dz)) := fun dx dy dz b => by
    rw [← prod_V_shift dx dy dz (fun v => 𝒜.braid (q (v.1 - dx, v.2.1 - dy, v.2.2 - dz)) (b v))]
    exact Finset.prod_congr rfl fun ⟨_, _, _⟩ _ => by simp
  have s0 := sh 1 0 0 (fun v => -c ((v.1 - 1, v.2.1, v.2.2), 0))
  have s1 := sh 0 1 0 (fun v => -c ((v.1, v.2.1 - 1, v.2.2), 1))
  have s2 := sh 0 0 1 (fun v => -c ((v.1, v.2.1, v.2.2 - 1), 2))
  simp only [add_zero, sub_zero, add_sub_cancel_right] at s0 s1 s2
  rw [s0, s1, s2]; simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ => ?_
  have hd := congrFun hc v; simp only [div, Fin.sum_univ_three, stepBack, Pi.zero_apply] at hd
  have hsum : c ((v.1 - 1, v.2.1, v.2.2), 0) + -c (v, 0) + (c ((v.1, v.2.1 - 1, v.2.2), 1) + -c (v, 1)) +
      (c ((v.1, v.2.1, v.2.2 - 1), 2) + -c (v, 2)) = 0 := by
    calc _ = -(c (v, 0) - c ((v.1 - 1, v.2.1, v.2.2), 0) + (c (v, 1) - c ((v.1, v.2.1 - 1, v.2.2), 1)) +
              (c (v, 2) - c ((v.1, v.2.1, v.2.2 - 1), 2))) := by abel
      _ = 0 := by rw [hd, neg_zero]
  have hc' : 𝒜.braid (q v) (c ((v.1 - 1, v.2.1, v.2.2), 0)) * 𝒜.braid (q v) (-c (v, 0)) *
      (𝒜.braid (q v) (c ((v.1, v.2.1 - 1, v.2.2), 1)) * 𝒜.braid (q v) (-c (v, 1))) *
      (𝒜.braid (q v) (c ((v.1, v.2.1, v.2.2 - 1), 2)) * 𝒜.braid (q v) (-c (v, 2))) = 1 := by
    simp only [← 𝒜.braid_add_right, hsum, 𝒜.braid_zero_right]
  exact hc'

lemma bCup_canonSlice_canonCycle (ax ay az hx hy hz : A) :
    bCup (𝒜 := 𝒜) (canonSlice (Lx := Lx) (Ly := Ly) (Lz := Lz) ax ay az) (canonCycle hx hy hz) =
      𝒜.braid ax hx * 𝒜.braid ay hy * 𝒜.braid az hz := by
  rw [bCup, prod_P_eq]; simp only [pierceEdge, stepBack, canonSlice, canonCycle, Finset.prod_mul_distrib]
  have hx' : (∏ v : V Lx Ly Lz, 𝒜.braid (if v.1 = -1 then ax else 0) (if v.2.1 = -1 ∧ v.2.2 = -1 then hx else 0)) =
      𝒜.braid ax hx := by
    rw [Finset.prod_eq_single ((-1 : ZMod Lx), (-1 : ZMod Ly), (-1 : ZMod Lz))
      (fun ⟨x, y, z⟩ _ hne => by
        by_cases h1 : x = -1 <;> by_cases h2 : y = -1 ∧ z = -1
        · exact absurd (Prod.ext h1 (Prod.ext h2.1 h2.2)) hne
        · simp [h1, h2, 𝒜.braid_zero_right]
        · simp [h1, h2, 𝒜.braid_zero_left]
        · simp [h1, h2, 𝒜.braid_zero_left]) (by simp)]; simp
  have hy' : (∏ v : V Lx Ly Lz, 𝒜.braid (if v.2.1 = -1 then ay else 0) (if v.1 = -1 ∧ v.2.2 = -1 then hy else 0)) =
      𝒜.braid ay hy := by
    rw [Finset.prod_eq_single ((-1 : ZMod Lx), (-1 : ZMod Ly), (-1 : ZMod Lz))
      (fun ⟨x, y, z⟩ _ hne => by
        by_cases h1 : y = -1 <;> by_cases h2 : x = -1 ∧ z = -1
        · exact absurd (Prod.ext h2.1 (Prod.ext h1 h2.2)) hne
        · simp [h1, h2, 𝒜.braid_zero_right]
        · simp [h1, h2, 𝒜.braid_zero_left]
        · simp [h1, h2, 𝒜.braid_zero_left]) (by simp)]; simp
  have hz' : (∏ v : V Lx Ly Lz, 𝒜.braid (if v.2.2 = -1 then az else 0) (if v.1 = -1 ∧ v.2.1 = -1 then hz else 0)) =
      𝒜.braid az hz := by
    rw [Finset.prod_eq_single ((-1 : ZMod Lx), (-1 : ZMod Ly), (-1 : ZMod Lz))
      (fun ⟨x, y, z⟩ _ hne => by
        by_cases h1 : z = -1 <;> by_cases h2 : x = -1 ∧ y = -1
        · exact absurd (Prod.ext h2.1 (Prod.ext h2.2 h1)) hne
        · simp [h1, h2, 𝒜.braid_zero_right]
        · simp [h1, h2, 𝒜.braid_zero_left]
        · simp [h1, h2, 𝒜.braid_zero_left]) (by simp)]; simp
  rw [hx', hy', hz']

end LinkingPairings

end EverythingIsALie.Gauge.WalkerWang3D
