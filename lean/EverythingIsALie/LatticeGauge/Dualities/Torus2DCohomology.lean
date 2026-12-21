/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Dualities.WegnerDuality4DZ2

/-!
# 2D Periodic Torus `T²(Lx, Ly)` Cellular `ℤ₂` Cohomology, Hodge Star & Poincaré Pairing

Formalizes the cellular cochain complex over `ZMod 2` on arbitrary periodic 2-tori `T²(Lx, Ly)`
(`[NeZero Lx] [NeZero Ly]`, in particular `2 ≤ Lx`, `2 ≤ Ly`):

1. **Cellular Complex:** Vertices `V2 = ZMod Lx × ZMod Ly`, edges `E2 = V2 × Fin 2`, plaquettes
   `P2 = V2`, coboundaries `d0, d1` (`d1 ∘ d0 = 0`), and transposes `d0T, d1T`.
2. **Involutive Hodge Star:** `hodge1 : C1 ≃ₗ[ZMod 2] C1` intertwining `d0T` and `d1`, inducing
   `hodge1KerEquiv : ker d0T ≃ₗ ker d1`, preserving Hamming weight, self-adjoint and alternating.
3. **Exact `ℤ₂` Cohomology:** Explicit linear equivalences `H⁰(T²) ≃ₗ ZMod 2`,
   `H¹(T²) ≃ₗ ZMod 2 × ZMod 2`, `H²(T²) ≃ₗ ZMod 2` (Betti numbers `(1, 2, 1)`, `|H¹| = 4`,
   Euler characteristic `0`).
4. **Poincaré Intersection Pairing:** Symmetric, alternating, nondegenerate pairing
   `t2Pairing (a₁, a₂) (b₁, b₂) = a₁ * b₂ + a₂ * b₁` matching `dot1 A (hodge1 B)` on `H¹(T²; ℤ₂)`.
-/

namespace EverythingIsALie.LatticeGauge.Ising2DDuality

open scoped BigOperators
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.WegnerDuality4D

/-! ### 1. 2D Periodic Torus Geometry, Cellular Cochains, and Coboundaries -/

/-- Vertices of the periodic 2-torus `T²(Lx, Ly)`. -/
abbrev V2 (Lx Ly : ℕ) := ZMod Lx × ZMod Ly

/-- Directed edges of `T²(Lx, Ly)`: `(v, 0)` is horizontal, `(v, 1)` is vertical. -/
abbrev E2 (Lx Ly : ℕ) := V2 Lx Ly × Fin 2

/-- Plaquettes of `T²(Lx, Ly)`. -/
abbrev P2 (Lx Ly : ℕ) := V2 Lx Ly

abbrev C0 (Lx Ly : ℕ) := V2 Lx Ly → ZMod 2
abbrev C1 (Lx Ly : ℕ) := E2 Lx Ly → ZMod 2
abbrev C2 (Lx Ly : ℕ) := P2 Lx Ly → ZMod 2

lemma neZero_of_two_le_nat {n : ℕ} (hn : 2 ≤ n) : NeZero n := ⟨by omega⟩
lemma card_V2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Fintype.card (V2 Lx Ly) = Lx * Ly := by simp [V2, ZMod.card]
lemma card_E2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Fintype.card (E2 Lx Ly) = 2 * (Lx * Ly) := by simp [E2, V2, ZMod.card, mul_comm]
lemma card_P2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Fintype.card (P2 Lx Ly) = Lx * Ly := by simp [P2, V2, ZMod.card]

/-- Direction swap `0 ↔ 1` on `Fin 2`. -/
def swapDir : Fin 2 → Fin 2 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0

@[simp] lemma swapDir_zero : swapDir 0 = 1 := rfl
@[simp] lemma swapDir_one : swapDir 1 = 0 := rfl
lemma swapDir_involutive (i : Fin 2) : swapDir (swapDir i) = i := by fin_cases i <;> rfl
lemma swapDir_ne_self (i : Fin 2) : swapDir i ≠ i := by fin_cases i <;> decide

/-- Cellular 0-coboundary `d₀ : C⁰(T²) →ₗ C¹(T²)`. -/
def d0 (Lx Ly : ℕ) : C0 Lx Ly →ₗ[ZMod 2] C1 Lx Ly where
  toFun σ e := match e with
    | ((x, y), ⟨0, _⟩) => σ (x + 1, y) + σ (x, y)
    | ((x, y), ⟨1, _⟩) => σ (x, y + 1) + σ (x, y)
  map_add' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (simp only [Pi.add_apply]; ring)
  map_smul' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Cellular 1-coboundary `d₁ : C¹(T²) →ₗ C²(T²)`. -/
def d1 (Lx Ly : ℕ) : C1 Lx Ly →ₗ[ZMod 2] C2 Lx Ly where
  toFun A p := A ((p.1, p.2), 0) + A ((p.1 + 1, p.2), 1) + A ((p.1, p.2 + 1), 0) + A ((p.1, p.2), 1)
  map_add' _ _ := by ext ⟨x, y⟩; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext ⟨x, y⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Transpose `d₀ᵀ : C¹(T²) →ₗ C⁰(T²)` (1-cycle boundary operator). -/
def d0T (Lx Ly : ℕ) : C1 Lx Ly →ₗ[ZMod 2] C0 Lx Ly where
  toFun γ v := γ ((v.1 - 1, v.2), 0) + γ ((v.1, v.2), 0) + γ ((v.1, v.2 - 1), 1) + γ ((v.1, v.2), 1)
  map_add' _ _ := by ext ⟨x, y⟩; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext ⟨x, y⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Transpose `d₁ᵀ : C²(T²) →ₗ C¹(T²)`. -/
def d1T (Lx Ly : ℕ) : C2 Lx Ly →ₗ[ZMod 2] C1 Lx Ly where
  toFun φ e := match e with
    | ((x, y), ⟨0, _⟩) => φ (x, y) + φ (x, y - 1)
    | ((x, y), ⟨1, _⟩) => φ (x, y) + φ (x - 1, y)
  map_add' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (simp only [Pi.add_apply]; ring)
  map_smul' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Exact cochain complex condition `d₁ ∘ d₀ = 0`. -/
theorem d1_comp_d0 (Lx Ly : ℕ) : (d1 Lx Ly).comp (d0 Lx Ly) = 0 := by
  ext σ ⟨x, y⟩
  change (σ (x + 1, y) + σ (x, y)) + (σ (x + 1, y + 1) + σ (x + 1, y)) +
    (σ (x + 1, y + 1) + σ (x, y + 1)) + (σ (x, y + 1) + σ (x, y)) = 0
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  calc _ = (σ (x + 1, y) + σ (x + 1, y)) + (σ (x, y) + σ (x, y)) +
      (σ (x + 1, y + 1) + σ (x + 1, y + 1)) + (σ (x, y + 1) + σ (x, y + 1)) := by ring
    _ = 0 := by simp [h2]

/-- Standard `ZMod 2` dot products on `C⁰`, `C¹`, `C²`. -/
def dot0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (f g : C0 Lx Ly) : ZMod 2 := ∑ v : V2 Lx Ly, f v * g v
def dot1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A B : C1 Lx Ly) : ZMod 2 := ∑ e : E2 Lx Ly, A e * B e
def dot2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (φ ψ : C2 Lx Ly) : ZMod 2 := ∑ p : P2 Lx Ly, φ p * ψ p

lemma dot0_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (f g : C0 Lx Ly) :
    dot0 Lx Ly f g = dot0 Lx Ly g f := Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma dot1_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A B : C1 Lx Ly) :
    dot1 Lx Ly A B = dot1 Lx Ly B A := Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma dot1_add_left (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A B C : C1 Lx Ly) :
    dot1 Lx Ly (A + B) C = dot1 Lx Ly A C + dot1 Lx Ly B C := by
  simp only [dot1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma dot1_add_right (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A B C : C1 Lx Ly) :
    dot1 Lx Ly A (B + C) = dot1 Lx Ly A B + dot1 Lx Ly A C := by
  simp only [dot1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot1_d0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (σ : C0 Lx Ly) (γ : C1 Lx Ly) :
    dot1 Lx Ly (d0 Lx Ly σ) γ = dot0 Lx Ly σ (d0T Lx Ly γ) := by
  simp only [dot1, dot0, Fintype.sum_prod_type, Fin.sum_univ_two]
  change ∑ x : ZMod Lx, ∑ y : ZMod Ly,
      ((σ (x + 1, y) + σ (x, y)) * γ ((x, y), 0) + (σ (x, y + 1) + σ (x, y)) * γ ((x, y), 1)) =
    ∑ x : ZMod Lx, ∑ y : ZMod Ly,
      σ (x, y) * (γ ((x - 1, y), 0) + γ ((x, y), 0) + γ ((x, y - 1), 1) + γ ((x, y), 1))
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  have hx : (∑ x : ZMod Lx, ∑ y : ZMod Ly, σ (x + 1, y) * γ ((x, y), 0)) =
      ∑ x : ZMod Lx, ∑ y : ZMod Ly, σ (x, y) * γ ((x - 1, y), 0) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod Lx)) _ _ fun x => Finset.sum_congr rfl fun y _ => by simp
  have hy : (∑ x : ZMod Lx, ∑ y : ZMod Ly, σ (x, y + 1) * γ ((x, y), 1)) =
      ∑ x : ZMod Lx, ∑ y : ZMod Ly, σ (x, y) * γ ((x, y - 1), 1) :=
    Finset.sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ fun y => by simp
  rw [hx, hy]; ring

lemma dot2_d1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A : C1 Lx Ly) (φ : C2 Lx Ly) :
    dot2 Lx Ly (d1 Lx Ly A) φ = dot1 Lx Ly A (d1T Lx Ly φ) := by
  simp only [dot2, dot1, Fintype.sum_prod_type, Fin.sum_univ_two]
  change ∑ x : ZMod Lx, ∑ y : ZMod Ly,
      (A ((x, y), 0) + A ((x + 1, y), 1) + A ((x, y + 1), 0) + A ((x, y), 1)) * φ (x, y) =
    ∑ x : ZMod Lx, ∑ y : ZMod Ly,
      (A ((x, y), 0) * (φ (x, y) + φ (x, y - 1)) + A ((x, y), 1) * (φ (x, y) + φ (x - 1, y)))
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  have hx : (∑ x : ZMod Lx, ∑ y : ZMod Ly, A ((x + 1, y), 1) * φ (x, y)) =
      ∑ x : ZMod Lx, ∑ y : ZMod Ly, A ((x, y), 1) * φ (x - 1, y) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod Lx)) _ _ fun x => Finset.sum_congr rfl fun y _ => by simp
  have hy : (∑ x : ZMod Lx, ∑ y : ZMod Ly, A ((x, y + 1), 0) * φ (x, y)) =
      ∑ x : ZMod Lx, ∑ y : ZMod Ly, A ((x, y), 0) * φ (x, y - 1) :=
    Finset.sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ fun y => by simp
  rw [hx, hy]; ring

/-! ### 2. Exact Involutive Hodge Star `hodge1` on `C¹(T²)` -/

/-- Edge-level Hodge involution `((x, y), i) ↦ ((-x, -y), swapDir i)` on `E2(Lx, Ly)`. -/
def hodgeEdge (Lx Ly : ℕ) (e : E2 Lx Ly) : E2 Lx Ly := ((-e.1.1, -e.1.2), swapDir e.2)

lemma hodgeEdge_involutive (Lx Ly : ℕ) (e : E2 Lx Ly) : hodgeEdge Lx Ly (hodgeEdge Lx Ly e) = e := by
  rcases e with ⟨⟨x, y⟩, i⟩; simp [hodgeEdge, swapDir_involutive]
lemma hodgeEdge_ne_self (Lx Ly : ℕ) (e : E2 Lx Ly) : hodgeEdge Lx Ly e ≠ e := fun h =>
  swapDir_ne_self e.2 (congrArg Prod.snd h)

/-- Exact involutive 2D Hodge star `hodge1 : C¹(T²) ≃ₗ[ZMod 2] C¹(T²)`. -/
def hodge1 (Lx Ly : ℕ) : C1 Lx Ly ≃ₗ[ZMod 2] C1 Lx Ly where
  toFun A e := A (hodgeEdge Lx Ly e)
  invFun A e := A (hodgeEdge Lx Ly e)
  left_inv A := by ext e; exact congrArg A (hodgeEdge_involutive Lx Ly e)
  right_inv A := by ext e; exact congrArg A (hodgeEdge_involutive Lx Ly e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hodge1_involutive (Lx Ly : ℕ) (A : C1 Lx Ly) : hodge1 Lx Ly (hodge1 Lx Ly A) = A := (hodge1 Lx Ly).left_inv A

lemma d1_hodge1_apply (Lx Ly : ℕ) (γ : C1 Lx Ly) (x : ZMod Lx) (y : ZMod Ly) :
    d1 Lx Ly (hodge1 Lx Ly γ) (x, y) = d0T Lx Ly γ (-x, -y) := by
  change γ ((-x, -y), 1) + γ ((-(x + 1), -y), 0) + γ ((-x, -(y + 1)), 1) + γ ((-x, -y), 0) =
    γ ((-x - 1, -y), 0) + γ ((-x, -y), 0) + γ ((-x, -y - 1), 1) + γ ((-x, -y), 1)
  rw [show -(x + 1) = -x - 1 by ring, show -(y + 1) = -y - 1 by ring]; ring

lemma d1_hodge1_eq_zero_iff (Lx Ly : ℕ) (γ : C1 Lx Ly) :
    d1 Lx Ly (hodge1 Lx Ly γ) = 0 ↔ d0T Lx Ly γ = 0 :=
  ⟨fun h => by ext ⟨x, y⟩; have hxy := congrFun h (-x, -y); rw [d1_hodge1_apply] at hxy; simpa using hxy,
   fun h => by ext ⟨x, y⟩; rw [d1_hodge1_apply, h]; rfl⟩

/-- Exact Hodge-star isomorphism between closed 1-cycles `ker d₀ᵀ` and flat 1-cocycles `ker d₁`. -/
def hodge1KerEquiv (Lx Ly : ℕ) : LinearMap.ker (d0T Lx Ly) ≃ₗ[ZMod 2] LinearMap.ker (d1 Lx Ly) where
  toFun γ := ⟨hodge1 Lx Ly γ.1, (d1_hodge1_eq_zero_iff Lx Ly γ.1).mpr (LinearMap.mem_ker.mp γ.2)⟩
  invFun C := ⟨hodge1 Lx Ly C.1, by rw [LinearMap.mem_ker, ← d1_hodge1_eq_zero_iff, hodge1_involutive]; exact LinearMap.mem_ker.mp C.2⟩
  left_inv γ := Subtype.ext (hodge1_involutive Lx Ly γ.1)
  right_inv C := Subtype.ext (hodge1_involutive Lx Ly C.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hammingWeight_hodge1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A : C1 Lx Ly) :
    hammingWeight (hodge1 Lx Ly A) = hammingWeight A := by
  unfold hammingWeight
  refine Finset.card_bij (fun e _ => hodgeEdge Lx Ly e) ?_ ?_ ?_
  · intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩
  · intro e₁ _ e₂ _ h; rw [← hodgeEdge_involutive Lx Ly e₁, ← hodgeEdge_involutive Lx Ly e₂, h]
  · intro e he; rw [Finset.mem_filter] at he
    refine ⟨hodgeEdge Lx Ly e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hodgeEdge_involutive Lx Ly e⟩
    change A (hodgeEdge Lx Ly (hodgeEdge Lx Ly e)) = 1; rw [hodgeEdge_involutive]; exact he.2

lemma hodge1_self_adjoint (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A B : C1 Lx Ly) :
    dot1 Lx Ly (hodge1 Lx Ly A) B = dot1 Lx Ly A (hodge1 Lx Ly B) := by
  unfold dot1
  let σ : E2 Lx Ly ≃ E2 Lx Ly := ⟨hodgeEdge Lx Ly, hodgeEdge Lx Ly, hodgeEdge_involutive Lx Ly, hodgeEdge_involutive Lx Ly⟩
  refine Fintype.sum_equiv σ _ _ fun e => ?_
  change A (hodgeEdge Lx Ly e) * B e = A (hodgeEdge Lx Ly e) * B (hodgeEdge Lx Ly (hodgeEdge Lx Ly e))
  rw [hodgeEdge_involutive]

lemma dot1_self_hodge1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A : C1 Lx Ly) :
    dot1 Lx Ly A (hodge1 Lx Ly A) = 0 := by
  unfold dot1
  have haux : ∀ s : Finset (E2 Lx Ly), (∀ e ∈ s, hodgeEdge Lx Ly e ∈ s) →
      ∑ e ∈ s, A e * hodge1 Lx Ly A e = 0 := by
    intro s; induction s using Finset.strongInduction with
    | H s ih =>
      intro hs; by_cases he : s = ∅
      · simp [he]
      · obtain ⟨e, hes⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hσe : hodgeEdge Lx Ly e ∈ s.erase e := Finset.mem_erase.mpr ⟨hodgeEdge_ne_self Lx Ly e, hs e hes⟩
        have hss : (s.erase e).erase (hodgeEdge Lx Ly e) ⊂ s := (Finset.erase_ssubset hσe).trans (Finset.erase_ssubset hes)
        have hcl : ∀ b ∈ (s.erase e).erase (hodgeEdge Lx Ly e), hodgeEdge Lx Ly b ∈ (s.erase e).erase (hodgeEdge Lx Ly e) := by
          intro b hb; rw [Finset.mem_erase, Finset.mem_erase] at hb ⊢
          exact ⟨fun h => hb.2.1 (by rw [← hodgeEdge_involutive Lx Ly b, h, hodgeEdge_involutive]),
            fun h => hb.1 (by rw [← hodgeEdge_involutive Lx Ly b, h]), hs b hb.2.2⟩
        have hpair : A e * hodge1 Lx Ly A e = A (hodgeEdge Lx Ly e) * hodge1 Lx Ly A (hodgeEdge Lx Ly e) := by
          change A e * A (hodgeEdge Lx Ly e) = A (hodgeEdge Lx Ly e) * A (hodgeEdge Lx Ly (hodgeEdge Lx Ly e))
          rw [hodgeEdge_involutive, mul_comm]
        rw [← Finset.add_sum_erase s _ hes, ← Finset.add_sum_erase (s.erase e) _ hσe,
          ih _ hss hcl, add_zero, hpair, CharTwo.add_self_eq_zero]
  exact haux Finset.univ (fun _ _ => Finset.mem_univ _)

/-! ### 3. Exact 2D Torus `ℤ₂` Cohomology `H⁰, H¹, H²` and Betti Numbers -/

abbrev H0T2 (Lx Ly : ℕ) := LinearMap.ker (d0 Lx Ly)

def coboundarySubmodule2 (Lx Ly : ℕ) : Submodule (ZMod 2) (LinearMap.ker (d1 Lx Ly)) :=
  (LinearMap.range (d0 Lx Ly)).comap (LinearMap.ker (d1 Lx Ly)).subtype

abbrev H1Quot (Lx Ly : ℕ) := LinearMap.ker (d1 Lx Ly) ⧸ coboundarySubmodule2 Lx Ly
abbrev H2T2 (Lx Ly : ℕ) := C2 Lx Ly ⧸ LinearMap.range (d1 Lx Ly)
abbrev H1T2 := ZMod 2 × ZMod 2

def mkH1 (Lx Ly : ℕ) (A : C1 Lx Ly) (hA : d1 Lx Ly A = 0) : H1Quot Lx Ly := Submodule.Quotient.mk ⟨A, hA⟩

/-- Explicit linear equivalence `H⁰(T²; ℤ₂) ≃ₗ[ZMod 2] ZMod 2`. -/
def h0Equiv2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : H0T2 Lx Ly ≃ₗ[ZMod 2] ZMod 2 where
  toFun σ := σ.1 (0, 0)
  invFun c := ⟨fun _ => c, by rw [LinearMap.mem_ker]; ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> exact CharTwo.add_self_eq_zero c⟩
  left_inv σ := Subtype.ext <| funext fun ⟨x, y⟩ => by
    have h0 : d0 Lx Ly σ.1 = 0 := LinearMap.mem_ker.mp σ.2
    have hstepX : ∀ a b, σ.1 (a + 1, b) = σ.1 (a, b) := fun a b => by
      have h : σ.1 (a + 1, b) + σ.1 (a, b) = 0 := congrFun h0 ((a, b), 0)
      linear_combination h - CharTwo.add_self_eq_zero (σ.1 (a, b))
    have hstepY : ∀ a b, σ.1 (a, b + 1) = σ.1 (a, b) := fun a b => by
      have h : σ.1 (a, b + 1) + σ.1 (a, b) = 0 := congrFun h0 ((a, b), 1)
      linear_combination h - CharTwo.add_self_eq_zero (σ.1 (a, b))
    have hX : ∀ n : ℕ, σ.1 ((n : ZMod Lx), (0 : ZMod Ly)) = σ.1 (0, 0) := fun n => by
      induction n with | zero => simp | succ k ih => rw [Nat.cast_succ, hstepX, ih]
    have hY : ∀ m : ℕ, σ.1 (x, (m : ZMod Ly)) = σ.1 (x, 0) := fun m => by
      induction m with | zero => simp | succ k ih => rw [Nat.cast_succ, hstepY, ih]
    have hxe := hX x.val; rw [ZMod.natCast_zmod_val] at hxe
    have hye := hY y.val; rw [ZMod.natCast_zmod_val] at hye
    exact (hye.trans hxe).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma card_ker_d0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Nat.card (LinearMap.ker (d0 Lx Ly)) = 2 := by
  rw [Nat.card_congr (h0Equiv2 Lx Ly).toEquiv, Nat.card_zmod]

/-- Period map `period1 : C¹(T²) →ₗ[ZMod 2] (ZMod 2 × ZMod 2)` along the two fundamental loops. -/
def period1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : C1 Lx Ly →ₗ[ZMod 2] H1T2 where
  toFun A := (∑ x : ZMod Lx, A ((x, 0), 0), ∑ y : ZMod Ly, A ((0, y), 1))
  map_add' _ _ := Prod.ext Finset.sum_add_distrib Finset.sum_add_distrib
  map_smul' _ _ := Prod.ext (by simp [Finset.mul_sum]) (by simp [Finset.mul_sum])

/-- Canonical 1-cocycle representatives `canon1 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] C¹(T²)`. -/
def canon1 (Lx Ly : ℕ) : H1T2 →ₗ[ZMod 2] C1 Lx Ly where
  toFun c e := match e with
    | ((x, _), ⟨0, _⟩) => if x = -1 then c.1 else 0
    | ((_, y), ⟨1, _⟩) => if y = -1 then c.2 else 0
  map_add' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (dsimp only [Pi.add_apply]; split_ifs <;> simp)
  map_smul' _ _ := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> (dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp)

lemma d1_canon1 (Lx Ly : ℕ) (c : H1T2) : d1 Lx Ly (canon1 Lx Ly c) = 0 := by
  ext ⟨x, y⟩
  change (if x = -1 then c.1 else 0) + (if y = -1 then c.2 else 0) +
    (if x = -1 then c.1 else 0) + (if y = -1 then c.2 else 0) = 0
  have h1 := CharTwo.add_self_eq_zero (if x = -1 then c.1 else 0)
  have h2 := CharTwo.add_self_eq_zero (if y = -1 then c.2 else 0)
  linear_combination h1 + h2

lemma period1_canon1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (c : H1T2) : period1 Lx Ly (canon1 Lx Ly c) = c := by
  ext <;> [change (∑ x : ZMod Lx, if x = -1 then c.1 else 0) = c.1;
           change (∑ y : ZMod Ly, if y = -1 then c.2 else 0) = c.2] <;> simp

lemma period1_d0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (σ : C0 Lx Ly) : period1 Lx Ly (d0 Lx Ly σ) = 0 := by
  ext
  · change (∑ x : ZMod Lx, (σ (x + 1, 0) + σ (x, 0))) = 0
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight (1 : ZMod Lx)) (fun x => σ (x + 1, 0)) (fun x => σ (x, 0)) (fun _ => rfl)]
    exact CharTwo.add_self_eq_zero _
  · change (∑ y : ZMod Ly, (σ (0, y + 1) + σ (0, y))) = 0
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly)) (fun y => σ (0, y + 1)) (fun y => σ (0, y)) (fun _ => rfl)]
    exact CharTwo.add_self_eq_zero _

private lemma sum_fin_val_step {n : ℕ} [NeZero n] (f : ZMod n → ZMod 2)
    (htot : ∑ x : ZMod n, f x = 0) (x : ZMod n) :
    (∑ i : Fin (x + 1).val, f (i : ZMod n)) + (∑ i : Fin x.val, f (i : ZMod n)) = f x := by
  have hlt : x.val < n := x.val_lt
  by_cases hwrap : x.val + 1 < n
  · have hval : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hwrap]
    have hsum : (∑ i : Fin (x + 1).val, f (i : ZMod n)) = (∑ i : Fin x.val, f (i : ZMod n)) + f x := by
      have hc := Fintype.sum_equiv (finCongr hval)
        (fun i : Fin (x + 1).val => f (i : ZMod n)) (fun j : Fin (x.val + 1) => f (j : ZMod n)) (fun _ => rfl)
      rw [hc, Fin.sum_univ_castSucc]; simp
    rw [hsum]; linear_combination CharTwo.add_self_eq_zero (∑ i : Fin x.val, f (i : ZMod n))
  · have hlast : x.val + 1 = n := by omega
    have hx1 : x + 1 = 0 := by
      have h1 : ((x.val + 1 : ℕ) : ZMod n) = (0 : ZMod n) := by rw [hlast]; simp
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h1
    rw [hx1, ZMod.val_zero, Fin.sum_univ_zero, zero_add]
    let eFin : Fin n ≃ ZMod n :=
      ⟨fun i => (i : ZMod n), fun z => ⟨z.val, z.val_lt⟩,
       fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun z => ZMod.natCast_zmod_val z⟩
    have hall : (∑ i : Fin n, f (i : ZMod n)) = 0 := by
      rw [← htot]; exact Fintype.sum_equiv eFin (fun i : Fin n => f (i : ZMod n)) f (fun _ => rfl)
    have hsplit : (∑ i : Fin n, f (i : ZMod n)) = (∑ i : Fin x.val, f (i : ZMod n)) + f x := by
      have hc := Fintype.sum_equiv (finCongr hlast.symm)
        (fun i : Fin n => f (i : ZMod n)) (fun j : Fin (x.val + 1) => f (j : ZMod n)) (fun _ => rfl)
      rw [hc, Fin.sum_univ_castSucc]; simp
    rw [hsplit] at hall; linear_combination hall - CharTwo.add_self_eq_zero (f x)

lemma ker_d1_eq_d0_of_period1_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (A : C1 Lx Ly) (hA : d1 Lx Ly A = 0) (hp : period1 Lx Ly A = 0) :
    ∃ σ : C0 Lx Ly, d0 Lx Ly σ = A := by
  have hp1 : ∑ x : ZMod Lx, A ((x, 0), 0) = 0 := congrArg Prod.fst hp
  have hp2 : ∑ y : ZMod Ly, A ((0, y), 1) = 0 := congrArg Prod.snd hp
  have hcol_step : ∀ x : ZMod Lx, ∑ y : ZMod Ly, A ((x + 1, y), 1) = ∑ y : ZMod Ly, A ((x, y), 1) := fun x => by
    have hsum0 : ∑ y : ZMod Ly, (A ((x, y), 0) + A ((x + 1, y), 1) + A ((x, y + 1), 0) + A ((x, y), 1)) = 0 := by
      have h := Finset.sum_eq_zero (s := (Finset.univ : Finset (ZMod Ly))) (f := fun y => d1 Lx Ly A (x, y)) (by simp [hA])
      exact h
    simp_rw [Finset.sum_add_distrib] at hsum0
    have hshift := Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly))
      (fun y => A ((x, y + 1), 0)) (fun y => A ((x, y), 0)) (fun _ => rfl)
    rw [hshift] at hsum0
    linear_combination hsum0 - CharTwo.add_self_eq_zero (∑ y : ZMod Ly, A ((x, y), 0)) -
      CharTwo.add_self_eq_zero (∑ y : ZMod Ly, A ((x, y), 1))
  have hcol : ∀ x : ZMod Lx, ∑ y : ZMod Ly, A ((x, y), 1) = 0 := fun x => by
    have hnat : ∀ n : ℕ, ∑ y : ZMod Ly, A (((n : ZMod Lx), y), 1) = 0 := fun n => by
      induction n with | zero => simpa using hp2 | succ k ih => rw [Nat.cast_succ, hcol_step, ih]
    simpa [ZMod.natCast_zmod_val] using hnat x.val
  let σ : C0 Lx Ly := fun v =>
    (∑ i : Fin v.1.val, A (((i : ZMod Lx), 0), 0)) + (∑ j : Fin v.2.val, A ((v.1, (j : ZMod Ly)), 1))
  refine ⟨σ, ?_⟩; ext ⟨⟨x, y⟩, i⟩; fin_cases i
  · change ((∑ i : Fin (x + 1).val, A (((i : ZMod Lx), 0), 0)) + ∑ j : Fin y.val, A ((x + 1, (j : ZMod Ly)), 1)) +
      ((∑ i : Fin x.val, A (((i : ZMod Lx), 0), 0)) + ∑ j : Fin y.val, A ((x, (j : ZMod Ly)), 1)) = A ((x, y), 0)
    have hhor := sum_fin_val_step (fun t => A ((t, 0), 0)) hp1 x
    have htele : ∀ m : ℕ, (∑ j : Fin m, (A ((x + 1, (j : ZMod Ly)), 1) + A ((x, (j : ZMod Ly)), 1))) =
        A ((x, 0), 0) + A ((x, (m : ZMod Ly)), 0) := fun m => by
      induction m with
      | zero => simp [CharTwo.add_self_eq_zero]
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
        have hd : A ((x, (k : ZMod Ly)), 0) + A ((x + 1, (k : ZMod Ly)), 1) +
            A ((x, (k : ZMod Ly) + 1), 0) + A ((x, (k : ZMod Ly)), 1) = 0 := congrFun hA (x, (k : ZMod Ly))
        rw [Nat.cast_succ]
        linear_combination hd - CharTwo.add_self_eq_zero (A ((x, (k : ZMod Ly) + 1), 0))
    have hvt := htele y.val; rw [ZMod.natCast_zmod_val, Finset.sum_add_distrib] at hvt
    linear_combination hhor + hvt + CharTwo.add_self_eq_zero (A ((x, 0), 0))
  · change ((∑ i : Fin x.val, A (((i : ZMod Lx), 0), 0)) + ∑ j : Fin (y + 1).val, A ((x, (j : ZMod Ly)), 1)) +
      ((∑ i : Fin x.val, A (((i : ZMod Lx), 0), 0)) + ∑ j : Fin y.val, A ((x, (j : ZMod Ly)), 1)) = A ((x, y), 1)
    linear_combination CharTwo.add_self_eq_zero (∑ i : Fin x.val, A (((i : ZMod Lx), 0), 0)) +
      sum_fin_val_step (fun t => A ((x, t), 1)) (hcol x) y

/-- Exact linear equivalence `H¹(T²; ℤ₂) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)`. -/
def h1QuotEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : H1Quot Lx Ly ≃ₗ[ZMod 2] H1T2 :=
  let toL : H1Quot Lx Ly →ₗ[ZMod 2] H1T2 :=
    Submodule.liftQ (coboundarySubmodule2 Lx Ly)
      ((period1 Lx Ly).comp (LinearMap.ker (d1 Lx Ly)).subtype)
      (by rintro ⟨A, _⟩ ⟨σ, rfl⟩; exact period1_d0 Lx Ly σ)
  let invL : H1T2 →ₗ[ZMod 2] H1Quot Lx Ly :=
    { toFun := fun c => mkH1 Lx Ly (canon1 Lx Ly c) (d1_canon1 Lx Ly c)
      map_add' := fun _ _ => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => by
        change Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk _
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
  LinearEquiv.ofLinearMap toL invL (LinearMap.ext fun c => period1_canon1 Lx Ly c)
    (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun ⟨A, hA⟩ => by
      change Submodule.Quotient.mk (⟨canon1 Lx Ly (period1 Lx Ly A), d1_canon1 Lx Ly _⟩ :
          LinearMap.ker (d1 Lx Ly)) = Submodule.Quotient.mk ⟨A, hA⟩
      rw [Submodule.Quotient.eq]
      change canon1 Lx Ly (period1 Lx Ly A) - A ∈ LinearMap.range (d0 Lx Ly)
      rw [z2fun_sub_eq_add]
      have hd : d1 Lx Ly (canon1 Lx Ly (period1 Lx Ly A) + A) = 0 := by
        rw [map_add, d1_canon1, LinearMap.mem_ker.mp hA, add_zero]
      have hp : period1 Lx Ly (canon1 Lx Ly (period1 Lx Ly A) + A) = 0 := by
        rw [map_add, period1_canon1]; ext <;> exact CharTwo.add_self_eq_zero _
      exact ker_d1_eq_d0_of_period1_zero Lx Ly _ hd hp)

noncomputable instance instFintypeH1Quot (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Fintype (H1Quot Lx Ly) :=
  Fintype.ofEquiv H1T2 (h1QuotEquiv Lx Ly).symm.toEquiv

lemma card_H1Quot (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Fintype.card (H1Quot Lx Ly) = 4 := by
  rw [Fintype.card_congr (h1QuotEquiv Lx Ly).toEquiv]; decide

/-- Top-degree period map `period2 : C²(T²) →ₗ[ZMod 2] ZMod 2`. -/
def period2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : C2 Lx Ly →ₗ[ZMod 2] ZMod 2 where
  toFun φ := ∑ p : P2 Lx Ly, φ p
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

private lemma period2_d1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (A : C1 Lx Ly) :
    period2 Lx Ly (d1 Lx Ly A) = 0 := by
  have h1 : period2 Lx Ly (d1 Lx Ly A) = dot2 Lx Ly (d1 Lx Ly A) (fun _ => 1) := by simp [period2, dot2]
  rw [h1, dot2_d1]
  have hd1T : d1T Lx Ly (fun _ => 1) = 0 := by ext ⟨⟨x, y⟩, i⟩; fin_cases i <;> exact CharTwo.add_self_eq_zero 1
  simp [dot1, hd1T]

/-- Explicit linear equivalence `H²(T²; ℤ₂) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def h2Equiv2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : H2T2 Lx Ly ≃ₗ[ZMod 2] ZMod 2 := by
  have hVpos : 1 ≤ Lx * Ly := Nat.mul_pos (NeZero.pos Lx) (NeZero.pos Ly)
  have hr0 := LinearMap.finrank_range_add_finrank_ker (d0 Lx Ly)
  have hC0 : Module.finrank (ZMod 2) (C0 Lx Ly) = Lx * Ly := by rw [Module.finrank_pi, card_V2]
  have hb0 : Module.finrank (ZMod 2) (LinearMap.ker (d0 Lx Ly)) = 1 := by
    rw [(h0Equiv2 Lx Ly).finrank_eq, Module.finrank_self]
  have hle0 : LinearMap.range (d0 Lx Ly) ≤ LinearMap.ker (d1 Lx Ly) := by
    rintro _ ⟨σ, rfl⟩; exact congrFun (congrArg DFunLike.coe (d1_comp_d0 Lx Ly)) σ
  have hsub : Module.finrank (ZMod 2) (coboundarySubmodule2 Lx Ly) =
      Module.finrank (ZMod 2) (LinearMap.range (d0 Lx Ly)) :=
    LinearEquiv.finrank_eq ⟨⟨⟨fun x => ⟨x.1.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun y => ⟨⟨y.1, hle0 y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hq1 := Submodule.finrank_quotient_add_finrank (coboundarySubmodule2 Lx Ly)
  have hb1 : Module.finrank (ZMod 2) (LinearMap.ker (d1 Lx Ly) ⧸ coboundarySubmodule2 Lx Ly) = 2 := by
    rw [(h1QuotEquiv Lx Ly).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hr1 := LinearMap.finrank_range_add_finrank_ker (d1 Lx Ly)
  have hC1 : Module.finrank (ZMod 2) (C1 Lx Ly) = 2 * (Lx * Ly) := by rw [Module.finrank_pi, card_E2]
  rw [hC0, hb0] at hr0; rw [hb1, hsub] at hq1; rw [hC1] at hr1
  have him1 : Module.finrank (ZMod 2) (LinearMap.range (d1 Lx Ly)) = Lx * Ly - 1 := by omega
  have hsurj : Function.Surjective (period2 Lx Ly) := fun c => ⟨Pi.single (0, 0) c, by simp [period2]⟩
  have hr2 := LinearMap.finrank_range_add_finrank_ker (period2 Lx Ly)
  have hC2 : Module.finrank (ZMod 2) (C2 Lx Ly) = Lx * Ly := by rw [Module.finrank_pi, card_P2]
  have hr2_eq : Module.finrank (ZMod 2) (LinearMap.range (period2 Lx Ly)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  rw [hC2, hr2_eq] at hr2
  have hker2 : Module.finrank (ZMod 2) (LinearMap.ker (period2 Lx Ly)) = Lx * Ly - 1 := by omega
  have hle1 : LinearMap.range (d1 Lx Ly) ≤ LinearMap.ker (period2 Lx Ly) := by rintro _ ⟨A, rfl⟩; exact period2_d1 Lx Ly A
  have heq : LinearMap.range (d1 Lx Ly) = LinearMap.ker (period2 Lx Ly) :=
    Submodule.eq_of_le_of_finrank_eq hle1 (him1.trans hker2.symm)
  exact (Submodule.quotEquivOfEq _ _ heq).trans ((period2 Lx Ly).quotKerEquivOfSurjective hsurj)

/-- **Exact Betti Numbers `(b₀, b₁, b₂) = (1, 2, 1)` and Euler Characteristic `0` of `T²(Lx, Ly)`.** -/
theorem betti_T2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank (ZMod 2) (H0T2 Lx Ly) = 1 ∧ Module.finrank (ZMod 2) (H1Quot Lx Ly) = 2 ∧
    Module.finrank (ZMod 2) (H2T2 Lx Ly) = 1 ∧ Fintype.card (H1Quot Lx Ly) = 4 ∧
    ((Module.finrank (ZMod 2) (H0T2 Lx Ly) : ℤ) - Module.finrank (ZMod 2) (H1Quot Lx Ly) +
      Module.finrank (ZMod 2) (H2T2 Lx Ly) = 0) := by
  have b0 : Module.finrank (ZMod 2) (H0T2 Lx Ly) = 1 := by rw [(h0Equiv2 Lx Ly).finrank_eq, Module.finrank_self]
  have b1 : Module.finrank (ZMod 2) (H1Quot Lx Ly) = 2 := by rw [(h1QuotEquiv Lx Ly).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have b2 : Module.finrank (ZMod 2) (H2T2 Lx Ly) = 1 := by rw [(h2Equiv2 Lx Ly).finrank_eq, Module.finrank_self]
  exact ⟨b0, b1, b2, card_H1Quot Lx Ly, by omega⟩

/-! ### 4. Nondegenerate Poincaré Intersection Pairing on `H¹(T²; ℤ₂)` -/

/-- Exact symplectic Poincaré intersection pairing on `H¹(T²; ℤ₂) ≃ ZMod 2 × ZMod 2`. -/
def t2Pairing (a b : H1T2) : ZMod 2 := a.1 * b.2 + a.2 * b.1

lemma t2Pairing_symm (a b : H1T2) : t2Pairing a b = t2Pairing b a := by unfold t2Pairing; ring
lemma t2Pairing_self (a : H1T2) : t2Pairing a a = 0 := by unfold t2Pairing; rw [mul_comm a.2 a.1]; exact CharTwo.add_self_eq_zero _
lemma t2Pairing_add_left (a b c : H1T2) : t2Pairing (a + b) c = t2Pairing a c + t2Pairing b c := by
  simp only [t2Pairing, Prod.fst_add, Prod.snd_add]; ring
lemma t2Pairing_add_right (a b c : H1T2) : t2Pairing a (b + c) = t2Pairing a b + t2Pairing a c := by
  simp only [t2Pairing, Prod.fst_add, Prod.snd_add]; ring
lemma t2Pairing_nondegenerate {a : H1T2} (ha : ∀ b : H1T2, t2Pairing a b = 0) : a = 0 := by
  rcases a with ⟨a₁, a₂⟩; have h1 := ha (0, 1); have h2 := ha (1, 0); simp [t2Pairing] at h1 h2; exact Prod.ext h1 h2

private lemma dot1_d0_hodge1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (σ : C0 Lx Ly) (B : C1 Lx Ly) (hB : d1 Lx Ly B = 0) : dot1 Lx Ly (d0 Lx Ly σ) (hodge1 Lx Ly B) = 0 := by
  rw [dot1_d0]
  have hd0T : d0T Lx Ly (hodge1 Lx Ly B) = 0 := by rw [← d1_hodge1_eq_zero_iff, hodge1_involutive]; exact hB
  simp [dot0, hd0T]

/-- Exact Poincaré intersection pairing on the cohomology quotient `H¹(T²; ℤ₂)`. -/
def h1QuotPairing (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    H1Quot Lx Ly →ₗ[ZMod 2] H1Quot Lx Ly →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (coboundarySubmodule2 Lx Ly)
    { toFun := fun A =>
        Submodule.liftQ (coboundarySubmodule2 Lx Ly)
          { toFun := fun B => dot1 Lx Ly A.1 (hodge1 Lx Ly B.1)
            map_add' := fun _ _ => by simp [map_add, dot1_add_right]
            map_smul' := fun r B => by
              simp only [Submodule.coe_smul_of_tower, map_smul, dot1, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
          (by rintro ⟨B, _⟩ ⟨σ, rfl⟩; change dot1 Lx Ly A.1 (hodge1 Lx Ly (d0 Lx Ly σ)) = 0
              rw [← hodge1_self_adjoint, dot1_comm]; exact dot1_d0_hodge1 Lx Ly σ A.1 (LinearMap.mem_ker.mp A.2))
      map_add' := fun A₁ A₂ => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B =>
        dot1_add_left Lx Ly A₁.1 A₂.1 (hodge1 Lx Ly B.1)
      map_smul' := fun r A => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B => by
        change dot1 Lx Ly (r • A.1) (hodge1 Lx Ly B.1) = r * dot1 Lx Ly A.1 (hodge1 Lx Ly B.1)
        simp only [dot1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    (by rintro ⟨A, _⟩ ⟨σ, rfl⟩
        exact LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun B =>
          dot1_d0_hodge1 Lx Ly σ B.1 (LinearMap.mem_ker.mp B.2))

@[simp] lemma h1QuotPairing_mk (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (A B : C1 Lx Ly) (hA : d1 Lx Ly A = 0) (hB : d1 Lx Ly B = 0) :
    h1QuotPairing Lx Ly (mkH1 Lx Ly A hA) (mkH1 Lx Ly B hB) = dot1 Lx Ly A (hodge1 Lx Ly B) := rfl

lemma h1QuotPairing_eq_t2Pairing (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (x y : H1Quot Lx Ly) :
    h1QuotPairing Lx Ly x y = t2Pairing (h1QuotEquiv Lx Ly x) (h1QuotEquiv Lx Ly y) := by
  have hcan : ∀ a b : H1T2, dot1 Lx Ly (canon1 Lx Ly a) (hodge1 Lx Ly (canon1 Lx Ly b)) = t2Pairing a b := fun a b => by
    simp only [dot1, Fintype.sum_prod_type, Fin.sum_univ_two, hodge1, hodgeEdge,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, swapDir_zero, swapDir_one]
    change ∑ x : ZMod Lx, ∑ y : ZMod Ly,
        ((if x = -1 then a.1 else 0) * (if -y = -1 then b.2 else 0) +
          (if y = -1 then a.2 else 0) * (if -x = -1 then b.1 else 0)) = a.1 * b.2 + a.2 * b.1
    simp_rw [Finset.sum_add_distrib, neg_eq_iff_eq_neg, neg_neg]; congr 1
    · rw [Finset.sum_eq_single (-1 : ZMod Lx)]
      · rw [Finset.sum_eq_single (1 : ZMod Ly)]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (1 : ZMod Lx)]
      · rw [Finset.sum_eq_single (-1 : ZMod Ly)]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hx : x = (h1QuotEquiv Lx Ly).symm (h1QuotEquiv Lx Ly x) := ((h1QuotEquiv Lx Ly).symm_apply_apply x).symm
  have hy : y = (h1QuotEquiv Lx Ly).symm (h1QuotEquiv Lx Ly y) := ((h1QuotEquiv Lx Ly).symm_apply_apply y).symm
  conv_lhs => rw [hx, hy]
  exact hcan (h1QuotEquiv Lx Ly x) (h1QuotEquiv Lx Ly y)

end EverythingIsALie.LatticeGauge.Ising2DDuality
