/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.E8AdjointRepBridge
import EverythingIsALie.CompactLie.E8.TorusOrthogonality

/-!
# Concrete `E₈` Root System, Chevalley 2-Cocycle, and Complex Chevalley Lie Algebra `E8C`

Algebraic foundation for the compact real Lie algebra `e₈^{comp}` and compact group `CompactE8`:
1. Exact `E₈` root system (`240` roots), integer root pairing `rootDot`, and root-sum
   classification `α + β ∈ Φ ↔ ⟨α, β⟩ = -1`.
2. Upper-triangular bilinear form `e8Bilin` (`B + Bᵀ = CartanMatrix.E₈`) and Chevalley 2-cocycle
   `e8EpsZ(a, b) = (-1)^{B(a, b)} ∈ {±1}` with bimultiplicativity, skew-symmetry on root sums,
   and cyclic invariance.
3. Concrete 248-dimensional complex Chevalley Lie algebra `E8C = ℂ⁸ × (Φ → ℂ)` with bilinear
   bracket `e8CBracket`, ad-invariant bilinear form `e8CForm`, conceptual Jacobi identity, and
   compact anti-linear involution `e8Conj`.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
noncomputable section

abbrev E8Root := E8SubIdx 8

instance instDecidablePredIsE8Vec : DecidablePred isE8Vec := fun v =>
  inferInstanceAs (Decidable (dotZ v v = 8 ∧ (∀ i : Fin 8, v i % 2 = v 0 % 2) ∧ 4 ∣ ∑ i : Fin 8, v i))

/-! ### 1. `E₈` Roots, Coordinates, and Root-Sum Classification -/

lemma isE8Vec_neg {v : Fin 8 → ℤ} (hv : isE8Vec v) : isE8Vec (-v) :=
  ⟨by simpa [dotZ] using hv.1, fun i => by have := hv.2.1 i; simp only [Pi.neg_apply]; omega,
   by simpa [Finset.sum_neg_distrib] using dvd_neg.mpr hv.2.2⟩

def negE8Root (α : E8Root) : E8Root := ⟨-α.1, isE8Vec_neg α.2.1, trivial⟩
@[simp] lemma negE8Root_val (α : E8Root) : (negE8Root α).1 = -α.1 := rfl
@[simp] lemma negE8Root_negE8Root (α : E8Root) : negE8Root (negE8Root α) = α := Subtype.ext (neg_neg α.1)
def negE8RootEquiv : E8Root ≃ E8Root := ⟨negE8Root, negE8Root, negE8Root_negE8Root, negE8Root_negE8Root⟩
@[simp] lemma negE8RootEquiv_apply (α : E8Root) : negE8RootEquiv α = negE8Root α := rfl

lemma e8Vec_ne_zero {v : Fin 8 → ℤ} (hv : isE8Vec v) : v ≠ 0 := fun h0 => by have h := hv.1; simp [h0, dotZ] at h

lemma e8CoordsZ_unique {v c : Fin 8 → ℤ} (hv : isE8Vec v) (h : v = ∑ k : Fin 8, c k • e8SimpleVec k) :
    e8CoordsZ v = c := by
  have hq : ∑ k : Fin 8, ((e8CoordsZ v k - c k : ℤ) : ℚ) • halfVec ℚ (e8SimpleVec k) = 0 := by
    funext i; have h1 := congrFun (e8_decomp_Z hv) i; have h2 := congrFun h i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, halfVec, Int.cast_sub] at h1 h2 ⊢
    have hdiff : ∑ k : Fin 8, ((e8CoordsZ v k - c k : ℤ) : ℚ) * (e8SimpleVec k i : ℚ) = 0 := by
      have hz : ∑ k : Fin 8, (e8CoordsZ v k - c k) * e8SimpleVec k i = 0 := by simp only [sub_mul, Finset.sum_sub_distrib]; omega
      exact_mod_cast hz
    calc ∑ k : Fin 8, ((e8CoordsZ v k : ℚ) - (c k : ℚ)) * ((e8SimpleVec k i : ℚ) / 2)
        = (∑ k : Fin 8, ((e8CoordsZ v k - c k : ℤ) : ℚ) * (e8SimpleVec k i : ℚ)) / 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      _ = 0 := by rw [hdiff, zero_div]
  funext k; exact sub_eq_zero.mp (Int.cast_injective (α := ℚ) (Fintype.linearIndependent_iff.mp (e8_simple_linIndep_K ℚ) _ hq k))

lemma e8CoordsZ_neg {v : Fin 8 → ℤ} (hv : isE8Vec v) : e8CoordsZ (-v) = -e8CoordsZ v :=
  e8CoordsZ_unique (isE8Vec_neg hv) <| by
    conv_lhs => rw [e8_decomp_Z hv]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp

lemma e8CoordsZ_add {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) (huv : isE8Vec (u + v)) :
    e8CoordsZ (u + v) = e8CoordsZ u + e8CoordsZ v :=
  e8CoordsZ_unique huv <| by
    conv_lhs => rw [e8_decomp_Z hu, e8_decomp_Z hv]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply, add_smul]

lemma e8CoordsZ_ne_zero {v : Fin 8 → ℤ} (hv : isE8Vec v) : e8CoordsZ v ≠ 0 := fun h0 =>
  e8Vec_ne_zero hv <| by rw [e8_decomp_Z hv, h0]; simp

def rootDot (α β : E8Root) : ℤ := dotZ α.1 β.1 / 4
lemma four_mul_rootDot (α β : E8Root) : 4 * rootDot α β = dotZ α.1 β.1 := Int.mul_ediv_cancel' (four_dvd_dotZ_of_isE8Vec α.2.1 β.2.1)
lemma rootDot_comm (α β : E8Root) : rootDot α β = rootDot β α := by simp only [rootDot, show dotZ α.1 β.1 = dotZ β.1 α.1 by simp [dotZ, mul_comm]]
lemma rootDot_self (α : E8Root) : rootDot α α = 2 := by rw [rootDot, α.2.1.1]; rfl
lemma rootDot_neg_left (α β : E8Root) : rootDot (negE8Root α) β = -rootDot α β := by
  have h1 := four_mul_rootDot (negE8Root α) β; have h2 := four_mul_rootDot α β
  have h3 : dotZ (-α.1) β.1 = -dotZ α.1 β.1 := by simp [dotZ, Finset.sum_neg_distrib]
  change 4 * rootDot (negE8Root α) β = dotZ (-α.1) β.1 at h1; omega
lemma rootDot_neg_right (α β : E8Root) : rootDot α (negE8Root β) = -rootDot α β := by rw [rootDot_comm, rootDot_neg_left, rootDot_comm]

private lemma dotZ_add (u v : Fin 8 → ℤ) : dotZ (u + v) (u + v) = dotZ u u + 2 * dotZ u v + dotZ v v := by
  simp only [dotZ, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma dotZ_sub (u v : Fin 8 → ℤ) : dotZ (u - v) (u - v) = dotZ u u - 2 * dotZ u v + dotZ v v := by
  simp only [dotZ, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma dotZ_eq_zero_iff (u : Fin 8 → ℤ) : dotZ u u = 0 ↔ u = 0 :=
  ⟨fun h => funext fun i => mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h i (Finset.mem_univ i)), fun h => by simp [h, dotZ]⟩

lemma rootDot_bounds (α β : E8Root) : -2 ≤ rootDot α β ∧ rootDot α β ≤ 2 := by
  have h1 : 0 ≤ dotZ (α.1 + β.1) (α.1 + β.1) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : 0 ≤ dotZ (α.1 - β.1) (α.1 - β.1) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotZ_add, α.2.1.1, β.2.1.1, ← four_mul_rootDot] at h1; rw [dotZ_sub, α.2.1.1, β.2.1.1, ← four_mul_rootDot] at h2; omega
lemma rootDot_eq_two_iff (α β : E8Root) : rootDot α β = 2 ↔ α = β :=
  ⟨fun h => Subtype.ext <| sub_eq_zero.mp <| (dotZ_eq_zero_iff _).mp <| by rw [dotZ_sub, α.2.1.1, β.2.1.1, ← four_mul_rootDot, h]; norm_num, fun h => h ▸ rootDot_self α⟩
lemma rootDot_eq_neg_two_iff (α β : E8Root) : rootDot α β = -2 ↔ α = negE8Root β := by rw [← neg_eq_iff_eq_neg, ← rootDot_neg_right, rootDot_eq_two_iff]
lemma isE8Vec_add_iff (α β : E8Root) : isE8Vec (α.1 + β.1) ↔ rootDot α β = -1 :=
  ⟨fun h => by have hd := h.1; rw [dotZ_add, α.2.1.1, β.2.1.1, ← four_mul_rootDot] at hd; omega,
   fun h => ⟨by rw [dotZ_add, α.2.1.1, β.2.1.1, ← four_mul_rootDot, h]; norm_num,
     fun i => by have ha := α.2.1.2.1 i; have hb := β.2.1.2.1 i; simp only [Pi.add_apply]; omega,
     by simpa [Finset.sum_add_distrib] using dvd_add α.2.1.2.2 β.2.1.2.2⟩⟩

/-! ### 2. Upper-Triangular Bilinear Form `e8Bilin` and Chevalley 2-Cocycle `e8EpsZ` -/

def e8BilinMat : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 1 else if i < j then CompactE8.e8Cartan i j else 0
def e8Bilin (a b : Fin 8 → ℤ) : ℤ := a ⬝ᵥ (e8BilinMat *ᵥ b)
def e8EpsZ (a b : Fin 8 → ℤ) : ℤ := if e8Bilin a b % 2 = 0 then 1 else -1

private lemma e8BilinMat_add_transpose : e8BilinMat + e8BilinMatᵀ = CompactE8.e8Cartan := by decide
private lemma dotZ_simpleVec_eq_cartan (i j : Fin 8) : dotZ (e8SimpleVec i) (e8SimpleVec j) = 4 * CompactE8.e8Cartan i j := by fin_cases i <;> fin_cases j <;> decide
lemma e8Bilin_symm (a b : Fin 8 → ℤ) : e8Bilin a b + e8Bilin b a = a ⬝ᵥ (CompactE8.e8Cartan *ᵥ b) := by
  have hba : e8Bilin b a = a ⬝ᵥ (e8BilinMatᵀ *ᵥ b) := by rw [e8Bilin, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hba, e8Bilin, ← dotProduct_add, ← Matrix.add_mulVec, e8BilinMat_add_transpose]

lemma e8CoordsZ_cartan_dot (α β : E8Root) : e8CoordsZ α.1 ⬝ᵥ (CompactE8.e8Cartan *ᵥ e8CoordsZ β.1) = rootDot α β := by
  have h4 : 4 * (e8CoordsZ α.1 ⬝ᵥ (CompactE8.e8Cartan *ᵥ e8CoordsZ β.1)) = dotZ α.1 β.1 := by
    conv_rhs => rw [e8_decomp_Z α.2.1, e8_decomp_Z β.2.1]
    simp only [dotZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    calc 4 * (e8CoordsZ α.1 ⬝ᵥ (CompactE8.e8Cartan *ᵥ e8CoordsZ β.1))
        = ∑ i : Fin 8, ∑ j : Fin 8, e8CoordsZ α.1 i * (e8CoordsZ β.1 j * (4 * CompactE8.e8Cartan i j)) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ t : Fin 8, (e8CoordsZ α.1 i * e8SimpleVec i t) * (e8CoordsZ β.1 j * e8SimpleVec j t) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [← dotZ_simpleVec_eq_cartan i j, dotZ, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i : Fin 8, ∑ t : Fin 8, ∑ j : Fin 8, (e8CoordsZ α.1 i * e8SimpleVec i t) * (e8CoordsZ β.1 j * e8SimpleVec j t) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, (e8CoordsZ α.1 i * e8SimpleVec i t) * (e8CoordsZ β.1 j * e8SimpleVec j t) := Finset.sum_comm
      _ = ∑ t : Fin 8, ∑ j : Fin 8, ∑ i : Fin 8, (e8CoordsZ α.1 i * e8SimpleVec i t) * (e8CoordsZ β.1 j * e8SimpleVec j t) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h := four_mul_rootDot α β; omega

private lemma parity_sign_add (m n : ℤ) : (if (m + n) % 2 = 0 then (1 : ℤ) else -1) = (if m % 2 = 0 then 1 else -1) * (if n % 2 = 0 then 1 else -1) := by split_ifs <;> omega
lemma e8EpsZ_add_left (a₁ a₂ b : Fin 8 → ℤ) : e8EpsZ (a₁ + a₂) b = e8EpsZ a₁ b * e8EpsZ a₂ b := by simp only [e8EpsZ, e8Bilin, add_dotProduct]; exact parity_sign_add _ _
lemma e8EpsZ_add_right (a b₁ b₂ : Fin 8 → ℤ) : e8EpsZ a (b₁ + b₂) = e8EpsZ a b₁ * e8EpsZ a b₂ := by simp only [e8EpsZ, e8Bilin, Matrix.mulVec_add, dotProduct_add]; exact parity_sign_add _ _
lemma e8EpsZ_neg_left (a b : Fin 8 → ℤ) : e8EpsZ (-a) b = e8EpsZ a b := by simp only [e8EpsZ, e8Bilin, neg_dotProduct]; split_ifs <;> omega
lemma e8EpsZ_neg_right (a b : Fin 8 → ℤ) : e8EpsZ a (-b) = e8EpsZ a b := by simp only [e8EpsZ, e8Bilin, Matrix.mulVec_neg, dotProduct_neg]; split_ifs <;> omega
lemma e8EpsZ_sq (a b : Fin 8 → ℤ) : e8EpsZ a b * e8EpsZ a b = 1 := by simp only [e8EpsZ]; split_ifs <;> norm_num
lemma e8EpsZ_self_root (α : E8Root) : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ α.1) = -1 := by
  have hs := e8Bilin_symm (e8CoordsZ α.1) (e8CoordsZ α.1); rw [e8CoordsZ_cartan_dot, rootDot_self] at hs
  simp only [e8EpsZ]; rw [show e8Bilin (e8CoordsZ α.1) (e8CoordsZ α.1) = 1 by omega]; decide
lemma e8EpsZ_skew_of_odd {α β : E8Root} (hodd : rootDot α β % 2 ≠ 0) : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) = -e8EpsZ (e8CoordsZ β.1) (e8CoordsZ α.1) := by
  have hs := e8Bilin_symm (e8CoordsZ α.1) (e8CoordsZ β.1); rw [e8CoordsZ_cartan_dot] at hs; simp only [e8EpsZ]; split_ifs <;> omega
lemma e8EpsZ_comm_of_even {α β : E8Root} (heven : rootDot α β % 2 = 0) : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) = e8EpsZ (e8CoordsZ β.1) (e8CoordsZ α.1) := by
  have hs := e8Bilin_symm (e8CoordsZ α.1) (e8CoordsZ β.1); rw [e8CoordsZ_cartan_dot] at hs; simp only [e8EpsZ]; split_ifs <;> omega
private lemma e8EpsZ_cyclic {α β γ : E8Root} (h : γ.1 = α.1 + β.1) : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) = e8EpsZ (e8CoordsZ β.1) (e8CoordsZ (negE8Root γ).1) := by
  have hdot : rootDot α β = -1 := (isE8Vec_add_iff α β).mp (h ▸ γ.2.1)
  have hcγ : e8CoordsZ γ.1 = e8CoordsZ α.1 + e8CoordsZ β.1 := h ▸ e8CoordsZ_add α.2.1 β.2.1 (h ▸ γ.2.1)
  rw [negE8Root_val, e8CoordsZ_neg γ.2.1, e8EpsZ_neg_right, hcγ, e8EpsZ_add_right, e8EpsZ_self_root, e8EpsZ_skew_of_odd (by omega)]; ring

/-! ### 3. Complex Chevalley Lie Algebra `E8C`, Invariant Form, Jacobi Identity, and Compact Involution -/

abbrev E8C := (Fin 8 → ℂ) × (E8Root → ℂ)
def e8CBracket (X Y : E8C) : E8C :=
  (fun i => -∑ α : E8Root, X.2 α * Y.2 (negE8Root α) * halfVec ℂ α.1 i,
   fun γ => (∑ i : Fin 8, halfVec ℂ γ.1 i * X.1 i) * Y.2 γ - (∑ i : Fin 8, halfVec ℂ γ.1 i * Y.1 i) * X.2 γ +
            ∑ α : E8Root, if h : isE8Vec (γ.1 - α.1) then
              (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨γ.1 - α.1, h, trivial⟩ else 0)
def e8CForm (X Y : E8C) : ℂ := (∑ i : Fin 8, X.1 i * Y.1 i) - ∑ α : E8Root, X.2 α * Y.2 (negE8Root α)
def e8Conj (X : E8C) : E8C := (fun i => -star (X.1 i), fun α => star (X.2 (negE8Root α)))
def e8CH (k : Fin 8) : E8C := (Pi.single k 1, 0)
def e8CE (α : E8Root) : E8C := (0, Pi.single α 1)

lemma e8CBracket_add_left (X₁ X₂ Y : E8C) : e8CBracket (X₁ + X₂) Y = e8CBracket X₁ Y + e8CBracket X₂ Y := by
  ext i
  · simp only [e8CBracket, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
  · simp only [e8CBracket, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have h1 : (∑ k : Fin 8, halfVec ℂ i.1 k * (X₁.1 k + X₂.1 k)) * Y.2 i =
        (∑ k : Fin 8, halfVec ℂ i.1 k * X₁.1 k) * Y.2 i + (∑ k : Fin 8, halfVec ℂ i.1 k * X₂.1 k) * Y.2 i := by simp only [mul_add, Finset.sum_add_distrib, add_mul]
    have h2 : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (X₁.2 α + X₂.2 α) * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0) =
        (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X₁.2 α * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0) +
        (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X₂.2 α * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, h2]; ring

lemma e8CBracket_add_right (X Y₁ Y₂ : E8C) : e8CBracket X (Y₁ + Y₂) = e8CBracket X Y₁ + e8CBracket X Y₂ := by
  ext i
  · simp only [e8CBracket, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, neg_add]
  · simp only [e8CBracket, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have h1 : (∑ k : Fin 8, halfVec ℂ i.1 k * (Y₁.1 k + Y₂.1 k)) * X.2 i =
        (∑ k : Fin 8, halfVec ℂ i.1 k * Y₁.1 k) * X.2 i + (∑ k : Fin 8, halfVec ℂ i.1 k * Y₂.1 k) * X.2 i := by simp only [mul_add, Finset.sum_add_distrib, add_mul]
    have h2 : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * (Y₁.2 ⟨i.1 - α.1, h, trivial⟩ + Y₂.2 ⟨i.1 - α.1, h, trivial⟩) else 0) =
        (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * Y₁.2 ⟨i.1 - α.1, h, trivial⟩ else 0) +
        (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * Y₂.2 ⟨i.1 - α.1, h, trivial⟩ else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, h2]; ring

lemma e8CBracket_smul_left (c : ℂ) (X Y : E8C) : e8CBracket (c • X) Y = c • e8CBracket X Y := by
  ext i
  · simp only [e8CBracket, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [e8CBracket, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ k : Fin 8, halfVec ℂ i.1 k * (c * X.1 k)) * Y.2 i = c * ((∑ k : Fin 8, halfVec ℂ i.1 k * X.1 k) * Y.2 i) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (c * X.2 α) * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0) =
        c * ∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, h2]; ring

lemma e8CBracket_smul_right (c : ℂ) (X Y : E8C) : e8CBracket X (c • Y) = c • e8CBracket X Y := by
  ext i
  · simp only [e8CBracket, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [e8CBracket, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ k : Fin 8, halfVec ℂ i.1 k * (c * Y.1 k)) * X.2 i = c * ((∑ k : Fin 8, halfVec ℂ i.1 k * Y.1 k) * X.2 i) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * (c * Y.2 ⟨i.1 - α.1, h, trivial⟩) else 0) =
        c * ∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨i.1 - α.1, h, trivial⟩ else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, h2]; ring

@[simp] lemma e8CBracket_zero_left (Y : E8C) : e8CBracket 0 Y = 0 := by simpa using e8CBracket_smul_left 0 0 Y
@[simp] lemma e8CBracket_zero_right (X : E8C) : e8CBracket X 0 = 0 := by simpa using e8CBracket_smul_right 0 X 0

private lemma e8CBracket_rr_skew (x y : E8Root → ℂ) (γ : E8Root) :
    (∑ α : E8Root, if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * x α * y ⟨γ.1 - α.1, h, trivial⟩ else 0) =
    -(∑ α : E8Root, if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * y α * x ⟨γ.1 - α.1, h, trivial⟩ else 0) := by
  let S : Finset E8Root := Finset.univ.filter fun α => isE8Vec (γ.1 - α.1)
  have hf (f g : E8Root → ℂ) : (∑ α : E8Root, if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * f α * g ⟨γ.1 - α.1, h, trivial⟩ else 0) =
      ∑ α ∈ S, if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * f α * g ⟨γ.1 - α.1, h, trivial⟩ else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hf x y, hf y x, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun α hα => ⟨γ.1 - α.1, (Finset.mem_filter.mp hα).2, trivial⟩)
    (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using α.2.1⟩)
    (fun _ _ _ _ h => Subtype.ext (sub_right_inj.mp (congrArg Subtype.val h)))
    (fun β hβ => ⟨⟨γ.1 - β.1, (Finset.mem_filter.mp hβ).2, trivial⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using β.2.1⟩, Subtype.ext (by simp)⟩)
    fun α hα => ?_
  have h1 : isE8Vec (γ.1 - α.1) := (Finset.mem_filter.mp hα).2
  let β : E8Root := ⟨γ.1 - α.1, h1, trivial⟩
  have h2 : isE8Vec (γ.1 - β.1) := by simpa [β] using α.2.1
  have hαβ : rootDot α β = -1 := (isE8Vec_add_iff α β).mp (by simpa [β] using γ.2.1)
  have hskew : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) = -e8EpsZ (e8CoordsZ β.1) (e8CoordsZ α.1) := e8EpsZ_skew_of_odd (by omega)
  rw [dif_pos h1, dif_pos h2, show (⟨γ.1 - β.1, h2, trivial⟩ : E8Root) = α from Subtype.ext (by simp [β]), show γ.1 - β.1 = α.1 by simp [β]]
  change (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) * x α * y β = -((e8EpsZ (e8CoordsZ β.1) (e8CoordsZ α.1) : ℂ) * y β * x α)
  rw [hskew]; push_cast; ring

theorem e8CBracket_skew (X Y : E8C) : e8CBracket X Y = -e8CBracket Y X := by
  ext i
  · simp only [e8CBracket, Prod.fst_neg, Pi.neg_apply, neg_neg]
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp negE8RootEquiv]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [negE8RootEquiv_apply, negE8Root_negE8Root, negE8Root_val, halfVec, Pi.neg_apply, Int.cast_neg, neg_div]; ring
  · simp only [e8CBracket, Prod.snd_neg, Pi.neg_apply]; rw [e8CBracket_rr_skew]; ring

lemma e8CBracket_self (X : E8C) : e8CBracket X X = 0 := by
  have h := e8CBracket_skew X X; ext i
  · show (e8CBracket X X).1 i = 0; have hi := congrFun (congrArg Prod.fst h) i; simp only [Prod.fst_neg, Pi.neg_apply] at hi; linear_combination hi / 2
  · show (e8CBracket X X).2 i = 0; have hi := congrFun (congrArg Prod.snd h) i; simp only [Prod.snd_neg, Pi.neg_apply] at hi; linear_combination hi / 2

theorem e8CForm_bracket (X Y Z : E8C) : e8CForm (e8CBracket X Y) Z = e8CForm X (e8CBracket Y Z) := by
  unfold e8CForm e8CBracket
  have h1 : (∑ i : Fin 8, (-∑ α : E8Root, X.2 α * Y.2 (negE8Root α) * halfVec ℂ α.1 i) * Z.1 i) =
      -∑ α : E8Root, (∑ i : Fin 8, halfVec ℂ α.1 i * Z.1 i) * X.2 α * Y.2 (negE8Root α) := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]; rw [Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : Fin 8, X.1 i * (-∑ α : E8Root, Y.2 α * Z.2 (negE8Root α) * halfVec ℂ α.1 i)) =
      -∑ α : E8Root, (∑ i : Fin 8, halfVec ℂ α.1 i * X.1 i) * Y.2 α * Z.2 (negE8Root α) := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hneg_dot (α : E8Root) (v : Fin 8 → ℂ) : ∑ i : Fin 8, halfVec ℂ (negE8Root α).1 i * v i = -∑ i : Fin 8, halfVec ℂ α.1 i * v i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [halfVec, neg_div]
  have h3 : ∑ γ : E8Root, ((∑ i : Fin 8, halfVec ℂ γ.1 i * Y.1 i) * X.2 γ) * Z.2 (negE8Root γ) =
      -∑ γ : E8Root, X.2 γ * ((∑ i : Fin 8, halfVec ℂ (negE8Root γ).1 i * Y.1 i) * Z.2 (negE8Root γ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun γ _ => by rw [hneg_dot]; ring
  have h5 : ∑ γ : E8Root, X.2 γ * ((∑ i : Fin 8, halfVec ℂ (negE8Root γ).1 i * Z.1 i) * Y.2 (negE8Root γ)) =
      -∑ α : E8Root, (∑ i : Fin 8, halfVec ℂ α.1 i * Z.1 i) * X.2 α * Y.2 (negE8Root α) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ => by rw [hneg_dot]; ring
  have htri : (∑ γ : E8Root, (∑ α : E8Root, if h : isE8Vec (γ.1 - α.1) then
        (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨γ.1 - α.1, h, trivial⟩ else 0) * Z.2 (negE8Root γ)) =
      ∑ α : E8Root, X.2 α * ∑ β : E8Root, if h : isE8Vec ((negE8Root α).1 - β.1) then
        (e8EpsZ (e8CoordsZ β.1) (e8CoordsZ ((negE8Root α).1 - β.1)) : ℂ) * Y.2 β * Z.2 ⟨(negE8Root α).1 - β.1, h, trivial⟩ else 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    let S₁ := Finset.univ.filter fun γ : E8Root => isE8Vec (γ.1 - α.1)
    let S₂ := Finset.univ.filter fun β : E8Root => isE8Vec ((negE8Root α).1 - β.1)
    rw [show (∑ γ : E8Root, (if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨γ.1 - α.1, h, trivial⟩ else 0) * Z.2 (negE8Root γ)) =
        ∑ γ ∈ S₁, (if h : isE8Vec (γ.1 - α.1) then (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (γ.1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨γ.1 - α.1, h, trivial⟩ else 0) * Z.2 (negE8Root γ) by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp,
      show (∑ β : E8Root, X.2 α * if h : isE8Vec ((negE8Root α).1 - β.1) then (e8EpsZ (e8CoordsZ β.1) (e8CoordsZ ((negE8Root α).1 - β.1)) : ℂ) * Y.2 β * Z.2 ⟨(negE8Root α).1 - β.1, h, trivial⟩ else 0) =
        ∑ β ∈ S₂, X.2 α * if h : isE8Vec ((negE8Root α).1 - β.1) then (e8EpsZ (e8CoordsZ β.1) (e8CoordsZ ((negE8Root α).1 - β.1)) : ℂ) * Y.2 β * Z.2 ⟨(negE8Root α).1 - β.1, h, trivial⟩ else 0 by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
    refine Finset.sum_bij (fun γ hγ => ⟨γ.1 - α.1, (Finset.mem_filter.mp hγ).2, trivial⟩)
      (fun γ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change isE8Vec (-α.1 - (γ.1 - α.1)); rw [show -α.1 - (γ.1 - α.1) = -γ.1 by abel]; exact isE8Vec_neg γ.2.1⟩)
      (fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
      (fun β hβ => ⟨⟨α.1 + β.1, by simpa [show -(-α.1 - β.1) = α.1 + β.1 by abel] using isE8Vec_neg (Finset.mem_filter.mp hβ).2, trivial⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using β.2.1⟩, Subtype.ext (by simp)⟩)
      fun γ hγ => ?_
    have h1 : isE8Vec (γ.1 - α.1) := (Finset.mem_filter.mp hγ).2
    let β : E8Root := ⟨γ.1 - α.1, h1, trivial⟩
    have h2 : isE8Vec ((negE8Root α).1 - β.1) := by change isE8Vec (-α.1 - (γ.1 - α.1)); rw [show -α.1 - (γ.1 - α.1) = -γ.1 by abel]; exact isE8Vec_neg γ.2.1
    rw [dif_pos h1, dif_pos h2,
      show (⟨(negE8Root α).1 - β.1, h2, trivial⟩ : E8Root) = negE8Root γ from Subtype.ext (by change -α.1 - (γ.1 - α.1) = -γ.1; abel),
      show e8CoordsZ ((negE8Root α).1 - β.1) = e8CoordsZ (negE8Root γ).1 by congr 1; change -α.1 - (γ.1 - α.1) = -γ.1; abel]
    change ((e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) * X.2 α * Y.2 β) * Z.2 (negE8Root γ) =
      X.2 α * ((e8EpsZ (e8CoordsZ β.1) (e8CoordsZ (negE8Root γ).1) : ℂ) * Y.2 β * Z.2 (negE8Root γ))
    rw [e8EpsZ_cyclic (α := α) (β := β) (γ := γ) (by simp [β])]; ring
  simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h5, htri]; ring

/-! #### Conceptual Proof of the Jacobi Identity on `E8C` -/

lemma e8C_decomp (X : E8C) : X = (∑ k : Fin 8, X.1 k • e8CH k) + ∑ α : E8Root, X.2 α • e8CE α := by
  ext i
  · simp [e8CH, e8CE, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [e8CH, e8CE, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma e8CBracket_HH (i j : Fin 8) : e8CBracket (e8CH i) (e8CH j) = 0 := by ext k <;> simp [e8CBracket, e8CH]
lemma e8CBracket_HE (k : Fin 8) (α : E8Root) : e8CBracket (e8CH k) (e8CE α) = halfVec ℂ α.1 k • e8CE α := by
  ext i; · simp [e8CBracket, e8CH, e8CE]
  · simp [e8CBracket, e8CH, e8CE, Pi.single_apply]; split_ifs with h <;> simp [h]
lemma e8CBracket_H_any (k : Fin 8) (X : E8C) : e8CBracket (e8CH k) X = (0, fun γ => halfVec ℂ γ.1 k * X.2 γ) := by
  ext i <;> simp [e8CBracket, e8CH, Pi.single_apply]

lemma e8CBracket_EE_neg (α : E8Root) : e8CBracket (e8CE α) (e8CE (negE8Root α)) = (-halfVec ℂ α.1, 0) := by
  ext i
  · simp only [e8CBracket, e8CE, Pi.neg_apply]; rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [Pi.single_apply, hβα]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [e8CBracket, e8CE, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, sub_self, zero_add]
    refine Finset.sum_eq_zero fun β _ => ?_; split_ifs with h
    · by_cases hβα : β = α
      · rcases hβα with rfl; have hne : (⟨i.1 - β.1, h, trivial⟩ : E8Root) ≠ negE8Root β := fun he =>
          e8Vec_ne_zero i.2.1 (funext fun t => by have := congrFun (congrArg Subtype.val he) t; simp at this ⊢; omega)
        simp [hne]
      · simp [Pi.single_apply, hβα]
    · rfl

private lemma e8CBracket_EE_add {α β γ : E8Root} (h : γ.1 = α.1 + β.1) :
    e8CBracket (e8CE α) (e8CE β) = (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) • e8CE γ := by
  have hne : β ≠ negE8Root α := fun he => by subst he; exact e8Vec_ne_zero γ.2.1 (by simp [h])
  ext i
  · simp only [e8CBracket, e8CE, Prod.smul_fst, Pi.smul_apply, Pi.zero_apply, smul_zero, neg_eq_zero]
    refine Finset.sum_eq_zero fun δ _ => ?_; by_cases hδα : δ = α; · rcases hδα with rfl; simp [Ne.symm hne]
    · simp [Pi.single_apply, hδα]
  · simp only [e8CBracket, e8CE, Prod.smul_snd, Pi.smul_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, sub_self, zero_add, smul_eq_mul]
    rw [Finset.sum_eq_single α]
    · by_cases hi : i = γ
      · rcases hi with rfl; have hsub : isE8Vec (i.1 - α.1) := by simpa [h] using β.2.1
        rw [dif_pos hsub, Pi.single_eq_same, show (⟨i.1 - α.1, hsub, trivial⟩ : E8Root) = β from Subtype.ext (by simp [h]),
          Pi.single_eq_same, Pi.single_eq_same, show i.1 - α.1 = β.1 by simp [h]]; ring
      · simp only [Pi.single_apply, hi, ↓reduceIte, mul_zero]; by_cases hsub : isE8Vec (i.1 - α.1)
        · have hne' : (⟨i.1 - α.1, hsub, trivial⟩ : E8Root) ≠ β := fun he => hi <| Subtype.ext <| by
            have := congrArg Subtype.val he; dsimp only at this; rw [h, ← this]; abel
          rw [dif_pos hsub, if_neg hne']; ring
        · rw [dif_neg hsub]
    · intro δ _ hδα; split_ifs <;> simp [Pi.single_apply, hδα]
    · intro h'; exact (h' (Finset.mem_univ _)).elim

private lemma e8CBracket_EE_zero {α β : E8Root} (h0 : β ≠ negE8Root α) (hadd : ¬isE8Vec (α.1 + β.1)) :
    e8CBracket (e8CE α) (e8CE β) = 0 := by
  ext i
  · simp only [e8CBracket, e8CE, Prod.fst_zero, Pi.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun δ _ => ?_; by_cases hδα : δ = α; · rcases hδα with rfl; simp [Ne.symm h0]
    · simp [Pi.single_apply, hδα]
  · simp only [e8CBracket, e8CE, Prod.snd_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, sub_self, zero_add]
    refine Finset.sum_eq_zero fun δ _ => ?_; by_cases hsub : isE8Vec (i.1 - δ.1)
    · by_cases hδα : δ = α
      · rcases hδα with rfl; have hne : (⟨i.1 - δ.1, hsub, trivial⟩ : E8Root) ≠ β := fun he => hadd <| by
          have := congrArg Subtype.val he; dsimp only at this; rw [← this, add_sub_cancel]; exact i.2.1
        rw [dif_pos hsub, Pi.single_eq_same, Pi.single_eq_of_ne hne]; ring
      · rw [dif_pos hsub, Pi.single_eq_of_ne hδα]; ring
    · rw [dif_neg hsub]

private lemma e8CBracket_cartan_E (h : Fin 8 → ℂ) (α : E8Root) :
    e8CBracket (h, 0) (e8CE α) = (∑ i : Fin 8, halfVec ℂ α.1 i * h i) • e8CE α := by
  ext k; · simp [e8CBracket, e8CE]
  · simp [e8CBracket, e8CE, Pi.single_apply]; split_ifs with hk <;> simp [hk]

private lemma e8C_jacobi_EEE (α β γ : E8Root) :
    e8CBracket (e8CE α) (e8CBracket (e8CE β) (e8CE γ)) +
    e8CBracket (e8CE β) (e8CBracket (e8CE γ) (e8CE α)) +
    e8CBracket (e8CE γ) (e8CBracket (e8CE α) (e8CE β)) = 0 := by
  have hpair (a b : E8Root) :
      e8CBracket (e8CE a) (e8CBracket (e8CE (negE8Root a)) (e8CE b)) +
      e8CBracket (e8CE (negE8Root a)) (e8CBracket (e8CE b) (e8CE a)) +
      e8CBracket (e8CE b) (e8CBracket (e8CE a) (e8CE (negE8Root a))) = 0 := by
    have hdot_ab : ∑ i : Fin 8, halfVec ℂ b.1 i * halfVec ℂ a.1 i = (rootDot a b : ℂ) := by
      rw [dot_halfVec_eq_int ℂ b.2.1 a.2.1, show dotZ b.1 a.1 / 4 = rootDot a b from rootDot_comm b a]
    have h3 : e8CBracket (e8CE b) (e8CBracket (e8CE a) (e8CE (negE8Root a))) = (rootDot a b : ℂ) • e8CE b := by
      rw [e8CBracket_EE_neg, e8CBracket_skew, e8CBracket_cartan_E]
      have hs : ∑ i : Fin 8, halfVec ℂ b.1 i * (-halfVec ℂ a.1) i = -(rootDot a b : ℂ) := by simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hdot_ab]
      rw [hs, neg_smul, neg_neg]
    have hbd := rootDot_bounds a b
    rcases (by omega : rootDot a b = -2 ∨ rootDot a b = -1 ∨ rootDot a b = 0 ∨ rootDot a b = 1 ∨ rootDot a b = 2) with h | h | h | h | h
    · have hb : b = negE8Root a := by simpa using congrArg negE8Root ((rootDot_eq_neg_two_iff a b).mp h).symm
      subst hb; rw [h3, h, e8CBracket_self, e8CBracket_zero_right, zero_add, e8CBracket_skew (e8CE (negE8Root a)) (e8CE a), e8CBracket_EE_neg,
        show -(-halfVec ℂ a.1, (0 : E8Root → ℂ)) = (halfVec ℂ a.1, 0) by ext i <;> simp, e8CBracket_skew (e8CE (negE8Root a)), e8CBracket_cartan_E]
      have hs : ∑ i : Fin 8, halfVec ℂ (negE8Root a).1 i * halfVec ℂ a.1 i = -2 := by
        rw [dot_halfVec_eq_int ℂ (negE8Root a).2.1 a.2.1]; change ((rootDot (negE8Root a) a : ℤ) : ℂ) = -2; rw [rootDot_neg_left, rootDot_self]; norm_num
      rw [hs]; ext i <;> simp
    · have hba : isE8Vec (b.1 + a.1) := (isE8Vec_add_iff b a).mpr (by rw [rootDot_comm]; exact h)
      let δ : E8Root := ⟨b.1 + a.1, hba, trivial⟩
      have hne_b : b ≠ negE8Root (negE8Root a) := by rw [negE8Root_negE8Root]; intro he; subst he; rw [rootDot_self] at h; omega
      rw [e8CBracket_EE_zero hne_b (by rw [isE8Vec_add_iff, rootDot_neg_left]; omega), e8CBracket_zero_right, zero_add,
        e8CBracket_EE_add (γ := δ) rfl, e8CBracket_smul_right, e8CBracket_EE_add (γ := b) (by simp [δ]), smul_smul, h3, h]
      have hce : e8EpsZ (e8CoordsZ b.1) (e8CoordsZ a.1) * e8EpsZ (e8CoordsZ (negE8Root a).1) (e8CoordsZ δ.1) = 1 := by
        have hcδ : e8CoordsZ δ.1 = e8CoordsZ b.1 + e8CoordsZ a.1 := e8CoordsZ_add b.2.1 a.2.1 hba
        rw [negE8Root_val, e8CoordsZ_neg a.2.1, e8EpsZ_neg_left, hcδ, e8EpsZ_add_right, e8EpsZ_self_root,
          e8EpsZ_skew_of_odd (show rootDot b a % 2 ≠ 0 by rw [rootDot_comm]; omega)]
        have hsq := e8EpsZ_sq (e8CoordsZ a.1) (e8CoordsZ b.1); nlinarith
      rw [← Int.cast_mul, hce]; ext i <;> simp
    · have hne1 : b ≠ negE8Root (negE8Root a) := by rw [negE8Root_negE8Root]; intro he; subst he; rw [rootDot_self] at h; omega
      have hne2 : a ≠ negE8Root b := fun he => by rw [(rootDot_eq_neg_two_iff a b).mpr he] at h; omega
      rw [e8CBracket_EE_zero hne1 (by rw [isE8Vec_add_iff, rootDot_neg_left]; omega), e8CBracket_EE_zero hne2 (by rw [isE8Vec_add_iff, rootDot_comm]; omega),
        e8CBracket_zero_right, e8CBracket_zero_right, h3, h]; simp
    · have hnab : isE8Vec ((negE8Root a).1 + b.1) := (isE8Vec_add_iff (negE8Root a) b).mpr (by rw [rootDot_neg_left]; omega)
      let δ : E8Root := ⟨(negE8Root a).1 + b.1, hnab, trivial⟩
      have hne_a : a ≠ negE8Root b := fun he => by rw [(rootDot_eq_neg_two_iff a b).mpr he] at h; omega
      rw [e8CBracket_EE_zero hne_a (by rw [isE8Vec_add_iff, rootDot_comm]; omega), e8CBracket_zero_right, add_zero,
        e8CBracket_EE_add (γ := δ) rfl, e8CBracket_smul_right, e8CBracket_EE_add (γ := b) (by simp [δ]), smul_smul, h3, h]
      have hce : e8EpsZ (e8CoordsZ (negE8Root a).1) (e8CoordsZ b.1) * e8EpsZ (e8CoordsZ a.1) (e8CoordsZ δ.1) = -1 := by
        have hcδ : e8CoordsZ δ.1 = -e8CoordsZ a.1 + e8CoordsZ b.1 := by
          change e8CoordsZ ((negE8Root a).1 + b.1) = _; rw [e8CoordsZ_add (negE8Root a).2.1 b.2.1 hnab, negE8Root_val, e8CoordsZ_neg a.2.1]
        rw [negE8Root_val, e8CoordsZ_neg a.2.1, e8EpsZ_neg_left, hcδ, e8EpsZ_add_right, e8EpsZ_neg_right, e8EpsZ_self_root]
        have hsq := e8EpsZ_sq (e8CoordsZ a.1) (e8CoordsZ b.1); nlinarith
      rw [← Int.cast_mul, hce]; ext i <;> simp
    · have hb : b = a := ((rootDot_eq_two_iff a b).mp h).symm; subst hb
      rw [h3, h, e8CBracket_self, e8CBracket_zero_right, add_zero, e8CBracket_skew (e8CE (negE8Root b)) (e8CE b), e8CBracket_EE_neg,
        show -(-halfVec ℂ b.1, (0 : E8Root → ℂ)) = (halfVec ℂ b.1, 0) by ext i <;> simp, e8CBracket_skew (e8CE b), e8CBracket_cartan_E, hdot_ab, rootDot_self]
      ext i <;> simp
  by_cases hαβ : β = negE8Root α; · subst hαβ; exact hpair α γ
  by_cases hβγ : γ = negE8Root β; · subst hβγ; simpa [add_assoc, add_comm, add_left_comm] using hpair β α
  by_cases hγα : α = negE8Root γ; · subst hγα; simpa [add_assoc, add_comm, add_left_comm] using hpair γ β
  by_cases hsum0 : α.1 + β.1 + γ.1 = 0
  · have hαβ_eq : (negE8Root γ).1 = α.1 + β.1 := funext fun i => by have := congrFun hsum0 i; simp at this ⊢; omega
    have hβγ_eq : (negE8Root α).1 = β.1 + γ.1 := funext fun i => by have := congrFun hsum0 i; simp at this ⊢; omega
    have hγα_eq : (negE8Root β).1 = γ.1 + α.1 := funext fun i => by have := congrFun hsum0 i; simp at this ⊢; omega
    rw [e8CBracket_EE_add hβγ_eq, e8CBracket_EE_add hγα_eq, e8CBracket_EE_add hαβ_eq, e8CBracket_smul_right, e8CBracket_smul_right, e8CBracket_smul_right,
      e8CBracket_EE_neg, e8CBracket_EE_neg, e8CBracket_EE_neg]
    have hc3 : e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) = e8EpsZ (e8CoordsZ β.1) (e8CoordsZ γ.1) := by
      simpa [negE8Root_val, e8CoordsZ_neg γ.2.1, e8EpsZ_neg_right] using e8EpsZ_cyclic hαβ_eq
    have hc4 : e8EpsZ (e8CoordsZ β.1) (e8CoordsZ γ.1) = e8EpsZ (e8CoordsZ γ.1) (e8CoordsZ α.1) := by
      simpa [negE8Root_val, e8CoordsZ_neg α.2.1, e8EpsZ_neg_right] using e8EpsZ_cyclic hβγ_eq
    rw [← hc4, ← hc3]; ext i
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, halfVec]
      have hiC : (α.1 i : ℂ) + (β.1 i : ℂ) + (γ.1 i : ℂ) = 0 := by exact_mod_cast congrFun hsum0 i
      linear_combination -(e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) / 2 * hiC
    · simp
  · by_cases hsumR : isE8Vec (α.1 + β.1 + γ.1)
    · have hdsum : rootDot α β + rootDot β γ + rootDot γ α = -2 := by
        have hd := hsumR.1
        have hexp : dotZ (α.1 + β.1 + γ.1) (α.1 + β.1 + γ.1) =
            dotZ α.1 α.1 + dotZ β.1 β.1 + dotZ γ.1 γ.1 + 2 * (dotZ α.1 β.1 + dotZ β.1 γ.1 + dotZ γ.1 α.1) := by
          simp only [dotZ, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hexp, α.2.1.1, β.2.1.1, γ.2.1.1, ← four_mul_rootDot α β, ← four_mul_rootDot β γ, ← four_mul_rootDot γ α] at hd; omega
      have hne_ab : rootDot α β ≠ -2 := fun h => hαβ (by simpa using congrArg negE8Root ((rootDot_eq_neg_two_iff α β).mp h).symm)
      have hne_bc : rootDot β γ ≠ -2 := fun h => hβγ (by simpa using congrArg negE8Root ((rootDot_eq_neg_two_iff β γ).mp h).symm)
      have hne_ca : rootDot γ α ≠ -2 := fun h => hγα (by simpa using congrArg negE8Root ((rootDot_eq_neg_two_iff γ α).mp h).symm)
      have hb1 := rootDot_bounds α β; have hb2 := rootDot_bounds β γ; have hb3 := rootDot_bounds γ α
      have h210 (x y z : E8Root) (hxy : rootDot x y = -1) (hyz : rootDot y z = -1) (hzx : rootDot z x = 0) (hxyz : isE8Vec (x.1 + y.1 + z.1)) :
          e8CBracket (e8CE x) (e8CBracket (e8CE y) (e8CE z)) + e8CBracket (e8CE y) (e8CBracket (e8CE z) (e8CE x)) + e8CBracket (e8CE z) (e8CBracket (e8CE x) (e8CE y)) = 0 := by
        let w : E8Root := ⟨x.1 + y.1 + z.1, hxyz, trivial⟩
        let xy : E8Root := ⟨x.1 + y.1, (isE8Vec_add_iff x y).mpr hxy, trivial⟩
        let yz : E8Root := ⟨y.1 + z.1, (isE8Vec_add_iff y z).mpr hyz, trivial⟩
        have hzx_ne : x ≠ negE8Root z := fun he => by rw [rootDot_comm, (rootDot_eq_neg_two_iff x z).mpr he] at hzx; omega
        rw [e8CBracket_EE_zero hzx_ne (by rw [isE8Vec_add_iff]; omega), e8CBracket_zero_right, add_zero,
          e8CBracket_EE_add (γ := yz) rfl, e8CBracket_EE_add (γ := xy) rfl, e8CBracket_smul_right, e8CBracket_smul_right,
          e8CBracket_EE_add (γ := w) (by simp [w, yz, add_assoc]), e8CBracket_EE_add (γ := w) (by simp [w, xy, add_comm]), smul_smul, smul_smul, ← add_smul]
        have hcoeff : e8EpsZ (e8CoordsZ y.1) (e8CoordsZ z.1) * e8EpsZ (e8CoordsZ x.1) (e8CoordsZ yz.1) +
            e8EpsZ (e8CoordsZ x.1) (e8CoordsZ y.1) * e8EpsZ (e8CoordsZ z.1) (e8CoordsZ xy.1) = 0 := by
          rw [e8CoordsZ_add y.2.1 z.2.1 yz.2.1, e8CoordsZ_add x.2.1 y.2.1 xy.2.1, e8EpsZ_add_right, e8EpsZ_add_right,
            e8EpsZ_comm_of_even (show rootDot z x % 2 = 0 by omega), e8EpsZ_skew_of_odd (show rootDot z y % 2 ≠ 0 by rw [rootDot_comm]; omega)]; ring
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hcoeff]; simp
      rcases (by omega : (rootDot α β = -1 ∧ rootDot β γ = -1 ∧ rootDot γ α = 0) ∨
          (rootDot β γ = -1 ∧ rootDot γ α = -1 ∧ rootDot α β = 0) ∨
          (rootDot γ α = -1 ∧ rootDot α β = -1 ∧ rootDot β γ = 0)) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact h210 α β γ h1 h2 h3 hsumR
      · simpa [add_assoc, add_comm, add_left_comm] using h210 β γ α h1 h2 h3 (by simpa [add_assoc, add_comm, add_left_comm] using hsumR)
      · simpa [add_assoc, add_comm, add_left_comm] using h210 γ α β h1 h2 h3 (by simpa [add_assoc, add_comm, add_left_comm] using hsumR)
    · have hterm (x y z : E8Root) (hnyz : z ≠ negE8Root y) (hn0 : x.1 + y.1 + z.1 ≠ 0) (hnR : ¬isE8Vec (x.1 + y.1 + z.1)) :
          e8CBracket (e8CE x) (e8CBracket (e8CE y) (e8CE z)) = 0 := by
        by_cases hyz : isE8Vec (y.1 + z.1)
        · let w : E8Root := ⟨y.1 + z.1, hyz, trivial⟩
          rw [e8CBracket_EE_add (γ := w) rfl, e8CBracket_smul_right,
            e8CBracket_EE_zero (fun he => hn0 (by have := congrArg Subtype.val he; dsimp [w] at this; rw [add_assoc, this, add_neg_cancel]))
              (by simpa [w, add_assoc] using hnR), smul_zero]
        · rw [e8CBracket_EE_zero hnyz hyz, e8CBracket_zero_right]
      rw [hterm α β γ hβγ hsum0 hsumR,
        hterm β γ α hγα (by simpa [add_assoc, add_comm, add_left_comm] using hsum0) (by simpa [add_assoc, add_comm, add_left_comm] using hsumR),
        hterm γ α β hαβ (by simpa [add_assoc, add_comm, add_left_comm] using hsum0) (by simpa [add_assoc, add_comm, add_left_comm] using hsumR)]; simp

private lemma e8C_jacobi_HEE (k : Fin 8) (α β : E8Root) :
    e8CBracket (e8CH k) (e8CBracket (e8CE α) (e8CE β)) + e8CBracket (e8CE α) (e8CBracket (e8CE β) (e8CH k)) + e8CBracket (e8CE β) (e8CBracket (e8CH k) (e8CE α)) = 0 := by
  have h1 : e8CBracket (e8CE β) (e8CH k) = -(halfVec ℂ β.1 k • e8CE β) := by rw [e8CBracket_skew, e8CBracket_HE]
  rw [h1, e8CBracket_HE, e8CBracket_smul_right,
    show e8CBracket (e8CE α) (-(halfVec ℂ β.1 k • e8CE β)) = -(halfVec ℂ β.1 k • e8CBracket (e8CE α) (e8CE β)) by rw [← neg_smul, e8CBracket_smul_right, neg_smul],
    e8CBracket_skew (e8CE β) (e8CE α), smul_neg]
  by_cases hneg : β = negE8Root α
  · subst hneg; rw [e8CBracket_EE_neg, e8CBracket_H_any, show halfVec ℂ (negE8Root α).1 k = -halfVec ℂ α.1 k by simp [halfVec, neg_div]]; ext i <;> simp
  · by_cases hadd : isE8Vec (α.1 + β.1)
    · let γ : E8Root := ⟨α.1 + β.1, hadd, trivial⟩
      rw [e8CBracket_EE_add (γ := γ) rfl, e8CBracket_smul_right, e8CBracket_HE, show halfVec ℂ γ.1 k = halfVec ℂ α.1 k + halfVec ℂ β.1 k by simp [γ, halfVec, add_div]]
      ext i <;> simp <;> ring
    · rw [e8CBracket_EE_zero hneg hadd]; simp

theorem e8CBracket_jacobi (X Y Z : E8C) :
    e8CBracket X (e8CBracket Y Z) + e8CBracket Y (e8CBracket Z X) + e8CBracket Z (e8CBracket X Y) = 0 := by
  let J (A B C : E8C) : E8C := e8CBracket A (e8CBracket B C) + e8CBracket B (e8CBracket C A) + e8CBracket C (e8CBracket A B)
  have hJ_add1 (A₁ A₂ B C : E8C) : J (A₁ + A₂) B C = J A₁ B C + J A₂ B C := by simp only [J, e8CBracket_add_left, e8CBracket_add_right]; abel
  have hJ_smul1 (c : ℂ) (A B C : E8C) : J (c • A) B C = c • J A B C := by simp only [J, e8CBracket_smul_left, e8CBracket_smul_right, smul_add]
  have hJ_sum1 {ι : Type} (s : Finset ι) (f : ι → E8C) (B C : E8C) : J (∑ i ∈ s, f i) B C = ∑ i ∈ s, J (f i) B C := by
    classical induction s using Finset.induction_on with | empty => simp [J] | insert a t ha ih => rw [Finset.sum_insert ha, hJ_add1, ih, Finset.sum_insert ha]
  have hJ_cyc (A B C : E8C) : J A B C = J B C A := by simp only [J]; abel
  have hJ_HHE (i j : Fin 8) (γ : E8Root) : J (e8CH i) (e8CH j) (e8CE γ) = 0 := by
    simp only [J, e8CBracket_HH, e8CBracket_zero_right, add_zero, e8CBracket_HE,
      show e8CBracket (e8CE γ) (e8CH i) = -(halfVec ℂ γ.1 i • e8CE γ) by rw [e8CBracket_skew, e8CBracket_HE]]
    rw [show e8CBracket (e8CH j) (-(halfVec ℂ γ.1 i • e8CE γ)) = -(halfVec ℂ γ.1 i • e8CBracket (e8CH j) (e8CE γ)) by rw [← neg_smul, e8CBracket_smul_right, neg_smul],
      e8CBracket_smul_right, e8CBracket_HE, e8CBracket_HE, smul_smul, smul_smul, mul_comm]; simp
  have hJ_basis : ∀ (A B C : E8C), (A ∈ Set.range e8CH ∨ A ∈ Set.range e8CE) → (B ∈ Set.range e8CH ∨ B ∈ Set.range e8CE) → (C ∈ Set.range e8CH ∨ C ∈ Set.range e8CE) → J A B C = 0 := by
    rintro A B C (⟨i, rfl⟩ | ⟨α, rfl⟩) (⟨j, rfl⟩ | ⟨β, rfl⟩) (⟨k, rfl⟩ | ⟨γ, rfl⟩)
    · simp [J, e8CBracket_HH]
    · exact hJ_HHE i j γ
    · rw [hJ_cyc, hJ_cyc]; exact hJ_HHE k i β
    · exact e8C_jacobi_HEE i β γ
    · rw [hJ_cyc]; exact hJ_HHE j k α
    · rw [hJ_cyc]; exact e8C_jacobi_HEE j γ α
    · rw [hJ_cyc, hJ_cyc]; exact e8C_jacobi_HEE k α β
    · exact e8C_jacobi_EEE α β γ
  have h1 (B C : E8C) (hB : B ∈ Set.range e8CH ∨ B ∈ Set.range e8CE) (hC : C ∈ Set.range e8CH ∨ C ∈ Set.range e8CE) (A : E8C) : J A B C = 0 := by
    rw [e8C_decomp A, hJ_add1, hJ_sum1, hJ_sum1]; simp_rw [hJ_smul1]
    rw [Finset.sum_eq_zero fun k _ => by rw [hJ_basis _ B C (Or.inl ⟨k, rfl⟩) hB hC, smul_zero],
      Finset.sum_eq_zero fun α _ => by rw [hJ_basis _ B C (Or.inr ⟨α, rfl⟩) hB hC, smul_zero], add_zero]
  have h2 (C : E8C) (hC : C ∈ Set.range e8CH ∨ C ∈ Set.range e8CE) (A B : E8C) : J A B C = 0 := by
    rw [hJ_cyc, e8C_decomp B, hJ_add1, hJ_sum1, hJ_sum1]; simp_rw [hJ_smul1]
    rw [Finset.sum_eq_zero fun k _ => by rw [← hJ_cyc, h1 _ C (Or.inl ⟨k, rfl⟩) hC A, smul_zero],
      Finset.sum_eq_zero fun α _ => by rw [← hJ_cyc, h1 _ C (Or.inr ⟨α, rfl⟩) hC A, smul_zero], add_zero]
  change J X Y Z = 0
  rw [hJ_cyc, hJ_cyc, e8C_decomp Z, hJ_add1, hJ_sum1, hJ_sum1]; simp_rw [hJ_smul1]
  rw [Finset.sum_eq_zero fun k _ => by rw [← hJ_cyc, ← hJ_cyc, h2 _ (Or.inl ⟨k, rfl⟩) X Y, smul_zero],
    Finset.sum_eq_zero fun α _ => by rw [← hJ_cyc, ← hJ_cyc, h2 _ (Or.inr ⟨α, rfl⟩) X Y, smul_zero], add_zero]

theorem e8Conj_bracket (X Y : E8C) : e8Conj (e8CBracket X Y) = e8CBracket (e8Conj X) (e8Conj Y) := by
  ext i
  · simp only [e8Conj, e8CBracket, star_neg, neg_neg, star_sum, star_mul']
    rw [← Equiv.sum_comp negE8RootEquiv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [negE8RootEquiv_apply, negE8Root_negE8Root, show star (halfVec ℂ (negE8Root α).1 i) = -halfVec ℂ α.1 i by simp [halfVec, neg_div]]; ring
  · simp only [e8Conj, e8CBracket, star_add, star_sub, star_mul']
    have hdot (v : Fin 8 → ℂ) : star (∑ k : Fin 8, halfVec ℂ (negE8Root i).1 k * v k) = ∑ k : Fin 8, halfVec ℂ i.1 k * (-star (v k)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul', show star (halfVec ℂ (negE8Root i).1 k) = -halfVec ℂ i.1 k by simp [halfVec, neg_div]]; ring
    have hrr : star (∑ α : E8Root, if h : isE8Vec ((negE8Root i).1 - α.1) then
          (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ ((negE8Root i).1 - α.1)) : ℂ) * X.2 α * Y.2 ⟨(negE8Root i).1 - α.1, h, trivial⟩ else 0) =
        ∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then
          (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * star (X.2 (negE8Root α)) * star (Y.2 (negE8Root ⟨i.1 - α.1, h, trivial⟩)) else 0 := by
      rw [star_sum, ← Equiv.sum_comp negE8RootEquiv]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hiff : isE8Vec ((negE8Root i).1 - (negE8RootEquiv α).1) ↔ isE8Vec (i.1 - α.1) := by
        change isE8Vec (-i.1 - -α.1) ↔ isE8Vec (i.1 - α.1)
        rw [show -i.1 - -α.1 = -(i.1 - α.1) by abel]; exact ⟨fun h => by simpa using isE8Vec_neg h, isE8Vec_neg⟩
      split_ifs with h1 h2 h2
      · rw [star_mul', star_mul']
        change star (e8EpsZ (e8CoordsZ (negE8Root α).1) (e8CoordsZ ((negE8Root i).1 - (negE8Root α).1)) : ℂ) *
            star (X.2 (negE8Root α)) * star (Y.2 ⟨(negE8Root i).1 - (negE8Root α).1, h1, trivial⟩) = _
        rw [show star (e8EpsZ (e8CoordsZ (negE8Root α).1) (e8CoordsZ ((negE8Root i).1 - (negE8Root α).1)) : ℂ) =
            (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) by
              rw [Complex.star_def, map_intCast, negE8Root_val, negE8Root_val,
                show -i.1 - -α.1 = -(i.1 - α.1) by abel, e8CoordsZ_neg α.2.1, e8CoordsZ_neg h2, e8EpsZ_neg_left, e8EpsZ_neg_right],
          show (⟨(negE8Root i).1 - (negE8Root α).1, h1, trivial⟩ : E8Root) = negE8Root ⟨i.1 - α.1, h2, trivial⟩ from
            Subtype.ext (by change -i.1 - -α.1 = -(i.1 - α.1); abel)]
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    rw [hdot X.1, hdot Y.1, hrr]

end
end EverythingIsALie.CompactLie.E8Group
