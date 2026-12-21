/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.Spin9CayleyPlane

/-!
# Concrete 1152-Element Weyl Group `W(F₄) ⊂ N_{F₄}(T⁴)`, `W(B₄) ⊂ N_{Spin(9)}(T⁴)`, and Master Summary

Builds on `CompactF4Spin9CayleyPlane` and `CompactRootSystemWeyl` to establish:
1. Faithful orthogonal realization `f4WeylMat : F4Weyl →* O(4)` of the `1152`-element Weyl group
   `W(F₄)` acting on `SO(8)` / `Spin(8)` half-angles `ψ : Fin 4 → ℝ`.
2. Explicit concrete conjugators inside `f4StabE0` (`Spin(9) ⊂ F₄`) realizing all `384` signed
   permutations `W(B₄) ⊂ N_{Spin(9)}(T⁴)` (via `SU(3) ⊂ G₂`, triality `sw01`, and
   `s3ToF4 (swap 1 2)`), together with the `s3ToF4` order-3 triality cycle (`wTriality`) and
   short-root reflection `r_short` (`s3ToF4 (swap 0 1)`).
3. Exact `1152 = 3 × 384` coset bijection `Fin 3 × W(B₄) ≃ W(F₄)`, full realizability of all
   `1152` elements by concrete conjugators `n_w ∈ CompactF4`, `W(F₄)`-invariance of every class
   function on `T⁴`, and the master summary theorem `compact_f4_weyl_and_spin9_master`.
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

/-! ### 1. Faithful `O(4)` Representation `f4WeylMat : F4Weyl →* O(4)` (`|W(F₄)| = 1152`) -/

theorem f4TorusSO8_zero : f4TorusSO8 0 = 1 := by
  rw [f4TorusSO8, show f4SO8ToTorus 0 = 0 from funext fun i => by fin_cases i <;> simp [f4SO8ToTorus], f4Torus_zero]
theorem f4TorusSO8_add (ψ₁ ψ₂ : Fin 4 → ℝ) : f4TorusSO8 (ψ₁ + ψ₂) = f4TorusSO8 ψ₁ * f4TorusSO8 ψ₂ := by
  rw [f4TorusSO8, f4TorusSO8, f4TorusSO8, ← f4Torus_add]; congr 1
  funext i; fin_cases i <;> (simp [f4SO8ToTorus]; try ring)

private def f4PMat : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 2, 0], ![1, 0, 0, 2]]
private def f4PInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0], ![-(1 / 2), 1 / 2, 0, 0], ![-(1 / 2), 0, 1 / 2, 0], ![-(1 / 2), 0, 0, 1 / 2]]
private lemma f4PMat_mul_inv : f4PMat * f4PInvMat = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> (simp [f4PMat, f4PInvMat]; try norm_num)
private lemma f4PInvMat_mul : f4PInvMat * f4PMat = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> (simp [f4PMat, f4PInvMat]; try norm_num)
private lemma f4PMat_t_mul : f4PMatᵀ * f4PMat = f4Gram.map (Int.cast : ℤ → ℝ) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> (simp [f4PMat, f4Gram]; try norm_num)

/-- Faithful orthogonal representation `f4WeylMat : F4Weyl →* O(4)` acting on `SO(8)` half-angles `ψ : Fin 4 → ℝ`. -/
def f4WeylMat : F4Weyl →* Matrix.orthogonalGroup (Fin 4) ℝ where
  toFun w :=
    ⟨f4PMat * w.val.map (Int.cast : ℤ → ℝ) * f4PInvMat, by
      rw [Matrix.mem_orthogonalGroup_iff']
      set W : Matrix (Fin 4) (Fin 4) ℝ := w.val.map (Int.cast : ℤ → ℝ)
      have horth : Wᵀ * (f4Gram.map (Int.cast : ℤ → ℝ)) * W = f4Gram.map (Int.cast : ℤ → ℝ) := by
        have h := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) w.orth
        simpa only [W, Matrix.map_mul, Matrix.transpose_map, RingHom.coe_coe,
          show (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ : ℤ →+* ℝ) from rfl] using h
      calc (f4PMat * W * f4PInvMat)ᵀ * (f4PMat * W * f4PInvMat)
          = f4PInvMatᵀ * (Wᵀ * (f4PMatᵀ * f4PMat) * W) * f4PInvMat := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = f4PInvMatᵀ * (f4PMatᵀ * f4PMat) * f4PInvMat := by rw [f4PMat_t_mul, horth, ← f4PMat_t_mul]
        _ = (f4PMat * f4PInvMat)ᵀ * (f4PMat * f4PInvMat) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [f4PMat_mul_inv, Matrix.transpose_one, Matrix.one_mul]⟩
  map_one' := Subtype.ext <| by
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by ext i j; simp [Matrix.one_apply]
    change f4PMat * (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) * f4PInvMat = 1
    rw [h1, Matrix.mul_one, f4PMat_mul_inv]
  map_mul' a b := Subtype.ext <| by
    have hm : (a.val * b.val).map (Int.cast : ℤ → ℝ) = a.val.map (Int.cast : ℤ → ℝ) * b.val.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Matrix.mul_apply]
    change f4PMat * (a.val * b.val).map (Int.cast : ℤ → ℝ) * f4PInvMat =
      (f4PMat * a.val.map (Int.cast : ℤ → ℝ) * f4PInvMat) * (f4PMat * b.val.map (Int.cast : ℤ → ℝ) * f4PInvMat)
    rw [hm]; calc f4PMat * (a.val.map Int.cast * b.val.map Int.cast) * f4PInvMat
        = f4PMat * a.val.map Int.cast * (f4PInvMat * f4PMat) * b.val.map Int.cast * f4PInvMat := by rw [f4PInvMat_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem f4WeylMat_injective : Function.Injective f4WeylMat := fun a b hab => by
  have h1 : f4PMat * a.val.map (Int.cast : ℤ → ℝ) * f4PInvMat = f4PMat * b.val.map (Int.cast : ℤ → ℝ) * f4PInvMat :=
    congrArg Subtype.val hab
  have h2 : a.val.map (Int.cast : ℤ → ℝ) = b.val.map (Int.cast : ℤ → ℝ) := by
    calc a.val.map Int.cast = f4PInvMat * (f4PMat * a.val.map Int.cast * f4PInvMat) * f4PMat := by
          simp only [Matrix.mul_assoc, f4PInvMat_mul, Matrix.mul_one]; rw [← Matrix.mul_assoc, f4PInvMat_mul, Matrix.one_mul]
      _ = f4PInvMat * (f4PMat * b.val.map Int.cast * f4PInvMat) * f4PMat := by rw [h1]
      _ = b.val.map Int.cast := by
          simp only [Matrix.mul_assoc, f4PInvMat_mul, Matrix.mul_one]; rw [← Matrix.mul_assoc, f4PInvMat_mul, Matrix.one_mul]
  exact F4Weyl.ext <| Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h2 i) j)

theorem card_f4WeylMat_range : Nat.card f4WeylMat.range = 1152 := by
  let e : F4Weyl ≃ f4WeylMat.range := Equiv.ofBijective (fun w => ⟨f4WeylMat w, w, rfl⟩)
    ⟨fun _ _ h => f4WeylMat_injective (congrArg Subtype.val h), fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, card_f4Weyl]

/-- The subgroups of `F4Weyl` realized by concrete conjugators in `CompactF4` and `f4StabE0`. -/
def f4RealizedWeyl : Subgroup F4Weyl where
  carrier := { w | ∃ n : CompactF4, ∀ ψ : Fin 4 → ℝ, n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ) }
  one_mem' := ⟨1, fun ψ => by simp⟩
  mul_mem' {w₁ w₂} := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ => ⟨n₁ * n₂, fun ψ => by
    calc (n₁ * n₂) * f4TorusSO8 ψ * (n₁ * n₂)⁻¹ = n₁ * (n₂ * f4TorusSO8 ψ * n₂⁻¹) * n₁⁻¹ := by group
      _ = f4TorusSO8 ((f4WeylMat w₁).1 *ᵥ ((f4WeylMat w₂).1 *ᵥ ψ)) := by rw [h₂ ψ, h₁]
      _ = f4TorusSO8 ((f4WeylMat (w₁ * w₂)).1 *ᵥ ψ) := by rw [map_mul]; simp [Matrix.mulVec_mulVec]⟩
  inv_mem' {w} := fun ⟨n, h⟩ => ⟨n⁻¹, fun ψ => by
    have h1 := h ((f4WeylMat w⁻¹).1 *ᵥ ψ)
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one] at h1
    simp only [OneMemClass.coe_one, Matrix.one_mulVec] at h1; rw [← h1, inv_inv]; group⟩

def spin9RealizedWeyl : Subgroup F4Weyl where
  carrier := { w | ∃ n : f4StabE0, ∀ ψ : Fin 4 → ℝ, n.1 * f4TorusSO8 ψ * n.1⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ) }
  one_mem' := ⟨1, fun ψ => by simp⟩
  mul_mem' {w₁ w₂} := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ => ⟨n₁ * n₂, fun ψ => by
    change (n₁.1 * n₂.1) * f4TorusSO8 ψ * (n₁.1 * n₂.1)⁻¹ = _
    calc (n₁.1 * n₂.1) * f4TorusSO8 ψ * (n₁.1 * n₂.1)⁻¹ = n₁.1 * (n₂.1 * f4TorusSO8 ψ * n₂.1⁻¹) * n₁.1⁻¹ := by group
      _ = f4TorusSO8 ((f4WeylMat w₁).1 *ᵥ ((f4WeylMat w₂).1 *ᵥ ψ)) := by rw [h₂ ψ, h₁]
      _ = f4TorusSO8 ((f4WeylMat (w₁ * w₂)).1 *ᵥ ψ) := by rw [map_mul]; simp [Matrix.mulVec_mulVec]⟩
  inv_mem' {w} := fun ⟨n, h⟩ => ⟨n⁻¹, fun ψ => by
    have h1 := h ((f4WeylMat w⁻¹).1 *ᵥ ψ)
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one] at h1
    simp only [OneMemClass.coe_one, Matrix.one_mulVec] at h1; change n.1⁻¹ * f4TorusSO8 ψ * (n.1⁻¹)⁻¹ = _; rw [← h1, inv_inv]; group⟩

private lemma spin9RealizedWeyl_le_f4RealizedWeyl : spin9RealizedWeyl ≤ f4RealizedWeyl := fun _ ⟨n, hn⟩ => ⟨n.1, hn⟩

/-! ### 2. Signed Permutations `W(B₄) ⊂ N_{Spin(9)}(T⁴)` (Order `384`) and `s3ToF4` Triality -/

private def b4Mat (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    Fin.cases
      ((if j = 0 then (s 0 : ℤ) else 0) + (if σ.symm 0 ≠ 0 ∧ j = σ.symm 0 then 2 * (s 0 : ℤ) else 0))
      (fun k => Fin.cases (((s k.succ : ℤ) - (s 0 : ℤ)) / 2)
        (fun l => (if l.succ = σ.symm k.succ then (s k.succ : ℤ) else 0) - (if l.succ = σ.symm 0 then (s 0 : ℤ) else 0)) j) i

private lemma f4ToU_b4Mat (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → ℤ) (i : Fin 4) :
    f4ToU (b4Mat s σ *ᵥ c) i = (s i : ℤ) * f4ToU c (σ.symm i) := by
  have hu (v : Fin 4 → ℤ) (m : Fin 4) : f4ToU v m = v 0 + if m = 0 then 0 else 2 * v m := by fin_cases m <;> simp [f4ToU]
  have hrow0 : (b4Mat s σ *ᵥ c) 0 = (s 0 : ℤ) * f4ToU c (σ.symm 0) := by
    change ∑ j : Fin 4, b4Mat s σ 0 j * c j = _; rw [Fin.sum_univ_four, hu]; simp only [b4Mat, Matrix.of_apply, Fin.cases_zero]
    generalize σ.symm 0 = a; fin_cases a <;> simp <;> ring
  refine Fin.cases (by simpa [f4ToU] using hrow0) (fun k => ?_) i
  have hrowk : (b4Mat s σ *ᵥ c) k.succ = (((s k.succ : ℤ) - (s 0 : ℤ)) / 2) * c 0 +
      (if σ.symm k.succ = 0 then 0 else (s k.succ : ℤ) * c (σ.symm k.succ)) -
      (if σ.symm 0 = 0 then 0 else (s 0 : ℤ) * c (σ.symm 0)) := by
    change ∑ j : Fin 4, b4Mat s σ k.succ j * c j = _
    rw [Fin.sum_univ_four]; simp only [b4Mat, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl, show (2 : Fin 4) = (1 : Fin 3).succ from rfl, show (3 : Fin 4) = (2 : Fin 3).succ from rfl]
    generalize σ.symm k.succ = b; generalize σ.symm 0 = a; fin_cases b <;> fin_cases a <;> (simp; try ring)
  have h2d : 2 * (((s k.succ : ℤ) - (s 0 : ℤ)) / 2) = (s k.succ : ℤ) - (s 0 : ℤ) := by
    rcases Int.units_eq_one_or (s k.succ) with h1 | h1 <;> rcases Int.units_eq_one_or (s 0) with h2 | h2 <;> simp [h1, h2]
  rw [hu _ k.succ, if_neg (Fin.succ_ne_zero k), hrow0, hrowk, hu c (σ.symm 0), hu c (σ.symm k.succ)]
  split_ifs <;> linear_combination c 0 * h2d

def b4ToF4Weyl (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) : F4Weyl :=
  ⟨b4Mat s σ, by
    ext i j
    have hdot (x y : Fin 4 → ℤ) : x ⬝ᵥ (((b4Mat s σ)ᵀ * f4Gram * b4Mat s σ) *ᵥ y) = x ⬝ᵥ (f4Gram *ᵥ y) := by
      have hfu (a b : Fin 4 → ℤ) : f4ToU a ⬝ᵥ f4ToU b = a ⬝ᵥ (f4Gram *ᵥ b) := by
        simp [f4ToU, f4Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hfu, ← hfu]
      change ∑ r : Fin 4, f4ToU (b4Mat s σ *ᵥ x) r * f4ToU (b4Mat s σ *ᵥ y) r = ∑ r : Fin 4, f4ToU x r * f4ToU y r
      simp_rw [f4ToU_b4Mat]; rw [← Equiv.sum_comp σ.symm (fun r : Fin 4 => f4ToU x r * f4ToU y r)]
      exact Finset.sum_congr rfl fun r _ => by rcases Int.units_eq_one_or (s r) with h | h <;> simp [h]
    simpa [Matrix.mulVec_single, dotProduct_single] using hdot (Pi.single i 1) (Pi.single j 1)⟩

theorem f4WeylMat_b4ToF4Weyl (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (ψ : Fin 4 → ℝ) :
    (f4WeylMat (b4ToF4Weyl s σ)).1 *ᵥ ψ = fun i => (s i : ℝ) * ψ (σ.symm i) := by
  have hP (v : Fin 4 → ℤ) : f4PMat *ᵥ (fun i => (v i : ℝ)) = fun i => (f4ToU v i : ℝ) := by
    funext i; fin_cases i <;> (simp [f4PMat, f4ToU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  have hbasis (j : Fin 4) : (f4WeylMat (b4ToF4Weyl s σ)).1 *ᵥ (f4PMat *ᵥ (fun k => ((Pi.single j (1 : ℤ) : Fin 4 → ℤ) k : ℝ))) =
      fun i => (s i : ℝ) * (f4PMat *ᵥ (fun k => ((Pi.single j (1 : ℤ) : Fin 4 → ℤ) k : ℝ))) (σ.symm i) := by
    change (f4PMat * (b4Mat s σ).map Int.cast * f4PInvMat) *ᵥ (f4PMat *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, f4PInvMat_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hm : (b4Mat s σ).map (Int.cast : ℤ → ℝ) *ᵥ (fun k => ((Pi.single j (1 : ℤ) : Fin 4 → ℤ) k : ℝ)) =
        fun k => ((b4Mat s σ *ᵥ Pi.single j (1 : ℤ)) k : ℝ) := funext fun k => by simp [Matrix.mulVec, dotProduct]
    rw [hm, hP, hP]; funext i; rw [f4ToU_b4Mat]; push_cast; rfl
  let w : Fin 4 → ℝ := f4PInvMat *ᵥ ψ
  have hψ : ψ = ∑ j : Fin 4, w j • (f4PMat *ᵥ (fun k => ((Pi.single j (1 : ℤ) : Fin 4 → ℤ) k : ℝ))) := by
    have h1 : ψ = f4PMat *ᵥ w := by simp [w, Matrix.mulVec_mulVec, f4PMat_mul_inv]
    have hw : w = ∑ j : Fin 4, w j • (fun k => ((Pi.single j (1 : ℤ) : Fin 4 → ℤ) k : ℝ)) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1, hw, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul]
  conv_lhs => rw [hψ, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hbasis]
  funext i; rw [hψ]; simp [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem b4ToF4Weyl_injective : Function.Injective (fun p : (Fin 4 → ℤˣ) × Equiv.Perm (Fin 4) => b4ToF4Weyl p.1 p.2) := by
  rintro ⟨s₁, σ₁⟩ ⟨s₂, σ₂⟩ h
  have hact (j : Fin 4) := congrArg (fun w => (f4WeylMat w).1 *ᵥ Pi.single j (1 : ℝ)) h
  simp only [f4WeylMat_b4ToF4Weyl, Pi.single_apply] at hact
  have hσ : σ₁ = σ₂ := Equiv.ext fun j => by
    have hj := congrFun (hact j) (σ₁ j); simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one] at hj
    by_contra hne
    rw [if_neg fun h' => hne (by simpa using (congrArg σ₂ h'.symm).symm), mul_zero] at hj
    rcases Int.units_eq_one_or (s₁ (σ₁ j)) with hs | hs <;> simp [hs] at hj
  subst hσ; refine Prod.ext (funext fun i => Units.ext ?_) rfl
  have hi := congrFun (hact (σ₁.symm i)) i; simp only [↓reduceIte, mul_one] at hi
  exact Int.cast_injective hi

/-- Explicit `F₄` Weyl generators: coordinate transpositions, sign flip, triality 3-cycle, and `r_short`. -/
def wSw01 : F4Weyl := b4ToF4Weyl 1 (Equiv.swap 0 1)
def wSw12 : F4Weyl := b4ToF4Weyl 1 (Equiv.swap 1 2)
def wSw23 : F4Weyl := b4ToF4Weyl 1 (Equiv.swap 2 3)
def wFlip0 : F4Weyl := b4ToF4Weyl (fun i => if i = 0 then -1 else 1) 1
def wTriality : F4Weyl := ⟨![![-2, -1, -1, -1], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]], by decide⟩
def wShortRefl : F4Weyl := ⟨![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], by decide⟩

private lemma f4WeylMat_wTriality_mat :
    (f4WeylMat wTriality).1 =
      ![![-(1 / 2), -(1 / 2), -(1 / 2), -(1 / 2)], ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
        ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)], ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]] := by
  ext i j; change (f4PMat * wTriality.val.map (Int.cast : ℤ → ℝ) * f4PInvMat) i j = _
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (simp [f4PMat, f4PInvMat, wTriality]; try norm_num)

private lemma f4WeylMat_wShortRefl_mat :
    (f4WeylMat wShortRefl).1 =
      ![![1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)], ![-(1 / 2), 1 / 2, -(1 / 2), -(1 / 2)],
        ![-(1 / 2), -(1 / 2), 1 / 2, -(1 / 2)], ![-(1 / 2), -(1 / 2), -(1 / 2), 1 / 2]] := by
  ext i j; change (f4PMat * wShortRefl.val.map (Int.cast : ℤ → ℝ) * f4PInvMat) i j = _
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (simp [f4PMat, f4PInvMat, wShortRefl]; try norm_num)

theorem f4WeylMat_wTriality (ψ : Fin 4 → ℝ) : (f4WeylMat wTriality).1 *ᵥ ψ = f4Ang3 (f4SO8ToTorus ψ) := by
  rw [f4WeylMat_wTriality_mat]; funext i; fin_cases i <;>
    (simp [f4Ang3, f4SO8ToTorus, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)

theorem f4WeylMat_wShortRefl (ψ : Fin 4 → ℝ) :
    (f4WeylMat wShortRefl).1 *ᵥ ψ = ψ - ((ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2) • ![1, 1, 1, 1] := by
  rw [f4WeylMat_wShortRefl_mat]; funext i; fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)

private lemma f4TorusSO8_blocks (ψ : Fin 4 → ℝ) :
    (f4TorusSO8 ψ).1.1 = blockAlbertMat 1 (rot8Mat ψ) (rot8Mat (f4Ang2 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang3 (f4SO8ToTorus ψ))) := by
  have ha1 : f4Ang1 (f4SO8ToTorus ψ) = ψ := funext fun i => by fin_cases i <;> (simp [f4Ang1, f4SO8ToTorus]; try ring)
  change blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ))) _ _ = _; rw [ha1]

private lemma blockAlbert_conj_f4TorusSO8 {M₁ M₂ M₃ : Matrix.orthogonalGroup (Fin 8) ℝ}
    (htri : ∀ x y : OctR, M₃.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₁.1 *ᵥ x) (M₂.1 *ᵥ y)))
    {ψ ψ' : Fin 4 → ℝ}
    (h1 : M₁.1 * rot8Mat ψ * M₁.1ᵀ = rot8Mat ψ')
    (h2 : M₂.1 * rot8Mat (f4Ang2 (f4SO8ToTorus ψ)) * M₂.1ᵀ = rot8Mat (f4Ang2 (f4SO8ToTorus ψ')))
    (h3 : M₃.1 * rot8Mat (f4Ang3 (f4SO8ToTorus ψ)) * M₃.1ᵀ = rot8Mat (f4Ang3 (f4SO8ToTorus ψ'))) :
    let n : CompactF4 := ⟨⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩, blockAlbert_mem_compactF4 htri⟩
    n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ψ' := by
  intro n; refine Subtype.ext <| Subtype.ext ?_
  change n.1.1 * (f4TorusSO8 ψ).1.1 * (n.1⁻¹).1 = (f4TorusSO8 ψ').1.1
  rw [orth_inv_val n.1, f4TorusSO8_blocks, f4TorusSO8_blocks]
  change blockAlbertMat 1 M₁.1 M₂.1 M₃.1 * blockAlbertMat 1 _ _ _ * (blockAlbertMat 1 M₁.1 M₂.1 M₃.1)ᵀ = _
  rw [blockAlbertMat_transpose, blockAlbertMat_mul, blockAlbertMat_mul, h1, h2, h3]; simp

/-- Concrete `SU(3) ⊂ G₂ ⊂ Spin(9)` realizers for `wSw12` and `wSw23`. -/
private def su3Sw12Mat : Mat3C := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
private def su3Sw23Mat : Mat3C := ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
private def su3Sw12 : CompactSU 3 :=
  ⟨su3Sw12Mat,
    ⟨by change su3Sw12Mat ∈ Matrix.unitaryGroup (Fin 3) ℂ; rw [Matrix.mem_unitaryGroup_iff]; ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases i <;> fin_cases j <;> simp [su3Sw12Mat],
     by change su3Sw12Mat.det = 1; rw [Matrix.det_fin_three]; simp [su3Sw12Mat]⟩⟩
private def su3Sw23 : CompactSU 3 :=
  ⟨su3Sw23Mat,
    ⟨by change su3Sw23Mat ∈ Matrix.unitaryGroup (Fin 3) ℂ; rw [Matrix.mem_unitaryGroup_iff]; ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases i <;> fin_cases j <;> simp [su3Sw23Mat],
     by change su3Sw23Mat.det = 1; rw [Matrix.det_fin_three]; simp [su3Sw23Mat]⟩⟩

private lemma toC4_g2OctMat_su3 (U : CompactSU 3) (x : OctR) :
    toC4 (g2OctMat (su3ToG2 U) *ᵥ x) = ![toC4 x 0, (U.1 *ᵥ ![toC4 x 1, toC4 x 2, toC4 x 3]) 0,
      (U.1 *ᵥ ![toC4 x 1, toC4 x 2, toC4 x 3]) 1, (U.1 *ᵥ ![toC4 x 1, toC4 x 2, toC4 x 3]) 2] := by
  have hre := octRe_g2OctMat (su3ToG2 U) x
  have him := toRC3_su3ToG2Mat_mulVec U.1 (octIm x)
  have h1 : (g2OctMat (su3ToG2 U) *ᵥ x) 1 = x 1 := by
    change octIm (g2OctMat (su3ToG2 U) *ᵥ x) 0 = x 1; rw [octIm_g2OctMat]
    have := congrArg Prod.fst him; simpa [toRC3, su3ToG2, octIm] using this
  have hsnd (k : Fin 3) : (toRC3 (octIm (g2OctMat (su3ToG2 U) *ᵥ x))).2 k = (U.1 *ᵥ ![toC4 x 1, toC4 x 2, toC4 x 3]) k := by
    have := congrFun (congrArg Prod.snd him) k
    have hto : (toRC3 (octIm x)).2 = ![toC4 x 1, toC4 x 2, toC4 x 3] := funext fun j => by fin_cases j <;> exact Complex.ext rfl rfl
    rw [hto] at this; simpa [octIm_g2OctMat, su3ToG2] using this
  funext k; fin_cases k
  · exact Complex.ext (by simpa [toC4, octRe] using hre) (by simpa [toC4] using h1)
  · simpa [toC4, toRC3, octIm] using hsnd 0
  · simpa [toC4, toRC3, octIm] using hsnd 1
  · simpa [toC4, toRC3, octIm] using hsnd 2

private lemma g2OctMat_su3_transpose (U : CompactSU 3) : (g2OctMat (su3ToG2 U))ᵀ = g2OctMat (su3ToG2 U⁻¹) := by
  ext i j; refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun c => ?_) j <;> simp [g2OctMat]

private lemma g2_su3_conj_f4TorusSO8 (U : CompactSU 3) (f : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hact : ∀ a : Fin 4 → ℝ, g2OctMat (su3ToG2 U) * rot8Mat a * (g2OctMat (su3ToG2 U))ᵀ = rot8Mat (f a))
    (ψ : Fin 4 → ℝ)
    (h2 : f (f4Ang2 (f4SO8ToTorus ψ)) = f4Ang2 (f4SO8ToTorus (f ψ)))
    (h3 : f (f4Ang3 (f4SO8ToTorus ψ)) = f4Ang3 (f4SO8ToTorus (f ψ))) :
    g2ToF4 (su3ToG2 U) * f4TorusSO8 ψ * (g2ToF4 (su3ToG2 U))⁻¹ = f4TorusSO8 (f ψ) := by
  refine Subtype.ext <| Subtype.ext ?_
  change (g2ToF4 (su3ToG2 U)).1.1 * (f4TorusSO8 ψ).1.1 * ((g2ToF4 (su3ToG2 U)).1⁻¹).1 = (f4TorusSO8 (f ψ)).1.1
  rw [orth_inv_val, f4TorusSO8_blocks, f4TorusSO8_blocks]
  change blockAlbertMat 1 _ _ _ * blockAlbertMat 1 _ _ _ * (blockAlbertMat 1 _ _ _)ᵀ = _
  rw [blockAlbertMat_transpose, blockAlbertMat_mul, blockAlbertMat_mul, hact, hact, hact, h2, h3]
  simp only [Matrix.transpose_one, mul_one]

private lemma wSw12_mem_spin9 : wSw12 ∈ spin9RealizedWeyl := by
  refine ⟨⟨g2ToF4 (su3ToG2 su3Sw12), g2ToF4_mem_stabE0 _⟩, fun ψ => ?_⟩
  have hact (a : Fin 4 → ℝ) : g2OctMat (su3ToG2 su3Sw12) * rot8Mat a * (g2OctMat (su3ToG2 su3Sw12))ᵀ = rot8Mat ![a 0, a 2, a 1, a 3] := by
    apply Matrix.ext_of_mulVec_single; intro j; apply toC4_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g2OctMat_su3_transpose, toC4_g2OctMat_su3, toC4_rot8Mat_mulVec, toC4_g2OctMat_su3, toC4_rot8Mat_mulVec]
    have hinv : (su3Sw12⁻¹).1 = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
      ext r c; change su3Sw12Matᴴ r c = _; rw [Matrix.conjTranspose_apply]; fin_cases r <;> fin_cases c <;> simp [su3Sw12Mat]
    rw [hinv]; funext k; fin_cases k <;> simp [su3Sw12, su3Sw12Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [show (f4WeylMat wSw12).1 *ᵥ ψ = ![ψ 0, ψ 2, ψ 1, ψ 3] by rw [wSw12, f4WeylMat_b4ToF4Weyl]; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]]
  exact g2_su3_conj_f4TorusSO8 su3Sw12 (fun a => ![a 0, a 2, a 1, a 3]) hact ψ
    (funext fun i => by fin_cases i <;> (simp [f4Ang2, f4SO8ToTorus]; ring))
    (funext fun i => by fin_cases i <;> (simp [f4Ang3, f4SO8ToTorus]; ring))

private lemma wSw23_mem_spin9 : wSw23 ∈ spin9RealizedWeyl := by
  refine ⟨⟨g2ToF4 (su3ToG2 su3Sw23), g2ToF4_mem_stabE0 _⟩, fun ψ => ?_⟩
  have hact (a : Fin 4 → ℝ) : g2OctMat (su3ToG2 su3Sw23) * rot8Mat a * (g2OctMat (su3ToG2 su3Sw23))ᵀ = rot8Mat ![a 0, a 1, a 3, a 2] := by
    apply Matrix.ext_of_mulVec_single; intro j; apply toC4_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g2OctMat_su3_transpose, toC4_g2OctMat_su3, toC4_rot8Mat_mulVec, toC4_g2OctMat_su3, toC4_rot8Mat_mulVec]
    have hinv : (su3Sw23⁻¹).1 = ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by
      ext r c; change su3Sw23Matᴴ r c = _; rw [Matrix.conjTranspose_apply]; fin_cases r <;> fin_cases c <;> simp [su3Sw23Mat]
    rw [hinv]; funext k; fin_cases k <;> simp [su3Sw23, su3Sw23Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [show (f4WeylMat wSw23).1 *ᵥ ψ = ![ψ 0, ψ 1, ψ 3, ψ 2] by rw [wSw23, f4WeylMat_b4ToF4Weyl]; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]]
  exact g2_su3_conj_f4TorusSO8 su3Sw23 (fun a => ![a 0, a 1, a 3, a 2]) hact ψ
    (funext fun i => by fin_cases i <;> (simp [f4Ang2, f4SO8ToTorus]; ring))
    (funext fun i => by fin_cases i <;> (simp [f4Ang3, f4SO8ToTorus]; ring))

/-- Concrete triality realizer inside `Spin(9) ⊂ F₄` for `wSw01` (swapping `ψ₀ ↔ ψ₁`). -/
private def signedPermMat8 (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℝ) : Mat8R :=
  Matrix.of fun i j => if j = p i then s i else 0
private lemma signedPermMat8_mulVec (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℝ) (x : OctR) (i : Fin 8) :
    (signedPermMat8 p s *ᵥ x) i = s i * x (p i) := by
  simp [signedPermMat8, Matrix.mulVec, dotProduct]
private lemma signedPermMat8_mem_orth (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    signedPermMat8 p s ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]; simp only [signedPermMat8, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (p i) (fun k _ hk => by simp [hk]) (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hij : i = j
  · subst hij; simpa [sq] using hs i
  · simp [hij, show p i ≠ p j from fun h => hij (p.injective h)]

private def sw01P1 : Equiv.Perm (Fin 8) := ⟨![2, 3, 0, 1, 4, 5, 6, 7], ![2, 3, 0, 1, 4, 5, 6, 7], by decide, by decide⟩
private def sw01P3 : Equiv.Perm (Fin 8) := ⟨![0, 1, 2, 3, 6, 7, 4, 5], ![0, 1, 2, 3, 6, 7, 4, 5], by decide, by decide⟩
private def sw01M1 : Mat8R := signedPermMat8 sw01P1 ![1, 1, -1, -1, 1, 1, 1, 1]
private def sw01M2 : Mat8R := signedPermMat8 sw01P1 ![-1, 1, 1, -1, 1, 1, 1, 1]
private def sw01M3 : Mat8R := signedPermMat8 sw01P3 ![1, 1, 1, 1, 1, -1, -1, 1]
private lemma sw01M_orth : sw01M1 ∈ Matrix.orthogonalGroup (Fin 8) ℝ ∧ sw01M2 ∈ Matrix.orthogonalGroup (Fin 8) ℝ ∧ sw01M3 ∈ Matrix.orthogonalGroup (Fin 8) ℝ :=
  ⟨signedPermMat8_mem_orth _ _ fun i => by fin_cases i <;> norm_num,
   signedPermMat8_mem_orth _ _ fun i => by fin_cases i <;> norm_num,
   signedPermMat8_mem_orth _ _ fun i => by fin_cases i <;> norm_num⟩
private lemma toC4_sw01M1 (x : OctR) : toC4 (sw01M1 *ᵥ x) = ![toC4 x 1, -toC4 x 0, toC4 x 2, toC4 x 3] := by
  funext k; fin_cases k <;> (apply Complex.ext <;> simp [sw01M1, sw01P1, signedPermMat8_mulVec, toC4])
private lemma toC4_sw01M2 (x : OctR) : toC4 (sw01M2 *ᵥ x) = ![-star (toC4 x 1), star (toC4 x 0), toC4 x 2, toC4 x 3] := by
  funext k; fin_cases k <;> (apply Complex.ext <;> simp [sw01M2, sw01P1, signedPermMat8_mulVec, toC4])
private lemma toC4_sw01M3 (x : OctR) : toC4 (sw01M3 *ᵥ x) = ![toC4 x 0, toC4 x 1, star (toC4 x 3), -star (toC4 x 2)] := by
  funext k; fin_cases k <;> (apply Complex.ext <;> simp [sw01M3, sw01P3, signedPermMat8_mulVec, toC4])

private lemma wSw01_mem_spin9 : wSw01 ∈ spin9RealizedWeyl := by
  have htri (x y : OctR) : sw01M3 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (sw01M1 *ᵥ x) (sw01M2 *ᵥ y)) := toC4_injective <| by
    rw [toC4_sw01M3, toC4_octConjR_mul_eq, toC4_octConjR_mul_eq, toC4_sw01M1, toC4_sw01M2]
    funext k; fin_cases k <;> simp [star_sub, star_add, star_mul'] <;> ring
  let O1 : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨sw01M1, sw01M_orth.1⟩
  let O2 : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨sw01M2, sw01M_orth.2.1⟩
  let O3 : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨sw01M3, sw01M_orth.2.2⟩
  refine ⟨⟨⟨⟨blockAlbertMat 1 O1.1 O2.1 O3.1, blockAlbertMat_mem_orth 1 O1 O2 O3⟩,
    blockAlbert_mem_compactF4 (M₁ := O1) (M₂ := O2) (M₃ := O3) htri⟩,
    blockAlbert_mem_stabE0 (M₁ := O1) (M₂ := O2) (M₃ := O3) htri⟩, fun ψ => ?_⟩
  have hst (t : ℝ) : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  have hm1 (a : Fin 4 → ℝ) : sw01M1 * rot8Mat a * sw01M1ᵀ = rot8Mat ![a 1, a 0, a 2, a 3] := by
    have hinv (x : OctR) : toC4 (sw01M1ᵀ *ᵥ x) = ![-toC4 x 1, toC4 x 0, toC4 x 2, toC4 x 3] := by
      have h := toC4_sw01M1 (sw01M1ᵀ *ᵥ x); rw [Matrix.mulVec_mulVec, orth_mul_t O1, Matrix.one_mulVec] at h
      funext k; fin_cases k <;> [ (have h1 := congrFun h 1; simp at h1 ⊢; rw [h1, neg_neg]); exact (congrFun h 0).symm; exact (congrFun h 2).symm; exact (congrFun h 3).symm ]
    apply Matrix.ext_of_mulVec_single; intro j; apply toC4_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_sw01M1, toC4_rot8Mat_mulVec, hinv, toC4_rot8Mat_mulVec]; funext k; fin_cases k <;> simp
  have hm2 (a : Fin 4 → ℝ) : sw01M2 * rot8Mat a * sw01M2ᵀ = rot8Mat ![-a 1, -a 0, a 2, a 3] := by
    have hinv (x : OctR) : toC4 (sw01M2ᵀ *ᵥ x) = ![star (toC4 x 1), -star (toC4 x 0), toC4 x 2, toC4 x 3] := by
      have h := toC4_sw01M2 (sw01M2ᵀ *ᵥ x); rw [Matrix.mulVec_mulVec, orth_mul_t O2, Matrix.one_mulVec] at h
      funext k; fin_cases k <;> [ simpa using (congrArg star (congrFun h 1)).symm; simpa using (congrArg (fun z => -star z) (congrFun h 0)).symm; exact (congrFun h 2).symm; exact (congrFun h 3).symm ]
    apply Matrix.ext_of_mulVec_single; intro j; apply toC4_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_sw01M2, toC4_rot8Mat_mulVec, hinv, toC4_rot8Mat_mulVec]; funext k; fin_cases k <;> simp [hst]
  have hm3 (a : Fin 4 → ℝ) : sw01M3 * rot8Mat a * sw01M3ᵀ = rot8Mat ![a 0, a 1, -a 3, -a 2] := by
    have hinv (x : OctR) : toC4 (sw01M3ᵀ *ᵥ x) = ![toC4 x 0, toC4 x 1, -star (toC4 x 3), star (toC4 x 2)] := by
      have h := toC4_sw01M3 (sw01M3ᵀ *ᵥ x); rw [Matrix.mulVec_mulVec, orth_mul_t O3, Matrix.one_mulVec] at h
      funext k; fin_cases k <;> [ exact (congrFun h 0).symm; exact (congrFun h 1).symm; simpa using (congrArg (fun z => -star z) (congrFun h 3)).symm; simpa using (congrArg star (congrFun h 2)).symm ]
    apply Matrix.ext_of_mulVec_single; intro j; apply toC4_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_sw01M3, toC4_rot8Mat_mulVec, hinv, toC4_rot8Mat_mulVec]; funext k; fin_cases k <;> simp [hst]
  rw [show (f4WeylMat wSw01).1 *ᵥ ψ = ![ψ 1, ψ 0, ψ 2, ψ 3] by rw [wSw01, f4WeylMat_b4ToF4Weyl]; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]]
  exact blockAlbert_conj_f4TorusSO8 htri (hm1 ψ)
    (by rw [hm2]; congr 1; funext i; fin_cases i <;> (simp [f4Ang2, f4SO8ToTorus]; ring))
    (by rw [hm3]; congr 1; funext i; fin_cases i <;> (simp [f4Ang3, f4SO8ToTorus]; ring))

/-- Concrete `s3ToF4` normalizer theorems: `swap 1 2` realizes `wFlip0`, `ρ` realizes `wTriality`, `swap 0 1` realizes `wShortRefl`. -/
private lemma octConjR_rot8Mat_conj (a : Fin 4 → ℝ) (x : OctR) :
    octConjR (rot8Mat a *ᵥ octConjR x) = rot8Mat ![-a 0, a 1, a 2, a 3] *ᵥ x := toC4_injective <| by
  have hst (t : ℝ) : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  rw [toC4_octConjR, toC4_rot8Mat_mulVec, toC4_octConjR, toC4_rot8Mat_mulVec]; funext k; fin_cases k <;> simp [hst]

private lemma toAlbert_s3ToF4 (π : Equiv.Perm (Fin 3)) (X : Vec27R) :
    let a := toAlbert X; let u : Fin 3 → OctR := ![a.2.1, a.2.2.1, a.2.2.2]
    let f : OctR → OctR := if Equiv.Perm.sign π = 1 then id else octConjR
    toAlbert ((s3ToF4 π).1.1 *ᵥ X) = (fun k => a.1 (π.symm k), f (u (π.symm 0)), f (u (π.symm 1)), f (u (π.symm 2))) := by
  rw [s3ToF4_act]; exact toAlbert_ofAlbert _

theorem s3ToF4_swap12_conj_f4TorusSO8 (ψ : Fin 4 → ℝ) :
    s3ToF4 (Equiv.swap 1 2) * f4TorusSO8 ψ * (s3ToF4 (Equiv.swap 1 2))⁻¹ = f4TorusSO8 ((f4WeylMat wFlip0).1 *ᵥ ψ) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  rw [show (f4WeylMat wFlip0).1 *ᵥ ψ = ![-ψ 0, ψ 1, ψ 2, ψ 3] by
      rw [wFlip0, f4WeylMat_b4ToF4Weyl]; funext i; fin_cases i <;> simp [show (1 : Equiv.Perm (Fin 4)).symm = 1 from rfl],
    show (s3ToF4 τ)⁻¹ = s3ToF4 τ by rw [← map_inv, show τ⁻¹ = τ by decide]]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext ?_
  change toAlbert (((s3ToF4 τ).1.1 * (f4TorusSO8 ψ).1.1 * (s3ToF4 τ).1.1) *ᵥ Pi.single j 1) = toAlbert ((f4TorusSO8 _).1.1 *ᵥ Pi.single j 1)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toAlbert_s3ToF4, f4TorusSO8_blocks, f4TorusSO8_blocks,
    toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, toAlbert_s3ToF4]
  have hτ : Equiv.Perm.sign τ = -1 ∧ τ.symm 0 = 0 ∧ τ.symm 1 = 2 ∧ τ.symm 2 = 1 := by decide
  simp only [hτ.1, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, hτ.2.1, hτ.2.2.1, hτ.2.2.2, Matrix.one_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, octConjR_rot8Mat_conj]
  have hg2 : ![-f4Ang3 (f4SO8ToTorus ψ) 0, f4Ang3 (f4SO8ToTorus ψ) 1, f4Ang3 (f4SO8ToTorus ψ) 2, f4Ang3 (f4SO8ToTorus ψ) 3] =
      f4Ang2 (f4SO8ToTorus ![-ψ 0, ψ 1, ψ 2, ψ 3]) := funext fun i => by fin_cases i <;> (simp [f4Ang2, f4Ang3, f4SO8ToTorus]; ring)
  have hg3 : ![-f4Ang2 (f4SO8ToTorus ψ) 0, f4Ang2 (f4SO8ToTorus ψ) 1, f4Ang2 (f4SO8ToTorus ψ) 2, f4Ang2 (f4SO8ToTorus ψ) 3] =
      f4Ang3 (f4SO8ToTorus ![-ψ 0, ψ 1, ψ 2, ψ 3]) := funext fun i => by fin_cases i <;> (simp [f4Ang2, f4Ang3, f4SO8ToTorus]; ring)
  rw [hg2, hg3]; exact Prod.ext (funext fun k => by fin_cases k <;> simp [hτ.2.1, hτ.2.2.1, hτ.2.2.2]) rfl

theorem s3ToF4_triality_conj_f4TorusSO8 (ψ : Fin 4 → ℝ) :
    let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    s3ToF4 ρ * f4TorusSO8 ψ * (s3ToF4 ρ)⁻¹ = f4TorusSO8 ((f4WeylMat wTriality).1 *ᵥ ψ) := by
  intro ρ; rw [f4WeylMat_wTriality, ← map_inv]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext ?_
  change toAlbert (((s3ToF4 ρ).1.1 * (f4TorusSO8 ψ).1.1 * (s3ToF4 ρ⁻¹).1.1) *ᵥ Pi.single j 1) = toAlbert ((f4TorusSO8 _).1.1 *ᵥ Pi.single j 1)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toAlbert_s3ToF4, f4TorusSO8_blocks, f4TorusSO8_blocks,
    toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, toAlbert_s3ToF4]
  have hρ : Equiv.Perm.sign ρ = 1 ∧ Equiv.Perm.sign ρ⁻¹ = 1 ∧
      ρ.symm 0 = 2 ∧ ρ.symm 1 = 0 ∧ ρ.symm 2 = 1 ∧ ρ⁻¹.symm 0 = 1 ∧ ρ⁻¹.symm 1 = 2 ∧ ρ⁻¹.symm 2 = 0 := by decide
  simp only [hρ.1, hρ.2.1, ↓reduceIte, id_eq, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2.1, hρ.2.2.2.2.2.1, hρ.2.2.2.2.2.2.1, hρ.2.2.2.2.2.2.2,
    Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hg2 : ψ = f4Ang2 (f4SO8ToTorus (f4Ang3 (f4SO8ToTorus ψ))) := funext fun i => by fin_cases i <;> (simp [f4Ang2, f4Ang3, f4SO8ToTorus]; ring)
  have hg3 : f4Ang2 (f4SO8ToTorus ψ) = f4Ang3 (f4SO8ToTorus (f4Ang3 (f4SO8ToTorus ψ))) := funext fun i => by fin_cases i <;> (simp [f4Ang2, f4Ang3, f4SO8ToTorus]; ring)
  rw [← hg2, ← hg3]; exact Prod.ext (funext fun k => by fin_cases k <;> simp [hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2.1, hρ.2.2.2.2.2.1, hρ.2.2.2.2.2.2.1, hρ.2.2.2.2.2.2.2]) rfl

theorem s3ToF4_shortRefl_conj_f4TorusSO8 (ψ : Fin 4 → ℝ) :
    s3ToF4 (Equiv.swap 0 1) * f4TorusSO8 ψ * (s3ToF4 (Equiv.swap 0 1))⁻¹ = f4TorusSO8 ((f4WeylMat wShortRefl).1 *ᵥ ψ) := by
  let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hperm : Equiv.swap (0 : Fin 3) 1 = ρ * τ := by decide
  have hw : wShortRefl = wTriality * wFlip0 := by decide
  rw [hperm, map_mul]
  calc (s3ToF4 ρ * s3ToF4 τ) * f4TorusSO8 ψ * (s3ToF4 ρ * s3ToF4 τ)⁻¹
      = s3ToF4 ρ * (s3ToF4 τ * f4TorusSO8 ψ * (s3ToF4 τ)⁻¹) * (s3ToF4 ρ)⁻¹ := by group
    _ = f4TorusSO8 ((f4WeylMat wTriality).1 *ᵥ ((f4WeylMat wFlip0).1 *ᵥ ψ)) := by rw [s3ToF4_swap12_conj_f4TorusSO8, s3ToF4_triality_conj_f4TorusSO8]
    _ = f4TorusSO8 ((f4WeylMat wShortRefl).1 *ᵥ ψ) := by rw [hw, map_mul]; simp [Matrix.mulVec_mulVec]

/-- Every one of the `384` signed permutations in `W(B₄)` is realized inside `Spin(9) = f4StabE0`. -/
theorem b4ToF4Weyl_mem_spin9 (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) :
    b4ToF4Weyl s σ ∈ spin9RealizedWeyl := by
  have wFlip0_mem : wFlip0 ∈ spin9RealizedWeyl := ⟨⟨s3ToF4 (Equiv.swap 1 2), s3ToF4_swap12_mem_stabE0⟩, s3ToF4_swap12_conj_f4TorusSO8⟩
  have hmul (s₁ s₂ : Fin 4 → ℤˣ) (σ₁ σ₂ : Equiv.Perm (Fin 4)) :
      b4ToF4Weyl s₁ σ₁ * b4ToF4Weyl s₂ σ₂ = b4ToF4Weyl (fun i => s₁ i * s₂ (σ₁.symm i)) (σ₁ * σ₂) :=
    f4WeylMat_injective <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      rw [map_mul]; change ((f4WeylMat (b4ToF4Weyl s₁ σ₁)).1 * (f4WeylMat (b4ToF4Weyl s₂ σ₂)).1) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, f4WeylMat_b4ToF4Weyl, f4WeylMat_b4ToF4Weyl, f4WeylMat_b4ToF4Weyl]
      funext i; simp [mul_assoc, Equiv.Perm.mul_def]
  have h1 : b4ToF4Weyl 1 (1 : Equiv.Perm (Fin 4)) = 1 :=
    f4WeylMat_injective <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      rw [f4WeylMat_b4ToF4Weyl, map_one]
      change (fun i => ((1 : Fin 4 → ℤˣ) i : ℝ) * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)).symm i)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ Pi.single j 1
      rw [Matrix.one_mulVec]; funext i; simp [Equiv.Perm.one_def]
  have h02 : b4ToF4Weyl 1 (Equiv.swap 0 2) ∈ spin9RealizedWeyl := by rw [show b4ToF4Weyl 1 (Equiv.swap 0 2) = wSw12 * wSw01 * wSw12 by rw [wSw12, wSw01, hmul, hmul]; congr 1; decide]; exact mul_mem (mul_mem wSw12_mem_spin9 wSw01_mem_spin9) wSw12_mem_spin9
  have h03 : b4ToF4Weyl 1 (Equiv.swap 0 3) ∈ spin9RealizedWeyl := by rw [show b4ToF4Weyl 1 (Equiv.swap 0 3) = wSw23 * b4ToF4Weyl 1 (Equiv.swap 0 2) * wSw23 by rw [wSw23, hmul, hmul]; congr 1; decide]; exact mul_mem (mul_mem wSw23_mem_spin9 h02) wSw23_mem_spin9
  have h13 : b4ToF4Weyl 1 (Equiv.swap 1 3) ∈ spin9RealizedWeyl := by rw [show b4ToF4Weyl 1 (Equiv.swap 1 3) = wSw23 * wSw12 * wSw23 by rw [wSw23, wSw12, hmul, hmul]; congr 1; decide]; exact mul_mem (mul_mem wSw23_mem_spin9 wSw12_mem_spin9) wSw23_mem_spin9
  have hrefl (a : Fin 4) : b4ToF4Weyl 1 (Equiv.swap a a) ∈ spin9RealizedWeyl := by
    rw [Equiv.swap_self]; change b4ToF4Weyl 1 (1 : Equiv.Perm (Fin 4)) ∈ spin9RealizedWeyl; rw [h1]; exact one_mem _
  have hsym {a b : Fin 4} (hab : b4ToF4Weyl 1 (Equiv.swap a b) ∈ spin9RealizedWeyl) : b4ToF4Weyl 1 (Equiv.swap b a) ∈ spin9RealizedWeyl := by rwa [Equiv.swap_comm]
  have hswap (a b : Fin 4) : b4ToF4Weyl 1 (Equiv.swap a b) ∈ spin9RealizedWeyl := by
    fin_cases a <;> fin_cases b <;>
      [ exact hrefl 0; exact wSw01_mem_spin9; exact h02; exact h03;
        exact hsym wSw01_mem_spin9; exact hrefl 1; exact wSw12_mem_spin9; exact h13;
        exact hsym h02; exact hsym wSw12_mem_spin9; exact hrefl 2; exact wSw23_mem_spin9;
        exact hsym h03; exact hsym h13; exact hsym wSw23_mem_spin9; exact hrefl 3 ]
  rw [show b4ToF4Weyl s σ = b4ToF4Weyl s 1 * b4ToF4Weyl 1 σ by rw [hmul]; simp]; refine mul_mem ?_ ?_
  · have hflip (k : Fin 4) : b4ToF4Weyl (fun i => if i = k then -1 else 1) 1 ∈ spin9RealizedWeyl := by
      rw [show b4ToF4Weyl (fun i => if i = k then -1 else 1) 1 = b4ToF4Weyl 1 (Equiv.swap 0 k) * wFlip0 * b4ToF4Weyl 1 (Equiv.swap 0 k) by
        rw [wFlip0, hmul, hmul]; exact congrArg₂ b4ToF4Weyl (funext fun i => by fin_cases k <;> fin_cases i <;> decide) (by fin_cases k <;> decide)]
      exact mul_mem (mul_mem (hswap 0 k) wFlip0_mem) (hswap 0 k)
    have hfl (k : Fin 4) : (if s k = 1 then (1 : F4Weyl) else b4ToF4Weyl (fun i => if i = k then -1 else 1) 1) ∈ spin9RealizedWeyl := by split_ifs; exact one_mem _; exact hflip k
    have hprod : b4ToF4Weyl s 1 =
        (if s 0 = 1 then 1 else b4ToF4Weyl (fun i => if i = 0 then -1 else 1) 1) * (if s 1 = 1 then 1 else b4ToF4Weyl (fun i => if i = 1 then -1 else 1) 1) *
        (if s 2 = 1 then 1 else b4ToF4Weyl (fun i => if i = 2 then -1 else 1) 1) * (if s 3 = 1 then 1 else b4ToF4Weyl (fun i => if i = 3 then -1 else 1) 1) := by
      apply f4WeylMat_injective; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
      simp only [map_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      have hite (k : Fin 4) (v : Fin 4 → ℝ) :
          (f4WeylMat (if s k = 1 then 1 else b4ToF4Weyl (fun i => if i = k then -1 else 1) 1)).1 *ᵥ v = fun i => (if i = k then (s k : ℝ) else 1) * v i := by
        rcases Int.units_eq_one_or (s k) with hk | hk
        · simp [hk]
        · simp only [hk, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, f4WeylMat_b4ToF4Weyl, show (1 : Equiv.Perm (Fin 4)).symm = 1 from rfl, Equiv.Perm.coe_one, id_eq]
          funext i; split_ifs <;> simp
      rw [f4WeylMat_b4ToF4Weyl, hite 3, hite 2, hite 1, hite 0]; funext i; fin_cases i <;> simp [Equiv.Perm.one_def]
    rw [hprod]; exact mul_mem (mul_mem (mul_mem (hfl 0) (hfl 1)) (hfl 2)) (hfl 3)
  · induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [h1]; exact one_mem _
    | swap_mul f x y hxy ih => rw [show b4ToF4Weyl 1 (Equiv.swap x y * f) = b4ToF4Weyl 1 (Equiv.swap x y) * b4ToF4Weyl 1 f by rw [hmul]; congr 1]; exact mul_mem (hswap x y) ih

/-! ### 3. `1152 = 3 × 384` Coset Bijection, Full Realizability, Class-Function Invariance, and Master Summary -/

theorem card_b4Weyl : Fintype.card ((Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) = 384 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, show Fintype.card ℤˣ = 2 by decide]; norm_num

/-- **Exact `1152 = 3 × 384` Coset Bijection `Fin 3 × W(B₄) ≃ W(F₄)`.** -/
def f4WeylTrialityB4Equiv : Fin 3 × ((Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) ≃ F4Weyl :=
  Equiv.ofBijective (fun p => wTriality ^ p.1.1 * b4ToF4Weyl p.2.1 p.2.2) <| by
    have hinj : Function.Injective (fun p : Fin 3 × ((Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) => wTriality ^ p.1.1 * b4ToF4Weyl p.2.1 p.2.2) := by
      rintro ⟨k₁, s₁, σ₁⟩ ⟨k₂, s₂, σ₂⟩ h
      have hpow3 : wTriality ^ 3 = 1 := by decide
      have h3L : wTriality * wTriality * wTriality = 1 := by simpa [pow_succ, pow_two] using hpow3
      have hinv1 : wTriality⁻¹ = wTriality ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_two, mul_assoc] using h3L)
      have hinv2 : (wTriality ^ 2)⁻¹ = wTriality := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h3L)
      have hb4_ent (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) :
          (f4WeylMat (b4ToF4Weyl s σ)).1 0 0 = 0 ∨ (f4WeylMat (b4ToF4Weyl s σ)).1 0 0 = 1 ∨ (f4WeylMat (b4ToF4Weyl s σ)).1 0 0 = -1 := by
        have hv := congrFun (f4WeylMat_b4ToF4Weyl s σ (Pi.single 0 1)) 0
        rw [Matrix.mulVec_single_one] at hv; change (f4WeylMat (b4ToF4Weyl s σ)).1 0 0 = _ at hv; simp only [Pi.single_apply] at hv
        split_ifs at hv
        · rcases Int.units_eq_one_or (s 0) with hs | hs <;> [exact Or.inr (Or.inl (by simpa [hs] using hv)); exact Or.inr (Or.inr (by simpa [hs] using hv))]
        · exact Or.inl (by simpa using hv)
      have hb4_mul (a b : (Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) :
          ∃ c : (Fin 4 → ℤˣ) × Equiv.Perm (Fin 4), b4ToF4Weyl a.1 a.2 * (b4ToF4Weyl b.1 b.2)⁻¹ = b4ToF4Weyl c.1 c.2 := by
        refine ⟨(fun i => a.1 i * (b.1 (b.2 (a.2.symm i)))⁻¹, a.2 * b.2⁻¹), f4WeylMat_injective <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_⟩
        have hinv (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (ψ : Fin 4 → ℝ) :
            (f4WeylMat (b4ToF4Weyl s σ)⁻¹).1 *ᵥ ψ = fun i => ((s (σ i))⁻¹ : ℤˣ) • ψ (σ i) := by
          have h1 := congrArg (fun v => (f4WeylMat (b4ToF4Weyl s σ)⁻¹).1 *ᵥ v) (f4WeylMat_b4ToF4Weyl s σ (fun i => ((s (σ i))⁻¹ : ℤˣ) • ψ (σ i)))
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one] at h1; simp only [OneMemClass.coe_one, Matrix.one_mulVec] at h1
          have heq : (fun i => (s i : ℝ) * ((s (σ (σ.symm i)))⁻¹ : ℤˣ) • ψ (σ (σ.symm i))) = ψ := funext fun i => by simp only [Equiv.apply_symm_apply]; rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs]
          rw [heq] at h1; exact h1.symm
        rw [map_mul]; change ((f4WeylMat (b4ToF4Weyl a.1 a.2)).1 * (f4WeylMat (b4ToF4Weyl b.1 b.2)⁻¹).1) *ᵥ _ = _
        rw [← Matrix.mulVec_mulVec, hinv, f4WeylMat_b4ToF4Weyl, f4WeylMat_b4ToF4Weyl]
        funext i; simp only [Units.val_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Int.cast_mul, mul_assoc]
        rcases Int.units_eq_one_or (b.1 (b.2 (a.2.symm i))) with hs | hs <;> simp [hs]
      have ht1 : (f4WeylMat wTriality).1 0 0 = -(1 / 2) := by rw [f4WeylMat_wTriality_mat]; rfl
      have ht2 : (f4WeylMat (wTriality ^ 2)).1 0 0 = -(1 / 2) := by
        rw [sq, map_mul]; change ((f4WeylMat wTriality).1 * (f4WeylMat wTriality).1) 0 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_four, f4WeylMat_wTriality_mat]; simp; norm_num
      have hk : k₁ = k₂ := by
        by_contra hne; obtain ⟨c, hc⟩ := hb4_mul (s₂, σ₂) (s₁, σ₁); dsimp only at h
        have hrel : (wTriality ^ k₂.1)⁻¹ * wTriality ^ k₁.1 = b4ToF4Weyl c.1 c.2 := by
          rw [← hc]; calc (wTriality ^ k₂.1)⁻¹ * wTriality ^ k₁.1 = (wTriality ^ k₂.1)⁻¹ * (wTriality ^ k₁.1 * b4ToF4Weyl s₁ σ₁) * (b4ToF4Weyl s₁ σ₁)⁻¹ := by group
            _ = (wTriality ^ k₂.1)⁻¹ * (wTriality ^ k₂.1 * b4ToF4Weyl s₂ σ₂) * (b4ToF4Weyl s₁ σ₁)⁻¹ := by rw [h]
            _ = _ := by group
        have hent := hb4_ent c.1 c.2; rw [← hrel] at hent
        have hbad1 (he : (wTriality ^ k₂.1)⁻¹ * wTriality ^ k₁.1 = wTriality) : False := by rw [he, ht1] at hent; norm_num at hent
        have hbad2 (he : (wTriality ^ k₂.1)⁻¹ * wTriality ^ k₁.1 = wTriality ^ 2) : False := by rw [he, ht2] at hent; norm_num at hent
        fin_cases k₁ <;> fin_cases k₂ <;>
          [ exact absurd rfl hne; exact hbad2 (by simp [hinv1]); exact hbad1 (by simp [hinv2]);
            exact hbad1 (by simp); exact absurd rfl hne; exact hbad2 (by change (wTriality ^ 2)⁻¹ * wTriality ^ 1 = wTriality ^ 2; rw [pow_one, hinv2, pow_two]);
            exact hbad2 (by simp); exact hbad1 (by simp [hinv1, pow_two, ← mul_assoc, h3L]); exact absurd rfl hne ]
      subst hk; exact Prod.ext rfl (b4ToF4Weyl_injective (mul_left_cancel h))
    refine ⟨hinj, (Finite.injective_iff_surjective_of_equiv ?_).mp hinj⟩
    exact Fintype.equivOfCardEq <| by rw [Fintype.card_prod, Fintype.card_fin, card_b4Weyl, card_f4Weyl]

/-- **Every element `w ∈ W(F₄)` (all `1152`) is realized by a concrete conjugator `n_w ∈ CompactF4`.** -/
theorem f4RealizedWeyl_eq_top : f4RealizedWeyl = ⊤ := by
  rw [eq_top_iff]; intro w _
  obtain ⟨⟨k, s, σ⟩, rfl⟩ := f4WeylTrialityB4Equiv.surjective w
  have ht : wTriality ∈ f4RealizedWeyl := ⟨s3ToF4 (Equiv.swap 0 1 * Equiv.swap 1 2), s3ToF4_triality_conj_f4TorusSO8⟩
  exact mul_mem (pow_mem ht k.1) (spin9RealizedWeyl_le_f4RealizedWeyl (b4ToF4Weyl_mem_spin9 s σ))

theorem compactF4_realizes_all_weyl (w : F4Weyl) :
    ∃ n : CompactF4, ∀ ψ : Fin 4 → ℝ, n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ) := by
  have h : w ∈ f4RealizedWeyl := by rw [f4RealizedWeyl_eq_top]; trivial
  exact h

/-- **Consequence:** every class function `f : CompactF4 → ℂ` restricted to `f4TorusSO8` is `W(F₄)`-invariant (`1152` elements). -/
theorem f4_classFn_weyl_invariant (f : CompactF4 → ℂ) (hf : ∀ g h : CompactF4, f (g * h * g⁻¹) = f h)
    (w : F4Weyl) (ψ : Fin 4 → ℝ) :
    f (f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ)) = f (f4TorusSO8 ψ) := by
  obtain ⟨n, hn⟩ := compactF4_realizes_all_weyl w
  rw [← hn ψ, hf n (f4TorusSO8 ψ)]

/-- Master summary: concrete `1152`-element `W(F₄) ⊂ N_{F₄}(T⁴)`, `384`-element `W(B₄) ⊂ N_{Spin(9)}(T⁴)`,
Cayley projective plane `𝕆ℙ²`, `Spin(9) = Stab_{F₄}(E₀)` branching `26 = 1 ⊕ 9 ⊕ 16`, and exact order-2
double-cover kernel `ker(j2ToO9) = {1, f4Sigma1}`. -/
theorem compact_f4_weyl_and_spin9_master :
    (Fintype.card F4Weyl = 1152 ∧ Nat.card f4WeylMat.range = 1152 ∧ Fintype.card ((Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) = 384 ∧
      (∀ s σ, b4ToF4Weyl s σ ∈ spin9RealizedWeyl) ∧
      (∀ w : F4Weyl, ∃ n : CompactF4, ∀ ψ : Fin 4 → ℝ, n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ)) ∧
      (∀ (f : CompactF4 → ℂ), (∀ g h, f (g * h * g⁻¹) = f h) → ∀ w ψ, f (f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ)) = f (f4TorusSO8 ψ))) ∧
    ((∀ g : CompactF4, ∀ P ∈ CayleyPlane, g.1.1 *ᵥ P ∈ CayleyPlane) ∧
      (∀ k : Fin 3, albertE k ∈ CayleyPlane) ∧
      (∀ j k : Fin 3, ∃ π : Equiv.Perm (Fin 3), (s3ToF4 π).1.1 *ᵥ albertE j = albertE k) ∧
      albertOne ∉ CayleyPlane ∧ cayleyPlaneOffDiag ∈ CayleyPlane) ∧
    ((∀ g : f4StabE0, (f4ToO26 g.1).1.trace = 1 + (j2ToO9 g).1.trace + (spin16ToO16 g).1.trace) ∧
      (∀ ψ : Fin 4 → ℝ, (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace = 1 + 2 * ∑ i : Fin 4, Real.cos (ψ i)) ∧
      (∀ ψ : Fin 4 → ℝ, (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace =
        ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2)) ∧
      (j2ToO9.ker : Set f4StabE0) = {1, f4Sigma1Stab} ∧ Nat.card j2ToO9.ker = 2 ∧
      (spin16ToO16 f4Sigma1Stab).1 = -1) :=
  ⟨⟨card_f4Weyl, card_f4WeylMat_range, card_b4Weyl, b4ToF4Weyl_mem_spin9, compactF4_realizes_all_weyl, f4_classFn_weyl_invariant⟩,
   ⟨fun g _ hP => compactF4_maps_cayleyPlane g hP, albertE_mem_cayleyPlane, s3ToF4_transitive_albertE,
    cayleyPlane_sanity.1, cayleyPlane_sanity.2⟩,
   ⟨f4StabE0_trace_branching, j2ToO9_f4TorusSO8_trace, spin16ToO16_f4TorusSO8_trace,
    j2ToO9_ker_eq, j2ToO9_ker_card, spin16ToO16_f4Sigma1⟩⟩

end
end EverythingIsALie.CompactLie.F4Weyl
