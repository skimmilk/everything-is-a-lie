/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.InfiniteVolumeSSB
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSPoly

/-!
# Double-Well Infinite-Volume `ℝ²` OS Bilinear Pairing and `ℤ₂` Parity on `PosPolyR2`

Establishes the algebraic and symmetry structure needed for Osterwalder–Schrader reconstruction
of the `ℤ₂`-symmetric periodic continuum double-well `φ⁴₂` limit `dwR2SchwingerSym`:

1. **Infinite-Volume Euclidean & `ℤ₂` Symmetries (`dwR2SchwingerSym_perm`,
   `dwR2SchwingerSym_reflect1`, `dwR2SchwingerSym_neg_pow`, `dwR2ListSchwingerSym`):**
   permutation, coordinate reflections, coordinate swap, translation, and exact `ℤ₂` parity.
2. **Polynomial `ℤ₂` Parity (`posPolyParity`):** involutive linear map multiplying degree-`n`
   monomials by `(-1)^n`, commuting with `posPolySpaceShift` and `posPolyTimeShift`.
3. **OS Bilinear Pairing (`dwR2OSBilinFun`):** bilinearity, symmetry, vacuum normalization,
   `ℤ₂` parity symmetry/isometry, spatial translation invariance, and positive-time shift symmetry.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Infinite-Volume Symmetries of `dwR2SchwingerSym` and List Indexing -/

theorem dwR2SchwingerSym_perm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n (f ∘ p) = dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerSym_eq_half_plus_minus,
    dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerMinus_eq_neg_pow_plus,
    dwR2SchwingerPlus_perm]

theorem dwR2SchwingerSym_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n (fun i => (f i).reflect1) =
      dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerSym_eq_half_plus_minus,
    dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerMinus_eq_neg_pow_plus,
    dwR2SchwingerPlus_reflect1]

theorem dwR2SchwingerSym_reflect2 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n (fun i => (f i).reflect2) =
      dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerSym_eq_half_plus_minus,
    dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerMinus_eq_neg_pow_plus,
    dwR2SchwingerPlus_reflect2]

theorem dwR2SchwingerSym_swap (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n (fun i => (f i).swap) =
      dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerSym_eq_half_plus_minus,
    dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerMinus_eq_neg_pow_plus,
    dwR2SchwingerPlus_swap]

/-- Exact `ℤ₂` flip invariance of the symmetric infinite-volume Schwinger functions:
`(-1)^n * S_{sym}^{(n)}(f) = S_{sym}^{(n)}(f)`. -/
theorem dwR2SchwingerSym_neg_pow (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    (-1 : ℝ) ^ n * dwR2SchwingerSym m hm lam hlam σ hσ n f =
      dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerMinus_eq_neg_pow_plus]
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (-1 : ℝ) ^ n * ((1 / 2 : ℝ) * dwR2SchwingerPlus m hm lam hlam σ hσ n f +
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ n * dwR2SchwingerPlus m hm lam hlam σ hσ n f)) =
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ n * dwR2SchwingerPlus m hm lam hlam σ hσ n f) +
      (1 / 2 : ℝ) * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * dwR2SchwingerPlus m hm lam hlam σ hσ n f) := by
    ring
  rw [hmul, hsq, one_mul]; ring

theorem dwR2SchwingerSym_odd_eq_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (hn : Odd n) (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n f = 0 := by
  have h := dwR2SchwingerSym_neg_pow m hm lam hlam σ hσ n f
  rw [hn.neg_one_pow] at h; linarith

/-- List-indexed symmetric torus double-well Schwinger function on `T²_{2^k}`. -/
def dwTorusListSchwingerSym (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (σ : ℝ) (L : List TestFnR2) : ℝ :=
  dwTorusSchwingerSym k hm hlam σ L.length (fun i => L.get i)

/-- List-indexed symmetric infinite-volume `ℝ²` double-well Schwinger function. -/
def dwR2ListSchwingerSym (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (L : List TestFnR2) : ℝ :=
  dwR2SchwingerSym m hm lam hlam σ hσ L.length (fun i => L.get i)

theorem tendsto_dwTorusListSchwingerSym_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (L : List TestFnR2) :
    Tendsto (fun j => dwTorusListSchwingerSym (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ L)
      atTop (nhds (dwR2ListSchwingerSym m hm lam hlam σ hσ L)) :=
  tendsto_dwTorusSchwingerSym_subseq m hm lam hlam σ hσ L.length (fun i => L.get i)

theorem dwR2ListSchwingerSym_nil (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2ListSchwingerSym m hm lam hlam σ hσ [] = 1 :=
  dwR2SchwingerSym_zero m hm lam hlam σ hσ _

private lemma dwR2SchwingerSym_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2)
    (hf : ∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) :
    dwR2SchwingerSym m hm lam hlam σ hσ n₁ f₁ = dwR2SchwingerSym m hm lam hlam σ hσ n₂ f₂ := by
  subst h; congr 1; funext i; exact hf i

theorem dwR2ListSchwingerSym_map_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (L : List TestFnR2) :
    dwR2ListSchwingerSym m hm lam hlam σ hσ (L.map TestFnR2.reflect1) =
      dwR2ListSchwingerSym m hm lam hlam σ hσ L := by
  unfold dwR2ListSchwingerSym
  rw [dwR2SchwingerSym_cast (List.length_map _) m hm lam hlam σ hσ _
    (fun i => (L.get i).reflect1) (fun i => by simp)]
  exact dwR2SchwingerSym_reflect1 m hm lam hlam σ hσ (fun i => L.get i)

theorem dwR2ListSchwingerSym_map_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ × ℝ) (L : List TestFnR2) :
    dwR2ListSchwingerSym m hm lam hlam σ hσ (L.map (TestFnR2.translate a)) =
      dwR2ListSchwingerSym m hm lam hlam σ hσ L := by
  unfold dwR2ListSchwingerSym
  rw [dwR2SchwingerSym_cast (List.length_map _) m hm lam hlam σ hσ _
    (fun i => (L.get i).translate a) (fun i => by simp)]
  exact dwR2SchwingerSym_translate m hm lam hlam σ hσ a (fun i => L.get i)

theorem dwR2ListSchwingerSym_append_comm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (L₁ L₂ : List TestFnR2) :
    dwR2ListSchwingerSym m hm lam hlam σ hσ (L₁ ++ L₂) =
      dwR2ListSchwingerSym m hm lam hlam σ hσ (L₂ ++ L₁) := by
  unfold dwR2ListSchwingerSym
  have hlen : (L₁ ++ L₂).length = (L₂ ++ L₁).length := by simp [add_comm]
  let e1 : Fin (L₁ ++ L₂).length ≃ Fin L₁.length ⊕ Fin L₂.length :=
    (finCongr List.length_append).trans finSumFinEquiv.symm
  let e2 : Fin (L₂ ++ L₁).length ≃ Fin L₂.length ⊕ Fin L₁.length :=
    (finCongr List.length_append).trans finSumFinEquiv.symm
  let p : Equiv.Perm (Fin (L₂ ++ L₁).length) :=
    (finCongr hlen).symm.trans ((e1.trans (Equiv.sumComm _ _)).trans e2.symm)
  have hget : ∀ i : Fin (L₁ ++ L₂).length, (L₁ ++ L₂).get i = (L₂ ++ L₁).get (p (finCongr hlen i)) := fun i => by
    have hp : p (finCongr hlen i) = e2.symm (Equiv.sumComm _ _ (e1 i)) := by simp [p]
    rw [hp]
    rcases hi : e1 i with a | b
    · have hi' : i = e1.symm (Sum.inl a) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left a.isLt, List.getElem_append_right]
    · have hi' : i = e1.symm (Sum.inr b) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left b.isLt, List.getElem_append_right]
  rw [dwR2SchwingerSym_cast hlen m hm lam hlam σ hσ _ (fun j => (L₂ ++ L₁).get (p j)) hget]
  exact dwR2SchwingerSym_perm m hm lam hlam σ hσ p (fun j => (L₂ ++ L₁).get j)

theorem dwR2ListSchwingerSym_neg_pow (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (L : List TestFnR2) :
    (-1 : ℝ) ^ L.length * dwR2ListSchwingerSym m hm lam hlam σ hσ L =
      dwR2ListSchwingerSym m hm lam hlam σ hσ L :=
  dwR2SchwingerSym_neg_pow m hm lam hlam σ hσ L.length (fun i => L.get i)

/-! ### 2. `ℤ₂` Parity Linear Involution on `PosPolyR2` and OS Bilinear Pairing -/

/-- `ℤ₂` field-flip parity map on `PosPolyR2`: multiplies each degree-`n` monomial by `(-1)^n`. -/
def posPolyParity : PosPolyR2 →ₗ[ℝ] PosPolyR2 where
  toFun P :=
    { support := P.support
      toFun := fun l => (-1 : ℝ) ^ l.length * P l
      mem_support_toFun := fun l => by
        rw [Finsupp.mem_support_iff]
        have hne : (-1 : ℝ) ^ l.length ≠ 0 := pow_ne_zero _ (by norm_num)
        exact ⟨fun h => mul_ne_zero hne h, fun h => (mul_ne_zero_iff.mp h).2⟩ }
  map_add' P Q := by
    ext l
    change (-1 : ℝ) ^ l.length * (P l + Q l) = (-1 : ℝ) ^ l.length * P l + (-1 : ℝ) ^ l.length * Q l
    ring
  map_smul' r P := by
    ext l
    change (-1 : ℝ) ^ l.length * (r * P l) = r * ((-1 : ℝ) ^ l.length * P l)
    ring

@[simp] theorem posPolyParity_apply (P : PosPolyR2) (l : List PosTestFnR2) :
    posPolyParity P l = (-1 : ℝ) ^ l.length * P l := rfl

@[simp] theorem posPolyParity_support (P : PosPolyR2) :
    (posPolyParity P).support = P.support := rfl

theorem posPolyParity_single (l : List PosTestFnR2) (c : ℝ) :
    posPolyParity (Finsupp.single l c) = Finsupp.single l ((-1 : ℝ) ^ l.length * c) := by
  ext l'
  by_cases h : l' = l
  · subst h; simp
  · simp [posPolyParity_apply, Ne.symm h]

theorem posPolyParity_invol (P : PosPolyR2) : posPolyParity (posPolyParity P) = P := by
  ext l
  simp only [posPolyParity_apply, ← mul_assoc, ← mul_pow]
  norm_num

theorem posPolyParity_one : posPolyParity posPolyOne = posPolyOne := by
  rw [posPolyOne, posPolyParity_single]; simp

theorem posPolyParity_single_one (f : PosTestFnR2) :
    posPolyParity (Finsupp.single [f] 1) = -Finsupp.single [f] 1 := by
  rw [posPolyParity_single]; ext l
  by_cases h : l = [f]
  · subst h; simp
  · simp [Ne.symm h]

theorem posPolyParity_comm_spaceShift (a : ℝ) (P : PosPolyR2) :
    posPolyParity (posPolySpaceShift a P) = posPolySpaceShift a (posPolyParity P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single l c =>
    simp only [posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      posPolyParity_single, List.length_map]

theorem posPolyParity_comm_timeShift {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    posPolyParity (posPolyTimeShift t ht P) = posPolyTimeShift t ht (posPolyParity P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single l c =>
    simp only [posPolyTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      posPolyParity_single, List.length_map]

/-- Infinite-volume `ℝ²` OS reflection bilinear pairing for the symmetric double-well `φ⁴₂` limit. -/
def dwR2OSBilinFun (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P Q : PosPolyR2) : ℝ :=
  P.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * dwR2ListSchwingerSym m hm lam hlam σ hσ
      ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)

theorem dwR2OSBilinFun_add_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P₁ P₂ Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (P₁ + P₂) Q =
      dwR2OSBilinFun m hm lam hlam σ hσ P₁ Q + dwR2OSBilinFun m hm lam hlam σ hσ P₂ Q := by
  unfold dwR2OSBilinFun
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun l a b => ?_)
  rw [← Finsupp.sum_add]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem dwR2OSBilinFun_smul_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (r : ℝ) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (r • P) Q = r * dwR2OSBilinFun m hm lam hlam σ hσ P Q := by
  unfold dwR2OSBilinFun
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only; rw [Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun l₂ _ => by dsimp only; simp only [smul_eq_mul]; ring

theorem dwR2OSBilinFun_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ P Q = dwR2OSBilinFun m hm lam hlam σ hσ Q P := by
  unfold dwR2OSBilinFun Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  have hS : dwR2ListSchwingerSym m hm lam hlam σ hσ
        ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dwR2ListSchwingerSym m hm lam hlam σ hσ
        ((l₂.map fun f => f.fn.reflect1) ++ l₁.map PosTestFnR2.fn) := by
    rw [← dwR2ListSchwingerSym_map_reflect1 m hm lam hlam σ hσ
        ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn),
      List.map_append, List.map_map, List.map_map]
    have h1 : (l₁.map (TestFnR2.reflect1 ∘ fun f : PosTestFnR2 => f.fn.reflect1)) =
        l₁.map PosTestFnR2.fn :=
      List.map_congr_left fun f _ => TestFnR2.reflect1_reflect1 f.fn
    have h2 : (l₂.map (TestFnR2.reflect1 ∘ PosTestFnR2.fn)) = l₂.map fun f => f.fn.reflect1 := rfl
    rw [h1, h2, dwR2ListSchwingerSym_append_comm]
  rw [hS]; ring

theorem dwR2OSBilinFun_one (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2OSBilinFun m hm lam hlam σ hσ posPolyOne posPolyOne = 1 := by
  simp [dwR2OSBilinFun, posPolyOne, dwR2ListSchwingerSym_nil]

theorem dwR2OSBilinFun_parity_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (posPolyParity P) Q =
      dwR2OSBilinFun m hm lam hlam σ hσ P (posPolyParity Q) := by
  unfold dwR2OSBilinFun Finsupp.sum
  simp only [posPolyParity_support, posPolyParity_apply]
  refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
  have hneg := dwR2ListSchwingerSym_neg_pow m hm lam hlam σ hσ
    ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)
  rw [List.length_append, List.length_map, List.length_map, pow_add] at hneg
  have hsq : ((-1 : ℝ) ^ l₁.length) * ((-1 : ℝ) ^ l₁.length) = 1 := by rw [← mul_pow]; norm_num
  calc ((-1 : ℝ) ^ l₁.length * P l₁) * Q l₂ *
          dwR2ListSchwingerSym m hm lam hlam σ hσ
            ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)
      = ((-1 : ℝ) ^ l₁.length * P l₁) * Q l₂ *
          (((-1 : ℝ) ^ l₁.length * (-1 : ℝ) ^ l₂.length) *
            dwR2ListSchwingerSym m hm lam hlam σ hσ
              ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)) := by rw [hneg]
    _ = (((-1 : ℝ) ^ l₁.length * (-1 : ℝ) ^ l₁.length) * P l₁ * ((-1 : ℝ) ^ l₂.length * Q l₂)) *
          dwR2ListSchwingerSym m hm lam hlam σ hσ
            ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := by ring
    _ = P l₁ * ((-1 : ℝ) ^ l₂.length * Q l₂) *
          dwR2ListSchwingerSym m hm lam hlam σ hσ
            ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := by rw [hsq, one_mul]

theorem dwR2OSBilinFun_parity_both (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (posPolyParity P) (posPolyParity Q) =
      dwR2OSBilinFun m hm lam hlam σ hσ P Q := by
  rw [dwR2OSBilinFun_parity_symm, posPolyParity_invol]

theorem dwR2OSBilinFun_spaceShift (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (posPolySpaceShift a P) (posPolySpaceShift a Q) =
      dwR2OSBilinFun m hm lam hlam σ hσ P Q := by
  unfold dwR2OSBilinFun posPolySpaceShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  have heq : ((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++
      (l₂.map (PosTestFnR2.translateSpace a)).map PosTestFnR2.fn =
      (((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).map (TestFnR2.translate (0, a))) := by
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun f _ => by ext x; simp [PosTestFnR2.translateSpace]
  rw [heq, dwR2ListSchwingerSym_map_translate]

theorem dwR2OSBilinFun_timeShift_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t) (P Q : PosPolyR2) :
    dwR2OSBilinFun m hm lam hlam σ hσ (posPolyTimeShift t ht P) Q =
      dwR2OSBilinFun m hm lam hlam σ hσ P (posPolyTimeShift t ht Q) := by
  unfold dwR2OSBilinFun posPolyTimeShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  rw [← dwR2ListSchwingerSym_map_translate m hm lam hlam σ hσ (t, 0)
    (((l₁.map (PosTestFnR2.translateTime t ht)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)]
  congr 1
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => by
    ext x; simp only [Function.comp_apply, TestFnR2.translate_toFun, TestFnR2.reflect1_toFun,
      PosTestFnR2.translateTime]; congr 1; ext <;> dsimp <;> ring

end

end SymmetryPhysics.QFT2D.Phi42D
