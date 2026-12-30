/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarCov

/-!
# 4D Free Massive Euclidean Scalar: All-`n` OS Reflection Positivity `(E2)` and `OSSchwingerSystem4D`

Proves all-`n` unordered Osterwalder–Schrader reflection positivity `(E2)` for the 4D free massive
Euclidean scalar Wick distributions `freeEuclidSchwingerDist hm` (`m > 0`) via the coupled
Gaussian representation `Z_± = M_B x + M_D y_±` and `gaussian_wick_complex`, and assembles the
complete `OSSchwingerSystem4D` witness `freeEuclidScalarSystem hm`:

- `(E0)` Vacuum normalization (`freeEuclidSchwingerDist_zero`);
- `(E0')` Exact OS 1975 linear growth with a single fixed per-factor seminorm order `s`
  (`freeEuclidSchwingerDist_linear_growth`);
- `(E1)` 4D Euclidean `ISO(4)` invariance (`freeEuclidSchwingerDist_trans_inv`, `_so4_inv`);
- `(E2)` All-`n` unordered OS reflection positivity (`freeEuclidSchwingerDist_reflection_positive`);
- `(E3)` Full `Equiv.Perm (Fin n)` permutation symmetry (`freeEuclidSchwingerDist_perm_inv`);
- Explicit non-zero 2-point witness (`freeEuclidScalarSystem_nontrivial`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory ProbabilityTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

private def rpVPlus {M : ℕ} (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (k : Fin M) (r : Fin (3 * (2 * M))) : ℂ :=
  if h1 : r.1 < 2 * M then
    (MB ⟨k.1, by omega⟩ ⟨r.1, h1⟩ : ℂ) + I * (MB ⟨M + k.1, by omega⟩ ⟨r.1, h1⟩ : ℂ)
  else if h2 : r.1 < 2 * (2 * M) then
    (MD ⟨k.1, by omega⟩ ⟨r.1 - 2 * M, by omega⟩ : ℂ) +
      I * (MD ⟨M + k.1, by omega⟩ ⟨r.1 - 2 * M, by omega⟩ : ℂ)
  else 0

private def rpVMinus {M : ℕ} (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (k : Fin M) (r : Fin (3 * (2 * M))) : ℂ :=
  if h1 : r.1 < 2 * M then
    (MB ⟨k.1, by omega⟩ ⟨r.1, h1⟩ : ℂ) - I * (MB ⟨M + k.1, by omega⟩ ⟨r.1, h1⟩ : ℂ)
  else if h2 : r.1 < 2 * (2 * M) then 0
  else
    (MD ⟨k.1, by omega⟩ ⟨r.1 - 2 * (2 * M), by omega⟩ : ℂ) -
      I * (MD ⟨M + k.1, by omega⟩ ⟨r.1 - 2 * (2 * M), by omega⟩ : ℂ)

private def rpLinForm {M : ℕ} (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (k : Fin M) (x y : Fin (2 * M) → ℝ) : ℂ :=
  (∑ a : Fin (2 * M), ((MB ⟨k.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k.1, by omega⟩ a : ℂ)) * (x a : ℂ)) +
  (∑ a : Fin (2 * M), ((MD ⟨k.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k.1, by omega⟩ a : ℂ)) * (y a : ℂ))

private lemma rpVPlus_dot {m : ℝ} (hm : 0 < m) {M : ℕ} (fIdx : Fin M → PosTestFn4D)
    (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (hMD_re_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a +
        MD ⟨k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1)
    (hMD_re_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a +
        MD ⟨k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1)
    (hMD_im_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a +
        MD ⟨M + k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1)
    (hMD_im_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a +
        MD ⟨M + k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1)
    (k₁ k₂ : Fin M) :
    (∑ r : Fin (3 * (2 * M)), rpVPlus MB MD k₁ r * rpVPlus MB MD k₂ r) =
      euclidProp2 hm (fIdx k₁).1 (fIdx k₂).1 := by
  rw [sum_fin3L]
  let L := 2 * M
  have hs1 : ∑ a : Fin L, rpVPlus MB MD k₁ ⟨a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨a.1, by omega⟩ =
      ∑ a : Fin L, ((MB ⟨k₁.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ => by simp [rpVPlus, L, a.isLt]
  have hs2 : ∑ a : Fin L, rpVPlus MB MD k₁ ⟨L + a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨L + a.1, by omega⟩ =
      ∑ a : Fin L, ((MD ⟨k₁.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MD ⟨k₂.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ => by
      have h2 : L + a.1 < 2 * L := by omega
      simp [rpVPlus, L, dif_pos h2]
  have hs3 : ∑ a : Fin L, rpVPlus MB MD k₁ ⟨2 * L + a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨2 * L + a.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have h1 : ¬ 2 * L + a.1 < L := by omega
      simp [rpVPlus, L, dif_neg h1]
  rw [hs1, hs2, hs3, add_zero, ← Finset.sum_add_distrib]
  have hexp (a : Fin L) :
      ((MB ⟨k₁.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) +
      ((MD ⟨k₁.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MD ⟨k₂.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) =
      (((MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a + MD ⟨k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a : ℝ) : ℂ) -
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a + MD ⟨M + k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ)) +
      I * (((MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a + MD ⟨k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ) +
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a + MD ⟨M + k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a : ℝ) : ℂ)) := by
    push_cast; linear_combination
      ((MB ⟨M + k₁.1, by omega⟩ a : ℂ) * (MB ⟨M + k₂.1, by omega⟩ a : ℂ) +
        (MD ⟨M + k₁.1, by omega⟩ a : ℂ) * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) * Complex.I_sq
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    hMD_re_re, hMD_im_im, hMD_re_im, hMD_im_re]
  conv_rhs => rw [← reTestFn_add_I_imTestFn (fIdx k₁).1, ← reTestFn_add_I_imTestFn (fIdx k₂).1]
  rw [euclidProp2_add_left, euclidProp2_add_right, euclidProp2_add_right,
    euclidProp2_smul_left, euclidProp2_smul_right, euclidProp2_smul_left, euclidProp2_smul_right]
  change _ = euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1 +
    I * euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1 +
    (I * euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1 +
     I * (I * euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1))
  linear_combination -euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1 * Complex.I_sq

private lemma rpVMinus_dot {m : ℝ} (hm : 0 < m) {M : ℕ} (fIdx : Fin M → PosTestFn4D)
    (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (hMD_re_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a +
        MD ⟨k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1)
    (hMD_re_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a +
        MD ⟨k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1)
    (hMD_im_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a +
        MD ⟨M + k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1)
    (hMD_im_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), (MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a +
        MD ⟨M + k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a) : ℝ) : ℂ) =
      euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1)
    (k₁ k₂ : Fin M) :
    (∑ r : Fin (3 * (2 * M)), rpVMinus MB MD k₁ r * rpVMinus MB MD k₂ r) =
      euclidProp2 hm (thetaTestFn (fIdx k₁).1) (thetaTestFn (fIdx k₂).1) := by
  rw [sum_fin3L]
  let L := 2 * M
  have hs1 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨a.1, by omega⟩ * rpVMinus MB MD k₂ ⟨a.1, by omega⟩ =
      ∑ a : Fin L, ((MB ⟨k₁.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ => by simp [rpVMinus, L, a.isLt]
  have hs2 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨L + a.1, by omega⟩ * rpVMinus MB MD k₂ ⟨L + a.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have h2 : L + a.1 < 2 * L := by omega
      simp [rpVMinus, L, dif_pos h2]
  have hs3 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨2 * L + a.1, by omega⟩ * rpVMinus MB MD k₂ ⟨2 * L + a.1, by omega⟩ =
      ∑ a : Fin L, ((MD ⟨k₁.1, by omega⟩ a : ℂ) - I * (MD ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MD ⟨k₂.1, by omega⟩ a : ℂ) - I * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ => by
      have h1 : ¬ 2 * L + a.1 < L := by omega
      simp [rpVMinus, L, dif_neg h1]
  rw [hs1, hs2, hs3, add_zero, ← Finset.sum_add_distrib]
  have hexp (a : Fin L) :
      ((MB ⟨k₁.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) +
      ((MD ⟨k₁.1, by omega⟩ a : ℂ) - I * (MD ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MD ⟨k₂.1, by omega⟩ a : ℂ) - I * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) =
      (((MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a + MD ⟨k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a : ℝ) : ℂ) -
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a + MD ⟨M + k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ)) -
      I * (((MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a + MD ⟨k₁.1, by omega⟩ a * MD ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ) +
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a + MD ⟨M + k₁.1, by omega⟩ a * MD ⟨k₂.1, by omega⟩ a : ℝ) : ℂ)) := by
    push_cast; linear_combination
      ((MB ⟨M + k₁.1, by omega⟩ a : ℂ) * (MB ⟨M + k₂.1, by omega⟩ a : ℂ) +
        (MD ⟨M + k₁.1, by omega⟩ a : ℂ) * (MD ⟨M + k₂.1, by omega⟩ a : ℂ)) * Complex.I_sq
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    hMD_re_re, hMD_im_im, hMD_re_im, hMD_im_re]
  rw [thetaTestFn_decomp (fIdx k₁).1, thetaTestFn_decomp (fIdx k₂).1,
    euclidProp2_sub_left, euclidProp2_sub_right, euclidProp2_sub_right,
    euclidProp2_smul_left, euclidProp2_smul_right, euclidProp2_smul_left, euclidProp2_smul_right,
    euclidProp2_timeReflect_both, euclidProp2_timeReflect_both,
    euclidProp2_timeReflect_both, euclidProp2_timeReflect_both]
  change _ = euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1 -
    I * euclidProp2 hm (rePosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1 -
    (I * euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (rePosTestFn (fIdx k₂)).1 -
     I * (I * euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1))
  linear_combination -euclidProp2 hm (imPosTestFn (fIdx k₁)).1 (imPosTestFn (fIdx k₂)).1 * Complex.I_sq

private lemma rpVMinus_VPlus_dot {m : ℝ} (hm : 0 < m) {M : ℕ} (fIdx : Fin M → PosTestFn4D)
    (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (hMB_re_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a : ℝ) : ℂ) =
      euclidProp2 hm (timeReflectTestFn (rePosTestFn (fIdx k₁)).1) (rePosTestFn (fIdx k₂)).1)
    (hMB_re_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ) =
      euclidProp2 hm (timeReflectTestFn (rePosTestFn (fIdx k₁)).1) (imPosTestFn (fIdx k₂)).1)
    (hMB_im_re : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a : ℝ) : ℂ) =
      euclidProp2 hm (timeReflectTestFn (imPosTestFn (fIdx k₁)).1) (rePosTestFn (fIdx k₂)).1)
    (hMB_im_im : ∀ k₁ k₂ : Fin M,
      ((∑ a : Fin (2 * M), MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ) =
      euclidProp2 hm (timeReflectTestFn (imPosTestFn (fIdx k₁)).1) (imPosTestFn (fIdx k₂)).1)
    (k₁ k₂ : Fin M) :
    (∑ r : Fin (3 * (2 * M)), rpVMinus MB MD k₁ r * rpVPlus MB MD k₂ r) =
      euclidProp2 hm (thetaTestFn (fIdx k₁).1) (fIdx k₂).1 := by
  rw [sum_fin3L]
  let L := 2 * M
  have hs1 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨a.1, by omega⟩ =
      ∑ a : Fin L, ((MB ⟨k₁.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) :=
    Finset.sum_congr rfl fun a _ => by simp [rpVMinus, rpVPlus, L, a.isLt]
  have hs2 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨L + a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨L + a.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have h2 : L + a.1 < 2 * L := by omega
      simp [rpVMinus, L, dif_pos h2]
  have hs3 : ∑ a : Fin L, rpVMinus MB MD k₁ ⟨2 * L + a.1, by omega⟩ * rpVPlus MB MD k₂ ⟨2 * L + a.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have h1 : ¬ 2 * L + a.1 < L := by omega
      simp [rpVPlus, L, dif_neg h1]
  rw [hs1, hs2, hs3, add_zero, add_zero]
  have hexp (a : Fin L) :
      ((MB ⟨k₁.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k₁.1, by omega⟩ a : ℂ)) *
        ((MB ⟨k₂.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) =
      (((MB ⟨k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a : ℝ) : ℂ) +
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ)) +
      I * (((MB ⟨k₁.1, by omega⟩ a * MB ⟨M + k₂.1, by omega⟩ a : ℝ) : ℂ) -
       ((MB ⟨M + k₁.1, by omega⟩ a * MB ⟨k₂.1, by omega⟩ a : ℝ) : ℂ)) := by
    push_cast; linear_combination -((MB ⟨M + k₁.1, by omega⟩ a : ℂ) * (MB ⟨M + k₂.1, by omega⟩ a : ℂ)) * Complex.I_sq
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    hMB_re_re, hMB_im_im, hMB_re_im, hMB_im_re]
  rw [thetaTestFn_decomp (fIdx k₁).1]
  conv_rhs => rw [← reTestFn_add_I_imTestFn (fIdx k₂).1]
  rw [euclidProp2_sub_left, euclidProp2_add_right, euclidProp2_add_right,
    euclidProp2_smul_left, euclidProp2_smul_right, euclidProp2_smul_left, euclidProp2_smul_right]
  change _ = euclidProp2 hm (timeReflectTestFn (rePosTestFn (fIdx k₁)).1) (rePosTestFn (fIdx k₂)).1 +
    I * euclidProp2 hm (timeReflectTestFn (rePosTestFn (fIdx k₁)).1) (imPosTestFn (fIdx k₂)).1 -
    (I * euclidProp2 hm (timeReflectTestFn (imPosTestFn (fIdx k₁)).1) (rePosTestFn (fIdx k₂)).1 +
     I * (I * euclidProp2 hm (timeReflectTestFn (imPosTestFn (fIdx k₁)).1) (imPosTestFn (fIdx k₂)).1))
  linear_combination euclidProp2 hm (timeReflectTestFn (imPosTestFn (fIdx k₁)).1) (imPosTestFn (fIdx k₂)).1 * Complex.I_sq

private lemma rp_pair_eval {m : ℝ} (hm : 0 < m) {M : ℕ}
    (fIdx : Fin M → PosTestFn4D) (MB MD : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (hdot_pp : ∀ k₁ k₂, ∑ r, rpVPlus MB MD k₁ r * rpVPlus MB MD k₂ r = euclidProp2 hm (fIdx k₁).1 (fIdx k₂).1)
    (hdot_mm : ∀ k₁ k₂, ∑ r, rpVMinus MB MD k₁ r * rpVMinus MB MD k₂ r =
      euclidProp2 hm (thetaTestFn (fIdx k₁).1) (thetaTestFn (fIdx k₂).1))
    (hdot_mp : ∀ k₁ k₂, ∑ r, rpVMinus MB MD k₁ r * rpVPlus MB MD k₂ r =
      euclidProp2 hm (thetaTestFn (fIdx k₁).1) (fIdx k₂).1)
    (w₁ w₂ : OSWord) (idx₁ : Fin w₁.length → Fin M) (idx₂ : Fin w₂.length → Fin M)
    (hw₁ : ∀ r : Fin w₁.length, fIdx (idx₁ r) = w₁[r.1])
    (hw₂ : ∀ r : Fin w₂.length, fIdx (idx₂ r) = w₂[r.1]) :
    let L := 2 * M
    let P₁ (x y : Fin L → ℝ) : ℂ := ∏ r : Fin w₁.length, rpLinForm MB MD (idx₁ r) x y
    let P₂ (x y : Fin L → ℝ) : ℂ := ∏ r : Fin w₂.length, rpLinForm MB MD (idx₂ r) x y
    let G₁ (x : Fin L → ℝ) : ℂ := ∫ y : Fin L → ℝ, P₁ x y ∂(stdGaussMeasure L)
    let G₂ (x : Fin L → ℝ) : ℂ := ∫ y : Fin L → ℝ, P₂ x y ∂(stdGaussMeasure L)
    evalSchwingerList (freeEuclidSchwingerDist hm) (osWordReflect w₁ ++ w₂.map Subtype.val) =
      ∫ x : Fin L → ℝ, star (G₁ x) * G₂ x ∂(stdGaussMeasure L) ∧
    Integrable (fun x : Fin L → ℝ => star (G₁ x) * G₂ x) (stdGaussMeasure L) := by
  intro L P₁ P₂ G₁ G₂
  let n₁ := w₁.length
  let n₂ := w₂.length
  let lst : List TestFn4D := osWordReflect w₁ ++ w₂.map Subtype.val
  have hlen : lst.length = n₁ + n₂ := by simp [lst, osWordReflect, n₁, n₂]
  let fvec : Fin (n₁ + n₂) → TestFn4D := fun r =>
    if hr : r.1 < n₁ then thetaTestFn (fIdx (idx₁ ⟨n₁ - 1 - r.1, by omega⟩)).1
    else (fIdx (idx₂ ⟨r.1 - n₁, by omega⟩)).1
  let vvec : Fin (n₁ + n₂) → Fin (3 * L) → ℂ := fun r =>
    if hr : r.1 < n₁ then rpVMinus MB MD (idx₁ ⟨n₁ - 1 - r.1, by omega⟩)
    else rpVPlus MB MD (idx₂ ⟨r.1 - n₁, by omega⟩)
  have hpt_split (z : Fin (3 * L) → ℝ) :
      (∏ r : Fin (n₁ + n₂), ∑ α : Fin (3 * L), vvec r α * (z α : ℂ)) =
        star (P₁ (split3LEquiv L z).1 (split3LEquiv L z).2.2) *
          P₂ (split3LEquiv L z).1 (split3LEquiv L z).2.1 := by
    rw [Fin.prod_univ_add]
    change (∏ r : Fin n₁, _) * (∏ r : Fin n₂, _) =
      star (P₁ (split3LTo L z).1 (split3LTo L z).2.2) * P₂ (split3LTo L z).1 (split3LTo L z).2.1
    dsimp only [split3LTo]
    have hL_fac : (∏ r : Fin n₁, ∑ α : Fin (3 * L), vvec (Fin.castAdd n₂ r) α * (z α : ℂ)) =
        star (P₁ (fun a => z ⟨a.1, by omega⟩) (fun a => z ⟨2 * L + a.1, by omega⟩)) := by
      dsimp only [P₁]; rw [star_prod, ← Equiv.prod_comp (Fin.revPerm (n := n₁))]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [vvec]
      have hrlt : (Fin.castAdd n₂ (Fin.revPerm r)).1 < n₁ := (Fin.revPerm r).isLt
      rw [dif_pos hrlt, sum_fin3L]
      have hrev_idx : (⟨n₁ - 1 - (Fin.castAdd n₂ (Fin.revPerm r)).1, by omega⟩ : Fin n₁) = r := by
        apply Fin.ext; simp [Fin.revPerm, Fin.rev]; omega
      rw [hrev_idx]
      set k := idx₁ r
      have h1 : ∑ a : Fin L, rpVMinus MB MD k ⟨a.1, by omega⟩ * (z ⟨a.1, by omega⟩ : ℂ) =
          ∑ a : Fin L, ((MB ⟨k.1, by omega⟩ a : ℂ) - I * (MB ⟨M + k.1, by omega⟩ a : ℂ)) *
            (z ⟨a.1, by omega⟩ : ℂ) := Finset.sum_congr rfl fun a _ => by simp [rpVMinus, L, a.isLt]
      have h2 : ∑ a : Fin L, rpVMinus MB MD k ⟨L + a.1, by omega⟩ * (z ⟨L + a.1, by omega⟩ : ℂ) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have ha2 : L + a.1 < 2 * L := by omega
          simp [rpVMinus, L, dif_pos ha2]
      have h3 : ∑ a : Fin L, rpVMinus MB MD k ⟨2 * L + a.1, by omega⟩ * (z ⟨2 * L + a.1, by omega⟩ : ℂ) =
          ∑ a : Fin L, ((MD ⟨k.1, by omega⟩ a : ℂ) - I * (MD ⟨M + k.1, by omega⟩ a : ℂ)) *
            (z ⟨2 * L + a.1, by omega⟩ : ℂ) := Finset.sum_congr rfl fun a _ => by
        have ha1 : ¬ 2 * L + a.1 < L := by omega
        simp [rpVMinus, L, dif_neg ha1]
      rw [h1, h2, h3, add_zero]
      change _ = (starRingEnd ℂ) (rpLinForm MB MD k _ _)
      unfold rpLinForm; rw [map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;>
        rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I, neg_mul, ← sub_eq_add_neg]
    have hR_fac : (∏ r : Fin n₂, ∑ α : Fin (3 * L), vvec (Fin.natAdd n₁ r) α * (z α : ℂ)) =
        P₂ (fun a => z ⟨a.1, by omega⟩) (fun a => z ⟨L + a.1, by omega⟩) := by
      dsimp only [P₂]; refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [vvec]; rw [dif_neg (by simp : ¬ (Fin.natAdd n₁ r).1 < n₁), sum_fin3L]
      have hidx : (⟨(Fin.natAdd n₁ r).1 - n₁, by simp⟩ : Fin n₂) = r := by apply Fin.ext; simp
      rw [hidx]
      set k := idx₂ r
      have h1 : ∑ a : Fin L, rpVPlus MB MD k ⟨a.1, by omega⟩ * (z ⟨a.1, by omega⟩ : ℂ) =
          ∑ a : Fin L, ((MB ⟨k.1, by omega⟩ a : ℂ) + I * (MB ⟨M + k.1, by omega⟩ a : ℂ)) *
            (z ⟨a.1, by omega⟩ : ℂ) := Finset.sum_congr rfl fun a _ => by simp [rpVPlus, L, a.isLt]
      have h2 : ∑ a : Fin L, rpVPlus MB MD k ⟨L + a.1, by omega⟩ * (z ⟨L + a.1, by omega⟩ : ℂ) =
          ∑ a : Fin L, ((MD ⟨k.1, by omega⟩ a : ℂ) + I * (MD ⟨M + k.1, by omega⟩ a : ℂ)) *
            (z ⟨L + a.1, by omega⟩ : ℂ) := Finset.sum_congr rfl fun a _ => by
        have ha2 : L + a.1 < 2 * L := by omega
        simp [rpVPlus, L, dif_pos ha2]
      have h3 : ∑ a : Fin L, rpVPlus MB MD k ⟨2 * L + a.1, by omega⟩ * (z ⟨2 * L + a.1, by omega⟩ : ℂ) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have ha1 : ¬ 2 * L + a.1 < L := by omega
          simp [rpVPlus, L, dif_neg ha1]
      rw [h1, h2, h3, add_zero]; rfl
    rw [hL_fac, hR_fac]
  have hint_xyz : Integrable
      (fun xyz : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) =>
        star (P₁ xyz.1 xyz.2.2) * P₂ xyz.1 xyz.2.1)
      ((stdGaussMeasure L).prod ((stdGaussMeasure L).prod (stdGaussMeasure L))) := by
    rw [← (measurePreserving_split3L L).integrable_comp_emb (split3LEquiv L).measurableEmbedding]
    have hcongr : (fun z : Fin (3 * L) → ℝ =>
        star (P₁ (split3LEquiv L z).1 (split3LEquiv L z).2.2) *
          P₂ (split3LEquiv L z).1 (split3LEquiv L z).2.1) =
        fun z : Fin (3 * L) → ℝ => ∏ r : Fin (n₁ + n₂), ∑ α : Fin (3 * L), vvec r α * (z α : ℂ) :=
      funext fun z => (hpt_split z).symm
    change Integrable (fun z => star (P₁ (split3LEquiv L z).1 (split3LEquiv L z).2.2) *
      P₂ (split3LEquiv L z).1 (split3LEquiv L z).2.1) (stdGaussMeasure (3 * L))
    rw [hcongr]
    have hexp (z : Fin (3 * L) → ℝ) :
        (∏ r : Fin (n₁ + n₂), ∑ α : Fin (3 * L), vvec r α * (z α : ℂ)) =
          ∑ α : Fin (n₁ + n₂) → Fin (3 * L),
            (∏ r : Fin (n₁ + n₂), vvec r (α r)) * (∏ r : Fin (n₁ + n₂), (z (α r) : ℂ)) := by
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
    simp_rw [hexp]
    exact integrable_finsetSum _ fun α _ => (integrable_gaussian_monomial_complex α).const_mul _
  have hinner_eq (x : Fin L → ℝ) :
      (∫ y : (Fin L → ℝ) × (Fin L → ℝ), star (P₁ x y.2) * P₂ x y.1
        ∂((stdGaussMeasure L).prod (stdGaussMeasure L))) = star (G₁ x) * G₂ x := by
    have hcomm (y : (Fin L → ℝ) × (Fin L → ℝ)) : star (P₁ x y.2) * P₂ x y.1 = P₂ x y.1 * star (P₁ x y.2) :=
      mul_comm _ _
    simp_rw [hcomm]
    rw [MeasureTheory.integral_prod_mul (f := fun y₁ => P₂ x y₁) (g := fun y₂ => star (P₁ x y₂)), mul_comm]
    congr 1
    change ∫ y₂ : Fin L → ℝ, (starRingEnd ℂ) (P₁ x y₂) ∂(stdGaussMeasure L) = (starRingEnd ℂ) (G₁ x)
    exact integral_conj
  refine ⟨?_, hint_xyz.integral_prod_left.congr (ae_of_all _ hinner_eq)⟩
  have heval : evalSchwingerList (freeEuclidSchwingerDist hm) lst =
      freeEuclidSchwingerDist hm (n₁ + n₂) (prodSchwartz fvec) := by
    unfold evalSchwingerList
    refine evalSchwingerList_eq_of_len_eq (freeEuclidSchwingerDist hm) hlen _ fvec fun r => ?_
    dsimp only [lst, fvec]
    by_cases hr : r.1 < n₁
    · have hr' : r.1 < (osWordReflect w₁).length := by simp [osWordReflect]; exact hr
      rw [List.getElem_append_left hr']
      have hcast : (Fin.cast hlen r).1 = r.1 := rfl
      rw [dif_pos (by rwa [hcast])]
      simp only [osWordReflect, List.getElem_map, List.getElem_reverse]
      exact congr_arg (fun f : PosTestFn4D => thetaTestFn f.1)
        (hw₁ ⟨n₁ - 1 - r.1, by omega⟩).symm
    · have hge : (osWordReflect w₁).length ≤ r.1 := by simp [osWordReflect]; omega
      rw [List.getElem_append_right hge]
      have hcast : (Fin.cast hlen r).1 = r.1 := rfl
      rw [dif_neg (by rwa [hcast])]
      simp only [List.getElem_map]
      have hidx1 : r.1 - (osWordReflect w₁).length = r.1 - n₁ := by simp [osWordReflect, n₁]
      simp only [hidx1]
      exact congr_arg Subtype.val (hw₂ ⟨r.1 - n₁, by omega⟩).symm
  rw [heval, freeEuclidSchwingerDist_prodSchwartz]
  have hdot_all (r s : Fin (n₁ + n₂)) :
      euclidProp2 hm (fvec r) (fvec s) = ∑ α : Fin (3 * L), vvec r α * vvec s α := by
    dsimp only [fvec, vvec]; split_ifs
    · exact (hdot_mm _ _).symm
    · exact (hdot_mp _ _).symm
    · rw [euclidProp2_symm hm, ← hdot_mp]; exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    · exact (hdot_pp _ _).symm
  simp_rw [hdot_all]
  rw [← gaussian_wick_complex (3 * L) (n₁ + n₂) vvec]
  have hsp := (measurePreserving_split3L L).integral_comp'
    (g := fun xyz : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) =>
      star (P₁ xyz.1 xyz.2.2) * P₂ xyz.1 xyz.2.1)
  have hEq : ∫ z : Fin (3 * L) → ℝ, (∏ r : Fin (n₁ + n₂), ∑ α : Fin (3 * L), vvec r α * (z α : ℂ))
      ∂(stdGaussMeasure (3 * L)) =
      ∫ xyz : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)),
        star (P₁ xyz.1 xyz.2.2) * P₂ xyz.1 xyz.2.1
        ∂((stdGaussMeasure L).prod ((stdGaussMeasure L).prod (stdGaussMeasure L))) := by
    rw [← hsp]; exact integral_congr_ae (ae_of_all _ hpt_split)
  rw [hEq, MeasureTheory.integral_prod _ hint_xyz]
  exact integral_congr_ae (ae_of_all _ hinner_eq)

/-- **All-`n` Unordered OS Reflection Positivity `(E2)` for the 4D Free Massive Scalar:**
For all finite linear combinations of positive-time Borchers words `w : Fin N → OSWord`, the OS
sesquilinear form is real and non-negative (`Q.im = 0 ∧ 0 ≤ Q.re`). -/
theorem freeEuclidSchwingerDist_reflection_positive {m : ℝ} (hm : 0 < m)
    (N : ℕ) (w : Fin N → OSWord) (c : Fin N → ℂ) :
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j *
        evalSchwingerList (freeEuclidSchwingerDist hm) (osWordReflect (w i) ++ (w j).map Subtype.val)
    Q.im = 0 ∧ 0 ≤ Q.re := by
  let Idx := Σ i : Fin N, Fin (w i).length
  let M : ℕ := Fintype.card Idx
  let eIdx : Idx ≃ Fin M := Fintype.equivFin Idx
  let getIdx : Idx → PosTestFn4D := fun p => (w p.1)[p.2.1]
  let fIdx : Fin M → PosTestFn4D := fun k => getIdx (eIdx.symm k)
  let h : Fin (2 * M) → PosTestFn4D := fun a =>
    if ha : a.1 < M then rePosTestFn (fIdx ⟨a.1, ha⟩)
    else imPosTestFn (fIdx ⟨a.1 - M, by omega⟩)
  have hreal (a : Fin (2 * M)) : conjTestFn (h a).1 = (h a).1 := by
    dsimp only [h]; split_ifs
    · exact conjTestFn_reTestFn _
    · exact conjTestFn_imTestFn _
  obtain ⟨MB, MD, hMB_eq, hMD_eq⟩ := freeEuclid_cov_factorization hm h hreal
  have hf_re (k : Fin M) : h ⟨k.1, by omega⟩ = rePosTestFn (fIdx k) := by
    dsimp only [h]; rw [dif_pos k.isLt]
  have hf_im (k : Fin M) : h ⟨M + k.1, by omega⟩ = imPosTestFn (fIdx k) := by
    dsimp only [h]
    have hnot : ¬ M + k.1 < M := by omega
    rw [dif_neg hnot]
    exact congr_arg (fun j => imPosTestFn (fIdx j)) (Fin.ext (by dsimp only; omega))
  have hdot_pp := rpVPlus_dot hm fIdx MB MD
    (fun k₁ k₂ => by rw [hMD_eq, hf_re, hf_re])
    (fun k₁ k₂ => by rw [hMD_eq, hf_re, hf_im])
    (fun k₁ k₂ => by rw [hMD_eq, hf_im, hf_re])
    (fun k₁ k₂ => by rw [hMD_eq, hf_im, hf_im])
  have hdot_mm := rpVMinus_dot hm fIdx MB MD
    (fun k₁ k₂ => by rw [hMD_eq, hf_re, hf_re])
    (fun k₁ k₂ => by rw [hMD_eq, hf_re, hf_im])
    (fun k₁ k₂ => by rw [hMD_eq, hf_im, hf_re])
    (fun k₁ k₂ => by rw [hMD_eq, hf_im, hf_im])
  have hdot_mp := rpVMinus_VPlus_dot hm fIdx MB MD
    (fun k₁ k₂ => by rw [hMB_eq, hf_re, hf_re])
    (fun k₁ k₂ => by rw [hMB_eq, hf_re, hf_im])
    (fun k₁ k₂ => by rw [hMB_eq, hf_im, hf_re])
    (fun k₁ k₂ => by rw [hMB_eq, hf_im, hf_im])
  let G (i : Fin N) (x : Fin (2 * M) → ℝ) : ℂ :=
    ∫ y : Fin (2 * M) → ℝ, (∏ r : Fin (w i).length, rpLinForm MB MD (eIdx ⟨i, r⟩) x y)
      ∂(stdGaussMeasure (2 * M))
  have hpair_eval (i j : Fin N) :
      evalSchwingerList (freeEuclidSchwingerDist hm) (osWordReflect (w i) ++ (w j).map Subtype.val) =
        ∫ x : Fin (2 * M) → ℝ, star (G i x) * G j x ∂(stdGaussMeasure (2 * M)) ∧
      Integrable (fun x : Fin (2 * M) → ℝ => star (G i x) * G j x) (stdGaussMeasure (2 * M)) :=
    rp_pair_eval hm fIdx MB MD hdot_pp hdot_mm hdot_mp (w i) (w j)
      (fun r => eIdx ⟨i, r⟩) (fun r => eIdx ⟨j, r⟩)
      (fun r => congr_arg getIdx (eIdx.symm_apply_apply ⟨i, r⟩))
      (fun r => congr_arg getIdx (eIdx.symm_apply_apply ⟨j, r⟩))
  have hQ_eq : (∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j *
        evalSchwingerList (freeEuclidSchwingerDist hm) (osWordReflect (w i) ++ (w j).map Subtype.val)) =
      ((∫ x : Fin (2 * M) → ℝ, ‖∑ i : Fin N, c i * G i x‖ ^ 2 ∂(stdGaussMeasure (2 * M)) : ℝ) : ℂ) := by
    have hstep1 : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j *
          evalSchwingerList (freeEuclidSchwingerDist hm) (osWordReflect (w i) ++ (w j).map Subtype.val)) =
        ∫ x : Fin (2 * M) → ℝ, (∑ i : Fin N, ∑ j : Fin N,
          star (c i) * c j * (star (G i x) * G j x)) ∂(stdGaussMeasure (2 * M)) := by
      simp_rw [fun i j => (hpair_eval i j).1, ← integral_const_mul]
      have hinner (i : Fin N) :
          (∑ j : Fin N, ∫ x : Fin (2 * M) → ℝ,
            star (c i) * c j * (star (G i x) * G j x) ∂(stdGaussMeasure (2 * M))) =
          ∫ x : Fin (2 * M) → ℝ, (∑ j : Fin N,
            star (c i) * c j * (star (G i x) * G j x)) ∂(stdGaussMeasure (2 * M)) :=
        (integral_finsetSum _ fun j _ => (hpair_eval i j).2.const_mul _).symm
      simp_rw [hinner]
      exact (integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hpair_eval i j).2.const_mul _).symm
    have hpt_sq (x : Fin (2 * M) → ℝ) :
        (∑ i : Fin N, ∑ j : Fin N, star (c i) * c j * (star (G i x) * G j x)) =
          ((‖∑ i : Fin N, c i * G i x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (∑ i : Fin N, c i * G i x) * (∑ j : Fin N, c j * G j x) =
          ∑ i : Fin N, ∑ j : Fin N, star (c i) * c j * (star (G i x) * G j x) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul']; ring
      rw [← h1, mul_comm]
      exact_mod_cast (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] :
          (∑ i : Fin N, c i * G i x) * (starRingEnd ℂ) (∑ i : Fin N, c i * G i x) =
            ((‖∑ i : Fin N, c i * G i x‖ ^ 2 : ℝ) : ℂ))
    rw [hstep1]; simp_rw [hpt_sq]; exact integral_ofReal
  dsimp only
  rw [hQ_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

/-- **Complete 4D Free Massive Euclidean Scalar Osterwalder–Schrader System (`m > 0`):**
Satisfies `(E0)`, `(E0')` (single fixed per-factor seminorm order), `(E1)` `ISO(4)`,
all-`n` unordered `(E2)` reflection positivity, and `(E3)` full permutation symmetry. -/
def freeEuclidScalarSystem {m : ℝ} (hm : 0 < m) : OSSchwingerSystem4D where
  S := freeEuclidSchwingerDist hm
  norm_zero := freeEuclidSchwingerDist_zero hm
  linear_growth := freeEuclidSchwingerDist_linear_growth hm
  trans_inv := freeEuclidSchwingerDist_trans_inv hm
  so4_inv := freeEuclidSchwingerDist_so4_inv hm
  reflection_positive := freeEuclidSchwingerDist_reflection_positive hm
  perm_inv := freeEuclidSchwingerDist_perm_inv hm

/-- Non-triviality witness: the 2-point Schwinger function of `freeEuclidScalarSystem hm` is
strictly positive on `(conjTestFn unitGauss4D, unitGauss4D)` (hence non-zero). -/
theorem freeEuclidScalarSystem_nontrivial {m : ℝ} (hm : 0 < m) :
    0 < ((freeEuclidScalarSystem hm).S 2 (prodSchwartz ![conjTestFn unitGauss4D, unitGauss4D])).re ∧
    (freeEuclidScalarSystem hm).S 2 (prodSchwartz ![conjTestFn unitGauss4D, unitGauss4D]) ≠ 0 := by
  have hpos : 0 < ((freeEuclidScalarSystem hm).S 2 (prodSchwartz ![conjTestFn unitGauss4D, unitGauss4D])).re := by
    change 0 < (freeEuclidSchwingerDist hm 2 (prodSchwartz ![conjTestFn unitGauss4D, unitGauss4D])).re
    rw [freeEuclidSchwingerDist_two]
    exact euclidProp2_pos_witness hm
  exact ⟨hpos, fun h => by rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
