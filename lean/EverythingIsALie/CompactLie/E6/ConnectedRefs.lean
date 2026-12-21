/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.DominantUniqueness

/-!
# Identity Component `e6IdComp` & Connected Realizations of `E₆` Simple Reflections

Foundational layer for `CompactE6Connectedness`:
1. Defines the closed compact identity component `e6IdComp : Subgroup CompactE6`
   (`connectedComponent 1`), proves `continuous_e6Exp`, `e6Exp_mem_e6IdComp`, and
   `e6TorusAngle_mem_e6IdComp`.
2. Constructs explicit continuous `SU(3)` rotation paths (`su3Rot01`, `su3Rot12`, `su3Rot02`) and
   the explicit Lie algebra generator `e6Swap34Gen ∈ E6LieAlg` satisfying
   `e6Exp e6Swap34Gen (π / 2) = e6Swap34`.
3. Proves `e6SimpleRefl_mem_e6IdComp` and `exists_e6IdComp_realizes_simpleRefl`: all six simple
   reflections `e6Refl k` (`k : Fin 6`) are realized on `e6OfCartan` by concrete elements of `e6IdComp`.
-/

namespace EverythingIsALie.CompactLie.E6TorusConj
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Identity Component `e6IdComp` & Continuity of `e6Exp` -/

/-- The identity connected component `connectedComponent (1 : CompactE6)` as a subgroup. -/
def e6IdComp : Subgroup CompactE6 where
  carrier := connectedComponent (1 : CompactE6)
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    have hconn : IsConnected ((a * ·) '' connectedComponent (1 : CompactE6)) :=
      isConnected_connectedComponent.image (a * ·) (continuous_const_mul a).continuousOn
    have h1 : a ∈ (a * ·) '' connectedComponent (1 : CompactE6) := ⟨1, mem_connectedComponent, mul_one a⟩
    exact (connectedComponent_eq ha).symm ▸ hconn.subset_connectedComponent h1 ⟨b, hb, rfl⟩
  inv_mem' {a} ha := by
    have hconn : IsConnected (Inv.inv '' connectedComponent (1 : CompactE6)) :=
      isConnected_connectedComponent.image Inv.inv continuous_inv.continuousOn
    have h1 : (1 : CompactE6) ∈ Inv.inv '' connectedComponent (1 : CompactE6) := ⟨1, mem_connectedComponent, inv_one⟩
    exact hconn.subset_connectedComponent h1 ⟨a, ha, rfl⟩

lemma isClosed_e6IdComp : IsClosed (e6IdComp : Set CompactE6) := isClosed_connectedComponent
lemma isCompact_e6IdComp : IsCompact (e6IdComp : Set CompactE6) := isClosed_e6IdComp.isCompact

lemma mem_e6IdComp_of_path {g : CompactE6} (γ : ℝ → CompactE6) (hcont : Continuous γ)
    (h0 : γ 0 = 1) (h1 : γ 1 = g) : g ∈ e6IdComp := by
  have hconn : IsConnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image γ hcont.continuousOn
  have hm0 : (1 : CompactE6) ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr (by norm_num), h0⟩
  exact hconn.subset_connectedComponent hm0 ⟨1, Set.right_mem_Icc.mpr (by norm_num), h1⟩

lemma continuous_e6Exp (X : E6LieAlg) : Continuous (e6Exp X) := by
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun t : ℝ => e6ExpCLM X.1 t (Pi.single j 1) i)
  exact continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_pi.mp (hasDerivAt_e6ExpCLM_apply X.1 (Pi.single j 1) t) i).continuousAt

lemma e6Exp_mem_e6IdComp (X : E6LieAlg) (t : ℝ) : e6Exp X t ∈ e6IdComp :=
  mem_e6IdComp_of_path (fun s => e6Exp X (s * t))
    ((continuous_e6Exp X).comp (continuous_id.mul continuous_const))
    (by simp [e6Exp_zero]) (by simp)

lemma e6TorusAngle_mem_e6IdComp (φ : Fin 6 → ℝ) : e6TorusAngle φ ∈ e6IdComp := by
  rw [← e6CartanToAngle_e6AngleToCartan φ, ← e6Exp_ofCartan_one_eq_torusAngle]
  exact e6Exp_mem_e6IdComp _ 1

lemma triToAlbert_expand (M : TriC) (i : Fin 27) : triToAlbert M i =
    (∑ a : Fin 3, ∑ b : Fin 3, M.1 a b * triToAlbert (Matrix.single a b 1, 0, 0) i) +
    (∑ a : Fin 3, ∑ b : Fin 3, M.2.1 a b * triToAlbert (0, Matrix.single a b 1, 0) i) +
    (∑ a : Fin 3, ∑ b : Fin 3, M.2.2 a b * triToAlbert (0, 0, Matrix.single a b 1) i) := by
  have hM : M = (∑ a : Fin 3, ∑ b : Fin 3, M.1 a b • (Matrix.single a b (1 : ℂ), (0 : Mat3C), (0 : Mat3C))) +
      (∑ a : Fin 3, ∑ b : Fin 3, M.2.1 a b • ((0 : Mat3C), Matrix.single a b (1 : ℂ), (0 : Mat3C))) +
      (∑ a : Fin 3, ∑ b : Fin 3, M.2.2 a b • ((0 : Mat3C), (0 : Mat3C), Matrix.single a b (1 : ℂ))) :=
    Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three])
      (Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three])
        (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three]))
  have hts : ∀ (s : Finset (Fin 3)) (g : Fin 3 → TriC), triToAlbert (∑ k ∈ s, g k) = ∑ k ∈ s, triToAlbert (g k) :=
    fun s => Finset.induction_on s (fun _ => by simpa using triToAlbert_smul 0 0) fun a t ha ih g => by
      rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [hM, triToAlbert_add, triToAlbert_add]
  simp_rw [hts, triToAlbert_smul]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### 2. Connected `SU(3)` Rotation Paths and `e6Swap34 = e6Exp e6Swap34Gen (π / 2)` -/

private def mkSU3Rot (M : Mat3C) (hu : M * Mᴴ = 1) (hd : M.det = 1) : CompactSU 3 :=
  ⟨M, ⟨by change M ∈ Matrix.unitaryGroup (Fin 3) ℂ; rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose], hd⟩⟩

private lemma real_cos_sin_unit (t : ℝ) :
    ((Real.cos t : ℂ) * star (Real.cos t : ℂ) + (Real.sin t : ℂ) * star (Real.sin t : ℂ) = 1) ∧
    ((Real.sin t : ℂ) * star (Real.sin t : ℂ) + (Real.cos t : ℂ) * star (Real.cos t : ℂ) = 1) ∧
    ((Real.cos t : ℂ) * -(star (Real.sin t : ℂ)) + (Real.sin t : ℂ) * star (Real.cos t : ℂ) = 0) ∧
    (-(Real.sin t : ℂ) * star (Real.cos t : ℂ) + (Real.cos t : ℂ) * star (Real.sin t : ℂ) = 0) := by
  have hcs : ((Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ)) = 1 := by
    exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq] : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1)
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact ⟨hcs, by linear_combination hcs, by ring, by ring⟩

private def su3Rot01 (t : ℝ) : CompactSU 3 :=
  mkSU3Rot (Matrix.of ![![(Real.cos t : ℂ), (Real.sin t : ℂ), 0],
                        ![-(Real.sin t : ℂ), (Real.cos t : ℂ), 0],
                        ![0, 0, 1]])
    (by have h := real_cos_sin_unit t
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply,
            Fin.sum_univ_three, star_zero, star_one, star_neg, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, neg_mul_neg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        all_goals first | rfl | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
    (by rw [Matrix.det_fin_three]
        have h := (real_cos_sin_unit t).1
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h)

private def su3Rot12 (t : ℝ) : CompactSU 3 :=
  mkSU3Rot (Matrix.of ![![1, 0, 0],
                        ![0, (Real.cos t : ℂ), (Real.sin t : ℂ)],
                        ![0, -(Real.sin t : ℂ), (Real.cos t : ℂ)]])
    (by have h := real_cos_sin_unit t
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply,
            Fin.sum_univ_three, star_zero, star_one, star_neg, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, neg_mul_neg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        all_goals first | rfl | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
    (by rw [Matrix.det_fin_three]
        have h := (real_cos_sin_unit t).1
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h)

private def su3Rot02 (t : ℝ) : CompactSU 3 :=
  mkSU3Rot (Matrix.of ![![(Real.cos t : ℂ), 0, (Real.sin t : ℂ)],
                        ![0, 1, 0],
                        ![-(Real.sin t : ℂ), 0, (Real.cos t : ℂ)]])
    (by have h := real_cos_sin_unit t
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply,
            Fin.sum_univ_three, star_zero, star_one, star_neg, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, neg_mul_neg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        all_goals first | rfl | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
    (by rw [Matrix.det_fin_three]
        have h := (real_cos_sin_unit t).1
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h)

private lemma continuous_su3CubedToE6_path (U₁ U₂ U₃ : ℝ → CompactSU 3)
    (h1 : ∀ i j, Continuous fun t => (U₁ t).1 i j)
    (h2 : ∀ i j, Continuous fun t => (U₂ t).1 i j)
    (h3 : ∀ i j, Continuous fun t => (U₃ t).1 i j) :
    Continuous (fun t : ℝ => su3CubedToE6 (U₁ t, U₂ t, U₃ t)) := by
  have hcA (A : Mat3C) (P Q : ℝ → CompactSU 3) (hP : ∀ i j, Continuous fun t => (P t).1 i j)
      (hQ : ∀ i j, Continuous fun t => (Q t).1 i j) (i j : Fin 3) :
      Continuous fun t => ((P t).1 * A * (Q t).1ᴴ) i j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun k _ => Continuous.mul
      (continuous_finsetSum _ fun l _ => (hP i l).mul continuous_const) (Complex.continuous_conj.comp (hQ j k))
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun t : ℝ => (su3CubedToE6 (U₁ t, U₂ t, U₃ t)).1.1 i j
  have hfn : (fun t : ℝ => (su3CubedToE6 (U₁ t, U₂ t, U₃ t)).1.1 i j) = fun t =>
      (∑ a : Fin 3, ∑ b : Fin 3, (su3CubedTri (U₁ t) (U₂ t) (U₃ t) (albertToTri (Pi.single j 1))).1 a b *
        triToAlbert (Matrix.single a b 1, 0, 0) i) +
      (∑ a : Fin 3, ∑ b : Fin 3, (su3CubedTri (U₁ t) (U₂ t) (U₃ t) (albertToTri (Pi.single j 1))).2.1 a b *
        triToAlbert (0, Matrix.single a b 1, 0) i) +
      (∑ a : Fin 3, ∑ b : Fin 3, (su3CubedTri (U₁ t) (U₂ t) (U₃ t) (albertToTri (Pi.single j 1))).2.2 a b *
        triToAlbert (0, 0, Matrix.single a b 1) i) :=
    funext fun t => triToAlbert_expand _ i
  rw [hfn]
  exact ((continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hcA _ U₁ U₂ h1 h2 a b).mul continuous_const).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hcA _ U₂ U₃ h2 h3 a b).mul continuous_const)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hcA _ U₃ U₁ h3 h1 a b).mul continuous_const)

private lemma su3Rot_path_mem (R : ℝ → CompactSU 3) (hR0 : R 0 = 1)
    (hRc : ∀ i j, Continuous fun t => (R t).1 i j) (k : Fin 3) :
    su3CubedToE6 (if k = 0 then R (Real.pi / 2) else 1,
      if k = 1 then R (Real.pi / 2) else 1, if k = 2 then R (Real.pi / 2) else 1) ∈ e6IdComp := by
  refine mem_e6IdComp_of_path
    (fun s => su3CubedToE6 (if k = 0 then R (s * (Real.pi / 2)) else 1,
      if k = 1 then R (s * (Real.pi / 2)) else 1, if k = 2 then R (s * (Real.pi / 2)) else 1))
    (continuous_su3CubedToE6_path _ _ _
      (fun i j => by split_ifs; exact (hRc i j).comp (continuous_id.mul continuous_const); exact continuous_const)
      (fun i j => by split_ifs; exact (hRc i j).comp (continuous_id.mul continuous_const); exact continuous_const)
      (fun i j => by split_ifs; exact (hRc i j).comp (continuous_id.mul continuous_const); exact continuous_const))
    ?_ (by simp)
  simp only [zero_mul, hR0, ite_self]
  exact su3CubedToE6.map_one

private lemma su3Rot01_cont (i j : Fin 3) : Continuous fun t => (su3Rot01 t).1 i j := by
  have hc : Continuous fun t : ℝ => (Real.cos t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cos
  have hs : Continuous fun t : ℝ => (Real.sin t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sin
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact hc | exact hs | exact hs.neg

private lemma su3Rot12_cont (i j : Fin 3) : Continuous fun t => (su3Rot12 t).1 i j := by
  have hc : Continuous fun t : ℝ => (Real.cos t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cos
  have hs : Continuous fun t : ℝ => (Real.sin t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sin
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact hc | exact hs | exact hs.neg

private lemma su3Rot02_cont (i j : Fin 3) : Continuous fun t => (su3Rot02 t).1 i j := by
  have hc : Continuous fun t : ℝ => (Real.cos t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cos
  have hs : Continuous fun t : ℝ => (Real.sin t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sin
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact hc | exact hs | exact hs.neg

/-- Explicit Lie algebra generator `e6Swap34Gen ∈ E6LieAlg` exponentiating to `e6Swap34` at `t = π / 2`. -/
def e6Swap34Tensor : TriTensor := fun i j k => if i = 2 ∧ j = 1 ∧ k = 2 then Complex.I else 0

def e6Swap34Gen : E6LieAlg :=
  ⟨e6ParamMat 0 0 0 e6Swap34Tensor,
   e6ParamMat_mem_E6LieAlg su3Submodule.zero_mem su3Submodule.zero_mem su3Submodule.zero_mem e6Swap34Tensor⟩

private def swap34RotTri (t : ℝ) (M : TriC) : TriC :=
  let A := M.1; let B := M.2.1; let C := M.2.2
  let c : ℂ := (Real.cos t : ℂ); let s : ℂ := (Real.sin t : ℂ)
  (Matrix.of ![![A 0 0, c * A 0 1 + Complex.I * s * C 2 1, A 0 2],
               ![A 1 0, c * A 1 1 - Complex.I * s * C 2 0, A 1 2],
               ![c * A 2 0 + Complex.I * s * B 2 2, A 2 1, c * A 2 2 - Complex.I * s * B 0 2]],
   Matrix.of ![![B 0 0, B 0 1, c * B 0 2 - Complex.I * s * A 2 2],
               ![c * B 1 0 - Complex.I * s * C 1 2, c * B 1 1 + Complex.I * s * C 0 2, B 1 2],
               ![B 2 0, B 2 1, c * B 2 2 + Complex.I * s * A 2 0]],
   Matrix.of ![![C 0 0, C 0 1, c * C 0 2 + Complex.I * s * B 1 1],
               ![C 1 0, C 1 1, c * C 1 2 - Complex.I * s * B 1 0],
               ![c * C 2 0 - Complex.I * s * A 1 1, c * C 2 1 + Complex.I * s * A 0 1, C 2 2]])

private lemma e6Swap34Tensor_act (M : TriC) :
    e6ParamTri 0 0 0 e6Swap34Tensor M =
      (Matrix.of ![![0, Complex.I * M.2.2 2 1, 0],
                   ![0, -Complex.I * M.2.2 2 0, 0],
                   ![Complex.I * M.2.1 2 2, 0, -Complex.I * M.2.1 0 2]],
       Matrix.of ![![0, 0, -Complex.I * M.1 2 2],
                   ![-Complex.I * M.2.2 1 2, Complex.I * M.2.2 0 2, 0],
                   ![0, 0, Complex.I * M.1 2 0]],
       Matrix.of ![![0, 0, Complex.I * M.2.1 1 1],
                   ![0, 0, -Complex.I * M.2.1 1 0],
                   ![-Complex.I * M.1 1 1, Complex.I * M.1 0 1, 0]]) := by
  have hL1 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps q a b * e6Swap34Tensor p a k * M.2.1 b k) =
        if p = 2 then Complex.I * ∑ b : Fin 3, triEps q 1 b * M.2.1 b 2 else 0 := by
    by_cases hp : p = 2
    · subst hp; rw [if_pos rfl]
      rw [Finset.sum_eq_single (1 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (2 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor]; ring
    · simp [e6Swap34Tensor, hp]
  have hL2 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps q a b * e6Swap34Tensor k p a * M.2.2 b k) =
        if p = 1 then Complex.I * ∑ b : Fin 3, triEps q 2 b * M.2.2 b 2 else 0 := by
    by_cases hp : p = 1
    · subst hp; rw [if_pos rfl]
      rw [Finset.sum_eq_single (2 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (2 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor]; ring
    · simp [e6Swap34Tensor, hp]
  have hL3 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps q a b * e6Swap34Tensor a k p * M.1 b k) =
        if p = 2 then Complex.I * ∑ b : Fin 3, triEps q 2 b * M.1 b 1 else 0 := by
    by_cases hp : p = 2
    · subst hp; rw [if_pos rfl]
      rw [Finset.sum_eq_single (2 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (1 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor]; ring
    · simp [e6Swap34Tensor, hp]
  have hH1 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a p * star (e6Swap34Tensor a q k) * M.2.2 k b) =
        if q = 1 then -Complex.I * ∑ b : Fin 3, triEps b 2 p * M.2.2 2 b else 0 := by
    by_cases hq : q = 1
    · subst hq; rw [if_pos rfl]
      rw [Finset.sum_eq_single (2 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (2 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor, Complex.conj_I]; ring
    · simp [e6Swap34Tensor, hq]
  have hH2 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a p * star (e6Swap34Tensor k a q) * M.1 k b) =
        if q = 2 then -Complex.I * ∑ b : Fin 3, triEps b 1 p * M.1 2 b else 0 := by
    by_cases hq : q = 2
    · subst hq; rw [if_pos rfl]
      rw [Finset.sum_eq_single (1 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (2 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor, Complex.conj_I]; ring
    · simp [e6Swap34Tensor, hq]
  have hH3 (p q : Fin 3) :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a p * star (e6Swap34Tensor q k a) * M.2.1 k b) =
        if q = 2 then -Complex.I * ∑ b : Fin 3, triEps b 2 p * M.2.1 1 b else 0 := by
    by_cases hq : q = 2
    · subst hq; rw [if_pos rfl]
      rw [Finset.sum_eq_single (2 : Fin 3) (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [e6Swap34Tensor, ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (1 : Fin 3) (fun k _ hk => by simp [e6Swap34Tensor, hk]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [e6Swap34Tensor, Complex.conj_I]; ring
    · simp [e6Swap34Tensor, hq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext p q
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.fst_sub,
      Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add, Matrix.sub_apply, Matrix.of_apply, hL1, hH1]
    fin_cases p <;> fin_cases q <;> (simp [Fin.sum_univ_three, triEps, triEpsZ]; try ring)
  · ext p q
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.snd_add, Prod.fst_add,
      Prod.snd_sub, Prod.fst_sub, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add, Matrix.sub_apply,
      Matrix.of_apply, hL2, hH2]
    fin_cases p <;> fin_cases q <;> (simp [Fin.sum_univ_three, triEps, triEpsZ]; try ring)
  · ext p q
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.snd_add, Prod.snd_sub,
      Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add, Matrix.sub_apply, Matrix.of_apply, hL3, hH3]
    fin_cases p <;> fin_cases q <;> (simp [Fin.sum_univ_three, triEps, triEpsZ]; try ring)

private lemma hasDerivAt_swap34RotTri (M₀ : TriC) (s : ℝ) :
    (∀ a b : Fin 3, HasDerivAt (fun r => (swap34RotTri r M₀).1 a b)
      ((e6ParamTri 0 0 0 e6Swap34Tensor (swap34RotTri s M₀)).1 a b) s) ∧
    (∀ a b : Fin 3, HasDerivAt (fun r => (swap34RotTri r M₀).2.1 a b)
      ((e6ParamTri 0 0 0 e6Swap34Tensor (swap34RotTri s M₀)).2.1 a b) s) ∧
    (∀ a b : Fin 3, HasDerivAt (fun r => (swap34RotTri r M₀).2.2 a b)
      ((e6ParamTri 0 0 0 e6Swap34Tensor (swap34RotTri s M₀)).2.2 a b) s) := by
  have hcos : HasDerivAt (fun r : ℝ => (Real.cos r : ℂ)) (-(Real.sin s : ℂ)) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)).congr_deriv (by simp)
  have hsin : HasDerivAt (fun r : ℝ => (Real.sin r : ℂ)) (Real.cos s : ℂ) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)).congr_deriv (by simp)
  have hrotP (u v : ℂ) :
      HasDerivAt (fun r : ℝ => (Real.cos r : ℂ) * u + Complex.I * (Real.sin r : ℂ) * v)
        (Complex.I * ((Real.cos s : ℂ) * v + Complex.I * (Real.sin s : ℂ) * u)) s :=
    ((hcos.mul_const u).add ((hsin.const_mul Complex.I).mul_const v)).congr_deriv (by
      ring_nf; simp only [Complex.I_sq]; ring)
  have hrotM (u v : ℂ) :
      HasDerivAt (fun r : ℝ => (Real.cos r : ℂ) * u - Complex.I * (Real.sin r : ℂ) * v)
        (-Complex.I * ((Real.cos s : ℂ) * v - Complex.I * (Real.sin s : ℂ) * u)) s :=
    ((hcos.mul_const u).sub ((hsin.const_mul Complex.I).mul_const v)).congr_deriv (by
      ring_nf; simp only [Complex.I_sq]; ring)
  rw [e6Swap34Tensor_act]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      dsimp only [swap34RotTri, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first | exact hasDerivAt_const s _ | exact hrotP _ _ | exact hrotM _ _
  · fin_cases a <;> fin_cases b <;>
      dsimp only [swap34RotTri, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first | exact hasDerivAt_const s _ | exact hrotP _ _ | exact hrotM _ _
  · fin_cases a <;> fin_cases b <;>
      dsimp only [swap34RotTri, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first | exact hasDerivAt_const s _ | exact hrotP _ _ | exact hrotM _ _

private lemma swap34RotTri_zero (M : TriC) : swap34RotTri 0 M = M :=
  Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [swap34RotTri])
    (Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [swap34RotTri])
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [swap34RotTri]))

private lemma swap34RotTri_pi_div_two (M : TriC) : swap34RotTri (Real.pi / 2) M = swap34Tri M :=
  Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> (simp [swap34RotTri, swap34Tri]; try ring))
    (Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> (simp [swap34RotTri, swap34Tri]; try ring))
      (by ext a b; fin_cases a <;> fin_cases b <;> (simp [swap34RotTri, swap34Tri]; try ring)))

/-- Exact exponential identity: `e6Exp e6Swap34Gen (π / 2) = e6Swap34`. -/
theorem e6Exp_swap34Gen_pi_div_two : e6Exp e6Swap34Gen (Real.pi / 2) = e6Swap34 := by
  have hact (t : ℝ) (j : Fin 27) : (e6Exp e6Swap34Gen t).1.1 *ᵥ Pi.single j 1 =
      triToAlbert (swap34RotTri t (albertToTri (Pi.single j 1))) := by
    set M₀ : TriC := albertToTri (Pi.single j 1)
    let W (r : ℝ) : Vec27C := triToAlbert (swap34RotTri r M₀)
    have hW_deriv (s : ℝ) : HasDerivAt W (e6Swap34Gen.1 *ᵥ W s) s := by
      have hgen : albertToTri (e6Swap34Gen.1 *ᵥ W s) = e6ParamTri 0 0 0 e6Swap34Tensor (swap34RotTri s M₀) := by
        simp only [e6Swap34Gen, e6ParamMat, W, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
          albertToTri_triToAlbert]
      obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_swap34RotTri M₀ s
      refine hasDerivAt_pi.mpr fun i => ?_
      have hWi : (fun r => W r i) = fun r =>
          (∑ a : Fin 3, ∑ b : Fin 3, (swap34RotTri r M₀).1 a b * triToAlbert (Matrix.single a b 1, 0, 0) i) +
          (∑ a : Fin 3, ∑ b : Fin 3, (swap34RotTri r M₀).2.1 a b * triToAlbert (0, Matrix.single a b 1, 0) i) +
          (∑ a : Fin 3, ∑ b : Fin 3, (swap34RotTri r M₀).2.2 a b * triToAlbert (0, 0, Matrix.single a b 1) i) :=
        funext fun r => triToAlbert_expand (swap34RotTri r M₀) i
      rw [hWi, ← triToAlbert_albertToTri (e6Swap34Gen.1 *ᵥ W s), hgen, triToAlbert_expand]
      exact ((HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hd1 a b).mul_const _).add
        (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hd2 a b).mul_const _)).add
        (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hd3 a b).mul_const _)
    let G (s : ℝ) : Vec27C := e6ExpCLM e6Swap34Gen.1 (-s) (W s)
    have hG (s : ℝ) : HasDerivAt G 0 s :=
      ((hasDerivAt_e6ExpCLM_neg e6Swap34Gen.1 s).clm_apply (hW_deriv s)).congr_deriv (by
        change -(e6ExpCLM e6Swap34Gen.1 (-s) (e6Swap34Gen.1 *ᵥ W s)) + e6ExpCLM e6Swap34Gen.1 (-s) (e6Swap34Gen.1 *ᵥ W s) = 0
        simp)
    have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
    have h0 : G 0 = Pi.single j 1 := by simp [G, W, e6ExpCLM_zero, swap34RotTri_zero, M₀, triToAlbert_albertToTri]
    rw [h0] at hconst
    have h1 := congrArg (e6ExpCLM e6Swap34Gen.1 t) hconst
    rw [show e6ExpCLM e6Swap34Gen.1 t (G t) = W t by
      change (e6ExpCLM e6Swap34Gen.1 t * e6ExpCLM e6Swap34Gen.1 (-t)) (W t) = W t
      rw [← e6ExpCLM_add, add_neg_cancel, e6ExpCLM_zero]; rfl] at h1
    change e6ExpMat e6Swap34Gen.1 t *ᵥ Pi.single j 1 = W t; rw [e6ExpMat_mulVec, h1]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  rw [hact (Real.pi / 2) j, swap34RotTri_pi_div_two]
  funext i; simp [e6Swap34, triEndMat]

lemma e6Swap34_mem_e6IdComp : e6Swap34 ∈ e6IdComp := by
  rw [← e6Exp_swap34Gen_pi_div_two]; exact e6Exp_mem_e6IdComp _ _

/-! ### 3. Connected Realizations of All Six Simple Reflections `e6Refl k` -/

/-- Every simple reflection `e6Refl k` (`k : Fin 6`) is realized on `e6OfCartan` by `e6SimpleRefl k ∈ e6IdComp`. -/
theorem e6SimpleRefl_mem_e6IdComp (k : Fin 6) : e6SimpleRefl k ∈ e6IdComp := by
  have h0_rot : su3Rot01 0 = 1 := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot01, mkSU3Rot]
  have h1_rot : su3Rot12 0 = 1 := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot12, mkSU3Rot]
  have h2_rot : su3Rot02 0 = 1 := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot02, mkSU3Rot]
  have h0 : su3CubedToE6 (1, su3Rot02 (Real.pi / 2), 1) ∈ e6IdComp := by simpa using su3Rot_path_mem su3Rot02 h2_rot su3Rot02_cont 1
  have h3 : su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)) ∈ e6IdComp := by simpa using su3Rot_path_mem su3Rot01 h0_rot su3Rot01_cont 2
  have h4 : su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)) ∈ e6IdComp := by simpa using su3Rot_path_mem su3Rot12 h1_rot su3Rot12_cont 2
  have h04 : su3CubedToE6 (1, su3Rot12 (Real.pi / 2), 1) ∈ e6IdComp := by simpa using su3Rot_path_mem su3Rot12 h1_rot su3Rot12_cont 1
  have h04n : su3CubedToE6 (su3Rot12 (Real.pi / 2), 1, 1) ∈ e6IdComp := by simpa using su3Rot_path_mem su3Rot12 h1_rot su3Rot12_cont 0
  have h5 : e6Swap34 ∈ e6IdComp := e6Swap34_mem_e6IdComp
  have hsw01 : su3Rot01 (Real.pi / 2) = mkSU3Rot (Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
      (by rw [Matrix.det_fin_three]; simp) := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot01, mkSU3Rot]
  have hsw12 : su3Rot12 (Real.pi / 2) = mkSU3Rot (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
      (by rw [Matrix.det_fin_three]; simp) := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot12, mkSU3Rot]
  have hsw02 : su3Rot02 (Real.pi / 2) = mkSU3Rot (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
      (by rw [Matrix.det_fin_three]; simp) := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot02, mkSU3Rot]
  have heq0 : e6SimpleRefl 0 = su3CubedToE6 (1, su3Rot02 (Real.pi / 2), 1) := by rw [e6SimpleRefl, hsw02]; rfl
  have heq3 : e6SimpleRefl 3 = su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)) := by rw [e6SimpleRefl, hsw01]; rfl
  have heq4 : e6SimpleRefl 4 = su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)) := by rw [e6SimpleRefl, hsw12]; rfl
  have heq2 : e6SimpleRefl 2 =
      su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)) *
      (su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)) *
        (e6Swap34 * su3CubedToE6 (1, su3Rot12 (Real.pi / 2), 1) * e6Swap34⁻¹) *
        (su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)))⁻¹) *
      (su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)))⁻¹ := by rw [e6SimpleRefl, hsw01, hsw12]; rfl
  have heq1 : e6SimpleRefl 1 =
      (su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)) * su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)) * e6Swap34 *
        (su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)))⁻¹ * (su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)))⁻¹ *
        (su3CubedToE6 (1, su3Rot12 (Real.pi / 2), 1) * su3CubedToE6 (su3Rot12 (Real.pi / 2), 1, 1)) *
        (su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)) * su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)) * e6Swap34 *
          (su3CubedToE6 (1, 1, su3Rot12 (Real.pi / 2)))⁻¹ * (su3CubedToE6 (1, 1, su3Rot01 (Real.pi / 2)))⁻¹)⁻¹) *
      e6SimpleRefl 2 := by rw [e6SimpleRefl, hsw01, hsw12]; rfl
  have h2m : e6SimpleRefl 2 ∈ e6IdComp := by
    rw [heq2]
    exact e6IdComp.mul_mem (e6IdComp.mul_mem h3 (e6IdComp.mul_mem (e6IdComp.mul_mem h4
      (e6IdComp.mul_mem (e6IdComp.mul_mem h5 h04) (e6IdComp.inv_mem h5))) (e6IdComp.inv_mem h4))) (e6IdComp.inv_mem h3)
  match k with
  | 0 => rw [heq0]; exact h0
  | 1 =>
    rw [heq1]
    have h14 := e6IdComp.mul_mem (e6IdComp.mul_mem (e6IdComp.mul_mem (e6IdComp.mul_mem h3 h4) h5) (e6IdComp.inv_mem h4)) (e6IdComp.inv_mem h3)
    exact e6IdComp.mul_mem (e6IdComp.mul_mem (e6IdComp.mul_mem h14 (e6IdComp.mul_mem h04 h04n)) (e6IdComp.inv_mem h14)) h2m
  | 2 => exact h2m
  | 3 => rw [heq3]; exact h3
  | 4 => rw [heq4]; exact h4
  | 5 => exact h5

theorem exists_e6IdComp_realizes_simpleRefl (k : Fin 6) :
    ∃ r ∈ e6IdComp, ∀ φ : Fin 6 → ℝ, e6Ad r (e6OfCartan φ) = e6OfCartan (e6WeylCartanAct (e6Refl k) φ) := by
  refine ⟨e6SimpleRefl k, e6SimpleRefl_mem_e6IdComp k, fun φ => Subtype.ext <| Matrix.ext fun i j => ?_⟩
  have hexp (t : ℝ) : e6Exp (e6Ad (e6SimpleRefl k) (e6OfCartan φ)) t =
      e6Exp (e6OfCartan (e6WeylCartanAct (e6Refl k) φ)) t := by
    have hsm1 : e6CartanToAngle (t • φ) = t • e6CartanToAngle φ := funext fun m => by
      fin_cases m <;> (simp [e6CartanToAngle, e6VToAngle, e6TorusToAngle, f4SO8ToTorus, e6CartanToV]; ring)
    have hsm2 : t • e6CartanToV φ = e6CartanToV (t • φ) := funext fun m => by
      fin_cases m <;> (simp [e6CartanToV]; try ring)
    have hsm3 : e6WeylAngleAct (e6Refl k) (t • e6CartanToAngle φ) = t • e6WeylAngleAct (e6Refl k) (e6CartanToAngle φ) := by
      simp [e6WeylAngleAct, Matrix.mulVec_smul]
    have hsm4 : e6AngleToV (t • e6WeylAngleAct (e6Refl k) (e6CartanToAngle φ)) =
        t • e6CartanToV (e6WeylCartanAct (e6Refl k) φ) := funext fun m => by
      fin_cases m <;> (simp [e6AngleToV, e6CartanToV, e6WeylCartanAct, e6AngleToCartan, e6VToCartan]; ring)
    rw [← e6Exp_conj, e6Exp_ofCartan_eq_torusV, hsm2, ← e6AngleToV_e6VToAngle (e6CartanToV (t • φ)),
      ← e6TorusAngle_eq_e6TorusV, e6SimpleRefl_conj k, show e6VToAngle (e6CartanToV (t • φ)) = e6CartanToAngle (t • φ) from rfl,
      hsm1, hsm3, e6TorusAngle_eq_e6TorusV, hsm4, ← e6Exp_ofCartan_eq_torusV]
  exact (hasDerivAt_e6Exp_entry (e6Ad (e6SimpleRefl k) (e6OfCartan φ)) i j).unique
    (by simpa [hexp] using hasDerivAt_e6Exp_entry (e6OfCartan (e6WeylCartanAct (e6Refl k) φ)) i j)

end
end EverythingIsALie.CompactLie.E6TorusConj
