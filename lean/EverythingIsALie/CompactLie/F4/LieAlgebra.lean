/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.OctonionTriality

/-!
# Concrete 52-Dimensional Compact Lie Algebra `f₄ = Der(J₃(𝕆)) ⊂ so(27)`

Builds on `CompactF4OctonionTriality` to construct the concrete 52-dimensional real derivation
Lie algebra `F4LieAlg = Der(J₃(𝕆))`:
1. `F4LieAlg : Submodule ℝ Mat27R` of derivations of `albertMul`, closure under the matrix
   commutator `f4Bracket`, and `CompactF4`-adjoint invariance `f4AdAct`.
2. Explicit `52 = 28 + 8 + 8 + 8` decomposition `f4ParamEquiv : F4ParamR ≃ₗ[ℝ] F4LieAlg`
   (`so(8) ⊕ 𝕆₁ ⊕ 𝕆₂ ⊕ 𝕆₃`), proving `Module.finrank ℝ F4LieAlg = 52`, automatic skew-symmetry
   `Dᵀ = -D`, unit annihilation `D *ᵥ albertOne = 0`, tracelessness `albertTrace (D *ᵥ X) = 0`,
   and the exact trace inner product `Tr₂₇(D * D') = 3 Tr₈(A * B) - 12 (⟨u₁, v₁⟩ + ⟨u₂, v₂⟩ + ⟨u₃, v₃⟩)`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

abbrev F4ParamR := SO8R × OctR × OctR × OctR

/-! ### 1. Derivation Lie Algebra `F4LieAlg = Der(J₃(𝕆))`, Bracket, and `CompactF4` Adjoint Action -/

lemma albertMul_add_left (X₁ X₂ Y : Vec27R) : albertMul (X₁ + X₂) Y = albertMul X₁ Y + albertMul X₂ Y := albert_ext <| by
  simp only [albertMul, toAlbert_add, toAlbert_ofAlbert]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp [add_dotProduct] <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, octMulR_add_left, octMulR_add_right, octConjR_add]; ring)
lemma albertMul_add_right (X Y₁ Y₂ : Vec27R) : albertMul X (Y₁ + Y₂) = albertMul X Y₁ + albertMul X Y₂ := by
  rw [albertMul_comm, albertMul_add_left, albertMul_comm Y₁, albertMul_comm Y₂]
lemma albertMul_smul_left (c : ℝ) (X Y : Vec27R) : albertMul (c • X) Y = c • albertMul X Y := albert_ext <| by
  simp only [albertMul, toAlbert_smul, toAlbert_ofAlbert]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp [smul_dotProduct] <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, octMulR_smul_left, octMulR_smul_right, octConjR_smul]; ring)
lemma albertMul_smul_right (c : ℝ) (X Y : Vec27R) : albertMul X (c • Y) = c • albertMul X Y := by
  rw [albertMul_comm, albertMul_smul_left, albertMul_comm]

/-- A `27×27` real matrix is an `F₄` derivation if it satisfies the Leibniz rule for `albertMul`. -/
def IsF4Derivation (D : Mat27R) : Prop :=
  ∀ X Y : Vec27R, D *ᵥ albertMul X Y = albertMul (D *ᵥ X) Y + albertMul X (D *ᵥ Y)

/-- Concrete derivation Lie algebra `F4LieAlg = Der(J₃(𝕆))` as a real submodule of `Mat27R`. -/
def F4LieAlg : Submodule ℝ Mat27R where
  carrier := { D | IsF4Derivation D }
  zero_mem' X Y := by
    have h0 (Z : Vec27R) : albertMul 0 Z = 0 := by simpa using albertMul_smul_left 0 0 Z
    have h0' (Z : Vec27R) : albertMul Z 0 = 0 := by rw [albertMul_comm, h0]
    simp [h0, h0']
  add_mem' {D₁ D₂} h₁ h₂ X Y := by
    change (D₁ + D₂) *ᵥ albertMul X Y = _; simp only [Matrix.add_mulVec, h₁ X Y, h₂ X Y, albertMul_add_left, albertMul_add_right]; abel
  smul_mem' c {D} hD X Y := by
    change (c • D) *ᵥ albertMul X Y = _; simp only [Matrix.smul_mulVec, hD X Y, albertMul_smul_left, albertMul_smul_right, smul_add]

theorem f4LieAlg_mulVec_one (D : F4LieAlg) : D.1 *ᵥ albertOne = 0 := by
  have h := D.2 albertOne albertOne; rw [albertMul_one_left, albertMul_one_right, albertMul_one_left] at h
  funext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith

/-- Matrix commutator bracket on `F4LieAlg = Der(J₃(𝕆))`. -/
def f4Bracket (D₁ D₂ : F4LieAlg) : F4LieAlg :=
  ⟨D₁.1 * D₂.1 - D₂.1 * D₁.1, fun X Y => by
    have h1 : ∀ A B, D₁.1 *ᵥ albertMul A B = albertMul (D₁.1 *ᵥ A) B + albertMul A (D₁.1 *ᵥ B) := D₁.2
    have h2 : ∀ A B, D₂.1 *ᵥ albertMul A B = albertMul (D₂.1 *ᵥ A) B + albertMul A (D₂.1 *ᵥ B) := D₂.2
    have hnegL (A B : Vec27R) : albertMul (-A) B = -albertMul A B := by simpa using albertMul_smul_left (-1) A B
    have hnegR (A B : Vec27R) : albertMul A (-B) = -albertMul A B := by simpa using albertMul_smul_right (-1) A B
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      h2 X Y, h1 X Y, Matrix.mulVec_add, Matrix.mulVec_add, h1, h1, h2, h2]
    simp only [sub_eq_add_neg, albertMul_add_left, albertMul_add_right, hnegL, hnegR]; abel⟩

/-- Adjoint action `Ad(g)(D) = g D gᵀ` of `CompactF4` on `F4LieAlg`. -/
def f4AdAct (g : CompactF4) (D : F4LieAlg) : F4LieAlg :=
  ⟨g.1.1 * D.1 * g.1.1ᵀ, fun X Y => by
    have hD : ∀ A B, D.1 *ᵥ albertMul A B = albertMul (D.1 *ᵥ A) B + albertMul A (D.1 *ᵥ B) := D.2
    have hg : ∀ A B, g.1.1 *ᵥ albertMul A B = albertMul (g.1.1 *ᵥ A) (g.1.1 *ᵥ B) := g.2
    have h1 : g.1.1ᵀ *ᵥ albertMul X Y = albertMul (g.1.1ᵀ *ᵥ X) (g.1.1ᵀ *ᵥ Y) := by simpa [orth_inv_val g.1] using (CompactF4.inv_mem g.2) X Y
    have h2 (Z : Vec27R) : g.1.1 *ᵥ (g.1.1ᵀ *ᵥ Z) = Z := by rw [Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hD, Matrix.mulVec_add, hg, hg, h2, h2]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩

lemma f4AdAct_one (D : F4LieAlg) : f4AdAct 1 D = D := Subtype.ext <| by change (1 : Mat27R) * D.1 * (1 : Mat27R)ᵀ = D.1; simp
lemma f4AdAct_mul (g h : CompactF4) (D : F4LieAlg) : f4AdAct (g * h) D = f4AdAct g (f4AdAct h D) := Subtype.ext <| by
  change (g.1.1 * h.1.1) * D.1 * (g.1.1 * h.1.1)ᵀ = g.1.1 * (h.1.1 * D.1 * h.1.1ᵀ) * g.1.1ᵀ; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
lemma f4AdAct_add (g : CompactF4) (D₁ D₂ : F4LieAlg) : f4AdAct g (D₁ + D₂) = f4AdAct g D₁ + f4AdAct g D₂ := Subtype.ext <| by
  change g.1.1 * (D₁.1 + D₂.1) * g.1.1ᵀ = g.1.1 * D₁.1 * g.1.1ᵀ + g.1.1 * D₂.1 * g.1.1ᵀ; rw [Matrix.mul_add, Matrix.add_mul]
lemma f4AdAct_smul (g : CompactF4) (c : ℝ) (D : F4LieAlg) : f4AdAct g (c • D) = c • f4AdAct g D := Subtype.ext <| by
  change g.1.1 * (c • D.1) * g.1.1ᵀ = c • (g.1.1 * D.1 * g.1.1ᵀ); simp
lemma f4AdAct_bracket (g : CompactF4) (D₁ D₂ : F4LieAlg) : f4AdAct g (f4Bracket D₁ D₂) = f4Bracket (f4AdAct g D₁) (f4AdAct g D₂) := Subtype.ext <| by
  change g.1.1 * (D₁.1 * D₂.1 - D₂.1 * D₁.1) * g.1.1ᵀ = (g.1.1 * D₁.1 * g.1.1ᵀ) * (g.1.1 * D₂.1 * g.1.1ᵀ) - (g.1.1 * D₂.1 * g.1.1ᵀ) * (g.1.1 * D₁.1 * g.1.1ᵀ)
  have hm (A B : Mat27R) : (g.1.1 * A * g.1.1ᵀ) * (g.1.1 * B * g.1.1ᵀ) = g.1.1 * (A * B) * g.1.1ᵀ := by
    calc g.1.1 * A * g.1.1ᵀ * (g.1.1 * B * g.1.1ᵀ) = g.1.1 * A * (g.1.1ᵀ * g.1.1) * B * g.1.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = g.1.1 * (A * B) * g.1.1ᵀ := by rw [orth_t_mul g.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hm, hm, Matrix.mul_sub, Matrix.sub_mul]

/-! ### 2. Explicit `52 = 28 + 8 + 8 + 8` Decomposition, `finrank = 52`, Skew-Symmetry, and Trace Form -/

/-- `so(8)` triality derivation `D₀(A) = blockAlbertMat 0 A (tauLR A) (tauRR A)`. -/
def f4D0 : SO8R →ₗ[ℝ] F4LieAlg where
  toFun A := ⟨blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1, fun X Y => albert_ext <| by
    have htri1 := triality_conj_eq_R A
    have htri2 : ∀ z x : OctR, (tauLR A).1 *ᵥ octConjR (octMulR z x) = octConjR (octMulR ((tauRR A).1 *ᵥ z) x) + octConjR (octMulR z (A.1 *ᵥ x)) := by
      simpa only [(tauLR_tauLR A).1, (tauLR_tauLR A).2] using triality_conj_eq_R (tauLR A)
    have htri3 : ∀ x y : OctR, (tauRR A).1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (A.1 *ᵥ x) y) + octConjR (octMulR x ((tauLR A).1 *ᵥ y)) := by
      simpa only [(tauLR_tauRR A).1, (tauLR_tauRR A).2] using triality_conj_eq_R (tauRR A)
    simp only [toAlbert_blockAlbertMat_mulVec, Matrix.zero_mulVec, albertMul, toAlbert_ofAlbert, toAlbert_add]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [so8R_dot_skew A, so8R_dot_skew (tauLR A), so8R_dot_skew (tauRR A)] <;> ring)
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri1, smul_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    · ext i; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri2, smul_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    · ext i; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri3, smul_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring⟩
  map_add' A B := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert (blockAlbertMat 0 (A.1 + B.1) (tauLR (A + B)).1 (tauRR (A + B)).1 *ᵥ Pi.single j 1) =
      toAlbert ((blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1 + blockAlbertMat 0 B.1 (tauLR B).1 (tauRR B).1) *ᵥ Pi.single j 1)
    rw [Matrix.add_mulVec, toAlbert_add, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec]
    simp [map_add, Matrix.add_mulVec]
  map_smul' c A := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert (blockAlbertMat 0 (c • A.1) (tauLR (c • A)).1 (tauRR (c • A)).1 *ᵥ Pi.single j 1) =
      toAlbert ((c • blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1) *ᵥ Pi.single j 1)
    rw [Matrix.smul_mulVec, toAlbert_smul, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec]
    simp [map_smul, Matrix.smul_mulVec]

def f4D1Act (u : OctR) (X : Vec27R) : Vec27R :=
  let a := toAlbert X
  ofAlbert (![0, -dotProduct u a.2.1, dotProduct u a.2.1], (a.1 1 - a.1 2) • u,
    (2 * albertScale) • octConjR (octMulR a.2.2.2 u), -(2 * albertScale) • octConjR (octMulR u a.2.2.1))
private def f4D1Mat (u : OctR) : Mat27R := Matrix.of fun i j => f4D1Act u (Pi.single j 1) i

private lemma f4D1Act_linear (u : OctR) :
    (∀ X Y : Vec27R, f4D1Act u (X + Y) = f4D1Act u X + f4D1Act u Y) ∧ (∀ (c : ℝ) (X : Vec27R), f4D1Act u (c • X) = c • f4D1Act u X) := by
  refine ⟨fun X Y => albert_ext ?_, fun c X => albert_ext ?_⟩
  · simp only [f4D1Act, toAlbert_add, toAlbert_ofAlbert]
    refine Prod.ext (funext fun k => by fin_cases k <;> (simp [dotProduct_add]; try ring))
      (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp [octMulR_add_left, octConjR_add]; ring) (by ext i; simp [octMulR_add_right, octConjR_add]; ring)))
  · simp only [f4D1Act, toAlbert_smul, toAlbert_ofAlbert]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [dotProduct_smul])
      (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp [octMulR_smul_left, octConjR_smul]; ring) (by ext i; simp [octMulR_smul_right, octConjR_smul]; ring)))

private lemma f4D1Mat_mulVec (u : OctR) (X : Vec27R) : f4D1Mat u *ᵥ X = f4D1Act u X := by
  have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have h0 : f4D1Act u 0 = 0 := albert_ext <| by simp only [f4D1Act, toAlbert_zero, toAlbert_ofAlbert]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
  have hsum : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R), f4D1Act u (∑ j ∈ s, f j) = ∑ j ∈ s, f4D1Act u (f j) := fun s =>
    Finset.induction_on s (fun _ => by simpa using h0) fun a t ha ih f => by rw [Finset.sum_insert ha, (f4D1Act_linear u).1, ih, Finset.sum_insert ha]
  conv_rhs => rw [hX, hsum]
  simp_rw [(f4D1Act_linear u).2]; funext i; simp [f4D1Mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma f4D1Mat_skew (u : OctR) : (f4D1Mat u)ᵀ = -f4D1Mat u := by
  have hdot (X Y : Vec27R) : dotProduct (f4D1Mat u *ᵥ X) Y = -dotProduct X (f4D1Mat u *ᵥ Y) := by
    rw [f4D1Mat_mulVec, f4D1Mat_mulVec, dotProduct_eq_albert, dotProduct_eq_albert]
    simp only [f4D1Act, toAlbert_ofAlbert, smul_dotProduct, dotProduct_smul, neg_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul]
    have hd (a b : Fin 3 → ℝ) : dotProduct a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by simp [dotProduct, Fin.sum_univ_three]
    rw [hd _ (toAlbert Y).1, hd (toAlbert X).1 _]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hc1 : dotProduct (octConjR (octMulR (toAlbert X).2.2.2 u)) (toAlbert Y).2.2.1 = dotProduct (toAlbert X).2.2.2 (octConjR (octMulR u (toAlbert Y).2.2.1)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
    have hc2 : dotProduct (octConjR (octMulR u (toAlbert X).2.2.1)) (toAlbert Y).2.2.2 = dotProduct (toAlbert X).2.2.1 (octConjR (octMulR (toAlbert Y).2.2.2 u)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
    rw [hc1, hc2, dotProduct_comm u (toAlbert Y).2.1, dotProduct_comm u (toAlbert X).2.1]; ring
  ext i j; simpa [Matrix.mulVec_single, single_dotProduct, dotProduct_single, Matrix.transpose_apply] using hdot (Pi.single i 1) (Pi.single j 1)

private lemma f4D1Mat_isDeriv (u : OctR) : IsF4Derivation (f4D1Mat u) := fun X Y => albert_ext <| by
  have hsc : albertScale * (2 * albertScale) = (1 / 4 : ℝ) := by unfold albertScale; have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); nlinarith
  have hsc' : 2 * albertScale * albertScale = (1 / 4 : ℝ) := by linarith
  have hsc'' : -(2 * albertScale) * albertScale = -(1 / 4 : ℝ) := by linarith
  have hcA (a b c : OctR) : octConjR (octMulR b (octConjR (octMulR a c))) = octMulR (octMulR a c) (octConjR b) := by rw [octConjR_mul, octConjR_conj]
  have hcB (a b c : OctR) : octConjR (octMulR (octConjR (octMulR a c)) b) = octMulR (octConjR b) (octMulR a c) := by rw [octConjR_mul, octConjR_conj]
  simp only [f4D1Mat_mulVec, f4D1Act, albertMul, toAlbert_ofAlbert, toAlbert_add]
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, zero_mul, mul_zero, zero_add, smul_dotProduct, dotProduct_smul, neg_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul]
      have h1 : dotProduct (octConjR (octMulR (toAlbert X).2.2.2 u)) (toAlbert Y).2.2.1 = dotProduct (toAlbert X).2.2.2 (octConjR (octMulR u (toAlbert Y).2.2.1)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
      have h2 : dotProduct (octConjR (octMulR u (toAlbert X).2.2.1)) (toAlbert Y).2.2.2 = dotProduct (toAlbert X).2.2.1 (octConjR (octMulR (toAlbert Y).2.2.2 u)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
      rw [h1, h2]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, dotProduct_add, dotProduct_smul, smul_dotProduct, neg_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul]
      have h1 : dotProduct (octConjR (octMulR u (toAlbert X).2.2.1)) (toAlbert Y).2.2.2 = dotProduct u (octConjR (octMulR (toAlbert X).2.2.1 (toAlbert Y).2.2.2)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc]
      have h2 : dotProduct (toAlbert X).2.2.2 (octConjR (octMulR u (toAlbert Y).2.2.1)) = dotProduct u (octConjR (octMulR (toAlbert Y).2.2.1 (toAlbert X).2.2.2)) := dot_octConjR_mul_cyc _ _ _
      rw [h1, h2, dotProduct_comm (toAlbert X).2.1 u]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have h1 : dotProduct (octConjR (octMulR (toAlbert X).2.2.2 u)) (toAlbert Y).2.2.1 = dotProduct u (octConjR (octMulR (toAlbert Y).2.2.1 (toAlbert X).2.2.2)) := by rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
      have h2 : dotProduct (toAlbert X).2.2.1 (octConjR (octMulR (toAlbert Y).2.2.2 u)) = dotProduct u (octConjR (octMulR (toAlbert X).2.2.1 (toAlbert Y).2.2.2)) := by rw [dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
      rw [h1, h2, dotProduct_comm (toAlbert X).2.1 u]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, octMulR_smul_left, octMulR_smul_right, octMulR_neg_right, octConjR_smul, octConjR_neg, hcA, hcB, smul_add, smul_neg, smul_smul, hsc]
    have hA2 := octMulR_right_alt (toAlbert Y).2.2.1 (toAlbert X).2.2.1 u; have hA3 := octMulR_left_alt (toAlbert Y).2.2.2 (toAlbert X).2.2.2 u
    ext i; have h2i := congrFun hA2 i; have h3i := congrFun hA3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_comm (toAlbert Y).2.2.1, dotProduct_comm (toAlbert Y).2.2.2] at h2i h3i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val, neg_smul, octMulR_add_left, octMulR_smul_left, octMulR_smul_right, octMulR_neg_left, octConjR_add, octConjR_smul, octConjR_neg, hcB, smul_add, smul_neg, smul_smul, hsc, hsc']
    have hA1 := octMulR_left_alt u (toAlbert Y).2.1 (toAlbert X).2.2.1; have hA2 := octMulR_left_alt u (toAlbert X).2.1 (toAlbert Y).2.2.1
    ext i; have h1i := congrFun hA1 i; have h2i := congrFun hA2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i h2i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, octMulR_add_right, octMulR_smul_left, octMulR_smul_right, octConjR_add, octConjR_smul, hcA, smul_add, smul_neg, smul_smul, hsc, hsc'']
    have hA1 := octMulR_right_alt u (toAlbert Y).2.1 (toAlbert X).2.2.2; have hA2 := octMulR_right_alt u (toAlbert X).2.1 (toAlbert Y).2.2.2
    ext i; have h1i := congrFun hA1 i; have h2i := congrFun hA2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i h2i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; linarith

def f4D1 : OctR →ₗ[ℝ] F4LieAlg where
  toFun u := ⟨f4D1Mat u, f4D1Mat_isDeriv u⟩
  map_add' u v := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert (f4D1Mat (u + v) *ᵥ Pi.single j 1) = toAlbert ((f4D1Mat u + f4D1Mat v) *ᵥ Pi.single j 1)
    simp only [Matrix.add_mulVec, f4D1Mat_mulVec, f4D1Act, toAlbert_add, toAlbert_ofAlbert]
    refine Prod.ext (funext fun k => by fin_cases k <;> (simp [add_dotProduct]; try ring))
      (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp [octMulR_add_right, octConjR_add]; ring) (by ext i; simp [octMulR_add_left, octConjR_add]; ring)))
  map_smul' c u := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert (f4D1Mat (c • u) *ᵥ Pi.single j 1) = toAlbert ((c • f4D1Mat u) *ᵥ Pi.single j 1)
    simp only [Matrix.smul_mulVec, f4D1Mat_mulVec, f4D1Act, toAlbert_smul, toAlbert_ofAlbert]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [smul_dotProduct])
      (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp [octMulR_smul_right, octConjR_smul]; ring) (by ext i; simp [octMulR_smul_left, octConjR_smul]; ring)))

def s3Rho : CompactF4 := s3ToF4 (Equiv.swap 0 1 * Equiv.swap 1 2)
private def f4AdLM (g : CompactF4) : F4LieAlg →ₗ[ℝ] F4LieAlg where
  toFun := f4AdAct g; map_add' := f4AdAct_add g; map_smul' := f4AdAct_smul g
def f4D2 : OctR →ₗ[ℝ] F4LieAlg := f4AdLM s3Rho ∘ₗ f4D1
def f4D3 : OctR →ₗ[ℝ] F4LieAlg := f4AdLM s3Rho ∘ₗ f4D2
lemma f4D1_mulVec (u : OctR) (X : Vec27R) : (f4D1 u).1 *ᵥ X = f4D1Act u X := f4D1Mat_mulVec u X

lemma s3Rho_act (X : Vec27R) :
    toAlbert (s3Rho.1.1 *ᵥ X) = (![(toAlbert X).1 2, (toAlbert X).1 0, (toAlbert X).1 1], (toAlbert X).2.2.2, (toAlbert X).2.1, (toAlbert X).2.2.1) := by
  have hρ : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 ∧ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
  rw [s3Rho, s3ToF4_act]; change toAlbert (ofAlbert _) = _; rw [toAlbert_ofAlbert]
  simp only [hρ.1, ↓reduceIte, id_eq, hρ.2.1, hρ.2.2.1, hρ.2.2.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [hρ.2.1, hρ.2.2.1, hρ.2.2.2]) rfl

lemma s3Rho_t_act (X : Vec27R) :
    toAlbert (s3Rho.1.1ᵀ *ᵥ X) = (![(toAlbert X).1 1, (toAlbert X).1 2, (toAlbert X).1 0], (toAlbert X).2.2.1, (toAlbert X).2.2.2, (toAlbert X).2.1) := by
  have h := s3Rho_act (s3Rho.1.1ᵀ *ᵥ X); rw [Matrix.mulVec_mulVec, orth_mul_t s3Rho.1, Matrix.one_mulVec] at h
  exact Prod.ext (funext fun k => by fin_cases k; exact (congrFun (congrArg Prod.fst h) 1).symm; exact (congrFun (congrArg Prod.fst h) 2).symm; exact (congrFun (congrArg Prod.fst h) 0).symm)
    (Prod.ext (congrArg (fun a : AlbertR => a.2.2.1) h).symm (Prod.ext (congrArg (fun a : AlbertR => a.2.2.2) h).symm (congrArg (fun a : AlbertR => a.2.1) h).symm))

lemma f4D2_mulVec (u : OctR) (X : Vec27R) :
    toAlbert ((f4D2 u).1 *ᵥ X) = (![dotProduct u (toAlbert X).2.2.1, 0, -dotProduct u (toAlbert X).2.2.1],
      -(2 * albertScale) • octConjR (octMulR u (toAlbert X).2.2.2), ((toAlbert X).1 2 - (toAlbert X).1 0) • u, (2 * albertScale) • octConjR (octMulR (toAlbert X).2.1 u)) := by
  change toAlbert ((s3Rho.1.1 * (f4D1 u).1 * s3Rho.1.1ᵀ) *ᵥ X) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, s3Rho_act, f4D1_mulVec]
  simp only [f4D1Act, toAlbert_ofAlbert, s3Rho_t_act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

lemma f4D3_mulVec (u : OctR) (X : Vec27R) :
    toAlbert ((f4D3 u).1 *ᵥ X) = (![-dotProduct u (toAlbert X).2.2.2, dotProduct u (toAlbert X).2.2.2, 0],
      (2 * albertScale) • octConjR (octMulR (toAlbert X).2.2.1 u), -(2 * albertScale) • octConjR (octMulR u (toAlbert X).2.1), ((toAlbert X).1 0 - (toAlbert X).1 1) • u) := by
  change toAlbert ((s3Rho.1.1 * (f4D2 u).1 * s3Rho.1.1ᵀ) *ᵥ X) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, s3Rho_act, f4D2_mulVec, s3Rho_t_act]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Explicit linear parametrization `so(8) ⊕ 𝕆₁ ⊕ 𝕆₂ ⊕ 𝕆₃ → F4LieAlg`. -/
def f4ParamMap : F4ParamR →ₗ[ℝ] F4LieAlg where
  toFun p := f4D0 p.1 + f4D1 p.2.1 + f4D2 p.2.2.1 + f4D3 p.2.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]

private lemma single_albertEquiv_eq :
    (∀ k : Fin 3, Pi.single (albertEquiv (Sum.inl k)) (1 : ℝ) = albertE k) ∧
    (∀ i : Fin 8, Pi.single (albertEquiv (Sum.inr (Sum.inl i))) (1 : ℝ) = albertOff1 (Pi.single i 1)) ∧
    (∀ i : Fin 8, Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) (1 : ℝ) = albertOff2 (Pi.single i 1)) ∧
    (∀ i : Fin 8, Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) (1 : ℝ) = albertOff3 (Pi.single i 1)) := by
  refine ⟨fun k => albert_ext ?_, fun i => albert_ext ?_, fun i => albert_ext ?_, fun i => albert_ext ?_⟩ <;>
    (simp only [albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert];
     exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
       (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply]))))

private lemma f4LieAlg_mulVec_E (D : F4LieAlg) (k : Fin 3) :
    (toAlbert (D.1 *ᵥ albertE k)).1 = 0 ∧ (k = 0 → (toAlbert (D.1 *ᵥ albertE 0)).2.1 = 0) ∧
    (k = 1 → (toAlbert (D.1 *ᵥ albertE 1)).2.2.1 = 0) ∧ (k = 2 → (toAlbert (D.1 *ᵥ albertE 2)).2.2.2 = 0) := by
  have hEk (m : Fin 3) : toAlbert (D.1 *ᵥ albertE m) = toAlbert (albertMul (albertE m) (D.1 *ᵥ albertE m) + albertMul (albertE m) (D.1 *ᵥ albertE m)) := by
    have h := D.2 (albertE m) (albertE m); rw [(albertE_mem_cayleyPlane m).1, albertMul_comm _ (albertE m)] at h; exact congrArg toAlbert h
  fin_cases k
  · have ha := hEk 0; simp only [toAlbert_add, albertMul, albertE, toAlbert_ofAlbert, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero] at ha
    refine ⟨funext fun j => by have hj := congrFun (congrArg Prod.fst ha) j; fin_cases j <;> (simp [albertE] at hj ⊢; linarith),
      fun _ => funext fun i => by have hi := congrFun (congrArg (fun a : AlbertR => a.2.1) ha) i; simp [albertE] at hi ⊢; linarith,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · have ha := hEk 1; simp only [toAlbert_add, albertMul, albertE, toAlbert_ofAlbert, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero] at ha
    refine ⟨funext fun j => by have hj := congrFun (congrArg Prod.fst ha) j; fin_cases j <;> (simp [albertE] at hj ⊢; linarith),
      fun h => absurd h (by decide),
      fun _ => funext fun i => by have hi := congrFun (congrArg (fun a : AlbertR => a.2.2.1) ha) i; simp [albertE] at hi ⊢; linarith,
      fun h => absurd h (by decide)⟩
  · have ha := hEk 2; simp only [toAlbert_add, albertMul, albertE, toAlbert_ofAlbert, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero] at ha
    refine ⟨funext fun j => by have hj := congrFun (congrArg Prod.fst ha) j; fin_cases j <;> (simp [albertE] at hj ⊢; linarith),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => funext fun i => by have hi := congrFun (congrArg (fun a : AlbertR => a.2.2.2) ha) i; simp [albertE] at hi ⊢; linarith⟩

private lemma f4LieAlg_stab_off1 (D : F4LieAlg) (hE : ∀ k : Fin 3, D.1 *ᵥ albertE k = 0) (x : OctR) :
    D.1 *ᵥ albertOff1 x = albertOff1 (toAlbert (D.1 *ᵥ albertOff1 x)).2.1 := albert_ext <| by
  have hpeirce (k : Fin 3) (X : Vec27R) : D.1 *ᵥ albertMul (albertE k) X = albertMul (albertE k) (D.1 *ᵥ X) := by
    rw [D.2, hE k, show albertMul 0 X = 0 by simpa using albertMul_smul_left 0 0 X, zero_add]
  have h0 : albertMul (albertE 0) (D.1 *ᵥ albertOff1 x) = 0 := by
    rw [← hpeirce 0, show albertMul (albertE 0) (albertOff1 x) = 0 from albert_ext <| by
      simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, toAlbert_zero, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp), Matrix.mulVec_zero]
  have h1 : albertMul (albertE 1) (D.1 *ᵥ albertOff1 x) = (1 / 2 : ℝ) • (D.1 *ᵥ albertOff1 x) := by
    rw [← hpeirce 1, show albertMul (albertE 1) (albertOff1 x) = (1 / 2 : ℝ) • albertOff1 x from albert_ext <| by
      simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, toAlbert_smul, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by ext i; simp) (by simp)), Matrix.mulVec_smul]
  have ha0 := congrArg toAlbert h0; have ha1 := congrArg toAlbert h1
  simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_zero, toAlbert_smul, zero_dotProduct, add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero] at ha0 ha1
  conv_rhs => rw [albertOff1, toAlbert_ofAlbert]
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext ?_ ?_))
  · fin_cases k
    · simpa using congrFun (congrArg Prod.fst ha0) 0
    · have h := congrFun (congrArg Prod.fst ha1) 1; simp at h ⊢; linarith
    · have h := congrFun (congrArg Prod.fst ha1) 2; simp at h ⊢; linarith
  · funext i; have h := congrFun (congrArg (fun a : AlbertR => a.2.2.1) ha0) i; simp at h ⊢; linarith
  · funext i; have h := congrFun (congrArg (fun a : AlbertR => a.2.2.2) ha0) i; simp at h ⊢; linarith

private lemma f4LieAlg_of_kill_E (D' : F4LieAlg) (hD'_Ek : ∀ k : Fin 3, D'.1 *ᵥ albertE k = 0) :
    ∃ A : SO8R, D' = f4D0 A := by
  have hrotE (X : F4LieAlg) (hX : ∀ k, X.1 *ᵥ albertE k = 0) (k : Fin 3) : (f4AdAct s3Rho X).1 *ᵥ albertE k = 0 := by
    let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    change (s3Rho.1.1 * X.1 * s3Rho.1.1ᵀ) *ᵥ albertE k = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show s3Rho.1.1ᵀ *ᵥ albertE k = albertE (ρ.symm k) from albert_ext <| by
        rw [s3Rho_t_act]
        have h0 : ρ.symm 0 = 2 := by decide
        have h1 : ρ.symm 1 = 0 := by decide
        have h2 : ρ.symm 2 = 1 := by decide
        fin_cases k
        · change (![(toAlbert (albertE 0)).1 1, (toAlbert (albertE 0)).1 2, (toAlbert (albertE 0)).1 0], (toAlbert (albertE 0)).2.2.1, (toAlbert (albertE 0)).2.2.2, (toAlbert (albertE 0)).2.1) = toAlbert (albertE (ρ.symm 0))
          rw [h0]; simp only [albertE, toAlbert_ofAlbert]; exact Prod.ext (funext fun j => by fin_cases j <;> simp) rfl
        · change (![(toAlbert (albertE 1)).1 1, (toAlbert (albertE 1)).1 2, (toAlbert (albertE 1)).1 0], (toAlbert (albertE 1)).2.2.1, (toAlbert (albertE 1)).2.2.2, (toAlbert (albertE 1)).2.1) = toAlbert (albertE (ρ.symm 1))
          rw [h1]; simp only [albertE, toAlbert_ofAlbert]; exact Prod.ext (funext fun j => by fin_cases j <;> simp) rfl
        · change (![(toAlbert (albertE 2)).1 1, (toAlbert (albertE 2)).1 2, (toAlbert (albertE 2)).1 0], (toAlbert (albertE 2)).2.2.1, (toAlbert (albertE 2)).2.2.2, (toAlbert (albertE 2)).2.1) = toAlbert (albertE (ρ.symm 2))
          rw [h2]; simp only [albertE, toAlbert_ofAlbert]; exact Prod.ext (funext fun j => by fin_cases j <;> simp) rfl,
      hX, Matrix.mulVec_zero]
  have hoff1 := f4LieAlg_stab_off1 D' hD'_Ek
  have hoff2 (y : OctR) : D'.1 *ᵥ albertOff2 y = albertOff2 (toAlbert (D'.1 *ᵥ albertOff2 y)).2.2.1 := by
    have h := congrArg (fun Z => s3Rho.1.1 *ᵥ Z) (f4LieAlg_stab_off1 (f4AdAct s3Rho⁻¹ D') (by
      have h3 : s3Rho⁻¹ = s3Rho * s3Rho := by rw [s3Rho, ← map_inv, ← map_mul]; congr 1; decide
      rw [h3, f4AdAct_mul]; exact hrotE _ (hrotE D' hD'_Ek)) y)
    have hinv (Z : Vec27R) : s3Rho.1.1 *ᵥ ((f4AdAct s3Rho⁻¹ D').1 *ᵥ Z) = D'.1 *ᵥ (s3Rho.1.1 *ᵥ Z) := by
      change s3Rho.1.1 *ᵥ ((s3Rho.1.1ᵀ * D'.1 * s3Rho.1.1) *ᵥ Z) = _; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, orth_mul_t s3Rho.1, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [hinv, show s3Rho.1.1 *ᵥ albertOff1 y = albertOff2 y from albert_ext (by simp [s3Rho_act, albertOff1, albertOff2])] at h
    rw [h]; exact albert_ext (by simp [s3Rho_act, albertOff1, albertOff2])
  have hoff3 (z : OctR) : D'.1 *ᵥ albertOff3 z = albertOff3 (toAlbert (D'.1 *ᵥ albertOff3 z)).2.2.2 := by
    have h := congrArg (fun Z => s3Rho.1.1ᵀ *ᵥ Z) (f4LieAlg_stab_off1 (f4AdAct s3Rho D') (hrotE D' hD'_Ek) z)
    have hinv (Z : Vec27R) : s3Rho.1.1ᵀ *ᵥ ((f4AdAct s3Rho D').1 *ᵥ Z) = D'.1 *ᵥ (s3Rho.1.1ᵀ *ᵥ Z) := by
      change s3Rho.1.1ᵀ *ᵥ ((s3Rho.1.1 * D'.1 * s3Rho.1.1ᵀ) *ᵥ Z) = _; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, orth_t_mul s3Rho.1, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [hinv, show s3Rho.1.1ᵀ *ᵥ albertOff1 z = albertOff3 z from albert_ext (by simp [s3Rho_t_act, albertOff1, albertOff3])] at h
    rw [h]; exact albert_ext (by simp [s3Rho_t_act, albertOff1, albertOff3])
  let A₁ : Mat8R := Matrix.of fun i j => D'.1 (albertEquiv (Sum.inr (Sum.inl i))) (albertEquiv (Sum.inr (Sum.inl j)))
  let A₂ : Mat8R := Matrix.of fun i j => D'.1 (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) (albertEquiv (Sum.inr (Sum.inr (Sum.inl j))))
  let A₃ : Mat8R := Matrix.of fun i j => D'.1 (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) (albertEquiv (Sum.inr (Sum.inr (Sum.inr j))))
  have hD'_blk : D'.1 = blockAlbertMat 0 A₁ A₂ A₃ := Matrix.ext_of_mulVec_single fun idx => by
    have hsingle (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) : D'.1 *ᵥ Pi.single (albertEquiv s) (1 : ℝ) = blockAlbertMat 0 A₁ A₂ A₃ *ᵥ Pi.single (albertEquiv s) 1 := by
      rcases s with k | i | i | i
      · rw [single_albertEquiv_eq.1 k, hD'_Ek k]
        exact (albert_ext <| by rw [toAlbert_blockAlbertMat_mulVec, albertE, toAlbert_ofAlbert, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]; rfl).symm
      · rw [single_albertEquiv_eq.2.1 i, hoff1]; exact albert_ext <| by
          rw [toAlbert_blockAlbertMat_mulVec, albertOff1, albertOff1, toAlbert_ofAlbert, toAlbert_ofAlbert, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero]
          exact Prod.ext rfl (Prod.ext (funext fun j => by
            have hmv : (D'.1 *ᵥ albertOff1 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inl j))) = A₁ j i := by rw [← single_albertEquiv_eq.2.1 i, Matrix.mulVec_single_one]; rfl
            change (D'.1 *ᵥ albertOff1 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inl j))) = (A₁ *ᵥ Pi.single i 1) j; rw [Matrix.mulVec_single_one]; exact hmv) rfl)
      · rw [single_albertEquiv_eq.2.2.1 i, hoff2]; exact albert_ext <| by
          rw [toAlbert_blockAlbertMat_mulVec, albertOff2, albertOff2, toAlbert_ofAlbert, toAlbert_ofAlbert, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => by
            have hmv : (D'.1 *ᵥ albertOff2 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inr (Sum.inl j)))) = A₂ j i := by rw [← single_albertEquiv_eq.2.2.1 i, Matrix.mulVec_single_one]; rfl
            change (D'.1 *ᵥ albertOff2 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inr (Sum.inl j)))) = (A₂ *ᵥ Pi.single i 1) j; rw [Matrix.mulVec_single_one]; exact hmv) rfl))
      · rw [single_albertEquiv_eq.2.2.2 i, hoff3]; exact albert_ext <| by
          rw [toAlbert_blockAlbertMat_mulVec, albertOff3, albertOff3, toAlbert_ofAlbert, toAlbert_ofAlbert, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => by
            have hmv : (D'.1 *ᵥ albertOff3 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inr (Sum.inr j)))) = A₃ j i := by rw [← single_albertEquiv_eq.2.2.2 i, Matrix.mulVec_single_one]; rfl
            change (D'.1 *ᵥ albertOff3 (Pi.single i 1)) (albertEquiv (Sum.inr (Sum.inr (Sum.inr j)))) = (A₃ *ᵥ Pi.single i 1) j; rw [Matrix.mulVec_single_one]; exact hmv)))
    simpa using hsingle (albertEquiv.symm idx)
  have hA1_so : A₁ ∈ SO8R := (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by
    ext i j; have h := congrArg (fun X => (toAlbert X).1 1) (D'.2 (albertOff1 (Pi.single i 1)) (albertOff1 (Pi.single j 1)))
    rw [hD'_blk] at h; simp only [toAlbert_blockAlbertMat_mulVec, albertMul, albertOff1, toAlbert_ofAlbert, toAlbert_add, Matrix.zero_mulVec,
      Matrix.mulVec_zero, dotProduct_zero, zero_add, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.zero_apply,
      Matrix.mulVec_single_one, single_dotProduct, dotProduct_single, mul_one, one_mul, Matrix.col_apply] at h; simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith
  have hA2_so : A₂ ∈ SO8R := (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by
    ext i j; have h := congrArg (fun X => (toAlbert X).1 2) (D'.2 (albertOff2 (Pi.single i 1)) (albertOff2 (Pi.single j 1)))
    rw [hD'_blk] at h; simp only [toAlbert_blockAlbertMat_mulVec, albertMul, albertOff2, toAlbert_ofAlbert, toAlbert_add, Matrix.zero_mulVec,
      Matrix.mulVec_zero, dotProduct_zero, zero_add, add_zero, Matrix.cons_val, Pi.add_apply, Pi.zero_apply,
      Matrix.mulVec_single_one, single_dotProduct, dotProduct_single, mul_one, one_mul, Matrix.col_apply] at h; simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith
  have hA3_so : A₃ ∈ SO8R := (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by
    ext i j; have h := congrArg (fun X => (toAlbert X).1 0) (D'.2 (albertOff3 (Pi.single i 1)) (albertOff3 (Pi.single j 1)))
    rw [hD'_blk] at h; simp only [toAlbert_blockAlbertMat_mulVec, albertMul, albertOff3, toAlbert_ofAlbert, toAlbert_add, Matrix.zero_mulVec,
      Matrix.mulVec_zero, dotProduct_zero, zero_add, add_zero, Matrix.cons_val_zero, Pi.add_apply, Pi.zero_apply,
      Matrix.mulVec_single_one, single_dotProduct, dotProduct_single, mul_one, one_mul, Matrix.col_apply] at h; simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith
  have htri : ∀ b c : OctR, A₁ *ᵥ octConjR (octMulR b c) = octConjR (octMulR (A₂ *ᵥ b) c) + octConjR (octMulR b (A₃ *ᵥ c)) := fun b c => by
    have h := congrArg (fun X => (toAlbert X).2.1) (D'.2 (albertOff2 b) (albertOff3 c))
    rw [hD'_blk] at h
    simp only [toAlbert_blockAlbertMat_mulVec, albertMul, albertOff2, albertOff3, toAlbert_ofAlbert, toAlbert_add, Pi.zero_apply,
      Matrix.mulVec_zero, Matrix.mulVec_smul, zero_add, add_zero, zero_div, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, ← smul_add] at h
    exact smul_right_injective OctR (by unfold albertScale; positivity : albertScale ≠ 0) h
  obtain ⟨h2, h3⟩ := triality_eq_of_conj_R ⟨A₁, hA1_so⟩ ⟨A₂, hA2_so⟩ ⟨A₃, hA3_so⟩ htri
  exact ⟨⟨A₁, hA1_so⟩, Subtype.ext <| by change D'.1 = blockAlbertMat 0 A₁ (tauLR ⟨A₁, hA1_so⟩).1 (tauRR ⟨A₁, hA1_so⟩).1; rw [h2, h3, hD'_blk]⟩

theorem f4ParamMap_bijective : Function.Bijective f4ParamMap := by
  have hE1 (A : SO8R) (u₁ u₂ u₃ : OctR) : (toAlbert ((f4ParamMap (A, u₁, u₂, u₃)).1 *ᵥ albertE 1)).2.1 = u₁ := by
    change (toAlbert (((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1) *ᵥ albertE 1)).2.1 = u₁
    simp [Matrix.add_mulVec, toAlbert_add, f4D0, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE]
  have hE2 (A : SO8R) (u₁ u₂ u₃ : OctR) : (toAlbert ((f4ParamMap (A, u₁, u₂, u₃)).1 *ᵥ albertE 2)).2.2.1 = u₂ := by
    change (toAlbert (((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1) *ᵥ albertE 2)).2.2.1 = u₂
    simp [Matrix.add_mulVec, toAlbert_add, f4D0, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE]
  have hE0 (A : SO8R) (u₁ u₂ u₃ : OctR) : (toAlbert ((f4ParamMap (A, u₁, u₂, u₃)).1 *ᵥ albertE 0)).2.2.2 = u₃ := by
    change (toAlbert (((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1) *ᵥ albertE 0)).2.2.2 = u₃
    simp [Matrix.add_mulVec, toAlbert_add, f4D0, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE]
  refine ⟨fun p q hpq => ?_, fun D => ?_⟩
  · rcases p with ⟨A, u₁, u₂, u₃⟩; rcases q with ⟨B, v₁, v₂, v₃⟩
    have hu1 : u₁ = v₁ := by rw [← hE1 A u₁ u₂ u₃, ← hE1 B v₁ v₂ v₃, hpq]
    have hu2 : u₂ = v₂ := by rw [← hE2 A u₁ u₂ u₃, ← hE2 B v₁ v₂ v₃, hpq]
    have hu3 : u₃ = v₃ := by rw [← hE0 A u₁ u₂ u₃, ← hE0 B v₁ v₂ v₃, hpq]
    subst hu1 hu2 hu3
    have hAB : f4D0 A = f4D0 B := by simpa [f4ParamMap] using congrArg (fun X => X - f4D1 u₁ - f4D2 u₂ - f4D3 u₃) hpq
    have hA : A = B := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      simpa [f4D0, toAlbert_blockAlbertMat_mulVec, albertOff1] using congrArg (fun X : F4LieAlg => (toAlbert (X.1 *ᵥ albertOff1 (Pi.single j 1))).2.1) hAB
    rw [hA]
  · let u₁ : OctR := (toAlbert (D.1 *ᵥ albertE 1)).2.1; let u₂ : OctR := (toAlbert (D.1 *ᵥ albertE 2)).2.2.1; let u₃ : OctR := (toAlbert (D.1 *ᵥ albertE 0)).2.2.2
    let D' : F4LieAlg := D - f4D1 u₁ - f4D2 u₂ - f4D3 u₃
    have hsumE : albertE 0 + albertE 1 + albertE 2 = albertOne := albert_ext <| Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbert_add, albertE, albertOne]) (by simp [toAlbert_add, albertE, albertOne])
    have hD'_E1_21 : (toAlbert (D'.1 *ᵥ albertE 1)).2.1 = 0 := by
      change (toAlbert ((D.1 - (f4D1 u₁).1 - (f4D2 u₂).1 - (f4D3 u₃).1) *ᵥ albertE 1)).2.1 = 0
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
      simp only [sub_eq_add_neg, toAlbert_add, toAlbert_neg, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec]
      simp [u₁, albertE]
    have hD'_E2_221 : (toAlbert (D'.1 *ᵥ albertE 2)).2.2.1 = 0 := by
      change (toAlbert ((D.1 - (f4D1 u₁).1 - (f4D2 u₂).1 - (f4D3 u₃).1) *ᵥ albertE 2)).2.2.1 = 0
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
      simp only [sub_eq_add_neg, toAlbert_add, toAlbert_neg, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec]
      simp [u₂, albertE]
    have hD'_E0_222 : (toAlbert (D'.1 *ᵥ albertE 0)).2.2.2 = 0 := by
      change (toAlbert ((D.1 - (f4D1 u₁).1 - (f4D2 u₂).1 - (f4D3 u₃).1) *ᵥ albertE 0)).2.2.2 = 0
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
      simp only [sub_eq_add_neg, toAlbert_add, toAlbert_neg, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec]
      simp [u₃, albertE]
    have hsumD' : D'.1 *ᵥ albertE 0 + D'.1 *ᵥ albertE 1 + D'.1 *ᵥ albertE 2 = 0 := by rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, hsumE, f4LieAlg_mulVec_one]
    have hD'_E0 : D'.1 *ᵥ albertE 0 = 0 := albert_ext <| Prod.ext (f4LieAlg_mulVec_E D' 0).1 <| Prod.ext ((f4LieAlg_mulVec_E D' 0).2.1 rfl) <| Prod.ext (by
      have h := congrArg (fun X => (toAlbert X).2.2.1) hsumD'; simp only [toAlbert_add, (f4LieAlg_mulVec_E D' 1).2.2.1 rfl, hD'_E2_221, add_zero, toAlbert_zero] at h; exact h) hD'_E0_222
    have hD'_E1 : D'.1 *ᵥ albertE 1 = 0 := albert_ext <| Prod.ext (f4LieAlg_mulVec_E D' 1).1 <| Prod.ext hD'_E1_21 <| Prod.ext ((f4LieAlg_mulVec_E D' 1).2.2.1 rfl) (by
      have h := congrArg (fun X => (toAlbert X).2.2.2) hsumD'; simp only [toAlbert_add, hD'_E0_222, (f4LieAlg_mulVec_E D' 2).2.2.2 rfl, zero_add, add_zero, toAlbert_zero] at h; exact h)
    have hD'_E2 : D'.1 *ᵥ albertE 2 = 0 := by rw [hD'_E0, hD'_E1, zero_add, zero_add] at hsumD'; exact hsumD'
    have hD'_Ek (k : Fin 3) : D'.1 *ᵥ albertE k = 0 := by fin_cases k; exact hD'_E0; exact hD'_E1; exact hD'_E2
    obtain ⟨A, hA⟩ := f4LieAlg_of_kill_E D' hD'_Ek
    refine ⟨(A, u₁, u₂, u₃), ?_⟩
    change f4D0 A + f4D1 u₁ + f4D2 u₂ + f4D3 u₃ = D; rw [← hA]; dsimp only [D']; abel

/-- Linear equivalence `so(8) ⊕ 𝕆₁ ⊕ 𝕆₂ ⊕ 𝕆₃ ≃ₗ[ℝ] F4LieAlg`. -/
def f4ParamEquiv : F4ParamR ≃ₗ[ℝ] F4LieAlg := LinearEquiv.ofBijective f4ParamMap f4ParamMap_bijective

abbrev UpperPair8 := { p : Fin 8 × Fin 8 // p.1 < p.2 }

def so8ToUpper : SO8R ≃ₗ[ℝ] (UpperPair8 → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨Matrix.of fun i j => if h : i < j then v ⟨(i, j), h⟩ else if h' : j < i then -v ⟨(j, i), h'⟩ else 0,
    (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by
      ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr (le_of_lt h)]
      · simp
      · simp [h, not_lt.mpr (le_of_lt h)]⟩
  left_inv A := Subtype.ext <| by
    have hanti (i j : Fin 8) : A.1 j i = -A.1 i j := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M i j) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp A.2)
    ext i j; simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp; linarith [hanti i i]
    · simp [h, not_lt.mpr (le_of_lt h), hanti i j]
  right_inv v := funext fun ⟨⟨i, j⟩, h⟩ => by simp [h]

theorem card_upperPair8 : Fintype.card UpperPair8 = 28 := by
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hswap : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1).card = (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card :=
    Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
  have hdiag : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 = p.2).card = 8 := by
    rw [← Fintype.card_fin 8]
    exact Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
      (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hdisj2 : Disjoint ((Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1))
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 = p.2) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> exact ne_of_lt h (by simp [hp2])
  have hunion : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1) ∪
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 = p.2) = Finset.univ := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)
  have htot : (Finset.univ : Finset (Fin 8 × Fin 8)).card = 64 := by simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj, hswap, hdiag] at htot
  rw [Fintype.card_subtype]; omega

theorem so8R_finrank : Module.finrank ℝ SO8R = 28 := by
  rw [so8ToUpper.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one, card_upperPair8]

/-- **Exact Dimension of `F4LieAlg = Der(J₃(𝕆))`:** `dim_ℝ(f₄) = 52 = 28 + 8 + 8 + 8`. -/
theorem f4LieAlg_finrank : Module.finrank ℝ F4LieAlg = 52 := by
  rw [← f4ParamEquiv.finrank_eq]; simp only [F4ParamR, Module.finrank_prod, so8R_finrank, Module.finrank_pi, Fintype.card_fin]

/-- **Automatic Skew-Symmetry:** every derivation `D ∈ Der(J₃(𝕆))` lies in `so(27)` (`Dᵀ = -D`). -/
theorem f4LieAlg_skew (D : F4LieAlg) : D.1ᵀ = -D.1 := by
  obtain ⟨⟨A, u₁, u₂, u₃⟩, rfl⟩ := f4ParamEquiv.surjective D
  have h0 : (f4D0 A).1ᵀ = -(f4D0 A).1 := by
    change (blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1)ᵀ = -blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1
    rw [blockAlbertMat_transpose, Matrix.transpose_zero, (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp A.2,
      (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp (tauLR A).2, (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp (tauRR A).2]
    exact Matrix.ext_of_mulVec_single fun j => albert_ext <| by
      rw [Matrix.neg_mulVec, toAlbert_neg, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec]; simp [Matrix.neg_mulVec]
  have h1 : (f4D1 u₁).1ᵀ = -(f4D1 u₁).1 := f4D1Mat_skew u₁
  have hconj (X : F4LieAlg) (hX : X.1ᵀ = -X.1) : (f4AdAct s3Rho X).1ᵀ = -(f4AdAct s3Rho X).1 := by
    change (s3Rho.1.1 * X.1 * s3Rho.1.1ᵀ)ᵀ = -(s3Rho.1.1 * X.1 * s3Rho.1.1ᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have h2 : (f4D2 u₂).1ᵀ = -(f4D2 u₂).1 := hconj _ (f4D1Mat_skew u₂)
  have h3 : (f4D3 u₃).1ᵀ = -(f4D3 u₃).1 := hconj _ (hconj _ (f4D1Mat_skew u₃))
  change ((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1)ᵀ = -((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1)
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, h0, h1, h2, h3]; abel

/-- **Automatic Tracelessness:** every derivation `D ∈ Der(J₃(𝕆))` maps `J₃(𝕆)` into `J₃⁰(𝕆)`. -/
theorem f4LieAlg_trace_zero (D : F4LieAlg) (X : Vec27R) : albertTrace (D.1 *ᵥ X) = 0 := by
  rw [albertTrace_eq_dot, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, f4LieAlg_skew D,
    Matrix.neg_mulVec, f4LieAlg_mulVec_one D, neg_zero, zero_dotProduct]

/-! ### 3. Exact 27D Trace Form on `F4LieAlg` (`Tr₂₇(D * D')`) -/

private lemma trace_eq_albert_diag (M : Mat27R) :
    M.trace = (∑ k : Fin 3, (toAlbert (M *ᵥ albertE k)).1 k) + (∑ i : Fin 8, (toAlbert (M *ᵥ albertOff1 (Pi.single i 1))).2.1 i) +
      (∑ i : Fin 8, (toAlbert (M *ᵥ albertOff2 (Pi.single i 1))).2.2.1 i) + (∑ i : Fin 8, (toAlbert (M *ᵥ albertOff3 (Pi.single i 1))).2.2.2 i) := by
  unfold Matrix.trace Matrix.diag; rw [← Equiv.sum_comp albertEquiv]; simp only [Fintype.sum_sum_type, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [← single_albertEquiv_eq.1 k]; simp [toAlbert]
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← single_albertEquiv_eq.2.1 i]; simp [toAlbert]
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [← single_albertEquiv_eq.2.2.1 i]; simp [toAlbert]
      · exact Finset.sum_congr rfl fun i _ => by rw [← single_albertEquiv_eq.2.2.2 i]; simp [toAlbert]

lemma trace_f4AdAct_mul (g : CompactF4) (X Y : F4LieAlg) : ((f4AdAct g X).1 * (f4AdAct g Y).1).trace = (X.1 * Y.1).trace := by
  change ((g.1.1 * X.1 * g.1.1ᵀ) * (g.1.1 * Y.1 * g.1.1ᵀ)).trace = _
  rw [show (g.1.1 * X.1 * g.1.1ᵀ) * (g.1.1 * Y.1 * g.1.1ᵀ) = g.1.1 * (X.1 * Y.1) * g.1.1ᵀ by
    calc _ = g.1.1 * X.1 * (g.1.1ᵀ * g.1.1) * Y.1 * g.1.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [orth_t_mul g.1, Matrix.mul_one]; simp only [Matrix.mul_assoc], Matrix.trace_mul_cycle, orth_t_mul g.1, Matrix.one_mul]

private lemma trace_f4D1_mul (u v : OctR) : ((f4D1 u).1 * (f4D1 v).1).trace = -12 * dotProduct u v := by
  have hsc : (2 * albertScale) * (2 * albertScale) = (1 / 2 : ℝ) := by unfold albertScale; have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); nlinarith
  have hsc2 : -(2 * albertScale) * (2 * albertScale) = -(1 / 2 : ℝ) := by linarith
  rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D1_mulVec]
  have hE : ∑ k : Fin 3, (toAlbert (f4D1Act u (f4D1Act v (albertE k)))).1 k = -2 * dotProduct u v := by rw [Fin.sum_univ_three]; simp [f4D1Act, albertE]; ring
  have hO1 : ∑ i : Fin 8, (toAlbert (f4D1Act u (f4D1Act v (albertOff1 (Pi.single i 1))))).2.1 i = -2 * dotProduct u v := by
    have hterm (i : Fin 8) : (toAlbert (f4D1Act u (f4D1Act v (albertOff1 (Pi.single i 1))))).2.1 i = -2 * (u i * v i) := by
      simp [f4D1Act, albertOff1, dotProduct_single]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hO2 : ∑ i : Fin 8, (toAlbert (f4D1Act u (f4D1Act v (albertOff2 (Pi.single i 1))))).2.2.1 i = -4 * dotProduct u v := by
    have ht : ∑ i : Fin 8, (octL_R (octConjR u) * octL_R v) i i = 8 * dotProduct u v := (octL_R_alt_tr u v).2
    have hterm (i : Fin 8) : (toAlbert (f4D1Act u (f4D1Act v (albertOff2 (Pi.single i 1))))).2.2.1 i = -(1 / 2 : ℝ) * (octL_R (octConjR u) * octL_R v) i i := by
      simp only [f4D1Act, albertOff2, toAlbert_ofAlbert, neg_smul, octMulR_neg_left, octMulR_smul_left, octConjR_neg, octConjR_smul, octConjR_mul, octConjR_conj, smul_neg, smul_smul, hsc, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hmv := congrFun (by rw [← Matrix.mulVec_mulVec, octL_R_mulVec, octL_R_mulVec] : (octL_R (octConjR u) * octL_R v) *ᵥ Pi.single i 1 = octMulR (octConjR u) (octMulR v (Pi.single i 1))) i
      rw [Matrix.mulVec_single_one] at hmv; change (octL_R (octConjR u) * octL_R v) i i = _ at hmv; rw [← hmv]; ring
    simp_rw [hterm, ← Finset.mul_sum, ht]; ring
  have hO3 : ∑ i : Fin 8, (toAlbert (f4D1Act u (f4D1Act v (albertOff3 (Pi.single i 1))))).2.2.2 i = -4 * dotProduct u v := by
    have ht : ∑ i : Fin 8, (octR_R (octConjR u) * octR_R v) i i = 8 * dotProduct u v := (octR_R_alt_tr u v).2
    have hterm (i : Fin 8) : (toAlbert (f4D1Act u (f4D1Act v (albertOff3 (Pi.single i 1))))).2.2.2 i = -(1 / 2 : ℝ) * (octR_R (octConjR u) * octR_R v) i i := by
      simp only [f4D1Act, albertOff3, toAlbert_ofAlbert, neg_smul, octMulR_smul_right, octConjR_smul, octConjR_mul, octConjR_conj, smul_smul, hsc2, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hmv := congrFun (by rw [← Matrix.mulVec_mulVec, octR_R_mulVec, octR_R_mulVec] : (octR_R (octConjR u) * octR_R v) *ᵥ Pi.single i 1 = octMulR (octMulR (Pi.single i 1) v) (octConjR u)) i
      rw [Matrix.mulVec_single_one] at hmv; change (octR_R (octConjR u) * octR_R v) i i = _ at hmv; rw [← hmv]; ring
    simp_rw [hterm, ← Finset.mul_sum, ht]; ring
  rw [hE, hO1, hO2, hO3]; ring

lemma f4D0_val (A : SO8R) : (f4D0 A).1 = blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1 := rfl

/-- **Exact 27D Trace Inner Product on `F4LieAlg`:**
`Tr₂₇(D * D') = 3 Tr₈(A * B) - 12 (⟨u₁, v₁⟩ + ⟨u₂, v₂⟩ + ⟨u₃, v₃⟩)`. -/
theorem f4LieAlg_trace_mul (p q : F4ParamR) :
    ((f4ParamMap p).1 * (f4ParamMap q).1).trace =
      3 * (p.1.1 * q.1.1).trace - 12 * (dotProduct p.2.1 q.2.1 + dotProduct p.2.2.1 q.2.2.1 + dotProduct p.2.2.2 q.2.2.2) := by
  rcases p with ⟨A, u₁, u₂, u₃⟩; rcases q with ⟨B, v₁, v₂, v₃⟩
  have h00 : ((f4D0 A).1 * (f4D0 B).1).trace = 3 * (A.1 * B.1).trace := by
    rw [f4D0_val, f4D0_val, blockAlbertMat_mul, mul_zero, blockAlbertMat_trace, Matrix.trace_zero, trace_tauLR_mul, trace_tauRR_mul]; ring
  have h22 : ((f4D2 u₂).1 * (f4D2 v₂).1).trace = -12 * dotProduct u₂ v₂ := by
    change ((f4AdAct s3Rho (f4D1 u₂)).1 * (f4AdAct s3Rho (f4D1 v₂)).1).trace = _; rw [trace_f4AdAct_mul, trace_f4D1_mul]
  have h33 : ((f4D3 u₃).1 * (f4D3 v₃).1).trace = -12 * dotProduct u₃ v₃ := by
    change ((f4AdAct s3Rho (f4D2 u₃)).1 * (f4AdAct s3Rho (f4D2 v₃)).1).trace = _
    rw [trace_f4AdAct_mul]; change ((f4AdAct s3Rho (f4D1 u₃)).1 * (f4AdAct s3Rho (f4D1 v₃)).1).trace = _; rw [trace_f4AdAct_mul, trace_f4D1_mul]
  have h01 (C : SO8R) (w : OctR) : ((f4D0 C).1 * (f4D1 w).1).trace = 0 := by
    rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D0_val, f4D1_mulVec, toAlbert_blockAlbertMat_mulVec, Matrix.zero_mulVec, f4D1Act, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, sub_self, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have h02 (C : SO8R) (w : OctR) : ((f4D0 C).1 * (f4D2 w).1).trace = 0 := by
    rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D0_val, toAlbert_blockAlbertMat_mulVec, f4D2_mulVec, Matrix.zero_mulVec, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, sub_self, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have h03 (C : SO8R) (w : OctR) : ((f4D0 C).1 * (f4D3 w).1).trace = 0 := by
    rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D0_val, toAlbert_blockAlbertMat_mulVec, f4D3_mulVec, Matrix.zero_mulVec, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, sub_self, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have h12 (u v : OctR) : ((f4D1 u).1 * (f4D2 v).1).trace = 0 := by
    rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct_zero, neg_zero, sub_zero, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    simp [Fin.sum_univ_three]
  have h23 (u v : OctR) : ((f4D2 u).1 * (f4D3 v).1).trace = 0 := by
    change ((f4AdAct s3Rho (f4D1 u)).1 * (f4AdAct s3Rho (f4D2 v)).1).trace = _; rw [trace_f4AdAct_mul, h12]
  have h13 (u v : OctR) : ((f4D1 u).1 * (f4D3 v).1).trace = 0 := by
    rw [trace_eq_albert_diag]; simp only [← Matrix.mulVec_mulVec, f4D1_mulVec, f4D1Act, f4D3_mulVec, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct_zero, neg_zero, sub_zero, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    simp [Fin.sum_univ_three]
  change (((f4D0 A).1 + (f4D1 u₁).1 + (f4D2 u₂).1 + (f4D3 u₃).1) * ((f4D0 B).1 + (f4D1 v₁).1 + (f4D2 v₂).1 + (f4D3 v₃).1)).trace = _
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h00, trace_f4D1_mul, h22, h33, h01, h02, h03, h12, h23, h13,
    Matrix.trace_mul_comm (f4D1 _).1 (f4D0 _).1, Matrix.trace_mul_comm (f4D2 _).1 (f4D0 _).1, Matrix.trace_mul_comm (f4D3 _).1 (f4D0 _).1,
    Matrix.trace_mul_comm (f4D2 _).1 (f4D1 _).1, Matrix.trace_mul_comm (f4D3 _).1 (f4D1 _).1, Matrix.trace_mul_comm (f4D3 _).1 (f4D2 _).1]
  ring

end
end EverythingIsALie.CompactLie.F4Group
