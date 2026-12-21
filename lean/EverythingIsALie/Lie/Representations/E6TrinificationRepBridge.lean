/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete Exceptional `E₆(ℂ)` Trinification Representation-to-Formula Bridge

Constructs the 27-dimensional fundamental space `V27 := M₃(ℂ)³` and the 78-dimensional exceptional
Lie algebra `e6Subalg ≤ e6Lie : LieSubalgebra ℂ (Module.End ℂ V27)` preserving the Freudenthal–Cartan
cubic form `I₃(A, B, C) = det A + det B + det C - Tr(A B C)` and its symmetric polarization `e6Trilinear`.
Proves `finrank_V27 = 27`, `finrank_e6Subalg = 78`, `78 ≤ finrank e6Lie`, exact `ℤ₃`-graded brackets,
`Tr_{78}(ad_X ∘ ad_Y) = 4 · Tr_{27}(X ∘ Y)`, `[IsKilling ℂ e6Subalg]`, full off-Cartan cubic anomaly
vanishing on `27` and `78`, a witness `Tr_{27}(W²) = 12 ≠ 0`, and `e6_trinification_rep_bridge_master`.
-/

namespace EverythingIsALie.Lie.E6TrinificationRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.WeylDimension EverythingIsALie.Gauge.CertifiedReductive
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev SL3 := SpecialLinear.sl (Fin 3) ℂ
abbrev G0 := SL3 × SL3 × SL3
abbrev T27 := Fin 3 → Fin 3 → Fin 3 → ℂ
abbrev V27 := Mat3 × Mat3 × Mat3
abbrev E6Tri := G0 × T27 × T27

/-! ### 1. Matrix, Tensor & Block-Trace Calculus -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma f3_arith (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧ i ≠ i + 1 ∧ i ≠ i + 2 := by rcases fin3_cases i with rfl | rfl | rfl <;> decide
private lemma sl3_trace (X : SL3) : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.2
private lemma trace_cycle3 (A B C : Mat3) : Matrix.trace (A * B * C) = Matrix.trace (B * C * A) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (B * C)]
private lemma trace_prod_blocks {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (F : Module.End ℂ (U × V)) :
    LinearMap.trace ℂ (U × V) F = LinearMap.trace ℂ U (LinearMap.fst ℂ U V ∘ₗ (F ∘ₗ LinearMap.inl ℂ U V)) + LinearMap.trace ℂ V (LinearMap.snd ℂ U V ∘ₗ (F ∘ₗ LinearMap.inr ℂ U V)) := by
  have h : F = (F ∘ₗ LinearMap.inl ℂ U V) ∘ₗ LinearMap.fst ℂ U V + (F ∘ₗ LinearMap.inr ℂ U V) ∘ₗ LinearMap.snd ℂ U V := LinearMap.ext fun ⟨_, _⟩ => by simp [← map_add]
  have h1 : LinearMap.trace ℂ (U × V) ((F ∘ₗ LinearMap.inl ℂ U V) ∘ₗ LinearMap.fst ℂ U V) = LinearMap.trace ℂ U (LinearMap.fst ℂ U V ∘ₗ (F ∘ₗ LinearMap.inl ℂ U V)) := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) U) (F ∘ₗ LinearMap.inl ℂ U V)) (LinearMap.fst ℂ U V)
  have h2 : LinearMap.trace ℂ (U × V) ((F ∘ₗ LinearMap.inr ℂ U V) ∘ₗ LinearMap.snd ℂ U V) = LinearMap.trace ℂ V (LinearMap.snd ℂ U V ∘ₗ (F ∘ₗ LinearMap.inr ℂ U V)) := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) V) (F ∘ₗ LinearMap.inr ℂ U V)) (LinearMap.snd ℂ U V)
  conv_lhs => rw [h]
  rw [map_add, h1, h2]
private def blk1 {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (F : Module.End ℂ (A × B × C)) : Module.End ℂ A := LinearMap.fst ℂ A (B × C) ∘ₗ (F ∘ₗ LinearMap.inl ℂ A (B × C))
private def blk2 {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (F : Module.End ℂ (A × B × C)) : Module.End ℂ B := LinearMap.fst ℂ B C ∘ₗ (LinearMap.snd ℂ A (B × C) ∘ₗ (F ∘ₗ LinearMap.inr ℂ A (B × C)) ∘ₗ LinearMap.inl ℂ B C)
private def blk3 {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (F : Module.End ℂ (A × B × C)) : Module.End ℂ C := LinearMap.snd ℂ B C ∘ₗ (LinearMap.snd ℂ A (B × C) ∘ₗ (F ∘ₗ LinearMap.inr ℂ A (B × C)) ∘ₗ LinearMap.inr ℂ B C)
private lemma trace_prod3_blocks {A B C : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B] [AddCommGroup C] [Module ℂ C] [Module.Finite ℂ C] (F : Module.End ℂ (A × B × C)) :
    LinearMap.trace ℂ (A × B × C) F = LinearMap.trace ℂ A (blk1 F) + LinearMap.trace ℂ B (blk2 F) + LinearMap.trace ℂ C (blk3 F) := by rw [trace_prod_blocks, trace_prod_blocks, add_assoc]; rfl
private lemma conj_mul {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (e : U ≃ₗ[ℂ] V) (F G : Module.End ℂ U) : e.conj (F * G) = e.conj F * e.conj G := LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]

private def mat3EquivFun : Mat3 ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) := ⟨⟨⟨fun M p => M p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
private lemma trace_mat3_eq_sum (F : Module.End ℂ Mat3) : LinearMap.trace ℂ Mat3 F = ∑ i : Fin 3, ∑ j : Fin 3, F (Matrix.single i j 1) i j := by
  rw [← LinearMap.trace_conj' F mat3EquivFun, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3 × Fin 3)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : mat3EquivFun.symm (Pi.single (i, j) (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
    ext a b; change (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ)) (a, b) = Matrix.single i j (1 : ℂ) a b
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb, eq_comm, Prod.ext_iff]
  change (mat3EquivFun (F (mat3EquivFun.symm (Pi.single (i, j) (1 : ℂ))))) (i, j) = _; rw [hs]; rfl
private def t27Basis (i j k : Fin 3) : T27 := fun a b c => if i = a ∧ j = b ∧ k = c then 1 else 0
private def t27EquivFun : T27 ≃ₗ[ℂ] (Fin 3 × Fin 3 × Fin 3 → ℂ) := ⟨⟨⟨fun T p => T p.1 p.2.1 p.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j k => f (i, j, k), fun _ => rfl, fun _ => rfl⟩
private lemma trace_T27_eq_sum (F : Module.End ℂ T27) : LinearMap.trace ℂ T27 F = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F (t27Basis i j k) i j k := by
  rw [← LinearMap.trace_conj' F t27EquivFun, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3 × Fin 3 × Fin 3)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hs : t27EquivFun.symm (Pi.single (i, j, k) (1 : ℂ)) = t27Basis i j k := by funext a b c; change (Pi.single (M := fun _ => ℂ) (i, j, k) (1 : ℂ)) (a, b, c) = _; simp [Pi.single_apply, t27Basis, Prod.mk.injEq, eq_comm]
    change (t27EquivFun (F (t27EquivFun.symm (Pi.single (i, j, k) (1 : ℂ))))) (i, j, k) = _; rw [hs]; rfl
private def lr3 (A B : Mat3) : Module.End ℂ Mat3 := ⟨⟨fun M => A * M * B, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩
private lemma trace_lr3 (A B : Mat3) : LinearMap.trace ℂ Mat3 (lr3 A B) = Matrix.trace A * Matrix.trace B := by
  rw [trace_mat3_eq_sum]; have hs : ∀ i j : Fin 3, lr3 A B (Matrix.single i j 1) i j = A i i * B j j := fun i j => by fin_cases i <;> fin_cases j <;> simp [lr3, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
  simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
private lemma lr3_mul (A₁ B₁ A₂ B₂ : Mat3) : lr3 A₁ B₁ * lr3 A₂ B₂ = lr3 (A₁ * A₂) (B₂ * B₁) := LinearMap.ext fun _ => by simp [lr3, Matrix.mul_assoc]
private lemma trace_mul_single3 (A : Mat3) (i j : Fin 3) : Matrix.trace (A * Matrix.single j i (1 : ℂ)) = A i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
private lemma sum_ite_pair (f : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) : (∑ x : Fin 3, ∑ y : Fin 3, (if a = x ∧ b = y then (1 : ℂ) else 0) * f x y) = f a b := by rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx.symm]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single b (fun y _ hy => by simp [hy.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
private lemma tDot_shift (f : Fin 3 → Fin 3 → Fin 3 → ℂ) (a b c : Fin 3) : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, f (p + a) (q + b) (r + c)) = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, f p q r := by
  have hs : ∀ (g : Fin 3 → ℂ) (d : Fin 3), (∑ x : Fin 3, g (x + d)) = ∑ x : Fin 3, g x := fun g d => Equiv.sum_comp (Equiv.addRight d) g
  exact (show _ = ∑ p, ∑ q, ∑ r, f (p + a) (q + b) r by simp_rw [hs]).trans ((Finset.sum_congr rfl fun p _ => hs (fun q => ∑ r, f (p + a) q r) b).trans (hs (fun p => ∑ q, ∑ r, f p q r) a))

/-- Traceless projection `M ↦ M - (Tr M / 3) I` into `sl₃(ℂ)`. -/
def traceless3 (M : Mat3) : SL3 := ⟨M - (3 : ℂ)⁻¹ • (Matrix.trace M • (1 : Mat3)), by change Matrix.trace (M - (3 : ℂ)⁻¹ • (Matrix.trace M • (1 : Mat3))) = 0; simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]; ring⟩
private def mat3EquivSL3Prodℂ : Mat3 ≃ₗ[ℂ] SL3 × ℂ where
  toFun M := (traceless3 M, (3 : ℂ)⁻¹ * Matrix.trace M); invFun p := p.1.val + p.2 • (1 : Mat3)
  map_add' A B := Prod.ext (Subtype.ext <| by change (traceless3 (A + B)).val = (traceless3 A).val + (traceless3 B).val; ext i j; simp only [traceless3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_add, smul_eq_mul]; ring) (by simp [Matrix.trace_add, mul_add])
  map_smul' c A := Prod.ext (Subtype.ext <| by change (traceless3 (c • A)).val = c • (traceless3 A).val; ext i j; simp only [traceless3, Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_smul, smul_eq_mul]; ring) (by simp [Matrix.trace_smul, smul_eq_mul]; ring)
  left_inv M := by ext i j; simp only [traceless3, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  right_inv p := Prod.ext (Subtype.ext <| by change (traceless3 (p.1.val + p.2 • (1 : Mat3))).val = p.1.val; ext i j; simp only [traceless3, Matrix.trace_add, sl3_trace, zero_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring)
    (by simp only [Matrix.trace_add, sl3_trace, zero_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]; ring)
private instance : Module.Finite ℂ Mat3 := Module.Finite.equiv mat3EquivFun.symm
private instance : Module.Finite ℂ SL3 := Module.Finite.of_surjective (LinearMap.fst ℂ SL3 ℂ ∘ₗ mat3EquivSL3Prodℂ.toLinearMap) fun x => ⟨mat3EquivSL3Prodℂ.symm (x, 0), by simp⟩
private instance : Module.Finite ℂ T27 := Module.Finite.equiv t27EquivFun.symm
theorem finrank_Mat3 : Module.finrank ℂ Mat3 = 9 := by rw [mat3EquivFun.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
theorem finrank_SL3 : Module.finrank ℂ SL3 = 8 := by have h := mat3EquivSL3Prodℂ.finrank_eq; rw [finrank_Mat3, Module.finrank_prod, Module.finrank_self] at h; omega
theorem finrank_T27 : Module.finrank ℂ T27 = 27 := by rw [t27EquivFun.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
/-- Dimension of the fundamental representation space `V27 = M₃(ℂ)³`. -/
theorem finrank_V27 : Module.finrank ℂ V27 = 27 := by rw [Module.finrank_prod, Module.finrank_prod, finrank_Mat3]

private lemma trace_sl3_of_mat3 (F : Module.End ℂ Mat3) (G : Module.End ℂ SL3) (c : ℂ) (h1 : ∀ X : SL3, (traceless3 (F X.val)).val = (G X).val) (h2 : ∀ t : ℂ, (3 : ℂ)⁻¹ * Matrix.trace (F (t • (1 : Mat3))) = c * t) : LinearMap.trace ℂ SL3 G = LinearMap.trace ℂ Mat3 F - c := by
  have htr : LinearMap.trace ℂ Mat3 F = LinearMap.trace ℂ SL3 G + c := by
    rw [← LinearMap.trace_conj' F mat3EquivSL3Prodℂ, trace_prod_blocks]
    have e1 : LinearMap.fst ℂ SL3 ℂ ∘ₗ (mat3EquivSL3Prodℂ.conj F ∘ₗ LinearMap.inl ℂ SL3 ℂ) = G := LinearMap.ext fun X => Subtype.ext <| by change (traceless3 (F (X.val + (0 : ℂ) • 1))).val = (G X).val; simpa using h1 X
    have e2 : LinearMap.snd ℂ SL3 ℂ ∘ₗ (mat3EquivSL3Prodℂ.conj F ∘ₗ LinearMap.inr ℂ SL3 ℂ) = c • LinearMap.id := LinearMap.ext fun t => by change (3 : ℂ)⁻¹ * Matrix.trace (F ((0 : SL3).val + t • (1 : Mat3))) = c * t; simpa using h2 t
    rw [e1, e2, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  linear_combination -htr
private lemma trace_sl3_ad_quad (X Y : SL3) : LinearMap.trace ℂ SL3 (LieAlgebra.ad ℂ SL3 X * LieAlgebra.ad ℂ SL3 Y) = 6 * Matrix.trace (X.val * Y.val) := by
  let F : Module.End ℂ Mat3 := lr3 (X.val * Y.val) 1 - lr3 X.val Y.val - lr3 Y.val X.val + lr3 1 (Y.val * X.val)
  have hF : ∀ M : Mat3, F M = X.val * (Y.val * M - M * Y.val) - (Y.val * M - M * Y.val) * X.val := fun M => by simp only [F, lr3, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [trace_sl3_of_mat3 F _ 0 (fun Z => by have h0 : Matrix.trace (F Z.val) = 0 := (by rw [hF, Matrix.trace_sub, Matrix.trace_mul_comm X.val _, sub_self]); change F Z.val - (3 : ℂ)⁻¹ • (Matrix.trace (F Z.val) • (1 : Mat3)) = X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val; rw [h0, zero_smul, smul_zero, sub_zero, hF]) (fun _ => by simp [hF])]
  simp only [F, map_add, map_sub, trace_lr3, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sl3_trace, mul_zero, sub_zero, Matrix.trace_mul_comm Y.val X.val]; ring
private def sl3LeftTraceless (M : Mat3) : Module.End ℂ SL3 := ⟨⟨fun X => traceless3 (M * X.val), fun _ _ => Subtype.ext (by simp [traceless3, Matrix.mul_add, Matrix.trace_add, add_smul, smul_add]; abel)⟩, fun c X => Subtype.ext <| by change (traceless3 (M * (c • X.val))).val = c • (traceless3 (M * X.val)).val; ext i j; simp only [traceless3, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩
private lemma trace_sl3LeftTraceless (M : Mat3) : LinearMap.trace ℂ SL3 (sl3LeftTraceless M) = (8 / 3 : ℂ) * Matrix.trace M := by
  rw [trace_sl3_of_mat3 (lr3 M 1) (sl3LeftTraceless M) ((3 : ℂ)⁻¹ * Matrix.trace M) (fun X => by simp [lr3, sl3LeftTraceless]) (fun t => by simp [lr3, Matrix.trace_smul, smul_eq_mul]; ring), trace_lr3, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]; ring

/-! ### 2. Freudenthal–Cartan Cubic Form `I₃`, Polarized Trilinear Form & `e6Lie` -/

def cof3 (A B : Mat3) (i j : Fin 3) : ℂ := (2 : ℂ)⁻¹ * (A (i + 1) (j + 1) * B (i + 2) (j + 2) + B (i + 1) (j + 1) * A (i + 2) (j + 2) - A (i + 1) (j + 2) * B (i + 2) (j + 1) - B (i + 1) (j + 2) * A (i + 2) (j + 1))
def detTri (A B C : Mat3) : ℂ := (3 : ℂ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, A i j * cof3 B C i j
lemma detTri_diag (A : Mat3) : detTri A A A = A.det := by simp [detTri, cof3, Matrix.det_fin_three, Fin.sum_univ_three]; ring
lemma detTri_symm12 (A B C : Mat3) : detTri B A C = detTri A B C := by simp [detTri, cof3, Fin.sum_univ_three]; ring
lemma detTri_symm23 (A B C : Mat3) : detTri A C B = detTri A B C := by simp only [detTri, cof3]; congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma detTri_add_left (A₁ A₂ B C : Mat3) : detTri (A₁ + A₂) B C = detTri A₁ B C + detTri A₂ B C := by simp [detTri, add_mul, Finset.sum_add_distrib, mul_add]
lemma detTri_smul_left (t : ℂ) (A B C : Mat3) : detTri (t • A) B C = t * detTri A B C := by simp only [detTri, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
lemma detTri_transpose (A B C : Mat3) : detTri Aᵀ Bᵀ Cᵀ = detTri A B C := by simp [detTri, cof3, Fin.sum_univ_three]; ring
private lemma detTri_left_mul (P A : Mat3) : 3 * detTri (P * A) A A = Matrix.trace P * A.det := by simp [detTri, cof3, Matrix.det_fin_three, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
private lemma detTri_right_mul (A Q : Mat3) : 3 * detTri (A * Q) A A = Matrix.trace Q * A.det := by rw [← detTri_transpose, Matrix.transpose_mul, detTri_left_mul, Matrix.trace_transpose, Matrix.det_transpose]

/-- Freudenthal–Cartan cubic form `I₃(A, B, C) = det A + det B + det C - Tr(A B C)` and its symmetric polarization. -/
def e6CubicForm (v : V27) : ℂ := v.1.det + v.2.1.det + v.2.2.det - Matrix.trace (v.1 * v.2.1 * v.2.2)
def trTri (u v w : V27) : ℂ := (6 : ℂ)⁻¹ * (Matrix.trace (u.1 * v.2.1 * w.2.2) + Matrix.trace (u.1 * w.2.1 * v.2.2) + Matrix.trace (v.1 * u.2.1 * w.2.2) + Matrix.trace (v.1 * w.2.1 * u.2.2) + Matrix.trace (w.1 * u.2.1 * v.2.2) + Matrix.trace (w.1 * v.2.1 * u.2.2))
def e6Trilinear (u v w : V27) : ℂ := detTri u.1 v.1 w.1 + detTri u.2.1 v.2.1 w.2.1 + detTri u.2.2 v.2.2 w.2.2 - trTri u v w
theorem e6Trilinear_diag (v : V27) : e6Trilinear v v v = e6CubicForm v := by simp only [e6Trilinear, e6CubicForm, detTri_diag, trTri]; ring
lemma e6Trilinear_symm12 (u v w : V27) : e6Trilinear v u w = e6Trilinear u v w := by simp only [e6Trilinear, detTri_symm12, trTri]; ring
lemma e6Trilinear_symm23 (u v w : V27) : e6Trilinear u w v = e6Trilinear u v w := by simp only [e6Trilinear, detTri_symm23, trTri]; ring
lemma e6Trilinear_add_left (u₁ u₂ v w : V27) : e6Trilinear (u₁ + u₂) v w = e6Trilinear u₁ v w + e6Trilinear u₂ v w := by simp only [e6Trilinear, Prod.fst_add, Prod.snd_add, detTri_add_left, trTri, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; ring
lemma e6Trilinear_smul_left (c : ℂ) (u v w : V27) : e6Trilinear (c • u) v w = c * e6Trilinear u v w := by simp only [e6Trilinear, Prod.smul_fst, Prod.smul_snd, detTri_smul_left, trTri, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
private lemma e6Trilinear_add_mid (u v₁ v₂ w : V27) : e6Trilinear u (v₁ + v₂) w = e6Trilinear u v₁ w + e6Trilinear u v₂ w := by rw [← e6Trilinear_symm12 u (v₁ + v₂), e6Trilinear_add_left, e6Trilinear_symm12 u v₁, e6Trilinear_symm12 u v₂]
private lemma e6Trilinear_add_right (u v w₁ w₂ : V27) : e6Trilinear u v (w₁ + w₂) = e6Trilinear u v w₁ + e6Trilinear u v w₂ := by rw [← e6Trilinear_symm23 u v (w₁ + w₂), e6Trilinear_add_mid, e6Trilinear_symm23 u v w₁, e6Trilinear_symm23 u v w₂]
private lemma e6Trilinear_smul_mid (c : ℂ) (u v w : V27) : e6Trilinear u (c • v) w = c * e6Trilinear u v w := by rw [← e6Trilinear_symm12 u (c • v), e6Trilinear_smul_left, e6Trilinear_symm12 u v]
private lemma e6Trilinear_smul_right (c : ℂ) (u v w : V27) : e6Trilinear u v (c • w) = c * e6Trilinear u v w := by rw [← e6Trilinear_symm23 u v (c • w), e6Trilinear_smul_mid, e6Trilinear_symm23 u v w]

/-- Infinitesimal invariance predicate and concrete Lie subalgebra `e6Lie` preserving `e6Trilinear`. -/
def IsE6Deriv (X : Module.End ℂ V27) : Prop := ∀ u v w : V27, e6Trilinear (X u) v w + e6Trilinear u (X v) w + e6Trilinear u v (X w) = 0
def e6Lie : LieSubalgebra ℂ (Module.End ℂ V27) where
  carrier := { X | IsE6Deriv X }
  zero_mem' := fun u v w => by
    have h0 : ∀ a b, e6Trilinear 0 a b = 0 := fun a b => by simpa using e6Trilinear_smul_left 0 0 a b
    have h1 : ∀ a b, e6Trilinear a 0 b = 0 := fun a b => (e6Trilinear_symm12 0 a b).trans (h0 a b)
    have h2 : ∀ a b, e6Trilinear a b 0 = 0 := fun a b => (e6Trilinear_symm23 a 0 b).trans (h1 a b)
    simp [h0, h1, h2]
  add_mem' {X Y} hX hY := fun u v w => by simp only [LinearMap.add_apply, e6Trilinear_add_left, e6Trilinear_add_mid, e6Trilinear_add_right]; linear_combination hX u v w + hY u v w
  smul_mem' c {X} hX := fun u v w => by simp only [LinearMap.smul_apply, e6Trilinear_smul_left, e6Trilinear_smul_mid, e6Trilinear_smul_right]; linear_combination c * hX u v w
  lie_mem' {X Y} hX hY := fun u v w => by
    change e6Trilinear (X (Y u) - Y (X u)) v w + e6Trilinear u (X (Y v) - Y (X v)) w + e6Trilinear u v (X (Y w) - Y (X w)) = 0
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (Y (X u)), ← neg_one_smul ℂ (Y (X v)), ← neg_one_smul ℂ (Y (X w))]
    simp only [e6Trilinear_add_left, e6Trilinear_add_mid, e6Trilinear_add_right, e6Trilinear_smul_left, e6Trilinear_smul_mid, e6Trilinear_smul_right]
    linear_combination hX (Y u) v w + hX u (Y v) w + hX u v (Y w) - hY (X u) v w - hY u (X v) w - hY u v (X w)

private lemma sym3_polar_zero {W : Type*} [AddCommGroup W] (Φ : W → W → W → ℂ) (h12 : ∀ a b c, Φ b a c = Φ a b c) (h23 : ∀ a b c, Φ a c b = Φ a b c) (hL : ∀ a₁ a₂ b c, Φ (a₁ + a₂) b c = Φ a₁ b c + Φ a₂ b c) (hdiag : ∀ a, Φ a a a = 0) (u v w : W) : Φ u v w = 0 := by
  have hM : ∀ a b₁ b₂ c, Φ a (b₁ + b₂) c = Φ a b₁ c + Φ a b₂ c := fun a b₁ b₂ c => by rw [← h12 a (b₁ + b₂), hL, h12 a b₁, h12 a b₂]
  have hR : ∀ a b c₁ c₂, Φ a b (c₁ + c₂) = Φ a b c₁ + Φ a b c₂ := fun a b c₁ c₂ => by rw [← h23 a b (c₁ + c₂), hM, h23 a b c₁, h23 a b c₂]
  have exp2 : ∀ a b, Φ (a + b) (a + b) (a + b) = Φ a a a + 3 * Φ a a b + 3 * Φ a b b + Φ b b b := fun a b => by
    have p1 : Φ b a a = Φ a a b := (h12 a b a).trans (h23 a a b); have p2 : Φ a b a = Φ a a b := h23 a a b; have p3 : Φ b a b = Φ a b b := h12 a b b; have p4 : Φ b b a = Φ a b b := (h23 b a b).trans p3
    simp only [hL, hM, hR, p1, p2, p3, p4]; ring
  have h3 := exp2 (u + v) w; rw [exp2 u v, hL u v (u + v) w, hM u u v w, hM v u v w, hL u v w w, h12 u v w] at h3
  have hpol : Φ (u + v + w) (u + v + w) (u + v + w) - Φ (u + v) (u + v) (u + v) - Φ (u + w) (u + w) (u + w) - Φ (v + w) (v + w) (v + w) + Φ u u u + Φ v v v + Φ w w w = 6 * Φ u v w := by rw [h3, exp2 u v, exp2 u w, exp2 v w]; ring
  rw [hdiag, hdiag, hdiag, hdiag, hdiag, hdiag, hdiag] at hpol; linear_combination -hpol / 6

lemma isE6Deriv_iff_diag (X : Module.End ℂ V27) : IsE6Deriv X ↔ ∀ v : V27, e6Trilinear (X v) v v = 0 :=
  ⟨fun h v => by have hv := h v v v; have h2 : e6Trilinear v (X v) v = e6Trilinear (X v) v v := e6Trilinear_symm12 ..; have h3 : e6Trilinear v v (X v) = e6Trilinear (X v) v v := (e6Trilinear_symm23 ..).trans h2; rw [h2, h3] at hv; linear_combination hv / 3,
   fun h u v w => sym3_polar_zero (fun a b c => e6Trilinear (X a) b c + e6Trilinear a (X b) c + e6Trilinear a b (X c))
     (fun a b c => by simp only [e6Trilinear_symm12]; ring) (fun a b c => by simp only [e6Trilinear_symm23]; ring) (fun a₁ a₂ b c => by simp only [map_add, e6Trilinear_add_left]; ring)
     (fun a => by have h2 : e6Trilinear a (X a) a = e6Trilinear (X a) a a := e6Trilinear_symm12 ..; have h3 : e6Trilinear a a (X a) = e6Trilinear (X a) a a := (e6Trilinear_symm23 ..).trans h2; rw [h2, h3, h a]; ring) u v w⟩

/-- Outer-automorphism involution `σ(A, B, C) = (Aᵀ, Cᵀ, Bᵀ)` and 3-cycle `ρ(A, B, C) = (B, C, A)` on `V27`. -/
def sigmaEquiv : V27 ≃ₗ[ℂ] V27 := ⟨⟨⟨fun v => (v.1ᵀ, v.2.2ᵀ, v.2.1ᵀ), fun _ _ => by simp [Matrix.transpose_add]⟩, fun _ _ => by simp [Matrix.transpose_smul]⟩, fun v => (v.1ᵀ, v.2.2ᵀ, v.2.1ᵀ), fun _ => by simp, fun _ => by simp⟩
def rotEquiv : V27 ≃ₗ[ℂ] V27 := ⟨⟨⟨fun v => (v.2.1, v.2.2, v.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v => (v.2.2, v.1, v.2.1), fun _ => rfl, fun _ => rfl⟩
@[simp] private lemma sigmaEquiv_apply (v : V27) : sigmaEquiv v = (v.1ᵀ, v.2.2ᵀ, v.2.1ᵀ) := rfl
@[simp] private lemma sigmaConj_apply (F : Module.End ℂ V27) (v : V27) : sigmaEquiv.conj F v = sigmaEquiv (F (sigmaEquiv v)) := rfl
@[simp] private lemma rotConj_apply (F : Module.End ℂ V27) (v : V27) : rotEquiv.conj F v = rotEquiv (F (rotEquiv.symm v)) := rfl
lemma sigmaConj_mem_e6Lie {X : Module.End ℂ V27} (hX : X ∈ e6Lie) : sigmaEquiv.conj X ∈ e6Lie := by
  have hsig : ∀ u v w : V27, e6Trilinear (sigmaEquiv u) (sigmaEquiv v) (sigmaEquiv w) = e6Trilinear u v w := fun u v w => by
    have htr : ∀ A B C : Mat3, Matrix.trace (Aᵀ * Bᵀ * Cᵀ) = Matrix.trace (A * C * B) := fun A B C => by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm C (B * A), trace_cycle3]
    simp only [e6Trilinear, sigmaEquiv_apply, detTri_transpose, trTri, htr]; ring
  intro u v w; have hss : ∀ a : V27, sigmaEquiv (sigmaEquiv a) = a := fun _ => by simp
  have h1 := hsig (X (sigmaEquiv u)) (sigmaEquiv v) (sigmaEquiv w); have h2 := hsig (sigmaEquiv u) (X (sigmaEquiv v)) (sigmaEquiv w); have h3 := hsig (sigmaEquiv u) (sigmaEquiv v) (X (sigmaEquiv w))
  rw [hss, hss] at h1 h2 h3; simp only [sigmaConj_apply]; rw [h1, h2, h3]; exact hX (sigmaEquiv u) (sigmaEquiv v) (sigmaEquiv w)

/-! ### 3. `ℤ₃`-Graded Trinification Operators, Exact Lie Brackets & 78-Dim `e6Subalg ≤ e6Lie` -/

def g1B (T : T27) : Module.End ℂ Mat3 := ⟨⟨fun M => Matrix.of fun i j => ∑ c : Fin 3, (T i (j + 1) c * M (j + 2) c - T i (j + 2) c * M (j + 1) c), fun _ _ => by ext i j; simp [mul_add, sub_add_sub_comm, Finset.sum_add_distrib]⟩, fun _ _ => by ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
private def cyc1 (T : T27) : T27 := fun i j k => T k i j
private def cyc2 (T : T27) : T27 := fun i j k => T j k i
private def swap12 (T : T27) : T27 := fun i j k => T j i k
def g0End : G0 →ₗ[ℂ] Module.End ℂ V27 where
  toFun x := ⟨⟨fun v => (x.1.val * v.1 - v.1 * x.2.1.val, x.2.1.val * v.2.1 - v.2.1 * x.2.2.val, x.2.2.val * v.2.2 - v.2.2 * x.1.val), fun _ _ => by ext i j <;> simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.sub_apply] <;> ring⟩, fun _ _ => by simp [smul_sub]⟩
  map_add' x y := LinearMap.ext fun ⟨A, B, C⟩ => by change ((x.1.val + y.1.val) * A - A * (x.2.1.val + y.2.1.val), (x.2.1.val + y.2.1.val) * B - B * (x.2.2.val + y.2.2.val), (x.2.2.val + y.2.2.val) * C - C * (x.1.val + y.1.val)) = _; ext i j <;> simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.sub_apply] <;> ring
  map_smul' c x := LinearMap.ext fun ⟨A, B, C⟩ => by change ((c • x.1.val) * A - A * (c • x.2.1.val), (c • x.2.1.val) * B - B * (c • x.2.2.val), (c • x.2.2.val) * C - C * (c • x.1.val)) = _; ext i j <;> simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] <;> ring
def g1End : T27 →ₗ[ℂ] Module.End ℂ V27 where
  toFun T := ⟨⟨fun v => (g1B T v.2.1, g1B (cyc1 T) v.2.2, g1B (cyc2 T) v.1), fun _ _ => by simp [map_add]⟩, fun _ _ => by simp [map_smul]⟩
  map_add' _ _ := LinearMap.ext fun ⟨_, _, _⟩ => by ext i j <;> simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, g1B, cyc1, cyc2, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, add_mul, Fin.sum_univ_three] <;> ring
  map_smul' _ _ := LinearMap.ext fun ⟨_, _, _⟩ => by ext i j <;> simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, g1B, cyc1, cyc2, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three] <;> ring
def g2End : T27 →ₗ[ℂ] Module.End ℂ V27 := ⟨⟨fun S => sigmaEquiv.conj (g1End (swap12 S)), fun S₁ S₂ => by simp only [show swap12 (S₁ + S₂) = swap12 S₁ + swap12 S₂ from rfl, map_add]⟩, fun c S => by simp only [show swap12 (c • S) = c • swap12 S from rfl, map_smul, RingHom.id_apply]⟩
private def sl3NegTrans (X : SL3) : SL3 := ⟨-X.valᵀ, by change Matrix.trace (-X.valᵀ) = 0; simp [sl3_trace]⟩
@[simp] private lemma g0End_apply (x : G0) (v : V27) : g0End x v = (x.1.val * v.1 - v.1 * x.2.1.val, x.2.1.val * v.2.1 - v.2.1 * x.2.2.val, x.2.2.val * v.2.2 - v.2.2 * x.1.val) := rfl
@[simp] private lemma g1End_apply (T : T27) (v : V27) : g1End T v = (g1B T v.2.1, g1B (cyc1 T) v.2.2, g1B (cyc2 T) v.1) := rfl
@[simp] private lemma g2End_apply (S : T27) (v : V27) : g2End S v = sigmaEquiv (g1End (swap12 S) (sigmaEquiv v)) := rfl
private lemma rotConj_g0End (x : G0) : rotEquiv.conj (g0End x) = g0End (x.2.1, x.2.2, x.1) := LinearMap.ext fun _ => rfl
private lemma rotConj_g1End (T : T27) : rotEquiv.conj (g1End T) = g1End (cyc1 T) := LinearMap.ext fun _ => rfl
private lemma rotConj_g2End (S : T27) : rotEquiv.conj (g2End S) = g2End (cyc1 S) := LinearMap.ext fun _ => rfl
private lemma sigmaConj_g1End (T : T27) : sigmaEquiv.conj (g1End T) = g2End (swap12 T) := rfl
private lemma sigmaConj_g2End (S : T27) : sigmaEquiv.conj (g2End S) = g1End (swap12 S) := LinearMap.ext fun _ => by simp
private lemma sigmaConj_g0End (x : G0) : sigmaEquiv.conj (g0End x) = g0End (sl3NegTrans x.2.1, sl3NegTrans x.1, sl3NegTrans x.2.2) :=
  LinearMap.ext fun ⟨A, B, C⟩ => by ext i j <;> simp only [sigmaConj_apply, sigmaEquiv_apply, g0End_apply, sl3NegTrans, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_apply, Matrix.neg_apply] <;> ring

lemma g0End_mem_e6Lie (x : G0) : g0End x ∈ e6Lie := by
  rw [show g0End x ∈ e6Lie ↔ IsE6Deriv (g0End x) from Iff.rfl, isE6Deriv_iff_diag]; rintro ⟨A, B, C⟩
  have hd : ∀ (P Q : SL3) (M : Mat3), 3 * detTri (P.val * M - M * Q.val) M M = 0 := fun P Q M => by
    rw [sub_eq_add_neg, detTri_add_left, ← neg_one_smul ℂ (M * Q.val), detTri_smul_left]; have h1 := detTri_left_mul P.val M; have h2 := detTri_right_mul M Q.val; rw [sl3_trace P, zero_mul] at h1; rw [sl3_trace Q, zero_mul] at h2; linear_combination h1 - h2
  have htr : Matrix.trace ((x.1.val * A - A * x.2.1.val) * B * C) + Matrix.trace (A * (x.2.1.val * B - B * x.2.2.val) * C) + Matrix.trace (A * B * (x.2.2.val * C - C * x.1.val)) = 0 := by
    rw [← Matrix.trace_add, ← Matrix.trace_add, show (x.1.val * A - A * x.2.1.val) * B * C + A * (x.2.1.val * B - B * x.2.2.val) * C + A * B * (x.2.2.val * C - C * x.1.val) = x.1.val * (A * B * C) - (A * B * C) * x.1.val by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel, Matrix.trace_sub, Matrix.trace_mul_comm x.1.val _, sub_self]
  have h0 : 3 * e6Trilinear (g0End x (A, B, C)) (A, B, C) (A, B, C) = 0 := by simp only [e6Trilinear, trTri, g0End_apply]; linear_combination hd x.1 x.2.1 A + hd x.2.1 x.2.2 B + hd x.2.2 x.1 C - htr
  linear_combination h0 / 3
private lemma detTri_g1B (T : T27) (A B : Mat3) : 3 * detTri (g1B T B) A A = Matrix.trace (A * B * g1B (cyc2 T) A) := by
  have hL : 3 * detTri (g1B T B) A A = ∑ c : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, (T i (j + 1) c * B (j + 2) c - T i (j + 2) c * B (j + 1) c) * cof3 A A i j := by
    simp only [detTri, g1B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have hR : Matrix.trace (A * B * g1B (cyc2 T) A) = ∑ c : Fin 3, ∑ k : Fin 3, (A * B) k c * g1B (cyc2 T) A c k := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_comm
  rw [hL, hR]; exact Finset.sum_congr rfl fun c _ => by simp [cof3, g1B, cyc2, Matrix.mul_apply, Fin.sum_univ_three]; ring
lemma g1End_mem_e6Lie (T : T27) : g1End T ∈ e6Lie := by
  rw [show g1End T ∈ e6Lie ↔ IsE6Deriv (g1End T) from Iff.rfl, isE6Deriv_iff_diag]; rintro ⟨A, B, C⟩
  have h1 := detTri_g1B T A B; have h2 : 3 * detTri (g1B (cyc1 T) C) B B = Matrix.trace (g1B T B * B * C) := by rw [detTri_g1B (cyc1 T) B C, show cyc2 (cyc1 T) = T from rfl, trace_cycle3, trace_cycle3]
  have h3 : 3 * detTri (g1B (cyc2 T) A) C C = Matrix.trace (A * g1B (cyc1 T) C * C) := by rw [detTri_g1B (cyc2 T) C A, show cyc2 (cyc2 T) = cyc1 T from rfl, trace_cycle3]
  have h0 : 3 * e6Trilinear (g1End T (A, B, C)) (A, B, C) (A, B, C) = 0 := by simp only [e6Trilinear, trTri, g1End_apply]; linear_combination h1 + h2 + h3
  linear_combination h0 / 3
lemma g2End_mem_e6Lie (S : T27) : g2End S ∈ e6Lie := sigmaConj_mem_e6Lie (g1End_mem_e6Lie (swap12 S))

/-- Linear embedding `trinifToEnd : (sl₃(ℂ)³) × T27 × T27 →ₗ[ℂ] Module.End ℂ V27`. -/
def trinifToEnd : E6Tri →ₗ[ℂ] Module.End ℂ V27 := g0End ∘ₗ LinearMap.fst ℂ G0 (T27 × T27) + g1End ∘ₗ (LinearMap.fst ℂ T27 T27 ∘ₗ LinearMap.snd ℂ G0 (T27 × T27)) + g2End ∘ₗ (LinearMap.snd ℂ T27 T27 ∘ₗ LinearMap.snd ℂ G0 (T27 × T27))
@[simp] private lemma trinifToEnd_apply (p : E6Tri) : trinifToEnd p = g0End p.1 + g1End p.2.1 + g2End p.2.2 := rfl

private def actG1 (x : G0) (T : T27) : T27 := fun i j k => ∑ r : Fin 3, (x.1.val i r * T r j k + x.2.1.val j r * T i r k + x.2.2.val k r * T i j r)
private def actG2 (x : G0) (S : T27) : T27 := fun i j k => -∑ r : Fin 3, (x.1.val r i * S r j k + x.2.1.val r j * S i r k + x.2.2.val r k * S i j r)
private def actG1Lin (x : G0) : Module.End ℂ T27 := ⟨⟨actG1 x, fun _ _ => by funext i j k; simp [actG1, mul_add, Finset.sum_add_distrib]; ring⟩, fun _ _ => by funext i j k; simp [actG1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
private def tDot (T S : T27) : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T i j k * S i j k
private def matM1 (T S : T27) : Mat3 := Matrix.of fun i j => ∑ b : Fin 3, ∑ c : Fin 3, T i b c * S j b c
private def br12 (T S : T27) : G0 := (-traceless3 (matM1 T S), -traceless3 (matM1 (cyc1 T) (cyc1 S)), -traceless3 (matM1 (cyc2 T) (cyc2 S)))
private def tCross (T₁ T₂ : T27) : T27 := fun p q r =>
  T₁ (p + 1) (q + 1) (r + 1) * T₂ (p + 2) (q + 2) (r + 2) - T₁ (p + 1) (q + 1) (r + 2) * T₂ (p + 2) (q + 2) (r + 1) - T₁ (p + 1) (q + 2) (r + 1) * T₂ (p + 2) (q + 1) (r + 2) + T₁ (p + 1) (q + 2) (r + 2) * T₂ (p + 2) (q + 1) (r + 1) -
  T₁ (p + 2) (q + 1) (r + 1) * T₂ (p + 1) (q + 2) (r + 2) + T₁ (p + 2) (q + 1) (r + 2) * T₂ (p + 1) (q + 2) (r + 1) + T₁ (p + 2) (q + 2) (r + 1) * T₂ (p + 1) (q + 1) (r + 2) - T₁ (p + 2) (q + 2) (r + 2) * T₂ (p + 1) (q + 1) (r + 1)
@[simp] private lemma br12_zero (T : T27) : br12 0 T = 0 ∧ br12 T 0 = 0 := ⟨by ext i j <;> simp [br12, matM1, traceless3, cyc1, cyc2, Matrix.trace], by ext i j <;> simp [br12, matM1, traceless3, cyc1, cyc2, Matrix.trace]⟩
@[simp] private lemma act_zeroL (T : T27) : actG1 0 T = 0 ∧ actG2 0 T = 0 := ⟨by funext i j k; simp [actG1], by funext i j k; simp [actG2]⟩
@[simp] private lemma act_zeroR (x : G0) : actG1 x 0 = 0 ∧ actG2 x 0 = 0 := ⟨by funext i j k; simp [actG1], by funext i j k; simp [actG2]⟩
@[simp] private lemma tCross_zero (T : T27) : tCross 0 T = 0 ∧ tCross T 0 = 0 := ⟨by funext p q r; simp [tCross], by funext p q r; simp [tCross]⟩

private lemma g0_g0_lie (x y : G0) : g0End x * g0End y - g0End y * g0End x = g0End ⁅x, y⁆ := LinearMap.ext fun ⟨A, B, C⟩ => by
  have hb : ⁅x, y⁆ = (⁅x.1, y.1⁆, ⁅x.2.1, y.2.1⁆, ⁅x.2.2, y.2.2⁆) := rfl; rw [hb]; ext i j <;> simp only [g0End_apply, LinearMap.sub_apply, Module.End.mul_apply, Prod.fst_sub, Prod.snd_sub, SpecialLinear.sl_bracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.sub_apply] <;> ring
private lemma g0_g1_lie (x : G0) (T : T27) : g0End x * g1End T - g1End T * g0End x = g1End (actG1 x T) := by
  have hb : ∀ (y : G0) (U : T27) (B : Mat3), y.1.val * g1B U B - g1B U B * y.2.1.val - g1B U (y.2.1.val * B - B * y.2.2.val) = g1B (actG1 y U) B := fun y U B => by
    ext i j; apply sub_eq_zero.mp; have hc : (y.1.val * g1B U B - g1B U B * y.2.1.val - g1B U (y.2.1.val * B - B * y.2.2.val)) i j - g1B (actG1 y U) B i j = -(g1B U B i j) * Matrix.trace y.2.1.val := by rcases fin3_cases j with rfl | rfl | rfl <;> simp only [g1B, actG1, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring
    rw [hc, sl3_trace, mul_zero]
  apply LinearMap.ext; rintro ⟨A, B, C⟩
  have hc1 : actG1 (x.2.1, x.2.2, x.1) (cyc1 T) = cyc1 (actG1 x T) := by funext i j k; simp [actG1, cyc1]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hc2 : actG1 (x.2.2, x.1, x.2.1) (cyc2 T) = cyc2 (actG1 x T) := by funext i j k; simp [actG1, cyc2]; exact Finset.sum_congr rfl fun _ _ => by ring
  change (x.1.val * g1B T B - g1B T B * x.2.1.val - g1B T (x.2.1.val * B - B * x.2.2.val), x.2.1.val * g1B (cyc1 T) C - g1B (cyc1 T) C * x.2.2.val - g1B (cyc1 T) (x.2.2.val * C - C * x.1.val), x.2.2.val * g1B (cyc2 T) A - g1B (cyc2 T) A * x.1.val - g1B (cyc2 T) (x.1.val * A - A * x.2.1.val)) = _
  have h2 := hc1 ▸ hb (x.2.1, x.2.2, x.1) (cyc1 T) C; have h3 := hc2 ▸ hb (x.2.2, x.1, x.2.1) (cyc2 T) A
  rw [hb x T B, h2, h3]; rfl
private lemma g0_g2_lie (x : G0) (S : T27) : g0End x * g2End S - g2End S * g0End x = g2End (actG2 x S) := by
  have h := congrArg sigmaEquiv.conj (g0_g1_lie (sl3NegTrans x.2.1, sl3NegTrans x.1, sl3NegTrans x.2.2) (swap12 S))
  have hsw : swap12 (actG1 (sl3NegTrans x.2.1, sl3NegTrans x.1, sl3NegTrans x.2.2) (swap12 S)) = actG2 x S := by funext i j k; simp only [swap12, actG1, actG2, sl3NegTrans, Matrix.neg_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hst : ∀ U : SL3, sl3NegTrans (sl3NegTrans U) = U := fun U => Subtype.ext (by simp [sl3NegTrans])
  simpa [map_sub, conj_mul, sigmaConj_g0End, sigmaConj_g1End, hsw, hst, show swap12 (swap12 S) = S from rfl] using h
private lemma g1_g2_block1 (T S : T27) (A : Mat3) :
    ((g1End T * g2End S) (A, 0, 0)).1 = Matrix.of (fun i j => ∑ b, ∑ c, ∑ d, T i b d * S c j d * A c b) - matM1 T S * A ∧
    ((g2End S * g1End T) (A, 0, 0)).1 = Matrix.of (fun i j => ∑ b, ∑ c, ∑ d, T i b d * S c j d * A c b) - A * matM1 (cyc1 T) (cyc1 S) :=
  ⟨by ext i j; rcases fin3_cases j with rfl | rfl | rfl <;> simp only [Module.End.mul_apply, g1End_apply, g2End_apply, sigmaEquiv_apply, g1B, cyc1, cyc2, swap12, matM1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring,
   by ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Module.End.mul_apply, g1End_apply, g2End_apply, sigmaEquiv_apply, g1B, cyc1, cyc2, swap12, matM1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring⟩
private lemma tDot_cyc (T S : T27) : tDot (cyc1 T) (cyc1 S) = tDot T S ∧ tDot (cyc2 T) (cyc2 S) = tDot T S := ⟨by simp [tDot, cyc1, Fin.sum_univ_three]; ring, by simp [tDot, cyc2, Fin.sum_univ_three]; ring⟩
private lemma g1_g2_lie (T S : T27) : g1End T * g2End S - g2End S * g1End T = g0End (br12 T S) := by
  have htr : Matrix.trace (matM1 T S) = tDot T S ∧ Matrix.trace (matM1 (cyc1 T) (cyc1 S)) = tDot T S ∧ Matrix.trace (matM1 (cyc2 T) (cyc2 S)) = tDot T S := ⟨rfl, (tDot_cyc T S).1, (tDot_cyc T S).2⟩
  have hsl : ∀ (U V M : Mat3), Matrix.trace U = Matrix.trace V → (-traceless3 U).val * M - M * (-traceless3 V).val = -(U * M) + M * V := fun U V M ht => by change -(U - (3 : ℂ)⁻¹ • (Matrix.trace U • (1 : Mat3))) * M - M * -(V - (3 : ℂ)⁻¹ • (Matrix.trace V • (1 : Mat3))) = _; simp only [ht, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; abel
  have hblk : ∀ (U V : T27) (M : Mat3), ((g1End U * g2End V - g2End V * g1End U) (M, 0, 0)).1 = -(matM1 U V * M) + M * matM1 (cyc1 U) (cyc1 V) := fun U V M => by have ⟨h1, h2⟩ := g1_g2_block1 U V M; change ((g1End U * g2End V) (M, 0, 0)).1 - ((g2End V * g1End U) (M, 0, 0)).1 = _; rw [h1, h2]; abel
  apply LinearMap.ext; rintro ⟨A, B, C⟩
  have hB : ((g1End T * g2End S - g2End S * g1End T) (0, B, 0)).2.1 = -(matM1 (cyc1 T) (cyc1 S) * B) + B * matM1 (cyc2 T) (cyc2 S) := by have h := hblk (cyc1 T) (cyc1 S) B; rw [← rotConj_g1End, ← rotConj_g2End, ← conj_mul, ← conj_mul, ← map_sub] at h; exact h
  have hC : ((g1End T * g2End S - g2End S * g1End T) (0, 0, C)).2.2 = -(matM1 (cyc2 T) (cyc2 S) * C) + C * matM1 T S := by have h := hblk (cyc2 T) (cyc2 S) C; rw [show cyc2 T = cyc1 (cyc1 T) from rfl, show cyc2 S = cyc1 (cyc1 S) from rfl, ← rotConj_g1End, ← rotConj_g1End, ← rotConj_g2End, ← rotConj_g2End, ← conj_mul, ← conj_mul, ← conj_mul, ← conj_mul, ← map_sub, ← map_sub] at h; exact h
  have hsp : (g1End T * g2End S - g2End S * g1End T) (A, B, C) = (((g1End T * g2End S - g2End S * g1End T) (A, 0, 0)).1, ((g1End T * g2End S - g2End S * g1End T) (0, B, 0)).2.1, ((g1End T * g2End S - g2End S * g1End T) (0, 0, C)).2.2) := by rw [show (A, B, C) = (A, 0, 0) + (0, B, 0) + (0, 0, C) by ext <;> simp, map_add, map_add]; ext i j <;> simp
  rw [hsp, hblk T S A, hB, hC]; simp only [g0End_apply, br12, hsl _ _ A (htr.1.trans htr.2.1.symm), hsl _ _ B (htr.2.1.trans htr.2.2.symm), hsl _ _ C (htr.2.2.trans htr.1.symm)]
private lemma g1_g1_lie (T₁ T₂ : T27) : g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁ = -g2End (tCross T₁ T₂) := by
  have hblk : ∀ (U₁ U₂ : T27) (C : Mat3), ((g1End U₁ * g1End U₂ - g1End U₂ * g1End U₁) (0, 0, C)).1 = -(g2End (tCross U₁ U₂) (0, 0, C)).1 := fun U₁ U₂ C => by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Prod.fst_sub, g1End_apply, g2End_apply, sigmaEquiv_apply, g1B, cyc1, swap12, tCross, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring
  have hcyc : ∀ U₁ U₂ : T27, tCross (cyc1 U₁) (cyc1 U₂) = cyc1 (tCross U₁ U₂) := fun U₁ U₂ => by funext p q r; simp [tCross, cyc1]; ring
  apply LinearMap.ext; rintro ⟨A, B, C⟩
  have h2 : ((g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (A, 0, 0)).2.1 = -(g2End (tCross T₁ T₂) (A, 0, 0)).2.1 := by have h := hblk (cyc1 T₁) (cyc1 T₂) A; rw [hcyc, ← rotConj_g1End, ← rotConj_g1End, ← rotConj_g2End, ← conj_mul, ← conj_mul, ← map_sub] at h; exact h
  have h3 : ((g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (0, B, 0)).2.2 = -(g2End (tCross T₁ T₂) (0, B, 0)).2.2 := by have h := hblk (cyc1 (cyc1 T₁)) (cyc1 (cyc1 T₂)) B; rw [hcyc, hcyc, ← rotConj_g1End, ← rotConj_g1End, ← rotConj_g1End, ← rotConj_g1End, ← rotConj_g2End, ← rotConj_g2End, ← conj_mul, ← conj_mul, ← conj_mul, ← conj_mul, ← map_sub, ← map_sub] at h; exact h
  have hsp : (g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (A, B, C) = (((g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (0, 0, C)).1, ((g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (A, 0, 0)).2.1, ((g1End T₁ * g1End T₂ - g1End T₂ * g1End T₁) (0, B, 0)).2.2) := by rw [show (A, B, C) = (A, 0, 0) + (0, B, 0) + (0, 0, C) by ext <;> simp, map_add, map_add]; ext i j <;> simp
  have hg2sp : g2End (tCross T₁ T₂) (A, B, C) = ((g2End (tCross T₁ T₂) (0, 0, C)).1, (g2End (tCross T₁ T₂) (A, 0, 0)).2.1, (g2End (tCross T₁ T₂) (0, B, 0)).2.2) := by simp
  rw [hsp, hblk T₁ T₂ C, h2, h3, LinearMap.neg_apply, hg2sp]; rfl
private lemma g2_g2_lie (S₁ S₂ : T27) : g2End S₁ * g2End S₂ - g2End S₂ * g2End S₁ = -g1End (tCross S₁ S₂) := by
  have h := congrArg sigmaEquiv.conj (g1_g1_lie (swap12 S₁) (swap12 S₂)); have hsw : tCross (swap12 S₁) (swap12 S₂) = swap12 (tCross S₁ S₂) := by funext p q r; simp [tCross, swap12]; ring
  simpa [map_sub, map_neg, conj_mul, sigmaConj_g1End, sigmaConj_g2End, hsw, show swap12 (swap12 S₁) = S₁ from rfl, show swap12 (swap12 S₂) = S₂ from rfl, show swap12 (swap12 (tCross S₁ S₂)) = tCross S₁ S₂ from rfl] using h

private lemma trinifToEnd_lie (p q : E6Tri) :
    trinifToEnd p * trinifToEnd q - trinifToEnd q * trinifToEnd p = trinifToEnd (⁅p.1, q.1⁆ + br12 p.2.1 q.2.2 - br12 q.2.1 p.2.2, actG1 p.1 q.2.1 - actG1 q.1 p.2.1 - tCross p.2.2 q.2.2, actG2 p.1 q.2.2 - actG2 q.1 p.2.2 - tCross p.2.1 q.2.1) := by
  simp only [trinifToEnd_apply]
  have hid : (g0End p.1 + g1End p.2.1 + g2End p.2.2) * (g0End q.1 + g1End q.2.1 + g2End q.2.2) - (g0End q.1 + g1End q.2.1 + g2End q.2.2) * (g0End p.1 + g1End p.2.1 + g2End p.2.2) =
      (g0End p.1 * g0End q.1 - g0End q.1 * g0End p.1) + (g1End p.2.1 * g2End q.2.2 - g2End q.2.2 * g1End p.2.1) - (g1End q.2.1 * g2End p.2.2 - g2End p.2.2 * g1End q.2.1) +
      (g0End p.1 * g1End q.2.1 - g1End q.2.1 * g0End p.1) - (g0End q.1 * g1End p.2.1 - g1End p.2.1 * g0End q.1) + (g2End p.2.2 * g2End q.2.2 - g2End q.2.2 * g2End p.2.2) +
      (g0End p.1 * g2End q.2.2 - g2End q.2.2 * g0End p.1) - (g0End q.1 * g2End p.2.2 - g2End p.2.2 * g0End q.1) + (g1End p.2.1 * g1End q.2.1 - g1End q.2.1 * g1End p.2.1) := by simp only [add_mul, mul_add]; abel
  rw [hid, g0_g0_lie, g1_g2_lie, g1_g2_lie, g0_g1_lie, g0_g1_lie, g2_g2_lie, g0_g2_lie, g0_g2_lie, g1_g1_lie, map_sub, map_add, map_sub, map_sub, map_sub, map_sub]; abel

private lemma trinifToEnd_injective : Function.Injective trinifToEnd := by
  have hrec : ∀ (T : T27) (p a c : Fin 3), (g1B T (Matrix.single (a + 1) c 1)) p (a + 2) = T p a c := fun T p a c => by rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl <;> simp [g1B, Matrix.single, Fin.sum_univ_three]
  intro p₁ p₂ h; suffices ∀ p : E6Tri, trinifToEnd p = 0 → p = 0 from sub_eq_zero.mp (this (p₁ - p₂) (by rw [map_sub, h, sub_self]))
  rintro ⟨⟨X₁, X₂, X₃⟩, T, S⟩ hp; have hv : ∀ v : V27, g0End (X₁, X₂, X₃) v + g1End T v + g2End S v = 0 := fun v => congrArg (fun f : Module.End ℂ V27 => f v) hp
  have hX12 : ∀ A : Mat3, X₁.val * A - A * X₂.val = 0 := fun A => by simpa using congrArg Prod.fst (hv (A, 0, 0))
  have hX23 : ∀ B : Mat3, X₂.val * B - B * X₃.val = 0 := fun B => by simpa using congrArg (fun v : V27 => v.2.1) (hv (0, B, 0))
  have h12 : X₁.val = X₂.val := sub_eq_zero.mp (by simpa using hX12 1); have h23 : X₂.val = X₃.val := sub_eq_zero.mp (by simpa using hX23 1)
  have hX1 : X₁ = 0 := Subtype.ext <| by
    have hc : ∀ A, X₁.val * A = A * X₁.val := fun A => sub_eq_zero.mp (h12 ▸ hX12 A)
    have hd : ∀ i j : Fin 3, i ≠ j → X₁.val i j = 0 := fun i j hij => by have := congrArg (fun M : Mat3 => M i j) (hc (Matrix.single j j 1)); fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Matrix.single]
    have heq : ∀ i : Fin 3, X₁.val i i = X₁.val 0 0 := fun i => by have := congrArg (fun M : Mat3 => M i 0) (hc (Matrix.single i 0 1)); fin_cases i <;> simp_all [Matrix.mul_apply, Matrix.single]
    have h00 : X₁.val 0 0 = 0 := by have ht := sl3_trace X₁; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, heq] at ht; linear_combination ht / 3
    ext i j; exact if hij : i = j then (by subst hij; rw [heq, h00]; rfl) else (by simpa using hd i j hij)
  have hT : T = 0 := funext fun p => funext fun a => funext fun c => by rw [← hrec T p a c, show g1B T (Matrix.single (a + 1) c 1) = 0 by simpa using congrArg Prod.fst (hv (0, Matrix.single (a + 1) c 1, 0))]; rfl
  have hS : S = 0 := funext fun p => funext fun a => funext fun c => by rw [show S p a c = (swap12 S) a p c from rfl, ← hrec (swap12 S) a p c]; have h1 : (g1B (swap12 S) (Matrix.single (p + 1) c 1))ᵀ = 0 := (by simpa using congrArg Prod.fst (hv (0, 0, (Matrix.single (p + 1) c 1)ᵀ))); rw [show g1B (swap12 S) (Matrix.single (p + 1) c 1) = 0 by simpa using congrArg Matrix.transpose h1]; rfl
  simp [hX1, Subtype.ext (h12.symm.trans (congrArg Subtype.val hX1)), Subtype.ext (h23.symm.trans (h12.symm.trans (congrArg Subtype.val hX1))), hT, hS]

/-- Concrete 78-dimensional exceptional Lie algebra `e6Subalg = g0 ⊕ g1 ⊕ g2 ≤ e6Lie`. -/
def e6Subalg : LieSubalgebra ℂ (Module.End ℂ V27) :=
  { carrier := Set.range trinifToEnd, zero_mem' := ⟨0, map_zero trinifToEnd⟩, add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add trinifToEnd p q⟩, smul_mem' := by rintro c _ ⟨p, rfl⟩; exact ⟨c • p, map_smul trinifToEnd c p⟩, lie_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨_, (trinifToEnd_lie p q).symm⟩ }
theorem e6Subalg_le_e6Lie : e6Subalg ≤ e6Lie := by rintro _ ⟨p, rfl⟩; exact e6Lie.add_mem (e6Lie.add_mem (g0End_mem_e6Lie p.1) (g1End_mem_e6Lie p.2.1)) (g2End_mem_e6Lie p.2.2)
def e6SubalgEquiv : e6Subalg ≃ₗ[ℂ] E6Tri := (LinearEquiv.ofBijective ({ toFun := fun p => ⟨trinifToEnd p, ⟨p, rfl⟩⟩, map_add' := fun _ _ => Subtype.ext (map_add trinifToEnd _ _), map_smul' := fun _ _ => Subtype.ext (map_smul trinifToEnd _ _) } : E6Tri →ₗ[ℂ] e6Subalg) ⟨fun _ _ h => trinifToEnd_injective (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩).symm
instance : Module.Finite ℂ e6Subalg := Module.Finite.equiv e6SubalgEquiv.symm
theorem finrank_e6Subalg : Module.finrank ℂ e6Subalg = 78 := by rw [e6SubalgEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_SL3, finrank_T27]
theorem finrank_e6Lie_ge : 78 ≤ Module.finrank ℂ e6Lie := by
  have : IsNoetherian ℂ (Module.End ℂ V27) := isNoetherian_of_isNoetherianRing_of_finite ℂ (Module.End ℂ V27)
  have : Module.Finite ℂ e6Lie.toSubmodule := Module.Finite.of_injective e6Lie.toSubmodule.subtype Subtype.val_injective
  rw [← finrank_e6Subalg]; exact Submodule.finrank_mono (show e6Subalg.toSubmodule ≤ e6Lie.toSubmodule from e6Subalg_le_e6Lie)

def g0Op : G0 →ₗ⁅ℂ⁆ e6Subalg where
  toFun x := e6SubalgEquiv.symm (x, 0, 0)
  map_add' _ _ := by rw [← map_add]; congr 1; ext <;> simp
  map_smul' _ _ := by rw [← map_smul]; congr 1; ext <;> simp
  map_lie' {x y} := Subtype.ext <| by change g0End ⁅x, y⁆ + g1End 0 + g2End 0 = (g0End x + g1End 0 + g2End 0) * (g0End y + g1End 0 + g2End 0) - (g0End y + g1End 0 + g2End 0) * (g0End x + g1End 0 + g2End 0); simp [g0_g0_lie]
lemma g0Op_injective : Function.Injective g0Op := fun _ _ h => (Prod.mk.inj (e6SubalgEquiv.symm.injective h)).1
def g1Op (T : T27) : e6Subalg := e6SubalgEquiv.symm (0, T, 0)
def g2Op (S : T27) : e6Subalg := e6SubalgEquiv.symm (0, 0, S)
def e6FundRep : e6Subalg →ₗ⁅ℂ⁆ Module.End ℂ V27 := e6Subalg.incl
def e6AdjRep : e6Subalg →ₗ⁅ℂ⁆ Module.End ℂ e6Subalg := LieAlgebra.ad ℂ e6Subalg

/-! ### 4. Exact Quadratic Traces, Killing Form (`4 · Tr₂₇`) & `[LieAlgebra.IsKilling]` -/

private lemma g0Op_val (x : G0) : (g0Op x).val = g0End x := by change g0End x + g1End 0 + g2End 0 = _; simp
private lemma g1Op_val (T : T27) : (g1Op T).val = g1End T := by change g0End 0 + g1End T + g2End 0 = _; simp
private lemma g2Op_val (S : T27) : (g2Op S).val = g2End S := by change g0End 0 + g1End 0 + g2End S = _; simp
private lemma blk2_v27_rot (F : Module.End ℂ V27) : blk2 F = blk1 (rotEquiv.conj F) := LinearMap.ext fun _ => rfl
private lemma blk3_v27_rot (F : Module.End ℂ V27) : blk3 F = blk1 (rotEquiv.conj (rotEquiv.conj F)) := LinearMap.ext fun _ => rfl
private lemma trace_V27_zero (F : Module.End ℂ V27) (h1 : ∀ A, (F (A, 0, 0)).1 = 0) (h2 : ∀ B, (F (0, B, 0)).2.1 = 0) (h3 : ∀ C, (F (0, 0, C)).2.2 = 0) : LinearMap.trace ℂ V27 F = 0 := by
  rw [trace_prod3_blocks, show blk1 F = 0 from LinearMap.ext h1, show blk2 F = 0 from LinearMap.ext h2, show blk3 F = 0 from LinearMap.ext h3]; simp

theorem e6FundRep_quadTrace_g0 (x y : G0) :
    LinearMap.trace ℂ V27 (e6FundRep (g0Op x) * e6FundRep (g0Op y)) = 6 * (Matrix.trace (x.1.val * y.1.val) + Matrix.trace (x.2.1.val * y.2.1.val) + Matrix.trace (x.2.2.val * y.2.2.val)) := by
  have hb : ∀ P₁ Q₁ P₂ Q₂ : SL3, LinearMap.trace ℂ Mat3 (lr3 (P₁.val * P₂.val) 1 - lr3 P₁.val Q₂.val - lr3 P₂.val Q₁.val + lr3 1 (Q₂.val * Q₁.val)) = 3 * Matrix.trace (P₁.val * P₂.val) + 3 * Matrix.trace (Q₁.val * Q₂.val) := fun P₁ Q₁ P₂ Q₂ => by simp only [map_add, map_sub, trace_lr3, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sl3_trace, mul_zero, sub_zero, Matrix.trace_mul_comm Q₂.val Q₁.val]; ring
  have hm : ∀ P₁ Q₁ P₂ Q₂ : SL3, ∀ M : Mat3, P₁.val * (P₂.val * M - M * Q₂.val) - (P₂.val * M - M * Q₂.val) * Q₁.val = (lr3 (P₁.val * P₂.val) 1 - lr3 P₁.val Q₂.val - lr3 P₂.val Q₁.val + lr3 1 (Q₂.val * Q₁.val)) M := fun P₁ Q₁ P₂ Q₂ M => by simp only [lr3, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  change LinearMap.trace ℂ V27 ((g0Op x).val * (g0Op y).val) = _; rw [g0Op_val, g0Op_val, trace_prod3_blocks]
  rw [show blk1 (g0End x * g0End y) = _ from LinearMap.ext (hm x.1 x.2.1 y.1 y.2.1), show blk2 (g0End x * g0End y) = _ from LinearMap.ext (hm x.2.1 x.2.2 y.2.1 y.2.2), show blk3 (g0End x * g0End y) = _ from LinearMap.ext (hm x.2.2 x.1 y.2.2 y.1), hb, hb, hb]; ring

private lemma trace_V27_g1_g2 (T S : T27) : LinearMap.trace ℂ V27 (g1End T * g2End S) = -6 * tDot T S := by
  have hb1 : ∀ U V : T27, LinearMap.trace ℂ Mat3 (blk1 (g1End U * g2End V)) = -2 * tDot U V := fun U V => by
    rw [trace_mat3_eq_sum]
    have hv : ∀ i j : Fin 3, ((g1End U * g2End V) (Matrix.single i j 1, 0, 0)).1 i j = (∑ d, U i j d * V i j d) - ∑ b, ∑ d, U i b d * V i b d := fun i j => by rw [(g1_g2_block1 U V (Matrix.single i j 1)).1]; fin_cases i <;> fin_cases j <;> simp [matM1, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    change ∑ i, ∑ j, ((g1End U * g2End V) (Matrix.single i j 1, 0, 0)).1 i j = _
    simp_rw [hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]; unfold tDot; ring
  rw [trace_prod3_blocks, blk2_v27_rot, blk3_v27_rot, conj_mul, conj_mul, rotConj_g1End, rotConj_g2End, rotConj_g1End, rotConj_g2End, hb1, hb1, hb1, (tDot_cyc T S).1, show cyc1 (cyc1 T) = cyc2 T from rfl, show cyc1 (cyc1 S) = cyc2 S from rfl, (tDot_cyc T S).2]; ring

private lemma e6FundRep_quadTrace_trinif (p q : E6Tri) :
    LinearMap.trace ℂ V27 (trinifToEnd p * trinifToEnd q) = 6 * (Matrix.trace (p.1.1.val * q.1.1.val) + Matrix.trace (p.1.2.1.val * q.1.2.1.val) + Matrix.trace (p.1.2.2.val * q.1.2.2.val)) - 6 * (tDot p.2.1 q.2.2 + tDot q.2.1 p.2.2) := by
  have h12 : LinearMap.trace ℂ V27 (g2End p.2.2 * g1End q.2.1) = -6 * tDot q.2.1 p.2.2 := by rw [LinearMap.trace_mul_comm, trace_V27_g1_g2]
  have z1 : LinearMap.trace ℂ V27 (g0End p.1 * g1End q.2.1) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have z2 : LinearMap.trace ℂ V27 (g1End p.2.1 * g0End q.1) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
  have z3 : LinearMap.trace ℂ V27 (g0End p.1 * g2End q.2.2) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have z4 : LinearMap.trace ℂ V27 (g2End p.2.2 * g0End q.1) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
  have z5 : LinearMap.trace ℂ V27 (g1End p.2.1 * g1End q.2.1) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have z6 : LinearMap.trace ℂ V27 (g2End p.2.2 * g2End q.2.2) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
  have hg0 : LinearMap.trace ℂ V27 (g0End p.1 * g0End q.1) = 6 * (Matrix.trace (p.1.1.val * q.1.1.val) + Matrix.trace (p.1.2.1.val * q.1.2.1.val) + Matrix.trace (p.1.2.2.val * q.1.2.2.val)) := by simpa [e6FundRep, g0Op_val] using e6FundRep_quadTrace_g0 p.1 q.1
  simp only [trinifToEnd_apply, add_mul, mul_add, map_add, z1, z2, z3, z4, z5, z6, trace_V27_g1_g2, h12, hg0]; ring

private lemma ad_conj_apply (p q : E6Tri) :
    e6SubalgEquiv.conj (e6AdjRep (e6SubalgEquiv.symm p)) q = (⁅p.1, q.1⁆ + br12 p.2.1 q.2.2 - br12 q.2.1 p.2.2, actG1 p.1 q.2.1 - actG1 q.1 p.2.1 - tCross p.2.2 q.2.2, actG2 p.1 q.2.2 - actG2 q.1 p.2.2 - tCross p.2.1 q.2.1) := by
  apply e6SubalgEquiv.symm.injective; apply Subtype.ext
  have h1 : (e6SubalgEquiv.symm (e6SubalgEquiv.conj (e6AdjRep (e6SubalgEquiv.symm p)) q)).val = trinifToEnd p * trinifToEnd q - trinifToEnd q * trinifToEnd p := by simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  exact h1.trans (trinifToEnd_lie p q)
private lemma ad_g0_conj (x : G0) (q : E6Tri) : e6SubalgEquiv.conj (e6AdjRep (g0Op x)) q = (⁅x, q.1⁆, actG1 x q.2.1, actG2 x q.2.2) := by simpa [g0Op] using ad_conj_apply (x, 0, 0) q
private lemma ad_g1_conj (T : T27) (q : E6Tri) : e6SubalgEquiv.conj (e6AdjRep (g1Op T)) q = (br12 T q.2.2, -actG1 q.1 T, -tCross T q.2.1) := by simpa [g1Op] using ad_conj_apply (0, T, 0) q
private lemma ad_g2_conj (S : T27) (q : E6Tri) : e6SubalgEquiv.conj (e6AdjRep (g2Op S)) q = (-br12 q.2.1 S, -tCross S q.2.2, -actG2 q.1 S) := by simpa [g2Op] using ad_conj_apply (0, 0, S) q
private lemma trace_actG1_quad (x y : G0) : LinearMap.trace ℂ T27 (actG1Lin x * actG1Lin y) = 9 * (Matrix.trace (x.1.val * y.1.val) + Matrix.trace (x.2.1.val * y.2.1.val) + Matrix.trace (x.2.2.val * y.2.2.val)) := by
  rw [trace_T27_eq_sum]
  have hid : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (actG1Lin x * actG1Lin y) (t27Basis i j k) i j k = 9 * (Matrix.trace (x.1.val * y.1.val) + Matrix.trace (x.2.1.val * y.2.1.val) + Matrix.trace (x.2.2.val * y.2.2.val)) + 3 * (Matrix.trace x.1.val * Matrix.trace y.2.1.val + Matrix.trace x.1.val * Matrix.trace y.2.2.val + Matrix.trace x.2.1.val * Matrix.trace y.1.val + Matrix.trace x.2.1.val * Matrix.trace y.2.2.val + Matrix.trace x.2.2.val * Matrix.trace y.1.val + Matrix.trace x.2.2.val * Matrix.trace y.2.1.val) := by
    simp only [actG1Lin, actG1, t27Basis, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, mul_one, mul_zero, add_zero, zero_add]; ring
  rw [hid]; simp only [sl3_trace]; ring

private lemma e6AdjRep_quadTrace_g00 (x y : G0) : LinearMap.trace ℂ e6Subalg (e6AdjRep (g0Op x) * e6AdjRep (g0Op y)) = 4 * LinearMap.trace ℂ V27 (e6FundRep (g0Op x) * e6FundRep (g0Op y)) := by
  rw [e6FundRep_quadTrace_g0, ← LinearMap.trace_conj' _ e6SubalgEquiv, conj_mul]
  generalize hF : e6SubalgEquiv.conj (e6AdjRep (g0Op x)) * e6SubalgEquiv.conj (e6AdjRep (g0Op y)) = F
  rw [trace_prod3_blocks, trace_prod3_blocks]
  have e1 : blk1 (blk1 F) = LieAlgebra.ad ℂ SL3 x.1 * LieAlgebra.ad ℂ SL3 y.1 := LinearMap.ext fun _ => by rw [← hF]; simp only [blk1, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.fst_apply, ad_g0_conj]; rfl
  have e2 : blk2 (blk1 F) = LieAlgebra.ad ℂ SL3 x.2.1 * LieAlgebra.ad ℂ SL3 y.2.1 := LinearMap.ext fun _ => by rw [← hF]; simp only [blk1, blk2, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, ad_g0_conj]; rfl
  have e3 : blk3 (blk1 F) = LieAlgebra.ad ℂ SL3 x.2.2 * LieAlgebra.ad ℂ SL3 y.2.2 := LinearMap.ext fun _ => by rw [← hF]; simp only [blk1, blk3, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, ad_g0_conj]; rfl
  have h1 : blk2 F = actG1Lin x * actG1Lin y := LinearMap.ext fun _ => by rw [← hF]; simp only [blk2, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, ad_g0_conj]; rfl
  have ha2 : ∀ z S, actG2 z S = actG1 (sl3NegTrans z.1, sl3NegTrans z.2.1, sl3NegTrans z.2.2) S := fun z S => by
    funext i j k; change -∑ r, (z.1.val r i * S r j k + z.2.1.val r j * S i r k + z.2.2.val r k * S i j r) = ∑ r, ((-z.1.valᵀ) i r * S r j k + (-z.2.1.valᵀ) j r * S i r k + (-z.2.2.valᵀ) k r * S i j r)
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.neg_apply, Matrix.transpose_apply]; ring
  have h2 : blk3 F = actG1Lin (sl3NegTrans x.1, sl3NegTrans x.2.1, sl3NegTrans x.2.2) * actG1Lin (sl3NegTrans y.1, sl3NegTrans y.2.1, sl3NegTrans y.2.2) := LinearMap.ext fun _ => by rw [← hF]; simp only [blk3, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inr_apply, LinearMap.snd_apply, ad_g0_conj, actG1Lin, LinearMap.coe_mk, AddHom.coe_mk, ha2]
  have htrN : ∀ P Q : SL3, Matrix.trace ((sl3NegTrans P).val * (sl3NegTrans Q).val) = Matrix.trace (P.val * Q.val) := fun P Q => by change Matrix.trace ((-P.valᵀ) * (-Q.valᵀ)) = _; rw [neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  rw [e1, e2, e3, h1, h2, trace_sl3_ad_quad, trace_sl3_ad_quad, trace_sl3_ad_quad, trace_actG1_quad, trace_actG1_quad, htrN, htrN, htrN]; ring

private lemma e6AdjRep_quadTrace_g12 (T S : T27) : LinearMap.trace ℂ e6Subalg (e6AdjRep (g1Op T) * e6AdjRep (g2Op S)) = 4 * LinearMap.trace ℂ V27 (e6FundRep (g1Op T) * e6FundRep (g2Op S)) := by
  change LinearMap.trace ℂ e6Subalg _ = 4 * LinearMap.trace ℂ V27 ((g1Op T).val * (g2Op S).val)
  rw [g1Op_val, g2Op_val, trace_V27_g1_g2, ← LinearMap.trace_conj' _ e6SubalgEquiv, conj_mul]
  generalize hF : e6SubalgEquiv.conj (e6AdjRep (g1Op T)) * e6SubalgEquiv.conj (e6AdjRep (g2Op S)) = F
  rw [trace_prod3_blocks]
  have h0 : LinearMap.trace ℂ G0 (blk1 F) = -8 * tDot T S := by
    rw [trace_prod3_blocks]; have hM1 : ∀ (U V : T27) (x : SL3), matM1 U (fun a b c => ∑ r, x.val r a * V r b c) = matM1 U V * x.val := fun U V x => by ext i j; simp [matM1, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have e1 : blk1 (blk1 F) = -sl3LeftTraceless (matM1 T S) := LinearMap.ext fun x => Subtype.ext <| by rw [← hF]; have ha : -actG2 (x, 0, 0) S = fun a b c => ∑ r, x.val r a * S r b c := (by funext a b c; simp [actG2]); simp only [blk1, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.fst_apply, LinearMap.neg_apply, ad_g1_conj, ad_g2_conj, br12, sl3LeftTraceless, LinearMap.coe_mk, AddHom.coe_mk]; rw [show (x, (0 : SL3 × SL3)) = (x, 0, 0) from rfl, ha, hM1]
    have e2 : blk2 (blk1 F) = -sl3LeftTraceless (matM1 (cyc1 T) (cyc1 S)) := LinearMap.ext fun x => Subtype.ext <| by rw [← hF]; have ha : -actG2 (0, x, 0) S = fun a b c => ∑ r, x.val r b * S a r c := (by funext a b c; simp [actG2]); simp only [blk1, blk2, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, ad_g1_conj, ad_g2_conj, br12, sl3LeftTraceless, LinearMap.coe_mk, AddHom.coe_mk]; rw [ha, show matM1 (cyc1 T) (cyc1 (fun a b c => ∑ r, x.val r b * S a r c)) = matM1 (cyc1 T) (cyc1 S) * x.val from hM1 (cyc1 T) (cyc1 S) x]
    have e3 : blk3 (blk1 F) = -sl3LeftTraceless (matM1 (cyc2 T) (cyc2 S)) := LinearMap.ext fun x => Subtype.ext <| by rw [← hF]; have ha : -actG2 (0, 0, x) S = fun a b c => ∑ r, x.val r c * S a b r := (by funext a b c; simp [actG2]); simp only [blk1, blk3, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, ad_g1_conj, ad_g2_conj, br12, sl3LeftTraceless, LinearMap.coe_mk, AddHom.coe_mk]; rw [ha, show matM1 (cyc2 T) (cyc2 (fun a b c => ∑ r, x.val r c * S a b r)) = matM1 (cyc2 T) (cyc2 S) * x.val from hM1 (cyc2 T) (cyc2 S) x]
    rw [e1, e2, e3, map_neg, map_neg, map_neg, trace_sl3LeftTraceless, trace_sl3LeftTraceless, trace_sl3LeftTraceless, show Matrix.trace (matM1 T S) = tDot T S from rfl, show Matrix.trace (matM1 (cyc1 T) (cyc1 S)) = tDot T S from (tDot_cyc T S).1, show Matrix.trace (matM1 (cyc2 T) (cyc2 S)) = tDot T S from (tDot_cyc T S).2]; ring
  have h1 : LinearMap.trace ℂ T27 (blk2 F) = -8 * tDot T S := by
    rw [trace_T27_eq_sum]
    have hv : ∀ i j k : Fin 3, blk2 F (t27Basis i j k) i j k = -((∑ r, S r j k * T r j k) + (∑ r, S i r k * T i r k) + (∑ r, S i j r * T i j r)) + T i j k * S i j k := fun i j k => by
      have haN : actG1 (-br12 (t27Basis i j k) S) T i j k = -actG1 (br12 (t27Basis i j k) S) T i j k := by simp only [actG1, Prod.fst_neg, Prod.snd_neg, NegMemClass.coe_neg, Matrix.neg_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hstep : blk2 F (t27Basis i j k) i j k = actG1 (br12 (t27Basis i j k) S) T i j k := by rw [← hF]; simp only [blk2, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, ad_g1_conj, ad_g2_conj, Pi.neg_apply, haN, neg_neg]
      rw [hstep]; simp only [actG1, br12, traceless3, matM1, cyc1, cyc2, t27Basis, NegMemClass.coe_neg, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      have hm1 : ∀ r, (∑ b, ∑ c, (if True ∧ j = b ∧ k = c then (1 : ℂ) else 0) * S r b c) = S r j k := fun r => by simpa using sum_ite_pair (fun b c => S r b c) j k
      have hm2 : ∀ r, (∑ b, ∑ c, (if i = c ∧ True ∧ k = b then (1 : ℂ) else 0) * S c r b) = S i r k := fun r => by rw [Finset.sum_comm]; simpa using sum_ite_pair (fun c b => S c r b) i k
      have hm3 : ∀ r, (∑ b, ∑ c, (if i = b ∧ j = c ∧ True then (1 : ℂ) else 0) * S b c r) = S i j r := fun r => by simpa using sum_ite_pair (fun b c => S b c r) i j
      have ht1 : Matrix.trace (Matrix.of fun a b => ∑ b', ∑ c', (if i = a ∧ j = b' ∧ k = c' then (1 : ℂ) else 0) * S b b' c') = S i j k := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; rw [Finset.sum_eq_single i (fun _ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simpa using sum_ite_pair (fun b' c' => S i b' c') j k
      have ht2 : Matrix.trace (Matrix.of fun a b => ∑ b', ∑ c', (if i = c' ∧ j = a ∧ k = b' then (1 : ℂ) else 0) * S c' b b') = S i j k := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; rw [Finset.sum_eq_single j (fun _ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_comm]; simpa using sum_ite_pair (fun c' b' => S c' j b') i k
      have ht3 : Matrix.trace (Matrix.of fun a b => ∑ b', ∑ c', (if i = b' ∧ j = c' ∧ k = a then (1 : ℂ) else 0) * S b' c' b) = S i j k := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; rw [Finset.sum_eq_single k (fun _ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simpa using sum_ite_pair (fun b' c' => S b' c' k) i j
      rw [ht1, ht2, ht3]; simp_rw [hm1, hm2, hm3]
      simp only [Finset.sum_add_distrib, sub_mul, neg_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hv, tDot, Fin.sum_univ_three]; ring
  have h2 : LinearMap.trace ℂ T27 (blk3 F) = -8 * tDot T S := by
    rw [trace_T27_eq_sum]
    have hv : ∀ p q r : Fin 3, blk3 F (t27Basis p q r) p q r = -(T (p + 1) (q + 1) (r + 1) * S (p + 1) (q + 1) (r + 1) + T (p + 1) (q + 1) (r + 2) * S (p + 1) (q + 1) (r + 2) + T (p + 1) (q + 2) (r + 1) * S (p + 1) (q + 2) (r + 1) + T (p + 1) (q + 2) (r + 2) * S (p + 1) (q + 2) (r + 2) + T (p + 2) (q + 1) (r + 1) * S (p + 2) (q + 1) (r + 1) + T (p + 2) (q + 1) (r + 2) * S (p + 2) (q + 1) (r + 2) + T (p + 2) (q + 2) (r + 1) * S (p + 2) (q + 2) (r + 1) + T (p + 2) (q + 2) (r + 2) * S (p + 2) (q + 2) (r + 2)) := fun p q r => by
      have htN : ∀ U V : T27, tCross U (-V) = -tCross U V := fun U V => by funext i j k; simp [tCross]; ring
      have hstep : blk3 F (t27Basis p q r) p q r = tCross T (tCross S (t27Basis p q r)) p q r := by rw [← hF]; simp only [blk3, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.inr_apply, LinearMap.snd_apply, ad_g1_conj, ad_g2_conj, htN, neg_neg]
      rw [hstep]; simp only [tCross, t27Basis, (f3_arith _).1, (f3_arith _).2.1, (f3_arith _).2.2.1, (f3_arith _).2.2.2.1, (f3_arith _).2.2.2.2.1, (f3_arith _).2.2.2.2.2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]; ring
    simp_rw [hv, Finset.sum_neg_distrib, Finset.sum_add_distrib, tDot_shift (fun p q r => T p q r * S p q r)]; unfold tDot; ring
  rw [h0, h1, h2]; ring

private lemma e6AdjRep_quadTrace_zero (A B : e6Subalg) (hF : LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep B) = 0)
    (h0 : ∀ z, ((e6SubalgEquiv.conj (e6AdjRep A) * e6SubalgEquiv.conj (e6AdjRep B)) (z, 0, 0)).1 = 0)
    (h1 : ∀ T, ((e6SubalgEquiv.conj (e6AdjRep A) * e6SubalgEquiv.conj (e6AdjRep B)) (0, T, 0)).2.1 = 0)
    (h2 : ∀ S, ((e6SubalgEquiv.conj (e6AdjRep A) * e6SubalgEquiv.conj (e6AdjRep B)) (0, 0, S)).2.2 = 0) :
    LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep B) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep B) := by
  have htr0 : ∀ F : Module.End ℂ E6Tri, (∀ z, (F (z, 0, 0)).1 = 0) → (∀ T, (F (0, T, 0)).2.1 = 0) → (∀ S, (F (0, 0, S)).2.2 = 0) → LinearMap.trace ℂ E6Tri F = 0 := fun F g0 g1 g2 => by rw [trace_prod3_blocks, show blk1 F = 0 from LinearMap.ext g0, show blk2 F = 0 from LinearMap.ext g1, show blk3 F = 0 from LinearMap.ext g2]; simp
  rw [hF, mul_zero, ← LinearMap.trace_conj' _ e6SubalgEquiv, conj_mul]; exact htr0 _ h0 h1 h2

/-- **Exceptional `E₆` Quadratic Dynkin Trace Identity (`h^∨ / T(27) = 12 / 3 = 4`):** `Tr_{78}(ad_X ∘ ad_Y) = 4 · Tr_{27}(X ∘ Y)`. -/
theorem e6AdjRep_quadTrace (X Y : e6Subalg) :
    LinearMap.trace ℂ e6Subalg (e6AdjRep X * e6AdjRep Y) = 4 * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) := by
  obtain ⟨⟨x, T₁, S₁⟩, rfl⟩ := e6SubalgEquiv.symm.surjective X; obtain ⟨⟨y, T₂, S₂⟩, rfl⟩ := e6SubalgEquiv.symm.surjective Y
  have hsp : ∀ (z : G0) (U V : T27), e6SubalgEquiv.symm (z, U, V) = g0Op z + g1Op U + g2Op V := fun z U V => by apply e6SubalgEquiv.injective; rw [LinearEquiv.apply_symm_apply, map_add, map_add]; exact Prod.ext (by simp [g0Op, g1Op, g2Op]) (Prod.ext (by simp [g0Op, g1Op, g2Op]) (by simp [g0Op, g1Op, g2Op]))
  have haA : ∀ A B : e6Subalg, e6AdjRep (A + B) = e6AdjRep A + e6AdjRep B := fun A B => LinearMap.ext fun C => add_lie A B C
  have hsym : ∀ A B : e6Subalg, (LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep B) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep B)) → LinearMap.trace ℂ e6Subalg (e6AdjRep B * e6AdjRep A) = 4 * LinearMap.trace ℂ V27 (e6FundRep B * e6FundRep A) := fun A B h =>
    (LinearMap.trace_mul_comm ℂ (e6AdjRep B) (e6AdjRep A)).trans (h.trans (congrArg (4 * ·) (LinearMap.trace_mul_comm ℂ (e6FundRep A) (e6FundRep B))))
  have hL : ∀ A B C : e6Subalg, (LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep C) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep C)) → (LinearMap.trace ℂ e6Subalg (e6AdjRep B * e6AdjRep C) = 4 * LinearMap.trace ℂ V27 (e6FundRep B * e6FundRep C)) → LinearMap.trace ℂ e6Subalg (e6AdjRep (A + B) * e6AdjRep C) = 4 * LinearMap.trace ℂ V27 (e6FundRep (A + B) * e6FundRep C) := fun A B C hA hB =>
    ((congrArg (LinearMap.trace ℂ e6Subalg) ((congrArg (· * e6AdjRep C) (haA A B)).trans (add_mul _ _ _))).trans (LinearMap.map_add (LinearMap.trace ℂ e6Subalg) _ _)).trans ((congrArg₂ (· + ·) hA hB).trans ((mul_add (4 : ℂ) _ _).symm.trans (congrArg (4 * ·) ((congrArg (LinearMap.trace ℂ V27) (add_mul (e6FundRep A) (e6FundRep B) (e6FundRep C))).trans (LinearMap.map_add (LinearMap.trace ℂ V27) _ _)).symm)))
  have hR : ∀ A B C : e6Subalg, (LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep B) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep B)) → (LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep C) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep C)) → LinearMap.trace ℂ e6Subalg (e6AdjRep A * e6AdjRep (B + C)) = 4 * LinearMap.trace ℂ V27 (e6FundRep A * e6FundRep (B + C)) := fun A B C hB hC =>
    ((congrArg (LinearMap.trace ℂ e6Subalg) ((congrArg (e6AdjRep A * ·) (haA B C)).trans (mul_add _ _ _))).trans (LinearMap.map_add (LinearMap.trace ℂ e6Subalg) _ _)).trans ((congrArg₂ (· + ·) hB hC).trans ((mul_add (4 : ℂ) _ _).symm.trans (congrArg (4 * ·) ((congrArg (LinearMap.trace ℂ V27) (mul_add (e6FundRep A) (e6FundRep B) (e6FundRep C))).trans (LinearMap.map_add (LinearMap.trace ℂ V27) _ _)).symm)))
  have hz01 : ∀ (z : G0) (T : T27), LinearMap.trace ℂ e6Subalg (e6AdjRep (g0Op z) * e6AdjRep (g1Op T)) = 4 * LinearMap.trace ℂ V27 (e6FundRep (g0Op z) * e6FundRep (g1Op T)) := fun z T => e6AdjRep_quadTrace_zero (g0Op z) (g1Op T) (by change LinearMap.trace ℂ V27 ((g0Op z).val * (g1Op T).val) = 0; rw [g0Op_val, g1Op_val]; exact trace_V27_zero _ (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g1End_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self]) (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g1End_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self]) (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g1End_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self])) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g1_conj, br12_zero, lie_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g1_conj, act_zeroL, act_zeroR, neg_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g1_conj, tCross_zero, neg_zero, act_zeroR])
  have hz02 : ∀ (z : G0) (S : T27), LinearMap.trace ℂ e6Subalg (e6AdjRep (g0Op z) * e6AdjRep (g2Op S)) = 4 * LinearMap.trace ℂ V27 (e6FundRep (g0Op z) * e6FundRep (g2Op S)) := fun z S => e6AdjRep_quadTrace_zero (g0Op z) (g2Op S) (by change LinearMap.trace ℂ V27 ((g0Op z).val * (g2Op S).val) = 0; rw [g0Op_val, g2Op_val]; exact trace_V27_zero _ (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.transpose_zero]) (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.transpose_zero]) (fun _ => by simp only [Module.End.mul_apply, g0End_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.transpose_zero])) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g2_conj, br12_zero, neg_zero, lie_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g2_conj, tCross_zero, neg_zero, act_zeroR]) (fun _ => by simp only [Module.End.mul_apply, ad_g0_conj, ad_g2_conj, act_zeroL, act_zeroR, neg_zero])
  have z11 := e6AdjRep_quadTrace_zero (g1Op T₁) (g1Op T₂) (by change LinearMap.trace ℂ V27 ((g1Op T₁).val * (g1Op T₂).val) = 0; rw [g1Op_val, g1Op_val]; exact trace_V27_zero _ (fun _ => by simp only [Module.End.mul_apply, g1End_apply, map_zero]) (fun _ => by simp only [Module.End.mul_apply, g1End_apply, map_zero]) (fun _ => by simp only [Module.End.mul_apply, g1End_apply, map_zero])) (fun _ => by simp only [Module.End.mul_apply, ad_g1_conj, tCross_zero, br12_zero, neg_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g1_conj, br12_zero, act_zeroL, neg_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g1_conj, act_zeroL, tCross_zero, neg_zero])
  have z22 := e6AdjRep_quadTrace_zero (g2Op S₁) (g2Op S₂) (by change LinearMap.trace ℂ V27 ((g2Op S₁).val * (g2Op S₂).val) = 0; rw [g2Op_val, g2Op_val]; exact trace_V27_zero _ (fun _ => by simp only [Module.End.mul_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.transpose_zero]) (fun _ => by simp only [Module.End.mul_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.transpose_zero]) (fun _ => by simp only [Module.End.mul_apply, g2End_apply, g1End_apply, sigmaEquiv_apply, map_zero, Matrix.transpose_zero])) (fun _ => by simp only [Module.End.mul_apply, ad_g2_conj, tCross_zero, br12_zero, neg_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g2_conj, act_zeroL, tCross_zero, neg_zero]) (fun _ => by simp only [Module.End.mul_apply, ad_g2_conj, br12_zero, act_zeroL, neg_zero])
  rw [hsp x T₁ S₁, hsp y T₂ S₂]; exact hL _ _ _ (hL _ _ _ (hR _ _ _ (hR _ _ _ (e6AdjRep_quadTrace_g00 x y) (hz01 x T₂)) (hz02 x S₂)) (hR _ _ _ (hR _ _ _ (hsym _ _ (hz01 y T₁)) z11) (e6AdjRep_quadTrace_g12 T₁ S₂))) (hR _ _ _ (hR _ _ _ (hsym _ _ (hz02 y S₁)) (hsym _ _ (e6AdjRep_quadTrace_g12 T₂ S₁))) z22)

theorem e6Subalg_killingForm_eq (X Y : e6Subalg) : killingForm ℂ e6Subalg X Y = 4 * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) := by rw [killingForm_apply_apply]; exact e6AdjRep_quadTrace X Y

/-- Invariant trace bilinear form `(X, Y) ↦ Tr_{27}(X ∘ Y)` on `e6Subalg`, nondegeneracy, and `[IsKilling]`. -/
def e6TraceBilin : LinearMap.BilinForm ℂ e6Subalg := LinearMap.mk₂ ℂ (fun X Y : e6Subalg => LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y)) (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)
theorem e6TraceBilin_nondegenerate : e6TraceBilin.Nondegenerate := by
  have hsep : ∀ X : e6Subalg, (∀ Y : e6Subalg, LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) = 0) → X = 0 := fun X hX => by
    obtain ⟨⟨⟨x₁, x₂, x₃⟩, T, S⟩, rfl⟩ := e6SubalgEquiv.symm.surjective X
    have htr0 : ∀ P : SL3, (∀ Q : SL3, Matrix.trace (P.val * Q.val) = 0) → P = 0 := fun P hP => Subtype.ext <| by
      ext i j; have hM : Matrix.trace (P.val * Matrix.single j i 1) = 0 := by have hsp : Matrix.single j i (1 : ℂ) = (traceless3 (Matrix.single j i 1)).val + ((3 : ℂ)⁻¹ * Matrix.trace (Matrix.single j i 1)) • (1 : Mat3) := (mat3EquivSL3Prodℂ.left_inv _).symm; rw [hsp, Matrix.mul_add, Matrix.trace_add, hP, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, sl3_trace, smul_zero]
      rwa [trace_mul_single3] at hM
    have hx1 : x₁ = 0 := htr0 x₁ fun y => by have h := hX (g0Op (y, 0, 0)); change LinearMap.trace ℂ V27 (trinifToEnd ((x₁, x₂, x₃), T, S) * trinifToEnd ((y, 0, 0), 0, 0)) = 0 at h; rw [e6FundRep_quadTrace_trinif] at h; simpa [tDot] using h
    have hx2 : x₂ = 0 := htr0 x₂ fun y => by have h := hX (g0Op (0, y, 0)); change LinearMap.trace ℂ V27 (trinifToEnd ((x₁, x₂, x₃), T, S) * trinifToEnd ((0, y, 0), 0, 0)) = 0 at h; rw [e6FundRep_quadTrace_trinif] at h; simpa [tDot] using h
    have hx3 : x₃ = 0 := htr0 x₃ fun y => by have h := hX (g0Op (0, 0, y)); change LinearMap.trace ℂ V27 (trinifToEnd ((x₁, x₂, x₃), T, S) * trinifToEnd ((0, 0, y), 0, 0)) = 0 at h; rw [e6FundRep_quadTrace_trinif] at h; simpa [tDot] using h
    have hT : T = 0 := funext fun i => funext fun j => funext fun k => by have h := hX (g2Op (t27Basis i j k)); change LinearMap.trace ℂ V27 (trinifToEnd ((x₁, x₂, x₃), T, S) * trinifToEnd (0, 0, t27Basis i j k)) = 0 at h; rw [e6FundRep_quadTrace_trinif] at h; fin_cases i <;> fin_cases j <;> fin_cases k <;> simpa [tDot, t27Basis, Fin.sum_univ_three] using h
    have hS : S = 0 := funext fun i => funext fun j => funext fun k => by have h := hX (g1Op (t27Basis i j k)); change LinearMap.trace ℂ V27 (trinifToEnd ((x₁, x₂, x₃), T, S) * trinifToEnd (0, t27Basis i j k, 0)) = 0 at h; rw [e6FundRep_quadTrace_trinif] at h; fin_cases i <;> fin_cases j <;> fin_cases k <;> simpa [tDot, t27Basis, Fin.sum_univ_three] using h
    simp [hx1, hx2, hx3, hT, hS]
  exact ⟨hsep, fun X hX => hsep X fun Y => by rw [LinearMap.trace_mul_comm]; exact hX Y⟩

instance e6Subalg_isKilling : LieAlgebra.IsKilling ℂ e6Subalg := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  exact ⟨fun hA => e6TraceBilin_nondegenerate.1 A fun B => (mul_eq_zero.mp (by have h := hA B; rw [e6Subalg_killingForm_eq, LinearMap.trace_mul_comm] at h; exact h)).resolve_left (by norm_num), fun h0 B => by rw [h0, map_zero]⟩

/-! ### 5. Full Off-Cartan Cubic Anomaly Vanishing (`27` & `78`), Witness & Calculator Bridge -/

private lemma e6_trace_g1_cube (U : T27) : LinearMap.trace ℂ V27 (g1End U * g1End U * g1End U) = 0 := by
  have hb : ∀ V : T27, LinearMap.trace ℂ Mat3 (blk1 (g1End V * g1End V * g1End V)) = 0 := fun V => by
    rw [trace_mat3_eq_sum]; change ∑ i, ∑ j, ((g1End V * g1End V * g1End V) (Matrix.single i j 1, 0, 0)).1 i j = 0
    simp only [Module.End.mul_apply, g1End_apply, g1B, cyc1, cyc2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.single, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add]; ring
  rw [trace_prod3_blocks, blk2_v27_rot, blk3_v27_rot, conj_mul, conj_mul, conj_mul, conj_mul, rotConj_g1End, rotConj_g1End, hb, hb, hb]; ring

private lemma e6_trace_g0_g1_g2 (x : G0) (T S : T27) : LinearMap.trace ℂ V27 (g0End x * (g1End T * g2End S + g2End S * g1End T)) = 0 := by
  have hb : ∀ (y : G0) (U V : T27), LinearMap.trace ℂ Mat3 (blk1 (g0End y * (g1End U * g2End V + g2End V * g1End U))) = -Matrix.trace (y.1.val * matM1 U V) + Matrix.trace (y.2.1.val * matM1 (cyc1 U) (cyc1 V)) := fun y U V => by
    rw [trace_mat3_eq_sum]
    have hM : ∀ i j a b : Fin 3, (((g1End U * g2End V) (Matrix.single i j 1, 0, 0)).1 + ((g2End V * g1End U) (Matrix.single i j 1, 0, 0)).1) a b = 2 * (∑ d, U a j d * V i b d) - (if j = b then matM1 U V a i else 0) - (if i = a then matM1 (cyc1 U) (cyc1 V) j b else 0) := fun i j a b => by
      have ⟨h1, h2⟩ := g1_g2_block1 U V (Matrix.single i j (1 : ℂ)); rw [h1, h2]
      have hA : (∑ b', ∑ c', ∑ d, U a b' d * V c' b d * Matrix.single i j (1 : ℂ) c' b') = ∑ d, U a j d * V i b d := by
        rw [Finset.sum_eq_single j (fun b' _ hb' => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d _ => by simp [Matrix.single, hb'.symm]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun c' _ hc' => Finset.sum_eq_zero fun d _ => by simp [Matrix.single, hc'.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
      have hB : (matM1 U V * Matrix.single i j (1 : ℂ)) a b = if j = b then matM1 U V a i else 0 := by by_cases hjb : j = b <;> simp [Matrix.mul_apply, Matrix.single, hjb]
      have hC : (Matrix.single i j (1 : ℂ) * matM1 (cyc1 U) (cyc1 V)) a b = if i = a then matM1 (cyc1 U) (cyc1 V) j b else 0 := by by_cases hia : i = a <;> simp [Matrix.mul_apply, Matrix.single, hia]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, hA, hB, hC]; ring
    have hv : ∀ i j : Fin 3, ((g0End y * (g1End U * g2End V + g2End V * g1End U)) (Matrix.single i j 1, 0, 0)).1 i j = 2 * ((∑ r, y.1.val i r * (∑ d, U r j d * V i j d)) - (∑ r, (∑ d, U i j d * V i r d) * y.2.1.val r j)) - (y.1.val * matM1 U V) i i + (matM1 U V) i i * y.2.1.val j j - y.1.val i i * (matM1 (cyc1 U) (cyc1 V)) j j + (matM1 (cyc1 U) (cyc1 V) * y.2.1.val) j j := fun i j => by
      change (y.1.val * (((g1End U * g2End V) (Matrix.single i j 1, 0, 0)).1 + ((g2End V * g1End U) (Matrix.single i j 1, 0, 0)).1) - (((g1End U * g2End V) (Matrix.single i j 1, 0, 0)).1 + ((g2End V * g1End U) (Matrix.single i j 1, 0, 0)).1) * y.2.1.val) i j = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, hM, ↓reduceIte, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum, Finset.sum_mul]
      have s1 : ∀ x d : Fin 3, y.1.val i x * (2 * (U x j d * V i j d)) = 2 * (y.1.val i x * (U x j d * V i j d)) := fun _ _ => by ring
      have s2 : ∀ x d : Fin 3, 2 * (U i j d * V i x d) * y.2.1.val x j = 2 * (U i j d * V i x d * y.2.1.val x j) := fun _ _ => by ring
      simp_rw [s1, s2]; ring
    have hid : ∑ i, ∑ j, ((g0End y * (g1End U * g2End V + g2End V * g1End U)) (Matrix.single i j 1, 0, 0)).1 i j = -Matrix.trace (y.1.val * matM1 U V) + Matrix.trace (y.2.1.val * matM1 (cyc1 U) (cyc1 V)) + Matrix.trace (matM1 U V) * Matrix.trace y.2.1.val - Matrix.trace (matM1 (cyc1 U) (cyc1 V)) * Matrix.trace y.1.val := by
      simp_rw [hv]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matM1, cyc1, Matrix.of_apply, Fin.sum_univ_three]; ring
    change ∑ i, ∑ j, ((g0End y * (g1End U * g2End V + g2End V * g1End U)) (Matrix.single i j 1, 0, 0)).1 i j = _; rw [hid, sl3_trace, sl3_trace]; ring
  rw [trace_prod3_blocks, blk2_v27_rot, blk3_v27_rot, conj_mul, map_add, conj_mul, conj_mul, rotConj_g0End, rotConj_g1End, rotConj_g2End, conj_mul, map_add, conj_mul, conj_mul, rotConj_g0End, rotConj_g1End, rotConj_g2End, hb, hb, hb, show cyc1 (cyc1 T) = cyc2 T from rfl, show cyc1 (cyc1 S) = cyc2 S from rfl, show cyc1 (cyc2 T) = T from rfl, show cyc1 (cyc2 S) = S from rfl]; ring

/-- **Off-Cartan Cubic Anomaly Vanishing (`27` of `E₆`):** `repSymCubicTraceK ℂ e6FundRep X Y Z = 0` for all `X, Y, Z : e6Subalg`. -/
theorem e6_fund_symCubicTrace_eq_zero (X Y Z : e6Subalg) : repSymCubicTraceK ℂ e6FundRep X Y Z = 0 := by
  have hdiag : ∀ W : e6Subalg, repSymCubicTraceK ℂ e6FundRep W W W = 0 := fun W => by
    rw [repSymCubicTraceK_diag]; obtain ⟨⟨x, T, S⟩, rfl⟩ := e6SubalgEquiv.symm.surjective W
    change 2 * LinearMap.trace ℂ V27 ((g0End x + g1End T + g2End S) ^ 3) = 0
    have h000 : LinearMap.trace ℂ V27 (g0End x * g0End x * g0End x) = 0 := by
      have hb : ∀ P Q : SL3, LinearMap.trace ℂ Mat3 ((lr3 P.val 1 - lr3 1 Q.val) * (lr3 P.val 1 - lr3 1 Q.val) * (lr3 P.val 1 - lr3 1 Q.val)) = 3 * Matrix.trace (P.val * P.val * P.val) - 3 * Matrix.trace (Q.val * Q.val * Q.val) := fun P Q => by simp only [sub_mul, mul_sub, lr3_mul, Matrix.mul_one, Matrix.one_mul, map_sub, trace_lr3, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sl3_trace, mul_zero, zero_mul, Matrix.mul_assoc]; ring
      have hm : ∀ P Q : SL3, ∀ M : Mat3, P.val * (P.val * (P.val * M - M * Q.val) - (P.val * M - M * Q.val) * Q.val) - (P.val * (P.val * M - M * Q.val) - (P.val * M - M * Q.val) * Q.val) * Q.val = ((lr3 P.val 1 - lr3 1 Q.val) * (lr3 P.val 1 - lr3 1 Q.val) * (lr3 P.val 1 - lr3 1 Q.val)) M := fun P Q M => by simp [lr3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [trace_prod3_blocks, show blk1 (g0End x * g0End x * g0End x) = _ from LinearMap.ext (hm x.1 x.2.1), show blk2 (g0End x * g0End x * g0End x) = _ from LinearMap.ext (hm x.2.1 x.2.2), show blk3 (g0End x * g0End x * g0End x) = _ from LinearMap.ext (hm x.2.2 x.1), hb, hb, hb]; ring
    have h222 : LinearMap.trace ℂ V27 (g2End S * g2End S * g2End S) = 0 := by rw [← LinearMap.trace_conj' _ sigmaEquiv, conj_mul, conj_mul, sigmaConj_g2End]; exact e6_trace_g1_cube (swap12 S)
    have hcyc : ∀ A B C : Module.End ℂ V27, LinearMap.trace ℂ V27 (A * B * C) = LinearMap.trace ℂ V27 (B * C * A) := fun A B C => by rw [mul_assoc, LinearMap.trace_mul_comm ℂ A (B * C)]
    have hmix : LinearMap.trace ℂ V27 (g0End x * g1End T * g2End S) + LinearMap.trace ℂ V27 (g0End x * g2End S * g1End T) = 0 := by rw [← map_add, mul_assoc, mul_assoc, ← mul_add]; exact e6_trace_g0_g1_g2 x T S
    have h001 : LinearMap.trace ℂ V27 (g0End x * g0End x * g1End T) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have h002 : LinearMap.trace ℂ V27 (g0End x * g0End x * g2End S) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
    have h011 : LinearMap.trace ℂ V27 (g0End x * g1End T * g1End T) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have h022 : LinearMap.trace ℂ V27 (g0End x * g2End S * g2End S) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
    have h112 : LinearMap.trace ℂ V27 (g1End T * g1End T * g2End S) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp); have h122 : LinearMap.trace ℂ V27 (g1End T * g2End S * g2End S) = 0 := trace_V27_zero _ (by simp) (by simp) (by simp)
    rw [show (g0End x + g1End T + g2End S) ^ 3 = (g0End x + g1End T + g2End S) * (g0End x + g1End T + g2End S) * (g0End x + g1End T + g2End S) by rw [pow_three, mul_assoc]]; simp only [add_mul, mul_add, map_add]
    rw [h000, e6_trace_g1_cube T, h222, h001, h002, h011, h022, h112, h122, hcyc (g0End x) (g1End T) (g0End x), hcyc (g1End T) (g0End x) (g0End x), h001, hcyc (g0End x) (g2End S) (g0End x), hcyc (g2End S) (g0End x) (g0End x), h002,
      hcyc (g1End T) (g1End T) (g0End x), hcyc (g1End T) (g0End x) (g1End T), h011, hcyc (g2End S) (g2End S) (g0End x), hcyc (g2End S) (g0End x) (g2End S), h022, hcyc (g1End T) (g2End S) (g1End T), hcyc (g2End S) (g1End T) (g1End T), h112,
      hcyc (g2End S) (g2End S) (g1End T), hcyc (g2End S) (g1End T) (g2End S), h122, hcyc (g2End S) (g1End T) (g0End x), hcyc (g1End T) (g0End x) (g2End S), hcyc (g1End T) (g2End S) (g0End x), hcyc (g2End S) (g0End x) (g1End T)]; linear_combination 6 * hmix
  exact sym3_polar_zero (repSymCubicTraceK ℂ e6FundRep) (repSymCubicTraceK_symm12 ℂ e6FundRep) (repSymCubicTraceK_symm23 ℂ e6FundRep) (fun a₁ a₂ b c => by simp [repSymCubicTraceK, map_add, add_mul, mul_add]; ring) hdiag X Y Z

/-- **Off-Cartan Cubic Anomaly Vanishing (`78` of `E₆`):** `repSymCubicTraceK ℂ e6AdjRep X Y Z = 0` for all `X, Y, Z : e6Subalg`. -/
theorem e6_adj_symCubicTrace_eq_zero (X Y Z : e6Subalg) : repSymCubicTraceK ℂ e6AdjRep X Y Z = 0 :=
  (repSymCubicTraceK_eq_zero_of_invariant_bilin e6AdjRep e6TraceBilin e6TraceBilin_nondegenerate fun W U V => by
    change LinearMap.trace ℂ V27 ((W.val * U.val - U.val * W.val) * V.val) + LinearMap.trace ℂ V27 (U.val * (W.val * V.val - V.val * W.val)) = 0
    rw [← map_add, show (W.val * U.val - U.val * W.val) * V.val + U.val * (W.val * V.val - V.val * W.val) = W.val * (U.val * V.val) - (U.val * V.val) * W.val by simp only [sub_mul, mul_sub, mul_assoc]; abel, map_sub, LinearMap.trace_mul_comm ℂ W.val _, sub_self]).1 X Y Z

/-- Explicit non-zero element `e6Witness ∈ e6Subalg` witnessing non-vacuity (`Tr_{27}(W²) = 12 ≠ 0`, `Tr_{78}(ad_W²) = 48`). -/
def e6WitnessSL3 : SL3 := ⟨Matrix.diagonal ![1, -1, 0], by change Matrix.trace (Matrix.diagonal ![1, -1, 0]) = 0; simp [Matrix.trace, Fin.sum_univ_three]⟩
def e6Witness : e6Subalg := g0Op (e6WitnessSL3, 0, 0)
theorem exists_e6_quadTrace_ne_zero : ∃ W : e6Subalg, LinearMap.trace ℂ V27 (e6FundRep W * e6FundRep W) = 12 ∧ LinearMap.trace ℂ V27 (e6FundRep W * e6FundRep W) ≠ 0 ∧ LinearMap.trace ℂ e6Subalg (e6AdjRep W * e6AdjRep W) = 48 := by
  have htr : LinearMap.trace ℂ V27 (e6FundRep e6Witness * e6FundRep e6Witness) = 12 := by rw [e6Witness, e6FundRep_quadTrace_g0 (e6WitnessSL3, 0, 0) (e6WitnessSL3, 0, 0)]; simp [e6WitnessSL3, Matrix.trace, Fin.sum_univ_three]; norm_num
  exact ⟨e6Witness, htr, by rw [htr]; norm_num, by rw [e6AdjRep_quadTrace, htr]; norm_num⟩

abbrev hwE6Adj : HighestWeight := toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]

/-- **Unified Exceptional `E₆(ℂ)` Trinification Representation-to-Formula Bridge Master Theorem:**
Links `finrank`, `trace`, and `repSymCubicTraceK` of `e6FundRep` (`27`) and `e6AdjRep` (`78`) to
`WeylDimensionFormula` and `CertifiedReductiveEnumerator`, with a non-zero witness. -/
theorem e6_trinification_rep_bridge_master (X Y Z : e6Subalg) :
    ((Module.finrank ℂ V27 : ℚ) = weylDimFromPosRoots posRootsE6 hwE6_27 ∧ (Module.finrank ℂ V27 : ℚ) = repDim .e6 hwE6_27 ∧ repSymCubicTraceK ℂ e6FundRep X Y Z = (repCubicAnomaly .e6 hwE6_27 : ℂ)) ∧
    ((Module.finrank ℂ e6Subalg : ℚ) = weylDimFromPosRoots posRootsE6 hwE6Adj ∧ (Module.finrank ℂ e6Subalg : ℚ) = repDim .e6 hwE6Adj ∧ (Module.finrank ℂ e6Subalg : ℚ) = dimAlgOf .e6 ∧ (78 : ℕ) ≤ Module.finrank ℂ e6Lie ∧
     LinearMap.trace ℂ e6Subalg (e6AdjRep X * e6AdjRep Y) = ((dynkinIndex posRootsE6 78 hwE6Adj / dynkinIndex posRootsE6 78 hwE6_27 : ℚ) : ℂ) * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) ∧
     repSymCubicTraceK ℂ e6AdjRep X Y Z = (repCubicAnomaly .e6 hwE6Adj : ℂ)) ∧
    (∃ W : e6Subalg, LinearMap.trace ℂ V27 (e6FundRep W * e6FundRep W) = 12 ∧ LinearMap.trace ℂ V27 (e6FundRep W * e6FundRep W) ≠ 0) := by
  have hd := exceptional_and_so10_dims; have hdimE6 : dimAlgOf .e6 = 78 := by have hlen : posRootsE6Z.length = 36 := (by decide); simp [dimAlgOf, posRootsE6, hlen]; norm_num
  obtain ⟨W, hW, hWne, _⟩ := exists_e6_quadTrace_ne_zero
  refine ⟨⟨by rw [finrank_V27, weylDim_E6_fund]; norm_num, by rw [finrank_V27, hd.2.2.2.2.2.2.2.1]; norm_num, by rw [e6_fund_symCubicTrace_eq_zero]; simp [repCubicAnomaly]⟩,
    ⟨by rw [finrank_e6Subalg, weylDim_E6_adj]; norm_num, by rw [finrank_e6Subalg, hd.2.2.2.2.2.2.2.2.1]; norm_num, by rw [finrank_e6Subalg, hdimE6]; norm_num, finrank_e6Lie_ge,
      by rw [dynkin_E6_adj_div_fund]; push_cast; exact e6AdjRep_quadTrace X Y, by rw [e6_adj_symCubicTrace_eq_zero]; simp [repCubicAnomaly]⟩, ⟨W, hW, hWne⟩⟩

end
end EverythingIsALie.Lie.E6TrinificationRepBridge
