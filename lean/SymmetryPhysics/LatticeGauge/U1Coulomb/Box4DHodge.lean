/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainModel
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal

/-!
# Discrete Hodge Spaces & Spectral Green's Operators on the Free-Boundary Box `Λ_L`

Constructs the finite-dimensional discrete Hodge operators and Green's functions on the
contractible free-boundary 4D cubical box `Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}`
(`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`):

1. **Tree-Gauge Space `Free1 L` & Spin-Wave Field `spinWaveField2 L S`:**
   - `freeOp1 L := π_free ∘ d₁* ∘ d₁` is symmetric and strictly positive definite on `Free1 L`.
   - `spinWaveField2 L S := d₁ (freeOp1⁻¹ (π_free (d₁* S)))` satisfies `d₁* (spinWaveField2 L S) = d₁* S`
     on EVERY edge of `Λ_L` (`bdAdj_spinWaveField2`).
2. **Closed 3-Cochain Space `W3 L = ker(d₃)` & Monopole Green's Operator `op3Inv L`:**
   - `op3 L := d₂ ∘ d₂*` on `W3 L` is symmetric, strictly positive definite, and bounded above by
     `24 I` (`inner_op3_le_24`), giving `⟨ρ, G₃ ρ⟩ ≥ (1 / 24) ‖ρ‖₂²` (`inner_op3Inv_ge`).
   - Exact local spanning-surface phase identity (`monopolePhase_eq_of_bd2_eq`): for EVERY
     `n ∈ ℤ^{C²(Λ_L)}` with `d₂ n = ρ`, `⟨ρ, φ_*⟩ = q ⟨n, S⟩ - q ⟨n, B_J⟩`.
3. **Monopole-Gas Expectation `monopoleExpect L β q S`** and summability `summable_monopole_weight`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

/-! ### 1. Spectral Inverse of Symmetric Positive-Definite Operators -/

section SpectralInverse

/-- Spectral inverse of a symmetric positive-definite linear operator on a finite-dimensional real
inner product space. -/
def symmPosDefInv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hS : T.IsSymmetric) (_hPos : ∀ x : V, x ≠ 0 → 0 < inner ℝ x (T x)) :
    V →ₗ[ℝ] V :=
  let d := Module.finrank ℝ V
  let e := hS.eigenvectorBasis (n := d) rfl
  let μ := hS.eigenvalues (n := d) rfl
  { toFun := fun v => ∑ k : Fin d, (inner ℝ (e k) v / μ k) • e k
    map_add' := fun u v => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_add_right, add_div, add_smul]
    map_smul' := fun r v => by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, mul_div_assoc, smul_smul]; rfl }

lemma symmPosDefInv_apply_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hS : T.IsSymmetric) (hPos : ∀ x : V, x ≠ 0 → 0 < inner ℝ x (T x)) (v : V) :
    T (symmPosDefInv hS hPos v) = v := by
  let d := Module.finrank ℝ V; let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have h := hPos (e k) (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
  simp only [symmPosDefInv, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  have hEq : (∑ k : Fin d, T ((inner ℝ (e k) v / μ k) • e k)) = ∑ k : Fin d, inner ℝ (e k) v • e k :=
    Finset.sum_congr rfl fun k _ => by
      rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl k]
      change (inner ℝ (e k) v / μ k) • (μ k • e k) = inner ℝ (e k) v • e k
      rw [smul_smul, div_mul_cancel₀ _ (hμPos k).ne']
  rw [hEq, e.sum_repr']

lemma symmPosDefInv_isSymmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hS : T.IsSymmetric) (hPos : ∀ x : V, x ≠ 0 → 0 < inner ℝ x (T x)) :
    (symmPosDefInv hS hPos).IsSymmetric := fun u v => by
  have hu := symmPosDefInv_apply_left hS hPos u; have hv := symmPosDefInv_apply_left hS hPos v
  calc inner ℝ (symmPosDefInv hS hPos u) v = inner ℝ (symmPosDefInv hS hPos u) (T (symmPosDefInv hS hPos v)) := by rw [hv]
    _ = inner ℝ (T (symmPosDefInv hS hPos u)) (symmPosDefInv hS hPos v) := (hS _ _).symm
    _ = inner ℝ u (symmPosDefInv hS hPos v) := by rw [hu]

lemma symmPosDefInv_apply_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hS : T.IsSymmetric) (hPos : ∀ x : V, x ≠ 0 → 0 < inner ℝ x (T x)) (v : V) :
    symmPosDefInv hS hPos (T v) = v := by
  have hInj : Function.Injective T := fun x y hxy => by
    by_contra hne
    have h0 : inner ℝ (x - y) (T (x - y)) = 0 := by rw [map_sub, sub_eq_zero.mpr hxy, inner_zero_right]
    exact (hPos (x - y) (sub_ne_zero.mpr hne)).ne' h0
  exact hInj (symmPosDefInv_apply_left hS hPos (T v))

end SpectralInverse

/-! ### 2. Tree-Gauge Space `Free1 L` & Spin-Wave Field `spinWaveField2` -/

section Free1Space

/-- Tree-gauge-fixed real 1-cochain subspace `Free1 L = {A | ∀ e ∈ T, A e = 0}`. -/
def Free1 (L : Fin 4 → ℕ) : Submodule ℝ (EuclideanSpace ℝ (BoxCell L 1)) where
  carrier := { A | ∀ e : BoxCell L 1, isTreeEdge e → A.ofLp e = 0 }
  add_mem' ha hb e he := by simp [ha e he, hb e he]
  zero_mem' _ _ := rfl
  smul_mem' r _ ha e he := by simp [ha e he]

/-- Symmetric operator `A ↦ π_free (d₁* d₁ A)` on `Free1 L`. -/
def freeOp1 (L : Fin 4 → ℕ) : Free1 L →ₗ[ℝ] Free1 L where
  toFun A := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ L 1 (bd ℝ L 1 A.1.ofLp) e),
    fun e he => by simp [he]⟩
  map_add' A B := Subtype.ext (by ext e; by_cases he : isTreeEdge e <;> simp [he, map_add])
  map_smul' r A := Subtype.ext (by ext e; by_cases he : isTreeEdge e <;> simp [he, map_smul])

lemma inner_free1_eq_bDot {L : Fin 4 → ℕ} (A B : Free1 L) :
    inner ℝ A B = bDot ℝ A.1.ofLp B.1.ofLp := by
  change ∑ e : BoxCell L 1, B.1.ofLp e * A.1.ofLp e = ∑ e : BoxCell L 1, A.1.ofLp e * B.1.ofLp e
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma inner_freeOp1_eq_bDot_bd {L : Fin 4 → ℕ} (A B : Free1 L) :
    inner ℝ A (freeOp1 L B) = bDot ℝ (bd ℝ L 1 A.1.ofLp) (bd ℝ L 1 B.1.ofLp) := by
  rw [inner_free1_eq_bDot, bDot_bd_eq_bdAdj]; unfold bDot
  refine Finset.sum_congr rfl fun e _ => ?_; dsimp only [freeOp1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases he : isTreeEdge e
  · rw [A.2 e he, zero_mul, zero_mul]
  · simp [he]

theorem freeOp1_isSymmetric (L : Fin 4 → ℕ) : (freeOp1 L).IsSymmetric := fun A B => by
  rw [inner_freeOp1_eq_bDot_bd, real_inner_comm, inner_freeOp1_eq_bDot_bd, bDot_comm]

theorem freeOp1_posDef (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {A : Free1 L} (hA : A ≠ 0) :
    0 < inner ℝ A (freeOp1 L A) := by
  rw [inner_freeOp1_eq_bDot_bd]
  refine lt_of_le_of_ne (bDot_nonneg _) fun hEq => hA ?_
  have hZero : bd ℝ L 1 A.1.ofLp = 0 := by
    ext p
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg (bd ℝ L 1 A.1.ofLp q)).mp hEq.symm p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp h1
  have hSelf := poincareH_one_bd_eq_self ℝ L A.2
  rw [hZero, map_zero] at hSelf
  exact Subtype.ext (by ext e; exact congrFun hSelf.symm e)

/-- Unique spin-wave 2-cochain `B_J := d₁ (freeOp1⁻¹ (π_free (d₁* S)))` on `Λ_L`. -/
def spinWaveField2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (S : BCochain ℝ L 2) : BCochain ℝ L 2 :=
  let rhs : Free1 L := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ L 1 S e), fun e he => by simp [he]⟩
  bd ℝ L 1 (symmPosDefInv (freeOp1_isSymmetric L) (fun _ h => freeOp1_posDef L h) rhs).1.ofLp

/-- Exact Hodge equation `d₁* (spinWaveField2 L S) = d₁* S` on EVERY edge of `Λ_L` (tree and free). -/
theorem bdAdj_spinWaveField2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (S : BCochain ℝ L 2) :
    bdAdj ℝ L 1 (spinWaveField2 L S) = bdAdj ℝ L 1 S := by
  let rhs : Free1 L := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ L 1 S e), fun e he => by simp [he]⟩
  let A_S := symmPosDefInv (freeOp1_isSymmetric L) (fun _ h => freeOp1_posDef L h) rhs
  have hSolve : freeOp1 L A_S = rhs := symmPosDefInv_apply_left _ _ rhs
  have hFree : ∀ g : BCochain ℝ L 1, (∀ e, isTreeEdge e → g e = 0) →
      bDot ℝ g (bdAdj ℝ L 1 (spinWaveField2 L S) - bdAdj ℝ L 1 S) = 0 := fun g hg => by
    let gF : Free1 L := ⟨WithLp.toLp 2 g, hg⟩
    have hIn : inner ℝ gF (freeOp1 L A_S) = inner ℝ gF rhs := congrArg (inner ℝ gF) hSolve
    rw [inner_freeOp1_eq_bDot_bd, bDot_bd_eq_bdAdj, inner_free1_eq_bDot] at hIn
    have hR : bDot ℝ g rhs.1.ofLp = bDot ℝ g (bdAdj ℝ L 1 S) := by
      unfold bDot; refine Finset.sum_congr rfl fun e _ => ?_; by_cases he : isTreeEdge e
      · rw [hg e he, zero_mul, zero_mul]
      · simp [rhs, he]
    rw [hR] at hIn
    unfold bDot; simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hIn
  classical ext e₀
  let δ : BCochain ℝ L 1 := Pi.single e₀ 1
  have hHom := poincareH_homotopy ℝ L 0 δ
  have hOrth : bDot ℝ δ (bdAdj ℝ L 1 (spinWaveField2 L S) - bdAdj ℝ L 1 S) = 0 := by
    rw [← hHom, bDot_add_left]
    have h1 : bDot ℝ (bd ℝ L 0 (poincareH ℝ L 0 δ)) (bdAdj ℝ L 1 (spinWaveField2 L S) - bdAdj ℝ L 1 S) = 0 := by
      rw [bDot_bd_eq_bdAdj, map_sub, bdAdj_comp_bdAdj, bdAdj_comp_bdAdj, sub_self]; unfold bDot; simp
    have h2 : bDot ℝ (poincareH ℝ L 1 (bd ℝ L 1 δ)) (bdAdj ℝ L 1 (spinWaveField2 L S) - bdAdj ℝ L 1 S) = 0 :=
      hFree _ fun _ he => poincareH_one_eq_zero_on_tree ℝ L _ he
    rw [h1, h2, add_zero]
  unfold bDot at hOrth; simp only [δ, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.sub_apply] at hOrth
  exact sub_eq_zero.mp hOrth

end Free1Space

/-! ### 3. Closed 3-Cochain Space `W3 L = ker(d₃)` & Monopole Green's Operator `G₃` -/

section MonopoleSpace

/-- Closed real 3-cochain subspace `W3 L = {ρ | d₃ ρ = 0}` on `Λ_L`. -/
def W3 (L : Fin 4 → ℕ) : Submodule ℝ (EuclideanSpace ℝ (BoxCell L 3)) where
  carrier := { ρ | bd ℝ L 3 ρ.ofLp = 0 }
  add_mem' {a b} ha hb := by change bd ℝ L 3 (a.ofLp + b.ofLp) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' r {a} ha := by change bd ℝ L 3 (r • a.ofLp) = 0; rw [map_smul, ha, smul_zero]

/-- Symmetric positive-definite monopole operator `op3 L = d₂ ∘ d₂*` on `W3 L`. -/
def op3 (L : Fin 4 → ℕ) : W3 L →ₗ[ℝ] W3 L where
  toFun ρ := ⟨WithLp.toLp 2 (bd ℝ L 2 (bdAdj ℝ L 2 ρ.1.ofLp)), bd_comp_bd ℝ L 2 _⟩
  map_add' ρ₁ ρ₂ := Subtype.ext (by ext c; exact congrFun (map_add ((bd ℝ L 2).comp (bdAdj ℝ L 2)) ρ₁.1.ofLp ρ₂.1.ofLp) c)
  map_smul' r ρ := Subtype.ext (by ext c; exact congrFun (map_smul ((bd ℝ L 2).comp (bdAdj ℝ L 2)) r ρ.1.ofLp) c)

lemma inner_w3_eq_bDot {L : Fin 4 → ℕ} (ρ₁ ρ₂ : W3 L) :
    inner ℝ ρ₁ ρ₂ = bDot ℝ ρ₁.1.ofLp ρ₂.1.ofLp := by
  change ∑ c : BoxCell L 3, ρ₂.1.ofLp c * ρ₁.1.ofLp c = ∑ c : BoxCell L 3, ρ₁.1.ofLp c * ρ₂.1.ofLp c
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma inner_op3_eq_bDot_bdAdj2 {L : Fin 4 → ℕ} (ρ₁ ρ₂ : W3 L) :
    inner ℝ ρ₁ (op3 L ρ₂) = bDot ℝ (bdAdj ℝ L 2 ρ₁.1.ofLp) (bdAdj ℝ L 2 ρ₂.1.ofLp) := by
  rw [inner_w3_eq_bDot, bDot_comm]
  exact (bDot_bd_eq_bdAdj ℝ (bdAdj ℝ L 2 ρ₂.1.ofLp) ρ₁.1.ofLp).trans (bDot_comm _ _ _)

theorem op3_isSymmetric (L : Fin 4 → ℕ) : (op3 L).IsSymmetric := fun ρ₁ ρ₂ => by
  rw [inner_op3_eq_bDot_bdAdj2, real_inner_comm, inner_op3_eq_bDot_bdAdj2, bDot_comm]

theorem op3_posDef (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {ρ : W3 L} (hρ : ρ ≠ 0) :
    0 < inner ℝ ρ (op3 L ρ) := by
  rw [inner_op3_eq_bDot_bdAdj2]
  refine lt_of_le_of_ne (bDot_nonneg _) fun hEq => hρ ?_
  have hAdj0 : bdAdj ℝ L 2 ρ.1.ofLp = 0 := by
    ext p
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg (bdAdj ℝ L 2 ρ.1.ofLp q)).mp hEq.symm p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp h1
  have hDot0 : bDot ℝ ρ.1.ofLp ρ.1.ofLp = 0 := by
    have hRec := bd_poincareH_of_closed ℝ L ρ.2
    have h1 : bDot ℝ (bd ℝ L 2 (poincareH ℝ L 2 ρ.1.ofLp)) ρ.1.ofLp = 0 := by
      rw [bDot_bd_eq_bdAdj, hAdj0]; unfold bDot; simp
    rwa [hRec] at h1
  exact Subtype.ext (by
    ext c
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg (ρ.1.ofLp q)).mp hDot0 c (Finset.mem_univ c)
    exact mul_self_eq_zero.mp h1)

theorem inner_op3_le_24 (L : Fin 4 → ℕ) (ρ : W3 L) :
    inner ℝ ρ (op3 L ρ) ≤ 24 * inner ℝ ρ ρ := by
  rw [inner_op3_eq_bDot_bdAdj2, inner_w3_eq_bDot]; exact bDot_bdAdj2_le ρ.1.ofLp

/-- Monopole Green's operator `G₃ = (d₂ d₂*)⁻¹` on `W3 L`. -/
def op3Inv (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] : W3 L →ₗ[ℝ] W3 L :=
  symmPosDefInv (op3_isSymmetric L) (fun _ h => op3_posDef L h)

lemma op3Inv_isSymmetric (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] : (op3Inv L).IsSymmetric :=
  symmPosDefInv_isSymmetric (op3_isSymmetric L) (fun _ h => op3_posDef L h)

/-- Canonical embedding of an integer closed 3-cochain `ρ ∈ ker(d₃)` into `W3 L`. -/
def intToW3 {L : Fin 4 → ℕ} (ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }) : W3 L :=
  ⟨WithLp.toLp 2 (fun c => (ρ.1 c : ℝ)), by
    ext c; have h := congrFun ρ.2 c
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Int.cast_id] at h ⊢
    have hCast : (∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : ℝ) *
        ((ρ.1 (boxFacePlus c μ hμ) : ℝ) - (ρ.1 (boxFaceMinus c μ hμ) : ℝ)) else 0) =
        ((∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then orientSign μ c.1.1.1 *
          (ρ.1 (boxFacePlus c μ hμ) - ρ.1 (boxFaceMinus c μ hμ)) else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hCast, h, Int.cast_zero]⟩

/-- Monopole background phase vector `φ_* := q • G₃ (d₂ S) ∈ W3 L`. -/
def monopolePhaseVec (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (q : ℤ) (S : BCochain ℤ L 2) : W3 L :=
  (q : ℝ) • op3Inv L ⟨WithLp.toLp 2 (bd ℝ L 2 (fun p => (S p : ℝ))), bd_comp_bd ℝ L 2 _⟩

/-- **Exact Local Spanning-Surface Phase Identity:** for EVERY integer 2-cochain `n` with `d₂ n = ρ`,
`⟨ρ, φ_*⟩ = q ⟨n, S⟩ - q ⟨n, B_J⟩`, where `B_J = spinWaveField2 L S`. -/
theorem monopolePhase_eq_of_bd2_eq (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (q : ℤ) (S : BCochain ℤ L 2)
    (ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }) (n : BCochain ℤ L 2) (hn : bd ℤ L 2 n = ρ.1) :
    inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) =
      (q : ℝ) * (bDot ℝ (fun p => (n p : ℝ)) (fun p => (S p : ℝ)) -
        bDot ℝ (fun p => (n p : ℝ)) (spinWaveField2 L (fun p => (S p : ℝ)))) := by
  let SR : BCochain ℝ L 2 := fun p => (S p : ℝ)
  let nR : BCochain ℝ L 2 := fun p => (n p : ℝ)
  let B_J : BCochain ℝ L 2 := spinWaveField2 L SR
  let y : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
  have hdn : bd ℝ L 2 nR = (intToW3 ρ).1.ofLp := by
    ext c; have h := congrFun hn c; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, nR, intToW3, Int.cast_id] at h ⊢
    have hCast : (∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then (orientSign μ c.1.1.1 : ℝ) *
        ((n (boxFacePlus c μ hμ) : ℝ) - (n (boxFaceMinus c μ hμ) : ℝ)) else 0) =
        ((∑ μ : Fin 4, if hμ : μ ∈ c.1.1.1 then orientSign μ c.1.1.1 *
          (n (boxFacePlus c μ hμ) - n (boxFaceMinus c μ hμ)) else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hCast, h]
  have hdy : bd ℝ L 2 y = (intToW3 ρ).1.ofLp :=
    congrArg (fun X : W3 L => X.1.ofLp) (symmPosDefInv_apply_left (op3_isSymmetric L) (fun _ h => op3_posDef L h) (intToW3 ρ))
  have hDiffClosed : bd ℝ L 2 (nR - y) = 0 := by rw [map_sub, hdn, hdy, sub_self]
  have hDiffExact : bd ℝ L 1 (poincareH ℝ L 1 (nR - y)) = nR - y := bd_poincareH_of_closed ℝ L hDiffClosed
  have hOrth : bDot ℝ (nR - y) (SR - B_J) = 0 := by
    rw [← hDiffExact, bDot_bd_eq_bdAdj, show bdAdj ℝ L 1 (SR - B_J) = 0 by rw [map_sub, bdAdj_spinWaveField2 L SR, sub_self]]
    unfold bDot; simp
  have hyOrthB : bDot ℝ y B_J = 0 := by
    unfold B_J spinWaveField2; rw [bDot_comm, bDot_bd_eq_bdAdj]; dsimp only [y]
    rw [bdAdj_comp_bdAdj]; unfold bDot; simp
  have hLHS : inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) = (q : ℝ) * bDot ℝ y SR := by
    let dS : W3 L := ⟨WithLp.toLp 2 (bd ℝ L 2 SR), bd_comp_bd ℝ L 2 SR⟩
    have h1 : inner ℝ (intToW3 ρ) ((q : ℝ) • op3Inv L dS) = (q : ℝ) * inner ℝ (intToW3 ρ) (op3Inv L dS) :=
      real_inner_smul_right (intToW3 ρ) (op3Inv L dS) (q : ℝ)
    change inner ℝ (intToW3 ρ) ((q : ℝ) • op3Inv L dS) = (q : ℝ) * bDot ℝ y SR
    rw [h1, ← op3Inv_isSymmetric L, inner_w3_eq_bDot, bDot_comm]
    exact congrArg ((q : ℝ) * ·) ((bDot_bd_eq_bdAdj ℝ SR (op3Inv L (intToW3 ρ)).1.ofLp).trans (bDot_comm _ _ _))
  have hSplit : bDot ℝ nR SR - bDot ℝ nR B_J = bDot ℝ y SR := by
    have h1 : bDot ℝ (nR - y) (SR - B_J) = bDot ℝ nR SR - bDot ℝ nR B_J - bDot ℝ y SR + bDot ℝ y B_J := by
      unfold bDot; simp only [Pi.sub_apply]
      have hPt : ∀ p, (nR p - y p) * (SR p - B_J p) = nR p * SR p - nR p * B_J p - y p * SR p + y p * B_J p := fun _ => by ring
      simp_rw [hPt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hLHS, hSplit]

/-- Exact uniform lower bound `⟨ρ, G₃ ρ⟩ ≥ (1 / 24) ‖ρ‖₂²` on `W3 L`. -/
theorem inner_op3Inv_ge (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (ρ : W3 L) :
    (1 / 24 : ℝ) * inner ℝ ρ ρ ≤ inner ℝ ρ (op3Inv L ρ) := by
  let hS := op3_isSymmetric L; let d := Module.finrank ℝ (W3 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have h := op3_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
  have hμLe : ∀ k : Fin d, μ k ≤ 24 := fun k => by
    have h := inner_op3_le_24 L (e k)
    rw [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
    change μ k ≤ 24 * 1 at h; linarith
  have hParseval1 : inner ℝ ρ ρ = ∑ k : Fin d, inner ℝ (e k) ρ ^ 2 := by
    rw [← e.sum_inner_mul_inner ρ ρ]; exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm ρ (e k), sq]
  have hParseval2 : inner ℝ ρ (op3Inv L ρ) = ∑ k : Fin d, inner ℝ (e k) ρ ^ 2 / μ k := by
    simp only [op3Inv, symmPosDefInv, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_comm ρ (e k)]; ring
  rw [hParseval1, hParseval2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm (24 : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (hμPos k) (hμLe k)) (sq_nonneg _)

/-- Summability of `exp(-2π² β ⟨ρ, G₃ ρ⟩)` over all integer monopole currents `ρ ∈ ker(d₃)`. -/
lemma summable_monopole_weight (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) :
    Summable (fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))) := by
  let c : ℝ := Real.pi ^ 2 * β / 12
  have hc : 0 < c := by positivity
  have hSum1 := summable_exp_neg_mul_sq hc
  have hAll : Summable (fun ρ : BCochain ℤ L 3 => Real.exp (-(c * bDot ℝ (fun x => (ρ x : ℝ)) (fun x => (ρ x : ℝ))))) := by
    have h := (tsum_finset_pi_prod (fun (_ : ℤ) => (Real.exp_pos _).le) hSum1 (Finset.univ : Finset (BoxCell L 3))).1
    let eqv : (BoxCell L 3 → ℤ) ≃ (↑(Finset.univ : Finset (BoxCell L 3)) → ℤ) :=
      { toFun := fun f x => f x.1, invFun := fun f x => f ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine (h.comp_injective eqv.injective).congr fun ρ => ?_
    dsimp only [Function.comp_apply]; rw [← Real.exp_sum]; congr 1
    unfold bDot; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    let eqCell : (↑(Finset.univ : Finset (BoxCell L 3))) ≃ BoxCell L 3 :=
      { toFun := fun x => x.1, invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Fintype.sum_equiv eqCell _ _ fun _ => by rw [sq]; rfl
  refine (hAll.comp_injective Subtype.val_injective).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun ρ => ?_
  refine Real.exp_le_exp.mpr ?_
  have hGe := inner_op3Inv_ge L (intToW3 ρ)
  rw [inner_w3_eq_bDot] at hGe
  have hDotEq : bDot ℝ (intToW3 ρ).1.ofLp (intToW3 ρ).1.ofLp = bDot ℝ (fun x => (ρ.1 x : ℝ)) (fun x => (ρ.1 x : ℝ)) := rfl
  rw [hDotEq] at hGe
  have hC : 0 < 2 * Real.pi ^ 2 * β := by positivity
  dsimp only [c]; nlinarith

/-- Monopole-gas expectation `M(β, q, S)` on `Λ_L`. -/
def monopoleExpect (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) (q : ℤ) (S : BCochain ℤ L 2) : ℝ :=
  (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S))) /
    (∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))))

end MonopoleSpace

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
