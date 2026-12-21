/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Compact `SO(n)`, `Sp(k)`, `Sp(1) ≅ SU(2)`, and `Spin(4) = SU(2) × SU(2) → SO(4)` Characters

Compact matrix groups `CompactSO n`, `CompactSp k`, and `CompactSU2` over Mathlib's
`Matrix.orthogonalGroup`, `Matrix.unitaryGroup`, and `Matrix.J`: compactness, fundamental/adjoint/
quadratic-tensor representations, all-rank characters and Clebsch-Gordan decompositions,
`CompactSp 1 ≃* CompactSU2`, and the spin double cover `spin4ToSO4 : CompactSU2 × CompactSU2 →* CompactSO 4`.
-/

noncomputable section
open Matrix Complex
open scoped Matrix

namespace EverythingIsALie.CompactLie
/-! ## Compactness of Matrix Unitary and Orthogonal Groups -/

lemma isCompact_unitaryGroup_set {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    IsCompact (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
    have heq : (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) =
        (fun U : Matrix n n 𝕜 => U * Uᴴ) ⁻¹' {1} := by
      ext U; simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul
      (continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))))
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : 𝕜) 1).of_isClosed_subset
    hclosed fun U hU i _ j _ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hU i j

instance instCompactSpaceUnitaryGroup {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    CompactSpace (Matrix.unitaryGroup n 𝕜) := isCompact_iff_compactSpace.mp isCompact_unitaryGroup_set
instance instCompactSpaceOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n] :
    CompactSpace (Matrix.orthogonalGroup n ℝ) := by
  change CompactSpace (Matrix.unitaryGroup n ℝ); infer_instance

/-! ## Generic Congruence Representations and Trace Formulas -/

section CongruenceTrace
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- Congruence endomorphism `X ↦ A * X * Aᵀ` on `Matrix ι ι 𝕜`. -/
def congLin (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 :=
  { toFun := fun X => A * X * Aᵀ
    map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun _ _ => by simp }

/-- Matrix transpose as a `𝕜`-linear endomorphism of `Matrix ι ι 𝕜`. -/
def transposeLin : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 :=
  { toFun := Matrix.transpose, map_add' := Matrix.transpose_add, map_smul' := Matrix.transpose_smul }

/-- Submodule `{X : Matrix ι ι 𝕜 | Xᵀ = ε • X}` of transpose `ε`-eigenvectors. -/
def transposeEigenspace (𝕜 ι : Type*) [Field 𝕜] (ε : 𝕜) : Submodule 𝕜 (Matrix ι ι 𝕜) where
  carrier := {X | Xᵀ = ε • X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by change (X + Y)ᵀ = ε • (X + Y); rw [Matrix.transpose_add, hX, hY, smul_add]
  smul_mem' c {X} hX := by change (c • X)ᵀ = ε • (c • X); rw [Matrix.transpose_smul, hX, smul_comm]

/-- Submodule `{X : Matrix ι ι 𝕜 | Xᵀ = ε • X ∧ ψ X = 0}`. -/
def transposeEigenspaceKer (𝕜 ι : Type*) [Field 𝕜] (ε : 𝕜) (ψ : Matrix ι ι 𝕜 →ₗ[𝕜] 𝕜) :
    Submodule 𝕜 (Matrix ι ι 𝕜) where
  carrier := {X | Xᵀ = ε • X ∧ ψ X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY :=
    ⟨by change (X + Y)ᵀ = ε • (X + Y); rw [Matrix.transpose_add, hX.1, hY.1, smul_add],
     by change ψ (X + Y) = 0; rw [map_add, hX.2, hY.2, add_zero]⟩
  smul_mem' c {X} hX :=
    ⟨by change (c • X)ᵀ = ε • (c • X); rw [Matrix.transpose_smul, hX.1, smul_comm],
     by change ψ (c • X) = 0; rw [map_smul, hX.2, smul_zero]⟩

/-- Congruence representation `g • X = ρ g * X * (ρ g)ᵀ` restricted to an invariant submodule. -/
def congSubmoduleRep {G : Type*} [Group G] (ρ : G →* Matrix ι ι 𝕜)
    (U : Submodule 𝕜 (Matrix ι ι 𝕜)) (hinv : ∀ g X, X ∈ U → ρ g * X * (ρ g)ᵀ ∈ U) :
    G →* Module.End 𝕜 U where
  toFun g :=
    { toFun := fun X => ⟨ρ g * X.1 * (ρ g)ᵀ, hinv g X.1 X.2⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  map_one' := by ext X i j; simp [map_one]
  map_mul' g₁ g₂ := by
    ext X i j
    change ((ρ (g₁ * g₂)) * X.1 * (ρ (g₁ * g₂))ᵀ) i j = (ρ g₁ * (ρ g₂ * X.1 * (ρ g₂)ᵀ) * (ρ g₁)ᵀ) i j
    rw [map_mul, Matrix.transpose_mul]; simp [Matrix.mul_assoc]

/-- Congruence representation on `transposeEigenspace 𝕜 ι ε`. -/
def congEigenspaceRep {G : Type*} [Group G] (ρ : G →* Matrix ι ι 𝕜) (ε : 𝕜) :
    G →* Module.End 𝕜 (transposeEigenspace 𝕜 ι ε) :=
  congSubmoduleRep ρ (transposeEigenspace 𝕜 ι ε) fun g X hX => by
    change (ρ g * X * (ρ g)ᵀ)ᵀ = ε • (ρ g * X * (ρ g)ᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX]; simp [Matrix.mul_assoc]

private def symProj (ε : 𝕜) : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 :=
  (2⁻¹ : 𝕜) • (LinearMap.id + ε • transposeLin)
omit [Fintype ι] [DecidableEq ι] in
private lemma symProj_transpose [CharZero 𝕜] {ε : 𝕜} (hε : ε * ε = 1) (X : Matrix ι ι 𝕜) :
    (symProj ε X)ᵀ = ε • symProj ε X := Matrix.ext fun i j => by
  change (2⁻¹ : 𝕜) * (X j i + ε * X i j) = ε * ((2⁻¹ : 𝕜) * (X i j + ε * X j i))
  linear_combination -(2⁻¹ * X j i) * hε
omit [Fintype ι] [DecidableEq ι] in
private lemma symProj_fix [CharZero 𝕜] {ε : 𝕜} (hε : ε * ε = 1) {X : Matrix ι ι 𝕜}
    (hX : Xᵀ = ε • X) : symProj ε X = X := Matrix.ext fun i j => by
  have h : X j i = ε * X i j := congrFun (congrFun hX i) j
  change (2⁻¹ : 𝕜) * (X i j + ε * X j i) = X i j; rw [h]; linear_combination (2⁻¹ * X i j) * hε
private lemma trace_restrict_comp_proj {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [Module.Finite 𝕜 M] (U : Submodule 𝕜 M) (p : M →ₗ[𝕜] U) (hp : ∀ x : U, p x.1 = x)
    (f : M →ₗ[𝕜] M) (fU : U →ₗ[𝕜] U) (hf : ∀ x : U, (fU x).1 = f x.1) :
    LinearMap.trace 𝕜 U fU = LinearMap.trace 𝕜 M (f.comp (U.subtype.comp p)) := by
  have h1 : fU = (fU.comp p).comp U.subtype := by ext x; simp [hp x]
  have h2 : U.subtype.comp (fU.comp p) = f.comp (U.subtype.comp p) := by ext x; exact hf (p x)
  rw [h1, LinearMap.trace_comp_comm', h2]
private lemma trace_rankOne {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module.Finite 𝕜 M]
    (φ : M →ₗ[𝕜] 𝕜) (v : M) : LinearMap.trace 𝕜 M (φ.smulRight v) = φ v := by
  have h : φ.smulRight v = (LinearMap.toSpanSingleton 𝕜 M v).comp φ := by ext x; simp
  rw [h, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace 𝕜 (Module.Basis.singleton Unit 𝕜)]
  simp [Matrix.trace]
private lemma stdBasis_repr_apply (X : Matrix ι ι 𝕜) (p : ι × ι) :
    (Matrix.stdBasis 𝕜 ι ι).repr X p = X p.1 p.2 := by
  have hX : X = ∑ q : ι × ι, X q.1 q.2 • Matrix.stdBasis 𝕜 ι ι q := Matrix.ext fun i j => by
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [Matrix.smul_apply, Matrix.stdBasis_eq_single, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hX]; simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
private lemma trace_cong_proj [CharZero 𝕜] (ε : 𝕜) (A : Matrix ι ι 𝕜) :
    LinearMap.trace 𝕜 (Matrix ι ι 𝕜) ((congLin A).comp (symProj ε)) =
      (A.trace ^ 2 + ε * (A * A).trace) / 2 := by
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (Matrix.stdBasis 𝕜 ι ι)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, stdBasis_repr_apply,
    LinearMap.comp_apply, congLin, symProj, transposeLin, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hd : ∀ p : ι × ι,
      (A * ((2⁻¹ : 𝕜) • (Matrix.stdBasis 𝕜 ι ι p + ε • (Matrix.stdBasis 𝕜 ι ι p)ᵀ)) * Aᵀ) p.1 p.2 =
      2⁻¹ * (A p.1 p.1 * A p.2 p.2 + ε * (A p.1 p.2 * A p.2 p.1)) := fun ⟨i, j⟩ => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.stdBasis_eq_single, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ite_mul, zero_mul]
  simp_rw [hd]; rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← sq, div_eq_inv_mul]; simp [Matrix.mul_apply]
private lemma trace_cong_eigenspace [CharZero 𝕜] (ε : 𝕜) (hε : ε * ε = 1)
    (A : Matrix ι ι 𝕜) (fU : Module.End 𝕜 (transposeEigenspace 𝕜 ι ε))
    (hf : ∀ X : transposeEigenspace 𝕜 ι ε, (fU X).1 = A * X.1 * Aᵀ) :
    LinearMap.trace 𝕜 (transposeEigenspace 𝕜 ι ε) fU = (A.trace ^ 2 + ε * (A * A).trace) / 2 := by
  let p : Matrix ι ι 𝕜 →ₗ[𝕜] transposeEigenspace 𝕜 ι ε :=
    { toFun := fun X => ⟨symProj ε X, symProj_transpose hε X⟩
      map_add' := fun X Y => Subtype.ext (map_add (symProj ε) X Y)
      map_smul' := fun c X => Subtype.ext (map_smul (symProj ε) c X) }
  rw [trace_restrict_comp_proj _ p (fun X => Subtype.ext (symProj_fix hε X.2)) (congLin A) fU hf]
  exact trace_cong_proj ε A
private lemma trace_cong_eigenspaceKer [CharZero 𝕜] (ε : 𝕜) (hε : ε * ε = 1)
    (ψ : Matrix ι ι 𝕜 →ₗ[𝕜] 𝕜) (v : Matrix ι ι 𝕜) (hvT : vᵀ = ε • v) (hψv : ψ v ≠ 0)
    (A : Matrix ι ι 𝕜) (fU : Module.End 𝕜 (transposeEigenspaceKer 𝕜 ι ε ψ))
    (hf : ∀ X : transposeEigenspaceKer 𝕜 ι ε ψ, (fU X).1 = A * X.1 * Aᵀ) (hfv : A * v * Aᵀ = v) :
    LinearMap.trace 𝕜 (transposeEigenspaceKer 𝕜 ι ε ψ) fU = (A.trace ^ 2 + ε * (A * A).trace) / 2 - 1 := by
  let φ : Matrix ι ι 𝕜 →ₗ[𝕜] 𝕜 := (ψ v)⁻¹ • ψ
  let Q : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix ι ι 𝕜 := symProj ε - (φ.comp (symProj ε)).smulRight v
  let p : Matrix ι ι 𝕜 →ₗ[𝕜] transposeEigenspaceKer 𝕜 ι ε ψ :=
    { toFun := fun X => ⟨Q X, ⟨by
        change (symProj ε X - φ (symProj ε X) • v)ᵀ = ε • (symProj ε X - φ (symProj ε X) • v)
        rw [Matrix.transpose_sub, Matrix.transpose_smul, symProj_transpose hε, hvT, smul_sub, smul_comm],
        by change ψ (symProj ε X - ((ψ v)⁻¹ * ψ (symProj ε X)) • v) = 0
           rw [map_sub, map_smul, smul_eq_mul]; field_simp [hψv]; ring⟩⟩
      map_add' := fun X Y => Subtype.ext (map_add Q X Y)
      map_smul' := fun c X => Subtype.ext (map_smul Q c X) }
  have hp : ∀ X : transposeEigenspaceKer 𝕜 ι ε ψ, p X.1 = X := fun X => Subtype.ext (by
    change symProj ε X.1 - φ (symProj ε X.1) • v = X.1; rw [symProj_fix hε X.2.1]; simp [φ, X.2.2])
  rw [trace_restrict_comp_proj _ p hp (congLin A) fU hf]
  have hcomp : (congLin A).comp ((transposeEigenspaceKer 𝕜 ι ε ψ).subtype.comp p) =
      (congLin A).comp (symProj ε) - (φ.comp (symProj ε)).smulRight v := by
    ext X i j; change (A * (symProj ε X - φ (symProj ε X) • v) * Aᵀ) i j = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hfv]; rfl
  rw [hcomp, map_sub, trace_cong_proj ε A, trace_rankOne]; simp [symProj_fix hε hvT, φ, inv_mul_cancel₀ hψv]

end CongruenceTrace

/-! ## Section 1: Compact Special Orthogonal Group `CompactSO n` -/

/-- Compact special orthogonal group `SO(n) = {O ∈ O(n) | det O = 1}`. -/
abbrev CompactSO (n : ℕ) := {O : Matrix.orthogonalGroup (Fin n) ℝ // O.1.det = 1}
instance instGroupCompactSO (n : ℕ) : Group (CompactSO n) :=
  { one := ⟨1, Matrix.det_one⟩, mul := fun O₁ O₂ => ⟨O₁.1 * O₂.1, by simp [Matrix.det_mul, O₁.2, O₂.2]⟩
    inv := fun O => ⟨O.1⁻¹, by change O.1.1ᵀ.det = 1; rw [Matrix.det_transpose, O.2]⟩
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1), one_mul := fun a => Subtype.ext (one_mul a.1)
    mul_one := fun a => Subtype.ext (mul_one a.1), inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel a.1) }
instance instCompactSpaceCompactSO (n : ℕ) : CompactSpace (CompactSO n) :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage continuous_subtype_val.matrix_det).isCompact

/-- Fundamental vector representation of `CompactSO n` on `Fin n → ℝ`. -/
def soVecGroupRep (n : ℕ) : CompactSO n →* Module.End ℝ (Fin n → ℝ) :=
  ⟨⟨fun O => Matrix.toLin' O.1.1, Matrix.toLin'_one⟩, fun O₁ O₂ => Matrix.toLin'_mul O₁.1.1 O₂.1.1⟩
/-- Skew-symmetric matrices `{X : Mₙ(ℝ) | Xᵀ = -X}` and adjoint representation `O • X = O X Oᵀ`. -/
abbrev soAdjSpace (n : ℕ) := transposeEigenspace ℝ (Fin n) (-1)
def soAdjGroupRep (n : ℕ) : CompactSO n →* Module.End ℝ (soAdjSpace n) :=
  congEigenspaceRep ⟨⟨fun O : CompactSO n => O.1.1, rfl⟩, fun _ _ => rfl⟩ (-1)
/-- Traceless symmetric matrices `{X : Mₙ(ℝ) | Xᵀ = X ∧ Tr X = 0}` and representation `O • X = O X Oᵀ`. -/
abbrev soSym2TracelessSpace (n : ℕ) :=
  transposeEigenspaceKer ℝ (Fin n) 1 (Matrix.traceLinearMap (Fin n) ℝ ℝ)
def soSym2TracelessGroupRep (n : ℕ) : CompactSO n →* Module.End ℝ (soSym2TracelessSpace n) :=
  congSubmoduleRep ⟨⟨fun O : CompactSO n => O.1.1, rfl⟩, fun _ _ => rfl⟩ (soSym2TracelessSpace n)
    fun O X hX => ⟨by
      change (O.1.1 * X * O.1.1ᵀ)ᵀ = (1 : ℝ) • (O.1.1 * X * O.1.1ᵀ)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.1]; simp [Matrix.mul_assoc],
    by change (O.1.1 * X * O.1.1ᵀ).trace = 0
       have hOT : O.1.1ᵀ * O.1.1 = 1 := by have h := O.1.2; rw [Matrix.mem_orthogonalGroup_iff'] at h; exact h
       rw [Matrix.trace_mul_cycle, hOT, Matrix.one_mul]; exact hX.2⟩

/-- Exact character of the vector representation of `CompactSO n`. -/
theorem char_soVecGroupRep (n : ℕ) (O : CompactSO n) :
    LinearMap.trace ℝ (Fin n → ℝ) (soVecGroupRep n O) = O.1.1.trace := by
  change LinearMap.trace ℝ (Fin n → ℝ) (Matrix.toLin' O.1.1) = O.1.1.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))]; simp

/-- Exact all-`n` character of the adjoint representation `Λ²(n)` of `CompactSO n`. -/
theorem char_soAdjGroupRep (n : ℕ) (O : CompactSO n) :
    LinearMap.trace ℝ (soAdjSpace n) (soAdjGroupRep n O) =
      ((O.1.1.trace) ^ 2 - (O.1.1 * O.1.1).trace) / 2 := by
  simpa [sub_eq_add_neg] using
    trace_cong_eigenspace (-1 : ℝ) (by norm_num) O.1.1 (soAdjGroupRep n O) (fun _ => rfl)

/-- Exact all-`n` (`n ≥ 1`) character of the traceless symmetric-square representation of `SO(n)`. -/
theorem char_soSym2TracelessGroupRep (n : ℕ) (hn : 1 ≤ n) (O : CompactSO n) :
    LinearMap.trace ℝ (soSym2TracelessSpace n) (soSym2TracelessGroupRep n O) =
      ((O.1.1.trace) ^ 2 + (O.1.1 * O.1.1).trace) / 2 - 1 := by
  have hOO : O.1.1 * O.1.1ᵀ = 1 := by have h := O.1.2; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
  simpa using trace_cong_eigenspaceKer (1 : ℝ) (by norm_num) (Matrix.traceLinearMap (Fin n) ℝ ℝ) 1
    (by simp) (by simp [Matrix.trace_one, Fintype.card_fin, Nat.one_le_iff_ne_zero.mp hn])
    O.1.1 (soSym2TracelessGroupRep n O) (fun _ => rfl) (by rw [Matrix.mul_one, hOO])

/-- Clebsch-Gordan character-ring decomposition `V ⊗ V = Λ²(V) ⊕ Sym²₀(V) ⊕ 1` for `SO(n)`. -/
theorem char_soVec_sq_decomp (n : ℕ) (hn : 1 ≤ n) (O : CompactSO n) :
    (LinearMap.trace ℝ (Fin n → ℝ) (soVecGroupRep n O)) ^ 2 =
      LinearMap.trace ℝ (soAdjSpace n) (soAdjGroupRep n O) +
      LinearMap.trace ℝ (soSym2TracelessSpace n) (soSym2TracelessGroupRep n O) + 1 := by
  rw [char_soVecGroupRep, char_soAdjGroupRep, char_soSym2TracelessGroupRep n hn]; ring

/-! ## Section 2: Compact Symplectic Group `CompactSp k` and `Sp(1) ≅ SU(2)` -/

/-- Compact symplectic group `Sp(k) = U(2k) ∩ Sp(2k, ℂ)`. -/
abbrev CompactSp (k : ℕ) :=
  {U : Matrix.unitaryGroup (Fin k ⊕ Fin k) ℂ // U.1ᵀ * Matrix.J (Fin k) ℂ * U.1 = Matrix.J (Fin k) ℂ}
lemma compactSp_mul_J_transpose {k : ℕ} (U : CompactSp k) :
    U.1.1 * Matrix.J (Fin k) ℂ * U.1.1ᵀ = Matrix.J (Fin k) ℂ :=
  SymplecticGroup.mem_iff.mp (SymplecticGroup.mem_iff'.mpr U.2)
instance instGroupCompactSp (k : ℕ) : Group (CompactSp k) :=
  { one := ⟨1, by simp⟩
    mul := fun U₁ U₂ => ⟨U₁.1 * U₂.1, by
      change (U₁.1.1 * U₂.1.1)ᵀ * Matrix.J (Fin k) ℂ * (U₁.1.1 * U₂.1.1) = Matrix.J (Fin k) ℂ
      rw [Matrix.transpose_mul]
      calc U₂.1.1ᵀ * U₁.1.1ᵀ * Matrix.J (Fin k) ℂ * (U₁.1.1 * U₂.1.1)
          = U₂.1.1ᵀ * (U₁.1.1ᵀ * Matrix.J (Fin k) ℂ * U₁.1.1) * U₂.1.1 := by simp [Matrix.mul_assoc]
        _ = Matrix.J (Fin k) ℂ := by rw [U₁.2, U₂.2]⟩
    inv := fun U => ⟨U.1⁻¹, by
      have hmap := congrArg (Matrix.map · (starRingEnd ℂ)) U.2
      have h1 : (U.1.1ᵀ * Matrix.J (Fin k) ℂ * U.1.1).map (starRingEnd ℂ) =
          U.1.1ᴴ * Matrix.J (Fin k) ℂ * (U.1.1ᴴ)ᵀ := by rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_J]; rfl
      rw [h1, Matrix.map_J] at hmap; exact SymplecticGroup.mem_iff'.mp (SymplecticGroup.mem_iff.mpr hmap)⟩
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1), one_mul := fun a => Subtype.ext (one_mul a.1)
    mul_one := fun a => Subtype.ext (mul_one a.1), inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel a.1) }
instance instCompactSpaceCompactSp (k : ℕ) : CompactSpace (CompactSp k) := by
  have hT : Continuous fun U : Matrix.unitaryGroup (Fin k ⊕ Fin k) ℂ => U.1ᵀ :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  exact isCompact_iff_compactSpace.mp (isClosed_singleton.preimage
    ((hT.matrix_mul continuous_const).matrix_mul continuous_subtype_val)).isCompact

/-- The fundamental character of compact `Sp(k)` is purely real for every `k`. -/
theorem compactSp_trace_real (k : ℕ) (U : CompactSp k) : star U.1.1.trace = U.1.1.trace := by
  have hmul : U.1.1 * U.1.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2
  have hUH : U.1.1ᴴ = -(Matrix.J (Fin k) ℂ * U.1.1ᵀ * Matrix.J (Fin k) ℂ) := by
    calc U.1.1ᴴ = -(Matrix.J (Fin k) ℂ * Matrix.J (Fin k) ℂ * U.1.1ᴴ) := by rw [Matrix.J_squared]; simp
      _ = -(Matrix.J (Fin k) ℂ * (U.1.1ᵀ * Matrix.J (Fin k) ℂ * U.1.1) * U.1.1ᴴ) := by rw [U.2]
      _ = -(Matrix.J (Fin k) ℂ * U.1.1ᵀ * Matrix.J (Fin k) ℂ) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hmul, Matrix.mul_one,
              ← Matrix.mul_assoc]
  rw [← Matrix.trace_conjTranspose, hUH, Matrix.trace_neg, Matrix.trace_mul_cycle,
    Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, neg_neg, Matrix.trace_transpose]

/-- Fundamental `2k`-dimensional complex representation of `CompactSp k`. -/
def spFundGroupRep (k : ℕ) : CompactSp k →* Module.End ℂ (Fin k ⊕ Fin k → ℂ) :=
  ⟨⟨fun U => Matrix.toLin' U.1.1, Matrix.toLin'_one⟩, fun U₁ U₂ => Matrix.toLin'_mul U₁.1.1 U₂.1.1⟩
/-- Symmetric `2k × 2k` complex matrices `{Y | Yᵀ = Y}` and adjoint representation `U • Y = U Y Uᵀ`. -/
abbrev spAdjSpace (k : ℕ) := transposeEigenspace ℂ (Fin k ⊕ Fin k) 1
def spAdjGroupRep (k : ℕ) : CompactSp k →* Module.End ℂ (spAdjSpace k) :=
  congEigenspaceRep ⟨⟨fun U : CompactSp k => U.1.1, rfl⟩, fun _ _ => rfl⟩ 1
/-- Intertwining `X ↦ X * J` between `U X Uᴴ` on `sp(2k, ℂ)` and `U Y Uᵀ` on `Sym²(2k)`. -/
lemma spLieAlg_intertwine_sym (k : ℕ) (U : CompactSp k)
    (X : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :
    (U.1.1 * X * U.1.1ᴴ) * Matrix.J (Fin k) ℂ = U.1.1 * (X * Matrix.J (Fin k) ℂ) * U.1.1ᵀ := by
  have hUH : U.1.1ᴴ * U.1.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.1.2
  have hUJT : U.1.1ᴴ * Matrix.J (Fin k) ℂ = Matrix.J (Fin k) ℂ * U.1.1ᵀ := by
    calc U.1.1ᴴ * Matrix.J (Fin k) ℂ = U.1.1ᴴ * (U.1.1 * Matrix.J (Fin k) ℂ * U.1.1ᵀ) := by
            rw [compactSp_mul_J_transpose U]
      _ = Matrix.J (Fin k) ℂ * U.1.1ᵀ := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUH, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hUJT]; simp [Matrix.mul_assoc]
/-- Symplectic contraction `Y ↦ Tr(J * Y)` and primitive antisymmetric representation of `Sp(k)`. -/
def spJTraceLin (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun Y => (Matrix.J (Fin k) ℂ * Y).trace
    map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun _ _ => by simp [Matrix.trace_smul] }
abbrev spAntisym2PrimSpace (k : ℕ) := transposeEigenspaceKer ℂ (Fin k ⊕ Fin k) (-1) (spJTraceLin k)
def spAntisym2PrimGroupRep (k : ℕ) : CompactSp k →* Module.End ℂ (spAntisym2PrimSpace k) :=
  congSubmoduleRep ⟨⟨fun U : CompactSp k => U.1.1, rfl⟩, fun _ _ => rfl⟩ (spAntisym2PrimSpace k)
    fun U Y hY => ⟨by
      change (U.1.1 * Y * U.1.1ᵀ)ᵀ = (-1 : ℂ) • (U.1.1 * Y * U.1.1ᵀ)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY.1]; simp [Matrix.mul_assoc],
    by change (Matrix.J (Fin k) ℂ * (U.1.1 * Y * U.1.1ᵀ)).trace = 0
       calc (Matrix.J (Fin k) ℂ * (U.1.1 * Y * U.1.1ᵀ)).trace
           = ((U.1.1ᵀ * Matrix.J (Fin k) ℂ * U.1.1) * Y).trace := by
               rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]; simp [Matrix.mul_assoc]
         _ = 0 := by rw [U.2]; exact hY.2⟩

/-- Exact character of the fundamental representation of `CompactSp k`. -/
theorem char_spFundGroupRep (k : ℕ) (U : CompactSp k) :
    LinearMap.trace ℂ (Fin k ⊕ Fin k → ℂ) (spFundGroupRep k U) = U.1.1.trace := by
  change LinearMap.trace ℂ (Fin k ⊕ Fin k → ℂ) (Matrix.toLin' U.1.1) = U.1.1.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin k ⊕ Fin k))]; simp

/-- Exact all-`k` character of the adjoint representation `Sym²(2k)` of `CompactSp k`. -/
theorem char_spAdjGroupRep (k : ℕ) (U : CompactSp k) :
    LinearMap.trace ℂ (spAdjSpace k) (spAdjGroupRep k U) =
      ((U.1.1.trace) ^ 2 + (U.1.1 * U.1.1).trace) / 2 := by
  simpa using trace_cong_eigenspace (1 : ℂ) (by norm_num) U.1.1 (spAdjGroupRep k U) (fun _ => rfl)

/-- Exact all-`k` (`k ≥ 1`) character of the primitive antisymmetric representation of `Sp(k)`. -/
theorem char_spAntisym2PrimGroupRep (k : ℕ) (hk : 1 ≤ k) (U : CompactSp k) :
    LinearMap.trace ℂ (spAntisym2PrimSpace k) (spAntisym2PrimGroupRep k U) =
      ((U.1.1.trace) ^ 2 - (U.1.1 * U.1.1).trace) / 2 - 1 := by
  have hJtr : spJTraceLin k (Matrix.J (Fin k) ℂ) ≠ 0 := by
    change (Matrix.J (Fin k) ℂ * Matrix.J (Fin k) ℂ).trace ≠ 0
    rw [Matrix.J_squared, Matrix.trace_neg, Matrix.trace_one, Fintype.card_sum, Fintype.card_fin]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
    intro h; apply hkC; push_cast at h; linear_combination -h / 2
  simpa [sub_eq_add_neg] using trace_cong_eigenspaceKer (-1 : ℂ) (by norm_num) (spJTraceLin k)
    (Matrix.J (Fin k) ℂ) (by simp) hJtr U.1.1 (spAntisym2PrimGroupRep k U) (fun _ => rfl)
    (compactSp_mul_J_transpose U)

/-- Clebsch-Gordan character-ring decomposition `2k ⊗ 2k = Sym²(2k) ⊕ Λ²₀(2k) ⊕ 1` for `Sp(k)`. -/
theorem char_spFund_sq_decomp (k : ℕ) (hk : 1 ≤ k) (U : CompactSp k) :
    (LinearMap.trace ℂ (Fin k ⊕ Fin k → ℂ) (spFundGroupRep k U)) ^ 2 =
      LinearMap.trace ℂ (spAdjSpace k) (spAdjGroupRep k U) +
      LinearMap.trace ℂ (spAntisym2PrimSpace k) (spAntisym2PrimGroupRep k U) + 1 := by
  rw [char_spFundGroupRep, char_spAdjGroupRep, char_spAntisym2PrimGroupRep k hk]; ring

/-- Compact special unitary group `SU(2) = {U ∈ U(2) | det U = 1}`. -/
abbrev CompactSU2 := {U : Matrix.unitaryGroup (Fin 2) ℂ // U.1.det = 1}
instance instGroupCompactSU2 : Group CompactSU2 :=
  { one := ⟨1, Matrix.det_one⟩, mul := fun U₁ U₂ => ⟨U₁.1 * U₂.1, by simp [Matrix.det_mul, U₁.2, U₂.2]⟩
    inv := fun U => ⟨U.1⁻¹, by change U.1.1ᴴ.det = 1; rw [Matrix.det_conjTranspose, U.2, star_one]⟩
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1), one_mul := fun a => Subtype.ext (one_mul a.1)
    mul_one := fun a => Subtype.ext (mul_one a.1), inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel a.1) }
instance instNegCompactSU2 : Neg CompactSU2 where
  neg U := ⟨⟨-U.1.1, by rw [Matrix.mem_unitaryGroup_iff]; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2⟩,
    by simp [Matrix.det_neg, U.2]⟩
instance instCompactSpaceCompactSU2 : CompactSpace CompactSU2 :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage continuous_subtype_val.matrix_det).isCompact

/-- Index equivalence `Fin 1 ⊕ Fin 1 ≃ Fin 2` sending `inl 0 ↦ 0` and `inr 0 ↦ 1`. -/
def fin1SumEquivFin2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun | Sum.inl _ => 0 | Sum.inr _ => 1
  invFun | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inr 0
  left_inv | Sum.inl ⟨0, _⟩ => rfl | Sum.inr ⟨0, _⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
private lemma unitary_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    U.reindex e e ∈ Matrix.unitaryGroup β ℂ := by
  have h : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  change Matrix.reindexAlgEquiv ℂ ℂ e U * Matrix.reindexAlgEquiv ℂ ℂ e Uᴴ = 1; rw [← map_mul, h, map_one]
private lemma sp1_symplectic_iff_det_one (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) :
    Mᵀ * Matrix.J (Fin 1) ℂ * M = Matrix.J (Fin 1) ℂ ↔ (M.reindex fin1SumEquivFin2 fin1SumEquivFin2).det = 1 := by
  have hdet : (M.reindex fin1SumEquivFin2 fin1SumEquivFin2).det =
      M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) - M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
    rw [Matrix.det_fin_two]; rfl
  rw [hdet, ← Matrix.ext_iff]; constructor
  · intro h; have h01 := h (Sum.inl 0) (Sum.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h01
    linear_combination -h01
  · intro h i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.mk_zero, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply_eq]
    · ring
    · linear_combination -h
    · linear_combination h
    · ring

/-- Explicit group isomorphism `CompactSp 1 ≃* CompactSU2`. -/
def compactSp1_equiv_su2 : CompactSp 1 ≃* CompactSU2 where
  toFun U := ⟨⟨U.1.1.reindex fin1SumEquivFin2 fin1SumEquivFin2, unitary_reindex fin1SumEquivFin2 U.1.2⟩,
    (sp1_symplectic_iff_det_one U.1.1).mp U.2⟩
  invFun V := ⟨⟨V.1.1.reindex fin1SumEquivFin2.symm fin1SumEquivFin2.symm, unitary_reindex fin1SumEquivFin2.symm V.1.2⟩,
    by rw [sp1_symplectic_iff_det_one]; convert V.2 using 2; ext i j; simp⟩
  left_inv _ := Subtype.ext (Subtype.ext (by ext i j; simp))
  right_inv _ := Subtype.ext (Subtype.ext (by ext i j; simp))
  map_mul' U₁ U₂ := Subtype.ext (Subtype.ext (map_mul (Matrix.reindexAlgEquiv ℂ ℂ fin1SumEquivFin2) U₁.1.1 U₂.1.1))

/-! ## Section 3: Compact Spin Double Cover `Spin(4) = SU(2) × SU(2) → SO(4)` -/

/-- Quaternion matrix embedding `ℝ⁴ → M₂(ℂ)` with `det (quatMat x) = ∑ i, (x i)²`. -/
def quatMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 : ℂ) + (x 3 : ℂ) * I, (x 2 : ℂ) + (x 1 : ℂ) * I; -(x 2 : ℂ) + (x 1 : ℂ) * I, (x 0 : ℂ) - (x 3 : ℂ) * I]
/-- Extraction of real quaternion coordinates from a `2 × 2` complex matrix. -/
def unquat (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ := ![(M 0 0).re, (M 0 1).im, (M 0 1).re, (M 0 0).im]
lemma det_quatMat (x : Fin 4 → ℝ) : (quatMat x).det = ((∑ i : Fin 4, (x i) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_four, Complex.ofReal_add, Complex.ofReal_pow]; ring_nf; rw [Complex.I_sq]; ring
lemma quatMat_unquat_compactSU2 (U : CompactSU2) : quatMat (unquat U.1.1) = U.1.1 := by
  have hmul : U.1.1 * U.1.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2
  have hadj : U.1.1ᴴ = U.1.1.adjugate := by
    calc U.1.1ᴴ = (U.1.1.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U.1.1ᴴ := by rw [U.2, one_smul, Matrix.one_mul]
      _ = U.1.1.adjugate * (U.1.1 * U.1.1ᴴ) := by rw [← Matrix.adjugate_mul, Matrix.mul_assoc]
      _ = U.1.1.adjugate := by rw [hmul, Matrix.mul_one]
  have h00 := congrFun (congrFun hadj 0) 0; have h01 := congrFun (congrFun hadj 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have h10 : U.1.1 1 0 = -star (U.1.1 0 1) := by simpa using congrArg star h01
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quatMat, unquat, h00.symm, h10]
lemma unquat_unit_norm (U : CompactSU2) :
    unquat U.1.1 0 ^ 2 + unquat U.1.1 1 ^ 2 + unquat U.1.1 2 ^ 2 + unquat U.1.1 3 ^ 2 = 1 := by
  have hd : (quatMat (unquat U.1.1)).det = 1 := by rw [quatMat_unquat_compactSU2 U]; exact U.2
  rw [det_quatMat] at hd
  have hre : ∑ i : Fin 4, (unquat U.1.1 i) ^ 2 = 1 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_one] using hd)
  simpa [Fin.sum_univ_four] using hre

/-- Explicit `4 × 4` real matrices of left (`x ↦ u·x`) and right-conjugate (`x ↦ x·v̄`) multiplication. -/
def leftQuatMat (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u 0, -u 1, -u 2, -u 3; u 1, u 0, u 3, -u 2; u 2, -u 3, u 0, u 1; u 3, u 2, -u 1, u 0]
def rightQuatMat (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![v 0, v 1, v 2, v 3; -v 1, v 0, v 3, -v 2; -v 2, -v 3, v 0, v 1; -v 3, v 2, -v 1, v 0]
private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero,
    Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl]; norm_num; ring
private lemma leftQuatMat_mem_SO4 (U : CompactSU2) :
    leftQuatMat (unquat U.1.1) ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧ (leftQuatMat (unquat U.1.1)).det = 1 := by
  have hn := unquat_unit_norm U; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [leftQuatMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> linarith
  · rw [det_fin_four]; simp [leftQuatMat]
    nlinarith [sq_nonneg (unquat U.1.1 0 ^ 2 + unquat U.1.1 1 ^ 2 + unquat U.1.1 2 ^ 2 + unquat U.1.1 3 ^ 2 - 1)]
private lemma rightQuatMat_mem_SO4 (V : CompactSU2) :
    rightQuatMat (unquat V.1.1) ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧ (rightQuatMat (unquat V.1.1)).det = 1 := by
  have hn := unquat_unit_norm V; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rightQuatMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> linarith
  · rw [det_fin_four]; simp [rightQuatMat]
    nlinarith [sq_nonneg (unquat V.1.1 0 ^ 2 + unquat V.1.1 1 ^ 2 + unquat V.1.1 2 ^ 2 + unquat V.1.1 3 ^ 2 - 1)]
private lemma leftQuatMat_mul (U₁ U₂ : CompactSU2) :
    leftQuatMat (unquat (U₁.1.1 * U₂.1.1)) = leftQuatMat (unquat U₁.1.1) * leftQuatMat (unquat U₂.1.1) := by
  conv_lhs => rw [← quatMat_unquat_compactSU2 U₁, ← quatMat_unquat_compactSU2 U₂]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [leftQuatMat, unquat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
private lemma rightQuatMat_mul (V₁ V₂ : CompactSU2) :
    rightQuatMat (unquat (V₁.1.1 * V₂.1.1)) = rightQuatMat (unquat V₁.1.1) * rightQuatMat (unquat V₂.1.1) := by
  conv_lhs => rw [← quatMat_unquat_compactSU2 V₁, ← quatMat_unquat_compactSU2 V₂]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rightQuatMat, unquat, quatMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
private lemma left_right_quatMat_comm (u v : Fin 4 → ℝ) :
    leftQuatMat u * rightQuatMat v = rightQuatMat v * leftQuatMat u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [leftQuatMat, rightQuatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Explicit compact spin double cover `Spin(4) = SU(2) × SU(2) →* SO(4)`. -/
def spin4ToSO4 : CompactSU2 × CompactSU2 →* CompactSO 4 where
  toFun p :=
    ⟨⟨leftQuatMat (unquat p.1.1.1) * rightQuatMat (unquat p.2.1.1),
      (Matrix.orthogonalGroup (Fin 4) ℝ).mul_mem (leftQuatMat_mem_SO4 p.1).1 (rightQuatMat_mem_SO4 p.2).1⟩,
     by rw [Matrix.det_mul, (leftQuatMat_mem_SO4 p.1).2, (rightQuatMat_mem_SO4 p.2).2, mul_one]⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change leftQuatMat (unquat (1 : Matrix (Fin 2) (Fin 2) ℂ)) * rightQuatMat (unquat (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [leftQuatMat, rightQuatMat, unquat, Matrix.mul_apply, Fin.sum_univ_four]))
  map_mul' p q := Subtype.ext (Subtype.ext (by
    change leftQuatMat (unquat (p.1.1.1 * q.1.1.1)) * rightQuatMat (unquat (p.2.1.1 * q.2.1.1)) =
      (leftQuatMat (unquat p.1.1.1) * rightQuatMat (unquat p.2.1.1)) *
      (leftQuatMat (unquat q.1.1.1) * rightQuatMat (unquat q.2.1.1))
    calc leftQuatMat (unquat (p.1.1.1 * q.1.1.1)) * rightQuatMat (unquat (p.2.1.1 * q.2.1.1))
        = leftQuatMat (unquat p.1.1.1) * (leftQuatMat (unquat q.1.1.1) * rightQuatMat (unquat p.2.1.1)) *
            rightQuatMat (unquat q.2.1.1) := by rw [leftQuatMat_mul, rightQuatMat_mul]; simp [Matrix.mul_assoc]
      _ = leftQuatMat (unquat p.1.1.1) * (rightQuatMat (unquat p.2.1.1) * leftQuatMat (unquat q.1.1.1)) *
            rightQuatMat (unquat q.2.1.1) := by rw [left_right_quatMat_comm]
      _ = _ := by simp [Matrix.mul_assoc]))

/-- Exact kernel of `Spin(4) = SU(2) × SU(2) → SO(4)`: precisely `{(1, 1), (-1, -1)}`. -/
theorem spin4ToSO4_ker_iff (U V : CompactSU2) :
    spin4ToSO4 (U, V) = 1 ↔ (U = 1 ∧ V = 1) ∨ (U = -1 ∧ V = -1) := by
  constructor
  · intro h
    have hm : leftQuatMat (unquat U.1.1) * rightQuatMat (unquat V.1.1) = 1 := congrArg (fun O : CompactSO 4 => O.1.1) h
    have hRT : rightQuatMat (unquat V.1.1) * (rightQuatMat (unquat V.1.1))ᵀ = 1 := by
      have ho := (rightQuatMat_mem_SO4 V).1; rw [Matrix.mem_orthogonalGroup_iff] at ho; exact ho
    have hLR : leftQuatMat (unquat U.1.1) = (rightQuatMat (unquat V.1.1))ᵀ := by
      rw [← Matrix.one_mul (rightQuatMat (unquat V.1.1))ᵀ, ← hm, Matrix.mul_assoc, hRT, Matrix.mul_one]
    have e00 := congrFun (congrFun hLR 0) 0; have e10 := congrFun (congrFun hLR 1) 0
    have e20 := congrFun (congrFun hLR 2) 0; have e30 := congrFun (congrFun hLR 3) 0
    have e12 := congrFun (congrFun hLR 1) 2; have e13 := congrFun (congrFun hLR 1) 3; have e23 := congrFun (congrFun hLR 2) 3
    simp only [leftQuatMat, rightQuatMat, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e00 e10 e20 e30 e12 e13 e23
    have ⟨hu1, hu2, hu3⟩ : unquat U.1.1 1 = 0 ∧ unquat U.1.1 2 = 0 ∧ unquat U.1.1 3 = 0 := ⟨by linarith, by linarith, by linarith⟩
    have hUV : U = V := Subtype.ext (Subtype.ext (by
      rw [← quatMat_unquat_compactSU2 U, ← quatMat_unquat_compactSU2 V]; congr 1; ext i; fin_cases i <;> assumption))
    have hsq : unquat U.1.1 0 ^ 2 = 1 := by have hn := unquat_unit_norm U; rw [hu1, hu2, hu3] at hn; linarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left; have hU1 : U = 1 := Subtype.ext (Subtype.ext (by
        rw [← quatMat_unquat_compactSU2 U]; ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat, h1, hu1, hu2, hu3] <;> rfl))
      exact ⟨hU1, hUV.symm.trans hU1⟩
    · right; have hUm1 : U = -1 := Subtype.ext (Subtype.ext (by
        rw [← quatMat_unquat_compactSU2 U]; ext i j; fin_cases i <;> fin_cases j <;>
          change quatMat (unquat U.1.1) _ _ = (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) _ _ <;> simp [quatMat, hm1, hu1, hu2, hu3]))
      exact ⟨hUm1, hUV.symm.trans hUm1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact spin4ToSO4.map_one
    · refine Subtype.ext (Subtype.ext ?_)
      have hun : unquat (-1 : CompactSU2).1.1 = ![-1, 0, 0, 0] := by
        ext i; fin_cases i <;> change (unquat (-(1 : Matrix (Fin 2) (Fin 2) ℂ))) _ = _ <;> simp [unquat]
      change leftQuatMat (unquat (-1 : CompactSU2).1.1) * rightQuatMat (unquat (-1 : CompactSU2).1.1) = 1
      rw [hun]; ext i j; fin_cases i <;> fin_cases j <;> simp [leftQuatMat, rightQuatMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- Compact-group character identity `4 = (2, 2)` on every `(U, V) ∈ SU(2) × SU(2)`. -/
theorem char_spin4ToSO4 (U V : CompactSU2) :
    (spin4ToSO4 (U, V)).1.1.trace = (U.1.1.trace * V.1.1.trace).re := by
  set u := unquat U.1.1; set v := unquat V.1.1
  change (leftQuatMat u * rightQuatMat v).trace = (U.1.1.trace * V.1.1.trace).re
  rw [← quatMat_unquat_compactSU2 U, ← quatMat_unquat_compactSU2 V]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two, leftQuatMat,
    rightQuatMat, quatMat, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Matrix.cons_val_fin_one, Matrix.cons_val]; ring

/-! ## Master Summary Theorem -/

/-- Master summary bundling compact `SO(n)`, `Sp(k)`, `Sp(1) ≅ SU(2)`, and `Spin(4) → SO(4)`. -/
theorem compact_sp_so_spin4_characters_master :
    (∀ n, CompactSpace (CompactSO n)) ∧ (∀ k, CompactSpace (CompactSp k)) ∧
    (∀ (n : ℕ) (_ : 1 ≤ n) (O : CompactSO n),
      (LinearMap.trace ℝ (Fin n → ℝ) (soVecGroupRep n O)) ^ 2 =
        LinearMap.trace ℝ (soAdjSpace n) (soAdjGroupRep n O) +
        LinearMap.trace ℝ (soSym2TracelessSpace n) (soSym2TracelessGroupRep n O) + 1) ∧
    (∀ (k : ℕ) (U : CompactSp k), star U.1.1.trace = U.1.1.trace) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (U : CompactSp k),
      (LinearMap.trace ℂ (Fin k ⊕ Fin k → ℂ) (spFundGroupRep k U)) ^ 2 =
        LinearMap.trace ℂ (spAdjSpace k) (spAdjGroupRep k U) +
        LinearMap.trace ℂ (spAntisym2PrimSpace k) (spAntisym2PrimGroupRep k U) + 1) ∧
    Nonempty (CompactSp 1 ≃* CompactSU2) ∧
    (∀ U V : CompactSU2,
      (spin4ToSO4 (U, V) = 1 ↔ (U = 1 ∧ V = 1) ∨ (U = -1 ∧ V = -1)) ∧
      (spin4ToSO4 (U, V)).1.1.trace = (U.1.1.trace * V.1.1.trace).re) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance, fun n hn O => char_soVec_sq_decomp n hn O,
   fun k U => compactSp_trace_real k U, fun k hk U => char_spFund_sq_decomp k hk U,
   ⟨compactSp1_equiv_su2⟩, fun U V => ⟨spin4ToSO4_ker_iff U V, char_spin4ToSO4 U V⟩⟩

end EverythingIsALie.CompactLie