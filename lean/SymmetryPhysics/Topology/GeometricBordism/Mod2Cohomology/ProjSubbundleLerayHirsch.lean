/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.KatoGrassmannianLift
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjBundleLerayHirsch
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjProdCohomology

/-!
# Mod-2 Leray–Hirsch Theorem for Projectivized Subbundles

Establishes the global mod-2 Leray–Hirsch theorem for the projectivization of any real
subbundle `R : C(B, Grassmannian (d + 1) N)` over a compact base `B`:

1. **Projector helpers & polar homotopy:** `eq_zero_of_symm_idem_trace_zero`,
   `exists_frame_of_grassmannian`, `grassmannianCompl`, `grassmannianSub`, and the continuous
   polar-decomposition path `polarOrthoOp` connecting `1` to nearby orthogonal operators.
2. **Projective subbundle Leray–Hirsch (`projSubbundle_lerayHirsch_bijective`):** for any
   compact space `B` and `R : C(B, Grassmannian (d + 1) N)`, `ProjSubbundle R` satisfies
   `realLerayHirschMap (projSubbundleProj R) (projSubbundleXi R) (d + 1) m` bijective for all `m`.
3. **Pullback injectivity & transport:** `rlh_bijective_of_homeo` and
   `realLerayHirsch_pullback_injective`, plus a concrete `ℝℙ²` subbundle sanity check.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical unitInterval RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.FlagCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Projector Matrix Helpers and Polar-Decomposition Homotopy -/

/-- Any symmetric idempotent real matrix with trace zero is zero. -/
lemma eq_zero_of_symm_idem_trace_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hsym : Dᵀ = D) (hidem : D * D = D) (htr : D.trace = 0) : D = 0 := by
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (D i j) ^ 2 = 0 := by
    have hdiag : ∀ i : Fin N, (D * D) i i = ∑ j : Fin N, (D i j) ^ 2 := fun i => by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by
        rw [show D j i = D i j from congrFun (congrFun hsym i) j, pow_two]
    calc ∑ i : Fin N, ∑ j : Fin N, (D i j) ^ 2 = ∑ i : Fin N, (D * D) i i :=
          Finset.sum_congr rfl fun i _ => (hdiag i).symm
      _ = (D * D).trace := rfl
      _ = 0 := by rw [hidem, htr]
  ext i j
  have hi : ∑ l : Fin N, (D i l) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (D a b)).mp hsum i (Finset.mem_univ i)
  have hij : (D i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (D i b)).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- Every `R₀ ∈ Gr_d(ℝ^N)` admits an orthonormal basis matrix `V : Matrix (Fin N) (Fin d) ℝ`
with `Vᵀ * V = 1` and `V * Vᵀ = R₀.1`. -/
lemma exists_frame_of_grassmannian (d N : ℕ) (R₀ : Grassmannian d N) :
    ∃ V : Matrix (Fin N) (Fin d) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = R₀.1 := by
  let t := trivializationAt (EuclideanSpace ℝ (Fin d)) (TautFiber d N) R₀
  let eFib := t.continuousLinearEquivAt ℝ R₀ (mem_baseSet_trivializationAt _ _ R₀)
  have : FiniteDimensional ℝ (TautFiber d N R₀) := eFib.symm.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank ℝ (TautFiber d N R₀) = d := eFib.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let b : OrthonormalBasis (Fin d) ℝ (TautFiber d N R₀) := (stdOrthonormalBasis ℝ (TautFiber d N R₀)).reindex (finCongr hdim)
  let V : Matrix (Fin N) (Fin d) ℝ := fun i a => (b a).1 i
  have hVtV : Vᵀ * V = 1 := by
    ext a c; rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal a c]
    change ∑ i : Fin N, (b a).1 i * (b c).1 i = ∑ i : Fin N, (b c).1 i * (b a).1 i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hRV : R₀.1 * V = V := by ext i a; exact congrFun (b a).2 i
  have hVVt : V * Vᵀ = R₀.1 := by
    have hVR : Vᵀ * R₀.1 = Vᵀ := by simpa [Matrix.transpose_mul, R₀.2.1] using congrArg Matrix.transpose hRV
    have hidem : (R₀.1 - V * Vᵀ) * (R₀.1 - V * Vᵀ) = R₀.1 - V * Vᵀ := by
      calc (R₀.1 - V * Vᵀ) * (R₀.1 - V * Vᵀ) = R₀.1 * R₀.1 - R₀.1 * (V * Vᵀ) - (V * Vᵀ) * R₀.1 + (V * Vᵀ) * (V * Vᵀ) := by
            rw [sub_mul, mul_sub, mul_sub]; abel
        _ = R₀.1 - (R₀.1 * V) * Vᵀ - V * (Vᵀ * R₀.1) + V * ((Vᵀ * V) * Vᵀ) := by
            rw [R₀.2.2.1, Matrix.mul_assoc R₀.1 V Vᵀ, Matrix.mul_assoc V Vᵀ R₀.1, Matrix.mul_assoc V Vᵀ (V * Vᵀ), ← Matrix.mul_assoc Vᵀ V Vᵀ]
        _ = R₀.1 - V * Vᵀ := by rw [hRV, hVR, hVtV, Matrix.one_mul]; abel
    exact (sub_eq_zero.mp (eq_zero_of_symm_idem_trace_zero (by simp [Matrix.transpose_sub, Matrix.transpose_mul, R₀.2.1]) hidem
      (by rw [Matrix.trace_sub, R₀.2.2.2, Matrix.trace_mul_comm, hVtV]; simp [Matrix.trace]))).symm
  exact ⟨V, hVtV, hVVt⟩

/-- Orthogonal complement projector `1 - P ∈ Gr_{N - r}(ℝ^N)`. -/
def grassmannianCompl {r N : ℕ} (hr : r ≤ N) (P : Grassmannian r N) : Grassmannian (N - r) N :=
  ⟨1 - P.1, ⟨by simp [Matrix.transpose_sub, P.2.1],
    by rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, P.2.2.1]; abel,
    by rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, P.2.2.2, Nat.cast_sub hr]⟩⟩

/-- Relative orthogonal complement `P - S ∈ Gr_{k - r}(ℝ^N)` for `S ≤ P`. -/
def grassmannianSub {r k N : ℕ} (hr : r ≤ k) (P : Grassmannian k N) (S : Grassmannian r N)
    (hPS : P.1 * S.1 = S.1) : Grassmannian (k - r) N :=
  ⟨P.1 - S.1, ⟨by simp [Matrix.transpose_sub, P.2.1, S.2.1],
    by
      have hSP : S.1 * P.1 = S.1 := by
        simpa [Matrix.transpose_mul, P.2.1, S.2.1] using congrArg Matrix.transpose hPS
      calc (P.1 - S.1) * (P.1 - S.1) = P.1 * P.1 - P.1 * S.1 - S.1 * P.1 + S.1 * S.1 := by
            rw [sub_mul, mul_sub, mul_sub]; abel
        _ = P.1 - S.1 := by rw [P.2.2.1, S.2.2.1, hPS, hSP]; abel,
    by rw [Matrix.trace_sub, P.2.2.2, S.2.2.2, Nat.cast_sub hr]⟩⟩

private def polarLinOp {N : ℕ} (t : unitInterval) (T : OpN N) : OpN N := 1 + (t : ℝ) • (T - 1)
private def polarOrthoOp {N : ℕ} (t : unitInterval) (T : OpN N) : OpN N :=
  let X := polarLinOp t T; X * invSqrtOp (1 - X.adjoint * X)

private lemma polarY_norm_le_half {N : ℕ} (t : unitInterval) {T : OpN N} (hT : ‖T - 1‖ ≤ 1 / 5) :
    ‖1 - (polarLinOp t T).adjoint * polarLinOp t T‖ ≤ 1 / 2 := by
  set X := polarLinOp t T
  have hX1 : ‖X - 1‖ ≤ 1 / 5 := by
    rw [show X - 1 = (t : ℝ) • (T - 1) from add_sub_cancel_left 1 _, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hT
  have hXa1 : ‖X.adjoint - 1‖ ≤ 1 / 5 := by
    rw [show X.adjoint - 1 = (X - 1).adjoint from by rw [map_sub, ContinuousLinearMap.adjoint_one],
      ContinuousLinearMap.adjoint.norm_map]; exact hX1
  rw [show 1 - X.adjoint * X = -((X.adjoint - 1) * (X - 1) + (X.adjoint - 1) + (X - 1)) from by
    simp only [mul_sub, sub_mul, one_mul, mul_one]; abel, norm_neg]
  have h1 : ‖(X.adjoint - 1) * (X - 1)‖ ≤ (1 / 5) * (1 / 5) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hXa1 hX1 (norm_nonneg _) (by positivity))
  linarith [norm_add_le ((X.adjoint - 1) * (X - 1) + (X.adjoint - 1)) (X - 1),
    norm_add_le ((X.adjoint - 1) * (X - 1)) (X.adjoint - 1)]

private lemma polarOrthoOp_orth {N : ℕ} (t : unitInterval) {T : OpN N} (hT : ‖T - 1‖ ≤ 1 / 5) :
    (polarOrthoOp t T).adjoint * polarOrthoOp t T = 1 := by
  set X := polarLinOp t T; set Y := 1 - X.adjoint * X; have hY_half : ‖Y‖ ≤ 1 / 2 := polarY_norm_le_half t hT
  have hY_adj : Y.adjoint = Y := by
    dsimp only [Y]; rw [map_sub, ContinuousLinearMap.adjoint_one, adjoint_mul_op, ContinuousLinearMap.adjoint_adjoint]
  have hS_comm : invSqrtOp Y * (1 - Y) = (1 - Y) * invSqrtOp Y :=
    invSqrtOp_comm hY_half (by simp only [mul_sub, sub_mul, one_mul, mul_one])
  change (X * invSqrtOp Y).adjoint * (X * invSqrtOp Y) = 1
  rw [adjoint_mul_op, invSqrtOp_adjoint hY_half hY_adj, mul_assoc, ← mul_assoc X.adjoint X (invSqrtOp Y),
    show X.adjoint * X = 1 - Y from by dsimp only [Y]; abel,
    ← mul_assoc (invSqrtOp Y) (1 - Y) (invSqrtOp Y), hS_comm, mul_assoc, invSqrtOp_sq_mul hY_half]

private lemma polarOrthoOp_zero {N : ℕ} (T : OpN N) : polarOrthoOp 0 T = 1 := by
  have hX : polarLinOp 0 T = 1 := by change 1 + (0 : ℝ) • (T - 1) = 1; rw [zero_smul ℝ (T - 1), add_zero]
  simp only [polarOrthoOp, hX, ContinuousLinearMap.adjoint_one, one_mul, sub_self, invSqrtOp_zero]

private lemma polarOrthoOp_one {N : ℕ} {T : OpN N} (hT : T.adjoint * T = 1) : polarOrthoOp 1 T = T := by
  have hX : polarLinOp 1 T = T := by change 1 + (1 : ℝ) • (T - 1) = T; rw [one_smul, add_sub_cancel]
  simp only [polarOrthoOp, hX, hT, sub_self, invSqrtOp_zero, mul_one]

/-! ### 2. Projective Subbundle `ProjSubbundle R` and Leray–Hirsch -/

/-- Projectivization of a rank-`(d + 1)` subbundle `R : B → Gr_{d + 1}(ℝ^N)`:
pairs `(b, Q) ∈ B × Gr_1(ℝ^N)` with `Q ≤ R(b)`. -/
abbrev ProjSubbundle {d N : ℕ} {B : Type} [TopologicalSpace B] (R : C(B, Grassmannian (d + 1) N)) : Type :=
  {p : B × Grassmannian 1 N // (R p.1).1 * p.2.1 = p.2.1}

lemma compactSpace_projSubbundle {d N : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B]
    (R : C(B, Grassmannian (d + 1) N)) : CompactSpace (ProjSubbundle R) := by
  have hclosed : IsClosed (Set.ofPred fun p : B × Grassmannian 1 N => (R p.1).1 * p.2.1 = p.2.1) :=
    isClosed_eq ((continuous_grassmannian_val.comp (R.continuous.comp continuous_fst)).matrix_mul
      (continuous_grassmannian_val.comp continuous_snd)) (continuous_grassmannian_val.comp continuous_snd)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Bundle projection `ProjSubbundle R → B`. -/
def projSubbundleProj {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) : C(ProjSubbundle R, B) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Tautological line map `ProjSubbundle R → Gr_1(ℝ^N)`. -/
def projSubbundleLine {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) : C(ProjSubbundle R, Grassmannian 1 N) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- Global degree-1 class `ξ = w₁(L) ∈ H¹(ProjSubbundle R; 𝔽₂)`. -/
def projSubbundleXi {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) : topCohomology (ProjSubbundle R) 1 :=
  Mod2CapProduct.cohomologyMap (topSSetMap (projSubbundleLine R)) 1 (bundleSWClass 1 (TautFiber 1 N) 1)

private def frameEmbGr {d N : ℕ} (V : Matrix (Fin N) (Fin (d + 1)) ℝ) (hVtV : Vᵀ * V = 1) :
    C(RealProjManifold d, Grassmannian 1 N) :=
  ⟨fun x => ⟨V * (realProjHomeomorphGrassmannian d x).1 * Vᵀ, ⟨by
      simp [Matrix.transpose_mul, (realProjHomeomorphGrassmannian d x).2.1, Matrix.mul_assoc],
      calc (V * (realProjHomeomorphGrassmannian d x).1 * Vᵀ) * (V * (realProjHomeomorphGrassmannian d x).1 * Vᵀ)
          = V * (realProjHomeomorphGrassmannian d x).1 * (Vᵀ * V) * (realProjHomeomorphGrassmannian d x).1 * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * ((realProjHomeomorphGrassmannian d x).1 * (realProjHomeomorphGrassmannian d x).1) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * (realProjHomeomorphGrassmannian d x).1 * Vᵀ := by rw [(realProjHomeomorphGrassmannian d x).2.2.1],
      by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
          (realProjHomeomorphGrassmannian d x).2.2.2]⟩⟩,
    (((continuous_const.matrix_mul (continuous_grassmannian_val.comp (realProjHomeomorphGrassmannian d).continuous)).matrix_mul
      continuous_const)).subtype_mk _⟩

private lemma frameEmbGr_pullback_w1 {d N : ℕ} (V : Matrix (Fin N) (Fin (d + 1)) ℝ) (hVtV : Vᵀ * V = 1) :
    Mod2CapProduct.cohomologyMap (topSSetMap (frameEmbGr V hVtV)) 1 (bundleSWClass 1 (TautFiber 1 N) 1) =
      rpGen d := by
  let h := realProjHomeomorphGrassmannian d
  have hmem : ∀ (x : RealProjManifold d) (v : TautLineFiber d x),
      (frameEmbGr V hVtV x).1 *ᵥ (V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1) =
        V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1 := fun x v => by
    have hv : (h x).1 *ᵥ (v : TautFiber 1 (d + 1) (h x)).1 = (v : TautFiber 1 (d + 1) (h x)).1 := v.2
    calc (V * (h x).1 * Vᵀ) *ᵥ (V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1)
        = V *ᵥ ((h x).1 *ᵥ ((Vᵀ * V) *ᵥ (v : TautFiber 1 (d + 1) (h x)).1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1 := by rw [hVtV, Matrix.one_mulVec, hv]
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber d),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 N)) :=
    ⟨fun p => Bundle.TotalSpace.mk (frameEmbGr V hVtV p.1)
      ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (V *ᵥ (p.2 : TautFiber 1 (d + 1) (h p.1)).1), hmem p.1 p.2⟩, by
      rw [(isInducing_tautEmbed 1 N).continuous_iff]
      refine ((frameEmbGr V hVtV).continuous.comp (Pullback.continuous_proj _ _ _)).prodMk ?_
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      change Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber d) =>
        ∑ j : Fin (d + 1), V i j * (p.2 : TautFiber 1 (d + 1) (h p.1)).1 j)
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul
        ((EuclideanSpace.proj j).continuous.comp (continuous_snd.comp
          ((isInducing_tautEmbed 1 (d + 1)).continuous.comp (Pullback.continuous_lift _ _ _))))⟩
  have hfib : ∀ x : RealProjManifold d, ∃ e : TautLineFiber d x ≃ₜ TautFiber 1 N (frameEmbGr V hVtV x),
      (∀ v, φ (Bundle.TotalSpace.mk' _ x v) = Bundle.TotalSpace.mk' _ (frameEmbGr V hVtV x) (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0) := fun x => by
    have hinv_mem : ∀ w : TautFiber 1 N (frameEmbGr V hVtV x),
        (h x).1 *ᵥ (Vᵀ *ᵥ w.1) = Vᵀ *ᵥ w.1 := fun w => by
      have hw : (V * (h x).1 * Vᵀ) *ᵥ w.1 = w.1 := w.2
      calc (h x).1 *ᵥ (Vᵀ *ᵥ w.1) = (Vᵀ * V) *ᵥ ((h x).1 *ᵥ (Vᵀ *ᵥ w.1)) := by rw [hVtV, Matrix.one_mulVec]
        _ = Vᵀ *ᵥ ((V * (h x).1 * Vᵀ) *ᵥ w.1) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Vᵀ *ᵥ w.1 := by rw [hw]
    let e : TautLineFiber d x ≃ₜ TautFiber 1 N (frameEmbGr V hVtV x) :=
      { toFun := fun v => ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1), hmem x v⟩
        invFun := fun w => ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Vᵀ *ᵥ w.1), hinv_mem w⟩
        left_inv := fun v => Subtype.ext (PiLp.ext fun a => by
          change (Vᵀ *ᵥ (V *ᵥ (v : TautFiber 1 (d + 1) (h x)).1)) a = (v : TautFiber 1 (d + 1) (h x)).1 a
          rw [Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec])
        right_inv := fun w => Subtype.ext (PiLp.ext fun i => by
          have hw : (V * (h x).1 * Vᵀ) *ᵥ w.1 = w.1 := w.2
          have h1 : V *ᵥ (Vᵀ *ᵥ w.1) = w.1 := by
            conv_lhs => rw [← hw]
            calc V *ᵥ (Vᵀ *ᵥ ((V * (h x).1 * Vᵀ) *ᵥ w.1))
                = (V * ((Vᵀ * V) * (h x).1 * Vᵀ)) *ᵥ w.1 := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = (V * (h x).1 * Vᵀ) *ᵥ w.1 := by rw [hVtV, Matrix.one_mul, Matrix.mul_assoc]
              _ = w.1 := hw
          exact congrFun h1 i)
        continuous_toFun := ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => by
          change Continuous (fun v : TautLineFiber d x => ∑ j : Fin (d + 1), V i j * (v : TautFiber 1 (d + 1) (h x)).1 j)
          exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul
            ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))).subtype_mk (hmem x)
        continuous_invFun := ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (continuous_pi fun j => by
          change Continuous (fun w : TautFiber 1 N (frameEmbGr V hVtV x) => ∑ i : Fin N, V i j * w.1 i)
          exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul
            ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))).subtype_mk hinv_mem }
    exact ⟨e, fun _ => rfl, fun v => ⟨fun hv h0 => hv (e.injective (h0.trans (Subtype.ext (PiLp.ext fun i => by
        change (V *ᵥ (0 : Fin (d + 1) → ℝ)) i = 0; simp)).symm)),
      fun he h0 => he (by subst h0; exact Subtype.ext (PiLp.ext fun i => by change (V *ᵥ 0) i = 0; simp))⟩⟩
  exact (bundleSWClassGen_pullback (E₁ := TautLineFiber d) (E₂ := TautFiber 1 N)
    (eucEquivFin 1) (eucEquivFin_nonzero 1) (eucEquivFin 1) (eucEquivFin_nonzero 1)
    (frameEmbGr V hVtV) φ (fun _ => rfl) hfib 1).symm

private lemma projSubbundle_polar_homotopy {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (R₀ : Grassmannian (d + 1) N) (V : Matrix (Fin N) (Fin (d + 1)) ℝ) (hVVt : V * Vᵀ = R₀.1)
    (U : Set B) (A : ↥U → Matrix.specialOrthogonalGroup (Fin N) ℝ) (hA_cont : Continuous A)
    (hA_norm : ∀ b : ↥U, ‖matToCLM (A b).1 - 1‖ ≤ 1 / 5) (hAR : ∀ b : ↥U, (A b).1 * R₀.1 * (A b).1ᵀ = (R b.1).1)
    (f₂ : C(↥(projSubbundleProj R ⁻¹' U), Grassmannian 1 N))
    (hf₂ : ∀ p : ↥(projSubbundleProj R ⁻¹' U), (f₂ p).1 = V * (((A ⟨p.1.1.1, p.2⟩).1 * V)ᵀ * p.1.1.2.1 * ((A ⟨p.1.1.1, p.2⟩).1 * V)) * Vᵀ) :
    Nonempty (ContinuousMap.Homotopy ((projSubbundleLine R).comp (mvInclP (P := projSubbundleProj R ⁻¹' U))) f₂) := by
  have hH_orth : ∀ (t : unitInterval) (p : ↥(projSubbundleProj R ⁻¹' U)),
      let O := clmToMat (polarOrthoOp t (matToCLM (A ⟨p.1.1.1, p.2⟩).1)); Oᵀ * O = 1 ∧ O * Oᵀ = 1 := fun t p => by
    have h1 : (clmToMat (polarOrthoOp t (matToCLM (A ⟨p.1.1.1, p.2⟩).1)))ᵀ *
        clmToMat (polarOrthoOp t (matToCLM (A ⟨p.1.1.1, p.2⟩).1)) = 1 := by
      rw [← clmToMat_adjoint, ← clmToMat_mul, polarOrthoOp_orth t (hA_norm ⟨p.1.1.1, p.2⟩), clmToMat_one]
    exact ⟨h1, (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp ((Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mpr h1)⟩
  have hH_cont : Continuous (fun tp : unitInterval × ↥(projSubbundleProj R ⁻¹' U) =>
      clmToMat (polarOrthoOp tp.1 (matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1))) := by
    let hT : Continuous (fun tp : unitInterval × ↥(projSubbundleProj R ⁻¹' U) => matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1) :=
      (continuous_matToCLM N).comp (continuous_subtype_val.comp (hA_cont.comp
        ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)))
    let hX : Continuous (fun tp : unitInterval × ↥(projSubbundleProj R ⁻¹' U) => polarLinOp tp.1 (matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1)) :=
      continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul (hT.sub continuous_const))
    let hY : Continuous (fun tp : unitInterval × ↥(projSubbundleProj R ⁻¹' U) =>
        1 - (polarLinOp tp.1 (matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1)).adjoint * polarLinOp tp.1 (matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1)) :=
      continuous_const.sub (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.continuous.comp hX).mul hX)
    exact (continuous_clmToMat N).comp (hX.mul ((continuousOn_invSqrtOp N).comp_continuous hY fun tp => polarY_norm_le_half tp.1 (hA_norm ⟨tp.2.1.1.1, tp.2.2⟩)))
  refine ⟨{
    toFun := fun tp =>
      let O := clmToMat (polarOrthoOp tp.1 (matToCLM (A ⟨tp.2.1.1.1, tp.2.2⟩).1))
      ⟨Oᵀ * tp.2.1.1.2.1 * O, ⟨by simp [Matrix.transpose_mul, tp.2.1.1.2.2.1, Matrix.mul_assoc],
        by calc (Oᵀ * tp.2.1.1.2.1 * O) * (Oᵀ * tp.2.1.1.2.1 * O) = Oᵀ * tp.2.1.1.2.1 * (O * Oᵀ) * tp.2.1.1.2.1 * O := by simp only [Matrix.mul_assoc]
            _ = Oᵀ * (tp.2.1.1.2.1 * tp.2.1.1.2.1) * O := by rw [(hH_orth tp.1 tp.2).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Oᵀ * tp.2.1.1.2.1 * O := by rw [tp.2.1.1.2.2.2.1],
        by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hH_orth tp.1 tp.2).2, Matrix.one_mul, tp.2.1.1.2.2.2.2]⟩⟩
    continuous_toFun := ((hH_cont.matrix_transpose.matrix_mul
      (continuous_grassmannian_val.comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))).matrix_mul hH_cont).subtype_mk _
    map_zero_left := fun p => Subtype.ext (by
      change (clmToMat (polarOrthoOp 0 _))ᵀ * p.1.1.2.1 * clmToMat (polarOrthoOp 0 _) = p.1.1.2.1
      rw [polarOrthoOp_zero, clmToMat_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
    map_one_left := fun p => Subtype.ext (by
      have hTorth : (matToCLM (A ⟨p.1.1.1, p.2⟩).1).adjoint * matToCLM (A ⟨p.1.1.1, p.2⟩).1 = 1 := by
        rw [← matToCLM_transpose, ← matToCLM_mul, (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp (A ⟨p.1.1.1, p.2⟩).2.1, matToCLM_one]
      rw [hf₂ p]; change (clmToMat (polarOrthoOp 1 _))ᵀ * p.1.1.2.1 * clmToMat (polarOrthoOp 1 _) = _
      rw [polarOrthoOp_one hTorth, clmToMat_matToCLM]
      have hQR : p.1.1.2.1 * (R p.1.1.1).1 = p.1.1.2.1 := by simpa [Matrix.transpose_mul, (R p.1.1.1).2.1, p.1.1.2.2.1] using congrArg Matrix.transpose p.1.2
      have hAA : (A ⟨p.1.1.1, p.2⟩).1ᵀ * (A ⟨p.1.1.1, p.2⟩).1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp (A ⟨p.1.1.1, p.2⟩).2.1
      have hWWt : ((A ⟨p.1.1.1, p.2⟩).1 * V) * ((A ⟨p.1.1.1, p.2⟩).1 * V)ᵀ = (R p.1.1.1).1 := by
        calc ((A ⟨p.1.1.1, p.2⟩).1 * V) * ((A ⟨p.1.1.1, p.2⟩).1 * V)ᵀ = (A ⟨p.1.1.1, p.2⟩).1 * (V * Vᵀ) * (A ⟨p.1.1.1, p.2⟩).1ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (R p.1.1.1).1 := by rw [hVVt, hAR ⟨p.1.1.1, p.2⟩]
      calc (A ⟨p.1.1.1, p.2⟩).1ᵀ * p.1.1.2.1 * (A ⟨p.1.1.1, p.2⟩).1 = (A ⟨p.1.1.1, p.2⟩).1ᵀ * ((R p.1.1.1).1 * p.1.1.2.1 * (R p.1.1.1).1) * (A ⟨p.1.1.1, p.2⟩).1 := by rw [p.1.2, hQR]
        _ = ((A ⟨p.1.1.1, p.2⟩).1ᵀ * (A ⟨p.1.1.1, p.2⟩).1) * V * ((A ⟨p.1.1.1, p.2⟩).1 * V)ᵀ * p.1.1.2.1 * ((A ⟨p.1.1.1, p.2⟩).1 * V) * Vᵀ * ((A ⟨p.1.1.1, p.2⟩).1ᵀ * (A ⟨p.1.1.1, p.2⟩).1) := by
            rw [← hWWt]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = V * (((A ⟨p.1.1.1, p.2⟩).1 * V)ᵀ * p.1.1.2.1 * ((A ⟨p.1.1.1, p.2⟩).1 * V)) * Vᵀ := by rw [hAA, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]) }⟩

private def projSubbundleLocalHomeo {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (U : Set B) (W : ↥U → Matrix (Fin N) (Fin (d + 1)) ℝ)
    (hW_cont : Continuous W) (hWtW : ∀ b : ↥U, (W b)ᵀ * W b = 1) (hWWt : ∀ b : ↥U, W b * (W b)ᵀ = (R b.1).1) :
    ↥(projSubbundleProj R ⁻¹' U) ≃ₜ ↥U × RealProjManifold d := by
  let h := realProjHomeomorphGrassmannian d
  have hfwd_mem : ∀ (b : ↥U) (Q : Grassmannian 1 N), (R b.1).1 * Q.1 = Q.1 →
      ((W b)ᵀ * Q.1 * W b)ᵀ = (W b)ᵀ * Q.1 * W b ∧ ((W b)ᵀ * Q.1 * W b) * ((W b)ᵀ * Q.1 * W b) = (W b)ᵀ * Q.1 * W b ∧ ((W b)ᵀ * Q.1 * W b).trace = (1 : ℕ) :=
    fun b Q hRQ => by
      have hQR : Q.1 * (R b.1).1 = Q.1 := by simpa [Matrix.transpose_mul, (R b.1).2.1, Q.2.1] using congrArg Matrix.transpose hRQ
      refine ⟨by simp [Matrix.transpose_mul, Q.2.1, Matrix.mul_assoc], ?_, by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWWt b, hRQ, Q.2.2.2]⟩
      calc ((W b)ᵀ * Q.1 * W b) * ((W b)ᵀ * Q.1 * W b) = (W b)ᵀ * (Q.1 * (W b * (W b)ᵀ)) * Q.1 * W b := by simp only [Matrix.mul_assoc]
        _ = (W b)ᵀ * (Q.1 * Q.1) * W b := by rw [hWWt b, hQR]; simp only [Matrix.mul_assoc]
        _ = (W b)ᵀ * Q.1 * W b := by rw [Q.2.2.1]
  have hbwd_mem : ∀ (b : ↥U) (x : RealProjManifold d),
      (W b * (h x).1 * (W b)ᵀ)ᵀ = W b * (h x).1 * (W b)ᵀ ∧ (W b * (h x).1 * (W b)ᵀ) * (W b * (h x).1 * (W b)ᵀ) = W b * (h x).1 * (W b)ᵀ ∧ (W b * (h x).1 * (W b)ᵀ).trace = (1 : ℕ) := fun b x =>
    ⟨by simp [Matrix.transpose_mul, (h x).2.1, Matrix.mul_assoc],
     calc (W b * (h x).1 * (W b)ᵀ) * (W b * (h x).1 * (W b)ᵀ) = W b * (h x).1 * ((W b)ᵀ * W b) * (h x).1 * (W b)ᵀ := by simp only [Matrix.mul_assoc]
       _ = W b * ((h x).1 * (h x).1) * (W b)ᵀ := by rw [hWtW b, Matrix.mul_one]; simp only [Matrix.mul_assoc]
       _ = W b * (h x).1 * (W b)ᵀ := by rw [(h x).2.2.1],
     by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWtW b, Matrix.one_mul, (h x).2.2.2]⟩
  have hbwd_proj : ∀ q : ↥U × RealProjManifold d, (R q.1.1).1 * (W q.1 * (h q.2).1 * (W q.1)ᵀ) = W q.1 * (h q.2).1 * (W q.1)ᵀ := fun q => by
    rw [← hWWt q.1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (W q.1)ᵀ (W q.1), hWtW q.1, Matrix.one_mul, ← Matrix.mul_assoc]
  exact
    { toFun := fun p => (⟨p.1.1.1, p.2⟩, h.symm ⟨(W ⟨p.1.1.1, p.2⟩)ᵀ * p.1.1.2.1 * W ⟨p.1.1.1, p.2⟩, hfwd_mem ⟨p.1.1.1, p.2⟩ p.1.1.2 p.1.2⟩)
      invFun := fun q => ⟨⟨(q.1.1, ⟨W q.1 * (h q.2).1 * (W q.1)ᵀ, hbwd_mem q.1 q.2⟩), hbwd_proj q⟩, q.1.2⟩
      left_inv := fun ⟨⟨⟨b, Q⟩, hRQ⟩, hb⟩ => by
        apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
        change W ⟨b, hb⟩ * (h (h.symm _)).1 * (W ⟨b, hb⟩)ᵀ = Q.1; rw [h.apply_symm_apply]
        have hQR : Q.1 * (R b).1 = Q.1 := by simpa [Matrix.transpose_mul, (R b).2.1, Q.2.1] using congrArg Matrix.transpose hRQ
        calc W ⟨b, hb⟩ * ((W ⟨b, hb⟩)ᵀ * Q.1 * W ⟨b, hb⟩) * (W ⟨b, hb⟩)ᵀ = (W ⟨b, hb⟩ * (W ⟨b, hb⟩)ᵀ) * Q.1 * (W ⟨b, hb⟩ * (W ⟨b, hb⟩)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = Q.1 := by rw [hWWt ⟨b, hb⟩, hRQ, hQR]
      right_inv := fun ⟨b, x⟩ => Prod.ext rfl <| by
        apply h.injective; rw [h.apply_symm_apply]; apply Subtype.ext; change (W b)ᵀ * (W b * (h x).1 * (W b)ᵀ) * W b = (h x).1
        calc (W b)ᵀ * (W b * (h x).1 * (W b)ᵀ) * W b = ((W b)ᵀ * W b) * (h x).1 * ((W b)ᵀ * W b) := by simp only [Matrix.mul_assoc]
          _ = (h x).1 := by rw [hWtW b, Matrix.one_mul, Matrix.mul_one]
      continuous_toFun :=
        have hbU : Continuous (fun p : ↥(projSubbundleProj R ⁻¹' U) => (⟨p.1.1.1, p.2⟩ : ↥U)) := ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        hbU.prodMk (h.symm.continuous.comp ((((hW_cont.comp hbU).matrix_transpose.matrix_mul
          (continuous_grassmannian_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).matrix_mul
          (hW_cont.comp hbU)).subtype_mk fun p => hfwd_mem ⟨p.1.1.1, p.2⟩ p.1.1.2 p.1.2))
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk ((((hW_cont.comp continuous_fst).matrix_mul
        (continuous_grassmannian_val.comp (h.continuous.comp continuous_snd))).matrix_mul
        (hW_cont.comp continuous_fst).matrix_transpose).subtype_mk fun q => hbwd_mem q.1 q.2)).subtype_mk hbwd_proj).subtype_mk fun q => q.1.2 }

private lemma projSubbundleLocalHomeo_fst {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (U : Set B) (W : ↥U → Matrix (Fin N) (Fin (d + 1)) ℝ)
    (hW_cont : Continuous W) (hWtW : ∀ b : ↥U, (W b)ᵀ * W b = 1) (hWWt : ∀ b : ↥U, W b * (W b)ᵀ = (R b.1).1)
    (p : ↥(projSubbundleProj R ⁻¹' U)) : (projSubbundleLocalHomeo R U W hW_cont hWtW hWWt p).1.1 = projSubbundleProj R p.1 := rfl

private lemma projSubbundleLocalHomeo_snd_val {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (U : Set B) (W : ↥U → Matrix (Fin N) (Fin (d + 1)) ℝ)
    (hW_cont : Continuous W) (hWtW : ∀ b : ↥U, (W b)ᵀ * W b = 1) (hWWt : ∀ b : ↥U, W b * (W b)ᵀ = (R b.1).1)
    (p : ↥(projSubbundleProj R ⁻¹' U)) :
    (realProjHomeomorphGrassmannian d (projSubbundleLocalHomeo R U W hW_cont hWtW hWWt p).2).1 = (W ⟨p.1.1.1, p.2⟩)ᵀ * p.1.1.2.1 * W ⟨p.1.1.1, p.2⟩ := by
  change (realProjHomeomorphGrassmannian d ((realProjHomeomorphGrassmannian d).symm _)).1 = _; rw [(realProjHomeomorphGrassmannian d).apply_symm_apply]

private lemma projSubbundle_local_xi_eq {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (V : Matrix (Fin N) (Fin (d + 1)) ℝ) (hVtV : Vᵀ * V = 1)
    (U : Set B) (e : ↥(projSubbundleProj R ⁻¹' U) ≃ₜ ↥U × RealProjManifold d)
    (hH : Nonempty (ContinuousMap.Homotopy
      ((projSubbundleLine R).comp (mvInclP (P := projSubbundleProj R ⁻¹' U)))
      ((frameEmbGr V hVtV).comp ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩))) :
    Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := projSubbundleProj R ⁻¹' U))) 1 (projSubbundleXi R) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩) 1 (rpGen d) := by
  obtain ⟨H⟩ := hH
  let e2 : C(↥(projSubbundleProj R ⁻¹' U), RealProjManifold d) := ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩
  have h1 := topCohomologyMap_comp_eq_t (f := mvInclP (P := projSubbundleProj R ⁻¹' U))
    (g := projSubbundleLine R) (h := (projSubbundleLine R).comp (mvInclP (P := projSubbundleProj R ⁻¹' U)))
    (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1)
  have h2 := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) (bundleSWClass 1 (TautFiber 1 N) 1)
  have h3 := topCohomologyMap_comp_eq_t (f := e2) (g := frameEmbGr V hVtV) (h := (frameEmbGr V hVtV).comp e2)
    (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1)
  exact h1.trans (h2.trans (h3.symm.trans (congrArg (Mod2CapProduct.cohomologyMap (topSSetMap e2) 1) (frameEmbGr_pullback_w1 V hVtV))))

private lemma katoRot_sub_one_norm_le {k N : ℕ} {P Q : Grassmannian k N}
    (h1 : ‖matToCLM P.1 - matToCLM Q.1‖ < katoDelta N) (h2 : ‖matToCLM P.1 - matToCLM Q.1‖ < 1 / 20) :
    ‖matToCLM (katoRot P Q).1 - (1 : OpN N)‖ ≤ 1 / 5 := by
  have hk : matToCLM (katoRot P Q).1 = katoOp P Q := by unfold katoRot; rw [dif_pos h1, matToCLM_clmToMat]
  rw [hk]; set p := matToCLM P.1; set q := matToCLM Q.1
  set W := q * p + (1 - q) * (1 - p); set X := (p - q) ^ 2; set S := invSqrtOp X
  have hq2 : q * q = q := by rw [← matToCLM_mul, Q.2.2.1]
  have hX_norm : ‖X‖ ≤ ‖p - q‖ ^ 2 := by
    change ‖(p - q) ^ 2‖ ≤ ‖p - q‖ ^ 2; rw [pow_two, pow_two]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hX_half : ‖X‖ ≤ 1 / 2 := hX_norm.trans (by nlinarith [norm_nonneg (p - q)])
  have hW_sub : W - 1 = ((2 : ℝ) • q - 1) * (p - q) := by
    dsimp only [W]; simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_op, hq2]
    rw [show (2 : ℝ) • (q * p) = q * p + q * p from by ext v i; simp; ring,
      show (2 : ℝ) • q = q + q from by ext v i; simp; ring]; abel
  have h2q1 : ‖(2 : ℝ) • q - 1‖ ≤ 3 := by
    have h1' : ‖(2 : ℝ) • q‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [norm_matToCLM_proj_le_one Q]
    have h2' : ‖(1 : OpN N)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    linarith [norm_sub_le ((2 : ℝ) • q) (1 : OpN N)]
  have hW_dist : ‖W - 1‖ ≤ 3 * ‖p - q‖ := by
    rw [hW_sub]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h2q1 (norm_nonneg _))
  have hS_dist : ‖S - 1‖ ≤ 2 * ‖p - q‖ ^ 2 :=
    (norm_invSqrtOp_sub_one_le hX_half).trans (mul_le_mul_of_nonneg_left hX_norm (by norm_num))
  have hS_norm : ‖S‖ ≤ 1 + 2 * ‖p - q‖ ^ 2 := by
    have h1' := norm_add_le (S - 1) (1 : OpN N); rw [sub_add_cancel] at h1'
    linarith [ContinuousLinearMap.opNorm_le_bound (1 : OpN N) zero_le_one fun v => by simp]
  rw [show katoOp P Q - 1 = (W - 1) * S + (S - 1) from by change W * S - 1 = _; rw [sub_mul, one_mul]; abel]
  have hWS := (ContinuousLinearMap.opNorm_comp_le (W - 1) S).trans (mul_le_mul hW_dist hS_norm (norm_nonneg _) (by positivity))
  have hle := (norm_add_le ((W - 1) * S) (S - 1)).trans (add_le_add hWS hS_dist)
  have hsq : ‖p - q‖ ^ 2 ≤ (1 / 20) * ‖p - q‖ := by nlinarith [norm_nonneg (p - q), h2]
  nlinarith [norm_nonneg (p - q), h2, hsq]

private def katoNearSet {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (b₀ : B) : Set B :=
  (fun b => matToCLM (R b).1) ⁻¹' Metric.ball (matToCLM (R b₀).1) (min (katoDelta N) (1 / 20))

private lemma katoNearSet_norm_lt {d N : ℕ} {B : Type} [TopologicalSpace B]
    {R : C(B, Grassmannian (d + 1) N)} {b₀ b : B} (hb : b ∈ katoNearSet R b₀) :
    ‖matToCLM (R b₀).1 - matToCLM (R b).1‖ < min (katoDelta N) (1 / 20) := by
  have h : dist (matToCLM (R b).1) (matToCLM (R b₀).1) < min (katoDelta N) (1 / 20) := hb
  rwa [dist_eq_norm, norm_sub_rev] at h

private lemma katoNearSet_isOpen {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (b₀ : B) : IsOpen (katoNearSet R b₀) :=
  Metric.isOpen_ball.preimage ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp R.continuous))

private lemma katoRot_near_continuous {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (b₀ : B) :
    Continuous (fun b : ↥(katoNearSet R b₀) => katoRot (R b₀) (R b.1)) :=
  (continuousOn_katoRot (d + 1) N).comp_continuous
    (f := fun b : ↥(katoNearSet R b₀) => (R b₀, R b.1))
    (continuous_const.prodMk (R.continuous.comp continuous_subtype_val))
    (fun b => lt_of_lt_of_le (katoNearSet_norm_lt b.2) (min_le_left _ _))

private lemma projSubbundle_exists_triv {d N : ℕ} {B : Type} [TopologicalSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (b₀ : B) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : b₀ ∈ U)
      (e : ↥(projSubbundleProj R ⁻¹' U) ≃ₜ ↥U × RealProjManifold d),
      (∀ p, (e p).1.1 = projSubbundleProj R p.1) ∧
      Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := projSubbundleProj R ⁻¹' U))) 1 (projSubbundleXi R) =
        Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩) 1 (rpGen d) := by
  obtain ⟨V, hVtV, hVVt⟩ := exists_frame_of_grassmannian (d + 1) N (R b₀)
  have hU_open : IsOpen (katoNearSet R b₀) := katoNearSet_isOpen R b₀
  have hb₀U : b₀ ∈ katoNearSet R b₀ := Metric.mem_ball_self (lt_min (katoDelta_pos N) (by norm_num))
  let A (b : ↥(katoNearSet R b₀)) : Matrix.specialOrthogonalGroup (Fin N) ℝ := katoRot (R b₀) (R b.1)
  have hA_cont : Continuous A := katoRot_near_continuous R b₀
  have hAR : ∀ b : ↥(katoNearSet R b₀), (A b).1 * (R b₀).1 * (A b).1ᵀ = (R b.1).1 := fun b =>
    congrArg Subtype.val (katoRot_smul (lt_of_lt_of_le (katoNearSet_norm_lt b.2) (min_le_left _ _)))
  let W (b : ↥(katoNearSet R b₀)) : Matrix (Fin N) (Fin (d + 1)) ℝ := (A b).1 * V
  have hW_cont : Continuous W := (continuous_subtype_val.comp hA_cont).matrix_mul continuous_const
  have hWtW : ∀ b : ↥(katoNearSet R b₀), (W b)ᵀ * W b = 1 := fun b => by
    have hAA : (A b).1ᵀ * (A b).1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp (A b).2.1
    calc (W b)ᵀ * W b = Vᵀ * ((A b).1ᵀ * (A b).1) * V := by simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.mul_one, hVtV]
  have hWWt : ∀ b : ↥(katoNearSet R b₀), W b * (W b)ᵀ = (R b.1).1 := fun b => by
    calc W b * (W b)ᵀ = (A b).1 * (V * Vᵀ) * (A b).1ᵀ := by simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (R b.1).1 := by rw [hVVt, hAR b]
  let e := projSubbundleLocalHomeo R (katoNearSet R b₀) W hW_cont hWtW hWWt
  refine ⟨katoNearSet R b₀, hU_open, hb₀U, e, projSubbundleLocalHomeo_fst R (katoNearSet R b₀) W hW_cont hWtW hWWt, ?_⟩
  exact projSubbundle_local_xi_eq R V hVtV (katoNearSet R b₀) e
    (projSubbundle_polar_homotopy R (R b₀) V hVVt (katoNearSet R b₀) A hA_cont
      (fun b => katoRot_sub_one_norm_le
        (lt_of_lt_of_le (katoNearSet_norm_lt b.2) (min_le_left _ _))
        (lt_of_lt_of_le (katoNearSet_norm_lt b.2) (min_le_right _ _)))
      hAR ((frameEmbGr V hVtV).comp ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩)
      (fun p => by
        change V * (realProjHomeomorphGrassmannian d (e p).2).1 * Vᵀ = _
        rw [projSubbundleLocalHomeo_snd_val R (katoNearSet R b₀) W hW_cont hWtW hWWt p]))

/-- **Projective Subbundle Leray–Hirsch Theorem:** for every compact space `B`, continuous
`R : C(B, Grassmannian (d + 1) N)`, and degree `m`, `realLerayHirschMap` on `ProjSubbundle R`
is bijective. -/
theorem projSubbundle_lerayHirsch_bijective {d N : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B]
    (R : C(B, Grassmannian (d + 1) N)) (m : ℕ) :
    Function.Bijective (realLerayHirschMap (projSubbundleProj R) (projSubbundleXi R) (d + 1) m) :=
  realLerayHirsch_bijective (projSubbundleProj R) (projSubbundleXi R) d (projSubbundle_exists_triv R) m

/-! ### 3. Homeomorphism Transport and Pullback Injectivity -/

/-- Homeomorphisms induce linear isomorphisms on `topCohomology`. -/
def topCohomologyHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) : topCohomology Y m ≃ₗ[ZMod 2] topCohomology X m where
  toFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) m
  invFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e.symm, e.symm.continuous⟩) m
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv y := (topCohomologyMap_comp_eq_t (f := ⟨e.symm, e.symm.continuous⟩)
      (g := ⟨e, e.continuous⟩) (h := ContinuousMap.id _) (fun _ => e.apply_symm_apply _) m y).trans
      (topCohomologyMap_id_t (f := ContinuousMap.id _) (fun _ => rfl) m y)
  right_inv x := (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩)
      (g := ⟨e.symm, e.symm.continuous⟩) (h := ContinuousMap.id _) (fun _ => e.symm_apply_apply _) m x).trans
      (topCohomologyMap_id_t (f := ContinuousMap.id _) (fun _ => rfl) m x)

/-- Transport bijectivity of `realLerayHirschMap` along a bundle homeomorphism. -/
lemma rlh_bijective_of_homeo {B₁ B₂ Y₁ Y₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (π₁ : C(Y₁, B₁)) (π₂ : C(Y₂, B₂))
    (ξ₁ : topCohomology Y₁ 1) (ξ₂ : topCohomology Y₂ 1) (eB : B₁ ≃ₜ B₂) (eY : Y₁ ≃ₜ Y₂)
    (hcomm : ∀ y, π₂ (eY y) = eB (π₁ y))
    (hξ : ξ₁ = Mod2CapProduct.cohomologyMap (topSSetMap ⟨eY, eY.continuous⟩) 1 ξ₂) (r m : ℕ)
    (hbij : Function.Bijective (realLerayHirschMap π₂ ξ₂ r m)) :
    Function.Bijective (realLerayHirschMap π₁ ξ₁ r m) := by
  let fB : C(B₁, B₂) := ⟨eB, eB.continuous⟩
  let fY : C(Y₁, Y₂) := ⟨eY, eY.continuous⟩
  let eDom : RealLerayHirschDom B₂ r m ≃ₗ[ZMod 2] RealLerayHirschDom B₁ r m :=
    { toFun := fun c i => Mod2CapProduct.cohomologyMap (topSSetMap fB) (m - i.1.1) (c i)
      invFun := fun c i => Mod2CapProduct.cohomologyMap (topSSetMap ⟨eB.symm, eB.symm.continuous⟩) (m - i.1.1) (c i)
      map_add' := fun c₁ c₂ => funext fun i => LinearMap.map_add (Mod2CapProduct.cohomologyMap (topSSetMap fB) (m - i.1.1)) (c₁ i) (c₂ i)
      map_smul' := fun s c => funext fun i => LinearMap.map_smul (Mod2CapProduct.cohomologyMap (topSSetMap fB) (m - i.1.1)) s (c i)
      left_inv := fun c => funext fun i => (topCohomologyHomeoEquiv eB (m - i.1.1)).symm_apply_apply (c i)
      right_inv := fun c => funext fun i => (topCohomologyHomeoEquiv eB (m - i.1.1)).apply_symm_apply (c i) }
  have hcast_map : ∀ {a b : ℕ} (h : a = b) (x : topCohomology Y₂ a),
      Mod2CapProduct.cohomologyMap (topSSetMap fY) b (topCohomologyCast h x) =
        topCohomologyCast h (Mod2CapProduct.cohomologyMap (topSSetMap fY) a x) := by
    rintro _ _ rfl _; rfl
  have hsq : ∀ c : RealLerayHirschDom B₂ r m,
      realLerayHirschMap π₁ ξ₁ r m (eDom c) =
        Mod2CapProduct.cohomologyMap (topSSetMap fY) m (realLerayHirschMap π₂ ξ₂ r m c) := fun c => by
    have hR : Mod2CapProduct.cohomologyMap (topSSetMap fY) m (realLerayHirschMap π₂ ξ₂ r m c) =
        ∑ i : {i : Fin r // i.1 ≤ m}, Mod2CapProduct.cohomologyMap (topSSetMap fY) m
          (topCohomologyCast (Nat.sub_add_cancel i.2)
            (cup (topSSet Y₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (m - i.1.1) (c i)) (cupPow1 ξ₂ i.1.1))) := by
      change Mod2CapProduct.cohomologyMap (topSSetMap fY) m (∑ i : {i : Fin r // i.1 ≤ m}, _) = _
      exact map_sum (Mod2CapProduct.cohomologyMap (topSSetMap fY) m) _ _
    refine Eq.trans ?_ hR.symm
    change ∑ i : {i : Fin r // i.1 ≤ m}, _ = _
    refine Finset.sum_congr rfl fun ⟨⟨j, hj⟩, hjm⟩ _ => ?_
    have h1 := (topCohomologyMap_comp_eq_t (f := π₁) (g := fB) (h := fB.comp π₁)
        (fun _ => rfl) (m - j) (c ⟨⟨j, hj⟩, hjm⟩)).trans
      (topCohomologyMap_comp_eq_t (f := fY) (g := π₂) (h := fB.comp π₁)
        hcomm (m - j) (c ⟨⟨j, hj⟩, hjm⟩)).symm
    have h2 : cupPow1 ξ₁ j = Mod2CapProduct.cohomologyMap (topSSetMap fY) j (cupPow1 ξ₂ j) :=
      (congrArg (fun t => cupPow1 t j) hξ).trans (topCohomologyMap_cupPow1 fY ξ₂ j).symm
    exact (congrArg (topCohomologyCast (Nat.sub_add_cancel hjm))
      ((congrArg (fun x => cup (topSSet Y₁) x (cupPow1 ξ₁ j)) h1).trans
        ((congrArg (cup (topSSet Y₁) _) h2).trans
          (topCohomologyMap_cup_t fY _ _).symm))).trans
      (hcast_map (Nat.sub_add_cancel hjm) _).symm
  have hcomp_bij : Function.Bijective ((realLerayHirschMap π₁ ξ₁ r m) ∘ eDom) := by
    have heq : ((realLerayHirschMap π₁ ξ₁ r m) ∘ eDom) =
        fun c => topCohomologyHomeoEquiv eY m (realLerayHirschMap π₂ ξ₂ r m c) := funext hsq
    rw [heq]; exact (topCohomologyHomeoEquiv eY m).bijective.comp hbij
  exact (Function.Bijective.of_comp_iff (realLerayHirschMap π₁ ξ₁ r m) eDom.bijective).mp hcomp_bij

/-- Whenever `0 < r` and `realLerayHirschMap π ξ r m` is bijective, `π^*` is injective in degree `m`. -/
lemma realLerayHirsch_pullback_injective {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (π : C(Y, B)) (ξ : topCohomology Y 1) (r m : ℕ) (hr : 0 < r)
    (hbij : Function.Bijective (realLerayHirschMap π ξ r m)) :
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap π) m) := by
  intro a b hab
  let i0 : {i : Fin r // i.1 ≤ m} := ⟨⟨0, hr⟩, Nat.zero_le m⟩
  have hmk : ∀ (x : topCohomology B m),
      realLerayHirschMap π ξ r m
        (fun i => if h : i.1.1 = 0 then topCohomologyCast (by omega : m = m - i.1.1) x else 0) =
        Mod2CapProduct.cohomologyMap (topSSetMap π) m x := fun x => by
    change ∑ i : {i : Fin r // i.1 ≤ m}, _ = _
    rw [Finset.sum_eq_single i0]
    · have h0 : i0.1.1 = 0 := rfl
      change topCohomologyCast (Nat.sub_add_cancel i0.2)
        (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - 0)
          (if h : (0 : ℕ) = 0 then topCohomologyCast (by omega : m = m - 0) x else 0)) (cupPow1 ξ 0)) = _
      rw [dif_pos rfl, cupPow1_zero, cup_one_right, topCohomologyCast_rfl, topCohomologyCast_rfl]
      rfl
    · intro i _ hi
      have hne : i.1.1 ≠ 0 := fun h => hi (Subtype.ext (Fin.ext h))
      change topCohomologyCast (Nat.sub_add_cancel i.2)
        (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1.1)
          (if h : i.1.1 = 0 then topCohomologyCast (by omega : m = m - i.1.1) x else 0)) (cupPow1 ξ i.1.1)) = 0
      rw [dif_neg hne, LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearMap.map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEq := hbij.1 ((hmk a).trans (hab.trans (hmk b).symm))
  have h0 := congrFun hEq i0
  change (if h : (0 : ℕ) = 0 then topCohomologyCast (by omega : m = m - 0) a else 0) =
    (if h : (0 : ℕ) = 0 then topCohomologyCast (by omega : m = m - 0) b else 0) at h0
  rw [dif_pos rfl, dif_pos rfl, topCohomologyCast_rfl, topCohomologyCast_rfl] at h0
  exact h0

/-- Concrete non-vacuous sanity check: `ProjSubbundle` for the constant full-space projector
`PUnit → Gr_2(ℝ^2)` satisfies Leray–Hirsch in degree 1. -/
theorem projSubbundle_punit_gr2_sanity :
    let R : C(PUnit.{1}, Grassmannian 2 2) := ⟨fun _ => ⟨1, ⟨by simp, by simp, by simp⟩⟩, continuous_const⟩
    Function.Bijective (realLerayHirschMap (projSubbundleProj R) (projSubbundleXi R) 2 1) :=
  projSubbundle_lerayHirsch_bijective _ 1

end SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
