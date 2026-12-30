/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Parameters.SMEFTWarsawParameterCount
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# UV-to-IR Dimension-6 SMEFT Tree-Level Matching and Output-Side Parameter Collapse

Formalizes exact tree-level UV-to-IR matching maps into dimension-6 Warsaw-basis Wilson
coefficients (de Blas, Criado, Pérez-Victoria, Santiago, `arXiv:1711.10391`) and proves
output-side parameter collapse (`paramsOn` / `predictionsOn` from `Parameter.lean` and
`ParameterBridge.lean`) inside the `2499`-parameter SMEFT (`SMEFTWarsawParameterCount.lean`):

1. **General UV-to-IR Collapse (`paramsOn_comp_le`, `uv_matching_paramsOn_le_ir`,
   `uv_matching_factor_collapse_le`):** Any UV completion factoring as `obsMap ∘ matchUV`
   satisfies `paramsOn (obsMap ∘ matchUV) D_UV ≤ min p_UV (paramsOn obsMap (matchUV '' D_UV))`
   and `paramsOn (obsMap ∘ matchUV) D_UV ≤ min p_UV (paramsOn obsMap D_IR)`.
2. **Real Scalar Singlet `S ~ (1, 1)_0`:** Generates `c_{H□} = -κ_S² / (2 M_S⁴)` and
   `c_H = -λ_S κ_S² / M_S⁴` (`paramsOn = 2`, `predictionsOn = 4` on `Obs 6`, `8` on `Obs 10`);
   in the minimal trilinear limit `λ_S = 0`, collapses to `paramsOn = 1`, `predictionsOn = 5`.
3. **Real Scalar Triplet `Ξ ~ (1, 3)_0` (`Y = 0`):** Generates `c_{HD} = -2 κ_Ξ² / M_Ξ⁴`,
   `c_{H□} = κ_Ξ² / (2 M_Ξ⁴)`, `c_H = 4 λ κ_Ξ² / M_Ξ⁴` with locked `c_{HD} = -4 c_{H□}`,
   strictly positive `α T = -v² c_{HD} / 2 > 0`, `paramsOn = 1`, `predictionsOn = 5`.
4. **Heavy Hypercharge-Coupled `Z'` (`B₁ ~ (1, 1)_0`):** Generates hypercharge-locked ratios
   across `(c_{HD}, c_{H□}, c_{Hℓ}^{(1)}, c_{He}, c_{Hq}^{(1)}, c_{Hu}, c_{Hd}, c_{ℓℓ})`,
   collapsing rank-6 EW `Z`-pole + `M_W` IR SMEFT (`paramsOn = 6`) to `paramsOn = 1`,
   `predictionsOn = 5` with locked `129 (δΓ_Z / Γ_Z) = 8 (δM_W / M_W)`.
5. **Scalar Leptoquark `S₁ ~ (3̄, 1)_{1/3}`:** Generates `c_{ℓq}^{(1)} = -c_{ℓq}^{(3)} =
   y_L² / (4 M_{S₁}²)`, collapsing 2-operator semileptonic IR SMEFT (`paramsOn = 2`) on 4
   Drell–Yan/flavor channels to `paramsOn = 1`, `predictionsOn = 3` (`A_{de} = 0`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Translators
open EverythingIsALie.Parameters
noncomputable section

/-! ## 1. General UV-to-IR Parameter Collapse and Factorization Helpers -/

/-- Exact image identity for output-side parameter count under a UV-to-IR matching map. -/
theorem paramsOn_comp_eq_image {α β : Type*} {m : ℕ} (obsMap : β → Obs m) (matchUV : α → β)
    (D : Set α) : paramsOn (obsMap ∘ matchUV) D = paramsOn obsMap (matchUV '' D) := by
  unfold paramsOn; rw [Set.image_comp]

/-- Output-side monotonicity under UV-to-IR matching into any IR domain `D_IR`. -/
theorem paramsOn_comp_le {α β : Type*} {m : ℕ} (obsMap : β → Obs m) (matchUV : α → β)
    {D : Set α} {D_IR : Set β} (hMaps : Set.MapsTo matchUV D D_IR) :
    paramsOn (obsMap ∘ matchUV) D ≤ paramsOn obsMap D_IR := by
  rw [paramsOn_comp_eq_image]; exact paramDim_mono (Set.image_mono hMaps.image_subset)

/-- **General UV-to-IR Parameter Collapse Theorem:**
For any UV completion whose tree-level matching factors observables as `obsMap ∘ matchUV`
differentiably on `D_UV ⊆ ℝ^{p_UV}` with image in `D_IR ⊆ ℝ^{p_IR}`, the UV parameter count
is bounded above by both `p_UV` and the IR SMEFT parameter count, while predictions increase. -/
theorem uv_matching_paramsOn_le_ir {m p_UV p_IR : ℕ}
    (obsMap : (Fin p_IR → ℝ) → Obs m) (matchUV : (Fin p_UV → ℝ) → (Fin p_IR → ℝ))
    {D_UV : Set (Fin p_UV → ℝ)} {D_IR : Set (Fin p_IR → ℝ)}
    (hMaps : Set.MapsTo matchUV D_UV D_IR)
    (hDiff : DifferentiableOn ℝ (obsMap ∘ matchUV) D_UV) :
    paramsOn (obsMap ∘ matchUV) D_UV ≤ min p_UV (paramsOn obsMap (matchUV '' D_UV)) ∧
      paramsOn (obsMap ∘ matchUV) D_UV ≤ min p_UV (paramsOn obsMap D_IR) ∧
      predictionsOn obsMap D_IR ≤ predictionsOn (obsMap ∘ matchUV) D_UV := by
  have hUV : paramsOn (obsMap ∘ matchUV) D_UV ≤ p_UV := by
    simpa using paramsOn_le_of_factorOn (obsMap ∘ matchUV) hDiff id (fun x hx => hx)
  have hImg : paramsOn (obsMap ∘ matchUV) D_UV ≤ paramsOn obsMap (matchUV '' D_UV) :=
    (paramsOn_comp_eq_image obsMap matchUV D_UV).le
  have hIR := paramsOn_comp_le obsMap matchUV hMaps
  exact ⟨le_min hUV hImg, le_min hUV hIR, by unfold predictionsOn; omega⟩

/-- Refined UV-to-IR collapse bound when `obsMap ∘ matchUV` factors through `r` matching
invariants (such as `g² / M²` or `κ² / M⁴`). -/
theorem uv_matching_factor_collapse_le {m r p_UV p_IR : ℕ}
    (obsMap : (Fin p_IR → ℝ) → Obs m) (matchUV : (Fin p_UV → ℝ) → (Fin p_IR → ℝ))
    (g : (Fin r → ℝ) → Obs m) (inv : (Fin p_UV → ℝ) → (Fin r → ℝ))
    {D_UV : Set (Fin p_UV → ℝ)} {D_IR : Set (Fin p_IR → ℝ)} {s : Set (Fin r → ℝ)}
    (hEq : obsMap ∘ matchUV = g ∘ inv) (hg : DifferentiableOn ℝ g s)
    (hInv : Set.MapsTo inv D_UV s) (hMaps : Set.MapsTo matchUV D_UV D_IR) :
    paramsOn (obsMap ∘ matchUV) D_UV ≤ min r (paramsOn obsMap D_IR) :=
  le_min (hEq ▸ paramsOn_le_of_factorOn g hg inv hInv) (paramsOn_comp_le obsMap matchUV hMaps)

private abbrev projCLM {p : ℕ} (i : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i

private lemma matrix_rank_eq_of_factor {m r p : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin p) ℝ) (L : Matrix (Fin r) (Fin m) ℝ)
    (R : Matrix (Fin p) (Fin r) ℝ) (hLJR : L * (A * B) * R = 1) : Matrix.rank (A * B) = r := by
  have hle : Matrix.rank (A * B) ≤ r :=
    (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)
  have h1 : Matrix.rank (L * (A * B) * R) = r := by rw [hLJR, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left (L * (A * B)) R
  have h3 := Matrix.rank_mul_le_right L (A * B); omega

private lemma matrix_rank_eq_rows_of_right_inv {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin m) ℝ) (hMR : M * R = 1) : Matrix.rank M = m := by
  have hle : Matrix.rank M ≤ m := by simpa using Matrix.rank_le_card_height M
  have h1 : Matrix.rank (M * R) = m := by rw [hMR, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left M R; omega

private lemma affine_comp_exact_paramsOn {m r p : ℕ} (O₀ : Obs m)
    (A : Matrix (Fin m) (Fin r) ℝ) (inv : (Fin p → ℝ) → (Fin r → ℝ))
    (J_inv : Matrix (Fin r) (Fin p) ℝ) {x₀ : Fin p → ℝ} {D : Set (Fin p → ℝ)} (hD : D ∈ 𝓝 x₀)
    (hInv : HasStrictFDerivAt inv (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J_inv)) x₀)
    (hRank : Matrix.rank (A * J_inv) = r) :
    HasStrictFDerivAt (fun x => O₀ + A *ᵥ inv x)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A * J_inv))) x₀ ∧
      paramsOn (fun x => O₀ + A *ᵥ inv x) D = r ∧ predictionsOn (fun x => O₀ + A *ᵥ inv x) D = m - r := by
  let L_A : (Fin r → ℝ) →L[ℝ] Obs m := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  let g : (Fin r → ℝ) → Obs m := fun u => O₀ + A *ᵥ u
  have hg : Differentiable ℝ g := (differentiable_const O₀).add L_A.differentiable
  have hgDiff : HasStrictFDerivAt g L_A (inv x₀) := by
    simpa [g, L_A, Matrix.mulVecLin_apply] using (hasStrictFDerivAt_const O₀ (inv x₀)).add L_A.hasStrictFDerivAt
  have hComp : HasStrictFDerivAt (fun x => O₀ + A *ᵥ inv x)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A * J_inv))) x₀ :=
    (hgDiff.comp x₀ hInv).congr_fderiv (by ext v i; simp [L_A, Matrix.mulVec_mulVec])
  have hUp : paramsOn (fun x => O₀ + A *ᵥ inv x) D ≤ r :=
    paramsOn_le_of_factorOn g hg.differentiableOn inv (mapsTo_univ _ _)
  have hLow : Matrix.rank (A * J_inv) ≤ paramsOn (fun x => O₀ + A *ᵥ inv x) D := matrix_rank_le_paramsOn hComp hD
  have hEq : paramsOn (fun x => O₀ + A *ᵥ inv x) D = r := by omega
  exact ⟨hComp, hEq, by unfold predictionsOn; rw [hEq]⟩

private lemma hasStrictFDerivAt_ratio2 {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) (hj : x j ≠ 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 2)
      ((2 * x i / (x j) ^ 2) • projCLM i - (2 * (x i) ^ 2 / (x j) ^ 3) • projCLM j) x := by
  have hi := (projCLM i).hasStrictFDerivAt (x := x); have hj' := (projCLM j).hasStrictFDerivAt (x := x)
  have hprod := (hi.mul hi).mul ((hasStrictDerivAt_inv (mul_ne_zero hj hj)).comp_hasStrictFDerivAt x (hj'.mul hj'))
  have hfn : (⇑(projCLM i) * ⇑(projCLM i) * (Inv.inv ∘ (⇑(projCLM j) * ⇑(projCLM j)))) =
      (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 2) := funext fun y => by simp [projCLM, div_eq_mul_inv, sq]
  rw [hfn] at hprod; exact hprod.congr_fderiv (by ext v; simp [projCLM]; field_simp [hj]; ring)

private lemma hasStrictFDerivAt_ratio4 {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) (hj : x j ≠ 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 4)
      ((2 * x i / (x j) ^ 4) • projCLM i - (4 * (x i) ^ 2 / (x j) ^ 5) • projCLM j) x := by
  have hi := (projCLM i).hasStrictFDerivAt (x := x); have hj' := (projCLM j).hasStrictFDerivAt (x := x)
  have hj2 := hj'.mul hj'
  have hprod := (hi.mul hi).mul ((hasStrictDerivAt_inv
    (mul_ne_zero (mul_ne_zero hj hj) (mul_ne_zero hj hj))).comp_hasStrictFDerivAt x (hj2.mul hj2))
  have hfn : (⇑(projCLM i) * ⇑(projCLM i) *
      (Inv.inv ∘ (⇑(projCLM j) * ⇑(projCLM j) * (⇑(projCLM j) * ⇑(projCLM j))))) =
      (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 4) := funext fun y => by simp [projCLM, div_eq_mul_inv]; ring
  rw [hfn] at hprod; exact hprod.congr_fderiv (by ext v; simp [projCLM]; field_simp [hj]; ring)

private lemma hasStrictFDerivAt_fin1 {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    {L : (Fin p → ℝ) →L[ℝ] ℝ} {x : Fin p → ℝ} {J : Matrix (Fin 1) (Fin p) ℝ}
    (hf : HasStrictFDerivAt f L x) (hL : ∀ v, L v = (J *ᵥ v) 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => (![f y] : Fin 1 → ℝ))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x := by
  have hpi : HasStrictFDerivAt (fun y : Fin p → ℝ => fun _ : Fin 1 => f y)
      (ContinuousLinearMap.pi fun _ : Fin 1 => L) x := hasStrictFDerivAt_pi.mpr fun _ => hf
  have hfun : (fun y : Fin p → ℝ => (![f y] : Fin 1 → ℝ)) = (fun y _ => f y) := by funext y i; fin_cases i; rfl
  rw [hfun]; exact hpi.congr_fderiv (by ext v i; fin_cases i; simpa [Matrix.mulVecLin_apply] using hL v)

/-! ## 2. Bosonic Electroweak + Higgs Sector: Singlet `S` & Triplet `Ξ` vs. 9-Operator Warsaw EFT -/

/-- Projection selecting `(δκ_λ, δg_{hZZ}, T̂, δg_{hgg}, δg_{hWW}, Ŝ)` from `bosonicWarsawResponse`. -/
def ewHiggsProj : Matrix (Fin 6) (Fin 10) ℝ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- Linearized `6 × 9` response of `(δκ_λ, δg_{hZZ}, T̂, δg_{hgg}, δg_{hWW}, Ŝ)` to the 9
CP-even bosonic Warsaw coefficients `(c_G, c_W, c_H, c_{H□}, c_{HD}, c_{HG}, c_{HW}, c_{HB}, c_{HWB})`. -/
def ewHiggsBosonicResponse : Matrix (Fin 6) (Fin 9) ℝ :=
  !![0, 0, 1, -3 / 2, 3 / 8, 0, 0, 0, 0; 0, 0, 0, 1, -1 / 4, 0, 0, 0, 0;
     0, 0, 0, 0, -1 / 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem ewHiggsBosonicResponse_eq_proj :
    ewHiggsBosonicResponse = ewHiggsProj * bosonicWarsawResponse := by
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    simp [ewHiggsBosonicResponse, ewHiggsProj, bosonicWarsawResponse, Fin.sum_univ_succ]

/-- Unconstrained 9-parameter CP-even bosonic Warsaw EFT map into `Obs 6`. -/
def ewHiggsBosonicMap (O₀ : Obs 6) (c : Fin 9 → ℝ) : Obs 6 := O₀ + ewHiggsBosonicResponse *ᵥ c

/-- Exact rank `6` of the unconstrained 9-parameter bosonic SMEFT on the 6 EW+Higgs observables. -/
theorem ewHiggsBosonic_ir_full_rank (O₀ : Obs 6) {D_IR : Set (Fin 9 → ℝ)}
    (hD : D_IR ∈ 𝓝 (0 : Fin 9 → ℝ)) :
    Matrix.rank ewHiggsBosonicResponse = 6 ∧ paramsOn (ewHiggsBosonicMap O₀) D_IR = 6 ∧
      predictionsOn (ewHiggsBosonicMap O₀) D_IR = 0 := by
  let R : Matrix (Fin 9) (Fin 6) ℝ :=
    !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 3 / 2, 0, 0, 0, 0; 0, 1, -1 / 2, 0, 0, 0;
       0, 0, -2, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1]
  have hRk : Matrix.rank ewHiggsBosonicResponse = 6 := matrix_rank_eq_rows_of_right_inv _ R (by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [ewHiggsBosonicResponse, R, Matrix.mul_apply, Fin.sum_univ_succ]; try norm_num))
  have hPar : paramsOn (ewHiggsBosonicMap O₀) D_IR = 6 := by
    unfold ewHiggsBosonicMap; rw [smeft_linearized_observable_paramsOn O₀ ewHiggsBosonicResponse hD, hRk]
  exact ⟨hRk, hPar, by unfold predictionsOn; omega⟩

/-- Physical UV domain for the real scalar singlet `(κ_S, λ_S, M_S)`: `κ_S ≠ 0`, `M_S > 0`. -/
def singletDomain : Set (Fin 3 → ℝ) := {x | x 0 ≠ 0 ∧ 0 < x 2}

/-- Tree-level Warsaw matching map for `S ~ (1, 1)_0` (`arXiv:1711.10391`, Eq. (A.7) & Table 2,
with UV interaction `ℒ ⊃ -(1/2) M_S² S² - κ_S S (H†H) - λ_S S² (H†H)` so `S = -κ_S (H†H) / M_S²`):
`c_H = -λ_S κ_S² / M_S⁴`, `c_{H□} = -κ_S² / (2 M_S⁴)`. -/
def matchSinglet (x : Fin 3 → ℝ) : Fin 9 → ℝ :=
  ![0, 0, -(x 1 * (x 0) ^ 2 / (x 2) ^ 4), -((x 0) ^ 2 / (2 * (x 2) ^ 4)), 0, 0, 0, 0, 0]

private def singletRatioMat : Matrix (Fin 9) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 0, -1; -1 / 2, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]
private def singletObs10Mat : Matrix (Fin 10) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 3 / 4, -1; -1 / 2, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]
private def singletInv (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![(x 0) ^ 2 / (x 2) ^ 4, x 1 * (x 0) ^ 2 / (x 2) ^ 4]
private def singletInvJac : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, -4; 2, 1, -4]
private lemma singletDomain_mem_nhds : singletDomain ∈ 𝓝 (![1, 1, 1] : Fin 3 → ℝ) :=
  ((isOpen_ne.preimage (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 2))).mem_nhds ⟨by simp, by simp⟩

private lemma singletInv_hasStrictFDerivAt :
    HasStrictFDerivAt singletInv (LinearMap.toContinuousLinearMap (Matrix.mulVecLin singletInvJac)) ![1, 1, 1] := by
  have hr := hasStrictFDerivAt_ratio4 (0 : Fin 3) 2 (![1, 1, 1] : Fin 3 → ℝ) (by simp)
  have hmul := (projCLM (1 : Fin 3)).hasStrictFDerivAt.mul hr
  have hmulFn : (⇑(projCLM (1 : Fin 3)) * fun y : Fin 3 → ℝ => (y 0) ^ 2 / (y 2) ^ 4) =
      fun y => singletInv y 1 := funext fun y => by simp [projCLM, singletInv, mul_div_assoc]
  rw [hmulFn] at hmul
  have h0 : HasStrictFDerivAt (fun y : Fin 3 → ℝ => singletInv y 0)
      ((2 : ℝ) • projCLM 0 - (4 : ℝ) • projCLM 2) ![1, 1, 1] :=
    (show HasStrictFDerivAt (fun y : Fin 3 → ℝ => singletInv y 0) _ ![1, 1, 1] from
      by simpa [singletInv] using hr).congr_fderiv (by ext v; simp [projCLM])
  have h1 : HasStrictFDerivAt (fun y : Fin 3 → ℝ => singletInv y 1)
      ((2 : ℝ) • projCLM 0 + (1 : ℝ) • projCLM 1 - (4 : ℝ) • projCLM 2) ![1, 1, 1] :=
    hmul.congr_fderiv (by ext v; simp [projCLM]; ring)
  have hpi : HasStrictFDerivAt (fun y : Fin 3 → ℝ => fun i : Fin 2 => singletInv y i)
      (ContinuousLinearMap.pi fun i : Fin 2 => match i with
        | ⟨0, _⟩ => (2 : ℝ) • projCLM 0 - (4 : ℝ) • projCLM 2
        | ⟨1, _⟩ => (2 : ℝ) • projCLM 0 + (1 : ℝ) • projCLM 1 - (4 : ℝ) • projCLM 2) ![1, 1, 1] :=
    hasStrictFDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
  exact hpi.congr_fderiv (by
    ext v i; fin_cases i <;> (simp [singletInvJac, projCLM, Matrix.vecHead, Matrix.vecTail]; ring))

/-- **Real Scalar Singlet `S` UV-to-IR Collapse (`paramsOn = 2`, `predictionsOn = 4` on `Obs 6`):**
Collapses `paramsOn` from `6` to `2` on `Obs 6` (`predictionsOn = 4`, measure zero) and from `9`
to `2` on `Obs 10` (`predictionsOn = 8`), with universal Higgs suppression `δg_{hZZ} < 0`. -/
theorem singlet_uv_matching_collapse (O₀ : Obs 6) (O₁₀ : Obs 10) :
    (∀ x ∈ singletDomain, matchSinglet x 3 < 0 ∧ ewHiggsBosonicMap O₀ (matchSinglet x) 1 < O₀ 1 ∧
      ewHiggsBosonicMap O₀ (matchSinglet x) 2 = O₀ 2 ∧ ewHiggsBosonicMap O₀ (matchSinglet x) 5 = O₀ 5) ∧
    Matrix.rank ((ewHiggsBosonicResponse * singletRatioMat) * singletInvJac) = 2 ∧
    paramsOn (ewHiggsBosonicMap O₀ ∘ matchSinglet) singletDomain = 2 ∧
    predictionsOn (ewHiggsBosonicMap O₀ ∘ matchSinglet) singletDomain = 4 ∧
    volume ((ewHiggsBosonicMap O₀ ∘ matchSinglet) '' singletDomain) = 0 ∧
    paramsOn (bosonicWarsawMap O₁₀ ∘ matchSinglet) singletDomain = 2 ∧
    predictionsOn (bosonicWarsawMap O₁₀ ∘ matchSinglet) singletDomain = 8 ∧
    volume ((bosonicWarsawMap O₁₀ ∘ matchSinglet) '' singletDomain) = 0 := by
  have hFac : ∀ x, matchSinglet x = singletRatioMat *ᵥ singletInv x := fun x => by
    ext i; fin_cases i <;> (simp [matchSinglet, singletRatioMat, singletInv]; try ring)
  have hMat10 : bosonicWarsawResponse * singletRatioMat = singletObs10Mat := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      (simp [bosonicWarsawResponse, singletRatioMat, singletObs10Mat, Fin.sum_univ_succ]; try norm_num)
  have hFun6 : (ewHiggsBosonicMap O₀ ∘ matchSinglet) = fun x => O₀ + (ewHiggsBosonicResponse * singletRatioMat) *ᵥ singletInv x := by
    funext x; simp [Function.comp_apply, ewHiggsBosonicMap, hFac, Matrix.mulVec_mulVec]
  have hFun10 : (bosonicWarsawMap O₁₀ ∘ matchSinglet) = fun x => O₁₀ + singletObs10Mat *ᵥ singletInv x := by
    funext x; simp [Function.comp_apply, bosonicWarsawMap, hFac, Matrix.mulVec_mulVec, hMat10]
  have hRk6 : Matrix.rank ((ewHiggsBosonicResponse * singletRatioMat) * singletInvJac) = 2 :=
    matrix_rank_eq_of_factor _ _ !![0, 1, 0, 0, 0, 0; 1, -1 / 2, 0, 0, 0, 0] !![-1, 0; 0, -1; 0, 0] (by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [ewHiggsBosonicResponse, singletRatioMat, singletInvJac, Matrix.mul_apply, Fin.sum_univ_succ]; try norm_num))
  have hRk10 : Matrix.rank (singletObs10Mat * singletInvJac) = 2 :=
    matrix_rank_eq_of_factor _ _ !![0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, -1 / 2, 0, 0, 0, 0, 0, 0] !![-1, 0; 0, -1; 0, 0] (by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [singletObs10Mat, singletInvJac, Matrix.mul_apply, Fin.sum_univ_succ]; try norm_num))
  have h6 := affine_comp_exact_paramsOn O₀ (ewHiggsBosonicResponse * singletRatioMat)
    singletInv singletInvJac singletDomain_mem_nhds singletInv_hasStrictFDerivAt hRk6
  have h10 := affine_comp_exact_paramsOn O₁₀ singletObs10Mat
    singletInv singletInvJac singletDomain_mem_nhds singletInv_hasStrictFDerivAt hRk10
  rw [← hFun6] at h6; rw [← hFun10] at h10
  refine ⟨fun x hx => ?_, hRk6, h6.2.1, h6.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    h10.2.1, h10.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩
  have hpos : 0 < (x 0) ^ 2 / (2 * (x 2) ^ 4) := by have := sq_pos_of_ne_zero hx.1; have := pow_pos hx.2 4; positivity
  refine ⟨by simp [matchSinglet]; linarith, ?_, ?_, ?_⟩ <;>
    (simp [ewHiggsBosonicMap, ewHiggsBosonicResponse, matchSinglet]; try linarith)

/-- Shared 2-parameter UV domain `{x | x 0 ≠ 0 ∧ 0 < x 1}` (coupling `≠ 0`, heavy mass `> 0`). -/
def couplingMassDomain : Set (Fin 2 → ℝ) := {x | x 0 ≠ 0 ∧ 0 < x 1}
private lemma couplingMassDomain_mem_nhds : couplingMassDomain ∈ 𝓝 (![1, 1] : Fin 2 → ℝ) :=
  ((isOpen_ne.preimage (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))).mem_nhds ⟨by simp, by simp⟩
private def invQuartic (x : Fin 2 → ℝ) : Fin 1 → ℝ := ![(x 0) ^ 2 / (x 1) ^ 4]
private def invQuarticJac : Matrix (Fin 1) (Fin 2) ℝ := !![2, -4]
private lemma invQuartic_hasStrictFDerivAt :
    HasStrictFDerivAt invQuartic (LinearMap.toContinuousLinearMap (Matrix.mulVecLin invQuarticJac)) ![1, 1] :=
  hasStrictFDerivAt_fin1 (hasStrictFDerivAt_ratio4 (0 : Fin 2) 1 (![1, 1] : Fin 2 → ℝ) (by simp))
    fun v => by simp [invQuarticJac, projCLM, Matrix.vecHead, Matrix.vecTail]; ring

private lemma bosonic1Param_collapse_aux (O₀ : Obs 6) (O₁₀ : Obs 10)
    (matchF : (Fin 2 → ℝ) → (Fin 9 → ℝ)) (ratioMat : Matrix (Fin 9) (Fin 1) ℝ) (obs10Mat : Matrix (Fin 10) (Fin 1) ℝ)
    (hFac : ∀ x, matchF x = ratioMat *ᵥ invQuartic x) (hMat10 : bosonicWarsawResponse * ratioMat = obs10Mat)
    (hRk6 : Matrix.rank ((ewHiggsBosonicResponse * ratioMat) * invQuarticJac) = 1)
    (hRk10 : Matrix.rank (obs10Mat * invQuarticJac) = 1) :
    paramsOn (ewHiggsBosonicMap O₀ ∘ matchF) couplingMassDomain = 1 ∧
      predictionsOn (ewHiggsBosonicMap O₀ ∘ matchF) couplingMassDomain = 5 ∧
      volume ((ewHiggsBosonicMap O₀ ∘ matchF) '' couplingMassDomain) = 0 ∧
      paramsOn (bosonicWarsawMap O₁₀ ∘ matchF) couplingMassDomain = 1 ∧
      predictionsOn (bosonicWarsawMap O₁₀ ∘ matchF) couplingMassDomain = 9 ∧
      volume ((bosonicWarsawMap O₁₀ ∘ matchF) '' couplingMassDomain) = 0 := by
  have hFun6 : (ewHiggsBosonicMap O₀ ∘ matchF) = fun x => O₀ + (ewHiggsBosonicResponse * ratioMat) *ᵥ invQuartic x := by
    funext x; simp [Function.comp_apply, ewHiggsBosonicMap, hFac, Matrix.mulVec_mulVec]
  have hFun10 : (bosonicWarsawMap O₁₀ ∘ matchF) = fun x => O₁₀ + obs10Mat *ᵥ invQuartic x := by
    funext x; simp [Function.comp_apply, bosonicWarsawMap, hFac, Matrix.mulVec_mulVec, hMat10]
  have h6 := affine_comp_exact_paramsOn O₀ (ewHiggsBosonicResponse * ratioMat)
    invQuartic invQuarticJac couplingMassDomain_mem_nhds invQuartic_hasStrictFDerivAt hRk6
  have h10 := affine_comp_exact_paramsOn O₁₀ obs10Mat
    invQuartic invQuarticJac couplingMassDomain_mem_nhds invQuartic_hasStrictFDerivAt hRk10
  rw [← hFun6] at h6; rw [← hFun10] at h10
  exact ⟨h6.2.1, h6.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega),
    h10.2.1, h10.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- Minimal trilinear real scalar singlet (`λ_S = 0`, inputs `(κ_S, M_S)`): only `c_{H□}`. -/
def matchSingletMin (x : Fin 2 → ℝ) : Fin 9 → ℝ := matchSinglet ![x 0, 0, x 1]

private def singletMinRatioMat : Matrix (Fin 9) (Fin 1) ℝ := !![0; 0; 0; -1 / 2; 0; 0; 0; 0; 0]
private def singletMinObs10Mat : Matrix (Fin 10) (Fin 1) ℝ := !![0; 0; 3 / 4; -1 / 2; 0; 0; 0; 0; 0; 0]

/-- **Minimal Trilinear Singlet `S` (`λ_S = 0`): `paramsOn = 1`, `predictionsOn = 5` on `Obs 6`
(`9` on `Obs 10`)**, with locked `2 (δκ_λ - O₀ 0) = -3 (δg_{hZZ} - O₀ 1)`. -/
theorem singletMin_uv_matching_collapse (O₀ : Obs 6) (O₁₀ : Obs 10) :
    (∀ x : Fin 2 → ℝ, 2 * (ewHiggsBosonicMap O₀ (matchSingletMin x) 0 - O₀ 0) =
      -3 * (ewHiggsBosonicMap O₀ (matchSingletMin x) 1 - O₀ 1)) ∧
    Matrix.rank ((ewHiggsBosonicResponse * singletMinRatioMat) * invQuarticJac) = 1 ∧
    paramsOn (ewHiggsBosonicMap O₀ ∘ matchSingletMin) couplingMassDomain = 1 ∧
    predictionsOn (ewHiggsBosonicMap O₀ ∘ matchSingletMin) couplingMassDomain = 5 ∧
    volume ((ewHiggsBosonicMap O₀ ∘ matchSingletMin) '' couplingMassDomain) = 0 ∧
    paramsOn (bosonicWarsawMap O₁₀ ∘ matchSingletMin) couplingMassDomain = 1 ∧
    predictionsOn (bosonicWarsawMap O₁₀ ∘ matchSingletMin) couplingMassDomain = 9 := by
  have hMat10 : bosonicWarsawResponse * singletMinRatioMat = singletMinObs10Mat := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      (simp [bosonicWarsawResponse, singletMinRatioMat, singletMinObs10Mat, Fin.sum_univ_succ]; try norm_num)
  have hFac : ∀ x, matchSingletMin x = singletMinRatioMat *ᵥ invQuartic x := fun x => by
    ext i; fin_cases i <;> simp [matchSingletMin, matchSinglet, singletMinRatioMat, invQuartic]; ring
  have hRk6 : Matrix.rank ((ewHiggsBosonicResponse * singletMinRatioMat) * invQuarticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![0, -1, 0, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [ewHiggsBosonicResponse, singletMinRatioMat, invQuarticJac, Matrix.mul_apply, Fin.sum_univ_succ])
  have hRk10 : Matrix.rank (singletMinObs10Mat * invQuarticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![0, 0, 0, -1, 0, 0, 0, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [singletMinObs10Mat, invQuarticJac, Matrix.mul_apply, Fin.sum_univ_succ])
  have hC := bosonic1Param_collapse_aux O₀ O₁₀ matchSingletMin singletMinRatioMat
    singletMinObs10Mat hFac hMat10 hRk6 hRk10
  exact ⟨fun x => (by simp [ewHiggsBosonicMap, ewHiggsBosonicResponse, matchSingletMin, matchSinglet]; ring),
    hRk6, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1⟩

/-- Tree-level bosonic-sector Warsaw matching map for `Ξ ~ (1, 3)_0` (`Y = 0`, `arXiv:1711.10391`,
Table 2): `c_{HD} = -2 κ_Ξ² / M_Ξ⁴`, `c_{H□} = κ_Ξ² / (2 M_Ξ⁴)`, `c_H = 4 λ κ_Ξ² / M_Ξ⁴`.
Note: the quartic portal coupling `λ_Ξ` (`|H|² Tr(Ξ²)`) is set to `0`, and this purely bosonic
projection omits the Yukawa-type operators `(c_{eH}, c_{uH}, c_{dH})` also generated when
reducing `(H†H)|DH|²` via the Higgs equation of motion. -/
def matchTriplet (lam : ℝ) (x : Fin 2 → ℝ) : Fin 9 → ℝ :=
  ![0, 0, 4 * lam * (x 0) ^ 2 / (x 1) ^ 4, (x 0) ^ 2 / (2 * (x 1) ^ 4),
    -(2 * (x 0) ^ 2 / (x 1) ^ 4), 0, 0, 0, 0]

private def tripletRatioMat (lam : ℝ) : Matrix (Fin 9) (Fin 1) ℝ :=
  !![0; 0; 4 * lam; 1 / 2; -2; 0; 0; 0; 0]
private def tripletObs10Mat (lam : ℝ) : Matrix (Fin 10) (Fin 1) ℝ :=
  !![0; 0; 4 * lam - 3 / 2; 1; 1; 0; 0; 0; 0; 0]

/-- **Real Scalar Triplet `Ξ` (`Y = 0`) UV-to-IR Collapse (`paramsOn = 1`, `predictionsOn = 5`):**
Proves locked `c_{HD} = -4 c_{H□}`, strictly positive custodial `α T = -v² c_{HD} / 2 > 0`,
locked `δg_{hZZ} - O₀ 1 = T̂ - O₀ 2`, exact rank `1`, and collapse `1 < 6` (`1 < 9` on `Obs 10`). -/
theorem triplet_uv_matching_collapse (lam : ℝ) (O₀ : Obs 6) (O₁₀ : Obs 10) :
    (∀ x : Fin 2 → ℝ, matchTriplet lam x 4 = -4 * matchTriplet lam x 3) ∧
    (∀ x ∈ couplingMassDomain, ∀ v : ℝ, v ≠ 0 → 0 < -(v ^ 2 * matchTriplet lam x 4 / 2)) ∧
    (∀ x : Fin 2 → ℝ, ewHiggsBosonicMap O₀ (matchTriplet lam x) 1 - O₀ 1 =
      ewHiggsBosonicMap O₀ (matchTriplet lam x) 2 - O₀ 2) ∧
    Matrix.rank ((ewHiggsBosonicResponse * tripletRatioMat lam) * invQuarticJac) = 1 ∧
    paramsOn (ewHiggsBosonicMap O₀ ∘ matchTriplet lam) couplingMassDomain = 1 ∧
    predictionsOn (ewHiggsBosonicMap O₀ ∘ matchTriplet lam) couplingMassDomain = 5 ∧
    volume ((ewHiggsBosonicMap O₀ ∘ matchTriplet lam) '' couplingMassDomain) = 0 ∧
    paramsOn (bosonicWarsawMap O₁₀ ∘ matchTriplet lam) couplingMassDomain = 1 ∧
    predictionsOn (bosonicWarsawMap O₁₀ ∘ matchTriplet lam) couplingMassDomain = 9 ∧
    volume ((bosonicWarsawMap O₁₀ ∘ matchTriplet lam) '' couplingMassDomain) = 0 := by
  have hMat10 : bosonicWarsawResponse * tripletRatioMat lam = tripletObs10Mat lam := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      (simp [bosonicWarsawResponse, tripletRatioMat, tripletObs10Mat, Fin.sum_univ_succ]; try ring)
  have hFac : ∀ x, matchTriplet lam x = tripletRatioMat lam *ᵥ invQuartic x := fun x => by
    ext i; fin_cases i <;> simp [matchTriplet, tripletRatioMat, invQuartic] <;> ring
  have hRk6 : Matrix.rank ((ewHiggsBosonicResponse * tripletRatioMat lam) * invQuarticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![0, 0, 1 / 2, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [ewHiggsBosonicResponse, tripletRatioMat, invQuarticJac, Matrix.mul_apply, Fin.sum_univ_succ])
  have hRk10 : Matrix.rank (tripletObs10Mat lam * invQuarticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![0, 0, 0, 0, 1 / 2, 0, 0, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [tripletObs10Mat, invQuarticJac, Matrix.mul_apply, Fin.sum_univ_succ])
  have hC := bosonic1Param_collapse_aux O₀ O₁₀ (matchTriplet lam) (tripletRatioMat lam)
    (tripletObs10Mat lam) hFac hMat10 hRk6 hRk10
  refine ⟨fun x => by simp [matchTriplet]; ring, fun x hx v hv => ?_,
    fun x => by simp [ewHiggsBosonicMap, ewHiggsBosonicResponse, matchTriplet]; ring,
    hRk6, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2⟩
  have := sq_pos_of_ne_zero hv; have := sq_pos_of_ne_zero hx.1; have := pow_pos hx.2 4
  have hEq : -(v ^ 2 * matchTriplet lam x 4 / 2) = v ^ 2 * ((x 0) ^ 2 / (x 1) ^ 4) := by
    simp [matchTriplet]; ring
  rw [hEq]; positivity

/-! ## 3. Heavy Hypercharge-Coupled `Z'` (`B₁` Vector Boson) vs. Electroweak `Z`-Pole IR SMEFT -/

/-- Exact SM hypercharges `(Y_H, Y_ℓ, Y_e, Y_q, Y_u, Y_d)`. -/
def smY_H : ℝ := 1 / 2
def smY_l : ℝ := -1 / 2
def smY_e : ℝ := -1
def smY_q : ℝ := 1 / 6
def smY_u : ℝ := 2 / 3
def smY_d : ℝ := -1 / 3

/-- Tree-level Warsaw matching map for a heavy hypercharge-coupled `Z'` (`B₁ ~ (1, 1)_0`,
`arXiv:1711.10391`, Table 6) into
`(c_{HD}, c_{H□}, c_{Hℓ}^{(1)}, c_{He}, c_{Hq}^{(1)}, c_{Hu}, c_{Hd}, c_{ℓℓ})`. -/
def matchZPrime (x : Fin 2 → ℝ) : Fin 8 → ℝ :=
  ![-(2 * (x 0) ^ 2 * smY_H ^ 2 / (x 1) ^ 2), -((x 0) ^ 2 * smY_H ^ 2 / (2 * (x 1) ^ 2)),
    -((x 0) ^ 2 * smY_H * smY_l / (x 1) ^ 2), -((x 0) ^ 2 * smY_H * smY_e / (x 1) ^ 2),
    -((x 0) ^ 2 * smY_H * smY_q / (x 1) ^ 2), -((x 0) ^ 2 * smY_H * smY_u / (x 1) ^ 2),
    -((x 0) ^ 2 * smY_H * smY_d / (x 1) ^ 2), -((x 0) ^ 2 * smY_l ^ 2 / (2 * (x 1) ^ 2))]

private def zprimeRatioMat : Matrix (Fin 8) (Fin 1) ℝ := !![-1 / 2; -1 / 8; 1 / 4; 1 / 2; -1 / 12; -1 / 3; 1 / 6; -1 / 8]
private def invQuadratic (x : Fin 2 → ℝ) : Fin 1 → ℝ := ![(x 0) ^ 2 / (x 1) ^ 2]
private def invQuadraticJac : Matrix (Fin 1) (Fin 2) ℝ := !![2, -2]
private lemma invQuadratic_hasStrictFDerivAt :
    HasStrictFDerivAt invQuadratic (LinearMap.toContinuousLinearMap (Matrix.mulVecLin invQuadraticJac)) ![1, 1] :=
  hasStrictFDerivAt_fin1 (hasStrictFDerivAt_ratio2 (0 : Fin 2) 1 (![1, 1] : Fin 2 → ℝ) (by simp))
    fun v => by simp [invQuadraticJac, projCLM, Matrix.vecHead, Matrix.vecTail]; ring

/-- Linearized `6 × 8` EW `Z`-pole + `M_W` response (`{α, G_F, M_Z}` scheme, `s_W² = 1/4, v² = 1`)
mapping `(c_{HD}, c_{H□}, c_{Hℓ}^{(1)}, c_{He}, c_{Hq}^{(1)}, c_{Hu}, c_{Hd}, c_{ℓℓ})` to
`(δM_W/M_W, δΓ_Z/Γ_Z, δg_L^ℓ, δg_R^ℓ, δg_L^u, δg_R^u)`. -/
def ewZPoleResponse : Matrix (Fin 6) (Fin 8) ℝ :=
  !![-3 / 8, 0, 0, 0, 0, 0, 0, 0; -29 / 43, 0, -9 / 43, -9 / 43, 21 / 43, 12 / 43, -9 / 43, 0;
     1 / 4, 0, -1 / 2, 0, 0, 0, 0, 0; 1 / 8, 0, 0, -1 / 2, 0, 0, 0, 0;
     -5 / 24, 0, 0, 0, -1 / 2, 0, 0, 0; -1 / 12, 0, 0, 0, 0, -1 / 2, 0, 0]

/-- Unconstrained 8-operator electroweak `Z`-pole + `M_W` IR SMEFT observable map. -/
def ewZPoleMap (O₀ : Obs 6) (c : Fin 8 → ℝ) : Obs 6 := O₀ + ewZPoleResponse *ᵥ c

/-- The unconstrained 8-operator electroweak IR SMEFT fit has full rank `6` on `Obs 6`. -/
theorem ewZPole_ir_full_rank (O₀ : Obs 6) {D_IR : Set (Fin 8 → ℝ)}
    (hD : D_IR ∈ 𝓝 (0 : Fin 8 → ℝ)) :
    Matrix.rank ewZPoleResponse = 6 ∧ paramsOn (ewZPoleMap O₀) D_IR = 6 ∧
      predictionsOn (ewZPoleMap O₀) D_IR = 0 := by
  let R : Matrix (Fin 8) (Fin 6) ℝ :=
    !![-8 / 3, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; -4 / 3, 0, -2, 0, 0, 0; -2 / 3, 0, 0, -2, 0, 0;
       10 / 9, 0, 0, 0, -2, 0; 4 / 9, 0, 0, 0, 0, -2;
       124 / 9, -43 / 9, 2, 2, -14 / 3, -8 / 3; 0, 0, 0, 0, 0, 0]
  have hRk : Matrix.rank ewZPoleResponse = 6 := matrix_rank_eq_rows_of_right_inv _ R (by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [ewZPoleResponse, R, Matrix.mul_apply, Fin.sum_univ_succ]; try norm_num))
  have hPar : paramsOn (ewZPoleMap O₀) D_IR = 6 := by
    unfold ewZPoleMap; rw [smeft_linearized_observable_paramsOn O₀ ewZPoleResponse hD, hRk]
  exact ⟨hRk, hPar, by unfold predictionsOn; omega⟩

/-- **Heavy Hypercharge `Z'` UV-to-IR Collapse (`paramsOn = 1`, `predictionsOn = 5`):**
Every electroweak `Z`-pole + `M_W` shift depends solely on `r = g_{Z'}² / M_{Z'}²`, collapsing
rank-6 IR SMEFT (`paramsOn = 6`) to `paramsOn = 1`, `predictionsOn = 5`, with locked
`129 (δΓ_Z - O₀ 1) = 8 (δM_W - O₀ 0)` and `3 (δg_L^ℓ - O₀ 2) = -4 (δM_W - O₀ 0)`. -/
theorem zprime_uv_matching_collapse (O₀ : Obs 6) :
    (∀ x : Fin 2 → ℝ,
      matchZPrime x 0 = 4 * matchZPrime x 1 ∧ matchZPrime x 0 = 4 * matchZPrime x 7 ∧
      129 * (ewZPoleMap O₀ (matchZPrime x) 1 - O₀ 1) = 8 * (ewZPoleMap O₀ (matchZPrime x) 0 - O₀ 0) ∧
      3 * (ewZPoleMap O₀ (matchZPrime x) 2 - O₀ 2) = -4 * (ewZPoleMap O₀ (matchZPrime x) 0 - O₀ 0)) ∧
    Matrix.rank ((ewZPoleResponse * zprimeRatioMat) * invQuadraticJac) = 1 ∧
    paramsOn (ewZPoleMap O₀ ∘ matchZPrime) couplingMassDomain = 1 ∧
    predictionsOn (ewZPoleMap O₀ ∘ matchZPrime) couplingMassDomain = 5 ∧
    volume ((ewZPoleMap O₀ ∘ matchZPrime) '' couplingMassDomain) = 0 := by
  have hFac : ∀ x, matchZPrime x = zprimeRatioMat *ᵥ invQuadratic x := fun x => by
    ext i; fin_cases i <;> simp [matchZPrime, zprimeRatioMat, invQuadratic, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d] <;> ring
  have hFun : (ewZPoleMap O₀ ∘ matchZPrime) = fun x => O₀ + (ewZPoleResponse * zprimeRatioMat) *ᵥ invQuadratic x := by
    funext x; simp [Function.comp_apply, ewZPoleMap, hFac, Matrix.mulVec_mulVec]
  have hRk : Matrix.rank ((ewZPoleResponse * zprimeRatioMat) * invQuadraticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![8 / 3, 0, 0, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [ewZPoleResponse, zprimeRatioMat, invQuadraticJac, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num)
  have hRes := affine_comp_exact_paramsOn O₀ (ewZPoleResponse * zprimeRatioMat)
    invQuadratic invQuadraticJac couplingMassDomain_mem_nhds invQuadratic_hasStrictFDerivAt hRk
  rw [← hFun] at hRes
  refine ⟨fun x => ⟨by simp [matchZPrime, smY_H]; ring, by simp [matchZPrime, smY_H, smY_l]; ring,
      ?_, ?_⟩, hRk, hRes.2.1, hRes.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩ <;>
    (simp [ewZPoleMap, ewZPoleResponse, matchZPrime, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d]; ring)

/-! ## 4. Scalar Leptoquark `S₁ ~ (3̄, 1)_{1/3}` vs. 2-Operator Semileptonic IR SMEFT -/

/-- Tree-level Warsaw matching map for `S₁ ~ (3̄, 1)_{1/3}` (`arXiv:1711.10391`, Table 2):
`c_{ℓq}^{(1)} = -c_{ℓq}^{(3)} = y_L² / (4 M_{S₁}²)`. -/
def matchLeptoquarkS1 (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![(x 0) ^ 2 / (4 * (x 1) ^ 2), -((x 0) ^ 2 / (4 * (x 1) ^ 2))]
private def leptoquarkRatioMat : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 4; -1 / 4]
/-- Linearized `4 × 2` semileptonic / Drell–Yan response mapping `(c_{ℓq}^{(1)}, c_{ℓq}^{(3)})` to `(A_{ue}, A_{dν}, A_{de}, A_{cc})`. -/
def semileptonicResponse : Matrix (Fin 4) (Fin 2) ℝ := !![1, -1; 1, -1; 1, 1; 0, 2]
/-- Unconstrained 2-operator semileptonic IR SMEFT map on 4 flavor / Drell–Yan channels. -/
def semileptonicMap (O₀ : Obs 4) (c : Fin 2 → ℝ) : Obs 4 := O₀ + semileptonicResponse *ᵥ c

/-- **Scalar Leptoquark `S₁` UV-to-IR Collapse vs. 2-Operator IR SMEFT (`1 < 2`):**
Collapses rank-2 IR SMEFT (`paramsOn = 2`, `predictionsOn = 2`) to `paramsOn = 1`,
`predictionsOn = 3` (measure zero), with vanishing `A_{de} = O₀ 2` and `A_{ue} - O₀ 0 = -(A_{cc} - O₀ 3)`. -/
theorem leptoquarkS1_uv_matching_collapse (O₀ : Obs 4) {D_IR : Set (Fin 2 → ℝ)}
    (hD : D_IR ∈ 𝓝 (0 : Fin 2 → ℝ)) :
    (Matrix.rank semileptonicResponse = 2 ∧
      paramsOn (semileptonicMap O₀) D_IR = 2 ∧ predictionsOn (semileptonicMap O₀) D_IR = 2) ∧
    (∀ x : Fin 2 → ℝ, matchLeptoquarkS1 x 0 + matchLeptoquarkS1 x 1 = 0 ∧
      semileptonicMap O₀ (matchLeptoquarkS1 x) 2 = O₀ 2 ∧
      semileptonicMap O₀ (matchLeptoquarkS1 x) 0 - O₀ 0 =
        -(semileptonicMap O₀ (matchLeptoquarkS1 x) 3 - O₀ 3)) ∧
    Matrix.rank ((semileptonicResponse * leptoquarkRatioMat) * invQuadraticJac) = 1 ∧
    paramsOn (semileptonicMap O₀ ∘ matchLeptoquarkS1) couplingMassDomain = 1 ∧
    predictionsOn (semileptonicMap O₀ ∘ matchLeptoquarkS1) couplingMassDomain = 3 ∧
    volume ((semileptonicMap O₀ ∘ matchLeptoquarkS1) '' couplingMassDomain) = 0 ∧
    paramsOn (semileptonicMap O₀ ∘ matchLeptoquarkS1) couplingMassDomain <
      paramsOn (semileptonicMap O₀) D_IR := by
  have hIRrk : Matrix.rank semileptonicResponse = 2 := by
    let L : Matrix (Fin 2) (Fin 4) ℝ := !![1 / 2, 0, 1 / 2, 0; 0, 0, 0, 1 / 2]
    have hL : L * semileptonicResponse = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [L, semileptonicResponse, Matrix.mul_apply, Fin.sum_univ_four]; try norm_num)
    have hle : Matrix.rank semileptonicResponse ≤ 2 := by simpa using Matrix.rank_le_card_width semileptonicResponse
    have h1 : Matrix.rank (L * semileptonicResponse) = 2 := by rw [hL, Matrix.rank_one]; simp
    have h2 := Matrix.rank_mul_le_right L semileptonicResponse; omega
  have hIRpar : paramsOn (semileptonicMap O₀) D_IR = 2 := by
    unfold semileptonicMap; rw [smeft_linearized_observable_paramsOn O₀ semileptonicResponse hD, hIRrk]
  have hFac : ∀ x, matchLeptoquarkS1 x = leptoquarkRatioMat *ᵥ invQuadratic x := fun x => by
    ext i; fin_cases i <;> simp [matchLeptoquarkS1, leptoquarkRatioMat, invQuadratic] <;> ring
  have hFun : (semileptonicMap O₀ ∘ matchLeptoquarkS1) =
      fun x => O₀ + (semileptonicResponse * leptoquarkRatioMat) *ᵥ invQuadratic x := by
    funext x; simp [Function.comp_apply, semileptonicMap, hFac, Matrix.mulVec_mulVec]
  have hUVrk : Matrix.rank ((semileptonicResponse * leptoquarkRatioMat) * invQuadraticJac) = 1 :=
    matrix_rank_eq_of_factor _ _ !![1, 0, 0, 0] !![1; 0] (by
      ext i j; fin_cases i; fin_cases j
      simp [semileptonicResponse, leptoquarkRatioMat, invQuadraticJac, Matrix.mul_apply]; norm_num)
  have hUV := affine_comp_exact_paramsOn O₀ (semileptonicResponse * leptoquarkRatioMat)
    invQuadratic invQuadraticJac couplingMassDomain_mem_nhds invQuadratic_hasStrictFDerivAt hUVrk
  rw [← hFun] at hUV
  refine ⟨⟨hIRrk, hIRpar, by unfold predictionsOn; omega⟩, fun x => ⟨by simp [matchLeptoquarkS1],
      by simp [semileptonicMap, semileptonicResponse, matchLeptoquarkS1],
      by simp [semileptonicMap, semileptonicResponse, matchLeptoquarkS1]; ring⟩,
    hUVrk, hUV.2.1, hUV.2.2, volume_image_eq_zero_of_predictionsOn_pos (by omega), by omega⟩

/-! ## 5. Master Theorem and Non-Vacuous Sanity Witnesses -/

/-- **Master UV-to-IR SMEFT Matching & Parameter Collapse Theorem:**
Contrasts the unconstrained dimension-6 Warsaw EFT (`2499` parameters at `N_f = 3`, `9` CP-even
bosonic parameters on `Obs 10`, `6` on `Obs 6`, `6` on electroweak `Z`-pole + `M_W`, `2` on
semileptonic channels) against all four canonical single-mediator UV completions (`S`, `Ξ`,
`Z'`, `S₁`), certifying strict parameter collapse (`paramsOn UV < paramsOn IR`), exact Jacobian
ranks, Lebesgue-null prediction slivers, and concrete non-vacuous witnesses. -/
theorem smeft_uv_matching_collapse_master :
    (smeftDim6BNC_total 3 = 2499 ∧ smeftDim6BNC_cpEven 0 = 9 ∧
      paramsOn (bosonicWarsawMap 0) univ = 9 ∧ paramsOn (ewHiggsBosonicMap 0) univ = 6 ∧
      paramsOn (ewZPoleMap 0) univ = 6 ∧ paramsOn (semileptonicMap 0) univ = 2) ∧
    (paramsOn (ewHiggsBosonicMap 0 ∘ matchSinglet) singletDomain = 2 ∧
      predictionsOn (ewHiggsBosonicMap 0 ∘ matchSinglet) singletDomain = 4 ∧
      paramsOn (ewHiggsBosonicMap 0 ∘ matchSingletMin) couplingMassDomain = 1 ∧
      predictionsOn (ewHiggsBosonicMap 0 ∘ matchSingletMin) couplingMassDomain = 5 ∧
      paramsOn (bosonicWarsawMap 0 ∘ matchSingletMin) couplingMassDomain < paramsOn (bosonicWarsawMap 0) univ ∧
      volume ((ewHiggsBosonicMap 0 ∘ matchSinglet) '' singletDomain) = 0) ∧
    (paramsOn (ewHiggsBosonicMap 0 ∘ matchTriplet (129 / 1000)) couplingMassDomain = 1 ∧
      predictionsOn (ewHiggsBosonicMap 0 ∘ matchTriplet (129 / 1000)) couplingMassDomain = 5 ∧
      paramsOn (bosonicWarsawMap 0 ∘ matchTriplet (129 / 1000)) couplingMassDomain < paramsOn (bosonicWarsawMap 0) univ ∧
      volume ((ewHiggsBosonicMap 0 ∘ matchTriplet (129 / 1000)) '' couplingMassDomain) = 0 ∧
      matchTriplet (129 / 1000) ![1, 1] 4 = -2 ∧ matchTriplet (129 / 1000) ![1, 1] 3 = 1 / 2) ∧
    (paramsOn (ewZPoleMap 0 ∘ matchZPrime) couplingMassDomain = 1 ∧
      predictionsOn (ewZPoleMap 0 ∘ matchZPrime) couplingMassDomain = 5 ∧
      paramsOn (ewZPoleMap 0 ∘ matchZPrime) couplingMassDomain < paramsOn (ewZPoleMap 0) univ ∧
      volume ((ewZPoleMap 0 ∘ matchZPrime) '' couplingMassDomain) = 0 ∧
      ewZPoleMap 0 (matchZPrime ![1, 1]) 0 = 3 / 16 ∧ ewZPoleMap 0 (matchZPrime ![1, 1]) 1 = 1 / 86) ∧
    (paramsOn (semileptonicMap 0 ∘ matchLeptoquarkS1) couplingMassDomain = 1 ∧
      predictionsOn (semileptonicMap 0 ∘ matchLeptoquarkS1) couplingMassDomain = 3 ∧
      paramsOn (semileptonicMap 0 ∘ matchLeptoquarkS1) couplingMassDomain < paramsOn (semileptonicMap 0) univ ∧
      volume ((semileptonicMap 0 ∘ matchLeptoquarkS1) '' couplingMassDomain) = 0 ∧
      semileptonicMap 0 (matchLeptoquarkS1 ![1, 1]) 0 = 1 / 2 ∧ semileptonicMap 0 (matchLeptoquarkS1 ![1, 1]) 2 = 0) := by
  have hBos := bosonicSMEFT_paramsOn_collapse (129 / 1000) 0 univ_mem univ_mem
  have hBos6 := ewHiggsBosonic_ir_full_rank 0 univ_mem; have hEW6 := ewZPole_ir_full_rank 0 univ_mem
  have hS := singlet_uv_matching_collapse 0 0; have hSmin := singletMin_uv_matching_collapse 0 0
  have hTri := triplet_uv_matching_collapse (129 / 1000) 0 0; have hZp := zprime_uv_matching_collapse 0
  have hLQ := leptoquarkS1_uv_matching_collapse 0 univ_mem
  have hBosPar : paramsOn (bosonicWarsawMap 0) univ = 9 := by rw [hBos.1, smeftDim6_generation_table.1.1]
  refine ⟨⟨smeftDim6_generation_table.2.2.2.2.2.1, smeftDim6_generation_table.1.1,
      hBosPar, hBos6.2.1, hEW6.2.1, hLQ.1.2.1⟩,
    ⟨hS.2.2.1, hS.2.2.2.1, hSmin.2.2.1, hSmin.2.2.2.1, by omega, hS.2.2.2.2.1⟩,
    ⟨hTri.2.2.2.2.1, hTri.2.2.2.2.2.1, by omega, hTri.2.2.2.2.2.2.1,
      by simp [matchTriplet], by simp [matchTriplet]⟩,
    ⟨hZp.2.2.1, hZp.2.2.2.1, by omega, hZp.2.2.2.2,
      by simp [ewZPoleMap, ewZPoleResponse, matchZPrime, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d]; norm_num,
      by simp [ewZPoleMap, ewZPoleResponse, matchZPrime, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d]; norm_num⟩,
    ⟨hLQ.2.2.2.1, hLQ.2.2.2.2.1, hLQ.2.2.2.2.2.2, hLQ.2.2.2.2.2.1,
      by simp [semileptonicMap, semileptonicResponse, matchLeptoquarkS1]; norm_num,
      by simp [semileptonicMap, semileptonicResponse, matchLeptoquarkS1]⟩⟩

end
end EverythingIsALie.Translators
