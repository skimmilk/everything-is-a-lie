/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.AdjointGroup

/-!
# Concrete `W(E₈) ⊂ N_{CompactE8}(T⁸)` (`696,729,600` Elements) and Class-Function Weyl Invariance

Builds directly on `CompactE8AdjointGroup` and `CompactE8TorusOrthogonality` to prove:
1. Exact exponential conjugation `g * e8Exp x t * g⁻¹ = e8Exp (g.1.1 *ᵥ x) t` in `CompactE8`,
   and the exact root-`SU(2)` Weyl reflection `e8RootRefl r := e8Exp (e8BasisU r) (π / √2)`
   conjugating `e8TorusRaw φ` to `e8TorusRaw (e8RootReflect r φ)` for all `120` positive roots.
2. Generation of all `696,729,600` elements of `CompactE8.E8Weyl` by its eight simple reflections,
   concrete realization of every `w : CompactE8.E8Weyl` inside `N_{CompactE8}(T⁸)`, faithfulness
   of the induced conjugation action on `e8Torus`, and Weyl invariance for every conjugation-invariant
   class function on `CompactE8` (including `CompactE8.e8Char248`).
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

/-! ### 1. Exponential Conjugation and Exact Root-`SU(2)` Weyl Reflections via `e8Exp` -/

private lemma e8ExpCLM_comm_ad' (x : Vec248R) (s : ℝ) : e8ExpCLM x s * adCLM x = adCLM x * e8ExpCLM x s :=
  (((Commute.refl (adCLM x)).smul_left s).exp_left).eq

private lemma hasDerivAt_e8ExpCLM' (x : Vec248R) (s : ℝ) :
    HasDerivAt (e8ExpCLM x) (adCLM x * e8ExpCLM x s) s :=
  hasDerivAt_exp_smul_const' (adCLM x) s

private lemma hasDerivAt_e8ExpCLM_apply' (x u : Vec248R) (s : ℝ) :
    HasDerivAt (fun t => e8ExpCLM x t u) (e8Bracket x (e8ExpCLM x s u)) s :=
  (ContinuousLinearMap.apply ℝ Vec248R u).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e8ExpCLM' x s)

private lemma hasDerivAt_e8ExpCLM_neg' (x : Vec248R) (s : ℝ) :
    HasDerivAt (fun t => e8ExpCLM x (-t)) (-(e8ExpCLM x (-s) * adCLM x)) s :=
  ((hasDerivAt_e8ExpCLM' x (-s)).scomp s (hasDerivAt_neg s)).congr_deriv
    (by rw [← e8ExpCLM_comm_ad', neg_one_smul])

private lemma e8ExpCLM_eq_of_ode (x : Vec248R) (W : ℝ → Vec248R)
    (hW : ∀ s : ℝ, HasDerivAt W (e8Bracket x (W s)) s) (t : ℝ) :
    e8ExpCLM x t (W 0) = W t := by
  let F : ℝ → Vec248R := fun s => e8ExpCLM x (-s) (W s)
  have hF (s : ℝ) : HasDerivAt F 0 s := ((hasDerivAt_e8ExpCLM_neg' x s).clm_apply (hW s)).congr_deriv
    (by change -(e8ExpCLM x (-s) (e8Bracket x (W s))) + e8ExpCLM x (-s) (e8Bracket x (W s)) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  rw [show F 0 = W 0 by simp [F, e8ExpCLM_zero]] at hconst
  have h1 := congrArg (e8ExpCLM x t) hconst
  rw [show e8ExpCLM x t (F t) = W t by
    change (e8ExpCLM x t * e8ExpCLM x (-t)) (W t) = W t
    rw [← e8ExpCLM_add, add_neg_cancel, e8ExpCLM_zero]; rfl] at h1
  exact h1.symm

/-- **Exact Exponential Conjugation in `CompactE8`:** `g · exp(t ad x) · g⁻¹ = exp(t ad (g x))`. -/
theorem e8Exp_conj (g : CompactE8) (x : Vec248R) (t : ℝ) :
    g * e8Exp x t * g⁻¹ = e8Exp (g.1.1 *ᵥ x) t := by
  apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
  let v : Vec248R := Pi.single j 1
  change ((g.1.1 * e8ExpMat x t * g.1.1ᵀ) *ᵥ v) = e8ExpMat (g.1.1 *ᵥ x) t *ᵥ v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e8ExpMat_mulVec, e8ExpMat_mulVec]
  let W : ℝ → Vec248R := fun s => g.1.1 *ᵥ e8ExpCLM x s (g.1.1ᵀ *ᵥ v)
  have hW0 : W 0 = v := by
    simp only [W, e8ExpCLM_zero]; change g.1.1 *ᵥ (g.1.1ᵀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec]
  have hW (s : ℝ) : HasDerivAt W (e8Bracket (g.1.1 *ᵥ x) (W s)) s := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_pi.mp (hasDerivAt_e8ExpCLM_apply' x (g.1.1ᵀ *ᵥ v) s) k).const_mul (g.1.1 i k)
    refine hs.congr_deriv ?_
    change (g.1.1 *ᵥ e8Bracket x (e8ExpCLM x s (g.1.1ᵀ *ᵥ v))) i = e8Bracket (g.1.1 *ᵥ x) (W s) i
    rw [← g.2]
  have hode := e8ExpCLM_eq_of_ode (g.1.1 *ᵥ x) W hW t
  rw [hW0] at hode; exact hode.symm

lemma e8OfCartan_add (a b : Fin 8 → ℝ) : e8OfCartan (a + b) = e8OfCartan a + e8OfCartan b := by
  apply e8Vec_ext
  · change e8CartanPart (e8OfCartan (a + b)) = e8CartanPart (e8OfCartan a) + e8CartanPart (e8OfCartan b)
    simp [e8OfCartan]
  · change e8UPart (e8OfCartan (a + b)) = e8UPart (e8OfCartan a) + e8UPart (e8OfCartan b)
    simp [e8OfCartan]
  · change e8VPart (e8OfCartan (a + b)) = e8VPart (e8OfCartan a) + e8VPart (e8OfCartan b)
    simp [e8OfCartan]

lemma e8OfCartan_smul (c : ℝ) (a : Fin 8 → ℝ) : e8OfCartan (c • a) = c • e8OfCartan a := by
  apply e8Vec_ext
  · change e8CartanPart (e8OfCartan (c • a)) = c • e8CartanPart (e8OfCartan a)
    simp [e8OfCartan]
  · change e8UPart (e8OfCartan (c • a)) = c • e8UPart (e8OfCartan a)
    simp [e8OfCartan]
  · change e8VPart (e8OfCartan (c • a)) = c • e8VPart (e8OfCartan a)
    simp [e8OfCartan]

lemma e8OfCartan_sub (a b : Fin 8 → ℝ) : e8OfCartan (a - b) = e8OfCartan a - e8OfCartan b := by
  rw [sub_eq_add_neg, e8OfCartan_add, show -b = (-1 : ℝ) • b by simp, e8OfCartan_smul]; simp [sub_eq_add_neg]

private lemma e8Root_dot_self (r : E8PosRoot) : dotProduct (halfVec ℝ r.1.1) (halfVec ℝ r.1.1) = 2 := by
  have h := dot_halfVec_eq_int ℝ r.1.2.1 r.1.2.1
  rw [r.1.2.1.1] at h; simpa [dotProduct] using h

private lemma e8ExpCLM_basisU_cartan_orth (r : E8PosRoot) (φ : Fin 8 → ℝ)
    (horth : dotProduct (halfVec ℝ r.1.1) φ = 0) (t : ℝ) :
    e8ExpCLM (e8BasisU r) t (e8OfCartan φ) = e8OfCartan φ := by
  have h0 : e8Bracket (e8BasisU r) (e8OfCartan φ) = 0 := by
    rw [e8Bracket_skew, e8Bracket_cartan_U, horth, zero_smul, neg_zero]
  exact e8ExpCLM_eq_of_ode (e8BasisU r) (fun _ => e8OfCartan φ) (fun s => by rw [h0]; exact hasDerivAt_const s _) t

private lemma e8ExpCLM_basisU_cartan_root (r : E8PosRoot) (t : ℝ) :
    e8ExpCLM (e8BasisU r) t (e8OfCartan (halfVec ℝ r.1.1)) =
      Real.cos (Real.sqrt 2 * t) • e8OfCartan (halfVec ℝ r.1.1) -
      (Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) • e8BasisV r := by
  let α : Fin 8 → ℝ := halfVec ℝ r.1.1
  let Hα : Vec248R := e8OfCartan α
  let Vr : Vec248R := e8BasisV r
  let W : ℝ → Vec248R := fun s => Real.cos (Real.sqrt 2 * s) • Hα - (Real.sqrt 2 * Real.sin (Real.sqrt 2 * s)) • Vr
  have hbrH : e8Bracket (e8BasisU r) Hα = (-2 : ℝ) • Vr := by
    rw [e8Bracket_skew, e8Bracket_cartan_U, e8Root_dot_self r, neg_smul]
  have hbrV : e8Bracket (e8BasisU r) Vr = Hα := e8Bracket_U_V r
  have hW0 : W 0 = Hα := by simp [W]
  have hW (s : ℝ) : HasDerivAt W (e8Bracket (e8BasisU r) (W s)) s := by
    have hbrW : e8Bracket (e8BasisU r) (W s) =
        (-(Real.sqrt 2 * Real.sin (Real.sqrt 2 * s))) • Hα - (2 * Real.cos (Real.sqrt 2 * s)) • Vr := by
      simp only [W, sub_eq_add_neg, e8Bracket_add_right, e8Bracket_smul_right,
        show ∀ a b : Vec248R, e8Bracket a (-b) = -e8Bracket a b from fun a b => by simpa using e8Bracket_smul_right (-1) a b,
        hbrH, hbrV, smul_smul]; ext idx; simp; ring
    rw [hbrW]
    refine hasDerivAt_pi.mpr fun idx => ?_
    have h1 : HasDerivAt (fun u => Real.cos (Real.sqrt 2 * u) * Hα idx)
        (-(Real.sqrt 2 * Real.sin (Real.sqrt 2 * s)) * Hα idx) s :=
      (((Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s ((hasDerivAt_id s).const_mul (Real.sqrt 2))).mul_const (Hα idx)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u => (Real.sqrt 2 * Real.sin (Real.sqrt 2 * u)) * Vr idx)
        ((2 * Real.cos (Real.sqrt 2 * s)) * Vr idx) s := by
      have hd := ((((Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s ((hasDerivAt_id s).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)).mul_const (Vr idx))
      refine hd.congr_deriv ?_
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination Real.cos (Real.sqrt 2 * s) * Vr idx * hsq
    exact h1.sub h2
  have hode := e8ExpCLM_eq_of_ode (e8BasisU r) W hW t
  rwa [hW0] at hode

/-- Euclidean reflection across the hyperplane orthogonal to a positive `E₈` root `r`. -/
def e8RootReflect (r : E8PosRoot) (φ : Fin 8 → ℝ) : Fin 8 → ℝ :=
  φ - (dotProduct (halfVec ℝ r.1.1) φ) • halfVec ℝ r.1.1

/-- Concrete root-`SU(2)` Weyl reflection element `exp((π / √2) · ad U_r) ∈ CompactE8`. -/
def e8RootRefl (r : E8PosRoot) : CompactE8 :=
  e8Exp (e8BasisU r) (Real.pi / Real.sqrt 2)

theorem e8RootRefl_mulVec_cartan (r : E8PosRoot) (φ : Fin 8 → ℝ) :
    (e8RootRefl r).1.1 *ᵥ e8OfCartan φ = e8OfCartan (e8RootReflect r φ) := by
  change e8ExpMat (e8BasisU r) (Real.pi / Real.sqrt 2) *ᵥ e8OfCartan φ = _
  rw [e8ExpMat_mulVec]
  let α : Fin 8 → ℝ := halfVec ℝ r.1.1
  let c : ℝ := dotProduct α φ / 2
  let φ_perp : Fin 8 → ℝ := φ - c • α
  have horth : dotProduct α φ_perp = 0 := by
    simp only [φ_perp, dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
    rw [show dotProduct α α = 2 from e8Root_dot_self r]; ring
  have hdecomp : φ = φ_perp + c • α := by simp [φ_perp]
  have hsqrt : Real.sqrt 2 * (Real.pi / Real.sqrt 2) = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hroot : e8ExpCLM (e8BasisU r) (Real.pi / Real.sqrt 2) (e8OfCartan α) = -e8OfCartan α := by
    rw [show e8OfCartan α = e8OfCartan (halfVec ℝ r.1.1) from rfl,
      e8ExpCLM_basisU_cartan_root r, hsqrt, Real.cos_pi, Real.sin_pi]; simp
  conv_lhs => rw [hdecomp]
  rw [e8OfCartan_add, e8OfCartan_smul, map_add, map_smul,
    e8ExpCLM_basisU_cartan_orth r φ_perp horth, hroot, smul_neg, ← sub_eq_add_neg,
    ← e8OfCartan_smul, ← e8OfCartan_sub]
  congr 1; ext i; simp only [φ_perp, e8RootReflect, c, α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Exact Root-`SU(2)` Weyl Conjugation for All `120` Positive Roots:**
`e8RootRefl r * e8TorusRaw φ * (e8RootRefl r)⁻¹ = e8TorusRaw (e8RootReflect r φ)`. -/
theorem e8RootRefl_conj_e8TorusRaw (r : E8PosRoot) (φ : Fin 8 → ℝ) :
    e8RootRefl r * e8TorusRaw φ * (e8RootRefl r)⁻¹ = e8TorusRaw (e8RootReflect r φ) := by
  rw [e8TorusRaw_eq_e8Exp, e8TorusRaw_eq_e8Exp, e8Exp_conj, e8RootRefl_mulVec_cartan]

/-! ### 2. Concrete Realization of All `696,729,600` Elements of `W(E₈)` Inside `N_{CompactE8}(T⁸)` -/

/-- **Generation of `W(E₈)` by its Eight Simple Reflections:** every one of the `696,729,600`
elements of `CompactE8.E8Weyl` lies in `Subgroup.closure (Set.range CompactE8.e8Refl)`. -/
theorem e8Weyl_generated_by_simple_refls :
    Subgroup.closure (Set.range CompactE8.e8Refl) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun M _ => ?_
  let G : Subgroup CompactE8.E8Weyl := Subgroup.closure (Set.range CompactE8.e8Refl)
  have hfin : (G : Set CompactE8.E8Weyl).Finite := Set.toFinite _
  let S : Finset CompactE8.E8Weyl := hfin.toFinset
  have hmemS (x : CompactE8.E8Weyl) : x ∈ S ↔ x ∈ G := Set.Finite.mem_toFinset hfin
  have h1S : (1 : CompactE8.E8Weyl) ∈ S := (hmemS 1).mpr G.one_mem
  obtain ⟨g, hgS, hgmax⟩ := S.exists_max_image
    (fun x => ((x * M) • CompactE8.e8Rho) ⬝ᵥ (CompactE8.e8Gram *ᵥ CompactE8.e8Rho)) ⟨1, h1S⟩
  have hgG : g ∈ G := (hmemS g).mp hgS
  let N : CompactE8.E8Weyl := g * M
  let v : Fin 8 → ℤ := N • CompactE8.e8Rho
  have hrho_one (k : Fin 8) : CompactE8.e8Rho k = 1 := by fin_cases k <;> rfl
  have hsr (k : Fin 8) : CompactE8.e8SimpleRoot k ⬝ᵥ (CompactE8.e8Gram *ᵥ CompactE8.e8Rho) = 1 := by
    have hm := congrFun (congrArg (· *ᵥ CompactE8.e8Rho) CompactE8.e8Cartan_mul_e8Gram) k
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hrho_one k] at hm
    simpa [CompactE8.e8SimpleRoot, Matrix.mulVec, dotProduct] using hm
  have hrho_pos (i : Fin 8) : 0 < CompactE8.e8SimpleCoroots i ⬝ᵥ CompactE8.e8Rho := by
    simp [CompactE8.e8SimpleCoroots, hrho_one i]
  have hv_pos (k : Fin 8) : 0 < CompactE8.e8SimpleCoroots k ⬝ᵥ v := by
    have hmem : CompactE8.e8Refl k * g ∈ S :=
      (hmemS _).mpr (G.mul_mem (Subgroup.subset_closure ⟨k, rfl⟩) hgG)
    have hstep : ((CompactE8.e8Refl k * g) * M) • CompactE8.e8Rho = v - v k • CompactE8.e8SimpleRoot k := by
      rw [mul_assoc, mul_smul, CompactE8.e8Refl_mulVec]
    have hle := hgmax (CompactE8.e8Refl k * g) hmem
    rw [hstep, sub_dotProduct, smul_dotProduct, smul_eq_mul, hsr k, mul_one] at hle
    have hnn : 0 ≤ v k := by linarith
    have hne : v k ≠ 0 := fun h0 => by
      have hfix : (N⁻¹ * CompactE8.e8Refl k * N).val *ᵥ CompactE8.e8Rho = CompactE8.e8Rho := by
        change (N⁻¹ * CompactE8.e8Refl k * N) • CompactE8.e8Rho = CompactE8.e8Rho
        rw [mul_smul, mul_smul, show N • CompactE8.e8Rho = v from rfl, CompactE8.e8Refl_mulVec, h0, zero_smul, sub_zero, inv_smul_smul]
      have h1 := (CompactE8.e8_chamber_disjoint CompactE8.e8Rho CompactE8.e8Rho hrho_pos hrho_pos (N⁻¹ * CompactE8.e8Refl k * N) hfix).2
      have hrefl1 : CompactE8.e8Refl k = 1 := by
        have := congrArg (fun x => N * x * N⁻¹) h1; simpa [mul_assoc] using this
      have hdet := congrArg (fun x : CompactE8.E8Weyl => x.val.det) hrefl1
      rw [CompactE8.e8Refl_det k] at hdet; change (-1 : ℤ) = (1 : Matrix (Fin 8) (Fin 8) ℤ).det at hdet
      simp at hdet
    simpa [CompactE8.e8SimpleCoroots] using lt_of_le_of_ne hnn (Ne.symm hne)
  have hN1 : N = 1 := (CompactE8.e8_chamber_disjoint CompactE8.e8Rho v hrho_pos hv_pos N rfl).2
  have hM : M = g⁻¹ := eq_inv_of_mul_eq_one_right hN1
  rw [hM]; exact G.inv_mem hgG

/-- Left contragredient action of `W(E₈)` on rank-8 maximal-torus angles `θ : Fin 8 → ℝ`. -/
def e8WeylAngleAct (w : CompactE8.E8Weyl) (θ : Fin 8 → ℝ) : Fin 8 → ℝ :=
  (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) *ᵥ θ

lemma e8WeylAngleAct_one (θ : Fin 8 → ℝ) : e8WeylAngleAct 1 θ = θ := by
  rw [e8WeylAngleAct, inv_one]
  have h1 : (1 : CompactE8.E8Weyl).valᵀ.map (Int.cast : ℤ → ℝ) = 1 := by
    change (1 : Matrix (Fin 8) (Fin 8) ℤ)ᵀ.map (Int.cast : ℤ → ℝ) = 1
    rw [Matrix.transpose_one]; ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [h1, Matrix.one_mulVec]

lemma e8WeylAngleAct_mul (w₁ w₂ : CompactE8.E8Weyl) (θ : Fin 8 → ℝ) :
    e8WeylAngleAct (w₁ * w₂) θ = e8WeylAngleAct w₁ (e8WeylAngleAct w₂ θ) := by
  have hm : ((w₁ * w₂)⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) =
      (w₁⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * (w₂⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) := by
    rw [mul_inv_rev]; change (w₂⁻¹.val * w₁⁻¹.val)ᵀ.map (Int.cast : ℤ → ℝ) = _
    rw [Matrix.transpose_mul]; ext i j; simp [Matrix.mul_apply]
  simp only [e8WeylAngleAct, hm, Matrix.mulVec_mulVec]

lemma e8WeylAngleAct_smul (w : CompactE8.E8Weyl) (t : ℝ) (θ : Fin 8 → ℝ) :
    e8WeylAngleAct w (t • θ) = t • e8WeylAngleAct w θ :=
  Matrix.mulVec_smul _ t θ

/-- The eight Bourbaki simple roots realized as concrete positive roots in `E8PosRoot`. -/
def e8SimplePosRoot (k : Fin 8) : E8PosRoot :=
  ⟨⟨e8SimpleVec k, e8SimpleVec_isE8Vec k, trivial⟩, fun m => by
    have h : e8CoordsZ (e8SimpleVec k) = Pi.single k 1 := e8CoordsZ_unique (e8SimpleVec_isE8Vec k)
      (by rw [Finset.sum_eq_single k (fun _ _ hj => by simp [hj]) (by simp)]; simp)
    rw [h]; simp [Pi.single_apply]; split_ifs <;> omega⟩

private lemma e8Refl_inv (k : Fin 8) : (CompactE8.e8Refl k)⁻¹ = CompactE8.e8Refl k :=
  inv_eq_of_mul_eq_one_right <| CompactE8.E8Weyl.ext <| by fin_cases k <;> decide

private lemma e8RootReflect_simplePosRoot_angle (k : Fin 8) (θ : Fin 8 → ℝ) :
    e8RootReflect (e8SimplePosRoot k) (e8AngleFromCartan θ) =
      e8AngleFromCartan (e8WeylAngleAct (CompactE8.e8Refl k) θ) := by
  have hdot (j m : Fin 8) :
      dotProduct (halfVec ℝ (e8SimpleVec j)) (halfVec ℝ (e8SimpleVec m)) = (CompactE8.e8Cartan j m : ℝ) := by
    have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec j) (e8SimpleVec_isE8Vec m)
    have h4 : dotZ (e8SimpleVec j) (e8SimpleVec m) / 4 = CompactE8.e8Cartan j m := by fin_cases j <;> fin_cases m <;> decide
    simpa [dotProduct, h4] using h
  have hdk : dotProduct (halfVec ℝ (e8SimpleVec k)) (e8AngleFromCartan θ) =
      ∑ m : Fin 8, (CompactE8.e8Cartan k m : ℝ) * θ m := by
    simp only [e8AngleFromCartan, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hdot k m, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hact (j : Fin 8) : e8WeylAngleAct (CompactE8.e8Refl k) θ j =
      θ j - if j = k then ∑ m : Fin 8, (CompactE8.e8Cartan k m : ℝ) * θ m else 0 := by
    rw [e8WeylAngleAct, e8Refl_inv]
    change ∑ m : Fin 8, (CompactE8.e8ReflMat k m j : ℝ) * θ m = _
    simp only [CompactE8.e8ReflMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp
  funext i
  simp only [e8RootReflect, e8SimplePosRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdk,
    e8AngleFromCartan, hact, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem e8RootRefl_simple_conj_e8Torus (k : Fin 8) (θ : Fin 8 → ℝ) :
    e8RootRefl (e8SimplePosRoot k) * e8Torus θ * (e8RootRefl (e8SimplePosRoot k))⁻¹ =
      e8Torus (e8WeylAngleAct (CompactE8.e8Refl k) θ) := by
  simp only [e8Torus, ← e8RootReflect_simplePosRoot_angle]; exact e8RootRefl_conj_e8TorusRaw _ _

/-- **Concrete Realization of All `696,729,600` Elements of `W(E₈)` Inside `N_{CompactE8}(T⁸)`:**
every `w : CompactE8.E8Weyl` is realized by conjugation by an explicit element `g ∈ CompactE8`. -/
theorem compactE8_realizes_all_weyl (w : CompactE8.E8Weyl) :
    ∃ g : CompactE8, ∀ θ : Fin 8 → ℝ, g * e8Torus θ * g⁻¹ = e8Torus (e8WeylAngleAct w θ) := by
  let H : Subgroup CompactE8.E8Weyl :=
    { carrier := { u | ∃ g : CompactE8, ∀ θ : Fin 8 → ℝ, g * e8Torus θ * g⁻¹ = e8Torus (e8WeylAngleAct u θ) }
      one_mem' := ⟨1, fun θ => by simp [e8WeylAngleAct_one]⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ * g₂, fun θ => ?_⟩
        rw [mul_inv_rev, show g₁ * g₂ * e8Torus θ * (g₂⁻¹ * g₁⁻¹) = g₁ * (g₂ * e8Torus θ * g₂⁻¹) * g₁⁻¹ by group,
          hg₂, hg₁, e8WeylAngleAct_mul]
      inv_mem' := by
        rintro u ⟨g, hg⟩
        refine ⟨g⁻¹, fun θ => ?_⟩
        have h := hg (e8WeylAngleAct u⁻¹ θ)
        rw [← e8WeylAngleAct_mul, mul_inv_cancel, e8WeylAngleAct_one] at h
        rw [inv_inv, ← h]; group }
  have hgen : Set.range CompactE8.e8Refl ⊆ (H : Set CompactE8.E8Weyl) := by
    rintro _ ⟨k, rfl⟩; exact ⟨e8RootRefl (e8SimplePosRoot k), e8RootRefl_simple_conj_e8Torus k⟩
  have htop : H = ⊤ := eq_top_iff.mpr <| by
    rw [← e8Weyl_generated_by_simple_refls]; exact (Subgroup.closure_le H).mpr hgen
  exact (htop ▸ Subgroup.mem_top w : w ∈ H)

/-- **Faithfulness of the Realized `W(E₈)` Action on `T⁸ ⊂ CompactE8`:**
all `696,729,600` Weyl elements induce pairwise distinct conjugation automorphisms of `e8Torus`. -/
theorem e8Weyl_action_faithful_on_e8Torus {w₁ w₂ : CompactE8.E8Weyl}
    (h : ∀ θ : Fin 8 → ℝ, e8Torus (e8WeylAngleAct w₁ θ) = e8Torus (e8WeylAngleAct w₂ θ)) :
    w₁ = w₂ := by
  have hsmul_ang (t : ℝ) (η : Fin 8 → ℝ) : e8AngleFromCartan (t • η) = t • e8AngleFromCartan η :=
    funext fun i => by simp only [e8AngleFromCartan, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp_scale (x : Vec248R) (t : ℝ) : e8Exp (t • x) 1 = e8Exp x t := by
    have had : adCLM (t • x) = t • adCLM x := ContinuousLinearMap.ext fun y => by
      change e8Bracket (t • x) y = t • e8Bracket x y; exact e8Bracket_smul_left t x y
    apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
    change e8ExpMat (t • x) 1 *ᵥ Pi.single j 1 = e8ExpMat x t *ᵥ Pi.single j 1
    rw [e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpCLM, e8ExpCLM, one_smul, had]
  have hang (θ : Fin 8 → ℝ) : e8WeylAngleAct w₁ θ = e8WeylAngleAct w₂ θ := by
    let φ₁ := e8AngleFromCartan (e8WeylAngleAct w₁ θ)
    let φ₂ := e8AngleFromCartan (e8WeylAngleAct w₂ θ)
    have hpath (t : ℝ) : e8Exp (e8OfCartan φ₁) t = e8Exp (e8OfCartan φ₂) t := by
      have ht := h (t • θ)
      simp only [e8Torus, e8WeylAngleAct_smul, hsmul_ang, e8TorusRaw_eq_e8Exp, e8OfCartan_smul, hexp_scale] at ht
      exact ht
    have hbr (u : Vec248R) : e8Bracket (e8OfCartan φ₁) u = e8Bracket (e8OfCartan φ₂) u := by
      have h1 := hasDerivAt_e8ExpCLM_apply' (e8OfCartan φ₁) u 0
      have h2 := hasDerivAt_e8ExpCLM_apply' (e8OfCartan φ₂) u 0
      rw [e8ExpCLM_zero] at h1 h2
      have heq : (fun t => e8ExpCLM (e8OfCartan φ₁) t u) = fun t => e8ExpCLM (e8OfCartan φ₂) t u := funext fun t => by
        have ht := congrArg (fun g : CompactE8 => g.1.1 *ᵥ u) (hpath t)
        change e8ExpMat (e8OfCartan φ₁) t *ᵥ u = e8ExpMat (e8OfCartan φ₂) t *ᵥ u at ht
        rwa [e8ExpMat_mulVec, e8ExpMat_mulVec] at ht
      rw [heq] at h1; exact h1.unique h2
    have hcart : e8OfCartan φ₁ = e8OfCartan φ₂ := sub_eq_zero.mp <| e8Bracket_centerless _ fun u => by
      rw [sub_eq_add_neg, e8Bracket_add_left,
        show e8Bracket (-e8OfCartan φ₂) u = -e8Bracket (e8OfCartan φ₂) u by simpa using e8Bracket_smul_left (-1) _ u,
        hbr u, add_neg_cancel]
    have hφ : φ₁ = φ₂ := by simpa [e8OfCartan] using congrArg e8CartanPart hcart
    have := congrArg e8CartanFromAngle hφ
    rwa [e8CartanFromAngle_left_inv, e8CartanFromAngle_left_inv] at this
  have hinv : w₁⁻¹ = w₂⁻¹ := CompactE8.E8Weyl.ext <| by
    ext i j
    have hj := congrFun (hang (Pi.single i 1)) j
    simp only [e8WeylAngleAct, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Matrix.transpose_apply] at hj
    exact Int.cast_injective hj
  exact inv_injective hinv

/-- **Class-Function Weyl Invariance:** every conjugation-invariant function on `CompactE8` is
invariant under all `696,729,600` Weyl transformations of `e8Torus`. -/
theorem e8_classFn_weyl_invariant (f : CompactE8 → ℂ)
    (hconj : ∀ g h : CompactE8, f (g * h * g⁻¹) = f h)
    (w : CompactE8.E8Weyl) (θ : Fin 8 → ℝ) :
    f (e8Torus (e8WeylAngleAct w θ)) = f (e8Torus θ) := by
  obtain ⟨g, hg⟩ := compactE8_realizes_all_weyl w
  rw [← hg θ, hconj]

/-- **Realized Weyl Invariance of `CompactE8.e8Char248`** under all `696,729,600` elements of `W(E₈)`. -/
theorem e8_char248_realized_weyl_invariant (w : CompactE8.E8Weyl) (θ : Fin 8 → ℝ) :
    CompactE8.e8Char248 (e8WeylAngleAct w θ) = CompactE8.e8Char248 θ := by
  rw [← e8Torus_trace_eq_e8Char248, ← e8Torus_trace_eq_e8Char248]
  refine e8_classFn_weyl_invariant (fun g => (g.1.1.trace : ℂ)) (fun g h => ?_) w θ
  congr 1; change (g.1.1 * h.1.1 * g.1.1ᵀ).trace = h.1.1.trace
  rw [Matrix.trace_mul_cycle, orth_t_mul g.1, Matrix.one_mul]

end
end EverythingIsALie.CompactLie.E8Group
