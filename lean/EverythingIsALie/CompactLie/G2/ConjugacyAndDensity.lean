/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.G2.OctonionGroup
import EverythingIsALie.CompactLie.Classical.SU3ConjugacyAndDensity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `G₂` Maximal-Torus Conjugacy, Concrete `W(G₂) ⊂ N_{G₂}(T²)`, Conjugacy Separation, and Character Density

Establishes the conjugacy and Stone–Weierstrass prerequisites for unconditional Mathlib Haar-measure
Weyl integration on compact exceptional `G₂ = Aut(Im 𝕆) ⊂ SO(7)`:
1. Joint continuity of `g2Torus` and maximal-torus conjugacy `g2_exists_conj_torus`.
2. Concrete 12-element dihedral Weyl group `W(G₂) ≅ D₆` inside `N_{G₂}(T²)` (`g2Inv` + `su3WeylPerm`),
   matching `CompactG2Characters.WeylG2` and implying Weyl invariance of every class function.
3. Continuous conjugation-invariant real characters `g2FundChar` (`χ₇`), `g2AdjChar` (`χ₁₄`), and
   `g2Sym0Char` (`χ₂₇`), exact torus matches, and exact conjugacy separation by `(χ₇, χ₁₄)`.
4. Full-group continuous class characters `g2ClassChar a b` matching `g2Char a b` on `g2Torus`, and
   Stone–Weierstrass uniform approximation `g2_class_function_uniform_approx_by_chars`.
-/

namespace EverythingIsALie.CompactLie.G2Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
noncomputable section

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add_inv_eq_cos (θ : ℝ) : eI 1 θ + eI (-1) θ = 2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; unfold eI; simp; ring
lemma g2_mul_t (g : CompactG2) : g.1.1 * g.1.1ᵀ = 1 := by have h := g.1.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
lemma g2_t_mul (g : CompactG2) : g.1.1ᵀ * g.1.1 = 1 := by have h := g.1.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
lemma g2_inv_val (g : CompactG2) : (g⁻¹).1.1 = g.1.1ᵀ := by change star g.1.1 = g.1.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma g2Alt_eq (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    g2Alt m₁ m₂ θ₁ θ₂ = ∑ w : WeylG2, (weylG2Sign w : ℂ) * eI (weylG2Act1 w m₁ m₂) θ₁ * eI (weylG2Act2 w m₁ m₂) θ₂ := rfl
private lemma weylG2Act_eval (w : WeylG2) (m₁ m₂ : ℤ) :
    weylG2Act1 w m₁ m₂ = (if w.2 then -1 else 1) * (![m₁, m₂, 0] (w.1 0) - ![m₁, m₂, 0] (w.1 2)) ∧
    weylG2Act2 w m₁ m₂ = (if w.2 then -1 else 1) * (![m₁, m₂, 0] (w.1 1) - ![m₁, m₂, 0] (w.1 2)) := ⟨rfl, rfl⟩

/-! ### 1. Continuity of `g2Torus` and Maximal-Torus Conjugacy for Compact `G₂` -/

lemma continuous_compactG2_val : Continuous (fun g : CompactG2 => g.1.1) :=
  (continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 7) ℝ => g.1).comp continuous_subtype_val

/-- The maximal torus parametrization `(θ₁, θ₂) ↦ g2Torus θ₁ θ₂` is jointly continuous. -/
theorem continuous_g2Torus : Continuous (fun p : ℝ × ℝ => g2Torus p.1 p.2) := by
  have hd (i : Fin 3) : Continuous (fun p : ℝ × ℝ => su3TorusDiag p.1 p.2 i) := by fin_cases i <;> (dsimp [su3TorusDiag]; fun_prop)
  have hU : Continuous (fun p : ℝ × ℝ => (su3Torus p.1 p.2).1) := continuous_pi fun i => continuous_pi fun j =>
    if hij : i = j then by subst hij; simpa [su3Torus, Matrix.diagonal] using hd i else by simpa [su3Torus, Matrix.diagonal, hij] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))
  have hmat : Continuous (fun U : Mat3C => su3ToG2Mat U) := continuous_pi fun i => continuous_pi fun j => by
    have hmul (k : Fin 3) : Continuous (fun U : Mat3C => (U *ᵥ (toRC3 (basis7 j)).2) k) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun l _ => ((continuous_apply l).comp ((continuous_apply k).comp (continuous_id : Continuous fun U : Mat3C => U))).mul continuous_const
    fin_cases i <;> first | exact continuous_const | exact Complex.continuous_re.comp (hmul _) | exact Complex.continuous_im.comp (hmul _)
  exact continuous_induced_rng.mpr (continuous_induced_rng.mpr (hmat.comp hU))

/-- Every element `g : CompactG2` fixes a unit vector `v ∈ S⁶` (since `g ∈ SO(7)` has odd dimension 7). -/
theorem compactG2_exists_unit_fixed_vec (g : CompactG2) : ∃ v : Vec7R, dotProduct v v = 1 ∧ g.1.1 *ᵥ v = v := by
  have hdet0 : (g.1.1 - 1).det = 0 := by
    have h1 : (g.1.1 - 1).det = -(g.1.1 - 1).det := by
      calc (g.1.1 - 1).det = (g.1.1 - 1)ᵀ.det := (Matrix.det_transpose _).symm
        _ = g.1.1.det * (g.1.1ᵀ - 1).det := by rw [Matrix.transpose_sub, Matrix.transpose_one, compactG2_det_eq_one g, one_mul]
        _ = (1 - g.1.1).det := by rw [← Matrix.det_mul, Matrix.mul_sub, g2_mul_t g, Matrix.mul_one]
        _ = (-1 : ℝ) ^ Fintype.card (Fin 7) * (g.1.1 - 1).det := by rw [show 1 - g.1.1 = -(g.1.1 - 1) by abel, Matrix.det_neg]
        _ = -(g.1.1 - 1).det := by norm_num
    linarith
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hgw : g.1.1 *ᵥ w = w := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hw0)
  have hpos : 0 < dotProduct w w := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 7, w i ≠ 0 := by by_contra! hall; exact hw_ne (funext hall)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i))
  let r : ℝ := Real.sqrt (dotProduct w w); have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  refine ⟨r⁻¹ • w, ?_, by rw [Matrix.mulVec_smul, hgw]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← Real.sq_sqrt hpos.le]; change r⁻¹ * (r⁻¹ * r ^ 2) = 1; field_simp [hr_pos.ne']

/-- **Maximal-Torus Conjugacy Theorem for Compact Exceptional `G₂`:**
every `g : CompactG2` is conjugate in `CompactG2` to a maximal torus element `g2Torus θ₁ θ₂`. -/
theorem g2_exists_conj_torus (g : CompactG2) : ∃ (h : CompactG2) (θ₁ θ₂ : ℝ), h * g * h⁻¹ = g2Torus θ₁ θ₂ := by
  obtain ⟨v, hv_unit, hgv⟩ := compactG2_exists_unit_fixed_vec g; obtain ⟨k, hke⟩ := compactG2_transitive_sphere6 v hv_unit
  have hfix : (k⁻¹ * g * k).1.1 *ᵥ e0 = e0 := by
    change ((k⁻¹).1.1 * g.1.1 * k.1.1) *ᵥ e0 = e0
    rw [g2_inv_val k, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hke, hgv, ← hke, Matrix.mulVec_mulVec, g2_t_mul k, Matrix.one_mulVec]
  obtain ⟨U, hU⟩ := (mem_range_su3ToG2_iff (k⁻¹ * g * k)).mpr hfix; obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  refine ⟨su3ToG2 V * k⁻¹, θ₁, θ₂, ?_⟩
  calc (su3ToG2 V * k⁻¹) * g * (su3ToG2 V * k⁻¹)⁻¹ = su3ToG2 V * (k⁻¹ * g * k) * (su3ToG2 V)⁻¹ := by group
    _ = su3ToG2 (V * U * V⁻¹) := by rw [← hU, ← map_inv, ← map_mul, ← map_mul]
    _ = g2Torus θ₁ θ₂ := by rw [hV]; rfl

theorem g2_exists_inv_conj_torus (g : CompactG2) : ∃ (h : CompactG2) (θ₁ θ₂ : ℝ), h⁻¹ * g * h = g2Torus θ₁ θ₂ := by
  obtain ⟨h, θ₁, θ₂, hh⟩ := g2_exists_conj_torus g; exact ⟨h⁻¹, θ₁, θ₂, by simpa using hh⟩

/-! ### 2. Concrete 12-Element Weyl Group `W(G₂) ≅ D₆` Inside `N_{G₂}(T²)` -/

/-- Matrix and concrete `CompactG2` realization of the octonionic conjugation involution `(a, z) ↦ (-a, star z)`. -/
def g2InvMat : Mat7R := Matrix.diagonal ![-1, 1, -1, 1, -1, 1, -1]
private lemma toRC3_g2InvMat_mulVec (u : Vec7R) : toRC3 (g2InvMat *ᵥ u) = (-u 0, star (toRC3 u).2) :=
  Prod.ext (by simp [toRC3, g2InvMat, Matrix.mulVec_diagonal]) (funext fun k => by fin_cases k <;> (apply Complex.ext <;> simp [toRC3, g2InvMat, Matrix.mulVec_diagonal]))

def g2Inv : CompactG2 :=
  ⟨⟨g2InvMat, by rw [Matrix.mem_orthogonalGroup_iff, g2InvMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
   fun u v => by
     rw [← ofRC3_toRC3 (g2InvMat *ᵥ octCross u v), ← ofRC3_toRC3 (octCross (g2InvMat *ᵥ u) (g2InvMat *ᵥ v))]; congr 1
     rw [toRC3_g2InvMat_mulVec, toRC3_octCross (g2InvMat *ᵥ u), toRC3_g2InvMat_mulVec, toRC3_g2InvMat_mulVec]
     have hfst : octCross u v 0 = (herm3 (toRC3 u).2 (toRC3 v).2).im := congrArg Prod.fst (toRC3_octCross u v)
     have hh : herm3 (star (toRC3 u).2) (star (toRC3 v).2) = star (herm3 (toRC3 u).2 (toRC3 v).2) := by simp only [herm3, Pi.star_apply, star_sum, star_mul', star_star]
     have hcr : crossC (star (toRC3 u).2) (star (toRC3 v).2) = star (crossC (toRC3 u).2 (toRC3 v).2) := funext fun k => by fin_cases k <;> simp [crossC, star_sub, star_mul']
     have hu0 : (g2InvMat *ᵥ u) 0 = -u 0 := congrArg Prod.fst (toRC3_g2InvMat_mulVec u); have hv0 : (g2InvMat *ᵥ v) 0 = -v 0 := congrArg Prod.fst (toRC3_g2InvMat_mulVec v)
     refine Prod.ext (by dsimp only; rw [hfst, hh, Complex.star_def, Complex.conj_im]) (funext fun k => ?_)
     have hs := congrFun (congrArg Prod.snd (toRC3_octCross u v)) k
     dsimp only at hs ⊢; simp only [Pi.star_apply]; rw [hs, hu0, hv0, hcr]; simp only [Pi.star_apply, star_star]
     simp only [Complex.star_def, map_add, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_neg]; ring⟩

theorem g2Inv_mul_self : g2Inv * g2Inv = 1 := Subtype.ext <| Subtype.ext <| by change g2InvMat * g2InvMat = 1; rw [g2InvMat, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem g2Inv_inv : g2Inv⁻¹ = g2Inv := inv_eq_of_mul_eq_one_left g2Inv_mul_self

/-- Conjugation by `g2Inv` inverts the maximal torus: `g2Inv * g2Torus θ₁ θ₂ * g2Inv⁻¹ = g2Torus (-θ₁) (-θ₂)`. -/
theorem g2Inv_conj_torus (θ₁ θ₂ : ℝ) : g2Inv * g2Torus θ₁ θ₂ * g2Inv⁻¹ = g2Torus (-θ₁) (-θ₂) := by
  rw [g2Inv_inv]; refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  change (g2InvMat * su3ToG2Mat (su3Torus θ₁ θ₂).1 * g2InvMat) *ᵥ basis7 j = su3ToG2Mat (su3Torus (-θ₁) (-θ₂)).1 *ᵥ basis7 j
  rw [← ofRC3_toRC3 ((g2InvMat * su3ToG2Mat _ * g2InvMat) *ᵥ _), ← ofRC3_toRC3 (su3ToG2Mat _ *ᵥ _)]; congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toRC3_g2InvMat_mulVec, toRC3_su3ToG2Mat_mulVec, toRC3_su3ToG2Mat_mulVec, toRC3_g2InvMat_mulVec]
  have hneg : (su3ToG2Mat (su3Torus θ₁ θ₂).1 *ᵥ (g2InvMat *ᵥ basis7 j)) 0 = -(basis7 j 0) :=
    (congrArg Prod.fst (toRC3_su3ToG2Mat_mulVec (su3Torus θ₁ θ₂).1 (g2InvMat *ᵥ basis7 j))).trans (congrArg Prod.fst (toRC3_g2InvMat_mulVec (basis7 j)))
  refine Prod.ext (by dsimp only; rw [hneg, neg_neg]) (funext fun k => ?_)
  dsimp only; simp only [su3Torus, Pi.star_apply, Matrix.mulVec_diagonal, star_mul', star_star]
  have hst : star (su3TorusDiag θ₁ θ₂ k) = su3TorusDiag (-θ₁) (-θ₂) k := by
    fin_cases k <;> (dsimp [su3TorusDiag]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]; try ring)
  rw [hst]

/-- Explicit `S₃ = W(SU(3))` permutation matrices in `CompactSU 3` (determinant `+1`). -/
def su3WeylPerm (σ : S3) : CompactSU 3 :=
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  ⟨s • Matrix.of (fun i j => if j = σ i then (1 : ℂ) else 0), by
    have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
    have hs_st : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; refine ⟨?_, ?_⟩
    · ext i k; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul', hs_st, Matrix.one_apply]
      have ht (j : Fin 3) : (s * if j = σ i then (1 : ℂ) else 0) * (s * star (if j = σ k then (1 : ℂ) else 0)) = if j = σ i then (if i = k then (1 : ℂ) else 0) else 0 := by
        split_ifs <;> simp_all
      simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hp : Matrix.of (fun i j : Fin 3 => if j = σ i then (1 : ℂ) else 0) = (1 : Mat3C).submatrix σ id := by ext i j; simp [Matrix.one_apply, eq_comm]
      rw [hp, Matrix.det_smul, Fintype.card_fin, Matrix.det_permute, Matrix.det_one, mul_one]; linear_combination (s ^ 2 + 1) * hs_sq⟩

private lemma su3WeylPerm_conj_diagonal (σ : S3) (x : Fin 3 → ℂ) :
    (su3WeylPerm σ).1 * Matrix.diagonal x * (su3WeylPerm σ)⁻¹.1 = Matrix.diagonal (x ∘ σ) := by
  change (su3WeylPerm σ).1 * Matrix.diagonal x * star (su3WeylPerm σ).1 = Matrix.diagonal (x ∘ σ); ext i k
  simp only [su3WeylPerm, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, star_mul', Function.comp_apply]
  set s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hs_st : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hin (j : Fin 3) : (∑ l : Fin 3, (s * if l = σ i then (1 : ℂ) else 0) * if l = j then x l else 0) = if j = σ i then s * x (σ i) else 0 := by
    have ht (l : Fin 3) : (s * if l = σ i then (1 : ℂ) else 0) * (if l = j then x l else 0) = if l = σ i then (if j = σ i then s * x (σ i) else 0) else 0 := by
      split_ifs <;> simp_all [Ne.symm]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hin]
  have hout (j : Fin 3) : (if j = σ i then s * x (σ i) else 0) * (star s * star (if j = σ k then (1 : ℂ) else 0)) = if j = σ i then (if i = k then x (σ i) else 0) else 0 := by
    rw [hs_st]; split_ifs <;> try simp_all
    linear_combination x (σ k) * hs_sq
  simp_rw [hout, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Concrete 12-element Weyl group realization `W(G₂) = S₃ × Bool → CompactG2` normalizing `T²`. -/
def g2Angle3 (θ₁ θ₂ : ℝ) : Fin 3 → ℝ := ![θ₁, θ₂, -(θ₁ + θ₂)]
def weylG2TorusAct1 (w : WeylG2) (θ₁ θ₂ : ℝ) : ℝ := (if w.2 then -1 else 1) * g2Angle3 θ₁ θ₂ (w.1 0)
def weylG2TorusAct2 (w : WeylG2) (θ₁ θ₂ : ℝ) : ℝ := (if w.2 then -1 else 1) * g2Angle3 θ₁ θ₂ (w.1 1)
def g2WeylConj (w : WeylG2) : CompactG2 := (if w.2 then g2Inv else 1) * su3ToG2 (su3WeylPerm w.1)

private lemma g2Angle3_sum_perm (σ : S3) (θ₁ θ₂ : ℝ) : g2Angle3 θ₁ θ₂ (σ 0) + g2Angle3 θ₁ θ₂ (σ 1) + g2Angle3 θ₁ θ₂ (σ 2) = 0 := by
  have hsum : ∑ i : Fin 3, g2Angle3 θ₁ θ₂ (σ i) = ∑ i : Fin 3, g2Angle3 θ₁ θ₂ i := Equiv.sum_comp σ _
  simp only [Fin.sum_univ_three] at hsum; rw [hsum]; simp [g2Angle3]

/-- Every element `w : WeylG2` is concretely realized in `N_{G₂}(T²) ⊂ CompactG2`. -/
theorem g2WeylConj_conj_torus (w : WeylG2) (θ₁ θ₂ : ℝ) :
    g2WeylConj w * g2Torus θ₁ θ₂ * (g2WeylConj w)⁻¹ = g2Torus (weylG2TorusAct1 w θ₁ θ₂) (weylG2TorusAct2 w θ₁ θ₂) := by
  have hsu : su3WeylPerm w.1 * su3Torus θ₁ θ₂ * (su3WeylPerm w.1)⁻¹ = su3Torus (g2Angle3 θ₁ θ₂ (w.1 0)) (g2Angle3 θ₁ θ₂ (w.1 1)) := by
    apply Subtype.ext; change (su3WeylPerm w.1).1 * Matrix.diagonal (su3TorusDiag θ₁ θ₂) * (su3WeylPerm w.1)⁻¹.1 = _
    rw [su3WeylPerm_conj_diagonal]; congr 1; funext i
    have hdiag (k : Fin 3) : su3TorusDiag θ₁ θ₂ k = Complex.exp ((g2Angle3 θ₁ θ₂ k : ℂ) * Complex.I) := by fin_cases k <;> (simp [su3TorusDiag, g2Angle3]; try (congr 1; ring))
    change su3TorusDiag θ₁ θ₂ (w.1 i) = _; rw [hdiag]
    fin_cases i
    · simp [su3TorusDiag]
    · simp [su3TorusDiag]
    · change Complex.exp ((g2Angle3 θ₁ θ₂ (w.1 2) : ℂ) * Complex.I) = _; simp only [su3TorusDiag]; congr 1
      rw [show g2Angle3 θ₁ θ₂ (w.1 2) = -(g2Angle3 θ₁ θ₂ (w.1 0) + g2Angle3 θ₁ θ₂ (w.1 1)) by linarith [g2Angle3_sum_perm w.1 θ₁ θ₂]]; push_cast; ring
  have hg2 : su3ToG2 (su3WeylPerm w.1) * g2Torus θ₁ θ₂ * (su3ToG2 (su3WeylPerm w.1))⁻¹ = g2Torus (g2Angle3 θ₁ θ₂ (w.1 0)) (g2Angle3 θ₁ θ₂ (w.1 1)) := by rw [g2Torus, ← map_inv, ← map_mul, ← map_mul, hsu]; rfl
  rcases w with ⟨σ, b⟩; cases b
  · simp [g2WeylConj, weylG2TorusAct1, weylG2TorusAct2, hg2]
  · simp only [g2WeylConj, weylG2TorusAct1, weylG2TorusAct2, ↓reduceIte, neg_one_mul]
    rw [show (g2Inv * su3ToG2 (su3WeylPerm σ)) * g2Torus θ₁ θ₂ * (g2Inv * su3ToG2 (su3WeylPerm σ))⁻¹ = g2Inv * (su3ToG2 (su3WeylPerm σ) * g2Torus θ₁ θ₂ * (su3ToG2 (su3WeylPerm σ))⁻¹) * g2Inv⁻¹ by group, hg2, g2Inv_conj_torus]

/-- The 12 concrete `W(G₂)` conjugators act on `g2Alt` by the exact Weyl sign `weylG2Sign w`. -/
theorem g2Alt_weylG2TorusAct (w : WeylG2) (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    g2Alt m₁ m₂ (weylG2TorusAct1 w θ₁ θ₂) (weylG2TorusAct2 w θ₁ θ₂) = (weylG2Sign w : ℂ) * g2Alt m₁ m₂ θ₁ θ₂ := by
  let e : WeylG2 ≃ WeylG2 := ⟨fun u => (u.1 * w.1⁻¹, xor w.2 u.2), fun u => (u.1 * w.1, xor w.2 u.2),
    fun ⟨_, b⟩ => Prod.ext (by simp) (by cases w.2 <;> cases b <;> rfl), fun ⟨_, b⟩ => Prod.ext (by simp) (by cases w.2 <;> cases b <;> rfl)⟩
  rw [g2Alt_eq, g2Alt_eq, Finset.mul_sum]; refine Fintype.sum_equiv e _ _ fun u => ?_
  have hs : (weylG2Sign u : ℂ) = (weylG2Sign w : ℂ) * (weylG2Sign (e u) : ℂ) := by
    have hsq : ((Equiv.Perm.sign w.1 : ℤ) : ℂ) * ((Equiv.Perm.sign w.1 : ℤ) : ℂ) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign w.1) with h | h <;> simp [h]
    have hinv : Equiv.Perm.sign w.1⁻¹ = Equiv.Perm.sign w.1 := by rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign w.1) with h | h <;> simp [h]
    simp only [weylG2Sign, e, Equiv.coe_fn_mk, map_mul, hinv, Units.val_mul, Int.cast_mul]; linear_combination -((Equiv.Perm.sign u.1 : ℤ) : ℂ) * hsq
  have hexp : (weylG2Act1 u m₁ m₂ : ℂ) * (weylG2TorusAct1 w θ₁ θ₂ : ℂ) + (weylG2Act2 u m₁ m₂ : ℂ) * (weylG2TorusAct2 w θ₁ θ₂ : ℂ) =
      (weylG2Act1 (e u) m₁ m₂ : ℂ) * (θ₁ : ℂ) + (weylG2Act2 (e u) m₁ m₂ : ℂ) * (θ₂ : ℂ) := by
    have hlin (v : Fin 3 → ℤ) (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) : ((v 0 - v 2 : ℤ) : ℂ) * (a 0 : ℂ) + ((v 1 - v 2 : ℤ) : ℂ) * (a 1 : ℂ) = ∑ i : Fin 3, (v i : ℂ) * (a i : ℂ) := by
      have haC : (a 0 : ℂ) + (a 1 : ℂ) + (a 2 : ℂ) = 0 := by exact_mod_cast ha
      simp only [Fin.sum_univ_three, Int.cast_sub]; linear_combination -(v 2 : ℂ) * haC
    have hsum_eq : ∑ i : Fin 3, (![m₁, m₂, 0] (u.1 i) : ℂ) * (g2Angle3 θ₁ θ₂ (w.1 i) : ℂ) = ∑ j : Fin 3, (![m₁, m₂, 0] (u.1 (w.1⁻¹ j)) : ℂ) * (g2Angle3 θ₁ θ₂ j : ℂ) := Fintype.sum_equiv w.1 _ _ fun i => by simp
    have hsw : ((if u.2 then (-1 : ℤ) else 1 : ℤ) : ℂ) * ((if w.2 then (-1 : ℝ) else 1 : ℝ) : ℂ) = ((if xor w.2 u.2 then (-1 : ℤ) else 1 : ℤ) : ℂ) := by cases u.2 <;> cases w.2 <;> norm_num
    have hL := hlin (fun i => ![m₁, m₂, 0] (u.1 i)) (fun i => g2Angle3 θ₁ θ₂ (w.1 i)) (g2Angle3_sum_perm w.1 θ₁ θ₂)
    have hR := hlin (fun i => ![m₁, m₂, 0] (u.1 (w.1⁻¹ i))) (g2Angle3 θ₁ θ₂) (by simp [g2Angle3])
    rw [(weylG2Act_eval u m₁ m₂).1, (weylG2Act_eval u m₁ m₂).2, (weylG2Act_eval (e u) m₁ m₂).1, (weylG2Act_eval (e u) m₁ m₂).2]
    simp only [weylG2TorusAct1, weylG2TorusAct2, e, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, Int.cast_mul, Complex.ofReal_mul]
    set su : ℂ := ((if u.2 then (-1 : ℤ) else 1 : ℤ) : ℂ); set sw : ℂ := ((if w.2 then (-1 : ℝ) else 1 : ℝ) : ℂ)
    set s1 : ℂ := ((![m₁, m₂, 0] (u.1 0) - ![m₁, m₂, 0] (u.1 2) : ℤ) : ℂ); set s2 : ℂ := ((![m₁, m₂, 0] (u.1 1) - ![m₁, m₂, 0] (u.1 2) : ℤ) : ℂ)
    rw [show su * s1 * (sw * (g2Angle3 θ₁ θ₂ (w.1 0) : ℂ)) + su * s2 * (sw * (g2Angle3 θ₁ θ₂ (w.1 1) : ℂ)) = (su * sw) * (s1 * (g2Angle3 θ₁ θ₂ (w.1 0) : ℂ) + s2 * (g2Angle3 θ₁ θ₂ (w.1 1) : ℂ)) by ring]
    rw [hsw, hL, hsum_eq, ← hR]; simp only [g2Angle3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [mul_assoc, mul_assoc, hs]; unfold eI
  rw [← Complex.exp_add, ← Complex.exp_add, show (weylG2Act1 u m₁ m₂ : ℂ) * (weylG2TorusAct1 w θ₁ θ₂ : ℂ) * Complex.I + (weylG2Act2 u m₁ m₂ : ℂ) * (weylG2TorusAct2 w θ₁ θ₂ : ℂ) * Complex.I =
      ((weylG2Act1 u m₁ m₂ : ℂ) * (weylG2TorusAct1 w θ₁ θ₂ : ℂ) + (weylG2Act2 u m₁ m₂ : ℂ) * (weylG2TorusAct2 w θ₁ θ₂ : ℂ)) * Complex.I by ring, hexp]; ring_nf

/-- **Weyl Invariance of Every Class Function on `CompactG2`** and distinctness of the 12 Weyl actions. -/
theorem g2_class_function_weyl_invariant {α : Type*} (f : CompactG2 → α)
    (hclass : ∀ g h : CompactG2, f (h * g * h⁻¹) = f g) (w : WeylG2) (θ₁ θ₂ : ℝ) :
    f (g2Torus (weylG2TorusAct1 w θ₁ θ₂) (weylG2TorusAct2 w θ₁ θ₂)) = f (g2Torus θ₁ θ₂) := by rw [← g2WeylConj_conj_torus w θ₁ θ₂, hclass]

theorem weylG2TorusAct_injective_at_generic : Function.Injective (fun w : WeylG2 => (weylG2TorusAct1 w 1 4, weylG2TorusAct2 w 1 4)) := by
  intro w₁ w₂ h
  have hZ : (fun w : WeylG2 => ((if w.2 then (-1 : ℤ) else 1) * ![1, 4, -5] (w.1 0), (if w.2 then (-1 : ℤ) else 1) * ![1, 4, -5] (w.1 1))).Injective := by decide
  have hc (w : WeylG2) (k : Fin 3) : (if w.2 then (-1 : ℝ) else 1) * g2Angle3 1 4 k = (((if w.2 then (-1 : ℤ) else 1) * ![1, 4, -5] k : ℤ) : ℝ) := by cases w.2 <;> fin_cases k <;> simp [g2Angle3] <;> norm_num
  exact hZ (Prod.ext (by exact_mod_cast (hc w₁ (w₁.1 0)).symm.trans ((congrArg Prod.fst h).trans (hc w₂ (w₂.1 0))))
    (by exact_mod_cast (hc w₁ (w₁.1 1)).symm.trans ((congrArg Prod.snd h).trans (hc w₂ (w₂.1 1)))))

/-! ### 3. Fundamental/Adjoint/`Sym²₀` Characters and Exact Conjugacy Separation in `CompactG2` -/

def g2FundChar (g : CompactG2) : ℂ := (g.1.1.trace : ℂ)
def g2AdjChar (g : CompactG2) : ℂ := (g2FundChar g ^ 2 - ((g.1.1 * g.1.1).trace : ℂ)) / 2 - g2FundChar g
def g2Sym0Char (g : CompactG2) : ℂ := (g2FundChar g ^ 2 + ((g.1.1 * g.1.1).trace : ℂ)) / 2 - 1

theorem continuous_g2FundChar : Continuous g2FundChar :=
  Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp continuous_compactG2_val)
theorem continuous_g2AdjChar : Continuous g2AdjChar :=
  (((continuous_g2FundChar.pow 2).sub (Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_compactG2_val.matrix_mul continuous_compactG2_val)))).div_const 2).sub continuous_g2FundChar
theorem g2FundChar_conj (h g : CompactG2) : g2FundChar (h * g * h⁻¹) = g2FundChar g := by
  unfold g2FundChar; congr 1; change (h.1.1 * g.1.1 * (h⁻¹).1.1).trace = g.1.1.trace; rw [g2_inv_val h, Matrix.trace_mul_cycle, g2_t_mul h, Matrix.one_mul]
theorem g2AdjChar_conj (h g : CompactG2) : g2AdjChar (h * g * h⁻¹) = g2AdjChar g := by
  have hsq : ((h * g * h⁻¹).1.1 * (h * g * h⁻¹).1.1).trace = (g.1.1 * g.1.1).trace := by
    change ((h.1.1 * g.1.1 * h.1.1ᵀ) * (h.1.1 * g.1.1 * h.1.1ᵀ)).trace = _
    calc ((h.1.1 * g.1.1 * h.1.1ᵀ) * (h.1.1 * g.1.1 * h.1.1ᵀ)).trace = (h.1.1 * g.1.1 * (h.1.1ᵀ * h.1.1) * g.1.1 * h.1.1ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (g.1.1 * g.1.1).trace := by rw [g2_t_mul h, Matrix.mul_one, show h.1.1 * g.1.1 * g.1.1 * h.1.1ᵀ = h.1.1 * (g.1.1 * g.1.1) * h.1.1ᵀ by simp only [Matrix.mul_assoc], Matrix.trace_mul_cycle, g2_t_mul h, Matrix.one_mul]
  unfold g2AdjChar; rw [g2FundChar_conj h g, hsq]
theorem g2FundChar_star (g : CompactG2) : star (g2FundChar g) = g2FundChar g := by simp [g2FundChar]
theorem g2AdjChar_star (g : CompactG2) : star (g2AdjChar g) = g2AdjChar g := by simp [g2AdjChar, g2FundChar_star]
theorem g2FundChar_torus (θ₁ θ₂ : ℝ) : g2FundChar (g2Torus θ₁ θ₂) = g2Char 1 0 θ₁ θ₂ := g2Torus_trace_eq_g2Char_10 θ₁ θ₂

theorem g2AdjChar_torus (θ₁ θ₂ : ℝ) : g2AdjChar (g2Torus θ₁ θ₂) = g2Char 0 1 θ₁ θ₂ := by
  have h1 : g2FundChar (g2Torus θ₁ θ₂) = 1 + 2 * (Real.cos θ₁ : ℂ) + 2 * (Real.cos θ₂ : ℂ) + 2 * (Real.cos (θ₁ + θ₂) : ℂ) := by rw [g2FundChar, g2Torus_trace]; push_cast; ring
  have hsq : (g2Torus θ₁ θ₂).1.1 * (g2Torus θ₁ θ₂).1.1 = (g2Torus (θ₁ + θ₁) (θ₂ + θ₂)).1.1 := congrArg (fun x : CompactG2 => x.1.1) (g2Torus_add θ₁ θ₂ θ₁ θ₂).symm
  have h2 : (((g2Torus θ₁ θ₂).1.1 * (g2Torus θ₁ θ₂).1.1).trace : ℂ) = 1 + 2 * (2 * (Real.cos θ₁ : ℂ) ^ 2 - 1) + 2 * (2 * (Real.cos θ₂ : ℂ) ^ 2 - 1) + 2 * (2 * (Real.cos (θ₁ + θ₂) : ℂ) ^ 2 - 1) := by
    rw [hsq, g2Torus_trace, show θ₁ + θ₁ = 2 * θ₁ by ring, show θ₂ + θ₂ = 2 * θ₂ by ring, show 2 * θ₁ + 2 * θ₂ = 2 * (θ₁ + θ₂) by ring, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul]; push_cast; ring
  have hlong : g2Char 0 1 θ₁ θ₂ = g2Char 1 0 θ₁ θ₂ + 1 + (2 * (Real.cos (θ₁ - θ₂) : ℂ) + 2 * (Real.cos (2 * θ₁ + θ₂) : ℂ) + 2 * (Real.cos (θ₁ + 2 * θ₂) : ℂ)) := by
    rw [g2Char_01_eq]; congr 1
    have hp (a b : ℤ) (α : ℝ) (h : (a : ℂ) * θ₁ + (b : ℂ) * θ₂ = α) : eI a θ₁ * eI b θ₂ + eI (-a) θ₁ * eI (-b) θ₂ = 2 * (Real.cos α : ℂ) := by
      rw [← eI_add_inv_eq_cos α]; unfold eI; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2
      · push_cast; linear_combination Complex.I * h
      · push_cast; linear_combination -Complex.I * h
    have hA := hp 1 (-1) (θ₁ - θ₂) (by push_cast; ring); simp only [neg_neg] at hA
    have hB := hp 2 1 (2 * θ₁ + θ₂) (by push_cast; ring); have hC := hp 1 2 (θ₁ + 2 * θ₂) (by push_cast; ring)
    change eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂ = _
    linear_combination hA + hB + hC
  have htrig : 2 * Real.cos (θ₁ - θ₂) + 2 * Real.cos (2 * θ₁ + θ₂) + 2 * Real.cos (θ₁ + 2 * θ₂) =
      4 * (Real.cos θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.cos (θ₁ + θ₂) + Real.cos θ₂ * Real.cos (θ₁ + θ₂)) - 2 * (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) := by
    have hA : Real.cos (θ₁ - θ₂) + Real.cos (θ₁ + θ₂) = 2 * Real.cos θ₁ * Real.cos θ₂ := by rw [Real.cos_sub, Real.cos_add]; ring
    have hB : Real.cos (2 * θ₁ + θ₂) + Real.cos θ₂ = 2 * Real.cos θ₁ * Real.cos (θ₁ + θ₂) := by have ha := Real.cos_add θ₁ (θ₁ + θ₂); have hb := Real.cos_sub (θ₁ + θ₂) θ₁; rw [show θ₁ + (θ₁ + θ₂) = 2 * θ₁ + θ₂ by ring] at ha; rw [show θ₁ + θ₂ - θ₁ = θ₂ by ring] at hb; linarith
    have hC : Real.cos (θ₁ + 2 * θ₂) + Real.cos θ₁ = 2 * Real.cos θ₂ * Real.cos (θ₁ + θ₂) := by have ha := Real.cos_add θ₂ (θ₁ + θ₂); have hb := Real.cos_sub (θ₁ + θ₂) θ₂; rw [show θ₂ + (θ₁ + θ₂) = θ₁ + 2 * θ₂ by ring] at ha; rw [show θ₁ + θ₂ - θ₂ = θ₁ by ring] at hb; linarith
    linarith
  have htrigC : 2 * (Real.cos (θ₁ - θ₂) : ℂ) + 2 * (Real.cos (2 * θ₁ + θ₂) : ℂ) + 2 * (Real.cos (θ₁ + 2 * θ₂) : ℂ) =
      4 * ((Real.cos θ₁ : ℂ) * (Real.cos θ₂ : ℂ) + (Real.cos θ₁ : ℂ) * (Real.cos (θ₁ + θ₂) : ℂ) + (Real.cos θ₂ : ℂ) * (Real.cos (θ₁ + θ₂) : ℂ)) - 2 * ((Real.cos θ₁ : ℂ) + (Real.cos θ₂ : ℂ) + (Real.cos (θ₁ + θ₂) : ℂ)) := by exact_mod_cast htrig
  rw [g2AdjChar, h1, h2, hlong, (g2Char_10_eq θ₁ θ₂).2, htrigC]; push_cast; ring

theorem g2Sym0Char_torus (θ₁ θ₂ : ℝ) : g2Sym0Char (g2Torus θ₁ θ₂) = g2Char 2 0 θ₁ θ₂ := by
  have hd := (g2_tensor_char_decomps θ₁ θ₂).1; rw [← g2FundChar_torus, ← g2AdjChar_torus, show g2Char 0 0 θ₁ θ₂ = 1 by simp [g2Char, su3_char_triv]] at hd
  unfold g2Sym0Char g2AdjChar at *; linear_combination hd

private lemma quad_roots_eq_R {a b c d : ℝ} (h1 : a + b = c + d) (h2 : a * b = c * d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases mul_eq_zero.mp (by linear_combination a * h1 - h2 : (a - c) * (a - d) = 0) with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linarith [sub_eq_zero.mp h]⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linarith [sub_eq_zero.mp h]⟩

private lemma cubic_roots_perm_R {x y : Fin 3 → ℝ} (h1 : x 0 + x 1 + x 2 = y 0 + y 1 + y 2)
    (h2 : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = y 0 * y 1 + y 1 * y 2 + y 2 * y 0) (h3 : x 0 * x 1 * x 2 = y 0 * y 1 * y 2) : ∃ σ : S3, ∀ i, y i = x (σ i) := by
  have hcases : x 0 = y 0 ∨ x 0 = y 1 ∨ x 0 = y 2 := (mul_eq_zero.mp (by linear_combination x 0 ^ 2 * h1 - x 0 * h2 + h3 : (x 0 - y 0) * (x 0 - y 1) * (x 0 - y 2) = 0)).elim
    (fun h => (mul_eq_zero.mp h).elim (fun a => Or.inl (sub_eq_zero.mp a)) (fun a => Or.inr (Or.inl (sub_eq_zero.mp a)))) (fun a => Or.inr (Or.inr (sub_eq_zero.mp a)))
  rcases hcases with h0 | h0 | h0
  · rcases quad_roots_eq_R (a := x 1) (b := x 2) (c := y 1) (d := y 2) (by linarith) (by linear_combination h2 - x 0 * (h1 - h0) - h0 * (y 1 + y 2)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨1, fun i => by fin_cases i <;> simp [h0, a, b]⟩
    · exact ⟨Equiv.swap 1 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, a, b]⟩
  · rcases quad_roots_eq_R (a := x 1) (b := x 2) (c := y 0) (d := y 2) (by linarith) (by linear_combination h2 - x 0 * (h1 - h0) - h0 * (y 0 + y 2)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, a, b]⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, a, b]⟩
  · rcases quad_roots_eq_R (a := x 1) (b := x 2) (c := y 0) (d := y 1) (by linarith) (by linear_combination h2 - x 0 * (h1 - h0) - h0 * (y 0 + y 1)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, a, b]⟩
    · exact ⟨Equiv.swap 0 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, a, b]⟩

/-- **Exact Conjugacy Separation in `CompactG2`:**
two elements `g₁, g₂ ∈ CompactG2` are conjugate iff `χ₇` and `χ₁₄` agree on them. -/
theorem g2_conj_iff_fund_adj_eq (g₁ g₂ : CompactG2) :
    (∃ h : CompactG2, h * g₁ * h⁻¹ = g₂) ↔ g2FundChar g₁ = g2FundChar g₂ ∧ g2AdjChar g₁ = g2AdjChar g₂ := by
  refine ⟨fun ⟨h, hh⟩ => hh ▸ ⟨(g2FundChar_conj h g₁).symm, (g2AdjChar_conj h g₁).symm⟩, fun ⟨hf, ha⟩ => ?_⟩
  obtain ⟨h₁, θ₁, θ₂, hh₁⟩ := g2_exists_conj_torus g₁; obtain ⟨h₂, φ₁, φ₂, hh₂⟩ := g2_exists_conj_torus g₂
  have htf : g2FundChar (g2Torus θ₁ θ₂) = g2FundChar (g2Torus φ₁ φ₂) := by rw [← hh₁, ← hh₂, g2FundChar_conj, g2FundChar_conj, hf]
  have hta : g2AdjChar (g2Torus θ₁ θ₂) = g2AdjChar (g2Torus φ₁ φ₂) := by rw [← hh₁, ← hh₂, g2AdjChar_conj, g2AdjChar_conj, ha]
  let c : Fin 3 → ℝ := fun i => Real.cos (g2Angle3 θ₁ θ₂ i); let d : Fin 3 → ℝ := fun i => Real.cos (g2Angle3 φ₁ φ₂ i)
  have htr_eq (α β : ℝ) : (g2Torus α β).1.1.trace = 1 + 2 * (Real.cos (g2Angle3 α β 0) + Real.cos (g2Angle3 α β 1) + Real.cos (g2Angle3 α β 2)) := by rw [g2Torus_trace]; simp only [g2Angle3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_neg]; ring
  have hsq_eq (α β : ℝ) : ((g2Torus α β).1.1 * (g2Torus α β).1.1).trace = -5 + 4 * (Real.cos (g2Angle3 α β 0) ^ 2 + Real.cos (g2Angle3 α β 1) ^ 2 + Real.cos (g2Angle3 α β 2) ^ 2) := by
    have hs : (g2Torus α β).1.1 * (g2Torus α β).1.1 = (g2Torus (α + α) (β + β)).1.1 := congrArg (fun x : CompactG2 => x.1.1) (g2Torus_add α β α β).symm
    rw [hs, g2Torus_trace, show α + α = 2 * α by ring, show β + β = 2 * β by ring, show 2 * α + 2 * β = 2 * (α + β) by ring, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul]
    simp only [g2Angle3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_neg]; ring
  have h1 : c 0 + c 1 + c 2 = d 0 + d 1 + d 2 := by have hr := Complex.ofReal_injective htf; rw [htr_eq, htr_eq] at hr; dsimp [c, d]; linarith
  have hsq : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    have hsqR := Complex.ofReal_injective (by unfold g2AdjChar at hta; linear_combination -2 * hta + (g2FundChar (g2Torus θ₁ θ₂) + g2FundChar (g2Torus φ₁ φ₂) - 2) * htf : (((g2Torus θ₁ θ₂).1.1 * (g2Torus θ₁ θ₂).1.1).trace : ℂ) = (((g2Torus φ₁ φ₂).1.1 * (g2Torus φ₁ φ₂).1.1).trace : ℂ))
    rw [hsq_eq, hsq_eq] at hsqR; dsimp [c, d]; linarith
  have h2 : c 0 * c 1 + c 1 * c 2 + c 2 * c 0 = d 0 * d 1 + d 1 * d 2 + d 2 * d 0 := by linear_combination ((c 0 + c 1 + c 2 + (d 0 + d 1 + d 2)) * h1 - hsq) / 2
  have hcos_id (α β : ℝ) : Real.cos (g2Angle3 α β 0) ^ 2 + Real.cos (g2Angle3 α β 1) ^ 2 + Real.cos (g2Angle3 α β 2) ^ 2 - 2 * Real.cos (g2Angle3 α β 0) * Real.cos (g2Angle3 α β 1) * Real.cos (g2Angle3 α β 2) = 1 := by
    simp only [g2Angle3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_neg]
    have hB : (Real.cos (α + β) - Real.cos α * Real.cos β) ^ 2 = (1 - Real.cos α ^ 2) * (1 - Real.cos β ^ 2) := by
      rw [show Real.cos (α + β) - Real.cos α * Real.cos β = -(Real.sin α * Real.sin β) by rw [Real.cos_add]; ring, neg_sq, mul_pow, show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by linarith [Real.sin_sq_add_cos_sq α], show 1 - Real.cos β ^ 2 = Real.sin β ^ 2 by linarith [Real.sin_sq_add_cos_sq β]]
    linarith
  have h3 : c 0 * c 1 * c 2 = d 0 * d 1 * d 2 := by have hA := hcos_id θ₁ θ₂; have hB := hcos_id φ₁ φ₂; dsimp [c, d] at hsq ⊢; linarith
  obtain ⟨σ, hσ⟩ := cubic_roots_perm_R h1 h2 h3; let ψ₁ : ℝ := g2Angle3 θ₁ θ₂ (σ 0); let ψ₂ : ℝ := g2Angle3 θ₁ θ₂ (σ 1)
  have hP1 : g2WeylConj (σ, false) * g2Torus θ₁ θ₂ * (g2WeylConj (σ, false))⁻¹ = g2Torus ψ₁ ψ₂ := by simpa [weylG2TorusAct1, weylG2TorusAct2, ψ₁, ψ₂] using g2WeylConj_conj_torus (σ, false) θ₁ θ₂
  have hc1 : Real.cos ψ₁ = Real.cos φ₁ := (hσ 0).symm; have hc2 : Real.cos ψ₂ = Real.cos φ₂ := (hσ 1).symm
  have hc3 : Real.cos (ψ₁ + ψ₂) = Real.cos (φ₁ + φ₂) := by
    rw [← Real.cos_neg (ψ₁ + ψ₂), show -(ψ₁ + ψ₂) = g2Angle3 θ₁ θ₂ (σ 2) by dsimp [ψ₁, ψ₂]; linarith [g2Angle3_sum_perm σ θ₁ θ₂]]
    have hd2 := (hσ 2).symm; dsimp [c, d, g2Angle3] at hd2; rw [Real.cos_neg] at hd2; exact hd2
  have hsin_sq (a b : ℝ) (hc : Real.cos a = Real.cos b) : Real.sin a = Real.sin b ∨ Real.sin a = -Real.sin b :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq b; rw [hc] at h1; linarith)
  have htor_eq (a₁ a₂ b₁ b₂ : ℝ) (h1 : Real.cos a₁ = Real.cos b₁) (h2 : Real.sin a₁ = Real.sin b₁) (h3 : Real.cos a₂ = Real.cos b₂) (h4 : Real.sin a₂ = Real.sin b₂) : g2Torus a₁ a₂ = g2Torus b₁ b₂ := by
    have he1 : Complex.exp ((a₁ : ℂ) * Complex.I) = Complex.exp ((b₁ : ℂ) * Complex.I) := by rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
    have he2 : Complex.exp ((a₂ : ℂ) * Complex.I) = Complex.exp ((b₂ : ℂ) * Complex.I) := by rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h3, h4]
    have he3 : Complex.exp (-(((a₁ : ℂ) + (a₂ : ℂ)) * Complex.I)) = Complex.exp (-(((b₁ : ℂ) + (b₂ : ℂ)) * Complex.I)) := by
      rw [show -(((a₁ : ℂ) + (a₂ : ℂ)) * Complex.I) = -((a₁ : ℂ) * Complex.I + (a₂ : ℂ) * Complex.I) by ring, show -(((b₁ : ℂ) + (b₂ : ℂ)) * Complex.I) = -((b₁ : ℂ) * Complex.I + (b₂ : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_neg, Complex.exp_add, Complex.exp_add, he1, he2]
    exact congrArg su3ToG2 (Subtype.ext <| congrArg Matrix.diagonal <| funext fun i => by fin_cases i <;> simp [su3TorusDiag, he1, he2, he3])
  obtain ⟨P, hP⟩ : ∃ P : CompactG2, P * g2Torus ψ₁ ψ₂ * P⁻¹ = g2Torus φ₁ φ₂ := by
    rcases hsin_sq ψ₁ φ₁ hc1 with hs1 | hs1 <;> rcases hsin_sq ψ₂ φ₂ hc2 with hs2 | hs2
    · exact ⟨1, by rw [one_mul, inv_one, mul_one]; exact htor_eq ψ₁ ψ₂ φ₁ φ₂ hc1 hs1 hc2 hs2⟩
    · rcases mul_eq_zero.mp (by rw [Real.cos_add, Real.cos_add, hc1, hc2, hs1, hs2] at hc3; linarith : Real.sin φ₁ * Real.sin φ₂ = 0) with h01 | h02
      · exact ⟨g2Inv, by rw [g2Inv_conj_torus]; exact htor_eq (-ψ₁) (-ψ₂) φ₁ φ₂ (by rw [Real.cos_neg, hc1]) (by rw [Real.sin_neg, hs1, h01, neg_zero]) (by rw [Real.cos_neg, hc2]) (by rw [Real.sin_neg, hs2, neg_neg])⟩
      · exact ⟨1, by rw [one_mul, inv_one, mul_one]; exact htor_eq ψ₁ ψ₂ φ₁ φ₂ hc1 hs1 hc2 (by rw [hs2, h02, neg_zero])⟩
    · rcases mul_eq_zero.mp (by rw [Real.cos_add, Real.cos_add, hc1, hc2, hs1, hs2] at hc3; linarith : Real.sin φ₁ * Real.sin φ₂ = 0) with h01 | h02
      · exact ⟨1, by rw [one_mul, inv_one, mul_one]; exact htor_eq ψ₁ ψ₂ φ₁ φ₂ hc1 (by rw [hs1, h01, neg_zero]) hc2 hs2⟩
      · exact ⟨g2Inv, by rw [g2Inv_conj_torus]; exact htor_eq (-ψ₁) (-ψ₂) φ₁ φ₂ (by rw [Real.cos_neg, hc1]) (by rw [Real.sin_neg, hs1, neg_neg]) (by rw [Real.cos_neg, hc2]) (by rw [Real.sin_neg, hs2, h02, neg_zero])⟩
    · exact ⟨g2Inv, by rw [g2Inv_conj_torus]; exact htor_eq (-ψ₁) (-ψ₂) φ₁ φ₂ (by rw [Real.cos_neg, hc1]) (by rw [Real.sin_neg, hs1, neg_neg]) (by rw [Real.cos_neg, hc2]) (by rw [Real.sin_neg, hs2, neg_neg])⟩
  refine ⟨h₂⁻¹ * P * g2WeylConj (σ, false) * h₁, ?_⟩
  calc (h₂⁻¹ * P * g2WeylConj (σ, false) * h₁) * g₁ * (h₂⁻¹ * P * g2WeylConj (σ, false) * h₁)⁻¹
      = h₂⁻¹ * (P * (g2WeylConj (σ, false) * (h₁ * g₁ * h₁⁻¹) * (g2WeylConj (σ, false))⁻¹) * P⁻¹) * h₂ := by group
    _ = g₂ := by rw [hh₁, hP1, hP, ← hh₂]; group

/-! ### 4. Full-Group Class Characters `g2ClassChar` and Stone–Weierstrass Character Density -/

private lemma g2Alt_refl1 (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₁ (m₁ - m₂) θ₁ θ₂ = -g2Alt m₁ m₂ θ₁ θ₂ := by
  let e : WeylG2 ≃ WeylG2 := ⟨fun ⟨σ, b⟩ => (Equiv.swap 0 2 * σ, !b), fun ⟨σ, b⟩ => (Equiv.swap 0 2 * σ, !b),
    fun ⟨_, b⟩ => Prod.ext (by ext i; simp) (by cases b <;> rfl), fun ⟨_, b⟩ => Prod.ext (by ext i; simp) (by cases b <;> rfl)⟩
  rw [g2Alt_eq, g2Alt_eq, ← Finset.sum_neg_distrib]; refine Fintype.sum_equiv e _ _ fun ⟨σ, b⟩ => ?_
  have hs : (weylG2Sign (σ, b) : ℂ) = -(weylG2Sign (e (σ, b)) : ℂ) := by simp only [weylG2Sign, e, Equiv.coe_fn_mk, map_mul, show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 by decide, Units.val_mul, Int.cast_mul]; norm_num
  have ha (k : Fin 3) : ![m₁, m₁ - m₂, 0] k = m₁ - ![m₁, m₂, 0] (Equiv.swap (0 : Fin 3) 2 k) := by fin_cases k <;> simp [Equiv.swap_apply_def]
  have hb (x y : ℤ) : (if b then (-1 : ℤ) else 1) * ((m₁ - x) - (m₁ - y)) = (if !b then (-1 : ℤ) else 1) * (x - y) := by cases b <;> simp
  rw [(weylG2Act_eval _ _ _).1, (weylG2Act_eval _ _ _).2, (weylG2Act_eval (e _) _ _).1, (weylG2Act_eval (e _) _ _).2]
  simp only [e, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, ha, hb]; rw [hs]; dsimp [e]; ring

private lemma g2Alt_refl2 (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₂ m₁ θ₁ θ₂ = -g2Alt m₁ m₂ θ₁ θ₂ := by
  let e : WeylG2 ≃ WeylG2 := ⟨fun ⟨σ, b⟩ => (Equiv.swap 0 1 * σ, b), fun ⟨σ, b⟩ => (Equiv.swap 0 1 * σ, b),
    fun ⟨_, _⟩ => Prod.ext (by ext i; simp) rfl, fun ⟨_, _⟩ => Prod.ext (by ext i; simp) rfl⟩
  rw [g2Alt_eq, g2Alt_eq, ← Finset.sum_neg_distrib]; refine Fintype.sum_equiv e _ _ fun ⟨σ, b⟩ => ?_
  have hs : (weylG2Sign (σ, b) : ℂ) = -(weylG2Sign (e (σ, b)) : ℂ) := by simp only [weylG2Sign, e, Equiv.coe_fn_mk, map_mul, show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide, Units.val_mul, Int.cast_mul]; norm_num
  have ha (k : Fin 3) : ![m₂, m₁, 0] k = ![m₁, m₂, 0] (Equiv.swap (0 : Fin 3) 1 k) := by fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [(weylG2Act_eval _ _ _).1, (weylG2Act_eval _ _ _).2, (weylG2Act_eval (e _) _ _).1, (weylG2Act_eval (e _) _ _).2]
  simp only [e, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, ha]; rw [hs]; dsimp [e]; ring

private lemma g2Alt_eq_zero_wall (m : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m m θ₁ θ₂ = 0 ∧ g2Alt m 0 θ₁ θ₂ = 0 := by
  have h1 : g2Alt m m θ₁ θ₂ = 0 := by linear_combination (g2Alt_refl2 m m θ₁ θ₂) / 2
  exact ⟨h1, by have h := g2Alt_refl1 m 0 θ₁ θ₂; rw [sub_zero, h1] at h; exact neg_eq_zero.mp h.symm⟩

private lemma g2Alt_mul_longRoots (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    g2Alt m₁ m₂ θ₁ θ₂ * (eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂) =
    g2Alt (m₁ + 2) (m₂ + 1) θ₁ θ₂ + g2Alt (m₁ - 2) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ + 2) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ - 2) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ + 1) θ₁ θ₂ := by
  let L : Fin 6 → ℤ × ℤ := ![(2, 1), (-2, -1), (1, 2), (-1, -2), (1, -1), (-1, 1)]
  have hsumL : (eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂) = ∑ r : Fin 6, eI (L r).1 θ₁ * eI (L r).2 θ₂ := by simp [Fin.sum_univ_six, L]; ring
  have hRHS : g2Alt (m₁ + 2) (m₂ + 1) θ₁ θ₂ + g2Alt (m₁ - 2) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ + 2) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ - 2) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ + 1) θ₁ θ₂ = ∑ r : Fin 6, g2Alt (m₁ + (L r).1) (m₂ + (L r).2) θ₁ θ₂ := by
    simp only [Fin.sum_univ_six, L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg]
  have hadd (w : WeylG2) (r₁ r₂ : ℤ) : weylG2Act1 w (m₁ + r₁) (m₂ + r₂) = weylG2Act1 w m₁ m₂ + weylG2Act1 w r₁ r₂ ∧ weylG2Act2 w (m₁ + r₁) (m₂ + r₂) = weylG2Act2 w m₁ m₂ + weylG2Act2 w r₁ r₂ := by
    have hv (i : Fin 3) : ![m₁ + r₁, m₂ + r₂, 0] i = ![m₁, m₂, 0] i + ![r₁, r₂, 0] i := by fin_cases i <;> simp
    rw [(weylG2Act_eval w _ _).1, (weylG2Act_eval w _ _).2, (weylG2Act_eval w m₁ m₂).1, (weylG2Act_eval w m₁ m₂).2, (weylG2Act_eval w r₁ r₂).1, (weylG2Act_eval w r₁ r₂).2]
    exact ⟨by rw [hv, hv]; ring, by rw [hv, hv]; ring⟩
  have hperm (w : WeylG2) : ∑ r : Fin 6, eI (weylG2Act1 w (L r).1 (L r).2) θ₁ * eI (weylG2Act2 w (L r).1 (L r).2) θ₂ = ∑ r : Fin 6, eI (L r).1 θ₁ * eI (L r).2 θ₂ := by
    have hfin : ∀ w' : WeylG2, ∀ r : Fin 6, ∃ s : Fin 6, (weylG2Act1 w' (L r).1 (L r).2, weylG2Act2 w' (L r).1 (L r).2) = L s := by decide
    have hinj : ∀ w' : WeylG2, Function.Injective fun r : Fin 6 => (weylG2Act1 w' (L r).1 (L r).2, weylG2Act2 w' (L r).1 (L r).2) := by decide
    refine Fintype.sum_equiv (Equiv.ofBijective (fun r => (hfin w r).choose) (Finite.injective_iff_bijective.mp fun r₁ r₂ h => hinj w ((hfin w r₁).choose_spec.trans ((congrArg L h).trans (hfin w r₂).choose_spec.symm)))) _ _ fun r => ?_
    have hr := Prod.ext_iff.mp (hfin w r).choose_spec; exact congrArg₂ (· * ·) (congrArg (eI · θ₁) hr.1) (congrArg (eI · θ₂) hr.2)
  rw [hsumL, hRHS, g2Alt_eq]; simp_rw [g2Alt_eq]; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_; rw [← hperm w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_; rw [(hadd w (L r).1 (L r).2).1, (hadd w (L r).1 (L r).2).2, ← eI_mul, ← eI_mul]; ring

private lemma g2_adj_pieri_weylAlt_zero (b : ℕ) (θ₁ θ₂ : ℝ) :
    g2WeylAlt 0 b θ₁ θ₂ * g2Char 0 1 θ₁ θ₂ = g2WeylAlt 0 (b + 1) θ₁ θ₂ +
      (if b = 0 then 0 else g2WeylAlt 0 b θ₁ θ₂ + g2WeylAlt 0 (b - 1) θ₁ θ₂ + g2WeylAlt 2 (b - 1) θ₁ θ₂ + g2WeylAlt 3 (b - 1) θ₁ θ₂) + (if b < 2 then 0 else g2WeylAlt 3 (b - 2) θ₁ θ₂) := by
  have hsh (a' b' : ℕ) (m₁ m₂ : ℤ) (h1 : m₁ = g2Shifted1 a' b') (h2 : m₂ = g2Shifted2 a' b') : g2Alt m₁ m₂ θ₁ θ₂ = g2WeylAlt a' b' θ₁ θ₂ := by rw [h1, h2]; rfl
  rw [g2Char_01_eq, mul_add, mul_add, mul_one, g2_fund_pieri_weylAlt 0 b]
  have hL : g2WeylAlt 0 b θ₁ θ₂ * (eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂) =
      g2WeylAlt 0 (b + 1) θ₁ θ₂ + (if b = 0 then 0 else g2WeylAlt 0 (b - 1) θ₁ θ₂ + g2WeylAlt 3 (b - 1) θ₁ θ₂ - g2WeylAlt 1 (b - 1) θ₁ θ₂) -
      g2WeylAlt 1 b θ₁ θ₂ + (if b = 0 then -g2WeylAlt 0 0 θ₁ θ₂ else if b = 1 then 0 else g2WeylAlt 3 (b - 2) θ₁ θ₂) := by
    rw [g2WeylAlt, g2Alt_mul_longRoots]
    have h1 := hsh 0 (b + 1) (g2Shifted1 0 b + 2) (g2Shifted2 0 b + 1) (by unfold g2Shifted1; push_cast; ring) (by unfold g2Shifted2; push_cast; ring)
    have h5 : g2Alt (g2Shifted1 0 b + 1) (g2Shifted2 0 b - 1) θ₁ θ₂ = -g2WeylAlt 1 b θ₁ θ₂ := by rw [show g2Shifted2 0 b - 1 = (g2Shifted1 0 b + 1) - g2Shifted2 1 b by unfold g2Shifted1 g2Shifted2; push_cast; ring, g2Alt_refl1, hsh 1 b _ _ (by unfold g2Shifted1; push_cast; ring) rfl]
    rcases b with _ | _ | b'
    · simp only [↓reduceIte]; rw [h1, h5, show g2Alt (g2Shifted1 0 0 - 2) (g2Shifted2 0 0 - 1) θ₁ θ₂ = 0 from by unfold g2Shifted1 g2Shifted2; norm_num; exact (g2Alt_eq_zero_wall 1 θ₁ θ₂).1,
        show g2Alt (g2Shifted1 0 0 + 1) (g2Shifted2 0 0 + 2) θ₁ θ₂ = 0 from by unfold g2Shifted1 g2Shifted2; norm_num; exact (g2Alt_eq_zero_wall 4 θ₁ θ₂).1,
        show g2Alt (g2Shifted1 0 0 - 1) (g2Shifted2 0 0 - 2) θ₁ θ₂ = 0 from by unfold g2Shifted1 g2Shifted2; norm_num; exact (g2Alt_eq_zero_wall 2 θ₁ θ₂).2,
        show g2Alt (g2Shifted1 0 0 - 1) (g2Shifted2 0 0 + 1) θ₁ θ₂ = -g2WeylAlt 0 0 θ₁ θ₂ from by unfold g2Shifted1 g2Shifted2; norm_num; rw [g2Alt_refl2 3 2]; rfl]; ring
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [h1, h5, hsh 0 0 _ _ (by unfold g2Shifted1; norm_num) (by unfold g2Shifted2; norm_num), hsh 3 0 _ _ (by unfold g2Shifted1; norm_num) (by unfold g2Shifted2; norm_num),
        show g2Alt (g2Shifted1 0 1 - 1) (g2Shifted2 0 1 - 2) θ₁ θ₂ = -g2WeylAlt 1 0 θ₁ θ₂ from by unfold g2Shifted1 g2Shifted2; norm_num; rw [show (1 : ℤ) = 4 - 3 by rfl, g2Alt_refl1 4 3]; exact congrArg Neg.neg (hsh 1 0 4 3 (by unfold g2Shifted1; norm_num) (by unfold g2Shifted2; norm_num)),
        show g2Alt (g2Shifted1 0 1 - 1) (g2Shifted2 0 1 + 1) θ₁ θ₂ = 0 from by unfold g2Shifted1 g2Shifted2; norm_num; exact (g2Alt_eq_zero_wall 4 θ₁ θ₂).1]; ring
    · simp only [show b' + 2 ≠ 0 by omega, show b' + 2 ≠ 1 by omega, ↓reduceIte, show b' + 2 - 1 = b' + 1 by omega, show b' + 2 - 2 = b' by omega]
      have w4 : g2Alt (g2Shifted1 0 (b' + 2) - 1) (g2Shifted2 0 (b' + 2) - 2) θ₁ θ₂ = -g2WeylAlt 1 (b' + 1) θ₁ θ₂ := by rw [show g2Shifted2 0 (b' + 2) - 2 = (g2Shifted1 0 (b' + 2) - 1) - g2Shifted2 1 (b' + 1) by unfold g2Shifted1 g2Shifted2; push_cast; ring, g2Alt_refl1, hsh 1 (b' + 1) _ _ (by unfold g2Shifted1; push_cast; ring) rfl]
      rw [h1, h5, w4, hsh 0 (b' + 1) _ _ (by unfold g2Shifted1; push_cast; ring) (by unfold g2Shifted2; push_cast; ring),
        hsh 3 (b' + 1) _ _ (by unfold g2Shifted1; push_cast; ring) (by unfold g2Shifted2; push_cast; ring), hsh 3 b' _ _ (by unfold g2Shifted1; push_cast; ring) (by unfold g2Shifted2; push_cast; ring)]; ring
  change _ + _ + g2WeylAlt 0 b θ₁ θ₂ * (eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂) = _
  rw [hL]; rcases b with _ | _ | b' <;> simp <;> ring

/-- Exact polynomial expression for every `G₂` irreducible character `χ_{a,b}` in `(χ₇, χ₁₄)`. -/
def g2CharPoly (a b : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  match a, b with
  | 0, 0 => 1
  | 0, b + 1 => g2CharPoly 0 b x₁ x₂ * x₂ - (if b = 0 then 0 else g2CharPoly 0 b x₁ x₂ + g2CharPoly 0 (b - 1) x₁ x₂ + g2CharPoly 2 (b - 1) x₁ x₂ + g2CharPoly 3 (b - 1) x₁ x₂) - (if b < 2 then 0 else g2CharPoly 3 (b - 2) x₁ x₂)
  | a + 1, b => g2CharPoly a b x₁ x₂ * x₁ - (if a = 0 then 0 else g2CharPoly a b x₁ x₂ + g2CharPoly (a - 1) b x₁ x₂ + g2CharPoly (a - 1) (b + 1) x₁ x₂) - (if a < 2 then 0 else g2CharPoly (a - 2) (b + 1) x₁ x₂) - (if b = 0 then 0 else g2CharPoly (a + 1) (b - 1) x₁ x₂ + g2CharPoly (a + 2) (b - 1) x₁ x₂)
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

/-- Full-group continuous class character `g2ClassChar a b : CompactG2 → ℂ` for all `(a, b) ∈ ℕ²`. -/
def g2ClassChar (a b : ℕ) (g : CompactG2) : ℂ := g2CharPoly a b (g2FundChar g) (g2AdjChar g)

private lemma continuous_g2CharPoly (a b : ℕ) : Continuous (fun p : ℂ × ℂ => g2CharPoly a b p.1 p.2) := by
  match a, b with
  | 0, 0 => rw [show (fun p : ℂ × ℂ => g2CharPoly 0 0 p.1 p.2) = fun _ => 1 from funext fun _ => by rw [g2CharPoly]]; exact continuous_const
  | 0, b + 1 =>
    rw [show (fun p : ℂ × ℂ => g2CharPoly 0 (b + 1) p.1 p.2) = fun p => g2CharPoly 0 b p.1 p.2 * p.2 - (if b = 0 then 0 else g2CharPoly 0 b p.1 p.2 + g2CharPoly 0 (b - 1) p.1 p.2 + g2CharPoly 2 (b - 1) p.1 p.2 + g2CharPoly 3 (b - 1) p.1 p.2) - (if b < 2 then 0 else g2CharPoly 3 (b - 2) p.1 p.2) from funext fun _ => by rw [g2CharPoly]]
    refine (((continuous_g2CharPoly 0 b).mul continuous_snd).sub ?_).sub ?_
    · split_ifs; exacts [continuous_const, (((continuous_g2CharPoly 0 b).add (continuous_g2CharPoly 0 (b - 1))).add (continuous_g2CharPoly 2 (b - 1))).add (continuous_g2CharPoly 3 (b - 1))]
    · split_ifs; exacts [continuous_const, continuous_g2CharPoly 3 (b - 2)]
  | a + 1, b =>
    rw [show (fun p : ℂ × ℂ => g2CharPoly (a + 1) b p.1 p.2) = fun p => g2CharPoly a b p.1 p.2 * p.1 - (if a = 0 then 0 else g2CharPoly a b p.1 p.2 + g2CharPoly (a - 1) b p.1 p.2 + g2CharPoly (a - 1) (b + 1) p.1 p.2) - (if a < 2 then 0 else g2CharPoly (a - 2) (b + 1) p.1 p.2) - (if b = 0 then 0 else g2CharPoly (a + 1) (b - 1) p.1 p.2 + g2CharPoly (a + 2) (b - 1) p.1 p.2) from funext fun _ => by rw [g2CharPoly]]
    refine ((((continuous_g2CharPoly a b).mul continuous_fst).sub ?_).sub ?_).sub ?_
    · split_ifs; exacts [continuous_const, ((continuous_g2CharPoly a b).add (continuous_g2CharPoly (a - 1) b)).add (continuous_g2CharPoly (a - 1) (b + 1))]
    · split_ifs; exacts [continuous_const, continuous_g2CharPoly (a - 2) (b + 1)]
    · split_ifs; exacts [continuous_const, (continuous_g2CharPoly (a + 1) (b - 1)).add (continuous_g2CharPoly (a + 2) (b - 1))]
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

theorem continuous_g2ClassChar (a b : ℕ) : Continuous (g2ClassChar a b) := (continuous_g2CharPoly a b).comp (continuous_g2FundChar.prodMk continuous_g2AdjChar)
theorem g2ClassChar_conj (a b : ℕ) (h g : CompactG2) : g2ClassChar a b (h * g * h⁻¹) = g2ClassChar a b g := by simp only [g2ClassChar, g2FundChar_conj, g2AdjChar_conj]

private lemma g2WeylDenom_mul_classChar (a b : ℕ) (θ₁ θ₂ : ℝ) : g2WeylDenom θ₁ θ₂ * g2ClassChar a b (g2Torus θ₁ θ₂) = g2WeylAlt a b θ₁ θ₂ := by
  match a, b with
  | 0, 0 => simp only [g2ClassChar]; rw [g2CharPoly]; simp [g2WeylDenom]
  | 0, b + 1 =>
    rw [show g2ClassChar 0 (b + 1) (g2Torus θ₁ θ₂) = g2ClassChar 0 b (g2Torus θ₁ θ₂) * g2AdjChar (g2Torus θ₁ θ₂) - (if b = 0 then 0 else g2ClassChar 0 b (g2Torus θ₁ θ₂) + g2ClassChar 0 (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar 2 (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar 3 (b - 1) (g2Torus θ₁ θ₂)) - (if b < 2 then 0 else g2ClassChar 3 (b - 2) (g2Torus θ₁ θ₂)) by simp only [g2ClassChar]; rw [g2CharPoly]]
    have ih0 := g2WeylDenom_mul_classChar 0 b θ₁ θ₂; have hp := g2_adj_pieri_weylAlt_zero b θ₁ θ₂; rw [← g2AdjChar_torus] at hp
    have h1 : g2WeylDenom θ₁ θ₂ * (if b = 0 then 0 else g2ClassChar 0 b (g2Torus θ₁ θ₂) + g2ClassChar 0 (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar 2 (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar 3 (b - 1) (g2Torus θ₁ θ₂)) = if b = 0 then 0 else g2WeylAlt 0 b θ₁ θ₂ + g2WeylAlt 0 (b - 1) θ₁ θ₂ + g2WeylAlt 2 (b - 1) θ₁ θ₂ + g2WeylAlt 3 (b - 1) θ₁ θ₂ := by split_ifs; exacts [mul_zero _, by simp only [mul_add, g2WeylDenom_mul_classChar 0 b, g2WeylDenom_mul_classChar 0 (b - 1), g2WeylDenom_mul_classChar 2 (b - 1), g2WeylDenom_mul_classChar 3 (b - 1)]]
    have h2 : g2WeylDenom θ₁ θ₂ * (if b < 2 then 0 else g2ClassChar 3 (b - 2) (g2Torus θ₁ θ₂)) = if b < 2 then 0 else g2WeylAlt 3 (b - 2) θ₁ θ₂ := by split_ifs; exacts [mul_zero _, g2WeylDenom_mul_classChar 3 (b - 2) θ₁ θ₂]
    linear_combination g2AdjChar (g2Torus θ₁ θ₂) * ih0 + hp - h1 - h2
  | a + 1, b =>
    rw [show g2ClassChar (a + 1) b (g2Torus θ₁ θ₂) = g2ClassChar a b (g2Torus θ₁ θ₂) * g2FundChar (g2Torus θ₁ θ₂) - (if a = 0 then 0 else g2ClassChar a b (g2Torus θ₁ θ₂) + g2ClassChar (a - 1) b (g2Torus θ₁ θ₂) + g2ClassChar (a - 1) (b + 1) (g2Torus θ₁ θ₂)) - (if a < 2 then 0 else g2ClassChar (a - 2) (b + 1) (g2Torus θ₁ θ₂)) - (if b = 0 then 0 else g2ClassChar (a + 1) (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar (a + 2) (b - 1) (g2Torus θ₁ θ₂)) by simp only [g2ClassChar]; rw [g2CharPoly]]
    have ih0 := g2WeylDenom_mul_classChar a b θ₁ θ₂; have hp := g2_fund_pieri_weylAlt a b θ₁ θ₂; rw [← g2FundChar_torus] at hp
    have hA : g2WeylDenom θ₁ θ₂ * (if a = 0 then 0 else g2ClassChar a b (g2Torus θ₁ θ₂) + g2ClassChar (a - 1) b (g2Torus θ₁ θ₂) + g2ClassChar (a - 1) (b + 1) (g2Torus θ₁ θ₂)) = if a = 0 then 0 else g2WeylAlt a b θ₁ θ₂ + g2WeylAlt (a - 1) b θ₁ θ₂ + g2WeylAlt (a - 1) (b + 1) θ₁ θ₂ := by split_ifs; exacts [mul_zero _, by simp only [mul_add, g2WeylDenom_mul_classChar a b, g2WeylDenom_mul_classChar (a - 1) b, g2WeylDenom_mul_classChar (a - 1) (b + 1)]]
    have hB : g2WeylDenom θ₁ θ₂ * (if a < 2 then 0 else g2ClassChar (a - 2) (b + 1) (g2Torus θ₁ θ₂)) = if a < 2 then 0 else g2WeylAlt (a - 2) (b + 1) θ₁ θ₂ := by split_ifs; exacts [mul_zero _, g2WeylDenom_mul_classChar (a - 2) (b + 1) θ₁ θ₂]
    have hC : g2WeylDenom θ₁ θ₂ * (if b = 0 then 0 else g2ClassChar (a + 1) (b - 1) (g2Torus θ₁ θ₂) + g2ClassChar (a + 2) (b - 1) (g2Torus θ₁ θ₂)) = if b = 0 then 0 else g2WeylAlt (a + 1) (b - 1) θ₁ θ₂ + g2WeylAlt (a + 2) (b - 1) θ₁ θ₂ := by split_ifs; exacts [mul_zero _, by simp only [mul_add, g2WeylDenom_mul_classChar (a + 1) (b - 1), g2WeylDenom_mul_classChar (a + 2) (b - 1)]]
    linear_combination g2FundChar (g2Torus θ₁ θ₂) * ih0 + hp - hA - hB - hC
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

theorem eq_of_g2WeylDenom_mul_eq_torus {f g : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (h : ∀ θ₁ θ₂ : ℝ, g2WeylDenom θ₁ θ₂ * f θ₁ θ₂ = g2WeylDenom θ₁ θ₂ * g θ₁ θ₂) (θ₁ θ₂ : ℝ) : f θ₁ θ₂ = g θ₁ θ₂ := by
  have hpos (a' c' : ℝ) (hc' : 0 < c') : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a' + c' * t) ≠ 0 := by
    let k : ℤ := Int.floor (a' / Real.pi); have hlo : (k : ℝ) * Real.pi ≤ a' := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _); have hhi : a' < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a') / c', div_pos (by linarith) hc', fun t ht0 htd h0 => ?_⟩; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) Real.pi_pos.le
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc').mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) Real.pi_pos.le
    omega
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hpos (θ₁ / 2) (1 / 2) (by norm_num); obtain ⟨δ₂, hδ₂, hs₂⟩ := hpos (θ₂ / 2) 1 (by norm_num); obtain ⟨δ₃, hδ₃, hs₃⟩ := hpos ((θ₁ + θ₂) / 2) (3 / 2) (by norm_num)
  obtain ⟨δ₄, hδ₄, hs₄'⟩ := hpos (-(θ₁ - θ₂) / 2) (1 / 2) (by norm_num); obtain ⟨δ₅, hδ₅, hs₅⟩ := hpos ((2 * θ₁ + θ₂) / 2) 2 (by norm_num); obtain ⟨δ₆, hδ₆, hs₆⟩ := hpos ((θ₁ + 2 * θ₂) / 2) (5 / 2) (by norm_num)
  have hs₄ (t : ℝ) (ht0 : 0 < t) (htd : t < δ₄) : Real.sin ((θ₁ - θ₂) / 2 + (-(1 / 2)) * t) ≠ 0 := fun h0 => hs₄' t ht0 htd (by rw [show -(θ₁ - θ₂) / 2 + 1 / 2 * t = -((θ₁ - θ₂) / 2 + (-(1 / 2)) * t) by ring, Real.sin_neg, h0, neg_zero])
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆)))); have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (lt_min hδ₅ hδ₆))))
  let u : ℕ → ℝ × ℝ := fun n => (θ₁ + δ / ((n : ℝ) + 2), θ₂ + 2 * (δ / ((n : ℝ) + 2)))
  have heq (n : ℕ) : f (u n).1 (u n).2 = g (u n).1 (u n).2 := by
    have ht0 : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity); have htd : δ / ((n : ℝ) + 2) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    refine mul_left_cancel₀ ?_ (h (u n).1 (u n).2); rw [g2WeylDenom_eq_trig]; apply Complex.ofReal_ne_zero.mpr
    rw [show (u n).1 / 2 = θ₁ / 2 + (1 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show (u n).2 / 2 = θ₂ / 2 + 1 * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show ((u n).1 + (u n).2) / 2 = (θ₁ + θ₂) / 2 + (3 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show ((u n).1 - (u n).2) / 2 = (θ₁ - θ₂) / 2 + (-(1 / 2)) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show (2 * (u n).1 + (u n).2) / 2 = (2 * θ₁ + θ₂) / 2 + 2 * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show ((u n).1 + 2 * (u n).2) / 2 = (θ₁ + 2 * θ₂) / 2 + (5 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hs₁ _ ht0 (lt_of_lt_of_le htd (min_le_left _ _)))) (hs₂ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_left _ _))))) (hs₃ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))) (hs₄ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))) (hs₅ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))) (hs₆ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds (θ₁, θ₂)) := (by simpa using tendsto_const_nhds.add htend : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds θ₁)).prodMk_nhds (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul htend))
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

/-- On the maximal torus `g2Torus`, every full-group class character `g2ClassChar a b` matches `g2Char a b`. -/
theorem g2ClassChar_torus (a b : ℕ) (θ₁ θ₂ : ℝ) : g2ClassChar a b (g2Torus θ₁ θ₂) = g2Char a b θ₁ θ₂ :=
  eq_of_g2WeylDenom_mul_eq_torus ((continuous_g2ClassChar a b).comp continuous_g2Torus) (g2Char_continuous a b) (fun φ₁ φ₂ => (g2WeylDenom_mul_classChar a b φ₁ φ₂).trans (g2_weyl_character_formula a b φ₁ φ₂).symm) θ₁ θ₂

private abbrev g2CharSpan : Submodule ℂ (CompactG2 → ℂ) := Submodule.span ℂ (Set.range fun ab : ℕ × ℕ => g2ClassChar ab.1 ab.2)
private lemma g2CharSpan_mul_fund {h : CompactG2 → ℂ} (hh : h ∈ g2CharSpan) : (fun g => h g * g2FundChar g) ∈ g2CharSpan :=
  Submodule.span_induction (p := fun h _ => (fun g => h g * g2FundChar g) ∈ g2CharSpan) (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [show (fun g : CompactG2 => g2ClassChar a b g * g2FundChar g) = g2ClassChar (a + 1) b + (if a = 0 then 0 else g2ClassChar a b + g2ClassChar (a - 1) b + g2ClassChar (a - 1) (b + 1)) + (if a < 2 then 0 else g2ClassChar (a - 2) (b + 1)) + (if b = 0 then 0 else g2ClassChar (a + 1) (b - 1) + g2ClassChar (a + 2) (b - 1)) from funext fun g => by
      have hdef : g2ClassChar (a + 1) b g = g2ClassChar a b g * g2FundChar g - (if a = 0 then 0 else g2ClassChar a b g + g2ClassChar (a - 1) b g + g2ClassChar (a - 1) (b + 1) g) - (if a < 2 then 0 else g2ClassChar (a - 2) (b + 1) g) - (if b = 0 then 0 else g2ClassChar (a + 1) (b - 1) g + g2ClassChar (a + 2) (b - 1) g) := by simp only [g2ClassChar]; rw [g2CharPoly]
      simp only [Pi.add_apply]; split_ifs at hdef ⊢ <;> (simp only [Pi.zero_apply, Pi.add_apply]; linear_combination -hdef)]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(a + 1, b), rfl⟩) ?_) ?_) ?_
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(a, b), rfl⟩) (Submodule.subset_span ⟨(a - 1, b), rfl⟩)) (Submodule.subset_span ⟨(a - 1, b + 1), rfl⟩)]
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.subset_span ⟨(a - 2, b + 1), rfl⟩]
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.add_mem _ (Submodule.subset_span ⟨(a + 1, b - 1), rfl⟩) (Submodule.subset_span ⟨(a + 2, b - 1), rfl⟩)])
    (by rw [show (fun g => (0 : CompactG2 → ℂ) g * g2FundChar g) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f q _ _ hf hq => by rw [show (fun g => (f + q) g * g2FundChar g) = (fun g => f g * g2FundChar g) + (fun g => q g * g2FundChar g) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hq)
    (fun c f _ hf => by rw [show (fun g => (c • f) g * g2FundChar g) = c • (fun g => f g * g2FundChar g) from funext fun g => mul_assoc c (f g) (g2FundChar g)]; exact Submodule.smul_mem _ c hf) hh
private lemma g2CharSpan_mul_adj_of_gen (a b : ℕ) : (fun g : CompactG2 => g2ClassChar a b g * g2AdjChar g) ∈ g2CharSpan := by
  match a, b with
  | 0, b =>
    rw [show (fun g : CompactG2 => g2ClassChar 0 b g * g2AdjChar g) = g2ClassChar 0 (b + 1) + (if b = 0 then 0 else g2ClassChar 0 b + g2ClassChar 0 (b - 1) + g2ClassChar 2 (b - 1) + g2ClassChar 3 (b - 1)) + (if b < 2 then 0 else g2ClassChar 3 (b - 2)) from funext fun g => by
      have hdef : g2ClassChar 0 (b + 1) g = g2ClassChar 0 b g * g2AdjChar g - (if b = 0 then 0 else g2ClassChar 0 b g + g2ClassChar 0 (b - 1) g + g2ClassChar 2 (b - 1) g + g2ClassChar 3 (b - 1) g) - (if b < 2 then 0 else g2ClassChar 3 (b - 2) g) := by simp only [g2ClassChar]; rw [g2CharPoly]
      simp only [Pi.add_apply]; split_ifs at hdef ⊢ <;> (simp only [Pi.zero_apply, Pi.add_apply]; linear_combination -hdef)]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(0, b + 1), rfl⟩) ?_) ?_
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(0, b), rfl⟩) (Submodule.subset_span ⟨(0, b - 1), rfl⟩)) (Submodule.subset_span ⟨(2, b - 1), rfl⟩)) (Submodule.subset_span ⟨(3, b - 1), rfl⟩)]
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.subset_span ⟨(3, b - 2), rfl⟩]
  | a + 1, b =>
    rw [show (fun g : CompactG2 => g2ClassChar (a + 1) b g * g2AdjChar g) = (fun g => (g2ClassChar a b g * g2AdjChar g) * g2FundChar g) - (if a = 0 then 0 else (fun g => g2ClassChar a b g * g2AdjChar g) + (fun g => g2ClassChar (a - 1) b g * g2AdjChar g) + (fun g => g2ClassChar (a - 1) (b + 1) g * g2AdjChar g)) - (if a < 2 then 0 else fun g => g2ClassChar (a - 2) (b + 1) g * g2AdjChar g) - (if b = 0 then 0 else (fun g => g2ClassChar (a + 1) (b - 1) g * g2AdjChar g) + (fun g => g2ClassChar (a + 2) (b - 1) g * g2AdjChar g)) from funext fun g => by
      have hdef : g2ClassChar (a + 1) b g = g2ClassChar a b g * g2FundChar g - (if a = 0 then 0 else g2ClassChar a b g + g2ClassChar (a - 1) b g + g2ClassChar (a - 1) (b + 1) g) - (if a < 2 then 0 else g2ClassChar (a - 2) (b + 1) g) - (if b = 0 then 0 else g2ClassChar (a + 1) (b - 1) g + g2ClassChar (a + 2) (b - 1) g) := by simp only [g2ClassChar]; rw [g2CharPoly]
      simp only [Pi.sub_apply]; split_ifs at hdef ⊢ <;> (simp only [Pi.zero_apply, Pi.add_apply]; linear_combination g2AdjChar g * hdef)]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (g2CharSpan_mul_fund (g2CharSpan_mul_adj_of_gen a b)) ?_) ?_) ?_
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.add_mem _ (Submodule.add_mem _ (g2CharSpan_mul_adj_of_gen a b) (g2CharSpan_mul_adj_of_gen (a - 1) b)) (g2CharSpan_mul_adj_of_gen (a - 1) (b + 1))]
    · split_ifs; exacts [Submodule.zero_mem _, g2CharSpan_mul_adj_of_gen (a - 2) (b + 1)]
    · split_ifs; exacts [Submodule.zero_mem _, Submodule.add_mem _ (g2CharSpan_mul_adj_of_gen (a + 1) (b - 1)) (g2CharSpan_mul_adj_of_gen (a + 2) (b - 1))]
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)
private lemma g2CharSpan_mul_adj {h : CompactG2 → ℂ} (hh : h ∈ g2CharSpan) : (fun g => h g * g2AdjChar g) ∈ g2CharSpan :=
  Submodule.span_induction (p := fun h _ => (fun g => h g * g2AdjChar g) ∈ g2CharSpan) (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact g2CharSpan_mul_adj_of_gen a b)
    (by rw [show (fun g => (0 : CompactG2 → ℂ) g * g2AdjChar g) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f q _ _ hf hq => by rw [show (fun g => (f + q) g * g2AdjChar g) = (fun g => f g * g2AdjChar g) + (fun g => q g * g2AdjChar g) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hq)
    (fun c f _ hf => by rw [show (fun g => (c • f) g * g2AdjChar g) = c • (fun g => f g * g2AdjChar g) from funext fun g => mul_assoc c (f g) (g2AdjChar g)]; exact Submodule.smul_mem _ c hf) hh
private lemma g2CharSpan_monomial (m n : ℕ) : (fun g : CompactG2 => g2FundChar g ^ m * g2AdjChar g ^ n) ∈ g2CharSpan := by
  induction m with
  | zero => induction n with
    | zero => rw [show (fun g : CompactG2 => g2FundChar g ^ 0 * g2AdjChar g ^ 0) = g2ClassChar 0 0 from funext fun g => by simp [g2ClassChar]; rw [g2CharPoly]]; exact Submodule.subset_span ⟨(0, 0), rfl⟩
    | succ n ih => rw [show (fun g : CompactG2 => g2FundChar g ^ 0 * g2AdjChar g ^ (n + 1)) = fun g => (g2FundChar g ^ 0 * g2AdjChar g ^ n) * g2AdjChar g from funext fun g => by simp [pow_succ]]; exact g2CharSpan_mul_adj ih
  | succ m ih => rw [show (fun g : CompactG2 => g2FundChar g ^ (m + 1) * g2AdjChar g ^ n) = fun g => (g2FundChar g ^ m * g2AdjChar g ^ n) * g2FundChar g from funext fun g => by ring]; exact g2CharSpan_mul_fund ih
private abbrev g2InvPair (g : CompactG2) : ℂ × ℂ := (g2FundChar g, g2AdjChar g)
private abbrev g2InvRange : Set (ℂ × ℂ) := Set.range g2InvPair
private instance compactSpace_g2InvRange : CompactSpace g2InvRange := isCompact_iff_compactSpace.mp (isCompact_range (continuous_g2FundChar.prodMk continuous_g2AdjChar))
private def g2Coord1 : C(g2InvRange, ℂ) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
private def g2Coord2 : C(g2InvRange, ℂ) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
private def g2InvMonomial (mn : ℕ × ℕ) : C(g2InvRange, ℂ) := g2Coord1 ^ mn.1 * g2Coord2 ^ mn.2
private abbrev g2PolySubmodule : Submodule ℂ C(g2InvRange, ℂ) := Submodule.span ℂ (Set.range g2InvMonomial)
private def g2PolyStarSubalgebra : StarSubalgebra ℂ C(g2InvRange, ℂ) where
  carrier := g2PolySubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ g2PolySubmodule) (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.span_induction (p := fun y _ => g2InvMonomial (a, b) * y ∈ g2PolySubmodule) (by
      rintro _ ⟨⟨c, d⟩, rfl⟩
      rw [show g2InvMonomial (a, b) * g2InvMonomial (c, d) = g2InvMonomial (a + c, b + d) by ext z; simp only [g2InvMonomial, ContinuousMap.mul_apply, ContinuousMap.pow_apply, pow_add]; ring]
      exact Submodule.subset_span ⟨(a + c, b + d), rfl⟩) (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
  one_mem' := by rw [show (1 : C(g2InvRange, ℂ)) = g2InvMonomial (0, 0) by ext z; simp [g2InvMonomial]]; exact Submodule.subset_span ⟨(0, 0), rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(g2InvRange, ℂ)) c = c • g2InvMonomial (0, 0) by ext z; simp [g2InvMonomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 0), rfl⟩)
  star_mem' {x} hx := Submodule.span_induction (p := fun x _ => star x ∈ g2PolySubmodule) (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [show star (g2InvMonomial (a, b)) = g2InvMonomial (a, b) by ext ⟨_, ⟨g, rfl⟩⟩; simp only [g2InvMonomial, g2Coord1, g2Coord2, g2InvPair, ContinuousMap.star_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, star_mul', star_pow, g2FundChar_star, g2AdjChar_star]]
    exact Submodule.subset_span ⟨(a, b), rfl⟩) (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx

/-- **Stone–Weierstrass Uniform Approximation of Continuous Class Functions on `CompactG2`.** -/
theorem g2_class_function_uniform_approx_by_chars
    (f : CompactG2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h : CompactG2, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ), ∀ g : CompactG2, ‖f g - ∑ ab ∈ S, c ab * g2ClassChar ab.1 ab.2 g‖ < ε := by
  have hc1 : g2Coord1 ∈ g2PolyStarSubalgebra := show g2Coord1 ∈ g2PolySubmodule from by rw [show g2Coord1 = g2InvMonomial (1, 0) by ext z; simp [g2InvMonomial]]; exact Submodule.subset_span ⟨(1, 0), rfl⟩
  have hc2 : g2Coord2 ∈ g2PolyStarSubalgebra := show g2Coord2 ∈ g2PolySubmodule from by rw [show g2Coord2 = g2InvMonomial (0, 1) by ext z; simp [g2InvMonomial]]; exact Submodule.subset_span ⟨(0, 1), rfl⟩
  have hsep : g2PolyStarSubalgebra.SeparatesPoints := fun x y hxy => if h1 : x.1.1 ≠ y.1.1 then ⟨g2Coord1, ⟨g2Coord1, hc1, rfl⟩, h1⟩ else ⟨g2Coord2, ⟨g2Coord2, hc2, rfl⟩, fun h2 => hxy (Subtype.ext (Prod.ext (not_ne_iff.mp h1) h2))⟩
  let π : CompactG2 → g2InvRange := fun g => ⟨g2InvPair g, ⟨g, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_g2FundChar.prodMk continuous_g2AdjChar).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : g2InvRange → ℂ := fun z => f z.2.choose
  have hfbar_comp (g : CompactG2) : fbar (π g) = f g := by have hpair := (π g).2.choose_spec.symm; obtain ⟨h, hh⟩ := (g2_conj_iff_fund_adj_eq g (π g).2.choose).mpr ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩; change f (π g).2.choose = f g; rw [← hh, hclass]
  let F : C(g2InvRange, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints g2PolyStarSubalgebra hsep
  have hF_mem : F ∈ closure (g2PolyStarSubalgebra : Set C(g2InvRange, ℂ)) := show F ∈ g2PolyStarSubalgebra.topologicalClosure from htop.symm ▸ trivial
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp hF_mem ε hε
  have hpull : (fun g : CompactG2 => q (π g)) ∈ g2CharSpan := Submodule.span_induction (p := fun (q : C(g2InvRange, ℂ)) _ => (fun g : CompactG2 => q (π g)) ∈ g2CharSpan) (by rintro _ ⟨mn, rfl⟩; exact g2CharSpan_monomial mn.1 mn.2) (Submodule.zero_mem _) (fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv) (fun c _ _ hu => Submodule.smul_mem _ c hu) hq_mem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hpull; refine ⟨c.support, fun ab => c ab, fun g => ?_⟩
  have hsum : (∑ ab ∈ c.support, c ab * g2ClassChar ab.1 ab.2 g) = q (π g) := by simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc g
  rw [hsum, ← hfbar_comp g]; exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) (π g)) (by rwa [← dist_eq_norm])

end
end EverythingIsALie.CompactLie.G2Haar
