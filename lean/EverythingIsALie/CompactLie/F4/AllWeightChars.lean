/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.WeylDenom

/-!
# All-Weight `F₄` Weyl Character Ring, 4D Torus Orthonormality, Weyl Dimensions, and Steinberg Ring

Builds on `CompactF4WeylDenom` to establish:
1. Well-founded construction of the **all-dominant-weight `F₄` Weyl characters** `f4WeylCharPoly λ`
   in `ℤ[P(F₄)]` and `f4WeylChar λ : (Fin 4 → ℝ) → ℂ` (continuous, `2π`-periodic, real-valued,
   `W(F₄)`-invariant) satisfying `f4WeylChar λ θ * f4WeylDenom θ = f4WeylAlt (f4Rho + f4DomWeight λ) θ`.
2. **All-dominant-weight 4D torus orthonormality** (`f4_all_dominant_torus_orthogonality`):
   `weylInner f4CompactWeylData f4WeylDenom (f4WeylChar λ) (f4WeylChar μ) = if λ = μ then 1 else 0`.
3. **All-weight Weyl dimension formula** `f4WeylChar λ 0 = f4WeylDim λ`, concrete values
   (`1, 26, 52, 273, 324, 1274`), exact matches to `f4Char26`, `f4Char52`, and tensor-product ring
   identities (`26² = 1 + 26 + 52 + 273 + 324`, `Λ²(26) = 52 + 273`, `Sym²(26) = 1 + 26 + 324`).
4. **Steinberg polynomial generation** (`ℤ[P(F₄)]^{W(F₄)} = ℤ[χ₅₂, χ₁₂₇₄, χ₂₇₃, χ₂₆]`) and real
   subalgebra closure of the character span on `T⁴`.
-/

namespace EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

/-! ### 1. All-Dominant-Weight `F₄` Weyl Characters and 4D Torus Orthonormality -/

def f4Orbit (c : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) := Finset.univ.image (fun w : F4Weyl => w • c)
def f4OrbitSum (c : Fin 4 → ℤ) : F4Alg := ∑ μ ∈ f4Orbit c, AddMonoidAlgebra.single μ 1

private lemma f4Alg_eq_sum_single (p : F4Alg) : p = ∑ c ∈ p.coeff.support, AddMonoidAlgebra.single c (p.coeff c) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
  by_cases hx : x ∈ p.coeff.support
  · rw [Finset.sum_eq_single x (fun b _ hb => Finsupp.single_eq_of_ne (Ne.symm hb)) (fun h => (h hx).elim), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (fun h : x = b => hx (h ▸ hb)), Finsupp.notMem_support_iff.mp hx]

private lemma f4Alg_mul_coeff (p q : F4Alg) (z : Fin 4 → ℤ) :
    (p * q).coeff z = ∑ x ∈ p.coeff.support, ∑ y ∈ q.coeff.support, if x + y = z then p.coeff x * q.coeff y else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]; rfl

private lemma f4Alg_support_nonempty {p : F4Alg} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun c => Finsupp.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty c)))

private lemma f4_sign_sq (w : F4Weyl) : (f4WeylSign w : ℤ) * (f4WeylSign w : ℤ) = 1 := by
  rcases Int.units_eq_one_or (f4WeylSign w) with h | h <;> simp [h]

private lemma f4Weyl_maps_roots (w : F4Weyl) :
    (∀ c ∈ f4ShortRoots, w • c ∈ f4ShortRoots) ∧ (∀ c ∈ f4LongRoots, w • c ∈ f4LongRoots) := by
  have hw : w ∈ Subgroup.closure (Set.range f4SimpleRefl) := by rw [f4SimpleRefl_closure_eq_top]; trivial
  have hgen (i : Fin 4) : (∀ c ∈ f4ShortRoots, f4SimpleRefl i • c ∈ f4ShortRoots) ∧
      (∀ c ∈ f4LongRoots, f4SimpleRefl i • c ∈ f4LongRoots) := by fin_cases i <;> decide
  have hbi {S : Finset (Fin 4 → ℤ)} {u : F4Weyl} (hu : ∀ c ∈ S, u • c ∈ S) : ∀ c ∈ S, u⁻¹ • c ∈ S := by
    have hinj : Function.Injective (fun a : Fin 4 → ℤ => u • a) := fun _ _ h => by simpa [inv_smul_smul] using congrArg (u⁻¹ • ·) h
    have heq : S.image (u • ·) = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hu) (by rw [Finset.card_image_of_injective S hinj])
    intro c hc; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (heq.symm ▸ hc); rwa [inv_smul_smul]
  refine Subgroup.closure_induction (p := fun u _ => (∀ c ∈ f4ShortRoots, u • c ∈ f4ShortRoots) ∧ (∀ c ∈ f4LongRoots, u • c ∈ f4LongRoots))
    (by rintro _ ⟨i, rfl⟩; exact hgen i) ⟨fun _ h => by simpa using h, fun _ h => by simpa using h⟩
    (fun _ _ _ _ ha hb => ⟨fun c hc => by rw [mul_smul]; exact ha.1 _ (hb.1 c hc), fun c hc => by rw [mul_smul]; exact ha.2 _ (hb.2 c hc)⟩)
    (fun _ _ ha => ⟨hbi ha.1, hbi ha.2⟩) hw

lemma f4AlgAct_orbitSum (w : F4Weyl) (c : Fin 4 → ℤ) : f4AlgAct w (f4OrbitSum c) = f4OrbitSum c := by
  rw [f4OrbitSum, map_sum]; simp_rw [f4AlgAct_single]
  refine Finset.sum_bij (fun μ _ => w • μ)
    (fun μ hμ => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ; exact Finset.mem_image.mpr ⟨w * u, Finset.mem_univ _, by rw [mul_smul]⟩)
    (fun _ _ _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h)
    (fun ν hν => ⟨w⁻¹ • ν, by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hν; exact Finset.mem_image.mpr ⟨w⁻¹ * u, Finset.mem_univ _, by rw [mul_smul]⟩, smul_inv_smul w ν⟩)
    (fun _ _ => rfl)

private lemma f4AlgDenom_mul_orbitSum (c : Fin 4 → ℤ) :
    f4AlgDenom * f4OrbitSum c = ∑ μ ∈ f4Orbit c, f4AlgAlt (f4Rho + μ) := by
  rw [f4AlgDenom, f4AlgAlt, Finset.sum_mul]
  have hstep (w : F4Weyl) : (f4WeylSign w : ℤ) • AddMonoidAlgebra.single (w • f4Rho) (1 : ℤ) * f4OrbitSum c =
      ∑ μ ∈ f4Orbit c, (f4WeylSign w : ℤ) • AddMonoidAlgebra.single (w • (f4Rho + μ)) 1 := by
    have hbij : f4OrbitSum c = ∑ μ ∈ f4Orbit c, AddMonoidAlgebra.single (w • μ) 1 := by
      have h1 := (f4AlgAct_orbitSum w c).symm; conv_rhs at h1 => rw [f4OrbitSum, map_sum]
      simpa [f4AlgAct_single] using h1
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, show w • (f4Rho + μ) = w • f4Rho + w • μ from Matrix.mulVec_add w.val f4Rho μ]
  simp_rw [hstep]; rw [Finset.sum_comm]; rfl

private lemma f4_shifted_norm_lt {lam : Fin 4 → ℕ} {μ : Fin 4 → ℤ}
    (hμ : μ ∈ (f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam)) (w : F4Weyl) (ν : Fin 4 → ℕ)
    (hw : w • (f4Rho + μ) = f4Rho + f4DomWeight ν) :
    (f4NormSq (f4Rho + f4DomWeight ν)).toNat < (f4NormSq (f4Rho + f4DomWeight lam)).toNat := by
  obtain ⟨hμ_ne, hμ_orb⟩ := Finset.mem_erase.mp hμ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ_orb
  have hdom : f4IsDom (f4DomWeight lam) := fun i => by rw [f4_coroot_domWeight]; exact Int.natCast_nonneg _
  have hht : f4Height (u • f4DomWeight lam) < f4Height (f4DomWeight lam) := (f4_dom_strict_max_height hdom u).resolve_left hμ_ne
  have hsq : f4NormSq (f4Rho + f4DomWeight ν) = f4NormSq (f4Rho + u • f4DomWeight lam) := by rw [← hw, f4NormSq_smul]
  have hexp (x : Fin 4 → ℤ) : f4NormSq (f4Rho + x) = f4NormSq f4Rho + 2 * f4Height x + f4NormSq x := by
    simp only [f4NormSq, f4Height, f4ToU, dotProduct, Fin.sum_univ_four, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hnn := f4NormSq_nonneg (f4Rho + f4DomWeight ν); rw [hsq, hexp, f4NormSq_smul] at hnn
  rw [hsq, hexp, hexp, f4NormSq_smul]; omega

open Classical in
/-- **Well-founded algebraic construction of ALL dominant-weight `F₄` Weyl characters in `ℤ[P(F₄)]`.** -/
def f4WeylCharPoly : (Fin 4 → ℕ) → F4Alg :=
  WellFounded.fix (InvImage.wf (fun lam : Fin 4 → ℕ => (f4NormSq (f4Rho + f4DomWeight lam)).toNat) Nat.lt_wfRel.wf) fun lam rec =>
    f4OrbitSum (f4DomWeight lam) -
      ((f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam)).attach.sum fun ⟨μ, hμ⟩ =>
        if h : ∃ (w : F4Weyl) (ν : Fin 4 → ℕ), w • (f4Rho + μ) = f4Rho + f4DomWeight ν then
          (f4WeylSign h.choose : ℤ) • rec h.choose_spec.choose (f4_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)
        else 0

open Classical in
private lemma f4WeylCharPoly_eq (lam : Fin 4 → ℕ) :
    f4WeylCharPoly lam = f4OrbitSum (f4DomWeight lam) -
      ((f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam)).attach.sum fun ⟨μ, _⟩ =>
        if h : ∃ (w : F4Weyl) (ν : Fin 4 → ℕ), w • (f4Rho + μ) = f4Rho + f4DomWeight ν then
          (f4WeylSign h.choose : ℤ) • f4WeylCharPoly h.choose_spec.choose
        else 0 :=
  WellFounded.fix_eq _ _ lam

open Classical in
theorem f4AlgAct_weylCharPoly (w : F4Weyl) (lam : Fin 4 → ℕ) :
    f4AlgAct w (f4WeylCharPoly lam) = f4WeylCharPoly lam := by
  refine WellFounded.induction (C := fun lam : Fin 4 → ℕ => f4AlgAct w (f4WeylCharPoly lam) = f4WeylCharPoly lam)
    (InvImage.wf (fun lam : Fin 4 → ℕ => (f4NormSq (f4Rho + f4DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [f4WeylCharPoly_eq, map_sub, f4AlgAct_orbitSum, map_sum]
  apply congrArg (f4OrbitSum (f4DomWeight lam) - ·)
  refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
  dsimp only
  split_ifs with h
  · rw [f4AlgAct_smul, ih h.choose_spec.choose (f4_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)]
  · exact map_zero _

theorem f4AlgDenom_mul_weylCharPoly (lam : Fin 4 → ℕ) :
    f4AlgDenom * f4WeylCharPoly lam = f4AlgAlt (f4Rho + f4DomWeight lam) := by
  classical
  refine WellFounded.induction (C := fun lam : Fin 4 → ℕ => f4AlgDenom * f4WeylCharPoly lam = f4AlgAlt (f4Rho + f4DomWeight lam))
    (InvImage.wf (fun lam : Fin 4 → ℕ => (f4NormSq (f4Rho + f4DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [f4WeylCharPoly_eq, mul_sub, f4AlgDenom_mul_orbitSum]
  have hmem : f4DomWeight lam ∈ f4Orbit (f4DomWeight lam) := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
  rw [← Finset.add_sum_erase _ _ hmem, Finset.mul_sum]
  have htail : ∑ μ ∈ (f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam), f4AlgAlt (f4Rho + μ) =
      ∑ x ∈ ((f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam)).attach,
        f4AlgDenom * (if h : ∃ (w : F4Weyl) (ν : Fin 4 → ℕ), w • (f4Rho + x.1) = f4Rho + f4DomWeight ν then
          (f4WeylSign h.choose : ℤ) • f4WeylCharPoly h.choose_spec.choose else 0) := by
    rw [← Finset.sum_attach ((f4Orbit (f4DomWeight lam)).erase (f4DomWeight lam)) (fun μ => f4AlgAlt (f4Rho + μ))]
    refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
    split_ifs with h
    · rw [mul_smul_comm, ih h.choose_spec.choose (f4_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec), ← h.choose_spec.choose_spec, f4AlgAlt_smul, smul_smul, f4_sign_sq, one_smul]
    · rw [mul_zero]; obtain ⟨w, hw_dom⟩ := f4_exists_dom_in_orbit (f4Rho + μ)
      have hnotst : ¬ f4CompactWeylData.IsStrictDom (w • (f4Rho + μ)) := fun hst => by obtain ⟨ν, hν⟩ := (f4_strictDom_iff_exists_domWeight _).mp hst; exact h ⟨w, ν, hν⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 4, f4SimpleCoroots i ⬝ᵥ (w • (f4Rho + μ)) = 0 := by by_contra hall; push Not at hall; exact hnotst fun i => lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have h0 : f4AlgAlt (w • (f4Rho + μ)) = 0 := f4AlgAlt_eq_zero_of_odd_fix (w := f4SimpleRefl i) (by rw [f4SimpleRefl_smul, hi, zero_smul, sub_zero]) (f4SimpleRefl_sign i)
      rw [f4AlgAlt_smul] at h0; have h1 := congrArg ((f4WeylSign w : ℤ) • ·) h0; rw [smul_smul, f4_sign_sq, one_smul, smul_zero] at h1; exact h1
  rw [htail, add_sub_cancel_right]

/-- **All-dominant-weight `F₄` Weyl character** `f4WeylChar λ : (Fin 4 → ℝ) → ℂ` and `W(F₄)` torus action. -/
def f4WeylChar (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : ℂ := f4AlgEval θ (f4WeylCharPoly lam)
def f4TorusAngleAct (w : F4Weyl) (θ : Fin 4 → ℝ) : Fin 4 → ℝ := (w⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ θ

lemma f4AlgEval_eq_sum (p : F4Alg) (θ : Fin 4 → ℝ) : f4AlgEval θ p = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 4 c θ := by
  conv_lhs => rw [f4Alg_eq_sum_single p]; rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => f4AlgEval_single θ c (p.coeff c)
lemma continuous_f4AlgEval (p : F4Alg) : Continuous (fun θ : Fin 4 → ℝ => f4AlgEval θ p) := by
  simp_rw [f4AlgEval_eq_sum]; exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_torusChar 4 c)

lemma torusChar_f4TorusAngleAct (w : F4Weyl) (c : Fin 4 → ℤ) (θ : Fin 4 → ℝ) :
    torusChar 4 c (f4TorusAngleAct w θ) = torusChar 4 (w⁻¹ • c) θ := by
  have htc (m : Fin 4 → ℤ) (φ : Fin 4 → ℝ) : torusChar 4 m φ = Complex.exp ((((∑ i : Fin 4, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc, htc]; congr 2; congr 1
  change (fun i => (c i : ℝ)) ⬝ᵥ ((w⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ θ) = (fun i => ((w⁻¹.val *ᵥ c) i : ℝ)) ⬝ᵥ θ
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; congr 1
  funext i; change ∑ j, ((w⁻¹.val i j : ℤ) : ℝ) * (c j : ℝ) = ((∑ j, w⁻¹.val i j * c j : ℤ) : ℝ); push_cast; rfl

lemma f4SO8ToTorus_f4WeylMat (w : F4Weyl) (ψ : Fin 4 → ℝ) :
    f4SO8ToTorus ((f4WeylMat w).1 *ᵥ ψ) = f4TorusAngleAct w (f4SO8ToTorus ψ) := by
  have hdot (c : Fin 4 → ℤ) (φ : Fin 4 → ℝ) : (fun i => (c i : ℝ)) ⬝ᵥ f4SO8ToTorus φ = (1 / 2 : ℝ) * ((fun i => (f4ToU c i : ℝ)) ⬝ᵥ φ) := by
    simp only [f4SO8ToTorus, f4ToU, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hP (u : F4Weyl) (c : Fin 4 → ℤ) : (f4WeylMat u).1 *ᵥ (fun i => (f4ToU c i : ℝ)) = fun i => (f4ToU (u • c) i : ℝ) := by
    let P : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 2, 0], ![1, 0, 0, 2]]
    let Pinv : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![-(1 / 2), 1 / 2, 0, 0], ![-(1 / 2), 0, 1 / 2, 0], ![-(1 / 2), 0, 0, 1 / 2]]
    have hPinv : Pinv * P = 1 := by ext a b; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> (simp [P, Pinv]; try norm_num)
    have hPu (x : Fin 4 → ℤ) : P *ᵥ (fun k => (x k : ℝ)) = fun k => (f4ToU x k : ℝ) := by
      funext k; fin_cases k <;> (simp [P, f4ToU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
    rw [← hPu c]; change (P * u.val.map (Int.cast : ℤ → ℝ) * Pinv) *ᵥ (P *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hm : u.val.map (Int.cast : ℤ → ℝ) *ᵥ (fun k => (c k : ℝ)) = fun k => ((u • c) k : ℝ) :=
      funext fun k => by change ∑ j, (u.val k j : ℝ) * (c j : ℝ) = ((u.val *ᵥ c) k : ℝ); simp [Matrix.mulVec, dotProduct]
    rw [hm, hPu]
  funext i
  let ei : Fin 4 → ℤ := Pi.single i (1 : ℤ)
  have h2 : (fun k => (ei k : ℝ)) ⬝ᵥ f4SO8ToTorus ((f4WeylMat w).1 *ᵥ ψ) = f4SO8ToTorus ((f4WeylMat w).1 *ᵥ ψ) i := by
    simp [ei, dotProduct, Fin.sum_univ_four]; fin_cases i <;> simp
  have htr : (f4WeylMat w).1ᵀ = (f4WeylMat w⁻¹).1 := by
    have ho : (f4WeylMat w).1ᵀ * (f4WeylMat w).1 = 1 := orth_t_mul (f4WeylMat w)
    calc (f4WeylMat w).1ᵀ = (f4WeylMat w).1ᵀ * ((f4WeylMat w).1 * (f4WeylMat w⁻¹).1) := by rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      _ = (f4WeylMat w⁻¹).1 := by rw [← Matrix.mul_assoc, ho, Matrix.one_mul]
  have h3 : (fun k => (f4ToU ei k : ℝ)) ⬝ᵥ ((f4WeylMat w).1 *ᵥ ψ) = (fun k => (f4ToU (w⁻¹ • ei) k : ℝ)) ⬝ᵥ ψ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr, hP w⁻¹]
  have h5 : (fun k => ((w⁻¹ • ei) k : ℝ)) ⬝ᵥ f4SO8ToTorus ψ = f4TorusAngleAct w (f4SO8ToTorus ψ) i := by
    change (fun k => ((w⁻¹.val *ᵥ ei) k : ℝ)) ⬝ᵥ f4SO8ToTorus ψ = ((w⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ f4SO8ToTorus ψ) i
    fin_cases i <;> simp [ei, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [← h2, hdot, h3, ← hdot, h5]

lemma f4AlgEval_act (w : F4Weyl) (p : F4Alg) (θ : Fin 4 → ℝ) : f4AlgEval (f4TorusAngleAct w θ) p = f4AlgEval θ (f4AlgAct w⁻¹ p) := by
  have h1 : f4AlgEval θ (f4AlgAct w⁻¹ p) = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 4 (w⁻¹ • c) θ := by
    conv_lhs => rw [f4Alg_eq_sum_single p, map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [f4AlgAct_single, f4AlgEval_single]
  rw [f4AlgEval_eq_sum, h1]; exact Finset.sum_congr rfl fun c _ => by rw [torusChar_f4TorusAngleAct]

theorem f4WeylChar_props (lam : Fin 4 → ℕ) :
    Continuous (f4WeylChar lam) ∧
    (∀ (k : Fin 4 → ℤ) (θ : Fin 4 → ℝ), f4WeylChar lam (fun i => θ i + 2 * Real.pi * k i) = f4WeylChar lam θ) ∧
    (∀ θ : Fin 4 → ℝ, star (f4WeylChar lam θ) = f4WeylChar lam θ) ∧
    (∀ (w : F4Weyl) (θ : Fin 4 → ℝ), f4WeylChar lam (f4TorusAngleAct w θ) = f4WeylChar lam θ) ∧
    (∀ (w : F4Weyl) (ψ : Fin 4 → ℝ), f4WeylChar lam (f4SO8ToTorus ((f4WeylMat w).1 *ᵥ ψ)) = f4WeylChar lam (f4SO8ToTorus ψ)) ∧
    (∀ θ : Fin 4 → ℝ, f4WeylChar lam θ * f4WeylDenom θ = f4WeylAlt (f4Rho + f4DomWeight lam) θ) := by
  have hper (c k : Fin 4 → ℤ) (θ : Fin 4 → ℝ) : torusChar 4 c (fun i => θ i + 2 * Real.pi * k i) = torusChar 4 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I = (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  refine ⟨continuous_f4AlgEval _, fun k θ => by simp only [f4WeylChar, f4AlgEval_eq_sum, hper], fun θ => ?_,
    fun w θ => by rw [f4WeylChar, f4AlgEval_act, f4AlgAct_weylCharPoly]; rfl,
    fun w ψ => by rw [f4SO8ToTorus_f4WeylMat, f4WeylChar, f4AlgEval_act, f4AlgAct_weylCharPoly]; rfl,
    fun θ => by rw [mul_comm, f4WeylChar, show f4WeylDenom θ = f4AlgEval θ f4AlgDenom from (f4AlgEval_algAlt f4Rho θ).symm, ← map_mul, f4AlgDenom_mul_weylCharPoly, f4AlgEval_algAlt]⟩
  have hneg : f4AlgEval θ (f4AlgAct f4NegWeyl (f4WeylCharPoly lam)) = star (f4WeylChar lam θ) := by
    conv_lhs => rw [f4Alg_eq_sum_single (f4WeylCharPoly lam), map_sum, map_sum]
    rw [f4WeylChar, f4AlgEval_eq_sum, star_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [f4AlgAct_single, f4NegWeyl_smul, f4AlgEval_single, star_mul', star_intCast, star_torusChar, mul_comm]
  rw [← hneg, f4AlgAct_weylCharPoly]; rfl

/-- **All-Dominant-Weight 4D Torus Weyl Character Orthonormality (`|W(F₄)| = 1152`)** for ALL `λ, μ : Fin 4 → ℕ`. -/
theorem f4_all_dominant_torus_orthogonality (lam mu : Fin 4 → ℕ) :
    ((1 : ℂ) / ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4)) *
      torusIntegral 4 (fun θ => f4WeylChar lam θ * star (f4WeylChar mu θ) * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if lam = mu then 1 else 0 := by
  have h := compact_weylInner_orthogonality f4CompactWeylData (f4_rho_add_domWeight_strictDom lam) (f4_rho_add_domWeight_strictDom mu)
    (fun θ => by rw [mul_comm]; exact (f4WeylChar_props lam).2.2.2.2.2 θ) (fun θ => by rw [mul_comm]; exact (f4WeylChar_props mu).2.2.2.2.2 θ)
  rw [weylInner, show Fintype.card f4CompactWeylData.W = 1152 from card_f4Weyl] at h
  have hiff : f4Rho + f4DomWeight lam = f4Rho + f4DomWeight mu ↔ lam = mu := ⟨fun heq => f4DomWeight_injective (add_left_cancel heq), fun heq => by rw [heq]⟩
  simpa [hiff] using h

/-! ### 2. All-Weight Weyl Dimension Formula (`1, 26, 52, 273, 324, 1274`) and Tensor Ring Identities -/

def f4WeylDim (lam : Fin 4 → ℕ) : ℕ :=
  ((∏ α ∈ f4PosRoots, f4ToU α ⬝ᵥ f4ToU (f4Rho + f4DomWeight lam)) / (∏ α ∈ f4PosRoots, f4Height α)).toNat

/-- **All-Weight `F₄` Weyl Dimension Formula:** `χ_λ(0) = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩` for EVERY `λ : Fin 4 → ℕ`. -/
theorem f4WeylChar_zero_mul_denom_prod (lam : Fin 4 → ℕ) :
    f4WeylChar lam 0 * (∏ α ∈ f4PosRoots, (f4Height α : ℂ)) =
      ∏ α ∈ f4PosRoots, ((f4ToU α ⬝ᵥ f4ToU (f4Rho + f4DomWeight lam) : ℤ) : ℂ) := by
  let s := f4Rho + f4DomWeight lam; let vR : Fin 4 → ℝ := fun i => ((f4Gram *ᵥ f4Rho) i : ℝ); let vS : Fin 4 → ℝ := fun i => ((f4Gram *ᵥ s) i : ℝ)
  have hdotG (a b : Fin 4 → ℤ) : ∑ i : Fin 4, (a i : ℝ) * ((f4Gram *ᵥ b) i : ℝ) = ((f4ToU a ⬝ᵥ f4ToU b : ℤ) : ℝ) := by
    have hi : ∑ i : Fin 4, a i * (f4Gram *ᵥ b) i = f4ToU a ⬝ᵥ f4ToU b := by
      simp only [f4ToU, f4Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    exact_mod_cast hi
  have hsym (t : ℝ) : f4WeylAlt s (t • vR) = f4WeylDenom (t • vS) := by
    rw [f4WeylAlt, f4WeylDenom, weylAlt, weylAlt]; refine Fintype.sum_equiv (Equiv.inv F4Weyl) _ _ fun w => ?_
    have hinv : (f4WeylSign w⁻¹ : ℤ) = (f4WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (f4WeylSign w) with h | h <;> simp [h]
    have htc (m : Fin 4 → ℤ) (φ : Fin 4 → ℝ) : torusChar 4 m φ = Complex.exp ((((∑ i : Fin 4, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
      simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((f4WeylSign w : ℤ) : ℂ) * torusChar 4 (w • s) (t • vR) = ((f4WeylSign w⁻¹ : ℤ) : ℂ) * torusChar 4 (w⁻¹ • f4Rho) (t • vS)
    rw [hinv, htc, htc]; congr 3; congr 1
    have h1 : ∑ i : Fin 4, ((w • s) i : ℝ) * (t * vR i) = t * ((f4ToU (w • s) ⬝ᵥ f4ToU f4Rho : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h2 : ∑ i : Fin 4, ((w⁻¹ • f4Rho) i : ℝ) * (t * vS i) = t * ((f4ToU (w⁻¹ • f4Rho) ⬝ᵥ f4ToU s : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h3 : f4ToU (w • s) ⬝ᵥ f4ToU f4Rho = f4ToU (w⁻¹ • f4Rho) ⬝ᵥ f4ToU s := by
      have h' := f4ToU_smul_dot w s (w⁻¹ • f4Rho); rw [smul_inv_smul] at h'; rw [h', dotProduct_comm]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2, h3]
  have hlim_sin (c : ℝ) : Filter.Tendsto (fun t : ℝ => (Real.sin (c * t) / t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds (c : ℂ)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by
      have h0 : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      simpa using h0.sin
    have ht : Filter.Tendsto (fun t : ℝ => Real.sin (c * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
      simpa [zero_add, div_eq_inv_mul] using hd.tendsto_slope_zero
    simpa [Function.comp_def, Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto c).comp ht
  have hprod_lim (a : Fin 4 → ℤ) : Filter.Tendsto (fun t : ℝ => ∏ α ∈ f4PosRoots, ((Real.sin ((((f4ToU α ⬝ᵥ f4ToU a : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ α ∈ f4PosRoots, (((f4ToU α ⬝ᵥ f4ToU a : ℤ) : ℂ) / 2))) :=
    tendsto_finsetProd f4PosRoots fun α _ => by simpa [Complex.ofReal_div] using hlim_sin (((f4ToU α ⬝ᵥ f4ToU a : ℤ) : ℝ) / 2)
  have hc0 : Filter.Tendsto (fun t : ℝ => f4WeylChar lam (t • vR)) (nhdsWithin 0 {0}ᶜ) (nhds (f4WeylChar lam 0)) := by
    have hcont : Continuous (fun t : ℝ => f4WeylChar lam (t • vR)) := (f4WeylChar_props lam).1.comp (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) • vR = 0 := zero_smul ℝ vR
    simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL := hc0.mul (hprod_lim f4Rho)
  have heq_fn : Set.EqOn (fun t : ℝ => f4WeylChar lam (t • vR) * ∏ α ∈ f4PosRoots, ((Real.sin ((((f4ToU α ⬝ᵥ f4ToU f4Rho : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (fun t : ℝ => ∏ α ∈ f4PosRoots, ((Real.sin ((((f4ToU α ⬝ᵥ f4ToU s : ℤ) : ℝ) / 2) * t) / t : ℂ))) ({0}ᶜ) := by
    intro t _
    have hmul := (f4WeylChar_props lam).2.2.2.2.2 (t • vR); rw [hsym t, f4_weylDenom_eq_trig, f4_weylDenom_eq_trig] at hmul
    have harg (b α : Fin 4 → ℤ) : (∑ i : Fin 4, (α i : ℝ) * ((t • fun k => ((f4Gram *ᵥ b) k : ℝ)) i)) / 2 = (((f4ToU α ⬝ᵥ f4ToU b : ℤ) : ℝ) / 2) * t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]; ring
    dsimp only [vR, vS] at hmul; simp_rw [harg] at hmul
    have hdiv (b : Fin 4 → ℤ) : (∏ α ∈ f4PosRoots, (Real.sin ((((f4ToU α ⬝ᵥ f4ToU b : ℤ) : ℝ) / 2) * t) : ℂ)) / (t : ℂ) ^ 24 =
        ∏ α ∈ f4PosRoots, ((Real.sin ((((f4ToU α ⬝ᵥ f4ToU b : ℤ) : ℝ) / 2) * t) / t : ℂ)) := by rw [Finset.prod_div_distrib, Finset.prod_const, f4_posRoots_cards_and_sum.2.2.1]
    have h2 : f4WeylChar lam (t • vR) * (∏ α ∈ f4PosRoots, (Real.sin ((((f4ToU α ⬝ᵥ f4ToU f4Rho : ℤ) : ℝ) / 2) * t) : ℂ)) =
        ∏ α ∈ f4PosRoots, (Real.sin ((((f4ToU α ⬝ᵥ f4ToU s : ℤ) : ℝ) / 2) * t) : ℂ) := by
      refine mul_left_cancel₀ (by norm_num : ((2 : ℂ) ^ 24) ≠ 0) ?_
      rw [← mul_assoc, mul_comm ((2 : ℂ) ^ 24), mul_assoc]; exact hmul
    dsimp only; rw [← hdiv f4Rho, ← hdiv s, ← mul_div_assoc, h2]
  have huniq := tendsto_nhds_unique (hL.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq_fn)) (hprod_lim s)
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, f4_posRoots_cards_and_sum.2.2.1] at huniq
  have hres := congrArg (· * (2 : ℂ) ^ 24) huniq; simp only [mul_div_assoc', div_mul_cancel₀ _ (by norm_num : ((2 : ℂ) ^ 24) ≠ 0)] at hres; exact hres

theorem f4WeylChar_zero_eq_of_div (lam : Fin 4 → ℕ) (d : ℕ)
    (hd : ∏ α ∈ f4PosRoots, f4ToU α ⬝ᵥ f4ToU (f4Rho + f4DomWeight lam) = (d : ℤ) * ∏ α ∈ f4PosRoots, f4Height α) :
    f4WeylChar lam 0 = (d : ℂ) := by
  have h := f4WeylChar_zero_mul_denom_prod lam
  have hpos : (∏ α ∈ f4PosRoots, (f4Height α : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα => Int.cast_ne_zero.mpr (ne_of_gt (f4_posRoots_cards_and_sum.2.2.2.2.2.1 α hα))
  have hnum : (∏ α ∈ f4PosRoots, ((f4ToU α ⬝ᵥ f4ToU (f4Rho + f4DomWeight lam) : ℤ) : ℂ)) = (d : ℂ) * ∏ α ∈ f4PosRoots, (f4Height α : ℂ) := by exact_mod_cast hd
  rw [hnum] at h; exact mul_right_cancel₀ hpos h

/-- Concrete fundamental `F₄` Weyl character matches, exact dimensions (`1, 26, 52, 273, 324, 1274`),
and exact tensor-product ring identities (`26²`, `Λ²(26) = 52 + 273`, `Sym²(26) = 1 + 26 + 324`). -/
theorem f4_fundamental_chars_and_tensor_ring (θ : Fin 4 → ℝ) :
    (f4WeylChar ![0, 0, 0, 0] θ = 1 ∧ f4WeylChar ![0, 0, 0, 1] θ = f4Char26 θ ∧ f4WeylChar ![1, 0, 0, 0] θ = f4Char52 θ) ∧
    (f4WeylChar ![0, 0, 0, 0] 0 = 1 ∧ f4WeylChar ![0, 0, 0, 1] 0 = 26 ∧ f4WeylChar ![1, 0, 0, 0] 0 = 52 ∧
      f4WeylChar ![0, 0, 1, 0] 0 = 273 ∧ f4WeylChar ![0, 0, 0, 2] 0 = 324 ∧ f4WeylChar ![0, 1, 0, 0] 0 = 1274) ∧
    (f4Char26 θ ^ 2 = 1 + f4Char26 θ + f4Char52 θ + f4WeylChar ![0, 0, 1, 0] θ + f4WeylChar ![0, 0, 0, 2] θ) ∧
    ((f4Char26 θ ^ 2 - f4Char26 (2 • θ)) / 2 = f4Char52 θ + f4WeylChar ![0, 0, 1, 0] θ) ∧
    ((f4Char26 θ ^ 2 + f4Char26 (2 • θ)) / 2 = 1 + f4Char26 θ + f4WeylChar ![0, 0, 0, 2] θ) := by
  have hC26 : Continuous f4Char26 := continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 4 c)
  have hC52 : Continuous f4Char52 := (continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 4 c)).add (continuous_finsetSum _ fun c _ => continuous_torusChar 4 c)
  have h1 (φ : Fin 4 → ℝ) : f4WeylChar ![0, 0, 0, 0] φ = 1 :=
    eq_of_f4WeylDenom_mul_eq (f4WeylChar_props _).1 continuous_const (fun x => by
      rw [mul_comm, (f4WeylChar_props _).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 0, 0] = f4Rho by decide, mul_one]; rfl) φ
  have h26 (φ : Fin 4 → ℝ) : f4WeylChar ![0, 0, 0, 1] φ = f4Char26 φ :=
    eq_of_f4WeylDenom_mul_eq (f4WeylChar_props _).1 hC26 (fun x => by
      rw [mul_comm, (f4WeylChar_props _).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 0, 1] = f4Shift26 by decide, (f4_weylAlt_identities x).2.1]; rfl) φ
  have h52 (φ : Fin 4 → ℝ) : f4WeylChar ![1, 0, 0, 0] φ = f4Char52 φ :=
    eq_of_f4WeylDenom_mul_eq (f4WeylChar_props _).1 hC52 (fun x => by
      rw [mul_comm, (f4WeylChar_props _).2.2.2.2.2, show f4Rho + f4DomWeight ![1, 0, 0, 0] = f4Shift52 by decide, (f4_weylAlt_identities x).2.2.1]; rfl) φ
  have hsq (φ : Fin 4 → ℝ) : f4Char26 φ ^ 2 = 1 + f4Char26 φ + f4Char52 φ + f4WeylChar ![0, 0, 1, 0] φ + f4WeylChar ![0, 0, 0, 2] φ :=
    eq_of_f4WeylDenom_mul_eq (f := fun x => f4Char26 x ^ 2) (g := fun x => 1 + f4Char26 x + f4Char52 x + f4WeylChar ![0, 0, 1, 0] x + f4WeylChar ![0, 0, 0, 2] x)
      (hC26.pow 2) ((((continuous_const.add hC26).add hC52).add (f4WeylChar_props _).1).add (f4WeylChar_props _).1) (fun x => by
      rw [sq, (f4_weylAlt_identities x).2.2.2, mul_add, mul_add, mul_add, mul_add, mul_one, (f4_weylAlt_identities x).2.1, (f4_weylAlt_identities x).2.2.1,
        mul_comm (f4WeylDenom x), (f4WeylChar_props ![0, 0, 1, 0]).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 1, 0] = f4Shift273 by decide,
        mul_comm (f4WeylDenom x), (f4WeylChar_props ![0, 0, 0, 2]).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 0, 2] = f4Shift324 by decide]; rfl) φ
  have hadams (φ : Fin 4 → ℝ) : f4Char26 (2 • φ) = 1 + f4Char26 φ - f4Char52 φ - f4WeylChar ![0, 0, 1, 0] φ + f4WeylChar ![0, 0, 0, 2] φ := by
    refine eq_of_f4WeylDenom_mul_eq (f := fun x => f4Char26 (2 • x)) (g := fun x => 1 + f4Char26 x - f4Char52 x - f4WeylChar ![0, 0, 1, 0] x + f4WeylChar ![0, 0, 0, 2] x)
      (hC26.comp (continuous_const_smul (2 : ℕ))) ((((continuous_const.add hC26).sub hC52).sub (f4WeylChar_props _).1).add (f4WeylChar_props _).1) (fun x => ?_) φ
    let S2 : Finset (Fin 4 → ℤ) := f4ShortRoots.image (fun c => (2 : ℤ) • c)
    have h2e (c : Fin 4 → ℤ) : torusChar 4 c (2 • x) = torusChar 4 ((2 : ℤ) • c) x := by
      unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_; congr 1; simp [Pi.smul_apply]; ring
    have hc2 : f4Char26 (2 • x) = 2 + ∑ d ∈ S2, torusChar 4 d x := by
      rw [f4Char26, Finset.sum_image (fun a _ b _ h => funext fun i => by have := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at this; omega)]; simp_rw [h2e]
    have hS2_inv (w : F4Weyl) (d : Fin 4 → ℤ) (hd : d ∈ S2) : w • d ∈ S2 := by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨w • c, (f4Weyl_maps_roots w).1 c hc, by change (2 : ℤ) • (w.val *ᵥ c) = w.val *ᵥ ((2 : ℤ) • c); rw [Matrix.mulVec_smul]⟩
    have hmul2 : f4WeylDenom x * (∑ d ∈ S2, torusChar 4 d x) = ∑ d ∈ S2, f4WeylAlt (f4Rho + d) x := by
      simpa [f4WeylDenom, f4WeylAlt] using weylAlt_mul_invariant_char f4CompactWeylData f4Rho S2 (fun _ => 1) hS2_inv (fun _ _ _ => rfl) x
    have hzero_orth {s : Fin 4 → ℤ} (h0 : ∃ α ∈ f4PosRoots, f4ToU α ⬝ᵥ f4ToU s = 0) : f4WeylAlt s x = 0 := by
      obtain ⟨w, hw_dom⟩ := f4_exists_dom_in_orbit s
      have hnotst : ¬ f4CompactWeylData.IsStrictDom (w • s) := fun hst => by
        obtain ⟨α, hα, hdot⟩ := h0
        have hwα : w • α ∈ f4ShortRoots ∨ w • α ∈ f4LongRoots := by
          rcases Finset.mem_union.mp hα with hs | hl
          · exact Or.inl ((f4Weyl_maps_roots w).1 α ((show f4PosShortRoots ⊆ f4ShortRoots by decide) hs))
          · exact Or.inr ((f4Weyl_maps_roots w).2 α ((show f4PosLongRoots ⊆ f4LongRoots by decide) hl))
        have hdot' : f4ToU (w • α) ⬝ᵥ f4ToU (w • s) = 0 := by rw [f4ToU_smul_dot, hdot]
        obtain ⟨lam, hlam⟩ := (f4_strictDom_iff_exists_domWeight _).mp hst
        have hpos_s : ∀ β ∈ f4ShortRoots, (∀ j : Fin 4, 0 ≤ f4ToU β ⬝ᵥ f4ToU (f4FundWeight j)) ∧ 0 < f4ToU β ⬝ᵥ f4ToU f4Rho ∨
            (∀ j : Fin 4, f4ToU β ⬝ᵥ f4ToU (f4FundWeight j) ≤ 0) ∧ f4ToU β ⬝ᵥ f4ToU f4Rho < 0 := by decide
        have hpos_l : ∀ β ∈ f4LongRoots, (∀ j : Fin 4, 0 ≤ f4ToU β ⬝ᵥ f4ToU (f4FundWeight j)) ∧ 0 < f4ToU β ⬝ᵥ f4ToU f4Rho ∨
            (∀ j : Fin 4, f4ToU β ⬝ᵥ f4ToU (f4FundWeight j) ≤ 0) ∧ f4ToU β ⬝ᵥ f4ToU f4Rho < 0 := by decide
        have hexp (β : Fin 4 → ℤ) : f4ToU β ⬝ᵥ f4ToU (f4Rho + f4DomWeight lam) =
            f4ToU β ⬝ᵥ f4ToU f4Rho + ∑ j : Fin 4, (lam j : ℤ) * (f4ToU β ⬝ᵥ f4ToU (f4FundWeight j)) := by
          simp only [f4DomWeight, f4ToU, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [hlam, hexp] at hdot'
        have hsign : (∀ j : Fin 4, 0 ≤ f4ToU (w • α) ⬝ᵥ f4ToU (f4FundWeight j)) ∧ 0 < f4ToU (w • α) ⬝ᵥ f4ToU f4Rho ∨
            (∀ j : Fin 4, f4ToU (w • α) ⬝ᵥ f4ToU (f4FundWeight j) ≤ 0) ∧ f4ToU (w • α) ⬝ᵥ f4ToU f4Rho < 0 :=
          hwα.elim (hpos_s _) (hpos_l _)
        rcases hsign with ⟨hnn, hp⟩ | ⟨hnp, hn'⟩
        · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (Int.natCast_nonneg (lam j)) (hnn j); omega
        · have := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (lam j)) (hnp j); omega
      obtain ⟨i, hi⟩ : ∃ i : Fin 4, f4SimpleCoroots i ⬝ᵥ (w • s) = 0 := by by_contra hall; push Not at hall; exact hnotst fun i => lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have h0' : f4AlgAlt (w • s) = 0 := f4AlgAlt_eq_zero_of_odd_fix (w := f4SimpleRefl i) (by rw [f4SimpleRefl_smul, hi, zero_smul, sub_zero]) (f4SimpleRefl_sign i)
      rw [f4AlgAlt_smul] at h0'; have h0s := congrArg ((f4WeylSign w : ℤ) • ·) h0'
      rw [smul_smul, f4_sign_sq, one_smul, smul_zero] at h0s; rw [← f4AlgEval_algAlt, h0s, map_zero]
    let reg5 : Finset (Fin 4 → ℤ) := {f4ToC ![4, 0, 0, 0], f4ToC ![2, 2, 2, 2], f4ToC ![2, 2, -2, 2], f4ToC ![2, -2, 2, -2], f4ToC ![-2, 2, 2, -2]}
    have hsum5 : ∑ d ∈ S2, f4WeylAlt (f4Rho + d) x = ∑ d ∈ reg5, f4WeylAlt (f4Rho + d) x :=
      (Finset.sum_subset (by decide) fun d hd hnr => hzero_orth ((show ∀ d ∈ S2, d ∉ reg5 → ∃ α ∈ f4PosRoots, f4ToU α ⬝ᵥ f4ToU (f4Rho + d) = 0 by decide) d hd hnr)).symm
    have h5eval : ∑ d ∈ reg5, f4WeylAlt (f4Rho + d) x = f4WeylAlt f4Shift324 x - f4WeylAlt f4Shift273 x - f4WeylAlt f4Shift52 x + f4WeylAlt f4Shift26 x - f4WeylAlt f4Rho x := by
      rw [show reg5 = insert (f4ToC ![4, 0, 0, 0]) (insert (f4ToC ![2, 2, 2, 2]) (insert (f4ToC ![2, 2, -2, 2]) (insert (f4ToC ![2, -2, 2, -2]) {f4ToC ![-2, 2, 2, -2]}))) from rfl]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha2 : f4WeylAlt (f4Rho + f4ToC ![2, 2, 2, 2]) x = -f4WeylAlt f4Shift273 x := by
        rw [show f4Rho + f4ToC ![2, 2, 2, 2] = f4SimpleRefl 3 • f4Shift273 by decide, ← f4AlgEval_algAlt, f4AlgAlt_smul, f4SimpleRefl_sign, f4AlgEval_smul, f4AlgEval_algAlt]; simp
      have ha3 : f4WeylAlt (f4Rho + f4ToC ![2, 2, -2, 2]) x = -f4WeylAlt f4Shift52 x := by
        rw [show f4Rho + f4ToC ![2, 2, -2, 2] = f4SimpleRefl 1 • f4Shift52 by decide, ← f4AlgEval_algAlt, f4AlgAlt_smul, f4SimpleRefl_sign, f4AlgEval_smul, f4AlgEval_algAlt]; simp
      have ha4 : f4WeylAlt (f4Rho + f4ToC ![2, -2, 2, -2]) x = f4WeylAlt f4Shift26 x := by
        rw [show f4Rho + f4ToC ![2, -2, 2, -2] = (f4SimpleRefl 0 * f4SimpleRefl 2) • f4Shift26 by decide, ← f4AlgEval_algAlt, f4AlgAlt_smul, map_mul, f4SimpleRefl_sign, f4SimpleRefl_sign]; simp [f4AlgEval_algAlt]
      have ha5 : f4WeylAlt (f4Rho + f4ToC ![-2, 2, 2, -2]) x = -f4WeylAlt f4Rho x := by
        rw [show f4Rho + f4ToC ![-2, 2, 2, -2] = (f4SimpleRefl 2 * f4SimpleRefl 3 * f4SimpleRefl 2) • f4Rho by decide, ← f4AlgEval_algAlt, f4AlgAlt_smul, map_mul, map_mul, f4SimpleRefl_sign, f4SimpleRefl_sign, f4AlgEval_smul, f4AlgEval_algAlt]; simp
      rw [show f4Rho + f4ToC ![4, 0, 0, 0] = f4Shift324 by decide, ha2, ha3, ha4, ha5]; ring
    rw [hc2, mul_add, hmul2, hsum5, h5eval, mul_add, mul_sub, mul_sub, mul_add, mul_one, (f4_weylAlt_identities x).2.1, (f4_weylAlt_identities x).2.2.1,
      mul_comm (f4WeylDenom x) (f4WeylChar ![0, 0, 1, 0] x), (f4WeylChar_props ![0, 0, 1, 0]).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 1, 0] = f4Shift273 by decide,
      mul_comm (f4WeylDenom x) (f4WeylChar ![0, 0, 0, 2] x), (f4WeylChar_props ![0, 0, 0, 2]).2.2.2.2.2, show f4Rho + f4DomWeight ![0, 0, 0, 2] = f4Shift324 by decide]
    simp only [f4WeylDenom, f4WeylAlt]; ring
  refine ⟨⟨h1 θ, h26 θ, h52 θ⟩,
    ⟨by rw [h1], by rw [h26, f4Char_dims.2.1], by rw [h52, f4Char_dims.2.2], f4WeylChar_zero_eq_of_div ![0, 0, 1, 0] 273 (by decide),
      f4WeylChar_zero_eq_of_div ![0, 0, 0, 2] 324 (by decide), f4WeylChar_zero_eq_of_div ![0, 1, 0, 0] 1274 (by decide)⟩,
    hsq θ, by linear_combination (hsq θ - hadams θ) / 2, by linear_combination (hsq θ + hadams θ) / 2⟩

/-! ### 3. Steinberg Polynomial Generation (`ℤ[P(F₄)]^{W(F₄)} = ℤ[χ₅₂, χ₁₂₇₄, χ₂₇₃, χ₂₆]`) & Character Subalgebra -/

def f4HasLeading (p : F4Alg) (μ : Fin 4 → ℤ) : Prop :=
  p.coeff μ = 1 ∧ ∀ c, p.coeff c ≠ 0 → c = μ ∨ f4Height c < f4Height μ

private lemma f4HasLeading_one : f4HasLeading 1 0 :=
  ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩

private lemma f4HasLeading_mul {p q : F4Alg} {a b : Fin 4 → ℤ} (hp : f4HasLeading p a) (hq : f4HasLeading q b) :
    f4HasLeading (p * q) (a + b) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [f4Alg_mul_coeff]
    have ha : a ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hp.1]; decide)
    have hb : b ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hq.1]; decide)
    rw [Finset.sum_eq_single a (fun x hx hxa => Finset.sum_eq_zero fun y hy => if_neg fun hxy => by
        have h1 := (hp.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxa
        have h2 : f4Height y ≤ f4Height b := by rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
        have h3 := congrArg f4Height hxy; rw [f4Height_add, f4Height_add] at h3; omega) (fun h => (h ha).elim),
      Finset.sum_eq_single b (fun y _ hyb => if_neg fun hxy => hyb (add_left_cancel hxy)) (fun h => (h hb).elim), if_pos rfl, hp.1, hq.1, mul_one]
  · rw [f4Alg_mul_coeff] at hz
    have hex : ∃ x ∈ p.coeff.support, ∃ y ∈ q.coeff.support, x + y = z := by
      by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, rfl⟩ := hex
    rcases hp.2 x (Finsupp.mem_support_iff.mp hx) with rfl | h1 <;> rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | h2 <;>
      first | exact Or.inl rfl | exact Or.inr (by rw [f4Height_add, f4Height_add]; omega)

private lemma f4HasLeading_pow {p : F4Alg} {a : Fin 4 → ℤ} (hp : f4HasLeading p a) (n : ℕ) : f4HasLeading (p ^ n) ((n : ℤ) • a) := by
  induction n with
  | zero => simpa using f4HasLeading_one
  | succ k ih => rw [pow_succ, show ((k + 1 : ℕ) : ℤ) • a = (k : ℤ) • a + a by push_cast; rw [add_smul, one_smul]]; exact f4HasLeading_mul ih hp

private lemma f4AlgAlt_hasLeading {s : Fin 4 → ℤ} (hs : f4CompactWeylData.IsStrictDom s) : f4HasLeading (f4AlgAlt s) s := by
  refine ⟨?_, fun c hc => ?_⟩
  · simp only [f4AlgAlt, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (1 : F4Weyl) (fun w _ hw => by
      have hne : w • s ≠ s := fun h => hw (f4_chamber_disjoint s s hs hs w h).2
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp only [f4AlgAlt, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hwc : w • s = c := by by_contra hne; exact hw (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero])
    rw [← hwc]; exact f4_dom_strict_max_height (fun i => le_of_lt (hs i)) w

/-- Every `f4WeylCharPoly λ` has unique highest-height leading term `f4DomWeight λ` with coefficient `1`. -/
theorem f4WeylCharPoly_hasLeading (lam : Fin 4 → ℕ) : f4HasLeading (f4WeylCharPoly lam) (f4DomWeight lam) := by
  have hD : f4HasLeading f4AlgDenom f4Rho := f4AlgAlt_hasLeading (by simpa [f4DomWeight] using f4_rho_add_domWeight_strictDom 0)
  have hA := f4AlgAlt_hasLeading (f4_rho_add_domWeight_strictDom lam); set P := f4WeylCharPoly lam
  have hmul : f4AlgDenom * P = f4AlgAlt (f4Rho + f4DomWeight lam) := f4AlgDenom_mul_weylCharPoly lam
  have hneP : P.coeff.support.Nonempty := f4Alg_support_nonempty fun h0 => by
    rw [h0, mul_zero] at hmul; have := congrArg (fun q : F4Alg => q.coeff (f4Rho + f4DomWeight lam)) hmul; rw [hA.1] at this; simp at this
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image P.coeff.support f4Height hneP
  have htop_eq (y : Fin 4 → ℤ) (hy : y ∈ P.coeff.support) (hym : f4Height y = f4Height y₀) : (f4AlgDenom * P).coeff (f4Rho + y) = P.coeff y := by
    rw [f4Alg_mul_coeff]; have hR : f4Rho ∈ f4AlgDenom.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hD.1]; decide)
    rw [Finset.sum_eq_single f4Rho (fun x hx hxr => Finset.sum_eq_zero fun y' hy' => if_neg fun hxy => by
        have h1 := (hD.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxr; have h2 := hmax y' hy'
        have h3 := congrArg f4Height hxy; rw [f4Height_add, f4Height_add] at h3; omega) (fun h => (h hR).elim),
      Finset.sum_eq_single y (fun y' _ hyy => if_neg fun hxy => hyy (add_left_cancel hxy)) (fun h => (h hy).elim), if_pos rfl, hD.1, one_mul]
  have hM_le : f4Height y₀ ≤ f4Height (f4DomWeight lam) := by
    have hne' : (f4AlgAlt (f4Rho + f4DomWeight lam)).coeff (f4Rho + y₀) ≠ 0 := by rw [← hmul, htop_eq y₀ hy₀ rfl]; exact Finsupp.mem_support_iff.mp hy₀
    rcases hA.2 _ hne' with heq | hlt
    · rw [add_left_cancel heq]
    · rw [f4Height_add, f4Height_add] at hlt; omega
  have hM_ge : f4Height (f4DomWeight lam) ≤ f4Height y₀ := by
    have hne' : (f4AlgDenom * P).coeff (f4Rho + f4DomWeight lam) ≠ 0 := by rw [hmul, hA.1]; decide
    rw [f4Alg_mul_coeff] at hne'
    have hex : ∃ x ∈ f4AlgDenom.coeff.support, ∃ y ∈ P.coeff.support, x + y = f4Rho + f4DomWeight lam := by
      by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have h1 : f4Height x ≤ f4Height f4Rho := by rcases hD.2 x (Finsupp.mem_support_iff.mp hx) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
    have h2 := hmax y hy; have h3 := congrArg f4Height hxy; rw [f4Height_add, f4Height_add] at h3; omega
  have hMeq : f4Height y₀ = f4Height (f4DomWeight lam) := le_antisymm hM_le hM_ge
  have huniq (y : Fin 4 → ℤ) (hy : y ∈ P.coeff.support) (hym : f4Height y = f4Height (f4DomWeight lam)) : y = f4DomWeight lam := by
    have hne' : (f4AlgAlt (f4Rho + f4DomWeight lam)).coeff (f4Rho + y) ≠ 0 := by rw [← hmul, htop_eq y hy (hym.trans hMeq.symm)]; exact Finsupp.mem_support_iff.mp hy
    rcases hA.2 _ hne' with heq | hlt
    · exact add_left_cancel heq
    · rw [f4Height_add, f4Height_add, hym] at hlt; omega
  refine ⟨by rw [← huniq y₀ hy₀ hMeq, ← htop_eq y₀ hy₀ rfl, huniq y₀ hy₀ hMeq, hmul, hA.1], fun c hc => ?_⟩
  have hle := hmax c (Finsupp.mem_support_iff.mpr hc); rw [hMeq] at hle
  by_cases he : f4Height c = f4Height (f4DomWeight lam)
  · exact Or.inl (huniq c (Finsupp.mem_support_iff.mpr hc) he)
  · exact Or.inr (lt_of_le_of_ne hle he)

/-- **Steinberg Polynomial Generation Theorem for `F₄`:** every `W(F₄)`-invariant element of `ℤ[P(F₄)]`
lies in the `ℤ`-subring generated by the `4` fundamental Weyl characters `(χ₅₂, χ₁₂₇₄, χ₂₇₃, χ₂₆)`,
and simultaneously in the `ℤ`-linear span of `{f4WeylCharPoly λ | λ : Fin 4 → ℕ}`. -/
def f4FundCharPoly (i : Fin 4) : F4Alg := f4WeylCharPoly (Pi.single i 1)
def f4FundMonomial (lam : Fin 4 → ℕ) : F4Alg := ∏ i : Fin 4, f4FundCharPoly i ^ lam i

private lemma f4_max_height_nn_of_weylInv {p : F4Alg} (hp : ∀ w : F4Weyl, f4AlgAct w p = p) {ν : Fin 4 → ℤ}
    (hν : ν ∈ p.coeff.support) (hmax : ∀ c ∈ p.coeff.support, f4Height c ≤ f4Height ν) : 0 ≤ f4Height ν := by
  have hneg : -ν ∈ p.coeff.support := Finsupp.mem_support_iff.mpr <| by
    have h1 := congrArg (fun q : F4Alg => q.coeff (-ν)) (hp f4NegWeyl)
    rw [f4AlgAct_coeff, show f4NegWeyl⁻¹ = f4NegWeyl from inv_eq_of_mul_eq_one_left (by decide), f4NegWeyl_smul, neg_neg] at h1
    rw [← h1]; exact Finsupp.mem_support_iff.mp hν
  have := hmax (-ν) hneg; rw [f4Height_neg] at this; omega

private lemma f4_weylInv_decomp_gen {S : AddSubgroup F4Alg} (hG : ∀ lam : Fin 4 → ℕ, ∃ g ∈ S, (∀ w, f4AlgAct w g = g) ∧ f4HasLeading g (f4DomWeight lam))
    {p : F4Alg} (hinv : ∀ w : F4Weyl, f4AlgAct w p = p) : p ∈ S := by
  have hmeasure : ∀ (m : ℕ × ℕ) (p : F4Alg), (∀ w : F4Weyl, f4AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, f4Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => f4Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S := fun m =>
    WellFounded.induction (C := fun m : ℕ × ℕ => ∀ p : F4Alg, (∀ w : F4Weyl, f4AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, f4Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => f4Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) m fun ⟨M, K⟩ ih p hp hle hcard => by
      by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
      obtain ⟨ν, hν, hν_max⟩ := Finset.exists_max_image p.coeff.support f4Height (f4Alg_support_nonempty hp0)
      have hν_nn := f4_max_height_nn_of_weylInv hp hν hν_max
      have hν_dom : f4IsDom ν := fun i => by
        by_contra hlt; push Not at hlt
        have hsm : f4SimpleRefl i • ν ∈ p.coeff.support := Finsupp.mem_support_iff.mpr <| by
          have h1 := congrArg (fun q : F4Alg => q.coeff (f4SimpleRefl i • ν)) (hp (f4SimpleRefl i))
          rw [f4AlgAct_coeff, show (f4SimpleRefl i)⁻¹ = f4SimpleRefl i from inv_eq_of_mul_eq_one_left (f4SimpleRefl_mul_self i), ← mul_smul, f4SimpleRefl_mul_self, one_smul] at h1
          rw [← h1]; exact Finsupp.mem_support_iff.mp hν
        have hstep : f4Height (f4SimpleRefl i • ν) = f4Height ν - (f4SimpleCoroots i ⬝ᵥ ν) * f4Height (f4SimpleRoots i) := by
          rw [f4SimpleRefl_smul, sub_eq_add_neg, f4Height_add, f4Height_neg, f4Height_smul]; ring
        have hpos : 0 < f4Height (f4SimpleRoots i) := by fin_cases i <;> decide
        have := hν_max _ hsm; nlinarith
      let lam : Fin 4 → ℕ := fun i => (f4SimpleCoroots i ⬝ᵥ ν).toNat
      obtain ⟨g, hgS, hg_inv, hg_lead⟩ := hG lam; rw [← f4_eq_domWeight_of_isDom hν_dom] at hg_lead
      let p' : F4Alg := p - (p.coeff ν) • g
      have hp'_c (c : Fin 4 → ℤ) : p'.coeff c = p.coeff c - p.coeff ν * g.coeff c := by
        simp only [p', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hp'_inv (w : F4Weyl) : f4AlgAct w p' = p' := by simp only [p', map_sub, f4AlgAct_smul, hp w, hg_inv w]
      have hp'_sub : p'.coeff.support ⊆ p.coeff.support ∪ g.coeff.support := fun c hc => by
        by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hnot
        exact (Finsupp.mem_support_iff.mp hc) (by rw [hp'_c, hnot.1, hnot.2, mul_zero, sub_zero])
      have hν_not : ν ∉ p'.coeff.support := Finsupp.notMem_support_iff.mpr (by rw [hp'_c, hg_lead.1, mul_one, sub_self])
      have hle_M : f4Height ν ≤ (M : ℤ) := hle ν hν
      by_cases hltM : f4Height ν < (M : ℤ)
      · have hp'_mem := ih ((f4Height ν).toNat, p'.coeff.support.card) (Prod.Lex.left _ _ (show (f4Height ν).toNat < M by omega)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · have := hν_max c h1; omega
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) (Finset.card_le_card (Finset.filter_subset _ _))
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
      · have heqM : f4Height ν = (M : ℤ) := le_antisymm hle_M (not_lt.mp hltM)
        have hssub : (p'.coeff.support.filter fun c => f4Height c = (M : ℤ)) ⊂ (p.coeff.support.filter fun c => f4Height c = (M : ℤ)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => hν_not (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hν, heqM⟩)).1⟩
          obtain ⟨hc', hht⟩ := Finset.mem_filter.mp hc; have hne_ν : c ≠ ν := fun h => hν_not (h ▸ hc')
          have hg0 : g.coeff c = 0 := by by_contra hne; rcases hg_lead.2 c hne with he | hlt; exact hne_ν he; omega
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun hp0' => (Finsupp.mem_support_iff.mp hc') (by rw [hp'_c, hp0', hg0, mul_zero, sub_zero]), hht⟩
        have hp'_mem := ih (M, (p'.coeff.support.filter fun c => f4Height c = (M : ℤ)).card) (Prod.Lex.right _ (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · exact hle c h1
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) le_rfl
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
  by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image p.coeff.support f4Height (f4Alg_support_nonempty hp0)
  have hnn := f4_max_height_nn_of_weylInv hinv hc₀ hmax
  exact hmeasure ((f4Height c₀).toNat, p.coeff.support.card) p hinv (fun c hc => by have := hmax c hc; omega) (Finset.card_le_card (Finset.filter_subset _ _))

theorem f4_weylInv_mem_fund_subring {p : F4Alg} (hinv : ∀ w : F4Weyl, f4AlgAct w p = p) :
    p ∈ Subring.closure (Set.range f4FundCharPoly) := by
  let R := Subring.closure (Set.range f4FundCharPoly)
  refine f4_weylInv_decomp_gen (S := R.toAddSubgroup) (fun lam => ⟨f4FundMonomial lam, ?_, ?_, ?_⟩) hinv
  · change f4FundMonomial lam ∈ R; exact prod_mem fun i _ => pow_mem (Subring.subset_closure (show f4FundCharPoly i ∈ Set.range f4FundCharPoly from ⟨i, rfl⟩)) (lam i)
  · intro w; rw [f4FundMonomial, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, f4FundCharPoly, f4AlgAct_weylCharPoly]
  · have hlead (i : Fin 4) : f4HasLeading (f4FundCharPoly i ^ lam i) ((lam i : ℤ) • f4FundWeight i) := by
      have h0 : f4DomWeight (Pi.single i 1) = f4FundWeight i := by
        simp only [f4DomWeight]; rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      simpa [f4FundCharPoly, h0] using f4HasLeading_pow (f4WeylCharPoly_hasLeading (Pi.single i 1)) (lam i)
    rw [f4FundMonomial, f4DomWeight, Fin.prod_univ_four, Fin.sum_univ_four]
    exact f4HasLeading_mul (f4HasLeading_mul (f4HasLeading_mul (hlead 0) (hlead 1)) (hlead 2)) (hlead 3)

theorem f4_weylInv_mem_char_span {p : F4Alg} (hinv : ∀ w : F4Weyl, f4AlgAct w p = p) :
    p ∈ AddSubgroup.closure (Set.range f4WeylCharPoly) :=
  f4_weylInv_decomp_gen (S := AddSubgroup.closure (Set.range f4WeylCharPoly))
    (fun lam => ⟨f4WeylCharPoly lam, AddSubgroup.subset_closure ⟨lam, rfl⟩, fun w => f4AlgAct_weylCharPoly w lam, f4WeylCharPoly_hasLeading lam⟩) hinv

/-- The `ℝ`-linear span of `{fun θ => (f4WeylChar lam θ).re}` is a real subalgebra of `(Fin 4 → ℝ) → ℝ`. -/
def f4RealChar (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : ℝ := (f4WeylChar lam θ).re

theorem f4RealChar_eq_complex (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : (f4RealChar lam θ : ℂ) = f4WeylChar lam θ := by
  have hst := (f4WeylChar_props lam).2.2.1 θ
  exact Complex.ext rfl (by have him := congrArg Complex.im hst; simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at him ⊢; linarith)

theorem f4RealChar_mul_mem_span (lam mu : Fin 4 → ℕ) :
    (fun θ : Fin 4 → ℝ => f4RealChar lam θ * f4RealChar mu θ) ∈ Submodule.span ℝ (Set.range f4RealChar) := by
  have hinv (w : F4Weyl) : f4AlgAct w (f4WeylCharPoly lam * f4WeylCharPoly mu) = f4WeylCharPoly lam * f4WeylCharPoly mu := by
    rw [map_mul, f4AlgAct_weylCharPoly, f4AlgAct_weylCharPoly]
  have heval_span : ∀ q ∈ AddSubgroup.closure (Set.range f4WeylCharPoly),
      (fun θ : Fin 4 → ℝ => (f4AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range f4RealChar) := fun q hq =>
    AddSubgroup.closure_induction (p := fun q _ => (fun θ => (f4AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range f4RealChar))
      (by rintro _ ⟨ν, rfl⟩; exact Submodule.subset_span ⟨ν, rfl⟩)
      (by simp only [map_zero, Complex.zero_re]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by simp only [map_add, Complex.add_re]; exact Submodule.add_mem _ ha hb)
      (fun a _ ha => by simp only [map_neg, Complex.neg_re]; exact Submodule.neg_mem _ ha) hq
  have heq : (fun θ : Fin 4 → ℝ => f4RealChar lam θ * f4RealChar mu θ) = fun θ => (f4AlgEval θ (f4WeylCharPoly lam * f4WeylCharPoly mu)).re := funext fun θ => by
    rw [map_mul]; change f4RealChar lam θ * f4RealChar mu θ = (f4WeylChar lam θ * f4WeylChar mu θ).re
    rw [← f4RealChar_eq_complex lam θ, ← f4RealChar_eq_complex mu θ, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [heq]; exact heval_span _ (f4_weylInv_mem_char_span hinv)

end
end EverythingIsALie.CompactLie.F4Chars
