/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU3Characters

/-!
# Compact `SU(3)` Pieri Rules and Clebsch–Gordan Decompositions

Establishes exact character formulas and tensor-product decompositions for compact `SU(3)` on the
maximal torus `T² ⊂ SU(3)` directly from `su3_compact_weyl_character_formula` and
`su3_weyl_character_orthogonality`:
1. Explicit fundamental (`3`), antifundamental (`3̄`), and trivial (`1`) character formulas on `T²`.
2. All-`(p, q)` Pieri rules for `V(p, q) ⊗ 3` and `V(p, q) ⊗ 3̄`.
3. Classic QCD tensor decompositions `3 ⊗ 3 = 6 ⊕ 3̄`, `3 ⊗ 3̄ = 8 ⊕ 1`,
   `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`, and `8 ⊗ 8 = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1`.
4. Exact 2D Weyl-measure multiplicity extraction via `su3_weyl_character_orthogonality`.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open EverythingIsALie.Lie.SL3AllIrredsBridge
noncomputable section

private abbrev su3Char (p q : ℕ) (θ₁ θ₂ : ℝ) : ℂ := groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂)

/-! ### 1. Continuity on `T²` and Weyl-Denominator Cancellation -/

private lemma continuous_su3TorusDiag (i : Fin 3) : Continuous (fun t : ℝ × ℝ => su3TorusDiag t.1 t.2 i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).mul continuous_const).neg)
private lemma continuous_su3WeylDenom : Continuous (fun t : ℝ × ℝ => su3WeylDenom t.1 t.2) :=
  (((continuous_su3TorusDiag 0).sub (continuous_su3TorusDiag 1)).mul
    ((continuous_su3TorusDiag 0).sub (continuous_su3TorusDiag 2))).mul ((continuous_su3TorusDiag 1).sub (continuous_su3TorusDiag 2))
private def harmonicIncl : (p q : ℕ) → SL3Harmonic p q →ₗ[ℂ] BiPolySub p q
  | 0, _ => LinearMap.id | _ + 1, 0 => LinearMap.id
  | _ + 1, _ + 1 => { toFun := fun P => ⟨P.1, P.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private lemma harmonicIncl_injective (p q : ℕ) : Function.Injective (harmonicIncl p q) := by
  cases p with | zero => exact Function.injective_id | succ p' => cases q with | zero => exact Function.injective_id | succ q' => exact fun _ _ h => Subtype.ext (congrArg (fun X : BiPolySub (p' + 1) (q' + 1) => X.1) h)
private lemma harmonicIncl_torus (p q : ℕ) (θ₁ θ₂ : ℝ) (v : SL3Harmonic p q) :
    harmonicIncl p q (su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) v) = biPolyTorusOp p q (su3TorusDiag θ₁ θ₂) (harmonicIncl p q v) := by
  rw [su3GroupHarmonicRep_torus_eq]; cases p with | zero => rfl | succ _ => cases q with | zero => rfl | succ _ => rfl

/-- The character `χ_{p,q}(su3Torus θ₁ θ₂)` is jointly continuous in `(θ₁, θ₂) ∈ ℝ × ℝ`. -/
theorem continuous_su3Char (p q : ℕ) :
    Continuous (fun t : ℝ × ℝ => groupChar (su3GroupHarmonicRep p q) (su3Torus t.1 t.2)) := by
  let φ : SL3Harmonic p q →ₗ[ℂ] ((Mon3 p × Mon3 q) → ℂ) := (biPolyEquiv p q).toLinearMap ∘ₗ harmonicIncl p q
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ((biPolyEquiv p q).injective.comp (harmonicIncl_injective p q)))
  let D (θ₁ θ₂ : ℝ) : Module.End ℂ ((Mon3 p × Mon3 q) → ℂ) :=
    (biPolyEquiv p q).toLinearMap ∘ₗ biPolyTorusOp p q (su3TorusDiag θ₁ θ₂) ∘ₗ (biPolyEquiv p q).symm.toLinearMap
  have hcomm (θ₁ θ₂ : ℝ) : φ ∘ₗ su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) = D θ₁ θ₂ ∘ₗ φ := LinearMap.ext fun v => by
    change biPolyEquiv p q (harmonicIncl p q (su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) v)) =
      biPolyEquiv p q (biPolyTorusOp p q (su3TorusDiag θ₁ θ₂) ((biPolyEquiv p q).symm (biPolyEquiv p q (harmonicIncl p q v))))
    rw [LinearEquiv.symm_apply_apply, harmonicIncl_torus]
  have htr (θ₁ θ₂ : ℝ) : groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) =
      ∑ ab : Mon3 p × Mon3 q, D θ₁ θ₂ ((φ ∘ₗ ψ) (Pi.single ab 1)) ab := by
    change LinearMap.trace ℂ (SL3Harmonic p q) (su3GroupHarmonicRep p q (su3Torus θ₁ θ₂)) = _
    rw [← LinearMap.id_comp (su3GroupHarmonicRep p q (su3Torus θ₁ θ₂)), ← hψ, LinearMap.comp_assoc, hcomm θ₁ θ₂]
    have hcc : LinearMap.trace ℂ (SL3Harmonic p q) (ψ ∘ₗ (D θ₁ θ₂ ∘ₗ φ)) =
        LinearMap.trace ℂ ((Mon3 p × Mon3 q) → ℂ) ((D θ₁ θ₂ ∘ₗ φ) ∘ₗ ψ) :=
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ _ _) ψ) (D θ₁ θ₂ ∘ₗ φ)
    rw [hcc, LinearMap.comp_assoc, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Mon3 p × Mon3 q))]
    exact Finset.sum_congr rfl fun ab _ => by simp
  have hD (θ₁ θ₂ : ℝ) (f : (Mon3 p × Mon3 q) → ℂ) (ab : Mon3 p × Mon3 q) :
      D θ₁ θ₂ f ab = ((su3TorusDiag θ₁ θ₂ 0 ^ (ab.1.1 0).1 * su3TorusDiag θ₁ θ₂ 1 ^ (ab.1.1 1).1 * su3TorusDiag θ₁ θ₂ 2 ^ (ab.1.1 2).1) *
        ((su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2) ^ (ab.2.1 0).1 * (su3TorusDiag θ₁ θ₂ 2 * su3TorusDiag θ₁ θ₂ 0) ^ (ab.2.1 1).1 *
          (su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1) ^ (ab.2.1 2).1)) * f ab := by
    simp only [D, biPolyTorusOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]; rfl
  rw [show (fun t : ℝ × ℝ => groupChar (su3GroupHarmonicRep p q) (su3Torus t.1 t.2)) =
      fun t : ℝ × ℝ => ∑ ab : Mon3 p × Mon3 q,
        ((su3TorusDiag t.1 t.2 0 ^ (ab.1.1 0).1 * su3TorusDiag t.1 t.2 1 ^ (ab.1.1 1).1 * su3TorusDiag t.1 t.2 2 ^ (ab.1.1 2).1) *
          ((su3TorusDiag t.1 t.2 1 * su3TorusDiag t.1 t.2 2) ^ (ab.2.1 0).1 * (su3TorusDiag t.1 t.2 2 * su3TorusDiag t.1 t.2 0) ^ (ab.2.1 1).1 *
            (su3TorusDiag t.1 t.2 0 * su3TorusDiag t.1 t.2 1) ^ (ab.2.1 2).1)) * ((φ ∘ₗ ψ) (Pi.single ab 1) ab) from
    funext fun t => by rw [htr]; exact Finset.sum_congr rfl fun ab _ => hD t.1 t.2 _ ab]
  refine continuous_finsetSum _ fun ab _ => Continuous.mul ?_ continuous_const
  exact ((((continuous_su3TorusDiag 0).pow _).mul ((continuous_su3TorusDiag 1).pow _)).mul ((continuous_su3TorusDiag 2).pow _)).mul
    (((((continuous_su3TorusDiag 1).mul (continuous_su3TorusDiag 2)).pow _).mul (((continuous_su3TorusDiag 2).mul (continuous_su3TorusDiag 0)).pow _)).mul
      (((continuous_su3TorusDiag 0).mul (continuous_su3TorusDiag 1)).pow _))

private lemma exp_real_mul_I_ne_one {x : ℝ} (hx0 : x ≠ 0) (hxb : |x| < 2 * Real.pi) :
    Complex.exp ((x : ℂ) * Complex.I) ≠ 1 := by
  intro h; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have him : x = (m : ℝ) * (2 * Real.pi) := by simpa [mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.im hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (fun h0 => hx0 (by simp [h0] at him; exact him))
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hge : 2 * Real.pi ≤ |x| := by rw [him, abs_mul, abs_of_pos hpi]; nlinarith
  linarith

private lemma exists_small_weylDenom_ne_zero (θ₁ θ₂ : ℝ) (n : ℕ) :
    ∃ k : Fin 4, su3WeylDenom (θ₁ + ((k.1 + 1 : ℕ) : ℝ) / (5 * ((n : ℝ) + 1)))
      (θ₂ + 2 * (((k.1 + 1 : ℕ) : ℝ) / (5 * ((n : ℝ) + 1)))) ≠ 0 := by
  let t : Fin 4 → ℝ := fun k => ((k.1 + 1 : ℕ) : ℝ) / (5 * ((n : ℝ) + 1))
  by_contra hall; push Not at hall
  let x (k : Fin 4) := su3TorusDiag (θ₁ + t k) (θ₂ + 2 * t k)
  let tag : Fin 4 → Fin 3 := fun k => if x k 0 = x k 1 then 0 else if x k 0 = x k 2 then 1 else 2
  obtain ⟨a, b, hab, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
  have hdt_ne : t a - t b ≠ 0 := fun h0 => hab (Fin.ext (by
    have h1 : a.1 + 1 = b.1 + 1 := by exact_mod_cast (div_left_inj' (by positivity : (5 * ((n : ℝ) + 1)) ≠ 0)).mp (sub_eq_zero.mp h0)
    omega))
  have hdt_le : |t a - t b| ≤ 3 / 5 := by
    have hden : (0 : ℝ) < 5 * ((n : ℝ) + 1) := by positivity
    have hnum : |((a.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ)| ≤ 3 := abs_le.mpr
      ⟨by push_cast; linarith [show (b.1 : ℝ) ≤ 3 by exact_mod_cast Nat.le_of_lt_succ b.2, Nat.cast_nonneg (α := ℝ) a.1],
       by push_cast; linarith [show (a.1 : ℝ) ≤ 3 by exact_mod_cast Nat.le_of_lt_succ a.2, Nat.cast_nonneg (α := ℝ) b.1]⟩
    rw [show t a - t b = (((a.1 + 1 : ℕ) : ℝ) - ((b.1 + 1 : ℕ) : ℝ)) / (5 * ((n : ℝ) + 1)) by dsimp only [t]; ring,
      abs_div, abs_of_pos hden, div_le_iff₀ hden]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hkill (c : ℝ) (hc0 : c ≠ 0) (hc5 : |c| ≤ 5) (α : ℝ)
      (h1 : Complex.exp (((α + c * t a : ℝ) : ℂ) * Complex.I) = 1) (h2 : Complex.exp (((α + c * t b : ℝ) : ℂ) * Complex.I) = 1) : False := by
    have hmul : Complex.exp (((c * (t a - t b) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((c * (t a - t b) : ℝ) : ℂ) * Complex.I) = (((α + c * t a : ℝ) : ℂ) * Complex.I) - (((α + c * t b : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_sub, h1, h2, div_one]
    have hlt : |c * (t a - t b)| < 2 * Real.pi := by
      rw [abs_mul]; have h3 : |c| * |t a - t b| ≤ 5 * (3 / 5) := mul_le_mul hc5 hdt_le (abs_nonneg _) (by norm_num)
      linarith [Real.two_le_pi]
    exact exp_real_mul_I_ne_one (mul_ne_zero hc0 hdt_ne) hlt hmul
  have hexp_eq {u v : ℝ} (huv : Complex.exp ((u : ℂ) * Complex.I) = Complex.exp ((v : ℂ) * Complex.I)) :
      Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((u - v : ℝ) : ℂ) * Complex.I) = (u : ℂ) * Complex.I - (v : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, huv, div_self (Complex.exp_ne_zero _)]
  have hcase (k : Fin 4) : (tag k = 0 ∧ x k 0 = x k 1) ∨ (tag k = 1 ∧ x k 0 = x k 2) ∨ (tag k = 2 ∧ x k 1 = x k 2) := by
    have hfac : x k 0 = x k 1 ∨ x k 0 = x k 2 ∨ x k 1 = x k 2 := by
      have hk := hall k; unfold su3WeylDenom at hk
      exact (mul_eq_zero.mp hk).elim (fun h01 => (mul_eq_zero.mp h01).elim (fun h0 => Or.inl (sub_eq_zero.mp h0))
        (fun h1 => Or.inr (Or.inl (sub_eq_zero.mp h1)))) (fun h12 => Or.inr (Or.inr (sub_eq_zero.mp h12)))
    dsimp only [tag]; split_ifs with h1 h2; · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr (Or.inl ⟨rfl, h2⟩)
    · exact Or.inr (Or.inr ⟨rfl, (hfac.resolve_left h1).resolve_left h2⟩)
  have hx2 (k : Fin 4) : x k 2 = Complex.exp (((-((θ₁ + t k) + (θ₂ + 2 * t k)) : ℝ) : ℂ) * Complex.I) := by
    simp only [x, su3TorusDiag, Matrix.cons_val]; congr 1; push_cast; ring
  rcases hcase a with ⟨ha, hae⟩ | ⟨ha, hae⟩ | ⟨ha, hae⟩ <;> rcases hcase b with ⟨hb, hbe⟩ | ⟨hb, hbe⟩ | ⟨hb, hbe⟩ <;>
    try (rw [ha, hb] at htag; exact absurd htag (by decide))
  · exact hkill (-1) (by norm_num) (by norm_num) (θ₁ - θ₂) (by convert hexp_eq hae using 2; push_cast; ring) (by convert hexp_eq hbe using 2; push_cast; ring)
  · rw [hx2] at hae hbe; exact hkill 4 (by norm_num) (by norm_num) (2 * θ₁ + θ₂) (by convert hexp_eq hae using 2; push_cast; ring) (by convert hexp_eq hbe using 2; push_cast; ring)
  · rw [hx2] at hae hbe; exact hkill 5 (by norm_num) (by norm_num) (θ₁ + 2 * θ₂) (by convert hexp_eq hae using 2; push_cast; ring) (by convert hexp_eq hbe using 2; push_cast; ring)

private lemma su3_eq_of_weylDenom_mul_eq {f g : ℝ → ℝ → ℂ}
    (hf : Continuous (fun t : ℝ × ℝ => f t.1 t.2)) (hg : Continuous (fun t : ℝ × ℝ => g t.1 t.2))
    (h : ∀ θ₁ θ₂ : ℝ, su3WeylDenom θ₁ θ₂ * f θ₁ θ₂ = su3WeylDenom θ₁ θ₂ * g θ₁ θ₂) (θ₁ θ₂ : ℝ) : f θ₁ θ₂ = g θ₁ θ₂ := by
  let u : ℕ → ℝ := fun n => (((exists_small_weylDenom_ne_zero θ₁ θ₂ n).choose.1 + 1 : ℕ) : ℝ) / (5 * ((n : ℝ) + 1))
  have heq (n : ℕ) : f (θ₁ + u n) (θ₂ + 2 * u n) = g (θ₁ + u n) (θ₂ + 2 * u n) :=
    mul_left_cancel₀ (exists_small_weylDenom_ne_zero θ₁ θ₂ n).choose_spec (h (θ₁ + u n) (θ₂ + 2 * u n))
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) :=
    squeeze_zero (g := fun n : ℕ => (4 : ℝ) / (5 * ((n : ℝ) + 1))) (fun n => by dsimp only [u]; positivity)
      (fun n => div_le_div_of_nonneg_right (by exact_mod_cast (exists_small_weylDenom_ne_zero θ₁ θ₂ n).choose.2) (by positivity))
      (by simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul ((4 : ℝ) / 5))
  have hpair : Filter.Tendsto (fun n : ℕ => (θ₁ + u n, θ₂ + 2 * u n)) Filter.atTop (nhds (θ₁, θ₂)) := by
    rw [nhds_prod_eq]; simpa using (tendsto_const_nhds.add hu0).prodMk (tendsto_const_nhds.add (hu0.const_mul 2))
  exact tendsto_nhds_unique ((hf.tendsto (θ₁, θ₂)).comp hpair) (((hg.tendsto (θ₁, θ₂)).comp hpair).congr fun n => (heq n).symm)

/-! ### 2. Fundamental, Antifundamental, and Trivial Characters on `T²` -/

private lemma su3WeylAlt_expanded (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3WeylAlt p q θ₁ θ₂ =
      su3TorusDiag θ₁ θ₂ 0 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 1 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 2 ^ (q + 1)) +
      su3TorusDiag θ₁ θ₂ 1 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 2 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 0 ^ (q + 1)) +
      su3TorusDiag θ₁ θ₂ 2 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 0 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 1 ^ (q + 1)) := by
  rw [← su3_compact_weyl_character_formula, groupChar, su3GroupHarmonicRep_torus_eq, su3WeylDenom]
  exact sl3Harmonic_weyl_character p q (su3TorusDiag θ₁ θ₂) (su3TorusDiag_prod θ₁ θ₂)

/-- Trivial character on `T²`: `χ_{0,0}(θ₁, θ₂) = 1`. -/
theorem su3_char_triv (θ₁ θ₂ : ℝ) : groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂) = 1 :=
  su3_eq_of_weylDenom_mul_eq (f := su3Char 0 0) (g := fun _ _ => 1) (continuous_su3Char 0 0) continuous_const
    (fun a b => by rw [su3_compact_weyl_character_formula, su3WeylAlt_expanded]; unfold su3WeylDenom; ring) θ₁ θ₂

/-- **Fundamental character formula on `T²`:** `χ_{1,0}(θ₁, θ₂) = e^{iθ₁} + e^{iθ₂} + e^{-i(θ₁+θ₂)}`. -/
theorem su3_char_fund (θ₁ θ₂ : ℝ) :
    groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) + Complex.exp ((θ₂ : ℂ) * Complex.I) + Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) :=
  su3_eq_of_weylDenom_mul_eq (f := su3Char 1 0) (g := fun a b => su3TorusDiag a b 0 + su3TorusDiag a b 1 + su3TorusDiag a b 2)
    (continuous_su3Char 1 0) (((continuous_su3TorusDiag 0).add (continuous_su3TorusDiag 1)).add (continuous_su3TorusDiag 2))
    (fun a b => by rw [su3_compact_weyl_character_formula, su3WeylAlt_expanded]; unfold su3WeylDenom; ring) θ₁ θ₂

/-- **Antifundamental character formula on `T²`:** `χ_{0,1}(θ₁, θ₂) = e^{-iθ₁} + e^{-iθ₂} + e^{i(θ₁+θ₂)}`. -/
theorem su3_char_antifund (θ₁ θ₂ : ℝ) :
    groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) =
      Complex.exp (-((θ₁ : ℂ) * Complex.I)) + Complex.exp (-((θ₂ : ℂ) * Complex.I)) + Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) := by
  have hsum (a b : ℝ) :
      su3TorusDiag a b 1 * su3TorusDiag a b 2 + su3TorusDiag a b 2 * su3TorusDiag a b 0 + su3TorusDiag a b 0 * su3TorusDiag a b 1 =
        Complex.exp (-((a : ℂ) * Complex.I)) + Complex.exp (-((b : ℂ) * Complex.I)) + Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by
    simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← Complex.exp_add]
    congr 1; · congr 1 <;> (congr 1; push_cast; ring)
    · congr 1; push_cast; ring
  rw [← hsum]
  exact su3_eq_of_weylDenom_mul_eq (f := su3Char 0 1)
    (g := fun a b => su3TorusDiag a b 1 * su3TorusDiag a b 2 + su3TorusDiag a b 2 * su3TorusDiag a b 0 + su3TorusDiag a b 0 * su3TorusDiag a b 1)
    (continuous_su3Char 0 1) ((((continuous_su3TorusDiag 1).mul (continuous_su3TorusDiag 2)).add
      ((continuous_su3TorusDiag 2).mul (continuous_su3TorusDiag 0))).add ((continuous_su3TorusDiag 0).mul (continuous_su3TorusDiag 1)))
    (fun a b => by rw [su3_compact_weyl_character_formula, su3WeylAlt_expanded]; unfold su3WeylDenom; ring) θ₁ θ₂

/-! ### 3. All-`(p, q)` Compact `SU(3)` Pieri Rules -/

private def su3Alt (a b : ℕ) (x₀ x₁ x₂ : ℂ) : ℂ :=
  x₀ ^ a * (x₁ ^ b - x₂ ^ b) + x₁ ^ a * (x₂ ^ b - x₀ ^ b) + x₂ ^ a * (x₀ ^ b - x₁ ^ b)
private lemma su3Alt_diag (k : ℕ) (x₀ x₁ x₂ : ℂ) : su3Alt k k x₀ x₁ x₂ = 0 := by unfold su3Alt; ring
private lemma su3Alt_zero (k : ℕ) (x₀ x₁ x₂ : ℂ) : su3Alt k 0 x₀ x₁ x₂ = 0 := by unfold su3Alt; simp
private lemma su3Alt_mul_fund (a b : ℕ) (x₀ x₁ x₂ : ℂ) (hx : x₀ * x₁ * x₂ = 1) :
    su3Alt (a + 1) (b + 1) x₀ x₁ x₂ * (x₀ + x₁ + x₂) =
      su3Alt (a + 2) (b + 1) x₀ x₁ x₂ + su3Alt (a + 1) (b + 2) x₀ x₁ x₂ + su3Alt a b x₀ x₁ x₂ := by
  unfold su3Alt; linear_combination (x₀ ^ a * (x₁ ^ b - x₂ ^ b) + x₁ ^ a * (x₂ ^ b - x₀ ^ b) + x₂ ^ a * (x₀ ^ b - x₁ ^ b)) * hx
private lemma su3Alt_mul_antifund (a b : ℕ) (x₀ x₁ x₂ : ℂ) (hx : x₀ * x₁ * x₂ = 1) :
    su3Alt (a + 1) (b + 1) x₀ x₁ x₂ * (x₁ * x₂ + x₂ * x₀ + x₀ * x₁) =
      su3Alt (a + 2) (b + 2) x₀ x₁ x₂ + su3Alt (a + 1) b x₀ x₁ x₂ + su3Alt a (b + 1) x₀ x₁ x₂ := by
  unfold su3Alt
  linear_combination (x₀ ^ (a + 1) * (x₁ ^ b - x₂ ^ b) + x₁ ^ (a + 1) * (x₂ ^ b - x₀ ^ b) + x₂ ^ (a + 1) * (x₀ ^ b - x₁ ^ b) +
    x₀ ^ a * (x₁ ^ (b + 1) - x₂ ^ (b + 1)) + x₁ ^ a * (x₂ ^ (b + 1) - x₀ ^ (b + 1)) + x₂ ^ a * (x₀ ^ (b + 1) - x₁ ^ (b + 1))) * hx

/-- **All-`(p, q)` Compact `SU(3)` Fundamental Pieri Rule:**
`χ_{p,q} · χ_{1,0} = χ_{p+1,q} + [p ≥ 1] χ_{p-1,q+1} + [q ≥ 1] χ_{p,q-1}` on `T²`. -/
theorem su3_pieri_fund (p q : ℕ) (θ₁ θ₂ : ℝ) :
    groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) =
      groupChar (su3GroupHarmonicRep (p + 1) q) (su3Torus θ₁ θ₂) +
      (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) (q + 1)) (su3Torus θ₁ θ₂) else 0) +
      (if 1 ≤ q then groupChar (su3GroupHarmonicRep p (q - 1)) (su3Torus θ₁ θ₂) else 0) := by
  let g : ℝ → ℝ → ℂ := fun a b => su3Char (p + 1) q a b +
    (if 1 ≤ p then su3Char (p - 1) (q + 1) a b else 0) + (if 1 ≤ q then su3Char p (q - 1) a b else 0)
  have hcontR : Continuous (fun t : ℝ × ℝ => g t.1 t.2) :=
    ((continuous_su3Char (p + 1) q).add (by split_ifs; exacts [continuous_su3Char _ _, continuous_const])).add
      (by split_ifs; exacts [continuous_su3Char _ _, continuous_const])
  refine su3_eq_of_weylDenom_mul_eq (f := fun a b => su3Char p q a b * su3Char 1 0 a b) (g := g)
    ((continuous_su3Char p q).mul (continuous_su3Char 1 0)) hcontR (fun a b => ?_) θ₁ θ₂
  dsimp only [g, su3Char]; rw [← mul_assoc, su3_compact_weyl_character_formula, su3_char_fund]
  change su3WeylAlt p q a b * (su3TorusDiag a b 0 + su3TorusDiag a b 1 + su3TorusDiag a b 2) = _
  rw [mul_add (su3WeylDenom a b), mul_add (su3WeylDenom a b), su3_compact_weyl_character_formula]
  have hA (r s : ℕ) : su3WeylAlt r s a b = su3Alt (r + s + 2) (s + 1) (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) :=
    su3WeylAlt_expanded r s a b
  rw [hA p q, hA (p + 1) q, show p + q + 2 = p + q + 1 + 1 by omega,
    su3Alt_mul_fund (p + q + 1) q _ _ _ (su3TorusDiag_prod a b), show p + 1 + q + 2 = p + q + 1 + 2 by omega]
  have hpT : su3WeylDenom a b * (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) (q + 1)) (su3Torus a b) else 0) =
      su3Alt (p + q + 1 + 1) (q + 2) (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) := by
    by_cases hp : 1 ≤ p
    · rw [if_pos hp, su3_compact_weyl_character_formula, hA]; congr 1; omega
    · rw [show p = 0 by omega]; simp [su3Alt_diag]
  have hqT : su3WeylDenom a b * (if 1 ≤ q then groupChar (su3GroupHarmonicRep p (q - 1)) (su3Torus a b) else 0) =
      su3Alt (p + q + 1) q (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) := by
    by_cases hq : 1 ≤ q
    · rw [if_pos hq, su3_compact_weyl_character_formula, hA]; congr 1 <;> omega
    · rw [show q = 0 by omega]; simp [su3Alt_zero]
  rw [hpT, hqT]

/-- **All-`(p, q)` Compact `SU(3)` Antifundamental Pieri Rule:**
`χ_{p,q} · χ_{0,1} = χ_{p,q+1} + [q ≥ 1] χ_{p+1,q-1} + [p ≥ 1] χ_{p-1,q}` on `T²`. -/
theorem su3_pieri_antifund (p q : ℕ) (θ₁ θ₂ : ℝ) :
    groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) =
      groupChar (su3GroupHarmonicRep p (q + 1)) (su3Torus θ₁ θ₂) +
      (if 1 ≤ q then groupChar (su3GroupHarmonicRep (p + 1) (q - 1)) (su3Torus θ₁ θ₂) else 0) +
      (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) q) (su3Torus θ₁ θ₂) else 0) := by
  let g : ℝ → ℝ → ℂ := fun a b => su3Char p (q + 1) a b +
    (if 1 ≤ q then su3Char (p + 1) (q - 1) a b else 0) + (if 1 ≤ p then su3Char (p - 1) q a b else 0)
  have hcontR : Continuous (fun t : ℝ × ℝ => g t.1 t.2) :=
    ((continuous_su3Char p (q + 1)).add (by split_ifs; exacts [continuous_su3Char _ _, continuous_const])).add
      (by split_ifs; exacts [continuous_su3Char _ _, continuous_const])
  refine su3_eq_of_weylDenom_mul_eq (f := fun a b => su3Char p q a b * su3Char 0 1 a b) (g := g)
    ((continuous_su3Char p q).mul (continuous_su3Char 0 1)) hcontR (fun a b => ?_) θ₁ θ₂
  dsimp only [g, su3Char]
  have hanti : groupChar (su3GroupHarmonicRep 0 1) (su3Torus a b) =
      su3TorusDiag a b 1 * su3TorusDiag a b 2 + su3TorusDiag a b 2 * su3TorusDiag a b 0 + su3TorusDiag a b 0 * su3TorusDiag a b 1 := by
    rw [su3_char_antifund]; simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← Complex.exp_add]
    congr 1; · congr 1 <;> (congr 1; push_cast; ring)
    · congr 1; push_cast; ring
  rw [← mul_assoc, su3_compact_weyl_character_formula, hanti, mul_add (su3WeylDenom a b), mul_add (su3WeylDenom a b), su3_compact_weyl_character_formula]
  have hA (r s : ℕ) : su3WeylAlt r s a b = su3Alt (r + s + 2) (s + 1) (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) :=
    su3WeylAlt_expanded r s a b
  rw [hA p q, hA p (q + 1), show p + q + 2 = p + q + 1 + 1 by omega,
    su3Alt_mul_antifund (p + q + 1) q _ _ _ (su3TorusDiag_prod a b), show p + (q + 1) + 2 = p + q + 1 + 2 by omega]
  have hqT : su3WeylDenom a b * (if 1 ≤ q then groupChar (su3GroupHarmonicRep (p + 1) (q - 1)) (su3Torus a b) else 0) =
      su3Alt (p + q + 1 + 1) q (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) := by
    by_cases hq : 1 ≤ q
    · rw [if_pos hq, su3_compact_weyl_character_formula, hA]; congr 1 <;> omega
    · rw [show q = 0 by omega]; simp [su3Alt_zero]
  have hpT : su3WeylDenom a b * (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) q) (su3Torus a b) else 0) =
      su3Alt (p + q + 1) (q + 1) (su3TorusDiag a b 0) (su3TorusDiag a b 1) (su3TorusDiag a b 2) := by
    by_cases hp : 1 ≤ p
    · rw [if_pos hp, su3_compact_weyl_character_formula, hA]; congr 1; omega
    · rw [show p = 0 by omega]; simp [su3Alt_diag]
  rw [hqT, hpT]

/-! ### 4. Classic QCD & Particle Physics `SU(3)` Tensor Decompositions -/

/-- `3 ⊗ 3 = 6 ⊕ 3̄` on `T²` with exact dimension identity `3² = 6 + 3`. -/
theorem su3_3_tensor_3 :
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) ^ 2 =
      groupChar (su3GroupHarmonicRep 2 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂)) ∧
    (groupChar (su3GroupHarmonicRep 1 0) 1 ^ 2 = 9 ∧ groupChar (su3GroupHarmonicRep 2 0) 1 = 6 ∧ groupChar (su3GroupHarmonicRep 0 1) 1 = 3) :=
  ⟨fun θ₁ θ₂ => by rw [sq, su3_pieri_fund 1 0 θ₁ θ₂]; simp,
   ⟨by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num⟩⟩

/-- `3 ⊗ 3̄ = 8 ⊕ 1` on `T²` with exact dimension identity `3 · 3 = 8 + 1`. -/
theorem su3_3_tensor_3bar :
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) =
      groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (groupChar (su3GroupHarmonicRep 1 0) 1 * groupChar (su3GroupHarmonicRep 0 1) 1 = 9 ∧ groupChar (su3GroupHarmonicRep 1 1) 1 = 8 ∧
      groupChar (su3GroupHarmonicRep 0 0) 1 = 1) :=
  ⟨fun θ₁ θ₂ => by rw [su3_pieri_antifund 1 0 θ₁ θ₂]; simp,
   ⟨by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]⟩⟩

/-- Baryon decomposition `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1` on `T²` with exact dimension `27 = 10 + 8 + 8 + 1`. -/
theorem su3_baryon_3_tensor_3_tensor_3 :
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) ^ 3 =
      groupChar (su3GroupHarmonicRep 3 0) (su3Torus θ₁ θ₂) + 2 * groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) +
      groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (groupChar (su3GroupHarmonicRep 1 0) 1 ^ 3 = 27 ∧ groupChar (su3GroupHarmonicRep 3 0) 1 = 10 ∧
      groupChar (su3GroupHarmonicRep 1 1) 1 = 8 ∧ groupChar (su3GroupHarmonicRep 0 0) 1 = 1) := by
  refine ⟨fun θ₁ θ₂ => ?_, ⟨by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num,
    by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]⟩⟩
  have h20 := su3_pieri_fund 2 0 θ₁ θ₂; norm_num at h20
  have h01 := su3_pieri_fund 0 1 θ₁ θ₂; norm_num at h01
  linear_combination su3Char 1 0 θ₁ θ₂ * su3_3_tensor_3.1 θ₁ θ₂ + h20 + h01

/-- Gluon decomposition `8 ⊗ 8 = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1` on `T²` with exact dimension `64 = 27 + 10 + 10 + 8 + 8 + 1`. -/
theorem su3_gluon_8_tensor_8 :
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) ^ 2 =
      groupChar (su3GroupHarmonicRep 2 2) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 3 0) (su3Torus θ₁ θ₂) +
      groupChar (su3GroupHarmonicRep 0 3) (su3Torus θ₁ θ₂) + 2 * groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) +
      groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (groupChar (su3GroupHarmonicRep 1 1) 1 ^ 2 = 64 ∧ groupChar (su3GroupHarmonicRep 2 2) 1 = 27 ∧ groupChar (su3GroupHarmonicRep 3 0) 1 = 10 ∧
      groupChar (su3GroupHarmonicRep 0 3) 1 = 10 ∧ groupChar (su3GroupHarmonicRep 1 1) 1 = 8 ∧ groupChar (su3GroupHarmonicRep 0 0) 1 = 1) := by
  refine ⟨fun θ₁ θ₂ => ?_, ⟨by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num,
    by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]; norm_num,
    by simp [su3GroupHarmonicRep_char_one]; norm_num, by simp [su3GroupHarmonicRep_char_one]⟩⟩
  have h8 : su3Char 1 1 θ₁ θ₂ = su3Char 1 0 θ₁ θ₂ * su3Char 0 1 θ₁ θ₂ - 1 := by
    have := su3_3_tensor_3bar.1 θ₁ θ₂; rw [su3_char_triv] at this; linear_combination -this
  have h8_3 := su3_pieri_fund 1 1 θ₁ θ₂; norm_num at h8_3
  have h21 := su3_pieri_antifund 2 1 θ₁ θ₂; norm_num at h21
  have h02 := su3_pieri_antifund 0 2 θ₁ θ₂; norm_num at h02
  linear_combination su3Char 1 1 θ₁ θ₂ * h8 + h8_3 * su3Char 0 1 θ₁ θ₂ + h21 + h02 + su3_3_tensor_3bar.1 θ₁ θ₂

/-! ### 5. Exact 2D Weyl-Measure Orthogonality Multiplicity Extraction -/

private def su3WeylPair (f : ℝ → ℝ → ℂ) (r s : ℕ) : ℂ :=
  ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
    f θ₁ θ₂ * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
private lemma su3WeylPair_char (a b r s : ℕ) :
    su3WeylPair (su3Char a b) r s = if a = r ∧ b = s then 1 else 0 := su3_weyl_character_orthogonality a b r s
private lemma su3WeylPair_const_mul (c : ℂ) (a b r s : ℕ) :
    su3WeylPair (fun θ₁ θ₂ => c * su3Char a b θ₁ θ₂) r s = c * (if a = r ∧ b = s then 1 else 0) := by
  unfold su3WeylPair
  simp_rw [show ∀ θ₁ θ₂ : ℝ, (c * su3Char a b θ₁ θ₂) * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      c * (su3Char a b θ₁ θ₂ * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) from fun _ _ => by ring,
    intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) c, mul_assoc, su3_weyl_character_orthogonality]
private lemma su3WeylPair_add {f g : ℝ → ℝ → ℂ}
    (hf : Continuous (fun t : ℝ × ℝ => f t.1 t.2)) (hg : Continuous (fun t : ℝ × ℝ => g t.1 t.2)) (r s : ℕ) :
    su3WeylPair (fun θ₁ θ₂ => f θ₁ θ₂ + g θ₁ θ₂) r s = su3WeylPair f r s + su3WeylPair g r s := by
  unfold su3WeylPair
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => f θ₁ θ₂ * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g θ₁ θ₂ * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hW : Continuous (fun t : ℝ × ℝ => ((‖su3WeylDenom t.1 t.2‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_su3WeylDenom).pow 2)
  have hfW : Continuous (Function.uncurry F) := (hf.mul (continuous_star.comp (continuous_su3Char r s))).mul hW
  have hgW : Continuous (Function.uncurry G) := (hg.mul (continuous_star.comp (continuous_su3Char r s))).mul hW
  have hinner (θ₁ : ℝ) : ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), (f θ₁ θ₂ + g θ₁ θ₂) * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂) + (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂) := by
    rw [show (fun θ₂ : ℝ => (f θ₁ θ₂ + g θ₁ θ₂) * star (su3Char r s θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) =
      fun θ₂ => F θ₁ θ₂ + G θ₁ θ₂ from funext fun _ => by dsimp only [F, G]; ring]
    exact intervalIntegral.integral_add ((hfW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hgW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfW (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgW (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _), mul_add]

/-- **Exact 2D Weyl-Measure Fundamental Pieri Multiplicity:**
the 2D Weyl-measure inner product of `χ_{p,q} · χ_{1,0}` against `χ_{r,s}` is `1` on the Pieri summands and `0` elsewhere. -/
theorem su3_pieri_fund_multiplicity (p q r s : ℕ) :
    ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂)) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if (r = p + 1 ∧ s = q) ∨ (1 ≤ p ∧ r = p - 1 ∧ s = q + 1) ∨ (1 ≤ q ∧ r = p ∧ s = q - 1) then 1 else 0 := by
  let c1 : ℂ := if 1 ≤ p then 1 else 0; let c2 : ℂ := if 1 ≤ q then 1 else 0
  change su3WeylPair (fun θ₁ θ₂ => su3Char p q θ₁ θ₂ * su3Char 1 0 θ₁ θ₂) r s = _
  rw [show (fun θ₁ θ₂ => su3Char p q θ₁ θ₂ * su3Char 1 0 θ₁ θ₂) =
      fun θ₁ θ₂ => (su3Char (p + 1) q θ₁ θ₂ + c1 * su3Char (p - 1) (q + 1) θ₁ θ₂) + c2 * su3Char p (q - 1) θ₁ θ₂ from
      funext fun θ₁ => funext fun θ₂ => by rw [su3_pieri_fund p q θ₁ θ₂]; dsimp only [c1, c2]; split_ifs <;> ring,
    su3WeylPair_add ((continuous_su3Char (p + 1) q).add (continuous_const.mul (continuous_su3Char (p - 1) (q + 1))))
      (continuous_const.mul (continuous_su3Char p (q - 1))),
    su3WeylPair_add (continuous_su3Char (p + 1) q) (continuous_const.mul (continuous_su3Char (p - 1) (q + 1))),
    su3WeylPair_char, su3WeylPair_const_mul, su3WeylPair_const_mul]; dsimp only [c1, c2]
  by_cases h1 : r = p + 1 ∧ s = q; · rw [h1.1, h1.2]; simp
  by_cases h2 : 1 ≤ p ∧ r = p - 1 ∧ s = q + 1; · rw [h2.2.1, h2.2.2]; simp [h2.1, show q - 1 ≠ q + 1 by omega]
  by_cases h3 : 1 ≤ q ∧ r = p ∧ s = q - 1; · rw [h3.2.1, h3.2.2]; simp [h3.1, show q + 1 ≠ q - 1 by omega]
  have h0 : (if p + 1 = r ∧ q = s then (1 : ℂ) else 0) = 0 := if_neg fun h => h1 ⟨h.1.symm, h.2.symm⟩
  have hc1 : (if 1 ≤ p then (1 : ℂ) else 0) * (if p - 1 = r ∧ q + 1 = s then 1 else 0) = 0 := by
    split_ifs with hp hr <;> [exact absurd ⟨hp, hr.1.symm, hr.2.symm⟩ h2; simp; simp; simp]
  have hc2 : (if 1 ≤ q then (1 : ℂ) else 0) * (if p = r ∧ q - 1 = s then 1 else 0) = 0 := by
    split_ifs with hq hr <;> [exact absurd ⟨hq, hr.1.symm, hr.2.symm⟩ h3; simp; simp; simp]
  rw [h0, hc1, hc2, if_neg (by tauto)]; ring

/-- **Exact 2D Weyl-Measure Baryon Multiplicity (`3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`):**
multiplicity `1` for `10 = (3, 0)`, `2` for `8 = (1, 1)`, `1` for `1 = (0, 0)`, and `0` elsewhere. -/
theorem su3_baryon_multiplicity (r s : ℕ) :
    ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) ^ 3) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if r = 3 ∧ s = 0 then 1 else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0 := by
  change su3WeylPair (fun θ₁ θ₂ => su3Char 1 0 θ₁ θ₂ ^ 3) r s = _
  rw [show (fun θ₁ θ₂ => su3Char 1 0 θ₁ θ₂ ^ 3) = fun θ₁ θ₂ => (su3Char 3 0 θ₁ θ₂ + 2 * su3Char 1 1 θ₁ θ₂) + su3Char 0 0 θ₁ θ₂ from
      funext fun θ₁ => funext fun θ₂ => su3_baryon_3_tensor_3_tensor_3.1 θ₁ θ₂,
    su3WeylPair_add ((continuous_su3Char 3 0).add (continuous_const.mul (continuous_su3Char 1 1))) (continuous_su3Char 0 0),
    su3WeylPair_add (continuous_su3Char 3 0) (continuous_const.mul (continuous_su3Char 1 1)),
    su3WeylPair_char, su3WeylPair_const_mul, su3WeylPair_char]
  have hne : ∀ {a b : ℕ}, ¬(r = a ∧ s = b) → ¬(a = r ∧ b = s) := fun h e => h ⟨e.1.symm, e.2.symm⟩
  by_cases h1 : r = 3 ∧ s = 0; · rw [h1.1, h1.2]; simp
  by_cases h2 : r = 1 ∧ s = 1; · rw [h2.1, h2.2]; simp
  by_cases h3 : r = 0 ∧ s = 0; · rw [h3.1, h3.2]; simp
  simp [h1, h2, h3, hne h1, hne h2, hne h3]

/-- **Exact 2D Weyl-Measure Gluon Multiplicity (`8 ⊗ 8 = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1`):**
multiplicity `1` for `27, 10, 10̄, 1`, `2` for `8`, and `0` elsewhere. -/
theorem su3_gluon_multiplicity (r s : ℕ) :
    ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) ^ 2) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if r = 2 ∧ s = 2 then 1 else if r = 3 ∧ s = 0 then 1 else if r = 0 ∧ s = 3 then 1
      else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0 := by
  change su3WeylPair (fun θ₁ θ₂ => su3Char 1 1 θ₁ θ₂ ^ 2) r s = _
  rw [show (fun θ₁ θ₂ => su3Char 1 1 θ₁ θ₂ ^ 2) =
      fun θ₁ θ₂ => (((su3Char 2 2 θ₁ θ₂ + su3Char 3 0 θ₁ θ₂) + su3Char 0 3 θ₁ θ₂) + 2 * su3Char 1 1 θ₁ θ₂) + su3Char 0 0 θ₁ θ₂ from
      funext fun θ₁ => funext fun θ₂ => su3_gluon_8_tensor_8.1 θ₁ θ₂,
    su3WeylPair_add ((((continuous_su3Char 2 2).add (continuous_su3Char 3 0)).add (continuous_su3Char 0 3)).add
      (continuous_const.mul (continuous_su3Char 1 1))) (continuous_su3Char 0 0),
    su3WeylPair_add (((continuous_su3Char 2 2).add (continuous_su3Char 3 0)).add (continuous_su3Char 0 3))
      (continuous_const.mul (continuous_su3Char 1 1)),
    su3WeylPair_add ((continuous_su3Char 2 2).add (continuous_su3Char 3 0)) (continuous_su3Char 0 3),
    su3WeylPair_add (continuous_su3Char 2 2) (continuous_su3Char 3 0),
    su3WeylPair_char, su3WeylPair_char, su3WeylPair_char, su3WeylPair_const_mul, su3WeylPair_char]
  have hne : ∀ {a b : ℕ}, ¬(r = a ∧ s = b) → ¬(a = r ∧ b = s) := fun h e => h ⟨e.1.symm, e.2.symm⟩
  by_cases h1 : r = 2 ∧ s = 2; · rw [h1.1, h1.2]; simp
  by_cases h2 : r = 3 ∧ s = 0; · rw [h2.1, h2.2]; simp
  by_cases h3 : r = 0 ∧ s = 3; · rw [h3.1, h3.2]; simp
  by_cases h4 : r = 1 ∧ s = 1; · rw [h4.1, h4.2]; simp
  by_cases h5 : r = 0 ∧ s = 0; · rw [h5.1, h5.2]; simp
  simp [h1, h2, h3, h4, h5, hne h1, hne h2, hne h3, hne h4, hne h5]

/-! ### 6. Master Summary Theorem -/

/-- Master summary of compact `SU(3)` Pieri rules, QCD Clebsch–Gordan decompositions, and 2D Weyl-measure multiplicities. -/
theorem su3_clebsch_gordan_master :
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) + Complex.exp ((θ₂ : ℂ) * Complex.I) + Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))) ∧
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) =
      Complex.exp (-((θ₁ : ℂ) * Complex.I)) + Complex.exp (-((θ₂ : ℂ) * Complex.I)) + Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) ∧
    (∀ (p q : ℕ) (θ₁ θ₂ : ℝ), groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) =
      groupChar (su3GroupHarmonicRep (p + 1) q) (su3Torus θ₁ θ₂) + (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) (q + 1)) (su3Torus θ₁ θ₂) else 0) +
      (if 1 ≤ q then groupChar (su3GroupHarmonicRep p (q - 1)) (su3Torus θ₁ θ₂) else 0)) ∧
    (∀ (p q : ℕ) (θ₁ θ₂ : ℝ), groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) =
      groupChar (su3GroupHarmonicRep p (q + 1)) (su3Torus θ₁ θ₂) + (if 1 ≤ q then groupChar (su3GroupHarmonicRep (p + 1) (q - 1)) (su3Torus θ₁ θ₂) else 0) +
      (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) q) (su3Torus θ₁ θ₂) else 0)) ∧
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) ^ 3 =
      groupChar (su3GroupHarmonicRep 3 0) (su3Torus θ₁ θ₂) + 2 * groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (∀ θ₁ θ₂ : ℝ, groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) ^ 2 =
      groupChar (su3GroupHarmonicRep 2 2) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 3 0) (su3Torus θ₁ θ₂) +
      groupChar (su3GroupHarmonicRep 0 3) (su3Torus θ₁ θ₂) + 2 * groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (∀ p q r s : ℕ, ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) * groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂)) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if (r = p + 1 ∧ s = q) ∨ (1 ≤ p ∧ r = p - 1 ∧ s = q + 1) ∨ (1 ≤ q ∧ r = p ∧ s = q - 1) then 1 else 0) ∧
    (∀ r s : ℕ, ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) ^ 3) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if r = 3 ∧ s = 0 then 1 else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0) ∧
    (∀ r s : ℕ, ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        (groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) ^ 2) *
        star (groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      if r = 2 ∧ s = 2 then 1 else if r = 3 ∧ s = 0 then 1 else if r = 0 ∧ s = 3 then 1
      else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0) :=
  ⟨su3_char_fund, su3_char_antifund, su3_pieri_fund, su3_pieri_antifund,
   su3_baryon_3_tensor_3_tensor_3.1, su3_gluon_8_tensor_8.1,
   su3_pieri_fund_multiplicity, su3_baryon_multiplicity, su3_gluon_multiplicity⟩

end
end EverythingIsALie.Lie.Representations