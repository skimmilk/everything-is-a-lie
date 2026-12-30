/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4VillainDuality

/-!
# Compact `U(1)` Torus Analysis, Haar Doubling & Ginibre First Inequality (`G₁`)

Foundational harmonic-analysis and measure-theoretic layer for Ginibre's correlation inequalities
on any finite-dimensional compact abelian torus `U1Torus ι := ι → U1` with product Haar
probability measure `μU1Torus ι`:

1. Characters `u1TorusChar`, cosines `u1TorusCos`, sines `u1TorusSin`, trigonometric product and
   doubling identities, and Haar orthogonality (`integral_u1TorusChar`, `integral_u1TorusCos`).
2. **Multi-Dimensional Haar Doubling Identity** (`integral_u1Torus_add_sub`):
   `∫ u, ∫ v, F (u + v) (u - v) = ∫ x, ∫ y, F x y` for every continuous `F`.
3. **Positive-Cosine-Fourier Cone (`IsPosCos`) & Ginibre `G₁`** (`ginibre_G1_cos`, `ginibre_G1`):
   closure under nonnegative scaling, addition, multiplication, finite products, and linear-form
   Villain weights `villainWeightU1 β (∑ k_i θ_i)`, proving `0 ≤ ∫ F W` for `F, W ∈ IsPosCos`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-! ### 1. Compact Abelian Torus `U1Torus ι`, Characters, Cosines & Sines -/

section TorusSetup

/-- Finite-dimensional compact abelian torus `(S¹)^ι = (ℝ / 2πℤ)^ι`. -/
abbrev U1Torus (ι : Type*) := ι → U1
/-- Normalized product Haar probability measure on `U1Torus ι`. -/
def μU1Torus (ι : Type*) [Fintype ι] : Measure (U1Torus ι) := Measure.pi fun _ : ι => u1HaarMeasure
instance instProbμU1Torus (ι : Type*) [Fintype ι] : IsProbabilityMeasure (μU1Torus ι) := by unfold μU1Torus; infer_instance
/-- Irreducible character `χ_k(θ) = ∏_i exp(i k_i θ_i)`, cosine, and sine observables on `U1Torus ι`. -/
def u1TorusChar {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : ℂ := ∏ i : ι, u1Char (k i) (θ i)
def u1TorusCos {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : ℝ := (u1TorusChar k θ).re
def u1TorusSin {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : ℝ := (u1TorusChar k θ).im
@[fun_prop] lemma continuous_u1TorusChar {ι : Type*} [Fintype ι] (k : ι → ℤ) : Continuous (u1TorusChar k) :=
  continuous_finsetProd _ fun i _ => (continuous_u1Char (k i)).comp (continuous_apply i)
@[fun_prop] lemma continuous_u1TorusCos {ι : Type*} [Fintype ι] (k : ι → ℤ) : Continuous (u1TorusCos k) :=
  Complex.continuous_re.comp (continuous_u1TorusChar k)
@[fun_prop] lemma continuous_u1TorusSin {ι : Type*} [Fintype ι] (k : ι → ℤ) : Continuous (u1TorusSin k) :=
  Complex.continuous_im.comp (continuous_u1TorusChar k)
lemma continuous_integral_compact {α β : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [CompactSpace α] [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure β) [IsFiniteMeasure μ] (f : α → β → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun a : α => ∫ b : β, f a b ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (bound := fun _ : β => C)
    (fun a => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun a => Filter.Eventually.of_forall fun b => hC (a, b) (Set.mem_univ _))
    (integrable_const C) (Filter.Eventually.of_forall fun b => hf.comp (continuous_id.prodMk continuous_const))
lemma star_u1Char (q : ℤ) (θ : U1) : star (u1Char q θ) = u1Char (-q) θ := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  rw [u1Char_coe, u1Char_coe, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]; push_cast; ring
lemma u1Char_add_charge (p q : ℤ) (θ : U1) : u1Char (p + q) θ = u1Char p θ * u1Char q θ := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  rw [u1Char_coe, u1Char_coe, u1Char_coe, ← Complex.exp_add]; congr 1; push_cast; ring
lemma u1Char_zsmul (m q : ℤ) (θ : U1) : u1Char m (q • θ) = u1Char (m * q) θ := by
  induction θ using QuotientAddGroup.induction_on with | H φ =>
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, u1Char_coe, u1Char_coe]; congr 1; push_cast; ring
lemma u1TorusChar_add {ι : Type*} [Fintype ι] (k : ι → ℤ) (u v : U1Torus ι) :
    u1TorusChar k (u + v) = u1TorusChar k u * u1TorusChar k v := by
  unfold u1TorusChar; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => u1Char_add (k i) (u i) (v i)
lemma u1TorusChar_sub {ι : Type*} [Fintype ι] (k : ι → ℤ) (u v : U1Torus ι) :
    u1TorusChar k (u - v) = u1TorusChar k u * star (u1TorusChar k v) := by
  unfold u1TorusChar; rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.sub_apply, u1Char_sub, star_u1Char]
lemma u1TorusChar_add_charge {ι : Type*} [Fintype ι] (k l : ι → ℤ) (θ : U1Torus ι) :
    u1TorusChar (k + l) θ = u1TorusChar k θ * u1TorusChar l θ := by
  unfold u1TorusChar; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => u1Char_add_charge (k i) (l i) (θ i)
lemma u1TorusChar_sub_charge {ι : Type*} [Fintype ι] (k l : ι → ℤ) (θ : U1Torus ι) :
    u1TorusChar (k - l) θ = u1TorusChar k θ * star (u1TorusChar l θ) := by
  unfold u1TorusChar; rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.sub_apply, sub_eq_add_neg, u1Char_add_charge, star_u1Char]
lemma norm_u1TorusChar {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : ‖u1TorusChar k θ‖ = 1 := by
  unfold u1TorusChar; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_u1Char _ _
lemma abs_u1TorusCos_le_one {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : |u1TorusCos k θ| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_u1TorusChar k θ)
lemma abs_u1TorusSin_le_one {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : U1Torus ι) : |u1TorusSin k θ| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (norm_u1TorusChar k θ)
@[simp] lemma u1TorusCos_zero {ι : Type*} [Fintype ι] (θ : U1Torus ι) : u1TorusCos 0 θ = 1 := by
  unfold u1TorusCos u1TorusChar; simp
lemma u1TorusCos_mul {ι : Type*} [Fintype ι] (k l : ι → ℤ) (θ : U1Torus ι) :
    u1TorusCos k θ * u1TorusCos l θ = (1 / 2 : ℝ) * u1TorusCos (k + l) θ + (1 / 2 : ℝ) * u1TorusCos (k - l) θ := by
  unfold u1TorusCos; rw [u1TorusChar_add_charge, u1TorusChar_sub_charge, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
lemma u1TorusCos_add_sub_sub {ι : Type*} [Fintype ι] (k : ι → ℤ) (u v : U1Torus ι) :
    u1TorusCos k (u + v) - u1TorusCos k (u - v) = -2 * u1TorusSin k u * u1TorusSin k v := by
  unfold u1TorusCos u1TorusSin; rw [u1TorusChar_add, u1TorusChar_sub, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma integral_u1TorusChar {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ θ : U1Torus ι, u1TorusChar k θ ∂(μU1Torus ι) = if k = 0 then 1 else 0 := by
  unfold u1TorusChar μU1Torus
  rw [integral_fintype_prod_eq_prod (f := fun i u => u1Char (k i) u)]
  simp_rw [integral_u1Char]
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i : ι, k i ≠ 0 := by by_contra h0; push Not at h0; exact h (funext h0)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma integral_u1TorusCos {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ θ : U1Torus ι, u1TorusCos k θ ∂(μU1Torus ι) = if k = 0 then 1 else 0 := by
  have hInt : Integrable (u1TorusChar k) (μU1Torus ι) :=
    (continuous_u1TorusChar k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe := Complex.reCLM.integral_comp_comm hInt
  change ∫ θ : U1Torus ι, (u1TorusChar k θ).re ∂(μU1Torus ι) = _
  rw [show (fun θ => (u1TorusChar k θ).re) = fun θ => Complex.reCLM (u1TorusChar k θ) from rfl, hRe,
    integral_u1TorusChar]
  split_ifs <;> simp

lemma integral_u1TorusCos_mul_nonneg {ι : Type*} [Fintype ι] (k l : ι → ℤ) :
    0 ≤ ∫ θ : U1Torus ι, u1TorusCos k θ * u1TorusCos l θ ∂(μU1Torus ι) := by
  simp_rw [u1TorusCos_mul]
  have h1 : Integrable (fun θ : U1Torus ι => (1 / 2 : ℝ) * u1TorusCos (k + l) θ) (μU1Torus ι) :=
    (continuous_const.mul (continuous_u1TorusCos _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun θ : U1Torus ι => (1 / 2 : ℝ) * u1TorusCos (k - l) θ) (μU1Torus ι) :=
    (continuous_const.mul (continuous_u1TorusCos _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_u1TorusCos, integral_u1TorusCos]
  split_ifs <;> norm_num

end TorusSetup

/-! ### 2. Haar Doubling Identity `(u, v) ↦ (u + v, u - v)` on `U1Torus ι` -/

section HaarDoubling

/-- Exact 1D Haar invariance under doubling `v ↦ v + v` on `U1 = AddCircle (2π)`. -/
lemma integral_u1Haar_two_mul (g : U1 → ℝ) (hg : Continuous g) :
    ∫ v : U1, g (v + v) ∂u1HaarMeasure = ∫ v : U1, g v ∂u1HaarMeasure := by
  rw [integral_u1Haar_eq_interval, integral_u1Haar_eq_interval, smul_eq_mul, smul_eq_mul]
  congr 1
  have hEq : (fun φ : ℝ => g ((φ : U1) + (φ : U1))) = fun φ => g (((2 * φ : ℝ) : U1)) :=
    funext fun φ => by
      rw [← QuotientAddGroup.mk_add]
      exact congrArg g (congrArg QuotientAddGroup.mk (two_mul φ).symm)
  rw [hEq]
  have hComp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := fun s : ℝ => g (s : U1)) (by norm_num)
  simp only [mul_zero, smul_eq_mul] at hComp
  rw [hComp]
  have hContR : Continuous (fun s : ℝ => g (s : U1)) := hg.comp continuous_quotient_mk'
  have hSplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 2 * (2 * Real.pi))
    (hContR.intervalIntegrable (μ := volume) _ _) (hContR.intervalIntegrable (μ := volume) _ _)).symm
  rw [hSplit]
  have hShift : ∫ x in (2 * Real.pi)..(2 * (2 * Real.pi)), g (x : U1) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : U1) := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * Real.pi)
      (d := 2 * Real.pi) (f := fun s : ℝ => g (s : U1))
    rw [zero_add, ← two_mul] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ => by rw [AddCircle.coe_add_period]
  rw [hShift]; ring

/-- Exact 1D Haar doubling identity on `U1 × U1`. -/
lemma integral_u1Haar_add_sub (F : U1 → U1 → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ u : U1, (∫ v : U1, F (u + v) (u - v) ∂u1HaarMeasure) ∂u1HaarMeasure =
      ∫ x : U1, (∫ y : U1, F x y ∂u1HaarMeasure) ∂u1HaarMeasure := by
  have hInt1 : Integrable (fun p : U1 × U1 => F (p.1 + p.2) (p.1 - p.2))
      (u1HaarMeasure.prod u1HaarMeasure) :=
    (hF.comp ((continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hInt1]
  have hStep1 : ∀ v : U1, ∫ u : U1, F (u + v) (u - v) ∂u1HaarMeasure =
      ∫ x : U1, F x (x - (v + v)) ∂u1HaarMeasure := fun v => by
    have hEq : (fun u : U1 => F (u + v) (u - v)) = fun u => F (u + v) ((u + v) - (v + v)) :=
      funext fun u => by congr 1; abel
    rw [hEq]
    exact integral_add_right_eq_self (fun x : U1 => F x (x - (v + v))) v
  simp_rw [hStep1]
  have hInt2 : Integrable (fun p : U1 × U1 => F p.2 (p.2 - (p.1 + p.1)))
      (u1HaarMeasure.prod u1HaarMeasure) :=
    (hF.comp (continuous_snd.prodMk (continuous_snd.sub (continuous_fst.add continuous_fst)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hInt2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hContX : Continuous (fun w : U1 => F x (x - w)) :=
    hF.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  rw [integral_u1Haar_two_mul (fun w => F x (x - w)) hContX]
  exact integral_sub_left_eq_self (fun y => F x y) u1HaarMeasure x

/-- **Multi-Dimensional Haar Doubling Identity** on `U1Torus ι`:
for every finite index type `ι` and continuous `F : U1Torus ι → U1Torus ι → ℝ`,
`∫ u, ∫ v, F (u + v) (u - v) = ∫ x, ∫ y, F x y`. -/
theorem integral_u1Torus_add_sub {ι : Type u} [Fintype ι]
    (F : U1Torus ι → U1Torus ι → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ u : U1Torus ι, (∫ v : U1Torus ι, F (u + v) (u - v) ∂(μU1Torus ι)) ∂(μU1Torus ι) =
      ∫ x : U1Torus ι, (∫ y : U1Torus ι, F x y ∂(μU1Torus ι)) ∂(μU1Torus ι) := by
  classical
  have hCard : ∀ n : ℕ, ∀ (α : Type u) [Fintype α], Fintype.card α = n →
      ∀ (G : U1Torus α → U1Torus α → ℝ), Continuous (Function.uncurry G) →
        ∫ u : U1Torus α, (∫ v : U1Torus α, G (u + v) (u - v) ∂(μU1Torus α)) ∂(μU1Torus α) =
          ∫ x : U1Torus α, (∫ y : U1Torus α, G x y ∂(μU1Torus α)) ∂(μU1Torus α) := by
    intro n; induction n with
    | zero =>
      intro α _ h0 G _
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      have hEq0 : ∀ u : U1Torus α, u = 0 := fun u => funext fun i => (IsEmpty.false i).elim
      have hPt : ∀ u v : U1Torus α, G (u + v) (u - v) = G u v := fun u v => by
        rw [hEq0 (u + v), hEq0 (u - v), hEq0 u, hEq0 v]
      simp_rw [hPt]
    | succ n ih =>
      intro α _ hCardα G hG
      have hNe : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hNe
      let p : α → Prop := fun i => i = i₀
      let α1 := { i : α // p i }
      let α2 := { i : α // ¬ p i }
      let : Unique α1 := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext hi⟩
      have hCard1 : Fintype.card α1 = 1 := Fintype.card_unique
      have hCard2 : Fintype.card α2 = n := by
        have h := Fintype.card_subtype_compl p
        change Fintype.card α2 = Fintype.card α - Fintype.card α1 at h
        omega
      let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => U1) p
      have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : α => u1HaarMeasure) p
      have hmpSymm := hmp.symm
      let eqv1 : U1Torus α1 ≃ᵐ U1 := MeasurableEquiv.piUnique (fun _ : α1 => U1)
      have hmp1 : MeasurePreserving eqv1 (μU1Torus α1) u1HaarMeasure :=
        measurePreserving_piUnique (fun _ : α1 => u1HaarMeasure)
      have hmp1Symm := hmp1.symm
      let mk : U1 × U1Torus α2 → U1Torus α := fun z => eqv.symm (eqv1.symm z.1, z.2)
      have hContMk : Continuous mk := by
        refine continuous_pi fun i => ?_
        by_cases hi : p i
        · simp only [mk, eqv, eqv1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi,
            MeasurableEquiv.piUnique_symm_apply]
          exact continuous_fst
        · simp only [mk, eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hi]
          exact (continuous_apply (⟨i, hi⟩ : α2)).comp continuous_snd
      have hMkAdd : ∀ a b : U1, ∀ u v : U1Torus α2,
          mk (a, u) + mk (b, v) = mk (a + b, u + v) := fun a b u v => funext fun i => by
        by_cases hi : p i <;> simp [mk, eqv, eqv1, hi]
      have hMkSub : ∀ a b : U1, ∀ u v : U1Torus α2,
          mk (a, u) - mk (b, v) = mk (a - b, u - v) := fun a b u v => funext fun i => by
        by_cases hi : p i <;> simp [mk, eqv, eqv1, hi]
      have hStep : ∀ (H : U1Torus α → ℝ), Continuous H →
          ∫ x : U1Torus α, H x ∂(μU1Torus α) =
            ∫ a : U1, (∫ u : U1Torus α2, H (mk (a, u)) ∂(μU1Torus α2)) ∂u1HaarMeasure := fun H hH => by
        change ∫ x : U1Torus α, H x ∂(Measure.pi fun _ : α => u1HaarMeasure) = _
        rw [← hmpSymm.integral_comp' (g := H),
          integral_prod (f := fun z => H (eqv.symm z))
            (hmpSymm.integrable_comp_of_integrable (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
        have hEq1 := (hmp1Symm.integral_comp' (g := fun f => ∫ u : U1Torus α2, H (eqv.symm (f, u)) ∂(μU1Torus α2))).symm
        dsimp only [μU1Torus, mk] at hEq1 ⊢
        convert hEq1 using 2; congr 1; exact Subsingleton.elim _ _
      have hContG1 : Continuous (fun u : U1Torus α => ∫ v : U1Torus α, G (u + v) (u - v) ∂(μU1Torus α)) :=
        continuous_integral_compact (μU1Torus α) (fun u v => G (u + v) (u - v))
          (hG.comp ((continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)))
      have hContG2 : Continuous (fun x : U1Torus α => ∫ y : U1Torus α, G x y ∂(μU1Torus α)) :=
        continuous_integral_compact (μU1Torus α) G hG
      rw [hStep _ hContG1, hStep _ hContG2]
      have hExpandL : ∀ (a : U1) (u : U1Torus α2),
          ∫ v : U1Torus α, G (mk (a, u) + v) (mk (a, u) - v) ∂(μU1Torus α) =
            ∫ b : U1, (∫ v : U1Torus α2, G (mk (a + b, u + v)) (mk (a - b, u - v)) ∂(μU1Torus α2)) ∂u1HaarMeasure :=
        fun a u => by
          rw [hStep (fun v => G (mk (a, u) + v) (mk (a, u) - v))
            (hG.comp ((continuous_const.add continuous_id).prodMk (continuous_const.sub continuous_id)))]
          simp_rw [hMkAdd, hMkSub]
      have hExpandR : ∀ (x : U1) (u : U1Torus α2),
          ∫ y : U1Torus α, G (mk (x, u)) y ∂(μU1Torus α) =
            ∫ y : U1, (∫ v : U1Torus α2, G (mk (x, u)) (mk (y, v)) ∂(μU1Torus α2)) ∂u1HaarMeasure :=
        fun x u => hStep (fun y => G (mk (x, u)) y) (hG.comp (continuous_const.prodMk continuous_id))
      simp_rw [hExpandL, hExpandR]
      let K : U1 → U1 → U1Torus α2 → U1Torus α2 → ℝ := fun x y u v => G (mk (x, u)) (mk (y, v))
      have hContK : Continuous (fun p : (U1 × U1) × (U1Torus α2 × U1Torus α2) => K p.1.1 p.1.2 p.2.1 p.2.2) :=
        hG.comp ((hContMk.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
          (hContMk.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
      have hSwapL : ∀ a : U1,
          ∫ u : U1Torus α2, (∫ b : U1, (∫ v : U1Torus α2, K (a + b) (a - b) (u + v) (u - v) ∂(μU1Torus α2)) ∂u1HaarMeasure) ∂(μU1Torus α2) =
          ∫ b : U1, (∫ u : U1Torus α2, (∫ v : U1Torus α2, K (a + b) (a - b) (u + v) (u - v) ∂(μU1Torus α2)) ∂(μU1Torus α2)) ∂u1HaarMeasure :=
        fun a => integral_integral_swap (by
          refine (continuous_integral_compact (μU1Torus α2)
            (fun (ub : U1Torus α2 × U1) (v : U1Torus α2) => K (a + ub.2) (a - ub.2) (ub.1 + v) (ub.1 - v)) ?_).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          exact hContK.comp (((continuous_const.add continuous_fst.snd).prodMk (continuous_const.sub continuous_fst.snd)).prodMk
            ((continuous_fst.fst.add continuous_snd).prodMk (continuous_fst.fst.sub continuous_snd))))
      have hSwapR : ∀ x : U1,
          ∫ u : U1Torus α2, (∫ y : U1, (∫ v : U1Torus α2, K x y u v ∂(μU1Torus α2)) ∂u1HaarMeasure) ∂(μU1Torus α2) =
          ∫ y : U1, (∫ u : U1Torus α2, (∫ v : U1Torus α2, K x y u v ∂(μU1Torus α2)) ∂(μU1Torus α2)) ∂u1HaarMeasure :=
        fun x => integral_integral_swap (by
          refine (continuous_integral_compact (μU1Torus α2)
            (fun (uy : U1Torus α2 × U1) (v : U1Torus α2) => K x uy.2 uy.1 v) ?_).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          exact hContK.comp ((continuous_const.prodMk continuous_fst.snd).prodMk (continuous_fst.fst.prodMk continuous_snd)))
      change ∫ a : U1, (∫ u : U1Torus α2, (∫ b : U1, (∫ v : U1Torus α2, K (a + b) (a - b) (u + v) (u - v) ∂(μU1Torus α2)) ∂u1HaarMeasure) ∂(μU1Torus α2)) ∂u1HaarMeasure =
        ∫ x : U1, (∫ u : U1Torus α2, (∫ y : U1, (∫ v : U1Torus α2, K x y u v ∂(μU1Torus α2)) ∂u1HaarMeasure) ∂(μU1Torus α2)) ∂u1HaarMeasure
      simp_rw [hSwapL, hSwapR]
      have hApplyIH : ∀ x y : U1,
          ∫ u : U1Torus α2, (∫ v : U1Torus α2, K x y (u + v) (u - v) ∂(μU1Torus α2)) ∂(μU1Torus α2) =
          ∫ u : U1Torus α2, (∫ v : U1Torus α2, K x y u v ∂(μU1Torus α2)) ∂(μU1Torus α2) := fun x y =>
        ih α2 hCard2 (K x y) (show Continuous (fun uv : U1Torus α2 × U1Torus α2 => K x y uv.1 uv.2) from
          hContK.comp ((continuous_const (y := (x, y))).prodMk continuous_id))
      simp_rw [hApplyIH]
      let H1 : U1 → U1 → ℝ := fun x y => ∫ u : U1Torus α2, (∫ v : U1Torus α2, K x y u v ∂(μU1Torus α2)) ∂(μU1Torus α2)
      have hContH1 : Continuous (Function.uncurry H1) := by
        refine continuous_integral_compact (μU1Torus α2)
          (fun (xy : U1 × U1) (u : U1Torus α2) => ∫ v : U1Torus α2, K xy.1 xy.2 u v ∂(μU1Torus α2)) ?_
        exact continuous_integral_compact (μU1Torus α2)
          (fun (xyu : (U1 × U1) × U1Torus α2) (v : U1Torus α2) => K xyu.1.1 xyu.1.2 xyu.2 v)
          (hContK.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
      exact integral_u1Haar_add_sub H1 hContH1
  exact hCard (Fintype.card ι) ι rfl F hF

end HaarDoubling

/-! ### 3. Positive-Cosine-Fourier Cone (`IsPosCos`) & Ginibre `G₁` -/

section PosCosAndG1

/-- Positive-cosine-Fourier cone on `U1Torus ι`: functions admitting an absolutely convergent
cosine expansion `f θ = ∑' k, a k * cos(k · θ)` with `a k ≥ 0`. -/
def IsPosCos {ι : Type*} [Fintype ι] (f : U1Torus ι → ℝ) : Prop :=
  ∃ a : (ι → ℤ) → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧ ∀ θ, f θ = ∑' k : ι → ℤ, a k * u1TorusCos k θ

lemma IsPosCos.continuous {ι : Type*} [Fintype ι] {f : U1Torus ι → ℝ} (hf : IsPosCos f) :
    Continuous f := by
  rcases hf with ⟨a, ha0, hSum, hEq⟩
  rw [show f = fun θ => ∑' k, a k * u1TorusCos k θ from funext hEq]
  refine continuous_tsum (fun k => continuous_const.mul (continuous_u1TorusCos k)) hSum fun k θ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
  exact mul_le_of_le_one_right (ha0 k) (abs_u1TorusCos_le_one k θ)

lemma isPosCos_u1TorusCos {ι : Type*} [Fintype ι] (k : ι → ℤ) : IsPosCos (u1TorusCos k) := by
  classical
  refine ⟨fun l => if l = k then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := {k}) fun l hl => if_neg (by simpa using hl), fun θ => ?_⟩
  rw [tsum_eq_single k (fun l hl => by simp [hl])]; simp
lemma isPosCos_const {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) : IsPosCos (fun _ : U1Torus ι => c) := by
  classical
  refine ⟨fun l => if l = 0 then c else 0, fun l => by dsimp only; split_ifs; exact hc; exact le_rfl,
    summable_of_ne_finset_zero (s := {0}) fun l hl => if_neg (by simpa using hl), fun θ => ?_⟩
  rw [tsum_eq_single 0 (fun l hl => by simp [hl])]; simp
lemma isPosCos_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) {f : U1Torus ι → ℝ} (hf : IsPosCos f) :
    IsPosCos (fun θ => c * f θ) := by
  rcases hf with ⟨a, ha0, hSum, hEq⟩
  refine ⟨fun k => c * a k, fun k => mul_nonneg hc (ha0 k), hSum.mul_left c, fun θ => ?_⟩
  dsimp only; rw [hEq θ, ← tsum_mul_left]; exact tsum_congr fun k => by ring
lemma isPosCos_add {ι : Type*} [Fintype ι] {f g : U1Torus ι → ℝ} (hf : IsPosCos f) (hg : IsPosCos g) :
    IsPosCos (fun θ => f θ + g θ) := by
  rcases hf with ⟨a, ha0, hSumA, hEqA⟩; rcases hg with ⟨b, hb0, hSumB, hEqB⟩
  refine ⟨fun k => a k + b k, fun k => add_nonneg (ha0 k) (hb0 k), hSumA.add hSumB, fun θ => ?_⟩
  have hSA : Summable (fun k => a k * u1TorusCos k θ) := Summable.of_norm_bounded hSumA fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]; exact mul_le_of_le_one_right (ha0 k) (abs_u1TorusCos_le_one k θ)
  have hSB : Summable (fun k => b k * u1TorusCos k θ) := Summable.of_norm_bounded hSumB fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 k)]; exact mul_le_of_le_one_right (hb0 k) (abs_u1TorusCos_le_one k θ)
  dsimp only; rw [hEqA θ, hEqB θ, ← hSA.tsum_add hSB]; exact tsum_congr fun k => by ring

lemma summable_prod_nonneg {α β : Type*} {u : α → ℝ} {v : β → ℝ}
    (hu : Summable u) (hv : Summable v) (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ b, 0 ≤ v b) :
    Summable (fun p : α × β => u p.1 * v p.2) := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hu0 p.1) (hv0 p.2))
    (c := (∑' a, u a) * (∑' b, v b)) fun F => ?_
  calc ∑ p ∈ F, u p.1 * v p.2
      ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, u p.1 * v p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
          fun p _ _ => mul_nonneg (hu0 p.1) (hv0 p.2)
    _ = (∑ a ∈ F.image Prod.fst, u a) * (∑ b ∈ F.image Prod.snd, v b) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, u a) * (∑' b, v b) :=
        mul_le_mul (hu.sum_le_tsum _ fun a _ => hu0 a) (hv.sum_le_tsum _ fun b _ => hv0 b)
          (Finset.sum_nonneg fun b _ => hv0 b) (tsum_nonneg hu0)

private lemma summable_tsum_snd_of_nonneg {α β : Type*} {f : α × β → ℝ}
    (hf : Summable f) (hf0 : ∀ p, 0 ≤ f p) :
    Summable (fun a : α => ∑' b : β, f (a, b)) := by
  classical
  refine summable_of_sum_le (fun a => tsum_nonneg fun b => hf0 (a, b)) (c := ∑' p : α × β, f p) fun F => ?_
  have hFiber : ∀ a ∈ F, Summable (fun b : β => f (a, b)) := fun a _ =>
    hf.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  rw [← Summable.tsum_finsetSum hFiber]
  have hSumB : Summable (fun b : β => ∑ a ∈ F, f (a, b)) := summable_sum hFiber
  exact le_of_tendsto hSumB.hasSum (Filter.Eventually.of_forall fun G => by
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact hf.sum_le_tsum (F ×ˢ G) fun p _ => hf0 p)

lemma isPosCos_mul {ι : Type*} [Fintype ι] {f g : U1Torus ι → ℝ} (hf : IsPosCos f) (hg : IsPosCos g) :
    IsPosCos (fun θ => f θ * g θ) := by
  rcases hf with ⟨a, ha0, hSumA, hEqA⟩; rcases hg with ⟨b, hb0, hSumB, hEqB⟩
  have hProd : Summable (fun p : (ι → ℤ) × (ι → ℤ) => a p.1 * b p.2) :=
    summable_prod_nonneg hSumA hSumB ha0 hb0
  let e1 : (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
    { toFun := fun p => (p.1, p.2 - p.1), invFun := fun q => (q.1, q.1 + q.2),
      left_inv := fun ⟨k, m⟩ => Prod.ext rfl (add_sub_cancel k m),
      right_inv := fun ⟨k, l⟩ => Prod.ext rfl (add_sub_cancel_left k l) }
  let e2 : (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
    { toFun := fun p => (p.1, p.1 - p.2), invFun := fun q => (q.1, q.1 - q.2),
      left_inv := fun ⟨k, m⟩ => Prod.ext rfl (sub_sub_cancel k m),
      right_inv := fun ⟨k, l⟩ => Prod.ext rfl (sub_sub_cancel k l) }
  have hS1 : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.1 - p.2))) := by
    have h := (hProd.mul_left (1 / 2 : ℝ)).comp_injective ((Equiv.prodComm _ _).trans e1).injective
    exact h.congr fun ⟨m, k⟩ => by simp [e1, Equiv.prodComm]
  have hS2 : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.2 - p.1))) := by
    have h := (hProd.mul_left (1 / 2 : ℝ)).comp_injective ((Equiv.prodComm _ _).trans e2).injective
    exact h.congr fun ⟨m, k⟩ => by simp [e2, Equiv.prodComm]
  have hS1nn : ∀ p : (ι → ℤ) × (ι → ℤ), 0 ≤ (1 / 2 : ℝ) * (a p.2 * b (p.1 - p.2)) := fun p =>
    mul_nonneg (by norm_num) (mul_nonneg (ha0 _) (hb0 _))
  have hS2nn : ∀ p : (ι → ℤ) × (ι → ℤ), 0 ≤ (1 / 2 : ℝ) * (a p.2 * b (p.2 - p.1)) := fun p =>
    mul_nonneg (by norm_num) (mul_nonneg (ha0 _) (hb0 _))
  let c1 : (ι → ℤ) → ℝ := fun m => ∑' k : ι → ℤ, (1 / 2 : ℝ) * (a k * b (m - k))
  let c2 : (ι → ℤ) → ℝ := fun m => ∑' k : ι → ℤ, (1 / 2 : ℝ) * (a k * b (k - m))
  have hSumC1 : Summable c1 := summable_tsum_snd_of_nonneg hS1 hS1nn
  have hSumC2 : Summable c2 := summable_tsum_snd_of_nonneg hS2 hS2nn
  refine ⟨fun m => c1 m + c2 m,
    fun m => add_nonneg (tsum_nonneg fun k => hS1nn (m, k)) (tsum_nonneg fun k => hS2nn (m, k)),
    hSumC1.add hSumC2, fun θ => ?_⟩
  have hSA : Summable (fun k => a k * u1TorusCos k θ) :=
    Summable.of_norm_bounded hSumA fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
      exact mul_le_of_le_one_right (ha0 k) (abs_u1TorusCos_le_one k θ)
  have hSB : Summable (fun l => b l * u1TorusCos l θ) :=
    Summable.of_norm_bounded hSumB fun l => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 l)]
      exact mul_le_of_le_one_right (hb0 l) (abs_u1TorusCos_le_one l θ)
  have hSProd : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (a p.1 * u1TorusCos p.1 θ) * (b p.2 * u1TorusCos p.2 θ)) :=
    Summable.of_norm_bounded hProd fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha0 p.1), abs_of_nonneg (hb0 p.2)]
      calc a p.1 * |u1TorusCos p.1 θ| * (b p.2 * |u1TorusCos p.2 θ|)
          ≤ a p.1 * 1 * (b p.2 * 1) := mul_le_mul (mul_le_mul_of_nonneg_left (abs_u1TorusCos_le_one _ _) (ha0 _))
            (mul_le_mul_of_nonneg_left (abs_u1TorusCos_le_one _ _) (hb0 _)) (mul_nonneg (hb0 _) (abs_nonneg _)) (by linarith [ha0 p.1])
        _ = a p.1 * b p.2 := by ring
  have hT1 : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 + p.2) θ) :=
    Summable.of_norm_bounded (hProd.mul_left (1 / 2 : ℝ)) fun p => by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (a p.1 * b p.2) := mul_nonneg (by norm_num) (mul_nonneg (ha0 _) (hb0 _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_u1TorusCos_le_one _ _)
  have hT2 : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 - p.2) θ) :=
    Summable.of_norm_bounded (hProd.mul_left (1 / 2 : ℝ)) fun p => by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (a p.1 * b p.2) := mul_nonneg (by norm_num) (mul_nonneg (ha0 _) (hb0 _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_u1TorusCos_le_one _ _)
  have hEq1 : (∑' p : (ι → ℤ) × (ι → ℤ), (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 + p.2) θ) =
      ∑' m : ι → ℤ, c1 m * u1TorusCos m θ := by
    have hE := ((Equiv.prodComm (ι → ℤ) (ι → ℤ)).trans e1).tsum_eq
      (fun p => (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 + p.2) θ)
    have hT1' : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.1 - p.2)) * u1TorusCos p.1 θ) :=
      Summable.of_norm_bounded hS1 fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS1nn p)]
        exact mul_le_of_le_one_right (hS1nn p) (abs_u1TorusCos_le_one _ _)
    rw [← hE, show (fun x : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a (((Equiv.prodComm _ _).trans e1) x).1 *
        b (((Equiv.prodComm _ _).trans e1) x).2) * u1TorusCos ((((Equiv.prodComm _ _).trans e1) x).1 +
        (((Equiv.prodComm _ _).trans e1) x).2) θ) =
        fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.1 - p.2)) * u1TorusCos p.1 θ from
      funext fun ⟨m, k⟩ => by simp [e1, Equiv.prodComm],
      hT1'.tsum_prod' (fun m => hT1'.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    exact tsum_congr fun m => by dsimp only [c1]; rw [tsum_mul_right]
  have hEq2 : (∑' p : (ι → ℤ) × (ι → ℤ), (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 - p.2) θ) =
      ∑' m : ι → ℤ, c2 m * u1TorusCos m θ := by
    have hE := ((Equiv.prodComm (ι → ℤ) (ι → ℤ)).trans e2).tsum_eq
      (fun p => (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 - p.2) θ)
    have hT2' : Summable (fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.2 - p.1)) * u1TorusCos p.1 θ) :=
      Summable.of_norm_bounded hS2 fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS2nn p)]
        exact mul_le_of_le_one_right (hS2nn p) (abs_u1TorusCos_le_one _ _)
    rw [← hE, show (fun x : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a (((Equiv.prodComm _ _).trans e2) x).1 *
        b (((Equiv.prodComm _ _).trans e2) x).2) * u1TorusCos ((((Equiv.prodComm _ _).trans e2) x).1 -
        (((Equiv.prodComm _ _).trans e2) x).2) θ) =
        fun p : (ι → ℤ) × (ι → ℤ) => (1 / 2 : ℝ) * (a p.2 * b (p.2 - p.1)) * u1TorusCos p.1 θ from
      funext fun ⟨m, k⟩ => by simp [e2, Equiv.prodComm],
      hT2'.tsum_prod' (fun m => hT2'.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    exact tsum_congr fun m => by dsimp only [c2]; rw [tsum_mul_right]
  have hSC1 : Summable (fun m => c1 m * u1TorusCos m θ) :=
    Summable.of_norm_bounded hSumC1 fun m => by
      have hnn : 0 ≤ c1 m := tsum_nonneg fun k => hS1nn (m, k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_u1TorusCos_le_one _ _)
  have hSC2 : Summable (fun m => c2 m * u1TorusCos m θ) :=
    Summable.of_norm_bounded hSumC2 fun m => by
      have hnn : 0 ≤ c2 m := tsum_nonneg fun k => hS2nn (m, k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_u1TorusCos_le_one _ _)
  calc f θ * g θ = ∑' p : (ι → ℤ) × (ι → ℤ), (a p.1 * u1TorusCos p.1 θ) * (b p.2 * u1TorusCos p.2 θ) := by
          rw [hEqA θ, hEqB θ, hSA.tsum_mul_tsum hSB hSProd]
    _ = ∑' p : (ι → ℤ) × (ι → ℤ), ((1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 + p.2) θ +
          (1 / 2 : ℝ) * (a p.1 * b p.2) * u1TorusCos (p.1 - p.2) θ) :=
          tsum_congr fun p => by
            have hm := u1TorusCos_mul p.1 p.2 θ
            linear_combination (a p.1 * b p.2) * hm
    _ = (∑' m, c1 m * u1TorusCos m θ) + (∑' m, c2 m * u1TorusCos m θ) := by rw [hT1.tsum_add hT2, hEq1, hEq2]
    _ = ∑' m, (c1 m + c2 m) * u1TorusCos m θ := by rw [← hSC1.tsum_add hSC2]; exact tsum_congr fun m => by ring

lemma isPosCos_finset_prod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (s : Finset κ)
    (F : κ → U1Torus ι → ℝ) (hF : ∀ j ∈ s, IsPosCos (F j)) :
    IsPosCos (fun θ => ∏ j ∈ s, F j θ) := by
  induction s using Finset.induction_on with
  | empty => simpa using isPosCos_const (ι := ι) zero_le_one
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact isPosCos_mul (hF a (Finset.mem_insert_self a s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma isPosCos_villainWeightU1_linear {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (k : ι → ℤ) :
    IsPosCos (fun θ : U1Torus ι => villainWeightU1 β (∑ i : ι, k i • θ i)) := by
  classical
  by_cases hk : k = 0
  · subst hk; simp only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero]
    exact isPosCos_const (villainWeightU1_pos hβ 0).le
  · have hInj : Function.Injective (fun m : ℤ => m • k) := fun m₁ m₂ h => by
      obtain ⟨i, hi⟩ : ∃ i : ι, k i ≠ 0 := by by_contra h0; push Not at h0; exact hk (funext h0)
      exact mul_right_cancel₀ hi (congrFun h i)
    let C : ℝ := Real.sqrt (1 / (2 * Real.pi * β))
    have hCnn : 0 ≤ C := Real.sqrt_nonneg _
    let g : ℤ → ℝ := fun m => C * Real.exp (-((m : ℝ) ^ 2 / (2 * β)))
    have hSumG : Summable g := (summable_exp_neg_sq_div hβ).mul_left C
    let a : (ι → ℤ) → ℝ := fun l => if h : ∃ m : ℤ, m • k = l then g h.choose else 0
    have hEqA : ∀ m : ℤ, a (m • k) = g m := fun m => by
      have hex : ∃ n : ℤ, n • k = m • k := ⟨m, rfl⟩
      simp only [a, dif_pos hex]; congr 1; exact hInj hex.choose_spec
    have hSumA : Summable a := by
      have h := (hInj.summable_iff (f := a) fun l hl => by
        dsimp only [a]; rw [dif_neg]; rintro ⟨m, rfl⟩; exact hl ⟨m, rfl⟩).mp (hSumG.congr fun m => (hEqA m).symm)
      exact h
    refine ⟨a, fun l => by dsimp only [a]; split_ifs; exact mul_nonneg hCnn (Real.exp_pos _).le; exact le_rfl, hSumA, fun θ => ?_⟩
    have hRe := congrArg Complex.re (villainWeightU1_poisson_expansion hβ (∑ i : ι, k i • θ i))
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
    have hSumC : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (∑ i : ι, k i • θ i)) :=
      Summable.of_norm_bounded (summable_exp_neg_sq_div hβ) fun m => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    have hCharEq : ∀ m : ℤ, u1Char m (∑ i : ι, k i • θ i) = u1TorusChar (m • k) θ := fun m => by
      unfold u1TorusChar
      have hAdd : ∀ s : Finset ι, u1Char m (∑ i ∈ s, k i • θ i) = ∏ i ∈ s, u1Char (m * k i) (θ i) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih => rw [Finset.sum_insert hj, u1Char_add, Finset.prod_insert hj, u1Char_zsmul, ih]
      exact hAdd Finset.univ
    dsimp only; rw [hRe, Complex.re_tsum hSumC, ← tsum_mul_left]
    have hL : (∑' m : ℤ, C * ((Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (∑ i : ι, k i • θ i)).re) =
        ∑' m : ℤ, a (m • k) * u1TorusCos (m • k) θ := tsum_congr fun m => by
      rw [hCharEq m, hEqA m]; dsimp only [g, u1TorusCos]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hL]
    exact (tsum_eq_tsum_of_ne_zero_bij (fun m => (m.1 • k))
      (fun _ _ h => Subtype.ext (hInj h))
      (fun l hl => by
        have hne : a l ≠ 0 := fun h0 => by simp [h0] at hl
        dsimp only [a] at hne; split_ifs at hne with hex
        · exact ⟨⟨hex.choose, by change a (hex.choose • k) * u1TorusCos (hex.choose • k) θ ≠ 0; rw [hex.choose_spec]; exact hl⟩, hex.choose_spec⟩
        · exact absurd rfl hne)
      (fun _ => rfl)).symm

/-- **Ginibre First Inequality (`G₁`) for Cosines:** for every `W ∈ IsPosCos`, `0 ≤ ∫ cos(k · θ) W(θ)`. -/
theorem ginibre_G1_cos {ι : Type*} [Fintype ι] {W : U1Torus ι → ℝ} (hW : IsPosCos W) (k : ι → ℤ) :
    0 ≤ ∫ θ : U1Torus ι, u1TorusCos k θ * W θ ∂(μU1Torus ι) := by
  rcases hW with ⟨a, ha0, hSum, hEq⟩
  have hPt : ∀ θ, u1TorusCos k θ * W θ = ∑' l : ι → ℤ, a l * (u1TorusCos k θ * u1TorusCos l θ) := fun θ => by
    rw [hEq θ, ← tsum_mul_left]; exact tsum_congr fun l => by ring
  simp_rw [hPt]
  have hMeas : ∀ l : ι → ℤ, AEStronglyMeasurable (fun θ => a l * (u1TorusCos k θ * u1TorusCos l θ)) (μU1Torus ι) :=
    fun l => (continuous_const.mul ((continuous_u1TorusCos k).mul (continuous_u1TorusCos l))).aestronglyMeasurable
  have hBound : (∑' l : ι → ℤ, ∫⁻ θ, ‖a l * (u1TorusCos k θ * u1TorusCos l θ)‖ₑ ∂(μU1Torus ι)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' l, a l)) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg ha0 hSum]
    refine ENNReal.tsum_le_tsum fun l => ?_
    calc ∫⁻ θ, ‖a l * (u1TorusCos k θ * u1TorusCos l θ)‖ₑ ∂(μU1Torus ι)
        ≤ ∫⁻ _θ, ENNReal.ofReal (a l) ∂(μU1Torus ι) := lintegral_mono fun θ => by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha0 l)]
          exact ENNReal.ofReal_le_ofReal (by
            have h1 := abs_u1TorusCos_le_one k θ; have h2 := abs_u1TorusCos_le_one l θ
            have h12 : |u1TorusCos k θ| * |u1TorusCos l θ| ≤ 1 := by nlinarith [abs_nonneg (u1TorusCos k θ), abs_nonneg (u1TorusCos l θ)]
            exact mul_le_of_le_one_right (ha0 l) h12)
      _ = ENNReal.ofReal (a l) := by simp
  rw [integral_tsum hMeas hBound]
  refine tsum_nonneg fun l => ?_
  rw [integral_const_mul]
  exact mul_nonneg (ha0 l) (integral_u1TorusCos_mul_nonneg k l)

/-- **Ginibre First Inequality (`G₁`) for `IsPosCos` Observables:** for `F, W ∈ IsPosCos`, `0 ≤ ∫ F W`. -/
theorem ginibre_G1 {ι : Type*} [Fintype ι] {F W : U1Torus ι → ℝ} (hF : IsPosCos F) (hW : IsPosCos W) :
    0 ≤ ∫ θ : U1Torus ι, F θ * W θ ∂(μU1Torus ι) := by
  have hFW := isPosCos_mul hF hW
  simpa [u1TorusCos_zero] using ginibre_G1_cos hFW 0

end PosCosAndG1

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
