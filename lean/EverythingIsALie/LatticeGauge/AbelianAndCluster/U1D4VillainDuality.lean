/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4StrongAreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4StrongGap
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4SpinWave
import EverythingIsALie.YangMills2D.Continuum.U1ThetaVacuum

/-!
# 4D Compact `U(1)` Villain Duality, Magnetic Monopole Loops, and Confinement-vs-Photon Master Theorem

Formalizes the exact Banks–Myerson–Kogut (1977) / Peskin (1978) 4D Villain duality on arbitrary
periodic 4-tori `T⁴(L)` and packages the full 4D compact `U(1)` lattice gauge theory results:

1. **Villain (Periodic-Gaussian) Weight & Exact Poisson Summation** (`villainWeight`,
   `villainWeight_pos`, `villainWeight_periodic`, `villainWeight_poisson_expansion`,
   `villainWeightU1_poisson_expansion`):
   `∑_{n ∈ ℤ} exp(-(β/2)(θ - 2π n)²) = (2π β)^{-1/2} ∑_{m ∈ ℤ} exp(-m²/(2β) + i m θ)`.
2. **Exact 4D Villain Dual-Plaquette Formulation** (`villain_4d_dual_coclosed_expansion`):
   Integrating compact `U(1)` 1-form link angles `A ∈ (ℝ / 2πℤ)^{C¹}` over `T⁴(L)` projects
   exactly onto integer 2-cochains `m ∈ ℤ^{C²}` obeying the discrete Gauss-law coclosedness
   constraint `d₁* m = 0` (`∂ m = 0`), with dual Boltzmann weight `exp(-‖m‖² / (2β))`.
3. **Exact Hodge / Spin-Wave + Integer Magnetic Monopole Loop Factorization**
   (`monopoleCurrent_conserved`, `villain_fieldStrength_bianchi`,
   `villain_action_hodge_factorization`, `exists_nonzero_conserved_monopole`):
   The integer magnetic monopole current `k = d₂ n ∈ ℤ^{C³}` obeys exact conservation
   `d₃ k = d₃ (d₂ n) = 0` (closed 1D monopole worldlines on the dual 4-torus) and the Villain
   quadratic action `‖d₁ A + 2π n‖²` factors orthogonally into spin-wave `‖d₁ (A + A_n)‖²` plus
   coclosed monopole-sourced `‖n_⊥‖²` (`d₁* n_⊥ = 0`, `d₂ n_⊥ = 2π k`).
4. **Master Theorem (`lattice_u1_d4_confinement_and_villain_duality_master`)** combining:
   - Exact 4D compact `U(1)` OS reflection positivity, character expansion, and single-plaquette
     exact value `I_q(β) / I_0(β) ∈ (0, 1)`;
   - Volume-uniform strong-coupling Wilson-loop area law for every nonzero charge `q ≠ 0` and
     volume-uniform exponential decay of connected plaquette correlations (mass gap `m(β) > 0`);
   - Exact 4D Villain duality and conserved integer magnetic monopole loops;
   - Exact free 4D lattice photon (non-compact Gaussian spin-wave) perimeter law with zero string
     tension (`σ_SW = 0`).
   Note on scope: we prove strong-coupling confinement for compact `U(1)`, exact Villain/monopole
   duality, and the deconfined spin-wave (free-photon) perimeter-law contrast; we do not claim a
   formalization of Guth's (1980) nonlinear monopole-gas renormalization theorem for compact `U(1)`
   at large `β`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4Villain

open scoped Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.LatticeGauge.WegnerDuality4D EverythingIsALie.LatticeGauge.U1D4Strong
open EverythingIsALie.LatticeGauge.U1D4Gap EverythingIsALie.LatticeGauge.U1D4SpinWave
open EverythingIsALie.YangMills2D.U1Wilson EverythingIsALie.YangMills2D.U1ThetaVacuum
open EverythingIsALie.Topology.VanDerBlij

noncomputable section

/-! ### 1. Periodic-Gaussian (Villain) Weight & Exact Poisson-Summation Expansion -/

section VillainWeight

/-- 4D Villain (periodic-Gaussian) plaquette Boltzmann weight `∑'_{n : ℤ} exp(-(β/2)(θ - 2π n)²)`. -/
def villainWeight (β θ : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)

lemma villainWeight_eq_u1ThetaZ (β θ : ℝ) :
    villainWeight β θ = u1ThetaZ (4 * Real.pi ^ 2 * β) (-θ) := by
  unfold villainWeight u1ThetaZ
  refine tsum_congr fun n => ?_; congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]; ring

lemma summable_villainWeight {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(β / 2) * (θ - 2 * Real.pi * (n : ℝ)) ^ 2)) := by
  have hA : 0 < 4 * Real.pi ^ 2 * β := by positivity
  refine (summable_u1ThetaZ hA (-θ)).congr fun n => ?_; congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]; ring

theorem villainWeight_pos {β : ℝ} (hβ : 0 < β) (θ : ℝ) : 0 < villainWeight β θ := by
  rw [villainWeight_eq_u1ThetaZ]; exact u1ThetaZ_pos (by positivity) (-θ)

theorem villainWeight_periodic (β θ : ℝ) : villainWeight β (θ + 2 * Real.pi) = villainWeight β θ := by
  rw [villainWeight_eq_u1ThetaZ, villainWeight_eq_u1ThetaZ,
    show -(θ + 2 * Real.pi) = -θ - 2 * Real.pi by ring, ← u1ThetaZ_periodic (4 * Real.pi ^ 2 * β) (-θ - 2 * Real.pi),
    sub_add_cancel]

theorem villainWeight_neg (β θ : ℝ) : villainWeight β (-θ) = villainWeight β θ := by
  rw [villainWeight_eq_u1ThetaZ, villainWeight_eq_u1ThetaZ, neg_neg, u1ThetaZ_neg]

lemma summable_exp_neg_sq_div {β : ℝ} (hβ : 0 < β) :
    Summable (fun m : ℤ => Real.exp (-((m : ℝ) ^ 2 / (2 * β)))) := by
  refine (summable_shifted_exp_neg_sq (by positivity : 0 < 1 / (2 * Real.pi * β)) 0).congr fun m => ?_
  congr 1; simp only [add_zero]; field_simp [Real.pi_ne_zero, hβ.ne']

/-- **Exact Poisson-Summation Fourier Expansion** of the Villain weight:
`villainWeight β θ = √(1 / (2π β)) ∑'_{m : ℤ} exp(-m² / (2β) + i m θ)`. -/
theorem villainWeight_poisson_expansion {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (villainWeight β θ : ℂ) =
      (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) *
        ∑' m : ℤ, Complex.exp (-((m : ℂ) ^ 2 / (2 * (β : ℂ))) + Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [villainWeight_eq_u1ThetaZ, u1ThetaZ_neg, u1ThetaZ_instanton_expansion (by positivity : 0 < 4 * Real.pi ^ 2 * β) θ]
  have hS : Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 * β)) = Real.sqrt (1 / (2 * Real.pi * β)) := by
    congr 1; field_simp [Real.pi_ne_zero, hβ.ne']; ring
  rw [hS]; congr 1; refine tsum_congr fun m => ?_; congr 1
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  push_cast; field_simp [hpiC, hβC]; ring

/-- Villain weight descended to compact `U(1) = AddCircle (2π)`. -/
def villainWeightU1 (β : ℝ) : U1 → ℝ := Function.Periodic.lift (villainWeight_periodic β)

@[simp] lemma villainWeightU1_coe (β θ : ℝ) : villainWeightU1 β (θ : U1) = villainWeight β θ :=
  Function.Periodic.lift_coe (villainWeight_periodic β) θ

theorem villainWeightU1_pos {β : ℝ} (hβ : 0 < β) (θ : U1) : 0 < villainWeightU1 β θ :=
  QuotientAddGroup.induction_on θ fun t => by rw [villainWeightU1_coe]; exact villainWeight_pos hβ t

theorem villainWeightU1_poisson_expansion {β : ℝ} (hβ : 0 < β) (θ : U1) :
    (villainWeightU1 β θ : ℂ) =
      (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) *
        ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m θ :=
  QuotientAddGroup.induction_on θ fun t => by
    rw [villainWeightU1_coe, villainWeight_poisson_expansion hβ t]; congr 1
    refine tsum_congr fun m => ?_
    rw [u1Char_coe, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

end VillainWeight

/-! ### 2. Exact Banks–Myerson–Kogut (1977) / Peskin (1978) 4D Villain Duality on `T⁴(L)` -/

section VillainDuality4D

/-- Compact `U(1)` 1-form gauge configuration on the periodic 4-torus `T⁴(L)`. -/
abbrev TorusConfig4D (L : Fin 4 → ℕ) := Cell L 1 → U1

/-- Normalized product Haar probability measure on `TorusConfig4D L`. -/
def μTorus4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Measure (TorusConfig4D L) :=
  Measure.pi fun _ : Cell L 1 => u1HaarMeasure

instance instProbμTorus4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : IsProbabilityMeasure (μTorus4D L) := by
  unfold μTorus4D; infer_instance

/-- Plaquette holonomy angle `(d₁ A)_p ∈ U(1)` on `T⁴(L)`. -/
def torusPlaqAngle (L : Fin 4 → ℕ) (A : TorusConfig4D L) (p : Cell L 2) : U1 :=
  ∑ μ : Fin 4, if h : μ ∈ p.1.1 then
    (orientSign μ p.1.1) • (A (⟨p.1.1.erase μ, card_erase_of_mem p.1.2 h⟩, p.2 + stepVec L μ) -
      A (⟨p.1.1.erase μ, card_erase_of_mem p.1.2 h⟩, p.2)) else 0

@[fun_prop] lemma continuous_torusPlaqAngle (L : Fin 4 → ℕ) (p : Cell L 2) :
    Continuous (fun A : TorusConfig4D L => torusPlaqAngle L A p) := by
  unfold torusPlaqAngle
  refine continuous_finsetSum _ fun μ _ => ?_
  by_cases h : μ ∈ p.1.1
  · simp only [dif_pos h]
    let e₁ : Cell L 1 := (⟨p.1.1.erase μ, card_erase_of_mem p.1.2 h⟩, p.2 + stepVec L μ)
    let e₂ : Cell L 1 := (⟨p.1.1.erase μ, card_erase_of_mem p.1.2 h⟩, p.2)
    exact ((continuous_apply e₁).sub (continuous_apply e₂)).zsmul _
  · simp only [dif_neg h]; exact continuous_const

/-- Exact character-pairing duality on `T⁴(L)`: `∏_p χ_{m_p}((d₁ A)_p) = ∏_e χ_{(d₁* m)_e}(A_e)`. -/
theorem torusPlaqAngle_char_pairing (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (m : SCochain ℤ L 2) (A : TorusConfig4D L) :
    ∏ p : Cell L 2, u1Char (m p) (torusPlaqAngle L A p) =
      ∏ e : Cell L 1, u1Char (sdAdj ℤ L 1 m e) (A e) := by
  have hLift : ∀ e : Cell L 1, ∃ a : ℝ, (a : U1) = A e := fun e => QuotientAddGroup.mk_surjective (A e)
  choose a ha using hLift
  have hAngle : ∀ p : Cell L 2, torusPlaqAngle L A p = ((sd ℝ L 1 a p : ℝ) : U1) := fun p => by
    unfold torusPlaqAngle; simp only [sd, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
    · rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    · rfl
  have hCastAdj : ∀ e : Cell L 1, (sdAdj ℤ L 1 m e : ℝ) = sdAdj ℝ L 1 (fun p => (m p : ℝ)) e := fun e => by
    simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> rfl
  simp_rw [hAngle, u1Char_coe, ← Complex.exp_sum, ← ha, u1Char_coe, ← Complex.exp_sum]
  congr 1
  have hDot := cochainDot_sd_eq_sdAdj ℝ a (fun p => (m p : ℝ))
  have hL : ∑ p : Cell L 2, Complex.I * (m p : ℂ) * (sd ℝ L 1 a p : ℂ) =
      Complex.I * ((cochainDot ℝ (sd ℝ L 1 a) (fun p => (m p : ℝ)) : ℝ) : ℂ) := by
    unfold cochainDot; rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by push_cast; ring
  have hR : ∑ e : Cell L 1, Complex.I * (sdAdj ℤ L 1 m e : ℂ) * (a e : ℂ) =
      Complex.I * ((cochainDot ℝ a (sdAdj ℝ L 1 (fun p => (m p : ℝ))) : ℝ) : ℂ) := by
    unfold cochainDot; rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [← hCastAdj e]; push_cast; ring
  rw [hL, hR, hDot]

/-- Exact Gauss-law coclosedness projection upon Haar integration of compact `U(1)` 1-forms. -/
theorem integral_torusPlaqAngle_char (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (m : SCochain ℤ L 2) :
    ∫ A : TorusConfig4D L, (∏ p : Cell L 2, u1Char (m p) (torusPlaqAngle L A p)) ∂(μTorus4D L) =
      if sdAdj ℤ L 1 m = 0 then 1 else 0 := by
  simp_rw [torusPlaqAngle_char_pairing L m]
  unfold μTorus4D
  rw [integral_fintype_prod_eq_prod (f := fun (e : Cell L 1) (u : U1) => u1Char (sdAdj ℤ L 1 m e) u)]
  simp_rw [integral_u1Char]
  by_cases h : sdAdj ℤ L 1 m = 0
  · simp [h]
  · rw [if_neg h]; obtain ⟨e, he⟩ : ∃ e, sdAdj ℤ L 1 m e ≠ 0 := by by_contra h0; push Not at h0; exact h (funext h0)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

private lemma summable_prod_mul_nonneg {α β : Type*} (u : α → ℝ) (v : β → ℝ)
    (hu : Summable u) (hv : Summable v) (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ b, 0 ≤ v b) :
    Summable (fun p : α × β => u p.1 * v p.2) := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hu0 p.1) (hv0 p.2)) (c := (∑' a, u a) * (∑' b, v b)) fun F => ?_
  have hSub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  calc ∑ p ∈ F, u p.1 * v p.2
      ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, u p.1 * v p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun p _ _ => mul_nonneg (hu0 p.1) (hv0 p.2)
    _ = (∑ a ∈ F.image Prod.fst, u a) * (∑ b ∈ F.image Prod.snd, v b) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, u a) * (∑' b, v b) :=
        mul_le_mul (hu.sum_le_tsum _ fun a _ => hu0 a) (hv.sum_le_tsum _ fun b _ => hv0 b)
          (Finset.sum_nonneg fun b _ => hv0 b) (tsum_nonneg hu0)

private lemma summable_and_prod_tsum_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℤ → ℂ) (hf : ∀ i, Summable (fun n : ℤ => ‖f i n‖)) :
    Summable (fun m : s → ℤ => ∏ i : s, ‖f i.1 (m i)‖) ∧
      (∏ i ∈ s, ∑' n : ℤ, f i n) = ∑' m : s → ℤ, ∏ i : s, f i.1 (m i) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
      simp [tsum_fintype]
  | @insert a s ha ih =>
      obtain ⟨hSumS, hEqS⟩ := ih
      let eqv : (↑(insert a s) → ℤ) ≃ ℤ × (s → ℤ) :=
        { toFun := fun m => (m ⟨a, Finset.mem_insert_self a s⟩, fun i => m ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i => if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun m => funext fun ⟨x, hx⟩ => by
            by_cases h : x = a; (subst h; simp); simp [h]
          right_inv := fun ⟨n, m⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
            have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne]) }
      have hSplit : ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), f i.1 (m i)) =
          f a (eqv m).1 * ∏ i : s, f i.1 ((eqv m).2 i) := fun m => by
        let G : ι → ℂ := fun i => if h : i ∈ insert a s then f i (m ⟨i, h⟩) else 0
        have h1 : (∏ i : ↑(insert a s), f i.1 (m i)) = ∏ i ∈ insert a s, G i :=
          (Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos i.2]).trans (Finset.prod_coe_sort (insert a s) G)
        rw [h1, Finset.prod_insert ha]
        have hGa : G a = f a (eqv m).1 := by simp only [G, dif_pos (Finset.mem_insert_self a s), eqv]; rfl
        have hGs : (∏ i ∈ s, G i) = ∏ i : s, f i.1 ((eqv m).2 i) :=
          (Finset.prod_coe_sort s G).symm.trans (Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos (Finset.mem_insert_of_mem i.2), eqv]; rfl)
        rw [hGa, hGs]
      have hSplitNorm : ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), ‖f i.1 (m i)‖) =
          ‖f a (eqv m).1‖ * ∏ i : s, ‖f i.1 ((eqv m).2 i)‖ := fun m => by
        have h1 : (∏ i : ↑(insert a s), ‖f i.1 (m i)‖) = ‖∏ i : ↑(insert a s), f i.1 (m i)‖ := (norm_prod _ _).symm
        rw [h1, hSplit m, norm_mul, norm_prod]
      have hSumProd : Summable (fun p : ℤ × (s → ℤ) => ‖f a p.1‖ * ∏ i : s, ‖f i.1 (p.2 i)‖) :=
        summable_prod_mul_nonneg (fun n => ‖f a n‖) (fun m : s → ℤ => ∏ i : s, ‖f i.1 (m i)‖)
          (hf a) hSumS (fun _ => norm_nonneg _) (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have hSumIns : Summable (fun m : ↑(insert a s) → ℤ => ∏ i : ↑(insert a s), ‖f i.1 (m i)‖) := by
        simp_rw [hSplitNorm]; exact hSumProd.comp_injective eqv.injective
      have hfa : Summable (f a) := (hf a).of_norm
      have hfs : Summable (fun m : s → ℤ => ∏ i : s, f i.1 (m i)) :=
        hSumS.of_norm_bounded (f := fun m : s → ℤ => ∏ i : s, f i.1 (m i)) fun m => by rw [norm_prod]
      have hfProd : Summable (fun p : ℤ × (s → ℤ) => f a p.1 * ∏ i : s, f i.1 (p.2 i)) :=
        hSumProd.of_norm_bounded (f := fun p : ℤ × (s → ℤ) => f a p.1 * ∏ i : s, f i.1 (p.2 i)) fun p => by rw [norm_mul, norm_prod]
      refine ⟨hSumIns, ?_⟩
      rw [Finset.prod_insert ha, hEqS, hfa.tsum_mul_tsum hfs hfProd, ← eqv.tsum_eq]
      exact tsum_congr fun m => (hSplit m).symm

private lemma prod_tsum_eq_tsum_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℤ → ℂ) (hf : ∀ i, Summable (fun n : ℤ => ‖f i n‖)) :
    Summable (fun m : ι → ℤ => ∏ i : ι, ‖f i (m i)‖) ∧
      (∏ i : ι, ∑' n : ℤ, f i n) = ∑' m : ι → ℤ, ∏ i : ι, f i (m i) := by
  let U : Finset ι := Finset.univ
  obtain ⟨hS, hE⟩ := summable_and_prod_tsum_finset U f hf
  let eqv : (ι → ℤ) ≃ (U → ℤ) :=
    { toFun := fun m i => m i.1, invFun := fun m i => m ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hNorm : ∀ m : ι → ℤ, (∏ i : ι, ‖f i (m i)‖) = ∏ i : U, ‖f i.1 (eqv m i)‖ := fun m =>
    (Finset.prod_coe_sort U (fun i => ‖f i (m i)‖)).symm
  have hVal : ∀ m : ι → ℤ, (∏ i : ι, f i (m i)) = ∏ i : U, f i.1 (eqv m i) := fun m =>
    (Finset.prod_coe_sort U (fun i => f i (m i))).symm
  refine ⟨by simp_rw [hNorm]; exact hS.comp_injective eqv.injective, ?_⟩
  rw [hE, ← eqv.tsum_eq]; exact tsum_congr fun m => (hVal m).symm

/-- 4D compact `U(1)` Villain partition function on the periodic 4-torus `T⁴(L)`. -/
def villainPartitionFn4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  ∫ A : TorusConfig4D L, (∏ p : Cell L 2, villainWeightU1 β (torusPlaqAngle L A p)) ∂(μTorus4D L)

/-- **Exact 4D Banks–Myerson–Kogut (1977) / Peskin (1978) Villain Duality on `T⁴(L)`:**
Integrating out the compact `U(1)` 1-form gauge field `A ∈ (ℝ / 2πℤ)^{C¹}` produces the exact
dual-plaquette partition function summed over coclosed integer 2-cochains `m ∈ ℤ^{C²}` obeying
`d₁* m = 0` with Boltzmann weight `exp(-‖m‖² / (2β))`. -/
theorem villain_4d_dual_coclosed_expansion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) :
    villainPartitionFn4D L β =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Cell L 2) *
        ∑' m : {m : SCochain ℤ L 2 // sdAdj ℤ L 1 m = 0},
          Real.exp (-((cochainDot ℤ m.1 m.1 : ℝ) / (2 * β))) := by
  have hSum1 : Summable (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2 / (2 * β)))) := summable_exp_neg_sq_div hβ
  have hSumNorm : ∀ A : TorusConfig4D L, ∀ p : Cell L 2,
      Summable (fun n : ℤ => ‖(Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char n (torusPlaqAngle L A p)‖) := fun A p => by
    refine hSum1.congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
  let w : SCochain ℤ L 2 → ℝ := fun m => ∏ p : Cell L 2, Real.exp (-((m p : ℝ) ^ 2 / (2 * β)))
  have hwEq : ∀ m : SCochain ℤ L 2, w m = Real.exp (-((cochainDot ℤ m m : ℝ) / (2 * β))) := fun m => by
    dsimp only [w]; rw [← Real.exp_sum]; congr 1; unfold cochainDot
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_; push_cast; ring
  have hSumW : Summable w := by
    have h := (prod_tsum_eq_tsum_pi (fun (_ : Cell L 2) (n : ℤ) => (Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ))
      (fun _ => hSum1.congr fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
    refine h.congr fun m => Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  let g : SCochain ℤ L 2 → TorusConfig4D L → ℂ := fun m A =>
    (w m : ℂ) * ∏ p : Cell L 2, u1Char (m p) (torusPlaqAngle L A p)
  have hPointwise : ∀ A : TorusConfig4D L,
      ((∏ p : Cell L 2, villainWeightU1 β (torusPlaqAngle L A p) : ℝ) : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (Cell L 2) * ∑' m : SCochain ℤ L 2, g m A := fun A => by
    rw [Complex.ofReal_prod]
    simp_rw [villainWeightU1_poisson_expansion hβ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [(prod_tsum_eq_tsum_pi (fun p n => (Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char n (torusPlaqAngle L A p)) (hSumNorm A)).2]
    exact tsum_congr fun m => by simp only [g, w, Finset.prod_mul_distrib, Complex.ofReal_prod]
  have hMeas : ∀ m : SCochain ℤ L 2, AEStronglyMeasurable (g m) (μTorus4D L) := fun m =>
    (continuous_const.mul (continuous_finsetProd _ fun p _ => (continuous_u1Char (m p)).comp (continuous_torusPlaqAngle L p))).aestronglyMeasurable
  have hNormG : ∀ m : SCochain ℤ L 2, ∀ A : TorusConfig4D L, ‖g m A‖ₑ = ENNReal.ofReal (w m) := fun m A => by
    have hwnn : 0 ≤ w m := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hNormR : ‖g m A‖ = w m := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwnn, norm_prod, norm_u1Char, Finset.prod_const_one, mul_one]
    rw [← ofReal_norm, hNormR]
  have hSumTop : (∑' m : SCochain ℤ L 2, ∫⁻ A : TorusConfig4D L, ‖g m A‖ₑ ∂(μTorus4D L)) ≠ ⊤ := by
    simp_rw [hNormG, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hSumW]
    exact ENNReal.ofReal_ne_top
  have hC : (villainPartitionFn4D L β : ℂ) =
      (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Cell L 2) *
        ∑' m : {m : SCochain ℤ L 2 // sdAdj ℤ L 1 m = 0}, Real.exp (-((cochainDot ℤ m.1 m.1 : ℝ) / (2 * β))) : ℝ) : ℂ) := by
    unfold villainPartitionFn4D
    have hLiftInt : ((∫ A : TorusConfig4D L, ∏ p : Cell L 2, villainWeightU1 β (torusPlaqAngle L A p) ∂(μTorus4D L) : ℝ) : ℂ) =
        ∫ A : TorusConfig4D L, ((∏ p : Cell L 2, villainWeightU1 β (torusPlaqAngle L A p) : ℝ) : ℂ) ∂(μTorus4D L) :=
      integral_ofReal.symm
    rw [hLiftInt]
    simp_rw [hPointwise]
    rw [integral_const_mul, integral_tsum hMeas hSumTop]
    push_cast; congr 1
    have hIntG : ∀ m : SCochain ℤ L 2, ∫ A : TorusConfig4D L, g m A ∂(μTorus4D L) =
        if sdAdj ℤ L 1 m = 0 then (w m : ℂ) else 0 := fun m => by
      simp only [g, integral_const_mul, integral_torusPlaqAngle_char L m]; split_ifs <;> simp
    simp_rw [hIntG]
    rw [show (∑' i : SCochain ℤ L 2, if sdAdj ℤ L 1 i = 0 then (w i : ℂ) else 0) =
        ∑' i : SCochain ℤ L 2, Set.indicator {m : SCochain ℤ L 2 | sdAdj ℤ L 1 m = 0} (fun m => (w m : ℂ)) i from
        tsum_congr fun i => by simp [Set.indicator],
      ← tsum_subtype {m : SCochain ℤ L 2 | sdAdj ℤ L 1 m = 0} (fun m => (w m : ℂ))]
    exact tsum_congr fun a => by rw [hwEq a.1, Complex.ofReal_exp]; congr 1; push_cast; rfl
  exact Complex.ofReal_injective hC

end VillainDuality4D

/-! ### 3. Magnetic Monopole Current Conservation & Hodge Spin-Wave + Monopole Factorization -/

section MonopoleHodge

/-- Integer magnetic monopole 3-form current `k = d₂ n ∈ ℤ^{C³}` (dual 1-form worldline current). -/
def monopoleCurrent (L : Fin 4 → ℕ) (n : SCochain ℤ L 2) : SCochain ℤ L 3 := sd ℤ L 2 n

/-- **Exact Magnetic Monopole Current Conservation:** `d₃ k = d₃ (d₂ n) = 0` (closed 1D monopole
worldlines on the dual 4-torus `T⁴(L)`). -/
theorem monopoleCurrent_conserved (L : Fin 4 → ℕ) (n : SCochain ℤ L 2) :
    sd ℤ L 3 (monopoleCurrent L n) = 0 := sd_comp_sd ℤ L 2 n

/-- **Exact Lattice Bianchi Identity with Monopoles:** `d₂ (d₁ A + 2π n) = 2π k`. -/
theorem villain_fieldStrength_bianchi (L : Fin 4 → ℕ) (A : SCochain ℝ L 1) (n : SCochain ℤ L 2) :
    sd ℝ L 2 (fun p => sd ℝ L 1 A p + 2 * Real.pi * (n p : ℝ)) =
      fun c => 2 * Real.pi * (monopoleCurrent L n c : ℝ) := by
  let nR : SCochain ℝ L 2 := fun p => (n p : ℝ)
  have h1 : (fun p => sd ℝ L 1 A p + 2 * Real.pi * (n p : ℝ)) = sd ℝ L 1 A + (2 * Real.pi : ℝ) • nR := rfl
  rw [h1, map_add, sd_comp_sd ℝ L 1 A, zero_add, map_smul]
  ext c; simp only [nR, Pi.smul_apply, smul_eq_mul, monopoleCurrent, sd, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring

/-- **Exact Hodge Spin-Wave + Magnetic Monopole Orthogonal Action Factorization:**
For every integer plaquette field `n ∈ ℤ^{C²}` on `T⁴(L)`, `2π n` splits uniquely into a pure
longitudinal spin-wave shift `d₁ A_n` and a coclosed monopole-sourced 2-form `n_⊥` (`d₁* n_⊥ = 0`,
`d₂ n_⊥ = 2π k`), decoupling the Villain quadratic action `‖d₁ A + 2π n‖² = ‖d₁ (A + A_n)‖² + ‖n_⊥‖²`
for EVERY real 1-form `A`. -/
theorem villain_action_hodge_factorization (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (n : SCochain ℤ L 2) :
    ∃ (A_n : SCochain ℝ L 1) (n_perp : SCochain ℝ L 2),
      (fun p => 2 * Real.pi * (n p : ℝ)) = sd ℝ L 1 A_n + n_perp ∧
      sdAdj ℝ L 1 n_perp = 0 ∧
      sd ℝ L 2 n_perp = (fun c => 2 * Real.pi * (monopoleCurrent L n c : ℝ)) ∧
      ∀ A : SCochain ℝ L 1,
        cochainDot ℝ (fun p => sd ℝ L 1 A p + 2 * Real.pi * (n p : ℝ))
                     (fun p => sd ℝ L 1 A p + 2 * Real.pi * (n p : ℝ)) =
          cochainDot ℝ (sd ℝ L 1 (A + A_n)) (sd ℝ L 1 (A + A_n)) + cochainDot ℝ n_perp n_perp := by
  let d1Map : EuclideanSpace ℝ (Cell L 1) →ₗ[ℝ] EuclideanSpace ℝ (Cell L 2) :=
    { toFun := fun X => WithLp.toLp 2 (sd ℝ L 1 X.ofLp)
      map_add' := fun X Y => by ext p; exact congrFun (map_add (sd ℝ L 1) X.ofLp Y.ofLp) p
      map_smul' := fun r X => by ext p; exact congrFun (map_smul (sd ℝ L 1) r X.ofLp) p }
  let W : Submodule ℝ (EuclideanSpace ℝ (Cell L 2)) := LinearMap.range d1Map
  let v : EuclideanSpace ℝ (Cell L 2) := WithLp.toLp 2 (fun p => 2 * Real.pi * (n p : ℝ))
  let w : W := W.orthogonalProjectionOnto v
  let u : EuclideanSpace ℝ (Cell L 2) := v - W.starProjection v
  obtain ⟨X_n, hX_n⟩ := w.2
  let A_n : SCochain ℝ L 1 := X_n.ofLp
  let n_perp : SCochain ℝ L 2 := u.ofLp
  have hDecomp : (fun p => 2 * Real.pi * (n p : ℝ)) = sd ℝ L 1 A_n + n_perp := by
    ext p; change v.ofLp p = (d1Map X_n).ofLp p + (v - w.1).ofLp p; rw [hX_n]; simp
  have hDecompPt : ∀ p : Cell L 2, 2 * Real.pi * (n p : ℝ) = sd ℝ L 1 A_n p + n_perp p := congrFun hDecomp
  have hOrth : ∀ X : SCochain ℝ L 1, cochainDot ℝ (sd ℝ L 1 X) n_perp = 0 := fun X => by
    have huMem : u ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hIn := (Submodule.mem_orthogonal W u).mp huMem (d1Map (WithLp.toLp 2 X)) ⟨WithLp.toLp 2 X, rfl⟩
    change ∑ p : Cell L 2, n_perp p * sd ℝ L 1 X p = 0 at hIn
    unfold cochainDot; rw [← hIn]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hCoclosed : sdAdj ℝ L 1 n_perp = 0 := by
    classical ext e
    have h := hOrth (Pi.single e (1 : ℝ))
    rw [cochainDot_sd_eq_sdAdj] at h
    unfold cochainDot at h; simpa [Pi.single_apply] using h
  have hBianchi : sd ℝ L 2 n_perp = fun c => 2 * Real.pi * (monopoleCurrent L n c : ℝ) := by
    have h := villain_fieldStrength_bianchi L (-A_n) n
    have hEq : (fun p => sd ℝ L 1 (-A_n) p + 2 * Real.pi * (n p : ℝ)) = n_perp := by
      ext p; rw [hDecompPt p, map_neg, Pi.neg_apply]; ring
    rwa [hEq] at h
  refine ⟨A_n, n_perp, hDecomp, hCoclosed, hBianchi, fun A => ?_⟩
  have hSum : (fun p => sd ℝ L 1 A p + 2 * Real.pi * (n p : ℝ)) = sd ℝ L 1 (A + A_n) + n_perp := by
    ext p; rw [hDecompPt p, map_add, Pi.add_apply, Pi.add_apply]; ring
  rw [hSum]
  have hCross : cochainDot ℝ (sd ℝ L 1 (A + A_n)) n_perp = 0 := hOrth (A + A_n)
  unfold cochainDot at hCross ⊢
  have hExp : ∀ p : Cell L 2, (sd ℝ L 1 (A + A_n) p + n_perp p) * (sd ℝ L 1 (A + A_n) p + n_perp p) =
      sd ℝ L 1 (A + A_n) p * sd ℝ L 1 (A + A_n) p + n_perp p * n_perp p + 2 * (sd ℝ L 1 (A + A_n) p * n_perp p) := fun _ => by ring
  simp_rw [Pi.add_apply, hExp, Finset.sum_add_distrib, ← Finset.mul_sum, hCross, mul_zero, add_zero]

/-- **Concrete Non-Trivial Monopole Sanity Check** on `T⁴(2)`: a single-plaquette Dirac string
generates a strictly nonzero integer magnetic monopole current `k₀ = d₂ n₀ ≠ 0` obeying exact
conservation `d₃ k₀ = 0`. -/
theorem exists_nonzero_conserved_monopole :
    ∃ n₀ : SCochain ℤ (isoL 2) 2,
      monopoleCurrent (isoL 2) n₀ ≠ 0 ∧ sd ℤ (isoL 2) 3 (monopoleCurrent (isoL 2) n₀) = 0 := by
  classical
  let d01 : Dir 2 := ⟨{0, 1}, by decide⟩
  let d012 : Dir 3 := ⟨{0, 1, 2}, by decide⟩
  let p₀ : Cell (isoL 2) 2 := (d01, 0)
  let c₀ : Cell (isoL 2) 3 := (d012, 0)
  let n₀ : SCochain ℤ (isoL 2) 2 := Pi.single p₀ 1
  refine ⟨n₀, fun h0 => ?_, monopoleCurrent_conserved (isoL 2) n₀⟩
  have hVal : monopoleCurrent (isoL 2) n₀ c₀ = 0 := congrFun h0 c₀
  have hEval : monopoleCurrent (isoL 2) n₀ c₀ = -1 := by
    unfold monopoleCurrent; simp only [sd, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, c₀, d012, n₀]
    have h0m : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have h1m : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have h2m : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    have h3m : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
    rw [dif_pos h0m, dif_pos h1m, dif_pos h2m, dif_neg h3m]
    have hE0 : ({0, 1, 2} : Finset (Fin 4)).erase 0 ≠ {0, 1} := by decide
    have hE1 : ({0, 1, 2} : Finset (Fin 4)).erase 1 ≠ {0, 1} := by decide
    have hE2 : ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by decide
    have hNe0a : (⟨({0, 1, 2} : Finset (Fin 4)).erase 0, card_erase_of_mem d012.2 h0m⟩, (0 : Vertex (isoL 2)) + stepVec (isoL 2) 0) ≠ p₀ :=
      fun h => hE0 (congrArg (fun q => q.1.1) h)
    have hNe0b : (⟨({0, 1, 2} : Finset (Fin 4)).erase 0, card_erase_of_mem d012.2 h0m⟩, (0 : Vertex (isoL 2))) ≠ p₀ :=
      fun h => hE0 (congrArg (fun q => q.1.1) h)
    have hNe1a : (⟨({0, 1, 2} : Finset (Fin 4)).erase 1, card_erase_of_mem d012.2 h1m⟩, (0 : Vertex (isoL 2)) + stepVec (isoL 2) 1) ≠ p₀ :=
      fun h => hE1 (congrArg (fun q => q.1.1) h)
    have hNe1b : (⟨({0, 1, 2} : Finset (Fin 4)).erase 1, card_erase_of_mem d012.2 h1m⟩, (0 : Vertex (isoL 2))) ≠ p₀ :=
      fun h => hE1 (congrArg (fun q => q.1.1) h)
    have hNe2a : (⟨({0, 1, 2} : Finset (Fin 4)).erase 2, card_erase_of_mem d012.2 h2m⟩, (0 : Vertex (isoL 2)) + stepVec (isoL 2) 2) ≠ p₀ := fun h => by
      have hv : ((0 : Vertex (isoL 2)) + stepVec (isoL 2) 2) 2 = (0 : ZMod 2) := congrFun (congrArg Prod.snd h) 2
      simp [stepVec] at hv
    have hEq2b : (⟨({0, 1, 2} : Finset (Fin 4)).erase 2, card_erase_of_mem d012.2 h2m⟩, (0 : Vertex (isoL 2))) = p₀ :=
      Prod.ext (Subtype.ext hE2) rfl
    have hS2 : orientSign 2 {0, 1, 2} = 1 := by unfold orientSign; decide
    simp only [Pi.single_eq_of_ne hNe0a, Pi.single_eq_of_ne hNe0b, Pi.single_eq_of_ne hNe1a,
      Pi.single_eq_of_ne hNe1b, Pi.single_eq_of_ne hNe2a, hEq2b, Pi.single_eq_same, hS2]; norm_num
  omega

end MonopoleHodge

/-! ### 4. Master Theorem: 4D Compact `U(1)` Confinement, Villain Duality & Free-Photon Contrast -/

/-- **4D Compact `U(1)` Lattice Gauge Theory Master Theorem:**
Packages all verified results for 4D compact `U(1)` Wilson/Villain LGT and the deconfined free 4D
lattice photon (non-compact Gaussian spin-wave) contrast:
1. Exact 4D Osterwalder–Schrader reflection positivity for all bounded measurable positive-time
   observables and all `β : ℝ`, plus exact single-plaquette Wilson loop `I_q(β) / I_0(β) ∈ (0, 1)`.
2. Nonempty strong-coupling window with volume-uniform strict Wilson-loop area law for every
   nonzero integer charge `q ≠ 0` and volume-uniform exponential decay of connected plaquette
   correlations (mass gap `m(β) > 0`, non-vacuous single-plaquette variance `> 0`).
3. Exact 4D Villain Poisson summation, exact Banks–Myerson–Kogut / Peskin coclosed dual-plaquette
   duality (`d₁* m = 0`), exact Hodge spin-wave + monopole action factorization, exact monopole
   current conservation (`d₃ (d₂ n) = 0`), and a concrete nonzero conserved monopole loop on `T⁴(2)`.
4. Exact free 4D lattice photon (non-compact Gaussian spin-wave) perimeter law with vanishing
   string tension (`σ_SW = 0`) on every isotropic 4-torus `T⁴(N)` (`N ≥ 2`), contrasting the
   deconfined Gaussian photon against compact strong-coupling area-law confinement. -/
theorem lattice_u1_d4_confinement_and_villain_duality_master :
    -- (1) Exact 4D compact U(1) OS reflection positivity & single-plaquette check
    (∀ (Lx Ly Lz T : ℕ) (β : ℝ) (F : Config4D (Z2D4.symL Lx Ly Lz T) → ℝ),
      Measurable F → (∃ C : ℝ, ∀ U, |F U| ≤ C) → SupportedInPosHalf4D F →
      0 ≤ osExpect4D β F F) ∧
    (∀ (q : ℤ) (β : ℝ), 0 < β → q ≠ 0 →
      singlePlaqWilsonExpect q β = ((besselIZ q β / besselIZ 0 β : ℝ) : ℂ) ∧
      0 < besselIZ q β / besselIZ 0 β ∧ besselIZ q β / besselIZ 0 β < 1) ∧
    -- (2) Nonempty strong-coupling window: volume-uniform area law (all q ≠ 0) & mass gap
    (∃ β₀ : ℝ, 0 < β₀ ∧ InStrongCouplingWindow β₀ ∧ InGapWindow β₀ ∧
      (∀ (q : ℤ), q ≠ 0 → ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), 1 ≤ R → 1 ≤ T →
        ‖wilsonExpect4D q L R T hR hT y₀ z₀ β₀‖ ≤ Real.exp (-u1CoupledStringTension β₀ * ((R * T : ℕ) : ℝ))) ∧
      (∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L),
        |connPlaqCorr4D L p₁ p₂ β₀| ≤ u1GapPrefactor β₀ * Real.exp (-u1MassGapLowerBound β₀ * (SUND4Gap.plaqDist4D p₁ p₂ : ℝ))) ∧
      0 < connPlaqCorr4D SU2D4Coupled.singlePlaqBox SU2D4Coupled.singlePlaq0 SU2D4Coupled.singlePlaq0 β₀) ∧
    -- (3) Exact 4D Villain duality (d₁* m = 0), Hodge spin-wave/monopole split & nonzero monopole loop
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, 0 < β →
      villainPartitionFn4D L β =
        (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (Cell L 2) *
          ∑' m : {m : SCochain ℤ L 2 // sdAdj ℤ L 1 m = 0},
            Real.exp (-((cochainDot ℤ m.1 m.1 : ℝ) / (2 * β)))) ∧
    (∃ n₀ : SCochain ℤ (isoL 2) 2,
      monopoleCurrent (isoL 2) n₀ ≠ 0 ∧ sd ℤ (isoL 2) 3 (monopoleCurrent (isoL 2) n₀) = 0) ∧
    -- (4) Exact free 4D lattice photon (spin-wave) perimeter law & zero string tension contrast
    (∀ (N R T : ℕ) [NeZero N], 2 ≤ N → ∀ {β : ℝ}, 0 < β → ∀ (q : ℤ),
      ∀ (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N),
        let J := rectLoopCurrentZM N R T hR hRN hT hTN
        Real.exp (-((27 * (q : ℝ) ^ 2) / (8 * β)) * (2 * (R : ℝ) + 2 * (T : ℝ))) ≤
          (spinWaveWilsonExpect (isoL N) β q J).re ∧
        -(Real.log (spinWaveWilsonExpect (isoL N) β q J).re) / ((R : ℝ) * (T : ℝ)) ≤
          (27 * (q : ℝ) ^ 2 / (4 * β)) * (1 / (R : ℝ) + 1 / (T : ℝ))) := by
  refine ⟨fun _ _ _ _ β _ hM hB hSupp => u1_4d_os_reflection_positivity β hM hB hSupp,
    fun q β hβ hq => by
      have hb := singlePlaqWilsonExpect_bounds hq hβ
      rw [singlePlaqWilsonExpect_eq, Complex.ofReal_re] at hb
      exact ⟨singlePlaqWilsonExpect_eq q β, hb⟩, ?_,
    fun L _ β hβ => villain_4d_dual_coclosed_expansion L hβ, exists_nonzero_conserved_monopole,
    fun N R T _ hN β hβ q hR hRN hT hTN =>
      let h := spinWave_rect_perimeter_law N R T hN hR hRN hT hTN hβ q
      ⟨h.2.2.1, h.2.2.2⟩⟩
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by
    rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
  have hDecayEq : u1CoupledDecayBase β₀ = 1 / 2 := by
    unfold u1CoupledDecayBase; rw [hexp]
    have hne : (2 : ℝ) ^ 45 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 46 * Real.exp 5 = 2 * ((2 : ℝ) ^ 45 * Real.exp 5) by ring]; field_simp [hne]
  have hStrongW : InStrongCouplingWindow β₀ := ⟨hβ0, by rw [hDecayEq]; norm_num⟩
  have hGapW : InGapWindow β₀ := ⟨hβ0, by
    have hCmp : 84 * (2 : ℝ) ^ 20 * Real.exp 3 ≤ (2 : ℝ) ^ 46 * Real.exp 5 := by
      have hE : Real.exp 3 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : (84 : ℝ) * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 46 := by norm_num
      exact mul_le_mul h2 hE (Real.exp_pos 3).le (by positivity)
    calc 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β₀) - 1))
        = (84 * (2 : ℝ) ^ 20 * Real.exp 3) * (Real.exp (2 * β₀) - 1) := by ring
      _ ≤ ((2 : ℝ) ^ 46 * Real.exp 5) * (Real.exp (2 * β₀) - 1) := mul_le_mul_of_nonneg_right hCmp (by rw [hexp]; exact hinv.le)
      _ = 1 := by rw [hexp]; field_simp [show (2 : ℝ) ^ 46 * Real.exp 5 ≠ 0 by positivity]⟩
  exact ⟨β₀, hβ0, hStrongW, hGapW,
    fun q hq L R T hR hT y₀ z₀ hR1 hT1 => wilsonExpect4D_area_law_uniform hq hStrongW L R T hR1 hT1 hR hT y₀ z₀,
    fun L p₁ p₂ => connPlaqCorr4D_uniform_exp_decay hGapW L p₁ p₂,
    connPlaqCorr4D_singlePlaq_pos β₀⟩

end
end EverythingIsALie.LatticeGauge.U1D4Villain
