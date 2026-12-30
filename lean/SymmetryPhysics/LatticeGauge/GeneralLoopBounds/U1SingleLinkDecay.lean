/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralAreaLaw
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4StrongAreaLaw

/-!
# Single-Link Conditioning Gaussian Decay & No Universal Linear-Length Bound in 4D `U(1)` Villain

Proves a rigorous **expectation upper bound** for 4D compact `U(1)` Villain LGT at **every**
coupling `β > 0` via single-link 6-plaquette Gaussian conditioning, and deduces that NO
universal linear-length lower bound `exp(-c * ‖J‖₁)` can hold over all closed integer
1-currents `J : ClosedCurrentZ4` at any `β > 0`:

1. `u1CurrentBoxExpect_le_singleLink_charge_decay`: for every box `[lo, lo + L)` containing `J`,
   every link `e₀ ∈ ℤ⁴`, and every `β > 0`,
   `u1CurrentBoxExpect lo L J.1 β ≤ singleLinkDecayConst β * Real.exp (-((J.1 e₀ : ℝ) ^ 2 / (24 * β)))`.
2. `u1BulkWilson_le_singleLink_charge_decay`: infinite-volume transfer to `u1BulkWilson β J`
   at EVERY `β > 0`.
3. `u1BulkWilson_no_universal_linear_length_bound`: for EVERY `β > 0` and EVERY `c : ℝ`,
   there exists `J : ClosedCurrentZ4` (explicitly `q • plaqCurrentZ4 refSpatialPlaqZ4` for large `q`)
   such that `u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))`.
-/

open scoped Real BigOperators Topology
open Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Pointwise Lower Bound on `villainWeightU1` & Single-Link Incidence -/

/-- Universal pointwise lower bound `exp(-(β/2) π²) ≤ villainWeightU1 β u` for every `β > 0`
and every `u ∈ U(1)`. -/
lemma villainWeightU1_ge_exp_neg_pi_sq {β : ℝ} (hβ : 0 < β) (u : U1) :
    Real.exp (-(β / 2) * Real.pi ^ 2) ≤ villainWeightU1 β u := by
  refine QuotientAddGroup.induction_on u fun t => ?_
  rw [villainWeightU1_coe]
  unfold villainWeight
  let n : ℤ := ⌊t / (2 * Real.pi) + 1 / 2⌋
  have hPi : 0 < 2 * Real.pi := by positivity
  have hDiff : |t - 2 * Real.pi * (n : ℝ)| ≤ Real.pi := by
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (t / (2 * Real.pi) + 1 / 2)) hPi.le
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / (2 * Real.pi) + 1 / 2)) hPi
    have hEq : 2 * Real.pi * (t / (2 * Real.pi) + 1 / 2) = t + Real.pi := by field_simp [Real.pi_ne_zero]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hSq : (t - 2 * Real.pi * (n : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDiff 2
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans ((summable_villainWeight hβ t).le_tsum n fun _ _ => (Real.exp_pos _).le)

/-- Signed incidence coefficient `(d₁ δ_{c₀})_p ∈ {-1, 0, 1}` of link `c₀` in plaquette `p`. -/
private def linkPlaqSign {L : Fin 4 → ℕ} (c₀ : BoxCell L 1) (p : BoxCell L 2) : ℤ :=
  bd ℤ L 1 (fun e => if e = c₀ then 1 else 0) p

private lemma linkPlaqSign_eq_zero_of_notMem {L : Fin 4 → ℕ} {c₀ : BoxCell L 1} {p : BoxCell L 2}
    (hp : p ∉ edgeIncPlaqs c₀) : linkPlaqSign c₀ p = 0 := by
  unfold linkPlaqSign; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · rw [dif_pos hμ]
    have hNotE : c₀ ∉ boxPlaqEdges p := fun h => hp ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p c₀).mp h)
    have hNeP : boxFacePlus p μ hμ ≠ c₀ := fun hEq => hNotE (by
      unfold boxPlaqEdges; exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hEq]⟩)
    have hNeM : boxFaceMinus p μ hμ ≠ c₀ := fun hEq => hNotE (by
      unfold boxPlaqEdges; exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp [hEq]⟩)
    rw [if_neg hNeP, if_neg hNeM, sub_self, mul_zero]
  · rw [dif_neg hμ]

private lemma linkPlaqSign_abs_le_one {L : Fin 4 → ℕ} (c₀ : BoxCell L 1) (p : BoxCell L 2) :
    |linkPlaqSign c₀ p| ≤ 1 := by
  unfold linkPlaqSign; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  have hAtMostOne : ∀ μ₁ μ₂ : Fin 4, ∀ (h₁ : μ₁ ∈ p.1.1.1) (h₂ : μ₂ ∈ p.1.1.1),
      (boxFacePlus p μ₁ h₁ = c₀ ∨ boxFaceMinus p μ₁ h₁ = c₀) →
      (boxFacePlus p μ₂ h₂ = c₀ ∨ boxFaceMinus p μ₂ h₂ = c₀) → μ₁ = μ₂ := fun μ₁ μ₂ h₁ h₂ hc₁ hc₂ => by
    have hDir1 : p.1.1.1.erase μ₁ = c₀.1.1.1 := by
      rcases hc₁ with h | h <;> exact congrArg (fun e : BoxCell L 1 => e.1.1.1) h
    have hDir2 : p.1.1.1.erase μ₂ = c₀.1.1.1 := by
      rcases hc₂ with h | h <;> exact congrArg (fun e : BoxCell L 1 => e.1.1.1) h
    by_contra hne
    have hMem : μ₁ ∈ p.1.1.1.erase μ₂ := Finset.mem_erase.mpr ⟨hne, h₁⟩
    rw [hDir2, ← hDir1] at hMem
    exact (Finset.notMem_erase μ₁ p.1.1.1) hMem
  have hTermLe : ∀ μ : Fin 4, ∀ hμ : μ ∈ p.1.1.1,
      |(orientSign μ p.1.1.1 : ℤ) * ((if boxFacePlus p μ hμ = c₀ then 1 else 0) -
        (if boxFaceMinus p μ hμ = c₀ then 1 else 0))| ≤ 1 := fun μ hμ => by
    have hNePM : boxFacePlus p μ hμ ≠ boxFaceMinus p μ hμ := fun hEq => by
      have hμEq := congrFun (congrArg (fun e : BoxCell L 1 => e.1.2) hEq) μ
      have hVal := congrArg Fin.val hμEq
      simp only [boxFacePlus, boxFaceMinus, boxStep_self] at hVal; omega
    have hOri : |(orientSign μ p.1.1.1 : ℤ)| = 1 := by unfold orientSign; simp [abs_pow]
    rw [abs_mul, hOri, one_mul]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hNePM
    · norm_num
    · norm_num
    · norm_num
  by_cases hEx : ∃ μ : Fin 4, ∃ hμ : μ ∈ p.1.1.1, boxFacePlus p μ hμ = c₀ ∨ boxFaceMinus p μ hμ = c₀
  · rcases hEx with ⟨μ₀, hμ₀, hc₀⟩
    rw [Finset.sum_eq_single μ₀]
    · rw [dif_pos hμ₀]; exact hTermLe μ₀ hμ₀
    · intro μ _ hne; by_cases hμ : μ ∈ p.1.1.1
      · rw [dif_pos hμ]
        have hNot : ¬(boxFacePlus p μ hμ = c₀ ∨ boxFaceMinus p μ hμ = c₀) := fun hc => hne (hAtMostOne μ μ₀ hμ hμ₀ hc hc₀)
        push Not at hNot; rw [if_neg hNot.1, if_neg hNot.2, sub_self, mul_zero]
      · rw [dif_neg hμ]
    · intro h; exact absurd (Finset.mem_univ μ₀) h
  · push Not at hEx
    rw [Finset.sum_eq_zero fun μ _ => by
      by_cases hμ : μ ∈ p.1.1.1
      · rw [dif_pos hμ, if_neg (hEx μ hμ).1, if_neg (hEx μ hμ).2, sub_self, mul_zero]
      · rw [dif_neg hμ], abs_zero]
    norm_num

private lemma boxPlaqAngle_update_add {L : Fin 4 → ℕ} (A : BoxConfig4D L) (c₀ : BoxCell L 1)
    (u : U1) (p : BoxCell L 2) :
    boxPlaqAngle L (fun e => if e = c₀ then u + A e else A e) p =
      boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u := by
  have hSumSmul : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℤ), (∑ μ ∈ s, f μ) • u = ∑ μ ∈ s, (f μ) • u := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_zsmul, ih, Finset.sum_insert ha]
  unfold boxPlaqAngle linkPlaqSign
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hSumSmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · simp only [dif_pos hμ]
    rw [mul_zsmul, sub_zsmul]
    split_ifs <;> simp [smul_add, smul_sub] <;> abel
  · simp only [dif_neg hμ, zero_zsmul, add_zero]

private lemma boxWilsonLoop_update_add {L : Fin 4 → ℕ} (J : BCochain ℤ L 1) (A : BoxConfig4D L)
    (c₀ : BoxCell L 1) (u : U1) :
    boxWilsonLoop L 1 J (fun e => if e = c₀ then u + A e else A e) =
      u1Char (J c₀) u * boxWilsonLoop L 1 J A := by
  unfold boxWilsonLoop
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
      ← Finset.mul_prod_erase Finset.univ (fun e => u1Char (1 * J e) (A e)) (Finset.mem_univ c₀)]
  simp only [one_mul, ↓reduceIte, u1Char_add]
  have hRest : ∏ e ∈ Finset.univ.erase c₀, u1Char (J e) (if e = c₀ then u + A e else A e) =
      ∏ e ∈ Finset.univ.erase c₀, u1Char (J e) (A e) :=
    Finset.prod_congr rfl fun e he => by rw [if_neg (Finset.ne_of_mem_erase he)]
  rw [hRest]; ring

/-! ### 2. Single-Link 6-Plaquette Gaussian Conditioning Bound (`∀ β > 0`) -/

/-- Explicit β-dependent prefactor in the single-link Gaussian charge-decay upper bound. -/
def singleLinkDecayConst (β : ℝ) : ℝ :=
  Real.exp (3 * β * Real.pi ^ 2) *
    (max 1 (Real.sqrt (1 / (2 * Real.pi * β)) * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6

lemma singleLinkDecayConst_pos {β : ℝ} : 0 < singleLinkDecayConst β := by
  unfold singleLinkDecayConst
  have h1 : (1 : ℝ) ≤ max 1 (Real.sqrt (1 / (2 * Real.pi * β)) *
      ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) := le_max_left _ _
  positivity

private lemma u1Char_add_charge (q₁ q₂ : ℤ) (θ : U1) :
    u1Char (q₁ + q₂) θ = u1Char q₁ θ * u1Char q₂ θ :=
  QuotientAddGroup.induction_on θ fun φ => by
    rw [u1Char_coe, u1Char_coe, u1Char_coe, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma u1Char_sum_charge {ι : Type*} (s : Finset ι) (f : ι → ℤ) (θ : U1) :
    u1Char (∑ i ∈ s, f i) θ = ∏ i ∈ s, u1Char (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, u1Char_add_charge, ih]

private lemma prod_tsum_finset_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ → ℂ) (hf : ∀ i, Summable (fun n : ℤ => ‖f i n‖)) :
    Summable (fun m : s → ℤ => ∏ i : s, ‖f i.1 (m i)‖) ∧
      (∏ i ∈ s, ∑' n : ℤ, f i n) = ∑' m : s → ℤ, ∏ i : s, f i.1 (m i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Finset.prod_empty]; rw [tsum_fintype]; simp
  | insert a s ha ih =>
    rcases ih with ⟨hSumS, hEqS⟩
    let eqv : (↑(insert a s) → ℤ) ≃ ℤ × (s → ℤ) :=
      { toFun := fun m => (m ⟨a, Finset.mem_insert_self a s⟩, fun i => m ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
        invFun := fun p i => if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩,
        left_inv := fun m => funext fun ⟨x, hx⟩ => by by_cases h : x = a <;> simp [h],
        right_inv := fun ⟨n, m⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
          have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne]) }
    have hSplit : ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), f i.1 (m i)) =
        f a (eqv m).1 * ∏ i : s, f i.1 ((eqv m).2 i) := fun m => by
      let G : ι → ℂ := fun i => if h : i ∈ insert a s then f i (m ⟨i, h⟩) else 0
      rw [(Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos i.2]).trans (Finset.prod_coe_sort (insert a s) G),
        Finset.prod_insert ha]
      refine congrArg₂ (· * ·) (by simp only [G, dif_pos (Finset.mem_insert_self a s), eqv]; rfl)
        ((Finset.prod_coe_sort s G).symm.trans (Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos (Finset.mem_insert_of_mem i.2), eqv]; rfl))
    have hSplitNorm : ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), ‖f i.1 (m i)‖) =
        ‖f a (eqv m).1‖ * ∏ i : s, ‖f i.1 ((eqv m).2 i)‖ := fun m => by
      rw [← norm_prod, hSplit m, norm_mul, norm_prod]
    have hSumProd : Summable (fun p : ℤ × (s → ℤ) => ‖f a p.1‖ * ∏ i : s, ‖f i.1 (p.2 i)‖) :=
      summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (c := (∑' n : ℤ, ‖f a n‖) * (∑' m : s → ℤ, ∏ i : s, ‖f i.1 (m i)‖)) fun F =>
        calc ∑ p ∈ F, ‖f a p.1‖ * ∏ i : s, ‖f i.1 (p.2 i)‖
            ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖f a p.1‖ * ∏ i : s, ‖f i.1 (p.2 i)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
                fun _ _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = (∑ n ∈ F.image Prod.fst, ‖f a n‖) * (∑ m ∈ F.image Prod.snd, ∏ i : s, ‖f i.1 (m i)‖) := by rw [Finset.sum_product, Finset.sum_mul_sum]
          _ ≤ _ := mul_le_mul ((hf a).sum_le_tsum _ fun _ _ => norm_nonneg _)
              (hSumS.sum_le_tsum _ fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (tsum_nonneg fun _ => norm_nonneg _)
    refine ⟨by simp_rw [hSplitNorm]; exact hSumProd.comp_injective eqv.injective, ?_⟩
    rw [Finset.prod_insert ha, hEqS,
      (hf a).of_norm.tsum_mul_tsum (hSumS.of_norm_bounded fun m => by rw [norm_prod])
        (hSumProd.of_norm_bounded fun p => by rw [norm_mul, norm_prod]), ← eqv.tsum_eq]
    exact tsum_congr fun m => (hSplit m).symm

/-- Core 1D `U(1)` integral bound for the `q`-th Fourier mode of a product of `≤ 6` Villain weights. -/
private lemma norm_integral_u1Char_prod_villain_le {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 < β)
    (c₀ : BoxCell L 1) (q : ℤ) (A : BoxConfig4D L) :
    ‖∫ u : U1, u1Char q u *
        ((∏ p ∈ edgeIncPlaqs c₀, villainWeightU1 β (boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u) : ℝ) : ℂ)
        ∂u1HaarMeasure‖ ≤
      (max 1 (Real.sqrt (1 / (2 * Real.pi * β)) * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 *
        Real.exp (-((q : ℝ) ^ 2 / (24 * β))) := by
  let K := edgeIncPlaqs c₀
  let pre : ℝ := Real.sqrt (1 / (2 * Real.pi * β))
  have hPreNn : 0 ≤ pre := Real.sqrt_nonneg _
  have hSum1 : Summable fun r : ℤ => Real.exp (-((r : ℝ) ^ 2 / (2 * β))) := by
    simpa only [show ∀ r : ℤ, -((r : ℝ) ^ 2 / (2 * β)) = -((1 / (2 * β)) * (r : ℝ) ^ 2) by intro r; ring] using
      summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * β))
  have hSum2 : Summable fun r : ℤ => Real.exp (-((r : ℝ) ^ 2 / (4 * β))) := by
    simpa only [show ∀ r : ℤ, -((r : ℝ) ^ 2 / (4 * β)) = -((1 / (4 * β)) * (r : ℝ) ^ 2) by intro r; ring] using
      summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * β))
  have hSumProd1 : Summable fun m : K → ℤ => ∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) :=
    (tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hSum1 K).1
  have hSumProd2 := tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hSum2 K
  -- Expand the finite product of Villain weights as a `tsum` over `m : K → ℤ`:
  let term : (K → ℤ) → U1 → ℂ := fun m u =>
    (∏ p : K, (Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char (m p) (boxPlaqAngle L A p.1)) *
      u1Char (q + ∑ p : K, linkPlaqSign c₀ p.1 * m p) u
  have hExp : ∀ u : U1,
      u1Char q u * ((∏ p ∈ K, villainWeightU1 β (boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u) : ℝ) : ℂ) =
      (pre ^ K.card : ℂ) * ∑' m : K → ℤ, term m u := fun u => by
    rw [Complex.ofReal_prod]
    simp_rw [villainWeightU1_poisson_expansion hβ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.ofReal_pow, ← mul_assoc,
      mul_comm (u1Char q u), mul_assoc]
    congr 1
    have hTsumProd : (∏ p ∈ K, ∑' r : ℤ, (Real.exp (-((r : ℝ) ^ 2 / (2 * β))) : ℂ) *
          u1Char r (boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u)) =
        ∑' m : K → ℤ, ∏ p : K, (Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ) *
          u1Char (m p) (boxPlaqAngle L A p.1 + (linkPlaqSign c₀ p.1) • u) :=
      (prod_tsum_finset_complex K (fun p r => (Real.exp (-((r : ℝ) ^ 2 / (2 * β))) : ℂ) *
        u1Char r (boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u)) fun _ =>
        hSum1.congr fun r => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]).2
    rw [hTsumProd, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [term]
    simp_rw [u1Char_add, u1Char_zsmul, ← mul_assoc]
    rw [Finset.prod_mul_distrib, mul_comm (u1Char q u), mul_assoc, u1Char_add_charge, u1Char_sum_charge]
    congr 1; rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun p _ => by rw [mul_comm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hExp), integral_const_mul]
  have hSwap : ∫ u : U1, (∑' m : K → ℤ, term m u) ∂u1HaarMeasure =
      ∑' m : K → ℤ, ∫ u : U1, term m u ∂u1HaarMeasure := by
    refine integral_tsum (fun m => (continuous_const.mul (continuous_u1Char _)).aestronglyMeasurable) ?_
    have hBound : ∀ m : K → ℤ, ∫⁻ u : U1, ‖term m u‖ₑ ∂u1HaarMeasure =
        ENNReal.ofReal (∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (2 * β)))) := fun m => by
      have hNorm : ∀ u : U1, ‖term m u‖ = ∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) := fun u => by
        dsimp only [term]
        rw [norm_mul, norm_u1Char, mul_one, norm_prod]
        exact Finset.prod_congr rfl fun p _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
      simp_rw [← ofReal_norm, hNorm]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hBound]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hSumProd1]
    exact ENNReal.ofReal_ne_top
  rw [hSwap, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hPreNn]
  have hIntTerm : ∀ m : K → ℤ,
      ‖∫ u : U1, term m u ∂u1HaarMeasure‖ ≤
        Real.exp (-((q : ℝ) ^ 2 / (24 * β))) * ∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (4 * β))) := fun m => by
    dsimp only [term]; rw [integral_const_mul, integral_u1Char]
    split_ifs with hZero
    · rw [mul_one, norm_prod]
      have hProdNorm : (∏ p : K, ‖(Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char (m p) (boxPlaqAngle L A p.1)‖) =
          ∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) :=
        Finset.prod_congr rfl fun p _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
      rw [hProdNorm, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      -- Cauchy–Schwarz: `q² = (∑ σ_p m_p)² ≤ |K| ∑ m_p² ≤ 6 ∑ m_p²`!
      have hQEq : (q : ℝ) = -(∑ p : K, (linkPlaqSign c₀ p.1 : ℝ) * (m p : ℝ)) := by
        have hZ : (q : ℝ) + ∑ p : K, (linkPlaqSign c₀ p.1 : ℝ) * (m p : ℝ) = 0 := by exact_mod_cast hZero
        linarith
      have hCS : (q : ℝ) ^ 2 ≤ 6 * ∑ p : K, (m p : ℝ) ^ 2 := by
        rw [hQEq, neg_sq]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K)
          (fun p : K => (linkPlaqSign c₀ p.1 : ℝ)) (fun p : K => (m p : ℝ))
        have hSig : ∑ p : K, (linkPlaqSign c₀ p.1 : ℝ) ^ 2 ≤ 6 := by
          have hEach : ∀ p : K, (linkPlaqSign c₀ p.1 : ℝ) ^ 2 ≤ 1 := fun p => by
            have hA : |(linkPlaqSign c₀ p.1 : ℝ)| ≤ 1 := by exact_mod_cast linkPlaqSign_abs_le_one c₀ p.1
            rw [← sq_abs]; nlinarith [abs_nonneg (linkPlaqSign c₀ p.1 : ℝ)]
          calc ∑ p : K, (linkPlaqSign c₀ p.1 : ℝ) ^ 2 ≤ ∑ _p : K, (1 : ℝ) := Finset.sum_le_sum fun p _ => hEach p
            _ = (K.card : ℝ) := by simp
            _ ≤ 6 := by exact_mod_cast card_edgeIncPlaqs_le c₀
        exact h1.trans (mul_le_mul_of_nonneg_right hSig (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hSplit : ∑ p : K, -((m p : ℝ) ^ 2 / (2 * β)) =
          (-(∑ p : K, (m p : ℝ) ^ 2) / (4 * β)) + ∑ p : K, -((m p : ℝ) ^ 2 / (4 * β)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_div]; ring
      rw [hSplit]
      have hDiv : (q : ℝ) ^ 2 / (24 * β) ≤ (∑ p : K, (m p : ℝ) ^ 2) / (4 * β) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [neg_div]; linarith
    · rw [mul_zero, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hSumIntNorm : Summable fun m : K → ℤ => ‖∫ u : U1, term m u ∂u1HaarMeasure‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hIntTerm (hSumProd2.1.mul_left _)
  have hNormTsum : ‖∑' m : K → ℤ, ∫ u : U1, term m u ∂u1HaarMeasure‖ ≤
      Real.exp (-((q : ℝ) ^ 2 / (24 * β))) * (∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card := by
    calc ‖∑' m : K → ℤ, ∫ u : U1, term m u ∂u1HaarMeasure‖
        ≤ ∑' m : K → ℤ, ‖∫ u : U1, term m u ∂u1HaarMeasure‖ := norm_tsum_le_tsum_norm hSumIntNorm
      _ ≤ ∑' m : K → ℤ, Real.exp (-((q : ℝ) ^ 2 / (24 * β))) * ∏ p : K, Real.exp (-((m p : ℝ) ^ 2 / (4 * β))) :=
          hSumIntNorm.tsum_le_tsum hIntTerm (hSumProd2.1.mul_left _)
      _ = Real.exp (-((q : ℝ) ^ 2 / (24 * β))) * (∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card := by
          rw [tsum_mul_left, hSumProd2.2]
  have hPowLe : (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card ≤
      (max 1 (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 := by
    calc (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card
        ≤ (max 1 (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ K.card :=
          pow_le_pow_left₀ (mul_nonneg hPreNn (tsum_nonneg fun _ => (Real.exp_pos _).le)) (le_max_right _ _) _
      _ ≤ (max 1 (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 :=
          pow_le_pow_right₀ (le_max_left _ _) (card_edgeIncPlaqs_le c₀)
  calc pre ^ K.card * ‖∑' m : K → ℤ, ∫ u : U1, term m u ∂u1HaarMeasure‖
      ≤ pre ^ K.card * (Real.exp (-((q : ℝ) ^ 2 / (24 * β))) * (∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card) :=
        mul_le_mul_of_nonneg_left hNormTsum (pow_nonneg hPreNn _)
    _ = (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β)))) ^ K.card * Real.exp (-((q : ℝ) ^ 2 / (24 * β))) := by
        rw [mul_pow]; ring
    _ ≤ (max 1 (pre * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 * Real.exp (-((q : ℝ) ^ 2 / (24 * β))) :=
        mul_le_mul_of_nonneg_right hPowLe (Real.exp_pos _).le

private lemma continuous_villainWeightU1 {β : ℝ} (hβ : 0 < β) : Continuous (villainWeightU1 β) := by
  have hC : Continuous (fun u : U1 => (villainWeightU1 β u : ℂ)) := by
    have hEq : (fun u : U1 => (villainWeightU1 β u : ℂ)) = fun u =>
        (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) * ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m u :=
      funext fun u => villainWeightU1_poisson_expansion hβ u
    rw [hEq]
    refine continuous_const.mul (continuous_tsum (fun m => continuous_const.mul (continuous_u1Char m))
      (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * β))) fun m u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    exact le_of_eq (by congr 1; ring)
  exact Complex.continuous_re.comp hC

private lemma integral_box_haar_shift_swap {L : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c₀ : BoxCell L 1) (F : BoxConfig4D L → E) (hF : Continuous F) :
    ∫ A : BoxConfig4D L, F A ∂(μBox4D L) =
      ∫ A : BoxConfig4D L, (∫ u : U1, F (fun e => if e = c₀ then u + A e else A e) ∂u1HaarMeasure) ∂(μBox4D L) := by
  let shift : U1 → BoxConfig4D L → BoxConfig4D L := fun u A e => if e = c₀ then u + A e else A e
  have hContShiftFn : ∀ u : U1, Continuous (shift u) := fun u => continuous_pi fun e => by
    dsimp only [shift]; split_ifs
    · exact continuous_const.add (continuous_apply e)
    · exact continuous_apply e
  let shiftE : U1 → BoxConfig4D L ≃ᵐ BoxConfig4D L := fun u =>
    { toFun := shift u, invFun := shift (-u),
      left_inv := fun A => funext fun e => by dsimp only [shift]; split_ifs <;> simp,
      right_inv := fun A => funext fun e => by dsimp only [shift]; split_ifs <;> simp,
      measurable_toFun := (hContShiftFn u).measurable,
      measurable_invFun := (hContShiftFn (-u)).measurable }
  have hMP : ∀ u : U1, MeasurePreserving (shiftE u) (μBox4D L) (μBox4D L) := fun u =>
    measurePreserving_pi _ _ (f := fun (e : BoxCell L 1) (v : U1) => if e = c₀ then u + v else v) fun e => by
      split_ifs; exact measurePreserving_add_left_u1 u; exact MeasurePreserving.id u1HaarMeasure
  have hEach : ∀ u : U1, ∫ A : BoxConfig4D L, F A ∂(μBox4D L) = ∫ A : BoxConfig4D L, F (shift u A) ∂(μBox4D L) :=
    fun u => ((hMP u).integral_comp' F).symm
  have hAvg : ∫ A : BoxConfig4D L, F A ∂(μBox4D L) =
      ∫ u : U1, ∫ A : BoxConfig4D L, F (shift u A) ∂(μBox4D L) ∂u1HaarMeasure := by
    simp_rw [← hEach]; simp
  rw [hAvg]
  have hContShift : Continuous (fun p : U1 × BoxConfig4D L => shift p.1 p.2) :=
    continuous_pi fun e => by
      dsimp only [shift]; split_ifs
      · exact continuous_fst.add ((continuous_apply e).comp continuous_snd)
      · exact (continuous_apply e).comp continuous_snd
  exact MeasureTheory.integral_integral_swap (μ := u1HaarMeasure) (ν := μBox4D L)
    ((hF.comp hContShift).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma norm_boxVillainWilsonExpect_le_singleLink {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 < β)
    (Jb : BCochain ℤ L 1) (c₀ : BoxCell L 1) :
    ‖boxVillainWilsonExpect L β 1 Jb‖ ≤
      singleLinkDecayConst β * Real.exp (-((Jb c₀ : ℝ) ^ 2 / (24 * β))) := by
  have hContV : Continuous (villainWeightU1 β) := continuous_villainWeightU1 hβ
  have hContW : Continuous (boxVillainWeight L β) :=
    continuous_finsetProd _ fun q _ => hContV.comp (continuous_boxPlaqAngle L q)
  let K := edgeIncPlaqs c₀
  let Pout : BoxConfig4D L → ℝ := fun A => ∏ p ∈ Finset.univ.filter (fun p => p ∉ K), villainWeightU1 β (boxPlaqAngle L A p)
  let Gin : BoxConfig4D L → U1 → ℝ := fun A u =>
    ∏ p ∈ K, villainWeightU1 β (boxPlaqAngle L A p + (linkPlaqSign c₀ p) • u)
  have hWeightShift : ∀ (u : U1) (A : BoxConfig4D L),
      boxVillainWeight L β (fun e => if e = c₀ then u + A e else A e) = Pout A * Gin A u := fun u A => by
    unfold boxVillainWeight Pout Gin
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : BoxCell L 2 => p ∈ K), mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_) ?_
    · rw [boxPlaqAngle_update_add, linkPlaqSign_eq_zero_of_notMem (Finset.mem_filter.mp hp).2, zero_zsmul, add_zero]
    · have hFK : Finset.univ.filter (fun p : BoxCell L 2 => p ∈ K) = K := by ext p; simp
      rw [hFK]; exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_update_add]
  have hNumEq : ∫ A : BoxConfig4D L, boxWilsonLoop L 1 Jb A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L) =
      ∫ A : BoxConfig4D L, boxWilsonLoop L 1 Jb A * (Pout A : ℂ) *
        (∫ u : U1, u1Char (Jb c₀) u * (Gin A u : ℂ) ∂u1HaarMeasure) ∂(μBox4D L) := by
    rw [integral_box_haar_shift_swap c₀ (fun A => boxWilsonLoop L 1 Jb A * (boxVillainWeight L β A : ℂ))
      ((continuous_boxWilsonLoop L 1 Jb).mul (Complex.continuous_ofReal.comp hContW))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    simp_rw [boxWilsonLoop_update_add, hWeightShift, Complex.ofReal_mul]
    rw [show (∫ u : U1, u1Char (Jb c₀) u * boxWilsonLoop L 1 Jb A * ((Pout A : ℂ) * (Gin A u : ℂ)) ∂u1HaarMeasure) =
        ∫ u : U1, (boxWilsonLoop L 1 Jb A * (Pout A : ℂ)) * (u1Char (Jb c₀) u * (Gin A u : ℂ)) ∂u1HaarMeasure from
      integral_congr_ae (Filter.Eventually.of_forall fun u => by ring), integral_const_mul]
  have hZEq : boxVillainZ L β = ∫ A : BoxConfig4D L, Pout A * (∫ u : U1, Gin A u ∂u1HaarMeasure) ∂(μBox4D L) := by
    unfold boxVillainZ
    rw [integral_box_haar_shift_swap c₀ (boxVillainWeight L β) hContW]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    simp_rw [hWeightShift, integral_const_mul]
  have hZpos : 0 < boxVillainZ L β := boxVillainZ_pos L hβ
  unfold boxVillainWilsonExpect
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le, div_le_iff₀ hZpos, hNumEq, hZEq, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · have hContJoint : Continuous fun p : BoxConfig4D L × U1 => boxVillainWeight L β (fun e => if e = c₀ then p.2 + p.1 e else p.1 e) :=
      hContW.comp (continuous_pi fun e => by
        split_ifs
        · exact continuous_snd.add ((continuous_apply e).comp continuous_fst)
        · exact (continuous_apply e).comp continuous_fst)
    have hIntJoint : Integrable (fun p : BoxConfig4D L × U1 => boxVillainWeight L β (fun e => if e = c₀ then p.2 + p.1 e else p.1 e))
        ((μBox4D L).prod u1HaarMeasure) :=
      hContJoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntA : Integrable (fun A : BoxConfig4D L => Pout A * ∫ u : U1, Gin A u ∂u1HaarMeasure) (μBox4D L) := by
      refine hIntJoint.integral_prod_left.congr (Filter.Eventually.of_forall fun A => ?_)
      simp_rw [hWeightShift, integral_const_mul]
    exact hIntA.const_mul _
  · refine Filter.Eventually.of_forall fun A => ?_
    dsimp only
    have hPoutNn : 0 ≤ Pout A := Finset.prod_nonneg fun p _ => (villainWeightU1_pos hβ _).le
    have hGinLb : Real.exp (-3 * β * Real.pi ^ 2) ≤ ∫ u : U1, Gin A u ∂u1HaarMeasure := by
      have hPt : ∀ u : U1, Real.exp (-3 * β * Real.pi ^ 2) ≤ Gin A u := fun u => by
        have h1 : (Real.exp (-(β / 2) * Real.pi ^ 2)) ^ K.card ≤ Gin A u := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => villainWeightU1_ge_exp_neg_pi_sq hβ _
        have h2 : Real.exp (-3 * β * Real.pi ^ 2) ≤ (Real.exp (-(β / 2) * Real.pi ^ 2)) ^ K.card := by
          rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
          have hK6 : (K.card : ℝ) ≤ 6 := by exact_mod_cast card_edgeIncPlaqs_le c₀
          have hβπ : 0 ≤ β * Real.pi ^ 2 := by positivity
          nlinarith
        exact h2.trans h1
      have hContGin : Continuous (Gin A) :=
        continuous_finsetProd _ fun q _ => hContV.comp (continuous_const.add (continuous_id.zsmul _))
      have hMono := integral_mono (μ := u1HaarMeasure) (integrable_const (Real.exp (-3 * β * Real.pi ^ 2)))
        (hContGin.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hPt
      simpa using hMono
    rw [norm_mul, norm_mul, norm_boxWilsonLoop, one_mul, Complex.norm_real, Real.norm_of_nonneg hPoutNn]
    have hUb := norm_integral_u1Char_prod_villain_le hβ c₀ (Jb c₀) A
    have hExpCancel : Real.exp (3 * β * Real.pi ^ 2) * Real.exp (-3 * β * Real.pi ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    let M0 := (max 1 (Real.sqrt (1 / (2 * Real.pi * β)) * ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 *
      Real.exp (-((Jb c₀ : ℝ) ^ 2 / (24 * β)))
    unfold singleLinkDecayConst
    calc Pout A * ‖∫ u : U1, u1Char (Jb c₀) u * (Gin A u : ℂ) ∂u1HaarMeasure‖
        ≤ Pout A * M0 := mul_le_mul_of_nonneg_left hUb hPoutNn
      _ = (Real.exp (3 * β * Real.pi ^ 2) * M0) * (Pout A * Real.exp (-3 * β * Real.pi ^ 2)) := by
          have h1 : Real.exp (3 * β * Real.pi ^ 2) * M0 * (Pout A * Real.exp (-3 * β * Real.pi ^ 2)) =
              (Real.exp (3 * β * Real.pi ^ 2) * Real.exp (-3 * β * Real.pi ^ 2)) * (Pout A * M0) := by ring
          rw [h1, hExpCancel, one_mul]
      _ ≤ (Real.exp (3 * β * Real.pi ^ 2) * M0) * (Pout A * ∫ u : U1, Gin A u ∂u1HaarMeasure) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGinLb hPoutNn) (by positivity)
      _ = _ := by dsimp only [M0]; ring

/-- **Finite-Box Single-Link Conditioning Gaussian Decay (`∀ β > 0`):**
For every box `[lo, lo + L)` containing `J`, every link `e₀ ∈ ℤ⁴`, and every `β > 0`:
`u1CurrentBoxExpect lo L J.1 β ≤ singleLinkDecayConst β * Real.exp (-((J.1 e₀ : ℝ) ^ 2 / (24 * β)))`. -/
theorem u1CurrentBoxExpect_le_singleLink_charge_decay (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo L J.1) (e₀ : LinkZ4) {β : ℝ} (hβ : 0 < β) :
    u1CurrentBoxExpect lo L J.1 β ≤
      singleLinkDecayConst β * Real.exp (-((J.1 e₀ : ℝ) ^ 2 / (24 * β))) := by
  by_cases h0 : J.1 e₀ = 0
  · rw [h0, Int.cast_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hGe1 : (1 : ℝ) ≤ singleLinkDecayConst β := by
      unfold singleLinkDecayConst
      have hExp : (1 : ℝ) ≤ Real.exp (3 * β * Real.pi ^ 2) := Real.one_le_exp (by positivity)
      have hMax : (1 : ℝ) ≤ (max 1 (Real.sqrt (1 / (2 * Real.pi * β)) *
          ∑' r : ℤ, Real.exp (-((r : ℝ) ^ 2 / (4 * β))))) ^ 6 := one_le_pow₀ (le_max_left _ _)
      nlinarith
    exact (u1CurrentBoxExpect_bounds lo L J.1 hβ).2.trans hGe1
  have heIn : LinkInBoxU1 lo L e₀ := hIn e₀ (Finsupp.mem_support_iff.mpr h0)
  let c₀ : BoxCell L 1 :=
    ⟨(dir1 e₀.1, fun ρ => ⟨(e₀.2 ρ - lo ρ).toNat, by have hρ := heIn ρ; split_ifs at hρ <;> omega⟩),
     fun ρ hρ => by
       have hEq : ρ = e₀.1 := by simpa [dir1] using hρ
       subst hEq; dsimp only; have hρ' := heIn e₀.1; simp at hρ'; omega⟩
  have hEmbC0 : embedBoxCell1 lo c₀ = e₀ := Prod.ext (dir1Equiv.symm_apply_apply e₀.1) (funext fun ρ => by
    change lo ρ + ((e₀.2 ρ - lo ρ).toNat : ℤ) = e₀.2 ρ; have hρ := heIn ρ; split_ifs at hρ <;> omega)
  let Jb : BCochain ℤ L 1 := restrictCurrentToBox lo L J.1
  have hJbC0 : Jb c₀ = J.1 e₀ := by dsimp only [Jb, restrictCurrentToBox]; rw [hEmbC0]
  unfold u1CurrentBoxExpect; rw [if_pos hIn, ← hJbC0]
  exact (Complex.re_le_norm _).trans (norm_boxVillainWilsonExpect_le_singleLink hβ Jb c₀)

/-- **Infinite-Volume Single-Link Gaussian Charge-Decay Upper Bound (`∀ β > 0`):**
For EVERY `β > 0`, EVERY `J : ClosedCurrentZ4`, and EVERY link `e₀ ∈ ℤ⁴`:
`u1BulkWilson β J ≤ singleLinkDecayConst β * Real.exp (-((J.1 e₀ : ℝ) ^ 2 / (24 * β)))`. -/
theorem u1BulkWilson_le_singleLink_charge_decay (J : ClosedCurrentZ4) (e₀ : LinkZ4)
    {β : ℝ} (hβ : 0 < β) :
    u1BulkWilson β J ≤ singleLinkDecayConst β * Real.exp (-((J.1 e₀ : ℝ) ^ 2 / (24 * β))) := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  refine le_of_tendsto (tendsto_u1CurrentBoxExpect_centeredBox J hβ) ?_
  filter_upwards [isExhaustionU1_centeredBox lo₀ L₀] with n hLe
  exact u1CurrentBoxExpect_le_singleLink_charge_decay _ _ (currentInBoxU1_mono hLe hIn₀) e₀ hβ

/-! ### 3. Rigorous Counterexample: No Universal Linear-Length Lower Bound in `U(1)` Villain -/

/-- **No Universal Linear-Length Lower Bound for 4D Compact `U(1)` Villain (`∀ β > 0`):**
For EVERY coupling `β > 0` and EVERY proposed linear decay constant `c : ℝ`, there exists a
closed integer 1-current `J : ClosedCurrentZ4` (namely `q • plaqCurrentZ4 refSpatialPlaqZ4`
with `l1NormCurrent J.1 = 4 * |q|`) whose actual infinite-volume Villain expectation strictly
violates the linear-length bound: `u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))`. -/
theorem u1BulkWilson_no_universal_linear_length_bound {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    ∃ J : ClosedCurrentZ4, u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ)) := by
  let p₀ : PlaqZ4 := refSpatialPlaqZ4
  let e₀ : LinkZ4 := (0, 0)
  have hP0e0 : (plaqCurrentZ4 p₀).1 e₀ = 1 := by
    change plaqCurrentRaw refSpatialPlaqZ4 (0, 0) = 1
    unfold plaqCurrentRaw refSpatialPlaqZ4
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have hStep1 : stepZ4 0 1 ≠ 0 := stepZ4_ne_self 0 1
    simp [h01.symm, hStep1]
  have hLen1 : l1NormCurrent (plaqCurrentZ4 p₀).1 ≤ 4 := by
    have h4 := l1NormCurrent_le_four_mul_minSpanAreaZ4 (plaqCurrentZ4 p₀)
    have hA1 : minSpanAreaZ4 (plaqCurrentZ4 p₀) ≤ 1 := by
      have hB : boundaryCurrent2Z4 (Finsupp.single p₀ (1 : ℤ)) = (plaqCurrentZ4 p₀).1 := by
        rw [boundaryCurrent2Z4_single, one_smul]; rfl
      refine (minSpanAreaZ4_le hB).trans ?_
      unfold l1AreaCurrent2
      exact (Finset.sum_le_sum_of_subset Finsupp.support_single_subset).trans (by simp)
    omega
  -- Choose `q : ℕ` large enough that `singleLinkDecayConst β * exp(-q² / (24 β)) < exp(-4 |c| q)`:
  let B : ℝ := max 0 (Real.log (singleLinkDecayConst β)) + 1
  let q : ℕ := Nat.ceil (24 * β * (4 * |c| + B) + 1)
  have hqPos : (1 : ℝ) ≤ (q : ℝ) := by
    have : 24 * β * (4 * |c| + B) + 1 ≤ (q : ℝ) := Nat.le_ceil _
    have hB0 : 0 ≤ B := by dsimp only [B]; linarith [le_max_left (0 : ℝ) (Real.log (singleLinkDecayConst β))]
    nlinarith [abs_nonneg c]
  have hqBig : 24 * β * (4 * |c| + B) < (q : ℝ) := by
    have := Nat.le_ceil (24 * β * (4 * |c| + B) + 1); linarith
  refine ⟨(q : ℤ) • plaqCurrentZ4 p₀, ?_⟩
  have hValE0 : (((q : ℤ) • plaqCurrentZ4 p₀).1 e₀ : ℝ) = (q : ℝ) := by
    change (((q : ℤ) * (plaqCurrentZ4 p₀).1 e₀ : ℤ) : ℝ) = (q : ℝ)
    rw [hP0e0, mul_one]; simp
  have hLenQ : (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) ≤ 4 * (q : ℝ) := by
    have hNat : l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 ≤ q * l1NormCurrent (plaqCurrentZ4 p₀).1 := by
      unfold l1NormCurrent
      calc ∑ e ∈ ((q : ℤ) • (plaqCurrentZ4 p₀).1).support, (((q : ℤ) • (plaqCurrentZ4 p₀).1) e).natAbs
          ≤ ∑ e ∈ (plaqCurrentZ4 p₀).1.support, (((q : ℤ) • (plaqCurrentZ4 p₀).1) e).natAbs :=
            Finset.sum_le_sum_of_subset Finsupp.support_smul
        _ = q * l1NormCurrent (plaqCurrentZ4 p₀).1 := by
            unfold l1NormCurrent; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by simp [Finsupp.coe_smul, Pi.smul_apply, Int.natAbs_mul]
    have hR : (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) ≤ (q : ℝ) * (l1NormCurrent (plaqCurrentZ4 p₀).1 : ℝ) := by exact_mod_cast hNat
    have h4R : (l1NormCurrent (plaqCurrentZ4 p₀).1 : ℝ) ≤ 4 := by exact_mod_cast hLen1
    nlinarith
  have hExpDecay := u1BulkWilson_le_singleLink_charge_decay ((q : ℤ) • plaqCurrentZ4 p₀) e₀ hβ
  rw [hValE0] at hExpDecay
  refine lt_of_le_of_lt hExpDecay ?_
  rw [← Real.exp_log singleLinkDecayConst_pos, ← Real.exp_add]
  refine Real.exp_lt_exp.mpr ?_
  have hLogLe : Real.log (singleLinkDecayConst β) < B := by
    dsimp only [B]; linarith [le_max_right (0 : ℝ) (Real.log (singleLinkDecayConst β))]
  have hQuad : 4 * |c| * (q : ℝ) + B < (q : ℝ) ^ 2 / (24 * β) := by
    rw [lt_div_iff₀ (by positivity)]
    have hBnn : 0 ≤ B := by dsimp only [B]; linarith [le_max_left (0 : ℝ) (Real.log (singleLinkDecayConst β))]
    have hBLe : B ≤ B * (q : ℝ) := le_mul_of_one_le_right hBnn hqPos
    nlinarith [abs_nonneg c]
  have hCLen : -c * (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) ≥ -(4 * |c| * (q : ℝ)) := by
    have h1 : c * (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) ≤ |c| * (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
    have h2 : |c| * (l1NormCurrent ((q : ℤ) • plaqCurrentZ4 p₀).1 : ℝ) ≤ |c| * (4 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hLenQ (abs_nonneg c)
    linarith
  linarith

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
