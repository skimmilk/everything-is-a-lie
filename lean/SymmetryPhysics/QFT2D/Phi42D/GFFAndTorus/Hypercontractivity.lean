/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.WickPowers
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.BoolHypercontractivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sharp Gaussian Hypercontractivity for the 2D Massive GFF and Smeared Wick Powers

Lifts Boolean-hypercube Bonami–Beckner hypercontractivity (`Phi42DBoolHypercontractivity.lean`)
to exact Nelson–Bonami–Beckner Gaussian hypercontractivity
`∫ F^(2p) ≤ ((2p - 1)^d * ∫ F^2)^p` on the 2D massive GFF probability space `gffMeasure m hm`:

1. **Finite GFF mode polynomials (`gff_hypercontractivity_modePoly`):** proves exact `(2p - 1)^d`
   hypercontractivity for every polynomial `F` of total degree `≤ d` in finitely many modes
   `{ω k | k ∈ S}` by passing from Rademacher blocks to independent standard Gaussians.
2. **Smeared Wick powers (`isModePoly_wickSmeared`, `isModePoly_wickSmeared_sub`):** realizes
   every UV-cutoff smeared Wick power `wickSmeared m N n f` and cross-cutoff difference as a
   degree-`≤ n` polynomial in `box2D N`.
3. **Fatou extension (`gff_hypercontractivity_of_tendsto_L2`,
   `gff_hypercontractivity_wickSmeared_sub_limit`):** transfers exact `(2p - 1)^n`
   hypercontractivity to continuum `L²(gffMeasure m hm)` Wick-power limits and tail differences.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Gaussian Hypercontractivity for Finite GFF Mode Polynomials -/

/-- A function `F : GFFSample → ℝ` that is a polynomial of total degree at most `d` in the
Fourier modes `{ω k | k ∈ S}`. -/
def IsModePoly (S : Finset (ℤ × ℤ)) (d : ℕ) (F : GFFSample → ℝ) : Prop :=
  ∃ (I : Finset (S → ℕ)) (c : (S → ℕ) → ℝ),
    (∀ α ∈ I, ∑ k : S, α k ≤ d) ∧
      ∀ ω : GFFSample, F ω = ∑ α ∈ I, c α * ∏ k : S, (ω k.1) ^ (α k)

private def radBlock (M K : ℕ) (x : Fin (M * (K + 1)) → Bool) (j : Fin M) : ℝ :=
  (Real.sqrt ((K : ℝ) + 1))⁻¹ * ∑ r : Fin (K + 1), rad (x (finProdFinEquiv (j, r)))

private lemma boolAvg_radBlock_prod (M K : ℕ) (β : Fin M → ℕ) :
    boolAvg (M * (K + 1)) (fun x => ∏ j : Fin M, (radBlock M K x j) ^ (β j)) =
      ∏ j : Fin M, boolAvg (K + 1)
        (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (β j)) := by
  let e : (Fin M → (Fin (K + 1) → Bool)) ≃ (Fin (M * (K + 1)) → Bool) :=
    (Equiv.curry (Fin M) (Fin (K + 1)) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv)
  have hblock : ∀ (g : Fin M → (Fin (K + 1) → Bool)) (j : Fin M),
      radBlock M K (e g) j = (Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) (g j) := fun g j => by
    unfold radBlock radSum; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinv : finProdFinEquiv.symm (finProdFinEquiv (j, r)) = (j, r) :=
      finProdFinEquiv.symm_apply_apply (j, r)
    change rad (Function.uncurry g (finProdFinEquiv.symm (finProdFinEquiv (j, r)))) = rad (g j r)
    rw [hinv]; rfl
  unfold boolAvg
  rw [← Fintype.sum_equiv e (fun g => ∏ j : Fin M, (radBlock M K (e g) j) ^ (β j)) _ (fun _ => rfl)]
  simp_rw [hblock]
  have hprod_sum : (∏ j : Fin M, ∑ y : Fin (K + 1) → Bool,
      ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (β j)) =
      ∑ g : Fin M → Fin (K + 1) → Bool, ∏ j : Fin M,
        ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) (g j)) ^ (β j) :=
    Fintype.prod_sum (fun (j : Fin M) (y : Fin (K + 1) → Bool) =>
      ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (β j))
  rw [← hprod_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm (K + 1) M]

private lemma integral_gff_scaled_pow (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) (r : ℕ) :
    ∫ ω, (Real.sqrt (gffEig m k) * ω k) ^ r ∂gffMeasure m hm =
      ∫ z : ℝ, z ^ r ∂gaussianReal 0 1 := by
  have heig : 0 < gffEig m k := gffEig_pos hm k
  have hsq : Real.sqrt (gffEig m k) ^ 2 = gffEig m k := Real.sq_sqrt heig.le
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp
    | 1 => simp [integral_const_mul, integral_gff_eval, integral_id_gaussianReal]
    | n + 2 =>
      simp_rw [mul_pow]
      rw [integral_const_mul, integral_gff_eval_pow_succ m hm k (n + 1),
        integral_gaussianReal_pow_succ (v := 1) one_ne_zero (n + 1)]
      simp only [Nat.succ_sub_one, NNReal.coe_one, mul_one]
      have hih := ih n (by omega)
      simp_rw [mul_pow] at hih; rw [integral_const_mul] at hih
      rw [← hih, pow_add, hsq]; field_simp [heig.ne']

/-- **Exact Nelson–Bonami–Beckner Gaussian hypercontractivity for finite GFF mode polynomials:**
for every `S : Finset (ℤ × ℤ)`, `d : ℕ`, `p ≥ 1`, and `F` satisfying `IsModePoly S d F`,
`∫ F^(2p) ∂gffMeasure m hm ≤ ((2p - 1)^d * ∫ F^2 ∂gffMeasure m hm)^p`. -/
theorem gff_hypercontractivity_modePoly (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (d p : ℕ) (hp : 1 ≤ p) {F : GFFSample → ℝ} (hF : IsModePoly S d F) :
    ∫ ω, (F ω) ^ (2 * p) ∂gffMeasure m hm ≤
      ((2 * p - 1 : ℝ) ^ d * ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm) ^ p := by
  obtain ⟨I, c, hdeg, hF_eq⟩ := hF
  let M : ℕ := Fintype.card S
  let e : Fin M ≃ S := (Fintype.equivFin S).symm
  let c' : (Fin M → ℕ) → ℝ := fun α =>
    c (α ∘ e.symm) * ∏ j : Fin M, ((Real.sqrt (gffEig m (e j).1))⁻¹) ^ (α j)
  let I' : Finset (Fin M → ℕ) := I.image (fun α => α ∘ e)
  have hdeg' : ∀ α ∈ I', ∑ j : Fin M, α j ≤ d := by
    intro α hα; obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    simp_rw [Function.comp_apply]
    rw [Fintype.sum_equiv e (fun j => β (e j)) β (fun _ => rfl)]; exact hdeg β hβ
  let Z : GFFSample → Fin M → ℝ := fun ω j => Real.sqrt (gffEig m (e j).1) * ω (e j).1
  let P : (Fin M → ℝ) → ℝ := fun z => ∑ α ∈ I', c' α * ∏ j : Fin M, (z j) ^ (α j)
  have hFP : ∀ ω : GFFSample, F ω = P (Z ω) := fun ω => by
    rw [hF_eq ω]
    have hinj : Set.InjOn (fun α : S → ℕ => α ∘ e) (I : Set (S → ℕ)) :=
      fun _ _ _ _ h => funext fun k => by simpa using congrFun h (e.symm k)
    simp only [P, I']; rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hcomp : (α ∘ e) ∘ e.symm = α := funext fun k => by simp
    simp only [c', hcomp, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine (Fintype.prod_equiv e (fun j => ((Real.sqrt (gffEig m (e j).1))⁻¹) ^ ((α ∘ e) j) *
        (Z ω j) ^ ((α ∘ e) j)) (fun k => (ω k.1) ^ (α k)) fun j => ?_).symm
    have hsq : Real.sqrt (gffEig m (e j).1) ≠ 0 := (Real.sqrt_pos.mpr (gffEig_pos hm (e j).1)).ne'
    simp only [Function.comp_apply, Z, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  have hZ_indep : iIndepFun (fun (j : Fin M) (ω : GFFSample) => Z ω j) (gffMeasure m hm) :=
    ((gff_iIndepFun m hm).precomp (Subtype.val_injective.comp e.injective)).comp
      (fun j x => Real.sqrt (gffEig m (e j).1) * x) fun _ => measurable_const.mul measurable_id
  have hZ_prod : ∀ β : Fin M → ℕ,
      ∫ ω, (∏ j : Fin M, (Z ω j) ^ (β j)) ∂gffMeasure m hm =
        ∏ j : Fin M, ∫ z : ℝ, z ^ (β j) ∂gaussianReal 0 1 := fun β => by
    rw [hZ_indep.integral_fun_prod_comp (f := fun (j : Fin M) (x : ℝ) => x ^ (β j))
      (fun j => (measurable_const.mul (measurable_pi_apply (e j).1)).aemeasurable)
      (fun j => (by fun_prop : Continuous fun x : ℝ => x ^ (β j)).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun j _ => integral_gff_scaled_pow m hm (e j).1 (β j)
  have hZ_int : ∀ β : Fin M → ℕ, Integrable (fun ω => ∏ j : Fin M, (Z ω j) ^ (β j)) (gffMeasure m hm) := by
    intro β
    have hprod_mem : ∀ s : Finset (Fin M), ∀ q : ℝ≥0∞, q ≠ ∞ →
        MemLp (fun ω => ∏ j ∈ s, (Z ω j) ^ (β j)) q (gffMeasure m hm) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro q _; simpa using memLp_const (1 : ℝ)
      | insert a s ha ih =>
        intro q hq; simp_rw [Finset.prod_insert ha]
        exact memLp_mul_of_all (fun q' hq' => memLp_pow_of_memLp_all
          (fun r hr => (memLp_gff_eval m hm (e a).1 r hr).const_mul _) (β a) q' hq')
          (fun q' hq' => ih q' hq') q hq
    exact memLp_one_iff_integrable.mp (hprod_mem Finset.univ 1 (by simp))
  have hlim_pow : ∀ q : ℕ,
      Tendsto (fun K : ℕ => boolAvg (M * (K + 1)) (fun x => (P (radBlock M K x)) ^ q))
        atTop (nhds (∫ ω, (F ω) ^ q ∂gffMeasure m hm)) := fun q => by
    have hexp : ∀ z : Fin M → ℝ, (P z) ^ q =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin q => I'),
          (∏ t : Fin q, c' (g t)) * ∏ j : Fin M, (z j) ^ (∑ t : Fin q, g t j) := fun z => by
      simp only [P, Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
      congr 1; exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
    simp_rw [hFP, hexp]
    rw [integral_finsetSum _ fun g _ => (hZ_int _).const_mul _]
    have hRHS : ∑ g ∈ Fintype.piFinset (fun _ : Fin q => I'),
        ∫ ω, (∏ t : Fin q, c' (g t)) * ∏ j : Fin M, (Z ω j) ^ (∑ t : Fin q, g t j) ∂gffMeasure m hm =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin q => I'),
          (∏ t : Fin q, c' (g t)) * ∏ j : Fin M, ∫ z : ℝ, z ^ (∑ t : Fin q, g t j) ∂gaussianReal 0 1 :=
      Finset.sum_congr rfl fun g _ => by rw [integral_const_mul, hZ_prod]
    rw [hRHS]
    have hLHS : ∀ K : ℕ, boolAvg (M * (K + 1)) (fun x => ∑ g ∈ Fintype.piFinset (fun _ : Fin q => I'),
          (∏ t : Fin q, c' (g t)) * ∏ j : Fin M, (radBlock M K x j) ^ (∑ t : Fin q, g t j)) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin q => I'),
          (∏ t : Fin q, c' (g t)) * ∏ j : Fin M, boolAvg (K + 1)
            (fun y => ((Real.sqrt ((K : ℝ) + 1))⁻¹ * radSum (K + 1) y) ^ (∑ t : Fin q, g t j)) := fun K => by
      rw [boolAvg_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [boolAvg_mul_const, boolAvg_radBlock_prod]
    simp_rw [hLHS]
    exact tendsto_finsetSum _ fun g _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => tendsto_boolAvg_radSum_scaled _)
  have hdeg_rad : ∀ K : ℕ, IsDegWalsh (M * (K + 1)) d (fun x => P (radBlock M K x)) := fun K => by
    refine isDegWalsh_sum I' fun α hα => isDegWalsh_smul (c' α) (isDegWalsh_mono (hdeg' α hα) ?_)
    have hblk : ∀ j : Fin M, IsDegWalsh (M * (K + 1)) 1 (fun x => radBlock M K x j) := fun j =>
      isDegWalsh_smul _ (isDegWalsh_sum Finset.univ fun r _ => isDegWalsh_rad _ _)
    exact isDegWalsh_prod (Finset.univ : Finset (Fin M)) (d := α)
      (f := fun j x => (radBlock M K x j) ^ (α j)) fun j _ => by
        simpa [mul_one] using isDegWalsh_pow (hblk j) (α j)
  exact le_of_tendsto_of_tendsto' (hlim_pow (2 * p))
    (((hlim_pow 2).const_mul ((2 * p - 1 : ℝ) ^ d)).pow p)
    fun K => hypercontractivity_bool_deg (M * (K + 1)) d p hp (hdeg_rad K)

/-! ### 2. `IsModePoly` for Smeared Wick Powers and Fatou Extension to Continuum Limits -/

private def IsModePolyOn (S : Finset (ℤ × ℤ)) (d : ℕ) (G : GFFSample → ℝ × ℝ → ℝ) : Prop :=
  ∃ (I : Finset (S → ℕ)) (c : (S → ℕ) → ℝ × ℝ → ℝ),
    (∀ α ∈ I, ∑ k : S, α k ≤ d) ∧
    (∀ α ∈ I, IntegrableOn (c α) unitSquare volume) ∧
    (∀ α ∈ I, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ unitSquare, |c α x| ≤ M) ∧
    ∀ ω x, G ω x = ∑ α ∈ I, c α x * ∏ k : S, (ω k.1) ^ (α k)

private lemma isModePolyOn_const (S : Finset (ℤ × ℤ)) (d : ℕ) {h : ℝ × ℝ → ℝ}
    (hh_int : IntegrableOn h unitSquare volume) (hh_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ unitSquare, |h x| ≤ M) :
    IsModePolyOn S d (fun _ x => h x) :=
  ⟨{0}, fun _ => h, fun α hα => by rw [Finset.mem_singleton.mp hα]; simp,
    fun _ _ => hh_int, fun _ _ => hh_bd, fun _ _ => by simp⟩

private lemma isModePolyOn_add {S : Finset (ℤ × ℤ)} {d : ℕ} {G₁ G₂ : GFFSample → ℝ × ℝ → ℝ}
    (h1 : IsModePolyOn S d G₁) (h2 : IsModePolyOn S d G₂) :
    IsModePolyOn S d (fun ω x => G₁ ω x + G₂ ω x) := by
  classical
  obtain ⟨I₁, c₁, hd₁, hi₁, hb₁, he₁⟩ := h1; obtain ⟨I₂, c₂, hd₂, hi₂, hb₂, he₂⟩ := h2
  let c : (S → ℕ) → ℝ × ℝ → ℝ := fun α x =>
    (if α ∈ I₁ then c₁ α x else 0) + (if α ∈ I₂ then c₂ α x else 0)
  refine ⟨I₁ ∪ I₂, c, fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α),
    fun α _ => ?_, fun α _ => ?_, fun ω x => ?_⟩
  · have h1i : IntegrableOn (fun x => if α ∈ I₁ then c₁ α x else 0) unitSquare volume := by
      by_cases h : α ∈ I₁; · exact (hi₁ α h).congr (Eventually.of_forall fun _ => by simp [h])
      · simp [h]
    have h2i : IntegrableOn (fun x => if α ∈ I₂ then c₂ α x else 0) unitSquare volume := by
      by_cases h : α ∈ I₂; · exact (hi₂ α h).congr (Eventually.of_forall fun _ => by simp [h])
      · simp [h]
    exact h1i.add h2i
  · obtain ⟨M₁, hM₁, h1b⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x ∈ unitSquare, |if α ∈ I₁ then c₁ α x else 0| ≤ M₁ := by
      by_cases h : α ∈ I₁; · simpa [h] using hb₁ α h
      · exact ⟨0, le_rfl, fun _ _ => by simp [h]⟩
    obtain ⟨M₂, hM₂, h2b⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x ∈ unitSquare, |if α ∈ I₂ then c₂ α x else 0| ≤ M₂ := by
      by_cases h : α ∈ I₂; · simpa [h] using hb₂ α h
      · exact ⟨0, le_rfl, fun _ _ => by simp [h]⟩
    exact ⟨M₁ + M₂, by positivity, fun x hx => (abs_add_le _ _).trans (add_le_add (h1b x hx) (h2b x hx))⟩
  · dsimp only; rw [he₁, he₂]
    have hsum1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then c₁ α x else 0) * ∏ k : S, (ω k.1) ^ (α k) =
        ∑ α ∈ I₁, c₁ α x * ∏ k : S, (ω k.1) ^ (α k) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => by simp [h])]
      exact Finset.sum_congr rfl fun _ h => by simp [h]
    have hsum2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then c₂ α x else 0) * ∏ k : S, (ω k.1) ^ (α k) =
        ∑ α ∈ I₂, c₂ α x * ∏ k : S, (ω k.1) ^ (α k) := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => by simp [h])]
      exact Finset.sum_congr rfl fun _ h => by simp [h]
    rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp only [c]; ring

private lemma isModePolyOn_smul {S : Finset (ℤ × ℤ)} {d : ℕ} (a : ℝ) {G : GFFSample → ℝ × ℝ → ℝ}
    (h : IsModePolyOn S d G) : IsModePolyOn S d (fun ω x => a * G ω x) := by
  obtain ⟨I, c, hd, hi, hb, he⟩ := h
  refine ⟨I, fun α x => a * c α x, hd, fun α hα => (hi α hα).const_mul a, fun α hα => ?_, fun ω x => ?_⟩
  · obtain ⟨M, hM, hMb⟩ := hb α hα
    exact ⟨|a| * M, by positivity, fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb x hx) (abs_nonneg a)⟩
  · dsimp only; rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma isModePolyOn_mono {S : Finset (ℤ × ℤ)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {G : GFFSample → ℝ × ℝ → ℝ} (h : IsModePolyOn S d₁ G) : IsModePolyOn S d₂ G := by
  obtain ⟨I, c, hdeg, hi, hb, he⟩ := h; exact ⟨I, c, fun α hα => (hdeg α hα).trans hd, hi, hb, he⟩

private lemma isModePolyOn_mul {S : Finset (ℤ × ℤ)} {d₁ d₂ : ℕ} {G₁ G₂ : GFFSample → ℝ × ℝ → ℝ}
    (h1 : IsModePolyOn S d₁ G₁) (h2 : IsModePolyOn S d₂ G₂) :
    IsModePolyOn S (d₁ + d₂) (fun ω x => G₁ ω x * G₂ ω x) := by
  classical
  obtain ⟨I₁, c₁, hd₁, hi₁, hb₁, he₁⟩ := h1; obtain ⟨I₂, c₂, hd₂, hi₂, hb₂, he₂⟩ := h2
  have hsingle : ∀ α₁ ∈ I₁, ∀ α₂ ∈ I₂,
      IsModePolyOn S (d₁ + d₂) (fun ω x => (c₁ α₁ x * c₂ α₂ x) * ∏ k : S, (ω k.1) ^ (α₁ k + α₂ k)) := by
    intro α₁ hα₁ α₂ hα₂
    obtain ⟨M₁, hM₁, hb1⟩ := hb₁ α₁ hα₁; obtain ⟨M₂, hM₂, hb2⟩ := hb₂ α₂ hα₂
    have hint : IntegrableOn (fun x => c₁ α₁ x * c₂ α₂ x) unitSquare volume := by
      refine (integrableOn_const (C := M₁ * M₂) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((hi₁ α₁ hα₁).aestronglyMeasurable.mul (hi₂ α₂ hα₂).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb1 x hx) (hb2 x hx) (abs_nonneg _) hM₁
    refine ⟨{α₁ + α₂}, fun _ x => c₁ α₁ x * c₂ α₂ x, fun α hα => ?_, fun _ _ => hint,
      fun _ _ => ⟨M₁ * M₂, by positivity, fun x hx => by
        rw [abs_mul]; exact mul_le_mul (hb1 x hx) (hb2 x hx) (abs_nonneg _) hM₁⟩, fun _ _ => by simp⟩
    rw [Finset.mem_singleton.mp hα]
    calc ∑ k : S, (α₁ + α₂) k = (∑ k : S, α₁ k) + ∑ k : S, α₂ k := Finset.sum_add_distrib
      _ ≤ d₁ + d₂ := add_le_add (hd₁ α₁ hα₁) (hd₂ α₂ hα₂)
  have hsum : ∀ (s : Finset (S → ℕ)) (f : (S → ℕ) → GFFSample → ℝ × ℝ → ℝ),
      (∀ α ∈ s, IsModePolyOn S (d₁ + d₂) (f α)) →
      IsModePolyOn S (d₁ + d₂) (fun ω x => ∑ α ∈ s, f α ω x) := fun s f hf => by
    induction s using Finset.induction_on with
    | empty =>
      simpa using isModePolyOn_const S (d₁ + d₂) (h := fun _ => 0) integrableOn_zero ⟨0, le_rfl, fun _ _ => by simp⟩
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact isModePolyOn_add (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  rw [show (fun ω x => G₁ ω x * G₂ ω x) =
      fun ω x => ∑ α₁ ∈ I₁, ∑ α₂ ∈ I₂, (c₁ α₁ x * c₂ α₂ x) * ∏ k : S, (ω k.1) ^ (α₁ k + α₂ k) from by
    ext ω x; rw [he₁, he₂, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp_rw [pow_add, Finset.prod_mul_distrib]; ring]
  exact hsum I₁ _ fun α₁ hα₁ => hsum I₂ _ fun α₂ hα₂ => hsingle α₁ hα₁ α₂ hα₂

private lemma isModePolyOn_gffCutoff (N : ℕ) : IsModePolyOn (box2D N) 1 (gffCutoff N) := by
  classical
  have hterm : ∀ k : box2D N, IsModePolyOn (box2D N) 1 (fun ω x => ω k.1 * fourierBasis2D k.1 x) := fun k => by
    let δ : box2D N → ℕ := fun j => if j = k then 1 else 0
    refine ⟨{δ}, fun _ x => fourierBasis2D k.1 x, fun α hα => by rw [Finset.mem_singleton.mp hα]; simp [δ],
      fun _ _ => (continuous_fourierBasis2D k.1).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc),
      fun _ _ => ⟨Real.sqrt 2, Real.sqrt_nonneg 2, fun x _ => abs_fourierBasis2D_le k.1 x⟩, fun ω x => ?_⟩
    simp only [Finset.sum_singleton, δ]
    rw [show (∏ j : box2D N, (ω j.1) ^ (if j = k then 1 else 0)) = ω k.1 by
      rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp]; ring
  rw [show gffCutoff N = fun ω x => ∑ k : box2D N, ω k.1 * fourierBasis2D k.1 x from
    funext fun ω => funext fun x => (Finset.sum_attach (box2D N) _).symm]
  have hsum : ∀ s : Finset (box2D N),
      IsModePolyOn (box2D N) 1 (fun ω x => ∑ k ∈ s, ω k.1 * fourierBasis2D k.1 x) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      simpa using isModePolyOn_const (box2D N) 1 (h := fun _ => 0) integrableOn_zero ⟨0, le_rfl, fun _ _ => by simp⟩
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact isModePolyOn_add (hterm a) ih
  exact hsum Finset.univ

private lemma isModePolyOn_wickPoly_gffCutoff (m : ℝ) (N n : ℕ) :
    IsModePolyOn (box2D N) n (fun ω x => wickPoly n (gffVar m N) (gffCutoff N ω x)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simpa [wickPoly] using isModePolyOn_const (box2D N) 0 (h := fun _ => 1)
        (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
        ⟨1, zero_le_one, fun _ _ => by simp⟩
    | 1 => simpa [wickPoly] using isModePolyOn_gffCutoff N
    | k + 2 =>
      have h1 : IsModePolyOn (box2D N) (k + 2)
          (fun ω x => gffCutoff N ω x * wickPoly (k + 1) (gffVar m N) (gffCutoff N ω x)) :=
        isModePolyOn_mono (by omega : 1 + (k + 1) ≤ k + 2)
          (isModePolyOn_mul (isModePolyOn_gffCutoff N) (ih (k + 1) (by omega)))
      have h2 := isModePolyOn_mono (by omega : k ≤ k + 2)
        (isModePolyOn_smul (-(((k + 1 : ℕ) : ℝ) * gffVar m N)) (ih k (by omega)))
      simpa [wickPoly, sub_eq_add_neg, neg_mul] using isModePolyOn_add h1 h2

/-- Every UV-cutoff smeared Wick power `wickSmeared m N n f` is a degree-`≤ n` polynomial in `box2D N`. -/
theorem isModePoly_wickSmeared (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    IsModePoly (box2D N) n (wickSmeared m N n f) := by
  have hf_int : IntegrableOn f unitSquare volume := by
    refine (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    simpa [Real.norm_eq_abs] using hf_bd x hx
  have hprod := isModePolyOn_mul (isModePolyOn_wickPoly_gffCutoff m N n)
    (isModePolyOn_const (box2D N) 0 hf_int ⟨M, hM, hf_bd⟩)
  rw [add_zero] at hprod
  obtain ⟨I, c, hd, hi, _, he⟩ := hprod
  refine ⟨I, fun α => ∫ x in unitSquare, c α x, hd, fun ω => ?_⟩
  unfold wickSmeared; simp_rw [he ω]
  rw [integral_finsetSum I fun α hα => (hi α hα).mul_const _]
  exact Finset.sum_congr rfl fun α _ => integral_mul_const _ _

/-- Every cross-cutoff difference `wickSmeared m N₂ n f - wickSmeared m N₁ n f` (`N₁ ≤ N₂`) is a
degree-`≤ n` polynomial in `box2D N₂`. -/
theorem isModePoly_wickSmeared_sub (m : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    IsModePoly (box2D N₂) n (fun ω => wickSmeared m N₂ n f ω - wickSmeared m N₁ n f ω) := by
  classical
  obtain ⟨I₁, c₁, hd₁, he₁⟩ := isModePoly_wickSmeared m N₁ n hf_meas hM hf_bd
  obtain ⟨I₂, c₂, hd₂, he₂⟩ := isModePoly_wickSmeared m N₂ n hf_meas hM hf_bd
  let ext : (box2D N₁ → ℕ) → (box2D N₂ → ℕ) := fun α k =>
    if hk : k.1 ∈ box2D N₁ then α ⟨k.1, hk⟩ else 0
  have hext_deg : ∀ α, ∑ k : box2D N₂, ext α k = ∑ k : box2D N₁, α k := fun α => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : box2D N₂ => k.1 ∈ box2D N₁) Finset.univ)
      fun k _ hk => by have hk' : k.1 ∉ box2D N₁ := by simpa using hk
                       simp [ext, hk']]
    refine Finset.sum_nbij'
      (fun k : box2D N₂ => if hk : k.1 ∈ box2D N₁ then ⟨k.1, hk⟩ else ⟨(0, 0), zero_mem_box2D N₁⟩)
      (fun k : box2D N₁ => ⟨k.1, box2D_mono hN k.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun k _ => by simp [k.2])
      (fun k hk => by have hk' : k.1 ∈ box2D N₁ := by simpa using hk
                      exact Subtype.ext (by simp [hk']))
      (fun k _ => Subtype.ext (by simp [k.2]))
      (fun k hk => by have hk' : k.1 ∈ box2D N₁ := by simpa using hk
                      simp [ext, hk'])
  have hext_prod : ∀ (α : box2D N₁ → ℕ) (ω : GFFSample),
      ∏ k : box2D N₂, (ω k.1) ^ (ext α k) = ∏ k : box2D N₁, (ω k.1) ^ (α k) := fun α ω => by
    rw [← Finset.prod_subset (Finset.filter_subset (fun k : box2D N₂ => k.1 ∈ box2D N₁) Finset.univ)
      fun k _ hk => by have hk' : k.1 ∉ box2D N₁ := by simpa using hk
                       simp [ext, hk']]
    refine Finset.prod_nbij'
      (fun k : box2D N₂ => if hk : k.1 ∈ box2D N₁ then ⟨k.1, hk⟩ else ⟨(0, 0), zero_mem_box2D N₁⟩)
      (fun k : box2D N₁ => ⟨k.1, box2D_mono hN k.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun k _ => by simp [k.2])
      (fun k hk => by have hk' : k.1 ∈ box2D N₁ := by simpa using hk
                      exact Subtype.ext (by simp [hk']))
      (fun k _ => Subtype.ext (by simp [k.2]))
      (fun k hk => by have hk' : k.1 ∈ box2D N₁ := by simpa using hk
                      simp [ext, hk'])
  have hext_inj : Function.Injective ext := fun _ _ h => funext fun k => by
    simpa [ext, k.2] using congrFun h ⟨k.1, box2D_mono hN k.2⟩
  let I₁' := I₁.image ext
  let c₁' : (box2D N₂ → ℕ) → ℝ := fun β =>
    if h : ∃ α ∈ I₁, ext α = β then c₁ (Classical.choose h) else 0
  have he₁' : ∀ ω, wickSmeared m N₁ n f ω = ∑ β ∈ I₁', c₁' β * ∏ k : box2D N₂, (ω k.1) ^ (β k) := fun ω => by
    rw [he₁ ω, Finset.sum_image (fun _ _ _ _ h => hext_inj h)]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hex : ∃ α' ∈ I₁, ext α' = ext α := ⟨α, hα, rfl⟩
    have hch : Classical.choose hex = α := hext_inj (Classical.choose_spec hex).2
    simp only [c₁', hex, ↓reduceDIte, hch, hext_prod]
  let c : (box2D N₂ → ℕ) → ℝ := fun β =>
    (if β ∈ I₂ then c₂ β else 0) - (if β ∈ I₁' then c₁' β else 0)
  refine ⟨I₂ ∪ I₁', c, fun β hβ => ?_, fun ω => ?_⟩
  · rcases Finset.mem_union.mp hβ with h | h
    · exact hd₂ β h
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp h; rw [hext_deg]; exact hd₁ α hα
  · dsimp only; rw [he₂ ω, he₁' ω]
    have h2 : ∑ β ∈ I₂ ∪ I₁', (if β ∈ I₂ then c₂ β else 0) * ∏ k : box2D N₂, (ω k.1) ^ (β k) =
        ∑ β ∈ I₂, c₂ β * ∏ k : box2D N₂, (ω k.1) ^ (β k) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => by simp [h])]
      exact Finset.sum_congr rfl fun _ h => by simp [h]
    have h1 : ∑ β ∈ I₂ ∪ I₁', (if β ∈ I₁' then c₁' β else 0) * ∏ k : box2D N₂, (ω k.1) ^ (β k) =
        ∑ β ∈ I₁', c₁' β * ∏ k : box2D N₂, (ω k.1) ^ (β k) := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => by simp [h])]
      exact Finset.sum_congr rfl fun _ h => by simp [h]
    rw [← h2, ← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by simp only [c]; ring

/-- **Fatou extension of Gaussian hypercontractivity to `L²` limits:** if `F_k → F` in `L²`
and each `F_k` satisfies `IsModePoly S_k d (F_k)`, then `F ∈ L^{2p}` and
`∫ F^(2p) ≤ ((2p - 1)^d * ∫ F^2)^p`. -/
theorem gff_hypercontractivity_of_tendsto_L2 (m : ℝ) (hm : 0 < m) (d p : ℕ) (hp : 1 ≤ p)
    {F_seq : ℕ → GFFSample → ℝ} {F : GFFSample → ℝ}
    (hpoly : ∀ k, ∃ S, IsModePoly S d (F_seq k))
    (hF_meas : AEStronglyMeasurable F (gffMeasure m hm))
    (hF_L2 : MemLp F 2 (gffMeasure m hm))
    (hF_seq_L2 : ∀ k, MemLp (F_seq k) 2 (gffMeasure m hm))
    (hL2 : Tendsto (fun k => ∫ ω, (F_seq k ω - F ω) ^ 2 ∂gffMeasure m hm) atTop (nhds 0)) :
    Integrable (fun ω => (F ω) ^ (2 * p)) (gffMeasure m hm) ∧
      ∫ ω, (F ω) ^ (2 * p) ∂gffMeasure m hm ≤
        ((2 * p - 1 : ℝ) ^ d * ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm) ^ p := by
  have hLp_tendsto : Tendsto (fun k => (hF_seq_L2 k).toLp (F_seq k)) atTop (nhds (hF_L2.toLp F)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hL2) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖(hF_seq_L2 k).toLp (F_seq k) - hF_L2.toLp F‖ ^ 2 =
        ∫ ω, (F_seq k ω - F ω) ^ 2 ∂gffMeasure m hm := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hF_seq_L2 k).toLp (F_seq k)) (hF_L2.toLp F),
        (hF_seq_L2 k).coeFn_toLp, hF_L2.coeFn_toLp] with ω hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq]
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← hsq] at hlt
    nlinarith [norm_nonneg ((hF_seq_L2 k).toLp (F_seq k) - hF_L2.toLp F)]
  have hmeas_tendsto : TendstoInMeasure (gffMeasure m hm) F_seq atTop F := by
    have heLp : Tendsto (fun k => eLpNorm (F_seq k - F) 2 (gffMeasure m hm)) atTop (nhds 0) := by
      have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hLp_tendsto
      have heq : ∀ k, eLpNorm (F_seq k - F) 2 (gffMeasure m hm) =
          ENNReal.ofReal ‖(hF_seq_L2 k).toLp (F_seq k) - hF_L2.toLp F‖ := fun k => by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hF_seq_L2 k).toLp (F_seq k)) (hF_L2.toLp F),
          (hF_seq_L2 k).coeFn_toLp, hF_L2.coeFn_toLp] with ω hsub h1 h2
        change F_seq k ω - F ω = _
        rw [hsub, Pi.sub_apply, h1, h2]
      simp_rw [heq]
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
      rw [ENNReal.ofReal_zero] at h0
      exact h0
    exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun k => (hF_seq_L2 k).aestronglyMeasurable) hF_meas heLp
  obtain ⟨ns, hns_mono, hae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  have hF_seq_int2p : ∀ k, Integrable (fun ω => (F_seq k ω) ^ (2 * p)) (gffMeasure m hm) := fun k => by
    obtain ⟨S, I, c, _, he⟩ := hpoly k
    have hmem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (F_seq k) q (gffMeasure m hm) := fun q hq => by
      have hfn : F_seq k = fun ω => ∑ α ∈ I, c α * ∏ j : S, (ω j.1) ^ (α j) := funext he
      rw [hfn]
      refine (memLp_finsetSum' (f := fun α (ω : GFFSample) => c α * ∏ j : S, (ω j.1) ^ (α j)) I
        fun α _ => ?_).ae_eq (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
      have hprod : ∀ s : Finset S, ∀ r : ℝ≥0∞, r ≠ ∞ →
          MemLp (fun ω => ∏ j ∈ s, (ω j.1) ^ (α j)) r (gffMeasure m hm) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro r _; simpa using memLp_const (1 : ℝ)
        | insert a s ha ih =>
          intro r hr; simp_rw [Finset.prod_insert ha]
          exact memLp_mul_of_all (fun r' hr' => memLp_pow_of_memLp_all (memLp_gff_eval m hm a.1) (α a) r' hr')
            (fun r' hr' => ih r' hr') r hr
      exact (hprod Finset.univ q hq).const_mul (c α)
    exact memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hmem (2 * p) 1 (by simp))
  have hL2_norm : Tendsto (fun k => ∫ ω, (F_seq k ω) ^ 2 ∂gffMeasure m hm) atTop
      (nhds (∫ ω, (F ω) ^ 2 ∂gffMeasure m hm)) := by
    have h1 : ∀ k, ∫ ω, (F_seq k ω) ^ 2 ∂gffMeasure m hm = ‖(hF_seq_L2 k).toLp (F_seq k)‖ ^ 2 := fun k => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hF_seq_L2 k).coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm = ‖hF_L2.toLp F‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF_L2.coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [h1, h2]; exact (hLp_tendsto.norm).pow 2
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((F ω) ^ (2 * p)) ∂gffMeasure m hm ≤
      ENNReal.ofReal (((2 * p - 1 : ℝ) ^ d * ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm) ^ p) := by
    have hae_lim : ∀ᵐ ω ∂gffMeasure m hm,
        ENNReal.ofReal ((F ω) ^ (2 * p)) =
          liminf (fun j => ENNReal.ofReal ((F_seq (ns j) ω) ^ (2 * p))) atTop := by
      filter_upwards [hae] with ω hω
      exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow (2 * p))).liminf_eq).symm
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le' fun j =>
      ((hF_seq_L2 (ns j)).aestronglyMeasurable.aemeasurable.pow_const (2 * p)).ennreal_ofReal).trans ?_
    have hle_j : ∀ j, ∫⁻ ω, ENNReal.ofReal ((F_seq (ns j) ω) ^ (2 * p)) ∂gffMeasure m hm ≤
        ENNReal.ofReal (((2 * p - 1 : ℝ) ^ d * ∫ ω, (F_seq (ns j) ω) ^ 2 ∂gffMeasure m hm) ^ p) := fun j => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hF_seq_int2p (ns j))
        (Eventually.of_forall fun ω => by change (0 : ℝ) ≤ (F_seq (ns j) ω) ^ (2 * p); rw [pow_mul]; positivity)]
      obtain ⟨S, hS⟩ := hpoly (ns j)
      exact ENNReal.ofReal_le_ofReal (gff_hypercontractivity_modePoly m hm S d p hp hS)
    have hlim_rhs : Tendsto (fun j => ENNReal.ofReal (((2 * p - 1 : ℝ) ^ d *
        ∫ ω, (F_seq (ns j) ω) ^ 2 ∂gffMeasure m hm) ^ p)) atTop
        (nhds (ENNReal.ofReal (((2 * p - 1 : ℝ) ^ d * ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm) ^ p))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (((hL2_norm.comp hns_mono.tendsto_atTop).const_mul _).pow p)
    exact (liminf_le_liminf (Eventually.of_forall hle_j)).trans_eq hlim_rhs.liminf_eq
  have hint : Integrable (fun ω => (F ω) ^ (2 * p)) (gffMeasure m hm) := by
    refine ⟨hF_meas.pow (2 * p), ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ω, ‖(F ω) ^ (2 * p)‖ₑ ∂gffMeasure m hm) =
        ∫⁻ ω, ENNReal.ofReal ((F ω) ^ (2 * p)) ∂gffMeasure m hm from lintegral_congr fun ω => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => by change (0 : ℝ) ≤ (F ω) ^ (2 * p); rw [pow_mul]; positivity)] at hfatou
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ d * ∫ ω, (F ω) ^ 2 ∂gffMeasure m hm := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact mul_nonneg (pow_nonneg (by linarith) d) (integral_nonneg fun _ => sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg h2p1_nn p)).mp hfatou

/-- **Exact hypercontractivity for continuum smeared Wick-power tail differences:**
for every `N : ℕ`, `n ≥ 1`, `p ≥ 1`, and bounded measurable `f` on `unitSquare`,
`∫ (L - wickSmeared m N n f)^(2p) ≤ ((2p - 1)^n * wickConvConst m n * (∫ f²) * (N + 1)⁻¹)^p`. -/
theorem gff_hypercontractivity_wickSmeared_sub_limit (m : ℝ) (hm : 0 < m) (N : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    {L : GFFSample → ℝ}
    (hL_ae : L =ᵐ[gffMeasure m hm] (wickSmearedLimit m hm hn hf_meas hM hf_bd : GFFSample → ℝ)) :
    Integrable (fun ω => (L ω - wickSmeared m N n f ω) ^ (2 * p)) (gffMeasure m hm) ∧
      ∫ ω, (L ω - wickSmeared m N n f ω) ^ (2 * p) ∂gffMeasure m hm ≤
        ((2 * p - 1 : ℝ) ^ n * (wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) *
          ((N : ℝ) + 1)⁻¹)) ^ p := by
  have hL_L2 : MemLp L 2 (gffMeasure m hm) :=
    (Lp.memLp (wickSmearedLimit m hm hn hf_meas hM hf_bd)).ae_eq hL_ae.symm
  have hN_L2 : MemLp (wickSmeared m N n f) 2 (gffMeasure m hm) :=
    memLp_wickSmeared m hm N n hf_meas hM hf_bd 2 (by simp)
  have hsub_L2 := hL_L2.sub hN_L2
  have hseq_L2 : ∀ k : ℕ, MemLp (fun ω => wickSmeared m (N + k) n f ω - wickSmeared m N n f ω) 2
      (gffMeasure m hm) := fun k =>
    (memLp_wickSmeared m hm (N + k) n hf_meas hM hf_bd 2 (by simp)).sub hN_L2
  have hL2_lim : Tendsto (fun k : ℕ =>
      ∫ ω, ((wickSmeared m (N + k) n f ω - wickSmeared m N n f ω) -
        (L ω - wickSmeared m N n f ω)) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) := by
    have heq : ∀ k : ℕ,
        ∫ ω, ((wickSmeared m (N + k) n f ω - wickSmeared m N n f ω) -
          (L ω - wickSmeared m N n f ω)) ^ 2 ∂gffMeasure m hm =
          ‖wickSmearedLp m hm (N + k) n hf_meas hM hf_bd -
            wickSmearedLimit m hm hn hf_meas hM hf_bd‖ ^ 2 := fun k => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm (N + k) n hf_meas hM hf_bd)
          (wickSmearedLimit m hm hn hf_meas hM hf_bd),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm (N + k) n hf_meas hM hf_bd 2 (by simp)), hL_ae]
        with ω hsub h1 h2
      rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [heq]
    have hshift := ((tendsto_wickSmearedLp m hm hn hf_meas hM hf_bd).comp
      (tendsto_add_atTop_nat N)).sub (tendsto_const_nhds (x := wickSmearedLimit m hm hn hf_meas hM hf_bd))
    simpa [sub_self, add_comm] using (hshift.norm).pow 2
  obtain ⟨hint, hbound⟩ := gff_hypercontractivity_of_tendsto_L2 m hm n p hp
    (F_seq := fun k ω => wickSmeared m (N + k) n f ω - wickSmeared m N n f ω)
    (F := fun ω => L ω - wickSmeared m N n f ω)
    (fun k => ⟨box2D (N + k), isModePoly_wickSmeared_sub m (Nat.le_add_right N k) n hf_meas hM hf_bd⟩)
    hsub_L2.aestronglyMeasurable hsub_L2 hseq_L2 hL2_lim
  refine ⟨hint, hbound.trans ?_⟩
  have hL2_bd : ∫ ω, (L ω - wickSmeared m N n f ω) ^ 2 ∂gffMeasure m hm ≤
      wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
    have heq : ∫ ω, (L ω - wickSmeared m N n f ω) ^ 2 ∂gffMeasure m hm =
        ‖wickSmearedLp m hm N n hf_meas hM hf_bd - wickSmearedLimit m hm hn hf_meas hM hf_bd‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N n hf_meas hM hf_bd)
          (wickSmearedLimit m hm hn hf_meas hM hf_bd),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N n hf_meas hM hf_bd 2 (by simp)), hL_ae]
        with ω hsub h1 h2
      rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [heq]; exact norm_sq_wickSmearedLp_sub_limit_le m hm N hn hf_meas hM hf_bd
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ n := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact pow_nonneg (by linarith) n
  exact pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hL2_bd h2p1_nn) p

end

end SymmetryPhysics.QFT2D.Phi42D
