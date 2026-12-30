/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanNPoint

/-!
# 2D Complex Lorentz Group `SO(2, ℂ)`, Bargmann–Hall–Wightman Extension, and `SO⁺(1, 1)` Boosts

Derives 2D Lorentz boost invariance (`SO⁺(1, 1)`) and `PT` symmetry from Euclidean `SO(2)`
invariance via analytic continuation on the 2D forward tube:

1. **2D Complex Lorentz Group & Light-Cone Coordinates (`rot2DC`, `lorentzBoost2D`,
   `rot2DC_lc_pos`, `rot2DC_lc_neg`, `mem_euclidTube2D_iff_lc`, `lorentzBoost2D_minkowski`):**
   proves that `rot2DC α` acts diagonally on light-cone coordinates `w_± = w₀ ± i w₁` as
   `(e^{i α} w_+, e^{-i α} w_-)`, that `lorentzBoost2D β = rot2DC (i β)` preserves `euclidTube2D`
   and `closedEuclidTube2D`, and induces the exact 1+1D Lorentz boost
   `(t, a) ↦ (t cosh β - a sinh β, a cosh β - t sinh β)` on Minkowski points `(i t, a)`.
2. **2D Bargmann–Hall–Wightman Theorem (`ExtendedTube2D`, `bhwExtend2D`,
   `bhwExtend2D_differentiableOn`, `bhwExtend2D_rot2DC_invariant`,
   `bhwExtend2D_lorentzBoost_invariant`, `bhwExtend2D_pt_invariant`):**
   proves fiber segment connectedness in 1+1D via the exact semicircular trig identity and extends
   every `SO(2)`-invariant holomorphic function `W` on `ForwardTube2D m` uniquely to an
   `SO(2, ℂ)`-, `SO⁺(1, 1)`-, and `PT`-invariant holomorphic function on `ExtendedTube2D m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. 2D Complex Lorentz Group `SO(2, ℂ)`, Light-Cone Coordinates, and `SO⁺(1, 1)` Boosts -/

/-- Complex 2D rotation `rot2DC α ∈ SO(2, ℂ)` acting on `ℂ × ℂ`. -/
def rot2DC (α : ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.cos α * w.1 - Complex.sin α * w.2, Complex.sin α * w.1 + Complex.cos α * w.2)

/-- 1+1D proper orthochronous Lorentz boost `lorentzBoost2D β = rot2DC (i β) ∈ SO⁺(1, 1)`. -/
def lorentzBoost2D (β : ℝ) (w : ℂ × ℂ) : ℂ × ℂ := rot2DC (I * (β : ℂ)) w

/-- Diagonal action of `rot2DC α` on `Fin m → ℂ × ℂ`. -/
def rot2DCVec (m : ℕ) (α : ℂ) (ζ : Fin m → ℂ × ℂ) : Fin m → ℂ × ℂ := fun k => rot2DC α (ζ k)

/-- Diagonal action of `lorentzBoost2D β` on `Fin m → ℂ × ℂ`. -/
def lorentzBoost2DVec (m : ℕ) (β : ℝ) (ζ : Fin m → ℂ × ℂ) : Fin m → ℂ × ℂ :=
  rot2DCVec m (I * (β : ℂ)) ζ

@[simp] lemma rot2DC_zero (w : ℂ × ℂ) : rot2DC 0 w = w := by ext <;> simp [rot2DC]

lemma rot2DC_add (α β : ℂ) (w : ℂ × ℂ) : rot2DC α (rot2DC β w) = rot2DC (α + β) w := by
  ext <;> simp only [rot2DC, Complex.cos_add, Complex.sin_add] <;> ring

lemma rot2DC_pi (w : ℂ × ℂ) : rot2DC (Real.pi : ℂ) w = -w := by
  ext <;> simp [rot2DC]

lemma rot2DC_add_int_two_pi (α : ℂ) (n : ℤ) (w : ℂ × ℂ) :
    rot2DC (α + (n : ℂ) * (2 * (Real.pi : ℂ))) w = rot2DC α w := by
  have hcos : Complex.cos (α + (n : ℂ) * (2 * (Real.pi : ℂ))) = Complex.cos α := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.cos_add_int_mul_two_pi α n
  have hsin : Complex.sin (α + (n : ℂ) * (2 * (Real.pi : ℂ))) = Complex.sin α := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.sin_add_int_mul_two_pi α n
  ext <;> simp [rot2DC, hcos, hsin]

lemma rot2DC_sq_sum (α : ℂ) (w : ℂ × ℂ) :
    (rot2DC α w).1 ^ 2 + (rot2DC α w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  dsimp only [rot2DC]
  have hcs := Complex.sin_sq_add_cos_sq α
  linear_combination (w.1 ^ 2 + w.2 ^ 2) * hcs

lemma rot2DC_lc_pos (α : ℂ) (w : ℂ × ℂ) :
    (rot2DC α w).1 + I * (rot2DC α w).2 = Complex.exp (I * α) * (w.1 + I * w.2) := by
  dsimp only [rot2DC]
  rw [show I * α = α * I by ring, Complex.exp_mul_I]
  ring_nf; rw [Complex.I_sq]; ring

lemma rot2DC_lc_neg (α : ℂ) (w : ℂ × ℂ) :
    (rot2DC α w).1 - I * (rot2DC α w).2 = Complex.exp (-I * α) * (w.1 - I * w.2) := by
  dsimp only [rot2DC]
  rw [show -I * α = (-α) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring_nf; rw [Complex.I_sq]; ring

lemma mem_euclidTube2D_iff_lc (w : ℂ × ℂ) :
    w ∈ euclidTube2D ↔ 0 < (w.1 + I * w.2).re ∧ 0 < (w.1 - I * w.2).re := by
  change |w.2.im| < w.1.re ↔ _
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_closedEuclidTube2D_iff_lc (w : ℂ × ℂ) :
    w ∈ closedEuclidTube2D ↔ 0 ≤ (w.1 + I * w.2).re ∧ 0 ≤ (w.1 - I * w.2).re := by
  change |w.2.im| ≤ w.1.re ↔ _
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma lorentzBoost2D_minkowski (β t a : ℝ) :
    lorentzBoost2D β (I * (t : ℂ), (a : ℂ)) =
      (I * ((t * Real.cosh β - a * Real.sinh β : ℝ) : ℂ),
        ((a * Real.cosh β - t * Real.sinh β : ℝ) : ℂ)) := by
  unfold lorentzBoost2D rot2DC
  have hc : Complex.cos (I * (β : ℂ)) = (Real.cosh β : ℂ) := by
    rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hs : Complex.sin (I * (β : ℂ)) = I * (Real.sinh β : ℂ) := by
    rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
  rw [hc, hs]; apply Prod.ext
  · push_cast; ring
  · push_cast; ring_nf; rw [Complex.I_sq]; ring

lemma lorentzBoost2D_mem_euclidTube2D (β : ℝ) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    lorentzBoost2D β w ∈ euclidTube2D := by
  rw [mem_euclidTube2D_iff_lc] at hw ⊢
  unfold lorentzBoost2D
  rw [rot2DC_lc_pos, rot2DC_lc_neg]
  have h1 : Complex.exp (I * (I * (β : ℂ))) = (Real.exp (-β) : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have h2 : Complex.exp (-I * (I * (β : ℂ))) = (Real.exp β : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_exp]
  rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact ⟨mul_pos (Real.exp_pos _) hw.1, mul_pos (Real.exp_pos _) hw.2⟩

lemma lorentzBoost2D_mem_closedEuclidTube2D (β : ℝ) {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) :
    lorentzBoost2D β w ∈ closedEuclidTube2D := by
  rw [mem_closedEuclidTube2D_iff_lc] at hw ⊢
  unfold lorentzBoost2D
  rw [rot2DC_lc_pos, rot2DC_lc_neg]
  have h1 : Complex.exp (I * (I * (β : ℂ))) = (Real.exp (-β) : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have h2 : Complex.exp (-I * (I * (β : ℂ))) = (Real.exp β : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_exp]
  rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact ⟨mul_nonneg (Real.exp_pos _).le hw.1, mul_nonneg (Real.exp_pos _).le hw.2⟩

lemma rot2DCVec_zero (m : ℕ) (ζ : Fin m → ℂ × ℂ) : rot2DCVec m 0 ζ = ζ :=
  funext fun k => rot2DC_zero (ζ k)

lemma rot2DCVec_add (m : ℕ) (α β : ℂ) (ζ : Fin m → ℂ × ℂ) :
    rot2DCVec m α (rot2DCVec m β ζ) = rot2DCVec m (α + β) ζ :=
  funext fun k => rot2DC_add α β (ζ k)

lemma rot2DCVec_pi (m : ℕ) (ζ : Fin m → ℂ × ℂ) : rot2DCVec m (Real.pi : ℂ) ζ = -ζ :=
  funext fun k => rot2DC_pi (ζ k)

lemma rot2DCVec_differentiable_arg (m : ℕ) (α : ℂ) : Differentiable ℂ (rot2DCVec m α) :=
  differentiable_pi.mpr fun k => by
    unfold rot2DCVec rot2DC
    exact (((differentiable_const _).mul (differentiable_fst.comp (differentiable_apply k))).sub
      ((differentiable_const _).mul (differentiable_snd.comp (differentiable_apply k)))).prodMk
      (((differentiable_const _).mul (differentiable_fst.comp (differentiable_apply k))).add
      ((differentiable_const _).mul (differentiable_snd.comp (differentiable_apply k))))

lemma rot2DCVec_differentiable_angle (m : ℕ) (ζ : Fin m → ℂ × ℂ) :
    Differentiable ℂ (fun α : ℂ => rot2DCVec m α ζ) :=
  differentiable_pi.mpr fun k => by
    unfold rot2DCVec rot2DC
    exact (((Complex.differentiable_cos.mul (differentiable_const _)).sub
      (Complex.differentiable_sin.mul (differentiable_const _)))).prodMk
      (((Complex.differentiable_sin.mul (differentiable_const _)).add
      (Complex.differentiable_cos.mul (differentiable_const _))))

/-! ### 2. 2D Extended Tube & Bargmann–Hall–Wightman Analytic Continuation -/

/-- 2D Extended Tube `T'_m = ⋃_{α ∈ ℂ} rot2DCVec m α '' ForwardTube2D m`. -/
def ExtendedTube2D (m : ℕ) : Set (Fin m → ℂ × ℂ) :=
  {z | ∃ α : ℂ, rot2DCVec m α z ∈ ForwardTube2D m}

lemma forwardTube2D_subset_extendedTube2D (m : ℕ) : ForwardTube2D m ⊆ ExtendedTube2D m :=
  fun z hz => ⟨0, by simpa [rot2DCVec_zero] using hz⟩

lemma isOpen_extendedTube2D (m : ℕ) : IsOpen (ExtendedTube2D m) := by
  have heq : ExtendedTube2D m = ⋃ α : ℂ, (rot2DCVec m α) ⁻¹' ForwardTube2D m := by
    ext z; simp [ExtendedTube2D]
  rw [heq]
  exact isOpen_iUnion fun α => (isOpen_forwardTube2D m).preimage (rot2DCVec_differentiable_arg m α).continuous

lemma rot2DCVec_mem_extendedTube2D {m : ℕ} (α : ℂ) {z : Fin m → ℂ × ℂ} (hz : z ∈ ExtendedTube2D m) :
    rot2DCVec m α z ∈ ExtendedTube2D m := by
  rcases hz with ⟨β, hβ⟩
  refine ⟨β - α, ?_⟩
  rw [rot2DCVec_add, sub_add_cancel]; exact hβ

/-- **2D BHW Fiber Segment Connectedness:**
if `ζ ∈ ForwardTube2D m` and `rot2DCVec m γ ζ ∈ ForwardTube2D m`, then there is a `2 π`-equivalent
complex angle `γ'` such that the entire straight segment `t ↦ t * γ'` (`t ∈ [0, 1]`) stays inside
the fiber `{α | rot2DCVec m α ζ ∈ ForwardTube2D m}`. -/
lemma bhw2D_fiber_segment {m : ℕ} {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D m)
    {γ : ℂ} (hγ : rot2DCVec m γ ζ ∈ ForwardTube2D m) :
    ∃ γ' : ℂ, rot2DCVec m γ' ζ = rot2DCVec m γ ζ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, rot2DCVec m ((t : ℂ) * γ') ζ ∈ ForwardTube2D m := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨γ, rfl, fun _ _ k => k.elim0⟩
  let k₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  -- Reduce `γ.re` modulo `2 π` into `(-π, π]`
  let n : ℤ := ⌊(γ.re + Real.pi) / (2 * Real.pi)⌋
  let δ : ℝ := γ.re - (n : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hδ_lo : -Real.pi ≤ δ := by
    have h1 := Int.floor_le ((γ.re + Real.pi) / (2 * Real.pi))
    have h2 : (n : ℝ) * (2 * Real.pi) ≤ γ.re + Real.pi := (le_div_iff₀ h2pi).mp h1
    dsimp only [δ]; linarith
  have hδ_hi : δ < Real.pi := by
    have h1 := Int.lt_floor_add_one ((γ.re + Real.pi) / (2 * Real.pi))
    have h2 : γ.re + Real.pi < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h1
    dsimp only [δ]; linarith
  let γ' : ℂ := (δ : ℂ) + I * (γ.im : ℂ)
  have hγ'_eq : γ' = γ + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply Complex.ext
    · simp [γ', δ]; ring
    · simp [γ']
  have hrot_eq : rot2DCVec m γ' ζ = rot2DCVec m γ ζ := by
    rw [hγ'_eq]; exact funext fun k => rot2DC_add_int_two_pi γ (-n) (ζ k)
  -- Show `δ ≠ -π` using `k₀` (`e^{i(-π)} = -1` reverses sign of `Re(w_+) > 0`!)
  have hδ_gt : -Real.pi < δ := by
    refine lt_of_le_of_ne hδ_lo fun heq => ?_
    have hk0_0 := (mem_euclidTube2D_iff_lc (ζ k₀)).mp (hζ k₀)
    have hk0_1 := (mem_euclidTube2D_iff_lc (rot2DC γ' (ζ k₀))).mp (by
      have := hγ k₀; rwa [← congr_fun hrot_eq k₀] at this)
    rw [rot2DC_lc_pos] at hk0_1
    have hexp : Complex.exp (I * γ') = (-Real.exp (-γ.im) : ℂ) := by
      have : I * γ' = (-(γ.im) : ℂ) + (-(Real.pi : ℂ)) * I := by
        dsimp only [γ']; rw [← heq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [this, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.cos_pi, Complex.sin_pi, ← Complex.ofReal_neg, Complex.ofReal_exp]
      ring
    rw [hexp, show (-Real.exp (-γ.im) : ℂ) = ((-Real.exp (-γ.im) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul] at hk0_1
    nlinarith [Real.exp_pos (-γ.im), hk0_0.1, hk0_1.1]
  refine ⟨γ', hrot_eq, fun t ht k => ?_⟩
  change rot2DC ((t : ℂ) * γ') (ζ k) ∈ euclidTube2D
  rw [mem_euclidTube2D_iff_lc, rot2DC_lc_pos, rot2DC_lc_neg]
  have h0 := (mem_euclidTube2D_iff_lc (ζ k)).mp (hζ k)
  have h1 := (mem_euclidTube2D_iff_lc (rot2DC γ' (ζ k))).mp (by
    have := hγ k; rwa [← congr_fun hrot_eq k] at this)
  rw [rot2DC_lc_pos, rot2DC_lc_neg] at h1
  -- Extract pure-phase positivity at `δ` from `h1` by cancelling `e^{±γ.im} > 0`
  have hexp_pos (s : ℝ) : Complex.exp (I * ((s : ℂ) * γ')) =
      (Real.exp (-(s * γ.im)) : ℂ) * Complex.exp (I * ((s * δ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    dsimp only [γ']; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hexp_neg (s : ℝ) : Complex.exp (-I * ((s : ℂ) * γ')) =
      (Real.exp (s * γ.im) : ℂ) * Complex.exp (-I * ((s * δ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    dsimp only [γ']; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have h1p : 0 < (Complex.exp (I * (δ : ℂ)) * ((ζ k).1 + I * (ζ k).2)).re := by
    have hp := h1.1
    have he := hexp_pos 1; simp only [Complex.ofReal_one, one_mul] at he
    rw [he, mul_assoc, Complex.re_ofReal_mul] at hp
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp
  have h1n : 0 < (Complex.exp (-I * (δ : ℂ)) * ((ζ k).1 - I * (ζ k).2)).re := by
    have hn := h1.2
    have he := hexp_neg 1; simp only [Complex.ofReal_one, one_mul] at he
    rw [he, mul_assoc, Complex.re_ofReal_mul] at hn
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hn
  -- Exact semicircular trig interpolation for `δ ∈ (-π, π)`
  have htrig (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (z : ℂ) (hz0 : 0 < z.re)
      (hz1 : 0 < (Complex.exp (I * ((ε * δ : ℝ) : ℂ)) * z).re) :
      0 < (Complex.exp (I * ((ε * (t * δ) : ℝ) : ℂ)) * z).re := by
    by_cases hδ0 : δ = 0
    · simpa [hδ0] using hz0
    · have hε_ne : ε * δ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hδ0
      have hsin_ne : Real.sin (ε * δ) ≠ 0 := by
        rcases hε with rfl | rfl
        · rw [one_mul]; rcases lt_or_gt_of_ne hδ0 with h | h
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hδ_gt).ne
          · exact (Real.sin_pos_of_pos_of_lt_pi h hδ_hi).ne'
        · rw [neg_one_mul, Real.sin_neg]; rcases lt_or_gt_of_ne hδ0 with h | h
          · exact neg_ne_zero.mpr (Real.sin_neg_of_neg_of_neg_pi_lt h hδ_gt).ne
          · exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h hδ_hi).ne'
      have hid : (Real.sin (ε * δ) : ℂ) * Complex.exp (I * ((ε * (t * δ) : ℝ) : ℂ)) =
          (Real.sin ((1 - t) * (ε * δ)) : ℂ) + (Real.sin (t * (ε * δ)) : ℂ) * Complex.exp (I * ((ε * δ : ℝ) : ℂ)) := by
        have hce (x : ℝ) : Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
        have ht_eq : ε * (t * δ) = t * (ε * δ) := by ring
        rw [ht_eq, hce, hce]; apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
          have hsub : (1 - t) * (ε * δ) = ε * δ - t * (ε * δ) := by ring
          rw [hsub, Real.sin_sub]; ring
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
            Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero]
          ring
      have hre_id : Real.sin (ε * δ) * (Complex.exp (I * ((ε * (t * δ) : ℝ) : ℂ)) * z).re =
          Real.sin ((1 - t) * (ε * δ)) * z.re +
          Real.sin (t * (ε * δ)) * (Complex.exp (I * ((ε * δ : ℝ) : ℂ)) * z).re := by
        have h := congr_arg Complex.re (congr_arg (· * z) hid)
        rw [mul_assoc, add_mul, mul_assoc] at h
        simpa only [Complex.re_ofReal_mul, Complex.add_re] using h
      set φ := ε * δ
      have hφ_lt : |φ| < Real.pi := by
        rw [abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
        exact abs_lt.mpr ⟨hδ_gt, hδ_hi⟩
      rcases lt_or_gt_of_ne hε_ne with hφ_neg | hφ_pos
      · have hs : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hφ_neg (abs_lt.mp hφ_lt).1
        have ha : Real.sin ((1 - t) * φ) ≤ 0 := by
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg (by linarith) hφ_neg)
              (by nlinarith [ht.1, (abs_lt.mp hφ_lt).1])).le
        have hb : Real.sin (t * φ) ≤ 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg ht0 hφ_neg)
              (by nlinarith [ht.2, (abs_lt.mp hφ_lt).1])).le
        have hstrict : Real.sin ((1 - t) * φ) * z.re + Real.sin (t * φ) * (Complex.exp (I * (φ : ℂ)) * z).re < 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp; exact mul_neg_of_neg_of_pos hs hz0
          · have hb' : Real.sin (t * φ) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg ht0 hφ_neg)
              (by nlinarith [ht.2, (abs_lt.mp hφ_lt).1])
            nlinarith
        nlinarith
      · have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (abs_lt.mp hφ_lt).2
        have ha : 0 ≤ Real.sin ((1 - t) * φ) := by
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp
          · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hφ_pos)
              (by nlinarith [ht.1, (abs_lt.mp hφ_lt).2])).le
        have hb : 0 ≤ Real.sin (t * φ) := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp
          · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hφ_pos)
              (by nlinarith [ht.2, (abs_lt.mp hφ_lt).2])).le
        have hstrict : 0 < Real.sin ((1 - t) * φ) * z.re + Real.sin (t * φ) * (Complex.exp (I * (φ : ℂ)) * z).re := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp; exact mul_pos hs hz0
          · have hb' : 0 < Real.sin (t * φ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hφ_pos)
              (by nlinarith [ht.2, (abs_lt.mp hφ_lt).2])
            nlinarith
        nlinarith
  rw [hexp_pos t, hexp_neg t, mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine ⟨mul_pos (Real.exp_pos _) ?_, mul_pos (Real.exp_pos _) ?_⟩
  · simpa using htrig 1 (Or.inl rfl) ((ζ k).1 + I * (ζ k).2) h0.1 (by simpa using h1p)
  · have h1n' : 0 < (Complex.exp (I * ((-1 * δ : ℝ) : ℂ)) * ((ζ k).1 - I * (ζ k).2)).re := by
      simpa [show I * ((-1 * δ : ℝ) : ℂ) = -I * (δ : ℂ) by push_cast; ring] using h1n
    have ht' := htrig (-1) (Or.inr rfl) ((ζ k).1 - I * (ζ k).2) h0.2 h1n'
    simpa [show I * ((-1 * (t * δ) : ℝ) : ℂ) = -I * ((t * δ : ℝ) : ℂ) by push_cast; ring] using ht'

/-- Well-definedness of the 2D Bargmann–Hall–Wightman extension: if `W` is holomorphic on
`ForwardTube2D m` and `SO(2)`-invariant on `ForwardTube2D m`, then `W (rot2DCVec m γ ζ) = W ζ`
whenever both `ζ` and `rot2DCVec m γ ζ` lie in `ForwardTube2D m`. -/
theorem bhw2D_invariant_on_tube {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D m)
    {γ : ℂ} (hγ : rot2DCVec m γ ζ ∈ ForwardTube2D m) :
    W (rot2DCVec m γ ζ) = W ζ := by
  obtain ⟨γ', hrot_eq, hseg⟩ := bhw2D_fiber_segment hζ hγ
  rw [← hrot_eq]
  let F : Set ℂ := {α : ℂ | rot2DCVec m α ζ ∈ ForwardTube2D m}
  have hF_open : IsOpen F := (isOpen_forwardTube2D m).preimage (rot2DCVec_differentiable_angle m ζ).continuous
  let K : Set ℂ := (fun t : ℝ => (t : ℂ) * γ') '' Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hK_sub : K ⊆ F := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  obtain ⟨r, hr, hth⟩ := hK_compact.exists_thickening_subset_open hF_open hK_sub
  have hr_sub : ∀ x ∈ K, Metric.ball x r ⊆ F := fun x hx z hz =>
    hth (Metric.mem_thickening_iff.mpr ⟨x, hx, hz⟩)
  let U : Set ℂ := ⋃ x ∈ K, Metric.ball x r
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU_sub : U ⊆ F := Set.iUnion₂_subset hr_sub
  have hU_conv : Convex ℝ U := by
    rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases Set.mem_iUnion₂.mp hz₁ with ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩
    rcases Set.mem_iUnion₂.mp hz₂ with ⟨_, ⟨t₂, ht₂, rfl⟩, h2⟩
    refine Set.mem_iUnion₂.mpr ⟨((a * t₁ + b * t₂ : ℝ) : ℂ) * γ',
      ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2 ⊢
    have hrew : a • z₁ + b • z₂ - ((a * t₁ + b * t₂ : ℝ) : ℂ) * γ' =
        a • (z₁ - (t₁ : ℂ) * γ') + b • (z₂ - (t₂ : ℂ) * γ') := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hrew]
    calc ‖a • (z₁ - (t₁ : ℂ) * γ') + b • (z₂ - (t₂ : ℂ) * γ')‖
        ≤ ‖a • (z₁ - (t₁ : ℂ) * γ')‖ + ‖b • (z₂ - (t₂ : ℂ) * γ')‖ := norm_add_le _ _
      _ = a * ‖z₁ - (t₁ : ℂ) * γ'‖ + b * ‖z₂ - (t₂ : ℂ) * γ'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using h2
          · nlinarith
      _ = r := by nlinarith
  let g : ℂ → ℂ := fun α => W (rot2DCVec m α ζ)
  have hg_diff : DifferentiableOn ℂ g U := fun α hα =>
    ((hW_diff.differentiableAt ((isOpen_forwardTube2D m).mem_nhds (hU_sub hα))).comp α
      ((rot2DCVec_differentiable_angle m ζ).differentiableAt)).differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ U := Set.mem_iUnion₂.mpr ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, Metric.mem_ball_self hr⟩
  have hγ'_mem : γ' ∈ U := Set.mem_iUnion₂.mpr ⟨γ', ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, Metric.mem_ball_self hr⟩
  have hfreq : ∃ᶠ α in 𝓝[≠] (0 : ℂ), g α = W ζ := by
    rw [Filter.frequently_iff]; intro V hV
    rw [nhdsWithin, Filter.mem_inf_principal] at hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let θ : ℝ := min (ε / 2) (r / 2)
    have hθ : 0 < θ := lt_min (half_pos hε) (half_pos hr)
    have hθU : (θ : ℂ) ∈ U := Set.mem_iUnion₂.mpr ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hθ.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)⟩
    refine ⟨(θ : ℂ), hball ?_ (Complex.ofReal_ne_zero.mpr hθ.ne'), hW_so2 θ ζ hζ (hU_sub hθU)⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hθ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact (hg_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := W ζ)) hU_conv.isPreconnected h0_mem hfreq hγ'_mem

/-- **2D Bargmann–Hall–Wightman Analytic Extension** `bhwExtend2D W` on `ExtendedTube2D m`. -/
def bhwExtend2D {m : ℕ} (W : (Fin m → ℂ × ℂ) → ℂ) (z : Fin m → ℂ × ℂ) : ℂ :=
  if h : z ∈ ExtendedTube2D m then W (rot2DCVec m (Classical.choose h) z) else 0

theorem bhwExtend2D_eq_of_mem {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    {z : Fin m → ℂ × ℂ} {α : ℂ} (hα : rot2DCVec m α z ∈ ForwardTube2D m) :
    bhwExtend2D W z = W (rot2DCVec m α z) := by
  have hz : z ∈ ExtendedTube2D m := ⟨α, hα⟩
  unfold bhwExtend2D; rw [dif_pos hz]
  set α₀ := Classical.choose hz
  have hα₀ : rot2DCVec m α₀ z ∈ ForwardTube2D m := Classical.choose_spec hz
  have heq : rot2DCVec m α₀ z = rot2DCVec m (α₀ - α) (rot2DCVec m α z) := by
    rw [rot2DCVec_add, sub_add_cancel]
  rw [heq] at hα₀ ⊢
  exact bhw2D_invariant_on_tube hW_diff hW_so2 hα hα₀

theorem bhwExtend2D_eq_on_tube {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D m) :
    bhwExtend2D W ζ = W ζ := by
  simpa [rot2DCVec_zero] using bhwExtend2D_eq_of_mem hW_diff hW_so2 (α := 0) (by simpa [rot2DCVec_zero] using hζ)

theorem bhwExtend2D_differentiableOn {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ) :
    DifferentiableOn ℂ (bhwExtend2D W) (ExtendedTube2D m) := by
  intro z hz
  rcases hz with ⟨α, hα⟩
  have hU : IsOpen ((rot2DCVec m α) ⁻¹' ForwardTube2D m) :=
    (isOpen_forwardTube2D m).preimage (rot2DCVec_differentiable_arg m α).continuous
  have hd : DifferentiableAt ℂ (fun w => W (rot2DCVec m α w)) z :=
    (hW_diff.differentiableAt ((isOpen_forwardTube2D m).mem_nhds hα)).comp z
      (rot2DCVec_differentiable_arg m α).differentiableAt
  refine (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hα) fun w hw => ?_)).differentiableWithinAt
  exact bhwExtend2D_eq_of_mem hW_diff hW_so2 hw

theorem bhwExtend2D_rot2DC_invariant {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    (α : ℂ) {z : Fin m → ℂ × ℂ} (hz : z ∈ ExtendedTube2D m) :
    bhwExtend2D W (rot2DCVec m α z) = bhwExtend2D W z := by
  rcases hz with ⟨β, hβ⟩
  have h1 : rot2DCVec m (β - α) (rot2DCVec m α z) ∈ ForwardTube2D m := by
    rwa [rot2DCVec_add, sub_add_cancel]
  rw [bhwExtend2D_eq_of_mem hW_diff hW_so2 h1, rot2DCVec_add, sub_add_cancel,
    bhwExtend2D_eq_of_mem hW_diff hW_so2 hβ]

/-- **2D Lorentz Boost Invariance (`SO⁺(1, 1)`)** on `ForwardTube2D m` and `ClosedForwardTube2D m`
(including all Minkowski boundary points) from Euclidean `SO(2)` invariance. -/
theorem bhwExtend2D_lorentzBoost_invariant {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    (β : ℝ) {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D m) :
    W (lorentzBoost2DVec m β ζ) = W ζ := by
  have hboost : lorentzBoost2DVec m β ζ ∈ ForwardTube2D m := fun k => lorentzBoost2D_mem_euclidTube2D β (hζ k)
  rw [← bhwExtend2D_eq_on_tube hW_diff hW_so2 hboost, ← bhwExtend2D_eq_on_tube hW_diff hW_so2 hζ]
  exact bhwExtend2D_rot2DC_invariant hW_diff hW_so2 (I * (β : ℂ)) (forwardTube2D_subset_extendedTube2D m hζ)

theorem bhwExtend2D_lorentzBoost_boundary_invariant {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_cont : ContinuousOn W (ClosedForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    (β : ℝ) {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ClosedForwardTube2D m) :
    W (lorentzBoost2DVec m β ζ) = W ζ := by
  let seq (n : ℕ) : Fin m → ℂ × ℂ := fun k => ((ζ k).1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), (ζ k).2)
  have hseq_open (n : ℕ) : seq n ∈ ForwardTube2D m := fun k => by
    change |(ζ k).2.im| < ((ζ k).1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [show |(ζ k).2.im| ≤ (ζ k).1.re from hζ k]
  have hseq_tend : Tendsto seq atTop (𝓝 ζ) := tendsto_pi_nhds.mpr fun k => by
    have h0 : Tendsto (fun n : ℕ => (ζ k).1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (ζ k).1) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    exact h0.prodMk_nhds tendsto_const_nhds
  have hL : Tendsto (fun n : ℕ => W (lorentzBoost2DVec m β (seq n))) atTop (𝓝 (W (lorentzBoost2DVec m β ζ))) :=
    (hW_cont.continuousWithinAt (fun k => lorentzBoost2D_mem_closedEuclidTube2D β (hζ k))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((rot2DCVec_differentiable_arg m (I * (β : ℂ))).continuous.tendsto ζ).comp hseq_tend)
        (Eventually.of_forall fun n k => lorentzBoost2D_mem_closedEuclidTube2D β (euclidTube2D_subset_closed (hseq_open n k))))
  have hR : Tendsto (fun n : ℕ => W (seq n)) atTop (𝓝 (W ζ)) :=
    (hW_cont.continuousWithinAt hζ).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall fun n => forwardTube2D_subset_closed m (hseq_open n)))
  exact tendsto_nhds_unique (hL.congr fun n => bhwExtend2D_lorentzBoost_invariant hW_diff hW_so2 β (hseq_open n)) hR

/-- **2D `PT` (Total Reflection) Invariance** on `ExtendedTube2D m`: `bhwExtend2D W (-z) = bhwExtend2D W z`. -/
theorem bhwExtend2D_pt_invariant {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    {z : Fin m → ℂ × ℂ} (hz : z ∈ ExtendedTube2D m) :
    bhwExtend2D W (-z) = bhwExtend2D W z := by
  rw [← rot2DCVec_pi m z]
  exact bhwExtend2D_rot2DC_invariant hW_diff hW_so2 (Real.pi : ℂ) hz

end

end SymmetryPhysics.QFT2D.Phi42D
