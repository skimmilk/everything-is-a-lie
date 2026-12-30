/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Bosonization
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerMasslessMeasure
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.InteractingMeasure

/-!
# 2D Schwinger Model (`QED₂`): Free Massive Bosonized OS Hilbert Space, `L²(ℝ)` Mass Gap & Sine-Gordon OS Positivity

Instantiates the Osterwalder–Schrader Hilbert space on `T²` for the free massive boson field
`gffMeasure (schwingerMass e)` of mass `m_γ = |e| / √π` expected from bosonization of massless
`QED₂`, constructs separately the infinite-volume 1-particle transfer semigroup `schwingerTransferOp`
on `L²(ℝ)` with sharp spectral gap `m_γ` (not identified as an operator on `SchwingerOSHilbert`),
and proves OS reflection positivity for continuum positive-time smeared sine-Gordon cosine
interactions:

1. **Osterwalder–Schrader Hilbert Space on `T²` (`schwingerOSBilinForm`, `SchwingerOSHilbert`,
   `schwingerOSVacuum`):**
   Instantiates the OS bilinear form on bounded positive-time observables `PosTimeObs m_γ`, passes
   to the Mathlib `InnerProductSpace ℝ` completion `SchwingerOSHilbert e he`, and proves that the
   reconstructed vacuum `Ω` has unit norm (`‖Ω‖ = 1`, `Ω ≠ 0`).
2. **Infinite-Volume 1-Particle Euclidean Transfer Semigroup & Sharp Mass Gap
   (`schwingerTransferOp`, `schwingerTransferOp_mass_gap`):**
   Constructs `T_t : L²(ℝ) →L[ℝ] L²(ℝ)` acting by `(T_t f)(p) = exp(-t √(p² + m_γ²)) f(p)`,
   proves the semigroup law `T_{s+t} = T_s ∘ T_t`, symmetry `⟪T_t u, v⟫ = ⟪u, T_t v⟫`,
   contraction bound `‖T_t u‖ ≤ exp(-m_γ t) ‖u‖` for all `u ∈ L²(ℝ)`, and sharpness witness
   establishing that no larger gap `m_γ + ε` holds.
3. **Continuum Positive-Time Smeared Sine-Gordon OS Reflection Positivity
   (`sineGordon_smeared_os_reflection_positivity`):**
   Proves exact OS reflection positivity for every symmetric continuum positive-time smeared
   cosine interaction `exp(W_+ + W_+ ∘ Θ)` against `gffMeasure m`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.LatticeGauge

noncomputable section

/-! ### 1. Osterwalder–Schrader Hilbert Space Reconstruction on `T²` -/

/-- Massless `QED₂` OS bilinear form on `PosTimeObs (schwingerMass e)` obtained after integrating
out the fermions via the Schwinger determinant (exact massive GFF at `m_γ = |e| / √π`). -/
def schwingerOSBilinForm (e : ℝ) (he : e ≠ 0) :
    OSBilinearForm (PosTimeObs (schwingerMass e) (schwingerMass_pos he)) :=
  phi4OSBilinForm (schwingerMass e) (schwingerMass_pos he) 0 le_rfl

/-- Mathlib `InnerProductSpace ℝ` completion: reconstructed OS physical Hilbert space of massless `QED₂`. -/
abbrev SchwingerOSHilbert (e : ℝ) (he : e ≠ 0) :=
  Phi4OSHilbert (schwingerMass e) (schwingerMass_pos he) 0 le_rfl

/-- Reconstructed massless `QED₂` OS vacuum state `Ω` (`‖Ω‖ = 1`, `Ω ≠ 0`). -/
def schwingerOSVacuum (e : ℝ) (he : e ≠ 0) : SchwingerOSHilbert e he :=
  phi4OSVacuum (schwingerMass e) (schwingerMass_pos he) 0 le_rfl

theorem schwingerOSVacuum_norm (e : ℝ) (he : e ≠ 0) :
    ‖schwingerOSVacuum e he‖ = 1 ∧ schwingerOSVacuum e he ≠ 0 :=
  ⟨phi4OSVacuum_norm (schwingerMass e) (schwingerMass_pos he) 0 le_rfl,
    phi4OSVacuum_ne_zero (schwingerMass e) (schwingerMass_pos he) 0 le_rfl⟩

/-! ### 2. Infinite-Volume Euclidean Transfer Semigroup & Exact Sharp Mass Gap `m_γ = |e| / √π` -/

private lemma memLp_schwingerTransfer (e t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ => Real.exp (-t * schwingerDispersion e p) * f p) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun p : ℝ => Real.exp (-t * schwingerDispersion e p)) := by
    unfold schwingerDispersion; fun_prop
  refine (Lp.memLp f).of_le_mul (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (c := Real.exp (-schwingerMass e * t)) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [schwingerMass_le_dispersion e p])) (abs_nonneg _)

/-- Infinite-volume 1-particle Schwinger boson Euclidean time-translation operator `T_t` on `L²(ℝ)`:
`(T_t f)(p) = exp(-t √(p² + m_γ²)) f(p)`. -/
def schwingerTransferOp (e : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_schwingerTransfer e t ht f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_schwingerTransfer e t ht (f + g)).coeFn_toLp,
          (memLp_schwingerTransfer e t ht f).coeFn_toLp,
          (memLp_schwingerTransfer e t ht g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_schwingerTransfer e t ht f).toLp _)
            ((memLp_schwingerTransfer e t ht g).toLp _)] with p h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_schwingerTransfer e t ht (c • f)).coeFn_toLp,
          (memLp_schwingerTransfer e t ht f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_schwingerTransfer e t ht f).toLp _)] with p h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    (Real.exp (-schwingerMass e * t))
    (fun f => by
      change ‖(memLp_schwingerTransfer e t ht f).toLp _‖ ≤ Real.exp (-schwingerMass e * t) * ‖f‖
      have hsq : ‖(memLp_schwingerTransfer e t ht f).toLp _‖ ^ 2 ≤
          (Real.exp (-schwingerMass e * t) * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def,
          L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae
          ((Lp.memLp _).integrable_mul (Lp.memLp _))
          (((Lp.memLp f).integrable_mul (Lp.memLp f)).const_mul _) ?_
        filter_upwards [(memLp_schwingerTransfer e t ht f).coeFn_toLp] with p hp
        rw [hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
        have hexp : Real.exp (-t * schwingerDispersion e p) ^ 2 ≤
            Real.exp (-schwingerMass e * t) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (by nlinarith [schwingerMass_le_dispersion e p])) 2
        nlinarith [sq_nonneg (f p)]
      nlinarith [norm_nonneg ((memLp_schwingerTransfer e t ht f).toLp _),
        mul_nonneg (Real.exp_pos (-schwingerMass e * t)).le (norm_nonneg f)])

/-- **Exact Semigroup Law, Symmetry, and Sharp Spectral Mass Gap `m_γ = |e| / √π > 0`:**
1. `T_{s + t} = T_s ∘ T_t` and `⟪T_t u, v⟫ = ⟪u, T_t v⟫`.
2. Contraction bound: `‖T_t u‖ ≤ exp(-m_γ t) ‖u‖` for all `u ∈ L²(ℝ)` and `t ≥ 0`.
3. Sharpness: for every `ε > 0` and `t > 0`, there exists `u ≠ 0` with
   `exp(-(m_γ + ε) t) ‖u‖ ≤ ‖T_t u‖`, fixing the exact spectral mass gap at `m_γ = |e| / √π`. -/
theorem schwingerTransferOp_mass_gap {e : ℝ} (he : e ≠ 0) :
    (∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      schwingerTransferOp e (s + t) (add_nonneg hs ht) =
        (schwingerTransferOp e s hs).comp (schwingerTransferOp e t ht)) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (u v : Lp ℝ 2 (volume : Measure ℝ)),
      ⟪schwingerTransferOp e t ht u, v⟫_ℝ = ⟪u, schwingerTransferOp e t ht v⟫_ℝ) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (u : Lp ℝ 2 (volume : Measure ℝ)),
      ‖schwingerTransferOp e t ht u‖ ≤ Real.exp (-schwingerMass e * t) * ‖u‖) ∧
    (∀ (t ε : ℝ) (ht : 0 < t), 0 < ε →
      ∃ u : Lp ℝ 2 (volume : Measure ℝ), u ≠ 0 ∧
        Real.exp (-(schwingerMass e + ε) * t) * ‖u‖ ≤ ‖schwingerTransferOp e t ht.le u‖) := by
  refine ⟨fun s t hs ht => ?_, fun t ht u v => ?_, fun t ht u => ?_, fun t ε ht _hε => ?_⟩
  · ext1 u; apply Lp.ext
    filter_upwards [(memLp_schwingerTransfer e (s + t) (add_nonneg hs ht) u).coeFn_toLp,
      (memLp_schwingerTransfer e s hs (schwingerTransferOp e t ht u)).coeFn_toLp,
      (memLp_schwingerTransfer e t ht u).coeFn_toLp] with p h1 h2 h3
    have h1' : ((schwingerTransferOp e (s + t) (add_nonneg hs ht) u : Lp ℝ 2 volume) : ℝ → ℝ) p =
        Real.exp (-(s + t) * schwingerDispersion e p) * u p := h1
    simp only [ContinuousLinearMap.comp_apply]
    have h2' : ((schwingerTransferOp e s hs (schwingerTransferOp e t ht u) : Lp ℝ 2 volume) : ℝ → ℝ) p =
        Real.exp (-s * schwingerDispersion e p) * (schwingerTransferOp e t ht u : Lp ℝ 2 volume) p := h2
    have h3' : ((schwingerTransferOp e t ht u : Lp ℝ 2 volume) : ℝ → ℝ) p =
        Real.exp (-t * schwingerDispersion e p) * u p := h3
    rw [h1', h2', h3', ← mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_schwingerTransfer e t ht u).coeFn_toLp,
      (memLp_schwingerTransfer e t ht v).coeFn_toLp] with p h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    have h1' : ((schwingerTransferOp e t ht u : Lp ℝ 2 volume) : ℝ → ℝ) p =
        Real.exp (-t * schwingerDispersion e p) * u p := h1
    have h2' : ((schwingerTransferOp e t ht v : Lp ℝ 2 volume) : ℝ → ℝ) p =
        Real.exp (-t * schwingerDispersion e p) * v p := h2
    rw [h1', h2']; ring
  · exact (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _) (norm_nonneg u))
  · let δ : ℝ := Real.sqrt ((schwingerMass e + ε) ^ 2 - schwingerMass e ^ 2)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith [schwingerMass_pos he])
    let ind : ℝ → ℝ := Set.indicator (Set.Icc (-δ) δ) (fun _ => 1)
    have hind_mem : MemLp ind 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 measurableSet_Icc (1 : ℝ)
        (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
    let u : Lp ℝ 2 (volume : Measure ℝ) := hind_mem.toLp ind
    have hu_sq : ‖u‖ ^ 2 = 2 * δ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun p => inner ℝ (u p) (u p)) =ᵐ[volume] ind := by
        filter_upwards [hind_mem.coeFn_toLp] with p hp
        rw [hp, RCLike.inner_apply, conj_trivial]
        unfold ind; by_cases h : p ∈ Set.Icc (-δ) δ <;> simp [h]
      rw [integral_congr_ae hae]
      simp only [ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ)]
      ring
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hu_sq; linarith
    refine ⟨u, hu_ne, ?_⟩
    have hsq_le : (Real.exp (-(schwingerMass e + ε) * t) * ‖u‖) ^ 2 ≤
        ‖schwingerTransferOp e t ht.le u‖ ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def,
        L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae
        (((Lp.memLp u).integrable_mul (Lp.memLp u)).const_mul _)
        ((Lp.memLp _).integrable_mul (Lp.memLp _)) ?_
      filter_upwards [(memLp_schwingerTransfer e t ht.le u).coeFn_toLp, hind_mem.coeFn_toLp] with p hT hu
      simp only [RCLike.inner_apply, conj_trivial]
      have hT' : ((schwingerTransferOp e t ht.le u : Lp ℝ 2 volume) : ℝ → ℝ) p =
          Real.exp (-t * schwingerDispersion e p) * u p := hT
      rw [hT', hu]
      by_cases hp : p ∈ Set.Icc (-δ) δ
      · simp only [ind, Set.indicator_of_mem hp, mul_one]
        have hp2 : p ^ 2 ≤ δ ^ 2 := by
          have habs : |p| ≤ δ := abs_le.mpr hp
          nlinarith [sq_abs p, abs_nonneg p]
        have hdisp : schwingerDispersion e p ≤ schwingerMass e + ε := by
          unfold schwingerDispersion
          rw [Real.sqrt_le_left (by linarith [schwingerMass_pos he])]
          have hδ2 : δ ^ 2 = (schwingerMass e + ε) ^ 2 - schwingerMass e ^ 2 :=
            Real.sq_sqrt (by nlinarith [schwingerMass_pos he])
          linarith
        have hexp : Real.exp (-(schwingerMass e + ε) * t) ≤ Real.exp (-t * schwingerDispersion e p) :=
          Real.exp_le_exp.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(schwingerMass e + ε) * t), Real.exp_pos (-t * schwingerDispersion e p)]
      · simp [ind, Set.indicator_of_notMem hp]
    nlinarith [norm_nonneg (schwingerTransferOp e t ht.le u),
      mul_nonneg (Real.exp_pos (-(schwingerMass e + ε) * t)).le (norm_nonneg u)]

/-! ### 3. Continuum Positive-Time Smeared Sine-Gordon OS Reflection Positivity -/

/-- **Osterwalder–Schrader Reflection Positivity for Continuum Positive-Time Smeared Sine-Gordon
Interactions:** for any finite collection of positive-time test functions `f : Fin r → PosTimeTest`,
real weights `w : Fin r → ℝ`, coupling `β`, and angle `θ`, the time-reflection symmetric interaction
`W(ω) = W_+(ω) + W_+(Θ ω)` with `W_+(ω) = ∑_j w_j cos(β φ(f_j) + θ)` satisfies exact OS reflection
positivity `0 ≤ ∫ F(Θ ω) F(ω) exp(W(ω)) dμ_{GFF}(m)` for every `F ∈ InPosTimeL2Closure`. -/
theorem sineGordon_smeared_os_reflection_positivity (m : ℝ) (hm : 0 < m)
    {r : ℕ} (f : Fin r → PosTimeTest) (w : Fin r → ℝ) (β θ : ℝ)
    {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm F) :
    let W_pos : GFFSample → ℝ := fun ω => ∑ j : Fin r, w j * Real.cos (β * phiSmearedPos m hm (f j) ω + θ)
    0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω * Real.exp (W_pos ω + W_pos (gffTimeReflect ω))
      ∂gffMeasure m hm := by
  intro W_pos
  have hcos_mem : ∀ j : Fin r, InPosTimeL2Closure m hm
      (fun ω => Real.cos (β * phiSmearedPos m hm (f j) ω + θ)) := fun j => by
    have hphi : InPosTimeL2Closure m hm (phiSmearedPos m hm (f j)) := by
      simpa only [pow_one] using inPosTimeL2Closure_phiSmearedPos_pow m hm (f j) 1
    exact inPosTimeL2Closure_comp_lipschitz_bdd m hm hphi (ψ := fun x => Real.cos (β * x + θ))
      (L := |β|) (M := 1) (abs_nonneg β)
      (fun x y => by
        have hlip : |Real.cos (β * x + θ) - Real.cos (β * y + θ)| ≤ |(β * x + θ) - (β * y + θ)| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (β * x + θ) (β * y + θ)
        simpa [show (β * x + θ) - (β * y + θ) = β * (x - y) by ring, abs_mul] using hlip)
      (fun _ => Real.abs_cos_le_one _)
  have hW_mem : InPosTimeL2Closure m hm W_pos := by
    have hfin : ∀ s : Finset (Fin r), InPosTimeL2Closure m hm
        (fun ω => ∑ j ∈ s, w j * Real.cos (β * phiSmearedPos m hm (f j) ω + θ)) := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simpa using inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 0)
      | @insert a s ha ih =>
        have hrew : (fun ω => ∑ j ∈ insert a s, w j * Real.cos (β * phiSmearedPos m hm (f j) ω + θ)) =
            fun ω => w a * Real.cos (β * phiSmearedPos m hm (f a) ω + θ) +
              ∑ j ∈ s, w j * Real.cos (β * phiSmearedPos m hm (f j) ω + θ) :=
          funext fun ω => Finset.sum_insert ha
        rw [hrew]; exact inPosTimeL2Closure_add m hm (inPosTimeL2Closure_smul m hm (w a) (hcos_mem a)) ih
    exact hfin Finset.univ
  let M : ℝ := ∑ j : Fin r, |w j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW_bd : ∀ ω, |W_pos ω| ≤ M := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  let clamp : ℝ → ℝ := fun x => min M (max (-M) x)
  have hclamp_le : ∀ x, clamp x ≤ M := fun x => min_le_left _ _
  have hclamp_mono : ∀ a b, a ≤ b → clamp b - clamp a ≤ b - a := fun a b hab => by
    dsimp only [clamp]
    rcases min_choice M (max (-M) b) with hb | hb <;> rw [hb]
    · rcases min_choice M (max (-M) a) with ha | ha <;> rw [ha]
      · linarith
      · have hMb : M ≤ max (-M) b := min_eq_left_iff.mp hb
        rcases max_choice (-M) b with h | h
        · linarith [le_max_left (-M) a]
        · linarith [le_max_right (-M) a]
    · rcases min_choice M (max (-M) a) with ha | ha <;> rw [ha]
      · have : max (-M) b ≤ M := min_eq_right_iff.mp hb
        linarith
      · rcases max_choice (-M) b with h1 | h1 <;> rw [h1]
        · linarith [le_max_left (-M) a]
        · linarith [le_max_right (-M) a]
  have hclamp_lip : ∀ x y, |clamp x - clamp y| ≤ |x - y| := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_sub_comm x,
        abs_of_nonneg (sub_nonneg.mpr (min_le_min_left M (max_le_max_left (-M) hxy))),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hclamp_mono x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left M (max_le_max_left (-M) hyx))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hclamp_mono y x hyx
  have hexp_lip : ∀ u v, u ≤ M → v ≤ M → |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
    intro u v hu hv
    have haux : ∀ a b, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := fun a b hab hb => by
      have hsub := Real.add_one_le_exp (a - b)
      have h1 : Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos b).le
      have h2 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab))
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact haux u v huv hv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact haux v u hvu hu
  have hexp_mem : InPosTimeL2Closure m hm (fun ω => Real.exp (W_pos ω)) := by
    have hEq : (fun ω => Real.exp (W_pos ω)) = fun ω => Real.exp (clamp (W_pos ω)) := funext fun ω => by
      have hbd := abs_le.mp (hW_bd ω)
      dsimp only [clamp]; rw [max_eq_right hbd.1, min_eq_right hbd.2]
    rw [hEq]
    exact inPosTimeL2Closure_comp_lipschitz_bdd m hm hW_mem (ψ := fun x => Real.exp (clamp x))
      (L := Real.exp M) (M := Real.exp M) (Real.exp_pos M).le
      (fun x y => (hexp_lip (clamp x) (clamp y) (hclamp_le x) (hclamp_le y)).trans
        (mul_le_mul_of_nonneg_left (hclamp_lip x y) (Real.exp_pos M).le))
      (fun x => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hclamp_le x))
  have hG : InPosTimeL2Closure m hm (fun ω => F ω * Real.exp (W_pos ω)) :=
    inPosTimeL2Closure_mul_bdd m hm hF hexp_mem (B₂ := Real.exp M) fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (abs_le.mp (hW_bd ω)).2
  have hpos := free_gff_os_reflection_positivity m hm hG
  refine hpos.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  dsimp only; rw [Real.exp_add]; ring

/-- Concrete non-vacuity sanity check at `e = 1, t = 1`: verifies unit vacuum norm,
strict mass gap `m_γ > 0`, and existence of a nonzero state within `ε = 1/10` of the gap. -/
theorem schwinger_os_hilbert_nonvacuity_check :
    ‖schwingerOSVacuum 1 one_ne_zero‖ = 1 ∧
    0 < schwingerMass 1 ∧
    ∃ u : Lp ℝ 2 (volume : Measure ℝ), u ≠ 0 ∧
      Real.exp (-(schwingerMass 1 + 1 / 10) * 1) * ‖u‖ ≤ ‖schwingerTransferOp 1 1 zero_le_one u‖ :=
  ⟨(schwingerOSVacuum_norm 1 one_ne_zero).1, schwingerMass_pos one_ne_zero,
    (schwingerTransferOp_mass_gap one_ne_zero).2.2.2 1 (1 / 10) zero_lt_one (by norm_num)⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D
