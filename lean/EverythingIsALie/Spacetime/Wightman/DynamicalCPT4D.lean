/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.ReehSchlieder4D
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Jost's Dynamical CPT Theorem in 4D and Constructive Antiunitary CPT Operator `Θ`

1. **Difference Variables & Weak Local Commutativity (WLC):** Reversal identities (`diffConfig_rev`,
   `diffConfig_neg_rev`) and WLC predicates at Jost points (`IsJostPoint m ξ`).
2. **Complex `PT = -I₄` Continuation & Jost's Bidirectional CPT Equivalence:** Complex `(0, 3)` boost
   continuation times real `(1, 2)` `π`-rotation reaches `PT = -I₄` inside `ExtendedTube m`, yielding
   `jost_cpt_wightman_equiv` (scalars) and `jost_cpt_spinor_equiv` (general `(j₁, j₂)` spinors).
3. **Constructive Antiunitary CPT Operator `Θ : H ≃ₗᵢ⋆[ℂ] H` (`cptAntiunitaryOp`):** Conjugate-linear
   isometric involution on any cyclic Wightman representation with CPT-symmetric `n`-point inner
   products, proving `Θ Ω = Ω`, `Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, and the field CPT transformation.
4. **Spinor CPT Parity Checks, Concrete Witness & Master Theorem:** Scalar (`+1`), Dirac (`γ₅`),
   general `(j₁, j₂)` (`(-1)^{2 j₁}`), `constantScalarWightmanField_cpt_witness`, and
   `reeh_schlieder_and_cpt_4d_master`.
-/

namespace EverythingIsALie.Spacetime.Wightman
open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace
noncomputable section

/-! ### Section 1: Difference Variables, Reversal, and Weak Local Commutativity at Jost Points -/

def revConfig {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : Fin m → (Fin 4 → ℂ) := fun k => z (Fin.rev k)
def revRealConfig {m : ℕ} (ξ : Fin m → Momentum) : Fin m → Momentum := fun k => ξ (Fin.rev k)
def diffConfig {n : ℕ} (x : Fin (n + 1) → Momentum) : Fin n → Momentum := fun k => x k.castSucc - x k.succ
lemma revConfig_ofRealConfig {m : ℕ} (ξ : Fin m → Momentum) : revConfig (ofRealConfig ξ) = ofRealConfig (revRealConfig ξ) := rfl
lemma ofRealConfig_neg {m : ℕ} (ξ : Fin m → Momentum) : ofRealConfig (-ξ) = -ofRealConfig ξ := by ext k μ; simp [ofRealConfig, ofRealVec]
lemma diffConfig_rev {n : ℕ} (x : Fin (n + 1) → Momentum) :
    diffConfig (fun k => x (Fin.rev k)) = -revRealConfig (diffConfig x) := by
  funext k
  have h1 : (Fin.rev k.castSucc : Fin (n + 1)) = (Fin.rev k).succ := by ext; simp [Fin.rev]; omega
  have h2 : (Fin.rev k.succ : Fin (n + 1)) = (Fin.rev k).castSucc := by ext; simp [Fin.rev]
  change x (Fin.rev k.castSucc) - x (Fin.rev k.succ) = -(x (Fin.rev k).castSucc - x (Fin.rev k).succ); rw [h1, h2]; abel
lemma diffConfig_neg_rev {n : ℕ} (x : Fin (n + 1) → Momentum) :
    diffConfig (fun k => -x (Fin.rev k)) = revRealConfig (diffConfig x) := by
  have h1 : diffConfig (fun k => -x (Fin.rev k)) = -diffConfig (fun k => x (Fin.rev k)) := by
    funext k; change -x (Fin.rev k.castSucc) - -x (Fin.rev k.succ) = -(x (Fin.rev k.castSucc) - x (Fin.rev k.succ)); abel
  rw [h1, diffConfig_rev, neg_neg]

lemma diffConfig_surjective (n : ℕ) : Function.Surjective (diffConfig (n := n)) := by
  intro ξ; refine ⟨fun k => ∑ j : Fin n, if k.1 ≤ j.1 then ξ j else 0, ?_⟩
  funext k; change (∑ j : Fin n, if k.1 ≤ j.1 then ξ j else 0) - (∑ j : Fin n, if k.1 + 1 ≤ j.1 then ξ j else 0) = ξ k
  rw [← Finset.sum_sub_distrib]
  have honly (j : Fin n) : (if k.1 ≤ j.1 then ξ j else 0) - (if k.1 + 1 ≤ j.1 then ξ j else 0) = if j = k then ξ j else 0 := by
    by_cases hj : j = k
    · subst hj; simp [show ¬ j.1 + 1 ≤ j.1 by omega]
    · by_cases hle : k.1 ≤ j.1 <;> simp [hj, hle, show k.1 ≤ j.1 → k.1 + 1 ≤ j.1 by intro; omega,
        show ¬ k.1 ≤ j.1 → ¬ k.1 + 1 ≤ j.1 by intro; omega]
  simp_rw [honly]; simp

lemma revConfig_mem_extendedTube {m : ℕ} {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    revConfig z ∈ Spacetime.WightmanTube.ExtendedTube m := by rcases hz with ⟨A, B, hAB⟩; exact ⟨A, B, fun k => hAB (Fin.rev k)⟩
lemma revRealConfig_mem_extendedTube {m : ℕ} {ξ : Fin m → Momentum} (hξ : IsJostPoint m ξ) :
    ofRealConfig (revRealConfig ξ) ∈ Spacetime.WightmanTube.ExtendedTube m := by
  rw [← revConfig_ofRealConfig]; exact revConfig_mem_extendedTube ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ)
lemma differentiable_revConfig (m : ℕ) : Differentiable ℂ (revConfig (m := m)) :=
  differentiable_pi.mpr fun k => differentiable_apply (Fin.rev k)

/-- Weak Local Commutativity (WLC) at Jost points for a scalar `n`-point Wightman function (`m = n - 1`). -/
def SatisfiesWLC (m : ℕ) (W : (Fin m → (Fin 4 → ℂ)) → ℂ) (η : ℂ) : Prop :=
  ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W (ofRealConfig ξ) = η * W (ofRealConfig (-revRealConfig ξ))

/-- Multi-index holomorphic spinor action `∑ β, (∏ k, ρ.holoRep g (α k) (β k)) * W β z`. -/
def spinorProdAction {d m : ℕ} (ρ : SpinorRep d) (g : SL2C × SL2C)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ) (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep g (α k) (β k)) * W β z

/-- Weak Local Commutativity (WLC) at Jost points for a general `(j₁, j₂)` spinor `n`-point function. -/
def SatisfiesSpinorWLC {d m : ℕ} (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ) (η : ℂ) : Prop :=
  ∀ (α : Fin (m + 1) → Fin d) (ξ : Fin m → Momentum), IsJostPoint m ξ →
    W α (ofRealConfig ξ) = η * W (fun k => α (Fin.rev k)) (ofRealConfig (-revRealConfig ξ))

/-! ### Section 2: Complex `PT = -I₄` Continuation and Jost's Bidirectional CPT Equivalence -/

def boost03C (w : ℂ) : ComplexLorentzGroup := sl2cPairToComplexLorentz (sl2cDiagExp (w / 2), sl2cDiagExp (w / 2))
def rot12Pi : SL2C := sl2cDiagExp (I * (Real.pi : ℂ) / 2)

lemma boost03C_real (t : ℝ) : boost03C (t : ℂ) = ofRealLorentz (sl2cToLorentz (sl2cDiagExp ((t : ℂ) / 2))) := by
  have hconj : sl2cConj (sl2cDiagExp ((t : ℂ) / 2)) = sl2cDiagExp ((t : ℂ) / 2) := by
    apply Subtype.ext; change (sl2cDiagExp ((t : ℂ) / 2)).1.map (starRingEnd ℂ) = (sl2cDiagExp ((t : ℂ) / 2)).1
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagExp, ← Complex.exp_conj, map_ofNat]
  simpa only [boost03C, hconj] using sl2cPairToComplexLorentz_real (sl2cDiagExp ((t : ℂ) / 2))

lemma ptComplex_eq_rot12_mul_boost03C :
    ofRealLorentz (sl2cToLorentz rot12Pi) * boost03C (I * (Real.pi : ℂ)) = ptComplex := by
  rw [← sl2cPairToComplexLorentz_real rot12Pi, boost03C, ← map_mul, Prod.mk_mul_mk]
  have h1 : rot12Pi * sl2cDiagExp (I * (Real.pi : ℂ) / 2) = -1 := by
    rw [rot12Pi, ← sl2cDiagExp_add, add_halves]; exact sl2cDiagExp_I_pi
  have h2 : sl2cConj rot12Pi * sl2cDiagExp (I * (Real.pi : ℂ) / 2) = 1 := by
    have hc : sl2cConj rot12Pi = sl2cDiagExp (-(I * (Real.pi : ℂ) / 2)) := by
      apply Subtype.ext; change (rot12Pi).1.map (starRingEnd ℂ) = (sl2cDiagExp (-(I * (Real.pi : ℂ) / 2))).1
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot12Pi, sl2cDiagExp, ← Complex.exp_conj, map_ofNat, neg_div]
    rw [hc, ← sl2cDiagExp_add, neg_add_cancel, sl2cDiagExp_zero]
  rw [h1, h2]; exact sl2cPairToComplexLorentz_neg_one_one

private lemma differentiable_boost03C_act {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    Differentiable ℂ fun w : ℂ => complexLorentzActConfig (boost03C w) z := by
  refine differentiable_pi.mpr fun k => differentiable_pi.mpr fun μ => ?_
  change Differentiable ℂ fun w : ℂ => (Spacetime.WightmanTube.complexLorentzMat (sl2cDiagExp (w / 2)) (sl2cDiagExp (w / 2)) *ᵥ z k) μ
  simp only [Matrix.mulVec, dotProduct, Spacetime.WightmanTube.complexLorentzMat]
  refine Differentiable.fun_sum fun ν _ => Differentiable.mul ?_ (differentiable_const _)
  have hentry (i j : Fin 2) : Differentiable ℂ fun w : ℂ =>
      ((sl2cDiagExp (w / 2)).1 * pauliSigma ν * (sl2cDiagExp (w / 2)).1ᵀ) i j := by
    simp_rw [show ∀ w : ℂ, ((sl2cDiagExp (w / 2)).1 * pauliSigma ν * (sl2cDiagExp (w / 2)).1ᵀ) i j =
        ∑ r : Fin 2, (∑ s : Fin 2, (sl2cDiagExp (w / 2)).1 i s * pauliSigma ν s r) * (sl2cDiagExp (w / 2)).1 j r from
      fun _ => by simp [Matrix.mul_apply]]
    refine Differentiable.fun_sum fun r _ => Differentiable.mul (Differentiable.fun_sum fun s _ =>
      Differentiable.mul (by fin_cases i <;> fin_cases s <;> simp [sl2cDiagExp]) (differentiable_const _))
      (by fin_cases j <;> fin_cases r <;> simp [sl2cDiagExp])
  unfold uncomplexMat; fin_cases μ
  · exact ((hentry 0 0).add (hentry 1 1)).div_const 2
  · exact ((hentry 0 1).add (hentry 1 0)).div_const 2
  · exact ((differentiable_const I).mul ((hentry 0 1).sub (hentry 1 0))).div_const 2
  · exact ((hentry 0 0).sub (hentry 1 1)).div_const 2

/-- **Complex `PT` Invariance from Real `SO⁺(1, 3)` Invariance (Bargmann–Hall–Wightman):**
Any holomorphic function `W` on `ExtendedTube m` invariant under real `SO⁺(1, 3)` satisfies `W (-z) = W z`. -/
theorem scalar_pt_invariance_of_real_lorentz {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ExtendedTube m))
    (hlorentz : ∀ (A : SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W (-z) = W z := by
  intro z hz
  let g : ℂ → ℂ := fun w => W (complexLorentzActConfig (boost03C w) z) - W z
  have hg_diff : DifferentiableOn ℂ g Set.univ :=
    (hholo.comp (differentiable_boost03C_act z).differentiableOn fun _ _ => extendedTube_sl2cPair_invariant _ _ hz).sub (differentiableOn_const _)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]; intro s hs; rcases mem_nhdsWithin.mp hs with ⟨t, ht_open, h0_mem, hsub⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp ht_open 0 h0_mem
    refine ⟨((r / 2 : ℝ) : ℂ), hsub ⟨hball (by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
      exact half_lt_self hr_pos), Complex.ofReal_ne_zero.mpr (half_pos hr_pos).ne'⟩,
      by simp only [g, boost03C_real (r / 2), hlorentz _ z hz, sub_self]⟩
  have hboost : W (complexLorentzActConfig (boost03C (I * (Real.pi : ℂ))) z) = W z :=
    sub_eq_zero.mp ((hg_diff.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial hfreq trivial)
  calc W (-z) = W (complexLorentzActConfig ptComplex z) := by rw [complexLorentzActConfig_ptComplex]
    _ = W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz rot12Pi)) (complexLorentzActConfig (boost03C (I * (Real.pi : ℂ))) z)) := by
          rw [← complexLorentzActConfig_mul, ptComplex_eq_rot12_mul_boost03C]
    _ = W (complexLorentzActConfig (boost03C (I * (Real.pi : ℂ))) z) := hlorentz rot12Pi _ (extendedTube_sl2cPair_invariant _ _ hz)
    _ = W z := hboost

private lemma boundary_eq_of_jost_zero {m : ℕ} {D : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : DifferentiableOn ℂ D (Spacetime.WightmanTube.ExtendedTube m)) (hcont : ContinuousOn D (ClosedForwardTube m))
    (hjost : ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → D (ofRealConfig ξ) = 0) (ξ : Fin m → Momentum) : D (ofRealConfig ξ) = 0 := by
  have htube := fun z hz => extendedTube_identity_of_jost_zero hholo hjost z (Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz)
  let e₀ : Fin m → (Fin 4 → ℝ) := fun _ => ![1, 0, 0, 0]
  let γ : ℝ → (Fin m → (Fin 4 → ℂ)) := fun t => ofRealConfig ξ + ((t : ℂ) * I) • ofRealConfig e₀
  have hγ_mem (t : ℝ) (ht : 0 < t) : γ t ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
    rw [show imVec (γ t k) = t • e₀ k by ext μ; simp [γ, imVec, ofRealConfig, ofRealVec]]
    exact forwardCone_smul ht ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[ClosedForwardTube m] (ofRealConfig ξ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [γ] using ((show Continuous γ by fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => forwardTube_subset_closedForwardTube m (hγ_mem t ht)⟩
  exact tendsto_nhds_unique ((hcont (ofRealConfig ξ) (ofRealConfig_mem_closedForwardTube ξ)).tendsto.comp hγ_tend)
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => (htube (γ t) (hγ_mem t ht)).symm))

/-- **Jost's Dynamical CPT Theorem in 4D (Scalar Bidirectional Equivalence):**
Weak Local Commutativity at Jost points `↔` global CPT symmetry `W(x₁,…,xₙ) = η W(-xₙ,…,-x₁)`. -/
theorem jost_cpt_wightman_equiv {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ExtendedTube m)) (hcont : ContinuousOn W (ClosedForwardTube m))
    (hlorentz : ∀ (A : SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z) :
    SatisfiesWLC m W η ↔
      ∀ x : Fin (m + 1) → Momentum, W (ofRealConfig (diffConfig x)) = η * W (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) := by
  have hpt := scalar_pt_invariance_of_real_lorentz hholo hlorentz
  constructor
  · intro hwlc x
    have hD := boundary_eq_of_jost_zero (D := fun z => W z - η * W (revConfig z))
      (hholo.sub ((hholo.comp (differentiable_revConfig m).differentiableOn fun _ hz => revConfig_mem_extendedTube hz).const_mul η))
      (hcont.sub ((hcont.comp (differentiable_revConfig m).continuous.continuousOn
        (fun (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ ClosedForwardTube m) k => hz (Fin.rev k))).const_mul η))
      (fun ξ hξ => by have h1 := hwlc ξ hξ; rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)] at h1; exact sub_eq_zero.mpr h1)
      (diffConfig x)
    simpa [diffConfig_neg_rev, revConfig_ofRealConfig] using sub_eq_zero.mp hD
  · intro hcpt ξ hξ
    obtain ⟨x, rfl⟩ := diffConfig_surjective m ξ; have h1 := hcpt x; rw [diffConfig_neg_rev] at h1
    rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)]; exact h1

/-- **Jost's Dynamical CPT Theorem for General `(j₁, j₂)` Spinor Fields:**
Spinor WLC at Jost points `↔` global spinor CPT symmetry with `ρ.holoRep (-1, 1)`. -/
theorem jost_cpt_spinor_equiv {d m : ℕ} {ρ : SpinorRep d}
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ExtendedTube m))
    (hcont : ∀ α, ContinuousOn (W α) (ClosedForwardTube m))
    (hpt : ∀ (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W α (-z) = spinorProdAction ρ (-1, 1) W α z) :
    SatisfiesSpinorWLC W η ↔
      ∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
        W α (ofRealConfig (diffConfig x)) =
          η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k)) (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) := by
  constructor
  · intro hwlc α x
    have hD := boundary_eq_of_jost_zero (D := fun z => W α z - η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k)) (revConfig z))
      ((hholo α).sub ((DifferentiableOn.fun_sum fun β _ =>
        ((hholo β).comp (differentiable_revConfig m).differentiableOn fun _ hz => revConfig_mem_extendedTube hz).const_mul _).const_mul η))
      ((hcont α).sub ((continuousOn_finsetSum _ fun β _ =>
        ((hcont β).comp (differentiable_revConfig m).continuous.continuousOn
          (fun (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ ClosedForwardTube m) k => hz (Fin.rev k))).const_mul _).const_mul η))
      (fun ξ hξ => by have h1 := hwlc α ξ hξ; rw [ofRealConfig_neg, hpt _ _ (revRealConfig_mem_extendedTube hξ)] at h1; exact sub_eq_zero.mpr h1)
      (diffConfig x)
    simpa [diffConfig_neg_rev, revConfig_ofRealConfig] using sub_eq_zero.mp hD
  · intro hcpt α ξ hξ
    obtain ⟨x, rfl⟩ := diffConfig_surjective m ξ; have h1 := hcpt α x; rw [diffConfig_neg_rev] at h1
    rw [ofRealConfig_neg, hpt _ _ (revRealConfig_mem_extendedTube hξ)]; exact h1

/-! ### Section 3: Constructive Antiunitary CPT Operator `Θ : H ≃ₗᵢ⋆[ℂ] H` -/

def cptTestFn (f : TestFn4D) : TestFn4D :=
  conjTestFn (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f)
lemma cptTestFn_apply (f : TestFn4D) (x : Momentum) : cptTestFn f x = star (f (-x)) := rfl
lemma cptTestFn_involutive (f : TestFn4D) : cptTestFn (cptTestFn f) = f := by ext x; simp [cptTestFn_apply]
lemma cptTestFn_poincare (g : PoincareCover) (f : TestFn4D) :
    cptTestFn (poincareTestAct g f) = poincareTestAct ⟨g.rot, -g.trans⟩ (cptTestFn f) := by
  ext x; simp only [cptTestFn_apply, poincareTestAct_apply]
  rw [show sl2Act g.rot⁻¹ (-x - g.trans) = -sl2Act g.rot⁻¹ (x - -g.trans) by
    rw [show -x - g.trans = -(x - -g.trans) by abel, ← neg_one_smul ℝ, sl2Act_smul, neg_one_smul]]

abbrev BorchersWord (d : ℕ) := List (Bool × Fin d × TestFn4D)

section AntiunitaryCPT
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fieldOrAdj (F : WightmanField4D ρ H) : Bool → Fin d → TestFn4D → (F.domain →ₗ[ℂ] F.domain)
  | false => F.field | true => F.fieldAdj
private def cptPhase (η : ℂ) : Bool → ℂ | false => η | true => star η
private def repMat (ρ : SpinorRep d) (A : SL2C) : Bool → Matrix (Fin d) (Fin d) ℂ
  | false => ρ.toRealRep A | true => (ρ.toRealRep A).map star

def evalWord (F : WightmanField4D ρ H) : BorchersWord d → F.domain
  | [] => ⟨F.Ω, F.Ω_mem_domain⟩ | (b, α, f) :: w => fieldOrAdj F b α f (evalWord F w)
def cptWordEval (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) : BorchersWord d → F.domain
  | [] => ⟨F.Ω, F.Ω_mem_domain⟩ | (b, α, f) :: w => cptPhase η b • ∑ β : Fin d, M α β • fieldOrAdj F (!b) β (cptTestFn f) (cptWordEval F η M w)
def borchersSubmodule (F : WightmanField4D ρ H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun w : BorchersWord d => (evalWord F w : H))
lemma borchersSubmodule_le_domain (F : WightmanField4D ρ H) : borchersSubmodule F ≤ F.domain :=
  Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact (evalWord F w).2)

/-- Poincaré covariance of `F.fieldAdj`, derived from `F.field_adj_inner` and `F.poincare_covariant`. -/
theorem fieldAdj_poincare_covariant (F : WightmanField4D ρ H) (g : PoincareCover) (α : Fin d) (f : TestFn4D) (ψ : F.domain) :
    F.U g (F.fieldAdj α f ψ : H) =
      ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) •
        (F.fieldAdj β (poincareTestAct g f) ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩ : H) := by
  have hcc (h : TestFn4D) : conjTestFn (conjTestFn h) = h := by ext x; simp [conjTestFn_apply]
  have hpc : poincareTestAct g (conjTestFn f) = conjTestFn (poincareTestAct g f) := by ext x; simp [poincareTestAct_apply, conjTestFn_apply]
  have horth : ∀ χ ∈ F.domain, ⟪F.U g (F.fieldAdj α f ψ : H) - ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) •
      (F.fieldAdj β (poincareTestAct g f) ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩ : H), χ⟫_ℂ = 0 := by
    intro χ hχ; rw [inner_sub_left, sub_eq_zero, ← inner_conj_symm, ← inner_conj_symm (x := ∑ β, _)]; congr 1
    have hinv : (⟨F.U g (F.U g⁻¹ χ), F.domain_poincare_inv g (F.domain_poincare_inv g⁻¹ hχ)⟩ : F.domain) = ⟨χ, hχ⟩ :=
      Subtype.ext (by change F.U g (F.U g⁻¹ χ) = χ; rw [unitary_mul_apply, mul_inv_cancel, map_one]; rfl)
    calc ⟪χ, F.U g (F.fieldAdj α f ψ : H)⟫_ℂ = ⟪F.U g⁻¹ χ, (F.fieldAdj α f ψ : H)⟫_ℂ := unitary_inner_inv_left F.U g χ _
      _ = ⟪(F.field α (conjTestFn f) ⟨F.U g⁻¹ χ, F.domain_poincare_inv g⁻¹ hχ⟩ : H), (ψ : H)⟫_ℂ := by
            have := F.field_adj_inner α (conjTestFn f) ⟨F.U g⁻¹ χ, F.domain_poincare_inv g⁻¹ hχ⟩ ψ; rw [hcc] at this; exact this.symm
      _ = ⟪F.U g (F.field α (conjTestFn f) ⟨F.U g⁻¹ χ, F.domain_poincare_inv g⁻¹ hχ⟩ : H), F.U g (ψ : H)⟫_ℂ := ((F.U g).inner_map_map _ _).symm
      _ = ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) * ⟪(F.field β (conjTestFn (poincareTestAct g f)) ⟨χ, hχ⟩ : H), F.U g (ψ : H)⟫_ℂ := by
            rw [F.poincare_covariant, sum_inner]; refine Finset.sum_congr rfl fun β _ => by rw [inner_smul_left, hpc, hinv]; rfl
      _ = ⟪χ, ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) •
            (F.fieldAdj β (poincareTestAct g f) ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩ : H)⟫_ℂ := by
            rw [inner_sum]; refine Finset.sum_congr rfl fun β _ => by
              rw [inner_smul_right]; congr 1
              have hadj := F.field_adj_inner β (conjTestFn (poincareTestAct g f)) ⟨χ, hχ⟩ ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩
              rw [hcc] at hadj; exact hadj
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset
    (closure_mono horth (F.domain_dense.closure_eq.symm ▸ Set.mem_univ _))))

private lemma fieldOrAdj_poincare_covariant (F : WightmanField4D ρ H) (g : PoincareCover) (b : Bool) (α : Fin d) (f : TestFn4D) (ψ : F.domain) :
    F.U g (fieldOrAdj F b α f ψ : H) =
      ∑ β : Fin d, repMat ρ g.rot⁻¹ b α β • (fieldOrAdj F b β (poincareTestAct g f) ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩ : H) :=
  match b with | false => F.poincare_covariant g α f ψ | true => fieldAdj_poincare_covariant F g α f ψ

private def cptLinComb (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) (c : BorchersWord d →₀ ℂ) : H :=
  c.sum fun w a => star a • (cptWordEval F η M w : H)

private lemma norm_cptLinComb_eq (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ)
    (c : BorchersWord d →₀ ℂ) : ‖cptLinComb F η M c‖ = ‖c.sum fun w a => a • (evalWord F w : H)‖ := by
  have hsq : ((‖cptLinComb F η M c‖ ^ 2 : ℝ) : ℂ) = ((‖c.sum fun w a => a • (evalWord F w : H)‖ ^ 2 : ℝ) : ℂ) := by
    have hns (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hns, hns]; simp only [cptLinComb, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.star_def, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_; rw [hinner w₂ w₁]; ring
  have hreal : ‖cptLinComb F η M c‖ ^ 2 = ‖c.sum fun w a => a • (evalWord F w : H)‖ ^ 2 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (cptLinComb F η M c), norm_nonneg (c.sum fun w a => a • (evalWord F w : H))]

private lemma cptLinComb_wd (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ)
    {c₁ c₂ : BorchersWord d →₀ ℂ} (heq : (c₁.sum fun w a => a • (evalWord F w : H)) = (c₂.sum fun w a => a • (evalWord F w : H))) :
    cptLinComb F η M c₁ = cptLinComb F η M c₂ := by
  have hsub : cptLinComb F η M (c₁ - c₂) = cptLinComb F η M c₁ - cptLinComb F η M c₂ := Finsupp.sum_sub_index (fun _ _ _ => by rw [star_sub, sub_smul])
  have heval : ((c₁ - c₂).sum fun w a => a • (evalWord F w : H)) = 0 := by rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), heq, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hsub, norm_cptLinComb_eq F η M hinner, heval, norm_zero]))

private def cptDenseCLM (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ) :
    borchersSubmodule F →SL[starRingEnd ℂ] H := by
  have hex (u : borchersSubmodule F) := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun w : BorchersWord d => (evalWord F w : H))).mp u.2
  refine LinearMap.mkContinuous
    { toFun := fun u => cptLinComb F η M (hex u).choose
      map_add' := fun u v => by
        refine (cptLinComb_wd F η M hinner (c₂ := (hex u).choose + (hex v).choose) ?_).trans
          (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [star_add, add_smul]))
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), (hex u).choose_spec, (hex v).choose_spec]; exact (hex (u + v)).choose_spec
      map_smul' := fun a u => by
        refine (cptLinComb_wd F η M hinner (c₂ := a • (hex u).choose) ?_).trans (by
          unfold cptLinComb; rw [Finsupp.sum_smul_index' (fun _ => by simp)]
          simp only [smul_eq_mul, star_mul', mul_smul, ← Finsupp.smul_sum]; rfl)
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]; change _ = (hex u).choose.sum fun w b => (a * b) • (evalWord F w : H)
        simp only [mul_smul, ← Finsupp.smul_sum, (hex u).choose_spec]; exact (hex (a • u)).choose_spec }
    1 (fun u => by rw [one_mul]; change ‖cptLinComb F η M (hex u).choose‖ ≤ ‖u.1‖; rw [norm_cptLinComb_eq F η M hinner, (hex u).choose_spec])

private def cptCLM (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ) :
    H →SL[starRingEnd ℂ] H := (cptDenseCLM F η M hinner).extend (borchersSubmodule F).subtypeL

private lemma cptCLM_evalWord (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ)
    (w : BorchersWord d) : cptCLM F η M hinner (evalWord F w : H) = (cptWordEval F η M w : H) := by
  have hde : DenseRange (borchersSubmodule F).subtypeL := by simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hcyc
  refine (ContinuousLinearMap.extend_eq (cptDenseCLM F η M hinner) hde isometry_subtype_coe.isUniformInducing
    ⟨(evalWord F w : H), Submodule.subset_span ⟨w, rfl⟩⟩).trans ?_
  dsimp only [cptDenseCLM, LinearMap.mkContinuous_apply]
  refine (cptLinComb_wd F η M hinner (c₂ := Finsupp.single w (1 : ℂ)) ?_).trans (by simp [cptLinComb])
  simpa using ((Finsupp.mem_span_range_iff_exists_finsupp (v := fun u : BorchersWord d => (evalWord F u : H))).mp
    (Submodule.subset_span ⟨w, rfl⟩ : (evalWord F w : H) ∈ borchersSubmodule F)).choose_spec

private lemma fieldOrAdj_mem_borchers (F : WightmanField4D ρ H) (b : Bool) (α : Fin d) (f : TestFn4D)
    (u : F.domain) (hu : (u : H) ∈ borchersSubmodule F) : (fieldOrAdj F b α f u : H) ∈ borchersSubmodule F := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun x : BorchersWord d => (evalWord F x : H))).mp hu
  have hu_dom : u = c.sum fun x a => a • evalWord F x := Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  rw [hu_dom, map_finsuppSum, Finsupp.sum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun x _ => by rw [map_smul, Submodule.coe_smul_of_tower]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, α, f) :: x, rfl⟩)

private lemma cptWordEval_mem_borchers (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    ∀ w : BorchersWord d, (cptWordEval F η M w : H) ∈ borchersSubmodule F
  | [] => Submodule.subset_span ⟨[], rfl⟩
  | (b, α, f) :: w' => by
      simp only [cptWordEval, Submodule.coe_smul_of_tower, Submodule.coe_sum]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (fieldOrAdj_mem_borchers F (!b) β (cptTestFn f) _ (cptWordEval_mem_borchers F η M w')))

private lemma cptCLM_mem_borchers (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ)
    {v : H} (hv : v ∈ borchersSubmodule F) : cptCLM F η M hinner v ∈ borchersSubmodule F := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun x : BorchersWord d => (evalWord F x : H))).mp hv
  rw [← hc, map_finsuppSum]; refine Submodule.sum_mem _ fun x _ => ?_
  dsimp only; rw [map_smulₛₗ, cptCLM_evalWord F η M hcyc hinner x]; exact Submodule.smul_mem _ _ (cptWordEval_mem_borchers F η M x)

private lemma cptCLM_fieldOrAdj_on_borchers (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ)
    (u : F.domain) (hu : (u : H) ∈ borchersSubmodule F) (b : Bool) (α : Fin d) (f : TestFn4D) :
    cptCLM F η M hinner (fieldOrAdj F b α f u : H) =
      cptPhase η b • ∑ β : Fin d, M α β • (fieldOrAdj F (!b) β (cptTestFn f)
        ⟨cptCLM F η M hinner (u : H), borchersSubmodule_le_domain F (cptCLM_mem_borchers F η M hcyc hinner hu)⟩ : H) := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun x : BorchersWord d => (evalWord F x : H))).mp hu
  have hu_dom : u = c.sum fun x a => a • evalWord F x := Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  have hΘu : (⟨cptCLM F η M hinner (u : H), borchersSubmodule_le_domain F (cptCLM_mem_borchers F η M hcyc hinner hu)⟩ : F.domain) =
      c.sum fun x a => star a • cptWordEval F η M x := Subtype.ext (by
    simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← hc, map_finsuppSum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only; rw [map_smulₛₗ, cptCLM_evalWord F η M hcyc hinner x]; rfl)
  rw [hΘu, hu_dom, map_finsuppSum]
  simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smulₛₗ, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw := cptCLM_evalWord F η M hcyc hinner ((b, α, f) :: x)
  simp only [evalWord, cptWordEval, Submodule.coe_smul_of_tower, Submodule.coe_sum] at hw
  rw [hw, Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ => by simp only [smul_smul, Complex.star_def, RingHom.id_apply]; congr 1; ring

/-- **Constructive Antiunitary CPT Operator `Θ : H ≃ₗᵢ⋆[ℂ] H`:**
Conjugate-linear isometric involution on any cyclic Wightman representation with CPT-symmetric
`n`-point inner products (`hinner`) and real involutive CPT matrix `M` (`M^2 = 1`, `M.map star = M`, `η^2 = 1`). -/
def cptAntiunitaryOp (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hη : η ^ 2 = 1) (hM_sq : M * M = 1) (hM_real : M.map star = M) (hcyc : Dense (borchersSubmodule F : Set H))
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ) :
    H ≃ₗᵢ⋆[ℂ] H := by
  have hde : DenseRange (borchersSubmodule F).subtypeL := by simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hcyc
  have hΘ_norm (ψ : H) : ‖cptCLM F η M hinner ψ‖ = ‖ψ‖ :=
    hde.induction_on ψ (isClosed_eq (continuous_norm.comp (cptCLM F η M hinner).continuous) continuous_norm) fun u => by
      change ‖(cptDenseCLM F η M hinner).extend (borchersSubmodule F).subtypeL ((borchersSubmodule F).subtypeL u)‖ = ‖(u : H)‖
      rw [ContinuousLinearMap.extend_eq _ hde isometry_subtype_coe.isUniformInducing u]
      change ‖cptLinComb F η M _‖ = ‖(u : H)‖; rw [norm_cptLinComb_eq F η M hinner]
      exact congr_arg norm ((Finsupp.mem_span_range_iff_exists_finsupp (v := fun w : BorchersWord d => (evalWord F w : H))).mp u.2).choose_spec
  have hphase (b : Bool) : (starRingEnd ℂ) (cptPhase η b) * cptPhase η (!b) = 1 := by
    cases b
    · change star η * star η = 1; rw [← star_mul', ← sq, hη, star_one]
    · change star (star η) * η = 1; rw [star_star, ← sq, hη]
  have hM_entry (i j : Fin d) : (starRingEnd ℂ) (M i j) = M i j := congr_fun (congr_fun hM_real i) j
  have hΘ_inv_word : ∀ w : BorchersWord d, cptCLM F η M hinner (cptWordEval F η M w : H) = (evalWord F w : H) := by
    intro w; induction w with
    | nil => simpa [cptWordEval, evalWord] using cptCLM_evalWord F η M hcyc hinner []
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      have hcw_mem := cptWordEval_mem_borchers F η M w'
      have hdom_eq : (⟨cptCLM F η M hinner (cptWordEval F η M w' : H),
          borchersSubmodule_le_domain F (cptCLM_mem_borchers F η M hcyc hinner hcw_mem)⟩ : F.domain) = evalWord F w' := Subtype.ext ih
      have hstep (β : Fin d) : cptCLM F η M hinner (fieldOrAdj F (!b) β (cptTestFn f) (cptWordEval F η M w') : H) =
          cptPhase η (!b) • ∑ γ : Fin d, M β γ • (fieldOrAdj F b γ f (evalWord F w') : H) := by
        simpa [hdom_eq, cptTestFn_involutive] using cptCLM_fieldOrAdj_on_borchers F η M hcyc hinner (cptWordEval F η M w') hcw_mem (!b) β (cptTestFn f)
      simp only [cptWordEval, evalWord, Submodule.coe_smul_of_tower, Submodule.coe_sum, map_smulₛₗ, map_sum]
      simp_rw [hstep]; simp only [Finset.smul_sum, smul_smul, hM_entry]; rw [Finset.sum_comm]
      calc ∑ γ : Fin d, ∑ β : Fin d, ((starRingEnd ℂ) (cptPhase η b) * (M α β * (cptPhase η (!b) * M β γ))) • (fieldOrAdj F b γ f (evalWord F w') : H)
          = ∑ γ : Fin d, (((starRingEnd ℂ) (cptPhase η b) * cptPhase η (!b)) * (M * M) α γ) • (fieldOrAdj F b γ f (evalWord F w') : H) :=
            Finset.sum_congr rfl fun γ _ => by rw [← Finset.sum_smul, Matrix.mul_apply, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (fieldOrAdj F b α f (evalWord F w') : H) := by simp [hphase b, hM_sq, Matrix.one_apply]
  have hΘ_inv (ψ : H) : cptCLM F η M hinner (cptCLM F η M hinner ψ) = ψ :=
    hde.induction_on ψ (isClosed_eq ((cptCLM F η M hinner).continuous.comp (cptCLM F η M hinner).continuous) continuous_id) fun u => by
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun w : BorchersWord d => (evalWord F w : H))).mp u.2
      change cptCLM F η M hinner (cptCLM F η M hinner u.1) = u.1; rw [← hc, map_finsuppSum, map_finsuppSum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only; rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, cptCLM_evalWord F η M hcyc hinner w, hΘ_inv_word w]
  exact ⟨⟨⟨⟨cptCLM F η M hinner, (cptCLM F η M hinner).map_add⟩, (cptCLM F η M hinner).map_smulₛₗ⟩, cptCLM F η M hinner, hΘ_inv, hΘ_inv⟩, hΘ_norm⟩

omit [CompleteSpace H] in
/-- Every antiunitary `Θ : H ≃ₗᵢ⋆[ℂ] H` reverses inner products: `⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ`. -/
theorem antiunitary_inner (Θ : H ≃ₗᵢ⋆[ℂ] H) (ψ χ : H) : ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ := by
  have hpol (u v : H) : ⟪u, v⟫_ℂ = (1 / 4 : ℂ) *
      (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) - I * (((‖u + I • v‖ ^ 2 : ℝ) : ℂ) - ((‖u - I • v‖ ^ 2 : ℝ) : ℂ))) := by
    have hsq (w : H) : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [hsq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hpol (Θ ψ) (Θ χ), hpol χ ψ]
  have hI : I • Θ χ = Θ ((-I) • χ) := by rw [map_smulₛₗ]; simp
  have h1 : ‖Θ ψ + Θ χ‖ = ‖χ + ψ‖ := by rw [← map_add, Θ.norm_map, add_comm]
  have h2 : ‖Θ ψ - Θ χ‖ = ‖χ - ψ‖ := by rw [← map_sub, Θ.norm_map, norm_sub_rev]
  have h3 : ‖Θ ψ + I • Θ χ‖ = ‖χ + I • ψ‖ := by
    rw [hI, ← map_add, Θ.norm_map, show ‖ψ + (-I) • χ‖ = ‖I • (ψ + (-I) • χ)‖ by rw [norm_smul, Complex.norm_I, one_mul]]
    rw [smul_add, smul_smul]; simp [Complex.I_mul_I, add_comm]
  have h4 : ‖Θ ψ - I • Θ χ‖ = ‖χ - I • ψ‖ := by
    rw [hI, ← map_sub, Θ.norm_map, show ‖ψ - (-I) • χ‖ = ‖(-I) • (ψ - (-I) • χ)‖ by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]]
    rw [smul_sub, smul_smul]; simp [Complex.I_mul_I, sub_eq_add_neg, add_comm]
  rw [h1, h2, h3, h4]

/-- **Main Properties of the Constructive Antiunitary CPT Operator `Θ`:**
Involution, antiunitarity, vacuum invariance, Poincaré-cover intertwining `U(a, A) ↦ U(-a, A)`,
and field CPT transformation `Θ (φ_α(f) ψ) = η ∑ β, M_{αβ} φ_β†(f_CPT) (Θ ψ)`. -/
theorem cptAntiunitaryOp_properties (F : WightmanField4D ρ H) (η : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hη : η ^ 2 = 1) (hM_sq : M * M = 1) (hM_real : M.map star = M) (hM_comm : ∀ A : SL2C, M * ρ.toRealRep A = ρ.toRealRep A * M)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hinner : ∀ w₁ w₂ : BorchersWord d, ⟪(cptWordEval F η M w₁ : H), (cptWordEval F η M w₂ : H)⟫_ℂ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ) :
    let Θ := cptAntiunitaryOp F η M hη hM_sq hM_real hcyc hinner
    (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧ Θ F.Ω = F.Ω ∧
    (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
    (∀ (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
      Θ (F.field α f (evalWord F w) : H) =
        η • ∑ β : Fin d, M α β • (F.fieldAdj β (cptTestFn f) ⟨Θ (evalWord F w : H), by
          change cptCLM F η M hinner (evalWord F w : H) ∈ F.domain
          rw [cptCLM_evalWord F η M hcyc hinner w]; exact (cptWordEval F η M w).2⟩ : H)) := by
  intro Θ
  have hM_comm_b (A : SL2C) (b : Bool) : repMat ρ A b * M = M * repMat ρ A b := by
    cases b; · exact (hM_comm A).symm
    · have h := congr_arg (Matrix.map · star) (hM_comm A)
      have hmap (X Y : Matrix (Fin d) (Fin d) ℂ) : (X * Y).map star = X.map star * Y.map star := by ext i j; simp [Matrix.mul_apply]
      rw [hmap, hmap, hM_real] at h; exact h.symm
  have hstar_rep (A : SL2C) (b : Bool) (i j : Fin d) : (starRingEnd ℂ) (repMat ρ A b i j) = repMat ρ A (!b) i j := by cases b <;> simp [repMat]
  have hde : DenseRange (borchersSubmodule F).subtypeL := by simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hcyc
  have hpoinc_word : ∀ (g : PoincareCover) (w : BorchersWord d), (F.U g (evalWord F w : H) ∈ borchersSubmodule F) ∧
      cptCLM F η M hinner (F.U g (evalWord F w : H)) = F.U ⟨g.rot, -g.trans⟩ (cptCLM F η M hinner (evalWord F w : H)) := by
    intro g w; induction w with
    | nil =>
      have h0 : F.Ω ∈ borchersSubmodule F := Submodule.subset_span ⟨[], rfl⟩
      refine ⟨by change F.U g F.Ω ∈ borchersSubmodule F; rw [F.Ω_inv g]; exact h0, ?_⟩
      change cptCLM F η M hinner (F.U g F.Ω) = F.U ⟨g.rot, -g.trans⟩ (cptCLM F η M hinner F.Ω)
      rw [F.Ω_inv g, show F.Ω = (evalWord F [] : H) from rfl, cptCLM_evalWord F η M hcyc hinner [], cptWordEval, F.Ω_inv]
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      refine ⟨by rw [evalWord, fieldOrAdj_poincare_covariant]; exact Submodule.sum_mem _ fun β _ =>
          Submodule.smul_mem _ _ (fieldOrAdj_mem_borchers F b β _ _ ih.1), ?_⟩
      have hΘw' : (⟨cptCLM F η M hinner (F.U g (evalWord F w' : H)),
          borchersSubmodule_le_domain F (cptCLM_mem_borchers F η M hcyc hinner ih.1)⟩ : F.domain) =
          ⟨F.U ⟨g.rot, -g.trans⟩ (cptWordEval F η M w' : H), F.domain_poincare_inv _ (cptWordEval F η M w').2⟩ :=
        Subtype.ext (by dsimp only; rw [ih.2, cptCLM_evalWord F η M hcyc hinner w'])
      have hstep (β : Fin d) : cptCLM F η M hinner (fieldOrAdj F b β (poincareTestAct g f) ⟨F.U g (evalWord F w' : H), F.domain_poincare_inv g (evalWord F w').2⟩ : H) =
          cptPhase η b • ∑ γ : Fin d, M β γ • (fieldOrAdj F (!b) γ (poincareTestAct ⟨g.rot, -g.trans⟩ (cptTestFn f))
            ⟨F.U ⟨g.rot, -g.trans⟩ (cptWordEval F η M w' : H), F.domain_poincare_inv _ (cptWordEval F η M w').2⟩ : H) := by
        simpa [hΘw', cptTestFn_poincare] using cptCLM_fieldOrAdj_on_borchers F η M hcyc hinner
          ⟨F.U g (evalWord F w' : H), F.domain_poincare_inv g (evalWord F w').2⟩ ih.1 b β (poincareTestAct g f)
      rw [cptCLM_evalWord F η M hcyc hinner ((b, α, f) :: w'), evalWord, cptWordEval, fieldOrAdj_poincare_covariant, map_sum]
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, map_smul, map_sum, map_smulₛₗ]
      simp_rw [hstep, fieldOrAdj_poincare_covariant]; simp only [Finset.smul_sum, smul_smul, hstar_rep]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_; rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
      have hmat := congr_fun (congr_fun (hM_comm_b g.rot⁻¹ (!b)) α) γ; simp only [Matrix.mul_apply] at hmat
      calc ∑ β : Fin d, repMat ρ g.rot⁻¹ (!b) α β * (cptPhase η b * M β γ)
          = cptPhase η b * ∑ β : Fin d, repMat ρ g.rot⁻¹ (!b) α β * M β γ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = cptPhase η b * ∑ β : Fin d, M α β * repMat ρ g.rot⁻¹ (!b) β γ := by rw [hmat]
        _ = ∑ β : Fin d, cptPhase η b * (M α β * repMat ρ g.rot⁻¹ (!b) β γ) := by rw [Finset.mul_sum]
  refine ⟨fun ψ => Θ.left_inv ψ, fun ψ χ => antiunitary_inner Θ ψ χ,
    by change cptCLM F η M hinner F.Ω = F.Ω; simpa [evalWord, cptWordEval] using cptCLM_evalWord F η M hcyc hinner [], fun g ψ => ?_, fun α f w => ?_⟩
  · refine hde.induction_on ψ (isClosed_eq (Θ.continuous.comp (F.U g).continuous) ((F.U ⟨g.rot, -g.trans⟩).continuous.comp Θ.continuous)) fun u => ?_
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := fun w : BorchersWord d => (evalWord F w : H))).mp u.2
    change cptCLM F η M hinner (F.U g u.1) = F.U ⟨g.rot, -g.trans⟩ (cptCLM F η M hinner u.1)
    rw [← hc, map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_congr rfl fun w _ => by dsimp only; rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, (hpoinc_word g w).2]
  · have h1 := cptCLM_evalWord F η M hcyc hinner ((false, α, f) :: w)
    have h2 : (⟨Θ (evalWord F w : H), by change cptCLM F η M hinner (evalWord F w : H) ∈ F.domain; rw [cptCLM_evalWord F η M hcyc hinner w]; exact (cptWordEval F η M w).2⟩ : F.domain) = cptWordEval F η M w :=
      Subtype.ext (cptCLM_evalWord F η M hcyc hinner w)
    change cptCLM F η M hinner (F.field α f (evalWord F w) : H) = _; simpa [evalWord, cptWordEval, fieldOrAdj, cptPhase, h2] using h1

end AntiunitaryCPT

/-! ### Section 4: Spinor CPT Parity Checks, Concrete Model, and Master Summary -/

lemma scalarSpinorRep_cpt_matrix : scalarSpinorRep.holoRep (-1, 1) = 1 := rfl
lemma diracSpinorRep4D_cpt_matrix : diracSpinorRep4D.holoRep (-1, 1) = gamma5 := diracSpinorRep4D_holo_neg_one_one

private lemma tensorProd_holo_neg_one_one {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂} {c₁ c₂ : ℂ}
    (h₁ : ρ₁.holoRep (-1, 1) = c₁ • 1) (h₂ : ρ₂.holoRep (-1, 1) = c₂ • 1) : (ρ₁.tensorProd ρ₂).holoRep (-1, 1) = (c₁ * c₂) • 1 := by
  ext i j
  change ρ₁.holoRep (-1, 1) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    ρ₂.holoRep (-1, 1) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 = _
  rw [h₁, h₂]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j; · subst h; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun he => h (finProdFinEquiv.symm.injective he)
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · rw [if_neg h, if_neg (fun h2 => hne (Prod.ext h1 h2))]; simp
    · rw [if_neg h, if_neg h1]; simp

lemma generalSpinorRep_holo_neg_one_one (n₁ n₂ : ℕ) :
    (generalSpinorRep n₁ n₂).holoRep (-1, 1) = ((-1 : ℂ) ^ n₁) • (1 : Matrix (Fin (2 ^ n₁ * 2 ^ n₂)) (Fin (2 ^ n₁ * 2 ^ n₂)) ℂ) := by
  have hL : ∀ n : ℕ, (spinorPowerLeft n).holoRep (-1, 1) = ((-1 : ℂ) ^ n) • 1 := by
    intro n; induction n with
    | zero => simp [spinorPowerLeft, scalarSpinorRep]
    | succ n ih =>
      have hw : weylLeftSpinorRep.holoRep (-1, 1) = (-1 : ℂ) • 1 := by change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1; simp
      rw [show (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ n * (-1 : ℂ) from pow_succ _ _]; exact tensorProd_holo_neg_one_one ih hw
  have hR : ∀ n : ℕ, (spinorPowerRight n).holoRep (-1, 1) = (1 : ℂ) • 1 := by
    intro n; induction n with
    | zero => simp [spinorPowerRight, scalarSpinorRep]
    | succ n ih =>
      have hw : weylRightSpinorRep.holoRep (-1, 1) = (1 : ℂ) • 1 := by change ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • 1; simp
      rw [show (1 : ℂ) = (1 : ℂ) * (1 : ℂ) by norm_num]; exact tensorProd_holo_neg_one_one ih hw
  simpa [generalSpinorRep] using tensorProd_holo_neg_one_one (hL n₁) (hR n₂)

/-- Concrete non-vacuity check: `cptAntiunitaryOp` on `constantScalarWightmanField` recovers `star` on `ℂ`. -/
theorem constantScalarWightmanField_cpt_witness :
    ∃ Θ : ℂ ≃ₗᵢ⋆[ℂ] ℂ, (∀ z, Θ (Θ z) = z) ∧ (∀ z w, ⟪Θ z, Θ w⟫_ℂ = ⟪w, z⟫_ℂ) ∧
      Θ constantScalarWightmanField.Ω = constantScalarWightmanField.Ω ∧
      (∀ (g : PoincareCover) (z : ℂ), Θ (constantScalarWightmanField.U g z) = constantScalarWightmanField.U ⟨g.rot, -g.trans⟩ (Θ z)) ∧
      (∀ (f : TestFn4D) (z : ℂ), Θ (constantScalarWightmanField.field 0 f ⟨z, trivial⟩ : ℂ) =
        (constantScalarWightmanField.fieldAdj 0 (cptTestFn f) ⟨Θ z, trivial⟩ : ℂ)) := by
  have hint_cpt (f : TestFn4D) : ∫ x : Momentum, cptTestFn f x = star (∫ x : Momentum, f x) := by
    have hneg : ∫ x : Momentum, f (-x) = ∫ x : Momentum, f x := MeasureTheory.integral_neg_eq_self _ _
    have hstar : ∫ x : Momentum, star (f (-x)) = star (∫ x : Momentum, f (-x)) := by
      simpa [Complex.star_def] using Complex.conjCLE.integral_comp_comm (φ := fun x : Momentum => f (-x))
    simpa [cptTestFn_apply, hneg] using hstar
  have hfoa (b : Bool) (α : Fin 1) (f : TestFn4D) (u : constantScalarWightmanField.domain) :
      (fieldOrAdj constantScalarWightmanField b α f u : ℂ) = (∫ x : Momentum, f x) * (u : ℂ) := by cases b <;> rfl
  have heval_cpt (w : BorchersWord 1) : (cptWordEval constantScalarWightmanField 1 1 w : ℂ) = star (evalWord constantScalarWightmanField w : ℂ) := by
    induction w with
    | nil => simp [cptWordEval, evalWord, constantScalarWightmanField]
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      have hcp : cptPhase (1 : ℂ) b = 1 := by cases b <;> simp [cptPhase]
      simp only [cptWordEval, evalWord, Submodule.coe_smul_of_tower, hcp, one_smul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, hfoa, hint_cpt, ih, star_mul', mul_comm]
      have hα : α = 0 := Subsingleton.elim α 0; subst hα; simp
  have hcyc : Dense (borchersSubmodule constantScalarWightmanField : Set ℂ) := by
    have h1 : (1 : ℂ) ∈ borchersSubmodule constantScalarWightmanField := Submodule.subset_span ⟨[], rfl⟩
    rw [show borchersSubmodule constantScalarWightmanField = ⊤ from eq_top_iff.mpr fun z _ => by simpa using Submodule.smul_mem _ z h1]; exact dense_univ
  have hinner (w₁ w₂ : BorchersWord 1) : ⟪(cptWordEval constantScalarWightmanField 1 1 w₁ : ℂ), (cptWordEval constantScalarWightmanField 1 1 w₂ : ℂ)⟫_ℂ =
      ⟪(evalWord constantScalarWightmanField w₂ : ℂ), (evalWord constantScalarWightmanField w₁ : ℂ)⟫_ℂ := by rw [heval_cpt w₁, heval_cpt w₂]; simp [mul_comm]
  let Θ := cptAntiunitaryOp constantScalarWightmanField 1 1 (by norm_num) (by simp) (by ext i j; fin_cases i; fin_cases j; simp) hcyc hinner
  have hprops := cptAntiunitaryOp_properties constantScalarWightmanField 1 1 (by norm_num) (by simp)
    (by ext i j; fin_cases i; fin_cases j; simp) (fun _ => by simp) hcyc hinner
  refine ⟨Θ, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, fun f z => ?_⟩
  have hΩ : Θ 1 = 1 := hprops.2.2.1
  have hΘz (w : ℂ) : Θ w = star w := by calc Θ w = Θ (w • (1 : ℂ)) := by simp
    _ = star w • Θ 1 := map_smulₛₗ Θ w 1
    _ = star w := by rw [hΩ]; simp
  change Θ ((∫ x : Momentum, f x) * z) = (∫ x : Momentum, cptTestFn f x) * Θ z; rw [hΘz, hΘz, hint_cpt, star_mul', mul_comm]

/-- **4D Reeh–Schlieder and Jost Dynamical CPT Master Theorem.** -/
theorem reeh_schlieder_and_cpt_4d_master :
    (∀ (n : ℕ) (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
      μ (ClosedForwardConeConfig n)ᶜ = 0 → Integrable g μ →
      DifferentiableOn ℂ (fourierLaplace n μ g) (Spacetime.WightmanTube.ForwardTube n) ∧ ContinuousOn (fourierLaplace n μ g) (ClosedForwardTube n)) ∧
    (∀ {m : ℕ} (W : (Fin m → (Fin 4 → ℂ)) → ℂ) (η : ℂ),
      DifferentiableOn ℂ W (Spacetime.WightmanTube.ExtendedTube m) → ContinuousOn W (ClosedForwardTube m) →
      (∀ (A : SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
        W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z) →
      (SatisfiesWLC m W η ↔ ∀ x : Fin (m + 1) → Momentum, W (ofRealConfig (diffConfig x)) = η * W (ofRealConfig (diffConfig fun k => -x (Fin.rev k))))) ∧
    (scalarSpinorRep.holoRep (-1, 1) = 1 ∧ diracSpinorRep4D.holoRep (-1, 1) = gamma5 ∧
      ∀ n₁ n₂ : ℕ, (generalSpinorRep n₁ n₂).holoRep (-1, 1) = ((-1 : ℂ) ^ n₁) • 1) ∧
    (∃ Θ : ℂ ≃ₗᵢ⋆[ℂ] ℂ, (∀ z, Θ (Θ z) = z) ∧ (∀ z w, ⟪Θ z, Θ w⟫_ℂ = ⟪w, z⟫_ℂ) ∧ Θ constantScalarWightmanField.Ω = constantScalarWightmanField.Ω) :=
  ⟨fun _ _ _ hs hg => ⟨fourierLaplace_differentiableOn_forwardTube hs hg, fourierLaplace_continuousOn_closedForwardTube hs hg⟩,
   fun _ _ hh hc hl => jost_cpt_wightman_equiv hh hc hl,
   ⟨scalarSpinorRep_cpt_matrix, diracSpinorRep4D_cpt_matrix, generalSpinorRep_holo_neg_one_one⟩,
   let ⟨Θ, hi, ha, hv, _, _⟩ := constantScalarWightmanField_cpt_witness; ⟨Θ, hi, ha, hv⟩⟩

end
end EverythingIsALie.Spacetime.Wightman
