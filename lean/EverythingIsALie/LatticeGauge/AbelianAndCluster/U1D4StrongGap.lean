/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4StrongAreaLaw
import EverythingIsALie.LatticeGauge.SUN.D4CoupledGapExpansion
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Coupled 4D Compact `U(1)` Lattice Gauge Theory: Uniform Strong-Coupling Mass Gap

Proves volume-uniform exponential decay of connected two-point plaquette correlations
(strong-coupling mass-gap lower bound `m(β) > 0`) for coupled 4D compact `U(1)` Wilson
lattice gauge theory at nonzero isotropic coupling `β > 0` on arbitrary finite open-boundary
4D boxes `L : Fin 4 → ℕ`:

- Gauge-invariant plaquette observable `plaqObs4D p U = cos(θ_p)` (`|plaqObs4D p U| ≤ 1`),
  connected two-point correlation `connPlaqCorr4D`, and exact 3-term boundary-cluster
  decomposition `connPlaqCorr4D_three_term_decomp`.
- Explicit volume-independent strong-coupling mass-gap window
  `InGapWindow β := 0 < β ∧ 84 * 2^20 * e^3 * (e^{2β} - 1) ≤ 1` (`gapWindow_nonempty`),
  using `koteckyPreissDecayCond_u1_4d` and `Z2D4Thermo.polymerRatio_diff_le_metric`.
- Volume-uniform exponential decay `connPlaqCorr4D_uniform_exp_decay` (in 4D `ℓ∞` distance
  `plaqDist4D`) and `connPlaqCorr4D_time_exp_decay` (in Euclidean time separation `timeDist4D`).
- Non-vacuity single-plaquette variance positivity `connPlaqCorr4D_singlePlaq_pos` for every
  `β : ℝ`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4Gap

open scoped Real ENNReal BigOperators
open EverythingIsALie.LatticeGauge.U1D4Strong
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm bdryClusters4D
  forbiddenPolymers4D singlePlaqBox singlePlaq0 card_plaq4DEdges plaqSetEdges
  plaqSharesEdge4D_refl plaqSharesEdge4D_symm mem_PolymerBox4D mem_bdryClusters4D_iff
  mem_forbiddenPolymers4D_iff sum_biUnion_le_of_nonneg)
open SUND4Gap (plaqDist4D timeDist4D timeDist4D_le_plaqDist4D plaqDist4D_symm
  plaqDist4D_triangle plaqDist4D_le_one_of_sharesEdge plaqDist4D_le_card_sub_one_of_reach
  reflTransGen_adjIn4D_symm' plaqDist4D_le_card_of_mem_bdryCluster IsDecoupled4D
  forbiddenPolymers4D_union sum_bdryClusters_exp3_le)

noncomputable section

/-! ### 1. Gauge-Invariant Plaquette Observable & Exact 3-Term Cluster Decomposition -/

section ObservableAndDecomp
variable {L : Fin 4 → ℕ}

/-- Real-valued locally gauge-invariant plaquette observable `cos(θ_p)` on `Config4D L`. -/
def plaqObs4D (p : Plaq4D' L) (U : Config4D L) : ℝ := u1Cos (plaqAngle4D U p)
@[fun_prop] lemma continuous_plaqObs4D (p : Plaq4D' L) : Continuous (plaqObs4D p) := continuous_u1Cos.comp (continuous_plaqAngle4D p)
theorem abs_plaqObs4D_le_one (p : Plaq4D' L) (U : Config4D L) : |plaqObs4D p U| ≤ 1 := abs_u1Cos_le_one _
theorem plaqObs4D_gauge_invariant (g : GaugeTransform4D L) (U : Config4D L) (p : Plaq4D' L) :
    plaqObs4D p (gaugeAct4D g U) = plaqObs4D p U := by unfold plaqObs4D; rw [plaqAngle4D_gaugeAct]
lemma plaqObs4D_eq_of_eq_on_edges (p : Plaq4D' L) {U V : Config4D L} (h : ∀ e ∈ plaq4DEdges p, U e = V e) :
    plaqObs4D p U = plaqObs4D p V := by unfold plaqObs4D; rw [plaqAngle4D_eq_of_eq_on_edges h]

/-- One-point, two-point, and connected plaquette correlations in coupled 4D compact `U(1)` LGT. -/
def plaqExpect4D (L : Fin 4 → ℕ) (p : Plaq4D' L) (β : ℝ) : ℝ :=
  (∫ U, plaqObs4D p U * boltzmann4D β U ∂(μConfig4D L)) / U1D4Strong.partitionFn4D L β
def twoPlaqExpect4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) : ℝ :=
  (∫ U, (plaqObs4D p₁ U * plaqObs4D p₂ U) * boltzmann4D β U ∂(μConfig4D L)) / U1D4Strong.partitionFn4D L β
def connPlaqCorr4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) : ℝ :=
  twoPlaqExpect4D L p₁ p₂ β - plaqExpect4D L p₁ β * plaqExpect4D L p₂ β

/-- Real boundary-cluster integral `∫ f(U) ∏_{q ∈ C} plaqPerturb(θ_q) dμ`. -/
def obsClusterInt4D (f : Config4D L → ℝ) (β : ℝ) (C : Finset (Plaq4D' L)) : ℝ :=
  ∫ U, f U * (∏ q ∈ C, plaqPerturb β (plaqAngle4D U q)) ∂(μConfig4D L)

private lemma obsClusterInt4DC_ofReal (f : Config4D L → ℝ) (β : ℝ) (C : Finset (Plaq4D' L)) :
    obsClusterInt4DC (fun U => (f U : ℂ)) β C = (obsClusterInt4D f β C : ℂ) := by
  unfold obsClusterInt4DC obsClusterInt4D
  rw [show (fun U => (f U : ℂ) * ∏ q ∈ C, (plaqPerturb β (plaqAngle4D U q) : ℂ)) =
      fun U => ((f U * ∏ q ∈ C, plaqPerturb β (plaqAngle4D U q) : ℝ) : ℂ) from funext fun U => by
        rw [Complex.ofReal_mul, Complex.ofReal_prod]]
  exact integral_ofReal

private lemma obsExpect4D_eq_sum_bdryClusters (L : Fin 4 → ℕ) (B : Finset (Link4D L))
    (f : Config4D L → ℝ) (hfCont : Continuous f) (hfDep : ∀ U V : Config4D L, (∀ e ∈ B, U e = V e) → f U = f V) (β : ℝ) :
    (((∫ U, f U * boltzmann4D β U ∂(μConfig4D L)) / U1D4Strong.partitionFn4D L β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, (obsClusterInt4D f β C₀ : ℂ) * polyRatio L β B C₀ := by
  have h := obsExpect4DC_eq_sum_bdryClusters L B (fun U => (f U : ℂ))
    (Complex.continuous_ofReal.comp hfCont) (fun U V hUV => congrArg Complex.ofReal (hfDep U V hUV)) β
  simp_rw [obsClusterInt4DC_ofReal] at h
  rw [Complex.ofReal_div, ← h]; congr 1
  rw [show (fun U => (f U : ℂ) * (boltzmann4D β U : ℂ)) = fun U => ((f U * boltzmann4D β U : ℝ) : ℂ) from
    funext fun U => (Complex.ofReal_mul _ _).symm]
  exact integral_ofReal.symm

private lemma bdryComp_mem_bClust' (B : Finset (Link4D L)) (S : Finset (Plaq4D' L)) :
    bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact ih.tail ⟨mem_bdryComp.mpr ⟨hab.1, r, hrS, hrB, hra⟩, mem_bdryComp.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

/-- **Exact 3-Term Connected-Correlation Factorization** for coupled 4D compact `U(1)` LGT. -/
theorem connPlaqCorr4D_three_term_decomp (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) :
    let B₁ := plaq4DEdges p₁; let B₂ := plaq4DEdges p₂; let B₁₂ := B₁ ∪ B₂
    let f₁ := plaqObs4D p₁; let f₂ := plaqObs4D p₂; let f₁₂ := fun U => f₁ U * f₂ U
    ((connPlaqCorr4D L p₁ p₂ β : ℝ) : ℂ) =
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (obsClusterInt4D f₁₂ β C : ℂ) * polyRatio L β B₁₂ C) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D f₁ β x.1 : ℂ) * (obsClusterInt4D f₂ β x.2 : ℂ) *
          (polyRatio L β B₁₂ (x.1 ∪ x.2) - polyRatio L β B₁ x.1 * polyRatio L β B₂ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D f₁ β x.1 : ℂ) * (obsClusterInt4D f₂ β x.2 : ℂ) *
          (polyRatio L β B₁ x.1 * polyRatio L β B₂ x.2)) := by
  set B₁ := plaq4DEdges p₁; set B₂ := plaq4DEdges p₂; set B₁₂ := B₁ ∪ B₂
  set f₁ := plaqObs4D p₁; set f₂ := plaqObs4D p₂; set f₁₂ := fun U => f₁ U * f₂ U
  have hE1 : (plaqExpect4D L p₁ β : ℂ) = ∑ C ∈ bdryClusters4D B₁, (obsClusterInt4D f₁ β C : ℂ) * polyRatio L β B₁ C :=
    obsExpect4D_eq_sum_bdryClusters L B₁ f₁ (continuous_plaqObs4D p₁) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges p₁ h) β
  have hE2 : (plaqExpect4D L p₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₂, (obsClusterInt4D f₂ β C : ℂ) * polyRatio L β B₂ C :=
    obsExpect4D_eq_sum_bdryClusters L B₂ f₂ (continuous_plaqObs4D p₂) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges p₂ h) β
  have hE12 : (twoPlaqExpect4D L p₁ p₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₁₂, (obsClusterInt4D f₁₂ β C : ℂ) * polyRatio L β B₁₂ C :=
    obsExpect4D_eq_sum_bdryClusters L B₁₂ f₁₂ ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂))
      (fun _ _ h => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges p₁ fun e he => h e (Finset.mem_union_left _ he))
        (plaqObs4D_eq_of_eq_on_edges p₂ fun e he => h e (Finset.mem_union_right _ he))) β
  have hUnionEq : ∀ C ∈ bdryClusters4D B₁₂, bdryComponent4D B₁ C ∪ bdryComponent4D B₂ C = C := fun C hC => by
    ext q; simp only [Finset.mem_union, mem_bdryComp]
    refine ⟨fun h => h.elim And.left And.left, fun hq => ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, he12, her⟩, hrq⟩
    rcases Finset.mem_union.mp he12 with he1 | he2
    · exact Or.inl ⟨hq, r, hrC, ⟨e, he1, her⟩, hrq⟩
    · exact Or.inr ⟨hq, r, hrC, ⟨e, he2, her⟩, hrq⟩
  have hPairDisj : ∀ {C₁ C₂ : Finset (Plaq4D' L)}, C₁ ∈ bdryClusters4D B₁ → C₂ ∈ bdryClusters4D B₂ → IsDecoupled4D p₁ p₂ C₁ C₂ →
      bdryComponent4D B₁ (C₁ ∪ C₂) = C₁ ∧ bdryComponent4D B₂ (C₁ ∪ C₂) = C₂ ∧ Disjoint C₁ C₂ := by
    intro C₁ C₂ hC₁ hC₂ hDec
    have h1 := bdryComp_eq_disj hC₁
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_left _ heB) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
    have h2 := bdryComp_eq_disj hC₂
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_left _ heB))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)))
    rw [Finset.union_comm C₂ C₁] at h2; exact ⟨h1.1, h2.1, h1.2⟩
  have hDecBij :
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
          (obsClusterInt4D f₁₂ β C : ℂ) * polyRatio L β B₁₂ C) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
          (obsClusterInt4D f₁ β x.1 : ℂ) * (obsClusterInt4D f₂ β x.2 : ℂ) * polyRatio L β B₁₂ (x.1 ∪ x.2) := by
    refine Finset.sum_nbij' (fun C => (bdryComponent4D B₁ C, bdryComponent4D B₂ C)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bdryComp_mem_bClust' B₁ C, bdryComp_mem_bClust' B₂ C⟩, (Finset.mem_filter.mp hC).2⟩
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨hB1, hB2, _⟩ := hPairDisj hC₁ hC₂ hDec
      have hLift : ∀ {A S : Finset (Plaq4D' L)} {B' : Finset (Link4D L)}, A ⊆ S → B' ⊆ B₁₂ → ∀ {q}, reachIn4D B' A q → reachIn4D B₁₂ S q := by
        intro A S B' hAS hBB q ⟨r, hrA, ⟨e, heB, her⟩, hrq⟩; refine ⟨r, hAS hrA, ⟨e, hBB heB, her⟩, ?_⟩
        induction hrq with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨hAS hab.1, hAS hab.2.1, hab.2.2⟩
      refine Finset.mem_filter.mpr ⟨mem_bdryClusters4D_iff.mpr fun q hq => ?_, by rwa [hB1, hB2]⟩
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · exact hLift Finset.subset_union_left Finset.subset_union_left (mem_bdryClusters4D_iff.mp hC₁ q hq1)
      · exact hLift Finset.subset_union_right Finset.subset_union_right (mem_bdryClusters4D_iff.mp hC₂ q hq2)
    · intro C hC; exact hUnionEq C (Finset.mem_filter.mp hC).1
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨hB1, hB2, _⟩ := hPairDisj hC₁ hC₂ hDec; exact Prod.ext hB1 hB2
    · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hC12, hDec⟩
      set C₁ := bdryComponent4D B₁ C; set C₂ := bdryComponent4D B₂ C; have hU : C₁ ∪ C₂ = C := hUnionEq C hC12
      obtain ⟨_, _, hDisjC⟩ := hPairDisj (bdryComp_mem_bClust' B₁ C) (bdryComp_mem_bClust' B₂ C) hDec
      have hFac : obsClusterInt4D f₁₂ β C = obsClusterInt4D f₁ β C₁ * obsClusterInt4D f₂ β C₂ := by
        unfold obsClusterInt4D
        simp_rw [show ∀ U : Config4D L, f₁₂ U * ∏ q ∈ C, plaqPerturb β (plaqAngle4D U q) =
            (f₁ U * ∏ q ∈ C₁, plaqPerturb β (plaqAngle4D U q)) * (f₂ U * ∏ q ∈ C₂, plaqPerturb β (plaqAngle4D U q)) from fun U => by
          rw [← hU, Finset.prod_union hDisjC]; dsimp only [f₁₂]; ring]
        exact integral_mul_of_disjoint_linkDeps_rclike (B₁ ∪ plaqSetEdges C₁)
          (f := fun U => f₁ U * ∏ q ∈ C₁, plaqPerturb β (plaqAngle4D U q))
          (g := fun U => f₂ U * ∏ q ∈ C₂, plaqPerturb β (plaqAngle4D U q))
          (fun U V hUV => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges p₁ fun e he => hUV e (Finset.mem_union_left _ he))
            (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb β) (plaqAngle4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩)))))
          (fun U V hUV => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges p₂ fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_left _ he)))
            (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb β) (plaqAngle4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))))))
      dsimp only; rw [hU, hFac, Complex.ofReal_mul]
  have hProdSplit : (plaqExpect4D L p₁ β : ℂ) * (plaqExpect4D L p₂ β : ℂ) =
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D f₁ β x.1 : ℂ) * (obsClusterInt4D f₂ β x.2 : ℂ) * (polyRatio L β B₁ x.1 * polyRatio L β B₂ x.2)) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D f₁ β x.1 : ℂ) * (obsClusterInt4D f₂ β x.2 : ℂ) * (polyRatio L β B₁ x.1 * polyRatio L β B₂ x.2)) := by
    rw [hE1, hE2, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂) (fun x => IsDecoupled4D p₁ p₂ x.1 x.2)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [connPlaqCorr4D, Complex.ofReal_sub, Complex.ofReal_mul, hE12,
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁₂) (fun C => IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
    hDecBij, hProdSplit]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

end ObservableAndDecomp

/-! ### 2. Strong-Coupling Mass-Gap Window & Volume-Uniform Exponential Decay -/

section ExponentialDecay
variable {L : Fin 4 → ℕ}

/-- Volume-independent strong-coupling mass-gap window for coupled 4D compact `U(1)` LGT. -/
def InGapWindow (β : ℝ) : Prop := 0 < β ∧ 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1
def u1GapPrefactor (_β : ℝ) : ℝ := 27 * (2 : ℝ) ^ 49 * Real.exp 9
def u1MassGapLowerBound (_β : ℝ) : ℝ := 1
lemma u1GapPrefactor_pos (β : ℝ) : 0 < u1GapPrefactor β := by unfold u1GapPrefactor; positivity
lemma u1MassGapLowerBound_pos (β : ℝ) : 0 < u1MassGapLowerBound β := by unfold u1MassGapLowerBound; norm_num

/-- Non-vacuity witness `β₀ > 0` inside `InGapWindow`. -/
theorem gapWindow_nonempty : ∃ β₀ : ℝ, 0 < β₀ ∧ InGapWindow β₀ ∧ 0 < u1GapPrefactor β₀ ∧ 0 < u1MassGapLowerBound β₀ := by
  let β₀ : ℝ := Real.log (1 + (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) / 2
  have hinv : 0 < (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hexp : Real.exp (2 * β₀) - 1 = (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹ := by
    rw [show 2 * β₀ = Real.log (1 + (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) by ring, Real.exp_log (by linarith)]; ring
  have hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β₀) - 1)) ≤ 1 := by
    rw [hexp]; have hne : 84 * (2 : ℝ) ^ 20 * Real.exp 3 ≠ 0 := by positivity
    have hEq : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) = 1 := by field_simp [hne]
    linarith
  exact ⟨β₀, hβ0, ⟨hβ0, hSmall⟩, u1GapPrefactor_pos β₀, u1MassGapLowerBound_pos β₀⟩

private lemma abs_obsClusterInt4D_le {f : Config4D L → ℝ} (hfCont : Continuous f) (hf1 : ∀ U, |f U| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (C : Finset (Plaq4D' L)) :
    |obsClusterInt4D f β C| ≤ (Real.exp (2 * β) - 1) ^ C.card := by
  have hint := integrable_of_continuous_config4D (hfCont.mul (continuous_finsetProd C fun q _ => (continuous_plaqPerturb β).comp (continuous_plaqAngle4D q)))
  calc |obsClusterInt4D f β C| = ‖∫ U, f U * (∏ q ∈ C, plaqPerturb β (plaqAngle4D U q)) ∂(μConfig4D L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U * (∏ q ∈ C, plaqPerturb β (plaqAngle4D U q))‖ ∂(μConfig4D L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hf1 U)).trans ?_
        rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => abs_plaqPerturb_le hβ _
    _ = (Real.exp (2 * β) - 1) ^ C.card := by simp

private lemma sum_forbidden_exp3_le (L : Fin 4 → ℕ) (B : Finset (Link4D L)) (C : Finset (Plaq4D' L)) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    ∑ γ ∈ forbiddenPolymers4D B C, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) + (C.card : ℝ) := by
  classical
  have hSingle : ∀ q : Plaq4D' L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q}, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun q => by
    have h := hDecay.2.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
    simpa [show ∀ x : ℝ, x + 2 * x = 3 * x from fun _ => by ring] using h
  let touchE : Link4D L → Finset (Finset (Plaq4D' L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩; exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C ⊆ B.biUnion touchE ∪ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset (Plaq4D' L), 0 ≤ ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) (f := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)))
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (C.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

private lemma bridging_dist_le_card_add_one {p₁ p₂ : Plaq4D' L} {C : Finset (Plaq4D' L)}
    (hNot : ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)) : plaqDist4D p₁ p₂ ≤ C.card + 1 := by
  rw [IsDecoupled4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heB2⟩; omega
  · rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩; rcases mem_bdryComp.mp hq₂ with ⟨_, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heq₂⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₂C hr₂q
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, he₂B⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₂, hr₂C⟩
    have := plaqDist4D_triangle p₁ q₂ p₂; have ht2 := plaqDist4D_triangle q₂ r₂ p₂; rw [plaqDist4D_symm q₂ r₂] at ht2; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases mem_bdryComp.mp hq₁ with ⟨_, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he₁B, he₁r⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hr₁q
    have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heB2⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩
    have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ q₁ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    rcases mem_bdryComp.mp hq₁ with ⟨hq₁C, r₁, hr₁C, ⟨e₁, he₁B, he₁r⟩, hr₁q⟩; rcases mem_bdryComp.mp hq₂ with ⟨hq₂C, r₂, hr₂C, ⟨e₂, he₂B, he₂r⟩, hr₂q⟩
    have hPath : Relation.ReflTransGen (adjIn4D C) r₁ r₂ := (hr₁q.tail ⟨hq₁C, hq₂C, ⟨e, heq₁, heq₂⟩⟩).trans (reflTransGen_adjIn4D_symm' hr₂q)
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₁, he₁B, he₁r⟩; have := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hr₁C hPath
    have := plaqDist4D_le_one_of_sharesEdge ⟨e₂, he₂r, he₂B⟩; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨r₁, hr₁C⟩
    have := plaqDist4D_triangle p₁ r₁ p₂; have := plaqDist4D_triangle r₁ r₂ p₂; omega

private lemma overlapping_dist_le_cards_add_one {p₁ p₂ : Plaq4D' L} {C₁ C₂ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂))
    (hNot : ¬ IsDecoupled4D p₁ p₂ C₁ C₂) : plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 := by
  rw [IsDecoupled4D, Finset.not_disjoint_iff] at hNot; rcases hNot with ⟨e, he1, he2⟩
  rcases Finset.mem_union.mp he1 with heB1 | heC1 <;> rcases Finset.mem_union.mp he2 with heB2 | heC2
  · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heB2⟩; omega
  · rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB1, heq₂⟩; have := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂; have := plaqDist4D_triangle p₁ q₂ p₂; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heB2⟩; have ht := plaqDist4D_triangle p₁ q₁ p₂; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  · rcases Finset.mem_biUnion.mp heC1 with ⟨q₁, hq₁, heq₁⟩; rcases Finset.mem_biUnion.mp heC2 with ⟨q₂, hq₂, heq₂⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq₁, heq₂⟩
    have := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂; have ht1 := plaqDist4D_triangle p₁ q₁ p₂; have := plaqDist4D_triangle q₁ q₂ p₂; rw [plaqDist4D_symm p₁ q₁] at ht1; omega

private def polyMinDist (p₂ : Plaq4D' L) (γ : Finset (Plaq4D' L)) : ℕ := if h : γ.Nonempty then γ.inf' h (fun q => plaqDist4D q p₂) else 0
private def polyDistFrom2 (p₂ : Plaq4D' L) (C₂ : Finset (Plaq4D' L)) (γ : Finset (Plaq4D' L)) : ℕ := polyMinDist p₂ γ - (C₂.card + 1)
private lemma polyMinDist_le_of_mem {p₂ : Plaq4D' L} {γ : Finset (Plaq4D' L)} {q : Plaq4D' L} (hq : q ∈ γ) : polyMinDist p₂ γ ≤ plaqDist4D q p₂ := by unfold polyMinDist; rw [dif_pos ⟨q, hq⟩]; exact Finset.inf'_le (fun r => plaqDist4D r p₂) hq
private lemma exists_mem_eq_polyMinDist {p₂ : Plaq4D' L} {γ : Finset (Plaq4D' L)} (hNe : γ.Nonempty) : ∃ r ∈ γ, plaqDist4D r p₂ = polyMinDist p₂ γ := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image γ (fun q => plaqDist4D q p₂) hNe
  exact ⟨r, hr, le_antisymm (by unfold polyMinDist; rw [dif_pos hNe]; exact Finset.le_inf' hNe _ fun q hq => hmin q hq) (polyMinDist_le_of_mem hr)⟩
private lemma polyDistFrom2_eq_zero_of_mem_forbidden {p₂ : Plaq4D' L} {C₂ γ : Finset (Plaq4D' L)}
    (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₂) C₂) : polyDistFrom2 p₂ C₂ γ = 0 := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨_, q, hqγ, ⟨e, heB, heq⟩ | ⟨q₂, hq₂, hSh⟩⟩
  · have := polyMinDist_le_of_mem (p₂ := p₂) hqγ; have := plaqDist4D_le_one_of_sharesEdge ⟨e, heq, heB⟩; unfold polyDistFrom2; omega
  · have := polyMinDist_le_of_mem (p₂ := p₂) hqγ; have := plaqDist4D_le_one_of_sharesEdge hSh; have := plaqDist4D_le_card_of_mem_bdryCluster hC₂ hq₂; have := plaqDist4D_triangle q q₂ p₂; unfold polyDistFrom2; omega
private lemma polyDistFrom2_tri (p₂ : Plaq4D' L) (C₂ : Finset (Plaq4D' L)) {γ γ' : Finset (Plaq4D' L)}
    (hγ : γ ∈ PolymerBox4D L) (hγ' : γ' ∈ PolymerBox4D L) (hInc : incompat4D γ γ') : polyDistFrom2 p₂ C₂ γ ≤ polyDistFrom2 p₂ C₂ γ' + γ'.card := by
  rcases mem_PolymerBox4D.mp hγ with ⟨hNe, _⟩; rcases mem_PolymerBox4D.mp hγ' with ⟨hNe', hConn'⟩
  have hPair : ∃ p ∈ γ, ∃ q' ∈ γ', plaqSharesEdge4D p q' := hInc.elim (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := hNe; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
  rcases hPair with ⟨p, hp, q', hq', hSh⟩; obtain ⟨r', hr', hMin'⟩ := exists_mem_eq_polyMinDist (p₂ := p₂) hNe'
  have := polyMinDist_le_of_mem (p₂ := p₂) hp; have := plaqDist4D_le_one_of_sharesEdge hSh; have := plaqDist4D_le_card_sub_one_of_reach γ'.card γ' rfl hq' (hConn' q' hq' r' hr')
  have : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'; have := plaqDist4D_triangle p q' p₂; have := plaqDist4D_triangle q' r' p₂; unfold polyDistFrom2; omega
private lemma dist_le_of_mem_forbidden1 {p₁ p₂ : Plaq4D' L} {C₁ C₂ γ : Finset (Plaq4D' L)}
    (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hγ : γ ∈ forbiddenPolymers4D (plaq4DEdges p₁) C₁) :
    plaqDist4D p₁ p₂ ≤ C₁.card + C₂.card + 1 + γ.card + polyDistFrom2 p₂ C₂ γ := by
  rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, q, hqγ, hTouch⟩
  rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩; obtain ⟨r, hr, hMin⟩ := exists_mem_eq_polyMinDist (p₂ := p₂) hNe
  have hqp1 : plaqDist4D p₁ q ≤ C₁.card + 1 := by
    rcases hTouch with ⟨e, heB, heq⟩ | ⟨q₁, hq₁, hSh⟩
    · have := plaqDist4D_le_one_of_sharesEdge ⟨e, heB, heq⟩; omega
    · have := plaqDist4D_le_card_of_mem_bdryCluster hC₁ hq₁; have := plaqDist4D_le_one_of_sharesEdge (plaqSharesEdge4D_symm hSh)
      have ht := plaqDist4D_triangle p₁ q₁ q; rw [plaqDist4D_symm p₁ q₁] at ht; omega
  have := plaqDist4D_le_card_sub_one_of_reach γ.card γ rfl hqγ (hConn q hqγ r hr)
  have : 1 ≤ γ.card := Finset.card_pos.mpr hNe; have := plaqDist4D_triangle p₁ q p₂; have := plaqDist4D_triangle q r p₂; unfold polyDistFrom2; omega

private lemma exp_three_eq_mul_two (x : ℝ) : Real.exp (3 * x) = Real.exp x * Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
private lemma sum_forbidden_exp_bounds (L : Fin 4 → ℕ) (p : Plaq4D' L) (C : Finset (Plaq4D' L)) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    (∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 + (C.card : ℝ)) ∧
    (∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ 4 + (C.card : ℝ)) := by
  have h3 : ∑ γ ∈ forbiddenPolymers4D (plaq4DEdges p) C, ‖polymerActivity4DC β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 4 + (C.card : ℝ) := by
    have h := sum_forbidden_exp3_le L (plaq4DEdges p) C hDecay; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
  exact ⟨h3, (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)).trans h3⟩

private lemma decoupled_term1_le (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) β
    let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
    let A := Λ \ T₂; let T₁' := T₁ \ T₂
    ‖polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A - polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ‖ ≤
      2 * (Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ))) * Real.exp (4 + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ A T₁'
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁'A : T₁' ⊆ A := fun γ hγ => Finset.mem_sdiff.mpr ⟨hT₁Λ (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds L p₁ C₁ hDecay
  rw [norm_sub_rev]
  have hMet := Z2D4Thermo.polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (z := z) (a := fun γ => (γ.card : ℝ)) (b := fun γ => 2 * (γ.card : ℝ))
    (size := Finset.card) (dist := polyDistFrom2 p₂ C₂) (δ := 1) (by norm_num) (Finset.sdiff_subset : A ⊆ Λ) hT₁'A hDecay
    (fun γ hγ => Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ).1) (fun _ _ => by linarith)
    (fun γ hγ => polyDistFrom2_eq_zero_of_mem_forbidden hC₂ (by rcases Finset.mem_sdiff.mp hγ with ⟨hγΛ, hNotA⟩; by_contra hNot; exact hNotA (Finset.mem_sdiff.mpr ⟨hγΛ, hNot⟩)))
    (fun γ hγ γ' hγ' hInc => polyDistFrom2_tri p₂ C₂ hγ hγ' hInc)
  have hEach : ∀ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤
      Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    have hDist : (plaqDist4D p₁ p₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) + (polyDistFrom2 p₂ C₂ γ : ℝ) := by exact_mod_cast dist_le_of_mem_forbidden1 hC₁ (Finset.mem_sdiff.mp hγ).1
    have h1 : 1 + (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have h2 : Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ) + (γ.card : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hExpD : (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) :=
      (mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    have hM := mul_le_mul_of_nonneg_left hExpD (mul_nonneg (norm_nonneg (z γ)) (Real.exp_nonneg (γ.card : ℝ)))
    exact (by linarith : _ ≤ _).trans (hM.trans_eq (by rw [exp_three_eq_mul_two]; ring))
  have hW : ∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ) * (1 + (γ.card : ℝ)) * Real.exp (-1 * (polyDistFrom2 p₂ C₂ γ : ℝ)) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hExpT1' : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 + (C₁.card : ℝ)) :=
    Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum1)
  have h4c1nn : 0 ≤ 4 + (C₁.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  exact hMet.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) hExpT1' (Real.exp_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) h4c1nn)))

private lemma decoupled_term2_le (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) β
    let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
    let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
    ‖(polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) * (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))‖ ≤
      (Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ))) * Real.exp (4 + (C₁.card : ℝ)) := by
  intro Λ z T₁ T₂ T₁' T₁₂
  have hKP := hDecay.toKoteckyPreissCond
  have hT₁Λ : T₁ ⊆ Λ := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hT₁₂Sub : T₁₂ ⊆ Λ \ T₁' := fun γ hγ => by rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩; exact Finset.mem_sdiff.mpr ⟨hT₁Λ h1, fun h => (Finset.mem_sdiff.mp h).2 h2⟩
  obtain ⟨hSum3, hSum1⟩ := sum_forbidden_exp_bounds L p₁ C₁ hDecay
  rw [norm_mul, norm_sub_rev]
  have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP (S := T₁') (Finset.sdiff_subset.trans hT₁Λ)
  have hR2_0 := polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset) hT₁₂Sub
  have hexp_sub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le; rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hEach : ∀ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (‖z γ‖ * Real.exp (3 * (γ.card : ℝ))) := fun γ hγ => by
    rcases Finset.mem_inter.mp hγ with ⟨h1, h2⟩
    have hDist0 := dist_le_of_mem_forbidden1 (p₂ := p₂) (C₂ := C₂) hC₁ h1; rw [polyDistFrom2_eq_zero_of_mem_forbidden hC₂ h2, add_zero] at hDist0
    have hDist : (plaqDist4D p₁ p₂ : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + 1 + (γ.card : ℝ) := by exact_mod_cast hDist0
    have h1le : 1 ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * Real.exp (2 * (γ.card : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])
    exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h1le).trans_eq (by rw [exp_three_eq_mul_two]; ring)
  have hSum12 : ∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ) ≤ Real.exp (-(plaqDist4D p₁ p₂ : ℝ) + 1 + (C₁.card : ℝ) + (C₂.card : ℝ)) * (4 + (C₁.card : ℝ)) :=
    ((Finset.sum_le_sum hEach).trans_eq (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSum3) (Real.exp_nonneg _))
  have hDisjT : Disjoint T₁' T₁₂ := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hUnionT : T₁' ∪ T₁₂ = T₁ := by
    ext γ; simp only [T₁', T₁₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun h1 => by by_cases h2 : γ ∈ T₂; exact Or.inr ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩⟩
  have hExpComb : Real.exp (∑ γ ∈ T₁', ‖z γ‖ * Real.exp (γ.card : ℝ)) * Real.exp (∑ γ ∈ T₁₂, ‖z γ‖ * Real.exp (γ.card : ℝ)) ≤ Real.exp (4 + (C₁.card : ℝ)) := by
    rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSum1
  have h4c1nn : 0 ≤ 4 + (C₁.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  exact ((mul_le_mul hR1 (hR2_0.trans (hexp_sub _)) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul hSum12 hExpComb (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) h4c1nn))

private lemma decoupled_polyRatio_diff_le (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L))
    {C₁ C₂ : Finset (Plaq4D' L)} (hC₁ : C₁ ∈ bdryClusters4D (plaq4DEdges p₁)) (hC₂ : C₂ ∈ bdryClusters4D (plaq4DEdges p₂)) :
    ‖polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (C₁ ∪ C₂) - polyRatio L β (plaq4DEdges p₁) C₁ * polyRatio L β (plaq4DEdges p₂) C₂‖ ≤
      12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) * Real.exp (3 * (C₁.card : ℝ)) * Real.exp (3 * (C₂.card : ℝ)) := by
  let Λ := PolymerBox4D L; let z := polymerActivity4DC (L := L) β
  let T₁ := forbiddenPolymers4D (plaq4DEdges p₁) C₁; let T₂ := forbiddenPolymers4D (plaq4DEdges p₂) C₂
  let A := Λ \ T₂; let T₁' := T₁ \ T₂; let T₁₂ := T₁ ∩ T₂
  have hKP := hDecay.toKoteckyPreissCond
  have hneΛ := polymerZ_ne_zero incompat4D_refl incompat4D_symm hKP
  have hneA := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono (A := A) Finset.sdiff_subset)
  have hneLT1' := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKP.mono (A := Λ \ T₁') Finset.sdiff_subset)
  have hEq1 : Λ \ (T₁ ∪ T₂) = A \ T₁' := by ext γ; simp only [A, T₁', Finset.mem_sdiff, Finset.mem_union]; exact ⟨fun ⟨hΛ, hU⟩ => ⟨⟨hΛ, fun h2 => hU (Or.inr h2)⟩, fun h => hU (Or.inl h.1)⟩, fun ⟨⟨hΛ, h2⟩, h1⟩ => ⟨hΛ, fun h => h.elim (fun h1' => h1 ⟨h1', h2⟩) h2⟩⟩
  have hEq2 : (Λ \ T₁') \ T₁₂ = Λ \ T₁ := by ext γ; simp only [T₁', T₁₂, Finset.mem_sdiff, Finset.mem_inter]; exact ⟨fun ⟨⟨hΛ, h1'⟩, h12⟩ => ⟨hΛ, fun h1 => by by_cases h2 : γ ∈ T₂; exact h12 ⟨h1, h2⟩; exact h1' ⟨h1, h2⟩⟩, fun ⟨hΛ, h1⟩ => ⟨⟨hΛ, fun h => h1 h.1⟩, fun h => h1 h.1⟩⟩
  have hSplit : polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (C₁ ∪ C₂) - polyRatio L β (plaq4DEdges p₁) C₁ * polyRatio L β (plaq4DEdges p₂) C₂ =
      ((polymerZ (@incompat4D L) z (A \ T₁') / polymerZ (@incompat4D L) z A - polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) +
       (polymerZ (@incompat4D L) z (Λ \ T₁') / polymerZ (@incompat4D L) z Λ) * (1 - polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂) / polymerZ (@incompat4D L) z (Λ \ T₁'))) *
      (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) := by
    unfold polyRatio; rw [forbiddenPolymers4D_union]
    change polymerZ (@incompat4D L) z (Λ \ (T₁ ∪ T₂)) / polymerZ (@incompat4D L) z Λ - (polymerZ (@incompat4D L) z (Λ \ T₁) / polymerZ (@incompat4D L) z Λ) * (polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ) = _
    rw [hEq1, ← hEq2]
    set zΛ := polymerZ (@incompat4D L) z Λ; set zA := polymerZ (@incompat4D L) z A; set zLT1' := polymerZ (@incompat4D L) z (Λ \ T₁')
    set zAT1' := polymerZ (@incompat4D L) z (A \ T₁'); set zLT1 := polymerZ (@incompat4D L) z ((Λ \ T₁') \ T₁₂); field_simp [hneΛ, hneA, hneLT1']; ring
  have hT1 := decoupled_term1_le L p₁ p₂ hDecay hC₁ hC₂; have hT2 := decoupled_term2_le L p₁ p₂ hDecay hC₁ hC₂
  have hRA : ‖polymerZ (@incompat4D L) z A / polymerZ (@incompat4D L) z Λ‖ ≤ Real.exp (4 + (C₂.card : ℝ)) := by
    have h := forbidden_ratio_le_exp L (plaq4DEdges p₂) C₂ hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
  set d : ℝ := (plaqDist4D p₁ p₂ : ℝ); set c₁ : ℝ := (C₁.card : ℝ); set c₂ : ℝ := (C₂.card : ℝ)
  have h4c1 : 4 + c₁ ≤ 4 * Real.exp c₁ := by linarith [Real.add_one_le_exp c₁, Nat.cast_nonneg (α := ℝ) C₁.card]
  have h4c1nn : 0 ≤ 4 + c₁ := by linarith [Nat.cast_nonneg (α := ℝ) C₁.card]
  have hExpProdNN : 0 ≤ Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂) := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hMainNN : 0 ≤ 2 * (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) + (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) h4c1nn)) (Real.exp_nonneg _)) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) h4c1nn) (Real.exp_nonneg _))
  rw [hSplit, norm_mul]
  calc _ ≤ (2 * (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁) + (Real.exp (-d + 1 + c₁ + c₂) * (4 + c₁)) * Real.exp (4 + c₁)) * Real.exp (4 + c₂) :=
        mul_le_mul ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hRA (norm_nonneg _) hMainNN
    _ = 3 * (4 + c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) := by ring
    _ ≤ 3 * (4 * Real.exp c₁) * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4c1 (by norm_num)) hExpProdNN
    _ = 12 * Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
        have hE : Real.exp c₁ * (Real.exp (-d + 1 + c₁ + c₂) * Real.exp (4 + c₁) * Real.exp (4 + c₂)) = Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (2 * c₂) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination 12 * hE
    _ ≤ 12 * Real.exp 9 * Real.exp (-d) * Real.exp (3 * c₁) * Real.exp (3 * c₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₂.card])) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _))

private lemma sum_bdry_single_le (L : Fin 4 → ℕ) (p : Plaq4D' L) {β : ℝ} (hW : InGapWindow β) :
    ∑ C ∈ bdryClusters4D (plaq4DEdges p), (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ (2 : ℝ) ^ 25 := by
  have hF : ((plaq4DEdges p).biUnion incidentPlaqs4D).card ≤ 24 :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp [card_plaq4DEdges])
  exact (sum_bdryClusters_exp3_le L (plaq4DEdges p) hW.1.le (by linarith [hW.2])).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF) (by norm_num)).trans_eq (by rw [← pow_succ']))

private lemma sum_bdry_prod_le (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) {β : ℝ} (hW : InGapWindow β) :
    ∑ x ∈ bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂),
      ((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) * ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ))) ≤ (2 : ℝ) ^ 50 := by
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
  exact (mul_le_mul (sum_bdry_single_le L p₁ hW) (sum_bdry_single_le L p₂ hW) (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (pow_nonneg (by norm_num) 25)).trans_eq (by rw [← pow_add])

private lemma connPlaqCorr4D_term1_le {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ C ∈ (bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂)).filter (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)),
      (obsClusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ) * polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤
      (2 : ℝ) ^ 49 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le; have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hKP := (koteckyPreissDecayCond_u1_4d L hβ hW.2).toKoteckyPreissCond
  have hB12 : (plaq4DEdges p₁ ∪ plaq4DEdges p₂).card ≤ 8 := (Finset.card_union_le _ _).trans (by rw [card_plaq4DEdges, card_plaq4DEdges])
  have hF12 : ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).biUnion incidentPlaqs4D).card ≤ 48 := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hS12 : ∑ C ∈ bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂), (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤ (2 : ℝ) ^ 49 :=
    (sum_bdryClusters_exp3_le L _ hβ (by linarith [hW.2])).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hF12) (by norm_num)).trans_eq (by rw [← pow_succ']))
  have hf12_1 : ∀ U, |plaqObs4D p₁ U * plaqObs4D p₂ U| ≤ 1 := fun U => by rw [abs_mul]; exact (mul_le_mul (abs_plaqObs4D_le_one p₁ U) (abs_plaqObs4D_le_one p₂ U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hE9d : 0 ≤ Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hEach : ∀ C ∈ (bdryClusters4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂)).filter (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D (plaq4DEdges p₁) C) (bdryComponent4D (plaq4DEdges p₂) C)),
      ‖(obsClusterInt4D (fun U => plaqObs4D p₁ U * plaqObs4D p₂ U) β C : ℂ) * polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤
        (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * ((Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ))) := fun C hC => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hI := abs_obsClusterInt4D_le ((continuous_plaqObs4D p₁).mul (continuous_plaqObs4D p₂)) hf12_1 hβ C
    have hB12R : ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).card : ℝ) ≤ 8 := by exact_mod_cast hB12
    have hR : ‖polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) C‖ ≤ Real.exp (8 + (C.card : ℝ)) := (forbidden_ratio_le_exp L _ C hKP).trans (Real.exp_le_exp.mpr (by linarith))
    have hD : (plaqDist4D p₁ p₂ : ℝ) ≤ (C.card : ℝ) + 1 := by exact_mod_cast bridging_dist_le_card_add_one (Finset.mem_filter.mp hC).2
    have hExp : Real.exp (8 + (C.card : ℝ)) ≤ (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * Real.exp (3 * (C.card : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
    exact (mul_le_mul hI (hR.trans hExp) (norm_nonneg _) (pow_nonneg he2β _)).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg hE9d (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hS12 hE9d).trans_eq (by ring))

private lemma connPlaqCorr4D_term2_le {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
      (obsClusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (obsClusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
        (polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (x.1 ∪ x.2) - polyRatio L β (plaq4DEdges p₁) x.1 * polyRatio L β (plaq4DEdges p₂) x.2)‖ ≤
      12 * (2 : ℝ) ^ 50 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le; have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hDecay := koteckyPreissDecayCond_u1_4d L hβ hW.2
  have h12nn : 0 ≤ 12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hEach : ∀ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
      ‖(obsClusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (obsClusterInt4D (plaqObs4D p₂) β x.2 : ℂ) *
        (polyRatio L β (plaq4DEdges p₁ ∪ plaq4DEdges p₂) (x.1 ∪ x.2) - polyRatio L β (plaq4DEdges p₁) x.1 * polyRatio L β (plaq4DEdges p₂) x.2)‖ ≤
      (12 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) * ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hC₁, hC₂⟩
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le (continuous_plaqObs4D p₁) (abs_plaqObs4D_le_one p₁) hβ x.1)
        (abs_obsClusterInt4D_le (continuous_plaqObs4D p₂) (abs_plaqObs4D_le_one p₂) hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
      (decoupled_polyRatio_diff_le L p₁ p₂ hDecay hC₁ hC₂) (norm_nonneg _) (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg h12nn (mul_nonneg (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_prod_le L p₁ p₂ hW) h12nn).trans_eq (by ring))

private lemma connPlaqCorr4D_term3_le {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    ‖∑ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
      (obsClusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (obsClusterInt4D (plaqObs4D p₂) β x.2 : ℂ) * (polyRatio L β (plaq4DEdges p₁) x.1 * polyRatio L β (plaq4DEdges p₂) x.2)‖ ≤
      (2 : ℝ) ^ 50 * Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := by
  have hβ : 0 ≤ β := hW.1.le; have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  have hKP := (koteckyPreissDecayCond_u1_4d L hβ hW.2).toKoteckyPreissCond
  have hE9d : 0 ≤ Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ)) := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hEach : ∀ x ∈ (bdryClusters4D (plaq4DEdges p₁) ×ˢ bdryClusters4D (plaq4DEdges p₂)).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
      ‖(obsClusterInt4D (plaqObs4D p₁) β x.1 : ℂ) * (obsClusterInt4D (plaqObs4D p₂) β x.2 : ℂ) * (polyRatio L β (plaq4DEdges p₁) x.1 * polyRatio L β (plaq4DEdges p₂) x.2)‖ ≤
      (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * (((Real.exp (2 * β) - 1) ^ x.1.card * Real.exp (3 * (x.1.card : ℝ))) * ((Real.exp (2 * β) - 1) ^ x.2.card * Real.exp (3 * (x.2.card : ℝ)))) := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hP, hNot⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hR1 : ‖polyRatio L β (plaq4DEdges p₁) x.1‖ ≤ Real.exp (4 + (x.1.card : ℝ)) := by have h := forbidden_ratio_le_exp L (plaq4DEdges p₁) x.1 hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
    have hR2 : ‖polyRatio L β (plaq4DEdges p₂) x.2‖ ≤ Real.exp (4 + (x.2.card : ℝ)) := by have h := forbidden_ratio_le_exp L (plaq4DEdges p₂) x.2 hKP; rwa [card_plaq4DEdges, Nat.cast_ofNat] at h
    have hD : (plaqDist4D p₁ p₂ : ℝ) ≤ (x.1.card : ℝ) + (x.2.card : ℝ) + 1 := by exact_mod_cast overlapping_dist_le_cards_add_one hC₁ hC₂ hNot
    have hExp : Real.exp (4 + (x.1.card : ℝ)) * Real.exp (4 + (x.2.card : ℝ)) ≤ (Real.exp 9 * Real.exp (-(plaqDist4D p₁ p₂ : ℝ))) * (Real.exp (3 * (x.1.card : ℝ)) * Real.exp (3 * (x.2.card : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) x.1.card, Nat.cast_nonneg (α := ℝ) x.2.card])
    exact (mul_le_mul (mul_le_mul (abs_obsClusterInt4D_le (continuous_plaqObs4D p₁) (abs_plaqObs4D_le_one p₁) hβ x.1)
        (abs_obsClusterInt4D_le (continuous_plaqObs4D p₂) (abs_plaqObs4D_le_one p₂) hβ x.2) (abs_nonneg _) (pow_nonneg he2β _))
      ((mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)).trans hExp) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (pow_nonneg he2β _))).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg hE9d (mul_nonneg (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)) (mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)))))).trans
    (by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_bdry_prod_le L p₁ p₂ hW) hE9d).trans_eq (by ring))

/-- **Volume-Uniform Exponential Decay of Connected Plaquette Correlations (Strong-Coupling Mass Gap)**
for coupled 4D compact `U(1)` Wilson lattice gauge theory across every finite 4D box `L : Fin 4 → ℕ`,
every `β ∈ InGapWindow`, and every pair of plaquettes `p₁, p₂`. -/
theorem connPlaqCorr4D_uniform_exp_decay {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    |connPlaqCorr4D L p₁ p₂ β| ≤ u1GapPrefactor β * Real.exp (-u1MassGapLowerBound β * (plaqDist4D p₁ p₂ : ℝ)) := by
  have hTri : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c => (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)
  have hNorm : |connPlaqCorr4D L p₁ p₂ β| = ‖((connPlaqCorr4D L p₁ p₂ β : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hNorm, connPlaqCorr4D_three_term_decomp]
  have h250 : (2 : ℝ) ^ 50 = 2 * (2 : ℝ) ^ 49 := by rw [← pow_succ']
  refine (hTri _ _ _).trans ((add_le_add (add_le_add (connPlaqCorr4D_term1_le hW L p₁ p₂) (connPlaqCorr4D_term2_le hW L p₁ p₂)) (connPlaqCorr4D_term3_le hW L p₁ p₂)).trans_eq ?_)
  unfold u1GapPrefactor u1MassGapLowerBound; rw [neg_one_mul, h250]; ring

/-- **Euclidean-Time Exponential Decay Corollary** for coupled 4D compact `U(1)` LGT. -/
theorem connPlaqCorr4D_time_exp_decay {β : ℝ} (hW : InGapWindow β) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) :
    |connPlaqCorr4D L p₁ p₂ β| ≤ u1GapPrefactor β * Real.exp (-u1MassGapLowerBound β * (timeDist4D p₁ p₂ : ℝ)) := by
  refine (connPlaqCorr4D_uniform_exp_decay hW L p₁ p₂).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (u1GapPrefactor_pos β).le)
  have hle : (timeDist4D p₁ p₂ : ℝ) ≤ (plaqDist4D p₁ p₂ : ℝ) := by exact_mod_cast timeDist4D_le_plaqDist4D p₁ p₂
  have hm := u1MassGapLowerBound_pos β; nlinarith

end ExponentialDecay

/-! ### 3. Non-Vacuity: Strict Single-Plaquette Variance Positivity -/

section NonVacuity

private lemma singlePlaq_unique' (p : Plaq4D' singlePlaqBox) : p = singlePlaq0 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; fin_cases μ <;> fin_cases ν <;> simp [singlePlaqBox] at hlt hμ hν
  have hv : v = fun _ => 0 := funext fun ρ => Fin.ext (by fin_cases ρ; exact congrArg Fin.val hμ; exact Nat.lt_one_iff.mp (v 1).2; exact Nat.lt_one_iff.mp (v 2).2; exact congrArg Fin.val hν)
  subst hv; rfl

/-- **Non-Vacuity Single-Plaquette Variance Positivity:** on `singlePlaqBox = ![1, 0, 0, 1]`,
for every real coupling `β : ℝ`, `connPlaqCorr4D singlePlaqBox singlePlaq0 singlePlaq0 β > 0`. -/
theorem connPlaqCorr4D_singlePlaq_pos (β : ℝ) : 0 < connPlaqCorr4D singlePlaqBox singlePlaq0 singlePlaq0 β := by
  have hBoltz : ∀ U : Config4D singlePlaqBox, boltzmann4D β U = u1Weight β (plaqAngle4D U singlePlaq0) := fun U => by
    unfold boltzmann4D
    rw [show (Finset.univ : Finset (Plaq4D' singlePlaqBox)) = {singlePlaq0} from Finset.ext fun p => ⟨fun _ => Finset.mem_singleton.mpr (singlePlaq_unique' p), fun _ => Finset.mem_univ _⟩, Finset.prod_singleton]
  have hZ : U1D4Strong.partitionFn4D singlePlaqBox β = ∫ θ, u1Weight β θ ∂u1HaarMeasure := by
    unfold U1D4Strong.partitionFn4D; simp_rw [hBoltz]; exact integral_plaqAngle_singlePlaq (E := ℝ) (u1Weight β) (continuous_u1Weight β)
  have hZpos : 0 < ∫ θ, u1Weight β θ ∂u1HaarMeasure := by rw [← hZ]; exact partitionFn4D_pos singlePlaqBox β
  set μ := plaqExpect4D singlePlaqBox singlePlaq0 β
  have hE1 : ∫ θ, u1Cos θ * u1Weight β θ ∂u1HaarMeasure = μ * ∫ θ, u1Weight β θ ∂u1HaarMeasure := by
    have h := integral_plaqAngle_singlePlaq (E := ℝ) (fun θ => u1Cos θ * u1Weight β θ) (continuous_u1Cos.mul (continuous_u1Weight β))
    have hμ : μ = (∫ θ, u1Cos θ * u1Weight β θ ∂u1HaarMeasure) / (∫ θ, u1Weight β θ ∂u1HaarMeasure) := by
      unfold μ plaqExpect4D plaqObs4D; simp_rw [hBoltz]; rw [h, hZ]
    rw [hμ, div_mul_cancel₀ _ hZpos.ne']
  have hE2 : twoPlaqExpect4D singlePlaqBox singlePlaq0 singlePlaq0 β = (∫ θ, (u1Cos θ * u1Cos θ) * u1Weight β θ ∂u1HaarMeasure) / (∫ θ, u1Weight β θ ∂u1HaarMeasure) := by
    unfold twoPlaqExpect4D plaqObs4D; simp_rw [hBoltz]; rw [hZ]
    rw [integral_plaqAngle_singlePlaq (E := ℝ) (fun θ => (u1Cos θ * u1Cos θ) * u1Weight β θ) ((continuous_u1Cos.mul continuous_u1Cos).mul (continuous_u1Weight β))]
  have hVar : connPlaqCorr4D singlePlaqBox singlePlaq0 singlePlaq0 β = (∫ θ, (u1Cos θ - μ) ^ 2 * u1Weight β θ ∂u1HaarMeasure) / (∫ θ, u1Weight β θ ∂u1HaarMeasure) := by
    have hI1 : Integrable (fun θ => (u1Cos θ * u1Cos θ) * u1Weight β θ) u1HaarMeasure :=
      ((continuous_u1Cos.mul continuous_u1Cos).mul (continuous_u1Weight β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun θ => 2 * μ * (u1Cos θ * u1Weight β θ)) u1HaarMeasure :=
      ((continuous_u1Cos.mul (continuous_u1Weight β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (2 * μ)
    have hI3 : Integrable (fun θ => μ ^ 2 * u1Weight β θ) u1HaarMeasure :=
      ((continuous_u1Weight β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (μ ^ 2)
    have hI12 : Integrable (fun θ => (u1Cos θ * u1Cos θ) * u1Weight β θ - 2 * μ * (u1Cos θ * u1Weight β θ)) u1HaarMeasure := hI1.sub hI2
    have hIntEq : ∫ θ, (u1Cos θ - μ) ^ 2 * u1Weight β θ ∂u1HaarMeasure =
        (∫ θ, (u1Cos θ * u1Cos θ) * u1Weight β θ ∂u1HaarMeasure) - 2 * μ * (∫ θ, u1Cos θ * u1Weight β θ ∂u1HaarMeasure) + μ ^ 2 * (∫ θ, u1Weight β θ ∂u1HaarMeasure) := by
      rw [show (fun θ : U1 => (u1Cos θ - μ) ^ 2 * u1Weight β θ) =
          fun θ => ((u1Cos θ * u1Cos θ) * u1Weight β θ - 2 * μ * (u1Cos θ * u1Weight β θ)) + μ ^ 2 * u1Weight β θ from funext fun _ => by ring]
      rw [integral_add hI12 hI3, integral_sub hI1 hI2, integral_const_mul, integral_const_mul]
    rw [hIntEq, hE1, connPlaqCorr4D, hE2]; field_simp [hZpos.ne']; ring
  rw [hVar]; refine div_pos ?_ hZpos
  have hCont : Continuous (fun θ : U1 => (u1Cos θ - μ) ^ 2 * u1Weight β θ) := ((continuous_u1Cos.sub continuous_const).pow 2).mul (continuous_u1Weight β)
  have hNe : ∃ θ₀ : U1, (u1Cos θ₀ - μ) ^ 2 * u1Weight β θ₀ ≠ 0 := by
    by_cases hμ1 : μ = 1
    · refine ⟨(Real.pi : U1), mul_ne_zero (pow_ne_zero 2 ?_) (u1Weight_pos β _).ne'⟩; rw [u1Cos_coe, Real.cos_pi, hμ1]; norm_num
    · refine ⟨((0 : ℝ) : U1), mul_ne_zero (pow_ne_zero 2 ?_) (u1Weight_pos β _).ne'⟩; rw [u1Cos_coe, Real.cos_zero]; exact sub_ne_zero.mpr (Ne.symm hμ1)
  rcases hNe with ⟨θ₀, hθ₀⟩
  exact hCont.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun θ => mul_nonneg (sq_nonneg _) (u1Weight_pos β θ).le) hθ₀

end NonVacuity

end
end EverythingIsALie.LatticeGauge.U1D4Gap
