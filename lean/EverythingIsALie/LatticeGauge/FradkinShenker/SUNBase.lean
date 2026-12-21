/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw

/-!
# 4D `SU(N)` Gauge–Higgs Lattice Theory: Unitary Gauge, `β = 0` String Breaking & `ℤ_N^{(1)}` Dichotomy

Formalizes 4D Euclidean non-Abelian `SU(N)` (`N ≥ 2`, including `SU(3)`) lattice gauge–Higgs
theory on arbitrary finite open boxes `L : Fin 4 → ℕ` with fundamental and dynamical adjoint
`SU(N)` Higgs fields:
1. Local 0-form `SU(N)` gauge invariance (`boltzmannGH4D_gauge_invariant`,
   `boltzmannAdjGH4D_gauge_invariant`), exact **unitary-gauge equivalence**
   (`suN_gaugeHiggs_unitary_gauge`, `suN_adjGaugeHiggs_unitary_gauge`), and `κ = 0` reduction to
   pure 4D `SU(N)` Yang–Mills (`wilsonExpectGH4D_kappa_zero`).
2. Generic product-link tilted probability measures `μProdLink4D` with Fubini factorization and
   exact `β = 0` solvable boundary `wilsonExpectGH4D N L R T hR hT y₀ z₀ 0 κ = (fundEigenvalue N κ)^{2(R+T)}`
   (`N ≥ 2`, `1 ≤ R, T`), yielding exact `β = 0` string breaking (`suN_beta_zero_breaks_area_law`).
3. Flat hyperplane `ℤ_N^{(1)}` 1-form center transformation `hyperplaneCenterFlip4D`: leaves
   `boltzmann4D` and `boltzmannAdjGH4D` identically invariant for all `κ_adj ∈ ℝ`, while
   explicitly breaking `boltzmannGH4D` for every `N ≥ 2`, `0 < L 0`, `κ ≠ 0`.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerSUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (rectLink0 rectLink3)
noncomputable section

private abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Fundamental & Dynamical Adjoint 4D `SU(N)` Gauge–Higgs Models and Unitary Gauge -/

section GaugeHiggsUnitaryGauge
variable {L : Fin 4 → ℕ}

abbrev HiggsConfig4D (N : ℕ) (L : Fin 4 → ℕ) := Site4D L → CompactSU N
def μHiggs4D (N : ℕ) (L : Fin 4 → ℕ) : Measure (HiggsConfig4D N L) := Measure.pi (fun _ : Site4D L => suNHaarMeasure N)
instance instIsProbabilityμHiggs4D (N : ℕ) (L : Fin 4 → ℕ) : IsProbabilityMeasure (μHiggs4D N L) := by unfold μHiggs4D; infer_instance
def linkStart4D (e : Link4D L) : Site4D L := e.2.1
def linkEnd4D (e : Link4D L) : Site4D L := stepSite e.2.1 e.1 e.2.2
/-- Local 0-form `SU(N)` gauge action on site Higgs fields (`V_x ↦ g_x V_x`) and covariant hopping. -/
def higgsGaugeAct4D (N : ℕ) (g : GaugeTransform4D N L) (V : HiggsConfig4D N L) : HiggsConfig4D N L := fun x => g x * V x
def higgsHop4D (N : ℕ) (U : Config4D N L) (V : HiggsConfig4D N L) (e : Link4D L) : CompactSU N :=
  (V (linkStart4D e))⁻¹ * U e * V (linkEnd4D e)
theorem higgsHop4D_gauge_invariant (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L) (V : HiggsConfig4D N L) (e : Link4D L) :
    higgsHop4D N (gaugeAct4D N g U) (higgsGaugeAct4D N g V) e = higgsHop4D N U V e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; simp only [higgsHop4D, gaugeAct4D, higgsGaugeAct4D, linkStart4D, linkEnd4D]; group
lemma higgsHop4D_unitary_gauge (N : ℕ) (V : HiggsConfig4D N L) (U : Config4D N L) (e : Link4D L) :
    higgsHop4D N (gaugeAct4D N V U) V e = U e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; simp only [higgsHop4D, gaugeAct4D, linkStart4D, linkEnd4D]; group
private lemma gaugeAct4D_eq_linkAct (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L) :
    gaugeAct4D N g U = fun e => g (linkStart4D e) * U e * (g (linkEnd4D e))⁻¹ := by funext ⟨μ, ⟨v, hμ⟩⟩; rfl
def gaugeActEquiv4D (N : ℕ) (g : GaugeTransform4D N L) : Config4D N L ≃ᵐ Config4D N L where
  toFun U e := g (linkStart4D e) * U e * (g (linkEnd4D e))⁻¹
  invFun U e := (g (linkStart4D e))⁻¹ * U e * g (linkEnd4D e)
  left_inv U := funext fun e => by group
  right_inv U := funext fun e => by group
  measurable_toFun := measurable_pi_lambda _ fun e =>
    (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e)
  measurable_invFun := measurable_pi_lambda _ fun e =>
    (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e)
lemma gaugeActEquiv4D_apply (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L) :
    gaugeActEquiv4D N g U = gaugeAct4D N g U := (gaugeAct4D_eq_linkAct N g U).symm
lemma measurePreserving_gaugeActEquiv4D (N : ℕ) (g : GaugeTransform4D N L) :
    MeasurePreserving (gaugeActEquiv4D (L := L) N g) (μConfig4D N L) (μConfig4D N L) :=
  measurePreserving_pi _ _ (f := fun (e : Link4D L) (u : CompactSU N) =>
      g (linkStart4D e) * u * (g (linkEnd4D e))⁻¹) fun e =>
    measurePreserving_left_right_mul_suN N (g (linkStart4D e)) (g (linkEnd4D e))⁻¹
/-- Fundamental gauge–Higgs and unitary-gauge Proca Boltzmann weights. -/
def higgsBoltzmann4D (N : ℕ) (κ : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L) : ℝ :=
  ∏ e : Link4D L, linkWeight N κ (higgsHop4D N U V e)
def boltzmannGH4D (N : ℕ) (β κ : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L) : ℝ :=
  boltzmann4D N β U * higgsBoltzmann4D N κ U V
theorem boltzmannGH4D_gauge_invariant (N : ℕ) (β κ : ℝ) (g : GaugeTransform4D N L) (U : Config4D N L) (V : HiggsConfig4D N L) :
    boltzmannGH4D N β κ (gaugeAct4D N g U) (higgsGaugeAct4D N g V) = boltzmannGH4D N β κ U V := by
  simp only [boltzmannGH4D, boltzmann4D_gauge_invariant, higgsBoltzmann4D, higgsHop4D_gauge_invariant]
def procaLinkWeight4D (N : ℕ) (κ : ℝ) (U : Config4D N L) : ℝ := ∏ e : Link4D L, linkWeight N κ (U e)
def boltzmannProca4D (N : ℕ) (β κ : ℝ) (U : Config4D N L) : ℝ := boltzmann4D N β U * procaLinkWeight4D N κ U
lemma continuous_procaLinkWeight4D (N : ℕ) (κ : ℝ) : Continuous (procaLinkWeight4D (L := L) N κ) :=
  continuous_finsetProd _ fun e _ => (continuous_linkWeight N κ).comp (continuous_apply e)
lemma continuous_boltzmannProca4D (N : ℕ) (β κ : ℝ) : Continuous (boltzmannProca4D (L := L) N β κ) :=
  (continuous_boltzmann4D N β).mul (continuous_procaLinkWeight4D N κ)
lemma boltzmannGH4D_unitary_gauge (N : ℕ) (β κ : ℝ) (V : HiggsConfig4D N L) (U : Config4D N L) :
    boltzmannGH4D N β κ (gaugeAct4D N V U) V = boltzmannProca4D N β κ U := by
  simp only [boltzmannGH4D, boltzmannProca4D, boltzmann4D_gauge_invariant, higgsBoltzmann4D, procaLinkWeight4D, higgsHop4D_unitary_gauge]
def partitionFnGH4D (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := ∫ V, (∫ U, boltzmannGH4D N β κ U V ∂(μConfig4D N L)) ∂(μHiggs4D N L)
def partitionFnProca4D (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := ∫ U, boltzmannProca4D N β κ U ∂(μConfig4D N L)
def expectGH4D (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (F : Config4D N L → ℂ) : ℂ :=
  (∫ V, (∫ U, F U * (boltzmannGH4D N β κ U V : ℂ) ∂(μConfig4D N L)) ∂(μHiggs4D N L)) / (partitionFnGH4D N L β κ : ℂ)
def expectProca4D (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (F : Config4D N L → ℂ) : ℂ :=
  (∫ U, F U * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L)) / (partitionFnProca4D N L β κ : ℂ)
def wilsonExpectGH4D (N : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ : ℝ) : ℂ := expectGH4D N L β κ (wilsonLoop4D N hR hT y₀ z₀)
def wilsonExpectProca4D (N : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ : ℝ) : ℂ := expectProca4D N L β κ (wilsonLoop4D N hR hT y₀ z₀)
theorem partitionFnProca4D_pos (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : 0 < partitionFnProca4D N L β κ := by
  let c : ℝ := Real.exp (-|β|) ^ Fintype.card (Plaq4D' L) * Real.exp (-|κ|) ^ Fintype.card (Link4D L)
  have hc_pos : 0 < c := mul_pos (pow_pos (Real.exp_pos _) _) (pow_pos (Real.exp_pos _) _)
  have hlb : ∀ U : Config4D N L, c ≤ boltzmannProca4D N β κ U := fun U =>
    mul_le_mul (by rw [boltzmann4D, ← Finset.card_univ, ← Finset.prod_const]
                   exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => (linkWeight_abs_bounds N β _).1)
      (by rw [procaLinkWeight4D, ← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun e _ => (linkWeight_abs_bounds N κ _).1)
      (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg fun _ _ => (linkWeight_pos N β _).le)
  have hle : c ≤ partitionFnProca4D N L β κ :=
    (by simp : c = ∫ _U, c ∂(μConfig4D N L)) ▸
      integral_mono (integrable_const _) (integrable_of_continuous_config4D (continuous_boltzmannProca4D N β κ)) hlb
  exact lt_of_lt_of_le hc_pos hle
/-- **Exact Unitary-Gauge Equivalence (`∀ N, L, β, κ`):** `Z_GH = Z_Proca` and `⟨F⟩_GH = ⟨F⟩_Proca`. -/
theorem partitionFnGH4D_eq_proca (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : partitionFnGH4D N L β κ = partitionFnProca4D N L β κ := by
  unfold partitionFnGH4D partitionFnProca4D
  have hInner : ∀ V : HiggsConfig4D N L, ∫ U, boltzmannGH4D N β κ U V ∂(μConfig4D N L) = ∫ U, boltzmannProca4D N β κ U ∂(μConfig4D N L) := fun V => by
    rw [← (measurePreserving_gaugeActEquiv4D (L := L) N V).integral_comp' (g := fun U => boltzmannGH4D N β κ U V)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [gaugeActEquiv4D_apply, boltzmannGH4D_unitary_gauge])
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]
theorem expectGH4D_eq_proca (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (F : Config4D N L → ℂ)
    (hInv : ∀ g U, F (gaugeAct4D N g U) = F U) : expectGH4D N L β κ F = expectProca4D N L β κ F := by
  unfold expectGH4D expectProca4D; rw [partitionFnGH4D_eq_proca]
  have hInner : ∀ V : HiggsConfig4D N L,
      ∫ U, F U * (boltzmannGH4D N β κ U V : ℂ) ∂(μConfig4D N L) = ∫ U, F U * (boltzmannProca4D N β κ U : ℂ) ∂(μConfig4D N L) := fun V => by
    rw [← (measurePreserving_gaugeActEquiv4D (L := L) N V).integral_comp' (g := fun U => F U * (boltzmannGH4D N β κ U V : ℂ))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [gaugeActEquiv4D_apply, hInv V U, boltzmannGH4D_unitary_gauge])
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]
theorem suN_gaugeHiggs_unitary_gauge (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) :
    partitionFnGH4D N L β κ = partitionFnProca4D N L β κ ∧ 0 < partitionFnGH4D N L β κ ∧
    ∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
      wilsonExpectGH4D N L R T hR hT y₀ z₀ β κ = wilsonExpectProca4D N L R T hR hT y₀ z₀ β κ :=
  ⟨partitionFnGH4D_eq_proca N L β κ, by rw [partitionFnGH4D_eq_proca]; exact partitionFnProca4D_pos N L β κ,
   fun R T hR hT y₀ z₀ => expectGH4D_eq_proca N L β κ _ (wilsonLoop4D_gauge_invariant N hR hT y₀ z₀)⟩
theorem wilsonExpectGH4D_kappa_zero (N : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) :
    wilsonExpectGH4D N L R T hR hT y₀ z₀ β 0 = wilsonExpect4D N L R T hR hT y₀ z₀ β := by
  rw [(suN_gaugeHiggs_unitary_gauge N L β 0).2.2 R T hR hT y₀ z₀]
  have h1 : ∀ U : Config4D N L, procaLinkWeight4D N 0 U = 1 := fun U => by simp [procaLinkWeight4D, linkWeight_zero]
  simp [wilsonExpectProca4D, expectProca4D, partitionFnProca4D, boltzmannProca4D, h1, wilsonExpect4D, SUND4Coupled.partitionFn4D]

/-- Dynamical adjoint single-link weight `exp((κ_adj / N²) |Tr W|²)` (exact `SU(N)/ℤ_N` character). -/
def adjLinkWeight (N : ℕ) (κ_adj : ℝ) (W : CompactSU N) : ℝ := Real.exp ((κ_adj / ((N : ℝ) ^ 2)) * ‖W.1.trace‖ ^ 2)
lemma adjLinkWeight_pos (N : ℕ) (κ_adj : ℝ) (W : CompactSU N) : 0 < adjLinkWeight N κ_adj W := Real.exp_pos _
lemma continuous_adjLinkWeight (N : ℕ) (κ_adj : ℝ) : Continuous (adjLinkWeight N κ_adj) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_norm.comp (continuous_suN_trace N)).pow 2))
lemma norm_suN_trace_le (N : ℕ) (W : CompactSU N) : ‖W.1.trace‖ ≤ (N : ℝ) := by
  rw [Matrix.trace]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N W i i).trans_eq (by simp))
lemma adjLinkWeight_abs_bounds (N : ℕ) (κ_adj : ℝ) (W : CompactSU N) :
    Real.exp (-|κ_adj|) ≤ adjLinkWeight N κ_adj W ∧ adjLinkWeight N κ_adj W ≤ Real.exp |κ_adj| := by
  have habs : |(κ_adj / ((N : ℝ) ^ 2)) * ‖W.1.trace‖ ^ 2| ≤ |κ_adj| := by
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (sq_nonneg ‖W.1.trace‖)]
    by_cases hN : N = 0; (simp [hN])
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) 2
    have hsq : ‖W.1.trace‖ ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith [norm_nonneg W.1.trace, norm_suN_trace_le N W]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (div_mul_cancel₀ _ hNpos.ne')
  rw [abs_le] at habs; exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
def adjLinkPartition (N : ℕ) (κ_adj : ℝ) : ℝ := ∫ W, adjLinkWeight N κ_adj W ∂(suNHaarMeasure N)
lemma adjLinkPartition_pos (N : ℕ) (κ_adj : ℝ) : 0 < adjLinkPartition N κ_adj := by
  have hint := (continuous_adjLinkWeight N κ_adj).integrable_of_hasCompactSupport (μ := suNHaarMeasure N) (HasCompactSupport.of_compactSpace _)
  have hle : Real.exp (-|κ_adj|) ≤ adjLinkPartition N κ_adj :=
    (by simp : Real.exp (-|κ_adj|) = ∫ _W, Real.exp (-|κ_adj|) ∂(suNHaarMeasure N)) ▸
      integral_mono (integrable_const _) hint fun W => (adjLinkWeight_abs_bounds N κ_adj W).1
  exact lt_of_lt_of_le (Real.exp_pos _) hle
def adjHiggsBoltzmann4D (N : ℕ) (κ_adj : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L) : ℝ :=
  ∏ e : Link4D L, adjLinkWeight N κ_adj (higgsHop4D N U V e)
def boltzmannAdjGH4D (N : ℕ) (β κ_adj : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L) : ℝ :=
  boltzmann4D N β U * adjHiggsBoltzmann4D N κ_adj U V
def adjProcaLinkWeight4D (N : ℕ) (κ_adj : ℝ) (U : Config4D N L) : ℝ := ∏ e : Link4D L, adjLinkWeight N κ_adj (U e)
def boltzmannAdjProca4D (N : ℕ) (β κ_adj : ℝ) (U : Config4D N L) : ℝ := boltzmann4D N β U * adjProcaLinkWeight4D N κ_adj U
theorem boltzmannAdjGH4D_gauge_invariant (N : ℕ) (β κ_adj : ℝ) (g : GaugeTransform4D N L) (U : Config4D N L) (V : HiggsConfig4D N L) :
    boltzmannAdjGH4D N β κ_adj (gaugeAct4D N g U) (higgsGaugeAct4D N g V) = boltzmannAdjGH4D N β κ_adj U V := by
  simp only [boltzmannAdjGH4D, boltzmann4D_gauge_invariant, adjHiggsBoltzmann4D, higgsHop4D_gauge_invariant]
lemma boltzmannAdjGH4D_unitary_gauge (N : ℕ) (β κ_adj : ℝ) (V : HiggsConfig4D N L) (U : Config4D N L) :
    boltzmannAdjGH4D N β κ_adj (gaugeAct4D N V U) V = boltzmannAdjProca4D N β κ_adj U := by
  simp only [boltzmannAdjGH4D, boltzmannAdjProca4D, boltzmann4D_gauge_invariant, adjHiggsBoltzmann4D, adjProcaLinkWeight4D, higgsHop4D_unitary_gauge]
def partitionFnAdjGH4D (N : ℕ) (L : Fin 4 → ℕ) (β κ_adj : ℝ) : ℝ := ∫ V, (∫ U, boltzmannAdjGH4D N β κ_adj U V ∂(μConfig4D N L)) ∂(μHiggs4D N L)
def partitionFnAdjProca4D (N : ℕ) (L : Fin 4 → ℕ) (β κ_adj : ℝ) : ℝ := ∫ U, boltzmannAdjProca4D N β κ_adj U ∂(μConfig4D N L)
def wilsonExpectAdjGH4D (N : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ_adj : ℝ) : ℂ :=
  (∫ V, (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannAdjGH4D N β κ_adj U V : ℂ) ∂(μConfig4D N L)) ∂(μHiggs4D N L)) / (partitionFnAdjGH4D N L β κ_adj : ℂ)
def wilsonExpectAdjProca4D (N : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ_adj : ℝ) : ℂ :=
  (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannAdjProca4D N β κ_adj U : ℂ) ∂(μConfig4D N L)) / (partitionFnAdjProca4D N L β κ_adj : ℂ)
theorem suN_adjGaugeHiggs_unitary_gauge (N : ℕ) (L : Fin 4 → ℕ) (β κ_adj : ℝ) :
    partitionFnAdjGH4D N L β κ_adj = partitionFnAdjProca4D N L β κ_adj ∧
    ∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
      wilsonExpectAdjGH4D N L R T hR hT y₀ z₀ β κ_adj = wilsonExpectAdjProca4D N L R T hR hT y₀ z₀ β κ_adj := by
  have hZ : partitionFnAdjGH4D N L β κ_adj = partitionFnAdjProca4D N L β κ_adj := by
    unfold partitionFnAdjGH4D partitionFnAdjProca4D
    have hInner : ∀ V : HiggsConfig4D N L, ∫ U, boltzmannAdjGH4D N β κ_adj U V ∂(μConfig4D N L) = ∫ U, boltzmannAdjProca4D N β κ_adj U ∂(μConfig4D N L) := fun V => by
      rw [← (measurePreserving_gaugeActEquiv4D (L := L) N V).integral_comp' (g := fun U => boltzmannAdjGH4D N β κ_adj U V)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [gaugeActEquiv4D_apply, boltzmannAdjGH4D_unitary_gauge])
    simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]
  refine ⟨hZ, fun R T hR hT y₀ z₀ => ?_⟩
  unfold wilsonExpectAdjGH4D wilsonExpectAdjProca4D; rw [hZ]
  have hInner : ∀ V : HiggsConfig4D N L, ∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannAdjGH4D N β κ_adj U V : ℂ) ∂(μConfig4D N L) =
      ∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannAdjProca4D N β κ_adj U : ℂ) ∂(μConfig4D N L) := fun V => by
    rw [← (measurePreserving_gaugeActEquiv4D (L := L) N V).integral_comp' (g := fun U => wilsonLoop4D N hR hT y₀ z₀ U * (boltzmannAdjGH4D N β κ_adj U V : ℂ))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [gaugeActEquiv4D_apply, wilsonLoop4D_gauge_invariant, boltzmannAdjGH4D_unitary_gauge])
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]

end GaugeHiggsUnitaryGauge

/-! ### 2. Tilted Product-Link Probability Measures & Exact `β = 0` String Breaking -/

section TiltedProductMeasure
variable {L : Fin 4 → ℕ}

def densityLinkMeasure (N : ℕ) (w : CompactSU N → ℝ) (Z : ℝ) : Measure (CompactSU N) :=
  (suNHaarMeasure N).withDensity (fun u => ENNReal.ofReal (w u / Z))
def tiltedLinkMeasure (N : ℕ) (κ : ℝ) : Measure (CompactSU N) := densityLinkMeasure N (linkWeight N κ) (linkPartition N κ)
def adjTiltedLinkMeasure (N : ℕ) (κ_adj : ℝ) : Measure (CompactSU N) := densityLinkMeasure N (adjLinkWeight N κ_adj) (adjLinkPartition N κ_adj)
def μProdLink4D (N : ℕ) (L : Fin 4 → ℕ) (ν : Measure (CompactSU N)) : Measure (Config4D N L) := Measure.pi (fun _ : Link4D L => ν)
lemma isProbabilityMeasure_densityLinkMeasure {N : ℕ} {w : CompactSU N → ℝ} {Z : ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u) (hZ_eq : ∫ u, w u ∂(suNHaarMeasure N) = Z) (hZ_pos : 0 < Z) :
    IsProbabilityMeasure (densityLinkMeasure N w Z) := by
  refine ⟨?_⟩; rw [densityLinkMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun u => w u / Z) (suNHaarMeasure N) := (hw_cont.div_const Z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun u => div_nonneg (hw_nn u) hZ_pos.le),
    integral_div, hZ_eq, div_self hZ_pos.ne', ENNReal.ofReal_one]
instance instIsProbability_tiltedLinkMeasure (N : ℕ) (κ : ℝ) : IsProbabilityMeasure (tiltedLinkMeasure N κ) :=
  isProbabilityMeasure_densityLinkMeasure (continuous_linkWeight N κ) (fun u => (linkWeight_pos N κ u).le) rfl (linkPartition_pos N κ)
instance instIsProbability_adjTiltedLinkMeasure (N : ℕ) (κ_adj : ℝ) : IsProbabilityMeasure (adjTiltedLinkMeasure N κ_adj) :=
  isProbabilityMeasure_densityLinkMeasure (continuous_adjLinkWeight N κ_adj) (fun u => (adjLinkWeight_pos N κ_adj u).le) rfl (adjLinkPartition_pos N κ_adj)
instance instIsProbability_μProdLink4D (N : ℕ) (L : Fin 4 → ℕ) (ν : Measure (CompactSU N)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μProdLink4D N L ν) := by unfold μProdLink4D; infer_instance
lemma integral_densityLinkMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : CompactSU N → ℝ} {Z : ℝ} (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u) (hZ_pos : 0 < Z) (f : CompactSU N → E) :
    ∫ u, f u ∂(densityLinkMeasure N w Z) = ∫ u, (w u / Z) • f u ∂(suNHaarMeasure N) := by
  have hm : Measurable (fun u => ENNReal.ofReal (w u / Z)) := ENNReal.continuous_ofReal.measurable.comp (hw_cont.div_const Z).measurable
  rw [densityLinkMeasure, integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [ENNReal.toReal_ofReal (div_nonneg (hw_nn u) hZ_pos.le)])

lemma μProdLink4D_densityLinkMeasure_eq {N : ℕ} {w : CompactSU N → ℝ} {Z : ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u) (hZ_eq : ∫ u, w u ∂(suNHaarMeasure N) = Z) (hZ_pos : 0 < Z) :
    μProdLink4D N L (densityLinkMeasure N w Z) =
      (μConfig4D N L).withDensity (fun U => ENNReal.ofReal ((∏ e : Link4D L, w (U e)) / Z ^ Fintype.card (Link4D L))) := by
  have _ : IsProbabilityMeasure (densityLinkMeasure N w Z) := isProbabilityMeasure_densityLinkMeasure hw_cont hw_nn hZ_eq hZ_pos
  unfold μProdLink4D
  refine Measure.pi_eq (μ := fun _ : Link4D L => densityLinkMeasure N w Z) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hprodR : ∀ U : Config4D N L,
      (Set.univ.pi s).indicator (fun U => (∏ e : Link4D L, w (U e)) / Z ^ Fintype.card (Link4D L)) U =
        ∏ e : Link4D L, (s e).indicator (fun u => w u / Z) (U e) := fun U => by
    by_cases hU : U ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hU, show (∏ e : Link4D L, w (U e)) / Z ^ Fintype.card (Link4D L) = ∏ e : Link4D L, (w (U e) / Z) by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_congr rfl fun e _ => (Set.indicator_of_mem (hU e (Set.mem_univ e)) (fun u => w u / Z)).symm
    · rw [Set.indicator_of_notMem hU]
      have hEx : ∃ e : Link4D L, U e ∉ s e := by by_contra hAll; push Not at hAll; exact hU fun e _ => hAll e
      rcases hEx with ⟨e₀, he₀⟩; exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (Set.indicator_of_notMem he₀ (fun u => w u / Z))).symm
  have hnn1 : ∀ (e : Link4D L) (u : CompactSU N), 0 ≤ (s e).indicator (fun u => w u / Z) u := fun e u =>
    Set.indicator_nonneg (fun _ _ => div_nonneg (hw_nn _) hZ_pos.le) u
  have hInd : ∀ U : Config4D N L, (Set.univ.pi s).indicator (fun U => ENNReal.ofReal ((∏ e : Link4D L, w (U e)) / Z ^ Fintype.card (Link4D L))) U =
      ENNReal.ofReal (∏ e : Link4D L, (s e).indicator (fun u => w u / Z) (U e)) := fun U => by rw [← hprodR U]; by_cases hU : U ∈ Set.univ.pi s <;> simp [hU]
  have hint : Integrable (fun U : Config4D N L => ∏ e : Link4D L, (s e).indicator (fun u => w u / Z) (U e)) (μConfig4D N L) :=
    Integrable.fintype_prod (μ := fun _ : Link4D L => suNHaarMeasure N) fun e =>
      ((hw_cont.div_const Z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs e)
  simp_rw [hInd]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun U => Finset.prod_nonneg fun e _ => hnn1 e (U e)),
    μConfig4D, integral_fintype_prod_eq_prod (μ := fun _ : Link4D L => suNHaarMeasure N) (fun e u => (s e).indicator (fun u => w u / Z) u),
    ENNReal.ofReal_prod_of_nonneg fun e _ => integral_nonneg fun u => hnn1 e u]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (((hw_cont.div_const Z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs e))
    (Filter.Eventually.of_forall fun u => hnn1 e u), densityLinkMeasure, withDensity_apply _ (hs e), ← lintegral_indicator (hs e)]
  exact lintegral_congr fun u => by by_cases hu : u ∈ s e <;> simp [hu]
lemma integral_μProdLink4D_density_eq {N : ℕ} {w : CompactSU N → ℝ} (Z : ℝ)
    (hw_cont : Continuous w) (hw_nn : ∀ u, 0 ≤ w u) (hZ_eq : ∫ u, w u ∂(suNHaarMeasure N) = Z)
    (hZ_pos : 0 < Z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Config4D N L → E) :
    ∫ U, F U ∂(μProdLink4D N L (densityLinkMeasure N w Z)) =
      (Z ^ Fintype.card (Link4D L))⁻¹ • ∫ U, (∏ e : Link4D L, w (U e)) • F U ∂(μConfig4D N L) := by
  have hm : Measurable (fun U : Config4D N L => ENNReal.ofReal ((∏ e : Link4D L, w (U e)) / Z ^ Fintype.card (Link4D L))) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_finsetProd _ fun e _ => hw_cont.comp (continuous_apply e)).div_const _).measurable
  rw [μProdLink4D_densityLinkMeasure_eq hw_cont hw_nn hZ_eq hZ_pos,
    integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (div_nonneg (Finset.prod_nonneg fun e _ => hw_nn (U e)) (pow_nonneg hZ_pos.le _)), div_eq_inv_mul, mul_smul]
theorem integral_mul_of_disjoint_linkDeps_prod {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    {𝕜 : Type*} [RCLike 𝕜] (E : Finset (Link4D L)) {f g : Config4D N L → 𝕜}
    (hfE : ∀ U V : Config4D N L, (∀ e ∈ E, U e = V e) → f U = f V)
    (hgE : ∀ U V : Config4D N L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μProdLink4D N L ν) = (∫ U, f U ∂(μProdLink4D N L ν)) * (∫ U, g U ∂(μProdLink4D N L ν)) := by
  let p : Link4D L → Prop := fun l => l ∈ E; let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU N) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => ν) p
  let f₁ : (Subtype p → CompactSU N) → 𝕜 := fun u => f (e.symm (u, fun _ => 1))
  let g₂ : ({i : Link4D L // ¬ p i} → CompactSU N) → 𝕜 := fun v => g (e.symm (fun _ => 1, v))
  have hf_eq : ∀ U : Config4D N L, f U = f₁ (e U).1 := fun U => hfE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p l from hl)] at h ⊢
  have hg_eq : ∀ U : Config4D N L, g U = g₂ (e U).2 := fun U => hgE U _ fun l hl => by
    have h := congrFun (e.symm_apply_apply U) l
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬ p l from hl)] at h ⊢
  have hfg := hmp.integral_comp' (g := fun z => f₁ z.1 * g₂ z.2); rw [integral_prod_mul] at hfg
  have hfI := hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : 𝕜)) z.2)
  rw [integral_prod_mul f₁ (fun _ => (1 : 𝕜))] at hfI; simp only [integral_const, probReal_univ, one_smul, mul_one] at hfI
  have hgI := hmp.integral_comp' (g := fun z => (fun _ => (1 : 𝕜)) z.1 * g₂ z.2)
  rw [integral_prod_mul (fun _ => (1 : 𝕜)) g₂] at hgI; simp only [integral_const, probReal_univ, one_smul, one_mul] at hgI
  unfold μProdLink4D
  rw [integral_congr_ae (Filter.Eventually.of_forall fun U => by rw [hf_eq U, hg_eq U]), hfg,
    integral_congr_ae (Filter.Eventually.of_forall fun U => hf_eq U), hfI,
    integral_congr_ae (Filter.Eventually.of_forall fun U => hg_eq U), hgI]
lemma integral_prod_of_pairwise_disjoint_linkDeps_prod {N : ℕ} {ν : Measure (CompactSU N)} [IsProbabilityMeasure ν]
    {ι : Type*} [DecidableEq ι] (Γ : Finset ι) (E : ι → Finset (Link4D L)) (F : ι → Config4D N L → ℝ)
    (hDep : ∀ i ∈ Γ, ∀ U V : Config4D N L, (∀ e ∈ E i, U e = V e) → F i U = F i V)
    (hDisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (E i) (E j)) :
    ∫ U, (∏ i ∈ Γ, F i U) ∂(μProdLink4D N L ν) = ∏ i ∈ Γ, ∫ U, F i U ∂(μProdLink4D N L ν) := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a Γ ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_linkDeps_prod (E a) (hDep a (Finset.mem_insert_self a Γ)) fun U V hUV =>
      Finset.prod_congr rfl fun j hj => hDep j (Finset.mem_insert_of_mem hj) U V fun e he =>
        hUV e (Finset.disjoint_right.mp (hDisj a (Finset.mem_insert_self a Γ) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) he),
      ih (fun i hi => hDep i (Finset.mem_insert_of_mem hi)) (fun i hi j hj => hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
lemma integral_tiltedLink_entry {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) (i j : Fin N) :
    ∫ u : CompactSU N, u.1 i j ∂(tiltedLinkMeasure N κ) = (fundEigenvalue N κ : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  rw [tiltedLinkMeasure, integral_densityLinkMeasure (continuous_linkWeight N κ) (fun u => (linkWeight_pos N κ u).le) (linkPartition_pos N κ)]
  rw [show (fun u : CompactSU N => (linkWeight N κ u / linkPartition N κ) • u.1 i j) =
      fun u => (linkKernel N κ 1 u : ℂ) * u.1 i j from funext fun u => by unfold linkKernel; rw [one_mul, linkWeight_inv, Complex.real_smul]]
  exact linkTransfer_fund_entry hN κ 1 i j
lemma integral_tiltedLink_inv_entry {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) (i j : Fin N) :
    ∫ u : CompactSU N, u⁻¹.1 i j ∂(tiltedLinkMeasure N κ) = (fundEigenvalue N κ : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  rw [tiltedLinkMeasure, integral_densityLinkMeasure (continuous_linkWeight N κ) (fun u => (linkWeight_pos N κ u).le) (linkPartition_pos N κ)]
  rw [show (fun u : CompactSU N => (linkWeight N κ u / linkPartition N κ) • u⁻¹.1 i j) =
      fun u => (linkKernel N κ 1 u : ℂ) * u⁻¹.1 i j from funext fun u => by unfold linkKernel; rw [one_mul, linkWeight_inv, Complex.real_smul]]
  simpa using linkTransfer_fund_inv_entry hN κ 1 i j
lemma integral_singleLink_tilted {N : ℕ} (L : Fin 4 → ℕ) (κ : ℝ) (e₀ : Link4D L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : CompactSU N → E} (hf : Continuous f) :
    ∫ U, f (U e₀) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) = ∫ u, f u ∂(tiltedLinkMeasure N κ) := by
  have hmp := measurePreserving_eval (fun _ : Link4D L => tiltedLinkMeasure N κ) e₀
  calc ∫ U, f (U e₀) ∂(μProdLink4D N L (tiltedLinkMeasure N κ))
      = ∫ u, f u ∂(Measure.map (Function.eval e₀) (Measure.pi fun _ : Link4D L => tiltedLinkMeasure N κ)) :=
        (integral_map (measurable_pi_apply e₀).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ u, f u ∂(tiltedLinkMeasure N κ) := by rw [hmp.map_eq]

def orientedLinkMat {N : ℕ} (U : Config4D N L) (s : Link4D L × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if s.2 then (U s.1).1 else (U s.1)⁻¹.1
def orientedListProd {N : ℕ} (U : Config4D N L) : List (Link4D L × Bool) → Matrix (Fin N) (Fin N) ℂ
  | [] => 1
  | a :: rest => orientedLinkMat U a * orientedListProd U rest
lemma continuous_orientedLinkMat (N : ℕ) (s : Link4D L × Bool) (i j : Fin N) :
    Continuous (fun U : Config4D N L => orientedLinkMat U s i j) := by
  unfold orientedLinkMat; split_ifs
  · exact (continuous_suN_entry N i j).comp (continuous_apply s.1)
  · exact ((continuous_suN_entry N i j).comp continuous_inv).comp (continuous_apply s.1)
lemma continuous_orientedListProd (N : ℕ) :
    ∀ (ls : List (Link4D L × Bool)) (i j : Fin N), Continuous (fun U : Config4D N L => orientedListProd U ls i j)
  | [], _, _ => continuous_const
  | a :: rest, i, j => by
    simp only [orientedListProd, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (continuous_orientedLinkMat N a i k).mul (continuous_orientedListProd N rest k j)
lemma orientedListProd_append {N : ℕ} (U : Config4D N L) :
    ∀ (l₁ l₂ : List (Link4D L × Bool)), orientedListProd U (l₁ ++ l₂) = orientedListProd U l₁ * orientedListProd U l₂
  | [], _ => by simp [orientedListProd]
  | a :: rest, l₂ => by simp [orientedListProd, orientedListProd_append U rest l₂, Matrix.mul_assoc]
lemma orientedListProd_eq_of_eq_on {N : ℕ} {U V : Config4D N L} :
    ∀ {ls : List (Link4D L × Bool)}, (∀ s ∈ ls, U s.1 = V s.1) → orientedListProd U ls = orientedListProd V ls
  | [], _ => rfl
  | a :: rest, h => by
    simp only [orientedListProd, orientedLinkMat, h a (List.mem_cons_self ..),
      orientedListProd_eq_of_eq_on (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem integral_orientedListProd_tilted {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) :
    ∀ (ls : List (Link4D L × Bool)), (ls.map Prod.fst).Nodup → ∀ i j : Fin N,
      ∫ U, orientedListProd U ls i j ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
        ((fundEigenvalue N κ : ℂ) ^ ls.length) * (1 : Matrix (Fin N) (Fin N) ℂ) i j
  | [], _, i, j => by simp [orientedListProd]
  | a :: rest, hnd, i, j => by
    rcases List.nodup_cons.mp hnd with ⟨haNot, hndRest⟩
    have hsum : (fun U : Config4D N L => orientedListProd U (a :: rest) i j) =
        fun U => ∑ k : Fin N, orientedLinkMat U a i k * orientedListProd U rest k j :=
      funext fun U => by simp only [orientedListProd, Matrix.mul_apply]
    rw [hsum, integral_finsetSum Finset.univ (f := fun k U => orientedLinkMat U a i k * orientedListProd U rest k j) fun k _ =>
      ((continuous_orientedLinkMat N a i k).mul (continuous_orientedListProd N rest k j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hTerm : ∀ k : Fin N,
        ∫ U, orientedLinkMat U a i k * orientedListProd U rest k j ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
          ((fundEigenvalue N κ : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) i k) *
            (((fundEigenvalue N κ : ℂ) ^ rest.length) * (1 : Matrix (Fin N) (Fin N) ℂ) k j) := fun k => by
      rw [integral_mul_of_disjoint_linkDeps_prod ({a.1} : Finset (Link4D L))
        (fun U V hUV => by simp [orientedLinkMat, hUV a.1 (Finset.mem_singleton_self a.1)])
        (fun U V hUV => congrFun (congrFun (orientedListProd_eq_of_eq_on fun s hs =>
          hUV s.1 (by simp only [Finset.mem_singleton]; intro hEq; exact haNot (hEq ▸ List.mem_map_of_mem hs))) k) j),
        integral_orientedListProd_tilted hN κ rest hndRest k j]
      congr 1; cases hb : a.2
      · simp only [orientedLinkMat, hb, Bool.false_eq_true, ↓reduceIte]
        rw [integral_singleLink_tilted (f := fun u : CompactSU N => u⁻¹.1 i k) L κ a.1
            ((continuous_suN_entry N i k).comp continuous_inv), integral_tiltedLink_inv_entry hN κ i k]
      · simp only [orientedLinkMat, hb, ↓reduceIte]
        rw [integral_singleLink_tilted (f := fun u : CompactSU N => u.1 i k) L κ a.1
            (continuous_suN_entry N i k), integral_tiltedLink_entry hN κ i k]
    simp_rw [hTerm]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.one_apply, Ne.symm hki]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp only [Matrix.one_apply_eq, mul_one, List.length_cons, pow_succ']; ring

def rectLoopList4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) : List (Link4D L × Bool) :=
  ((List.finRange R).map fun x => (rectLink0 hR y₀ z₀ x 0, true)) ++
  ((List.finRange T).map fun t => (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t, true)) ++
  (((List.finRange R).reverse).map fun x => (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩, false)) ++
  (((List.finRange T).reverse).map fun t => (rectLink3 hT y₀ z₀ 0 t, false))
lemma rectLoopList4D_length {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    (rectLoopList4D hR hT y₀ z₀).length = 2 * (R + T) := by simp [rectLoopList4D]; omega
private lemma prodPath_eq_orientedListProd {N n : ℕ} (U : Config4D N L) (f : Fin n → Link4D L) :
    (prodPath (fun i => U (f i))).1 = orientedListProd U ((List.finRange n).map fun i => (f i, true)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodPath_succ, List.finRange_succ, List.map_cons, orientedListProd, List.map_map]
    change (U (f 0)).1 * (prodPath (fun i : Fin n => U (f i.succ))).1 = _; rw [ih (fun i => f i.succ)]; rfl
private lemma prodPath_inv_eq_orientedListProd {N n : ℕ} (U : Config4D N L) (f : Fin n → Link4D L) :
    (prodPath (fun i => U (f i)))⁻¹.1 = orientedListProd U (((List.finRange n).reverse).map fun i => (f i, false)) := by
  induction n with
  | zero => simp [prodPath_zero, orientedListProd]
  | succ n ih =>
    rw [prodPath_succ, mul_inv_rev, List.finRange_succ, List.reverse_cons, List.map_append,
      List.map_singleton, orientedListProd_append, List.map_reverse, List.map_map]
    change (prodPath (fun i : Fin n => U (f i.succ)))⁻¹.1 * (U (f 0))⁻¹.1 = _
    rw [ih (fun i => f i.succ)]; simp [orientedListProd, orientedLinkMat, List.map_reverse]; rfl
theorem rectLoopHol4D_eq_orientedListProd (N : ℕ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D N L) :
    (rectLoopHol4D N hR hT y₀ z₀ U).1 = orientedListProd U (rectLoopList4D hR hT y₀ z₀) := by
  unfold rectLoopHol4D rectLoopList4D
  simp only [orientedListProd_append, ← prodPath_eq_orientedListProd, ← prodPath_inv_eq_orientedListProd]; rfl
lemma rectLoopList4D_links_nodup {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ((rectLoopList4D hR hT y₀ z₀).map Prod.fst).Nodup := by
  have h0_inj : ∀ t, Function.Injective (fun x : Fin R => rectLink0 hR y₀ z₀ x t) := fun t x₁ x₂ h =>
    Fin.ext (by simpa [rectLink0, SU2D4Coupled.site03] using congrArg (fun e : Link4D L => (e.2.1 0).1) h)
  have h3_inj : ∀ x, Function.Injective (fun t : Fin T => rectLink3 hT y₀ z₀ x t) := fun x t₁ t₂ h =>
    Fin.ext (by simpa [rectLink3, SU2D4Coupled.site03] using congrArg (fun e : Link4D L => (e.2.1 3).1) h)
  simp only [rectLoopList4D, List.map_append, List.map_map, Function.comp_def]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨(List.nodup_finRange R).map (h0_inj 0), (List.nodup_finRange T).map (h3_inj _), ?_⟩,
    (List.nodup_reverse.mpr (List.nodup_finRange R)).map (h0_inj _), ?_⟩,
    (List.nodup_reverse.mpr (List.nodup_finRange T)).map (h3_inj 0), ?_⟩
  · intro a ha b hb hEq; rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; rcases List.mem_map.mp hb with ⟨t, _, rfl⟩
    exact absurd (congrArg Sigma.fst hEq) (by simp [rectLink0, rectLink3])
  · intro a ha b hb hEq; rcases List.mem_map.mp hb with ⟨x₂, _, rfl⟩
    rcases List.mem_append.mp ha with ha1 | ha2
    · rcases List.mem_map.mp ha1 with ⟨x₁, _, rfl⟩
      have h3 := congrArg (fun e : Link4D L => (e.2.1 3).1) hEq; simp [rectLink0, SU2D4Coupled.site03] at h3; omega
    · rcases List.mem_map.mp ha2 with ⟨t, _, rfl⟩; exact absurd (congrArg Sigma.fst hEq) (by simp [rectLink0, rectLink3])
  · intro a ha b hb hEq; rcases List.mem_map.mp hb with ⟨t₂, _, rfl⟩
    rcases List.mem_append.mp ha with ha12 | ha3
    · rcases List.mem_append.mp ha12 with ha1 | ha2
      · rcases List.mem_map.mp ha1 with ⟨x, _, rfl⟩; exact absurd (congrArg Sigma.fst hEq) (by simp [rectLink0, rectLink3])
      · rcases List.mem_map.mp ha2 with ⟨t₁, _, rfl⟩
        have h0 := congrArg (fun e : Link4D L => (e.2.1 0).1) hEq; simp [rectLink3, SU2D4Coupled.site03] at h0; omega
    · rcases List.mem_map.mp ha3 with ⟨x, _, rfl⟩; exact absurd (congrArg Sigma.fst hEq) (by simp [rectLink0, rectLink3])

/-- **Exact `β = 0` Solvable Boundary (`∀ N ≥ 2, R ≥ 1, T ≥ 1, κ ∈ ℝ`):**
`⟨W_{R × T}⟩_GH(L, 0, κ) = (fundEigenvalue N κ) ^ (2 * (R + T))`. -/
theorem wilsonExpectGH4D_beta_zero {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ) (R T : ℕ)
    (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (κ : ℝ) :
    wilsonExpectGH4D N L R T hR hT y₀ z₀ 0 κ = ((fundEigenvalue N κ : ℝ) ^ (2 * (R + T)) : ℂ) := by
  rw [(suN_gaugeHiggs_unitary_gauge N L 0 κ).2.2 R T hR hT y₀ z₀]
  have hB0 : ∀ U : Config4D N L, boltzmann4D N 0 U = 1 := fun U => by simp [boltzmann4D, linkWeight_zero]
  have hZ : partitionFnProca4D N L 0 κ = (linkPartition N κ) ^ Fintype.card (Link4D L) := by
    unfold partitionFnProca4D boltzmannProca4D procaLinkWeight4D; simp_rw [hB0, one_mul]
    rw [μConfig4D, integral_fintype_prod_eq_prod (μ := fun _ : Link4D L => suNHaarMeasure N) (fun _ u => linkWeight N κ u)]
    simp [linkPartition]
  have hInt : wilsonExpectProca4D N L R T hR hT y₀ z₀ 0 κ =
      ∫ U, wilsonLoop4D N hR hT y₀ z₀ U ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) := by
    rw [tiltedLinkMeasure, integral_μProdLink4D_density_eq (linkPartition N κ) (continuous_linkWeight N κ)
      (fun u => (linkWeight_pos N κ u).le) rfl (linkPartition_pos N κ)]
    unfold wilsonExpectProca4D expectProca4D boltzmannProca4D; rw [hZ]
    simp_rw [hB0, one_mul, procaLinkWeight4D, Complex.real_smul, mul_comm (wilsonLoop4D N hR hT y₀ z₀ _)]
    rw [div_eq_inv_mul]; simp only [Complex.ofReal_pow, Complex.ofReal_inv]
  rw [hInt]
  have hW : ∀ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U =
      ((1 : ℂ) / (N : ℂ)) * ∑ i : Fin N, orientedListProd U (rectLoopList4D hR hT y₀ z₀) i i := fun U => by
    rw [wilsonLoop4D, rectLoopHol4D_eq_orientedListProd]; rfl
  simp_rw [hW]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (continuous_orientedListProd N _ i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_orientedListProd_tilted hN κ _ (rectLoopList4D_links_nodup hR1 hT1 hR hT y₀ z₀),
    rectLoopList4D_length, Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

theorem breaks_area_law_of_perimeter_lower {F : ∀ (L : Fin 4 → ℕ) (R T : ℕ), R ≤ L 0 → T ≤ L 3 →
    Fin (L 1 + 1) → Fin (L 2 + 1) → ℝ} {c C σ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hC : 0 < C) (hσ : 0 < σ)
    (hPerim : ∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3)
      (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), c ^ (2 * (R + T)) ≤ F L R T hR hT y₀ z₀) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
      (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), M ≤ R → M ≤ T →
      C * Real.exp (-σ * (R * T : ℝ)) < F L R T hR hT y₀ z₀ := by
  set μ : ℝ := -Real.log c; have hμ : 0 < μ := by linarith [Real.log_neg hc0 hc1]
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((4 * μ + 1) / σ); obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.log C)
  refine ⟨max 1 (max M₁ M₂), le_max_left _ _, fun L R T hR hT y₀ z₀ hMR hMT => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hMR
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hMT
  have hRM1 : (M₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMR
  have hTM1 : (M₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMT
  have hRM2 : (M₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMR
  have hTM2 : (M₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMT
  have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hσR : 4 * μ + 1 < σ * (R : ℝ) := by have := (div_lt_iff₀ hσ).mp hM₁; nlinarith
  have hσT : 4 * μ + 1 < σ * (T : ℝ) := by have := (div_lt_iff₀ hσ).mp hM₁; nlinarith
  have hQuad : Real.log C < σ * ((R : ℝ) * (T : ℝ)) - 2 * μ * ((R : ℝ) + (T : ℝ)) := by
    rcases le_total (R : ℝ) (T : ℝ) with hRT | hTR <;> nlinarith
  have hExpEq : c ^ (2 * (R + T)) = Real.exp (-2 * μ * ((R : ℝ) + (T : ℝ))) := by
    rw [show -2 * μ * ((R : ℝ) + (T : ℝ)) = ((2 * (R + T) : ℕ) : ℝ) * Real.log c by simp only [μ]; push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos hc0 _)]
  exact lt_of_lt_of_le (by rw [hExpEq, ← Real.exp_log hC, ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith))
    (hPerim L R T hR1 hT1 hR hT y₀ z₀)

theorem suN_beta_zero_breaks_area_law {N : ℕ} (hN : 2 ≤ N) {κ C σ : ℝ} (hκ : 0 < κ) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
      (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)), M ≤ R → M ≤ T →
      C * Real.exp (-σ * (R * T : ℝ)) < (wilsonExpectGH4D N L R T hR hT y₀ z₀ 0 κ).re := by
  have hbd := fundEigenvalue_bounds hN hκ
  exact breaks_area_law_of_perimeter_lower (F := fun L R T hR hT y₀ z₀ => (wilsonExpectGH4D N L R T hR hT y₀ z₀ 0 κ).re)
    hbd.1 (lt_of_le_of_lt hbd.2.1 hbd.2.2) hC hσ fun L R T hR1 hT1 hR hT y₀ z₀ => by
      rw [wilsonExpectGH4D_beta_zero hN L R T hR1 hT1 hR hT y₀ z₀ κ, ← Complex.ofReal_pow, Complex.ofReal_re]

end TiltedProductMeasure

/-! ### 3. Flat Hyperplane `ℤ_N^{(1)}` 1-Form Center-Symmetry Dichotomy -/

section FlatOneFormDichotomy
variable {L : Fin 4 → ℕ}

def hyperplaneCenterFlip4D (N : ℕ) (hN : 2 ≤ N) (U : Config4D N L) : Config4D N L :=
  fun e => if e.1 = 0 ∧ (e.2.1 0).1 = 0 then suNCenterGen N hN * U e else U e
lemma plaqHol4D_hyperplaneCenterFlip4D {N : ℕ} (hN : 2 ≤ N) (U : Config4D N L) (p : Plaq4D' L) :
    plaqHol4D N (hyperplaneCenterFlip4D N hN U) p = plaqHol4D N U p := by
  have hCancel : ∀ a b c d : CompactSU N, (suNCenterGen N hN * a) * b * (suNCenterGen N hN * c)⁻¹ * d⁻¹ = a * b * c⁻¹ * d⁻¹ := fun a b c d => by
    rw [mul_inv_rev, show (suNCenterGen N hN * a) * b * (c⁻¹ * (suNCenterGen N hN)⁻¹) * d⁻¹ =
      (suNCenterGen N hN * (a * b * c⁻¹)) * (suNCenterGen N hN)⁻¹ * d⁻¹ by group, suNCenterGen_mem_center hN (a * b * c⁻¹)]; group
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  unfold plaqHol4D hyperplaneCenterFlip4D
  dsimp only [SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2, SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4]
  fin_cases μ <;> fin_cases ν <;> simp at hlt ⊢
  · by_cases h : v 0 = 0 <;> simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), h, ↓reduceIte]; exact hCancel _ _ _ _
  · by_cases h : v 0 = 0 <;> simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), h, ↓reduceIte]; exact hCancel _ _ _ _
  · by_cases h : v 0 = 0 <;> simp only [stepSite, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), h, ↓reduceIte]; exact hCancel _ _ _ _
lemma adjLinkWeight_centerGen_mul {N : ℕ} (hN : 2 ≤ N) (κ_adj : ℝ) (u : CompactSU N) :
    adjLinkWeight N κ_adj (suNCenterGen N hN * u) = adjLinkWeight N κ_adj u := by
  unfold adjLinkWeight
  have h1 : ‖suNCenterPhase N‖ = 1 := by
    have hm := congrArg Complex.re (suNCenterPhase_mul_star N)
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hm
    nlinarith [norm_nonneg (suNCenterPhase N)]
  rw [trace_suNCenterGen_mul hN, norm_mul, h1, one_mul]
/-- **Exact `ℤ_N^{(1)}` 1-Form Invariance of Dynamical Adjoint Higgs** for ALL `β, κ_adj ∈ ℝ`. -/
theorem boltzmannAdjGH4D_hyperplaneCenter_invariant {N : ℕ} (hN : 2 ≤ N) (β κ_adj : ℝ) (U : Config4D N L) (V : HiggsConfig4D N L) :
    boltzmannAdjGH4D N β κ_adj (hyperplaneCenterFlip4D N hN U) V = boltzmannAdjGH4D N β κ_adj U V := by
  unfold boltzmannAdjGH4D boltzmann4D adjHiggsBoltzmann4D
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => by rw [plaqHol4D_hyperplaneCenterFlip4D]) (Finset.prod_congr rfl fun e _ => ?_)
  unfold higgsHop4D hyperplaneCenterFlip4D; split_ifs with h
  · rw [show (V (linkStart4D e))⁻¹ * (suNCenterGen N hN * U e) * V (linkEnd4D e) =
        suNCenterGen N hN * ((V (linkStart4D e))⁻¹ * U e * V (linkEnd4D e)) by
      rw [← mul_assoc, ← suNCenterGen_mem_center hN, mul_assoc, mul_assoc, mul_assoc], adjLinkWeight_centerGen_mul hN]
  · rfl
/-- **Explicit `ℤ_N^{(1)}` 1-Form Breaking by Fundamental Higgs** for every `N ≥ 2`, `0 < L 0`, `κ ≠ 0`. -/
theorem boltzmannGH4D_hyperplaneCenter_breaks (L : Fin 4 → ℕ) {N : ℕ} (hN : 2 ≤ N) (h0 : 0 < L 0) (β : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    boltzmannGH4D N β κ (hyperplaneCenterFlip4D (L := L) N hN (fun _ => 1)) (fun _ => 1) ≠
      boltzmannGH4D N β κ (fun _ : Link4D L => 1) (fun _ : Site4D L => 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos : Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
    have hle : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
    have hsin : Real.sin (2 * Real.pi / (N : ℝ)) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi / (N : ℝ)); rw [h1] at hsq
      nlinarith [sq_nonneg (Real.sin (2 * Real.pi / (N : ℝ)))]
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, Real.cos_pi] at h1; norm_num at h1
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin
  have htr : suNReTr N (suNCenterGen N hN) < suNReTr N 1 := by
    have hEq : suNReTr N (suNCenterGen N hN) = (N : ℝ) * Real.cos (2 * Real.pi / (N : ℝ)) := by
      rw [suNReTr, show (suNCenterGen N hN).1.trace = suNCenterPhase N * (N : ℂ) by
        rw [suNCenterGen_val, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm],
        suNCenterPhase, show 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.add_re,
        ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re, ← Complex.ofReal_sin, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hEq, suNReTr_one]; nlinarith
  have hB : boltzmann4D N β (hyperplaneCenterFlip4D (L := L) N hN (fun _ => 1)) = boltzmann4D N β (fun _ : Link4D L => 1) :=
    Finset.prod_congr rfl fun p _ => by rw [plaqHol4D_hyperplaneCenterFlip4D]
  have hBpos : 0 < boltzmann4D N β (fun _ : Link4D L => 1) := Finset.prod_pos fun _ _ => linkWeight_pos N β _
  intro hEq; rw [boltzmannGH4D, boltzmannGH4D, hB] at hEq
  have hH := mul_left_cancel₀ hBpos.ne' hEq; simp only [higgsBoltzmann4D, linkWeight, ← Real.exp_sum] at hH
  have hSum := Real.exp_injective hH; simp only [← Finset.mul_sum] at hSum
  have hTrSum := mul_left_cancel₀ (div_ne_zero hκ hNpos.ne') hSum
  let e₀ : Link4D L := ⟨0, ⟨fun _ => 0, h0⟩⟩
  have hLt : (∑ e : Link4D L, suNReTr N (higgsHop4D N (hyperplaneCenterFlip4D (L := L) N hN (fun _ => 1)) (fun _ => 1) e)) <
      ∑ e : Link4D L, suNReTr N (higgsHop4D N (fun _ : Link4D L => 1) (fun _ : Site4D L => 1) e) :=
    Finset.sum_lt_sum (fun e _ => by simp only [higgsHop4D, hyperplaneCenterFlip4D, inv_one, one_mul, mul_one]; split_ifs; exact htr.le; exact le_rfl)
      ⟨e₀, Finset.mem_univ _, by simp only [e₀, higgsHop4D, hyperplaneCenterFlip4D, inv_one, one_mul, mul_one, Fin.val_zero, and_self, ↓reduceIte]; exact htr⟩
  exact ne_of_lt hLt hTrSum

end FlatOneFormDichotomy
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
