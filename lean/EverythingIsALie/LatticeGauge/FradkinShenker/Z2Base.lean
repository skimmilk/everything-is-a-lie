/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2SpatialCouplingGap

/-!
# 4D `ℤ₂` Gauge–Higgs Lattice Theory: Unitary Gauge, GKS Inequalities, String Breaking & 1-Form Dichotomy

Formalizes the 4D Euclidean `ℤ₂` Fradkin–Shenker (1979) gauge–Higgs lattice model on arbitrary
finite hypercubic boxes `L : Fin 4 → ℕ` with gauge links `U_e ∈ ℤ₂` and charge-`q` Higgs spins
`φ_x ∈ ℤ₂`:
- Local 0-form `ℤ₂` gauge invariance (`gaugeHiggsChargeAction4D_gauge_invariant`).
- Exact **unitary-gauge equivalence** (`fradkin_shenker_unitary_gauge`):
  `Z_GH(L, β, κ) = 2^{|V|} Z_Proca(L, β, κ)` and `⟨F⟩_GH = ⟨F⟩_Proca` for every gauge-invariant `F`.
- General ferromagnetic `ℤ₂` **Griffiths–Kelly–Sherman inequalities** (`gks_first_inequality`,
  `gks_second_inequality`, `gks_mono`), giving positivity, coupling monotonicity, and non-negative
  connected plaquette correlations for all `β, κ ≥ 0`.
- Exact solvable boundaries at `β = 0` (product measure) and `κ = 0` (pure 4D Wegner gauge theory).
- **Exact Perimeter-Law Lower Bound & String Breaking Theorem** (`fundamental_higgs_perimeter_law`,
  `fundamental_higgs_breaks_area_law`): for every `β ≥ 0` and `κ > 0`,
  `(tanh κ)^{2(R+T)} ≤ ⟨W_{R×T}⟩_GH`, ruling out every area law `C exp(-σ R T)`.
- **Exact Charge-1 vs. Charge-2 1-Form `ℤ₂^{(1)}` Center-Symmetry Dichotomy**
  (`fradkin_shenker_charge1_vs_charge2_dichotomy`).
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerZ2
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4
open scoped BigOperators

/-! ### 1. 4D `ℤ₂` Gauge–Higgs Model, Local Gauge Invariance & Unitary-Gauge Reduction -/

section GaugeHiggsModel
variable {L : Fin 4 → ℕ}

abbrev Z2HiggsConfig4D (L : Fin 4 → ℕ) := Site4D L → ZMod 2
def linkStart4D (e : Link4D L) : Site4D L := e.2.1
def linkEnd4D (e : Link4D L) : Site4D L := stepSite e.2.1 e.1 e.2.2
/-- Charge-`q` covariant hopping variable `φ_{x(e)} + q U_e + φ_{y(e)}` in `ZMod 2`. -/
def higgsHopCharge4D (q : ℕ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) (e : Link4D L) : ZMod 2 :=
  φ (linkStart4D e) + (q : ZMod 2) * U e + φ (linkEnd4D e)
abbrev higgsHop4D (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) (e : Link4D L) : ZMod 2 := higgsHopCharge4D 1 U φ e
/-- Local 0-form `ℤ₂` gauge action on charge-`q` Higgs spins: `φ_x ↦ q g_x + φ_x`. -/
def z2ChargeGaugeAct4D (q : ℕ) (g : Z2GaugeTransform4D L) (φ : Z2HiggsConfig4D L) : Z2HiggsConfig4D L :=
  fun x => (q : ZMod 2) * g x + φ x
abbrev z2HiggsGaugeAct4D (g : Z2GaugeTransform4D L) (φ : Z2HiggsConfig4D L) : Z2HiggsConfig4D L := z2ChargeGaugeAct4D 1 g φ
lemma z2Spin_nat_mul (q : ℕ) (a : ZMod 2) : z2Spin ((q : ZMod 2) * a) = (z2Spin a) ^ q := by
  induction q with | zero => simp [z2Spin_zero] | succ q ih => rw [Nat.cast_succ, add_mul, one_mul, z2Spin_add, ih, pow_succ]
lemma z2Spin_higgsHopCharge4D (q : ℕ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) (e : Link4D L) :
    z2Spin (higgsHopCharge4D q U φ e) = z2Spin (φ (linkStart4D e)) * (z2Spin (U e)) ^ q * z2Spin (φ (linkEnd4D e)) := by
  simp only [higgsHopCharge4D, z2Spin_add, z2Spin_nat_mul]
/-- Exact local 0-form `ℤ₂` gauge invariance of the charge-`q` Higgs hopping term. -/
theorem higgsHopCharge4D_gauge_invariant (q : ℕ) (g : Z2GaugeTransform4D L) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) (e : Link4D L) :
    higgsHopCharge4D q (z2GaugeAct4D g U) (z2ChargeGaugeAct4D q g φ) e = higgsHopCharge4D q U φ e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; simp only [higgsHopCharge4D, z2GaugeAct4D, z2ChargeGaugeAct4D, linkStart4D, linkEnd4D]
  have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
/-- Charge-`q` 4D `ℤ₂` gauge–Higgs action `β ∑_p U_p + κ ∑_e φ_x U_e^q φ_y`. -/
def gaugeHiggsChargeAction4D (q : ℕ) (β κ : ℝ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ :=
  β * (∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p)) + κ * (∑ e : Link4D L, z2Spin (higgsHopCharge4D q U φ e))
abbrev gaugeHiggsAction4D (β κ : ℝ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ := gaugeHiggsChargeAction4D 1 β κ U φ
theorem gaugeHiggsChargeAction4D_gauge_invariant (q : ℕ) (β κ : ℝ) (g : Z2GaugeTransform4D L) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) :
    gaugeHiggsChargeAction4D q β κ (z2GaugeAct4D g U) (z2ChargeGaugeAct4D q g φ) = gaugeHiggsChargeAction4D q β κ U φ := by
  simp only [gaugeHiggsChargeAction4D, plaqZ2_4D_gauge_invariant, higgsHopCharge4D_gauge_invariant]
noncomputable def boltzmannWeightGHCharge4D (q : ℕ) (β κ : ℝ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ :=
  Real.exp (gaugeHiggsChargeAction4D q β κ U φ)
noncomputable def partitionFnGHCharge4D (q : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ :=
  ∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L, boltzmannWeightGHCharge4D q β κ U φ
noncomputable def expectGHCharge4D (q : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → ℝ) : ℝ :=
  (∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L, F U * boltzmannWeightGHCharge4D q β κ U φ) / partitionFnGHCharge4D q L β κ
noncomputable abbrev boltzmannWeightGH4D (β κ : ℝ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ := boltzmannWeightGHCharge4D 1 β κ U φ
noncomputable abbrev partitionFnGH4D (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := partitionFnGHCharge4D 1 L β κ
noncomputable abbrev expectGH4D (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → ℝ) : ℝ := expectGHCharge4D 1 L β κ F
noncomputable def wilsonRectExpectGHCharge4D (q : ℕ) (L : Fin 4 → ℕ) (R T : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β κ : ℝ) : ℝ :=
  expectGHCharge4D q L β κ (wilsonRect4D R T hR hT z₀ t₀)
noncomputable abbrev wilsonRectExpectGH4D (L : Fin 4 → ℕ) (R T : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β κ : ℝ) : ℝ :=
  wilsonRectExpectGHCharge4D 1 L R T hR hT z₀ t₀ β κ
noncomputable def plaqExpectGH4D (L : Fin 4 → ℕ) (p : Plaq4D L) (β κ : ℝ) : ℝ := expectGH4D L β κ (fun U => z2Spin (plaqZ2_4D U p))
noncomputable def twoPlaqExpectGH4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β κ : ℝ) : ℝ :=
  expectGH4D L β κ (fun U => z2Spin (plaqZ2_4D U p₁) * z2Spin (plaqZ2_4D U p₂))
noncomputable def connPlaqCorrGH4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β κ : ℝ) : ℝ :=
  twoPlaqExpectGH4D L p₁ p₂ β κ - plaqExpectGH4D L p₁ β κ * plaqExpectGH4D L p₂ β κ
/-- Unitary-gauge (Proca) 4D `ℤ₂` action `β ∑_p U_p + κ ∑_e U_e`. -/
def procaAction4D (β κ : ℝ) (U : Z2Config4D L) : ℝ :=
  β * (∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p)) + κ * (∑ e : Link4D L, z2Spin (U e))
noncomputable def boltzmannWeightProca4D (β κ : ℝ) (U : Z2Config4D L) : ℝ := Real.exp (procaAction4D β κ U)
noncomputable def partitionFnProca4D (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := ∑ U : Z2Config4D L, boltzmannWeightProca4D β κ U
noncomputable def expectProca4D (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → ℝ) : ℝ :=
  (∑ U : Z2Config4D L, F U * boltzmannWeightProca4D β κ U) / partitionFnProca4D L β κ
noncomputable def wilsonRectExpectProca4D (L : Fin 4 → ℕ) (R T : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β κ : ℝ) : ℝ :=
  expectProca4D L β κ (wilsonRect4D R T hR hT z₀ t₀)
noncomputable def plaqExpectProca4D (L : Fin 4 → ℕ) (p : Plaq4D L) (β κ : ℝ) : ℝ := expectProca4D L β κ (fun U => z2Spin (plaqZ2_4D U p))
noncomputable def twoPlaqExpectProca4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β κ : ℝ) : ℝ :=
  expectProca4D L β κ (fun U => z2Spin (plaqZ2_4D U p₁) * z2Spin (plaqZ2_4D U p₂))
noncomputable def connPlaqCorrProca4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β κ : ℝ) : ℝ :=
  twoPlaqExpectProca4D L p₁ p₂ β κ - plaqExpectProca4D L p₁ β κ * plaqExpectProca4D L p₂ β κ
theorem partitionFnProca4D_pos (L : Fin 4 → ℕ) (β κ : ℝ) : 0 < partitionFnProca4D L β κ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩
theorem partitionFnGHCharge4D_pos (q : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : 0 < partitionFnGHCharge4D q L β κ :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩) ⟨fun _ => 0, Finset.mem_univ _⟩
lemma z2GaugeAct4D_involutive (g : Z2GaugeTransform4D L) : Function.Involutive (z2GaugeAct4D g : Z2Config4D L → Z2Config4D L) := fun U => by
  funext ⟨μ, ⟨v, hμ⟩⟩; simp only [z2GaugeAct4D]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
lemma higgsHop4D_unitary_gauge (φ : Z2HiggsConfig4D L) (U : Z2Config4D L) (e : Link4D L) : higgsHop4D (z2GaugeAct4D φ U) φ e = U e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; simp only [higgsHop4D, higgsHopCharge4D, z2GaugeAct4D, linkStart4D, linkEnd4D, Nat.cast_one, one_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
lemma boltzmannWeightGH4D_unitary_gauge (β κ : ℝ) (φ : Z2HiggsConfig4D L) (U : Z2Config4D L) :
    boltzmannWeightGH4D β κ (z2GaugeAct4D φ U) φ = boltzmannWeightProca4D β κ U := by
  simp only [boltzmannWeightGH4D, boltzmannWeightGHCharge4D, gaugeHiggsChargeAction4D,
    boltzmannWeightProca4D, procaAction4D, plaqZ2_4D_gauge_invariant, higgsHop4D_unitary_gauge]
lemma sum_obs_boltzmannWeightGH4D_eq_unitary_gauge (L : Fin 4 → ℕ) (β κ : ℝ)
    (F : Z2Config4D L → ℝ) (hInv : ∀ g U, F (z2GaugeAct4D g U) = F U) :
    (∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L, F U * boltzmannWeightGH4D β κ U φ) =
      (2 : ℝ) ^ Fintype.card (Site4D L) * ∑ U : Z2Config4D L, F U * boltzmannWeightProca4D β κ U := by
  rw [Finset.sum_comm]
  have hInner : ∀ φ : Z2HiggsConfig4D L, (∑ U : Z2Config4D L, F U * boltzmannWeightGH4D β κ U φ) =
      ∑ U : Z2Config4D L, F U * boltzmannWeightProca4D β κ U := fun φ =>
    (Fintype.sum_equiv (z2GaugeAct4D_involutive φ).toPerm (fun U => F (z2GaugeAct4D φ U) * boltzmannWeightGH4D β κ (z2GaugeAct4D φ U) φ)
      (fun U => F U * boltzmannWeightGH4D β κ U φ) (fun _ => rfl)).symm.trans
      (Finset.sum_congr rfl fun U _ => by rw [hInv φ U, boltzmannWeightGH4D_unitary_gauge])
  simp_rw [hInner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card (Z2HiggsConfig4D L) : ℝ) = (2 : ℝ) ^ Fintype.card (Site4D L) by simp [Z2HiggsConfig4D, Fintype.card_pi, ZMod.card]]
/-- **Unitary-Gauge Partition Function Identity:** `Z_GH(L, β, κ) = 2^{|V|} Z_Proca(L, β, κ)`. -/
theorem partitionFnGH4D_eq_unitary_gauge (L : Fin 4 → ℕ) (β κ : ℝ) :
    partitionFnGH4D L β κ = (2 : ℝ) ^ Fintype.card (Site4D L) * partitionFnProca4D L β κ := by
  simpa [partitionFnGH4D, partitionFnGHCharge4D, partitionFnProca4D] using
    sum_obs_boltzmannWeightGH4D_eq_unitary_gauge L β κ (fun _ => 1) (fun _ _ => rfl)
/-- **Unitary-Gauge Expectation Identity:** `⟨F⟩_GH = ⟨F⟩_Proca` for any gauge-invariant `F`. -/
theorem expectGH4D_eq_proca (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → ℝ)
    (hInv : ∀ g U, F (z2GaugeAct4D g U) = F U) : expectGH4D L β κ F = expectProca4D L β κ F := by
  rw [expectGH4D, expectGHCharge4D, expectProca4D, sum_obs_boltzmannWeightGH4D_eq_unitary_gauge L β κ F hInv,
    show partitionFnGHCharge4D 1 L β κ = partitionFnGH4D L β κ from rfl, partitionFnGH4D_eq_unitary_gauge]
  exact mul_div_mul_left _ _ (by positivity)

/-- **Exact Unitary-Gauge Reduction (Fradkin–Shenker 1979):** Holds for every finite 4D box `L`
and all real couplings `β, κ ∈ ℝ`. -/
theorem fradkin_shenker_unitary_gauge (L : Fin 4 → ℕ) (β κ : ℝ) :
    partitionFnGH4D L β κ = (2 : ℝ) ^ Fintype.card (Site4D L) * partitionFnProca4D L β κ ∧
    (∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
      wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ = wilsonRectExpectProca4D L R T hR hT z₀ t₀ β κ) ∧
    (∀ p₁ p₂ : Plaq4D L, connPlaqCorrGH4D L p₁ p₂ β κ = connPlaqCorrProca4D L p₁ p₂ β κ) := by
  refine ⟨partitionFnGH4D_eq_unitary_gauge L β κ,
    fun R T hR hT z₀ t₀ => expectGH4D_eq_proca L β κ _ (wilsonRect4D_gauge_invariant R T hR hT z₀ t₀),
    fun p₁ p₂ => ?_⟩
  simp only [connPlaqCorrGH4D, connPlaqCorrProca4D, twoPlaqExpectGH4D, twoPlaqExpectProca4D,
    plaqExpectGH4D, plaqExpectProca4D]
  rw [expectGH4D_eq_proca L β κ _ (fun g U => twoPlaqObs4D_gauge_invariant g U p₁ p₂),
    expectGH4D_eq_proca L β κ _ (fun g U => congrArg z2Spin (plaqZ2_4D_gauge_invariant g U p₁)),
    expectGH4D_eq_proca L β κ _ (fun g U => congrArg z2Spin (plaqZ2_4D_gauge_invariant g U p₂))]

end GaugeHiggsModel

/-! ### 2. Ferromagnetic `ℤ₂` Spin Systems: Exact GKS-I, GKS-II & Coupling Monotonicity -/

section GKS
variable {ι : Type*}

def spinProd (σ : ι → ZMod 2) (A : Finset ι) : ℝ := ∏ i ∈ A, z2Spin (σ i)

lemma spinProd_cases (σ : ι → ZMod 2) (A : Finset ι) : spinProd σ A = 1 ∨ spinProd σ A = -1 := by
  rw [spinProd, ← z2Spin_sum]; rcases z2_cases (∑ i ∈ A, σ i) with h | h <;> simp [h, z2Spin_zero, z2Spin_one]

lemma spinProd_add (σ τ : ι → ZMod 2) (A : Finset ι) :
    spinProd (fun i => σ i + τ i) A = spinProd σ A * spinProd τ A := by
  simp only [spinProd, z2Spin_add, Finset.prod_mul_distrib]

variable [Fintype ι] [DecidableEq ι]

lemma spinProd_mul_eq_symmDiff (σ : ι → ZMod 2) (A B : Finset ι) :
    spinProd σ A * spinProd σ B = spinProd σ (symmDiff A B) := by
  rw [spinProd, spinProd, spinProd, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
  have hR : ∀ S : Finset ι, (∑ i ∈ S, σ i) = ∑ i : ι, if i ∈ S then σ i else 0 :=
    fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR A, hR B, hR (symmDiff A B), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, z2_add_self]

lemma sum_spinProd_eq (A : Finset ι) :
    (∑ σ : ι → ZMod 2, spinProd σ A) = if A = ∅ then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  by_cases hE : A = ∅
  · subst hE; simp [spinProd]
  · rw [if_neg hE]; obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    let flip : (ι → ZMod 2) → (ι → ZMod 2) := fun σ i => σ i + if i = i₀ then 1 else 0
    have hInv : Function.Involutive flip := fun σ => by funext i; simp only [flip, add_assoc]; split_ifs <;> simp [z2_add_self]
    have hNeg : ∀ σ : ι → ZMod 2, spinProd (flip σ) A = -spinProd σ A := fun σ => by
      rw [spinProd_add, show spinProd (fun i => if i = i₀ then (1 : ZMod 2) else 0) A = -1 by
        rw [spinProd, ← z2Spin_sum, Finset.sum_ite_eq', if_pos hi₀, z2Spin_one]]; ring
    linarith [(Fintype.sum_equiv hInv.toPerm (fun σ => spinProd (flip σ) A) (fun σ => spinProd σ A)
      (fun _ => rfl)).symm.trans ((Finset.sum_congr rfl fun σ _ => hNeg σ).trans (Finset.sum_neg_distrib _))]

lemma sum_spinProd_nonneg (A : Finset ι) : 0 ≤ ∑ σ : ι → ZMod 2, spinProd σ A := by
  rw [sum_spinProd_eq]; split_ifs <;> positivity

noncomputable def gksWeight (J : Finset ι → ℝ) (σ : ι → ZMod 2) : ℝ :=
  Real.exp (∑ S : Finset ι, J S * spinProd σ S)
noncomputable def gksZ (J : Finset ι → ℝ) : ℝ := ∑ σ : ι → ZMod 2, gksWeight J σ
noncomputable def gksExpect (J : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ) / gksZ J
lemma gksZ_pos (J : Finset ι → ℝ) : 0 < gksZ J :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩

private lemma tanh_nonneg_of_ge_zero {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x :=
  (eq_or_lt_of_le hx).elim (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))

/-- **First Griffiths–Kelly–Sherman Inequality (Numerator Form):** `0 ≤ ∑_σ σ_A exp(∑_S J_S σ_S)`. -/
theorem gks_first_inequality_num {J : Finset ι → ℝ} (hJ : ∀ S, 0 ≤ J S) (A : Finset ι) :
    0 ≤ ∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ := by
  have hExp : ∀ σ : ι → ZMod 2, gksWeight J σ =
      (∏ S : Finset ι, Real.cosh (J S)) *
        ∑ 𝒜 : Finset (Finset ι), (∏ S ∈ 𝒜, Real.tanh (J S)) * ∏ S ∈ 𝒜, spinProd σ S := fun σ => by
    have hOne : ∀ S : Finset ι, Real.exp (J S * spinProd σ S) =
        Real.cosh (J S) * (Real.tanh (J S) * spinProd σ S + 1) := fun S => by
      have hC := ne_of_gt (Real.cosh_pos (J S))
      rcases spinProd_cases σ S with h | h <;> rw [h, Real.tanh_eq_sinh_div_cosh] <;>
        (field_simp [hC]; rw [Real.sinh_eq, Real.cosh_eq]; ring)
    rw [gksWeight, Real.exp_sum]; simp_rw [hOne, Finset.prod_mul_distrib]; congr 1
    rw [Finset.prod_add, show (Finset.univ : Finset (Finset ι)).powerset = Finset.univ by ext; simp]
    exact Finset.sum_congr rfl fun 𝒜 _ => by simp [Finset.prod_mul_distrib]
  have hProdSymm : ∀ 𝒜 : Finset (Finset ι), ∃ B : Finset ι,
      ∀ σ : ι → ZMod 2, spinProd σ A * ∏ S ∈ 𝒜, spinProd σ S = spinProd σ B := fun 𝒜 => by
    induction 𝒜 using Finset.induction_on with
    | empty => exact ⟨A, fun σ => by simp⟩
    | insert S 𝒜 hS ih =>
      rcases ih with ⟨B, hB⟩; refine ⟨symmDiff S B, fun σ => ?_⟩
      rw [Finset.prod_insert hS, mul_left_comm, hB σ, spinProd_mul_eq_symmDiff]
  have hRew : (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ) =
      (∏ S : Finset ι, Real.cosh (J S)) * ∑ 𝒜 : Finset (Finset ι),
        (∏ S ∈ 𝒜, Real.tanh (J S)) * ∑ σ : ι → ZMod 2, spinProd σ A * ∏ S ∈ 𝒜, spinProd σ S := by
    have hT : ∀ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ = (∏ S : Finset ι, Real.cosh (J S)) *
        ∑ 𝒜 : Finset (Finset ι), (∏ S ∈ 𝒜, Real.tanh (J S)) * (spinProd σ A * ∏ S ∈ 𝒜, spinProd σ S) := fun σ => by
      rw [hExp σ, mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun 𝒜 _ => by ring
    simp_rw [hT]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun 𝒜 _ => by rw [← Finset.mul_sum]
  rw [hRew]; refine mul_nonneg (Finset.prod_nonneg fun S _ => (Real.cosh_pos (J S)).le) (Finset.sum_nonneg fun 𝒜 _ => ?_)
  rcases hProdSymm 𝒜 with ⟨B, hB⟩; simp_rw [hB]
  exact mul_nonneg (Finset.prod_nonneg fun S _ => tanh_nonneg_of_ge_zero (hJ S)) (sum_spinProd_nonneg B)

/-- **First Griffiths–Kelly–Sherman Inequality (GKS-I):** `0 ≤ ⟨σ_A⟩_J` for all `J ≥ 0`. -/
theorem gks_first_inequality {J : Finset ι → ℝ} (hJ : ∀ S, 0 ≤ J S) (A : Finset ι) : 0 ≤ gksExpect J A :=
  div_nonneg (gks_first_inequality_num hJ A) (gksZ_pos J).le

omit [DecidableEq ι] in
private lemma gks_shift_weight (J₁ J₂ : Finset ι → ℝ) (σ s : ι → ZMod 2) :
    gksWeight J₂ σ * gksWeight J₁ (fun i => σ i + s i) =
      gksWeight (fun S => J₂ S + J₁ S * spinProd s S) σ := by
  simp only [gksWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun S _ => by rw [spinProd_add]; ring

private lemma gks_shift_sum (σ : ι → ZMod 2) (f : (ι → ZMod 2) → ℝ) :
    (∑ τ : ι → ZMod 2, f τ) = ∑ s : ι → ZMod 2, f (fun i => σ i + s i) :=
  (Fintype.sum_equiv (show Function.Involutive (fun (s : ι → ZMod 2) i => σ i + s i) from
    fun s => funext fun i => by simp only [← add_assoc, z2_add_self, zero_add]).toPerm _ f (fun _ => rfl)).symm

/-- **Second Griffiths–Kelly–Sherman Inequality (GKS-II):** `⟨σ_A⟩_J ⟨σ_B⟩_J ≤ ⟨σ_A σ_B⟩_J`. -/
theorem gks_second_inequality {J : Finset ι → ℝ} (hJ : ∀ S, 0 ≤ J S) (A B : Finset ι) :
    gksExpect J A * gksExpect J B ≤ gksExpect J (symmDiff A B) := by
  have hZ : 0 < gksZ J := gksZ_pos J
  rw [gksExpect, gksExpect, gksExpect, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  suffices hDiff : 0 ≤ (∑ σ : ι → ZMod 2, spinProd σ (symmDiff A B) * gksWeight J σ) * gksZ J -
      (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ) * (∑ τ : ι → ZMod 2, spinProd τ B * gksWeight J τ) by nlinarith
  have hRewrite : (∑ σ : ι → ZMod 2, spinProd σ (symmDiff A B) * gksWeight J σ) * gksZ J -
      (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J σ) * (∑ τ : ι → ZMod 2, spinProd τ B * gksWeight J τ) =
      ∑ s : ι → ZMod 2, (1 - spinProd s B) *
        ∑ σ : ι → ZMod 2, spinProd σ (symmDiff A B) * gksWeight (fun S => J S + J S * spinProd s S) σ := by
    rw [gksZ, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    have hReidx : ∀ σ : ι → ZMod 2, (∑ τ : ι → ZMod 2, (spinProd σ (symmDiff A B) * gksWeight J σ * gksWeight J τ -
          spinProd σ A * gksWeight J σ * (spinProd τ B * gksWeight J τ))) =
        ∑ s : ι → ZMod 2, (1 - spinProd s B) * (spinProd σ (symmDiff A B) * gksWeight (fun S => J S + J S * spinProd s S) σ) := fun σ => by
      rw [gks_shift_sum σ]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [spinProd_add, ← spinProd_mul_eq_symmDiff]
      calc _ = (1 - spinProd s B) * (spinProd σ A * spinProd σ B * (gksWeight J σ * gksWeight J (fun i => σ i + s i))) := by ring
        _ = _ := by rw [gks_shift_weight]
    simp_rw [← Finset.sum_sub_distrib, hReidx]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [hRewrite]; refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (gks_first_inequality_num (fun S => ?_) _)
  · rcases spinProd_cases s B with h | h <;> linarith
  · have := hJ S; rcases spinProd_cases s S with h | h <;> rw [h] <;> linarith

/-- **GKS Coupling Monotonicity:** `0 ≤ J₁ ≤ J₂` implies `⟨σ_A⟩_{J₁} ≤ ⟨σ_A⟩_{J₂}`. -/
theorem gks_mono {J₁ J₂ : Finset ι → ℝ} (hJ₁ : ∀ S, 0 ≤ J₁ S) (hLe : ∀ S, J₁ S ≤ J₂ S) (A : Finset ι) :
    gksExpect J₁ A ≤ gksExpect J₂ A := by
  have hZ1 := gksZ_pos J₁; have hZ2 := gksZ_pos J₂
  rw [gksExpect, gksExpect, div_le_div_iff₀ hZ1 hZ2]
  suffices hDiff : 0 ≤ (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J₂ σ) * gksZ J₁ -
      (∑ τ : ι → ZMod 2, spinProd τ A * gksWeight J₁ τ) * gksZ J₂ by linarith
  have hRewrite : (∑ σ : ι → ZMod 2, spinProd σ A * gksWeight J₂ σ) * gksZ J₁ -
      (∑ τ : ι → ZMod 2, spinProd τ A * gksWeight J₁ τ) * gksZ J₂ =
      ∑ s : ι → ZMod 2, (1 - spinProd s A) *
        ∑ σ : ι → ZMod 2, spinProd σ A * gksWeight (fun S => J₂ S + J₁ S * spinProd s S) σ := by
    rw [gksZ, gksZ, Finset.sum_mul_sum, mul_comm (∑ τ, _), Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    have hReidx : ∀ σ : ι → ZMod 2, (∑ τ : ι → ZMod 2, (spinProd σ A * gksWeight J₂ σ * gksWeight J₁ τ -
          gksWeight J₂ σ * (spinProd τ A * gksWeight J₁ τ))) =
        ∑ s : ι → ZMod 2, (1 - spinProd s A) * (spinProd σ A * gksWeight (fun S => J₂ S + J₁ S * spinProd s S) σ) := fun σ => by
      rw [gks_shift_sum σ]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [spinProd_add]
      calc _ = (1 - spinProd s A) * (spinProd σ A * (gksWeight J₂ σ * gksWeight J₁ (fun i => σ i + s i))) := by ring
        _ = _ := by rw [gks_shift_weight]
    simp_rw [← Finset.sum_sub_distrib, hReidx]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [hRewrite]; refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (gks_first_inequality_num (fun S => ?_) A)
  · rcases spinProd_cases s A with h | h <;> linarith
  · have := hJ₁ S; have := hLe S; rcases spinProd_cases s S with h | h <;> rw [h] <;> linarith

end GKS

/-! ### 3. GKS Instantiation, Exact Solvable Boundaries, Perimeter Law & String Breaking -/

section ProcaGKSAndStringBreaking
variable {L : Fin 4 → ℕ}

def procaCoupling4D (β κ : ℝ) (S : Finset (Link4D L)) : ℝ :=
  (∑ p : Plaq4D L, if plaq4DEdges p = S then β else 0) + (∑ e : Link4D L, if ({e} : Finset (Link4D L)) = S then κ else 0)
lemma procaCoupling4D_nonneg {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (S : Finset (Link4D L)) : 0 ≤ procaCoupling4D β κ S :=
  add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
lemma procaCoupling4D_mono {β₁ β₂ κ₁ κ₂ : ℝ} (hβ : β₁ ≤ β₂) (hκ : κ₁ ≤ κ₂) (S : Finset (Link4D L)) :
    procaCoupling4D β₁ κ₁ S ≤ procaCoupling4D β₂ κ₂ S :=
  add_le_add (Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith) (Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith)
lemma gksWeight_procaCoupling4D (β κ : ℝ) (U : Z2Config4D L) :
    gksWeight (procaCoupling4D (L := L) β κ) U = boltzmannWeightProca4D β κ U := by
  simp only [gksWeight, boltzmannWeightProca4D, procaAction4D, procaCoupling4D]; congr 1
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by simp [spinProd, plaqZ2_4D, z2Spin_sum]
  · rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by simp [spinProd]
lemma gksExpect_procaCoupling4D (L : Fin 4 → ℕ) (β κ : ℝ) (C : Finset (Link4D L)) :
    gksExpect (procaCoupling4D (L := L) β κ) C = expectProca4D L β κ (fun U => spinProd U C) := by
  simp only [gksExpect, expectProca4D, gksZ, partitionFnProca4D, gksWeight_procaCoupling4D]
theorem expectProca4D_spinProd_mono (L : Fin 4 → ℕ) {β₁ β₂ κ₁ κ₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hκ₁ : 0 ≤ κ₁) (hβ : β₁ ≤ β₂) (hκ : κ₁ ≤ κ₂) (C : Finset (Link4D L)) :
    expectProca4D L β₁ κ₁ (fun U => spinProd U C) ≤ expectProca4D L β₂ κ₂ (fun U => spinProd U C) := by
  rw [← gksExpect_procaCoupling4D, ← gksExpect_procaCoupling4D]
  exact gks_mono (procaCoupling4D_nonneg hβ₁ hκ₁) (procaCoupling4D_mono hβ hκ) C

/-- Positivity of connected two-plaquette correlations in 4D `ℤ₂` gauge–Higgs for all `β, κ ≥ 0`. -/
theorem connPlaqCorrGH4D_nonneg (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) :
    0 ≤ connPlaqCorrGH4D L p₁ p₂ β κ := by
  rw [(fradkin_shenker_unitary_gauge L β κ).2.2 p₁ p₂, connPlaqCorrProca4D]
  have h1 : plaqExpectProca4D L p₁ β κ = gksExpect (procaCoupling4D (L := L) β κ) (plaq4DEdges p₁) := by
    rw [gksExpect_procaCoupling4D]; simp [plaqExpectProca4D, spinProd, plaqZ2_4D, z2Spin_sum]
  have h2 : plaqExpectProca4D L p₂ β κ = gksExpect (procaCoupling4D (L := L) β κ) (plaq4DEdges p₂) := by
    rw [gksExpect_procaCoupling4D]; simp [plaqExpectProca4D, spinProd, plaqZ2_4D, z2Spin_sum]
  have h12 : twoPlaqExpectProca4D L p₁ p₂ β κ =
      gksExpect (procaCoupling4D (L := L) β κ) (symmDiff (plaq4DEdges p₁) (plaq4DEdges p₂)) := by
    rw [gksExpect_procaCoupling4D, twoPlaqExpectProca4D, expectProca4D, expectProca4D]; congr 1
    exact Finset.sum_congr rfl fun U _ => by
      rw [← spinProd_mul_eq_symmDiff]; simp only [spinProd, plaqZ2_4D, z2Spin_sum]
  rw [h1, h2, h12]; linarith [gks_second_inequality (procaCoupling4D_nonneg hβ hκ) (plaq4DEdges p₁) (plaq4DEdges p₂)]

/-- **Exact Solvable `β = 0` Product-Measure Boundary:** `Z_Proca(L, 0, κ) = (2 cosh κ)^{|E|}`. -/
theorem partitionFnProca4D_zero_beta (L : Fin 4 → ℕ) (κ : ℝ) :
    partitionFnProca4D L 0 κ = (2 * Real.cosh κ) ^ Fintype.card (Link4D L) := by
  have hProd : ∀ U : Z2Config4D L, boltzmannWeightProca4D 0 κ U = ∏ e : Link4D L, Real.exp (κ * z2Spin (U e)) :=
    fun U => by rw [boltzmannWeightProca4D, procaAction4D, zero_mul, zero_add, Finset.mul_sum, Real.exp_sum]
  rw [partitionFnProca4D, Finset.sum_congr rfl fun U _ => hProd U,
    ← Fintype.prod_sum (fun (_ : Link4D L) (a : ZMod 2) => Real.exp (κ * z2Spin a))]
  simp only [sum_exp_mul_z2Spin, Finset.prod_const, Finset.card_univ]

/-- **Exact `β = 0` Link-Product Expectation:** `⟨∏_{e ∈ C} U_e⟩_{β=0, κ} = (tanh κ)^{|C|}`. -/
theorem expectProca4D_spinProd_zero_beta (L : Fin 4 → ℕ) (κ : ℝ) (C : Finset (Link4D L)) :
    expectProca4D L 0 κ (fun U => spinProd U C) = (Real.tanh κ) ^ C.card := by
  have hTerm : ∀ U : Z2Config4D L, spinProd U C * boltzmannWeightProca4D 0 κ U =
      ∏ e : Link4D L, (if e ∈ C then z2Spin (U e) else 1) * Real.exp (κ * z2Spin (U e)) := fun U => by
    have hS : spinProd U C = ∏ e : Link4D L, if e ∈ C then z2Spin (U e) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, spinProd]
    rw [hS, boltzmannWeightProca4D, procaAction4D, zero_mul, zero_add, Finset.mul_sum, Real.exp_sum,
      Finset.prod_mul_distrib]
  have hNum : (∑ U : Z2Config4D L, spinProd U C * boltzmannWeightProca4D 0 κ U) =
      ∏ e : Link4D L, if e ∈ C then 2 * Real.sinh κ else 2 * Real.cosh κ := by
    rw [Finset.sum_congr rfl fun U _ => hTerm U,
      ← Fintype.prod_sum (fun (e : Link4D L) (a : ZMod 2) => (if e ∈ C then z2Spin a else 1) * Real.exp (κ * z2Spin a))]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ C
    · simp only [he, ↓reduceIte]; exact sum_z2Spin_mul_exp κ
    · simp only [he, ↓reduceIte, one_mul]; exact sum_exp_mul_z2Spin κ
  rw [expectProca4D, hNum, partitionFnProca4D_zero_beta,
    show (2 * Real.cosh κ) ^ Fintype.card (Link4D L) = ∏ _e : Link4D L, (2 * Real.cosh κ) by simp,
    ← Finset.prod_div_distrib]
  have hC : 2 * Real.cosh κ ≠ 0 := ne_of_gt (by positivity : 0 < 2 * Real.cosh κ)
  calc ∏ e : Link4D L, (if e ∈ C then 2 * Real.sinh κ else 2 * Real.cosh κ) / (2 * Real.cosh κ)
      = ∏ e : Link4D L, if e ∈ C then Real.tanh κ else 1 := Finset.prod_congr rfl fun e _ => by
        by_cases he : e ∈ C
        · rw [if_pos he, if_pos he, Real.tanh_eq_sinh_div_cosh]; field_simp [ne_of_gt (Real.cosh_pos κ)]
        · rw [if_neg he, if_neg he, div_self hC]
    _ = (Real.tanh κ) ^ C.card := by simp

/-- At `β = 0`, any two edge-disjoint plaquettes have identically zero connected correlation. -/
theorem connPlaqCorrGH4D_zero_beta (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L}
    (hDisj : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂)) (κ : ℝ) : connPlaqCorrGH4D L p₁ p₂ 0 κ = 0 := by
  rw [(fradkin_shenker_unitary_gauge L 0 κ).2.2 p₁ p₂, connPlaqCorrProca4D]
  have h1 : plaqExpectProca4D L p₁ 0 κ = (Real.tanh κ) ^ (plaq4DEdges p₁).card := by
    simpa [plaqExpectProca4D, spinProd, plaqZ2_4D, z2Spin_sum] using expectProca4D_spinProd_zero_beta L κ (plaq4DEdges p₁)
  have h2 : plaqExpectProca4D L p₂ 0 κ = (Real.tanh κ) ^ (plaq4DEdges p₂).card := by
    simpa [plaqExpectProca4D, spinProd, plaqZ2_4D, z2Spin_sum] using expectProca4D_spinProd_zero_beta L κ (plaq4DEdges p₂)
  have hSD : symmDiff (plaq4DEdges p₁) (plaq4DEdges p₂) = plaq4DEdges p₁ ∪ plaq4DEdges p₂ := by
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
    exact ⟨fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
      fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.mp hDisj h1⟩)
        (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.mp hDisj h2⟩)⟩
  have h12 : twoPlaqExpectProca4D L p₁ p₂ 0 κ = (Real.tanh κ) ^ ((plaq4DEdges p₁).card + (plaq4DEdges p₂).card) := by
    have hEq := expectProca4D_spinProd_zero_beta L κ (symmDiff (plaq4DEdges p₁) (plaq4DEdges p₂))
    rw [hSD, Finset.card_union_of_disjoint hDisj] at hEq
    rw [← hEq, twoPlaqExpectProca4D, expectProca4D, expectProca4D]; congr 1
    exact Finset.sum_congr rfl fun U _ => by
      rw [← hSD, ← spinProd_mul_eq_symmDiff]; simp only [spinProd, plaqZ2_4D, z2Spin_sum]
  rw [h1, h2, h12, pow_add, sub_self]

/-- Exact reduction to pure 4D `ℤ₂` Wegner gauge theory at `κ = 0`. -/
theorem gaugeHiggs_zero_kappa_eq_pure_gauge (L : Fin 4 → ℕ) (β : ℝ) :
    (∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
      wilsonRectExpectGH4D L R T hR hT z₀ t₀ β 0 = wilsonRectExpectation4D L R T hR hT z₀ t₀ β) ∧
    (∀ p₁ p₂ : Plaq4D L, connPlaqCorrGH4D L p₁ p₂ β 0 = connPlaqCorr4D L p₁ p₂ β) := by
  have hW : ∀ U : Z2Config4D L, boltzmannWeightProca4D β 0 U = boltzmannWeight4D β U :=
    fun U => by simp [boltzmannWeightProca4D, procaAction4D, boltzmannWeight4D]
  have hZ : partitionFnProca4D L β 0 = partitionFn4D L β := by simp only [partitionFnProca4D, partitionFn4D, hW]
  refine ⟨fun R T hR hT z₀ t₀ => ?_, fun p₁ p₂ => ?_⟩
  · rw [(fradkin_shenker_unitary_gauge L β 0).2.1 R T hR hT z₀ t₀]
    simp [wilsonRectExpectProca4D, expectProca4D, wilsonRectExpectation4D, hW, hZ]
  · rw [(fradkin_shenker_unitary_gauge L β 0).2.2 p₁ p₂]
    simp [connPlaqCorrProca4D, twoPlaqExpectProca4D, plaqExpectProca4D, expectProca4D,
      connPlaqCorr4D, twoPlaqExpect4D, plaqExpect4D, hW, hZ]

/-- Coupling monotonicity of rectangular Wilson loops in 4D `ℤ₂` gauge–Higgs theory. -/
theorem wilsonRectExpectGH4D_mono (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
    (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β₁ β₂ κ₁ κ₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hκ₁ : 0 ≤ κ₁) (hβ : β₁ ≤ β₂) (hκ : κ₁ ≤ κ₂) :
    wilsonRectExpectGH4D L R T hR hT z₀ t₀ β₁ κ₁ ≤ wilsonRectExpectGH4D L R T hR hT z₀ t₀ β₂ κ₂ := by
  rw [(fradkin_shenker_unitary_gauge L β₁ κ₁).2.1, (fradkin_shenker_unitary_gauge L β₂ κ₂).2.1]
  have hW : wilsonRect4D R T hR hT z₀ t₀ = fun U => spinProd U (boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀)) :=
    funext fun U => wilsonRect4D_eq_boundary_prod R T hR hT z₀ t₀ U
  rw [wilsonRectExpectProca4D, wilsonRectExpectProca4D, hW]
  exact expectProca4D_spinProd_mono L hβ₁ hκ₁ hβ hκ _

/-- **Exact Fundamental-Matter Perimeter-Law Lower Bound:** For EVERY finite 4D box `L`, EVERY
`β ≥ 0`, EVERY `κ ≥ 0`, and EVERY rectangular Wilson loop `W_{R×T}`,
`(tanh κ)^{2(R+T)} ≤ ⟨W_{R×T}⟩_{GH}(L, β, κ) ≤ 1`. -/
theorem fundamental_higgs_perimeter_law (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
    (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) :
    (Real.tanh κ) ^ (2 * (R + T)) ≤ wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ ∧
      wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ ≤ 1 := by
  rw [(fradkin_shenker_unitary_gauge L β κ).2.1 R T hR hT z₀ t₀]
  set C := boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀)
  have hW : wilsonRectExpectProca4D L R T hR hT z₀ t₀ β κ = expectProca4D L β κ (fun U => spinProd U C) := by
    rw [wilsonRectExpectProca4D]; congr 1; exact funext fun U => wilsonRect4D_eq_boundary_prod R T hR hT z₀ t₀ U
  refine ⟨?_, ?_⟩
  · rw [hW]
    calc (Real.tanh κ) ^ (2 * (R + T))
        ≤ (Real.tanh κ) ^ C.card := pow_le_pow_of_le_one (tanh_nonneg_of_ge_zero hκ) (tanh_lt_one κ).le
            (card_boundaryLinks4D_rect_le R T hR hT z₀ t₀)
      _ = expectProca4D L 0 κ (fun U => spinProd U C) := (expectProca4D_spinProd_zero_beta L κ C).symm
      _ ≤ expectProca4D L β κ (fun U => spinProd U C) := expectProca4D_spinProd_mono L le_rfl hκ hβ le_rfl C
  · rw [hW, expectProca4D, div_le_one (partitionFnProca4D_pos L β κ), partitionFnProca4D]
    refine Finset.sum_le_sum fun U _ => ?_
    have hS : spinProd U C ≤ 1 := (spinProd_cases U C).elim (fun h => h.le) (fun h => by linarith)
    have hPos : 0 < boltzmannWeightProca4D β κ U := Real.exp_pos _; nlinarith

/-- **Rigorous String Breaking / Impossibility of Any Area Law:** For EVERY `β ≥ 0`, EVERY `κ > 0`,
EVERY `C > 0`, and EVERY `σ > 0`, there exists `N ≥ 1` such that EVERY sufficiently large Wilson
loop (`R, T ≥ N`) in ANY box `L` strictly exceeds `C * exp(-σ * R * T)`. -/
theorem fundamental_higgs_breaks_area_law {β κ C σ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
      (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)), N ≤ R → N ≤ T →
      C * Real.exp (-σ * (R * T : ℝ)) < wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ := by
  set μ : ℝ := -Real.log (Real.tanh κ)
  have hμ : 0 < μ := by linarith [Real.log_neg (tanh_pos_of_pos hκ) (tanh_lt_one κ)]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * μ + 1) / σ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log C)
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun L R T hR hT z₀ t₀ hNR hNT => ?_⟩
  have hRN1 : (N₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNR
  have hTN1 : (N₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNT
  have hRN2 : (N₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNR
  have hTN2 : (N₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNT
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hNR
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hNT
  have hσR : 4 * μ + 1 < σ * (R : ℝ) := by have := (div_lt_iff₀ hσ).mp hN₁; nlinarith
  have hσT : 4 * μ + 1 < σ * (T : ℝ) := by have := (div_lt_iff₀ hσ).mp hN₁; nlinarith
  have hQuad : Real.log C < σ * ((R : ℝ) * (T : ℝ)) - 2 * μ * ((R : ℝ) + (T : ℝ)) := by
    rcases le_total (R : ℝ) (T : ℝ) with hRT | hTR
    · have : 2 * μ * ((R : ℝ) + (T : ℝ)) ≤ 4 * μ * (T : ℝ) := by nlinarith
      nlinarith
    · have : 2 * μ * ((R : ℝ) + (T : ℝ)) ≤ 4 * μ * (R : ℝ) := by nlinarith
      nlinarith
  have hExpEq : (Real.tanh κ) ^ (2 * (R + T)) = Real.exp (-2 * μ * ((R : ℝ) + (T : ℝ))) := by
    rw [show -2 * μ * ((R : ℝ) + (T : ℝ)) = ((2 * (R + T) : ℕ) : ℝ) * Real.log (Real.tanh κ) by
      simp only [μ]; push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos (tanh_pos_of_pos hκ) _)]
  have hStrict : C * Real.exp (-σ * (R * T : ℝ)) < (Real.tanh κ) ^ (2 * (R + T)) := by
    rw [hExpEq, ← Real.exp_log hC, ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith)
  exact lt_of_lt_of_le hStrict (fundamental_higgs_perimeter_law L R T hR hT z₀ t₀ hβ hκ.le).1

end ProcaGKSAndStringBreaking

/-! ### 4. Exact 1-Form `ℤ₂^{(1)}` Center-Symmetry Dichotomy (Charge-1 vs. Charge-2 Matter) -/

section CenterSymmetryDichotomy
variable {L : Fin 4 → ℕ}

/-- A 1-form `ℤ₂^{(1)}` center-symmetry transformation is a flat link shift `Λ` (`dΛ = 0`). -/
def IsOneFormSymmetry4D (Λ : Z2Config4D L) : Prop := ∀ p : Plaq4D L, plaqZ2_4D Λ p = 0
def oneFormAct4D (Λ U : Z2Config4D L) : Z2Config4D L := fun e => U e + Λ e
/-- Explicit hyperplane 1-form cocycle shifting all `μ = 0` links at `x₀ = 0`. -/
def hyperplaneOneForm4D (L : Fin 4 → ℕ) : Z2Config4D L := fun e => if e.1 = 0 ∧ (e.2.1 0).1 = 0 then 1 else 0
theorem hyperplaneOneForm4D_isOneFormSymmetry (L : Fin 4 → ℕ) : IsOneFormSymmetry4D (hyperplaneOneForm4D L) :=
  fun ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ => by
    rw [plaqZ2_4D_eq_four_sum]; simp only [hyperplaneOneForm4D]
    have hν0 : ν ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero μ.1 hlt
    have hStep0 : (stepSite v ν hν 0).1 = (v 0).1 := by simp [stepSite, hν0.symm]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [hν0, hStep0]; split_ifs <;> simp [z2_add_self]
    · simp [hμ0, hν0]
lemma plaqZ2_4D_oneForm_invariant {Λ : Z2Config4D L} (hΛ : IsOneFormSymmetry4D Λ) (U : Z2Config4D L) (p : Plaq4D L) :
    plaqZ2_4D (oneFormAct4D Λ U) p = plaqZ2_4D U p := by
  unfold plaqZ2_4D oneFormAct4D
  rw [Finset.sum_add_distrib, show (∑ e ∈ plaq4DEdges p, Λ e) = plaqZ2_4D Λ p from rfl, hΛ p, add_zero]
/-- **Charge-2 Exact 1-Form Invariance:** Every flat 1-form shift `Λ` leaves the charge-2 action invariant. -/
theorem gaugeHiggsCharge2_oneForm_invariant (β κ₂ : ℝ) {Λ : Z2Config4D L} (hΛ : IsOneFormSymmetry4D Λ)
    (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) :
    gaugeHiggsChargeAction4D 2 β κ₂ (oneFormAct4D Λ U) φ = gaugeHiggsChargeAction4D 2 β κ₂ U φ := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  simp only [gaugeHiggsChargeAction4D, plaqZ2_4D_oneForm_invariant hΛ, higgsHopCharge4D, h2, zero_mul]
/-- **Charge-1 Explicit 1-Form Breaking:** For `0 < L 0` and `κ ≠ 0`, `hyperplaneOneForm4D` shifts the `q = 1` action. -/
theorem gaugeHiggsCharge1_breaks_oneForm (h0 : 0 < L 0) {β κ : ℝ} (hκ : κ ≠ 0) :
    gaugeHiggsChargeAction4D 1 β κ (oneFormAct4D (hyperplaneOneForm4D L) (fun _ : Link4D L => 0)) (fun _ : Site4D L => 0) ≠
      gaugeHiggsChargeAction4D 1 β κ (fun _ : Link4D L => 0) (fun _ : Site4D L => 0) := by
  simp only [gaugeHiggsChargeAction4D, plaqZ2_4D_oneForm_invariant (hyperplaneOneForm4D_isOneFormSymmetry L)]
  intro hEq; have hSum := mul_left_cancel₀ hκ (add_left_cancel hEq)
  have hLt : (∑ e : Link4D L, z2Spin (higgsHopCharge4D 1 (oneFormAct4D (hyperplaneOneForm4D L) (fun _ => 0)) (fun _ => 0) e)) <
      ∑ e : Link4D L, z2Spin (higgsHopCharge4D 1 (fun _ => 0) (fun _ => 0) e) := by
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨⟨0, ⟨fun _ => 0, h0⟩⟩, Finset.mem_univ _, ?_⟩
    · simp only [higgsHopCharge4D, oneFormAct4D, hyperplaneOneForm4D, Nat.cast_one, one_mul, zero_add, add_zero]
      split_ifs <;> norm_num [z2Spin_zero, z2Spin_one]
    · simp [higgsHopCharge4D, oneFormAct4D, hyperplaneOneForm4D, z2Spin_zero, z2Spin_one]
  exact ne_of_lt hLt hSum
/-- Decoupled 4D Ising matter partition function for charge-2 Higgs spins. -/
noncomputable def isingPartitionFn4D (L : Fin 4 → ℕ) (κ₂ : ℝ) : ℝ :=
  ∑ φ : Z2HiggsConfig4D L, Real.exp (κ₂ * ∑ e : Link4D L, z2Spin (φ (linkStart4D e) + φ (linkEnd4D e)))
theorem isingPartitionFn4D_pos (L : Fin 4 → ℕ) (κ₂ : ℝ) : 0 < isingPartitionFn4D L κ₂ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩
lemma boltzmannWeightGHCharge2_factor (β κ₂ : ℝ) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) :
    boltzmannWeightGHCharge4D 2 β κ₂ U φ =
      boltzmannWeight4D β U * Real.exp (κ₂ * ∑ e : Link4D L, z2Spin (φ (linkStart4D e) + φ (linkEnd4D e))) := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  simp only [boltzmannWeightGHCharge4D, gaugeHiggsChargeAction4D, boltzmannWeight4D, higgsHopCharge4D, h2, zero_mul, add_zero, Real.exp_add]
theorem partitionFnGHCharge2_factor (L : Fin 4 → ℕ) (β κ₂ : ℝ) :
    partitionFnGHCharge4D 2 L β κ₂ = partitionFn4D L β * isingPartitionFn4D L κ₂ := by
  simp only [partitionFnGHCharge4D, boltzmannWeightGHCharge2_factor, partitionFn4D, isingPartitionFn4D, ← Finset.mul_sum, ← Finset.sum_mul]
/-- **Exact Charge-2 Decoupling:** Wilson loops in charge-2 gauge–Higgs theory equal pure-gauge Wilson loops identically. -/
theorem wilsonRectExpectGHCharge2_eq_pure_gauge (L : Fin 4 → ℕ) (R T : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β κ₂ : ℝ) :
    wilsonRectExpectGHCharge4D 2 L R T hR hT z₀ t₀ β κ₂ = wilsonRectExpectation4D L R T hR hT z₀ t₀ β := by
  rw [wilsonRectExpectGHCharge4D, expectGHCharge4D, partitionFnGHCharge2_factor, wilsonRectExpectation4D]
  have hNum : (∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L,
        wilsonRect4D R T hR hT z₀ t₀ U * boltzmannWeightGHCharge4D 2 β κ₂ U φ) =
      (∑ U : Z2Config4D L, wilsonRect4D R T hR hT z₀ t₀ U * boltzmannWeight4D β U) * isingPartitionFn4D L κ₂ := by
    simp_rw [boltzmannWeightGHCharge2_factor, ← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, isingPartitionFn4D]
  rw [hNum]; exact mul_div_mul_right _ _ (ne_of_gt (isingPartitionFn4D_pos L κ₂))

/-- **Exact Charge-1 vs. Charge-2 1-Form Center-Symmetry Dichotomy:**
In the strong-coupling window (`0 < β`, `2^44 tanh β < 1`):
1. Charge-2 matter preserves exact 1-form `ℤ₂^{(1)}` symmetry AND the full strong-coupling
   exponential Wilson area law uniformly for ALL `κ₂ ∈ ℝ` and ALL 4D boxes `L`.
2. Charge-1 fundamental matter breaks 1-form `ℤ₂^{(1)}` symmetry for every `κ > 0`, satisfies the
   exact perimeter-law lower bound `(tanh κ)^{2(R+T)} ≤ ⟨W_{R×T}⟩`, and breaks EVERY area law. -/
theorem fradkin_shenker_charge1_vs_charge2_dichotomy {β : ℝ} (hβ : 0 < β)
    (hHighT : (2 : ℝ) ^ 44 * Real.tanh β < 1) :
    (∀ (L : Fin 4 → ℕ) (κ₂ : ℝ) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      ∀ (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
        Real.exp (-wegner2dStringTension β * (R * T : ℝ)) ≤ wilsonRectExpectGHCharge4D 2 L R T hR hT z₀ t₀ β κ₂ ∧
        wilsonRectExpectGHCharge4D 2 L R T hR hT z₀ t₀ β κ₂ ≤
          (1 / (1 - (2 : ℝ) ^ 20 * Real.tanh β)) * Real.exp (-wegner4dStringTensionLower β * (R * T : ℝ))) ∧
    (∀ {κ : ℝ}, 0 < κ →
      (∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
        (Real.tanh κ) ^ (2 * (R + T)) ≤ wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ) ∧
      (∀ {C σ : ℝ}, 0 < C → 0 < σ →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
          (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)), N ≤ R → N ≤ T →
          C * Real.exp (-σ * (R * T : ℝ)) < wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ)) :=
  ⟨fun L κ₂ R T hR1 hT1 hR hT z₀ t₀ => by
      rw [wilsonRectExpectGHCharge2_eq_pure_gauge]
      exact wilsonRectExpectation4D_sandwich_4d_area_law L R T hR1 hT1 hR hT z₀ t₀ hβ hHighT,
   fun {κ} hκ =>
     ⟨fun L R T hR hT z₀ t₀ => (fundamental_higgs_perimeter_law L R T hR hT z₀ t₀ hβ.le hκ.le).1,
      fun {C σ} hC hσ => fundamental_higgs_breaks_area_law hβ.le hκ hC hσ⟩⟩

end CenterSymmetryDichotomy
end EverythingIsALie.LatticeGauge.FradkinShenkerZ2
