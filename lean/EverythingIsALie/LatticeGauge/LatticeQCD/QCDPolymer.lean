/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.QCDPolymerBase

/-!
# Coupled 4D Dynamical-Quark QCD Kotecký–Preiss Convergence, Translation Invariance & Positivity

Proves the `R`-weighted cluster resummation bound, `ℤ⁴`-translation invariance, and joint
two-weight Kotecký–Preiss convergence (`a(F) = |F|`, `b(F) = 2|F|`, margin `δ = 1`) for coupled
4D `SU(N)` Lattice QCD with `N_f` dynamical Wilson quarks across ALL `N ≥ 2` (including `SU(3)`
QCD) and ALL `N_f ≥ 1` throughout the explicit non-vacuous window `InCoupledQCDWindow N Nf β κ`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

lemma continuous_qcdClusterIntegrand_extendBoxSUN {N Nf : ℕ} {L : Fin 4 → ℕ}
    (lo : SiteZ4) (β : ℝ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (F : LinkClusterZ4) :
    Continuous (fun U : Config4D N L => qcdClusterIntegrand N Nf β κ F (extendBoxSUN lo U)) := by
  unfold qcdClusterIntegrand
  refine continuous_finsetSum _ fun s _ => Continuous.mul
    (continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p))
    (continuous_finsetProd _ fun E _ => ?_)
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_tsum (fun n => ?_)
    ((((summable_geometric_of_lt_one (r := 16 * |κ|) (by positivity) (by linarith)).mul_left (16 * |κ|)).mul_left
      (8 * (N : ℝ))).congr fun n => by rw [pow_succ'])
    fun n U => walkContrib_term_norm_le κ E (extendBoxSUN lo U) n))).sub continuous_const
  refine continuous_const.mul (Complex.continuous_re.comp (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun t _ => ?_))
  by_cases hc : walkEnd x t = x ∧ walkEdges x t = E
  · simp only [hc, and_self, ↓reduceIte]
    refine continuous_const.mul ((continuous_suN_trace N).comp ?_)
    have hhol : ∀ {m : ℕ} (x₀ : SiteZ4) (r : Fin m → DirStep),
        Continuous (fun U : Config4D N L => walkHol (extendBoxSUN lo U) x₀ r) := by
      intro m; induction m with
      | zero => intros; exact continuous_const
      | succ k ih =>
        intro x₀ r; unfold walkHol stepColorMat
        split_ifs <;> [exact ((continuous_extendBoxSUN_apply lo _).inv).mul (ih _ _); exact (continuous_extendBoxSUN_apply lo _).mul (ih _ _)]
    exact hhol x t
  · simp only [hc, ↓reduceIte]; exact continuous_const

private lemma integral_prod_cluster_eq {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4)
    (ψ : LinkClusterZ4 → (LinkZ4 → CompactSU N) → ℝ)
    (hloc : ∀ F U V, (∀ e ∈ F.1, U e = V e) → ψ F U = ψ F V)
    (Γ : Finset LinkClusterZ4) (hΓsub : Γ ⊆ boxLinkPolymers lo L) (hΓcomp : IsCompatible vertIncompat Γ) :
    (∫ U : Config4D N L, ∏ F ∈ Γ, ψ F (extendBoxSUN lo U) ∂(μConfig4D N L)) =
      ∏ F ∈ Γ, ∫ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N, ψ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N) := by
  classical
  let E4 : LinkClusterZ4 → Finset (Link4D L) := fun F =>
    Finset.univ.filter (fun l : Link4D L => embedLinkZ4 lo l ∈ F.1)
  rw [integral_prod_of_pairwise_disjoint_linkDeps Γ E4 (fun F U => ψ F (extendBoxSUN lo U))
    (fun F hF U V hUV => hloc F _ _ fun e he => by
      rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΓsub hF) he) with ⟨l, rfl⟩
      rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, he⟩))
    (fun F₁ h₁ F₂ h₂ hne => Finset.disjoint_left.mpr fun l hl₁ hl₂ =>
      Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ h₁ F₂ h₂ hne))
        (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2)]
  exact Finset.prod_congr rfl fun F hF => integral_config4D_extendBoxSUN_eq_finsetLinkZ4 lo F.1
    (fun e he => mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΓsub hF) he)) (ψ F) (fun _ _ hUV => hloc F _ _ hUV)

private lemma integral_sum_compatible_eq_polymerZR {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4)
    (Λ : Finset LinkClusterZ4) (hΛ : Λ ⊆ boxLinkPolymers lo L)
    (ψ : LinkClusterZ4 → (LinkZ4 → CompactSU N) → ℝ)
    (hloc : ∀ F U V, (∀ e ∈ F.1, U e = V e) → ψ F U = ψ F V)
    (hcont : ∀ F, Continuous (fun U : Config4D N L => ψ F (extendBoxSUN lo U))) :
    (∫ U : Config4D N L, ∑ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat),
        ∏ F ∈ Γ, ψ F (extendBoxSUN lo U) ∂(μConfig4D N L)) =
      polymerZR vertIncompat
        (fun F => ∫ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N, ψ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N))
        Λ := by
  unfold polymerZR
  have hint : ∀ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat),
      Integrable (fun U : Config4D N L => ∏ F ∈ Γ, ψ F (extendBoxSUN lo U)) (μConfig4D N L) :=
    fun Γ _ => integrable_of_continuous_config4D (continuous_finsetProd Γ fun F _ => hcont F)
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun Γ hΓ =>
    integral_prod_cluster_eq lo ψ hloc Γ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1).trans hΛ) (Finset.mem_filter.mp hΓ).2

/-- Exact coupled 4D QCD partition function polymer representation. -/
theorem qcdPartitionFnCoupled_eq_polymerZR (N Nf : ℕ) (L : Fin 4 → ℕ) (lo : SiteZ4)
    (β : ℝ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) :
    qcdPartitionFnCoupled N L β κ Nf =
      (linkPartition N β) ^ (Fintype.card (Z2D4.Plaq4D L)) *
        polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers lo L) := by
  have hZpos := linkPartition_pos N β
  have hfac : ∀ U : Config4D N L,
      (∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf =
        (linkPartition N β) ^ (Fintype.card (Z2D4.Plaq4D L)) *
          ∑ Γ ∈ (boxLinkPolymers lo L).powerset.filter (IsCompatible vertIncompat),
            ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN lo U) := fun U => by
    rw [← qcd_integrand_eq_sum_compatible lo β hκ U, ← mul_assoc]
    exact congrArg (· * _) (by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_cancel₀ _ (pow_ne_zero _ hZpos.ne')])
  unfold qcdPartitionFnCoupled
  simp_rw [hfac]; rw [integral_const_mul]
  exact congrArg ((linkPartition N β) ^ (Fintype.card (Z2D4.Plaq4D L)) * ·)
    (integral_sum_compatible_eq_polymerZR lo (boxLinkPolymers lo L) Finset.Subset.rfl (qcdClusterIntegrand N Nf β κ)
      (fun _ _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV)
      (fun F => continuous_qcdClusterIntegrand_extendBoxSUN lo β hκ F))

/-- Explicit non-vacuous strong-gauge / heavy-quark convergence window for ALL `N ≥ 2, N_f ≥ 1`. -/
def InCoupledQCDWindow (N Nf : ℕ) (β κ : ℝ) : Prop :=
  0 ≤ β ∧
  6 * ((2 : ℝ) ^ 32) ^ 4 * (Real.exp (2 * β) - 1) ≤ 1 / 2 ∧
  |κ| ≤ 1 / 32 ∧
  (2 : ℝ) ^ 53 * |κ| ≤ 1 / 2 ∧
  (2 : ℝ) ^ 62 * (Nf : ℝ) * (N : ℝ) * |κ| ≤ 1 / 2

lemma abs_exp_sub_one_le_e_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ Real.exp 1 * |x| := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.one_le_exp h0])]
    have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2]; exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [abs_of_nonneg h0 ▸ hx])) h1
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]) (Real.exp_nonneg _)
  · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h0])]
    have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ => hf b]
    linarith

/-- General `R`-weighted bound `|qcdClusterIntegrand N Nf β κ F U| ≤ (e / R)^|F|` for any `R ≥ 1`. -/
theorem abs_qcdClusterIntegrand_le_of_R {N Nf : ℕ} {β κ R : ℝ} (hR1 : 1 ≤ R) (hβ : 0 ≤ β)
    (hPlaq : 6 * R ^ 4 * (Real.exp (2 * β) - 1) ≤ 1 / 2) (hκ32 : |κ| ≤ 1 / 32)
    (hκ1 : (2 : ℝ) ^ 21 * R * |κ| ≤ 1 / 2) (hκ2 : (2 : ℝ) ^ 30 * R * (Nf : ℝ) * (N : ℝ) * |κ| ≤ 1 / 2)
    (F : LinkClusterZ4) (U : LinkZ4 → CompactSU N) :
    |qcdClusterIntegrand N Nf β κ F U| ≤ (Real.exp 1 / R) ^ F.1.card := by
  classical
  have hRpos : 0 < R := by linarith
  have hq_le : ∀ E ∈ clustersInLinks F.1,
      |quarkLoopPerturb N Nf κ E U| ≤ Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card) := fun E hE => by
    have hEne : E.Nonempty := (mem_clustersInLinks_iff.mp hE).2.1
    have hEc : 1 ≤ E.card := Finset.one_le_card.mpr hEne
    have hpow : (16 * |κ|) ^ E.card ≤ 16 * |κ| := by
      have h16 : 16 * |κ| ≤ 1 := by linarith
      calc (16 * |κ|) ^ E.card = (16 * |κ|) * (16 * |κ|) ^ (E.card - 1) := by rw [← pow_succ', Nat.sub_add_cancel hEc]
        _ ≤ (16 * |κ|) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h16) (by positivity)
        _ = 16 * |κ| := mul_one _
    have hlog1 : 16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card ≤ 1 := by
      have hnn : (0 : ℝ) ≤ (Nf : ℝ) * (N : ℝ) * |κ| := by positivity
      have h256 : 16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ≤ (2 : ℝ) ^ 30 * R * (Nf : ℝ) * (N : ℝ) * |κ| := by
        have hR256 : (256 : ℝ) ≤ (2 : ℝ) ^ 30 * R := by nlinarith
        nlinarith
      have hle := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 16 * (Nf : ℝ) * (N : ℝ))
      linarith
    exact (abs_exp_sub_one_le_e_mul ((abs_quarkLoopLogWeight_le N Nf hκ32 hEne U).trans hlog1)).trans
      (mul_le_mul_of_nonneg_left (abs_quarkLoopLogWeight_le N Nf hκ32 hEne U) (Real.exp_nonneg _))
  have hmulR : R ^ F.1.card * |qcdClusterIntegrand N Nf β κ F U| ≤ Real.exp (F.1.card : ℝ) := by
    calc R ^ F.1.card * |qcdClusterIntegrand N Nf β κ F U|
        ≤ R ^ F.1.card * ∑ s ∈ coverPairs F.1,
            |(∏ p ∈ s.1, plaqPerturb N β (plaqHolSUNZ4 U p)) * (∏ E ∈ s.2, quarkLoopPerturb N Nf κ E U)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hRpos.le _)
      _ = ∑ s ∈ coverPairs F.1, R ^ F.1.card *
            ((∏ p ∈ s.1, |plaqPerturb N β (plaqHolSUNZ4 U p)|) * (∏ E ∈ s.2, |quarkLoopPerturb N Nf κ E U|)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
      _ ≤ ∑ s ∈ coverPairs F.1,
            (∏ _p ∈ s.1, R ^ 4 * (Real.exp (2 * β) - 1)) *
            (∏ E ∈ s.2, R ^ E.card * (Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card))) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have ⟨_, hs2, hcov⟩ := mem_coverPairs_iff.mp hs
          have hcard_le : F.1.card ≤ 4 * s.1.card + ∑ E ∈ s.2, E.card := by
            rw [← hcov]
            calc ((s.1.biUnion plaqEdgesZ4) ∪ (s.2.biUnion id)).card
                ≤ (s.1.biUnion plaqEdgesZ4).card + (s.2.biUnion id).card := Finset.card_union_le _ _
              _ ≤ (∑ p ∈ s.1, (plaqEdgesZ4 p).card) + ∑ E ∈ s.2, E.card :=
                  Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
              _ = 4 * s.1.card + ∑ E ∈ s.2, E.card := by congr 1; simp [card_plaqEdgesZ4, mul_comm]
          have hR_le : R ^ F.1.card ≤ (∏ _p ∈ s.1, R ^ 4) * (∏ E ∈ s.2, R ^ E.card) := by
            have h1 : (∏ _p ∈ s.1, R ^ 4) * (∏ E ∈ s.2, R ^ E.card) = R ^ (4 * s.1.card + ∑ E ∈ s.2, E.card) := by
              rw [Finset.prod_const, ← pow_mul, mul_comm 4, Finset.prod_pow_eq_pow_sum, ← pow_add]
            rw [h1]; exact pow_le_pow_right₀ hR1 hcard_le
          have hP_le : ∏ p ∈ s.1, |plaqPerturb N β (plaqHolSUNZ4 U p)| ≤ ∏ _p ∈ s.1, (Real.exp (2 * β) - 1) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ _
          have hQ_le : ∏ E ∈ s.2, |quarkLoopPerturb N Nf κ E U| ≤
              ∏ E ∈ s.2, Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun E hE => hq_le E (hs2 hE)
          calc R ^ F.1.card * ((∏ p ∈ s.1, |plaqPerturb N β (plaqHolSUNZ4 U p)|) * (∏ E ∈ s.2, |quarkLoopPerturb N Nf κ E U|))
              ≤ ((∏ _p ∈ s.1, R ^ 4) * (∏ E ∈ s.2, R ^ E.card)) *
                  ((∏ _p ∈ s.1, (Real.exp (2 * β) - 1)) *
                    (∏ E ∈ s.2, Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card))) :=
                mul_le_mul hR_le (mul_le_mul hP_le hQ_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                  (Finset.prod_nonneg fun _ _ => by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]))
                  (by positivity) (by positivity)
            _ = _ := by
                conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
                ring
      _ ≤ ∑ s ∈ (plaqsInLinks F.1).powerset ×ˢ (clustersInLinks F.1).powerset,
            (∏ _p ∈ s.1, R ^ 4 * (Real.exp (2 * β) - 1)) *
            (∏ E ∈ s.2, R ^ E.card * (Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => by have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β); positivity)
              (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (∏ _p ∈ plaqsInLinks F.1, (1 + R ^ 4 * (Real.exp (2 * β) - 1))) *
            (∏ E ∈ clustersInLinks F.1, (1 + R ^ E.card * (Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card)))) := by
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, Finset.prod_one_add, Finset.prod_one_add]
      _ ≤ (∏ _p ∈ plaqsInLinks F.1, Real.exp (R ^ 4 * (Real.exp (2 * β) - 1))) *
            (∏ E ∈ clustersInLinks F.1, Real.exp (R ^ E.card * (Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card)))) :=
          mul_le_mul
            (Finset.prod_le_prod (fun _ _ => by have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β); positivity)
              fun _ _ => by linarith [Real.add_one_le_exp (R ^ 4 * (Real.exp (2 * β) - 1))])
            (Finset.prod_le_prod (fun _ _ => by positivity)
              fun E _ => by linarith [Real.add_one_le_exp (R ^ E.card * (Real.exp 1 * (16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ E.card)))])
            (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
      _ = Real.exp ((plaqsInLinks F.1).card * (R ^ 4 * (Real.exp (2 * β) - 1)) +
            ∑ E ∈ clustersInLinks F.1, Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ E.card) := by
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1; congr 1
          · simp
          · refine Finset.sum_congr rfl fun E _ => ?_
            have hp : (16 * R * |κ|) ^ E.card = R ^ E.card * (16 * |κ|) ^ E.card := by
              rw [show 16 * R * |κ| = R * (16 * |κ|) by ring, mul_pow]
            rw [hp]; ring
      _ ≤ Real.exp (F.1.card : ℝ) := by
          refine Real.exp_le_exp.mpr ?_
          have hPcard : ((plaqsInLinks F.1).card : ℝ) ≤ 6 * (F.1.card : ℝ) := by
            have h1 : (plaqsInLinks F.1).card ≤ (F.1.biUnion incidentPlaqsZ4).card := Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : (F.1.biUnion incidentPlaqsZ4).card ≤ 6 * F.1.card :=
              Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => card_incidentPlaqsZ4_le_six _).trans_eq (by simp [mul_comm]))
            exact_mod_cast h1.trans h2
          have hPterm : ((plaqsInLinks F.1).card : ℝ) * (R ^ 4 * (Real.exp (2 * β) - 1)) ≤ (1 / 2) * (F.1.card : ℝ) := by
            have he0 : 0 ≤ R ^ 4 * (Real.exp (2 * β) - 1) := by have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β); positivity
            calc ((plaqsInLinks F.1).card : ℝ) * (R ^ 4 * (Real.exp (2 * β) - 1))
                ≤ (6 * (F.1.card : ℝ)) * (R ^ 4 * (Real.exp (2 * β) - 1)) := mul_le_mul_of_nonneg_right hPcard he0
              _ = (6 * R ^ 4 * (Real.exp (2 * β) - 1)) * (F.1.card : ℝ) := by ring
              _ ≤ (1 / 2) * (F.1.card : ℝ) := mul_le_mul_of_nonneg_right hPlaq (Nat.cast_nonneg _)
          have hQterm : ∑ E ∈ clustersInLinks F.1, Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ E.card ≤
              (1 / 2) * (F.1.card : ℝ) := by
            have hcov : clustersInLinks F.1 ⊆ F.1.biUnion fun e =>
                ((linkPolymersIn F.1).filter (fun G => e ∈ G.1)).image Subtype.val := fun E hE => by
              have hEc := mem_clustersInLinks_iff.mp hE
              rcases hEc.2.1 with ⟨e, he⟩
              exact Finset.mem_biUnion.mpr ⟨e, hEc.1 he,
                Finset.mem_image.mpr ⟨⟨E, hEc.2⟩, Finset.mem_filter.mpr ⟨mem_linkPolymersIn_iff.mpr hEc.1, he⟩, rfl⟩⟩
            have h21 : (2 : ℝ) ^ 17 * (16 * R * |κ|) = (2 : ℝ) ^ 21 * R * |κ| := by ring
            have hq : (2 : ℝ) ^ 17 * (16 * R * |κ|) ≤ 1 / 2 := by linarith
            calc ∑ E ∈ clustersInLinks F.1, Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ E.card
                ≤ ∑ e ∈ F.1, ∑ G ∈ (linkPolymersIn F.1).filter (fun G => e ∈ G.1),
                    Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ G.1.card := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans ?_
                  refine (sum_biUnion_le_nonneg F.1 _ _ fun _ => by positivity).trans ?_
                  exact Finset.sum_le_sum fun e _ => le_of_eq (Finset.sum_image fun _ _ _ _ h => Subtype.ext h)
              _ ≤ ∑ _e ∈ F.1, ((1 / 2 : ℝ)) := Finset.sum_le_sum fun e _ => by
                  rw [← Finset.sum_fiberwise_of_maps_to (g := fun G : LinkClusterZ4 => G.1.card) (t := Finset.Icc 1 F.1.card)
                    (fun G hG => Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr G.2.1,
                      Finset.card_le_card (mem_linkPolymersIn_iff.mp (Finset.mem_filter.mp hG).1)⟩)]
                  have hgrp : ∀ m ∈ Finset.Icc 1 F.1.card,
                      ∑ G ∈ ((linkPolymersIn F.1).filter (fun G => e ∈ G.1)).filter (fun G => G.1.card = m),
                        Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ G.1.card ≤
                        (2 * Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ)) * ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m := fun m _ => by
                    have hfilt : ((linkPolymersIn F.1).filter (fun G => e ∈ G.1)).filter (fun G => G.1.card = m) =
                        (linkPolymersIn F.1).filter (fun G => e ∈ G.1 ∧ G.1.card = m) := by ext G; simp [and_assoc]
                    rw [hfilt]
                    calc _ = (((linkPolymersIn F.1).filter (fun G => e ∈ G.1 ∧ G.1.card = m)).card : ℝ) *
                              (Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ m) := by
                            rw [Finset.sum_congr rfl fun G hG => by rw [(Finset.mem_filter.mp hG).2.2], Finset.sum_const, nsmul_eq_mul]
                      _ ≤ (2 * ((2 : ℝ) ^ 17) ^ m) * (Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ) * (16 * R * |κ|) ^ m) :=
                            mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkClusters_containing_le F.1 e m) (by positivity)
                      _ = (2 * Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ)) * ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m := by
                            have hp : ((2 : ℝ) ^ 17) ^ m * (16 * R * |κ|) ^ m = ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m := (mul_pow _ _ _).symm
                            rw [← hp]; ring
                  have hgeom : ∑ m ∈ Finset.Icc 1 F.1.card, ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m ≤
                      2 * ((2 : ℝ) ^ 17 * (16 * R * |κ|)) := by
                    have h1 := geom_sum_Icc_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (16 * R * |κ|)) (by linarith) 1 F.1.card
                    rw [pow_one] at h1
                    have hdiv : ((2 : ℝ) ^ 17 * (16 * R * |κ|)) / (1 - (2 : ℝ) ^ 17 * (16 * R * |κ|)) ≤
                        2 * ((2 : ℝ) ^ 17 * (16 * R * |κ|)) := by
                      rw [div_le_iff₀ (by linarith)]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (16 * R * |κ|) by positivity]
                    exact h1.trans hdiv
                  calc _ ≤ ∑ m ∈ Finset.Icc 1 F.1.card,
                          (2 * Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ)) * ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m :=
                        Finset.sum_le_sum hgrp
                    _ = (2 * Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ)) *
                          ∑ m ∈ Finset.Icc 1 F.1.card, ((2 : ℝ) ^ 17 * (16 * R * |κ|)) ^ m := (Finset.mul_sum _ _ _).symm
                    _ ≤ (2 * Real.exp 1 * 16 * (Nf : ℝ) * (N : ℝ)) * (2 * ((2 : ℝ) ^ 17 * (16 * R * |κ|))) :=
                        mul_le_mul_of_nonneg_left hgeom (by positivity)
                    _ ≤ (2 * 4 * 16 * (Nf : ℝ) * (N : ℝ)) * (2 * ((2 : ℝ) ^ 21 * R * |κ|)) := by
                        rw [h21]
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [exp_one_le_four]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                          (by positivity)
                    _ ≤ (2 : ℝ) ^ 30 * R * (Nf : ℝ) * (N : ℝ) * |κ| := by
                        have hnum : (2 * 4 * 16 * 2 * (2 : ℝ) ^ 21) ≤ (2 : ℝ) ^ 30 := by norm_num
                        have hnn : (0 : ℝ) ≤ R * (Nf : ℝ) * (N : ℝ) * |κ| := by positivity
                        nlinarith
                    _ ≤ 1 / 2 := hκ2
              _ = (1 / 2) * (F.1.card : ℝ) := by simp [mul_comm]
          exact (add_le_add hPterm hQterm).trans_eq (by ring)
  calc |qcdClusterIntegrand N Nf β κ F U|
      = (R ^ F.1.card * |qcdClusterIntegrand N Nf β κ F U|) / R ^ F.1.card := by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hRpos.ne')]
    _ ≤ Real.exp (F.1.card : ℝ) / R ^ F.1.card := div_le_div_of_nonneg_right hmulR (pow_nonneg hRpos.le _)
    _ = (Real.exp 1 / R) ^ F.1.card := by rw [div_pow, ← Real.exp_nat_mul, mul_one]

/-- Pointwise `2^32`-weighted bound `|qcdClusterIntegrand N Nf β κ F U| ≤ (e / 2^32)^|F|` in `InCoupledQCDWindow`. -/
theorem abs_qcdClusterIntegrand_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (F : LinkClusterZ4) (U : LinkZ4 → CompactSU N) :
    |qcdClusterIntegrand N Nf β κ F U| ≤ (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card :=
  abs_qcdClusterIntegrand_le_of_R (by norm_num) hW.1 hW.2.1 hW.2.2.1 (by linarith [hW.2.2.2.1]) (by linarith [hW.2.2.2.2]) F U

/-- Uniform polymer activity bound `|qcdPolymerActivity N Nf β κ F| ≤ (e / 2^32)^|F|`. -/
theorem abs_qcdPolymerActivity_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (F : LinkClusterZ4) :
    |qcdPolymerActivity N Nf β κ F| ≤ (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by
  have hint : Integrable (fun u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N =>
      qcdClusterIntegrand N Nf β κ F (extendByOneSUN u)) (Measure.pi fun _ => suNHaarMeasure N) := by
    refine integrable_of_continuous_finsetLinksSUN (continuous_finsetSum _ fun s hs => Continuous.mul
      (continuous_finsetProd _ fun p hp => (continuous_plaqPerturb N β).comp
        (continuous_plaqHolSUNZ4_extend (mem_plaqsInLinks_iff.mp ((mem_coverPairs_iff.mp hs).1 hp))))
      (continuous_finsetProd _ fun E hE => ?_))
    have hEF : E ⊆ F.1 := (mem_clustersInLinks_iff.mp ((mem_coverPairs_iff.mp hs).2.1 hE)).1
    refine (Real.continuous_exp.comp (continuous_const.mul (continuous_tsum (fun n => ?_)
      ((((summable_geometric_of_lt_one (r := 16 * |κ|) (by positivity) (by linarith [hW.2.2.1])).mul_left (16 * |κ|)).mul_left
        (8 * (N : ℝ))).congr fun n => by rw [pow_succ'])
      fun n u => walkContrib_term_norm_le κ E (extendByOneSUN u) n))).sub continuous_const
    refine continuous_const.mul (Complex.continuous_re.comp (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun t _ => ?_))
    by_cases hc : walkEnd x t = x ∧ walkEdges x t = E
    · simp only [hc, and_self, ↓reduceIte]
      refine continuous_const.mul ((continuous_suN_trace N).comp ?_)
      have hhol : ∀ {m : ℕ} (x₀ : SiteZ4) (r : Fin m → DirStep), walkEdges x₀ r ⊆ F.1 →
          Continuous (fun u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N => walkHol (extendByOneSUN u) x₀ r) := by
        intro m; induction m with
        | zero => intros; exact continuous_const
        | succ k ih =>
          intro x₀ r hsub; rw [walkEdges, Finset.insert_subset_iff] at hsub
          have hc1 : Continuous (fun u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N => stepColorMat (extendByOneSUN u) x₀ (r 0)) := by
            unfold stepColorMat
            have h1 : ∀ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N,
                extendByOneSUN u (stepLinkZ4 x₀ (r 0)) = u ⟨stepLinkZ4 x₀ (r 0), hsub.1⟩ := fun _ => dif_pos hsub.1
            simp_rw [h1]; split_ifs <;> [exact (continuous_apply _).inv; exact continuous_apply _]
          exact hc1.mul (ih _ _ hsub.2)
      exact hhol x t (hc.2.symm ▸ hEF)
    · simp only [hc, ↓reduceIte]; exact continuous_const
  calc |qcdPolymerActivity N Nf β κ F|
      = ‖∫ u, qcdClusterIntegrand N Nf β κ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖qcdClusterIntegrand N Nf β κ F (extendByOneSUN u)‖ ∂(Measure.pi fun _ => suNHaarMeasure N) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card ∂(Measure.pi fun _ => suNHaarMeasure N) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [Real.norm_eq_abs]; exact abs_qcdClusterIntegrand_le hW F _
    _ = (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by simp

private def shiftCoverPair (w : SiteZ4) :
    (Finset PlaqZ4 × Finset (Finset LinkZ4)) ↪ (Finset PlaqZ4 × Finset (Finset LinkZ4)) where
  toFun s := (s.1.map (Z2D4Bulk.shiftPlaqZ4 w), s.2.map ⟨Finset.map (shiftLinkZ4Emb w), Finset.map_injective _⟩)
  inj' _ _ h := Prod.ext (Finset.map_injective _ (congrArg Prod.fst h)) (Finset.map_injective _ (congrArg Prod.snd h))

private lemma shiftCoverPair_apply (w : SiteZ4) (s : Finset PlaqZ4 × Finset (Finset LinkZ4)) :
    shiftCoverPair w s = (s.1.map (Z2D4Bulk.shiftPlaqZ4 w), s.2.map ⟨Finset.map (shiftLinkZ4Emb w), Finset.map_injective _⟩) := rfl

private lemma map_shiftCoverPair_coverPairs (w : SiteZ4) (F : Finset LinkZ4) :
    (coverPairs F).map (shiftCoverPair w) = coverPairs (F.map (shiftLinkZ4Emb w)) := by
  let nw : SiteZ4 := fun ρ => -w ρ
  have hL : ∀ (a b : SiteZ4) (_ : ∀ ρ, a ρ + b ρ = 0) (e : LinkZ4), shiftLinkZ4Emb a (shiftLinkZ4Emb b e) = e :=
    fun a b h e => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4]; linarith [h ρ])
  have hP : ∀ (a b : SiteZ4) (_ : ∀ ρ, a ρ + b ρ = 0) (p : PlaqZ4), Z2D4Bulk.shiftPlaqZ4 a (Z2D4Bulk.shiftPlaqZ4 b p) = p :=
    fun a b h p => Prod.ext rfl (funext fun ρ => by simp [Z2D4Bulk.shiftPlaqZ4_apply, Z2D4Bulk.shiftSiteZ4]; linarith [h ρ])
  have hfwd : ∀ (a : SiteZ4) (A : Finset LinkZ4) (s : Finset PlaqZ4 × Finset (Finset LinkZ4)),
      s ∈ coverPairs A → shiftCoverPair a s ∈ coverPairs (A.map (shiftLinkZ4Emb a)) := fun a A s hs => by
    have ⟨hs1, hs2, hcov⟩ := mem_coverPairs_iff.mp hs
    refine mem_coverPairs_iff.mpr ⟨?_, ?_, ?_⟩
    · intro q hq; rw [shiftCoverPair_apply] at hq; rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      refine mem_plaqsInLinks_iff.mpr ?_
      rw [Z2D4Bulk.shiftPlaqZ4_edges]; intro e he; rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      exact Finset.mem_map_of_mem _ (mem_plaqsInLinks_iff.mp (hs1 hp) he₀)
    · intro E' hE'; rw [shiftCoverPair_apply] at hE'; rcases Finset.mem_map.mp hE' with ⟨E, hE, rfl⟩
      have hEc := mem_clustersInLinks_iff.mp (hs2 hE)
      exact mem_clustersInLinks_iff.mpr ⟨Finset.map_subset_map.mpr hEc.1, hEc.2.1.map, isVertConnectedZ4_map_shift a hEc.2.2⟩
    · ext e; rw [shiftCoverPair_apply]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_map, id_eq]
      constructor
      · rintro (⟨_, ⟨p, hp, rfl⟩, hep⟩ | ⟨_, ⟨E, hE, rfl⟩, heE⟩)
        · rw [Z2D4Bulk.shiftPlaqZ4_edges, Finset.mem_map] at hep; rcases hep with ⟨e₀, he₀, rfl⟩
          exact ⟨e₀, hcov ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, he₀⟩), rfl⟩
        · rcases Finset.mem_map.mp heE with ⟨e₀, he₀, rfl⟩
          exact ⟨e₀, hcov ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hE, he₀⟩), rfl⟩
      · rintro ⟨e₀, he₀, rfl⟩; rw [← hcov, Finset.mem_union] at he₀
        rcases he₀ with hp | hE
        · rcases Finset.mem_biUnion.mp hp with ⟨p, hp, hep⟩
          exact Or.inl ⟨_, ⟨p, hp, rfl⟩, by rw [Z2D4Bulk.shiftPlaqZ4_edges]; exact Finset.mem_map_of_mem _ hep⟩
        · rcases Finset.mem_biUnion.mp hE with ⟨E, hE, heE⟩
          exact Or.inr ⟨_, ⟨E, hE, rfl⟩, Finset.mem_map_of_mem _ heE⟩
  ext s'; simp only [Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hfwd w F s hs
  · intro hs'
    have hinvF : (F.map (shiftLinkZ4Emb w)).map (shiftLinkZ4Emb nw) = F := by
      ext e; simp only [Finset.mem_map]
      exact ⟨fun ⟨_, ⟨e₀, he₀, rfl⟩, h⟩ => by rw [← h, hL nw w (fun ρ => by simp [nw])]; exact he₀,
        fun he => ⟨_, ⟨e, he, rfl⟩, hL nw w (fun ρ => by simp [nw]) e⟩⟩
    have hmem := hinvF ▸ hfwd nw (F.map (shiftLinkZ4Emb w)) s' hs'
    refine ⟨shiftCoverPair nw s', hmem, Prod.ext ?_ ?_⟩
    · ext p; rw [shiftCoverPair_apply, shiftCoverPair_apply]; simp only [Finset.mem_map]
      exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, h⟩ => by rw [← h, hP w nw (fun ρ => by simp [nw])]; exact hq,
        fun hp => ⟨_, ⟨p, hp, rfl⟩, hP w nw (fun ρ => by simp [nw]) p⟩⟩
    · ext E; rw [shiftCoverPair_apply, shiftCoverPair_apply]; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      have hEinv : ∀ A : Finset LinkZ4, (A.map (shiftLinkZ4Emb nw)).map (shiftLinkZ4Emb w) = A := fun A => by
        ext e; simp only [Finset.mem_map]
        exact ⟨fun ⟨_, ⟨e₀, he₀, rfl⟩, h⟩ => by rw [← h, hL w nw (fun ρ => by simp [nw])]; exact he₀,
          fun he => ⟨_, ⟨e, he, rfl⟩, hL w nw (fun ρ => by simp [nw]) e⟩⟩
      exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, h⟩ => by rw [← h, hEinv]; exact hA, fun hE => ⟨_, ⟨E, hE, rfl⟩, hEinv E⟩⟩

private lemma qcdClusterIntegrand_shift {N Nf : ℕ} (β κ : ℝ) (w : SiteZ4) (F : LinkClusterZ4)
    (U V : LinkZ4 → CompactSU N) (hUV : ∀ e : LinkZ4, V (shiftLinkZ4Emb w e) = U e) :
    qcdClusterIntegrand N Nf β κ (shiftLinkClusterZ4 w F) V = qcdClusterIntegrand N Nf β κ F U := by
  have hUV' : ∀ (μ : Fin 4) (x : SiteZ4), V (μ, Z2D4Bulk.shiftSiteZ4 w x) = U (μ, x) := fun μ x => hUV (μ, x)
  have hP_shift : ∀ p : PlaqZ4, plaqHolSUNZ4 V (Z2D4Bulk.shiftPlaqZ4 w p) = plaqHolSUNZ4 U p := fun p => by
    simp only [plaqHolSUNZ4, Z2D4Bulk.shiftPlaqZ4_apply]
    have hst : ∀ μ : Fin 4, stepZ4 (Z2D4Bulk.shiftSiteZ4 w p.2) μ = Z2D4Bulk.shiftSiteZ4 w (stepZ4 p.2 μ) := fun μ =>
      funext fun ρ => by by_cases h : ρ = μ <;> (simp [stepZ4, Z2D4Bulk.shiftSiteZ4, h]; try ring)
    rw [hst, hst]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hUV' _ _) (hUV' _ _)) (congrArg Inv.inv (hUV' _ _))) (congrArg Inv.inv (hUV' _ _))
  unfold qcdClusterIntegrand
  change ∑ s ∈ coverPairs (F.1.map (shiftLinkZ4Emb w)), _ = _
  rw [← map_shiftCoverPair_coverPairs w F.1, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [shiftCoverPair_apply]
  exact congrArg₂ (· * ·)
    (by rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb N β) (hP_shift p))
    (by rw [Finset.prod_map]; exact Finset.prod_congr rfl (fun E _ => by
      change quarkLoopPerturb N Nf κ (E.map (shiftLinkZ4Emb w)) V = quarkLoopPerturb N Nf κ E U
      rw [quarkLoopPerturb_shift]; exact quarkLoopPerturb_eq_of_eq_on fun e _ => hUV e))

/-- Exact `ℤ⁴`-translation invariance of the coupled 4D QCD polymer activity. -/
theorem qcdPolymerActivity_shift (N Nf : ℕ) (β κ : ℝ) (w : SiteZ4) (F : LinkClusterZ4) :
    qcdPolymerActivity N Nf β κ (shiftLinkClusterZ4 w F) = qcdPolymerActivity N Nf β κ F := by
  let lo : SiteZ4 := fun ρ => F.1.inf' F.2.1 (fun e => e.2 ρ)
  let L : Fin 4 → ℕ := fun ρ => (F.1.sup' F.2.1 (fun e => e.2 ρ) - lo ρ).toNat + 1
  have hF_in : ∀ e ∈ F.1, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e := fun e he => by
    rw [exists_embedLinkZ4_iff]
    have hlo : ∀ ρ, lo ρ ≤ e.2 ρ := fun ρ => Finset.inf'_le (f := fun e' : LinkZ4 => e'.2 ρ) he
    have hhi : ∀ ρ, e.2 ρ ≤ F.1.sup' F.2.1 (fun e' => e'.2 ρ) := fun ρ => Finset.le_sup' (f := fun e' : LinkZ4 => e'.2 ρ) he
    exact ⟨fun ρ => ⟨hlo ρ, by have := hhi ρ; simp only [L]; omega⟩, by have := hhi e.1; simp only [L]; omega⟩
  have hFs_in : ∀ e ∈ (shiftLinkClusterZ4 w F).1, ∃ e4 : Link4D L, embedLinkZ4 (shiftSiteZ4 w lo) e4 = e := fun e he => by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    rcases hF_in e₀ he₀ with ⟨e4, rfl⟩
    exact ⟨e4, Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, embedSiteZ4]; ring)⟩
  unfold qcdPolymerActivity
  rw [← integral_config4D_extendBoxSUN_eq_finsetLinkZ4 (shiftSiteZ4 w lo) (shiftLinkClusterZ4 w F).1 hFs_in
        (qcdClusterIntegrand N Nf β κ (shiftLinkClusterZ4 w F)) (fun _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV),
      ← integral_config4D_extendBoxSUN_eq_finsetLinkZ4 lo F.1 hF_in
        (qcdClusterIntegrand N Nf β κ F) (fun _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    qcdClusterIntegrand_shift β κ w F (extendBoxSUN lo U) (extendBoxSUN (shiftSiteZ4 w lo) U) (extendBoxSUN_shift lo w U))

/-- Weight functions `a(F) = |F|` and `b(F) = 2 |F|` for two-weight Kotecký–Preiss decay. -/
def aQCD (F : LinkClusterZ4) : ℝ := (F.1.card : ℝ)
def bQCD (F : LinkClusterZ4) : ℝ := 2 * (F.1.card : ℝ)

/-- **Joint Coupled 4D QCD Two-Weight Kotecký–Preiss Convergence (`N ≥ 2, N_f ≥ 1`):**
Holds uniformly across ALL finite link sets `U ⊂ LinkZ4` throughout `InCoupledQCDWindow N Nf β κ`. -/
theorem koteckyPreissDecayCond_qcd_4d {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U : Finset LinkZ4) :
    KoteckyPreissDecayCond vertIncompat (fun F => (qcdPolymerActivity N Nf β κ F : ℂ)) aQCD bQCD
      (linkPolymersIn U) := by
  refine ⟨fun F _ => Nat.cast_nonneg _, fun F _ => by unfold bQCD; positivity, fun F₀ _ => ?_⟩
  have hnb : closedNbhd vertIncompat (linkPolymersIn U) F₀ ⊆
      (linkVertsZ4 F₀.1).biUnion fun v => (siteIncidentLinksZ4 v).biUnion fun e =>
        (linkPolymersIn U).filter (fun F => e ∈ F.1) := fun F hF => by
    have ⟨hFU, hinc⟩ := Finset.mem_filter.mp hF
    rcases Finset.not_disjoint_iff.mp hinc with ⟨v, hv₀, hvF⟩
    rcases Finset.mem_biUnion.mp hvF with ⟨e, heF, hve⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv₀, Finset.mem_biUnion.mpr ⟨e, mem_siteIncidentLinksZ4_iff.mpr hve,
      Finset.mem_filter.mpr ⟨hFU, heF⟩⟩⟩
  have hq_le : (2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32) ≤ 1 / 128 := by
    have he4 : Real.exp 4 ≤ 256 := by
      have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]; calc (Real.exp 1) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_four 4
        _ = 256 := by norm_num
    nlinarith
  have hsingle : ∀ e : LinkZ4,
      ∑ F ∈ (linkPolymersIn U).filter (fun F => e ∈ F.1),
        ‖(qcdPolymerActivity N Nf β κ F : ℂ)‖ * Real.exp (aQCD F + bQCD F) ≤ 1 / 32 := fun e => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : LinkClusterZ4 => F.1.card) (t := Finset.Icc 1 U.card)
      (fun F hF => Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr F.2.1,
        Finset.card_le_card (mem_linkPolymersIn_iff.mp (Finset.mem_filter.mp hF).1)⟩)]
    have hterm : ∀ m ∈ Finset.Icc 1 U.card,
        ∑ F ∈ ((linkPolymersIn U).filter (fun F => e ∈ F.1)).filter (fun F => F.1.card = m),
          ‖(qcdPolymerActivity N Nf β κ F : ℂ)‖ * Real.exp (aQCD F + bQCD F) ≤
          2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ^ m := fun m _ => by
      have hfilt : ((linkPolymersIn U).filter (fun F => e ∈ F.1)).filter (fun F => F.1.card = m) =
          (linkPolymersIn U).filter (fun F => e ∈ F.1 ∧ F.1.card = m) := by ext F; simp [and_assoc]
      rw [hfilt]
      calc _ ≤ ∑ _F ∈ (linkPolymersIn U).filter (fun F => e ∈ F.1 ∧ F.1.card = m),
                (Real.exp 4 / (2 : ℝ) ^ 32) ^ m := Finset.sum_le_sum fun F hF => by
              have hcard := (Finset.mem_filter.mp hF).2.2
              rw [Complex.norm_real, Real.norm_eq_abs, aQCD, bQCD, hcard,
                show (m : ℝ) + 2 * (m : ℝ) = (m : ℝ) * 3 by ring, Real.exp_nat_mul]
              calc |qcdPolymerActivity N Nf β κ F| * (Real.exp 3) ^ m
                  ≤ (Real.exp 1 / (2 : ℝ) ^ 32) ^ m * (Real.exp 3) ^ m :=
                    mul_le_mul_of_nonneg_right (hcard ▸ abs_qcdPolymerActivity_le hW F) (by positivity)
                _ = (Real.exp 4 / (2 : ℝ) ^ 32) ^ m := by
                    rw [← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num
        _ = (((linkPolymersIn U).filter (fun F => e ∈ F.1 ∧ F.1.card = m)).card : ℝ) * (Real.exp 4 / (2 : ℝ) ^ 32) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ((2 : ℝ) ^ 17) ^ m) * (Real.exp 4 / (2 : ℝ) ^ 32) ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkClusters_containing_le U e m) (by positivity)
        _ = 2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ^ m := by rw [mul_pow]; ring
    have hgeom : ∑ m ∈ Finset.Icc 1 U.card, ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ^ m ≤
        2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) := by
      have h1 := geom_sum_Icc_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) (by linarith) 1 U.card
      rw [pow_one] at h1
      have hdiv : ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) / (1 - (2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ≤
          2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32) by positivity]
      exact h1.trans hdiv
    calc _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ^ m := Finset.sum_le_sum hterm
      _ = 2 * ∑ m ∈ Finset.Icc 1 U.card, ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32)) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * ((2 : ℝ) ^ 17 * (Real.exp 4 / (2 : ℝ) ^ 32))) := mul_le_mul_of_nonneg_left hgeom zero_le_two
      _ ≤ 1 / 32 := by linarith
  calc ∑ F ∈ closedNbhd vertIncompat (linkPolymersIn U) F₀,
          ‖(qcdPolymerActivity N Nf β κ F : ℂ)‖ * Real.exp (aQCD F + bQCD F)
      ≤ ∑ v ∈ linkVertsZ4 F₀.1, ∑ e ∈ siteIncidentLinksZ4 v,
          ∑ F ∈ (linkPolymersIn U).filter (fun F => e ∈ F.1),
            ‖(qcdPolymerActivity N Nf β κ F : ℂ)‖ * Real.exp (aQCD F + bQCD F) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hnb fun _ _ _ => by positivity).trans ?_
        refine (sum_biUnion_le_nonneg (linkVertsZ4 F₀.1) _ _ fun _ => by positivity).trans ?_
        exact Finset.sum_le_sum fun v _ => sum_biUnion_le_nonneg (siteIncidentLinksZ4 v) _ _ fun _ => by positivity
    _ ≤ ∑ _v ∈ linkVertsZ4 F₀.1, ∑ _e ∈ siteIncidentLinksZ4 _, (1 / 32 : ℝ) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hsingle e
    _ ≤ (2 * (F₀.1.card : ℝ)) * (8 * (1 / 32 : ℝ)) := by
        have h1 : ∀ v : SiteZ4, ∑ _e ∈ siteIncidentLinksZ4 v, (1 / 32 : ℝ) ≤ 8 * (1 / 32 : ℝ) := fun v => by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_siteIncidentLinksZ4_le v) (by positivity)
        calc _ ≤ ∑ _v ∈ linkVertsZ4 F₀.1, (8 * (1 / 32 : ℝ)) := Finset.sum_le_sum fun v _ => h1 v
          _ = ((linkVertsZ4 F₀.1).card : ℝ) * (8 * (1 / 32 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (F₀.1.card : ℝ)) * (8 * (1 / 32 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkVertsZ4_le F₀.1) (by positivity)
    _ ≤ aQCD F₀ := by unfold aQCD; linarith [Nat.cast_nonneg (α := ℝ) F₀.1.card]

/-- Strict positivity of the coupled 4D dynamical-quark QCD partition function throughout `InCoupledQCDWindow`. -/
theorem qcdPartitionFnCoupled_pos {N Nf : ℕ} (L : Fin 4 → ℕ) {β κ : ℝ}
    (hW : InCoupledQCDWindow N Nf β κ) : 0 < qcdPartitionFnCoupled N L β κ Nf := by
  rw [qcdPartitionFnCoupled_eq_polymerZR N Nf L 0 β hW.2.2.1]
  have hKP := (koteckyPreissDecayCond_qcd_4d hW (boxLinksZ4 0 L)).toKoteckyPreissCond
  have hpos := (polymerZR_pos_and_erase_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm)
    hKP (boxLinkPolymers 0 L) Finset.Subset.rfl).1
  exact mul_pos (pow_pos (linkPartition_pos N β) _) hpos

/-- Explicit non-vacuity witness showing `InCoupledQCDWindow N Nf β κ` is nonempty for ALL `N, Nf : ℕ`. -/
theorem exists_inCoupledQCDWindow (N Nf : ℕ) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ InCoupledQCDWindow N Nf β κ := by
  let β₀ : ℝ := 1 / (2 : ℝ) ^ 136
  let κ₀ : ℝ := 1 / ((2 : ℝ) ^ 64 * ((Nf : ℝ) + 1) * ((N : ℝ) + 1))
  refine ⟨β₀, κ₀, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · have h2β : 2 * β₀ ≤ 1 := by norm_num [β₀]
    have hexp : Real.exp (2 * β₀) - 1 ≤ Real.exp 1 * (2 * β₀) := by
      have h := abs_exp_sub_one_le_e_mul (x := 2 * β₀) (by rw [abs_of_nonneg (by positivity)]; exact h2β)
      rw [abs_of_nonneg (by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * β₀)]),
        abs_of_nonneg (by positivity)] at h; exact h
    have he4 := exp_one_le_four
    calc 6 * ((2 : ℝ) ^ 32) ^ 4 * (Real.exp (2 * β₀) - 1)
        ≤ 6 * ((2 : ℝ) ^ 32) ^ 4 * (Real.exp 1 * (2 * β₀)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 6 * ((2 : ℝ) ^ 32) ^ 4 * (4 * (2 * β₀)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right he4 (by positivity)) (by positivity)
      _ ≤ 1 / 2 := by norm_num [β₀]
  · rw [abs_of_pos (by positivity : 0 < κ₀)]
    have hd : (32 : ℝ) ≤ (2 : ℝ) ^ 64 * ((Nf : ℝ) + 1) * ((N : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (Nf : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Nf]
      have h2 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hd
  · rw [abs_of_pos (by positivity : 0 < κ₀)]
    have h1 : (1 : ℝ) ≤ (Nf : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Nf]
    have h2 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  · rw [abs_of_pos (by positivity : 0 < κ₀)]
    have h1 : (Nf : ℝ) ≤ (Nf : ℝ) + 1 := by linarith
    have h2 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hprod : (Nf : ℝ) * (N : ℝ) ≤ ((Nf : ℝ) + 1) * ((N : ℝ) + 1) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
