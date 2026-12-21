/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.QCDThermo

/-!
# Coupled 4D Dynamical-Quark QCD: Volume-Uniform Exponential Decay of Connected Local Correlations

Volume-uniform exponential decay of connected local two-point correlations in coupled 4D `SU(N)`
Lattice QCD with `N_f` dynamical Wilson quarks (`N ≥ 2, N_f ≥ 1`) throughout `InCoupledQCDWindow`.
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

/-- Coupled 4D dynamical-quark QCD expectation of a real gauge observable `f : Config4D N L → ℝ`. -/
def qcdExpectReal (N Nf : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (f : Config4D N L → ℝ) : ℝ :=
  (∫ U : Config4D N L, f U * ((∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf) ∂(μConfig4D N L)) /
    qcdPartitionFnCoupled N L β κ Nf

/-- `ℓ¹` distance on `ℤ⁴`. -/
def siteL1Dist (u v : SiteZ4) : ℕ := ∑ ρ : Fin 4, (u ρ - v ρ).natAbs

lemma siteL1Dist_tri (u v w : SiteZ4) : siteL1Dist u w ≤ siteL1Dist u v + siteL1Dist v w := by
  unfold siteL1Dist; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ρ _ => by rw [show u ρ - w ρ = (u ρ - v ρ) + (v ρ - w ρ) by ring]; exact Int.natAbs_add_le _ _

lemma siteL1Dist_symm (u v : SiteZ4) : siteL1Dist u v = siteL1Dist v u := Finset.sum_congr rfl fun ρ _ => by rw [← Int.natAbs_neg, neg_sub]

private lemma siteL1Dist_le_one_of_linkEnds {e : LinkZ4} {u v : SiteZ4} (hu : u ∈ linkEndsZ4 e) (hv : v ∈ linkEndsZ4 e) : siteL1Dist u v ≤ 1 := by
  simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hstep : siteL1Dist e.2 (stepZ4 e.2 e.1) ≤ 1 := by unfold siteL1Dist; rw [Finset.sum_eq_single e.1 (fun ρ _ hne => by simp [stepZ4, hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp [stepZ4]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [siteL1Dist]
  · exact hstep
  · rw [siteL1Dist_symm]; exact hstep
  · simp [siteL1Dist]

lemma siteL1Dist_le_card_of_vertConnected {F : LinkClusterZ4} {u v : SiteZ4}
    (hu : u ∈ linkVertsZ4 F.1) (hv : v ∈ linkVertsZ4 F.1) : siteL1Dist u v ≤ F.1.card := by
  rcases Finset.mem_biUnion.mp hu with ⟨a, ha, hua⟩; rcases Finset.mem_biUnion.mp hv with ⟨b, hb, hvb⟩
  have hstep : ∀ (n : ℕ) (U : Finset LinkZ4) {x y : LinkZ4} {p q : SiteZ4}, U.card = n → x ∈ U → p ∈ linkEndsZ4 x → q ∈ linkEndsZ4 y →
      Relation.ReflTransGen (linkAdjInZ4 U) x y → siteL1Dist p q ≤ n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U x y p q hCard hx hp hq hPath
      by_cases hyx : y = x
      · subst y; have := Finset.card_pos.mpr ⟨x, hx⟩; exact (siteL1Dist_le_one_of_linkEnds hp hq).trans (by omega)
      · have hLift : ∀ {c}, Relation.ReflTransGen (linkAdjInZ4 U) x c → c ≠ x →
            ∃ r ∈ U.erase x, ¬ Disjoint (linkEndsZ4 x) (linkEndsZ4 r) ∧ Relation.ReflTransGen (linkAdjInZ4 (U.erase x)) r c := by
          intro c hP; induction hP with
          | refl => intro hne; exact absurd rfl hne
          | @tail s t _ hst ihP =>
            intro htx; by_cases hsx : s = x
            · subst s; exact ⟨t, Finset.mem_erase.mpr ⟨htx, hst.2.1⟩, hst.2.2, .refl⟩
            · rcases ihP hsx with ⟨r, hr, hxr, hrs⟩
              exact ⟨r, hr, hxr, hrs.tail ⟨Finset.mem_erase.mpr ⟨hsx, hst.1⟩, Finset.mem_erase.mpr ⟨htx, hst.2.1⟩, hst.2.2⟩⟩
        rcases hLift hPath hyx with ⟨r, hr, hxr, hry⟩; rcases Finset.not_disjoint_iff.mp hxr with ⟨w, hwx, hwr⟩
        have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hx; omega
        exact (siteL1Dist_tri p w q).trans (Nat.add_le_add (siteL1Dist_le_one_of_linkEnds hp hwx)
          (ih (n - 1) (by omega) (U.erase x) (by rw [Finset.card_erase_of_mem hx, hCard]) hr hwr hq hry) |>.trans (by omega))
  exact hstep F.1.card F.1 rfl ha hua hvb (F.2.2 a ha b hb)

/-- Polymers in `Λ` whose vertices intersect `V ⊂ ℤ⁴`. -/
def touchVerts (Λ : Finset LinkClusterZ4) (V : Finset SiteZ4) : Finset LinkClusterZ4 := Λ.filter (fun F => ¬ Disjoint (linkVertsZ4 F.1) V)
lemma touchVerts_subset (Λ : Finset LinkClusterZ4) (V : Finset SiteZ4) : touchVerts Λ V ⊆ Λ := Finset.filter_subset _ Λ

private lemma exp_sum_card_mul (Γ : Finset LinkClusterZ4) (c₁ c₂ : ℝ) :
    Real.exp (∑ F ∈ Γ, c₁ * (F.1.card : ℝ)) * Real.exp (∑ F ∈ Γ, c₂ * (F.1.card : ℝ)) = Real.exp (∑ F ∈ Γ, (c₁ + c₂) * (F.1.card : ℝ)) := by
  rw [← Real.exp_add, ← Finset.sum_add_distrib]; exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)

private lemma prod_qcdWeight_mul_exp (Γ : Finset LinkClusterZ4) (k : ℝ) :
    (∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * Real.exp (∑ F ∈ Γ, k * (F.1.card : ℝ)) = ∏ F ∈ Γ, (Real.exp (1 + k) / (2 : ℝ) ^ 32) ^ F.1.card := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun F _ => by rw [mul_comm k, Real.exp_nat_mul, ← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]

/-- Sum of `(e^c / 2^32)^|G|` over all clusters touching `V` (via `Finset.sum_comm`). -/
lemma sum_touchVerts_le (U : Finset LinkZ4) (V : Finset SiteZ4) {c : ℝ} (hc : c ≤ 5) :
    ∑ G ∈ touchVerts (linkPolymersIn U) V, (Real.exp c / (2 : ℝ) ^ 32) ^ G.1.card ≤ (V.card : ℝ) := by
  let w : LinkClusterZ4 → ℝ := fun G => (Real.exp c / (2 : ℝ) ^ 32) ^ G.1.card
  have hw_nn : ∀ G, 0 ≤ w G := fun G => by positivity
  calc ∑ G ∈ touchVerts (linkPolymersIn U) V, w G
      ≤ ∑ G ∈ touchVerts (linkPolymersIn U) V, ∑ v ∈ V, if v ∈ linkVertsZ4 G.1 then w G else 0 :=
        Finset.sum_le_sum fun G hG => by
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hG).2 with ⟨v, hvG, hvV⟩
          exact (if_pos hvG).symm.trans_le (Finset.single_le_sum (f := fun u => if u ∈ linkVertsZ4 G.1 then w G else 0)
            (fun u _ => by split_ifs; exact hw_nn G; exact le_rfl) hvV)
    _ = ∑ v ∈ V, ∑ G ∈ touchVerts (linkPolymersIn U) V, if v ∈ linkVertsZ4 G.1 then w G else 0 := Finset.sum_comm
    _ ≤ ∑ v ∈ V, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
        rw [← Finset.sum_filter]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun G hG => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1, (Finset.mem_filter.mp hG).2⟩) fun _ _ _ => hw_nn _).trans
          (sum_linkClusters_touching_vertex_le U v hc)
    _ = (V.card : ℝ) := by simp

lemma sum_forb_qcdActivity_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (U S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) :
    ∑ G ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)), |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G + bQCD G) ≤ 2 * (S.card : ℝ) + ∑ F ∈ Γ, 2 * (F.1.card : ℝ) := by
  have hterm : ∀ G : LinkClusterZ4, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G + bQCD G) ≤ (Real.exp 4 / (2 : ℝ) ^ 32) ^ G.1.card := fun G => by rw [aQCD, bQCD, show (G.1.card : ℝ) + 2 * (G.1.card : ℝ) = (G.1.card : ℝ) * 3 by ring, Real.exp_nat_mul]; exact (mul_le_mul_of_nonneg_right (abs_qcdPolymerActivity_le hW G) (by positivity)).trans_eq (by rw [← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num)
  calc _ ≤ ∑ G ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)), (Real.exp 4 / (2 : ℝ) ^ 32) ^ G.1.card := Finset.sum_le_sum fun G _ => hterm G
    _ ≤ ((linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)).card : ℝ) := sum_touchVerts_le U _ (by norm_num)
    _ ≤ ((linkVertsZ4 S).card : ℝ) + ∑ F ∈ Γ, ((linkVertsZ4 F.1).card : ℝ) := by exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ ≤ 2 * (S.card : ℝ) + ∑ F ∈ Γ, 2 * (F.1.card : ℝ) := add_le_add (by exact_mod_cast card_linkVertsZ4_le S) (Finset.sum_le_sum fun F _ => by exact_mod_cast card_linkVertsZ4_le F.1)

lemma qcdRatio_forb_bounds {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (U S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) :
    let Λ := linkPolymersIn U; let T := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    0 < polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ∧
      polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ≤ Real.exp (2 * (S.card : ℝ) + ∑ F ∈ Γ, 2 * (F.1.card : ℝ)) := by
  intro Λ T; have hKPΛ := (koteckyPreissDecayCond_qcd_4d hW U).toKoteckyPreissCond
  have hB := polymerZR_sdiff_ratio_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ (T := T) (touchVerts_subset Λ _)
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) hB.1, hB.2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact (Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bQCD; linarith [Nat.cast_nonneg (α := ℝ) G.1.card])) (abs_nonneg _)).trans (sum_forb_qcdActivity_le hW U S Γ)

lemma sum_powerset_touchVerts_le (U S : Finset LinkZ4) {c : ℝ} (hc : c ≤ 5) :
    ∑ Γ ∈ (touchVerts (linkPolymersIn U) (linkVertsZ4 S)).powerset, ∏ F ∈ Γ, (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card ≤ Real.exp (2 * (S.card : ℝ)) := by
  rw [← Finset.prod_one_add]
  calc ∏ F ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S), (1 + (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card)
      ≤ ∏ F ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S), Real.exp ((Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card) := Finset.prod_le_prod (fun _ _ => by positivity) fun F _ => by linarith [Real.add_one_le_exp ((Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card)]
    _ = Real.exp (∑ F ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S), (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((linkVertsZ4 S).card : ℝ) := Real.exp_le_exp.mpr (sum_touchVerts_le U (linkVertsZ4 S) hc)
    _ ≤ Real.exp (2 * (S.card : ℝ)) := Real.exp_le_exp.mpr (by exact_mod_cast card_linkVertsZ4_le S)

private lemma sum_pair_touchVerts_le (U A B : Finset LinkZ4) (T : Finset (Finset LinkClusterZ4 × Finset LinkClusterZ4))
    (hT : T ⊆ (touchVerts (linkPolymersIn U) (linkVertsZ4 A)).powerset.filter (IsCompatible vertIncompat) ×ˢ (touchVerts (linkPolymersIn U) (linkVertsZ4 B)).powerset.filter (IsCompatible vertIncompat))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 5) (hc₂ : c₂ ≤ 5) :
    ∑ p ∈ T, (∏ F ∈ p.1, (Real.exp c₁ / (2 : ℝ) ^ 32) ^ F.1.card) * (∏ F ∈ p.2, (Real.exp c₂ / (2 : ℝ) ^ 32) ^ F.1.card) ≤ Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ)) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (hT.trans (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))) fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; exact mul_le_mul (sum_powerset_touchVerts_le U A hc₁) (sum_powerset_touchVerts_le U B hc₂) (by positivity) (Real.exp_nonneg _)

private lemma abs_integral_mul_prod_qcdCluster_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (g : Config4D N L → ℝ) {M : ℝ} (hM : 0 ≤ M) (hg : Continuous g) (hgb : ∀ U, |g U| ≤ M) (Γ : Finset LinkClusterZ4) :
    |∫ U : Config4D N L, g U * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)| ≤ M * ∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by
  have hcont : Continuous (fun U : Config4D N L => g U * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)) := hg.mul (continuous_finsetProd Γ fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F)
  calc _ = ‖∫ U, g U * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖g U * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, M * ∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card ∂(μConfig4D N L) := integral_mono (integrable_of_continuous_config4D hcont).norm (integrable_const _) fun U => by rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]; exact mul_le_mul (hgb U) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun F _ => abs_qcdClusterIntegrand_le hW F _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
    _ = M * ∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by rw [integral_const, probReal_univ, one_smul]

/-- Abstract fiberwise boundary-cluster integral expansion (opaque in `ψ` and `Λ`). -/
private lemma integral_mul_sum_compatible_eq_sum_touch {N : ℕ} {L : Fin 4 → ℕ}
    (Λ : Finset LinkClusterZ4) (hΛ : Λ ⊆ boxLinkPolymers 0 L)
    (ψ : LinkClusterZ4 → (LinkZ4 → CompactSU N) → ℝ)
    (hloc : ∀ F U V, (∀ e ∈ F.1, U e = V e) → ψ F U = ψ F V)
    (hcont : ∀ F, Continuous (fun U : Config4D N L => ψ F (extendBoxSUN 0 U)))
    (S : Finset LinkZ4) (f : Config4D N L → ℝ) (hf_cont : Continuous f)
    (hf_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ S → U l = V l) → f U = f V) :
    let zR : LinkClusterZ4 → ℝ := fun F => ∫ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N, ψ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N)
    let touchS := touchVerts Λ (linkVertsZ4 S)
    let forb (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion (fun F => linkVertsZ4 F.1))
    (∫ U : Config4D N L, ∑ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat),
        f U * ∏ F ∈ Γ, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) =
      ∑ ΓS ∈ touchS.powerset.filter (IsCompatible vertIncompat),
        (∫ U : Config4D N L, f U * ∏ F ∈ ΓS, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) *
          polymerZR vertIncompat zR (Λ \ forb ΓS) := by
  intro zR touchS forb
  rw [integral_finsetSum (f := fun Γ U => f U * ∏ F ∈ Γ, ψ F (extendBoxSUN 0 U)) _
    fun Γ _ => integrable_of_continuous_config4D (hf_cont.mul (continuous_finsetProd Γ fun F _ => hcont F))]
  have hmaps : ∀ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat), Γ.filter (fun F => F ∈ touchS) ∈ touchS.powerset.filter (IsCompatible vertIncompat) := fun Γ hΓ =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun F hF => (Finset.mem_filter.mp hF).2, isCompatible_subset (Finset.filter_subset _ _) (Finset.mem_filter.mp hΓ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ΓS hΓS => ?_
  have hΓSsub : ΓS ⊆ Λ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓS).1).trans (touchVerts_subset Λ _)
  have hΓScomp : IsCompatible vertIncompat ΓS := (Finset.mem_filter.mp hΓS).2
  rw [polymerZR, Finset.mul_sum]
  refine Finset.sum_bij (fun Γ _ => Γ \ ΓS) ?_ ?_ ?_ ?_
  · intro Γ hΓ; have ⟨hΓmem, hfilt⟩ := Finset.mem_filter.mp hΓ; have hΓsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓmem).1
    have hΓcomp := (Finset.mem_filter.mp hΓmem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun G hG => Finset.mem_sdiff.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, fun hForb => ?_⟩, isCompatible_subset Finset.sdiff_subset hΓcomp⟩
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hForb).2 with ⟨v, hvG, hvU⟩; rcases Finset.mem_union.mp hvU with hvS | hvΓS
    · exact (Finset.mem_sdiff.mp hG).2 (hfilt ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hG).1, Finset.mem_filter.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, Finset.not_disjoint_iff.mpr ⟨v, hvG, hvS⟩⟩⟩)
    · rcases Finset.mem_biUnion.mp hvΓS with ⟨F, hF, hvF⟩; exact hΓcomp G (Finset.mem_sdiff.mp hG).1 F (Finset.mem_filter.mp (hfilt.symm ▸ hF)).1 (fun hEq => (Finset.mem_sdiff.mp hG).2 (hEq ▸ hF)) (Finset.not_disjoint_iff.mpr ⟨v, hvG, hvF⟩)
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    have h1s : ΓS ⊆ Γ₁ := (Finset.mem_filter.mp h₁).2 ▸ Finset.filter_subset _ _; have h2s : ΓS ⊆ Γ₂ := (Finset.mem_filter.mp h₂).2 ▸ Finset.filter_subset _ _
    rw [← Finset.union_sdiff_of_subset h1s, ← Finset.union_sdiff_of_subset h2s, hEq]
  · intro Γout hOut; have hOutSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hOut).1; have hOutComp := (Finset.mem_filter.mp hOut).2
    have hDisjOut : ∀ G ∈ Γout, Disjoint (linkVertsZ4 G.1) (linkVertsZ4 S ∪ ΓS.biUnion (fun F => linkVertsZ4 F.1)) := fun G hG => by by_contra h; exact (Finset.mem_sdiff.mp (hOutSub hG)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hOutSub hG)).1, h⟩)
    have hDisj : Disjoint ΓS Γout := Finset.disjoint_left.mpr fun F hF hOutF => by obtain ⟨e, he⟩ := F.2.1; have hv : e.2 ∈ linkVertsZ4 F.1 := Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩; exact Finset.disjoint_left.mp (hDisjOut F hOutF) hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, hv⟩))
    refine ⟨ΓS ∪ Γout, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hΓSsub (hOutSub.trans Finset.sdiff_subset)), fun F₁ h₁ F₂ h₂ hne => ?_⟩, ?_⟩, Finset.union_sdiff_cancel_left hDisj⟩
    · rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp h₂ with h₂ | h₂
      · exact hΓScomp F₁ h₁ F₂ h₂ hne
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp (hDisjOut F₂ h₂) hv₂ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₁, h₁, hv₁⟩))
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp (hDisjOut F₁ h₁) hv₁ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₂, h₂, hv₂⟩))
      · exact hOutComp F₁ h₁ F₂ h₂ hne
    · ext F; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨hF | hF, ht⟩; exact hF; exact absurd (Finset.mem_filter.mp ht).2 (not_not.mpr (Finset.disjoint_of_subset_right Finset.subset_union_left (hDisjOut F hF)))
      · intro hF; exact ⟨Or.inl hF, Finset.mem_powerset.mp (Finset.mem_filter.mp hΓS).1 hF⟩
  · intro Γ hΓ; have ⟨hΓmem, hfilt⟩ := Finset.mem_filter.mp hΓ; have hΓsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓmem).1
    have hΓcomp := (Finset.mem_filter.mp hΓmem).2; have hsub : ΓS ⊆ Γ := hfilt ▸ Finset.filter_subset _ _; set Γout := Γ \ ΓS
    simp_rw [show ∀ U : Config4D N L, f U * (∏ F ∈ Γ, ψ F (extendBoxSUN 0 U)) = (f U * ∏ F ∈ ΓS, ψ F (extendBoxSUN 0 U)) * ∏ F ∈ Γout, ψ F (extendBoxSUN 0 U) from fun U => by rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
    let E_in : Finset (Link4D L) := Finset.univ.filter (fun l : Link4D L => embedLinkZ4 0 l ∈ S ∪ ΓS.biUnion Subtype.val)
    rw [integral_mul_of_disjoint_linkDeps E_in
      (fun U V hUV => congrArg₂ (· * ·) (hf_loc U V fun l hl => hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_left _ hl⟩))
        (Finset.prod_congr rfl fun F hF => hloc F _ _ fun e he => by rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓSsub hF)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, he⟩)⟩)))
      (fun U V hUV => Finset.prod_congr rfl fun G hG => hloc G _ _ fun e he => by
        rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hG).1)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
        refine hUV l fun hl => ?_; rcases Finset.mem_union.mp (Finset.mem_filter.mp hl).2 with hS | hU
        · exact (Finset.mem_sdiff.mp hG).2 (hfilt ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hG).1, Finset.mem_filter.mpr ⟨hΓsub (Finset.mem_sdiff.mp hG).1, Finset.not_disjoint_iff.mpr ⟨(embedLinkZ4 0 l).2, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨_, hS, by simp [linkEndsZ4]⟩⟩⟩⟩)
        · rcases Finset.mem_biUnion.mp hU with ⟨F, hF, heF⟩; exact hΓcomp G (Finset.mem_sdiff.mp hG).1 F (hsub hF) (fun hEq => (Finset.mem_sdiff.mp hG).2 (hEq ▸ hF)) (Finset.not_disjoint_iff.mpr ⟨(embedLinkZ4 0 l).2, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨_, heF, by simp [linkEndsZ4]⟩⟩))]
    refine congrArg (_ * ·) ?_; let E4 : LinkClusterZ4 → Finset (Link4D L) := fun F => Finset.univ.filter (fun l : Link4D L => embedLinkZ4 0 l ∈ F.1)
    rw [integral_prod_of_pairwise_disjoint_linkDeps Γout E4 (fun F U => ψ F (extendBoxSUN 0 U))
      (fun F hF U V hUV => hloc F _ _ fun e he => by rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hF).1)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, he⟩))
      (fun F₁ h₁ F₂ h₂ hne => Finset.disjoint_left.mpr fun l hl₁ hl₂ => Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ (Finset.mem_sdiff.mp h₁).1 F₂ (Finset.mem_sdiff.mp h₂).1 hne)) (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2)]
    exact Finset.prod_congr rfl fun F hF => integral_config4D_extendBoxSUN_eq_finsetLinkZ4 0 F.1 (fun e he => mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_sdiff.mp hF).1)) he)) (ψ F) (fun _ _ hUV => hloc F _ _ hUV)

/-- Exact boundary-cluster / polymer-ratio expansion for `qcdExpectReal` of any continuous local observable on `S`. -/
lemma qcdExpectReal_eq_sum_touch {N Nf : ℕ} {L : Fin 4 → ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (S : Finset LinkZ4) (f : Config4D N L → ℝ) (hf_cont : Continuous f) (hf_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ S → U l = V l) → f U = f V) :
    let Λ := boxLinkPolymers 0 L; let touchS := touchVerts Λ (linkVertsZ4 S); let forb (ΓS : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ ΓS.biUnion (fun F => linkVertsZ4 F.1))
    qcdExpectReal N Nf L β κ f = ∑ ΓS ∈ touchS.powerset.filter (IsCompatible vertIncompat),
      (∫ U : Config4D N L, f U * (∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)) ∂(μConfig4D N L)) *
        (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ forb ΓS) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ) := by
  intro Λ touchS forb; have hZpos := linkPartition_pos N β
  have hfac : ∀ U : Config4D N L, f U * ((∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf) =
      (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) * ∑ Γ ∈ Λ.powerset.filter (IsCompatible vertIncompat), f U * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) := fun U => by
    have hP : (∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) = (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) * ∏ p : Z2D4.Plaq4D L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_cancel₀ _ (pow_ne_zero _ hZpos.ne')]
    rw [hP, mul_assoc, qcd_integrand_eq_sum_compatible 0 β hW.2.2.1 U, mul_left_comm, Finset.mul_sum]
  unfold qcdExpectReal; rw [qcdPartitionFnCoupled_eq_polymerZR N Nf L 0 β hW.2.2.1]; simp_rw [hfac]; rw [integral_const_mul, mul_div_mul_left _ _ (pow_ne_zero _ hZpos.ne')]
  rw [integral_mul_sum_compatible_eq_sum_touch Λ Finset.Subset.rfl (qcdClusterIntegrand N Nf β κ) (fun _ _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV) (fun F => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F) S f hf_cont hf_loc, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _

/-- Purely polymer-theoretic decoupled ratio difference bound via `polymerRatio_diff_le_metric`. -/
private lemma abs_decoupled_ratio_diff_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U A B : Finset LinkZ4) (d : ℕ) (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v)
    (ΓA ΓB : Finset LinkClusterZ4)
    (hAsub : ΓA ⊆ touchVerts (linkPolymersIn U) (linkVertsZ4 A))
    (hBsub : ΓB ⊆ touchVerts (linkPolymersIn U) (linkVertsZ4 B)) :
    let Λ := linkPolymersIn U; let zR := qcdPolymerActivity N Nf β κ
    let TA := touchVerts Λ (linkVertsZ4 A ∪ ΓA.biUnion (fun F => linkVertsZ4 F.1))
    let TB := touchVerts Λ (linkVertsZ4 B ∪ ΓB.biUnion (fun F => linkVertsZ4 F.1))
    let rat (T : Finset LinkClusterZ4) := polymerZR vertIncompat zR (Λ \ T) / polymerZR vertIncompat zR Λ
    |rat (TA ∪ TB) - rat TA * rat TB| ≤
      6 * ((B.card : ℝ) + 1) * Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) *
        Real.exp (∑ F ∈ ΓA, (3 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (4 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ zR TA TB rat; set zC : LinkClusterZ4 → ℂ := fun F => (zR F : ℂ)
  set VA := linkVertsZ4 A ∪ ΓA.biUnion (fun F => linkVertsZ4 F.1)
  have hDecΛ := koteckyPreissDecayCond_qcd_4d hW U; have hKPΛ := hDecΛ.toKoteckyPreissCond
  have hRatTA := qcdRatio_forb_bounds hW U A ΓA
  by_cases hVA : VA.Nonempty
  · set E := TB ∩ TA; set TB' := TB \ TA
    have hZ_C : ∀ W : Finset LinkClusterZ4, ((polymerZR vertIncompat zR W : ℝ) : ℂ) = polymerZ vertIncompat zC W := fun W => polymerZR_ofReal zR W
    have hNeΛ : polymerZR vertIncompat zR Λ ≠ 0 := (polymerZR_pos_and_erase_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ Λ Finset.Subset.rfl).1.ne'
    have hNeTA : polymerZR vertIncompat zR (Λ \ TA) ≠ 0 := (polymerZR_pos_and_erase_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ (Λ \ TA) Finset.sdiff_subset).1.ne'
    have hEqU : Λ \ (TA ∪ TB) = (Λ \ TA) \ TB' := Finset.ext fun G => by simp only [TB', Finset.mem_sdiff, Finset.mem_union]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun ⟨h, _⟩ => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 fun hB => h3 ⟨hB, h2⟩⟩⟩
    have hFac : rat (TA ∪ TB) - rat TA * rat TB =
        rat TA * ((polymerZR vertIncompat zR ((Λ \ TA) \ TB') / polymerZR vertIncompat zR (Λ \ TA) - polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ) +
          (polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ - polymerZR vertIncompat zR (Λ \ TB) / polymerZR vertIncompat zR Λ)) := by
      unfold rat; rw [hEqU]
      set Z0 := polymerZR vertIncompat zR Λ; set ZA := polymerZR vertIncompat zR (Λ \ TA)
      set ZB := polymerZR vertIncompat zR (Λ \ TB); set ZB' := polymerZR vertIncompat zR (Λ \ TB')
      set ZAB := polymerZR vertIncompat zR ((Λ \ TA) \ TB'); field_simp [hNeTA, hNeΛ]; ring
    rw [hFac, abs_mul, abs_of_pos hRatTA.1]
    let distA : LinkClusterZ4 → ℕ := fun G => (linkVertsZ4 G.1 ×ˢ VA).inf' (Finset.Nonempty.product (let ⟨e, he⟩ := G.2.1; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩) hVA) (fun q => siteL1Dist q.1 q.2)
    have hDist0 : ∀ G ∈ Λ \ (Λ \ TA), distA G = 0 := fun G hG => by
      have hGTA : G ∈ TA := by have := Finset.mem_sdiff.mp hG; by_contra h; exact this.2 (Finset.mem_sdiff.mpr ⟨this.1, h⟩)
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hGTA).2 with ⟨v, hvG, hvA⟩
      exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (f := fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) (b := (v, v)) (Finset.mem_product.mpr ⟨hvG, hvA⟩)).trans_eq (by simp [siteL1Dist]))
    have hDistTri : ∀ G₁ G₂ : LinkClusterZ4, vertIncompat G₁ G₂ → distA G₁ ≤ distA G₂ + G₂.1.card := fun G₁ G₂ hInc => by
      rcases Finset.not_disjoint_iff.mp hInc with ⟨v, hv₁, hv₂⟩
      rcases Finset.exists_mem_eq_inf' (Finset.Nonempty.product ⟨v, hv₂⟩ hVA) (fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) with ⟨⟨w, u⟩, hwu, hEq⟩
      rcases Finset.mem_product.mp hwu with ⟨hw₂, huA⟩; have hEq' : distA G₂ = siteL1Dist w u := hEq
      have hle1 : distA G₁ ≤ siteL1Dist v u := Finset.inf'_le (f := fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) (b := (v, u)) (Finset.mem_product.mpr ⟨hv₁, huA⟩)
      have hle2 := siteL1Dist_tri v w u; have hle3 : siteL1Dist v w ≤ G₂.1.card := siteL1Dist_le_card_of_vertConnected hv₂ hw₂; omega
    have hd_G : ∀ G ∈ TB, d ≤ (∑ F ∈ ΓA, F.1.card) + (∑ F ∈ ΓB, F.1.card) + distA G + G.1.card := fun G hG => by
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hG).2 with ⟨v, hvG, hvB⟩
      rcases Finset.exists_mem_eq_inf' (Finset.Nonempty.product ⟨v, hvG⟩ hVA) (fun q : SiteZ4 × SiteZ4 => siteL1Dist q.1 q.2) with ⟨⟨w, u⟩, hwu, hEq⟩
      rcases Finset.mem_product.mp hwu with ⟨hwG, huA⟩; have hEq' : distA G = siteL1Dist w u := hEq
      have hdA : ∃ a ∈ linkVertsZ4 A, siteL1Dist a u ≤ ∑ F ∈ ΓA, F.1.card := by
        rcases Finset.mem_union.mp huA with hu | hu; exact ⟨u, hu, by simp [siteL1Dist]⟩
        rcases Finset.mem_biUnion.mp hu with ⟨F, hF, huF⟩; rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hAsub hF)).2 with ⟨a, haF, haA⟩
        exact ⟨a, haA, (siteL1Dist_le_card_of_vertConnected haF huF).trans (Finset.single_le_sum (f := fun F : LinkClusterZ4 => F.1.card) (fun _ _ => Nat.zero_le _) hF)⟩
      have hdB : ∃ b ∈ linkVertsZ4 B, siteL1Dist v b ≤ ∑ F ∈ ΓB, F.1.card := by
        rcases Finset.mem_union.mp hvB with hv | hv; exact ⟨v, hv, by simp [siteL1Dist]⟩
        rcases Finset.mem_biUnion.mp hv with ⟨F, hF, hvF⟩; rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hBsub hF)).2 with ⟨b, hbF, hbB⟩
        exact ⟨b, hbB, (siteL1Dist_le_card_of_vertConnected hvF hbF).trans (Finset.single_le_sum (f := fun F : LinkClusterZ4 => F.1.card) (fun _ _ => Nat.zero_le _) hF)⟩
      rcases hdA with ⟨a, ha, h1⟩; rcases hdB with ⟨b, hb, h2⟩
      have h3 : siteL1Dist w v ≤ G.1.card := siteL1Dist_le_card_of_vertConnected hwG hvG
      have h4 : siteL1Dist a b ≤ siteL1Dist a u + siteL1Dist u w + siteL1Dist w v + siteL1Dist v b := by
        have t1 := siteL1Dist_tri a u b; have t2 := siteL1Dist_tri u w b; have t3 := siteL1Dist_tri w v b; omega
      rw [siteL1Dist_symm u w] at h4; exact (hd a ha b hb).trans (by omega)
    have hLinB : 2 * (B.card : ℝ) + ∑ F ∈ ΓB, 2 * (F.1.card : ℝ) ≤ 2 * ((B.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ)) := by
      set x : ℝ := ∑ F ∈ ΓB, (F.1.card : ℝ); have hx0 : 0 ≤ x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      rw [show (∑ F ∈ ΓB, 2 * (F.1.card : ℝ)) = 2 * x from (Finset.mul_sum _ _ _).symm]; nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
    have hSumTB_a : ∑ G ∈ TB, |zR G| * Real.exp (aQCD G) ≤ 2 * (B.card : ℝ) + ∑ F ∈ ΓB, 2 * (F.1.card : ℝ) :=
      (Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bQCD; linarith [Nat.cast_nonneg (α := ℝ) G.1.card])) (abs_nonneg _)).trans (sum_forb_qcdActivity_le hW U B ΓB)
    have hNorm_eq : ∀ W : Finset LinkClusterZ4, ∑ G ∈ W, ‖zC G‖ * Real.exp (aQCD G) = ∑ G ∈ W, |zR G| * Real.exp (aQCD G) :=
      fun W => Finset.sum_congr rfl fun G _ => by simp only [zC, Complex.norm_real, Real.norm_eq_abs]
    have h2B := exp_sum_card_mul ΓB 1 1; simp only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h2B
    have h4B := exp_sum_card_mul ΓB 2 2; norm_num at h4B
    have hScaleTB : (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * ∑ G ∈ TB, |zR G| * Real.exp (aQCD G + bQCD G) ≤
        2 * ((B.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) :=
      (mul_le_mul_of_nonneg_left ((sum_forb_qcdActivity_le hW U B ΓB).trans hLinB) (by positivity)).trans_eq (by
        calc _ = 2 * ((B.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * (Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
          _ = _ := by rw [h2B])
    have hT1 : |polymerZR vertIncompat zR ((Λ \ TA) \ TB') / polymerZR vertIncompat zR (Λ \ TA) - polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ| ≤
        4 * ((B.card : ℝ) + 1) * Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (4 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, hZ_C, hZ_C, hZ_C, hZ_C, norm_sub_rev]
      have hTB'sub : TB' ⊆ Λ \ TA := fun G hG => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hG).1).1, (Finset.mem_sdiff.mp hG).2⟩
      have hM := polymerRatio_diff_le_metric vertIncompat_refl (fun _ _ => vertIncompat_symm) (size := fun G => G.1.card) (dist := distA) (δ := 1) (by norm_num) Finset.sdiff_subset hTB'sub hDecΛ (fun G _ => Finset.card_pos.mpr G.2.1) (fun G _ => by unfold aQCD bQCD; linarith) hDist0 (fun _ _ _ _ hInc => hDistTri _ _ hInc)
      have hSumW : ∑ G ∈ TB', ‖zC G‖ * Real.exp (aQCD G) * (1 + aQCD G) * Real.exp (-(1 : ℝ) * (distA G : ℝ)) ≤ 2 * ((B.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
        have hSub : ∑ G ∈ TB', (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * (|zR G| * Real.exp (aQCD G + bQCD G)) ≤ (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * ∑ G ∈ TB, |zR G| * Real.exp (aQCD G + bQCD G) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity) (by positivity)
        refine (Finset.sum_le_sum fun G hG => ?_).trans (hSub.trans hScaleTB)
        have h1 : (1 + aQCD G) * Real.exp (-(1 : ℝ) * (distA G : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ)) * Real.exp (bQCD G) := by
          have hD : (d : ℝ) ≤ (∑ F ∈ ΓA, (F.1.card : ℝ)) + (∑ F ∈ ΓB, (F.1.card : ℝ)) + (distA G : ℝ) + (G.1.card : ℝ) := by exact_mod_cast hd_G G (Finset.mem_sdiff.mp hG).1
          have hle : aQCD G + -(1 : ℝ) * (distA G : ℝ) ≤ -(d : ℝ) + (∑ F ∈ ΓA, (F.1.card : ℝ)) + (∑ F ∈ ΓB, (F.1.card : ℝ)) + bQCD G := by unfold aQCD bQCD; linarith [Nat.cast_nonneg (α := ℝ) G.1.card]
          exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aQCD G)]) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (by rw [Real.exp_add, Real.exp_add, Real.exp_add])
        calc ‖zC G‖ * Real.exp (aQCD G) * (1 + aQCD G) * Real.exp (-(1 : ℝ) * (distA G : ℝ))
            = |zR G| * Real.exp (aQCD G) * ((1 + aQCD G) * Real.exp (-(1 : ℝ) * (distA G : ℝ))) := by simp only [zC, Complex.norm_real, Real.norm_eq_abs]; ring
          _ ≤ |zR G| * Real.exp (aQCD G) * (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ)) * Real.exp (bQCD G)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by rw [Real.exp_add]; ring
      have hExpTB' : Real.exp (∑ G ∈ TB', ‖zC G‖ * Real.exp (aQCD G)) ≤ Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) := by rw [hNorm_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity).trans hSumTB_a)
      exact (hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW zero_le_two) hExpTB' (Real.exp_nonneg _) (by positivity))).trans_eq (by
        calc _ = 4 * ((B.card : ℝ) + 1) * Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * (Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
          _ = _ := by rw [h4B])
    have hT2 : |polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ - polymerZR vertIncompat zR (Λ \ TB) / polymerZR vertIncompat zR Λ| ≤
        2 * ((B.card : ℝ) + 1) * Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (4 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, hZ_C, hZ_C, hZ_C, norm_sub_rev]
      have hEqTB : Λ \ TB = (Λ \ TB') \ E := Finset.ext fun G => by simp only [TB', E, Finset.mem_sdiff, Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun ⟨hB, _⟩ => h2 hB⟩, fun ⟨hB, _⟩ => h2 hB⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun hB => by by_cases hA : G ∈ TA; exact h3 ⟨hB, hA⟩; exact h2 ⟨hB, hA⟩⟩⟩
      have hneB' := polymerZ_ne_zero vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKPΛ.mono (A := Λ \ TB') Finset.sdiff_subset)
      have hne0 := polymerZ_ne_zero vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ
      have hfact : polymerZ vertIncompat zC (Λ \ TB) / polymerZ vertIncompat zC Λ - polymerZ vertIncompat zC (Λ \ TB') / polymerZ vertIncompat zC Λ = (polymerZ vertIncompat zC (Λ \ TB') / polymerZ vertIncompat zC Λ) * (polymerZ vertIncompat zC ((Λ \ TB') \ E) / polymerZ vertIncompat zC (Λ \ TB') - 1) := by rw [hEqTB]; set Z0 := polymerZ vertIncompat zC Λ; set ZB' := polymerZ vertIncompat zC (Λ \ TB'); set ZE := polymerZ vertIncompat zC ((Λ \ TB') \ E); field_simp [hneB', hne0]
      rw [hfact, norm_mul]
      have hTB'subΛ : TB' ⊆ Λ := fun G hG => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hG).1).1
      have hEsub : E ⊆ Λ \ TB' := fun G hG => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hG).1).1, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hG).2⟩
      have hR1 := polymerZ_sdiff_ratio_le vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ hTB'subΛ
      have hR2 := (polymerZ_sdiff_ratio_sub_one_le vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKPΛ.mono (A := Λ \ TB') Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_real _); rw [hNorm_eq] at hR1 hR2
      have hDisj : Disjoint TB' E := Finset.disjoint_left.mpr fun G h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hUni : TB' ∪ E = TB := Finset.ext fun G => by simp only [TB', E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; exact ⟨fun h => h.elim And.left And.left, fun hB => by by_cases hA : G ∈ TA; exact Or.inr ⟨hB, hA⟩; exact Or.inl ⟨hB, hA⟩⟩
      have hExpProd : Real.exp (∑ G ∈ TB', |zR G| * Real.exp (aQCD G)) * Real.exp (∑ G ∈ E, |zR G| * Real.exp (aQCD G)) ≤ Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) := by rw [← Real.exp_add, ← Finset.sum_union hDisj, hUni, ← Real.exp_add]; exact Real.exp_le_exp.mpr hSumTB_a
      have hSumE : ∑ G ∈ E, |zR G| * Real.exp (aQCD G) ≤ 2 * ((B.card : ℝ) + 1) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by
        have hSub : ∑ G ∈ E, (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * (|zR G| * Real.exp (aQCD G + bQCD G)) ≤ (Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ))) * ∑ G ∈ TB, |zR G| * Real.exp (aQCD G + bQCD G) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => by positivity) (by positivity)
        refine (Finset.sum_le_sum fun G hG => ?_).trans (hSub.trans hScaleTB)
        have h0 : distA G = 0 := hDist0 G (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hG).1).1, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hG).2⟩)
        have hD := hd_G G (Finset.mem_inter.mp hG).1; rw [h0] at hD
        have hle : Real.exp (aQCD G) ≤ Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (F.1.card : ℝ)) * Real.exp (aQCD G + bQCD G) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold bQCD
          have : (d : ℝ) ≤ (∑ F ∈ ΓA, (F.1.card : ℝ)) + (∑ F ∈ ΓB, (F.1.card : ℝ)) + (G.1.card : ℝ) := by exact_mod_cast (by omega : d ≤ (∑ F ∈ ΓA, F.1.card) + (∑ F ∈ ΓB, F.1.card) + G.1.card)
          linarith [Nat.cast_nonneg (α := ℝ) G.1.card]
        exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
      have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
      exact ((by linarith [hProd] : _ ≤ (∑ G ∈ E, |zR G| * Real.exp (aQCD G)) * (Real.exp (∑ G ∈ TB', |zR G| * Real.exp (aQCD G)) * Real.exp (∑ G ∈ E, |zR G| * Real.exp (aQCD G)))).trans (mul_le_mul hSumE hExpProd (by positivity) (by positivity))).trans_eq (by
        calc _ = 2 * ((B.card : ℝ) + 1) * Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * (Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (2 : ℝ) * (F.1.card : ℝ))) * Real.exp (-(d : ℝ)) := by ring
          _ = _ := by rw [h4B])
    have hSum12' : |polymerZR vertIncompat zR ((Λ \ TA) \ TB') / polymerZR vertIncompat zR (Λ \ TA) - polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ +
        (polymerZR vertIncompat zR (Λ \ TB') / polymerZR vertIncompat zR Λ - polymerZR vertIncompat zR (Λ \ TB) / polymerZR vertIncompat zR Λ)| ≤
        6 * ((B.card : ℝ) + 1) * Real.exp (2 * (B.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓB, (4 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) :=
      ((abs_add_le _ _).trans (add_le_add hT1 hT2)).trans_eq (by ring)
    have h3p := exp_sum_card_mul ΓA 2 1; simp only [one_mul, show (2 : ℝ) + 1 = 3 by norm_num] at h3p
    exact (mul_le_mul hRatTA.2 hSum12' (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by
      calc _ = 6 * ((B.card : ℝ) + 1) * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ))) * (Real.exp (∑ F ∈ ΓA, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ ΓA, (F.1.card : ℝ))) * Real.exp (∑ F ∈ ΓB, (4 : ℝ) * (F.1.card : ℝ)) * Real.exp (-(d : ℝ)) := by rw [Real.exp_add]; ring
        _ = _ := by rw [h3p, ← Real.exp_add])
  · have hTA0 : TA = ∅ := Finset.eq_empty_of_forall_notMem fun G hG => let ⟨v, _, hvA⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hG).2; hVA ⟨v, hvA⟩
    have hrat0 : rat TA = 1 := by unfold rat; rw [hTA0, Finset.sdiff_empty, div_self (polymerZR_pos_and_erase_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPΛ Λ Finset.Subset.rfl).1.ne']
    rw [hrat0, hTA0, Finset.empty_union, one_mul, sub_self, abs_zero]; positivity

/-- Abstract combinatorial bijection between decoupled compatible clusters on `A ∪ B` and decoupled pairs on `A × B`. -/
private lemma sum_decoupled_bij {N : ℕ} {L : Fin 4 → ℕ}
    (Λ : Finset LinkClusterZ4) (hΛ : Λ ⊆ boxLinkPolymers 0 L)
    (ψ : LinkClusterZ4 → (LinkZ4 → CompactSU N) → ℝ) (hloc : ∀ F U V, (∀ e ∈ F.1, U e = V e) → ψ F U = ψ F V)
    (A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ)
    (hf₁_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ A → U l = V l) → f₁ U = f₁ V)
    (hf₂_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ B → U l = V l) → f₂ U = f₂ V)
    (rat : Finset LinkClusterZ4 → ℝ) :
    let touchA := touchVerts Λ (linkVertsZ4 A); let touchB := touchVerts Λ (linkVertsZ4 B); let touchAB := touchVerts Λ (linkVertsZ4 (A ∪ B))
    let VA (Γ : Finset LinkClusterZ4) := linkVertsZ4 A ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)
    let VB (Γ : Finset LinkClusterZ4) := linkVertsZ4 B ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)
    let forb (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    let CompA := touchA.powerset.filter (IsCompatible vertIncompat); let CompB := touchB.powerset.filter (IsCompatible vertIncompat); let CompAB := touchAB.powerset.filter (IsCompatible vertIncompat)
    ∑ Γ ∈ CompAB.filter (fun Γ => Disjoint (VA (Γ.filter (fun F => F ∈ touchA))) (VB (Γ.filter (fun F => F ∈ touchB)))),
      (∫ U : Config4D N L, (f₁ U * f₂ U) * ∏ F ∈ Γ, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) * rat (forb (A ∪ B) Γ) =
    ∑ p ∈ (CompA ×ˢ CompB).filter (fun p => Disjoint (VA p.1) (VB p.2)),
      ((∫ U : Config4D N L, f₁ U * ∏ F ∈ p.1, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) *
       (∫ U : Config4D N L, f₂ U * ∏ F ∈ p.2, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L))) * rat (forb A p.1 ∪ forb B p.2) := by
  intro touchA touchB touchAB VA VB forb CompA CompB CompAB
  have hlv_union : linkVertsZ4 (A ∪ B) = linkVertsZ4 A ∪ linkVertsZ4 B := Finset.union_biUnion
  have htouchAB : touchAB = touchA ∪ touchB := Finset.ext fun F => by
    simp only [touchAB, touchA, touchB, touchVerts, Finset.mem_filter, Finset.mem_union, hlv_union, Finset.disjoint_union_right, not_and_or]
    exact ⟨fun ⟨hF, h⟩ => h.elim (fun h1 => Or.inl ⟨hF, h1⟩) (fun h2 => Or.inr ⟨hF, h2⟩), fun h => h.elim (fun ⟨hF, h1⟩ => ⟨hF, Or.inl h1⟩) (fun ⟨hF, h2⟩ => ⟨hF, Or.inr h2⟩)⟩
  have hcov : ∀ Γ ∈ CompAB, Γ.filter (fun F => F ∈ touchA) ∪ Γ.filter (fun F => F ∈ touchB) = Γ := fun Γ hΓ => Finset.ext fun F => by
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hF => by have := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hF; rw [htouchAB, Finset.mem_union] at this; exact this.elim (fun h => Or.inl ⟨hF, h⟩) (fun h => Or.inr ⟨hF, h⟩)⟩
  refine Finset.sum_bij (fun Γ _ => (Γ.filter (fun F => F ∈ touchA), Γ.filter (fun F => F ∈ touchB))) ?_ ?_ ?_ ?_
  · intro Γ hΓ; have ⟨hΓC, hDisj⟩ := Finset.mem_filter.mp hΓ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun F hF => (Finset.mem_filter.mp hF).2, isCompatible_subset (Finset.filter_subset _ _) (Finset.mem_filter.mp hΓC).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun F hF => (Finset.mem_filter.mp hF).2, isCompatible_subset (Finset.filter_subset _ _) (Finset.mem_filter.mp hΓC).2⟩⟩, hDisj⟩
  · intro Γ₁ h₁ Γ₂ h₂ hEq; rcases Prod.mk.inj hEq with ⟨hA, hB⟩; rw [← hcov Γ₁ (Finset.mem_filter.mp h₁).1, ← hcov Γ₂ (Finset.mem_filter.mp h₂).1, hA, hB]
  · rintro ⟨ΓA, ΓB⟩ hp; have ⟨hpP, hDisj⟩ := Finset.mem_filter.mp hp; have ⟨hA, hB⟩ := Finset.mem_product.mp hpP
    have hFA_notB : ∀ F ∈ ΓA, F ∉ touchB := fun F hFA hFB => let ⟨v, hvF, hvB⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hFB).2; Finset.disjoint_left.mp hDisj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hFA, hvF⟩)) (Finset.mem_union_left _ hvB)
    have hFB_notA : ∀ F ∈ ΓB, F ∉ touchA := fun F hFB hFA => let ⟨v, hvF, hvA⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hFA).2; Finset.disjoint_left.mp hDisj (Finset.mem_union_left _ hvA) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hFB, hvF⟩))
    have hfA : (ΓA ∪ ΓB).filter (fun F => F ∈ touchA) = ΓA := Finset.ext fun F => by simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hA'⟩ => h.resolve_right fun hB' => hFB_notA F hB' hA', fun h => ⟨Or.inl h, Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 h⟩⟩
    have hfB : (ΓA ∪ ΓB).filter (fun F => F ∈ touchB) = ΓB := Finset.ext fun F => by simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hB'⟩ => h.resolve_left fun hA' => hFA_notB F hA' hB', fun h => ⟨Or.inr h, Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h⟩⟩
    refine ⟨ΓA ∪ ΓB, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [htouchAB]; exact Finset.union_subset ((Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1).trans Finset.subset_union_left) ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1).trans Finset.subset_union_right)), fun F₁ h₁ F₂ h₂ hne => by
      rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp h₂ with h₂ | h₂
      · exact (Finset.mem_filter.mp hA).2 F₁ h₁ F₂ h₂ hne
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp hDisj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₁, h₁, hv₁⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₂, h₂, hv₂⟩))
      · exact fun hInc => let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hInc; Finset.disjoint_left.mp hDisj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₂, h₂, hv₂⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F₁, h₁, hv₁⟩))
      · exact (Finset.mem_filter.mp hB).2 F₁ h₁ F₂ h₂ hne⟩, by rw [hfA, hfB]; exact hDisj⟩, Prod.ext hfA hfB⟩
  · intro Γ hΓ; have ⟨hΓC, hDisj⟩ := Finset.mem_filter.mp hΓ; set ΓA := Γ.filter (fun F => F ∈ touchA); set ΓB := Γ.filter (fun F => F ∈ touchB)
    have hDisjΓ : Disjoint ΓA ΓB := Finset.disjoint_left.mpr fun F hFA hFB => by obtain ⟨e, he⟩ := F.2.1; have hv : e.2 ∈ linkVertsZ4 F.1 := Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩; exact Finset.disjoint_left.mp hDisj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hFA, hv⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hFB, hv⟩))
    have hU : ΓA ∪ ΓB = Γ := hcov Γ hΓC
    have hforb : forb (A ∪ B) Γ = forb A ΓA ∪ forb B ΓB := Finset.ext fun G => by
      simp only [forb, touchVerts, Finset.mem_filter, Finset.mem_union, hlv_union, ← hU, Finset.union_biUnion]; constructor
      · rintro ⟨hG, hnd⟩; rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hvG, hv⟩; rcases Finset.mem_union.mp hv with hvAB | hvΓ
        · rcases Finset.mem_union.mp hvAB with hvA | hvB
          · exact Or.inl ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, Finset.mem_union_left _ hvA⟩⟩
          · exact Or.inr ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, Finset.mem_union_left _ hvB⟩⟩
        · rcases Finset.mem_union.mp hvΓ with hvA | hvB
          · exact Or.inl ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, Finset.mem_union_right _ hvA⟩⟩
          · exact Or.inr ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, Finset.mem_union_right _ hvB⟩⟩
      · rintro (⟨hG, hnd⟩ | ⟨hG, hnd⟩) <;> rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hvG, hv⟩
        · exact ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, (Finset.mem_union.mp hv).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩⟩
        · exact ⟨hG, Finset.not_disjoint_iff.mpr ⟨v, hvG, (Finset.mem_union.mp hv).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h)) (fun h => Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩⟩
    have hIeq : (∫ U : Config4D N L, (f₁ U * f₂ U) * ∏ F ∈ Γ, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) =
        (∫ U : Config4D N L, f₁ U * ∏ F ∈ ΓA, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) * (∫ U : Config4D N L, f₂ U * ∏ F ∈ ΓB, ψ F (extendBoxSUN 0 U) ∂(μConfig4D N L)) := by
      rw [← hU]; simp_rw [show ∀ U : Config4D N L, (f₁ U * f₂ U) * ∏ F ∈ ΓA ∪ ΓB, ψ F (extendBoxSUN 0 U) = (f₁ U * ∏ F ∈ ΓA, ψ F (extendBoxSUN 0 U)) * (f₂ U * ∏ F ∈ ΓB, ψ F (extendBoxSUN 0 U)) from fun U => by rw [Finset.prod_union hDisjΓ]; ring]
      let EA : Finset (Link4D L) := Finset.univ.filter (fun l : Link4D L => (embedLinkZ4 0 l).2 ∈ VA ΓA)
      have hΓsub : Γ ⊆ Λ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓC).1).trans (touchVerts_subset Λ _)
      exact integral_mul_of_disjoint_linkDeps EA
        (fun U V hUV => congrArg₂ (· * ·) (hf₁_loc U V fun l hl => hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hl, by simp [linkEndsZ4]⟩)⟩))
          (Finset.prod_congr rfl fun F hF => hloc F _ _ fun e he => by rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_filter.mp hF).1)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩⟩)⟩)))
        (fun U V hUV => congrArg₂ (· * ·) (hf₂_loc U V fun l hl => hUV l fun hmem => Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hmem).2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hl, by simp [linkEndsZ4]⟩)))
          (Finset.prod_congr rfl fun F hF => hloc F _ _ fun e he => by rcases mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp (hΛ (hΓsub (Finset.mem_filter.mp hF).1)) he) with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV l fun hmem => Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hmem).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_biUnion.mpr ⟨_, he, by simp [linkEndsZ4]⟩⟩))))
    rw [hforb, hIeq]

private lemma sum_card_ge_dist_of_not_disjoint {Λ : Finset LinkClusterZ4} {A B : Finset LinkZ4} {d : ℕ}
    (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v)
    {ΓA ΓB : Finset LinkClusterZ4} (hA : ΓA ⊆ touchVerts Λ (linkVertsZ4 A)) (hB : ΓB ⊆ touchVerts Λ (linkVertsZ4 B))
    (hnd : ¬ Disjoint (linkVertsZ4 A ∪ ΓA.biUnion (fun F => linkVertsZ4 F.1)) (linkVertsZ4 B ∪ ΓB.biUnion (fun F => linkVertsZ4 F.1))) :
    d ≤ (∑ F ∈ ΓA, F.1.card) + ∑ F ∈ ΓB, F.1.card := by
  rcases Finset.not_disjoint_iff.mp hnd with ⟨w, hwA, hwB⟩
  have hdA : ∃ u ∈ linkVertsZ4 A, siteL1Dist u w ≤ ∑ F ∈ ΓA, F.1.card := by
    rcases Finset.mem_union.mp hwA with hw | hw; exact ⟨w, hw, by simp [siteL1Dist]⟩
    rcases Finset.mem_biUnion.mp hw with ⟨F, hF, hwF⟩; rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hA hF)).2 with ⟨u, huF, huA⟩
    exact ⟨u, huA, (siteL1Dist_le_card_of_vertConnected huF hwF).trans (Finset.single_le_sum (f := fun F : LinkClusterZ4 => F.1.card) (fun _ _ => Nat.zero_le _) hF)⟩
  have hdB : ∃ v ∈ linkVertsZ4 B, siteL1Dist w v ≤ ∑ F ∈ ΓB, F.1.card := by
    rcases Finset.mem_union.mp hwB with hw | hw; exact ⟨w, hw, by simp [siteL1Dist]⟩
    rcases Finset.mem_biUnion.mp hw with ⟨F, hF, hwF⟩; rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hB hF)).2 with ⟨v, hvF, hvB⟩
    exact ⟨v, hvB, (siteL1Dist_le_card_of_vertConnected hwF hvF).trans (Finset.single_le_sum (f := fun F : LinkClusterZ4 => F.1.card) (fun _ _ => Nat.zero_le _) hF)⟩
  rcases hdA with ⟨u, hu, h1⟩; rcases hdB with ⟨v, hv, h2⟩
  exact (hd u hu v hv).trans ((siteL1Dist_tri u w v).trans (Nat.add_le_add h1 h2))

private lemma bnd_coupAB_aux {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (U A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₁_bdd : ∀ u, |f₁ u| ≤ M₁) (hf₂_bdd : ∀ u, |f₂ u| ≤ M₂)
    (d : ℕ) (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v) :
    let Λ := linkPolymersIn U; let zR := qcdPolymerActivity N Nf β κ
    let touchA := touchVerts Λ (linkVertsZ4 A); let touchB := touchVerts Λ (linkVertsZ4 B); let touchAB := touchVerts Λ (linkVertsZ4 (A ∪ B))
    let VA (Γ : Finset LinkClusterZ4) := linkVertsZ4 A ∪ Γ.biUnion (fun F => linkVertsZ4 F.1); let VB (Γ : Finset LinkClusterZ4) := linkVertsZ4 B ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)
    let forb (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    let CoupAB := (touchAB.powerset.filter (IsCompatible vertIncompat)).filter (fun Γ => ¬ Disjoint (VA (Γ.filter (fun F => F ∈ touchA))) (VB (Γ.filter (fun F => F ∈ touchB))))
    |∑ Γ ∈ CoupAB, (∫ u : Config4D N L, (f₁ u * f₂ u) * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 u) ∂(μConfig4D N L)) *
      (polymerZR vertIncompat zR (Λ \ forb (A ∪ B) Γ) / polymerZR vertIncompat zR Λ)| ≤
      M₁ * M₂ * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ zR touchA touchB touchAB VA VB forb CoupAB
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun Γ => (M₁ * M₂ * Real.exp (2 * ((A ∪ B).card : ℝ)) * Real.exp (-(d : ℝ))) * ∏ F ∈ Γ, (Real.exp 5 / (2 : ℝ) ^ 32) ^ F.1.card) fun Γ hΓ => ?_).trans ?_)
  · have hdΓ : d ≤ 2 * ∑ F ∈ Γ, F.1.card := by
      have h1 : d ≤ (∑ F ∈ Γ.filter (fun F => F ∈ touchA), F.1.card) + ∑ F ∈ Γ.filter (fun F => F ∈ touchB), F.1.card := sum_card_ge_dist_of_not_disjoint hd (fun F hF => (Finset.mem_filter.mp hF).2) (fun F hF => (Finset.mem_filter.mp hF).2) (Finset.mem_filter.mp hΓ).2
      have ha := Finset.sum_le_sum_of_subset (Finset.filter_subset (fun F => F ∈ touchA) Γ) (f := fun F : LinkClusterZ4 => F.1.card)
      have hb := Finset.sum_le_sum_of_subset (Finset.filter_subset (fun F => F ∈ touchB) Γ) (f := fun F : LinkClusterZ4 => F.1.card); omega
    have hR := qcdRatio_forb_bounds hW U (A ∪ B) Γ; rw [abs_mul, abs_of_pos hR.1]
    have hI := abs_integral_mul_prod_qcdCluster_le hW L (fun u => f₁ u * f₂ u) (mul_nonneg hM₁ hM₂) (hf₁_cont.mul hf₂_cont) (fun u => by rw [abs_mul]; exact mul_le_mul (hf₁_bdd u) (hf₂_bdd u) (abs_nonneg _) hM₁) Γ
    have hd_exp : (1 : ℝ) ≤ Real.exp (-(d : ℝ)) * Real.exp (∑ F ∈ Γ, (2 : ℝ) * (F.1.card : ℝ)) := by rw [← Real.exp_add]; refine Real.one_le_exp ?_; have h1 : (d : ℝ) ≤ 2 * ∑ F ∈ Γ, (F.1.card : ℝ) := (by exact_mod_cast hdΓ); rw [← Finset.mul_sum]; linarith
    have h4 := exp_sum_card_mul Γ 2 2; norm_num at h4
    have hnn1 : 0 ≤ M₁ * M₂ * ∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg (mul_nonneg hM₁ hM₂) (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Real.exp_nonneg _) (by norm_num)) _)
    refine ((mul_le_mul hI hR.2 hR.1.le hnn1).trans (le_mul_of_one_le_right (mul_nonneg hnn1 (Real.exp_nonneg _)) hd_exp)).trans_eq ?_; rw [Real.exp_add]
    calc _ = (M₁ * M₂ * Real.exp (2 * ((A ∪ B).card : ℝ)) * Real.exp (-(d : ℝ))) * ((∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * (Real.exp (∑ F ∈ Γ, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ Γ, (2 : ℝ) * (F.1.card : ℝ)))) := by ring
      _ = _ := by rw [h4, prod_qcdWeight_mul_exp Γ 4]; norm_num
  · rw [← Finset.mul_sum]
    have hCoupSub : CoupAB ⊆ touchAB.powerset := fun Γ hΓ => (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).1
    have hS := (Finset.sum_le_sum_of_subset_of_nonneg hCoupSub fun _ _ _ => by positivity).trans (sum_powerset_touchVerts_le U (A ∪ B) (c := 5) (by norm_num))
    have hcard : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast Finset.card_union_le A B
    have hexp : Real.exp (2 * ((A ∪ B).card : ℝ)) * Real.exp (2 * ((A ∪ B).card : ℝ)) ≤ Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card])
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans (by calc _ = (M₁ * M₂ * Real.exp (-(d : ℝ))) * (Real.exp (2 * ((A ∪ B).card : ℝ)) * Real.exp (2 * ((A ∪ B).card : ℝ))) := by ring
      _ ≤ (M₁ * M₂ * Real.exp (-(d : ℝ))) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring)

private lemma bnd_coupPairs_aux {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (U A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₁_bdd : ∀ u, |f₁ u| ≤ M₁) (hf₂_bdd : ∀ u, |f₂ u| ≤ M₂)
    (d : ℕ) (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v) :
    let Λ := linkPolymersIn U; let zR := qcdPolymerActivity N Nf β κ
    let CompA := (touchVerts Λ (linkVertsZ4 A)).powerset.filter (IsCompatible vertIncompat); let CompB := (touchVerts Λ (linkVertsZ4 B)).powerset.filter (IsCompatible vertIncompat)
    let VA (Γ : Finset LinkClusterZ4) := linkVertsZ4 A ∪ Γ.biUnion (fun F => linkVertsZ4 F.1); let VB (Γ : Finset LinkClusterZ4) := linkVertsZ4 B ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)
    let forb (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    let rat (T : Finset LinkClusterZ4) := polymerZR vertIncompat zR (Λ \ T) / polymerZR vertIncompat zR Λ
    |∑ p ∈ (CompA ×ˢ CompB).filter (fun p => ¬ Disjoint (VA p.1) (VB p.2)),
      ((∫ u : Config4D N L, f₁ u * ∏ F ∈ p.1, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 u) ∂(μConfig4D N L)) *
       (∫ u : Config4D N L, f₂ u * ∏ F ∈ p.2, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 u) ∂(μConfig4D N L))) * (rat (forb A p.1) * rat (forb B p.2))| ≤
      M₁ * M₂ * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ zR CompA CompB VA VB forb rat
  have hExp6 : Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ))) ≤ Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun p => (M₁ * M₂ * Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * Real.exp (-(d : ℝ))) * ((∏ F ∈ p.1, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) * (∏ F ∈ p.2, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card))) fun p hp => ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp; rcases hp with ⟨⟨hA, hB⟩, hnd⟩
    have hdP := sum_card_ge_dist_of_not_disjoint hd (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) hnd
    have hRA := qcdRatio_forb_bounds hW U A p.1; have hRB := qcdRatio_forb_bounds hW U B p.2
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hRA.1, abs_of_pos hRB.1]
    have hd_exp : (1 : ℝ) ≤ Real.exp (-(d : ℝ)) * (Real.exp (∑ F ∈ p.1, (1 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ p.2, (1 : ℝ) * (F.1.card : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]; refine Real.one_le_exp ?_; have h1 : (d : ℝ) ≤ (∑ F ∈ p.1, (F.1.card : ℝ)) + ∑ F ∈ p.2, (F.1.card : ℝ) := (by exact_mod_cast hdP); simp only [one_mul]; linarith
    have hnnI1 : 0 ≤ M₁ * ∏ F ∈ p.1, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM₁ (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Real.exp_nonneg _) (by norm_num)) _)
    have hnnI2 : 0 ≤ M₂ * ∏ F ∈ p.2, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM₂ (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Real.exp_nonneg _) (by norm_num)) _)
    have h1 := mul_le_mul (mul_le_mul (abs_integral_mul_prod_qcdCluster_le hW L f₁ hM₁ hf₁_cont hf₁_bdd p.1) (abs_integral_mul_prod_qcdCluster_le hW L f₂ hM₂ hf₂_cont hf₂_bdd p.2) (abs_nonneg _) hnnI1) (mul_le_mul hRA.2 hRB.2 hRB.1.le (Real.exp_nonneg _)) (mul_nonneg hRA.1.le hRB.1.le) (mul_nonneg hnnI1 hnnI2)
    refine (h1.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hnnI1 hnnI2) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) hd_exp)).trans_eq ?_
    have hc : ∀ Γ : Finset LinkClusterZ4, (∏ F ∈ Γ, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * (Real.exp (∑ F ∈ Γ, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ Γ, (1 : ℝ) * (F.1.card : ℝ))) = ∏ F ∈ Γ, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card := fun Γ => by rw [exp_sum_card_mul Γ 2 1, show (2 : ℝ) + 1 = 3 by norm_num, prod_qcdWeight_mul_exp Γ 3]; norm_num
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    calc _ = (M₁ * M₂ * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ))) * Real.exp (-(d : ℝ))) * (((∏ F ∈ p.1, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * (Real.exp (∑ F ∈ p.1, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ p.1, (1 : ℝ) * (F.1.card : ℝ)))) * ((∏ F ∈ p.2, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * (Real.exp (∑ F ∈ p.2, (2 : ℝ) * (F.1.card : ℝ)) * Real.exp (∑ F ∈ p.2, (1 : ℝ) * (F.1.card : ℝ))))) := by ring
      _ = _ := by rw [hc p.1, hc p.2, ← Real.exp_add]
  · rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left (sum_pair_touchVerts_le U A B _ (Finset.filter_subset _ _) (c₁ := 4) (c₂ := 4) (by norm_num) (by norm_num)) (by positivity)).trans ?_
    calc _ = (M₁ * M₂ * Real.exp (-(d : ℝ))) * (Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ)))) := by ring
      _ ≤ (M₁ * M₂ * Real.exp (-(d : ℝ))) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hExp6 (by positivity)
      _ = _ := by ring

private lemma bnd_decPairs_aux {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (U A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₁_bdd : ∀ u, |f₁ u| ≤ M₁) (hf₂_bdd : ∀ u, |f₂ u| ≤ M₂)
    (d : ℕ) (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v) :
    let Λ := linkPolymersIn U; let zR := qcdPolymerActivity N Nf β κ
    let CompA := (touchVerts Λ (linkVertsZ4 A)).powerset.filter (IsCompatible vertIncompat); let CompB := (touchVerts Λ (linkVertsZ4 B)).powerset.filter (IsCompatible vertIncompat)
    let VA (Γ : Finset LinkClusterZ4) := linkVertsZ4 A ∪ Γ.biUnion (fun F => linkVertsZ4 F.1); let VB (Γ : Finset LinkClusterZ4) := linkVertsZ4 B ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)
    let forb (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    let rat (T : Finset LinkClusterZ4) := polymerZR vertIncompat zR (Λ \ T) / polymerZR vertIncompat zR Λ
    |∑ p ∈ (CompA ×ˢ CompB).filter (fun p => Disjoint (VA p.1) (VB p.2)),
      ((∫ u : Config4D N L, f₁ u * ∏ F ∈ p.1, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 u) ∂(μConfig4D N L)) *
       (∫ u : Config4D N L, f₂ u * ∏ F ∈ p.2, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 u) ∂(μConfig4D N L))) * (rat (forb A p.1 ∪ forb B p.2) - rat (forb A p.1) * rat (forb B p.2))| ≤
      6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  intro Λ zR CompA CompB VA VB forb rat
  have hExp6 : Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ))) ≤ Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun p => (6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * Real.exp (-(d : ℝ))) * ((∏ F ∈ p.1, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) * (∏ F ∈ p.2, (Real.exp 5 / (2 : ℝ) ^ 32) ^ F.1.card))) fun p hp => ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp; rcases hp with ⟨⟨hA, hB⟩, _⟩; rw [abs_mul, abs_mul]
    have hnn1 : 0 ≤ M₁ * ∏ F ∈ p.1, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM₁ (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Real.exp_nonneg _) (by norm_num)) _)
    have hnn2 : 0 ≤ M₂ * ∏ F ∈ p.2, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg hM₂ (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Real.exp_nonneg _) (by norm_num)) _)
    have h1 := mul_le_mul (mul_le_mul (abs_integral_mul_prod_qcdCluster_le hW L f₁ hM₁ hf₁_cont hf₁_bdd p.1) (abs_integral_mul_prod_qcdCluster_le hW L f₂ hM₂ hf₂_cont hf₂_bdd p.2) (abs_nonneg _) hnn1) (abs_decoupled_ratio_diff_le hW U A B d hd p.1 p.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)) (abs_nonneg _) (mul_nonneg hnn1 hnn2)
    refine h1.trans_eq ?_; have hp1 := prod_qcdWeight_mul_exp p.1 3; have hp2 := prod_qcdWeight_mul_exp p.2 4; rw [show (1 : ℝ) + 3 = 4 by norm_num] at hp1; rw [show (1 : ℝ) + 4 = 5 by norm_num] at hp2
    calc _ = (6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * Real.exp (-(d : ℝ))) * (((∏ F ∈ p.1, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * Real.exp (∑ F ∈ p.1, (3 : ℝ) * (F.1.card : ℝ))) * ((∏ F ∈ p.2, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card) * Real.exp (∑ F ∈ p.2, (4 : ℝ) * (F.1.card : ℝ)))) := by ring
      _ = _ := by rw [hp1, hp2]
  · rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left (sum_pair_touchVerts_le U A B _ (Finset.filter_subset _ _) (c₁ := 4) (c₂ := 5) (by norm_num) (by norm_num)) (by positivity)).trans ?_
    calc _ = (6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (-(d : ℝ))) * (Real.exp (2 * (A.card : ℝ) + 2 * (B.card : ℝ)) * (Real.exp (2 * (A.card : ℝ)) * Real.exp (2 * (B.card : ℝ)))) := by ring
      _ ≤ (6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (-(d : ℝ))) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hExp6 (by positivity)
      _ = _ := by ring

/-- **Volume-Uniform Exponential Decay of Connected Local Correlations in Full 4D Dynamical-Quark QCD.** -/
theorem qcd_4d_connected_corr_exp_decay {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₁_bdd : ∀ U, |f₁ U| ≤ M₁) (hf₂_bdd : ∀ U, |f₂ U| ≤ M₂)
    (hf₁_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ A → U l = V l) → f₁ U = f₁ V)
    (hf₂_loc : ∀ U V : Config4D N L, (∀ l : Link4D L, embedLinkZ4 0 l ∈ B → U l = V l) → f₂ U = f₂ V)
    (d : ℕ) (hd : ∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v) :
    |qcdExpectReal N Nf L β κ (fun U => f₁ U * f₂ U) - qcdExpectReal N Nf L β κ f₁ * qcdExpectReal N Nf L β κ f₂| ≤
      8 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := by
  set Λ := linkPolymersIn (boxLinksZ4 0 L); set zR := qcdPolymerActivity N Nf β κ
  set touchA := touchVerts Λ (linkVertsZ4 A); set touchB := touchVerts Λ (linkVertsZ4 B); set touchAB := touchVerts Λ (linkVertsZ4 (A ∪ B))
  let forb (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
  let IA (ΓA : Finset LinkClusterZ4) := ∫ U : Config4D N L, f₁ U * ∏ F ∈ ΓA, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)
  let IB (ΓB : Finset LinkClusterZ4) := ∫ U : Config4D N L, f₂ U * ∏ F ∈ ΓB, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)
  let IAB (Γ : Finset LinkClusterZ4) := ∫ U : Config4D N L, (f₁ U * f₂ U) * ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)
  let rat (T : Finset LinkClusterZ4) := polymerZR vertIncompat zR (Λ \ T) / polymerZR vertIncompat zR Λ
  let VA (ΓA : Finset LinkClusterZ4) := linkVertsZ4 A ∪ ΓA.biUnion (fun F => linkVertsZ4 F.1); let VB (ΓB : Finset LinkClusterZ4) := linkVertsZ4 B ∪ ΓB.biUnion (fun F => linkVertsZ4 F.1)
  let CompA := touchA.powerset.filter (IsCompatible vertIncompat); let CompB := touchB.powerset.filter (IsCompatible vertIncompat); let CompAB := touchAB.powerset.filter (IsCompatible vertIncompat)
  let DecPairs := (CompA ×ˢ CompB).filter (fun p => Disjoint (VA p.1) (VB p.2)); let CoupPairs := (CompA ×ˢ CompB).filter (fun p => ¬ Disjoint (VA p.1) (VB p.2))
  let CoupAB := CompAB.filter (fun Γ => ¬ Disjoint (VA (Γ.filter (fun F => F ∈ touchA))) (VB (Γ.filter (fun F => F ∈ touchB))))
  let DecAB := CompAB.filter (fun Γ => Disjoint (VA (Γ.filter (fun F => F ∈ touchA))) (VB (Γ.filter (fun F => F ∈ touchB))))
  have hDec_bij : ∑ Γ ∈ DecAB, IAB Γ * rat (forb (A ∪ B) Γ) = ∑ p ∈ DecPairs, (IA p.1 * IB p.2) * rat (forb A p.1 ∪ forb B p.2) :=
    sum_decoupled_bij Λ Finset.Subset.rfl (qcdClusterIntegrand N Nf β κ) (fun _ _ _ hUV => qcdClusterIntegrand_eq_of_eq_on hUV) A B f₁ f₂ hf₁_loc hf₂_loc rat
  have hBnd_CoupAB : |∑ Γ ∈ CoupAB, IAB Γ * rat (forb (A ∪ B) Γ)| ≤ M₁ * M₂ * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := bnd_coupAB_aux hW L (boxLinksZ4 0 L) A B f₁ f₂ hM₁ hM₂ hf₁_cont hf₂_cont hf₁_bdd hf₂_bdd d hd
  have hBnd_CoupPairs : |∑ p ∈ CoupPairs, (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2))| ≤ M₁ * M₂ * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := bnd_coupPairs_aux hW L (boxLinksZ4 0 L) A B f₁ f₂ hM₁ hM₂ hf₁_cont hf₂_cont hf₁_bdd hf₂_bdd d hd
  have hBnd_DecPairs : |∑ p ∈ DecPairs, (IA p.1 * IB p.2) * (rat (forb A p.1 ∪ forb B p.2) - rat (forb A p.1) * rat (forb B p.2))| ≤ 6 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) := bnd_decPairs_aux hW L (boxLinksZ4 0 L) A B f₁ f₂ hM₁ hM₂ hf₁_cont hf₂_cont hf₁_bdd hf₂_bdd d hd
  have hDiffEq : qcdExpectReal N Nf L β κ (fun U => f₁ U * f₂ U) - qcdExpectReal N Nf L β κ f₁ * qcdExpectReal N Nf L β κ f₂ =
      (∑ p ∈ DecPairs, (IA p.1 * IB p.2) * (rat (forb A p.1 ∪ forb B p.2) - rat (forb A p.1) * rat (forb B p.2))) + (∑ Γ ∈ CoupAB, IAB Γ * rat (forb (A ∪ B) Γ)) - (∑ p ∈ CoupPairs, (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2))) := by
    rw [qcdExpectReal_eq_sum_touch hW (A ∪ B) (fun U => f₁ U * f₂ U) (hf₁_cont.mul hf₂_cont) fun U V hUV => congrArg₂ (· * ·) (hf₁_loc U V fun l hl => hUV l (Finset.mem_union_left _ hl)) (hf₂_loc U V fun l hl => hUV l (Finset.mem_union_right _ hl)), qcdExpectReal_eq_sum_touch hW A f₁ hf₁_cont hf₁_loc, qcdExpectReal_eq_sum_touch hW B f₂ hf₂_cont hf₂_loc]
    change (∑ Γ ∈ CompAB, IAB Γ * rat (forb (A ∪ B) Γ)) - (∑ ΓA ∈ CompA, IA ΓA * rat (forb A ΓA)) * (∑ ΓB ∈ CompB, IB ΓB * rat (forb B ΓB)) = _
    have hSplitAB := (Finset.sum_filter_add_sum_filter_not CompAB (fun Γ => Disjoint (VA (Γ.filter (fun F => F ∈ touchA))) (VB (Γ.filter (fun F => F ∈ touchB)))) (fun Γ => IAB Γ * rat (forb (A ∪ B) Γ))).symm
    have hProd : (∑ ΓA ∈ CompA, IA ΓA * rat (forb A ΓA)) * (∑ ΓB ∈ CompB, IB ΓB * rat (forb B ΓB)) = ∑ p ∈ CompA ×ˢ CompB, (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2)) := by rw [Finset.sum_product]; dsimp only; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hSplitP := (Finset.sum_filter_add_sum_filter_not (CompA ×ˢ CompB) (fun p => Disjoint (VA p.1) (VB p.2)) (fun p => (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2)))).symm
    rw [hSplitAB, hDec_bij, hProd, hSplitP]
    have hSub : (∑ p ∈ DecPairs, (IA p.1 * IB p.2) * rat (forb A p.1 ∪ forb B p.2)) - (∑ p ∈ DecPairs, (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2))) = ∑ p ∈ DecPairs, (IA p.1 * IB p.2) * (rat (forb A p.1 ∪ forb B p.2) - rat (forb A p.1) * rat (forb B p.2)) := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  rw [hDiffEq]
  have h1 := (abs_sub ((∑ p ∈ DecPairs, (IA p.1 * IB p.2) * (rat (forb A p.1 ∪ forb B p.2) - rat (forb A p.1) * rat (forb B p.2))) + ∑ Γ ∈ CoupAB, IAB Γ * rat (forb (A ∪ B) Γ))
    (∑ p ∈ CoupPairs, (IA p.1 * IB p.2) * (rat (forb A p.1) * rat (forb B p.2)))).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hC1 : M₁ * M₂ * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) ≤
      M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hM₁ hM₂) (by linarith [Nat.cast_nonneg (α := ℝ) B.card])) (Real.exp_nonneg _)) (Real.exp_nonneg _))
  exact h1.trans ((add_le_add (add_le_add hBnd_DecPairs (hBnd_CoupAB.trans hC1)) (hBnd_CoupPairs.trans hC1)).trans_eq (by ring))

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
