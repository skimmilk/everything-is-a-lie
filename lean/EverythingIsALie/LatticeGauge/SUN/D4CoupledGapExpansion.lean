/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw

/-!
# Coupled 4D Non-Abelian `SU(N)` Lattice Gauge Theory: Mass-Gap Cluster Expansion

Builds the observable, metric, two-weight Kotecký–Preiss decay, and exact three-term connected
correlation expansion for coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory on arbitrary
finite open-boundary boxes `L : Fin 4 → ℕ`:

- Real-valued locally gauge-invariant plaquette observable `plaqObs4D N p U = Re Tr(U_p) / N`
  with uniform bound `|plaqObs4D N p U| ≤ 1`, expectations `plaqExpect4D`, `twoPlaqExpect4D`,
  connected correlation `connPlaqCorr4D`, 4D `ℓ∞` base-vertex distance `plaqDist4D`, Euclidean
  time separation `timeDist4D ≤ plaqDist4D`, and connected path diameter bounds.
- Two-weight `N`-uniform and volume-uniform Kotecký–Preiss decay condition
  `KoteckyPreissDecayCond` with weights `a γ = |γ|`, `b γ = 2 |γ|`, and decay rate `δ = 1`
  throughout the explicit `N`- and `L`-independent strong-coupling window
  `InGapWindow β := 0 < β ∧ 84 * 2^20 * e^3 * (e^{2β} - 1) ≤ 1`
  (numerically `0 < β ≤ (1 / 2) * log (1 + (84 * 2^20 * e^3)⁻¹) ≈ 2.8 × 10⁻¹⁰`).
- General boundary-cluster / polymer-ratio decomposition `obsExpect4D_eq_sum_bdryClusters` and
  exact three-term factorization `connPlaqCorr4D_three_term_decomp` into bridging clusters,
  link-disjoint cluster pairs, and overlapping product pairs.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Gap
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm bdryClusters4D
  forbiddenPolymers4D validExt4D frontierClusters4D singlePlaqBox singlePlaq0 plaqEdge1 plaqEdge2
  plaqEdge3 plaqEdge4 plaqEdge1_ne_edge2 plaqEdge1_ne_edge3 plaqEdge1_ne_edge4 plaq4DEdges_eq_four
  card_plaq4DEdges plaqSetEdges plaqSharesEdge4D_refl plaqSharesEdge4D_symm components4D
  components4D_mem_valid biUnion_components4D components4D_biUnion mem_PolymerBox4D
  mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff mem_frontierClusters4D_iff
  card_frontierClusters4D_le geom_sum_range_le' sum_biUnion_le_of_nonneg)
noncomputable section

abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Gauge-Invariant Plaquette Observable, Connected Correlation & 4D Plaquette Metrics -/

section ObservableAndMetrics
variable {L : Fin 4 → ℕ}

/-- Real-valued normalized plaquette observable `Re Tr(U_p) / N` on `Config4D N L`. -/
def plaqObs4D (N : ℕ) (p : Plaq4D' L) (U : Config4D N L) : ℝ := suNReTr N (plaqHol4D N U p) / (N : ℝ)
lemma continuous_plaqObs4D (N : ℕ) (p : Plaq4D' L) : Continuous (plaqObs4D N p) :=
  ((suNReTr_continuous N).comp (continuous_plaqHol4D N p)).div_const _

/-- Uniform unit bound `|plaqObs4D N p U| ≤ 1` for every `N : ℕ`, plaquette `p`, and configuration `U`. -/
theorem abs_plaqObs4D_le_one (N : ℕ) (p : Plaq4D' L) (U : Config4D N L) : |plaqObs4D N p U| ≤ 1 := by
  unfold plaqObs4D; by_cases hN : N = 0
  · simp [hN]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]; exact abs_suNReTr_le N (plaqHol4D N U p)

/-- Exact local 4D `SU(N)` gauge invariance of `plaqObs4D`. -/
theorem plaqObs4D_gauge_invariant (N : ℕ) (g : GaugeTransform4D N L) (U : Config4D N L) (p : Plaq4D' L) :
    plaqObs4D N p (gaugeAct4D N g U) = plaqObs4D N p U := by
  unfold plaqObs4D; rw [plaqHol4D_gaugeAct, suNReTr_conj]

lemma plaqObs4D_eq_of_eq_on_edges (N : ℕ) (p : Plaq4D' L) {U V : Config4D N L}
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : plaqObs4D N p U = plaqObs4D N p V := by
  unfold plaqObs4D; rw [plaqHol4D_eq_of_eq_on_edges h]

/-- One-point, two-point, and connected plaquette correlations in coupled 4D `SU(N)` LGT. -/
def plaqExpect4D (N : ℕ) (L : Fin 4 → ℕ) (p : Plaq4D' L) (β : ℝ) : ℝ :=
  (∫ U, plaqObs4D N p U * boltzmann4D N β U ∂(μConfig4D N L)) / SUND4Coupled.partitionFn4D N L β
def twoPlaqExpect4D (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) : ℝ :=
  (∫ U, (plaqObs4D N p₁ U * plaqObs4D N p₂ U) * boltzmann4D N β U ∂(μConfig4D N L)) /
    SUND4Coupled.partitionFn4D N L β
def connPlaqCorr4D (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) : ℝ :=
  twoPlaqExpect4D N L p₁ p₂ β - plaqExpect4D N L p₁ β * plaqExpect4D N L p₂ β

/-- Symmetric natural-number distance `|a - b|`, 4D `ℓ∞` plaquette distance, and time separation. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)
lemma natDist_self (a : ℕ) : natDist a a = 0 := by unfold natDist; omega
lemma natDist_comm (a b : ℕ) : natDist a b = natDist b a := by unfold natDist; omega
lemma natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by unfold natDist; omega

def plaqDist4D (p₁ p₂ : Plaq4D' L) : ℕ :=
  (Finset.univ : Finset (Fin 4)).sup (fun ρ => natDist (p₁.2.2.1 ρ).1 (p₂.2.2.1 ρ).1)
def timeDist4D (p₁ p₂ : Plaq4D' L) : ℕ := natDist (p₁.2.2.1 3).1 (p₂.2.2.1 3).1
lemma plaqDist4D_self (p : Plaq4D' L) : plaqDist4D p p = 0 := by unfold plaqDist4D; simp [natDist_self]
lemma plaqDist4D_symm (p₁ p₂ : Plaq4D' L) : plaqDist4D p₁ p₂ = plaqDist4D p₂ p₁ := by
  unfold plaqDist4D; exact Finset.sup_congr rfl fun _ _ => natDist_comm _ _

lemma plaqDist4D_triangle (p₁ p₂ p₃ : Plaq4D' L) :
    plaqDist4D p₁ p₃ ≤ plaqDist4D p₁ p₂ + plaqDist4D p₂ p₃ := by
  unfold plaqDist4D
  refine Finset.sup_le fun ρ _ => (natDist_triangle _ (p₂.2.2.1 ρ).1 _).trans (Nat.add_le_add
    (Finset.le_sup (f := fun r => natDist (p₁.2.2.1 r).1 (p₂.2.2.1 r).1) (Finset.mem_univ ρ))
    (Finset.le_sup (f := fun r => natDist (p₂.2.2.1 r).1 (p₃.2.2.1 r).1) (Finset.mem_univ ρ)))

theorem timeDist4D_le_plaqDist4D (p₁ p₂ : Plaq4D' L) : timeDist4D p₁ p₂ ≤ plaqDist4D p₁ p₂ :=
  Finset.le_sup (f := fun ρ => natDist (p₁.2.2.1 ρ).1 (p₂.2.2.1 ρ).1) (Finset.mem_univ (3 : Fin 4))

private lemma plaq_coord_le_edge_coord {p : Plaq4D' L} {e : Link4D L} (he : e ∈ plaq4DEdges p)
    (ρ : Fin 4) : (p.2.2.1 ρ).1 ≤ (e.2.1 ρ).1 ∧ (e.2.1 ρ).1 ≤ (p.2.2.1 ρ).1 + 1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · by_cases h : ρ = μ; (subst h; simp [stepSite]); simp [stepSite, h]
  · by_cases h : ρ = ν; (subst h; simp [stepSite]); simp [stepSite, h]
  · exact ⟨le_rfl, Nat.le_succ _⟩

/-- Edge-sharing plaquettes lie at `ℓ∞` base-vertex distance at most `1`. -/
theorem plaqDist4D_le_one_of_sharesEdge {p q : Plaq4D' L} (h : plaqSharesEdge4D p q) :
    plaqDist4D p q ≤ 1 := by
  rcases h with ⟨e, hep, heq⟩; refine Finset.sup_le fun ρ _ => ?_
  have h1 := plaq_coord_le_edge_coord hep ρ; have h2 := plaq_coord_le_edge_coord heq ρ
  unfold natDist; omega

/-- Connected path diameter bound: any link-connected path inside `S` spans `ℓ∞` distance `≤ |S| - 1`. -/
lemma plaqDist4D_le_card_sub_one_of_reach :
    ∀ (n : ℕ) (S : Finset (Plaq4D' L)) {p q : Plaq4D' L},
      S.card = n → p ∈ S → Relation.ReflTransGen (adjIn4D S) p q → plaqDist4D p q ≤ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; rw [plaqDist4D_self]; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p b → b ≠ p →
        ∃ r ∈ S.erase p, plaqSharesEdge4D p r ∧ Relation.ReflTransGen (adjIn4D (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩
          exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hErCard : (S.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hCard]
    have hn2 : 2 ≤ n := by have : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have h1 := plaqDist4D_le_one_of_sharesEdge hpr
    have h2 := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq
    have h3 := plaqDist4D_triangle p r q; omega

lemma reflTransGen_adjIn4D_symm' {S : Finset (Plaq4D' L)} {a b : Plaq4D' L}
    (h : Relation.ReflTransGen (adjIn4D S) a b) : Relation.ReflTransGen (adjIn4D S) b a := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih => exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, plaqSharesEdge4D_symm hxy.2.2⟩).trans ih

lemma plaqDist4D_le_card_of_mem_bdryCluster {p : Plaq4D' L} {C : Finset (Plaq4D' L)}
    (hC : C ∈ bdryClusters4D (plaq4DEdges p)) {q : Plaq4D' L} (hq : q ∈ C) :
    plaqDist4D q p ≤ C.card := by
  rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, hep, her⟩, hrq⟩
  have h1 := plaqDist4D_le_card_sub_one_of_reach C.card C rfl hrC hrq
  have h2 := plaqDist4D_le_one_of_sharesEdge ⟨e, her, hep⟩
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨q, hq⟩
  have htri := plaqDist4D_triangle q r p; rw [plaqDist4D_symm q r] at htri; omega

end ObservableAndMetrics

/-! ### 2. Two-Weight `N`-Uniform Kotecký–Preiss Decay & Strong-Coupling Gap Window -/

section TwoWeightKP

/-- `N`- and `L`-independent strong-coupling mass-gap window:
`0 < β` and `84 * 2^20 * e^3 * (e^{2β} - 1) ≤ 1`. -/
def InGapWindow (β : ℝ) : Prop :=
  0 < β ∧ 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1

/-- Explicit `N`- and `L`-independent exponential-decay prefactor and mass-gap lower bound. -/
def suNGapPrefactor (_β : ℝ) : ℝ := 27 * (2 : ℝ) ^ 49 * Real.exp 9
def suNMassGapLowerBound (_β : ℝ) : ℝ := 1
lemma suNGapPrefactor_pos (β : ℝ) : 0 < suNGapPrefactor β := by unfold suNGapPrefactor; positivity
lemma suNMassGapLowerBound_pos (β : ℝ) : 0 < suNMassGapLowerBound β := by unfold suNMassGapLowerBound; norm_num

/-- Explicit `N`-independent strong-coupling witness `β₀ > 0` in `InGapWindow`. -/
theorem gapWindow_nonempty :
    ∃ β₀ : ℝ, 0 < β₀ ∧ InGapWindow β₀ ∧ 0 < suNGapPrefactor β₀ ∧ 0 < suNMassGapLowerBound β₀ := by
  let β₀ : ℝ := Real.log (1 + (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) / 2
  have hinv : 0 < (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hexp : Real.exp (2 * β₀) - 1 = (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹ := by
    rw [show 2 * β₀ = Real.log (1 + (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) by ring, Real.exp_log (by linarith)]; ring
  have hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β₀) - 1)) ≤ 1 := by
    rw [hexp]; have hne : 84 * (2 : ℝ) ^ 20 * Real.exp 3 ≠ 0 := by positivity
    have hEq : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (84 * (2 : ℝ) ^ 20 * Real.exp 3)⁻¹) = 1 := by field_simp [hne]
    linarith
  exact ⟨β₀, hβ0, ⟨hβ0, hSmall⟩, suNGapPrefactor_pos β₀, suNMassGapLowerBound_pos β₀⟩

/-- **Two-Weight `N`-Uniform and Volume-Uniform Kotecký–Preiss Decay Condition** for coupled 4D
`SU(N)` lattice gauge theory with `a γ = |γ|` and `b γ = 2 |γ|` (`δ = 1`). -/
theorem koteckyPreissDecayCond_suN_4d (N : ℕ) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
        ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Plaq4D' L)
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
        ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
          ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp 3) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + 2 * (γ'.card : ℝ) = (γ'.card : ℝ) * 3 by ring]
              exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_le N hβ γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp 3) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp 3) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L))
              simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc) (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg 3)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc ∑ γ' ∈ P₀, ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
        ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m),
            ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m,
            ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆
      γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ =>
        (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc ∑ γ' ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) γ, ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
      ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')),
          ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
          ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ)) :=
        Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
                ‖polymerActivity4DC N β γ'‖ * Real.exp ((γ'.card : ℝ) + 2 * (γ'.card : ℝ))
            ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p)))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp

lemma sum_forbidden_exp3_le (N : ℕ) (L : Fin 4 → ℕ) (B : Finset (Link4D L)) (C : Finset (Plaq4D' L)) {β : ℝ}
    (hDecay : KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC N β)
      (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L)) :
    ∑ γ ∈ forbiddenPolymers4D B C, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) + (C.card : ℝ) := by
  classical
  have hSingle : ∀ q : Plaq4D' L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q},
      ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun q => by
    have h := hDecay.2.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
    simpa [show ∀ x : ℝ, x + 2 * x = 3 * x from fun _ => by ring] using h
  let touchE : Link4D L → Finset (Finset (Plaq4D' L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩
        exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C ⊆
      B.biUnion touchE ∪ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC,
        Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset (Plaq4D' L), 0 ≤ ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) :=
    fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE)
    (s₂ := C.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q})
    (f := fun γ => ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)))
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}),
      ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (B.card : ℝ) :=
    (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}),
      ‖polymerActivity4DC N β γ‖ * Real.exp (3 * (γ.card : ℝ)) ≤ (C.card : ℝ) :=
    (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

lemma sum_bdryClusters_exp3_le (L : Fin 4 → ℕ) (B : Finset (Link4D L)) {β : ℝ} (hβ : 0 ≤ β)
    (hu : (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) ≤ 1 / 2) :
    ∑ C ∈ bdryClusters4D B, (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) ≤
      2 * (2 : ℝ) ^ (B.biUnion incidentPlaqs4D).card := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1); have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β
  set F := B.biUnion incidentPlaqs4D; set M := Fintype.card (Plaq4D' L)
  have hSub : bdryClusters4D B ⊆ (Finset.range (M + 1)).biUnion (fun m => frontierClusters4D F m) := fun C hC => by
    refine Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ C)),
      mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ?_⟩⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩
    exact ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩
  have hDisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  calc ∑ C ∈ bdryClusters4D B, (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ))
      ≤ ∑ C ∈ (Finset.range (M + 1)).biUnion (fun m => frontierClusters4D F m),
          (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (pow_nonneg he2β _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.range (M + 1), ∑ C ∈ frontierClusters4D F m,
          (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ)) := Finset.sum_biUnion hDisj
    _ ≤ ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ F.card * u ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C.card * Real.exp (3 * (C.card : ℝ))
            = ((frontierClusters4D F m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp 3) ^ m := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C hC => ?_
              rw [(mem_frontierClusters4D_iff.mp hC).1, mul_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ) 3]
          _ ≤ ((2 : ℝ) ^ F.card * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp 3) ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_frontierClusters4D_le m F) (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg 3)) m)
          _ = (2 : ℝ) ^ F.card * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    _ = (2 : ℝ) ^ F.card * ∑ m ∈ Finset.range (M + 1), u ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ F.card * 2 := mul_le_mul_of_nonneg_left
        ((geom_sum_range_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)) (by positivity)
    _ = 2 * (2 : ℝ) ^ F.card := mul_comm _ _

end TwoWeightKP

/-! ### 3. General Boundary-Cluster Expansion & Exact 3-Term Factorization of `connPlaqCorr4D` -/

section ClusterExpansion
variable {L : Fin 4 → ℕ}

/-- Real cluster integral `∫ f(U) ∏_{q ∈ C} plaqPerturb(U_q) dμ` for a local observable `f`. -/
def obsClusterInt4D (N : ℕ) (f : Config4D N L → ℝ) (β : ℝ) (C : Finset (Plaq4D' L)) : ℝ :=
  ∫ U, f U * (∏ q ∈ C, plaqPerturb N β (plaqHol4D N U q)) ∂(μConfig4D N L)
lemma mem_bdryComp' {B : Finset (Link4D L)} {S : Finset (Plaq4D' L)} {x : Plaq4D' L} :
    x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
private lemma mem_valExt' {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D' L)} {Γ : Finset (Finset (Plaq4D' L))} :
    Γ ∈ validExt4D B C₀ ↔ (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by
  classical simp [validExt4D, Finset.subset_iff]

private lemma bdryComp_mem_bClust' (B : Finset (Link4D L)) (S : Finset (Plaq4D' L)) :
    bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp'.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp'.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact ih.tail ⟨mem_bdryComp'.mpr ⟨hab.1, r, hrS, hrB, hra⟩, mem_bdryComp'.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

private lemma bdryComp_eq_disj' {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D' L)}
    (hC₀ : C₀ ∈ bdryClusters4D B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p)
    (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) :
    bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩
  ext q; rw [mem_bdryComp']; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih =>
      exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

/-- General exact boundary-cluster / polymer-ratio decomposition for any continuous local observable
depending only on links in `B`. -/
theorem obsExpect4D_eq_sum_bdryClusters (N : ℕ) (L : Fin 4 → ℕ) (B : Finset (Link4D L))
    (f : Config4D N L → ℝ) (hfCont : Continuous f)
    (hfDep : ∀ U V : Config4D N L, (∀ e ∈ B, U e = V e) → f U = f V) (β : ℝ) :
    (((∫ U, f U * boltzmann4D N β U ∂(μConfig4D N L)) / SUND4Coupled.partitionFn4D N L β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, (obsClusterInt4D N f β C₀ : ℂ) *
        (polymerZ (@incompat4D L) (polymerActivity4DC N β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) /
          polymerZ (@incompat4D L) (polymerActivity4DC N β) (PolymerBox4D L)) := by
  have hNumReal : (∫ U, f U * boltzmann4D N β U ∂(μConfig4D N L)) =
      (linkPartition N β) ^ Fintype.card (Plaq4D' L) *
        ∑ C₀ ∈ bdryClusters4D B, obsClusterInt4D N f β C₀ *
          ∑ Γ ∈ validExt4D B C₀, ∏ γ ∈ Γ, polymerActivity4D N β γ := by
    simp_rw [show ∀ U : Config4D N L, f U * boltzmann4D N β U = (linkPartition N β) ^ Fintype.card (Plaq4D' L) *
      ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, f U * ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) from
      fun U => by rw [boltzmann4D_eq_linkPartition_mul_sum, mul_left_comm, Finset.mul_sum]]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
      (f := fun S U => f U * ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) fun S _ =>
      integrable_of_continuous_config4D (hfCont.mul (continuous_finsetProd S fun p _ =>
        (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)))]
    refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B)
      (f := fun x => obsClusterInt4D N f β x.1 * ∏ γ ∈ x.2, polymerActivity4D N β γ)]
    refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩
      rw [Finset.mem_powerset] at hSub
      refine Finset.mem_sigma.mpr ⟨bdryComp_mem_bClust' B S, mem_valExt'.mpr ⟨fun γ hγ => ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
      rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        rcases mem_bdryComp'.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB,
          hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)
    · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset fun _ hx => (mem_bdryComp'.mp hx).1
    · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩; rcases mem_valExt'.mp hΓ with ⟨hSub, hComp⟩
      have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hSub γ hγ).1, hComp⟩
      obtain ⟨hBC, hDisj⟩ := bdryComp_eq_disj' (S' := Γ.biUnion id) hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_)
      change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
    · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀; have hCsub : C₀ ⊆ S := fun _ hx => (mem_bdryComp'.mp hx).1
      have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
        · exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases mem_bdryComp'.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp'.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
      simp_rw [show ∀ U : Config4D N L, f U * (∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p)) =
          (f U * ∏ p ∈ C₀, plaqPerturb N β (plaqHol4D N U p)) * ∏ p ∈ S', plaqPerturb N β (plaqHol4D N U p) from fun U => by
        rw [← Finset.union_sdiff_of_subset hCsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
      rw [integral_mul_of_disjoint_linkDeps (B ∪ plaqSetEdges C₀)
        (f := fun U => f U * ∏ p ∈ C₀, plaqPerturb N β (plaqHol4D N U p)) (g := fun U => ∏ p ∈ S', plaqPerturb N β (plaqHol4D N U p))
        (fun U V hUV => by
          rw [hfDep U V fun e he => hUV e (Finset.mem_union_left _ he)]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β)
            (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
        (fun U V hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β)
          (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))]
      have hAct := integral_prod_plaqPerturb_eq_prod_activity N β (components4D_mem_valid S'); rw [biUnion_components4D] at hAct
      exact congrArg (_ * ·) hAct
  have hc0ne : ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
  have hNumC : ((∫ U, f U * boltzmann4D N β U ∂(μConfig4D N L) : ℝ) : ℂ) = ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
      ∑ C₀ ∈ bdryClusters4D B, (obsClusterInt4D N f β C₀ : ℂ) *
        polymerZ (@incompat4D L) (polymerActivity4DC N β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) := by
    rw [hNumReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr (by classical ext Γ; simp [validExt4D]) fun Γ _ => ?_)
    rw [Complex.ofReal_prod]; rfl
  rw [Complex.ofReal_div, hNumC, partitionFn4D_eq_polymerZ, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-- Link-disjointness predicate for a pair of boundary clusters around `p₁` and `p₂`. -/
def IsDecoupled4D (p₁ p₂ : Plaq4D' L) (C₁ C₂ : Finset (Plaq4D' L)) : Prop :=
  Disjoint (plaq4DEdges p₁ ∪ plaqSetEdges C₁) (plaq4DEdges p₂ ∪ plaqSetEdges C₂)
instance instDecidableIsDecoupled4D (p₁ p₂ : Plaq4D' L) (C₁ C₂ : Finset (Plaq4D' L)) :
    Decidable (IsDecoupled4D p₁ p₂ C₁ C₂) := by unfold IsDecoupled4D; infer_instance

/-- Complex polymer deletion ratio `Z(Λ \ Forbidden(B, C)) / Z(Λ)`. -/
def polyRatio (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) (B : Finset (Link4D L)) (C : Finset (Plaq4D' L)) : ℂ :=
  polymerZ (@incompat4D L) (polymerActivity4DC N β) (PolymerBox4D L \ forbiddenPolymers4D B C) /
    polymerZ (@incompat4D L) (polymerActivity4DC N β) (PolymerBox4D L)

lemma forbiddenPolymers4D_union (B₁ B₂ : Finset (Link4D L)) (C₁ C₂ : Finset (Plaq4D' L)) :
    forbiddenPolymers4D (B₁ ∪ B₂) (C₁ ∪ C₂) = forbiddenPolymers4D B₁ C₁ ∪ forbiddenPolymers4D B₂ C₂ := by
  ext γ; simp only [mem_forbiddenPolymers4D_iff, Finset.mem_union]; constructor
  · rintro ⟨hBox, p, hpγ, ⟨e, he1 | he2, hep⟩ | ⟨q, hq1 | hq2, hSh⟩⟩
    · exact Or.inl ⟨hBox, p, hpγ, Or.inl ⟨e, he1, hep⟩⟩
    · exact Or.inr ⟨hBox, p, hpγ, Or.inl ⟨e, he2, hep⟩⟩
    · exact Or.inl ⟨hBox, p, hpγ, Or.inr ⟨q, hq1, hSh⟩⟩
    · exact Or.inr ⟨hBox, p, hpγ, Or.inr ⟨q, hq2, hSh⟩⟩
  · rintro (⟨hBox, p, hpγ, ⟨e, he, hep⟩ | ⟨q, hq, hSh⟩⟩ | ⟨hBox, p, hpγ, ⟨e, he, hep⟩ | ⟨q, hq, hSh⟩⟩)
    · exact ⟨hBox, p, hpγ, Or.inl ⟨e, Or.inl he, hep⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inr ⟨q, Or.inl hq, hSh⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inl ⟨e, Or.inr he, hep⟩⟩
    · exact ⟨hBox, p, hpγ, Or.inr ⟨q, Or.inr hq, hSh⟩⟩

/-- **Exact 3-Term Connected-Correlation Factorization:** decomposes `connPlaqCorr4D` into
bridging clusters, decoupled pairs (with exact Haar factorization and polymer-ratio difference),
and overlapping product pairs. -/
theorem connPlaqCorr4D_three_term_decomp (N : ℕ) (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D' L) (β : ℝ) :
    let B₁ := plaq4DEdges p₁; let B₂ := plaq4DEdges p₂; let B₁₂ := B₁ ∪ B₂
    let f₁ := plaqObs4D N p₁; let f₂ := plaqObs4D N p₂; let f₁₂ := fun U => f₁ U * f₂ U
    ((connPlaqCorr4D N L p₁ p₂ β : ℝ) : ℂ) =
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => ¬ IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
          (polyRatio N L β B₁₂ (x.1 ∪ x.2) - polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
          (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) := by
  set B₁ := plaq4DEdges p₁; set B₂ := plaq4DEdges p₂; set B₁₂ := B₁ ∪ B₂
  set f₁ := plaqObs4D N p₁; set f₂ := plaqObs4D N p₂; set f₁₂ := fun U => f₁ U * f₂ U
  have hE1 : (plaqExpect4D N L p₁ β : ℂ) = ∑ C ∈ bdryClusters4D B₁, (obsClusterInt4D N f₁ β C : ℂ) * polyRatio N L β B₁ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₁ f₁ (continuous_plaqObs4D N p₁) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges N p₁ h) β
  have hE2 : (plaqExpect4D N L p₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₂, (obsClusterInt4D N f₂ β C : ℂ) * polyRatio N L β B₂ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₂ f₂ (continuous_plaqObs4D N p₂) (fun _ _ h => plaqObs4D_eq_of_eq_on_edges N p₂ h) β
  have hE12 : (twoPlaqExpect4D N L p₁ p₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₁₂, (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₁₂ f₁₂ ((continuous_plaqObs4D N p₁).mul (continuous_plaqObs4D N p₂))
      (fun _ _ h => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges N p₁ fun e he => h e (Finset.mem_union_left _ he))
        (plaqObs4D_eq_of_eq_on_edges N p₂ fun e he => h e (Finset.mem_union_right _ he))) β
  have hUnionEq : ∀ C ∈ bdryClusters4D B₁₂, bdryComponent4D B₁ C ∪ bdryComponent4D B₂ C = C := fun C hC => by
    ext q; simp only [Finset.mem_union, mem_bdryComp']
    refine ⟨fun h => h.elim And.left And.left, fun hq => ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, he12, her⟩, hrq⟩
    rcases Finset.mem_union.mp he12 with he1 | he2
    · exact Or.inl ⟨hq, r, hrC, ⟨e, he1, her⟩, hrq⟩
    · exact Or.inr ⟨hq, r, hrC, ⟨e, he2, her⟩, hrq⟩
  have hPairDisj : ∀ {C₁ C₂ : Finset (Plaq4D' L)}, C₁ ∈ bdryClusters4D B₁ → C₂ ∈ bdryClusters4D B₂ → IsDecoupled4D p₁ p₂ C₁ C₂ →
      bdryComponent4D B₁ (C₁ ∪ C₂) = C₁ ∧ bdryComponent4D B₂ (C₁ ∪ C₂) = C₂ ∧ Disjoint C₁ C₂ := by
    intro C₁ C₂ hC₁ hC₂ hDec
    have h1 := bdryComp_eq_disj' hC₁
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_left _ heB) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
    have h2 := bdryComp_eq_disj' hC₂
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_left _ heB))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)))
    rw [Finset.union_comm C₂ C₁] at h2; exact ⟨h1.1, h2.1, h1.2⟩
  have hDecBij :
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
          (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
          (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * polyRatio N L β B₁₂ (x.1 ∪ x.2) := by
    refine Finset.sum_nbij' (fun C => (bdryComponent4D B₁ C, bdryComponent4D B₂ C)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bdryComp_mem_bClust' B₁ C, bdryComp_mem_bClust' B₂ C⟩, (Finset.mem_filter.mp hC).2⟩
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨hB1, hB2, _⟩ := hPairDisj hC₁ hC₂ hDec
      have hLift : ∀ {A S : Finset (Plaq4D' L)} {B' : Finset (Link4D L)}, A ⊆ S → B' ⊆ B₁₂ →
          ∀ {q}, reachIn4D B' A q → reachIn4D B₁₂ S q := by
        intro A S B' hAS hBB q ⟨r, hrA, ⟨e, heB, her⟩, hrq⟩
        refine ⟨r, hAS hrA, ⟨e, hBB heB, her⟩, ?_⟩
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
      have hFac : obsClusterInt4D N f₁₂ β C = obsClusterInt4D N f₁ β C₁ * obsClusterInt4D N f₂ β C₂ := by
        unfold obsClusterInt4D
        simp_rw [show ∀ U : Config4D N L, f₁₂ U * ∏ q ∈ C, plaqPerturb N β (plaqHol4D N U q) =
            (f₁ U * ∏ q ∈ C₁, plaqPerturb N β (plaqHol4D N U q)) * (f₂ U * ∏ q ∈ C₂, plaqPerturb N β (plaqHol4D N U q)) from fun U => by
          rw [← hU, Finset.prod_union hDisjC]; dsimp only [f₁₂]; ring]
        exact integral_mul_of_disjoint_linkDeps (B₁ ∪ plaqSetEdges C₁)
          (f := fun U => f₁ U * ∏ q ∈ C₁, plaqPerturb N β (plaqHol4D N U q))
          (g := fun U => f₂ U * ∏ q ∈ C₂, plaqPerturb N β (plaqHol4D N U q))
          (fun U V hUV => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges N p₁ fun e he => hUV e (Finset.mem_union_left _ he))
            (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he =>
              hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩)))))
          (fun U V hUV => congrArg₂ (· * ·) (plaqObs4D_eq_of_eq_on_edges N p₂ fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_left _ he)))
            (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he =>
              hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))))))
      dsimp only; rw [hU, hFac, Complex.ofReal_mul]
  have hProdSplit : (plaqExpect4D N L p₁ β : ℂ) * (plaqExpect4D N L p₂ β : ℂ) =
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupled4D p₁ p₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) := by
    rw [hE1, hE2, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂) (fun x => IsDecoupled4D p₁ p₂ x.1 x.2)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [connPlaqCorr4D, Complex.ofReal_sub, Complex.ofReal_mul, hE12,
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁₂) (fun C => IsDecoupled4D p₁ p₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
    hDecBij, hProdSplit]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

end ClusterExpansion
end
end EverythingIsALie.LatticeGauge.SUND4Gap
