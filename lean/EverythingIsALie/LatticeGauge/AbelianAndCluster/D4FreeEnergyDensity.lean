/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.PolymerFreeEnergyDensity
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw

/-!
# Infinite-Volume Free-Energy Density of Coupled 4D `ℤ₂` and Pure `SU(N)` Yang–Mills Lattice Gauge Theories

Instantiates the lexicographic Kotecký–Preiss free-energy density engine
(`PolymerFreeEnergyDensity.lean`) on both coupled 4D lattice gauge theories with free boundary
conditions and nonzero isotropic coupling `β`:

1. **Coupled 4D `ℤ₂` Wegner Lattice Gauge Theory** (strong-coupling window `0 ≤ β`,
   `2^28 * tanh β < 1`):
   - Per-site limit `log (Z4D (L_k) β) / (∏ μ, L_k μ) → z2FreeEnergyDensity β` and per-plaquette
     limit `log (Z4D (L_k) β) / |Plaq4D (L_k)| → z2FreeEnergyDensity β / 6` for ANY sequence of
     4D boxes `L_k` with `∀ μ, L_k μ → ∞` (`tendsto_z2_4d_freeEnergyDensity`).
   - Exact 3-cube leading-order asymptotics
     `|z2FreeEnergyDensity β - 6 * log (cosh β)| ≤ 336 * (2^20 * e^3)^6 * (tanh β)^6`
     and strict positivity `6 * log (cosh β) ≤ z2FreeEnergyDensity β`, `0 < z2FreeEnergyDensity β`
     for `β > 0`.
2. **Coupled 4D Pure `SU(N)` Yang–Mills (`N ≥ 2`, including `SU(2)` and pure `SU(3)` Yang–Mills,
   the QCD gauge group)** (`N`-independent strong-coupling window `0 ≤ β`,
   `2^28 * (exp (2 * β) - 1) < 1`, strictly containing `SUND4Coupled.InStrongCouplingWindow`):
   - Ambient `ℤ⁴` translation-invariant all-`N` Haar polymer activities, dangling-link vanishing,
     and exact minimal nonvanishing cluster size `6 ≤ |S|` (elementary 3-cube order).
   - Per-site limit `log (partitionFn4D N (L_k) β) / (∏ μ, L_k μ) → suNFreeEnergyDensity N β` and
     per-plaquette limit `log (partitionFn4D N (L_k) β) / |Plaq4D (L_k)| → suNFreeEnergyDensity N β / 6`
     for ANY sequence of 4D boxes `L_k` with `∀ μ, L_k μ → ∞` (`tendsto_suN_4d_freeEnergyDensity`).
   - Exact 3-cube asymptotics
     `|suNFreeEnergyDensity N β - 6 * log (linkPartition N β)| ≤ 336 * (2^20 * e^3)^6 * (exp (2 * β) - 1)^6`
     (and hence `O((exp (2 * β) - 1)^2)`), nonnegativity `0 ≤ suNFreeEnergyDensity N β` for `N ≥ 2`.
3. **Concrete Benchmarks, `β = 0` Sanity Checks & Master Theorem:**
   Explicit non-vacuous witness `β₀ = 1 / 2^31 > 0` in both windows, `β = 0` exact normalization
   (`Z(L, 0) = 1`, free-energy density `= 0`), `SU(2)` and pure `SU(3)` Yang–Mills benchmarks, and
   `lattice_d4_free_energy_density_master`.
-/

namespace EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.Z2D4Bulk EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.SUND4 (suNReTr suNReTr_continuous)
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.Lie MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section

/-! ### 1. Coupled 4D `ℤ₂` Lattice Gauge Theory Infinite-Volume Free-Energy Density -/

private def shiftPolymer4D (w : SiteZ4) (γ : Polymer4D) : Polymer4D where
  plaqs := γ.plaqs.map (shiftPlaqZ4 w)
  nonempty := γ.nonempty.map
  closed e := by
    let e' : LinkZ4 := (e.1, fun ρ => e.2 ρ - w ρ)
    have hEq : boundaryZ4 (γ.plaqs.map (shiftPlaqZ4 w)) e = boundaryZ4 γ.plaqs e' := by
      rw [boundaryZ4, boundaryZ4, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hiff : e ∈ plaqEdgesZ4 (shiftPlaqZ4 w p) ↔ e' ∈ plaqEdgesZ4 p := by
        rw [shiftPlaqZ4_edges, Finset.mem_map]; constructor
        · rintro ⟨l, hl, hle⟩; rw [shiftLinkZ4_apply] at hle; rcases Prod.mk.injEq .. ▸ hle with ⟨h1, h2⟩
          rwa [show l = e' from Prod.ext h1 (funext fun ρ => by dsimp only [e']; have := congrFun h2 ρ; simp only [shiftSiteZ4] at this; omega)] at hl
        · intro he'; exact ⟨e', he', Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4, e'])⟩
      simp only [hiff]
    rw [hEq, γ.closed e']
  connected p hp q hq := by
    rw [Finset.mem_map] at hp hq; rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 γ.plaqs) p₀ b →
        Relation.ReflTransGen (adjInZ4 (γ.plaqs.map (shiftPlaqZ4 w))) (shiftPlaqZ4 w p₀) (shiftPlaqZ4 w b) := by
      intro b hP; induction hP with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        rcases hxy.2.2 with ⟨e, hex, hey⟩
        exact ih.tail ⟨Finset.mem_map.mpr ⟨x, hxy.1, rfl⟩, Finset.mem_map.mpr ⟨y, hxy.2.1, rfl⟩,
          shiftLinkZ4 w e, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hex, rfl⟩,
          by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hey, rfl⟩⟩
    exact hLift (γ.connected p₀ hp₀ q₀ hq₀)

/-- Coupled 4D `ℤ₂` closed-surface polymer system as a `PlaqPolymerSystem4D`. -/
def z2System4D (β : ℝ) : PlaqPolymerSystem4D :=
  { P := Polymer4D, decEq := inferInstance, plaqs := Polymer4D.plaqs, plaqs_inj := fun _ _ h => Polymer4D.ext h,
    nonempty := Polymer4D.nonempty, connected := Polymer4D.connected, shift := shiftPolymer4D, plaqs_shift := fun _ _ => rfl,
    polymersIn := Z2D4Thermo.polymersIn, mem_polymersIn_iff := mem_polymersIn_iff,
    zR := fun γ => (Real.tanh β) ^ γ.plaqs.card,
    zR_shift := fun w γ => by change (Real.tanh β) ^ (γ.plaqs.map (shiftPlaqZ4 w)).card = _; rw [Finset.card_map] }

/-- Infinite-volume per-site and per-plaquette free-energy density of coupled 4D `ℤ₂` LGT. -/
def z2FreeEnergyDensity (β : ℝ) : ℝ := 6 * Real.log (Real.cosh β) + (z2System4D β).freeEnergyDensity
def z2FreeEnergyPerPlaq (β : ℝ) : ℝ := z2FreeEnergyDensity β / 6

private lemma z2_kp_and_origin {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (z2System4D β).incompat (z2System4D β).zC (z2System4D β).a (z2System4D β).b ((z2System4D β).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq (z2System4D β).anchor ((z2System4D β).polymersIn U) 0,
      |(z2System4D β).zR γ| * Real.exp ((z2System4D β).a γ + (z2System4D β).b γ) ≤ cubeAsympConst * (Real.tanh β) ^ 6) :=
  let ht0 : 0 ≤ Real.tanh β := (eq_or_lt_of_le hβ).elim (fun h => by rw [← h]; simp) (fun h => (tanh_pos_of_pos h).le)
  (z2System4D β).kpDecay_and_origin_sum_of_cube_bound ht0 hHighT (fun γ _ => card_polymer4D_ge_six γ)
    (fun γ => by change |(Real.tanh β) ^ γ.plaqs.card| ≤ _; rw [abs_of_nonneg (pow_nonneg ht0 _)]; exact le_rfl)

private lemma z2_Z4D_eq_cosh_mul_polymerZR (L : Fin 4 → ℕ) (β : ℝ) :
    Z4D L β = (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) *
      polymerZR (z2System4D β).incompat (z2System4D β).zR ((z2System4D β).boxPolymers 0 L) := by
  have hBox0 : (z2System4D β).boxPolymers 0 L = Z2D4Thermo.boxPolymers L := by
    change Z2D4Thermo.polymersIn (shiftedBoxPlaqs 0 L) = Z2D4Thermo.polymersIn (boxPlaqs L)
    congr 1; ext p; simp only [shiftedBoxPlaqs, Finset.mem_map, shiftPlaqZ4_apply]
    have hId : ∀ q : PlaqZ4, (q.1, shiftSiteZ4 0 q.2) = q := fun q => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4])
    simp [hId]
  have hZeq : polymerZR (z2System4D β).incompat (z2System4D β).zR ((z2System4D β).boxPolymers 0 L) =
      polymerZR incompat4D (fun γ => (Real.tanh β) ^ γ.plaqs.card) (Z2D4Thermo.boxPolymers L) := by
    let e : Polymer4D ↪ (z2System4D β).P := ⟨id, fun _ _ h => h⟩
    have hMap : (Z2D4Thermo.boxPolymers L).map e = (z2System4D β).boxPolymers 0 L := by
      rw [hBox0]; apply Finset.ext; intro γ
      exact (Finset.mem_map (f := e)).trans ⟨fun ⟨_, h, hEq⟩ => hEq ▸ h, fun h => ⟨γ, h, rfl⟩⟩
    rw [← hMap]
    exact polymerZR_map_eq e (fun γ => (Real.tanh β) ^ γ.plaqs.card) (z2System4D β).zR _ (fun _ _ => Iff.rfl) (fun _ => rfl)
  apply Complex.ofReal_injective
  rw [Z4D_eq_cosh_mul_polymerZ, Complex.ofReal_mul, Complex.ofReal_pow, card_boxPlaqs, hZeq, polymerZR_ofReal]
  exact congrArg (_ * ·) (congrArg (fun f => polymerZ incompat4D f (Z2D4Thermo.boxPolymers L))
    (funext fun γ => (Complex.ofReal_pow (Real.tanh β) γ.plaqs.card).symm))

/-- **Coupled 4D `ℤ₂` Infinite-Volume Free-Energy Density Theorem:** For any `β ≥ 0` with
`2^28 * tanh β < 1` and ANY sequence of 4D boxes `LSeq` with all 4 side lengths tending to `∞`,
both the per-site and per-plaquette free-energy densities converge to their exact limits. -/
theorem tendsto_z2_4d_freeEnergyDensity {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (z2FreeEnergyDensity β)) ∧
    Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (z2FreeEnergyPerPlaq β)) := by
  have ht0 : 0 ≤ Real.tanh β := (eq_or_lt_of_le hβ).elim (fun h => by rw [← h]; simp) (fun h => (tanh_pos_of_pos h).le)
  have hKO := z2_kp_and_origin hβ hHighT
  exact (z2System4D β).tendsto_factorized_freeEnergy (Real.cosh_pos β) (fun L => z2_Z4D_eq_cosh_mul_polymerZR L β)
    (mul_nonneg cubeAsympConst_nonneg (pow_nonneg ht0 6)) hKO.1 hKO.2 LSeq hGrow

/-- Exact 3-cube strong-coupling asymptotics and strict positivity of `z2FreeEnergyDensity β`. -/
theorem z2FreeEnergyDensity_asymptotics_and_pos {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    |z2FreeEnergyDensity β - 6 * Real.log (Real.cosh β)| ≤ cubeAsympConst * (Real.tanh β) ^ 6 ∧
      6 * Real.log (Real.cosh β) ≤ z2FreeEnergyDensity β ∧ (0 < β → 0 < z2FreeEnergyDensity β) := by
  have ht0 : 0 ≤ Real.tanh β := (eq_or_lt_of_le hβ).elim (fun h => by rw [← h]; simp) (fun h => (tanh_pos_of_pos h).le)
  have hM0 : 0 ≤ cubeAsympConst * (Real.tanh β) ^ 6 := mul_nonneg cubeAsympConst_nonneg (pow_nonneg ht0 6)
  have hKO := z2_kp_and_origin hβ hHighT
  have hAsymp : |z2FreeEnergyDensity β - 6 * Real.log (Real.cosh β)| ≤ cubeAsympConst * (Real.tanh β) ^ 6 := by
    rw [show z2FreeEnergyDensity β - 6 * Real.log (Real.cosh β) = (z2System4D β).freeEnergyDensity by unfold z2FreeEnergyDensity; ring]
    exact ((z2System4D β).tendsto_centeredIncrement hM0 hKO.1 hKO.2).2.1
  have hPolyNN : 0 ≤ (z2System4D β).freeEnergyDensity := by
    have hLim := (z2System4D β).tendsto_log_polymerZR_div_volume hM0 hKO.1 hKO.2 (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1)
    refine ge_of_tendsto hLim (Filter.Eventually.of_forall fun n => div_nonneg (Real.log_nonneg ?_) (by positivity))
    have hEmpty : (∅ : Finset (z2System4D β).P) ∈ ((z2System4D β).boxPolymers 0 (isoBox (n + 1))).powerset.filter (IsCompatible (z2System4D β).incompat) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isCompatible_empty _⟩
    have hGe := Finset.single_le_sum (f := fun Γ : Finset (z2System4D β).P => ∏ γ ∈ Γ, (z2System4D β).zR γ)
      (fun Γ _ => Finset.prod_nonneg fun γ _ => pow_nonneg ht0 _) hEmpty
    simpa only [polymerZR, Finset.prod_empty] using hGe
  refine ⟨hAsymp, by unfold z2FreeEnergyDensity; linarith, fun hβPos => ?_⟩
  have hCoshGt : 1 < Real.cosh β := by
    have hsq : 0 < (Real.exp β - Real.exp (-β)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => by have := Real.exp_injective h; linarith)
    have hprod : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.cosh_eq]; nlinarith [Real.exp_pos β, Real.exp_pos (-β), sq_nonneg (Real.exp β - 1)]
  unfold z2FreeEnergyDensity; linarith [Real.log_pos hCoshGt]

theorem z2FreeEnergyDensity_zero : (∀ L : Fin 4 → ℕ, Z4D L 0 = 1) ∧ z2FreeEnergyDensity 0 = 0 := by
  have hZ0 : ∀ L : Fin 4 → ℕ, Z4D L 0 = 1 := fun L => by
    rw [z2_Z4D_eq_cosh_mul_polymerZR, Real.cosh_zero, one_pow, one_mul, polymerZR, Finset.sum_eq_single ∅]
    · simp
    · intro Γ _ hne; obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.prod_eq_zero hγ (by change (Real.tanh 0) ^ γ.plaqs.card = 0; rw [Real.tanh_zero, zero_pow (Finset.card_pos.mpr γ.nonempty).ne'])
    · intro hAbs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isCompatible_empty _⟩) hAbs
  have hLim := (tendsto_z2_4d_freeEnergyDensity le_rfl (by simp) (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1)).1
  have h0 : Tendsto (fun n : ℕ => Real.log (Z4D (isoBox (n + 1)) 0) / (∏ ρ : Fin 4, ((isoBox (n + 1) ρ : ℕ) : ℝ))) atTop (nhds 0) := by
    simp_rw [hZ0, Real.log_one, zero_div]; exact tendsto_const_nhds
  exact ⟨hZ0, tendsto_nhds_unique hLim h0⟩

/-! ### 2. Ambient `ℤ⁴` All-`N` Pure `SU(N)` Polymer Activities & Minimal Size `≥ 6` -/

def extendByOneSUN (N : ℕ) {E : Finset LinkZ4} (u : { e : LinkZ4 // e ∈ E } → CompactSU N) (e : LinkZ4) : CompactSU N :=
  if h : e ∈ E then u ⟨e, h⟩ else 1
def plaqHolSUNZ4 (N : ℕ) (U : LinkZ4 → CompactSU N) (p : PlaqZ4) : CompactSU N :=
  U (p.1.1.1, p.2) * U (p.1.1.2, stepZ4 p.2 p.1.1.1) * (U (p.1.1.1, stepZ4 p.2 p.1.1.2))⁻¹ * (U (p.1.1.2, p.2))⁻¹

/-- Box-independent ambient `ℤ⁴` `SU(N)` polymer activity for every rank `N`. -/
def polymerActivitySUNZ4 (N : ℕ) (β : ℝ) (S : Finset PlaqZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N,
    (∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p)) ∂(Measure.pi fun _ => suNHaarMeasure N)

private def piCongrMeasEquivSUN (N : ℕ) {α β : Type*} (φ : α ≃ β) : (α → CompactSU N) ≃ᵐ (β → CompactSU N) :=
  { toFun := fun u b => u (φ.symm b), invFun := fun v a => v (φ a),
    left_inv := fun _ => funext fun _ => by simp, right_inv := fun _ => funext fun _ => by simp,
    measurable_toFun := measurable_pi_lambda _ fun b => measurable_pi_apply (φ.symm b),
    measurable_invFun := measurable_pi_lambda _ fun a => measurable_pi_apply (φ a) }

private lemma measurePreserving_piCongrSUN (N : ℕ) {α β : Type*} [Fintype α] [Fintype β] (φ : α ≃ β) :
    MeasurePreserving (piCongrMeasEquivSUN N φ).symm (Measure.pi fun _ : β => suNHaarMeasure N) (Measure.pi fun _ : α => suNHaarMeasure N) := by
  refine ⟨(piCongrMeasEquivSUN N φ).symm.measurable, ?_⟩; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (piCongrMeasEquivSUN N φ).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (piCongrMeasEquivSUN N φ).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun b => s (φ.symm b)) := by
    ext v; simp only [Set.mem_preimage, Set.mem_univ_pi, piCongrMeasEquivSUN]
    exact ⟨fun h b => by simpa using h (φ.symm b), fun h a => by simpa using h (φ a)⟩
  rw [hpre, Measure.pi_pi]
  exact (Fintype.prod_equiv φ (fun a => suNHaarMeasure N (s a)) (fun b => suNHaarMeasure N (s (φ.symm b))) fun _ => by simp).symm

private lemma polymerActivitySUNZ4_shift (N : ℕ) (β : ℝ) (w : SiteZ4) (S : Finset PlaqZ4) :
    polymerActivitySUNZ4 N β (S.map (shiftPlaqZ4 w)) = polymerActivitySUNZ4 N β S := by
  classical
  have hEdgeMap : plaqSetEdgesZ4 (S.map (shiftPlaqZ4 w)) = (plaqSetEdgesZ4 S).map (shiftLinkZ4 w) := by
    ext e; simp only [plaqSetEdgesZ4, Finset.mem_biUnion, Finset.mem_map]; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hep⟩; rw [shiftPlaqZ4_edges, Finset.mem_map] at hep
      rcases hep with ⟨e₀, he₀, rfl⟩; exact ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
    · rintro ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
      exact ⟨shiftPlaqZ4 w p, ⟨p, hp, rfl⟩, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
  let φ : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } ≃ { e : LinkZ4 // e ∈ plaqSetEdgesZ4 (S.map (shiftPlaqZ4 w)) } :=
    { toFun := fun x => ⟨shiftLinkZ4 w x.1, by rw [hEdgeMap]; exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨(y.1.1, fun ρ => y.1.2 ρ - w ρ), by
        have hy : y.1 ∈ (plaqSetEdgesZ4 S).map (shiftLinkZ4 w) := hEdgeMap ▸ y.2
        rcases Finset.mem_map.mp hy with ⟨e₀, he₀, hEq⟩
        rwa [show (y.1.1, fun ρ => y.1.2 ρ - w ρ) = e₀ from Prod.ext (congrArg Prod.fst hEq).symm
          (funext fun ρ => by dsimp only; have := congrFun (congrArg Prod.snd hEq) ρ; simp only [shiftLinkZ4_apply, shiftSiteZ4] at this; omega)]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Prod.ext rfl (funext fun _ => by simp [shiftLinkZ4_apply, shiftSiteZ4]))
      right_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Prod.ext rfl (funext fun _ => by simp [shiftLinkZ4_apply, shiftSiteZ4])) }
  unfold polymerActivitySUNZ4
  rw [← (measurePreserving_piCongrSUN N φ).integral_comp' (g := fun u => ∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only; rw [Finset.prod_map]; refine Finset.prod_congr rfl fun p hp => congrArg (SUND4Coupled.plaqPerturb N β) ?_
  have hExt : ∀ e ∈ plaqEdgesZ4 p, extendByOneSUN N v (shiftLinkZ4 w e) = extendByOneSUN N ((piCongrMeasEquivSUN N φ).symm v) e := fun e he => by
    have heS : e ∈ plaqSetEdgesZ4 S := Finset.mem_biUnion.mpr ⟨p, hp, he⟩
    have heW : shiftLinkZ4 w e ∈ plaqSetEdgesZ4 (S.map (shiftPlaqZ4 w)) := by rw [hEdgeMap]; exact Finset.mem_map.mpr ⟨e, heS, rfl⟩
    rw [extendByOneSUN, dif_pos heW, extendByOneSUN, dif_pos heS]; rfl
  have hStep : ∀ (u : SiteZ4) (α : Fin 4), stepZ4 (shiftSiteZ4 w u) α = shiftSiteZ4 w (stepZ4 u α) := fun u α =>
    funext fun ρ => by by_cases h : ρ = α <;> simp [stepZ4, shiftSiteZ4, h]; ring
  have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
      (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
  simp only [plaqHolSUNZ4, shiftPlaqZ4_apply, hStep]
  rw [← shiftLinkZ4_apply w (p.1.1.1, p.2), ← shiftLinkZ4_apply w (p.1.1.2, stepZ4 p.2 p.1.1.1),
    ← shiftLinkZ4_apply w (p.1.1.1, stepZ4 p.2 p.1.1.2), ← shiftLinkZ4_apply w (p.1.1.2, p.2),
    hExt _ hm.1, hExt _ hm.2.1, hExt _ hm.2.2.1, hExt _ hm.2.2.2]

private lemma abs_polymerActivitySUNZ4_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (S : Finset PlaqZ4) :
    |polymerActivitySUNZ4 N β S| ≤ (Real.exp (2 * β) - 1) ^ S.card := by
  have hCont : Continuous (fun u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N =>
      ∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p)) :=
    continuous_finsetProd S fun p hp => (SUND4Coupled.continuous_plaqPerturb N β).comp (by
      have hc : ∀ e ∈ plaqEdgesZ4 p, Continuous (fun u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N => extendByOneSUN N u e) := fun e he => by
        have hmem : e ∈ plaqSetEdgesZ4 S := Finset.mem_biUnion.mpr ⟨p, hp, he⟩
        rw [show (fun u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N => extendByOneSUN N u e) = fun u => u ⟨e, hmem⟩ from funext fun _ => dif_pos hmem]
        exact continuous_apply _
      have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
          (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
      exact (((hc _ hm.1).mul (hc _ hm.2.1)).mul (hc _ hm.2.2.1).inv).mul (hc _ hm.2.2.2).inv)
  have hint : Integrable (fun u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU N =>
      ∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p)) (Measure.pi fun _ => suNHaarMeasure N) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc |polymerActivitySUNZ4 N β S| = ‖∫ u, (∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p)) ∂(Measure.pi fun _ => suNHaarMeasure N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖∏ p ∈ S, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N u) p)‖ ∂(Measure.pi fun _ => suNHaarMeasure N) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ S.card ∂(Measure.pi fun _ => suNHaarMeasure N) := integral_mono hint.norm (integrable_const _) fun u => by
        rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => SUND4Coupled.abs_plaqPerturb_le N hβ _
    _ = (Real.exp (2 * β) - 1) ^ S.card := by simp

private lemma polymerActivity4D_eq_polymerActivitySUNZ4 (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) (S : Finset (Z2D4.Plaq4D L)) :
    SUND4Coupled.polymerActivity4D N β S = polymerActivitySUNZ4 N β (S.map embedPlaq4D) := by
  classical
  set E := plaqSetEdgesZ4 (S.map embedPlaq4D)
  have hE : ∀ e ∈ E, ∃ e4 : Link4D L, embedLink4D e4 = e := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨_, hp, hep⟩; rcases Finset.mem_map.mp hp with ⟨p, _, rfl⟩
    rw [embedPlaq4D_edges, Finset.mem_map] at hep; rcases hep with ⟨e4, _, rfl⟩; exact ⟨e4, rfl⟩
  let pred : Link4D L → Prop := fun l => embedLink4D l ∈ E
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU N) pred
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => suNHaarMeasure N) pred
  let φ : { l : Link4D L // pred l } ≃ { e : LinkZ4 // e ∈ E } :=
    { toFun := fun l => ⟨embedLink4D l.1, l.2⟩
      invFun := fun x => ⟨Classical.choose (hE x.1 x.2), by change embedLink4D (Classical.choose (hE x.1 x.2)) ∈ E; rw [Classical.choose_spec (hE x.1 x.2)]; exact x.2⟩
      left_inv := fun ⟨l, hl⟩ => Subtype.ext (embedLink4D.injective (Classical.choose_spec (hE (embedLink4D l) hl)))
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (hE x hx)) }
  let f₁ : ({ l : Link4D L // pred l } → CompactSU N) → ℝ := fun u =>
    ∏ p ∈ S.map embedPlaq4D, SUND4Coupled.plaqPerturb N β (plaqHolSUNZ4 N (extendByOneSUN N (piCongrMeasEquivSUN N φ u)) p)
  have hf_eq : ∀ U : SUND4Coupled.Config4D N L,
      (∏ p ∈ S, SUND4Coupled.plaqPerturb N β (SUND4Coupled.plaqHol4D N U p)) = f₁ (eSplit U).1 := fun U => by
    dsimp only [f₁]; rw [Finset.prod_map]; refine Finset.prod_congr rfl fun p hp => congrArg (SUND4Coupled.plaqPerturb N β) ?_
    have hLink : ∀ l : Link4D L, l ∈ plaq4DEdges p →
        extendByOneSUN N (piCongrMeasEquivSUN N φ (eSplit U).1) (embedLink4D l) = U l := fun l hl => by
      have hmem : embedLink4D l ∈ E := Finset.mem_biUnion.mpr ⟨embedPlaq4D p, Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        by rw [embedPlaq4D_edges]; exact Finset.mem_map.mpr ⟨l, hl, rfl⟩⟩
      rw [extendByOneSUN, dif_pos hmem]; change (eSplit U).1 (φ.symm ⟨embedLink4D l, hmem⟩) = U l
      rw [show φ.symm ⟨embedLink4D l, hmem⟩ = ⟨l, hmem⟩ from φ.symm_apply_apply ⟨l, hmem⟩]; rfl
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have hStep : ∀ (α : Fin 4) (h : (v α).1 < L α), embedSite4D (stepSite v α h) = stepZ4 (embedSite4D v) α := fun α h =>
      funext fun ρ => by by_cases hρ : ρ = α; (subst hρ; simp [embedSite4D, stepSite, stepZ4]); simp [embedSite4D, stepSite, stepZ4, hρ]
    have hm : SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∈ plaq4DEdges ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∧
        SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∈ plaq4DEdges ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∧
        SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∈ plaq4DEdges ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∧
        SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ ∈ plaq4DEdges ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := by
      rw [SU2D4Coupled.plaq4DEdges_eq_four]; simp
    have h1 := (hLink _ hm.1).symm; have h2 := (hLink _ hm.2.1).symm; have h3 := (hLink _ hm.2.2.1).symm; have h4 := (hLink _ hm.2.2.2).symm
    simp only [SUND4Coupled.plaqHol4D, plaqHolSUNZ4, embedPlaq4D_fst, embedPlaq4D_snd,
      SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2, SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4]
    simp only [SU2D4Coupled.plaqEdge1, SU2D4Coupled.plaqEdge2, SU2D4Coupled.plaqEdge3, SU2D4Coupled.plaqEdge4, embedLink4D_eq, hStep] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  unfold SUND4Coupled.polymerActivity4D polymerActivitySUNZ4
  have h1 : ∫ U, (∏ p ∈ S, SUND4Coupled.plaqPerturb N β (SUND4Coupled.plaqHol4D N U p)) ∂(SUND4Coupled.μConfig4D N L) =
      ∫ z, f₁ z.1 * (fun _ => (1 : ℝ)) z.2 ∂((Measure.pi fun _ : { i : Link4D L // pred i } => suNHaarMeasure N).prod
        (Measure.pi fun _ : { i : Link4D L // ¬ pred i } => suNHaarMeasure N)) := by
    rw [← hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : ℝ)) z.2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [mul_one, hf_eq U])
  rw [h1, integral_prod_mul f₁ (fun _ => (1 : ℝ)), integral_const]; simp only [probReal_univ, one_smul, mul_one]
  rw [← (measurePreserving_piCongrSUN N φ).integral_comp' (g := f₁)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp [f₁, piCongrMeasEquivSUN])

private lemma polymerActivitySUNZ4_eq_zero_of_dangling (N : ℕ) (β : ℝ) (S : Finset PlaqZ4)
    {p₀ : PlaqZ4} (hp₀ : p₀ ∈ S) {e₀ : LinkZ4} (he₀ : e₀ ∈ plaqEdgesZ4 p₀)
    (hUniq : ∀ q ∈ S, e₀ ∈ plaqEdgesZ4 q → q = p₀) : polymerActivitySUNZ4 N β S = 0 := by
  classical
  let lo : SiteZ4 := fun ρ => S.inf' ⟨p₀, hp₀⟩ (fun p => p.2 ρ)
  let hi : SiteZ4 := fun ρ => S.sup' ⟨p₀, hp₀⟩ (fun p => p.2 ρ + 1)
  let w : SiteZ4 := fun ρ => -lo ρ; let L : Fin 4 → ℕ := fun ρ => (hi ρ - lo ρ).toNat
  have hSub : S.map (shiftPlaqZ4 w) ⊆ boxPlaqs L := fun q hq => by
    rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [mem_boxPlaqs_iff]; have hlo : ∀ ρ, lo ρ ≤ p.2 ρ := fun ρ => Finset.inf'_le (fun r : PlaqZ4 => r.2 ρ) hp
    have hhi : ∀ ρ, p.2 ρ + 1 ≤ hi ρ := fun ρ => Finset.le_sup' (fun r : PlaqZ4 => r.2 ρ + 1) hp
    refine ⟨fun ρ => by simp only [shiftPlaqZ4_apply, shiftSiteZ4, w]; have := hlo ρ; omega,
      fun ρ => by simp only [shiftPlaqZ4_apply, shiftSiteZ4, w, L]; have := hlo ρ; have := hhi ρ; omega,
      by simp only [shiftPlaqZ4_apply, shiftSiteZ4, w, L]; have := hlo p.1.1.1; have := hhi p.1.1.1; omega,
      by simp only [shiftPlaqZ4_apply, shiftSiteZ4, w, L]; have := hlo p.1.1.2; have := hhi p.1.1.2; omega⟩
  let S4 : Finset (Z2D4.Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ S.map (shiftPlaqZ4 w))
  have hS4Map : S4.map embedPlaq4D = S.map (shiftPlaqZ4 w) := by
    ext q; simp only [S4, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (hSub (Finset.mem_map.mpr hq)) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  rcases Finset.mem_map.mp (hS4Map.symm ▸ Finset.mem_map.mpr ⟨p₀, hp₀, rfl⟩) with ⟨p4, hp4, hp4Eq⟩
  have he4Mem : shiftLinkZ4 w e₀ ∈ (plaq4DEdges p4).map embedLink4D := by
    rw [← embedPlaq4D_edges, hp4Eq, shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
  rcases Finset.mem_map.mp he4Mem with ⟨e4, he4, he4Eq⟩
  rw [← polymerActivitySUNZ4_shift N β w S, ← hS4Map, ← polymerActivity4D_eq_polymerActivitySUNZ4 N β S4]
  exact SUND4Coupled.integral_prod_plaqPerturb_eq_zero_of_dangling N β S4 hp4 he4 fun q hq heq => by
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hq).2 with ⟨qZ, hqZ, hqEq⟩
    have heqZ : e₀ ∈ plaqEdgesZ4 qZ := by
      have h1 : shiftLinkZ4 w e₀ ∈ plaqEdgesZ4 (shiftPlaqZ4 w qZ) := by
        rw [hqEq, ← he4Eq, embedPlaq4D_edges]; exact Finset.mem_map.mpr ⟨e4, heq, rfl⟩
      rw [shiftPlaqZ4_edges, Finset.mem_map] at h1; rcases h1 with ⟨l, hl, hEq⟩
      exact (shiftLinkZ4 w).injective hEq ▸ hl
    exact embedPlaq4D.injective (by rw [← hqEq, hUniq qZ hqZ heqZ, hp4Eq])

/-- **Exact 3-Cube Minimal Nonvanishing Cluster Size for All-`N` `SU(N)`:** Any nonempty `S ⊆ PlaqZ4`
with `polymerActivitySUNZ4 N β S ≠ 0` has no dangling links and therefore has `6 ≤ S.card`. -/
theorem card_ge_six_of_polymerActivitySUNZ4_ne_zero {N : ℕ} {β : ℝ} {S : Finset PlaqZ4}
    (hNe : S.Nonempty) (hne0 : polymerActivitySUNZ4 N β S ≠ 0) : 6 ≤ S.card :=
  card_ge_six_of_no_dangling hNe fun p hp e he => by
    by_contra hNone; push Not at hNone
    exact hne0 (polymerActivitySUNZ4_eq_zero_of_dangling N β S hp he fun q hq heq => by_contra fun hne => hNone q hq hne heq)

/-! ### 3. Coupled 4D All-`N` Pure `SU(N)` Yang–Mills Infinite-Volume Free-Energy Density -/

/-- Coupled 4D all-`N` pure `SU(N)` Yang–Mills polymer system as a `PlaqPolymerSystem4D`. -/
def suNSystem4D (N : ℕ) (β : ℝ) : PlaqPolymerSystem4D where
  P := PlaqClusterZ4
  decEq := inferInstance
  plaqs := PlaqClusterZ4.plaqs
  plaqs_inj := fun _ _ h => PlaqClusterZ4.ext h
  nonempty := PlaqClusterZ4.nonempty
  connected := PlaqClusterZ4.connected
  shift := shiftClusterZ4
  plaqs_shift _ _ := rfl
  polymersIn := clustersIn
  mem_polymersIn_iff := mem_clustersIn_iff
  zR γ := polymerActivitySUNZ4 N β γ.plaqs
  zR_shift w γ := polymerActivitySUNZ4_shift N β w γ.plaqs

/-- Infinite-volume per-site and per-plaquette free-energy density of coupled 4D pure `SU(N)` YM. -/
def suNFreeEnergyDensity (N : ℕ) (β : ℝ) : ℝ := 6 * Real.log (linkPartition N β) + (suNSystem4D N β).freeEnergyDensity
def suNFreeEnergyPerPlaq (N : ℕ) (β : ℝ) : ℝ := suNFreeEnergyDensity N β / 6

/-- `N`-independent strong-coupling window `0 ≤ β`, `2^28 * (exp (2 * β) - 1) < 1` for the free energy. -/
def InFreeEnergyWindowSUN (β : ℝ) : Prop := 0 ≤ β ∧ (2 : ℝ) ^ 28 * (Real.exp (2 * β) - 1) < 1

theorem inFreeEnergyWindowSUN_of_areaLawWindow {β : ℝ} (hW : SUND4Coupled.InStrongCouplingWindow β) :
    InFreeEnergyWindowSUN β := by
  have he : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have h1 : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 45 * Real.exp 5 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 5)]
  exact ⟨hW.1.le, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 he.le) hW.2⟩

private lemma suN_kp_and_origin (N : ℕ) {β : ℝ} (hW : InFreeEnergyWindowSUN β) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond (suNSystem4D N β).incompat (suNSystem4D N β).zC (suNSystem4D N β).a (suNSystem4D N β).b ((suNSystem4D N β).polymersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq (suNSystem4D N β).anchor ((suNSystem4D N β).polymersIn U) 0,
      |(suNSystem4D N β).zR γ| * Real.exp ((suNSystem4D N β).a γ + (suNSystem4D N β).b γ) ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6) :=
  let he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  (suNSystem4D N β).kpDecay_and_origin_sum_of_cube_bound he0 hW.2
    (fun γ hne => card_ge_six_of_polymerActivitySUNZ4_ne_zero γ.nonempty hne)
    (fun γ => abs_polymerActivitySUNZ4_le N hW.1 γ.plaqs)

private lemma partitionFn4D_eq_linkPartition_mul_polymerZR (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) :
    SUND4Coupled.partitionFn4D N L β = (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
      polymerZR (suNSystem4D N β).incompat (suNSystem4D N β).zR ((suNSystem4D N β).boxPolymers 0 L) := by
  classical
  have hSh : ∀ {p q : Z2D4.Plaq4D L}, plaqSharesEdge4D p q ↔ sharesLinkZ4 (embedPlaq4D p) (embedPlaq4D q) := fun {p q} => by
    unfold plaqSharesEdge4D sharesLinkZ4; simp only [embedPlaq4D_edges, Finset.mem_map]
    exact ⟨fun ⟨e, hp, hq⟩ => ⟨embedLink4D e, ⟨e, hp, rfl⟩, ⟨e, hq, rfl⟩⟩, fun ⟨_, ⟨e₁, hp, rfl⟩, ⟨e₂, hq, hEq⟩⟩ => ⟨e₁, hp, embedLink4D.injective hEq ▸ hq⟩⟩
  have hMapConn : ∀ {S : Finset (Z2D4.Plaq4D L)}, (∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (adjIn4D S) p q) → IsLinkConnectedZ4 (S.map embedPlaq4D) := fun {S} hConn p hp q hq => by
    rw [Finset.mem_map] at hp hq; rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
    have hL : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p₀ b → Relation.ReflTransGen (adjInZ4 (S.map embedPlaq4D)) (embedPlaq4D p₀) (embedPlaq4D b) := by
      intro b hP; induction hP with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail ⟨Finset.mem_map.mpr ⟨x, hxy.1, rfl⟩, Finset.mem_map.mpr ⟨y, hxy.2.1, rfl⟩, hSh.mp hxy.2.2⟩
    exact hL (hConn p₀ hp₀ q₀ hq₀)
  let toClust : { S : Finset (Z2D4.Plaq4D L) // S ∈ SU2D4Coupled.PolymerBox4D L } ↪ (suNSystem4D N β).P :=
    ⟨fun x => (⟨x.1.map embedPlaq4D, (SU2D4Coupled.mem_PolymerBox4D.mp x.2).1.map, hMapConn (SU2D4Coupled.mem_PolymerBox4D.mp x.2).2⟩ : PlaqClusterZ4),
     fun x y h => Subtype.ext (Finset.map_injective embedPlaq4D (congrArg PlaqClusterZ4.plaqs h))⟩
  have hImg : (Finset.univ : Finset { S : Finset (Z2D4.Plaq4D L) // S ∈ SU2D4Coupled.PolymerBox4D L }).map toClust = (suNSystem4D N β).boxPolymers 0 L := by
    apply Finset.ext; intro γ; rw [Finset.mem_map, PlaqPolymerSystem4D.boxPolymers, (suNSystem4D N β).mem_polymersIn_iff]
    have hBox0 : shiftedBoxPlaqs 0 L = boxPlaqs L := by
      ext p; simp only [shiftedBoxPlaqs, Finset.mem_map, shiftPlaqZ4_apply]
      have hId : ∀ q : PlaqZ4, (q.1, shiftSiteZ4 0 q.2) = q := fun q => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4])
      simp [hId]
    rw [hBox0]; constructor
    · rintro ⟨⟨S, _⟩, _, rfl⟩; exact Finset.map_subset_map.mpr (Finset.subset_univ S)
    · intro hSub; let S4 : Finset (Z2D4.Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ (suNSystem4D N β).plaqs γ)
      have hMap : S4.map embedPlaq4D = (suNSystem4D N β).plaqs γ := by
        ext q; simp only [S4, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (hSub hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
      have hMem : S4 ∈ SU2D4Coupled.PolymerBox4D L := SU2D4Coupled.mem_PolymerBox4D.mpr ⟨by
        obtain ⟨q, hq⟩ := (suNSystem4D N β).nonempty γ; rcases Finset.mem_map.mp (hMap.symm ▸ hq) with ⟨p, hp, _⟩; exact ⟨p, hp⟩,
        fun p hp q hq => by
          have hL : ∀ {bZ}, Relation.ReflTransGen (adjInZ4 ((suNSystem4D N β).plaqs γ)) (embedPlaq4D p) bZ → ∀ {b : Z2D4.Plaq4D L}, embedPlaq4D b = bZ → Relation.ReflTransGen (adjIn4D S4) p b := by
            intro bZ hP; induction hP with
            | refl => intro b hb; rw [embedPlaq4D.injective hb]
            | @tail aZ cZ _ hac ih =>
              intro c hc; rcases Finset.mem_map.mp (hMap.symm ▸ hac.1) with ⟨a, ha, rfl⟩
              exact (ih rfl).tail ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm ▸ hac.2.1⟩, hSh.mpr (hc.symm ▸ hac.2.2)⟩
          exact hL ((suNSystem4D N β).connected γ _ (hMap ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩) _ (hMap ▸ Finset.mem_map.mpr ⟨q, hq, rfl⟩)) rfl⟩
      exact ⟨⟨S4, hMem⟩, Finset.mem_univ _, (suNSystem4D N β).plaqs_inj hMap⟩
  have hZeq : polymerZR (@SU2D4Coupled.incompat4D L) (SUND4Coupled.polymerActivity4D N β) (SU2D4Coupled.PolymerBox4D L) =
      polymerZR (suNSystem4D N β).incompat (suNSystem4D N β).zR ((suNSystem4D N β).boxPolymers 0 L) := by
    let valEmb : { S : Finset (Z2D4.Plaq4D L) // S ∈ SU2D4Coupled.PolymerBox4D L } ↪ Finset (Z2D4.Plaq4D L) := ⟨Subtype.val, Subtype.val_injective⟩
    have hU : (Finset.univ : Finset { S // S ∈ SU2D4Coupled.PolymerBox4D L }).map valEmb = SU2D4Coupled.PolymerBox4D L := by ext S; simp [valEmb]
    let incSub : { S : Finset (Z2D4.Plaq4D L) // S ∈ SU2D4Coupled.PolymerBox4D L } → { S : Finset (Z2D4.Plaq4D L) // S ∈ SU2D4Coupled.PolymerBox4D L } → Prop :=
      fun x y => @SU2D4Coupled.incompat4D L x.1 y.1
    let decIncSub : DecidableRel incSub := fun x y => by unfold incSub; infer_instance
    calc polymerZR (@SU2D4Coupled.incompat4D L) (SUND4Coupled.polymerActivity4D N β) (SU2D4Coupled.PolymerBox4D L)
        = polymerZR (@SU2D4Coupled.incompat4D L) (SUND4Coupled.polymerActivity4D N β) (Finset.univ.map valEmb) := by rw [hU]
      _ = @polymerZR _ _ incSub decIncSub (fun x => SUND4Coupled.polymerActivity4D N β x.1) Finset.univ :=
          @polymerZR_map_eq _ _ incSub decIncSub _ _ _ _ valEmb (fun x => SUND4Coupled.polymerActivity4D N β x.1) (SUND4Coupled.polymerActivity4D N β) _ (fun _ _ => Iff.rfl) (fun _ => rfl)
      _ = polymerZR (suNSystem4D N β).incompat (suNSystem4D N β).zR (Finset.univ.map toClust) :=
          (@polymerZR_map_eq _ _ incSub decIncSub _ _ _ _ toClust (fun x => SUND4Coupled.polymerActivity4D N β x.1) (suNSystem4D N β).zR _
            (fun x y => by
              change (∃ p ∈ x.1.map embedPlaq4D, ∃ q ∈ y.1.map embedPlaq4D, sharesLinkZ4 p q) ↔ x.1 = y.1 ∨ ∃ p ∈ x.1, ∃ q ∈ y.1, plaqSharesEdge4D p q
              simp only [Finset.mem_map]; constructor
              · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hs⟩; exact Or.inr ⟨p, hp, q, hq, hSh.mpr hs⟩
              · rintro (hEq | ⟨p, hp, q, hq, hs⟩)
                · obtain ⟨p, hp⟩ := (SU2D4Coupled.mem_PolymerBox4D.mp x.2).1; exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨p, hEq ▸ hp, rfl⟩, sharesLinkZ4_refl _⟩
                · exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hSh.mp hs⟩)
            (fun x => (polymerActivity4D_eq_polymerActivitySUNZ4 N β x.1).symm)).symm
      _ = polymerZR (suNSystem4D N β).incompat (suNSystem4D N β).zR ((suNSystem4D N β).boxPolymers 0 L) := by rw [hImg]
  apply Complex.ofReal_injective
  rw [SUND4Coupled.partitionFn4D_eq_polymerZ, Complex.ofReal_mul, Complex.ofReal_pow, ← hZeq, polymerZR_ofReal]; rfl

/-- **Coupled 4D All-`N` Pure `SU(N)` Yang–Mills Infinite-Volume Free-Energy Density Theorem:**
For EVERY rank `N` (in particular every `N ≥ 2`, including `SU(2)` and pure `SU(3)` Yang–Mills),
every `β ≥ 0` with `2^28 * (exp (2 * β) - 1) < 1`, and ANY sequence of 4D boxes `LSeq` with all 4
side lengths tending to `∞`, both per-site and per-plaquette free-energy densities converge. -/
theorem tendsto_suN_4d_freeEnergyDensity (N : ℕ) {β : ℝ} (hW : InFreeEnergyWindowSUN β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D N (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (suNFreeEnergyDensity N β)) ∧
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D N (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (suNFreeEnergyPerPlaq N β)) := by
  have he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  have hKO := suN_kp_and_origin N hW
  exact (suNSystem4D N β).tendsto_factorized_freeEnergy (linkPartition_pos N β)
    (fun L => partitionFn4D_eq_linkPartition_mul_polymerZR N L β) (mul_nonneg cubeAsympConst_nonneg (pow_nonneg he0 6)) hKO.1 hKO.2 LSeq hGrow

/-- Exact 3-cube strong-coupling asymptotics for coupled 4D pure `SU(N)` Yang–Mills. -/
theorem suNFreeEnergyDensity_asymptotics (N : ℕ) {β : ℝ} (hW : InFreeEnergyWindowSUN β) :
    |suNFreeEnergyDensity N β - 6 * Real.log (linkPartition N β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6 ∧
    |suNFreeEnergyDensity N β - 6 * Real.log (linkPartition N β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 2 := by
  have he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith [hW.1] : (0 : ℝ) ≤ 2 * β)]
  have he1 : Real.exp (2 * β) - 1 ≤ 1 := by linarith [hW.2]
  have hKO := suN_kp_and_origin N hW
  have h6 : |suNFreeEnergyDensity N β - 6 * Real.log (linkPartition N β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6 := by
    rw [show suNFreeEnergyDensity N β - 6 * Real.log (linkPartition N β) = (suNSystem4D N β).freeEnergyDensity by unfold suNFreeEnergyDensity; ring]
    exact ((suNSystem4D N β).tendsto_centeredIncrement (mul_nonneg cubeAsympConst_nonneg (pow_nonneg he0 6)) hKO.1 hKO.2).2.1
  refine ⟨h6, h6.trans (mul_le_mul_of_nonneg_left ?_ cubeAsympConst_nonneg)⟩
  calc (Real.exp (2 * β) - 1) ^ 6 = (Real.exp (2 * β) - 1) ^ 2 * (Real.exp (2 * β) - 1) ^ 4 := by ring
    _ ≤ (Real.exp (2 * β) - 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0 he1) (sq_nonneg _)
    _ = (Real.exp (2 * β) - 1) ^ 2 := mul_one _

/-- Nonnegativity `0 ≤ suNFreeEnergyDensity N β` for all `N ≥ 2` via Jensen's inequality. -/
theorem suNFreeEnergyDensity_nonneg {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hW : InFreeEnergyWindowSUN β) :
    0 ≤ suNFreeEnergyDensity N β := by
  have hTr0 : ∫ g, suNReTr N g ∂(suNHaarMeasure N) = 0 := by
    have hC : ∫ g, g.1.trace ∂(suNHaarMeasure N) = 0 := by
      have h1 := integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun g : CompactSU N => g.1.trace) (suNCenterGen N hN)
      simp_rw [trace_suNCenterGen_mul hN] at h1; rw [integral_const_mul] at h1
      exact (mul_eq_zero.mp (show (suNCenterPhase N - 1) * ∫ g, g.1.trace ∂(suNHaarMeasure N) = 0 by linear_combination h1)).resolve_left (sub_ne_zero.mpr (suNCenterPhase_ne_one hN))
    have hRe := congrArg Complex.re hC
    rw [show (∫ g, g.1.trace ∂(suNHaarMeasure N)).re = ∫ g, suNReTr N g ∂(suNHaarMeasure N) from
      (Complex.reCLM.integral_comp_comm ((continuous_suN_trace N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm] at hRe
    simpa using hRe
  have hPartGe : ∀ L : Fin 4 → ℕ, 1 ≤ SUND4Coupled.partitionFn4D N L β := fun L => by
    have hPlaq0 : ∀ p : Z2D4.Plaq4D L, ∫ U, suNReTr N (SUND4Coupled.plaqHol4D N U p) ∂(SUND4Coupled.μConfig4D N L) = 0 := fun p => by
      let e₀ := SU2D4Coupled.plaqEdge1 p
      have hFcont : Continuous (fun U : SUND4Coupled.Config4D N L => suNReTr N (SUND4Coupled.plaqHol4D N U p)) :=
        (suNReTr_continuous N).comp (SUND4Coupled.continuous_plaqHol4D N p)
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hFcont.continuousOn
      have hint : Integrable (fun z => suNReTr N (SUND4Coupled.plaqHol4D N ((SUND4Coupled.splitLinkEquiv N e₀).symm z) p))
          ((suNHaarMeasure N).prod (Measure.pi fun _ : { l : Link4D L // l ≠ e₀ } => suNHaarMeasure N)) :=
        Integrable.of_bound (hFcont.measurable.comp (SUND4Coupled.splitLinkEquiv N e₀).symm.measurable).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
      rw [← (SUND4Coupled.measurePreserving_splitLinkEquiv_symm N e₀).integral_comp' (g := fun U => suNReTr N (SUND4Coupled.plaqHol4D N U p)),
        integral_prod_symm _ hint]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      let U₀ := (SUND4Coupled.splitLinkEquiv N e₀).symm (1, v)
      have hUpd : ∀ u, (SUND4Coupled.splitLinkEquiv N e₀).symm (u, v) = Function.update U₀ e₀ u := fun u => funext fun l => by by_cases h : l = e₀ <;> simp [SUND4Coupled.splitLinkEquiv, U₀, h]
      have h12 := SU2D4Coupled.plaqEdge1_ne_edge2 p; have h13 := SU2D4Coupled.plaqEdge1_ne_edge3 p; have h14 := SU2D4Coupled.plaqEdge1_ne_edge4 p
      have hEq : ∀ u, suNReTr N (SUND4Coupled.plaqHol4D N ((SUND4Coupled.splitLinkEquiv N e₀).symm (u, v)) p) =
          suNReTr N (u * (U₀ (SU2D4Coupled.plaqEdge2 p) * (U₀ (SU2D4Coupled.plaqEdge3 p))⁻¹ * (U₀ (SU2D4Coupled.plaqEdge4 p))⁻¹)) := fun u => by
        rw [hUpd u, SUND4Coupled.plaqHol4D, Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm, Function.update_of_ne h14.symm]
        congr 1; group
      dsimp only; simp_rw [hEq]; rw [integral_mul_right_eq_self (μ := suNHaarMeasure N) (suNReTr N), hTr0]; rfl
    have hLow : ∀ U : SUND4Coupled.Config4D N L, 1 + ∑ p : Z2D4.Plaq4D L, (β / (N : ℝ)) * suNReTr N (SUND4Coupled.plaqHol4D N U p) ≤ SUND4Coupled.boltzmann4D N β U := fun U => by
      rw [SUND4Coupled.boltzmann4D]; simp_rw [linkWeight]; rw [← Real.exp_sum]; linarith [Real.add_one_le_exp (∑ p : Z2D4.Plaq4D L, (β / (N : ℝ)) * suNReTr N (SUND4Coupled.plaqHol4D N U p))]
    have hIntSum : ∫ U, (1 + ∑ p : Z2D4.Plaq4D L, (β / (N : ℝ)) * suNReTr N (SUND4Coupled.plaqHol4D N U p)) ∂(SUND4Coupled.μConfig4D N L) = 1 := by
      have hIntP : ∀ p ∈ (Finset.univ : Finset (Z2D4.Plaq4D L)), Integrable (fun U : SUND4Coupled.Config4D N L => (β / (N : ℝ)) * suNReTr N (SUND4Coupled.plaqHol4D N U p)) (SUND4Coupled.μConfig4D N L) :=
        fun p _ => SUND4Coupled.integrable_of_continuous_config4D (continuous_const.mul ((suNReTr_continuous N).comp (SUND4Coupled.continuous_plaqHol4D N p)))
      rw [integral_add (integrable_const (1 : ℝ)) (integrable_finsetSum _ hIntP), integral_const, probReal_univ, one_smul, integral_finsetSum _ hIntP]
      simp [integral_const_mul, hPlaq0]
    rw [← hIntSum, SUND4Coupled.partitionFn4D]
    exact integral_mono (SUND4Coupled.integrable_of_continuous_config4D (continuous_const.add (continuous_finsetSum _ fun p _ => continuous_const.mul ((suNReTr_continuous N).comp (SUND4Coupled.continuous_plaqHol4D N p)))))
      (SUND4Coupled.integrable_of_continuous_config4D (SUND4Coupled.continuous_boltzmann4D N β)) hLow
  have hLim := (tendsto_suN_4d_freeEnergyDensity N hW (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1)).1
  exact ge_of_tendsto hLim (Filter.Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (hPartGe _)) (by positivity))

theorem suNFreeEnergyDensity_zero (N : ℕ) : (∀ L : Fin 4 → ℕ, SUND4Coupled.partitionFn4D N L 0 = 1) ∧ suNFreeEnergyDensity N 0 = 0 := by
  have hZ0 : ∀ L : Fin 4 → ℕ, SUND4Coupled.partitionFn4D N L 0 = 1 := fun L => by
    simp [SUND4Coupled.partitionFn4D, SUND4Coupled.boltzmann4D, linkWeight_zero]
  have hLim := (tendsto_suN_4d_freeEnergyDensity N ⟨le_rfl, by norm_num⟩ (fun n => isoBox (n + 1)) (fun _ => tendsto_add_atTop_nat 1)).1
  have h0 : Tendsto (fun n : ℕ => Real.log (SUND4Coupled.partitionFn4D N (isoBox (n + 1)) 0) / (∏ ρ : Fin 4, ((isoBox (n + 1) ρ : ℕ) : ℝ))) atTop (nhds 0) := by
    simp_rw [hZ0, Real.log_one, zero_div]; exact tendsto_const_nhds
  exact ⟨hZ0, tendsto_nhds_unique hLim h0⟩

/-! ### 4. Non-Vacuity Witness, `SU(2)` / Pure `SU(3)` Yang–Mills Benchmarks & Master Theorem -/

/-- Explicit positive strong-coupling witness `β₀ = 1 / 2^31` lying simultaneously in both the
coupled 4D `ℤ₂` and `N`-independent coupled 4D `SU(N)` free-energy windows. -/
theorem freeEnergy_windows_nonempty :
    let β₀ : ℝ := (1 : ℝ) / 2 ^ 31
    0 < β₀ ∧ (2 : ℝ) ^ 28 * Real.tanh β₀ < 1 ∧ InFreeEnergyWindowSUN β₀ := by
  intro β₀; have hβ0 : 0 < β₀ := by positivity
  have ht : (2 : ℝ) ^ 28 * Real.tanh β₀ < 1 := by have := tanh_le_two_mul_of_nonneg hβ0.le; simp only [β₀] at this ⊢; nlinarith
  have hexp : (2 : ℝ) ^ 28 * (Real.exp (2 * β₀) - 1) < 1 := by
    have h1 : 1 - 2 * β₀ ≤ Real.exp (-(2 * β₀)) := by linarith [Real.add_one_le_exp (-(2 * β₀))]
    have h2 : Real.exp (2 * β₀) * Real.exp (-(2 * β₀)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp (2 * β₀) - 1 ≤ 4 * β₀ := by simp only [β₀] at h1 h2 ⊢; nlinarith [Real.exp_pos (2 * ((1 : ℝ) / 2 ^ 31))]
    simp only [β₀] at h3 ⊢; linarith
  exact ⟨hβ0, ht, hβ0.le, hexp⟩

/-- Concrete 4D `SU(2)` Yang–Mills infinite-volume free-energy density benchmark. -/
theorem su2_ym_freeEnergyDensity_benchmark {β : ℝ} (hW : InFreeEnergyWindowSUN β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D 2 (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (suNFreeEnergyDensity 2 β)) ∧
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D 2 (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (suNFreeEnergyPerPlaq 2 β)) ∧
    |suNFreeEnergyDensity 2 β - 6 * Real.log (linkPartition 2 β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6 ∧
    0 ≤ suNFreeEnergyDensity 2 β :=
  ⟨(tendsto_suN_4d_freeEnergyDensity 2 hW LSeq hGrow).1, (tendsto_suN_4d_freeEnergyDensity 2 hW LSeq hGrow).2,
    (suNFreeEnergyDensity_asymptotics 2 hW).1, suNFreeEnergyDensity_nonneg (by decide) hW⟩

/-- Concrete 4D pure `SU(3)` Yang–Mills (the QCD gauge group) infinite-volume free-energy density benchmark. -/
theorem su3_ym_freeEnergyDensity_benchmark {β : ℝ} (hW : InFreeEnergyWindowSUN β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D 3 (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (suNFreeEnergyDensity 3 β)) ∧
    Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D 3 (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (suNFreeEnergyPerPlaq 3 β)) ∧
    |suNFreeEnergyDensity 3 β - 6 * Real.log (linkPartition 3 β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6 ∧
    0 ≤ suNFreeEnergyDensity 3 β :=
  ⟨(tendsto_suN_4d_freeEnergyDensity 3 hW LSeq hGrow).1, (tendsto_suN_4d_freeEnergyDensity 3 hW LSeq hGrow).2,
    (suNFreeEnergyDensity_asymptotics 3 hW).1, suNFreeEnergyDensity_nonneg (by decide) hW⟩

/-- **Master Coupled 4D Free-Energy Density Theorem:** Packages infinite-volume per-site and
per-plaquette free-energy density existence, exact 3-cube strong-coupling asymptotics,
positivity/nonnegativity, `β = 0` sanity checks, and explicit non-vacuous strong-coupling witness
for both coupled 4D `ℤ₂` and coupled 4D all-`N` (`N ≥ 2`) pure `SU(N)` Yang–Mills lattice gauge theories. -/
theorem lattice_d4_free_energy_density_master :
    (∃ β₀ : ℝ, 0 < β₀ ∧ (2 : ℝ) ^ 28 * Real.tanh β₀ < 1 ∧ InFreeEnergyWindowSUN β₀) ∧
    (∀ β : ℝ, 0 < β → (2 : ℝ) ^ 28 * Real.tanh β < 1 →
      0 < z2FreeEnergyDensity β ∧ |z2FreeEnergyDensity β - 6 * Real.log (Real.cosh β)| ≤ cubeAsympConst * (Real.tanh β) ^ 6 ∧
      ∀ (LSeq : ℕ → (Fin 4 → ℕ)), (∀ ρ, Tendsto (fun k => LSeq k ρ) atTop atTop) →
        Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (z2FreeEnergyDensity β)) ∧
        Tendsto (fun k => Real.log (Z4D (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (z2FreeEnergyPerPlaq β))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, InFreeEnergyWindowSUN β →
      0 ≤ suNFreeEnergyDensity N β ∧
      |suNFreeEnergyDensity N β - 6 * Real.log (linkPartition N β)| ≤ cubeAsympConst * (Real.exp (2 * β) - 1) ^ 6 ∧
      ∀ (LSeq : ℕ → (Fin 4 → ℕ)), (∀ ρ, Tendsto (fun k => LSeq k ρ) atTop atTop) →
        Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D N (LSeq k) β) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (suNFreeEnergyDensity N β)) ∧
        Tendsto (fun k => Real.log (SUND4Coupled.partitionFn4D N (LSeq k) β) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds (suNFreeEnergyPerPlaq N β))) ∧
    (z2FreeEnergyDensity 0 = 0 ∧ ∀ N : ℕ, suNFreeEnergyDensity N 0 = 0) :=
  ⟨⟨(1 : ℝ) / 2 ^ 31, freeEnergy_windows_nonempty⟩,
   fun _ hβ hH => ⟨(z2FreeEnergyDensity_asymptotics_and_pos hβ.le hH).2.2 hβ, (z2FreeEnergyDensity_asymptotics_and_pos hβ.le hH).1,
     fun LSeq hG => tendsto_z2_4d_freeEnergyDensity hβ.le hH LSeq hG⟩,
   fun N hN _ hW => ⟨suNFreeEnergyDensity_nonneg hN hW, (suNFreeEnergyDensity_asymptotics N hW).1,
     fun LSeq hG => tendsto_suN_4d_freeEnergyDensity N hW LSeq hG⟩,
   ⟨z2FreeEnergyDensity_zero.2, fun N => (suNFreeEnergyDensity_zero N).2⟩⟩

end
end EverythingIsALie.LatticeGauge.LatticeFreeEnergy
