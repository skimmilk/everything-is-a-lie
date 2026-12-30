/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.PlaqLatticeBCDiff
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.LinkDistanceGeometry
import SymmetryPhysics.LatticeGauge.SU2.D4BulkLimit

/-!
# Finite 4D Box `PlaqLattice`, Fixed Boundary Conditions, Margin Bounds & Abstract DLR Uniqueness

Instantiates the unified `PlaqLattice` cluster engine on finite 4D boxes `Λ_L` with arbitrary
prescribed boundary gauge configurations `U_∂` on `∂Λ_L`, and provides the abstract DLR equation
uniqueness lemma shared by all three 4D lattice gauge theories (`ℤ₂`, `U(1)` Villain, `SU(N)`):

1. `boxPlaqLattice L`: `PlaqLattice` structure on `(Link4D L, Plaq4D' L, plaq4DEdges, plaqDist4D)`
   with `glExpect (boxPlaqLattice L) μ₀ η f = ppExpect μ₀ η f` definitionally.
2. `pinLinks` & `integral_pinLinks_eq_interior_integral`: fixes links in `E_∂ ⊆ boxBoundaryLinks L`
   to ANY prescribed configuration `U_∂`, proving that integrating `F (pinLinks E_∂ U_∂ U)` against
   `μGLCfg` equals the exact conditional integral over interior links `e ∉ E_∂` with `e ∈ E_∂`
   clamped to `U_∂ e`.
3. `glExpect_pinLinks_box_diff_le` & `glExpectC_pinLinks_box_diff_le`: uniform exponential decay
   of `|⟨f⟩_{Λ_L, U_∂} - ⟨f⟩_{Λ_L, free}|` in the margin `d` from `supp f` to `∂Λ_L`, UNIFORMLY
   over ALL `E_∂ ⊆ boxBoundaryLinks L` and ALL boundary configurations `U_∂`.
4. `dlr_integral_eq_of_uniform_bc_limit` & `dlr_integralC_eq_of_uniform_bc_limit`: abstract DLR
   step showing that any probability measure satisfying the finite-box DLR equations agrees with
   the free-BC infinite-volume limit on every bounded measurable local observable.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SU2D4Coupled (plaq4DEdges_eq_four card_plaq4DEdges plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4)

noncomputable section

/-! ### 1. Finite 4D Box `PlaqLattice` Instance -/

/-- The finite 4D cubical box `Λ_L` as an abstract `PlaqLattice`. -/
def boxPlaqLattice (L : Fin 4 → ℕ) : PlaqLattice where
  Link := Link4D L
  Plaq := Plaq4D' L
  edges := plaq4DEdges
  edges_nonempty p := ⟨plaqEdge1 p, by rw [plaq4DEdges_eq_four]; simp⟩
  card_edges_le p := (card_plaq4DEdges p).le
  card_incident_le e := by
    have hSub : (Finset.univ.filter fun p : Plaq4D' L => e ∈ plaq4DEdges p) ⊆ incidentPlaqs4D e :=
      fun p hp => mem_incidentPlaqs4D_of_mem_edges (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hSub).trans (card_incidentPlaqs4D_le_six e)
  dist := plaqDist4D
  dist_self := plaqDist4D_self
  dist_symm := plaqDist4D_symm
  dist_triangle := plaqDist4D_triangle
  dist_le_one_of_share h := plaqDist4D_le_one_of_sharesEdge h

lemma glExpect_boxPlaqLattice_eq_ppExpect {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : Fin 4 → ℕ}
    (η : Plaq4D' L → LinkCfg G L → ℝ) (f : LinkCfg G L → ℝ) :
    glExpect (boxPlaqLattice L) μ₀ η f = ppExpect μ₀ η f := rfl

/-! ### 2. Pinning Boundary Links & Exact Conditional-Integral Identity -/

/-- Links of `Λ_L` with at least one endpoint on the geometric boundary `∂Λ_L`. -/
def boxBoundaryLinks (L : Fin 4 → ℕ) : Finset (Link4D L) :=
  Finset.univ.filter fun e : Link4D L =>
    ∃ ρ : Fin 4, (e.2.1 ρ).val = 0 ∨ (e.2.1 ρ).val = L ρ ∨ (ρ = e.1 ∧ (e.2.1 ρ).val + 1 = L ρ)

/-- Plaquettes of `Λ_L` touching at least one boundary link in `boxBoundaryLinks L`. -/
def boxBoundaryPlaqs (L : Fin 4 → ℕ) : Finset (Plaq4D' L) :=
  Finset.univ.filter fun p : Plaq4D' L => ¬ Disjoint (plaq4DEdges p) (boxBoundaryLinks L)

lemma mem_boxBoundaryPlaqs_iff {L : Fin 4 → ℕ} {p : Plaq4D' L} :
    p ∈ boxBoundaryPlaqs L ↔ ¬ Disjoint (plaq4DEdges p) (boxBoundaryLinks L) := by
  simp [boxBoundaryPlaqs]

/-- Pin link variables in `E` to prescribed values `U_bdry`, leaving `e ∉ E` free. -/
def pinLinks {ℒ : PlaqLattice} {G : Type*} (E : Finset ℒ.Link) (U_bdry U : GLCfg ℒ G) : GLCfg ℒ G :=
  fun e => if e ∈ E then U_bdry e else U e

/-- Plaquette perturbation obtained by pinning links in `E` to `U_bdry`. -/
def pinPerturb {ℒ : PlaqLattice} {G : Type*} (E : Finset ℒ.Link) (U_bdry : GLCfg ℒ G)
    (η : ℒ.Plaq → GLCfg ℒ G → ℝ) : ℒ.Plaq → GLCfg ℒ G → ℝ :=
  fun p U => η p (pinLinks E U_bdry U)

lemma continuous_pinLinks {ℒ : PlaqLattice} {G : Type*} [TopologicalSpace G]
    (E : Finset ℒ.Link) (U_bdry : GLCfg ℒ G) : Continuous (pinLinks E U_bdry) :=
  continuous_pi fun e => by
    unfold pinLinks; split_ifs
    · exact continuous_const
    · exact continuous_apply e

lemma continuous_pinPerturb {ℒ : PlaqLattice} {G : Type*} [TopologicalSpace G]
    (E : Finset ℒ.Link) (U_bdry : GLCfg ℒ G) {η : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hCont : ∀ p, Continuous (η p)) (p : ℒ.Plaq) : Continuous (pinPerturb E U_bdry η p) :=
  (hCont p).comp (continuous_pinLinks E U_bdry)

lemma pinPerturb_dep {ℒ : PlaqLattice} {G : Type*} (E : Finset ℒ.Link) (U_bdry : GLCfg ℒ G)
    {η : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hDep : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η p U = η p V)
    (p : ℒ.Plaq) (U V : GLCfg ℒ G) (h : ∀ e ∈ ℒ.edges p, U e = V e) :
    pinPerturb E U_bdry η p U = pinPerturb E U_bdry η p V :=
  hDep p _ _ fun e he => by unfold pinLinks; split_ifs; (rfl); exact h e he

lemma pinPerturb_eq_of_disjoint {ℒ : PlaqLattice} {G : Type*} {E : Finset ℒ.Link} (U_bdry : GLCfg ℒ G)
    {η : ℒ.Plaq → GLCfg ℒ G → ℝ}
    (hDep : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η p U = η p V)
    {p : ℒ.Plaq} (hDisj : Disjoint (ℒ.edges p) E) (U : GLCfg ℒ G) :
    pinPerturb E U_bdry η p U = η p U :=
  hDep p _ _ fun e he => by
    unfold pinLinks; rw [if_neg (Finset.disjoint_left.mp hDisj he)]

/-- **Exact Conditional-Integral Identity:** Integrating `F (pinLinks E U_bdry U)` against the full
product measure `μGLCfg ℒ μ₀` is mathematically identical to integrating over the interior links
`e ∉ E` with boundary links `e ∈ E` clamped to `U_bdry e`. -/
theorem integral_pinLinks_eq_interior_integral {ℒ : PlaqLattice} {G : Type*}
    [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (E : Finset ℒ.Link) (U_bdry : GLCfg ℒ G) {F : GLCfg ℒ G → ℝ} (_hF : Continuous F) :
    ∫ U, F (pinLinks E U_bdry U) ∂(μGLCfg ℒ μ₀) =
      ∫ V : {e : ℒ.Link // e ∉ E} → G,
        F (fun e => if h : e ∈ E then U_bdry e else V ⟨e, h⟩) ∂(Measure.pi fun _ => μ₀) := by
  let p : ℒ.Link → Prop := fun e => decide (e ∈ E) = true
  have hp : ∀ e, p e ↔ e ∈ E := fun e => decide_eq_true_iff
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℒ.Link => G) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ℒ.Link => μ₀) p
  let gInt : ({e : ℒ.Link // ¬ p e} → G) → ℝ := fun V =>
    F (fun e => if h : p e then U_bdry e else V ⟨e, h⟩)
  have hEq : (fun U => F (pinLinks E U_bdry U)) = fun U => gInt (eqv U).2 := funext fun U => by
    dsimp only [gInt, eqv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    congr 1; funext e; unfold pinLinks
    by_cases he : e ∈ E
    · rw [if_pos he, dif_pos ((hp e).mpr he)]
    · rw [if_neg he, dif_neg (fun h => he ((hp e).mp h))]; rfl
  have hIntProd : ∫ z : ({e : ℒ.Link // p e} → G) × ({e : ℒ.Link // ¬ p e} → G), gInt z.2
      ∂((Measure.pi fun _ : {e // p e} => μ₀).prod (Measure.pi fun _ : {e // ¬ p e} => μ₀)) =
      ∫ V : {e : ℒ.Link // ¬ p e} → G, gInt V ∂(Measure.pi fun _ => μ₀) := by
    have hM := MeasureTheory.integral_prod_mul (μ := Measure.pi fun _ : {e // p e} => μ₀)
      (ν := Measure.pi fun _ : {e // ¬ p e} => μ₀) (f := fun _ => (1 : ℝ)) (g := gInt)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hM
    exact hM
  have hLhs : ∫ U, F (pinLinks E U_bdry U) ∂(μGLCfg ℒ μ₀) =
      ∫ V : {e : ℒ.Link // ¬ p e} → G, gInt V ∂(Measure.pi fun _ => μ₀) := by
    unfold μGLCfg
    rw [hEq, ← hIntProd, ← hmp.integral_comp' (g := fun z => gInt z.2)]
  let subEqv : {e : ℒ.Link // e ∉ E} ≃ {e : ℒ.Link // ¬ p e} :=
    Equiv.subtypeEquivRight fun e => (not_congr (hp e)).symm
  let eqv2 : ({e : ℒ.Link // ¬ p e} → G) ≃ᵐ ({e : ℒ.Link // e ∉ E} → G) :=
    MeasurableEquiv.piCongrLeft (fun _ => G) subEqv.symm
  have hmp2 : MeasurePreserving eqv2 (Measure.pi fun _ => μ₀) (Measure.pi fun _ => μ₀) :=
    measurePreserving_piCongrLeft (fun _ => μ₀) subEqv.symm
  rw [hLhs, ← hmp2.integral_comp' (g := fun V => F (fun e => if h : e ∈ E then U_bdry e else V ⟨e, h⟩))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only [gInt, eqv2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, subEqv]
  congr 1; funext e
  by_cases he : e ∈ E
  · rw [dif_pos ((hp e).mpr he), dif_pos he]
  · rw [dif_neg (fun h => he ((hp e).mp h)), dif_neg he]; rfl

/-! ### 3. Margin-to-Boundary Distance Bounds & Uniform Fixed-BC Comparison on `Λ_L` -/

private lemma plaq_coord_le_edge_coord' {L : Fin 4 → ℕ} {p : Plaq4D' L} {e : Link4D L}
    (he : e ∈ plaq4DEdges p) (ρ : Fin 4) :
    (p.2.2.1 ρ).val ≤ (e.2.1 ρ).val ∧ (e.2.1 ρ).val ≤ (p.2.2.1 ρ).val + 1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  rw [plaq4DEdges_eq_four] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · by_cases h : ρ = μ; (subst h; simp [plaqEdge2, stepSite]); simp [plaqEdge2, stepSite, h]
  · by_cases h : ρ = ν; (subst h; simp [plaqEdge3, stepSite]); simp [plaqEdge3, stepSite, h]
  · exact ⟨le_rfl, Nat.le_succ _⟩

/-- Coordinate bound for every boundary plaquette in `boxBoundaryPlaqs L`: at least one coordinate
has `v ρ = 0` or `L ρ ≤ v ρ + 1`. -/
lemma boxBoundaryPlaq_coord {L : Fin 4 → ℕ} {q : Plaq4D' L} (hq : q ∈ boxBoundaryPlaqs L) :
    ∃ ρ : Fin 4, (q.2.2.1 ρ).val = 0 ∨ L ρ ≤ (q.2.2.1 ρ).val + 1 := by
  rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2 with ⟨e, heq, heBdry⟩
  rcases (Finset.mem_filter.mp heBdry).2 with ⟨ρ, h0 | hL | ⟨hEq, hL1⟩⟩
  · have hLe := plaq_coord_le_edge_coord' heq ρ
    exact ⟨ρ, Or.inl (by omega)⟩
  · have hLe := plaq_coord_le_edge_coord' heq ρ
    exact ⟨ρ, Or.inr (by omega)⟩
  · rcases q with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    rw [plaq4DEdges_eq_four] at heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at heq
    rcases heq with rfl | rfl | rfl | rfl
    · exact ⟨ρ, Or.inr (by dsimp only [plaqEdge1] at hEq hL1 ⊢; omega)⟩
    · refine ⟨ρ, Or.inr ?_⟩
      dsimp only [plaqEdge2] at hEq hL1 ⊢
      subst hEq; rw [stepSite, Function.update_of_ne (ne_of_gt hlt)] at hL1; omega
    · refine ⟨ρ, Or.inr ?_⟩
      dsimp only [plaqEdge3] at hEq hL1 ⊢
      subst hEq; rw [stepSite, Function.update_of_ne (ne_of_lt hlt)] at hL1; omega
    · exact ⟨ρ, Or.inr (by dsimp only [plaqEdge4] at hEq hL1 ⊢; omega)⟩

/-- If every plaquette `p ∈ P` has coordinate margin `≥ d` from every face of `Λ_L`, then
`d ≤ plaqDist4D p q` for every `q ∈ boxBoundaryPlaqs L`. -/
lemma boxPlaqDist_to_bdry_ge {L : Fin 4 → ℕ} {p q : Plaq4D' L} {d : ℕ}
    (hp : ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 1 ≤ L ρ)
    (hq : q ∈ boxBoundaryPlaqs L) : d ≤ plaqDist4D p q := by
  obtain ⟨ρ, h0 | hL⟩ := boxBoundaryPlaq_coord hq
  · have hle : natDist (p.2.2.1 ρ).val (q.2.2.1 ρ).val ≤ plaqDist4D p q :=
      Finset.le_sup (f := fun σ : Fin 4 => natDist (p.2.2.1 σ).val (q.2.2.1 σ).val) (Finset.mem_univ ρ)
    have hpρ := (hp ρ).1; unfold natDist at hle; omega
  · have hle : natDist (p.2.2.1 ρ).val (q.2.2.1 ρ).val ≤ plaqDist4D p q :=
      Finset.le_sup (f := fun σ : Fin 4 => natDist (p.2.2.1 σ).val (q.2.2.1 σ).val) (Finset.mem_univ ρ)
    have hpρ := (hp ρ).2; unfold natDist at hle; omega

/-- **Unified Uniform Fixed-Boundary-Condition Difference Bound on `Λ_L` (Real-Valued):**
For ANY boundary link subset `E_∂ ⊆ boxBoundaryLinks L`, ANY prescribed boundary configuration
`U_∂ : Link4D L → G`, ANY plaquette set `P` at margin `≥ d` from `∂Λ_L`, and ANY bounded continuous
observable `f` (`|f| ≤ M`) depending only on `plaqSetEdges P`, the fixed-BC expectation differs
from the free-BC expectation by at most `M * bcDiffPrefactor P.card * exp (-d)`, UNIFORMLY in `U_∂`. -/
theorem glExpect_pinLinks_box_diff_le {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : Fin 4 → ℕ}
    {η : Plaq4D' L → LinkCfg G L → ℝ}
    (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB : ∀ p U, |η p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L) (U_bdry : LinkCfg G L)
    {P : Finset (Plaq4D' L)} {d : ℕ}
    (hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 1 ≤ L ρ)
    {f : LinkCfg G L → ℝ} (hfCont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ U, |f U| ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ (boxPlaqLattice L).plaqSetEdges P, U e = V e) → f U = f V) :
    |glExpect (boxPlaqLattice L) μ₀ (pinPerturb (ℒ := boxPlaqLattice L) E_bdry U_bdry η) f -
      glExpect (boxPlaqLattice L) μ₀ η f| ≤
      M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := by
  let ℒ := boxPlaqLattice L
  let ηBC : ℒ.Plaq → GLCfg ℒ G → ℝ := pinPerturb (ℒ := ℒ) E_bdry U_bdry η
  have hContBC : ∀ p, Continuous (ηBC p) := fun p => (hCont p).comp (continuous_pinLinks (ℒ := ℒ) E_bdry U_bdry)
  have hDepBC : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → ηBC p U = ηBC p V :=
    pinPerturb_dep (ℒ := ℒ) E_bdry U_bdry hDep
  have hAgree : ∀ p : ℒ.Plaq, p ∉ boxBoundaryPlaqs L → ∀ U : GLCfg ℒ G, ηBC p U = η p U := fun p hp U => by
    have hDisj : Disjoint (plaq4DEdges p) (boxBoundaryLinks L) := by
      by_contra hNot; exact hp (mem_boxBoundaryPlaqs_iff.mpr hNot)
    exact pinPerturb_eq_of_disjoint (ℒ := ℒ) U_bdry hDep (hDisj.mono_right hEsub) U
  change |glExpect ℒ μ₀ ηBC f - glExpect ℒ μ₀ η f| ≤ M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ))
  by_cases hBad : (boxBoundaryPlaqs L).Nonempty
  · by_cases hP : P.Nonempty
    · have hBase := glExpect_diff_le_of_agree_outside_bounded ℒ μ₀ hContBC hCont hDepBC hDep
        hε0 (fun p U => hB p _) hB hSmall hAgree hfCont hM hfM hfDep
      have hdLe : d ≤ ℒ.plaqSetDist P (boxBoundaryPlaqs L) := by
        obtain ⟨p, hpP, q, hqB, hEq⟩ := ℒ.exists_mem_eq_plaqSetDist hP hBad
        rw [← hEq]; exact boxPlaqDist_to_bdry_ge (hMargin p hpP) hqB
      have hExpLe : Real.exp (-(ℒ.plaqSetDist P (boxBoundaryPlaqs L) : ℝ)) ≤
          Real.exp (-(d : ℝ)) := Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hdLe))
      exact hBase.trans (mul_le_mul_of_nonneg_left hExpLe (mul_nonneg hM (bcDiffPrefactor_nonneg _)))
    · have hPE : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      obtain ⟨g₀⟩ : Nonempty G := by
        by_contra h; rw [not_nonempty_iff] at h
        have h1 : μ₀ Set.univ = 1 := measure_univ; rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
      have hεLt1 : ε < 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith
      have hfConst : ∀ U : LinkCfg G L, f U = f (fun _ => g₀) := fun U =>
        hfDep U _ fun e he => by
          rcases Finset.mem_biUnion.mp he with ⟨p, hp, _⟩
          exact (Finset.notMem_empty p (hPE ▸ hp)).elim
      have hE : ∀ η' : ℒ.Plaq → GLCfg ℒ G → ℝ, (∀ p, Continuous (η' p)) → (∀ p U, |η' p U| ≤ ε) →
          glExpect ℒ μ₀ η' f = f (fun _ => g₀) := fun η' hC' hB' => by
        unfold glExpect
        have hInt : (∫ U : GLCfg ℒ G, f U * glWeight ℒ η' U ∂(μGLCfg ℒ μ₀)) =
            ∫ U : GLCfg ℒ G, f (fun _ => g₀) * glWeight ℒ η' U ∂(μGLCfg ℒ μ₀) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg (· * _) (hfConst U))
        rw [hInt, integral_const_mul]
        exact mul_div_cancel_right₀ _ (glZ_pos ℒ μ₀ η' hC' hεLt1 hB').ne'
      rw [hE ηBC hContBC (fun p U => hB p _), hE η hCont hB, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hM (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)
  · have hBadE : boxBoundaryPlaqs L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBad
    have hEq : ηBC = η := funext fun p => funext fun U =>
      hAgree p (by rw [hBadE]; exact Finset.notMem_empty p) U
    rw [hEq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hM (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)

/-- Complex-valued uniform fixed-BC difference bound on `Λ_L`. -/
theorem glExpectC_pinLinks_box_diff_le {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : Fin 4 → ℕ}
    {η : Plaq4D' L → LinkCfg G L → ℝ}
    (hCont : ∀ p, Continuous (η p))
    (hDep : ∀ p U V, (∀ e ∈ plaq4DEdges p, U e = V e) → η p U = η p V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB : ∀ p U, |η p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L) (U_bdry : LinkCfg G L)
    {P : Finset (Plaq4D' L)} {d : ℕ}
    (hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 1 ≤ L ρ)
    {f : LinkCfg G L → ℂ} (hfCont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ U, ‖f U‖ ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ (boxPlaqLattice L).plaqSetEdges P, U e = V e) → f U = f V) :
    ‖glExpectC (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) f -
      glExpectC (boxPlaqLattice L) μ₀ η f‖ ≤
      2 * M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := by
  have hRe := glExpect_pinLinks_box_diff_le μ₀ hCont hDep hε0 hB hSmall hEsub U_bdry hMargin
    (Complex.continuous_re.comp hfCont) hM (fun U => (Complex.abs_re_le_norm (f U)).trans (hfM U))
    (fun U V hUV => congrArg Complex.re (hfDep U V hUV))
  have hIm := glExpect_pinLinks_box_diff_le μ₀ hCont hDep hε0 hB hSmall hEsub U_bdry hMargin
    (Complex.continuous_im.comp hfCont) hM (fun U => (Complex.abs_im_le_norm (f U)).trans (hfM U))
    (fun U V hUV => congrArg Complex.im (hfDep U V hUV))
  have hEq : glExpectC (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) f -
      glExpectC (boxPlaqLattice L) μ₀ η f =
      ((glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).re) -
        glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).re) : ℝ) : ℂ) +
      Complex.I * ((glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).im) -
        glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).im) : ℝ) : ℂ) := by
    unfold glExpectC; push_cast; ring
  rw [hEq]
  calc _ ≤ ‖((glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).re) -
              glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).re) : ℝ) : ℂ)‖ +
            ‖Complex.I * ((glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).im) -
              glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).im) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).re) -
          glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).re)| +
        |glExpect (boxPlaqLattice L) μ₀ (pinPerturb E_bdry U_bdry η) (fun U => (f U).im) -
          glExpect (boxPlaqLattice L) μ₀ η (fun U => (f U).im)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) +
        M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := add_le_add hRe hIm
    _ = _ := by ring

/-! ### 4. Ambient Margin Along Any Box Exhaustion -/

/-- Ambient link-set margin predicate: every link `e ∈ E` lies inside `[lo, lo + L]` at distance
`≥ d` from every boundary face of the box (and strictly interior when `d ≥ 1`). -/
def BoxLinkMargin (lo : SiteZ4) (L : Fin 4 → ℕ) (E : Finset LinkZ4) (d : ℕ) : Prop :=
  ∀ e ∈ E, ∀ ρ : Fin 4, lo ρ + (d : ℤ) + 1 ≤ e.2 ρ ∧ e.2 ρ + (d : ℤ) + 2 ≤ lo ρ + (L ρ : ℤ)

/-- Along any box exhaustion `IsBoxExhaustion lo L`, any finite ambient link set `E` eventually
achieves arbitrary margin `d` from every boundary face. -/
lemma eventually_boxLinkMargin {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (E : Finset LinkZ4) (d : ℕ) :
    ∀ᶠ k in atTop, BoxLinkMargin (lo k) (L k) E d := by
  refine (Filter.eventually_all_finset E).mpr fun e _ => ?_
  have hLo : ∀ ρ : Fin 4, ∀ᶠ k in atTop, lo k ρ ≤ e.2 ρ - (d : ℤ) - 1 :=
    fun ρ => (tendsto_atBot.mp (hExh.1 ρ)) _
  have hHi : ∀ ρ : Fin 4, ∀ᶠ k in atTop, e.2 ρ + (d : ℤ) + 2 ≤ lo k ρ + (L k ρ : ℤ) :=
    fun ρ => (tendsto_atTop.mp (hExh.2 ρ)) _
  filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with k l0 l1 l2 l3 u0 u1 u2 u3 ρ
  have hL' : lo k ρ ≤ e.2 ρ - (d : ℤ) - 1 := by fin_cases ρ <;> assumption
  have hU' : e.2 ρ + (d : ℤ) + 2 ≤ lo k ρ + (L k ρ : ℤ) := by fin_cases ρ <;> assumption
  omega

/-- Pull back an ambient link set `E` with margin `≥ d` into `Link4D L`, showing it is strictly
interior, disjoint from `boxBoundaryLinks L`, and its covering plaquettes have margin `≥ d`. -/
lemma coverPlaqs4D_margin_of_boxLinkMargin {lo : SiteZ4} {L : Fin 4 → ℕ} {E : Finset LinkZ4} {d : ℕ}
    (hM : BoxLinkMargin lo L E d) :
    let B : Finset (Link4D L) := Finset.univ.filter fun e => shiftedEmbedLink4D lo e ∈ E
    (∀ e ∈ B, LinkInterior4D e) ∧
    Disjoint B (boxBoundaryLinks L) ∧
    B.card = E.card ∧
    (∀ e ∈ B, ∀ ρ : Fin 4, d + 1 ≤ (e.2.1 ρ).val ∧ (e.2.1 ρ).val + d + 2 ≤ L ρ) := by
  intro B
  have hCoord : ∀ e ∈ B, ∀ ρ : Fin 4, d + 1 ≤ (e.2.1 ρ).val ∧ (e.2.1 ρ).val + d + 2 ≤ L ρ := fun e he ρ => by
    have hE := hM _ (Finset.mem_filter.mp he).2 ρ
    simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at hE; omega
  refine ⟨fun e he ρ => by have := (hCoord e he ρ).2; omega,
    Finset.disjoint_left.mpr fun e heB heBdry => ?_, ?_, hCoord⟩
  · rcases (Finset.mem_filter.mp heBdry).2 with ⟨ρ, h0 | hL | ⟨_, hL1⟩⟩ <;>
      (have := hCoord e heB ρ; omega)
  · refine Finset.card_nbij (shiftedEmbedLink4D lo) (fun e he => (Finset.mem_filter.mp he).2) ?_ fun x hx => ?_
    · intro e₁ _ e₂ _ hEq
      have h1 : e₁.1 = e₂.1 := congrArg Prod.fst hEq
      have h2 : e₁.2.1 = e₂.2.1 := funext fun ρ => Fin.ext (by
        have hρ := congrFun (congrArg Prod.snd hEq) ρ
        simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at hρ; omega)
      rcases e₁ with ⟨μ₁, ⟨v₁, hv₁⟩⟩; rcases e₂ with ⟨μ₂, ⟨v₂, hv₂⟩⟩
      dsimp only at h1 h2; subst h1; subst h2; rfl
    · have hxB : ∀ ρ : Fin 4, lo ρ ≤ x.2 ρ ∧ x.2 ρ < lo ρ + (L ρ : ℤ) := fun ρ => by
        have := hM x hx ρ; omega
      let v : Site4D L := fun ρ => ⟨(x.2 ρ - lo ρ).toNat, by have := hxB ρ; omega⟩
      let e : Link4D L := ⟨x.1, ⟨v, by have := hxB x.1; dsimp only [v]; omega⟩⟩
      have hEq : shiftedEmbedLink4D lo e = x := by
        rcases x with ⟨μ, w⟩; apply Prod.ext; (rfl)
        funext ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, e, v]
        have hρ := hxB ρ; dsimp only at hρ; omega
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ hx⟩, hEq⟩

/-! ### 5. Abstract DLR Equation Uniqueness Step -/

/-- **Abstract DLR Uniqueness Lemma (Real-Valued):**
If a probability measure `ν` on `Ω` satisfies the finite-box DLR equations
`∫ ω, f ω ∂ν = ∫ ω, K n ω ∂ν` along a sequence `n : ℕ`, and the finite-box kernels `K n ω`
converge uniformly in `ω` to a limit `val` (via a free-BC reference sequence `a n → val` with
`|K n ω - a n| ≤ C * exp (-d n)` and `d n → ∞`), then `∫ ω, f ω ∂ν = val`. -/
theorem dlr_integral_eq_of_uniform_bc_limit {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {K : ℕ → Ω → ℝ} {a : ℕ → ℝ} {d : ℕ → ℕ} {C val : ℝ}
    (hInt : ∀ n, Integrable (K n) ν)
    (hDLR : ∀ n, ∫ ω, f ω ∂ν = ∫ ω, K n ω ∂ν)
    (hBound : ∀ n ω, |K n ω - a n| ≤ C * Real.exp (-(d n : ℝ)))
    (hd : Tendsto d atTop atTop)
    (ha : Tendsto a atTop (𝓝 val)) :
    ∫ ω, f ω ∂ν = val := by
  have hDiff : Tendsto (fun n => |∫ ω, f ω ∂ν - a n|) atTop (𝓝 0) := by
    have hZero : Tendsto (fun n => C * Real.exp (-(d n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(d n : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hd)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hZero
    have hEq : ∫ ω, f ω ∂ν - a n = ∫ ω, (K n ω - a n) ∂ν := by
      rw [hDLR n, integral_sub (hInt n) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hEq, ← Real.norm_eq_abs]
    calc ‖∫ ω, (K n ω - a n) ∂ν‖
        ≤ ∫ ω, ‖K n ω - a n‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C * Real.exp (-(d n : ℝ)) ∂ν :=
          integral_mono ((hInt n).sub (integrable_const _)).norm (integrable_const _) fun ω => by
            rw [Real.norm_eq_abs]; exact hBound n ω
      _ = C * Real.exp (-(d n : ℝ)) := by simp
  have hLim : Tendsto (fun n => a n) atTop (𝓝 (∫ ω, f ω ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hDiff.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
  exact tendsto_nhds_unique hLim ha

/-- Complex-valued abstract DLR uniqueness lemma. -/
theorem dlr_integralC_eq_of_uniform_bc_limit {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → ℂ} {K : ℕ → Ω → ℂ} {a : ℕ → ℂ} {d : ℕ → ℕ} {C : ℝ} {val : ℂ}
    (hInt : ∀ n, Integrable (K n) ν)
    (hDLR : ∀ n, ∫ ω, f ω ∂ν = ∫ ω, K n ω ∂ν)
    (hBound : ∀ n ω, ‖K n ω - a n‖ ≤ C * Real.exp (-(d n : ℝ)))
    (hd : Tendsto d atTop atTop)
    (ha : Tendsto a atTop (𝓝 val)) :
    ∫ ω, f ω ∂ν = val := by
  have hDiff : Tendsto (fun n => ‖∫ ω, f ω ∂ν - a n‖) atTop (𝓝 0) := by
    have hZero : Tendsto (fun n => C * Real.exp (-(d n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(d n : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hd)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hZero
    have hEq : ∫ ω, f ω ∂ν - a n = ∫ ω, (K n ω - a n) ∂ν := by
      rw [hDLR n, integral_sub (hInt n) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hEq]
    calc ‖∫ ω, (K n ω - a n) ∂ν‖
        ≤ ∫ ω, ‖K n ω - a n‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C * Real.exp (-(d n : ℝ)) ∂ν :=
          integral_mono ((hInt n).sub (integrable_const _)).norm (integrable_const _) fun ω => hBound n ω
      _ = C * Real.exp (-(d n : ℝ)) := by simp
  have hLim : Tendsto (fun n => a n) atTop (𝓝 (∫ ω, f ω ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hDiff.congr fun n => norm_sub_rev _ _
  exact tendsto_nhds_unique hLim ha

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
