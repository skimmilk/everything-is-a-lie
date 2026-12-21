/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.HolonomyBase

/-!
# Lévy Subdivision Axioms and Continuum Multi-Loop Observables for 2D `SU(2)` Yang–Mills

Builds on `YangMills2DHolonomyBase` to establish the defining projective consistency axioms and
exact continuum multi-loop observables of the finite-graph Driver–Gross–King–Sengupta–Lévy 2D
`SU(2)` Yang–Mills holonomy family on planar graphs:

1. **Exact Lévy Projective / Subdivision Consistency Axioms:**
   - Edge subdivision invariance (`ym2D_edge_subdivision_invariant`).
   - Face subdivision / chord insertion invariance (`ym2D_face_subdivision_invariant`).
   - Free face-boundary edge pruning (`ym2D_tree_edge_pruning`) and exact open-boundary planar
     normalization `Z = 1` (`ym2DPartition_eq_one_of_planarOpen`).
2. **Exact Continuum Multi-Loop Expectations on `ℝ²`:**
   - Single simple loop (`ym2DIntegral_single_loop`).
   - Two disjoint simple loops with exact white-noise factorization (`integral_two_disjoint_loops`,
     `ym2DIntegral_two_disjoint_loops`).
   - Two nested concentric simple loops via full-group Clebsch–Gordan fusion
     (`integral_two_nested_loops`, `ym2DIntegral_two_nested_loops`), with the explicit fundamental
     benchmark `j₁ = j₂ = 1` giving `exp(-3 A₂ / 4) * (3 exp(-2 A₁) + 1)`.
3. **Area-Additivity Subdivision Invariance** for arbitrary positive-area region decompositions
   preserving total face areas (`area_preserving_diffeo_invariance_single_loop`,
   `area_preserving_diffeo_invariance_nested_loops`), non-vacuity checks, and master summary theorem
   `yang_mills_2d_holonomy_measure_master`.
   (Multi-step Borel measure pushforward consistency on planar graphs and closed surfaces `Σ_g`
   is proved in `YangMills2DProjectiveHolonomyField`.)
-/

namespace EverythingIsALie.YangMills2D.HolonomyMeasure
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory
noncomputable section

/-! ### 1. Exact Lévy Projective and Subdivision Consistency Axioms -/

/-- Lift an oriented word on `Fin E` into `Fin (E + 1)` via `Fin.castSucc`. -/
def liftWord {E : ℕ} (w : List (Fin E × Bool)) : List (Fin (E + 1) × Bool) :=
  w.map fun s => (s.1.castSucc, s.2)

lemma pathHol_liftWord {E : ℕ} (g' : Fin (E + 1) → CompactSU 2) (w : List (Fin E × Bool)) :
    pathHol g' (liftWord w) = pathHol (fun e => g' e.castSucc) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨e, dir⟩
    rw [liftWord, List.map_cons, pathHol, pathHol, ← liftWord, ih]
    cases dir <;> rfl

/-- Subdivide edge `e₀` inside an oriented word into two consecutive edges `e₀.castSucc` and
`Fin.last E`. -/
def subdivideWord {E : ℕ} (e₀ : Fin E) (w : List (Fin E × Bool)) : List (Fin (E + 1) × Bool) :=
  w.flatMap fun s =>
    if s.1 = e₀ then
      if s.2 then [(e₀.castSucc, true), (Fin.last E, true)]
      else [(Fin.last E, false), (e₀.castSucc, false)]
    else [(s.1.castSucc, s.2)]

/-- Coarsen a subdivided link configuration on `Fin (E + 1)` back to `Fin E` by composing the two
half-edge holonomies along `e₀`. -/
def coarsenEdge {E : ℕ} (e₀ : Fin E) (g' : Fin (E + 1) → CompactSU 2) (e : Fin E) : CompactSU 2 :=
  if e = e₀ then g' e₀.castSucc * g' (Fin.last E) else g' e.castSucc

lemma continuous_coarsenEdge {E : ℕ} (e₀ : Fin E) : Continuous (coarsenEdge e₀) :=
  continuous_pi fun e => by
    unfold coarsenEdge; split_ifs
    · exact (continuous_apply e₀.castSucc).mul (continuous_apply (Fin.last E))
    · exact continuous_apply e.castSucc

lemma pathHol_subdivideWord {E : ℕ} (e₀ : Fin E) (g' : Fin (E + 1) → CompactSU 2)
    (w : List (Fin E × Bool)) :
    pathHol g' (subdivideWord e₀ w) = pathHol (coarsenEdge e₀ g') w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨e, dir⟩
    rw [subdivideWord, List.flatMap_cons, pathHol_append, ← subdivideWord, ih, pathHol]
    by_cases he : e = e₀
    · subst he; cases dir <;> simp [pathHol, stepHol, coarsenEdge, mul_inv_rev]
    · cases dir <;> simp [pathHol, stepHol, coarsenEdge, he]

/-- Subdivide edge `e₀` of `Γ` by inserting a bivalent midpoint vertex `Fin.last V` and a second
half-edge `Fin.last E`. -/
def PlanarGraphYM.subdivideEdge {V E F : ℕ} (Γ : PlanarGraphYM V E F) (e₀ : Fin E) :
    PlanarGraphYM (V + 1) (E + 1) F where
  src := Fin.snoc (α := fun _ => Fin (V + 1)) (fun e => (Γ.src e).castSucc) (Fin.last V)
  tgt := Fin.snoc (α := fun _ => Fin (V + 1))
    (fun e => if e = e₀ then Fin.last V else (Γ.tgt e).castSucc) (Γ.tgt e₀).castSucc
  area := Γ.area
  area_pos := Γ.area_pos
  faceWord := fun f => subdivideWord e₀ (Γ.faceWord f)

lemma ym2DDensity_subdivideEdge {V E F : ℕ} (Γ : PlanarGraphYM V E F) (e₀ : Fin E)
    (g' : Fin (E + 1) → CompactSU 2) :
    ym2DDensity (Γ.subdivideEdge e₀) g' = ym2DDensity Γ (coarsenEdge e₀ g') := by
  unfold ym2DDensity PlanarGraphYM.subdivideEdge
  exact Finset.prod_congr rfl fun f _ => by rw [pathHol_subdivideWord]

/-- **Lévy Edge Subdivision Invariance:**
splitting any edge `e₀` into two consecutive edges in series and integrating out the extra link
variable reproduces the exact continuum expectation of every continuous observable depending only
on the coarsened edge holonomies. -/
theorem ym2D_edge_subdivision_invariant {V E F : ℕ} (Γ : PlanarGraphYM V E F) (e₀ : Fin E)
    {Φ : (Fin E → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    ym2DIntegral (Γ.subdivideEdge e₀) (fun g' => Φ (coarsenEdge e₀ g')) = ym2DIntegral Γ Φ := by
  unfold ym2DIntegral
  let Ff : (Fin E → CompactSU 2) → ℝ := fun g => ym2DDensity Γ g * Φ g
  have hF_cont : Continuous Ff := (continuous_ym2DDensity Γ).mul hΦ
  have hrew : (fun g' : Fin (E + 1) → CompactSU 2 =>
      ym2DDensity (Γ.subdivideEdge e₀) g' * Φ (coarsenEdge e₀ g')) =
      fun g' => Ff (coarsenEdge e₀ g') :=
    funext fun g' => by simp only [Ff, ym2DDensity_subdivideEdge]
  rw [hrew, integral_pi_fin_succ_last (H := fun g' => Ff (coarsenEdge e₀ g'))
    (hF_cont.comp (continuous_coarsenEdge e₀))]
  have hsnoc : ∀ (g : Fin E → CompactSU 2) (X : CompactSU 2),
      coarsenEdge e₀ (snocSU2 g X) = fun e => (1 : CompactSU 2) * g e * (if e = e₀ then X else 1) :=
    fun g X => funext fun e => by unfold coarsenEdge; by_cases he : e = e₀ <;> simp [he]
  simp_rw [hsnoc]
  have hswap : Continuous (Function.uncurry fun (g : Fin E → CompactSU 2) (X : CompactSU 2) =>
      Ff (fun e => (1 : CompactSU 2) * g e * (if e = e₀ then X else 1))) :=
    hF_cont.comp (continuous_pi fun e => by
      split_ifs
      · exact (continuous_const.mul ((continuous_apply e).comp continuous_fst)).mul continuous_snd
      · exact (continuous_const.mul ((continuous_apply e).comp continuous_fst)).mul continuous_const)
  rw [integral_integral_swap (hswap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ X : CompactSU 2,
      ∫ g : Fin E → CompactSU 2, Ff (fun e => (1 : CompactSU 2) * g e * (if e = e₀ then X else 1))
          ∂(Measure.pi fun _ => su2HaarMeasure) =
        ∫ g : Fin E → CompactSU 2, Ff g ∂(Measure.pi fun _ => su2HaarMeasure) := fun X =>
    integral_pi_mul_lr (fun _ => 1) (fun e => if e = e₀ then X else 1) Ff
  simp_rw [hinner, integral_const]; simp [Ff]

/-- Subdivide face `f₀` of `Γ` into two adjacent faces of positive areas `A₁` and `A₂` by
inserting an interior chord edge `Fin.last E` from `u` to `v` splitting `w₁ ++ w₂` into
`w₁ · chord⁻¹` and `chord · w₂`. -/
def PlanarGraphYM.subdivideFace {V E F : ℕ} (Γ : PlanarGraphYM V E F) (f₀ : Fin F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    PlanarGraphYM V (E + 1) (F + 1) where
  src := Fin.snoc (α := fun _ => Fin V) Γ.src u
  tgt := Fin.snoc (α := fun _ => Fin V) Γ.tgt v
  area := Fin.snoc (α := fun _ => ℝ) (Function.update Γ.area f₀ A₁) A₂
  area_pos := fun f => Fin.lastCases (by simpa using hA₂) (fun i => by
    simp only [Fin.snoc_castSucc]
    by_cases hi : i = f₀
    · subst hi; simpa using hA₁
    · simpa [Function.update_of_ne hi] using Γ.area_pos i) f
  faceWord := Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
    (Function.update (fun f => liftWord (Γ.faceWord f)) f₀ (liftWord w₁ ++ [(Fin.last E, false)]))
    ((Fin.last E, true) :: liftWord w₂)

/-- Pointwise density marginalization under chord insertion: integrating out the interior chord
variable `X` against `su2HaarMeasure` recovers the exact unnormalized density `ym2DDensity Γ g`. -/
theorem ym2DDensity_face_subdivision_marginal {V E F : ℕ}
    (Γ : PlanarGraphYM V E F) (f₀ : Fin F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hArea : Γ.area f₀ = A₁ + A₂) (hWord : Γ.faceWord f₀ = w₁ ++ w₂)
    (g : Fin E → CompactSU 2) :
    ∫ X : CompactSU 2,
        ym2DDensity (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂) (snocSU2 g X) ∂su2HaarMeasure =
      ym2DDensity Γ g := by
  let rest : ℝ := ∏ f ∈ Finset.univ.erase f₀, heatKernel (Γ.area f) (pathHol g (Γ.faceWord f))
  have hfac : ∀ X : CompactSU 2,
      ym2DDensity (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂) (snocSU2 g X) =
        rest * (heatKernel A₁ (pathHol g w₁ * X⁻¹) * heatKernel A₂ (X * pathHol g w₂)) := fun X => by
    unfold ym2DDensity PlanarGraphYM.subdivideFace
    rw [Fin.prod_univ_castSucc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]
    have hf0 : heatKernel (Fin.snoc (α := fun _ => ℝ) (Function.update Γ.area f₀ A₁) A₂ f₀.castSucc)
        (pathHol (snocSU2 g X) (Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
          (Function.update (fun f => liftWord (Γ.faceWord f)) f₀ (liftWord w₁ ++ [(Fin.last E, false)]))
          ((Fin.last E, true) :: liftWord w₂) f₀.castSucc)) =
        heatKernel A₁ (pathHol g w₁ * X⁻¹) := by
      simp [pathHol_append, pathHol_liftWord, pathHol, stepHol]
    have hflast : heatKernel (Fin.snoc (α := fun _ => ℝ) (Function.update Γ.area f₀ A₁) A₂ (Fin.last F))
        (pathHol (snocSU2 g X) (Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
          (Function.update (fun f => liftWord (Γ.faceWord f)) f₀ (liftWord w₁ ++ [(Fin.last E, false)]))
          ((Fin.last E, true) :: liftWord w₂) (Fin.last F))) =
        heatKernel A₂ (X * pathHol g w₂) := by
      simp [pathHol, pathHol_liftWord, stepHol]
    have hother : ∏ f ∈ Finset.univ.erase f₀,
        heatKernel (Fin.snoc (α := fun _ => ℝ) (Function.update Γ.area f₀ A₁) A₂ f.castSucc)
          (pathHol (snocSU2 g X) (Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
            (Function.update (fun f => liftWord (Γ.faceWord f)) f₀ (liftWord w₁ ++ [(Fin.last E, false)]))
            ((Fin.last E, true) :: liftWord w₂) f.castSucc)) = rest :=
      Finset.prod_congr rfl fun f hf => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hf), pathHol_liftWord]
    rw [hf0, hflast, hother]; ring
  simp_rw [hfac, integral_const_mul, integral_heatKernel_chord hA₁ hA₂ (pathHol g w₁) (pathHol g w₂)]
  unfold ym2DDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀), hArea, hWord, pathHol_append, mul_comm]

/-- **Lévy Face Subdivision / Chord Insertion Invariance:**
splitting a face `f₀` of area `A₁ + A₂` (`A₁, A₂ > 0`) with boundary word `w₁ ++ w₂` into two
adjacent faces of areas `A₁` and `A₂` separated by a new interior chord edge reproduces the exact
marginal expectation of every continuous observable on the original links. -/
theorem ym2D_face_subdivision_invariant {V E F : ℕ}
    (Γ : PlanarGraphYM V E F) (f₀ : Fin F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hArea : Γ.area f₀ = A₁ + A₂) (hWord : Γ.faceWord f₀ = w₁ ++ w₂)
    {Φ : (Fin E → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    ym2DIntegral (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂) (fun g' => Φ (fun e => g' e.castSucc)) =
      ym2DIntegral Γ Φ := by
  unfold ym2DIntegral
  have hcont : Continuous (fun g' : Fin (E + 1) → CompactSU 2 =>
      ym2DDensity (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂) g' * Φ (fun e => g' e.castSucc)) :=
    (continuous_ym2DDensity _).mul (hΦ.comp (continuous_pi fun e => continuous_apply e.castSucc))
  rw [integral_pi_fin_succ_last hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hsnoc_cast : ∀ X : CompactSU 2, (fun e : Fin E => snocSU2 g X e.castSucc) = g :=
    fun X => funext fun e => snocSU2_castSucc g X e
  simp_rw [hsnoc_cast, integral_mul_const,
    ym2DDensity_face_subdivision_marginal Γ f₀ u v w₁ w₂ hA₁ hA₂ hArea hWord g]

/-- Attach a new face `Fin.last F` of area `A > 0` carrying a free boundary edge `Fin.last E`
appearing once (with orientation `dir`) in the new face and nowhere in the existing faces. -/
def PlanarGraphYM.addFreeFace {V E F : ℕ} (Γ : PlanarGraphYM V E F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) (dir : Bool) (A : ℝ) (hA : 0 < A) :
    PlanarGraphYM V (E + 1) (F + 1) where
  src := Fin.snoc (α := fun _ => Fin V) Γ.src u
  tgt := Fin.snoc (α := fun _ => Fin V) Γ.tgt v
  area := Fin.snoc (α := fun _ => ℝ) Γ.area A
  area_pos := fun f => Fin.lastCases (by simpa using hA) (fun i => by simpa using Γ.area_pos i) f
  faceWord := Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
    (fun f => liftWord (Γ.faceWord f)) (liftWord w₁ ++ [(Fin.last E, dir)] ++ liftWord w₂)

/-- Pointwise density marginalization for a free face-boundary edge: integrating out the free edge
`X` yields `∫ X, K_A(U₁ · X^{±1} · U₂) dμ(X) = 1`. -/
theorem ym2DDensity_tree_edge_marginal {V E F : ℕ} (Γ : PlanarGraphYM V E F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) (dir : Bool) {A : ℝ} (hA : 0 < A) (g : Fin E → CompactSU 2) :
    ∫ X : CompactSU 2,
        ym2DDensity (Γ.addFreeFace u v w₁ w₂ dir A hA) (snocSU2 g X) ∂su2HaarMeasure =
      ym2DDensity Γ g := by
  have hfac : ∀ X : CompactSU 2,
      ym2DDensity (Γ.addFreeFace u v w₁ w₂ dir A hA) (snocSU2 g X) =
        ym2DDensity Γ g * heatKernel A ((pathHol g w₂ * pathHol g w₁) * (if dir then X else X⁻¹)) := fun X => by
    conv_lhs => unfold ym2DDensity PlanarGraphYM.addFreeFace
    rw [Fin.prod_univ_castSucc]
    have hold : (∏ f : Fin F, heatKernel (Fin.snoc (α := fun _ => ℝ) Γ.area A f.castSucc)
        (pathHol (snocSU2 g X) (Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
          (fun f => liftWord (Γ.faceWord f))
          (liftWord w₁ ++ [(Fin.last E, dir)] ++ liftWord w₂) f.castSucc))) = ym2DDensity Γ g :=
      Finset.prod_congr rfl fun f _ => by simp [pathHol_liftWord]
    have hnew : heatKernel (Fin.snoc (α := fun _ => ℝ) Γ.area A (Fin.last F))
        (pathHol (snocSU2 g X) (Fin.snoc (α := fun _ => List (Fin (E + 1) × Bool))
          (fun f => liftWord (Γ.faceWord f))
          (liftWord w₁ ++ [(Fin.last E, dir)] ++ liftWord w₂) (Fin.last F))) =
        heatKernel A ((pathHol g w₂ * pathHol g w₁) * (if dir then X else X⁻¹)) := by
      simp only [Fin.snoc_last, pathHol_append, pathHol_liftWord, pathHol, mul_one,
        stepHol, snocSU2_last, snocSU2_castSucc]
      rw [heatKernel_mul_comm A (pathHol g w₁ * (if dir then X else X⁻¹)) (pathHol g w₂), mul_assoc]
    rw [hold, hnew]
  simp_rw [hfac, integral_const_mul]
  cases dir
  · simp [integral_heatKernel_mul_inv hA]
  · simp [integral_heatKernel_mul_left hA]

/-- **Lévy Dangling / Free-Boundary Edge Pruning:**
integrating out a free face-boundary edge appearing in a single face of area `A > 0` removes that
face with unit weight `1`, preserving expectations of all observables on the remaining edges. -/
theorem ym2D_tree_edge_pruning {V E F : ℕ} (Γ : PlanarGraphYM V E F) (u v : Fin V)
    (w₁ w₂ : List (Fin E × Bool)) (dir : Bool) {A : ℝ} (hA : 0 < A)
    {Φ : (Fin E → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    ym2DIntegral (Γ.addFreeFace u v w₁ w₂ dir A hA) (fun g' => Φ (fun e => g' e.castSucc)) =
      ym2DIntegral Γ Φ := by
  unfold ym2DIntegral
  have hcont : Continuous (fun g' : Fin (E + 1) → CompactSU 2 =>
      ym2DDensity (Γ.addFreeFace u v w₁ w₂ dir A hA) g' * Φ (fun e => g' e.castSucc)) :=
    (continuous_ym2DDensity _).mul (hΦ.comp (continuous_pi fun e => continuous_apply e.castSucc))
  rw [integral_pi_fin_succ_last hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hsnoc_cast : ∀ X : CompactSU 2, (fun e : Fin E => snocSU2 g X e.castSucc) = g :=
    fun X => funext fun e => snocSU2_castSucc g X e
  simp_rw [hsnoc_cast, integral_mul_const, ym2DDensity_tree_edge_marginal Γ u v w₁ w₂ dir hA g]

/-- Exact unit normalization `Z = 1` for any face-free graph (`F = 0`). -/
theorem ym2DPartition_zero_faces {V E : ℕ} (Γ : PlanarGraphYM V E 0) :
    ym2DIntegral Γ (fun _ => 1) = 1 := by
  simp [ym2DIntegral, ym2DDensity]

/-- Inductive family of open-boundary planar graphs built from any face-free base graph by finite
sequences of free-face attachments, edge subdivisions, and face subdivisions. -/
inductive IsPlanarOpenGraph : ∀ {V E F : ℕ}, PlanarGraphYM V E F → Prop
  | base {V E : ℕ} (Γ : PlanarGraphYM V E 0) : IsPlanarOpenGraph Γ
  | addFreeFace {V E F : ℕ} {Γ : PlanarGraphYM V E F} (hΓ : IsPlanarOpenGraph Γ)
      (u v : Fin V) (w₁ w₂ : List (Fin E × Bool)) (dir : Bool) {A : ℝ} (hA : 0 < A) :
      IsPlanarOpenGraph (Γ.addFreeFace u v w₁ w₂ dir A hA)
  | subdivideEdge {V E F : ℕ} {Γ : PlanarGraphYM V E F} (hΓ : IsPlanarOpenGraph Γ) (e₀ : Fin E) :
      IsPlanarOpenGraph (Γ.subdivideEdge e₀)
  | subdivideFace {V E F : ℕ} {Γ : PlanarGraphYM V E F} (hΓ : IsPlanarOpenGraph Γ)
      (f₀ : Fin F) (u v : Fin V) (w₁ w₂ : List (Fin E × Bool))
      {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
      (hArea : Γ.area f₀ = A₁ + A₂) (hWord : Γ.faceWord f₀ = w₁ ++ w₂) :
      IsPlanarOpenGraph (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂)

/-- **Exact Open-Boundary Planar Normalization (`Z = 1` on `ℝ²`):**
every planar graph built by free-face attachments, edge subdivisions, and face subdivisions has
exact continuum Yang–Mills partition function `ym2DIntegral Γ (fun _ => 1) = 1`. -/
theorem ym2DPartition_eq_one_of_planarOpen {V E F : ℕ} {Γ : PlanarGraphYM V E F}
    (hΓ : IsPlanarOpenGraph Γ) : ym2DIntegral Γ (fun _ => 1) = 1 := by
  induction hΓ with
  | base Γ => exact ym2DPartition_zero_faces Γ
  | addFreeFace _ u v w₁ w₂ dir hA ih =>
    exact (ym2D_tree_edge_pruning _ u v w₁ w₂ dir hA (Φ := fun _ => 1) continuous_const).trans ih
  | subdivideEdge _ e₀ ih =>
    exact (ym2D_edge_subdivision_invariant _ e₀ (Φ := fun _ => 1) continuous_const).trans ih
  | subdivideFace _ f₀ u v w₁ w₂ hA₁ hA₂ hArea hWord ih =>
    exact (ym2D_face_subdivision_invariant _ f₀ u v w₁ w₂ hA₁ hA₂ hArea hWord
      (Φ := fun _ => 1) continuous_const).trans ih

/-! ### 2. Exact Continuum Multi-Loop Observables on `ℝ²` and Area-Preserving Diffeomorphism Invariance -/

/-- Canonical 1-vertex, 1-edge, 1-face planar graph representing a single simple loop of area `A`. -/
def singleLoopGraph (A : ℝ) (hA : 0 < A) : PlanarGraphYM 1 1 1 where
  src := fun _ => 0
  tgt := fun _ => 0
  area := ![A]
  area_pos := fun f => by fin_cases f; exact hA
  faceWord := ![[(0, true)]]

/-- Canonical 1-vertex, 2-edge, 2-face planar graph representing two disjoint simple loops of areas
`A₁` and `A₂`. -/
def twoDisjointLoopsGraph (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : PlanarGraphYM 1 2 2 where
  src := fun _ => 0
  tgt := fun _ => 0
  area := ![A₁, A₂]
  area_pos := fun f => by fin_cases f; exact hA₁; exact hA₂
  faceWord := ![[(0, true)], [(1, true)]]

/-- Canonical 1-vertex, 2-edge, 2-face planar graph representing two nested concentric simple loops:
edge `0` is the inner loop enclosing area `A₁` (`face 0`), edge `1` is the outer loop, and `face 1`
is the annulus of area `A₂` with boundary `edge 0⁻¹ · edge 1`. -/
def twoNestedLoopsGraph (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : PlanarGraphYM 1 2 2 where
  src := fun _ => 0
  tgt := fun _ => 0
  area := ![A₁, A₂]
  area_pos := fun f => by fin_cases f; exact hA₁; exact hA₂
  faceWord := ![[(0, true)], [(0, false), (1, true)]]

/-- Exact `PlanarGraphYM` evaluation of a single simple Wilson loop of continuum area `A > 0`. -/
theorem ym2DIntegral_single_loop {A : ℝ} (hA : 0 < A) (j : ℕ) :
    ym2DIntegral (singleLoopGraph A hA) (fun g => su2CharOnGroup j (g 0)) =
      ((j : ℝ) + 1) * Real.exp (-A * su2Casimir j) := by
  unfold ym2DIntegral
  rw [integral_pi_fin_one (H := fun g => ym2DDensity (singleLoopGraph A hA) g * su2CharOnGroup j (g 0))
    ((continuous_ym2DDensity _).mul ((continuous_su2CharOnGroup j).comp (continuous_apply 0)))]
  have hrew : ∀ U : CompactSU 2,
      ym2DDensity (singleLoopGraph A hA) ![U] * su2CharOnGroup j (![U] 0) =
        heatKernel A U * su2CharOnGroup j U := fun U => by
    simp [ym2DDensity, singleLoopGraph, pathHol, stepHol]
  simp_rw [hrew, integral_heatKernel_mul_char hA j]

/-- **Exact Continuum White-Noise Independence for Two Disjoint Simple Loops on `ℝ²`:**
`⟨W_{j₁}(γ₁) W_{j₂}(γ₂)⟩_{ℝ²} = (j₁ + 1)(j₂ + 1) exp(-A₁ C₂(j₁/2) - A₂ C₂(j₂/2))`. -/
theorem integral_two_disjoint_loops {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ) :
    ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ U₂ ∂su2HaarMeasure) ∂su2HaarMeasure =
      ((j₁ : ℝ) + 1) * ((j₂ : ℝ) + 1) * Real.exp (-A₁ * su2Casimir j₁ - A₂ * su2Casimir j₂) := by
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
          su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ U₂ ∂su2HaarMeasure =
        (heatKernel A₁ U₁ * su2CharOnGroup j₁ U₁) *
          (((j₂ : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j₂)) := fun U₁ => by
    have hrew : (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ U₂) =
        fun U₂ => (heatKernel A₁ U₁ * su2CharOnGroup j₁ U₁) *
          (heatKernel A₂ U₂ * su2CharOnGroup j₂ U₂) := funext fun U₂ => by ring
    rw [hrew, integral_const_mul, integral_heatKernel_mul_char hA₂ j₂]
  simp_rw [hinner, integral_mul_const, integral_heatKernel_mul_char hA₁ j₁]
  rw [show -A₁ * su2Casimir j₁ - A₂ * su2Casimir j₂ = -A₁ * su2Casimir j₁ + -A₂ * su2Casimir j₂ by ring,
    Real.exp_add]; ring

/-- Graph-level white-noise factorization for two disjoint simple loops on `ℝ²`. -/
theorem ym2DIntegral_two_disjoint_loops {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ) :
    ym2DIntegral (twoDisjointLoopsGraph A₁ A₂ hA₁ hA₂)
        (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
      ym2DIntegral (singleLoopGraph A₁ hA₁) (fun g => su2CharOnGroup j₁ (g 0)) *
        ym2DIntegral (singleLoopGraph A₂ hA₂) (fun g => su2CharOnGroup j₂ (g 0)) := by
  rw [ym2DIntegral_single_loop hA₁ j₁, ym2DIntegral_single_loop hA₂ j₂]
  unfold ym2DIntegral
  rw [integral_pi_fin_two
    (H := fun g => ym2DDensity (twoDisjointLoopsGraph A₁ A₂ hA₁ hA₂) g *
      (su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)))
    ((continuous_ym2DDensity _).mul
      (((continuous_su2CharOnGroup j₁).comp (continuous_apply 0)).mul
        ((continuous_su2CharOnGroup j₂).comp (continuous_apply 1))))]
  have hrew : ∀ U₁ U₂ : CompactSU 2,
      ym2DDensity (twoDisjointLoopsGraph A₁ A₂ hA₁ hA₂) ![U₁, U₂] *
          (su2CharOnGroup j₁ (![U₁, U₂] 0) * su2CharOnGroup j₂ (![U₁, U₂] 1)) =
        heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ U₂ :=
    fun U₁ U₂ => by simp [ym2DDensity, twoDisjointLoopsGraph, Fin.prod_univ_two, pathHol, stepHol]; ring
  simp_rw [hrew, integral_two_disjoint_loops hA₁ hA₂ j₁ j₂]
  rw [show -A₁ * su2Casimir j₁ - A₂ * su2Casimir j₂ = -A₁ * su2Casimir j₁ + -A₂ * su2Casimir j₂ by ring,
    Real.exp_add]; ring

/-- **Exact Continuum Nested Concentric Two-Loop Formula on `ℝ²`:**
for inner area `A₁ > 0`, annular area `A₂ > 0`, inner holonomy `U₁`, and outer holonomy `U₁ * U₂`,
`∫ U₁, ∫ U₂, K_{A₁}(U₁) K_{A₂}(U₂) χ_{j₁}(U₁) χ_{j₂}(U₁ U₂) dμ(U₂) dμ(U₁)`
`= exp(-A₂ C₂(j₂/2)) ∑_{k=0}^{min(j₁, j₂)} (j₁ + j₂ - 2k + 1) exp(-A₁ C₂((j₁ + j₂ - 2k)/2))`. -/
theorem integral_two_nested_loops {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ) :
    ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure =
      Real.exp (-A₂ * su2Casimir j₂) *
        ∑ k ∈ Finset.range (min j₁ j₂ + 1),
          (((j₁ + j₂ - 2 * k : ℕ) : ℝ) + 1) * Real.exp (-A₁ * su2Casimir (j₁ + j₂ - 2 * k)) := by
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
          su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir j₂) *
          (heatKernel A₁ U₁ * (su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ U₁)) := fun U₁ => by
    have hrew : (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂)) =
        fun U₂ => (heatKernel A₁ U₁ * su2CharOnGroup j₁ U₁) *
          (heatKernel A₂ U₂ * su2CharOnGroup j₂ (U₁ * U₂)) := funext fun U₂ => by ring
    rw [hrew, integral_const_mul, integral_heatKernel_mul_char_shift hA₂ j₂ U₁]; ring
  simp_rw [hinner, integral_const_mul]
  congr 1
  simp_rw [su2CharOnGroup_mul_clebschGordan j₁ j₂, Finset.mul_sum]
  rw [integral_finsetSum (f := fun k U₁ => heatKernel A₁ U₁ * su2CharOnGroup (j₁ + j₂ - 2 * k) U₁) _
    fun k _ => ((continuous_heatKernel hA₁).mul (continuous_su2CharOnGroup _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_congr rfl fun k _ => integral_heatKernel_mul_char hA₁ (j₁ + j₂ - 2 * k)

/-- Graph-level evaluation of two nested concentric Wilson loops on `twoNestedLoopsGraph`. -/
theorem ym2DIntegral_two_nested_loops {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ) :
    ym2DIntegral (twoNestedLoopsGraph A₁ A₂ hA₁ hA₂)
        (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
      Real.exp (-A₂ * su2Casimir j₂) *
        ∑ k ∈ Finset.range (min j₁ j₂ + 1),
          (((j₁ + j₂ - 2 * k : ℕ) : ℝ) + 1) * Real.exp (-A₁ * su2Casimir (j₁ + j₂ - 2 * k)) := by
  unfold ym2DIntegral
  rw [integral_pi_fin_two
    (H := fun g => ym2DDensity (twoNestedLoopsGraph A₁ A₂ hA₁ hA₂) g *
      (su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)))
    ((continuous_ym2DDensity _).mul
      (((continuous_su2CharOnGroup j₁).comp (continuous_apply 0)).mul
        ((continuous_su2CharOnGroup j₂).comp (continuous_apply 1))))]
  have hinner : ∀ U₁ : CompactSU 2,
      (∫ W : CompactSU 2, ym2DDensity (twoNestedLoopsGraph A₁ A₂ hA₁ hA₂) ![U₁, W] *
          (su2CharOnGroup j₁ (![U₁, W] 0) * su2CharOnGroup j₂ (![U₁, W] 1)) ∂su2HaarMeasure) =
        ∫ U₂ : CompactSU 2, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
          su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂) ∂su2HaarMeasure := fun U₁ => by
    rw [← integral_mul_left_eq_self (μ := su2HaarMeasure)
      (fun W => ym2DDensity (twoNestedLoopsGraph A₁ A₂ hA₁ hA₂) ![U₁, W] *
        (su2CharOnGroup j₁ (![U₁, W] 0) * su2CharOnGroup j₂ (![U₁, W] 1))) U₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U₂ => ?_)
    simp [ym2DDensity, twoNestedLoopsGraph, Fin.prod_univ_two, pathHol, stepHol]; ring
  simp_rw [hinner]
  exact integral_two_nested_loops hA₁ hA₂ j₁ j₂

/-- Concrete non-vacuity benchmark: two nested fundamental (`j₁ = j₂ = 1`) Wilson loops on `ℝ²`
give `exp(-3 A₂ / 4) * (3 exp(-2 A₁) + 1)`. -/
theorem integral_two_nested_loops_fundamental {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure =
      Real.exp (-3 * A₂ / 4) * (3 * Real.exp (-2 * A₁) + 1) := by
  rw [integral_two_nested_loops hA₁ hA₂ 1 1]
  simp [Finset.sum_range_succ, su2Casimir]; ring_nf

/-- **Continuum Area-Preserving Diffeomorphism Invariance (Single Loop):**
any two positive-area decompositions `(t₀, ts)` and `(s₀, ss)` of a planar disk with the same total
area `t₀ + ts.sum = s₀ + ss.sum` yield identical continuum Wilson-loop expectations. -/
theorem area_preserving_diffeo_invariance_single_loop
    {t₀ s₀ : ℝ} {ts ss : List ℝ} (ht₀ : 0 < t₀) (hs₀ : 0 < s₀)
    (hts : ∀ t ∈ ts, 0 < t) (hss : ∀ s ∈ ss, 0 < s)
    (hArea : t₀ + ts.sum = s₀ + ss.sum) (j : ℕ) :
    ∫ U, su2ConvList (heatKernel t₀) (ts.map heatKernel) U * su2CharOnGroup j U ∂su2HaarMeasure =
      ∫ U, su2ConvList (heatKernel s₀) (ss.map heatKernel) U * su2CharOnGroup j U ∂su2HaarMeasure := by
  simp_rw [su2ConvList_heatKernel ht₀ hts, su2ConvList_heatKernel hs₀ hss, hArea]

/-- **Continuum Area-Preserving Diffeomorphism Invariance (Nested Two-Loop Region):**
any two positive-area decompositions of an inner disk (`a₀ + as.sum = a₀' + as'.sum`) and an outer
annulus (`b₀ + bs.sum = b₀' + bs'.sum`) yield identical nested two-loop expectations. -/
theorem area_preserving_diffeo_invariance_nested_loops
    {a₀ a₀' b₀ b₀' : ℝ} {as as' bs bs' : List ℝ}
    (ha₀ : 0 < a₀) (ha₀' : 0 < a₀') (hb₀ : 0 < b₀) (hb₀' : 0 < b₀')
    (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    (hbs : ∀ b ∈ bs, 0 < b) (hbs' : ∀ b ∈ bs', 0 < b)
    (hA₁ : a₀ + as.sum = a₀' + as'.sum) (hA₂ : b₀ + bs.sum = b₀' + bs'.sum) (j₁ j₂ : ℕ) :
    ∫ U₁, (∫ U₂, su2ConvList (heatKernel a₀) (as.map heatKernel) U₁ *
        su2ConvList (heatKernel b₀) (bs.map heatKernel) U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure =
      ∫ U₁, (∫ U₂, su2ConvList (heatKernel a₀') (as'.map heatKernel) U₁ *
        su2ConvList (heatKernel b₀') (bs'.map heatKernel) U₂ *
        su2CharOnGroup j₁ U₁ * su2CharOnGroup j₂ (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure := by
  simp_rw [su2ConvList_heatKernel ha₀ has, su2ConvList_heatKernel hb₀ hbs,
    su2ConvList_heatKernel ha₀' has', su2ConvList_heatKernel hb₀' hbs', hA₁, hA₂]

/-- Non-vacuity check: `singleLoopGraph` has closed face boundary and unit partition function `Z = 1`. -/
theorem singleLoopGraph_nonvacuity {A : ℝ} (hA : 0 < A) :
    (∀ f : Fin 1, ∃ v₀ : Fin 1, IsClosedPath (singleLoopGraph A hA) v₀ ((singleLoopGraph A hA).faceWord f)) ∧
      ym2DIntegral (singleLoopGraph A hA) (fun _ => 1) = 1 := by
  refine ⟨fun f => by fin_cases f; exact ⟨0, rfl, rfl⟩, ?_⟩
  simpa [su2CharOnGroup_zero, su2Casimir] using ym2DIntegral_single_loop hA 0

/-- Master summary theorem for the continuum 2D `SU(2)` Yang–Mills holonomy measure on embedded
planar graphs: gauge invariance, Lévy edge/face subdivision and free-edge pruning axioms, unit
planar normalization, and exact single-, disjoint-, and nested-loop expectations. -/
theorem yang_mills_2d_holonomy_measure_master :
    (∀ {V E F : ℕ} (Γ : PlanarGraphYM V E F),
      (∀ f : Fin F, ∃ v₀ : Fin V, IsClosedPath Γ v₀ (Γ.faceWord f)) →
      ∀ (h : Fin V → CompactSU 2) (Φ : (Fin E → CompactSU 2) → ℝ),
        ym2DIntegral Γ (fun g => Φ (gaugeAct Γ h g)) = ym2DIntegral Γ Φ) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraphYM V E F) (e₀ : Fin E) (Φ : (Fin E → CompactSU 2) → ℝ), Continuous Φ →
      ym2DIntegral (Γ.subdivideEdge e₀) (fun g' => Φ (coarsenEdge e₀ g')) = ym2DIntegral Γ Φ) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraphYM V E F) (f₀ : Fin F) (u v : Fin V) (w₁ w₂ : List (Fin E × Bool))
      (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂),
      Γ.area f₀ = A₁ + A₂ → Γ.faceWord f₀ = w₁ ++ w₂ →
      ∀ (Φ : (Fin E → CompactSU 2) → ℝ), Continuous Φ →
        ym2DIntegral (Γ.subdivideFace f₀ u v w₁ w₂ A₁ A₂ hA₁ hA₂) (fun g' => Φ (fun e => g' e.castSucc)) =
          ym2DIntegral Γ Φ) ∧
    (∀ {V E F : ℕ} (Γ : PlanarGraphYM V E F) (u v : Fin V) (w₁ w₂ : List (Fin E × Bool)) (dir : Bool)
      (A : ℝ) (hA : 0 < A) (Φ : (Fin E → CompactSU 2) → ℝ), Continuous Φ →
      ym2DIntegral (Γ.addFreeFace u v w₁ w₂ dir A hA) (fun g' => Φ (fun e => g' e.castSucc)) =
        ym2DIntegral Γ Φ) ∧
    (∀ (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ),
      ym2DIntegral (twoDisjointLoopsGraph A₁ A₂ hA₁ hA₂)
          (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
        ym2DIntegral (singleLoopGraph A₁ hA₁) (fun g => su2CharOnGroup j₁ (g 0)) *
          ym2DIntegral (singleLoopGraph A₂ hA₂) (fun g => su2CharOnGroup j₂ (g 0))) ∧
    (∀ (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j₁ j₂ : ℕ),
      ym2DIntegral (twoNestedLoopsGraph A₁ A₂ hA₁ hA₂)
          (fun g => su2CharOnGroup j₁ (g 0) * su2CharOnGroup j₂ (g 1)) =
        Real.exp (-A₂ * su2Casimir j₂) *
          ∑ k ∈ Finset.range (min j₁ j₂ + 1),
            (((j₁ + j₂ - 2 * k : ℕ) : ℝ) + 1) * Real.exp (-A₁ * su2Casimir (j₁ + j₂ - 2 * k))) ∧
    (∀ (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
          su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure =
        Real.exp (-3 * A₂ / 4) * (3 * Real.exp (-2 * A₁) + 1)) :=
  ⟨fun Γ hclosed h Φ => ym2DIntegral_gauge_invariant Γ hclosed h Φ,
   fun Γ e₀ _ hΦ => ym2D_edge_subdivision_invariant Γ e₀ hΦ,
   fun Γ f₀ u v w₁ w₂ _ _ hA₁ hA₂ hArea hWord _ hΦ =>
     ym2D_face_subdivision_invariant Γ f₀ u v w₁ w₂ hA₁ hA₂ hArea hWord hΦ,
   fun Γ u v w₁ w₂ dir _ hA _ hΦ => ym2D_tree_edge_pruning Γ u v w₁ w₂ dir hA hΦ,
   fun _ _ hA₁ hA₂ j₁ j₂ => ym2DIntegral_two_disjoint_loops hA₁ hA₂ j₁ j₂,
   fun _ _ hA₁ hA₂ j₁ j₂ => ym2DIntegral_two_nested_loops hA₁ hA₂ j₁ j₂,
   fun _ _ hA₁ hA₂ => integral_two_nested_loops_fundamental hA₁ hA₂⟩

end
end EverythingIsALie.YangMills2D.HolonomyMeasure
