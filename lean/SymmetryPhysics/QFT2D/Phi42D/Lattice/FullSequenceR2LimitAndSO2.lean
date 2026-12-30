/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticePhi4UniformBound
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletGreenMonotonicity

/-!
# Shape-Independent Full-Sequence Convergence and Symmetry Invariance from Monotone Exhaustion

Establishes subsequence-independent, region-shape-independent full-sequence infinite-volume
convergence and exact Euclidean isometry (`ISO(2) = ℝ² ⋊ SO(2)`) and lattice (`ℤ² ⋊ D₄`)
invariance from monotone region inclusion:

1. **Arbitrary-Region Monotone Exhaustion (`monotone_region_limit_shape_independent`,
   `monotone_finset_limit_shape_independent`):** any bounded-region-monotone, uniformly bounded
   family `S` converges along EVERY cofinal sequence of bounded regions (without requiring nested
   monotonicity of the sequence itself) to the unique shape-independent limit
   `S_∞ = sSup { S U | P U }`.
2. **Automatic `SO(2)` Rotational & Euclidean Isometry Invariance
   (`euclidean_isometry_invariance_of_monotone_regions`,
   `lattice_symmetry_invariance_of_monotone_finsets`):** finite-volume `ISO(2)` covariance of a
   monotone bounded-region family forces exact `SO(2)` rotational and `ℝ²` translation invariance
   of the unique infinite-volume limit `S_∞`, matching the `SO(2)`-invariant disk exhaustion.
3. **Concrete Instantiations (`ferroPhi4_full_limit_and_symmetries`):**
   - **2D Lattice `ℤ²` ferromagnetic `φ⁴`:** instantiates directly on `GKSMonotonicity.volumeMoment`
     with the proved volume-uniform moment bound (`LatticePhi4UniformBound`), obtaining
     full-sequence shape-independent convergence and exact `ℤ²` translation and `D₄` invariance.
   - **Continuum `ℝ²` local Dirichlet Green form `(-Δ_Ω + m²)⁻¹`:** full-sequence
     shape-independent convergence over arbitrary bounded open regions `Ω ⊆ ℝ²` and exact
     `ISO(2)` (`ℝ² ⋊ SO(2)`) invariance.
   - **Finite `n`-spin ferromagnetic `φ⁴` model coupled by the Dirichlet kernel
     `killedDirichletGreen m σ Ω (f i) (f j)` (`dirichletSpinPhi4Moment`):** full-sequence
     shape-independent convergence and exact `ISO(2)` invariance via `gks_monotone_in_J`.
     (Note: this is a finite `n`-spin system coupled by the Dirichlet kernel matrix `C_Ω(f_i, f_j)`,
     NOT continuum Wick-ordered `φ⁴₂` field moments `phi4R2Schwinger`, which remain a periodic-torus
     subsequence limit.)
4. **Concrete Non-Vacuous Witnesses:** squares vs. diamonds vs. disks on `ℤ²` converging to the
   same strictly positive limit, and squares vs. rotated squares vs. open disks on `ℝ²` for the
   Dirichlet Green form and the Dirichlet-kernel-coupled finite spin system.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Arbitrary-Region Monotone Exhaustion Theorems -/

/-- A sequence of regions `Λ : ℕ → Set X` is cofinal about `x₀` if every closed ball `closedBall x₀ R`
(`R > 0`) is eventually contained in `Λ k`. -/
def IsCofinalRegions {X : Type*} [PseudoMetricSpace X] (x₀ : X) (Λ : ℕ → Set X) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ k ≥ N, Metric.closedBall x₀ R ⊆ Λ k

/-- A sequence of finite subsets `Λ : ℕ → Finset L` is cofinal if every finite subset `B : Finset L`
is eventually contained in `Λ k`. -/
def IsCofinalFinsets {L : Type*} (Λ : ℕ → Finset L) : Prop :=
  ∀ B : Finset L, ∃ N : ℕ, ∀ k ≥ N, B ⊆ Λ k

/-- **Arbitrary-Region Monotone Exhaustion Theorem (`monotone_region_limit_shape_independent`):**
for any pseudo-metric space `X`, any class `P` of bounded regions, any `P`-monotone uniformly
bounded family `S : Set X → ℝ`, and ANY cofinal sequence `Λ : ℕ → Set X` of `P`-regions (squares,
rectangles, tilted squares, disks, polygons — not required to be nested), the full sequence
`k ↦ S (Λ k)` converges to the unique shape-independent limit `sSup { y | ∃ U, P U ∧ y = S U }`. -/
theorem monotone_region_limit_shape_independent {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (P : Set X → Prop) (hPbdd : ∀ U, P U → Bornology.IsBounded U)
    (S : Set X → ℝ) (hmono : ∀ U V, P U → P V → U ⊆ V → S U ≤ S V)
    {M : ℝ} (hM : ∀ U, P U → S U ≤ M)
    {Λ : ℕ → Set X} (hΛP : ∀ k, P (Λ k)) (hΛcof : IsCofinalRegions x₀ Λ) :
    Tendsto (fun k => S (Λ k)) atTop (nhds (sSup {y : ℝ | ∃ U, P U ∧ y = S U})) := by
  let E : Set ℝ := {y : ℝ | ∃ U, P U ∧ y = S U}
  have hE_ne : E.Nonempty := ⟨S (Λ 0), Λ 0, hΛP 0, rfl⟩
  have hE_bdd : BddAbove E := ⟨M, fun _ ⟨U, hU, hy⟩ => hy ▸ hM U hU⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨U, hUP, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hE_ne (sub_lt_self (sSup E) hε)
  obtain ⟨r, hr⟩ := (hPbdd U hUP).subset_closedBall x₀
  obtain ⟨N, hN⟩ := hΛcof (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
  refine ⟨N, fun k hk => ?_⟩
  have hUsub : U ⊆ Λ k :=
    hr.trans ((Metric.closedBall_subset_closedBall (le_max_left r 1)).trans (hN k hk))
  have hlow : S U ≤ S (Λ k) := hmono U (Λ k) hUP (hΛP k) hUsub
  have hhigh : S (Λ k) ≤ sSup E := le_csSup hE_bdd ⟨Λ k, hΛP k, rfl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Cofinal Lattice-Finset Monotone Exhaustion Theorem (`monotone_finset_limit_shape_independent`):**
for any discrete lattice `L`, any finite support `A : Finset L`, any family `S : Finset L → ℝ`
monotone on supersets of `A` and uniformly bounded above by `M`, and ANY cofinal sequence
`Λ : ℕ → Finset L`, the full sequence `k ↦ S (Λ k)` converges to the unique shape-independent limit
`sSup { y | ∃ U : Finset L, A ⊆ U ∧ y = S U }`. -/
theorem monotone_finset_limit_shape_independent {L : Type*}
    (A : Finset L) (S : Finset L → ℝ)
    (hmono : ∀ U V : Finset L, A ⊆ U → U ⊆ V → S U ≤ S V)
    {M : ℝ} (hM : ∀ U : Finset L, A ⊆ U → S U ≤ M)
    {Λ : ℕ → Finset L} (hΛcof : IsCofinalFinsets Λ) :
    Tendsto (fun k => S (Λ k)) atTop (nhds (sSup {y : ℝ | ∃ U : Finset L, A ⊆ U ∧ y = S U})) := by
  let E : Set ℝ := {y : ℝ | ∃ U : Finset L, A ⊆ U ∧ y = S U}
  have hE_ne : E.Nonempty := ⟨S A, A, Subset.rfl, rfl⟩
  have hE_bdd : BddAbove E := ⟨M, fun _ ⟨U, hU, hy⟩ => hy ▸ hM U hU⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨U, hAU, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hE_ne (sub_lt_self (sSup E) hε)
  obtain ⟨N, hN⟩ := hΛcof U
  refine ⟨N, fun k hk => ?_⟩
  have hlow : S U ≤ S (Λ k) := hmono U (Λ k) hAU (hN k hk)
  have hhigh : S (Λ k) ≤ sSup E := le_csSup hE_bdd ⟨Λ k, hAU.trans (hN k hk), rfl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Automatic `SO(2)` Rotational, `ISO(2)`, and Lattice Symmetry Invariance -/

private lemma euclidIsom_inv_apply (θ : ℝ) (a z : ℝ × ℝ) :
    euclidIsom θ a (euclidIsom (-θ) (rot2D (-θ) (-a)) z) = z := by
  change rot2DLinearMap θ (rot2D (-θ) z + rot2D (-θ) (-a)) + a = z
  rw [map_add]
  change rot2D θ (rot2D (-θ) z) + rot2D θ (rot2D (-θ) (-a)) + a = z
  rw [rot2D_rot2D_neg, rot2D_rot2D_neg]
  simp

/-- **Automatic `SO(2)` Rotational & Euclidean `ISO(2)` Isometry Invariance
(`euclidean_isometry_invariance_of_monotone_regions`):**
if a bounded-region-monotone, uniformly bounded family `S : Set (ℝ × ℝ) → F → ℝ` on an
`ISO(2)`-invariant class `P` of bounded regions is covariant under Euclidean isometries
`S (euclidIsom θ a '' Ω) (act θ a f) = S Ω f`, then the unique infinite-volume limit
`S_∞ f := sSup { y | ∃ Ω, P Ω ∧ y = S Ω f }` is **strictly invariant under all of `SO(2)` and all
`ℝ²` translations**, and every cofinal exhaustion `Λ k` of `P`-regions converges along the full
sequence to `S_∞ f` on both `f` and `act θ a f`. -/
theorem euclidean_isometry_invariance_of_monotone_regions {F : Type*}
    (P : Set (ℝ × ℝ) → Prop) (hPbdd : ∀ Ω, P Ω → Bornology.IsBounded Ω)
    (hPiso : ∀ (θ : ℝ) (a : ℝ × ℝ) (Ω : Set (ℝ × ℝ)), P Ω → P (euclidIsom θ a '' Ω))
    (act : ℝ → ℝ × ℝ → F → F)
    (S : Set (ℝ × ℝ) → F → ℝ)
    (hmono : ∀ f Ω₁ Ω₂, P Ω₁ → P Ω₂ → Ω₁ ⊆ Ω₂ → S Ω₁ f ≤ S Ω₂ f)
    (hbdd : ∀ f, ∃ M : ℝ, ∀ Ω, P Ω → S Ω f ≤ M)
    (hcov : ∀ (θ : ℝ) (a : ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (f : F), P Ω →
      S (euclidIsom θ a '' Ω) (act θ a f) = S Ω f) :
    let S_inf : F → ℝ := fun f => sSup {y : ℝ | ∃ Ω, P Ω ∧ y = S Ω f}
    (∀ (θ : ℝ) (a : ℝ × ℝ) (f : F), S_inf (act θ a f) = S_inf f) ∧
    (∀ {Λ : ℕ → Set (ℝ × ℝ)}, (∀ k, P (Λ k)) → IsCofinalRegions (0 : ℝ × ℝ) Λ →
      ∀ (θ : ℝ) (a : ℝ × ℝ) (f : F),
        Tendsto (fun k => S (Λ k) f) atTop (nhds (S_inf f)) ∧
        Tendsto (fun k => S (Λ k) (act θ a f)) atTop (nhds (S_inf f))) := by
  intro S_inf
  have hinv : ∀ (θ : ℝ) (a : ℝ × ℝ) (f : F), S_inf (act θ a f) = S_inf f := fun θ a f => by
    dsimp only [S_inf]; congr 1; ext y; constructor
    · rintro ⟨Ω, hΩ, rfl⟩
      let Ω₀ : Set (ℝ × ℝ) := euclidIsom (-θ) (rot2D (-θ) (-a)) '' Ω
      have hΩ₀ : P Ω₀ := hPiso (-θ) (rot2D (-θ) (-a)) Ω hΩ
      have him : euclidIsom θ a '' Ω₀ = Ω := by
        ext x; constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [euclidIsom_inv_apply]
        · intro hx; exact ⟨euclidIsom (-θ) (rot2D (-θ) (-a)) x, mem_image_of_mem _ hx, euclidIsom_inv_apply θ a x⟩
      exact ⟨Ω₀, hΩ₀, by rw [← hcov θ a Ω₀ f hΩ₀, him]⟩
    · rintro ⟨Ω, hΩ, rfl⟩
      exact ⟨euclidIsom θ a '' Ω, hPiso θ a Ω hΩ, (hcov θ a Ω f hΩ).symm⟩
  refine ⟨hinv, fun {Λ} hΛP hΛcof θ a f => ?_⟩
  obtain ⟨Mf, hMf⟩ := hbdd f
  obtain ⟨Mg, hMg⟩ := hbdd (act θ a f)
  exact ⟨monotone_region_limit_shape_independent 0 P hPbdd (fun Ω => S Ω f) (hmono f) hMf hΛP hΛcof,
    hinv θ a f ▸ monotone_region_limit_shape_independent 0 P hPbdd (fun Ω => S Ω (act θ a f))
      (hmono (act θ a f)) hMg hΛP hΛcof⟩

/-- **Automatic Lattice Symmetry Invariance (`lattice_symmetry_invariance_of_monotone_finsets`):**
if a finite-volume lattice family `S : Finset L → F → ℝ` is covariant under a lattice bijection
`g : L ≃ L`, then its infinite-volume supremum over supersets of the support is strictly invariant
under `g`. -/
theorem lattice_symmetry_invariance_of_monotone_finsets {L F : Type*}
    (g : L ≃ L) (act : F → F) (supp : F → Finset L)
    (hsupp : ∀ f, supp (act f) = (supp f).map g.toEmbedding)
    (S : Finset L → F → ℝ)
    (hcov : ∀ (U : Finset L) (f : F), S (U.map g.toEmbedding) (act f) = S U f) (f : F) :
    sSup {y : ℝ | ∃ U : Finset L, supp (act f) ⊆ U ∧ y = S U (act f)} =
      sSup {y : ℝ | ∃ U : Finset L, supp f ⊆ U ∧ y = S U f} := by
  congr 1; ext y; constructor
  · rintro ⟨U, hU, rfl⟩
    let V : Finset L := U.map g.symm.toEmbedding
    have hVeq : V.map g.toEmbedding = U := by ext x; simp [V]
    refine ⟨V, ?_, by rw [← hcov V f, hVeq]⟩
    intro x hx
    have hgx : g x ∈ U := hU (by rw [hsupp f]; exact Finset.mem_map_of_mem g.toEmbedding hx)
    exact Finset.mem_map.mpr ⟨g x, hgx, g.symm_apply_apply x⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.map g.toEmbedding, ?_, (hcov U f).symm⟩
    rw [hsupp f]; exact Finset.map_subset_map.mpr hU

/-! ### 3. Ferromagnetic `φ⁴` Lattice (`ℤ²`) and Continuum (`ℝ²`) Instantiations -/

/-- Unique infinite-volume `ℤ²` ferromagnetic `φ⁴` Schwinger moment. -/
def ferroPhi4InfMoment (a lam β : ℝ) (A : Finset (ℤ × ℤ)) (α : (ℤ × ℤ) → ℕ) : ℝ :=
  sSup {y : ℝ | ∃ Λ : Finset (ℤ × ℤ), A ⊆ Λ ∧
    y = volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α}

/-- Bounded open region predicate on `ℝ × ℝ`. -/
def IsBoundedOpen (Ω : Set (ℝ × ℝ)) : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω

/-- Finite `n`-spin ferromagnetic `φ⁴` moment coupled by the Dirichlet-monotone killed-walk kernel
matrix `C_Ω(f_i, f_j) = killedDirichletGreen m σ Ω (f i) (f j)` on a bounded open region `Ω ⊆ ℝ²`.
Note: this is a finite-dimensional spin model coupled by the Dirichlet kernel `C_Ω`, not a
continuum Wick-ordered `φ⁴₂` field moment on `ℝ²`. -/
def dirichletSpinPhi4Moment (a lam m σ : ℝ) (Ω : Set (ℝ × ℝ)) {n : ℕ}
    (f : Fin n → TestFnR2) (α : Fin n → ℕ) : ℝ :=
  ferroMoment (fun _ : Fin n => phi4SiteMeasure a lam)
    (fun i j => killedDirichletGreen m σ Ω (f i) (f j)) α

/-- Unique infinite-volume limit over bounded open regions `Ω ⊆ ℝ²` of the Dirichlet-kernel-coupled
finite `n`-spin ferromagnetic `φ⁴` moment `dirichletSpinPhi4Moment`. -/
def dirichletSpinPhi4InfMoment (a lam m σ : ℝ) {n : ℕ} (f : Fin n → TestFnR2) (α : Fin n → ℕ) : ℝ :=
  sSup {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsBoundedOpen Ω ∧ y = dirichletSpinPhi4Moment a lam m σ Ω f α}

/-- Unique infinite-volume continuum `ℝ²` local Dirichlet Green form over bounded open regions. -/
def dirichletGreenInfForm (m : ℝ) (f : TestFnR2) : ℝ :=
  sSup {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsBoundedOpen Ω ∧ y = dirichletGreenForm m Ω f}

/-- **Master Theorem (`ferroPhi4_full_limit_and_symmetries`):**
establishes subsequence-independent, region-shape-independent full-sequence infinite-volume
convergence and exact symmetry invariance for:
1. **Lattice `ℤ²` ferromagnetic `φ⁴`:** EVERY cofinal exhaustion `Λ : ℕ → Finset (ℤ × ℤ)`
   converges along the full sequence to `ferroPhi4InfMoment`, strictly invariant under ALL `ℤ²`
   translations, `D₄` 90° rotations, and reflections;
2. **Dirichlet-kernel-coupled finite `n`-spin `φ⁴` model (`dirichletSpinPhi4Moment`):** EVERY
   cofinal sequence of bounded open regions `Ω : ℕ → Set (ℝ × ℝ)` converges along the full
   sequence to `dirichletSpinPhi4InfMoment`, strictly invariant under ALL of `ISO(2) = ℝ² ⋊ SO(2)`;
3. **Continuum `ℝ²` local Dirichlet Green form `(-Δ_Ω + m²)⁻¹` (`dirichletGreenForm`):** EVERY
   cofinal sequence of bounded open regions `Ω : ℕ → Set (ℝ × ℝ)` converges along the full
   sequence to `dirichletGreenInfForm`, strictly invariant under ALL of `ISO(2) = ℝ² ⋊ SO(2)`. -/
theorem ferroPhi4_full_limit_and_symmetries (a : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {β m σ : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) (hσ : 0 < σ) :
    -- (1) Lattice ℤ² full-sequence shape-independent limit + ℤ² & D₄ invariance
    (∀ (A : Finset (ℤ × ℤ)) (α : (ℤ × ℤ) → ℕ), (∀ x ∉ A, α x = 0) →
      (∀ {Λ : ℕ → Finset (ℤ × ℤ)}, IsCofinalFinsets Λ →
        Tendsto (fun k => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (Λ k) α)
          atTop (nhds (ferroPhi4InfMoment a lam β A α))) ∧
      (∀ v : ℤ × ℤ, ferroPhi4InfMoment a lam β (A.map (latticeTrans v).toEmbedding) (α ∘ (latticeTrans v).symm) =
        ferroPhi4InfMoment a lam β A α) ∧
      ferroPhi4InfMoment a lam β (A.map latticeRot90.toEmbedding) (α ∘ latticeRot90.symm) =
        ferroPhi4InfMoment a lam β A α ∧
      ferroPhi4InfMoment a lam β (A.map latticeReflect1.toEmbedding) (α ∘ latticeReflect1.symm) =
        ferroPhi4InfMoment a lam β A α) ∧
    -- (2) Dirichlet-kernel-coupled finite n-spin φ⁴ full-sequence limit + exact ISO(2)/SO(2) invariance
    (∀ {n : ℕ} (f : Fin n → TestFnR2), (∀ i x, 0 ≤ (f i).toFun x) → ∀ (α : Fin n → ℕ),
      (∀ {Ω : ℕ → Set (ℝ × ℝ)}, (∀ k, IsBoundedOpen (Ω k)) → IsCofinalRegions (0 : ℝ × ℝ) Ω →
        Tendsto (fun k => dirichletSpinPhi4Moment a lam m σ (Ω k) f α)
          atTop (nhds (dirichletSpinPhi4InfMoment a lam m σ f α))) ∧
      (∀ (θ : ℝ) (a₀ : ℝ × ℝ),
        dirichletSpinPhi4InfMoment a lam m σ (fun i => (f i).euclidAct θ a₀) α =
          dirichletSpinPhi4InfMoment a lam m σ f α) ∧
      (∀ θ : ℝ, dirichletSpinPhi4InfMoment a lam m σ (fun i => (f i).rotate θ) α =
        dirichletSpinPhi4InfMoment a lam m σ f α)) ∧
    -- (3) Continuum ℝ² local Dirichlet Green form (-Δ_Ω + m²)⁻¹ full-sequence limit + exact ISO(2)/SO(2) invariance
    (∀ f : TestFnR2,
      (∀ {Ω : ℕ → Set (ℝ × ℝ)}, (∀ k, IsBoundedOpen (Ω k)) → IsCofinalRegions (0 : ℝ × ℝ) Ω →
        Tendsto (fun k => dirichletGreenForm m (Ω k) f) atTop (nhds (dirichletGreenInfForm m f))) ∧
      (∀ (θ : ℝ) (a₀ : ℝ × ℝ), dirichletGreenInfForm m (f.euclidAct θ a₀) = dirichletGreenInfForm m f) ∧
      (∀ θ : ℝ, dirichletGreenInfForm m (f.rotate θ) = dirichletGreenInfForm m f)) := by
  have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hPiso : ∀ (θ : ℝ) (a₀ : ℝ × ℝ) (Ω : Set (ℝ × ℝ)), IsBoundedOpen Ω →
      IsBoundedOpen (euclidIsom θ a₀ '' Ω) := fun _ _ _ hΩ =>
    ⟨isOpen_image_euclidIsom hΩ.1, isBounded_image_euclidIsom hΩ.2⟩
  refine ⟨fun A α hα => ?_, fun {n} f hf α => ?_, fun f => ?_⟩
  · -- Part (1): Lattice ℤ²
    obtain ⟨M, hM⟩ := phi4Lattice_volumeMoment_uniform_bound a hlam hβ hα
    have hsym : ∀ (g : (ℤ × ℤ) ≃ (ℤ × ℤ)), (∀ x y, nnCoupling β (g x) (g y) = nnCoupling β x y) →
        ferroPhi4InfMoment a lam β (A.map g.toEmbedding) (α ∘ g.symm) = ferroPhi4InfMoment a lam β A α := fun g hg =>
      lattice_symmetry_invariance_of_monotone_finsets (F := Finset (ℤ × ℤ) × ((ℤ × ℤ) → ℕ))
        g (fun p => (p.1.map g.toEmbedding, p.2 ∘ g.symm))
        Prod.fst (fun _ => rfl) (fun U p => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) U p.2)
        (fun U p => volumeMoment_map_equiv (phi4SiteMeasure a lam) g hg U p.2
          (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _)) (A, α)
    refine ⟨fun {Λ} hΛcof => monotone_finset_limit_shape_independent A _
        (fun U V hAU hUV => ferroMoment_monotone_volume (fun _ => phi4SiteMeasure_even a hlam)
          (nnCoupling_nonneg hβ) hUV (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _)
          (fun x hx => hα x fun hxA => hx (hAU hxA))) hM hΛcof,
      fun v => hsym (latticeTrans v) (fun x y => by
        unfold nnCoupling latticeTrans; dsimp
        simp only [show x.1 + v.1 - (y.1 + v.1) = x.1 - y.1 by omega,
          show x.2 + v.2 - (y.2 + v.2) = x.2 - y.2 by omega]),
      hsym latticeRot90 (fun x y => by
        unfold nnCoupling latticeRot90; dsimp
        simp only [show -x.2 - -y.2 = -(x.2 - y.2) by ring, abs_neg, add_comm]),
      hsym latticeReflect1 (fun x y => by
        unfold nnCoupling latticeReflect1; dsimp
        simp only [show -x.1 - -y.1 = -(x.1 - y.1) by ring, abs_neg])⟩
  · -- Part (2): Dirichlet-kernel-coupled finite n-spin φ⁴ model
    let Pfn := {g : Fin n → TestFnR2 // ∀ i x, 0 ≤ (g i).toFun x}
    let actP : ℝ → ℝ × ℝ → Pfn → Pfn := fun θ a₀ g =>
      ⟨fun i => (g.1 i).euclidAct θ a₀, fun i x => g.2 i _⟩
    have hcont_mono : ∀ (g : Pfn) (Ω₁ Ω₂ : Set (ℝ × ℝ)), IsBoundedOpen Ω₁ → IsBoundedOpen Ω₂ → Ω₁ ⊆ Ω₂ →
        dirichletSpinPhi4Moment a lam m σ Ω₁ g.1 α ≤ dirichletSpinPhi4Moment a lam m σ Ω₂ g.1 α :=
      fun g Ω₁ Ω₂ h1 h2 hsub => gks_monotone_in_J (fun _ => phi4SiteMeasure_even a hlam)
        (fun i j => killedDirichletGreen_nonneg hm hσ h1.1.measurableSet (g.2 i) (g.2 j))
        (fun i j => killedDirichletGreen_mono hm hσ h1.1.measurableSet h2.1.measurableSet hsub (g.2 i) (g.2 j))
        (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) α
    have hcont_bdd : ∀ g : Pfn, ∃ M : ℝ, ∀ Ω, IsBoundedOpen Ω → dirichletSpinPhi4Moment a lam m σ Ω g.1 α ≤ M :=
      fun g => ⟨dirichletSpinPhi4Moment a lam m σ Set.univ g.1 α, fun Ω hΩ =>
        gks_monotone_in_J (fun _ => phi4SiteMeasure_even a hlam)
          (fun i j => killedDirichletGreen_nonneg hm hσ hΩ.1.measurableSet (g.2 i) (g.2 j))
          (fun i j => killedDirichletGreen_mono hm hσ hΩ.1.measurableSet MeasurableSet.univ (subset_univ Ω) (g.2 i) (g.2 j))
          (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) α⟩
    have hcont_cov : ∀ (θ : ℝ) (a₀ : ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (g : Pfn), IsBoundedOpen Ω →
        dirichletSpinPhi4Moment a lam m σ (euclidIsom θ a₀ '' Ω) (actP θ a₀ g).1 α =
          dirichletSpinPhi4Moment a lam m σ Ω g.1 α := fun θ a₀ Ω g _ => by
      unfold dirichletSpinPhi4Moment; congr 1; funext i j
      exact killedDirichletGreen_euclidAct m σ θ a₀ Ω (g.1 i) (g.1 j)
    have hmain := euclidean_isometry_invariance_of_monotone_regions IsBoundedOpen (fun _ h => h.2)
      hPiso actP (fun Ω g => dirichletSpinPhi4Moment a lam m σ Ω g.1 α) hcont_mono hcont_bdd hcont_cov
    refine ⟨fun {Ω} hΩP hΩcof => (hmain.2 hΩP hΩcof 0 (0, 0) ⟨f, hf⟩).1,
      fun θ a₀ => hmain.1 θ a₀ ⟨f, hf⟩,
      fun θ => by
        have hrot : (fun i => (f i).rotate θ) = fun i => (f i).euclidAct θ (0, 0) :=
          funext fun i => (TestFnR2.euclidAct_zero_trans θ (f i)).symm
        rw [hrot]; exact hmain.1 θ (0, 0) ⟨f, hf⟩⟩
  · -- Part (3): Continuum ℝ² local Dirichlet Green form
    have hmain := euclidean_isometry_invariance_of_monotone_regions IsBoundedOpen (fun _ h => h.2)
      hPiso (fun θ a₀ g => g.euclidAct θ a₀) (fun Ω g => dirichletGreenForm m Ω g)
      (fun g _ _ _ _ hsub => dirichletGreenForm_mono hm hsub g)
      (fun g => ⟨TestFnR2.l2Inner g g / m ^ 2, fun Ω _ => dirichletGreenForm_le_l2 hm Ω g⟩)
      (fun θ a₀ Ω g _ => dirichletGreenForm_euclidAct m θ a₀ Ω g)
    refine ⟨fun {Ω} hΩP hΩcof => (hmain.2 hΩP hΩcof 0 (0, 0) f).1,
      fun θ a₀ => hmain.1 θ a₀ f,
      fun θ => by rw [← TestFnR2.euclidAct_zero_trans θ f]; exact hmain.1 θ (0, 0) f⟩

/-! ### 4. Concrete Non-Vacuous Witnesses (`ℤ²` Shapes & `ℝ²` `SO(2)` Rotation Invariance) -/

/-- `ℤ²` square box `[-k, k]²`. -/
def latticeSquare (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)

/-- `ℤ²` diamond `{|x| + |y| ≤ k}`. -/
def latticeDiamond (k : ℕ) : Finset (ℤ × ℤ) :=
  (latticeSquare k).filter fun p => |p.1| + |p.2| ≤ (k : ℤ)

/-- `ℤ²` Euclidean disk `{x² + y² ≤ k²}`. -/
def latticeDisk (k : ℕ) : Finset (ℤ × ℤ) :=
  (latticeSquare k).filter fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (k : ℤ) ^ 2

theorem isCofinalFinsets_latticeSquare : IsCofinalFinsets latticeSquare := fun B => by
  let N : ℕ := B.sup fun p => max p.1.natAbs p.2.natAbs
  refine ⟨N, fun k hk p hp => ?_⟩
  have h1 : p.1.natAbs ≤ k := (le_max_left _ _).trans ((Finset.le_sup (f := fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs) hp).trans hk)
  have h2 : p.2.natAbs ≤ k := (le_max_right _ _).trans ((Finset.le_sup (f := fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs) hp).trans hk)
  simp only [latticeSquare, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem isCofinalFinsets_latticeDiamond : IsCofinalFinsets latticeDiamond := fun B => by
  obtain ⟨N, hN⟩ := isCofinalFinsets_latticeSquare B
  refine ⟨2 * N, fun k hk p hp => ?_⟩
  have hmem := hN N le_rfl hp
  simp only [latticeSquare, Finset.mem_product, Finset.mem_Icc] at hmem
  simp only [latticeDiamond, Finset.mem_filter, latticeSquare, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
  rcases abs_cases p.1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases p.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem isCofinalFinsets_latticeDisk : IsCofinalFinsets latticeDisk := fun B => by
  obtain ⟨N, hN⟩ := isCofinalFinsets_latticeSquare B
  refine ⟨2 * N, fun k hk p hp => ?_⟩
  have hmem := hN N le_rfl hp
  simp only [latticeSquare, Finset.mem_product, Finset.mem_Icc] at hmem
  simp only [latticeDisk, Finset.mem_filter, latticeSquare, Finset.mem_product, Finset.mem_Icc]
  have hsq1 : p.1 ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith
  have hsq2 : p.2 ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith
  have hkN : (2 * (N : ℤ)) ≤ (k : ℤ) := by omega
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩

/-- **Concrete `ℤ²` Witness:** squares `[-k, k]²`, diamonds `{|x|+|y| ≤ k}`, and disks
`{x²+y² ≤ k²}` all converge along the FULL sequence to the exact same strictly positive
nearest-neighbor spin-spin correlation `0 < S_∞((0,0), (1,0))`, invariant under `D₄` 90° rotation. -/
theorem lattice_phi4_shapes_strict_pos_witness (a : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    let A : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
    let α : (ℤ × ℤ) → ℕ := Pi.single (0, 0) 1 + Pi.single (1, 0) 1
    let S_inf := ferroPhi4InfMoment a lam β A α
    0 < S_inf ∧
    Tendsto (fun k => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (latticeSquare k) α) atTop (nhds S_inf) ∧
    Tendsto (fun k => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (latticeDiamond k) α) atTop (nhds S_inf) ∧
    Tendsto (fun k => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (latticeDisk k) α) atTop (nhds S_inf) ∧
    ferroPhi4InfMoment a lam β (A.map latticeRot90.toEmbedding) (α ∘ latticeRot90.symm) = S_inf := by
  intro A α S_inf
  have hα : ∀ x ∉ A, α x = 0 := fun x hx => by
    have h0 : x ≠ (0, 0) := fun h => hx (by simp [A, h])
    have h1 : x ≠ (1, 0) := fun h => hx (by simp [A, h])
    simp [α, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  have hmain := (ferroPhi4_full_limit_and_symmetries a hlam hβ.le zero_lt_one zero_lt_one).1 A α hα
  have hpos : 0 < S_inf := by
    have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
    let e2 : Fin 2 ≃ ↥A :=
      ⟨fun i => if i = 0 then ⟨(0, 0), by simp [A]⟩ else ⟨(1, 0), by simp [A]⟩,
       fun x => if x.1 = (0, 0) then 0 else 1,
       fun i => by fin_cases i <;> simp,
       fun ⟨x, hx⟩ => by simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp⟩
    have hmp := measurePreserving_piCongrLeft (fun _ : ↥A => phi4SiteMeasure a lam) e2
    have h2pos := twoSite_phi4_corr_pos (fun _ => a) (fun _ => lam) (fun _ => hlam) (by linarith : 0 < 2 * β)
    have hA_eq : volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) A α =
        ferroMoment (fun _ : Fin 2 => phi4SiteMeasure a lam) (twoSiteCoupling (2 * β)) (fun _ => 1) := by
      have hν_intA := ferroIntegrable_phi4 (fun _ : ↥A => a) (fun _ => lam) (fun _ => hlam) (fun u v => nnCoupling β u.1 v.1)
      have hν_int2 := ferroIntegrable_phi4 (fun _ : Fin 2 => a) (fun _ => lam) (fun _ => hlam) (twoSiteCoupling (2 * β))
      have hE : ∀ x : Fin 2 → ℝ, pairEnergy (fun u v : ↥A => nnCoupling β u.1 v.1)
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2 x) = pairEnergy (twoSiteCoupling (2 * β)) x := fun x => by
        unfold pairEnergy; rw [← Equiv.sum_comp e2]
        simp only [Fin.sum_univ_two, ← Equiv.sum_comp e2, e2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        simp [twoSiteCoupling, nnCoupling]; ring
      have hM : ∀ x : Fin 2 → ℝ, monomial (fun u : ↥A => α u.1)
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2 x) = monomial (fun _ : Fin 2 => 1) x := fun x => by
        unfold monomial; rw [← Equiv.prod_comp e2]
        simp [Fin.prod_univ_two, e2, α, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [volumeMoment, ferroMoment, integral_ferroMeasure_eq hν_intA, ferroMoment, integral_ferroMeasure_eq hν_int2]
      have hZ : ferroPartition (fun _ : ↥A => phi4SiteMeasure a lam) (fun u v => nnCoupling β u.1 v.1) =
          ferroPartition (fun _ : Fin 2 => phi4SiteMeasure a lam) (twoSiteCoupling (2 * β)) := by
        unfold ferroPartition ferroWeight
        rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [hE x])
      have hN : ferroUnnormExpect (fun _ : ↥A => phi4SiteMeasure a lam) (fun u v => nnCoupling β u.1 v.1)
          (monomial (fun u => α u.1)) =
          ferroUnnormExpect (fun _ : Fin 2 => phi4SiteMeasure a lam) (twoSiteCoupling (2 * β)) (monomial (fun _ => 1)) := by
        unfold ferroUnnormExpect ferroWeight
        rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp [hE x, hM x])
      change (ferroPartition _ _)⁻¹ * ferroUnnormExpect _ _ _ = (ferroPartition _ _)⁻¹ * ferroUnnormExpect _ _ _
      rw [hZ, hN]
    obtain ⟨M, hM⟩ := phi4Lattice_volumeMoment_uniform_bound a hlam hβ.le hα
    have hbdd : BddAbove {y : ℝ | ∃ Λ : Finset (ℤ × ℤ), A ⊆ Λ ∧
        y = volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α} :=
      ⟨M, fun _ ⟨Λ, hΛ, hy⟩ => hy ▸ hM Λ hΛ⟩
    dsimp only at h2pos; rw [← hA_eq] at h2pos
    exact h2pos.trans_le (le_csSup hbdd ⟨A, Subset.rfl, rfl⟩)
  exact ⟨hpos, hmain.1 isCofinalFinsets_latticeSquare, hmain.1 isCofinalFinsets_latticeDiamond,
    hmain.1 isCofinalFinsets_latticeDisk, hmain.2.2.1⟩

/-- Open square `(-(k+1), k+1)²` in `ℝ × ℝ`. -/
def r2OpenSquare (k : ℕ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | |x.1| < (k : ℝ) + 1 ∧ |x.2| < (k : ℝ) + 1}

theorem isBoundedOpen_r2OpenSquare (k : ℕ) : IsBoundedOpen (r2OpenSquare k) := by
  refine ⟨(isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const),
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨(k : ℝ) + 1, fun x hx => ?_⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hx.1.le hx.2.le

theorem isCofinalRegions_r2OpenSquare : IsCofinalRegions (0 : ℝ × ℝ) r2OpenSquare := fun R _ => by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, fun k hk x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans hx) (by linarith),
    lt_of_le_of_lt ((le_max_right _ _).trans hx) (by linarith)⟩

theorem isCofinalRegions_euclidOpenDisk :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k => euclidOpenDisk ((k : ℝ) + 1)) := fun R hR => by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
  refine ⟨N, fun k hk x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have h1 : |x.1| ≤ R := (le_max_left _ _).trans hx
  have h2 : |x.2| ≤ R := (le_max_right _ _).trans hx
  have hx1 : x.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x.1]
  have hx2 : x.2 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x.2]
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  change x.1 ^ 2 + x.2 ^ 2 < ((k : ℝ) + 1) ^ 2
  nlinarith

theorem isCofinalRegions_rot2D_r2OpenSquare (θ : ℝ) :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k => rot2D θ '' r2OpenSquare k) := fun R hR => by
  obtain ⟨N, hN⟩ := isCofinalRegions_r2OpenSquare (2 * R) (by linarith)
  refine ⟨N, fun k hk x hx => ?_⟩
  refine ⟨rot2D (-θ) x, hN k hk ?_, rot2D_rot2D_neg θ x⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (rot2D_norm_le (-θ) x).trans (by linarith)

/-- **Concrete `ℝ²` `SO(2)` Rotation Invariance & Shape-Independence Witness:**
for every `a : ℝ`, `lam > 0`, `m > 0`, `σ > 0`, and EVERY rotation angle `θ : ℝ`, the open
squares `r2OpenSquare k`, rotated squares `rot2D θ '' r2OpenSquare k`, and open Euclidean disks
`euclidOpenDisk (k + 1)` all converge along the FULL sequence to the exact same strictly positive
`SO(2)`-invariant infinite-volume limit for BOTH the Dirichlet-kernel-coupled finite 2-spin `φ⁴`
moment (on two disjoint bumps) and the local Dirichlet Green form `(-Δ + m²)⁻¹`. -/
theorem continuum_r2_so2_strict_pos_witness (a : ℝ) {lam m σ : ℝ}
    (hlam : 0 < lam) (hm : 0 < m) (hσ : 0 < σ) (θ : ℝ) :
    let f₀ : TestFnR2 := TestFnR2.smoothBumpR2 1
    let f₁ : TestFnR2 := f₀.translate (4, 0)
    let f : Fin 2 → TestFnR2 := ![f₀, f₁]
    let S_phi4 := dirichletSpinPhi4InfMoment a lam m σ f (fun _ => 1)
    let G_inf := dirichletGreenInfForm m f₀
    0 < S_phi4 ∧ 0 < G_inf ∧
    dirichletSpinPhi4InfMoment a lam m σ (fun i => (f i).rotate θ) (fun _ => 1) = S_phi4 ∧
    dirichletGreenInfForm m (f₀.rotate θ) = G_inf ∧
    Tendsto (fun k : ℕ => dirichletSpinPhi4Moment a lam m σ (r2OpenSquare k) f (fun _ => 1)) atTop (nhds S_phi4) ∧
    Tendsto (fun k : ℕ => dirichletSpinPhi4Moment a lam m σ (rot2D θ '' r2OpenSquare k) f (fun _ => 1)) atTop (nhds S_phi4) ∧
    Tendsto (fun k : ℕ => dirichletSpinPhi4Moment a lam m σ (euclidOpenDisk ((k : ℝ) + 1)) f (fun _ => 1)) atTop (nhds S_phi4) ∧
    Tendsto (fun k : ℕ => dirichletGreenForm m (r2OpenSquare k) f₀) atTop (nhds G_inf) ∧
    Tendsto (fun k : ℕ => dirichletGreenForm m (euclidOpenDisk ((k : ℝ) + 1)) f₀) atTop (nhds G_inf) := by
  intro f₀ f₁ f S_phi4 G_inf
  have hf_nn : ∀ i x, 0 ≤ (f i).toFun x := fun i x => by
    fin_cases i <;> exact TestFnR2.smoothBumpR2_nonneg 1 _
  have hmain := ferroPhi4_full_limit_and_symmetries a hlam le_rfl hm hσ
  have hphi4 := hmain.2.1 f hf_nn (fun _ => 1)
  have hgreen := hmain.2.2 f₀
  have hrotSq_bo : ∀ k : ℕ, IsBoundedOpen (rot2D θ '' r2OpenSquare k) := fun k => by
    have heq : rot2D θ '' r2OpenSquare k = euclidIsom θ (0, 0) '' r2OpenSquare k := by ext x; simp [euclidIsom]
    rw [heq]; exact ⟨isOpen_image_euclidIsom (isBoundedOpen_r2OpenSquare k).1,
      isBounded_image_euclidIsom (isBoundedOpen_r2OpenSquare k).2⟩
  have hdisk_bo : ∀ k : ℕ, IsBoundedOpen (euclidOpenDisk ((k : ℝ) + 1)) := fun k =>
    ⟨isOpen_euclidOpenDisk _, isBounded_euclidOpenDisk _⟩
  have hS_pos : 0 < S_phi4 := by
    let Ω₀ : Set (ℝ × ℝ) := r2OpenSquare 10
    have hΩ₀ : IsBoundedOpen Ω₀ := isBoundedOpen_r2OpenSquare 10
    have h0_mem : (0, 0) ∈ Ω₀ := by change |(0 : ℝ)| < ((10 : ℕ) : ℝ) + 1 ∧ |(0 : ℝ)| < ((10 : ℕ) : ℝ) + 1; norm_num
    have h4_mem : (4, 0) ∈ Ω₀ := by change |(4 : ℝ)| < ((10 : ℕ) : ℝ) + 1 ∧ |(0 : ℝ)| < ((10 : ℕ) : ℝ) + 1; norm_num
    have hf0_pos : 0 < f₀.toFun (0, 0) := by
      rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp) (by simp)]; exact zero_lt_one
    have hf1_pos : 0 < f₁.toFun (4, 0) := by
      simp [f₁]; rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp) (by simp)]; exact zero_lt_one
    have hC01 : 0 < killedDirichletGreen m σ Ω₀ f₀ f₁ :=
      killedDirichletGreen_pos hm hσ hΩ₀.1 (hf_nn 0) (hf_nn 1) h0_mem h4_mem hf0_pos hf1_pos
    have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
    have h2pos := twoSite_phi4_corr_pos (fun _ => a) (fun _ => lam) (fun _ => hlam) hC01
    have hle_Ω₀ : ferroMoment (fun _ : Fin 2 => phi4SiteMeasure a lam)
        (twoSiteCoupling (killedDirichletGreen m σ Ω₀ f₀ f₁)) (fun _ => 1) ≤
        dirichletSpinPhi4Moment a lam m σ Ω₀ f (fun _ => 1) :=
      gks_monotone_in_J (fun _ => phi4SiteMeasure_even a hlam)
        (fun i j => by unfold twoSiteCoupling; split_ifs <;> [exact hC01.le; exact le_rfl])
        (fun i j => by
          unfold twoSiteCoupling; split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rfl
          · exact killedDirichletGreen_nonneg hm hσ hΩ₀.1.measurableSet (hf_nn i) (hf_nn j))
        (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) (fun _ => 1)
    have hbdd : BddAbove {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsBoundedOpen Ω ∧ y = dirichletSpinPhi4Moment a lam m σ Ω f (fun _ => 1)} :=
      ⟨dirichletSpinPhi4Moment a lam m σ Set.univ f (fun _ => 1), fun _ ⟨Ω, hΩ, hy⟩ => hy ▸
        gks_monotone_in_J (fun _ => phi4SiteMeasure_even a hlam)
          (fun i j => killedDirichletGreen_nonneg hm hσ hΩ.1.measurableSet (hf_nn i) (hf_nn j))
          (fun i j => killedDirichletGreen_mono hm hσ hΩ.1.measurableSet MeasurableSet.univ (subset_univ Ω) (hf_nn i) (hf_nn j))
          (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) (fun _ => 1)⟩
    exact (h2pos.trans_le hle_Ω₀).trans_le (le_csSup hbdd ⟨Ω₀, hΩ₀, rfl⟩)
  have hG_pos : 0 < G_inf := by
    have hsupp : tsupport f₀.toFun ⊆ r2OpenSquare 5 := by
      have hsub : Function.support f₀.toFun ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        by_contra hnot; push Not at hnot
        have hzero : f₀.toFun x = 0 := TestFnR2.smoothBumpR2_supportedIn 1 x (by
          rcases lt_or_ge 2 |x.1| with h1 | h1
          · rcases lt_or_ge x.1 0 with hn | hp
            · exact Or.inl (by rw [abs_of_neg hn] at h1; norm_num; linarith)
            · exact Or.inr (Or.inl (by rw [abs_of_nonneg hp] at h1; norm_num; linarith))
          · have h2 : 2 < |x.2| := by rcases max_choice |x.1| |x.2| with hm1 | hm2 <;> linarith
            rcases lt_or_ge x.2 0 with hn | hp
            · exact Or.inr (Or.inr (Or.inl (by rw [abs_of_neg hn] at h2; norm_num; linarith)))
            · exact Or.inr (Or.inr (Or.inr (by rw [abs_of_nonneg hp] at h2; norm_num; linarith))))
        exact hx hzero
      refine (closure_minimal hsub Metric.isClosed_closedBall).trans fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
      change |x.1| < ((5 : ℕ) : ℝ) + 1 ∧ |x.2| < ((5 : ℕ) : ℝ) + 1
      norm_num
      exact ⟨by linarith [le_max_left |x.1| |x.2|], by linarith [le_max_right |x.1| |x.2|]⟩
    have hpos5 : 0 < dirichletGreenForm m (r2OpenSquare 5) f₀ :=
      dirichletGreenForm_pos_of_mem hm hsupp ⟨(0, 0), by rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp) (by simp)]; exact one_ne_zero⟩
    have hbdd : BddAbove {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsBoundedOpen Ω ∧ y = dirichletGreenForm m Ω f₀} :=
      ⟨TestFnR2.l2Inner f₀ f₀ / m ^ 2, fun _ ⟨Ω, _, hy⟩ => hy ▸ dirichletGreenForm_le_l2 hm Ω f₀⟩
    exact hpos5.trans_le (le_csSup hbdd ⟨r2OpenSquare 5, isBoundedOpen_r2OpenSquare 5, rfl⟩)
  exact ⟨hS_pos, hG_pos, hphi4.2.2 θ, hgreen.2.2 θ,
    hphi4.1 isBoundedOpen_r2OpenSquare isCofinalRegions_r2OpenSquare,
    hphi4.1 hrotSq_bo (isCofinalRegions_rot2D_r2OpenSquare θ),
    hphi4.1 hdisk_bo isCofinalRegions_euclidOpenDisk,
    hgreen.1 isBoundedOpen_r2OpenSquare isCofinalRegions_r2OpenSquare,
    hgreen.1 hdisk_bo isCofinalRegions_euclidOpenDisk⟩

end

end SymmetryPhysics.QFT2D.Phi42D
