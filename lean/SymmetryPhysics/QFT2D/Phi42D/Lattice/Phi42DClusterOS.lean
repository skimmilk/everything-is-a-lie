/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Phi42DClusterExpansionBase

/-!
# Infinite-Volume 2D Lattice Large-Bare-Mass `φ⁴` Schwinger Functions and OS Reflection Positivity

Constructs the infinite-volume 2D lattice `φ⁴` Schwinger functions in the lattice large-bare-mass
/ small-hopping regime `IsSmallHopping2D a lam β` (`4 * β < a`, arbitrary `lam > 0`) and
establishes their Euclidean symmetries, exponential clustering, and Osterwalder–Schrader reflection
positivity:

1. **Infinite-Volume Monotone Limit (`phi4LatSchwinger`, `tendsto_phi4LatSchwinger`):**
   full-sequence convergence along `symmLatticeBox N N` via `tendsto_of_monotone_bdd_schwinger`
   and `phi4_2d_moment_bound`, exact `ℤ²` translation invariance (`phi4LatSchwinger_translate`),
   exact bond-reflection invariance (`phi4LatSchwinger_reflect`), and infinite-volume connected
   exponential decay (`phi4LatSchwinger_cov_exp_decay`, `phi4LatSchwinger_two_exp_decay`).
2. **Lattice OS Reflection Positivity (`phi4_lattice_reflection_pos`, `phi4LatSchwinger_os_pos`):**
   proved on `symmLatticeBox N N` by expanding the ferromagnetic bond-crossing Boltzmann factor
   `exp (2 * β * ∑_s x_{(-1, s)} x_{(0, s)})` into manifestly nonnegative squares and passing
   `N → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Multi-Indices, Lattice Symmetries, and Infinite-Volume Schwinger Functions -/

/-- Finitely supported multi-index on `ℤ × ℤ`. -/
abbrev LatMultiIdx := (ℤ × ℤ) →₀ ℕ

/-- Total polynomial degree `∑_u α u` of a finitely supported lattice multi-index. -/
def latMultiDeg (α : LatMultiIdx) : ℕ := α.sum fun _ n => n

/-- Bond reflection `θ(t, s) = (-1 - t, s)` across `t = -1/2` on `ℤ × ℤ`. -/
def latReflect (u : ℤ × ℤ) : ℤ × ℤ := (-1 - u.1, u.2)

/-- Bond reflection packaged as an involution equivalence `ℤ × ℤ ≃ ℤ × ℤ`. -/
def latReflectEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  ⟨latReflect, latReflect, fun u => by ext <;> simp [latReflect], fun u => by ext <;> simp [latReflect]⟩

theorem latReflect_injective : Function.Injective latReflect := latReflectEquiv.injective

/-- Lattice translation `u ↦ u + v` as an equivalence `ℤ × ℤ ≃ ℤ × ℤ`. -/
def latTranslateEquiv (v : ℤ × ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  ⟨fun u => (u.1 + v.1, u.2 + v.2), fun u => (u.1 - v.1, u.2 - v.2),
   fun u => by ext <;> simp, fun u => by ext <;> simp⟩

/-- Infinite-volume 2D lattice `φ⁴` Schwinger function along `symmLatticeBox N N`. -/
def phi4LatSchwinger (a lam β : ℝ) (α : LatMultiIdx) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N) α)

theorem l1Dist_latReflect (u v : ℤ × ℤ) : l1Dist (latReflect u) (latReflect v) = l1Dist u v := by
  unfold l1Dist latReflect; rw [show -1 - u.1 - (-1 - v.1) = -(u.1 - v.1) by ring, Int.natAbs_neg]

theorem l1Dist_latTranslate (v u w : ℤ × ℤ) :
    l1Dist (latTranslateEquiv v u) (latTranslateEquiv v w) = l1Dist u w := by
  unfold l1Dist latTranslateEquiv; dsimp
  rw [show u.1 + v.1 - (w.1 + v.1) = u.1 - w.1 by ring, show u.2 + v.2 - (w.2 + v.2) = u.2 - w.2 by ring]

theorem symmLatticeBox_mono : Monotone (fun N : ℕ => symmLatticeBox N N) := fun _ _ hmn _ hu => by
  simp only [symmLatticeBox, Finset.mem_product, Finset.mem_Icc] at hu ⊢; omega

theorem latticeBox_subset_symmLatticeBox (N : ℕ) : latticeBox N ⊆ symmLatticeBox N N := fun _ hu => by
  simp only [latticeBox, symmLatticeBox, Finset.mem_product, Finset.mem_Icc] at hu ⊢; omega

theorem exists_symmLatticeBox_subset (S : Finset (ℤ × ℤ)) : ∃ N : ℕ, S ⊆ symmLatticeBox N N :=
  ⟨S.sup fun u => u.1.natAbs + u.2.natAbs, fun u hu => by
    have hle := Finset.le_sup (f := fun v : ℤ × ℤ => v.1.natAbs + v.2.natAbs) hu
    simp only [symmLatticeBox, Finset.mem_product, Finset.mem_Icc]; omega⟩

private lemma volumeMoment_mapDomain_equiv (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    (f : (ℤ × ℤ) ≃ (ℤ × ℤ)) (hf : ∀ u v, l1Dist (f u) (f v) = l1Dist u v)
    (Λ : Finset (ℤ × ℤ)) (α : LatMultiIdx) :
    volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (Λ.map f.toEmbedding) (α.mapDomain f) =
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hJ : ∀ u v, nnCoupling β (f u) (f v) = nnCoupling β u v := fun u v => by
    rw [nnCoupling_eq_ite_l1Dist, nnCoupling_eq_ite_l1Dist, hf u v]
  have hfn : (fun u : ℤ × ℤ => (α.mapDomain f) u) = (fun u => α u) ∘ f.symm := funext fun u => by
    simp only [Function.comp_apply]; conv_lhs => rw [← f.apply_symm_apply u]
    exact Finsupp.mapDomain_apply f.injective _ _
  simpa only [hfn] using volumeMoment_map_equiv (phi4SiteMeasure a lam) f hJ Λ (fun u => α u)
    (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _)

private lemma sum_coe_eq_latMultiDeg {α : LatMultiIdx} {Λ : Finset (ℤ × ℤ)} (hΛ : α.support ⊆ Λ) :
    ∑ u : ↥Λ, α u.1 = latMultiDeg α := by
  unfold latMultiDeg Finsupp.sum; rw [Finset.sum_coe_sort Λ (fun u => α u)]
  exact (Finset.sum_subset hΛ fun _ _ hu => Finsupp.notMem_support_iff.mp hu).symm

/-- **Full-Sequence Infinite-Volume Convergence (`tendsto_phi4LatSchwinger`):**
in the small-hopping regime `IsSmallHopping2D a lam β`, every finite-volume Schwinger moment
converges along `symmLatticeBox N N` (`N → ∞`) to `phi4LatSchwinger a lam β α`. -/
theorem tendsto_phi4LatSchwinger {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (α : LatMultiIdx) :
    Tendsto (fun N : ℕ => volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β)
        (symmLatticeBox N N) α) atTop (nhds (phi4LatSchwinger a lam β α)) ∧
      0 ≤ phi4LatSchwinger a lam β α ∧
      phi4LatSchwinger a lam β α ≤ momentBound a β (latMultiDeg α) ∧
      ∀ N : ℕ, α.support ⊆ symmLatticeBox N N →
        volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N) α ≤
          phi4LatSchwinger a lam β α := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a h.2.1
  obtain ⟨k₀, hk₀⟩ := exists_symmLatticeBox_subset α.support
  have hM : ∀ N : ℕ, k₀ ≤ N → volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β)
      (symmLatticeBox N N) α ≤ momentBound a β (latMultiDeg α) := fun N hN =>
    (phi4_2d_moment_bound h (symmLatticeBox N N) (latMultiDeg α) (fun u => α u.1)
      (sum_coe_eq_latMultiDeg (hk₀.trans (symmLatticeBox_mono hN)))).2
  obtain ⟨S, ⟨hlim, hS0, hSM, _⟩, _⟩ := tendsto_of_monotone_bdd_schwinger
    (ν := fun _ => phi4SiteMeasure a lam) (fun _ => phi4SiteMeasure_even a h.2.1)
    (nnCoupling_nonneg h.2.2.1) symmLatticeBox_mono
    (fun _ => ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => h.2.1) _)
    (fun _ hu => Finsupp.notMem_support_iff.mp fun hm => hu (hk₀ hm)) hM
  rw [show phi4LatSchwinger a lam β α = S from hlim.limUnder_eq]
  exact ⟨hlim, hS0, hSM, fun N hN => ge_of_tendsto hlim ((eventually_ge_atTop N).mono fun M hNM =>
    ferroMoment_monotone_volume (fun _ => phi4SiteMeasure_even a h.2.1) (nnCoupling_nonneg h.2.2.1)
      (symmLatticeBox_mono hNM) (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => h.2.1) _)
      (fun _ hu => Finsupp.notMem_support_iff.mp fun hm => hu (hN hm)))⟩

theorem phi4LatSchwinger_zero {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    phi4LatSchwinger a lam β 0 = 1 :=
  tendsto_nhds_unique ((tendsto_phi4LatSchwinger h 0).1.congr fun N => latMoment_zero a h.2.1 β (symmLatticeBox N N))
    tendsto_const_nhds

/-- Exact bond-reflection invariance `S^∞(θ α) = S^∞(α)`. -/
theorem phi4LatSchwinger_reflect {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (α : LatMultiIdx) :
    phi4LatSchwinger a lam β (α.mapDomain latReflect) = phi4LatSchwinger a lam β α := by
  have hbox : ∀ N : ℕ, (symmLatticeBox N N).map latReflectEquiv.toEmbedding = symmLatticeBox N N := fun N => by
    ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply, symmLatticeBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨by rintro ⟨v, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; dsimp [latReflectEquiv, latReflect]; omega,
      by rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨latReflect u, ⟨⟨by simp [latReflect]; omega, by simp [latReflect]; omega⟩, h3⟩,
        latReflectEquiv.apply_symm_apply u⟩⟩
  have hseq : ∀ N : ℕ, volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N) (α.mapDomain latReflect) =
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N) α := fun N => by
    have h1 := volumeMoment_mapDomain_equiv a h.2.1 β latReflectEquiv l1Dist_latReflect (symmLatticeBox N N) α
    rwa [hbox N] at h1
  exact tendsto_nhds_unique ((tendsto_phi4LatSchwinger h (α.mapDomain latReflect)).1.congr hseq) (tendsto_phi4LatSchwinger h α).1

/-- Exact `ℤ²` translation invariance `S^∞(τ_v α) = S^∞(α)`. -/
theorem phi4LatSchwinger_translate {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (v : ℤ × ℤ) (α : LatMultiIdx) :
    phi4LatSchwinger a lam β (α.mapDomain (latTranslateEquiv v)) = phi4LatSchwinger a lam β α := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a h.2.1
  have hle : ∀ (w : ℤ × ℤ) (γ : LatMultiIdx),
      phi4LatSchwinger a lam β γ ≤ phi4LatSchwinger a lam β (γ.mapDomain (latTranslateEquiv w)) := fun w γ => by
    let K : ℕ := w.1.natAbs + w.2.natAbs
    obtain ⟨N₀, hN₀⟩ := exists_symmLatticeBox_subset γ.support
    refine le_of_tendsto_of_tendsto (tendsto_phi4LatSchwinger h γ).1
      (((tendsto_phi4LatSchwinger h (γ.mapDomain (latTranslateEquiv w))).1).comp (tendsto_add_atTop_nat K))
      ((eventually_ge_atTop N₀).mono fun N hN => ?_)
    dsimp only [Function.comp_def]
    rw [← volumeMoment_mapDomain_equiv a h.2.1 β (latTranslateEquiv w) (l1Dist_latTranslate w) (symmLatticeBox N N) γ]
    refine ferroMoment_monotone_volume (fun _ => phi4SiteMeasure_even a h.2.1) (nnCoupling_nonneg h.2.2.1) (fun u hu => ?_)
      (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => h.2.1) _) (fun u hu => by
        by_contra hne; rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with ⟨x, hx, rfl⟩
        exact hu (Finset.mem_map.mpr ⟨x, symmLatticeBox_mono hN (hN₀ hx), rfl⟩))
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    simp only [symmLatticeBox, Finset.mem_product, Finset.mem_Icc, Equiv.toEmbedding_apply] at hx ⊢
    change (-(↑(N + K) : ℤ) - 1 ≤ x.1 + w.1 ∧ x.1 + w.1 ≤ ↑(N + K)) ∧ (-(↑(N + K) : ℤ) ≤ x.2 + w.2 ∧ x.2 + w.2 ≤ ↑(N + K)); omega
  have h1 := hle v α; have h2 := hle (-v.1, -v.2) (α.mapDomain (latTranslateEquiv v))
  rw [← Finsupp.mapDomain_comp, show (latTranslateEquiv (-v.1, -v.2) ∘ latTranslateEquiv v) = id by
    ext u <;> simp [latTranslateEquiv], Finsupp.mapDomain_id] at h2; linarith

/-- **Infinite-Volume Multi-Point Connected Exponential Decay (`phi4LatSchwinger_cov_exp_decay`):**
for `IsSmallHopping2D a lam β`, any `α, γ : LatMultiIdx`, and `D : ℕ` separating their supports:
`0 ≤ S^∞(α + γ) - S^∞(α) S^∞(γ) ≤ covDecayConst a β (deg α) (deg γ) * (4 β / a) ^ D`. -/
theorem phi4LatSchwinger_cov_exp_decay {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (α γ : LatMultiIdx) (D : ℕ) (hsep : ∀ u ∈ α.support, ∀ v ∈ γ.support, D ≤ l1Dist u v) :
    0 ≤ phi4LatSchwinger a lam β (α + γ) - phi4LatSchwinger a lam β α * phi4LatSchwinger a lam β γ ∧
      phi4LatSchwinger a lam β (α + γ) - phi4LatSchwinger a lam β α * phi4LatSchwinger a lam β γ ≤
        covDecayConst a β (latMultiDeg α) (latMultiDeg γ) * (smallHoppingRatio a β) ^ D := by
  obtain ⟨N₀, hN₀⟩ := exists_symmLatticeBox_subset (α.support ∪ γ.support)
  have hlim : Tendsto (fun N : ℕ => clusterLatCov a lam β (symmLatticeBox N N) (fun u => α u.1) (fun u => γ u.1))
      atTop (nhds (phi4LatSchwinger a lam β (α + γ) - phi4LatSchwinger a lam β α * phi4LatSchwinger a lam β γ)) :=
    ((tendsto_phi4LatSchwinger h (α + γ)).1).sub
      (((tendsto_phi4LatSchwinger h α).1).mul (tendsto_phi4LatSchwinger h γ).1)
  refine ⟨ge_of_tendsto hlim (Eventually.of_forall fun N => clusterLatCov_nonneg a h.2.1 h.2.2.1 _ _ _),
    le_of_tendsto hlim ((eventually_ge_atTop N₀).mono fun N hN => ?_)⟩
  have hdegα := sum_coe_eq_latMultiDeg (Finset.subset_union_left.trans (hN₀.trans (symmLatticeBox_mono hN)))
  have hdegγ := sum_coe_eq_latMultiDeg (Finset.subset_union_right.trans (hN₀.trans (symmLatticeBox_mono hN)))
  have hbd := (phi4_2d_lattice_small_hopping_cov_exp_decay h (symmLatticeBox N N) (latMultiDeg α)
    (fun u => α u.1) (fun u => γ u.1) D hdegα
    (fun u v hu hv => hsep u.1 (Finsupp.mem_support_iff.mpr hu) v.1 (Finsupp.mem_support_iff.mpr hv))).2
  rwa [hdegγ] at hbd

/-- Infinite-volume 2-point exponential decay:
`0 ≤ S^∞(δ_i + δ_j) ≤ (2 * a - 8 * β)⁻¹ * (4 * β / a) ^ ‖i - j‖₁`. -/
theorem phi4LatSchwinger_two_exp_decay {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (i j : ℤ × ℤ) :
    0 ≤ phi4LatSchwinger a lam β (Finsupp.single i 1 + Finsupp.single j 1) ∧
      phi4LatSchwinger a lam β (Finsupp.single i 1 + Finsupp.single j 1) ≤
        (2 * a - 8 * β)⁻¹ * (smallHoppingRatio a β) ^ (l1Dist i j) := by
  obtain ⟨N₀, hN₀⟩ := exists_symmLatticeBox_subset ({i, j} : Finset (ℤ × ℤ))
  refine ⟨(tendsto_phi4LatSchwinger h _).2.1,
    le_of_tendsto (tendsto_phi4LatSchwinger h _).1 ((eventually_ge_atTop N₀).mono fun N hN => ?_)⟩
  have hi : i ∈ symmLatticeBox N N := symmLatticeBox_mono hN (hN₀ (Finset.mem_insert_self i {j}))
  have hj : j ∈ symmLatticeBox N N :=
    symmLatticeBox_mono hN (hN₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have heq : (fun u : ℤ × ℤ => ((Finsupp.single i 1 + Finsupp.single j 1 : LatMultiIdx) : ℤ × ℤ → ℕ) u) =
      (Pi.single i 1 + Pi.single j 1 : ℤ × ℤ → ℕ) := by
    ext u; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Pi.single_apply]
    by_cases h1 : i = u <;> by_cases h2 : j = u <;> simp [h1, h2, eq_comm]
  have hbd := (phi4_2d_lattice_small_hopping_exp_decay h (symmLatticeBox N N) hi hj).2
  simpa only [volumeMoment, heq] using hbd

/-! ### 2. Lattice OS Reflection Positivity on `symmLatticeBox N N` and Infinite Volume -/

/-- Positive-time half-box `[0, N] × [-N, N] ⊆ symmLatticeBox N N`. -/
def posHalfBox (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))

private lemma sum_mul_sum_mul {α : Type*} (S : Finset α) (f g : α → ℝ) (K : ℝ) :
    (∑ a ∈ S, f a) * (∑ b ∈ S, g b) * K = ∑ a ∈ S, ∑ b ∈ S, f a * g b * K := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.sum_mul]

private def evalLatPoly {ι : Type*} [Fintype ι] (P : (ι → ℕ) →₀ ℝ) (x : ι → ℝ) : ℝ :=
  P.sum fun α w => w * monomial α x

private lemma integrable_evalLatPoly_sq_cross {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ} {c : ι → ℝ}
    (hcross_int : ∀ (α γ : ι → ℕ) (n : ℕ), Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (monomial α p.1 * ferroWeight J p.1) * (monomial γ p.2 * ferroWeight J p.2) *
        (∑ u : ι, c u * p.1 u * p.2 u) ^ n) ((Measure.pi ν).prod (Measure.pi ν)))
    (Q : (ι → ℕ) →₀ ℝ) (n : ℕ) (k : ℝ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => k * ((evalLatPoly Q p.1 * ferroWeight J p.1) *
      (evalLatPoly Q p.2 * ferroWeight J p.2) * (∑ u : ι, c u * p.1 u * p.2 u) ^ n))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hrew : (fun p : (ι → ℝ) × (ι → ℝ) => k * ((evalLatPoly Q p.1 * ferroWeight J p.1) *
      (evalLatPoly Q p.2 * ferroWeight J p.2) * (∑ u : ι, c u * p.1 u * p.2 u) ^ n)) =
      fun p => ∑ α ∈ Q.support, ∑ γ ∈ Q.support, (k * Q α * Q γ) *
        ((monomial α p.1 * ferroWeight J p.1) * (monomial γ p.2 * ferroWeight J p.2) *
          (∑ u : ι, c u * p.1 u * p.2 u) ^ n) := funext fun p => by
    unfold evalLatPoly Finsupp.sum
    rw [show k * ((∑ α ∈ Q.support, Q α * monomial α p.1) * ferroWeight J p.1 *
        ((∑ γ ∈ Q.support, Q γ * monomial γ p.2) * ferroWeight J p.2) * (∑ u : ι, c u * p.1 u * p.2 u) ^ n) =
        (∑ α ∈ Q.support, Q α * monomial α p.1) * (∑ γ ∈ Q.support, Q γ * monomial γ p.2) *
        (k * ferroWeight J p.1 * ferroWeight J p.2 * (∑ u : ι, c u * p.1 u * p.2 u) ^ n) by ring,
      sum_mul_sum_mul]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
  rw [hrew]
  exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun γ _ => (hcross_int α γ n).const_mul _

private lemma integral_sq_cross_pow_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {J : ι → ι → ℝ} {c : ι → ℝ} (hc : ∀ u, 0 ≤ c u)
    (hcross_int : ∀ (α γ : ι → ℕ) (n : ℕ), Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (monomial α p.1 * ferroWeight J p.1) * (monomial γ p.2 * ferroWeight J p.2) *
        (∑ u : ι, c u * p.1 u * p.2 u) ^ n) ((Measure.pi ν).prod (Measure.pi ν))) :
    ∀ (n : ℕ) (P : (ι → ℕ) →₀ ℝ), 0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
      (evalLatPoly P p.1 * ferroWeight J p.1) * (evalLatPoly P p.2 * ferroWeight J p.2) *
        (∑ u : ι, c u * p.1 u * p.2 u) ^ n ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  classical
  intro n; induction n with
  | zero =>
      intro P; simp only [pow_zero, mul_one]
      rw [integral_prod_mul (f := fun x => evalLatPoly P x * ferroWeight J x)
        (g := fun x => evalLatPoly P x * ferroWeight J x)]
      exact mul_self_nonneg _
  | succ n ih =>
      intro P
      have hexp : (fun p : (ι → ℝ) × (ι → ℝ) =>
          (evalLatPoly P p.1 * ferroWeight J p.1) * (evalLatPoly P p.2 * ferroWeight J p.2) *
            (∑ u : ι, c u * p.1 u * p.2 u) ^ (n + 1)) =
          fun p => ∑ u : ι, c u * ((evalLatPoly (P.mapDomain fun α : ι → ℕ => α + Pi.single u 1) p.1 * ferroWeight J p.1) *
            (evalLatPoly (P.mapDomain fun α : ι → ℕ => α + Pi.single u 1) p.2 * ferroWeight J p.2) *
            (∑ v : ι, c v * p.1 v * p.2 v) ^ n) := funext fun p => by
        rw [pow_succ', ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmap : ∀ x : ι → ℝ, evalLatPoly (P.mapDomain fun α : ι → ℕ => α + Pi.single u 1) x = evalLatPoly P x * x u := fun x => by
          have h1 : evalLatPoly (P.mapDomain fun α : ι → ℕ => α + Pi.single u 1) x =
              P.sum (fun α w => w * monomial (α + Pi.single u 1) x) :=
            Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ a b => add_mul a b _)
          rw [h1]; unfold evalLatPoly Finsupp.sum; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ => by dsimp only; rw [monomial_add, monomial_single_one]; ring
        rw [hmap p.1, hmap p.2]; ring
      rw [hexp, integral_finsetSum _ fun u _ => integrable_evalLatPoly_sq_cross hcross_int _ n (c u)]
      exact Finset.sum_nonneg fun u _ => by rw [integral_const_mul]; exact mul_nonneg (hc u) (ih _)

private lemma integral_sq_exp_cross_nonneg {ι : Type*} [Fintype ι]
    (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    (J : ι → ι → ℝ) {c : ι → ℝ} (hc0 : ∀ u, 0 ≤ c u) (hc2 : ∀ u, c u ≤ 2 * β)
    (Q : (ι → ℕ) →₀ ℝ) :
    let ν : ι → Measure ℝ := fun _ => phi4SiteMeasure a lam
    0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
      (evalLatPoly Q p.1 * ferroWeight J p.1) * (evalLatPoly Q p.2 * ferroWeight J p.2) *
      Real.exp (∑ u : ι, c u * p.1 u * p.2 u) ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  intro ν
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hcont_c : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => ∑ u : ι, c u * p.1 u * p.2 u) :=
    continuous_finsetSum _ fun u _ =>
      (continuous_const.mul ((continuous_apply u).comp continuous_fst)).mul ((continuous_apply u).comp continuous_snd)
  have hdom : ∀ (α γ : ι → ℕ), Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      |monomial α p.1| * |monomial γ p.2| * ferroWeight J p.1 * ferroWeight J p.2 *
        Real.exp |∑ u : ι, c u * p.1 u * p.2 u|) ((Measure.pi ν).prod (Measure.pi ν)) := fun α γ => by
    have hint1 : ∀ δ : ι → ℕ, Integrable (fun x : ι → ℝ =>
        |monomial δ x| * Real.exp (∑ u : ι, (couplingRowSum J u + β) * (x u) ^ 2)) (Measure.pi ν) := fun δ => by
      have heq : (fun x : ι → ℝ => |monomial δ x| * Real.exp (∑ u : ι, (couplingRowSum J u + β) * (x u) ^ 2)) =
          fun x => ∏ u : ι, (|x u| ^ (δ u) * Real.exp ((couplingRowSum J u + β) * (x u) ^ 2)) := funext fun x => by
        rw [monomial, Finset.abs_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun u _ => by rw [abs_pow]
      rw [heq]; exact Integrable.fintype_prod fun u =>
        integrable_abs_pow_mul_exp_sq (by linarith : couplingRowSum J u + β < couplingRowSum J u + β + 1)
          (phi4SiteMeasure_integrable_exp_sq a hlam _) (δ u)
    have hcont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => |monomial α p.1| * |monomial γ p.2| *
        ferroWeight J p.1 * ferroWeight J p.2 * Real.exp |∑ u : ι, c u * p.1 u * p.2 u|) :=
      (((((continuous_monomial α).comp continuous_fst).abs.mul (((continuous_monomial γ).comp continuous_snd).abs)).mul
        ((continuous_ferroWeight J).comp continuous_fst)).mul
        ((continuous_ferroWeight J).comp continuous_snd)).mul (Real.continuous_exp.comp hcont_c.abs)
    refine ((hint1 α).mul_prod (hint1 γ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := (ferroWeight_pos J p.1).le; have := (ferroWeight_pos J p.2).le; positivity)]
    have hcr : |∑ u : ι, c u * p.1 u * p.2 u| ≤ ∑ u : ι, (β * (p.1 u) ^ 2 + β * (p.2 u) ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hc0 u)]
        have hab : |p.1 u| * |p.2 u| ≤ ((p.1 u) ^ 2 + (p.2 u) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|p.1 u| - |p.2 u|), sq_abs (p.1 u), sq_abs (p.2 u)]
        nlinarith [hc2 u, mul_nonneg (abs_nonneg (p.1 u)) (abs_nonneg (p.2 u))])
    have hexp_le : ferroWeight J p.1 * ferroWeight J p.2 * Real.exp |∑ u : ι, c u * p.1 u * p.2 u| ≤
        Real.exp (∑ u : ι, (couplingRowSum J u + β) * (p.1 u) ^ 2) *
        Real.exp (∑ u : ι, (couplingRowSum J u + β) * (p.2 u) ^ 2) := by
      unfold ferroWeight; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (le_abs_self _).trans (abs_pairEnergy_le J p.1)
      have h2 := (le_abs_self _).trans (abs_pairEnergy_le J p.2)
      have hsum : (∑ u : ι, (couplingRowSum J u + β) * (p.1 u) ^ 2) + (∑ u : ι, (couplingRowSum J u + β) * (p.2 u) ^ 2) =
          (∑ u : ι, couplingRowSum J u * (p.1 u) ^ 2) + (∑ u : ι, couplingRowSum J u * (p.2 u) ^ 2) +
          ∑ u : ι, (β * (p.1 u) ^ 2 + β * (p.2 u) ^ 2) := by simp_rw [add_mul, Finset.sum_add_distrib]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg (monomial α p.1)) (abs_nonneg (monomial γ p.2)))
    linarith
  have hcross_int : ∀ (α γ : ι → ℕ) (n : ℕ), Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (monomial α p.1 * ferroWeight J p.1) * (monomial γ p.2 * ferroWeight J p.2) *
        (∑ u : ι, c u * p.1 u * p.2 u) ^ n) ((Measure.pi ν).prod (Measure.pi ν)) := fun α γ n => by
    have hcont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => (monomial α p.1 * ferroWeight J p.1) *
        (monomial γ p.2 * ferroWeight J p.2) * (∑ u : ι, c u * p.1 u * p.2 u) ^ n) :=
      ((((continuous_monomial α).comp continuous_fst).mul ((continuous_ferroWeight J).comp continuous_fst)).mul
        (((continuous_monomial γ).comp continuous_snd).mul ((continuous_ferroWeight J).comp continuous_snd))).mul (hcont_c.pow n)
    refine ((hdom α γ).const_mul (n.factorial : ℝ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (ferroWeight_pos J p.1), abs_of_pos (ferroWeight_pos J p.2)]
    have hpow : |∑ u : ι, c u * p.1 u * p.2 u| ^ n ≤ (n.factorial : ℝ) * Real.exp |∑ u : ι, c u * p.1 u * p.2 u| := by
      have hle := (Finset.single_le_sum (f := fun k => |∑ u : ι, c u * p.1 u * p.2 u| ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (Real.sum_le_exp_of_nonneg (abs_nonneg _) (n + 1))
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hle
    exact (mul_le_mul_of_nonneg_left hpow (by have := (ferroWeight_pos J p.1).le; have := (ferroWeight_pos J p.2).le; positivity)).trans_eq (by ring)
  let G : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ := fun M p =>
    (evalLatPoly Q p.1 * ferroWeight J p.1) * (evalLatPoly Q p.2 * ferroWeight J p.2) *
    ∑ n ∈ Finset.range M, (∑ u : ι, c u * p.1 u * p.2 u) ^ n / (n.factorial : ℝ)
  let bound : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => ∑ α ∈ Q.support, ∑ γ ∈ Q.support, (|Q α| * |Q γ|) *
      (|monomial α p.1| * |monomial γ p.2| * ferroWeight J p.1 * ferroWeight J p.2 * Real.exp |∑ u : ι, c u * p.1 u * p.2 u|)
  have hG_lim : Tendsto (fun M => ∫ p, G M p ∂((Measure.pi ν).prod (Measure.pi ν))) atTop
      (nhds (∫ p, (evalLatPoly Q p.1 * ferroWeight J p.1) * (evalLatPoly Q p.2 * ferroWeight J p.2) *
        Real.exp (∑ u : ι, c u * p.1 u * p.2 u) ∂((Measure.pi ν).prod (Measure.pi ν)))) := by
    refine tendsto_integral_of_dominated_convergence bound (fun M => ?_)
      (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun γ _ => (hdom α γ).const_mul _)
      (fun M => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => (tendsto_sum_range_div_factorial_exp _).const_mul _)
    · dsimp only [G]; unfold evalLatPoly Finsupp.sum
      exact (((continuous_finsetSum _ fun α _ => continuous_const.mul ((continuous_monomial α).comp continuous_fst)).mul
        ((continuous_ferroWeight J).comp continuous_fst)).mul
        ((continuous_finsetSum _ fun α _ => continuous_const.mul ((continuous_monomial α).comp continuous_snd)).mul
          ((continuous_ferroWeight J).comp continuous_snd))).mul
        (continuous_finsetSum _ fun n _ => (hcont_c.pow n).div_const _) |>.aestronglyMeasurable
    · dsimp only [G, bound]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (ferroWeight_pos J p.1), abs_of_pos (ferroWeight_pos J p.2)]
      have hsum_le : |∑ n ∈ Finset.range M, (∑ u : ι, c u * p.1 u * p.2 u) ^ n / (n.factorial : ℝ)| ≤
          Real.exp |∑ u : ι, c u * p.1 u * p.2 u| :=
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n _ => by
          rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)])).trans
          (Real.sum_le_exp_of_nonneg (abs_nonneg _) M)
      have hQ : ∀ x, |evalLatPoly Q x| ≤ ∑ α ∈ Q.support, |Q α| * |monomial α x| := fun x =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => by rw [abs_mul])
      have hfp1 := (ferroWeight_pos J p.1).le; have hfp2 := (ferroWeight_pos J p.2).le
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (hQ p.1) (hQ p.2) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg hfp1 hfp2))
        hsum_le (abs_nonneg _) (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg hfp1 hfp2))
      refine (show _ ≤ (∑ α ∈ Q.support, |Q α| * |monomial α p.1|) * (∑ γ ∈ Q.support, |Q γ| * |monomial γ p.2|) *
          (ferroWeight J p.1 * ferroWeight J p.2 * Real.exp |∑ u : ι, c u * p.1 u * p.2 u|) by linarith).trans_eq ?_
      rw [sum_mul_sum_mul]; exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
  refine ge_of_tendsto hG_lim (Eventually.of_forall fun M => ?_)
  have hrew : (fun p => G M p) = fun p => ∑ n ∈ Finset.range M, (n.factorial : ℝ)⁻¹ *
      ((evalLatPoly Q p.1 * ferroWeight J p.1) * (evalLatPoly Q p.2 * ferroWeight J p.2) *
       (∑ u : ι, c u * p.1 u * p.2 u) ^ n) := funext fun p => by
    dsimp only [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hrew, integral_finsetSum _ fun n _ => integrable_evalLatPoly_sq_cross hcross_int Q n (n.factorial : ℝ)⁻¹]
  exact Finset.sum_nonneg fun n _ => by
    rw [integral_const_mul]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_sq_cross_pow_nonneg hc0 hcross_int n Q)

/-- **Finite-Volume Lattice OS Reflection Positivity (`phi4_lattice_reflection_pos`):**
for every `N`, `a`, `lam > 0`, `β ≥ 0`, and any finite real linear combination `P : LatMultiIdx →₀ ℝ`
of positive-time monomials supported in `posHalfBox N`,
`0 ≤ ∑_{α, γ} P α * P γ * ⟨x^{θ α + γ}⟩_{symmLatticeBox N N}`. -/
theorem phi4_lattice_reflection_pos (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (P : LatMultiIdx →₀ ℝ) (hP : ∀ α ∈ P.support, α.support ⊆ posHalfBox N) :
    0 ≤ P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N)
        (α.mapDomain latReflect + γ) := by
  classical
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  let Λ := symmLatticeBox N N; let Λp := posHalfBox N
  let ν : ↥Λ → Measure ℝ := fun _ => phi4SiteMeasure a lam
  let J : ↥Λ → ↥Λ → ℝ := fun u v => nnCoupling β u.1 v.1
  let νp : ↥Λp → Measure ℝ := fun _ => phi4SiteMeasure a lam
  let Jp : ↥Λp → ↥Λp → ℝ := fun u v => nnCoupling β u.1 v.1
  have hν_int : FerroIntegrable ν J := ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) J
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ => ℝ) (fun u : ↥Λ => u.1.1 < 0)
  let eNeg : {u : ↥Λ // u.1.1 < 0} ≃ ↥Λp :=
    ⟨fun u => ⟨latReflect u.1.1, by have hm := u.1.2; have := u.2; simp only [Λ, Λp, symmLatticeBox, posHalfBox, Finset.mem_product, Finset.mem_Icc, latReflect] at hm ⊢; omega⟩,
     fun v => ⟨⟨latReflect v.1, by have hm := v.2; simp only [Λ, Λp, symmLatticeBox, posHalfBox, Finset.mem_product, Finset.mem_Icc, latReflect] at hm ⊢; omega⟩,
        by have hm := v.2; simp only [Λp, posHalfBox, Finset.mem_product, Finset.mem_Icc, latReflect] at hm ⊢; omega⟩,
     fun u => Subtype.ext (Subtype.ext (latReflectEquiv.symm_apply_apply u.1.1)), fun v => Subtype.ext (latReflectEquiv.apply_symm_apply v.1)⟩
  let ePos : {u : ↥Λ // ¬ u.1.1 < 0} ≃ ↥Λp :=
    ⟨fun u => ⟨u.1.1, by have hm := u.1.2; have := u.2; simp only [Λ, Λp, symmLatticeBox, posHalfBox, Finset.mem_product, Finset.mem_Icc] at hm ⊢; omega⟩,
     fun v => ⟨⟨v.1, by have hm := v.2; simp only [Λ, Λp, symmLatticeBox, posHalfBox, Finset.mem_product, Finset.mem_Icc] at hm ⊢; omega⟩,
        by have hm := v.2; simp only [Λp, posHalfBox, Finset.mem_product, Finset.mem_Icc] at hm ⊢; omega⟩,
     fun _ => rfl, fun _ => rfl⟩
  let e : (↥Λ → ℝ) ≃ᵐ (↥Λp → ℝ) × (↥Λp → ℝ) :=
    e1.trans ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eNeg).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => ℝ) ePos))
  have hmp : MeasurePreserving e (Measure.pi ν) ((Measure.pi νp).prod (Measure.pi νp)) :=
    ((measurePreserving_piCongrLeft (fun _ : ↥Λp => phi4SiteMeasure a lam) eNeg).prod
      (measurePreserving_piCongrLeft (fun _ : ↥Λp => phi4SiteMeasure a lam) ePos)).comp
      (measurePreserving_piEquivPiSubtypeProd ν (fun u : ↥Λ => u.1.1 < 0))
  have he_symm_neg : ∀ (p : (↥Λp → ℝ) × (↥Λp → ℝ)) (u : ↥Λ) (hu : u.1.1 < 0), e.symm p u = p.1 (eNeg ⟨u, hu⟩) := fun p u hu => by
    change e1.symm ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eNeg).symm p.1, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) ePos).symm p.2) u = _
    simp [e1, hu, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  have he_symm_pos : ∀ (p : (↥Λp → ℝ) × (↥Λp → ℝ)) (u : ↥Λ) (hu : ¬ u.1.1 < 0), e.symm p u = p.2 (ePos ⟨u, hu⟩) := fun p u hu => by
    change e1.symm ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eNeg).symm p.1, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) ePos).symm p.2) u = _
    simp [e1, hu, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  let c : ↥Λp → ℝ := fun u => if u.1.1 = 0 then 2 * β else 0
  have hE_split : ∀ p : (↥Λp → ℝ) × (↥Λp → ℝ),
      pairEnergy J (e.symm p) = pairEnergy Jp p.1 + pairEnergy Jp p.2 + ∑ u : ↥Λp, c u * p.1 u * p.2 u := fun p => by
    unfold pairEnergy
    have hsplit : ∀ f : ↥Λ → ℝ, ∑ u : ↥Λ, f u = (∑ u : ↥Λp, f (eNeg.symm u).1) + (∑ u : ↥Λp, f (ePos.symm u).1) := fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ↥Λ => u.1.1 < 0)]; congr 1
      · rw [Finset.sum_subtype (p := fun u : ↥Λ => u.1.1 < 0) (Finset.univ.filter fun u : ↥Λ => u.1.1 < 0) (fun _ => by simp)]
        exact (eNeg.symm.sum_comp fun u => f u.1).symm
      · rw [Finset.sum_subtype (p := fun u : ↥Λ => ¬ u.1.1 < 0) (Finset.univ.filter fun u : ↥Λ => ¬ u.1.1 < 0) (fun _ => by simp)]
        exact (ePos.symm.sum_comp fun u => f u.1).symm
    rw [hsplit]; simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h11 : ∑ u : ↥Λp, ∑ v : ↥Λp, J (eNeg.symm u).1 (eNeg.symm v).1 * e.symm p (eNeg.symm u).1 * e.symm p (eNeg.symm v).1 =
        ∑ u : ↥Λp, ∑ v : ↥Λp, Jp u v * p.1 u * p.1 v :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [he_symm_neg p _ (eNeg.symm u).2, he_symm_neg p _ (eNeg.symm v).2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only [J, Jp]; rw [nnCoupling_eq_ite_l1Dist, nnCoupling_eq_ite_l1Dist]
        change (if l1Dist (latReflect u.1) (latReflect v.1) = 1 then β else 0) * p.1 u * p.1 v = _; rw [l1Dist_latReflect]
    have h22 : ∑ u : ↥Λp, ∑ v : ↥Λp, J (ePos.symm u).1 (ePos.symm v).1 * e.symm p (ePos.symm u).1 * e.symm p (ePos.symm v).1 =
        ∑ u : ↥Λp, ∑ v : ↥Λp, Jp u v * p.2 u * p.2 v :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [he_symm_pos p _ (ePos.symm u).2, he_symm_pos p _ (ePos.symm v).2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    have hcross_eq : ∀ u v : ↥Λp, J (eNeg.symm u).1 (ePos.symm v).1 = if u = v ∧ u.1.1 = 0 then β else 0 := fun u v => by
      dsimp only [J]; rw [nnCoupling_eq_ite_l1Dist]
      change (if l1Dist (latReflect u.1) v.1 = 1 then β else 0) = _
      have hu0 : 0 ≤ u.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp u.2).1).1
      have hv0 : 0 ≤ v.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp v.2).1).1
      have hiff : l1Dist (latReflect u.1) v.1 = 1 ↔ u = v ∧ u.1.1 = 0 := by
        unfold l1Dist latReflect; constructor
        · intro h1; have hx : (-1 - u.1.1 - v.1.1).natAbs = (u.1.1 + v.1.1 + 1).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
          exact ⟨Subtype.ext (Prod.ext (by omega) (by omega)), by omega⟩
        · rintro ⟨rfl, hu1⟩; rw [hu1]; simp
      by_cases hcnd : u = v ∧ u.1.1 = 0
      · rw [if_pos (hiff.mpr hcnd), if_pos hcnd]
      · rw [if_neg (mt hiff.mp hcnd), if_neg hcnd]
    have h12 : ∑ u : ↥Λp, ∑ v : ↥Λp, J (eNeg.symm u).1 (ePos.symm v).1 * e.symm p (eNeg.symm u).1 * e.symm p (ePos.symm v).1 =
        ∑ u : ↥Λp, (if u.1.1 = 0 then β else 0) * p.1 u * p.2 u :=
      Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single u (fun v _ hvu => by rw [hcross_eq u v, if_neg (fun h => hvu h.1.symm)]; simp)
          (fun hu => absurd (Finset.mem_univ u) hu), he_symm_neg p _ (eNeg.symm u).2, he_symm_pos p _ (ePos.symm u).2,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, hcross_eq u u]; simp
    have h21 : ∑ u : ↥Λp, ∑ v : ↥Λp, J (ePos.symm u).1 (eNeg.symm v).1 * e.symm p (ePos.symm u).1 * e.symm p (eNeg.symm v).1 =
        ∑ u : ↥Λp, (if u.1.1 = 0 then β else 0) * p.1 u * p.2 u := by
      rw [Finset.sum_comm, ← h12]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [show J (ePos.symm v).1 (eNeg.symm u).1 = J (eNeg.symm u).1 (ePos.symm v).1 from nnCoupling_symm β _ _]; ring
    have h2c : (∑ u : ↥Λp, (if u.1.1 = 0 then β else 0) * p.1 u * p.2 u) +
        (∑ u : ↥Λp, (if u.1.1 = 0 then β else 0) * p.1 u * p.2 u) = ∑ u : ↥Λp, c u * p.1 u * p.2 u := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by dsimp only [c]; split_ifs <;> ring
    rw [h11, h22, h12, h21]; linarith
  let Q : (↥Λp → ℕ) →₀ ℝ := P.mapDomain (fun α u => α u.1)
  have hQ_eval : ∀ x : ↥Λp → ℝ, evalLatPoly Q x = P.sum (fun α w => w * monomial (fun u : ↥Λp => α u.1) x) := fun x =>
    Finsupp.sum_mapDomain_index (h := fun α w => w * monomial α x) (fun _ => zero_mul _) (fun _ a b => add_mul a b _)
  have hM_refl : ∀ α ∈ P.support, ∀ p : (↥Λp → ℝ) × (↥Λp → ℝ),
      monomial (fun u : ↥Λ => (α.mapDomain latReflect) u.1) (e.symm p) = monomial (fun u : ↥Λp => α u.1) p.1 := fun α hα p => by
    unfold monomial; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : ↥Λ => u.1.1 < 0)]
    have hpos1 : ∏ u ∈ Finset.univ.filter (fun u : ↥Λ => ¬ u.1.1 < 0), (e.symm p u) ^ ((α.mapDomain latReflect) u.1) = 1 :=
      Finset.prod_eq_one fun u hu => by
        rw [show (α.mapDomain latReflect) u.1 = 0 by
          rw [show u.1 = latReflect (latReflect u.1) from (latReflectEquiv.apply_symm_apply u.1).symm,
            Finsupp.mapDomain_apply latReflect_injective]
          exact Finsupp.notMem_support_iff.mp fun hm => by
            have hmem := hP α hα hm; have hge := (Finset.mem_filter.mp hu).2
            simp only [posHalfBox, Finset.mem_product, Finset.mem_Icc, latReflect] at hmem; omega, pow_zero]
    rw [hpos1, mul_one, Finset.prod_subtype (p := fun u : ↥Λ => u.1.1 < 0)
        (Finset.univ.filter fun u : ↥Λ => u.1.1 < 0) (fun _ => by simp), ← eNeg.symm.prod_comp]
    exact Finset.prod_congr rfl fun u _ => by
      dsimp only; rw [he_symm_neg p _ (eNeg.symm u).2, Equiv.apply_symm_apply]
      change (p.1 u) ^ ((α.mapDomain latReflect) (latReflect u.1)) = _
      rw [Finsupp.mapDomain_apply latReflect_injective]
  have hM_pos : ∀ α ∈ P.support, ∀ p : (↥Λp → ℝ) × (↥Λp → ℝ),
      monomial (fun u : ↥Λ => α u.1) (e.symm p) = monomial (fun u : ↥Λp => α u.1) p.2 := fun α hα p => by
    unfold monomial; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : ↥Λ => u.1.1 < 0)]
    have hneg1 : ∏ u ∈ Finset.univ.filter (fun u : ↥Λ => u.1.1 < 0), (e.symm p u) ^ (α u.1) = 1 :=
      Finset.prod_eq_one fun u hu => by
        rw [Finsupp.notMem_support_iff.mp fun hm => by
          have hmem := hP α hα hm; have hlt := (Finset.mem_filter.mp hu).2
          simp only [posHalfBox, Finset.mem_product, Finset.mem_Icc] at hmem; omega, pow_zero]
    rw [hneg1, one_mul, Finset.prod_subtype (p := fun u : ↥Λ => ¬ u.1.1 < 0)
        (Finset.univ.filter fun u : ↥Λ => ¬ u.1.1 < 0) (fun _ => by simp), ← ePos.symm.prod_comp]
    exact Finset.prod_congr rfl fun u _ => by
      dsimp only; rw [he_symm_pos p _ (ePos.symm u).2, Equiv.apply_symm_apply]; rfl
  have hUnnorm_nn := integral_sq_exp_cross_nonneg a hlam hβ Jp (c := c)
    (fun u => by dsimp only [c]; split_ifs <;> linarith) (fun u => by dsimp only [c]; split_ifs <;> linarith) Q
  have hpull : ∫ p : (↥Λp → ℝ) × (↥Λp → ℝ), (evalLatPoly Q p.1 * ferroWeight Jp p.1) *
      (evalLatPoly Q p.2 * ferroWeight Jp p.2) * Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u)
      ∂((Measure.pi νp).prod (Measure.pi νp)) =
      ∑ α ∈ P.support, ∑ γ ∈ P.support, (P α * P γ) *
        ferroUnnormExpect ν J (monomial (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1)) := by
    have hrew : (fun p : (↥Λp → ℝ) × (↥Λp → ℝ) => (evalLatPoly Q p.1 * ferroWeight Jp p.1) *
        (evalLatPoly Q p.2 * ferroWeight Jp p.2) * Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u)) =
        fun p => ∑ α ∈ P.support, ∑ γ ∈ P.support, (P α * P γ) *
          (monomial (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) (e.symm p) * ferroWeight J (e.symm p)) := funext fun p => by
      rw [hQ_eval p.1, hQ_eval p.2]; unfold Finsupp.sum
      rw [show (∑ α ∈ P.support, P α * monomial (fun u : ↥Λp => α u.1) p.1) * ferroWeight Jp p.1 *
          ((∑ γ ∈ P.support, P γ * monomial (fun u : ↥Λp => γ u.1) p.2) * ferroWeight Jp p.2) *
          Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u) =
          (∑ α ∈ P.support, P α * monomial (fun u : ↥Λp => α u.1) p.1) *
          (∑ γ ∈ P.support, P γ * monomial (fun u : ↥Λp => γ u.1) p.2) *
          (ferroWeight Jp p.1 * ferroWeight Jp p.2 * Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u)) by ring, sum_mul_sum_mul]
      refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun γ hγ => ?_
      have hm1 : monomial (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) (e.symm p) =
          monomial (fun u : ↥Λp => α u.1) p.1 * monomial (fun u : ↥Λp => γ u.1) p.2 := by
        rw [show (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) =
            (fun u : ↥Λ => (α.mapDomain latReflect) u.1) + (fun u : ↥Λ => γ u.1) from rfl,
          monomial_add, hM_refl α hα p, hM_pos γ hγ p]
      have hw : ferroWeight J (e.symm p) = ferroWeight Jp p.1 * ferroWeight Jp p.2 *
          Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u) := by unfold ferroWeight; rw [hE_split p, Real.exp_add, Real.exp_add]
      rw [hm1, hw]; ring
    have hint_ag : ∀ α γ : LatMultiIdx, Integrable (fun p : (↥Λp → ℝ) × (↥Λp → ℝ) =>
        (P α * P γ) * (monomial (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) (e.symm p) *
          ferroWeight J (e.symm p))) ((Measure.pi νp).prod (Measure.pi νp)) := fun α γ =>
      ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (integrable_monomial_mul_ferroWeight hν_int _)).const_mul _
    rw [hrew, integral_finsetSum _ fun α _ => integrable_finsetSum _ fun γ _ => hint_ag α γ]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun γ _ => hint_ag α γ]
    exact Finset.sum_congr rfl fun γ _ => by
      rw [integral_const_mul]; congr 1
      exact hmp.symm.integral_comp' (g := fun x => monomial (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) x * ferroWeight J x)
  have hmatch : P.sum (fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N) (α.mapDomain latReflect + γ)) =
      (ferroPartition ν J)⁻¹ * ∫ p : (↥Λp → ℝ) × (↥Λp → ℝ), (evalLatPoly Q p.1 * ferroWeight Jp p.1) *
        (evalLatPoly Q p.2 * ferroWeight Jp p.2) * Real.exp (∑ u : ↥Λp, c u * p.1 u * p.2 u)
        ∂((Measure.pi νp).prod (Measure.pi νp)) := by
    rw [hpull]; unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    change P α * P γ * ferroMoment ν J (fun u : ↥Λ => (α.mapDomain latReflect + γ) u.1) = _
    rw [ferroMoment, integral_ferroMeasure_eq hν_int]; unfold ferroUnnormExpect; ring
  rw [hmatch]; exact mul_nonneg (inv_nonneg.mpr (ferroPartition_pos hν_int).le) hUnnorm_nn

/-- **Infinite-Volume Lattice OS Reflection Positivity (`phi4LatSchwinger_os_pos`):**
for `IsSmallHopping2D a lam β` and any finite real linear combination `P : LatMultiIdx →₀ ℝ` of
positive-time monomials (`∀ α ∈ P.support, ∀ u ∈ α.support, 0 ≤ u.1`),
`0 ≤ ∑_{α, γ} P α * P γ * S^∞(θ α + γ)`. -/
theorem phi4LatSchwinger_os_pos {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (P : LatMultiIdx →₀ ℝ) (hP : ∀ α ∈ P.support, ∀ u ∈ α.support, 0 ≤ u.1) :
    0 ≤ P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
      phi4LatSchwinger a lam β (α.mapDomain latReflect + γ) := by
  have hlim : Tendsto (fun N : ℕ => P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) (symmLatticeBox N N)
        (α.mapDomain latReflect + γ))
      atTop (nhds (P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
        phi4LatSchwinger a lam β (α.mapDomain latReflect + γ))) := by
    unfold Finsupp.sum
    exact tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun γ _ =>
      ((tendsto_phi4LatSchwinger h (α.mapDomain latReflect + γ)).1).const_mul _
  obtain ⟨N₀, hN₀⟩ := exists_symmLatticeBox_subset (P.support.biUnion Finsupp.support)
  refine ge_of_tendsto hlim ((eventually_ge_atTop N₀).mono fun N hN => ?_)
  refine phi4_lattice_reflection_pos a h.2.1 h.2.2.1 N P fun α hα u hu => ?_
  have hmem := symmLatticeBox_mono hN (hN₀ (Finset.mem_biUnion.mpr ⟨α, hα, hu⟩))
  have hge := hP α hα u hu
  simp only [symmLatticeBox, posHalfBox, Finset.mem_product, Finset.mem_Icc] at hmem ⊢; omega

end

end SymmetryPhysics.QFT2D.Phi42D
