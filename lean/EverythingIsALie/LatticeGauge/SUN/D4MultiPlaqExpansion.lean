/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4CoupledGap

/-!
# Coupled 4D `SU(N)` Multi-Plaquette Metrics & Exact 3-Term Connected-Correlation Expansion

Sets up finite-box multi-plaquette metrics and the exact three-term connected-correlation
factorization for arbitrary bounded continuous observables supported on arbitrary finite plaquette
sets `P₁, P₂ : Finset (Plaq4D' L)` in coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory on
arbitrary finite open-boundary boxes `L : Fin 4 → ℕ`:

- `obsExpect4D`, `obsConnCorr4D`, `plaqSetDist4D`, `plaqSetTimeDist4D ≤ plaqSetDist4D`,
  `multiPlaqGapPrefactor` (reducing to `suNGapPrefactor β = 27 · 2⁴⁹ · e⁹` at `k₁ = k₂ = 1`),
  and `IsDecoupledSet4D`.
- Exact three-term decomposition `obsConnCorr4D_three_term_decomp` into bridging clusters,
  link-disjoint cluster pairs (with exact Haar factorization and polymer-ratio difference), and
  overlapping product pairs.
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
  forbiddenPolymers4D card_plaq4DEdges plaqSetEdges plaqSharesEdge4D_refl plaqSharesEdge4D_symm
  mem_PolymerBox4D mem_bdryClusters4D_iff mem_forbiddenPolymers4D_iff)
noncomputable section

section MultiPlaqMetrics
variable {L : Fin 4 → ℕ}

def obsExpect4D (N : ℕ) (L : Fin 4 → ℕ) (f : Config4D N L → ℝ) (β : ℝ) : ℝ :=
  (∫ U, f U * boltzmann4D N β U ∂(μConfig4D N L)) / SUND4Coupled.partitionFn4D N L β

def obsConnCorr4D (N : ℕ) (L : Fin 4 → ℕ) (f₁ f₂ : Config4D N L → ℝ) (β : ℝ) : ℝ :=
  obsExpect4D N L (fun U => f₁ U * f₂ U) β - obsExpect4D N L f₁ β * obsExpect4D N L f₂ β

/-- Minimum 4D `ℓ∞` distance and Euclidean time separation between two finite plaquette sets. -/
def plaqSetDist4D (P₁ P₂ : Finset (Plaq4D' L)) : ℕ :=
  if h : P₁.Nonempty ∧ P₂.Nonempty then (P₁ ×ˢ P₂).inf' (h.1.product h.2) (fun x => plaqDist4D x.1 x.2) else 0

def plaqSetTimeDist4D (P₁ P₂ : Finset (Plaq4D' L)) : ℕ :=
  if h : P₁.Nonempty ∧ P₂.Nonempty then (P₁ ×ˢ P₂).inf' (h.1.product h.2) (fun x => timeDist4D x.1 x.2) else 0

lemma plaqSetDist4D_le_of_mem {P₁ P₂ : Finset (Plaq4D' L)} {p₁ p₂ : Plaq4D' L}
    (hp₁ : p₁ ∈ P₁) (hp₂ : p₂ ∈ P₂) : plaqSetDist4D P₁ P₂ ≤ plaqDist4D p₁ p₂ := by
  unfold plaqSetDist4D; rw [dif_pos ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩]
  have hMem : (p₁, p₂) ∈ P₁ ×ˢ P₂ := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
  exact Finset.inf'_le (fun x : Plaq4D' L × Plaq4D' L => plaqDist4D x.1 x.2) hMem

theorem plaqSetTimeDist4D_le_plaqSetDist4D (P₁ P₂ : Finset (Plaq4D' L)) :
    plaqSetTimeDist4D P₁ P₂ ≤ plaqSetDist4D P₁ P₂ := by
  unfold plaqSetTimeDist4D plaqSetDist4D; split_ifs with h
  · rw [Finset.le_inf'_iff]; intro x hx
    exact (Finset.inf'_le (fun y : Plaq4D' L × Plaq4D' L => timeDist4D y.1 y.2) hx).trans
      (timeDist4D_le_plaqDist4D x.1 x.2)
  · exact le_rfl

/-- Explicit `N`-, `L`-, and `β`-independent exponential-decay prefactor depending only on `|P₁|, |P₂|`. -/
def multiPlaqGapPrefactor (k₁ k₂ : ℕ) : ℝ :=
  (6 + 48 * (k₁ : ℝ)) * (2 : ℝ) ^ (24 * (k₁ + k₂)) * Real.exp (1 + 4 * ((k₁ + k₂ : ℕ) : ℝ))

lemma multiPlaqGapPrefactor_pos (k₁ k₂ : ℕ) : 0 < multiPlaqGapPrefactor k₁ k₂ := by
  unfold multiPlaqGapPrefactor; positivity

lemma multiPlaqGapPrefactor_one_one (β : ℝ) : multiPlaqGapPrefactor 1 1 = suNGapPrefactor β := by
  unfold multiPlaqGapPrefactor suNGapPrefactor; norm_num

/-- Link-disjointness predicate for a pair of boundary clusters around link supports `B₁, B₂`. -/
def IsDecoupledSet4D (B₁ B₂ : Finset (Link4D L)) (C₁ C₂ : Finset (Plaq4D' L)) : Prop :=
  Disjoint (B₁ ∪ plaqSetEdges C₁) (B₂ ∪ plaqSetEdges C₂)

instance instDecidableIsDecoupledSet4D (B₁ B₂ : Finset (Link4D L)) (C₁ C₂ : Finset (Plaq4D' L)) :
    Decidable (IsDecoupledSet4D B₁ B₂ C₁ C₂) := by unfold IsDecoupledSet4D; infer_instance

private lemma bdryComp_mem_bClust_set (B : Finset (Link4D L)) (S : Finset (Plaq4D' L)) :
    bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp'.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp'.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact ih.tail ⟨mem_bdryComp'.mpr ⟨hab.1, r, hrS, hrB, hra⟩,
        mem_bdryComp'.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

private lemma bdryComp_eq_disj_set {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D' L)}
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
      exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS =>
        hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

/-- **Exact 3-Term Connected-Correlation Factorization for Arbitrary Local Observables.** -/
theorem obsConnCorr4D_three_term_decomp (N : ℕ) (L : Fin 4 → ℕ) (B₁ B₂ : Finset (Link4D L))
    (f₁ f₂ : Config4D N L → ℝ) (hf₁Cont : Continuous f₁) (hf₂Cont : Continuous f₂)
    (hf₁Dep : ∀ U V, (∀ e ∈ B₁, U e = V e) → f₁ U = f₁ V)
    (hf₂Dep : ∀ U V, (∀ e ∈ B₂, U e = V e) → f₂ U = f₂ V) (β : ℝ) :
    let B₁₂ := B₁ ∪ B₂; let f₁₂ := fun U => f₁ U * f₂ U
    ((obsConnCorr4D N L f₁ f₂ β : ℝ) : ℂ) =
      (∑ C ∈ (bdryClusters4D B₁₂).filter
          (fun C => ¬ IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C) +
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
          (polyRatio N L β B₁₂ (x.1 ∪ x.2) - polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => ¬ IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
          (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) := by
  set B₁₂ := B₁ ∪ B₂; set f₁₂ := fun U => f₁ U * f₂ U
  have hE1 : (obsExpect4D N L f₁ β : ℂ) = ∑ C ∈ bdryClusters4D B₁, (obsClusterInt4D N f₁ β C : ℂ) * polyRatio N L β B₁ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₁ f₁ hf₁Cont hf₁Dep β
  have hE2 : (obsExpect4D N L f₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₂, (obsClusterInt4D N f₂ β C : ℂ) * polyRatio N L β B₂ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₂ f₂ hf₂Cont hf₂Dep β
  have hE12 : (obsExpect4D N L f₁₂ β : ℂ) = ∑ C ∈ bdryClusters4D B₁₂, (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C :=
    obsExpect4D_eq_sum_bdryClusters N L B₁₂ f₁₂ (hf₁Cont.mul hf₂Cont)
      (fun _ _ h => congrArg₂ (· * ·) (hf₁Dep _ _ fun e he => h e (Finset.mem_union_left _ he))
        (hf₂Dep _ _ fun e he => h e (Finset.mem_union_right _ he))) β
  have hUnionEq : ∀ C ∈ bdryClusters4D B₁₂, bdryComponent4D B₁ C ∪ bdryComponent4D B₂ C = C := fun C hC => by
    ext q; simp only [Finset.mem_union, mem_bdryComp']
    refine ⟨fun h => h.elim And.left And.left, fun hq => ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC q hq with ⟨r, hrC, ⟨e, he12, her⟩, hrq⟩
    rcases Finset.mem_union.mp he12 with he1 | he2
    · exact Or.inl ⟨hq, r, hrC, ⟨e, he1, her⟩, hrq⟩
    · exact Or.inr ⟨hq, r, hrC, ⟨e, he2, her⟩, hrq⟩
  have hPairDisj : ∀ {C₁ C₂ : Finset (Plaq4D' L)}, C₁ ∈ bdryClusters4D B₁ → C₂ ∈ bdryClusters4D B₂ →
      IsDecoupledSet4D B₁ B₂ C₁ C₂ → bdryComponent4D B₁ (C₁ ∪ C₂) = C₁ ∧ bdryComponent4D B₂ (C₁ ∪ C₂) = C₂ ∧ Disjoint C₁ C₂ := by
    intro C₁ C₂ hC₁ hC₂ hDec
    have h1 := bdryComp_eq_disj_set hC₁
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_left _ heB) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)))
    have h2 := bdryComp_eq_disj_set hC₂
      (fun p hp e heB hep => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_left _ heB))
      (fun p hp q hq ⟨e, hep, heq⟩ => Finset.disjoint_left.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, heq⟩)))
    rw [Finset.union_comm C₂ C₁] at h2; exact ⟨h1.1, h2.1, h1.2⟩
  have hDecBij :
      (∑ C ∈ (bdryClusters4D B₁₂).filter (fun C => IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
        (obsClusterInt4D N f₁₂ β C : ℂ) * polyRatio N L β B₁₂ C) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * polyRatio N L β B₁₂ (x.1 ∪ x.2) := by
    refine Finset.sum_nbij' (fun C => (bdryComponent4D B₁ C, bdryComponent4D B₂ C)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bdryComp_mem_bClust_set B₁ C, bdryComp_mem_bClust_set B₂ C⟩, (Finset.mem_filter.mp hC).2⟩
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨h1, h2, _⟩ := hPairDisj hC₁ hC₂ hDec
      refine Finset.mem_filter.mpr ⟨mem_bdryClusters4D_iff.mpr fun q hq => ?_, by rw [h1, h2]; exact hDec⟩
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · rcases mem_bdryClusters4D_iff.mp hC₁ q hq1 with ⟨r, hr, ⟨e, he, her⟩, hrq⟩
        exact ⟨r, Finset.mem_union_left _ hr, ⟨e, Finset.mem_union_left _ he, her⟩,
          Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩) r q hrq⟩
      · rcases mem_bdryClusters4D_iff.mp hC₂ q hq2 with ⟨r, hr, ⟨e, he, her⟩, hrq⟩
        exact ⟨r, Finset.mem_union_right _ hr, ⟨e, Finset.mem_union_right _ he, her⟩,
          Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩) r q hrq⟩
    · intro C hC; exact hUnionEq C (Finset.mem_filter.mp hC).1
    · rintro ⟨C₁, C₂⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hP, hDec⟩; rcases Finset.mem_product.mp hP with ⟨hC₁, hC₂⟩
      obtain ⟨h1, h2, _⟩ := hPairDisj hC₁ hC₂ hDec; exact Prod.ext h1 h2
    · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hCB, hDec⟩
      set C₁ := bdryComponent4D B₁ C; set C₂ := bdryComponent4D B₂ C; have hU := hUnionEq C hCB
      have hC12Disj : Disjoint C₁ C₂ := (hPairDisj (bdryComp_mem_bClust_set B₁ C) (bdryComp_mem_bClust_set B₂ C) hDec).2.2
      have hInt : obsClusterInt4D N f₁₂ β C = obsClusterInt4D N f₁ β C₁ * obsClusterInt4D N f₂ β C₂ := by
        unfold obsClusterInt4D
        simp_rw [show ∀ U : Config4D N L, f₁₂ U * (∏ q ∈ C, plaqPerturb N β (plaqHol4D N U q)) =
            (f₁ U * ∏ q ∈ C₁, plaqPerturb N β (plaqHol4D N U q)) * (f₂ U * ∏ q ∈ C₂, plaqPerturb N β (plaqHol4D N U q)) from fun U => by
          rw [← hU, Finset.prod_union hC12Disj]; dsimp only [f₁₂]; ring]
        exact integral_mul_of_disjoint_linkDeps (B₁ ∪ plaqSetEdges C₁)
          (fun U V hUV => by
            rw [hf₁Dep U V fun e he => hUV e (Finset.mem_union_left _ he)]
            exact congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb N β)
              (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩)))))
          (fun U V hUV => by
            rw [hf₂Dep U V fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_left _ he))]
            exact congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => congrArg (plaqPerturb N β)
              (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hDec (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, he⟩))))))
      rw [hInt, Complex.ofReal_mul, hU]
  have hProd : (obsExpect4D N L f₁ β : ℂ) * (obsExpect4D N L f₂ β : ℂ) =
      ∑ x ∈ bdryClusters4D B₁ ×ˢ bdryClusters4D B₂,
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2) := by
    rw [hE1, hE2, Finset.sum_mul_sum, ← Finset.sum_product']; exact Finset.sum_congr rfl fun _ _ => by ring
  unfold obsConnCorr4D; rw [Complex.ofReal_sub, Complex.ofReal_mul, hE12, hProd,
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁₂) (fun C => IsDecoupledSet4D B₁ B₂ (bdryComponent4D B₁ C) (bdryComponent4D B₂ C)),
    ← Finset.sum_filter_add_sum_filter_not (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂) (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2), hDecBij]
  have hDiff :
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * polyRatio N L β B₁₂ (x.1 ∪ x.2)) -
      (∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) * (polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2)) =
      ∑ x ∈ (bdryClusters4D B₁ ×ˢ bdryClusters4D B₂).filter (fun x => IsDecoupledSet4D B₁ B₂ x.1 x.2),
        (obsClusterInt4D N f₁ β x.1 : ℂ) * (obsClusterInt4D N f₂ β x.2 : ℂ) *
          (polyRatio N L β B₁₂ (x.1 ∪ x.2) - polyRatio N L β B₁ x.1 * polyRatio N L β B₂ x.2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination hDiff

end MultiPlaqMetrics
end
end EverythingIsALie.LatticeGauge.SUND4Gap
