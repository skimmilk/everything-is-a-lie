/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.G2OctonionRepBridge
import EverythingIsALie.CompactLie.G2.Characters
import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Compact Exceptional Lie Group `G₂ = Aut(Im 𝕆) ⊂ SO(7)`

Constructs `CompactG2 = Aut(Im 𝕆)` as the closed subgroup of `Matrix.orthogonalGroup (Fin 7) ℝ`
preserving the 7D Fano-plane octonionic cross product `octCross`:
1. 7D octonionic cross product `octCross` and associative 3-form `octPhi` (bilinearity,
   skew-symmetry, total alternation, orthogonality, left-alternative law, Lagrange norm identity),
   linked via an explicit permutation to `G2OctonionRepBridge.fanoEpsZ`.
2. `CompactG2` as a compact Hausdorff second-countable topological group with its unique
   canonical bi-invariant Haar probability measure `g2HaarMeasure`.
3. Complex identification `e₀^⊥ ≅ ℂ³` with `J = (e₀ × ·)`, exact embedding
   `su3ToG2 : CompactSU 3 →* CompactG2`, isomorphism `CompactSU 3 ≃* g2StabilizerE0`, and
   rank-2 maximal torus `g2Torus θ₁ θ₂` matching `CompactG2Characters.g2Char 1 0`.
4. Transitivity on `S⁶ ⊂ ℝ⁷` (`G₂ / SU(3) ≃ S⁶`), automatic `SO(7)` inclusion `det g = 1`,
   exact trivial center `Z(CompactG2) = {1}`, and concrete non-vacuity witnesses.
-/

namespace EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie
noncomputable section

abbrev Mat7R := Matrix (Fin 7) (Fin 7) ℝ
abbrev Vec7R := Fin 7 → ℝ
abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ
abbrev Vec3C := Fin 3 → ℂ
/-- Standard basis vector `e_i` of `ℝ⁷` and distinguished axis `e₀`. -/
def basis7 (i : Fin 7) : Vec7R := Pi.single i 1
abbrev e0 : Vec7R := basis7 0

/-! ### 1. 7D Real Octonionic Cross Product and Associative 3-Form -/

/-- Explicit permutation identifying the `e₀`-adapted Fano triples with `G2OctonionRepBridge`. -/
def fanoPerm : Equiv.Perm (Fin 7) := ⟨![0, 1, 3, 2, 5, 6, 4], ![0, 1, 3, 2, 6, 4, 5], by decide, by decide⟩
/-- Integer and real structure tensors of the `e₀`-adapted Fano triples `(0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,6,4), (2,6,3), (2,5,4)`. -/
def octEpsZ (i j k : Fin 7) : ℤ := G2OctonionRepBridge.fanoEpsZ (fanoPerm.symm i) (fanoPerm.symm j) (fanoPerm.symm k)
def octEps (i j k : Fin 7) : ℝ := (octEpsZ i j k : ℝ)
theorem octEpsZ_eq_bridge (i j k : Fin 7) : octEpsZ (fanoPerm i) (fanoPerm j) (fanoPerm k) = G2OctonionRepBridge.fanoEpsZ i j k := by decide +revert
theorem octEpsZ_fano_triples : octEpsZ 0 1 2 = 1 ∧ octEpsZ 0 3 4 = 1 ∧ octEpsZ 0 5 6 = 1 ∧ octEpsZ 1 3 5 = 1 ∧ octEpsZ 1 6 4 = 1 ∧ octEpsZ 2 6 3 = 1 ∧ octEpsZ 2 5 4 = 1 := by decide
private lemma octEpsZ_symm : (∀ i j k : Fin 7, octEpsZ j i k = -octEpsZ i j k) ∧ (∀ i j k : Fin 7, octEpsZ j k i = octEpsZ i j k) ∧ (∀ i j k : Fin 7, octEpsZ i k j = -octEpsZ i j k) := by decide
private lemma octEpsZ_eval (k i j : Fin 7) :
    octEpsZ i j k = match k.1 with
      | 0 => (if i = 1 ∧ j = 2 then 1 else 0) - (if i = 2 ∧ j = 1 then 1 else 0) + (if i = 3 ∧ j = 4 then 1 else 0) - (if i = 4 ∧ j = 3 then 1 else 0) + (if i = 5 ∧ j = 6 then 1 else 0) - (if i = 6 ∧ j = 5 then 1 else 0)
      | 1 => (if i = 2 ∧ j = 0 then 1 else 0) - (if i = 0 ∧ j = 2 then 1 else 0) + (if i = 3 ∧ j = 5 then 1 else 0) - (if i = 5 ∧ j = 3 then 1 else 0) + (if i = 6 ∧ j = 4 then 1 else 0) - (if i = 4 ∧ j = 6 then 1 else 0)
      | 2 => (if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0) + (if i = 6 ∧ j = 3 then 1 else 0) - (if i = 3 ∧ j = 6 then 1 else 0) + (if i = 5 ∧ j = 4 then 1 else 0) - (if i = 4 ∧ j = 5 then 1 else 0)
      | 3 => (if i = 4 ∧ j = 0 then 1 else 0) - (if i = 0 ∧ j = 4 then 1 else 0) + (if i = 5 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 5 then 1 else 0) + (if i = 2 ∧ j = 6 then 1 else 0) - (if i = 6 ∧ j = 2 then 1 else 0)
      | 4 => (if i = 0 ∧ j = 3 then 1 else 0) - (if i = 3 ∧ j = 0 then 1 else 0) + (if i = 1 ∧ j = 6 then 1 else 0) - (if i = 6 ∧ j = 1 then 1 else 0) + (if i = 2 ∧ j = 5 then 1 else 0) - (if i = 5 ∧ j = 2 then 1 else 0)
      | 5 => (if i = 6 ∧ j = 0 then 1 else 0) - (if i = 0 ∧ j = 6 then 1 else 0) + (if i = 1 ∧ j = 3 then 1 else 0) - (if i = 3 ∧ j = 1 then 1 else 0) + (if i = 4 ∧ j = 2 then 1 else 0) - (if i = 2 ∧ j = 4 then 1 else 0)
      | _ => (if i = 0 ∧ j = 5 then 1 else 0) - (if i = 5 ∧ j = 0 then 1 else 0) + (if i = 4 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 4 then 1 else 0) + (if i = 3 ∧ j = 2 then 1 else 0) - (if i = 2 ∧ j = 3 then 1 else 0) := by decide +revert
lemma octEps_swap12 (i j k : Fin 7) : octEps j i k = -octEps i j k := by rw [octEps, octEpsZ_symm.1, Int.cast_neg]; rfl
lemma octEps_cycle (i j k : Fin 7) : octEps j k i = octEps i j k := by rw [octEps, octEpsZ_symm.2.1]; rfl
lemma octEps_swap23 (i j k : Fin 7) : octEps i k j = -octEps i j k := by rw [octEps, octEpsZ_symm.2.2, Int.cast_neg]; rfl

/-- 7D real octonionic cross product `u × v` and associative Cayley 3-form `φ(u, v, w) = (u × v) · w`. -/
def octCross (u v : Vec7R) : Vec7R := fun k => ∑ i : Fin 7, ∑ j : Fin 7, octEps i j k * u i * v j
def octPhi (u v w : Vec7R) : ℝ := dotProduct (octCross u v) w
private lemma octEps_eval_all (k : Fin 7) (u v : Vec7R) :
    octCross u v k = match k.1 with
      | 0 => (u 1 * v 2 - u 2 * v 1) + (u 3 * v 4 - u 4 * v 3) + (u 5 * v 6 - u 6 * v 5)
      | 1 => (u 2 * v 0 - u 0 * v 2) + (u 3 * v 5 - u 5 * v 3) + (u 6 * v 4 - u 4 * v 6)
      | 2 => (u 0 * v 1 - u 1 * v 0) + (u 6 * v 3 - u 3 * v 6) + (u 5 * v 4 - u 4 * v 5)
      | 3 => (u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5) + (u 2 * v 6 - u 6 * v 2)
      | 4 => (u 0 * v 3 - u 3 * v 0) + (u 1 * v 6 - u 6 * v 1) + (u 2 * v 5 - u 5 * v 2)
      | 5 => (u 6 * v 0 - u 0 * v 6) + (u 1 * v 3 - u 3 * v 1) + (u 4 * v 2 - u 2 * v 4)
      | _ => (u 0 * v 5 - u 5 * v 0) + (u 4 * v 1 - u 1 * v 4) + (u 3 * v 2 - u 2 * v 3) := by
  have hpair (p q : Fin 7) : ∑ i : Fin 7, ∑ j : Fin 7, (if i = p ∧ j = q then (1 : ℝ) else 0) * u i * v j = u p * v q := by
    rw [Finset.sum_eq_single p (fun _ _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single q (fun _ _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  unfold octCross; simp_rw [octEps, octEpsZ_eval k]
  fin_cases k <;> (simp only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpair]; ring)
lemma octCross_add_left (u₁ u₂ v : Vec7R) : octCross (u₁ + u₂) v = octCross u₁ v + octCross u₂ v := funext fun _ => by simp only [octCross, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
lemma octCross_add_right (u v₁ v₂ : Vec7R) : octCross u (v₁ + v₂) = octCross u v₁ + octCross u v₂ := funext fun _ => by simp only [octCross, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octCross_smul_left (c : ℝ) (u v : Vec7R) : octCross (c • u) v = c • octCross u v := funext fun _ => by simp only [octCross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma octCross_smul_right (c : ℝ) (u v : Vec7R) : octCross u (c • v) = c • octCross u v := funext fun _ => by simp only [octCross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- Skew-symmetry, alternating property, total alternation of `φ`, orthogonality, left-alternative law, and Lagrange identity. -/
theorem octCross_skew (u v : Vec7R) : octCross u v = -octCross v u := by
  funext k; simp only [octCross, Pi.neg_apply, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [octEps_swap12]; ring
theorem octCross_self (u : Vec7R) : octCross u u = 0 := funext fun k => by have h := congrFun (octCross_skew u u) k; simp only [Pi.neg_apply] at h; change octCross u u k = 0; linarith
theorem octPhi_cycle (u v w : Vec7R) : octPhi v w u = octPhi u v w := by
  simp only [octPhi, dotProduct, octCross, Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [← octEps_cycle k i _, ← octEps_cycle i _ k]; ring
theorem octPhi_antisymm (u v w : Vec7R) : octPhi v u w = -octPhi u v w ∧ octPhi u w v = -octPhi u v w := by
  have h12 : ∀ a b c : Vec7R, octPhi b a c = -octPhi a b c := fun a b c => by simp only [octPhi, dotProduct, octCross_skew b a, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact ⟨h12 u v w, by rw [← octPhi_cycle, h12, octPhi_cycle]⟩
theorem dotProduct_octCross_left (u v : Vec7R) : dotProduct (octCross u v) u = 0 := by have h := (octPhi_antisymm u v u).2; rw [← octPhi_cycle] at h; have h2 := (octPhi_antisymm u u v).1; change octPhi u v u = 0; linarith
theorem dotProduct_octCross_right (u v : Vec7R) : dotProduct (octCross u v) v = 0 := by have h := (octPhi_antisymm u v v).2; change octPhi u v v = 0; linarith
theorem octCross_left_alt (u v : Vec7R) : octCross u (octCross u v) = dotProduct u v • u - dotProduct u u • v :=
  funext fun k => by fin_cases k <;> (simp [octEps_eval_all, dotProduct, Fin.sum_univ_succ]; ring)
theorem octCross_lagrange (u v : Vec7R) : dotProduct (octCross u v) (octCross u v) = dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2 := by
  have h1 : dotProduct (octCross u (octCross u v)) v = -dotProduct (octCross u v) (octCross u v) := by change octPhi u (octCross u v) v = -octPhi u v (octCross u v); rw [octPhi_cycle, (octPhi_antisymm v u (octCross u v)).1, neg_neg]
  rw [octCross_left_alt] at h1; simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1; linarith

/-! ### 2. Compact `G₂ = Aut(Im 𝕆) ⊂ O(7)` and Canonical Bi-Invariant Haar Measure -/

private lemma orth_mul_t (g : Matrix.orthogonalGroup (Fin 7) ℝ) : g.1 * g.1ᵀ = 1 := by have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
private lemma orth_t_mul (g : Matrix.orthogonalGroup (Fin 7) ℝ) : g.1ᵀ * g.1 = 1 := by have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
private lemma orth_inv_val (g : Matrix.orthogonalGroup (Fin 7) ℝ) : (g⁻¹).1 = g.1ᵀ := by change star g.1 = g.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma orth_dot (g : Matrix.orthogonalGroup (Fin 7) ℝ) (u v : Vec7R) : dotProduct (g.1 *ᵥ u) (g.1 *ᵥ v) = dotProduct u v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]
/-- The compact exceptional Lie group `G₂ = Aut(Im 𝕆)` as the subgroup of `O(7)` preserving `octCross`. -/
def CompactG2 : Subgroup (Matrix.orthogonalGroup (Fin 7) ℝ) where
  carrier := { g | ∀ u v : Vec7R, g.1 *ᵥ octCross u v = octCross (g.1 *ᵥ u) (g.1 *ᵥ v) }
  one_mem' _ _ := by simp
  mul_mem' {g h} hg hh u v := by change (g.1 * h.1) *ᵥ octCross u v = octCross ((g.1 * h.1) *ᵥ u) ((g.1 * h.1) *ᵥ v); rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh u v, hg]
  inv_mem' {g} hg u v := by
    rw [orth_inv_val]
    have h1 : g.1 *ᵥ (g.1ᵀ *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    have h2 : g.1 *ᵥ (g.1ᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    calc g.1ᵀ *ᵥ octCross u v = g.1ᵀ *ᵥ octCross (g.1 *ᵥ (g.1ᵀ *ᵥ u)) (g.1 *ᵥ (g.1ᵀ *ᵥ v)) := by rw [h1, h2]
      _ = g.1ᵀ *ᵥ (g.1 *ᵥ octCross (g.1ᵀ *ᵥ u) (g.1ᵀ *ᵥ v)) := by rw [← hg]
      _ = octCross (g.1ᵀ *ᵥ u) (g.1ᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]
lemma mem_compactG2_iff (g : Matrix.orthogonalGroup (Fin 7) ℝ) : g ∈ CompactG2 ↔ ∀ u v : Vec7R, g.1 *ᵥ octCross u v = octCross (g.1 *ᵥ u) (g.1 *ᵥ v) := Iff.rfl
private lemma g2_inv_val (g : CompactG2) : (g⁻¹).1.1 = g.1.1ᵀ := orth_inv_val g.1
private lemma continuous_mulVec_orth (v : Vec7R) : Continuous (fun g : Matrix.orthogonalGroup (Fin 7) ℝ => g.1 *ᵥ v) := by
  refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 7) ℝ => (g.1 : Mat7R)))) continuous_const
private lemma continuous_octCross : Continuous (fun p : Vec7R × Vec7R => octCross p.1 p.2) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
/-- `CompactG2` is closed in `O(7)`, hence compact Hausdorff second-countable and a topological group. -/
theorem isClosed_compactG2 : IsClosed (CompactG2 : Set (Matrix.orthogonalGroup (Fin 7) ℝ)) := by
  have hEq : (CompactG2 : Set (Matrix.orthogonalGroup (Fin 7) ℝ)) = ⋂ (u : Vec7R) (v : Vec7R), { g | g.1 *ᵥ octCross u v = octCross (g.1 *ᵥ u) (g.1 *ᵥ v) } := by ext g; simp [mem_compactG2_iff]
  rw [hEq]; exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (continuous_mulVec_orth _) (continuous_octCross.comp ((continuous_mulVec_orth u).prodMk (continuous_mulVec_orth v)))
instance instCompactSpaceCompactG2 : CompactSpace CompactG2 := isCompact_iff_compactSpace.mp isClosed_compactG2.isCompact
instance instT2SpaceCompactG2 : T2Space CompactG2 := inferInstance
instance instSecondCountableCompactG2 : SecondCountableTopology CompactG2 := by
  have : SecondCountableTopology (Matrix (Fin 7) (Fin 7) ℝ) := (inferInstance : SecondCountableTopology (Fin 7 → Fin 7 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 7) ℝ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instIsTopologicalGroupOrthogonalGroup : IsTopologicalGroup (Matrix.orthogonalGroup (Fin 7) ℝ) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
instance instIsTopologicalGroupCompactG2 : IsTopologicalGroup CompactG2 := inferInstance
instance instMeasurableSpaceCompactG2 : MeasurableSpace CompactG2 := borel CompactG2
instance instBorelSpaceCompactG2 : BorelSpace CompactG2 := ⟨rfl⟩
private def g2UnivPositiveCompact : PositiveCompacts CompactG2 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique canonical normalized bi-invariant Haar probability measure on `CompactG2`. -/
def g2HaarMeasure : Measure CompactG2 := Measure.haarMeasure g2UnivPositiveCompact
instance g2HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure g2HaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance g2HaarMeasure_isProbability : IsProbabilityMeasure g2HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem g2HaarMeasure_unique (μ : Measure CompactG2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = g2HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ g2HaarMeasure
instance g2HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant g2HaarMeasure := by
  refine ⟨fun g => ?_⟩; let μ' : Measure CompactG2 := Measure.map (· * g) g2HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) g2HaarMeasure) = Measure.map (· * g) g2HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable, show (fun x : CompactG2 => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact g2HaarMeasure_unique μ'

/-! ### 3. Complex Splitting `ℝ⁷ ≅ ℝ × ℂ³`, Exact `SU(3) ↪ G₂` Stabilizer, and Torus `T²` -/

/-- Identification `ℝ⁷ ≃ ℝ × ℂ³` (`z₀ = x₁ + i x₂`, `z₁ = x₃ + i x₄`, `z₂ = x₅ + i x₆`), Hermitian pairing, and `ℂ³` cross product. -/
def toRC3 (u : Vec7R) : ℝ × Vec3C := (u 0, ![⟨u 1, u 2⟩, ⟨u 3, u 4⟩, ⟨u 5, u 6⟩])
def ofRC3 (p : ℝ × Vec3C) : Vec7R := ![p.1, (p.2 0).re, (p.2 0).im, (p.2 1).re, (p.2 1).im, (p.2 2).re, (p.2 2).im]
def herm3 (z w : Vec3C) : ℂ := ∑ k : Fin 3, star (z k) * w k
def crossC (z w : Vec3C) : Vec3C := ![z 1 * w 2 - z 2 * w 1, z 2 * w 0 - z 0 * w 2, z 0 * w 1 - z 1 * w 0]
lemma toRC3_ofRC3 (p : ℝ × Vec3C) : toRC3 (ofRC3 p) = p := Prod.ext rfl (funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl)
lemma ofRC3_toRC3 (u : Vec7R) : ofRC3 (toRC3 u) = u := funext fun k => by fin_cases k <;> rfl
lemma toRC3_add (u v : Vec7R) : toRC3 (u + v) = ((toRC3 u).1 + (toRC3 v).1, (toRC3 u).2 + (toRC3 v).2) := Prod.ext rfl (funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl)
lemma toRC3_smul (c : ℝ) (u : Vec7R) : toRC3 (c • u) = (c * (toRC3 u).1, (c : ℂ) • (toRC3 u).2) := Prod.ext rfl (funext fun k => by fin_cases k <;> exact Complex.ext (by simp [toRC3]) (by simp [toRC3]))
lemma dotProduct_eq_rc3 (u v : Vec7R) : dotProduct u v = u 0 * v 0 + (herm3 (toRC3 u).2 (toRC3 v).2).re := by simp [dotProduct, herm3, toRC3, Fin.sum_univ_succ, Complex.mul_re]; ring
/-- Exact `ℝ × ℂ³` formula `(a, z) × (b, w) = (Im ⟨z, w⟩, i(a w - b z) + star(z ×_ℂ w))`. -/
theorem toRC3_octCross (u v : Vec7R) :
    toRC3 (octCross u v) = ((herm3 (toRC3 u).2 (toRC3 v).2).im,
      fun k => Complex.I * ((u 0 : ℂ) * (toRC3 v).2 k - (v 0 : ℂ) * (toRC3 u).2 k) + star (crossC (toRC3 u).2 (toRC3 v).2 k)) := by
  refine Prod.ext (by simp [toRC3, herm3, Fin.sum_univ_three, octEps_eval_all 0 u v]; ring) (funext fun k => ?_)
  fin_cases k <;> (apply Complex.ext <;> simp [toRC3, crossC, octEps_eval_all 1 u v, octEps_eval_all 2 u v, octEps_eval_all 3 u v, octEps_eval_all 4 u v, octEps_eval_all 5 u v, octEps_eval_all 6 u v] <;> ring)
private lemma herm3_mulVec_left (U : Mat3C) (z w : Vec3C) : herm3 (U *ᵥ z) w = herm3 z (Uᴴ *ᵥ w) := by
  simp only [herm3, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma transpose_mulVec_crossC (U : Mat3C) (z w : Vec3C) : Uᵀ *ᵥ crossC (U *ᵥ z) (U *ᵥ w) = U.det • crossC z w := funext fun k => by fin_cases k <;> simp [crossC, Matrix.mulVec, dotProduct, Matrix.det_fin_three, Fin.sum_univ_three] <;> ring
private lemma star_crossC_mulVec_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) (z w : Vec3C) :
    star (crossC (U.1 *ᵥ z) (U.1 *ᵥ w)) = star U.1.det • (U.1 *ᵥ star (crossC z w)) := by
  have hU : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hT : (U.1.map star) * U.1ᵀ = 1 := by ext i j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, mul_comm] using congrArg (fun M : Mat3C => M j i) hU
  have h1 := congrArg (fun v => (U.1.map star) *ᵥ v) (transpose_mulVec_crossC U.1 z w); rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  funext k; have hk := congrArg (fun v : Vec3C => star (v k)) h1
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_star] at hk ⊢; rw [hk]
/-- Real `7×7` matrix representing `(a, z) ↦ (a, U *ᵥ z)` on `ℝ⁷ ≅ ℝ × ℂ³`. -/
def su3ToG2Mat (U : Mat3C) : Mat7R := Matrix.of fun i j => ofRC3 ((basis7 j) 0, U *ᵥ (toRC3 (basis7 j)).2) i
lemma toRC3_su3ToG2Mat_mulVec (U : Mat3C) (u : Vec7R) : toRC3 (su3ToG2Mat U *ᵥ u) = (u 0, U *ᵥ (toRC3 u).2) := by
  refine Prod.ext (by simp [toRC3, su3ToG2Mat, ofRC3, basis7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]) (funext fun k => ?_)
  fin_cases k <;> (apply Complex.ext <;> simp [toRC3, su3ToG2Mat, ofRC3, basis7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring)
private lemma su3ToG2Mat_mulVec_zero (U : Mat3C) (u : Vec7R) : (su3ToG2Mat U *ᵥ u) 0 = u 0 := congrArg Prod.fst (toRC3_su3ToG2Mat_mulVec U u)
private lemma su3ToG2Mat_mulVec_snd (U : Mat3C) (u : Vec7R) : (toRC3 (su3ToG2Mat U *ᵥ u)).2 = U *ᵥ (toRC3 u).2 := congrArg Prod.snd (toRC3_su3ToG2Mat_mulVec U u)
lemma su3ToG2Mat_one : su3ToG2Mat 1 = 1 := Matrix.ext_of_mulVec_single fun j => by rw [Matrix.one_mulVec, ← ofRC3_toRC3 (su3ToG2Mat 1 *ᵥ _), toRC3_su3ToG2Mat_mulVec, Matrix.one_mulVec]; exact ofRC3_toRC3 _
lemma su3ToG2Mat_mul (U V : Mat3C) : su3ToG2Mat (U * V) = su3ToG2Mat U * su3ToG2Mat V := Matrix.ext_of_mulVec_single fun j => by
  rw [← Matrix.mulVec_mulVec, ← ofRC3_toRC3 (su3ToG2Mat (U * V) *ᵥ _), ← ofRC3_toRC3 (su3ToG2Mat U *ᵥ _)]; congr 1; rw [toRC3_su3ToG2Mat_mulVec, toRC3_su3ToG2Mat_mulVec, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_snd, Matrix.mulVec_mulVec]
lemma su3ToG2Mat_transpose (U : Mat3C) : (su3ToG2Mat U)ᵀ = su3ToG2Mat Uᴴ := by
  have hdot (u v : Vec7R) : dotProduct (su3ToG2Mat U *ᵥ u) v = dotProduct u (su3ToG2Mat Uᴴ *ᵥ v) := by
    rw [dotProduct_eq_rc3, dotProduct_eq_rc3, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_snd, su3ToG2Mat_mulVec_snd, herm3_mulVec_left]
  ext i j; simpa [basis7, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hdot (basis7 i) (basis7 j)
private lemma su3ToG2Mat_mem_orth (U : Matrix.unitaryGroup (Fin 3) ℂ) : su3ToG2Mat U.1 ∈ Matrix.orthogonalGroup (Fin 7) ℝ := by
  have hU : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [Matrix.mem_orthogonalGroup_iff, su3ToG2Mat_transpose, ← su3ToG2Mat_mul, hU, su3ToG2Mat_one]

/-- Exact group homomorphism `SU(3) →* CompactG2` fixing `e₀` and acting on `e₀^⊥ ≅ ℂ³`. -/
def su3ToG2 : CompactSU 3 →* CompactG2 where
  toFun U := ⟨⟨su3ToG2Mat U.1, su3ToG2Mat_mem_orth ⟨U.1, U.2.1⟩⟩, fun u v => by
    have hU : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2.1
    have hdet : U.1.det = 1 := U.2.2
    rw [← ofRC3_toRC3 (su3ToG2Mat U.1 *ᵥ octCross u v), ← ofRC3_toRC3 (octCross (su3ToG2Mat U.1 *ᵥ u) (su3ToG2Mat U.1 *ᵥ v))]
    congr 1; rw [toRC3_su3ToG2Mat_mulVec, toRC3_octCross, toRC3_octCross, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_snd, su3ToG2Mat_mulVec_snd]
    have hfst : octCross u v 0 = (herm3 (toRC3 u).2 (toRC3 v).2).im := congrArg Prod.fst (toRC3_octCross u v)
    refine Prod.ext (by dsimp only; rw [hfst, herm3_mulVec_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]) ?_
    have hcr := star_crossC_mulVec_unitary ⟨U.1, U.2.1⟩ (toRC3 u).2 (toRC3 v).2; rw [hdet, star_one, one_smul] at hcr
    funext k; dsimp only
    have hcrk : star (crossC (U.1 *ᵥ (toRC3 u).2) (U.1 *ᵥ (toRC3 v).2) k) = (U.1 *ᵥ star (crossC (toRC3 u).2 (toRC3 v).2)) k := congrFun hcr k
    have hlin : U.1 *ᵥ (fun j => Complex.I * ((u 0 : ℂ) * (toRC3 v).2 j - (v 0 : ℂ) * (toRC3 u).2 j)) =
        Complex.I • ((u 0 : ℂ) • (U.1 *ᵥ (toRC3 v).2) - (v 0 : ℂ) • (U.1 *ᵥ (toRC3 u).2)) := by
      rw [show (fun j => Complex.I * ((u 0 : ℂ) * (toRC3 v).2 j - (v 0 : ℂ) * (toRC3 u).2 j)) =
          Complex.I • ((u 0 : ℂ) • (toRC3 v).2 - (v 0 : ℂ) • (toRC3 u).2) by funext j; simp,
        Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [show (fun j => Complex.I * ((u 0 : ℂ) * (toRC3 v).2 j - (v 0 : ℂ) * (toRC3 u).2 j) + star (crossC (toRC3 u).2 (toRC3 v).2 j)) =
        (fun j => Complex.I * ((u 0 : ℂ) * (toRC3 v).2 j - (v 0 : ℂ) * (toRC3 u).2 j)) + star (crossC (toRC3 u).2 (toRC3 v).2) from rfl,
      Matrix.mulVec_add, Pi.add_apply, hlin, hcrk]; rfl⟩
  map_one' := Subtype.ext <| Subtype.ext su3ToG2Mat_one
  map_mul' U V := Subtype.ext <| Subtype.ext (su3ToG2Mat_mul U.1 V.1)

theorem su3ToG2_injective : Function.Injective su3ToG2 := fun U V hUV => Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
  simpa [su3ToG2, toRC3_su3ToG2Mat_mulVec, toRC3_ofRC3] using congrArg (fun g : CompactG2 => (toRC3 (g.1.1 *ᵥ ofRC3 (0, Pi.single j 1))).2) hUV
theorem su3ToG2_fix_e0 (U : CompactSU 3) : (su3ToG2 U).1.1 *ᵥ e0 = e0 := by
  rw [← ofRC3_toRC3 ((su3ToG2 U).1.1 *ᵥ e0), ← ofRC3_toRC3 e0]; congr 1
  change toRC3 (su3ToG2Mat U.1 *ᵥ e0) = toRC3 e0; rw [toRC3_su3ToG2Mat_mulVec]
  have he : toRC3 e0 = (1, 0) := Prod.ext rfl (funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl)
  rw [he, Matrix.mulVec_zero]; rfl

/-- Exact image characterization: `g ∈ range su3ToG2 ↔ g *ᵥ e₀ = e₀`. -/
theorem mem_range_su3ToG2_iff (g : CompactG2) : g ∈ Set.range su3ToG2 ↔ g.1.1 *ᵥ e0 = e0 := by
  refine ⟨fun ⟨U, hU⟩ => hU ▸ su3ToG2_fix_e0 U, fun hg0 => ?_⟩
  have hfst (u : Vec7R) : (g.1.1 *ᵥ u) 0 = u 0 := by have h := orth_dot g.1 u e0; rw [hg0] at h; simpa [e0, basis7, dotProduct, Pi.single_apply] using h
  have he : toRC3 e0 = (1, 0) := Prod.ext rfl (funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl)
  have hJ (z : Vec3C) : (toRC3 (g.1.1 *ᵥ ofRC3 (0, Complex.I • z))).2 = Complex.I • (toRC3 (g.1.1 *ᵥ ofRC3 (0, z))).2 := by
    have he0x : octCross e0 (ofRC3 (0, z)) = ofRC3 (0, Complex.I • z) := by
      rw [← ofRC3_toRC3 (octCross e0 _)]; congr 1; rw [toRC3_octCross, toRC3_ofRC3, he]
      exact Prod.ext (by simp [herm3]) (funext fun k => by dsimp only; have hcr : crossC 0 z k = 0 := (by fin_cases k <;> simp [crossC]); simp [e0, basis7, ofRC3, hcr])
    have h2 := congrArg (fun v => (toRC3 v).2) (by simpa [hg0, he0x] using g.2 e0 (ofRC3 (0, z)))
    rw [toRC3_octCross, he] at h2; funext k
    have hcr : crossC 0 (toRC3 (g.1.1 *ᵥ ofRC3 (0, z))).2 k = 0 := by fin_cases k <;> simp [crossC]
    have hg0z : (g.1.1 *ᵥ ofRC3 (0, z)) 0 = 0 := by rw [hfst]; rfl
    simpa [e0, basis7, hg0z, hcr] using congrFun h2 k
  let U : Mat3C := Matrix.of fun i j => (toRC3 (g.1.1 *ᵥ ofRC3 (0, Pi.single j 1))).2 i
  have hU_act (z : Vec3C) : (toRC3 (g.1.1 *ᵥ ofRC3 (0, z))).2 = U *ᵥ z := by
    have hadd (x y : Vec3C) : ofRC3 (0, x + y) = ofRC3 (0, x) + ofRC3 (0, y) := funext fun i => by fin_cases i <;> simp [ofRC3]
    have hrsmul (r : ℝ) (x : Vec3C) : ofRC3 (0, (r : ℂ) • x) = r • ofRC3 (0, x) := funext fun i => by fin_cases i <;> simp [ofRC3]
    have hCsmul (c : ℂ) (x : Vec3C) : (toRC3 (g.1.1 *ᵥ ofRC3 (0, c • x))).2 = c • (toRC3 (g.1.1 *ᵥ ofRC3 (0, x))).2 := by
      have hc : c • x = (c.re : ℂ) • x + Complex.I • ((c.im : ℂ) • x) := funext fun k => Complex.ext (by simp; ring) (by simp)
      rw [hc, hadd, Matrix.mulVec_add, toRC3_add, hJ, hrsmul, hrsmul, Matrix.mulVec_smul, Matrix.mulVec_smul, toRC3_smul, toRC3_smul]
      exact funext fun k => Complex.ext (by simp; ring) (by simp)
    have hz : z = ∑ j : Fin 3, z j • Pi.single j (1 : ℂ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum (x : Fin 3 → Vec3C) : (toRC3 (g.1.1 *ᵥ ofRC3 (0, ∑ j : Fin 3, x j))).2 = ∑ j : Fin 3, (toRC3 (g.1.1 *ᵥ ofRC3 (0, x j))).2 := by
      simp only [Fin.sum_univ_three, hadd, Matrix.mulVec_add, toRC3_add]
    conv_lhs => rw [hz, hsum]
    simp_rw [hCsmul]; funext i; simp [U, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hM : g.1.1 = su3ToG2Mat U := Matrix.ext_of_mulVec_single fun j => by
    rw [← ofRC3_toRC3 (g.1.1 *ᵥ _), ← ofRC3_toRC3 (su3ToG2Mat U *ᵥ _)]; congr 1; rw [toRC3_su3ToG2Mat_mulVec]
    have hsplit : basis7 j = (basis7 j 0) • e0 + ofRC3 (0, (toRC3 (basis7 j)).2) := funext fun i => by
      change basis7 j i = basis7 j 0 * e0 i + ofRC3 (0, (toRC3 (basis7 j)).2) i; fin_cases i <;> simp [e0, basis7, ofRC3, toRC3]
    refine Prod.ext (hfst _) ?_; change (toRC3 (g.1.1 *ᵥ basis7 j)).2 = _
    conv_lhs => rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, hg0, toRC3_add, toRC3_smul]
    rw [congrArg Prod.snd he, smul_zero, zero_add, hU_act]; rfl
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hh (z w : Vec3C) : herm3 (U *ᵥ z) (U *ᵥ w) = herm3 z w := Complex.ext
      (by have hd := orth_dot g.1 (ofRC3 (0, z)) (ofRC3 (0, w))
          rw [hM, dotProduct_eq_rc3, dotProduct_eq_rc3, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_snd, su3ToG2Mat_mulVec_snd, toRC3_ofRC3, toRC3_ofRC3] at hd; simpa [ofRC3] using hd)
      (by have hc := congrArg (fun v => (toRC3 v).1) (g.2 (ofRC3 (0, z)) (ofRC3 (0, w)))
          rw [hM, toRC3_su3ToG2Mat_mulVec, toRC3_octCross (su3ToG2Mat U *ᵥ _) _, su3ToG2Mat_mulVec_snd, su3ToG2Mat_mulVec_snd, toRC3_ofRC3, toRC3_ofRC3] at hc
          have hcr0 : octCross (ofRC3 (0, z)) (ofRC3 (0, w)) 0 = (herm3 z w).im := by
            have h := congrArg Prod.fst (toRC3_octCross (ofRC3 (0, z)) (ofRC3 (0, w))); rw [toRC3_ofRC3, toRC3_ofRC3] at h; exact h
          dsimp only at hc; rw [hcr0] at hc; exact hc.symm)
    ext i j; have h := hh (Pi.single i 1) (Pi.single j 1); rw [herm3_mulVec_left, Matrix.mulVec_mulVec] at h
    simpa [herm3, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h.symm
  have hU_det : U.det = 1 := by
    let z : Vec3C := ![1, 0, 0]; let w : Vec3C := ![0, 1, 0]
    have hc := congrArg (fun v => (toRC3 v).2) (g.2 (ofRC3 (0, z)) (ofRC3 (0, w)))
    rw [hM, toRC3_su3ToG2Mat_mulVec, toRC3_octCross, toRC3_octCross, su3ToG2Mat_mulVec_zero, su3ToG2Mat_mulVec_zero,
      su3ToG2Mat_mulVec_snd, su3ToG2Mat_mulVec_snd, toRC3_ofRC3, toRC3_ofRC3] at hc
    simp only [ofRC3, Matrix.cons_val_zero, Complex.ofReal_zero, zero_mul, sub_self, mul_zero, zero_add] at hc
    have hzw : star (crossC z w) = ![0, 0, 1] := funext fun k => by fin_cases k <;> simp [crossC, z, w]
    have heq : U *ᵥ ![0, 0, 1] = star U.det • (U *ᵥ ![0, 0, 1]) := by
      have hcr := star_crossC_mulVec_unitary ⟨U, hU_unit⟩ z w; rw [hzw] at hcr
      calc U *ᵥ ![0, 0, 1] = U *ᵥ star (crossC z w) := by rw [hzw]
        _ = star (crossC (U *ᵥ z) (U *ᵥ w)) := hc
        _ = star U.det • (U *ᵥ ![0, 0, 1]) := hcr
    have hUU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit
    have hmul := congrArg (fun v => Uᴴ *ᵥ v) heq; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] at hmul
    simpa using congrArg star (by simpa [Matrix.cons_val] using (congrFun hmul 2).symm : star U.det = 1)
  exact ⟨⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU_unit, hU_det⟩⟩, Subtype.ext <| Subtype.ext hM.symm⟩

/-- Stabilizer subgroup of `e₀` in `CompactG2` and exact isomorphism `CompactSU 3 ≃* g2StabilizerE0`. -/
def g2StabilizerE0 : Subgroup CompactG2 where
  carrier := { g | g.1.1 *ᵥ e0 = e0 }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by change (g.1.1 * h.1.1) *ᵥ e0 = e0; rw [← Matrix.mulVec_mulVec, hh, hg]
  inv_mem' {g} hg := by
    change g.1.1 *ᵥ e0 = e0 at hg; change (g⁻¹).1.1 *ᵥ e0 = e0
    rw [g2_inv_val g]; calc g.1.1ᵀ *ᵥ e0 = g.1.1ᵀ *ᵥ (g.1.1 *ᵥ e0) := by rw [hg]
      _ = e0 := by rw [Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec]

def su3EquivStabilizerE0 : CompactSU 3 ≃* g2StabilizerE0 :=
  MulEquiv.ofBijective
    ({ toFun := fun U => ⟨su3ToG2 U, su3ToG2_fix_e0 U⟩, map_one' := Subtype.ext (map_one su3ToG2),
       map_mul' := fun U V => Subtype.ext (map_mul su3ToG2 U V) } : CompactSU 3 →* g2StabilizerE0)
    ⟨fun _ _ h => su3ToG2_injective (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => let ⟨U, hU⟩ := (mem_range_su3ToG2_iff g).mpr hg; ⟨U, Subtype.ext hU⟩⟩

private def reindex7RC : Fin 1 ⊕ (Fin 3 ⊕ Fin 3) ≃ Fin 7 :=
  ⟨fun | Sum.inl _ => 0 | Sum.inr (Sum.inl 0) => 1 | Sum.inr (Sum.inl 1) => 3 | Sum.inr (Sum.inl 2) => 5
       | Sum.inr (Sum.inr 0) => 2 | Sum.inr (Sum.inr 1) => 4 | Sum.inr (Sum.inr 2) => 6,
   fun | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inl 0) | 2 => Sum.inr (Sum.inr 0) | 3 => Sum.inr (Sum.inl 1)
       | 4 => Sum.inr (Sum.inr 1) | 5 => Sum.inr (Sum.inl 2) | 6 => Sum.inr (Sum.inr 2),
   fun x => by rcases x with a | (a | a) <;> fin_cases a <;> rfl, fun x => by fin_cases x <;> rfl⟩

/-- Every `SU(3)` element embeds into `SO(7)` with determinant `+1`. -/
theorem su3ToG2_det (U : CompactSU 3) : (su3ToG2 U).1.1.det = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := U.1.map Complex.re; let B : Matrix (Fin 3) (Fin 3) ℝ := U.1.map Complex.im
  let M6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks A (-B) B A
  have hblk : Matrix.reindex reindex7RC.symm reindex7RC.symm (su3ToG2Mat U.1) = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 M6 := by
    ext x y; rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M6, A, B, reindex7RC, su3ToG2Mat, ofRC3, toRC3, basis7, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdetR : (su3ToG2Mat U.1).det = M6.det := by
    rw [← Matrix.det_reindex_self reindex7RC.symm (su3ToG2Mat U.1), hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let Ac : Mat3C := A.map Complex.ofReal; let Bc : Mat3C := B.map Complex.ofReal
  let M6c : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := M6.map Complex.ofReal
  let L : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 (Complex.I • (1 : Mat3C)) 0 1
  let R : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.fromBlocks 1 ((-Complex.I) • (1 : Mat3C)) 0 1
  have hU_add : Ac + Complex.I • Bc = U.1 := by ext i j; simp [Ac, Bc, A, B, Complex.re_add_im, mul_comm Complex.I]
  have hU_sub : Ac - Complex.I • Bc = U.1.map star := by ext i j; apply Complex.ext <;> simp [Ac, Bc, A, B]
  have hM6c : M6c = Matrix.fromBlocks Ac (-Bc) Bc Ac := by ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [M6c, M6, Ac, Bc]
  have hmul : L * M6c * R = Matrix.fromBlocks U.1 0 Bc (U.1.map star) := by
    rw [hM6c, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; congr 1
    · simp [hU_add]
    · ext i j; apply Complex.ext <;> simp [Ac, Bc, A, B]
    · simp
    · rw [← hU_sub]; ext i j; apply Complex.ext <;> simp [Ac, Bc, A, B]
  have hdetU : U.1.det = 1 := U.2.2
  have hstar_det : (U.1.map star).det = star U.1.det := ((starRingEnd ℂ).map_det U.1).symm
  have hdetC : (M6.det : ℂ) = 1 := by
    have hL : L.det = 1 := by simp [L]
    have hR : R.det = 1 := by simp [R]
    calc (M6.det : ℂ) = M6c.det := Complex.ofRealHom.map_det M6
      _ = (L * M6c * R).det := by rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one]
      _ = U.1.det * (U.1.map star).det := by rw [hmul]; exact Matrix.det_fromBlocks_zero₁₂ U.1 Bc (U.1.map star)
      _ = 1 := by rw [hstar_det, hdetU, star_one, mul_one]
  exact Complex.ofReal_injective (by change ((su3ToG2Mat U.1).det : ℂ) = 1; rw [hdetR, hdetC])

/-- Trace formula `Tr(su3ToG2 U) = 1 + 2 Re(Tr U)` and rank-2 maximal torus `T² ↪ CompactG2`. -/
theorem su3ToG2_trace (U : CompactSU 3) : (su3ToG2 U).1.1.trace = 1 + 2 * U.1.trace.re := by
  change (su3ToG2Mat U.1).trace = 1 + 2 * U.1.trace.re
  simp [Matrix.trace, Matrix.diag_apply, su3ToG2Mat, ofRC3, toRC3, basis7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

def g2Torus (θ₁ θ₂ : ℝ) : CompactG2 := su3ToG2 (su3Torus θ₁ θ₂)
theorem g2Torus_zero : g2Torus 0 0 = 1 := by rw [g2Torus, su3Torus_zero, map_one]
theorem g2Torus_add (θ₁ θ₂ φ₁ φ₂ : ℝ) : g2Torus (θ₁ + φ₁) (θ₂ + φ₂) = g2Torus θ₁ θ₂ * g2Torus φ₁ φ₂ := by rw [g2Torus, su3Torus_add, map_mul]; rfl
theorem g2Torus_trace (θ₁ θ₂ : ℝ) :
    (g2Torus θ₁ θ₂).1.1.trace = 1 + 2 * Real.cos θ₁ + 2 * Real.cos θ₂ + 2 * Real.cos (θ₁ + θ₂) := by
  rw [g2Torus, su3ToG2_trace]
  have h3 : (Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))).re = Real.cos (θ₁ + θ₂) := by
    rw [show -(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) = (((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp only [Matrix.trace, Matrix.diag_apply, su3Torus, su3TorusDiag, Fin.sum_univ_three, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.exp_ofReal_mul_I_re, h3]; ring
theorem g2Torus_trace_eq_g2Char_10 (θ₁ θ₂ : ℝ) : ((g2Torus θ₁ θ₂).1.1.trace : ℂ) = g2Char 1 0 θ₁ θ₂ := by
  rw [g2Torus_trace, (g2Char_10_eq θ₁ θ₂).2]

/-! ### 4. Transitivity on `S⁶`, `det = 1`, Trivial Center `Z(CompactG2) = {1}`, and Master Theorem -/

private def reindex7Rot : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) ≃ Fin 7 :=
  ⟨fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr (Sum.inl 0) => 4 | Sum.inr (Sum.inl 1) => 5
       | Sum.inr (Sum.inr 0) => 2 | Sum.inr (Sum.inr 1) => 3 | Sum.inr (Sum.inr 2) => 6,
   fun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr (Sum.inr 0) | 3 => Sum.inr (Sum.inr 1)
       | 4 => Sum.inr (Sum.inl 0) | 5 => Sum.inr (Sum.inl 1) | 6 => Sum.inr (Sum.inr 2),
   fun x => by rcases x with a | (a | a) <;> fin_cases a <;> rfl, fun x => by fin_cases x <;> rfl⟩

private def rot2Mat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a]
def rot01Mat (a b : ℝ) : Mat7R :=
  Matrix.reindex reindex7Rot reindex7Rot (Matrix.fromBlocks (rot2Mat a b) 0 0 (Matrix.fromBlocks (rot2Mat a b) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)))
private lemma rot01Mat_mulVec (a b : ℝ) (u : Vec7R) :
    rot01Mat a b *ᵥ u = ![a * u 0 - b * u 1, b * u 0 + a * u 1, u 2, u 3, a * u 4 - b * u 5, b * u 4 + a * u 5, u 6] := by
  funext k; fin_cases k <;> simp [rot01Mat, rot2Mat, reindex7Rot, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Explicit `CompactG2` rotation sending `e₀ ↦ a • e₀ + b • e₁` for `a² + b² = 1`. -/
def rot01 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : CompactG2 :=
  ⟨⟨rot01Mat a b, by
      have hr2 : rot2Mat a b * (rot2Mat a b)ᵀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [h]
      have hB : Matrix.fromBlocks (rot2Mat a b) 0 0 (Matrix.fromBlocks (rot2Mat a b) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (Matrix.fromBlocks (rot2Mat a b) 0 0 (Matrix.fromBlocks (rot2Mat a b) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)))ᵀ = 1 := by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hr2, Matrix.fromBlocks_one]
      rw [Matrix.mem_orthogonalGroup_iff, rot01Mat, Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ reindex7Rot.symm reindex7Rot.symm reindex7Rot.symm, hB]; ext i j; simp [Matrix.one_apply]⟩,
   fun u v => by
     funext k; rw [rot01Mat_mulVec, rot01Mat_mulVec, rot01Mat_mulVec]; fin_cases k
     · simp [octEps_eval_all]; ring
     · simp [octEps_eval_all]; ring
     · simp [octEps_eval_all]; linear_combination -((u 0 * v 1 - u 1 * v 0) + (u 5 * v 4 - u 4 * v 5)) * h
     · simp [octEps_eval_all]; linear_combination -((u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5)) * h
     · simp [octEps_eval_all]; ring
     · simp [octEps_eval_all]; ring
     · simp [octEps_eval_all]; linear_combination -((u 0 * v 5 - u 5 * v 0) + (u 4 * v 1 - u 1 * v 4)) * h⟩

lemma rot01_mulVec_e0 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (rot01 a b h).1.1 *ᵥ e0 = a • e0 + b • basis7 1 := by
  change rot01Mat a b *ᵥ e0 = a • e0 + b • basis7 1; rw [rot01Mat_mulVec]; funext k; fin_cases k <;> simp [e0, basis7]
lemma rot01_det (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (rot01 a b h).1.1.det = 1 := by
  change (rot01Mat a b).det = 1
  rw [rot01Mat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, rot2Mat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [h]

private lemma su3_transitive_sphere5 (u : Vec3C) (hu : herm3 u u = 1) : ∃ U : CompactSU 3, U.1 *ᵥ ![1, 0, 0] = u := by
  by_cases h12 : u 1 = 0 ∧ u 2 = 0
  · let U : Mat3C := Matrix.diagonal ![u 0, star (u 0), 1]
    have hu0 : star (u 0) * u 0 = 1 := by simpa [herm3, Fin.sum_univ_three, h12.1, h12.2] using hu
    refine ⟨⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩, funext fun k => by fin_cases k <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h12.1, h12.2]⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [mul_comm]; exact hu0
      · exact hu0
    · simp only [U, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]; rw [mul_comm]; exact hu0
  · have hr2_pos : 0 < Complex.normSq (u 1) + Complex.normSq (u 2) := by
      rcases not_and_or.mp h12 with hne | hne
      · linarith [Complex.normSq_pos.mpr hne, Complex.normSq_nonneg (u 2)]
      · linarith [Complex.normSq_pos.mpr hne, Complex.normSq_nonneg (u 1)]
    let r : ℝ := Real.sqrt (Complex.normSq (u 1) + Complex.normSq (u 2))
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr2_pos))
    have hr_sq : (r : ℂ) ^ 2 = star (u 1) * u 1 + star (u 2) * u 2 := by
      have hsqC : ((r ^ 2 : ℝ) : ℂ) = (Complex.normSq (u 1) : ℂ) + (Complex.normSq (u 2) : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hr2_pos)
      have hns (x : ℂ) : (Complex.normSq x : ℂ) = star x * x := by apply Complex.ext <;> simp [Complex.normSq_apply]; ring
      rw [Complex.ofReal_pow, hns, hns] at hsqC; exact hsqC
    let w₁ : Vec3C := ![0, -(star (u 2)) / (r : ℂ), (star (u 1)) / (r : ℂ)]; let w₂ : Vec3C := star (crossC u w₁)
    have hw1_norm : herm3 w₁ w₁ = 1 := by
      have hs1 : star (-(star (u 2)) / (r : ℂ)) = -(u 2) / (r : ℂ) := by simp
      have hs2 : star ((star (u 1)) / (r : ℂ)) = u 1 / (r : ℂ) := by simp
      simp only [herm3, w₁, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_zero, zero_mul, zero_add, hs1, hs2]
      rw [show -u 2 / (r : ℂ) * (-star (u 2) / (r : ℂ)) + u 1 / (r : ℂ) * (star (u 1) / (r : ℂ)) =
        (star (u 1) * u 1 + star (u 2) * u 2) / (r : ℂ) ^ 2 by ring, ← hr_sq, div_self (pow_ne_zero 2 hr_ne)]
    have huw1 : herm3 u w₁ = 0 := by simp [herm3, w₁, Fin.sum_univ_three]; ring
    have hsym (a b : Vec3C) (h : herm3 a b = 0) : herm3 b a = 0 := by
      have hs := congrArg star h; simp only [herm3, Fin.sum_univ_three, star_add, star_mul', star_star, star_zero] at hs ⊢; linear_combination hs
    have hw1u : herm3 w₁ u = 0 := hsym u w₁ huw1
    have hw2_norm : herm3 w₂ w₂ = 1 := by
      have hlag : herm3 w₂ w₂ = herm3 u u * herm3 w₁ w₁ - herm3 u w₁ * herm3 w₁ u := by simp [herm3, w₂, crossC, Fin.sum_univ_three]; ring
      rw [hlag, hu, hw1_norm, huw1, hw1u]; ring
    have huw2 : herm3 u w₂ = 0 := by simp [herm3, w₂, crossC, Fin.sum_univ_three]; ring
    have hw1w2 : herm3 w₁ w₂ = 0 := by simp [herm3, w₂, crossC, Fin.sum_univ_three]; ring
    let U : Mat3C := Matrix.of fun i j => ![u, w₁, w₂] j i
    refine ⟨⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩, funext fun k => by fin_cases k <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hcol (i j : Fin 3) : (Uᴴ * U) i j = herm3 (![u, w₁, w₂] i) (![u, w₁, w₂] j) := by simp [U, herm3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      ext i j; rw [hcol]; fin_cases i <;> fin_cases j <;> simp [hu, huw1, huw2, hw1u, hw1_norm, hw1w2, hw2_norm, hsym _ _ huw2, hsym _ _ hw1w2]
    · have hdet : U.det = herm3 w₂ w₂ := by simp [U, Matrix.det_fin_three, herm3, w₂, crossC, Fin.sum_univ_three]; ring
      rw [hdet, hw2_norm]

private lemma exists_g2_det_one_mulVec_e0 (v : Vec7R) (hv : dotProduct v v = 1) : ∃ g : CompactG2, g.1.1 *ᵥ e0 = v ∧ g.1.1.det = 1 := by
  let a : ℝ := v 0; let z : Vec3C := (toRC3 v).2
  have hnorm : a ^ 2 + (herm3 z z).re = 1 := by have h := dotProduct_eq_rc3 v v; rw [hv] at h; simpa [a, z, sq] using h.symm
  have hz_sum : (herm3 z z).re = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 := by simp [herm3, z, toRC3, Fin.sum_univ_three]; ring
  have hz_nn : 0 ≤ (herm3 z z).re := by rw [hz_sum]; positivity
  let b : ℝ := Real.sqrt (herm3 z z).re; have hab : a ^ 2 + b ^ 2 = 1 := by rw [Real.sq_sqrt hz_nn]; exact hnorm
  by_cases hb : b = 0
  · have hz0 : z = 0 := by
      have hsum : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 = 0 := by rw [← hz_sum, ← Real.sq_sqrt hz_nn]; simp [b, hb]
      funext k; fin_cases k <;> (apply Complex.ext <;> simp [z, toRC3] <;> nlinarith)
    refine ⟨rot01 a b hab, ?_, rot01_det a b hab⟩
    rw [rot01_mulVec_e0, hb, zero_smul, add_zero, ← ofRC3_toRC3 (a • e0), ← ofRC3_toRC3 v]; congr 1
    change toRC3 (a • e0) = (a, z); rw [hz0]
    exact Prod.ext (by simp [e0, basis7, toRC3]) (funext fun k => by fin_cases k <;> exact Complex.ext (by simp [e0, basis7, toRC3]) (by simp [e0, basis7, toRC3]))
  · have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb; let u : Vec3C := ((b : ℂ)⁻¹) • z
    have hu : herm3 u u = 1 := by
      have hre : herm3 z z = ((herm3 z z).re : ℂ) := by apply Complex.ext <;> simp [herm3, Fin.sum_univ_three]; ring
      have hb2 : ((herm3 z z).re : ℂ) = (b : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt hz_nn]
      have hsc : herm3 u u = (b : ℂ)⁻¹ * (b : ℂ)⁻¹ * herm3 z z := by simp [herm3, u, Fin.sum_univ_three]; ring
      rw [hsc, hre, hb2]; field_simp [hb_ne]
    obtain ⟨U, hU⟩ := su3_transitive_sphere5 u hu
    refine ⟨su3ToG2 U * rot01 a b hab, ?_, by change ((su3ToG2 U).1.1 * (rot01 a b hab).1.1).det = 1; rw [Matrix.det_mul, su3ToG2_det U, rot01_det a b hab, mul_one]⟩
    change ((su3ToG2 U).1.1 * (rot01 a b hab).1.1) *ᵥ e0 = v
    rw [← Matrix.mulVec_mulVec, rot01_mulVec_e0, ← ofRC3_toRC3 ((su3ToG2 U).1.1 *ᵥ _), ← ofRC3_toRC3 v]
    congr 1; change toRC3 (su3ToG2Mat U.1 *ᵥ (a • e0 + b • basis7 1)) = (a, z); rw [toRC3_su3ToG2Mat_mulVec]
    refine Prod.ext (by simp [e0, basis7]) ?_
    have hvec : (toRC3 (a • e0 + b • basis7 1)).2 = (b : ℂ) • (![1, 0, 0] : Vec3C) := funext fun k => by fin_cases k <;> (apply Complex.ext <;> simp [toRC3, e0, basis7])
    rw [hvec, Matrix.mulVec_smul, hU]; funext k; simp [u, hb_ne]

/-- **Transitivity of `CompactG2` on `S⁶ ⊂ Im(𝕆)`** (witnessing `G₂ / SU(3) ≃ S⁶`) and **`det g = 1`**. -/
theorem compactG2_transitive_sphere6 (v : Vec7R) (hv : dotProduct v v = 1) : ∃ g : CompactG2, g.1.1 *ᵥ e0 = v :=
  let ⟨g, hg, _⟩ := exists_g2_det_one_mulVec_e0 v hv; ⟨g, hg⟩

theorem compactG2_det_eq_one (g : CompactG2) : g.1.1.det = 1 := by
  have hv : dotProduct (g.1.1 *ᵥ e0) (g.1.1 *ᵥ e0) = 1 := by rw [orth_dot g.1]; simp [e0, basis7, dotProduct, Fin.sum_univ_succ]
  obtain ⟨h, hh, hdet⟩ := exists_g2_det_one_mulVec_e0 (g.1.1 *ᵥ e0) hv
  have hfix : (h⁻¹ * g).1.1 *ᵥ e0 = e0 := by
    change ((h⁻¹).1.1 * g.1.1) *ᵥ e0 = e0; rw [g2_inv_val h, ← Matrix.mulVec_mulVec, ← hh, Matrix.mulVec_mulVec, orth_t_mul h.1, Matrix.one_mulVec]
  obtain ⟨U, hU⟩ := (mem_range_su3ToG2_iff (h⁻¹ * g)).mpr hfix
  have hg_eq : g = h * su3ToG2 U := by rw [hU, mul_inv_cancel_left]
  rw [hg_eq]; change (h.1.1 * (su3ToG2 U).1.1).det = 1; rw [Matrix.det_mul, hdet, su3ToG2_det U, one_mul]

/-- **Exact Trivial Center of `CompactG2` (`Z(G₂) = {1}`):** every central element is `1`. -/
theorem compactG2_center_trivial (g : CompactG2) (hg : g ∈ Subgroup.center CompactG2) : g = 1 := by
  let t : CompactG2 := g2Torus (Real.pi / 2) (Real.pi / 2)
  have ht_fix : t.1.1 *ᵥ (g.1.1 *ᵥ e0) = g.1.1 *ᵥ e0 := by
    have h := congrArg (fun x : CompactG2 => x.1.1 *ᵥ e0) (Subgroup.mem_center_iff.mp hg t).symm
    change (g.1.1 * t.1.1) *ᵥ e0 = (t.1.1 * g.1.1) *ᵥ e0 at h; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have hte : t.1.1 *ᵥ e0 = e0 := su3ToG2_fix_e0 _; rw [hte] at h; exact h.symm
  have ht_diag : su3TorusDiag (Real.pi / 2) (Real.pi / 2) = ![Complex.I, Complex.I, -1] := funext fun k => by
    fin_cases k
    · simp [su3TorusDiag, Complex.exp_mul_I]
    · simp [su3TorusDiag, Complex.exp_mul_I]
    · change Complex.exp (-(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1
      rw [show -(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hw_col (w : Vec7R) (hw : t.1.1 *ᵥ w = w) : w = w 0 • e0 := by
    have hrc := congrArg toRC3 hw; change toRC3 (su3ToG2Mat (su3Torus (Real.pi / 2) (Real.pi / 2)).1 *ᵥ w) = toRC3 w at hrc
    rw [toRC3_su3ToG2Mat_mulVec] at hrc; have h2 := congrArg Prod.snd hrc
    have hz : (toRC3 w).2 = 0 := funext fun k => by
      have hk := congrFun h2 k; simp only [su3Torus, ht_diag, Matrix.mulVec_diagonal] at hk
      fin_cases k <;> (have hr := congrArg Complex.re hk; have hi := congrArg Complex.im hk; exact Complex.ext (by simp at hr hi ⊢; linarith) (by simp at hr hi ⊢; linarith))
    rw [← ofRC3_toRC3 w, show toRC3 w = (w 0, 0) from Prod.ext rfl hz]; funext k; fin_cases k <;> simp [ofRC3, e0, basis7]
  let c : ℝ := (g.1.1 *ᵥ e0) 0; have hge0 : g.1.1 *ᵥ e0 = c • e0 := hw_col _ ht_fix
  have hc_sq : c ^ 2 = 1 := by
    have hd := orth_dot g.1 e0 e0; rw [hge0, smul_dotProduct, dotProduct_smul] at hd
    have he1 : dotProduct e0 e0 = 1 := by simp [e0, basis7, dotProduct, Fin.sum_univ_succ]
    rw [he1] at hd; simpa [sq] using hd
  have hg_unit (v : Vec7R) (hv : dotProduct v v = 1) : g.1.1 *ᵥ v = c • v := by
    obtain ⟨h, hh⟩ := compactG2_transitive_sphere6 v hv
    have hcomm := congrArg (fun x : CompactG2 => x.1.1 *ᵥ e0) (Subgroup.mem_center_iff.mp hg h).symm
    change (g.1.1 * h.1.1) *ᵥ e0 = (h.1.1 * g.1.1) *ᵥ e0 at hcomm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh, hge0, Matrix.mulVec_smul, hh] at hcomm; exact hcomm
  have hbasis_unit (k : Fin 7) : dotProduct (basis7 k) (basis7 k) = 1 := by simp [basis7, dotProduct, Pi.single_apply]
  have hcross01 : octCross e0 (basis7 1) = basis7 2 := funext fun k => by fin_cases k <;> simp [octEps_eval_all, e0, basis7]
  have hc_one : c = 1 := by
    have h := g.2 e0 (basis7 1)
    rw [hcross01, hg_unit (basis7 2) (hbasis_unit 2), hg_unit e0 (hbasis_unit 0), hg_unit (basis7 1) (hbasis_unit 1),
      octCross_smul_left, octCross_smul_right, hcross01, smul_smul] at h
    have h2 := congrFun h 2; simp only [basis7, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2; nlinarith [hc_sq]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun k => ?_
  change g.1.1 *ᵥ basis7 k = (1 : Mat7R) *ᵥ basis7 k; rw [Matrix.one_mulVec, hg_unit (basis7 k) (hbasis_unit k), hc_one, one_smul]

theorem compactG2_center_eq_bot : Subgroup.center CompactG2 = ⊥ :=
  eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (compactG2_center_trivial g hg)

/-- Concrete non-vacuity: `CompactG2` is non-Abelian, `g2Torus` and `su3ToG2` are nontrivial, and
`su3CenterOmega` is nontrivial and non-central inside `CompactG2`. -/
theorem compactG2_nonvacuity :
    g2Torus (Real.pi / 2) (Real.pi / 2) ≠ 1 ∧ su3ToG2 su3CenterOmega ≠ 1 ∧
    su3ToG2 su3CenterOmega ∉ Subgroup.center CompactG2 ∧ ∃ g h : CompactG2, g * h ≠ h * g := by
  have ht_ne : g2Torus (Real.pi / 2) (Real.pi / 2) ≠ 1 := fun h => by
    have htr := congrArg (fun g : CompactG2 => g.1.1.trace) h; rw [g2Torus_trace] at htr
    have h1 : (1 : CompactG2).1.1.trace = 7 := by simp [Matrix.trace, Matrix.diag_apply]
    rw [h1, Real.cos_pi_div_two, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.cos_pi] at htr; norm_num at htr
  have hom_ne : su3ToG2 su3CenterOmega ≠ 1 := fun h => by
    have h00 := congrArg (fun U : CompactSU 3 => U.1 0 0) (su3ToG2_injective (h.trans (map_one su3ToG2).symm))
    rw [su3CenterOmega_val] at h00; exact su3Omega_ne_one (by simpa using h00)
  refine ⟨ht_ne, hom_ne, fun hc => hom_ne (compactG2_center_trivial _ hc), g2Torus (Real.pi / 2) (Real.pi / 2), rot01 0 1 (by norm_num), fun h => ?_⟩
  have he := congrArg (fun x : CompactG2 => (x.1.1 *ᵥ e0) 2) h
  change (((g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 * (rot01 0 1 (by norm_num)).1.1) *ᵥ e0) 2 =
    (((rot01 0 1 (by norm_num)).1.1 * (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1) *ᵥ e0) 2 at he
  have hte : (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 *ᵥ e0 = e0 := su3ToG2_fix_e0 _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rot01_mulVec_e0, hte, rot01_mulVec_e0] at he; simp only [zero_smul, zero_add, one_smul] at he
  have h2 : ((g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 *ᵥ basis7 1) 2 = 1 := by
    have hrc := congrArg (fun p => (p.2 0).im) (toRC3_su3ToG2Mat_mulVec (su3Torus (Real.pi / 2) (Real.pi / 2)).1 (basis7 1))
    simpa [g2Torus, su3ToG2, toRC3, basis7, su3Torus, su3TorusDiag, Matrix.mulVec_diagonal, Complex.exp_mul_I] using hrc
  rw [h2] at he; simp [basis7] at he

/-- Master summary theorem for the compact exceptional Lie group `CompactG2 = Aut(Im 𝕆) ⊂ SO(7)`. -/
theorem compact_g2_octonion_group_master :
    (∀ u v : Vec7R, octCross u v = -octCross v u ∧ dotProduct (octCross u v) u = 0 ∧
      dotProduct (octCross u v) v = 0 ∧ dotProduct (octCross u v) (octCross u v) = dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2) ∧
    (IsClosed (CompactG2 : Set (Matrix.orthogonalGroup (Fin 7) ℝ)) ∧ Measure.IsHaarMeasure g2HaarMeasure ∧
      Measure.IsMulRightInvariant g2HaarMeasure ∧ IsProbabilityMeasure g2HaarMeasure ∧
      (∀ (μ : Measure CompactG2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = g2HaarMeasure)) ∧
    (Function.Injective su3ToG2 ∧ (∀ g : CompactG2, g ∈ Set.range su3ToG2 ↔ g.1.1 *ᵥ e0 = e0) ∧
      (∀ θ₁ θ₂ : ℝ, (g2Torus θ₁ θ₂).1.1.trace = 1 + 2 * Real.cos θ₁ + 2 * Real.cos θ₂ + 2 * Real.cos (θ₁ + θ₂) ∧
        ((g2Torus θ₁ θ₂).1.1.trace : ℂ) = g2Char 1 0 θ₁ θ₂)) ∧
    ((∀ v : Vec7R, dotProduct v v = 1 → ∃ g : CompactG2, g.1.1 *ᵥ e0 = v) ∧
      (∀ g : CompactG2, g.1.1.det = 1) ∧ Subgroup.center CompactG2 = ⊥ ∧ (∃ g h : CompactG2, g * h ≠ h * g)) :=
  ⟨fun u v => ⟨octCross_skew u v, dotProduct_octCross_left u v, dotProduct_octCross_right u v, octCross_lagrange u v⟩,
   ⟨isClosed_compactG2, g2HaarMeasure_isHaarMeasure, g2HaarMeasure_isMulRightInvariant, g2HaarMeasure_isProbability, fun μ _ _ => g2HaarMeasure_unique μ⟩,
   ⟨su3ToG2_injective, mem_range_su3ToG2_iff, fun θ₁ θ₂ => ⟨g2Torus_trace θ₁ θ₂, g2Torus_trace_eq_g2Char_10 θ₁ θ₂⟩⟩,
   ⟨compactG2_transitive_sphere6, compactG2_det_eq_one, compactG2_center_eq_bot, compactG2_nonvacuity.2.2.2⟩⟩

end
end EverythingIsALie.CompactLie.G2Group
