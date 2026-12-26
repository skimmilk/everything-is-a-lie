/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalSOEquivariance
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.KatoGrassmannianLift

/-!
# Spin Block Embeddings, Planar Rotations, and Local Sections

Provides the algebraic and topological infrastructure linking `Spin(k)` principal bundles to
low-dimensional geometric spin double covers:

1. **Clifford and Spin coordinate embeddings (`cliffordEmbed`, `spinEmbed`):**
   for any injection `ι : Fin a ↪ Fin b`, embeds `RealClifford false a →ₐ[ℝ] RealClifford false b`
   and `SpinGroup a →* SpinGroup b` continuously, preserving `-1`, acting as `spinToSO a g` on
   `Set.range ι` and as the identity on `(Set.range ι)ᶜ`, and commuting on disjoint index ranges.
2. **Planar rotations in `Spin(m)` (`spinPlanarRot`):**
   explicit continuous lift of `planarRot i j hij α ∈ SO(m)` via `circleToSpinTwo`, with
   `spinPlanarRot m i j hij (2 * π) = -1`.
3. **Continuous local sections (`exists_local_section_spinToSO`,
   `exists_local_section_spinPrincipal`):**
   continuous local sections around every point for `spinToSO m` and for the principal quotient
   `PrincipalTotal → (spinStructure k N m).B` (using `katoRot` and compactness).
-/

noncomputable section

open Matrix Set Metric Topology CliffordAlgebra
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Clifford and Spin Coordinate Embeddings `Fin a ↪ Fin b` -/

/-- Extend `v : Fin a → ℝ` by zero along an injection `ι : Fin a ↪ Fin b`. -/
def extendByZero {a b : ℕ} (ι : Fin a ↪ Fin b) (v : Fin a → ℝ) : Fin b → ℝ :=
  fun r => if h : ∃ j, ι j = r then v h.choose else 0

lemma extendByZero_apply_eq {a b : ℕ} (ι : Fin a ↪ Fin b) (v : Fin a → ℝ) (j : Fin a) :
    extendByZero ι v (ι j) = v j := by
  have hex : ∃ i, ι i = ι j := ⟨j, rfl⟩
  simp only [extendByZero, dif_pos hex]; exact congrArg v (ι.injective hex.choose_spec)

lemma extendByZero_apply_notMem {a b : ℕ} (ι : Fin a ↪ Fin b) (v : Fin a → ℝ) {r : Fin b}
    (hr : r ∉ Set.range ι) : extendByZero ι v r = 0 := by
  simp only [extendByZero, dif_neg (show ¬ ∃ j, ι j = r from hr)]

lemma extendByZero_single {a b : ℕ} (ι : Fin a ↪ Fin b) (j : Fin a) :
    extendByZero ι (Pi.single j (1 : ℝ)) = Pi.single (ι j) (1 : ℝ) := by
  funext r; by_cases hr : r ∈ Set.range ι
  · rcases hr with ⟨i, rfl⟩; rw [extendByZero_apply_eq, Pi.single_apply, Pi.single_apply]; simp [ι.injective.eq_iff]
  · rw [extendByZero_apply_notMem ι _ hr, Pi.single_eq_of_ne (fun h => hr ⟨j, h.symm⟩)]

private def extendByZeroLinear {a b : ℕ} (ι : Fin a ↪ Fin b) : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) where
  toFun := extendByZero ι
  map_add' _ _ := funext fun r => by
    by_cases hr : r ∈ Set.range ι
    · rcases hr with ⟨_, rfl⟩; simp [extendByZero_apply_eq]
    · simp [extendByZero_apply_notMem ι _ hr]
  map_smul' _ _ := funext fun r => by
    by_cases hr : r ∈ Set.range ι
    · rcases hr with ⟨_, rfl⟩; simp [extendByZero_apply_eq]
    · simp [extendByZero_apply_notMem ι _ hr]

private lemma sum_extendByZero_sq {a b : ℕ} (ι : Fin a ↪ Fin b) (v : Fin a → ℝ) :
    ∑ r : Fin b, extendByZero ι v r * extendByZero ι v r = ∑ j : Fin a, v j * v j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)),
    Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
  · exact Finset.sum_congr rfl fun j _ => by rw [extendByZero_apply_eq]
  · intro r _ hr; rw [extendByZero_apply_notMem ι _ (fun ⟨j, hj⟩ => hr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)), mul_zero]

/-- Algebra homomorphism `RealClifford false a →ₐ[ℝ] RealClifford false b` induced by `ι : Fin a ↪ Fin b`. -/
def cliffordEmbed {a b : ℕ} (ι : Fin a ↪ Fin b) : RealClifford false a →ₐ[ℝ] RealClifford false b :=
  CliffordAlgebra.lift (euclidQuadForm (pinSign false) a)
    ⟨(CliffordAlgebra.ι (euclidQuadForm (pinSign false) b)).comp (extendByZeroLinear ι), fun v => by
      change CliffordAlgebra.ι _ (extendByZero ι v) * CliffordAlgebra.ι _ (extendByZero ι v) = _
      rw [CliffordAlgebra.ι_sq_scalar]; congr 1
      change pinSign false * ∑ r : Fin b, extendByZero ι v r * extendByZero ι v r = pinSign false * ∑ j : Fin a, v j * v j
      rw [sum_extendByZero_sq]⟩

@[simp] lemma cliffordEmbed_ι {a b : ℕ} (ι : Fin a ↪ Fin b) (v : Fin a → ℝ) :
    cliffordEmbed ι (CliffordAlgebra.ι (euclidQuadForm (pinSign false) a) v) =
      CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (extendByZero ι v) := CliffordAlgebra.lift_ι_apply _ _ v

lemma cliffordEmbed_involute {a b : ℕ} (ι : Fin a ↪ Fin b) (x : RealClifford false a) :
    involute (cliffordEmbed ι x) = cliffordEmbed ι (involute x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap _ => simp | ι _ => simp [involute_ι] | mul _ _ hx hy => simp [map_mul, hx, hy] | add _ _ hx hy => simp [map_add, hx, hy]

lemma cliffordEmbed_cliffAdj {a b : ℕ} (ι : Fin a ↪ Fin b) (x : RealClifford false a) :
    cliffAdj false (cliffordEmbed ι x) = cliffordEmbed ι (cliffAdj false x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap _ => simp [cliffAdj_algebraMap] | ι _ => simp [cliffAdj_ι, map_smul]
  | mul _ _ hx hy => simp [cliffAdj_mul, map_mul, hx, hy] | add _ _ hx hy => simp [map_add, hx, hy]

private lemma cliffordEmbed_cliffBasis_comm_ι_single {a b : ℕ} (ι : Fin a ↪ Fin b)
    (S : Finset (Fin a)) {r : Fin b} (hr : r ∉ Set.range ι) :
    cliffordEmbed ι (cliffBasis false S) * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) =
      ((-1 : ℝ) ^ S.card) • (CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) *
          cliffordEmbed ι (cliffBasis false S)) := by
  have hl : ∀ l : List (Fin a),
      cliffordEmbed ι (l.foldr (fun j acc => if j ∈ S then CliffordAlgebra.ι (euclidQuadForm (pinSign false) a) (Pi.single j 1) * acc else acc) 1) *
        CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) =
      ((-1 : ℝ) ^ (l.filter (· ∈ S)).length) • (CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) *
          cliffordEmbed ι (l.foldr (fun j acc => if j ∈ S then CliffordAlgebra.ι (euclidQuadForm (pinSign false) a) (Pi.single j 1) * acc else acc) 1)) := by
    intro l; induction l with
    | nil => simp
    | cons j t ih =>
      by_cases hj : j ∈ S
      · have hanti : CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single (ι j) 1) *
            CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) =
            -(CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) *
              CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single (ι j) 1)) := by
          have h := ι_single_mul_ι_single false (ι j) r; rwa [if_neg (fun h => hr ⟨j, h⟩)] at h
        simp only [List.foldr_cons, if_pos hj, map_mul, cliffordEmbed_ι, extendByZero_single,
          show ((j :: t).filter (· ∈ S)).length = (t.filter (· ∈ S)).length + 1 by simp [hj], pow_succ']
        rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, hanti, neg_mul, smul_neg, ← neg_one_smul ℝ, smul_smul, mul_assoc]
      · simp only [List.foldr_cons, if_neg hj, List.filter_cons, decide_eq_false hj]; exact ih
  have hlen : ((List.finRange a).filter (· ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange a).filter _)]; congr 1; ext j; simp
  simpa [cliffBasis, hlen] using hl (List.finRange a)

/-- An even element of `RealClifford false a` embedded along `ι` commutes with every generator
`ι(e_r)` for `r ∉ Set.range ι`. -/
lemma cliffordEmbed_even_comm_ι_single {a b : ℕ} (ι : Fin a ↪ Fin b)
    {x : RealClifford false a} (heven : involute x = x) {r : Fin b} (hr : r ∉ Set.range ι) :
    cliffordEmbed ι x * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) =
      CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) * cliffordEmbed ι x := by
  let u := cliffordEquivSpinor false a x
  have hx_eq : x = ∑ S : Finset (Fin a), u S • cliffBasis false S :=
    ((cliffordEquivSpinor false a).symm_apply_apply x).symm
  have hodd : ∀ S : Finset (Fin a), (-1 : ℝ) ^ S.card ≠ 1 → u S = 0 := fun S hne => by
    have hi := congrArg (fun z => cliffordEquivSpinor false a z S) heven
    rw [hx_eq] at hi
    simp only [map_sum, map_smul, involute_cliffBasis, cliffordEquivSpinor,
      LinearEquiv.coe_ofLinearMap, cliffordToSpinor_cliffBasis, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    exact (mul_eq_zero.mp (by linarith : ((-1 : ℝ) ^ S.card - 1) * u S = 0)).resolve_left (sub_ne_zero.mpr hne)
  rw [hx_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : (-1 : ℝ) ^ S.card = 1
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, cliffordEmbed_cliffBasis_comm_ι_single ι S hr, hS, one_smul]
  · simp [hodd S hS]

/-- Continuous group homomorphism `SpinGroup a →* SpinGroup b` induced by `ι : Fin a ↪ Fin b`. -/
def spinEmbed {a b : ℕ} (ι : Fin a ↪ Fin b) : SpinGroup a →* SpinGroup b where
  toFun g :=
    let y : RealClifford false b := cliffordEmbed ι g.1.1
    have hy_inv : involute y = y := (cliffordEmbed_involute ι g.1.1).trans (congrArg _ g.2)
    have hy_adj1 : cliffAdj false y * y = 1 := by rw [cliffordEmbed_cliffAdj, ← map_mul, g.1.2.2.1, map_one]
    have hy_adj2 : y * cliffAdj false y = 1 := by rw [cliffordEmbed_cliffAdj, ← map_mul, g.1.2.2.2.1, map_one]
    have hy_conj : ∀ w : Fin b → ℝ, involute y * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) w * cliffAdj false y ∈
          LinearMap.range (CliffordAlgebra.ι (euclidQuadForm (pinSign false) b)) := fun w => by
      let wA : Fin a → ℝ := fun j => w (ι j)
      let wC : Fin b → ℝ := fun r => if r ∈ Set.range ι then 0 else w r
      have hw_split : w = extendByZero ι wA + wC := funext fun r => by
        by_cases hr : r ∈ Set.range ι
        · rcases hr with ⟨j, rfl⟩; simp [wA, wC, extendByZero_apply_eq]
        · dsimp only [Pi.add_apply, wC]; rw [if_neg hr, extendByZero_apply_notMem ι _ hr, zero_add]
      obtain ⟨uA, huA⟩ := g.1.2.2.2.2 wA
      have hA : involute y * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (extendByZero ι wA) * cliffAdj false y =
          CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (extendByZero ι uA) := by
        rw [hy_inv, ← cliffordEmbed_ι, cliffordEmbed_cliffAdj, ← map_mul, ← map_mul,
          show g.1.1 * CliffordAlgebra.ι (euclidQuadForm (pinSign false) a) wA * cliffAdj false g.1.1 =
            CliffordAlgebra.ι (euclidQuadForm (pinSign false) a) uA by simpa [g.2] using huA.symm, cliffordEmbed_ι]
      have hC : involute y * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) wC * cliffAdj false y =
          CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) wC := by
        have hwC_sum : wC = ∑ r : Fin b, wC r • Pi.single r (1 : ℝ) := by ext r; simp [Finset.sum_apply, Pi.single_apply]
        have hcomm : y * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) wC =
            CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) wC * y := by
          conv_lhs => rw [hwC_sum, map_sum]
          conv_rhs => rw [hwC_sum, map_sum]
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∈ Set.range ι
          · rw [show wC r = 0 from if_pos hr, zero_smul, map_zero, mul_zero, zero_mul]
          · rw [map_smul, mul_smul_comm, smul_mul_assoc, cliffordEmbed_even_comm_ι_single ι g.2 hr]
        rw [hy_inv, hcomm, mul_assoc, hy_adj2, mul_one]
      exact ⟨extendByZero ι uA + wC, by rw [hw_split, map_add, map_add, mul_add, add_mul, hA, hC]⟩
    ⟨⟨y, Or.inl hy_inv, hy_adj1, hy_adj2, hy_conj⟩, hy_inv⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (cliffordEmbed ι)))
  map_mul' g₁ g₂ := Subtype.ext (Subtype.ext (map_mul (cliffordEmbed ι) g₁.1.1 g₂.1.1))

lemma continuous_spinEmbed {a b : ℕ} (ι : Fin a ↪ Fin b) : Continuous (spinEmbed ι) := by
  have hlin : Continuous (cliffordEmbed ι : RealClifford false a → RealClifford false b) := by
    rw [show (cliffordEmbed ι : RealClifford false a → RealClifford false b) =
        (cliffordHomeoSpinor false b).symm ∘ ((cliffordEquivSpinor false b).toLinearMap.comp
          ((cliffordEmbed ι).toLinearMap.comp (cliffordEquivSpinor false a).symm.toLinearMap)) ∘
          cliffordHomeoSpinor false a from funext fun x => by simp [cliffordHomeoSpinor]]
    exact (cliffordHomeoSpinor false b).symm.continuous.comp
      ((LinearMap.continuous_of_finiteDimensional _).comp (cliffordHomeoSpinor false a).continuous)
  exact ((hlin.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

@[simp] lemma spinEmbed_neg_one {a b : ℕ} (ι : Fin a ↪ Fin b) : spinEmbed ι (-1 : SpinGroup a) = -1 :=
  Subtype.ext (Subtype.ext (by change cliffordEmbed ι (-1) = -1; rw [map_neg, map_one]))

@[simp] lemma spinEmbed_neg {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a) : spinEmbed ι (-g) = -spinEmbed ι g :=
  Subtype.ext (Subtype.ext (by change cliffordEmbed ι (-g.1.1) = -(cliffordEmbed ι g.1.1); exact map_neg _ _))

private lemma ι_false_injective {b : ℕ} :
    Function.Injective (CliffordAlgebra.ι (euclidQuadForm (pinSign false) b)) := fun u₁ u₂ hu =>
  funext fun i => by
    have := congrArg (fun z => cliffordEquivSpinor false b z {i}) hu
    rwa [cliffordEquivSpinor_ι_singleton, cliffordEquivSpinor_ι_singleton] at this

lemma spinToSO_spinEmbed_mulVec_extend {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a) (v : Fin a → ℝ) :
    (spinToSO b (spinEmbed ι g)).1 *ᵥ extendByZero ι v = extendByZero ι ((spinToSO a g).1 *ᵥ v) := by
  have h1 := pinToOrthogonal_mulVec false (spinEmbed ι g).1 (extendByZero ι v)
  have h2 := pinToOrthogonal_mulVec false g.1 v
  refine ι_false_injective (h1.trans ?_)
  change involute (cliffordEmbed ι g.1.1) * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (extendByZero ι v) *
    cliffAdj false (cliffordEmbed ι g.1.1) = _
  rw [cliffordEmbed_involute, cliffordEmbed_cliffAdj, ← cliffordEmbed_ι, ← map_mul, ← map_mul, ← h2, cliffordEmbed_ι]; rfl

lemma spinToSO_spinEmbed_mulVec_notMem {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a)
    {r : Fin b} (hr : r ∉ Set.range ι) : (spinToSO b (spinEmbed ι g)).1 *ᵥ Pi.single r (1 : ℝ) = Pi.single r 1 := by
  have h1 := pinToOrthogonal_mulVec false (spinEmbed ι g).1 (Pi.single r 1)
  refine ι_false_injective (h1.trans ?_)
  change involute (cliffordEmbed ι g.1.1) * CliffordAlgebra.ι (euclidQuadForm (pinSign false) b) (Pi.single r 1) *
    cliffAdj false (cliffordEmbed ι g.1.1) = _
  rw [cliffordEmbed_involute, g.2, cliffordEmbed_even_comm_ι_single ι g.2 hr, mul_assoc,
    cliffordEmbed_cliffAdj, ← map_mul, g.1.2.2.2.1, map_one, mul_one]

lemma spinToSO_spinEmbed_apply_mem {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a) (i j : Fin a) :
    (spinToSO b (spinEmbed ι g)).1 (ι i) (ι j) = (spinToSO a g).1 i j := by
  have h := congrFun (spinToSO_spinEmbed_mulVec_extend ι g (Pi.single j 1)) (ι i)
  rw [extendByZero_single, extendByZero_apply_eq] at h; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

lemma spinToSO_spinEmbed_apply_notMem_left {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a)
    {r : Fin b} (hr : r ∉ Set.range ι) (j : Fin a) : (spinToSO b (spinEmbed ι g)).1 r (ι j) = 0 := by
  have h := congrFun (spinToSO_spinEmbed_mulVec_extend ι g (Pi.single j 1)) r
  rw [extendByZero_single, extendByZero_apply_notMem ι _ hr] at h; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

lemma spinToSO_spinEmbed_apply_notMem_right {a b : ℕ} (ι : Fin a ↪ Fin b) (g : SpinGroup a)
    (r : Fin b) {s : Fin b} (hs : s ∉ Set.range ι) : (spinToSO b (spinEmbed ι g)).1 r s = if r = s then 1 else 0 := by
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (spinToSO_spinEmbed_mulVec_notMem ι g hs) r

/-- Embeddings on disjoint coordinate subsets commute inside `SpinGroup b`. -/
lemma spinEmbed_comm_of_disjoint {a₁ a₂ b : ℕ} (ι₁ : Fin a₁ ↪ Fin b) (ι₂ : Fin a₂ ↪ Fin b)
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) (g₁ : SpinGroup a₁) (g₂ : SpinGroup a₂) :
    spinEmbed ι₁ g₁ * spinEmbed ι₂ g₂ = spinEmbed ι₂ g₂ * spinEmbed ι₁ g₁ := by
  apply Subtype.ext; apply Subtype.ext
  change cliffordEmbed ι₁ g₁.1.1 * cliffordEmbed ι₂ g₂.1.1 = cliffordEmbed ι₂ g₂.1.1 * cliffordEmbed ι₁ g₁.1.1
  have hind : ∀ y : RealClifford false a₂,
      cliffordEmbed ι₁ g₁.1.1 * cliffordEmbed ι₂ y = cliffordEmbed ι₂ y * cliffordEmbed ι₁ g₁.1.1 := by
    intro y; induction y using CliffordAlgebra.induction with
    | algebraMap r => simp [Algebra.commutes]
    | ι v =>
      rw [cliffordEmbed_ι]
      have hv : v = ∑ j : Fin a₂, v j • Pi.single j (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hex : extendByZero ι₂ v = ∑ j : Fin a₂, v j • Pi.single (ι₂ j) (1 : ℝ) := by
        calc extendByZero ι₂ v = extendByZeroLinear ι₂ (∑ j : Fin a₂, v j • Pi.single j (1 : ℝ)) := by rw [← hv]; rfl
          _ = ∑ j : Fin a₂, v j • extendByZero ι₂ (Pi.single j (1 : ℝ)) := by simp [map_sum, map_smul]; rfl
          _ = ∑ j : Fin a₂, v j • Pi.single (ι₂ j) (1 : ℝ) := Finset.sum_congr rfl fun j _ => by rw [extendByZero_single]
      rw [hex, map_sum, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc,
        cliffordEmbed_even_comm_ι_single ι₁ g₁.2 (fun h => Set.disjoint_left.mp hdisj h ⟨j, rfl⟩)]
    | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
    | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  exact hind g₂.1.1

/-! ### 2. Planar Rotations `spinPlanarRot` in `SpinGroup m` -/

/-- Coordinate injection `Fin 2 ↪ Fin m` sending `0 ↦ i` and `1 ↦ j` (`i ≠ j`). -/
def fin2Embed {m : ℕ} (i j : Fin m) (hij : i ≠ j) : Fin 2 ↪ Fin m where
  toFun a := if a = 0 then i else j
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all [hij.symm]

@[simp] lemma fin2Embed_zero {m : ℕ} (i j : Fin m) (hij : i ≠ j) : fin2Embed i j hij 0 = i := rfl
@[simp] lemma fin2Embed_one {m : ℕ} (i j : Fin m) (hij : i ≠ j) : fin2Embed i j hij 1 = j := rfl

/-- Continuous lift of `planarRot i j hij α ∈ SO(m)` into `SpinGroup m`. -/
def spinPlanarRot (m : ℕ) (i j : Fin m) (hij : i ≠ j) (α : ℝ) : SpinGroup m :=
  spinEmbed (fin2Embed i j hij) (circleToSpinTwo (Circle.exp (α / 2)))

lemma continuous_spinPlanarRot (m : ℕ) (i j : Fin m) (hij : i ≠ j) : Continuous (spinPlanarRot m i j hij) := by
  let e01 : RealClifford false 2 := CliffordAlgebra.ι _ (Pi.single 0 1) * CliffordAlgebra.ι _ (Pi.single 1 1)
  have hcl : Continuous (fun u : Circle => (circleToSpinTwo u).1.1) := by
    rw [show (fun u : Circle => (circleToSpinTwo u).1.1) = fun u : Circle => (cliffordHomeoSpinor false 2).symm
        ((u : ℂ).re • cliffordEquivSpinor false 2 1 + (u : ℂ).im • cliffordEquivSpinor false 2 e01) from
      funext fun u => by
        change (circleToSpinTwo u).1.1 = (cliffordEquivSpinor false 2).symm _
        rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.symm_apply_apply]
        simp [circleToSpinTwo, Algebra.algebraMap_eq_smul_one, e01]; rfl]
    exact (cliffordHomeoSpinor false 2).symm.continuous.comp <|
      ((Complex.continuous_re.comp continuous_subtype_val).smul continuous_const).add
        ((Complex.continuous_im.comp continuous_subtype_val).smul continuous_const)
  have hcirc : Continuous (circleToSpinTwo : Circle → SpinGroup 2) := (hcl.subtype_mk _).subtype_mk _
  exact (continuous_spinEmbed _).comp (hcirc.comp (Circle.exp.continuous.comp (continuous_id.div_const 2)))

lemma spinPlanarRot_zero (m : ℕ) (i j : Fin m) (hij : i ≠ j) : spinPlanarRot m i j hij 0 = 1 := by simp [spinPlanarRot]

lemma spinPlanarRot_add (m : ℕ) (i j : Fin m) (hij : i ≠ j) (α β : ℝ) :
    spinPlanarRot m i j hij (α + β) = spinPlanarRot m i j hij α * spinPlanarRot m i j hij β := by
  unfold spinPlanarRot
  rw [show Circle.exp ((α + β) / 2) = Circle.exp (α / 2) * Circle.exp (β / 2) from Subtype.ext (by
    change Complex.exp (↑((α + β) / 2) * Complex.I) = Complex.exp (↑(α / 2) * Complex.I) * Complex.exp (↑(β / 2) * Complex.I)
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_div]), map_mul, map_mul]

lemma spinPlanarRot_two_pi (m : ℕ) (i j : Fin m) (hij : i ≠ j) : spinPlanarRot m i j hij (2 * Real.pi) = -1 := by
  unfold spinPlanarRot
  rw [show Circle.exp (2 * Real.pi / 2) = -1 from Subtype.ext (by
    change Complex.exp (↑(2 * Real.pi / 2) * Complex.I) = -1
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Complex.exp_pi_mul_I]),
    show circleToSpinTwo (-1 : Circle) = -1 from Subtype.ext (Subtype.ext (by
      change algebraMap ℝ (RealClifford false 2) (-1 : ℂ).re + (-1 : ℂ).im • _ = -1; simp)), spinEmbed_neg_one]

lemma spinToSO_circleToSpinTwo (u : Circle) :
    (spinToSO 2 (circleToSpinTwo u)).1 =
      !![(u : ℂ).re ^ 2 - (u : ℂ).im ^ 2, -(2 * (u : ℂ).re * (u : ℂ).im);
         2 * (u : ℂ).re * (u : ℂ).im, (u : ℂ).re ^ 2 - (u : ℂ).im ^ 2] := by
  let a : ℝ := (u : ℂ).re; let b : ℝ := (u : ℂ).im
  let e0 := CliffordAlgebra.ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 (1 : ℝ))
  let e1 := CliffordAlgebra.ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 (1 : ℝ))
  have hm1 : algebraMap ℝ (RealClifford false 2) (pinSign false) = -1 := by simp [pinSign]
  have he00 : e0 * e0 = -1 := by have h := ι_single_mul_ι_single false (0 : Fin 2) 0; rw [if_pos rfl] at h; exact h.trans hm1
  have he11 : e1 * e1 = -1 := by have h := ι_single_mul_ι_single false (1 : Fin 2) 1; rw [if_pos rfl] at h; exact h.trans hm1
  have he10 : e1 * e0 = -(e0 * e1) := by have h := ι_single_mul_ι_single false (1 : Fin 2) 0; rwa [if_neg (by decide)] at h
  have h1 : e0 * (e0 * e1) = -e1 := by rw [← mul_assoc, he00, neg_one_mul]
  have h2 : e1 * (e0 * e1) = e0 := by rw [← mul_assoc, he10, neg_mul, mul_assoc, he11, mul_neg, mul_one, neg_neg]
  have h3 : (e0 * e1) * e0 = e1 := by rw [mul_assoc, he10, mul_neg, ← mul_assoc, he00, neg_one_mul, neg_neg]
  have h4 : (e0 * e1) * e1 = -e0 := by rw [mul_assoc, he11, mul_neg, mul_one]
  have hinv_x : involute (circleToSpinTwo u).1.1 = a • (1 : RealClifford false 2) + b • (e0 * e1) := by
    rw [(circleToSpinTwo u).2]; change algebraMap ℝ _ a + b • (e0 * e1) = _; rw [Algebra.algebraMap_eq_smul_one]
  have hadj_x : cliffAdj false (circleToSpinTwo u).1.1 = a • (1 : RealClifford false 2) + (-b) • (e0 * e1) := by
    change cliffAdj false (algebraMap ℝ _ a + b • (e0 * e1)) = _
    rw [map_add, map_smul, cliffAdj_algebraMap, Algebra.algebraMap_eq_smul_one, cliffAdj_mul, cliffAdj_ι,
      cliffAdj_ι, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc, pinSign_mul_self,
      mul_one, he10, smul_neg, neg_smul]
  have hcol0 : involute (circleToSpinTwo u).1.1 * e0 * cliffAdj false (circleToSpinTwo u).1.1 =
      (a ^ 2 - b ^ 2) • e0 + (2 * a * b) • e1 := by
    rw [hinv_x, hadj_x]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2, h3, smul_neg]; module
  have hcol1 : involute (circleToSpinTwo u).1.1 * e1 * cliffAdj false (circleToSpinTwo u).1.1 =
      (-(2 * a * b)) • e0 + (a ^ 2 - b ^ 2) • e1 := by
    rw [hinv_x, hadj_x]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h2, h4, neg_mul, h1, smul_neg]; module
  ext r s
  have hι : CliffordAlgebra.ι (euclidQuadForm (pinSign false) 2) ((spinToSO 2 (circleToSpinTwo u)).1 *ᵥ Pi.single s 1) =
      involute (circleToSpinTwo u).1.1 * CliffordAlgebra.ι (euclidQuadForm (pinSign false) 2) (Pi.single s 1) *
        cliffAdj false (circleToSpinTwo u).1.1 := pinToOrthogonal_mulVec false (circleToSpinTwo u).1 (Pi.single s 1)
  fin_cases s
  · have hval := congrArg (fun z => cliffordEquivSpinor false 2 z {r}) (hι.trans hcol0)
    rw [cliffordEquivSpinor_ι_singleton] at hval
    fin_cases r <;> simpa [Matrix.mulVec, dotProduct, Pi.single_apply, e0, e1, cliffordEquivSpinor_ι_singleton, a, b] using hval
  · have hval := congrArg (fun z => cliffordEquivSpinor false 2 z {r}) (hι.trans hcol1)
    rw [cliffordEquivSpinor_ι_singleton] at hval
    fin_cases r <;> simpa [Matrix.mulVec, dotProduct, Pi.single_apply, e0, e1, cliffordEquivSpinor_ι_singleton, a, b] using hval

/-- `spinToSO m (spinPlanarRot m i j hij α) = planarRot i j hij α`. -/
theorem spinToSO_spinPlanarRot (m : ℕ) (i j : Fin m) (hij : i ≠ j) (α : ℝ) :
    spinToSO m (spinPlanarRot m i j hij α) = planarRot i j hij α := by
  apply Subtype.ext; ext a b
  let g := circleToSpinTwo (Circle.exp (α / 2))
  have hcos : (Complex.exp (↑(α / 2) * Complex.I)).re ^ 2 - (Complex.exp (↑(α / 2) * Complex.I)).im ^ 2 = Real.cos α := by
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← Real.cos_two_mul', show 2 * (α / 2) = α by ring]
  have hsin : 2 * (Complex.exp (↑(α / 2) * Complex.I)).re * (Complex.exp (↑(α / 2) * Complex.I)).im = Real.sin α := by
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have := Real.sin_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at this; linarith
  have h2 : (spinToSO 2 g).1 = !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] := by
    change (spinToSO 2 (circleToSpinTwo (Circle.exp (α / 2)))).1 = _
    rw [spinToSO_circleToSpinTwo]; exact by
      change !![(Complex.exp (↑(α / 2) * Complex.I)).re ^ 2 - (Complex.exp (↑(α / 2) * Complex.I)).im ^ 2,
          -(2 * (Complex.exp (↑(α / 2) * Complex.I)).re * (Complex.exp (↑(α / 2) * Complex.I)).im);
        2 * (Complex.exp (↑(α / 2) * Complex.I)).re * (Complex.exp (↑(α / 2) * Complex.I)).im,
          (Complex.exp (↑(α / 2) * Complex.I)).re ^ 2 - (Complex.exp (↑(α / 2) * Complex.I)).im ^ 2] = _
      rw [hcos, hsin]
  have hrng : Set.range (fin2Embed i j hij) = {i, j} := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc⟩ => by fin_cases c <;> [exact Or.inl hc.symm; exact Or.inr hc.symm],
      fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
  have hm := fun x y => spinToSO_spinEmbed_apply_mem (fin2Embed i j hij) g x y
  change (spinToSO m (spinEmbed (fin2Embed i j hij) g)).1 a b = planarRotMat i j α a b
  by_cases ha : a = i <;> by_cases haj : a = j <;> by_cases hb : b = i <;> by_cases hbj : b = j
  all_goals try exact absurd (ha.symm.trans haj) hij
  all_goals try exact absurd (hb.symm.trans hbj) hij
  · rw [ha, hb]; simpa [h2, planarRotMat] using hm 0 0
  · rw [ha, hbj]; simpa [h2, planarRotMat, hij.symm] using hm 0 1
  · rw [ha, spinToSO_spinEmbed_apply_notMem_right _ g i (by rw [hrng]; simp [hb, hbj])]; simp [planarRotMat, hij, hb, hbj, Ne.symm hb]
  · rw [haj, hb]; simpa [h2, planarRotMat, hij, hij.symm] using hm 1 0
  · rw [haj, hbj]; simpa [h2, planarRotMat, hij.symm] using hm 1 1
  · rw [haj, spinToSO_spinEmbed_apply_notMem_right _ g j (by rw [hrng]; simp [hb, hbj])]; simp [planarRotMat, hij.symm, hb, hbj, Ne.symm hbj]
  · rw [hb]; simpa [planarRotMat, ha, haj, hij] using spinToSO_spinEmbed_apply_notMem_left (fin2Embed i j hij) g (by rw [hrng]; simp [ha, haj]) 0
  · rw [hbj]; simpa [planarRotMat, ha, haj, hij] using spinToSO_spinEmbed_apply_notMem_left (fin2Embed i j hij) g (by rw [hrng]; simp [ha, haj]) 1
  · rw [spinToSO_spinEmbed_apply_notMem_right _ g a (by rw [hrng]; simp [hb, hbj])]; simp [planarRotMat, ha, haj, hb, hbj]

/-! ### 3. Continuous Local Sections of `spinToSO` and `PrincipalTotal → BSpin` -/

/-- `spinToSO m : SpinGroup m →* SO(m)` is an open map. -/
lemma isOpenMap_spinToSO (m : ℕ) : IsOpenMap (spinToSO m) := by
  have hquot := (continuous_spinToSO m).isClosedMap.isQuotientMap (continuous_spinToSO m) (surjective_spinToSO m)
  intro U hU; rw [← hquot.isOpen_preimage]
  have hpre : spinToSO m ⁻¹' (spinToSO m '' U) = U ∪ (fun g : SpinGroup m => -g) ⁻¹' U := by
    ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]; constructor
    · rintro ⟨g', hg', hEq⟩
      rcases (spinToSO_eq_one_iff (g'⁻¹ * g)).mp (by rw [map_mul, map_inv, hEq, inv_mul_cancel]) with hpos | hneg
      · left; exact (by simpa [mul_assoc] using congrArg (g' * ·) hpos : g = g') ▸ hg'
      · right
        have hg'g : g = g' * (-1) := by simpa [mul_assoc] using congrArg (g' * ·) hneg
        exact (show -g = g' from Subtype.ext (Subtype.ext (by change -g.1.1 = g'.1.1; rw [congrArg (fun z : SpinGroup m => z.1.1) hg'g]; change -(g'.1.1 * (-1)) = g'.1.1; simp))).symm ▸ hg'
    · rintro (hg | hng)
      · exact ⟨g, hg, rfl⟩
      · exact ⟨-g, hng, by rw [show -g = g * (-1) from Subtype.ext (Subtype.ext (by change -g.1.1 = g.1.1 * (-1); simp)), map_mul, (spinToSO_eq_one_iff (-1 : SpinGroup m)).mpr (Or.inr rfl), mul_one]⟩
  exact hpre ▸ hU.union (hU.preimage ((((continuous_endo_realClifford false (-LinearMap.id)).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _))

/-- Around every `h₀ ∈ SpinGroup m`, `spinToSO m` admits a continuous local section on an open
neighborhood of `spinToSO m h₀` in `SO(m)`. -/
theorem exists_local_section_spinToSO (m : ℕ) (h₀ : SpinGroup m) :
    ∃ (U : Set (Matrix.specialOrthogonalGroup (Fin m) ℝ))
      (σ : Matrix.specialOrthogonalGroup (Fin m) ℝ → SpinGroup m),
      IsOpen U ∧ spinToSO m h₀ ∈ U ∧ ContinuousOn σ U ∧
      σ (spinToSO m h₀) = h₀ ∧ ∀ A ∈ U, spinToSO m (σ A) = A := by
  let ψ : SpinGroup m → ℝ := fun g => ⟪cliffordEquivSpinor false m g.1.1, cliffordEquivSpinor false m h₀.1.1⟫
  have hψ_cont : Continuous ψ := ((cliffordHomeoSpinor false m).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).inner continuous_const
  have hψ_h₀ : ψ h₀ = 1 := by
    dsimp only [ψ]; rw [real_inner_self_eq_norm_sq, show ‖cliffordEquivSpinor false m h₀.1.1‖ = 1 by
      change ‖cliffordRep false m h₀.1.1 (vacSpinor m)‖ = 1; rw [norm_cliffordRep_pin false h₀.1, vacSpinor]; simp]; norm_num
  have hψ_neg : ∀ g : SpinGroup m, ψ (-g) = -ψ g := fun g => by
    change ⟪cliffordEquivSpinor false m (-g.1.1), _⟫ = -⟪cliffordEquivSpinor false m g.1.1, _⟫; rw [map_neg, inner_neg_left]
  let K : Set (SpinGroup m) := {g | 1 / 2 ≤ ψ g}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_le continuous_const hψ_cont).isCompact
  have hK_inj : Function.Injective (fun g : K => spinToSO m g.1) := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hEq => by
    rcases (spinToSO_eq_one_iff (g₁⁻¹ * g₂)).mp (by rw [map_mul, map_inv, show spinToSO m g₁ = spinToSO m g₂ from hEq, inv_mul_cancel]) with hpos | hneg
    · exact Subtype.ext (by simpa [mul_assoc] using (congrArg (g₁ * ·) hpos).symm)
    · exfalso
      have hg2 : g₂ = -g₁ := Subtype.ext (Subtype.ext (by
        have h' : g₂ = g₁ * (-1) := by simpa [mul_assoc] using congrArg (g₁ * ·) hneg
        change g₂.1.1 = -g₁.1.1; rw [congrArg (fun z : SpinGroup m => z.1.1) h']; change g₁.1.1 * (-1) = -g₁.1.1; simp))
      have hle : (1 / 2 : ℝ) ≤ ψ g₂ := hg₂; rw [hg2, hψ_neg] at hle; linarith [show (1 / 2 : ℝ) ≤ ψ g₁ from hg₁]
  let V : Set (SpinGroup m) := {g | 1 / 2 < ψ g}
  have hV_sub : V ⊆ K := fun _ hg => le_of_lt (show 1 / 2 < ψ _ from hg)
  let U : Set (Matrix.specialOrthogonalGroup (Fin m) ℝ) := spinToSO m '' V
  have hU_sub : U ⊆ Set.range (fun g : K => spinToSO m g.1) := by rintro _ ⟨g, hgV, rfl⟩; exact ⟨⟨g, hV_sub hgV⟩, rfl⟩
  let eK := (((continuous_spinToSO m).comp continuous_subtype_val).isClosedEmbedding hK_inj).isEmbedding.toHomeomorph
  let σ : Matrix.specialOrthogonalGroup (Fin m) ℝ → SpinGroup m := fun A => if hA : A ∈ Set.range (fun g : K => spinToSO m g.1) then (eK.symm ⟨A, hA⟩).1 else h₀
  have hσ_eq : ∀ g : K, σ (spinToSO m g.1) = g.1 := fun g => by dsimp only [σ]; rw [dif_pos ⟨g, rfl⟩]; exact congrArg Subtype.val (eK.symm_apply_apply g)
  refine ⟨U, σ, isOpenMap_spinToSO m V (isOpen_lt continuous_const hψ_cont),
    ⟨h₀, by change (1 / 2 : ℝ) < ψ h₀; rw [hψ_h₀]; norm_num, rfl⟩,
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp (eK.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).congr
        fun A => by change (eK.symm ⟨A.1, hU_sub A.2⟩).1 = σ A.1; dsimp only [σ]; rw [dif_pos (hU_sub A.2)]),
    hσ_eq ⟨h₀, by change (1 / 2 : ℝ) ≤ ψ h₀; rw [hψ_h₀]; norm_num⟩,
    fun _ ⟨g, hgV, hEq⟩ => hEq ▸ by rw [hσ_eq ⟨g, hV_sub hgV⟩]⟩

private lemma continuousOn_katoRot_left {k N : ℕ} (P₀ : Grassmannian k N) :
    ContinuousOn (fun P : Grassmannian k N => katoRot P₀ P)
      {P | ‖matToCLM P₀.1 - matToCLM P.1‖ < katoDelta N} :=
  ContinuousOn.comp (g := fun pq : Grassmannian k N × Grassmannian k N => katoRot pq.1 pq.2)
    (f := fun P : Grassmannian k N => (P₀, P))
    (continuousOn_katoRot k N) (continuous_const.prodMk continuous_id).continuousOn fun _ h => h

private lemma specialOrthogonal_inv_val {N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    A⁻¹.1 = A.1ᵀ := by
  have h1 : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  calc A⁻¹.1 = (A.1ᵀ * A.1) * A⁻¹.1 := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1, Matrix.one_mul]
    _ = A.1ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- Around every `p₀ : PrincipalTotal (SpinGroup k) _ (RealSpinorSphere k (m + 1)) N`, the
principal quotient `PrincipalTotal → (spinStructure k N m).B` admits a continuous local section
on an open neighborhood of `Quotient.mk _ p₀`. -/
theorem exists_local_section_spinPrincipal (k N m : ℕ)
    (p₀ : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N) :
    ∃ (U : Set (spinStructure k N m).B)
      (σ : (spinStructure k N m).B → PrincipalTotal (SpinGroup k)
        ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N),
      IsOpen U ∧ Quotient.mk _ p₀ ∈ U ∧ ContinuousOn σ U ∧
      σ (Quotient.mk _ p₀) = p₀ ∧ ∀ b ∈ U, Quotient.mk _ (σ b) = b := by
  let ρ := (soToOrthogonal k).comp (spinToSO k); let E := RealSpinorSphere k (m + 1)
  let P₀ : Grassmannian k N := stiefelToGr p₀.frame
  let δ := katoDelta N; have hδ : 0 < δ := katoDelta_pos N
  let Ks : Set (Grassmannian k N × E) := {q | ‖matToCLM P₀.1 - matToCLM q.1.1‖ ≤ δ / 2 ∧ 1 / 2 ≤ ⟪q.2.1, p₀.fiber.1⟫}
  have hKs_cl : IsClosed Ks :=
    (isClosed_le (f := fun q : Grassmannian k N × E => ‖matToCLM P₀.1 - matToCLM q.1.1‖) (g := fun _ => δ / 2)
      ((continuous_const.sub ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp continuous_fst))).norm)
      continuous_const).inter
    (isClosed_le (f := fun _ : Grassmannian k N × E => (1 / 2 : ℝ)) (g := fun q => ⟪q.2.1, p₀.fiber.1⟫)
      continuous_const ((continuous_subtype_val.comp continuous_snd).inner continuous_const))
  have : CompactSpace Ks := isCompact_iff_compactSpace.mp hKs_cl.isCompact
  have hKs_lt : ∀ q : Ks, ‖matToCLM P₀.1 - matToCLM q.1.1.1‖ < δ := fun q => lt_of_le_of_lt q.2.1 (half_lt_self hδ)
  let mkP : Ks → PrincipalTotal (SpinGroup k) ρ E N := fun q => ⟨stiefelLeftMul (katoRot P₀ q.1.1) p₀.frame, q.1.2⟩
  have hmkP_cont : Continuous mkP := principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    ((continuous_stiefelLeftMul k N).comp
      (((continuousOn_katoRot_left P₀).comp_continuous (continuous_fst.comp continuous_subtype_val) hKs_lt).prodMk
        continuous_const)).prodMk (continuous_snd.comp continuous_subtype_val)
  let ψ : Ks → (spinStructure k N m).B := fun q => Quotient.mk _ (mkP q)
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ hEq => by
    have hgr : q₁.1.1 = q₂.1.1 := by
      have hm := congrArg (spinStructure k N m).map hEq
      change stiefelToGr (stiefelLeftMul (katoRot P₀ q₁.1.1) p₀.frame) =
        stiefelToGr (stiefelLeftMul (katoRot P₀ q₂.1.1) p₀.frame) at hm
      rwa [stiefelToGr_leftMul, stiefelToGr_leftMul, katoRot_smul (hKs_lt q₁), katoRot_smul (hKs_lt q₂)] at hm
    obtain ⟨g, hg⟩ := Quotient.exact hEq; dsimp only at hg
    have hgF : ρ g • (mkP q₁).frame = (mkP q₁).frame := by
      have h1 : ρ g • (mkP q₂).frame = (mkP q₁).frame := congrArg PrincipalTotal.frame hg
      rwa [show (mkP q₂).frame = (mkP q₁).frame by dsimp only [mkP]; rw [hgr]] at h1
    have hρ1 : ρ g = 1 := by
      have hmat : (mkP q₁).frame.1 * (ρ g).1ᵀ = (mkP q₁).frame.1 := congrArg Subtype.val hgF
      have hT : (ρ g).1ᵀ = 1 := by
        calc (ρ g).1ᵀ = ((mkP q₁).frame.1ᵀ * (mkP q₁).frame.1) * (ρ g).1ᵀ := by rw [(mkP q₁).frame.2, Matrix.one_mul]
          _ = 1 := by rw [Matrix.mul_assoc, hmat, (mkP q₁).frame.2]
      exact Subtype.ext (by simpa using congrArg Matrix.transpose hT)
    rcases (spinToSO_eq_one_iff g).mp (Subtype.ext (congrArg (fun M : Matrix.orthogonalGroup (Fin k) ℝ => M.1) hρ1)) with rfl | rfl
    · exact Subtype.ext (Prod.ext hgr (by simpa [one_smul] using (congrArg PrincipalTotal.fiber hg).symm))
    · exfalso
      have hfib : (-1 : SpinGroup k) • q₂.1.2 = q₁.1.2 := congrArg PrincipalTotal.fiber hg
      have hneg : ((-1 : SpinGroup k) • q₂.1.2).1 = -q₂.1.2.1 := PiLp.ext fun ⟨j, S⟩ => by
        change cliffordRep false k (-1) _ S = -(q₂.1.2.1 (j, S)); simp
      have hle1 : (1 / 2 : ℝ) ≤ ⟪q₁.1.2.1, p₀.fiber.1⟫ := q₁.2.2
      rw [← hfib, hneg, inner_neg_left] at hle1; linarith [show (1 / 2 : ℝ) ≤ ⟪q₂.1.2.1, p₀.fiber.1⟫ from q₂.2.2]
  have hρ_cont : Continuous ρ := (continuous_soToOrthogonal k).comp (continuous_spinToSO k)
  have : T2Space (spinStructure k N m).B := (spinStructure k N m).t2B
  have hψ_cont : Continuous ψ := continuous_quotient_mk'.comp hmkP_cont
  have hEmb : Topology.IsClosedEmbedding ψ := hψ_cont.isClosedEmbedding hψ_inj
  obtain ⟨U_SO, σ_SO, hU_SO_open, h1_U_SO, hσ_SO_cont, hσ_SO_1, hσ_SO_sec⟩ := exists_local_section_spinToSO k (1 : SpinGroup k)
  rw [map_one] at h1_U_SO hσ_SO_1
  have hframe_cont : Continuous (fun p : PrincipalTotal (SpinGroup k) ρ E N => p.frame) := continuous_fst.comp principalTotalHomeoProd.continuous
  have hgr_cont : Continuous (fun p : PrincipalTotal (SpinGroup k) ρ E N => stiefelToGr p.frame) := (continuous_stiefelToGr k N).comp hframe_cont
  let W₀ : Set (PrincipalTotal (SpinGroup k) ρ E N) := {p | ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.frame).1‖ < δ / 2}
  have hW₀_open : IsOpen W₀ := isOpen_lt ((continuous_const.sub ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp hgr_cont))).norm) continuous_const
  let Rmat : PrincipalTotal (SpinGroup k) ρ E N → Matrix (Fin k) (Fin k) ℝ := fun p => p₀.frame.1ᵀ * ((katoRot P₀ (stiefelToGr p.frame)).1ᵀ * p.frame.1)
  have hRmat_cont : ContinuousOn Rmat W₀ := continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_const.matrix_mul (((continuous_subtype_val.comp ((continuousOn_katoRot_left P₀).comp_continuous
      (hgr_cont.comp continuous_subtype_val) fun p => lt_of_lt_of_le (show ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.1.frame).1‖ < δ / 2 from p.2)
        (half_le_self hδ.le))).matrix_transpose).matrix_mul (continuous_subtype_val.comp (hframe_cont.comp continuous_subtype_val)))
  let W₁ : Set (PrincipalTotal (SpinGroup k) ρ E N) := W₀ ∩ {p | 0 < (Rmat p).det}
  have hRmat_p₀ : Rmat p₀ = 1 := by change p₀.frame.1ᵀ * ((katoRot P₀ P₀).1ᵀ * p₀.frame.1) = 1; rw [katoRot_self, OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, p₀.frame.2]
  have hp₀_W₁ : p₀ ∈ W₁ := ⟨by change ‖matToCLM P₀.1 - matToCLM P₀.1‖ < δ / 2; simp [half_pos hδ], by change 0 < (Rmat p₀).det; rw [hRmat_p₀, Matrix.det_one]; exact zero_lt_one⟩
  have hRmat_SO : ∀ p ∈ W₁, Rmat p ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ := fun p hp => by
    let A := katoRot P₀ (stiefelToGr p.frame); let G := stiefelLeftMul A⁻¹ p.frame
    have hG_eq : G.1 = A.1ᵀ * p.frame.1 := by change A⁻¹.1 * p.frame.1 = _; rw [specialOrthogonal_inv_val]
    have hG_gr : G.1 * G.1ᵀ = p₀.frame.1 * p₀.frame.1ᵀ := congrArg Subtype.val (show stiefelToGr G = P₀ by rw [stiefelToGr_leftMul, ← katoRot_smul (lt_of_lt_of_le hp.1 (half_le_self hδ.le)), inv_smul_smul])
    have horth : Rmat p ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
      change (p₀.frame.1ᵀ * (A.1ᵀ * p.frame.1))ᵀ * (p₀.frame.1ᵀ * (A.1ᵀ * p.frame.1)) = 1; rw [← hG_eq]
      calc (p₀.frame.1ᵀ * G.1)ᵀ * (p₀.frame.1ᵀ * G.1) = G.1ᵀ * (p₀.frame.1 * p₀.frame.1ᵀ) * G.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (G.1ᵀ * G.1) * (G.1ᵀ * G.1) := by rw [← hG_gr]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [G.2, Matrix.one_mul]
    have hsq : ((Rmat p).det) ^ 2 = 1 := by have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp horth); rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (Rmat p).det]
    exact ⟨horth, (sq_eq_one_iff.mp hsq).resolve_right fun h => by linarith [show 0 < (Rmat p).det from hp.2]⟩
  let Rso : PrincipalTotal (SpinGroup k) ρ E N → Matrix.specialOrthogonalGroup (Fin k) ℝ := fun p => if hp : p ∈ W₁ then ⟨Rmat p, hRmat_SO p hp⟩ else 1
  have hRso_p₀ : Rso p₀ = 1 := Subtype.ext (by dsimp only [Rso]; rw [dif_pos hp₀_W₁]; exact hRmat_p₀)
  have hRso_cont : ContinuousOn Rso W₁ := continuousOn_iff_continuous_domRestrict.mpr <|
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (hRmat_cont.mono inter_subset_left)) fun p => hRmat_SO p.1 p.2).congr fun p => by
      change (⟨Rmat p.1, hRmat_SO p.1 p.2⟩ : Matrix.specialOrthogonalGroup (Fin k) ℝ) = Rso p.1; dsimp only [Rso]; rw [dif_pos p.2]
  let gFun : PrincipalTotal (SpinGroup k) ρ E N → SpinGroup k := fun p => σ_SO (Rso p)
  let Vp : Set (PrincipalTotal (SpinGroup k) ρ E N) := (W₁ ∩ Rso ⁻¹' U_SO) ∩ {p | 1 / 2 < ⟪(gFun p • p.fiber).1, p₀.fiber.1⟫}
  have hVp_open : IsOpen Vp :=
    ((continuous_subtype_val.comp_continuousOn (continuous_smul.comp_continuousOn
      ((hσ_SO_cont.comp (hRso_cont.mono inter_subset_left) fun _ hp => hp.2).prodMk
        (continuous_snd.comp principalTotalHomeoProd.continuous).continuousOn))).inner continuousOn_const).isOpen_inter_preimage
      (hRso_cont.isOpen_inter_preimage ((continuous_id.matrix_det.comp_continuousOn hRmat_cont).isOpen_inter_preimage hW₀_open isOpen_Ioi) hU_SO_open) isOpen_Ioi
  have hp₀_Vp : p₀ ∈ Vp := ⟨⟨hp₀_W₁, by change Rso p₀ ∈ U_SO; rw [hRso_p₀]; exact h1_U_SO⟩, by
    change 1 / 2 < ⟪(gFun p₀ • p₀.fiber).1, p₀.fiber.1⟫
    rw [show gFun p₀ = 1 by dsimp only [gFun]; rw [hRso_p₀, hσ_SO_1], one_smul, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.fiber.2]; norm_num⟩
  have : ContinuousSMul (SpinGroup k) (PrincipalTotal (SpinGroup k) ρ E N) := continuousSMul_principalTotal hρ_cont
  let U : Set (spinStructure k N m).B := Quotient.mk _ '' Vp
  have hU_sub : U ⊆ Set.range ψ := by
    rintro _ ⟨p, hpV, rfl⟩
    have hlt : ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.frame).1‖ < δ := lt_of_lt_of_le hpV.1.1.1 (half_le_self hδ.le)
    refine ⟨⟨(stiefelToGr p.frame, gFun p • p.fiber), ⟨le_of_lt hpV.1.1.1, le_of_lt hpV.2⟩⟩, Quotient.sound ⟨gFun p, principalTotalEquivProd.injective (Prod.ext ?_ rfl)⟩⟩
    let A := katoRot P₀ (stiefelToGr p.frame); let G := stiefelLeftMul A⁻¹ p.frame
    have hG_eq : G.1 = A.1ᵀ * p.frame.1 := by change A⁻¹.1 * p.frame.1 = _; rw [specialOrthogonal_inv_val]
    have hG_gr : G.1 * G.1ᵀ = p₀.frame.1 * p₀.frame.1ᵀ := congrArg Subtype.val (show stiefelToGr G = P₀ by rw [stiefelToGr_leftMul, ← katoRot_smul hlt, inv_smul_smul])
    have hRval : (ρ (gFun p)).1 = p₀.frame.1ᵀ * G.1 := by
      change (spinToSO k (gFun p)).1 = _; rw [hσ_SO_sec (Rso p) hpV.1.2]; dsimp only [Rso]; rw [dif_pos hpV.1.1]; exact congrArg (p₀.frame.1ᵀ * ·) hG_eq.symm
    apply Subtype.ext; change p.frame.1 * (ρ (gFun p)).1ᵀ = A.1 * p₀.frame.1
    rw [hRval, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc p.frame.1 * (G.1ᵀ * p₀.frame.1) = (A.1 * A.1ᵀ) * p.frame.1 * (G.1ᵀ * p₀.frame.1) := by rw [(Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp A.2.1, Matrix.one_mul]
      _ = A.1 * (G.1 * G.1ᵀ) * p₀.frame.1 := by rw [hG_eq]; simp only [Matrix.mul_assoc]
      _ = A.1 * p₀.frame.1 * (p₀.frame.1ᵀ * p₀.frame.1) := by rw [hG_gr]; simp only [Matrix.mul_assoc]
      _ = A.1 * p₀.frame.1 := by rw [p₀.frame.2, Matrix.mul_one]
  let eK : Ks ≃ₜ Set.range ψ := hEmb.isEmbedding.toHomeomorph
  let σ : (spinStructure k N m).B → PrincipalTotal (SpinGroup k) ρ E N := fun b => if hb : b ∈ Set.range ψ then mkP (eK.symm ⟨b, hb⟩) else p₀
  have hσ_eq : ∀ q : Ks, σ (ψ q) = mkP q := fun q => by dsimp only [σ]; rw [dif_pos ⟨q, rfl⟩]; exact congrArg mkP (eK.symm_apply_apply q)
  let q₀ : Ks := ⟨(P₀, p₀.fiber), ⟨by simp; linarith, by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.fiber.2]; norm_num⟩⟩
  have hmkP_q₀ : mkP q₀ = p₀ := principalTotalEquivProd.injective <| Prod.ext
    (by change stiefelLeftMul (katoRot P₀ P₀) p₀.frame = p₀.frame; rw [katoRot_self]; exact Subtype.ext (Matrix.one_mul p₀.frame.1)) rfl
  refine ⟨U, σ, isOpenQuotientMap_orbitRel_mk.isOpenMap Vp hVp_open, ⟨p₀, hp₀_Vp, rfl⟩,
    continuousOn_iff_continuous_domRestrict.mpr ((hmkP_cont.comp (eK.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).congr fun b => by
      change mkP (eK.symm ⟨b.1, hU_sub b.2⟩) = σ b.1; dsimp only [σ]; rw [dif_pos (hU_sub b.2)]),
    by rw [← congrArg (Quotient.mk _) hmkP_q₀, show Quotient.mk _ (mkP q₀) = ψ q₀ from rfl, hσ_eq q₀, hmkP_q₀],
    fun b hb => by obtain ⟨q, rfl⟩ := hU_sub hb; rw [hσ_eq q]⟩

/-! ### 4. Concrete Non-Vacuous Sanity Check -/

/-- `spinPlanarRot 3 0 1` at `α = 2π` equals `-1 ∈ SpinGroup 3` while projecting to `1 ∈ SO(3)`. -/
theorem spinPlanarRot_three_sanity :
    spinPlanarRot 3 0 1 (by decide) (2 * Real.pi) = -1 ∧
    spinToSO 3 (spinPlanarRot 3 0 1 (by decide) (2 * Real.pi)) = 1 :=
  ⟨spinPlanarRot_two_pi 3 0 1 (by decide), by
    rw [spinPlanarRot_two_pi, (spinToSO_eq_one_iff (-1 : SpinGroup 3)).mpr (Or.inr rfl)]⟩

end SymmetryPhysics.Topology.GeometricBordism.Theta
