/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.FreudenthalMultiplicity
import EverythingIsALie.Lie.Representations.WeylDimensionFromCharacter
import EverythingIsALie.Lie.Representations.SL3IrredClassification

/-!
# General All-Rank Weyl Character and Dimension Formula over Characteristic-Zero Fields and `ℂ`

Lifts the all-rank Weyl character and Weyl dimension formulas from ordered fields to every
characteristic-zero field `K` for modules on which the Cartan subalgebra acts triangularizably
(automatic over `ℂ`), and unconditionally over `ℂ`, for every finite-dimensional irreducible
module `M` of any split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra via rational
crystallographic descent to `ℚ`:

* `weylGroupToPerm_injective_charZero`, `finite_weylGroup_charZero`,
  `weylDenom_eq_weylAlt_weylRho_charZero`: Weyl-group faithfulness, finiteness, and `Δ = A(ρ)`
  over any `[Field K] [CharZero K]`.
* `charZero_weyl_character_formula`, `charZero_weyl_character_and_dimension_formula`,
  `charZero_weyl_dimension_formula`: all-rank Weyl character and dimension formulas over any
  `[Field K] [CharZero K]` (with `[IsTriangularizable K H M]` for the dimension identity).
* `complex_weyl_character_and_dimension_formula`, `complex_weyl_dimension_formula`: unconditional
  `ℂ` specializations without `IsTriangularizable` hypotheses, instantiated on `sl₂(ℂ)`
  (`SL2Fund ℂ`) and `sl₃(ℂ)` (`SL3Harmonic p q`, including fundamental `3` and adjoint `8`).
-/

namespace EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section

open scoped Matrix BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
open EverythingIsALie.Lie.WeylCharacterRing EverythingIsALie.Lie.WeylDimensionFromCharacter
open EverythingIsALie.Lie.FreudenthalMultiplicity

/-! ### 1. Rational Coordinate Space and Crystallographic Descent -/

private structure RatVec (α : Type*) where
  val : α → ℚ

namespace RatVec
variable {α : Type*}
@[ext] lemma ext {x y : RatVec α} (h : ∀ i, x.val i = y.val i) : x = y := by cases x; cases y; congr; exact funext h
instance : AddCommGroup (RatVec α) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _; zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _; nsmul_zero _ := ext fun _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ => succ_nsmul _ _; zsmul_zero' _ := ext fun _ => zero_zsmul _
  zsmul_succ' n x := ext fun i => by change (((n : ℤ) + 1) • x.val) i = _; rw [add_zsmul, one_zsmul]; rfl
  zsmul_neg' _ _ := ext fun _ => negSucc_zsmul _ _; neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _; sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
instance : Module ℚ (RatVec α) where
  smul c x := ⟨fun i => c * x.val i⟩; one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _; smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _; add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _
@[simp] lemma zero_val (i : α) : (0 : RatVec α).val i = 0 := rfl
@[simp] lemma add_val (x y : RatVec α) (i : α) : (x + y).val i = x.val i + y.val i := rfl
@[simp] lemma neg_val (x : RatVec α) (i : α) : (-x).val i = -x.val i := rfl
@[simp] lemma sub_val (x y : RatVec α) (i : α) : (x - y).val i = x.val i - y.val i := rfl
@[simp] lemma smul_val (c : ℚ) (x : RatVec α) (i : α) : (c • x).val i = c * x.val i := rfl
@[simp] lemma finsetSum_val {ι : Type*} (s : Finset ι) (f : ι → RatVec α) (i : α) :
    (∑ k ∈ s, f k).val i = ∑ k ∈ s, (f k).val i := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a t ha ih => simp [Finset.sum_insert ha, ih]
def toFunEquiv (α : Type*) : RatVec α ≃ₗ[ℚ] (α → ℚ) where
  toFun := RatVec.val; invFun := RatVec.mk; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
instance [Finite α] : Module.Finite ℚ (RatVec α) := Module.Finite.equiv (toFunEquiv α).symm
def single [DecidableEq α] (i : α) (c : ℚ) : RatVec α := ⟨Pi.single i c⟩
lemma sum_single [Fintype α] [DecidableEq α] (y : RatVec α) : y = ∑ i : α, y.val i • single i 1 := by
  ext j; simp [single, Pi.single_apply]
end RatVec

section RationalDescent
variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Over any char-zero field `K`, the Weyl group of `IsKilling.rootSystem H` acts faithfully on roots. -/
theorem weylGroupToPerm_injective_charZero :
    Function.Injective (IsKilling.rootSystem H).weylGroupToPerm := by
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  rw [injective_iff_map_eq_one]; intro w hw
  have hperm (i : H.root) : (IsKilling.rootSystem H).weylGroupToPerm w i = i := by rw [hw]; rfl
  apply Subtype.ext; apply Equiv.weightHom_injective (IsKilling.rootSystem H)
  apply LinearEquiv.toLinearMap_injective; refine b.toWeightBasis.ext fun j => ?_
  rw [RootPairing.Base.toWeightBasis_apply]
  change w • (IsKilling.rootSystem H).root j.1 = (IsKilling.rootSystem H).root j.1
  rw [(IsKilling.rootSystem H).weylGroup_apply_root, hperm]

/-- Over any char-zero field `K`, `(IsKilling.rootSystem H).weylGroup` is finite. -/
theorem finite_weylGroup_charZero : Finite (IsKilling.rootSystem H).weylGroup :=
  Finite.of_injective _ (weylGroupToPerm_injective_charZero (H := H))

variable (b : (IsKilling.rootSystem H).Base)
private lemma flip_toWeightBasis_apply (i : b.flip.support) : b.flip.toWeightBasis i = (IsKilling.rootSystem H).coroot i.1 :=
  b.flip.toWeightBasis_apply i
private def corootEmb : RatVec b.support →+ H where
  toFun y := ∑ i : b.support, (y.val i : K) • (IsKilling.rootSystem H).coroot i.1
  map_zero' := by simp
  map_add' _ _ := by simp only [RatVec.add_val, Rat.cast_add, add_smul, Finset.sum_add_distrib]
private lemma corootEmb_smul (q : ℚ) (y : RatVec b.support) : corootEmb b (q • y) = (q : K) • corootEmb b y := by
  simp only [corootEmb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RatVec.smul_val, Rat.cast_mul, Finset.smul_sum, mul_smul]
private lemma corootEmb_single [DecidableEq H.root] (i : b.support) : corootEmb b (RatVec.single i 1) = (IsKilling.rootSystem H).coroot i.1 := by
  classical
  simp only [corootEmb, RatVec.single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji]) (fun h => absurd (Finset.mem_univ i) h)]; simp
private lemma corootEmb_injective : Function.Injective (corootEmb b) := by
  classical
  rw [injective_iff_map_eq_zero]; intro y hy
  let c : H.root → K := fun j => if h : j ∈ b.support then (y.val ⟨j, h⟩ : K) else 0
  have hsum : ∑ j ∈ b.support, c j • (IsKilling.rootSystem H).coroot j = 0 := by
    rw [← Finset.sum_coe_sort b.support]; exact (Finset.sum_congr rfl fun j _ => by simp [c, j.2]).trans hy
  ext i; simpa [c, i.2] using linearIndepOn_iff'.mp b.linearIndepOn_coroot b.support c Set.Subset.rfl hsum i.1 i.2
private def weightEmb : RatVec b.support →+ Dual K H where
  toFun x := b.flip.toWeightBasis.constr K (fun i => (x.val i : K))
  map_zero' := b.flip.toWeightBasis.ext fun _ => by rw [LinearMap.zero_apply, Basis.constr_basis]; exact Rat.cast_zero
  map_add' _ _ := b.flip.toWeightBasis.ext fun _ => by rw [LinearMap.add_apply, Basis.constr_basis, Basis.constr_basis, Basis.constr_basis]; exact Rat.cast_add _ _
private lemma weightEmb_apply_simple (x : RatVec b.support) (i : b.support) : weightEmb b x ((IsKilling.rootSystem H).coroot i.1) = (x.val i : K) := by
  rw [← flip_toWeightBasis_apply b i]; exact Basis.constr_basis _ _ _ _
private lemma weightEmb_smul (q : ℚ) (x : RatVec b.support) : weightEmb b (q • x) = (q : K) • weightEmb b x :=
  b.flip.toWeightBasis.ext fun i => by
    rw [LinearMap.smul_apply, smul_eq_mul, weightEmb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Basis.constr_basis, Basis.constr_basis]
    exact Rat.cast_mul (α := K) q (x.val i)
private lemma weightEmb_corootEmb (x y : RatVec b.support) : weightEmb b x (corootEmb b y) = ((∑ i : b.support, x.val i * y.val i : ℚ) : K) := by
  simp only [corootEmb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_smul, smul_eq_mul, weightEmb_apply_simple, Rat.cast_sum, Rat.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma weightEmb_injective : Function.Injective (weightEmb b) := fun _ _ hxy => by
  ext i; have hi := LinearMap.congr_fun hxy ((IsKilling.rootSystem H).coroot i.1); rw [weightEmb_apply_simple, weightEmb_apply_simple] at hi; exact Rat.cast_injective hi
private lemma weightEmb_eq_iff (x : RatVec b.support) (μ : Dual K H) : weightEmb b x = μ ↔ ∀ i : b.support, μ ((IsKilling.rootSystem H).coroot i.1) = (x.val i : K) :=
  ⟨by rintro rfl i; exact weightEmb_apply_simple b x i, fun h => b.flip.toWeightBasis.ext fun i => by rw [flip_toWeightBasis_apply b i]; exact (weightEmb_apply_simple b x i).trans (h i).symm⟩
private def rootQ (α : H.root) : RatVec b.support := ⟨fun i => ((IsKilling.rootSystem H).pairingIn ℤ α i.1 : ℚ)⟩
private def corootQ (α : H.root) : RatVec b.support := ⟨fun i => ((b.flip.exists_root_eq_sum_int α).choose i.1 : ℚ)⟩
private lemma weightEmb_rootQ (α : H.root) : weightEmb b (rootQ b α) = (IsKilling.rootSystem H).root α :=
  (weightEmb_eq_iff b _ _).mpr fun i => by
    change (IsKilling.rootSystem H).pairing α i.1 = (((IsKilling.rootSystem H).pairingIn ℤ α i.1 : ℚ) : K)
    rw [Rat.cast_intCast, ← (IsKilling.rootSystem H).algebraMap_pairingIn ℤ α i.1]; rfl
private lemma corootEmb_corootQ (α : H.root) : corootEmb b (corootQ b α) = (IsKilling.rootSystem H).coroot α := by
  have hf := (b.flip.exists_root_eq_sum_int α).choose_spec.2.2
  change (IsKilling.rootSystem H).coroot α = ∑ i ∈ b.support, (b.flip.exists_root_eq_sum_int α).choose i • (IsKilling.rootSystem H).coroot i at hf
  rw [hf, ← Finset.sum_coe_sort b.support]; simp only [corootEmb, corootQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
private lemma dot_rootQ_corootQ (α β : H.root) : ∑ i : b.support, (rootQ b α).val i * (corootQ b β).val i = ((IsKilling.rootSystem H).pairingIn ℤ α β : ℚ) := by
  apply Rat.cast_injective (α := K); rw [← weightEmb_corootEmb b (rootQ b α) (corootQ b β), weightEmb_rootQ, corootEmb_corootQ, Rat.cast_intCast]
  change (IsKilling.rootSystem H).pairing α β = _; rw [← (IsKilling.rootSystem H).algebraMap_pairingIn ℤ α β]; rfl
private def ratDotBilin : RatVec b.support →ₗ[ℚ] RatVec b.support →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i : b.support, x.val i * y.val i)
    (fun _ _ _ => by simp only [RatVec.add_val, add_mul, Finset.sum_add_distrib]) (fun _ _ _ => by simp only [RatVec.smul_val, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp only [RatVec.add_val, mul_add, Finset.sum_add_distrib]) (fun _ _ _ => by simp only [RatVec.smul_val, smul_eq_mul, Finset.mul_sum, mul_left_comm])
private def ratRootPairing : RootPairing H.root ℚ (RatVec b.support) (RatVec b.support) where
  toLinearMap := ratDotBilin b
  isPerfPair_toLinearMap := by
    classical
    have hbij : Function.Bijective (ratDotBilin b) :=
      ⟨fun _ _ h => by ext i; simpa [ratDotBilin, RatVec.single, Pi.single_apply] using LinearMap.congr_fun h (RatVec.single i 1),
       fun f => ⟨⟨fun i => f (RatVec.single i 1)⟩, LinearMap.ext fun y => by
         conv_rhs => rw [RatVec.sum_single y, map_sum]
         simp only [ratDotBilin, LinearMap.mk₂_apply, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩⟩
    exact ⟨hbij, (show (ratDotBilin b).flip = ratDotBilin b by ext _ _; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) ▸ hbij⟩
  root := ⟨rootQ b, fun α β h => (IsKilling.rootSystem H).root.injective <| by rw [← weightEmb_rootQ b α, ← weightEmb_rootQ b β, h]⟩
  coroot := ⟨corootQ b, fun α β h => (IsKilling.rootSystem H).coroot.injective <| by rw [← corootEmb_corootQ b α, ← corootEmb_corootQ b β, h]⟩
  root_coroot_two α := by change ∑ i : b.support, (rootQ b α).val i * (corootQ b α).val i = 2; rw [dot_rootQ_corootQ b α α, (IsKilling.rootSystem H).pairingIn_same ℤ α]; norm_num
  reflectionPerm := (IsKilling.rootSystem H).reflectionPerm
  reflectionPerm_root i j := weightEmb_injective b <| by
    change weightEmb b (rootQ b j - (∑ k : b.support, (rootQ b j).val k * (corootQ b i).val k) • rootQ b i) = weightEmb b (rootQ b ((IsKilling.rootSystem H).reflectionPerm i j))
    rw [map_sub, weightEmb_smul, weightEmb_rootQ, weightEmb_rootQ, weightEmb_rootQ, ← weightEmb_corootEmb, weightEmb_rootQ, corootEmb_corootQ]; exact (IsKilling.rootSystem H).reflectionPerm_root i j
  reflectionPerm_coroot i j := corootEmb_injective b <| by
    change corootEmb b (corootQ b j - (∑ k : b.support, (rootQ b i).val k * (corootQ b j).val k) • corootQ b i) = corootEmb b (corootQ b ((IsKilling.rootSystem H).reflectionPerm i j))
    rw [map_sub, corootEmb_smul, corootEmb_corootQ, corootEmb_corootQ, corootEmb_corootQ, ← weightEmb_corootEmb, weightEmb_rootQ, corootEmb_corootQ]; exact (IsKilling.rootSystem H).reflectionPerm_coroot i j
@[simp] private lemma ratRootPairing_root (α : H.root) : (ratRootPairing b).root α = rootQ b α := rfl
@[simp] private lemma ratRootPairing_coroot (α : H.root) : (ratRootPairing b).coroot α = corootQ b α := rfl
private instance ratRootPairing_isCrystallographic : (ratRootPairing b).IsCrystallographic where
  exists_value i j := ⟨(IsKilling.rootSystem H).pairingIn ℤ i j, (dot_rootQ_corootQ b i j).symm⟩
private instance ratRootPairing_isReduced : (ratRootPairing b).IsReduced where
  eq_or_eq_neg i j hdep := by
    have hdepK : ¬ LinearIndependent K ![(IsKilling.rootSystem H).root i, (IsKilling.rootSystem H).root j] := fun hliK => hdep <| by
      rw [Fintype.linearIndependent_iff] at hliK ⊢; intro c hc k
      have hcK : ∑ t : Fin 2, (c t : K) • ![(IsKilling.rootSystem H).root i, (IsKilling.rootSystem H).root j] t = 0 := by
        have h0 := congrArg (weightEmb b) hc; rw [Fin.sum_univ_two, map_add, weightEmb_smul, weightEmb_smul, map_zero] at h0
        simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ratRootPairing_root, weightEmb_rootQ] using h0
      exact Rat.cast_eq_zero.mp (hliK (fun t => (c t : K)) hcK k)
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := IsKilling.rootSystem H) i j hdepK with h | h
    · left; exact weightEmb_injective b (by rw [ratRootPairing_root, ratRootPairing_root, weightEmb_rootQ, weightEmb_rootQ]; exact h)
    · right; exact weightEmb_injective b (by rw [map_neg, ratRootPairing_root, ratRootPairing_root, weightEmb_rootQ, weightEmb_rootQ]; exact h)
private lemma weightEmb_reflection (i : H.root) (x : RatVec b.support) :
    weightEmb b ((ratRootPairing b).reflection i x) = (IsKilling.rootSystem H).reflection i (weightEmb b x) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, weightEmb_smul]
  change weightEmb b x - ((∑ k : b.support, x.val k * (corootQ b i).val k : ℚ) : K) • weightEmb b (rootQ b i) = _
  rw [← weightEmb_corootEmb, corootEmb_corootQ, weightEmb_rootQ]; rfl
private def ratBase : (ratRootPairing b).Base where
  support := b.support
  linearIndepOn_root := by
    rw [linearIndepOn_iff']; intro s c hs hsum i hi
    have hsumK : ∑ j ∈ s, (c j : K) • (IsKilling.rootSystem H).root j = 0 := by
      have h0 := congrArg (weightEmb b) hsum; rw [map_sum, map_zero] at h0
      exact (Finset.sum_congr rfl fun j _ => by rw [weightEmb_smul, ratRootPairing_root, weightEmb_rootQ]).symm.trans h0
    exact Rat.cast_eq_zero.mp (linearIndepOn_iff'.mp b.linearIndepOn_root s (fun j => (c j : K)) hs hsumK i hi)
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']; intro s c hs hsum i hi
    have hsumK : ∑ j ∈ s, (c j : K) • (IsKilling.rootSystem H).coroot j = 0 := by
      have h0 := congrArg (corootEmb b) hsum; rw [map_sum, map_zero] at h0
      exact (Finset.sum_congr rfl fun j _ => by rw [corootEmb_smul, ratRootPairing_coroot, corootEmb_corootQ]).symm.trans h0
    exact Rat.cast_eq_zero.mp (linearIndepOn_iff'.mp b.linearIndepOn_coroot s (fun j => (c j : K)) hs hsumK i hi)
  root_mem_or_neg_mem i := by
    obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg i
    · left; rw [show (ratRootPairing b).root i = ∑ j ∈ b.support, f j • (ratRootPairing b).root j from weightEmb_injective b <| by
        rw [map_sum, ratRootPairing_root, weightEmb_rootQ, hf]; exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, ratRootPairing_root, weightEmb_rootQ]]
      exact AddSubmonoid.sum_mem _ fun j hj => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hj)) (f j)
    · right; rw [show -(ratRootPairing b).root i = ∑ j ∈ b.support, f j • (ratRootPairing b).root j from weightEmb_injective b <| by
        rw [map_neg, map_sum, ratRootPairing_root, weightEmb_rootQ, hf, neg_neg]; exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, ratRootPairing_root, weightEmb_rootQ]]
      exact AddSubmonoid.sum_mem _ fun j hj => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hj)) (f j)
  coroot_mem_or_neg_mem i := by
    obtain ⟨f, -, hf | hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg i
    · left; rw [show (ratRootPairing b).coroot i = ∑ j ∈ b.support, f j • (ratRootPairing b).coroot j from corootEmb_injective b <| by
        rw [map_sum, ratRootPairing_coroot, corootEmb_corootQ]; change (IsKilling.rootSystem H).flip.root i = _; rw [hf]
        exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, ratRootPairing_coroot, corootEmb_corootQ]; rfl]
      exact AddSubmonoid.sum_mem _ fun j hj => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hj)) (f j)
    · right; rw [show -(ratRootPairing b).coroot i = ∑ j ∈ b.support, f j • (ratRootPairing b).coroot j from corootEmb_injective b <| by
        rw [map_neg, map_sum, ratRootPairing_coroot, corootEmb_corootQ]; change -(IsKilling.rootSystem H).flip.root i = _; rw [hf, neg_neg]
        exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, ratRootPairing_coroot, corootEmb_corootQ]; rfl]
      exact AddSubmonoid.sum_mem _ fun j hj => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hj)) (f j)
private lemma posRoots_ratBase : posRoots (ratBase b) = posRoots b := by
  ext α; simp only [mem_posRoots, Base.isPos_iff]; obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int α
  have hfQ : (ratRootPairing b).root α = ∑ j ∈ (ratBase b).support, f j • (ratRootPairing b).root j := weightEmb_injective b <| by
    rw [map_sum, ratRootPairing_root, weightEmb_rootQ, hf]; exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, ratRootPairing_root, weightEmb_rootQ]
  rw [(ratBase b).height_eq_sum hfQ, b.height_eq_sum hf]; rfl
private lemma weightEmb_weylRho : weightEmb b (weylRho (ratBase b)) = weylRho b := by
  unfold weylRho; rw [posRoots_ratBase, weightEmb_smul, map_sum]; simp only [Rat.cast_inv, Rat.cast_ofNat]
  congr 1; exact Finset.sum_congr rfl fun α _ => weightEmb_rootQ b α

/-! #### Rational pullback of the Killing dual form -/

private lemma ratCorootForm_cast (u v : RatVec b.support) : (((ratRootPairing b).CorootForm u v : ℚ) : K) = traceForm K H L (corootEmb b u) (corootEmb b v) := by
  rw [RootPairing.corootForm_apply_apply, Rat.cast_sum]
  have hkill : traceForm K H L (corootEmb b u) (corootEmb b v) = (IsKilling.rootSystem H).CorootForm (corootEmb b u) (corootEmb b v) := by
    change ((killingForm K L).restrict H) _ _ = _; rw [← IsKilling.corootForm_rootSystem_eq_killing]
  rw [hkill, RootPairing.corootForm_apply_apply]; refine Finset.sum_congr rfl fun α _ => ?_
  rw [Rat.cast_mul]; change ((∑ i : b.support, (rootQ b α).val i * u.val i : ℚ) : K) * ((∑ i : b.support, (rootQ b α).val i * v.val i : ℚ) : K) = _
  rw [← weightEmb_corootEmb, ← weightEmb_corootEmb, weightEmb_rootQ]; rfl
private lemma ratCorootForm_pos_of_ne_zero {u : RatVec b.support} (hu : u ≠ 0) : 0 < (ratRootPairing b).CorootForm u u := by
  have hsum : (ratRootPairing b).CorootForm u u = ∑ α : H.root, (ratRootPairing b).toLinearMap (rootQ b α) u * (ratRootPairing b).toLinearMap (rootQ b α) u :=
    RootPairing.corootForm_apply_apply _ _ _
  refine lt_of_le_of_ne (hsum ▸ Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun h0 => hu ?_
  have hall : ∀ α : H.root, (ratRootPairing b).toLinearMap (rootQ b α) u = 0 := fun α =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp (hsum.symm.trans h0.symm) α (Finset.mem_univ α))
  have hker : corootEmb b u ∈ LinearMap.ker (traceForm K H L) := by
    rw [LinearMap.mem_ker]; refine b.flip.toWeightBasis.ext fun i => ?_
    classical
    rw [flip_toWeightBasis_apply b i]; change traceForm K H L (corootEmb b u) ((IsKilling.rootSystem H).coroot i.1) = 0
    rw [← corootEmb_single b i, ← ratCorootForm_cast b u (RatVec.single i 1), RootPairing.corootForm_apply_apply,
      Finset.sum_eq_zero fun α _ => by change (ratRootPairing b).toLinearMap (rootQ b α) u * _ = 0; rw [hall α, zero_mul], Rat.cast_zero]
  rw [IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra, Submodule.mem_bot] at hker; exact corootEmb_injective b (by rw [hker, map_zero])
private def ratCartanMap : RatVec b.support →ₗ[ℚ] RatVec b.support where
  toFun u := ⟨fun i => open Classical in (ratRootPairing b).CorootForm u (RatVec.single i 1)⟩
  map_add' _ _ := by classical ext i; simp
  map_smul' _ _ := by classical ext i; simp
private lemma ratCartanMap_dot (u v : RatVec b.support) : (ratRootPairing b).toLinearMap (ratCartanMap b u) v = (ratRootPairing b).CorootForm u v := by
  classical
  conv_rhs => rw [RatVec.sum_single v, map_sum]
  simp only [ratRootPairing, ratDotBilin, LinearMap.mk₂_apply, ratCartanMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def ratCartanEquiv : RatVec b.support ≃ₗ[ℚ] RatVec b.support :=
  have hinj : Function.Injective (ratCartanMap b) := by
    rw [injective_iff_map_eq_zero]; intro u hu; by_contra hne
    have hpos := ratCorootForm_pos_of_ne_zero b hne
    rw [← ratCartanMap_dot b u u, hu, map_zero, LinearMap.zero_apply] at hpos; exact lt_irrefl 0 hpos
  LinearEquiv.ofBijective (ratCartanMap b) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
private def ratKillingBilin : LinearMap.BilinForm ℚ (RatVec b.support) where
  toFun x := (ratRootPairing b).toLinearMap x ∘ₗ (ratCartanEquiv b).symm.toLinearMap
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp
private lemma ratKillingBilin_cast (x y : RatVec b.support) : ((ratKillingBilin b x y : ℚ) : K) = killingDualForm H (weightEmb b x) (weightEmb b y) := by
  classical
  have hsymm : corootEmb b ((ratCartanEquiv b).symm y) = (cartanEquivDual H).symm (weightEmb b y) := by
    have hfwd : ∀ u : RatVec b.support, weightEmb b (ratCartanEquiv b u) = cartanEquivDual H (corootEmb b u) := fun u =>
      (weightEmb_eq_iff b _ _).mpr fun i => by
        change traceForm K H L (corootEmb b u) ((IsKilling.rootSystem H).coroot i.1) = _
        rw [← corootEmb_single b i, ← ratCorootForm_cast b u (RatVec.single i 1)]; rfl
    exact (cartanEquivDual H).injective <| by rw [← hfwd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change ((∑ i : b.support, x.val i * ((ratCartanEquiv b).symm y).val i : ℚ) : K) = _
  rw [← weightEmb_corootEmb, hsymm, killingDualForm_apply]
private lemma ratKillingBilin_pos_of_ne_zero {x : RatVec b.support} (hx : x ≠ 0) : 0 < ratKillingBilin b x x := by
  set u := (ratCartanEquiv b).symm x
  have hu : u ≠ 0 := fun h0 => hx ((ratCartanEquiv b).symm.injective (by simpa [u] using h0))
  have heq : ratKillingBilin b x x = (ratRootPairing b).CorootForm u u := by
    change (ratRootPairing b).toLinearMap x u = _; rw [show x = ratCartanMap b u from ((ratCartanEquiv b).apply_symm_apply x).symm, ratCartanMap_dot]
  rw [heq]; exact ratCorootForm_pos_of_ne_zero b hu
private def ratKillingForm : (ratRootPairing b).InvariantForm where
  form := ratKillingBilin b
  symm := ⟨fun x y => Rat.cast_injective (α := K) <| by simp only [RingHom.id_apply]; rw [ratKillingBilin_cast, ratKillingBilin_cast, killingDualForm_symm]⟩
  ne_zero α := (ratKillingBilin_pos_of_ne_zero b ((ratRootPairing b).ne_zero α)).ne'
  isOrthogonal_reflection α x y := Rat.cast_injective (α := K) <| by
    rw [ratKillingBilin_cast, ratKillingBilin_cast, weightEmb_reflection, weightEmb_reflection, killingDualForm_reflection_reflection]

/-! #### Weyl group isomorphism and formal-character ring embedding -/

private lemma weylGroupToPerm_range_eq : (ratRootPairing b).weylGroupToPerm.range = (IsKilling.rootSystem H).weylGroupToPerm.range := by
  ext σ; simp only [MonoidHom.mem_range]; constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩; induction hg using RootPairing.weylGroup.induction with
    | mem i => exact ⟨weylGroup.ofIdx (IsKilling.rootSystem H) i, rfl⟩ | one => exact ⟨1, by simp⟩
    | mul x y hx hy ihx ihy => obtain ⟨ux, hux⟩ := ihx; obtain ⟨uy, huy⟩ := ihy; exact ⟨ux * uy, (map_mul _ ux uy).trans <| (congrArg₂ (· * ·) hux huy).trans (map_mul (ratRootPairing b).weylGroupToPerm ⟨x, hx⟩ ⟨y, hy⟩).symm⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩; induction hg using RootPairing.weylGroup.induction with
    | mem i => exact ⟨weylGroup.ofIdx (ratRootPairing b) i, rfl⟩ | one => exact ⟨1, by simp⟩
    | mul x y hx hy ihx ihy => obtain ⟨ux, hux⟩ := ihx; obtain ⟨uy, huy⟩ := ihy; exact ⟨ux * uy, (map_mul _ ux uy).trans <| (congrArg₂ (· * ·) hux huy).trans (map_mul (IsKilling.rootSystem H).weylGroupToPerm ⟨x, hx⟩ ⟨y, hy⟩).symm⟩
private def weylEquiv : (ratRootPairing b).weylGroup ≃* (IsKilling.rootSystem H).weylGroup :=
  (MulEquiv.ofBijective (ratRootPairing b).weylGroupToPerm.rangeRestrict ⟨fun _ _ h => weylGroupToPerm_injective (P := ratRootPairing b) (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩).trans <|
    (MulEquiv.subgroupCongr (weylGroupToPerm_range_eq b)).trans
      (MulEquiv.ofBijective (IsKilling.rootSystem H).weylGroupToPerm.rangeRestrict ⟨fun _ _ h => weylGroupToPerm_injective_charZero (H := H) (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩).symm
private lemma weylEquiv_ofIdx (i : H.root) : weylEquiv b (weylGroup.ofIdx (ratRootPairing b) i) = weylGroup.ofIdx (IsKilling.rootSystem H) i := by
  apply weylGroupToPerm_injective_charZero (H := H)
  let eK := MulEquiv.ofBijective (IsKilling.rootSystem H).weylGroupToPerm.rangeRestrict ⟨fun _ _ h => weylGroupToPerm_injective_charZero (H := H) (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
  have h := congrArg Subtype.val (eK.apply_symm_apply (MulEquiv.subgroupCongr (weylGroupToPerm_range_eq b) ((ratRootPairing b).weylGroupToPerm.rangeRestrict (weylGroup.ofIdx (ratRootPairing b) i))))
  exact h
private lemma smul_mul_weyl {ι F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (P : RootPairing ι F M N) (u v : P.weylGroup) (μ : M) : (u * v) • μ = u • (v • μ) := mul_smul u v μ
private lemma weightEmb_weylGroup_smul (w : (ratRootPairing b).weylGroup) (x : RatVec b.support) : weightEmb b (w • x) = weylEquiv b w • weightEmb b x := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i => change weightEmb b ((ratRootPairing b).reflection i x) = weylEquiv b (weylGroup.ofIdx (ratRootPairing b) i) • weightEmb b x; rw [weylEquiv_ofIdx, weightEmb_reflection]; rfl
  | one => change weightEmb b ((1 : (ratRootPairing b).weylGroup) • x) = weylEquiv b 1 • weightEmb b x; rw [map_one, one_smul, one_smul]
  | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    let w₁ : (ratRootPairing b).weylGroup := ⟨g₁, h₁⟩; let w₂ : (ratRootPairing b).weylGroup := ⟨g₂, h₂⟩
    have h1 : weightEmb b ((w₁ * w₂) • x) = weylEquiv b w₁ • (weylEquiv b w₂ • weightEmb b x) :=
      (congrArg (weightEmb b) (smul_mul_weyl (ratRootPairing b) w₁ w₂ x)).trans <|
        (ih₁ (w₂ • x)).trans (congrArg (weylEquiv b w₁ • ·) (ih₂ x))
    have h2 : weylEquiv b (w₁ * w₂) • weightEmb b x = weylEquiv b w₁ • (weylEquiv b w₂ • weightEmb b x) :=
      (congrArg (· • weightEmb b x) ((weylEquiv b).map_mul w₁ w₂)).trans
        (smul_mul_weyl (IsKilling.rootSystem H) (weylEquiv b w₁) (weylEquiv b w₂) (weightEmb b x))
    exact h1.trans h2.symm
private lemma weylSign_weylEquiv (w : (ratRootPairing b).weylGroup) : weylSign (IsKilling.rootSystem H) (weylEquiv b w) = weylSign (ratRootPairing b) w := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i => change weylSign (IsKilling.rootSystem H) (weylEquiv b (weylGroup.ofIdx (ratRootPairing b) i)) = weylSign (ratRootPairing b) (weylGroup.ofIdx (ratRootPairing b) i); rw [weylEquiv_ofIdx, weylSign_ofIdx, weylSign_ofIdx]
  | one => change weylSign (IsKilling.rootSystem H) (weylEquiv b 1) = weylSign (ratRootPairing b) 1; rw [map_one, weylSign_one, weylSign_one]
  | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    let w₁ : (ratRootPairing b).weylGroup := ⟨g₁, h₁⟩; let w₂ : (ratRootPairing b).weylGroup := ⟨g₂, h₂⟩
    change weylSign (IsKilling.rootSystem H) (weylEquiv b (w₁ * w₂)) = weylSign (ratRootPairing b) (w₁ * w₂)
    rw [(weylEquiv b).map_mul w₁ w₂, weylSign_mul, weylSign_mul, ih₁, ih₂]
private def embAlg : AddMonoidAlgebra ℤ (RatVec b.support) →+* AddMonoidAlgebra ℤ (Dual K H) := AddMonoidAlgebra.mapDomainRingHom ℤ (weightEmb b)
private lemma embAlg_single (x : RatVec b.support) (r : ℤ) : embAlg b (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (weightEmb b x) r := by simp [embAlg]
private lemma embAlg_weylDenom : embAlg b (weylDenom (ratRootPairing b) (ratBase b)) = weylDenom (IsKilling.rootSystem H) b := by
  unfold weylDenom; rw [map_mul, embAlg_single, weightEmb_weylRho, map_prod, posRoots_ratBase]
  congr 1; refine Finset.prod_congr rfl fun α _ => ?_; rw [map_sub, map_one, embAlg_single, map_neg, ratRootPairing_root, weightEmb_rootQ]
private lemma embAlg_weylAlt [Fintype (ratRootPairing b).weylGroup] [Fintype (IsKilling.rootSystem H).weylGroup]
    (x : RatVec b.support) : embAlg b (weylAlt (ratRootPairing b) x) = weylAlt (IsKilling.rootSystem H) (weightEmb b x) := by
  unfold weylAlt; rw [map_sum]
  refine Finset.sum_equiv (weylEquiv b).toEquiv (fun _ => by simp) fun w _ => ?_
  rw [map_zsmul, embAlg_single]
  exact congrArg₂ (· • AddMonoidAlgebra.single · 1) (weylSign_weylEquiv b w).symm (weightEmb_weylGroup_smul b w x)

/-- **All-Rank Weyl Denominator Identity over Characteristic-Zero Fields:** `Δ = A(ρ)` over any `[Field K] [CharZero K]`. -/
theorem weylDenom_eq_weylAlt_weylRho_charZero [Fintype (IsKilling.rootSystem H).weylGroup] :
    weylDenom (IsKilling.rootSystem H) b = weylAlt (IsKilling.rootSystem H) (weylRho b) := by
  classical
  have : Finite (ratRootPairing b).weylGroup := finite_weylGroup (P := ratRootPairing b)
  let _ : Fintype (ratRootPairing b).weylGroup := Fintype.ofFinite _
  rw [← embAlg_weylDenom b, ← weightEmb_weylRho b, ← embAlg_weylAlt b, weylDenom_eq_weylAlt_weylRho (ratBase b)]

end RationalDescent

/-! ### 2. General Characteristic-Zero and Complex Weyl Character & Dimension Theorems -/

section CharZeroTheorems
variable {K L M : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]

private lemma exists_rat_nonnegSimpleCone {d : Dual K H} (hd : d ∈ AddSubmonoid.closure ((IsKilling.rootSystem H).root '' b.support)) :
    ∃ dQ : RatVec b.support, dQ ∈ NonnegSimpleCone (ratBase b) ∧ weightEmb b dQ = d := by
  induction hd using AddSubmonoid.closure_induction with
  | mem _ hx => obtain ⟨i, hi, rfl⟩ := hx; exact ⟨rootQ b i, root_mem_nonnegSimpleCone (b := ratBase b) (support_subset_posRoots (ratBase b) hi), weightEmb_rootQ b i⟩
  | zero => exact ⟨0, zero_mem_nonnegSimpleCone (ratBase b), map_zero _⟩
  | add _ _ _ _ ih₁ ih₂ => obtain ⟨d₁, hd₁, rfl⟩ := ih₁; obtain ⟨d₂, hd₂, rfl⟩ := ih₂; exact ⟨d₁ + d₂, add_mem_nonnegSimpleCone hd₁ hd₂, map_add _ _ _⟩

private lemma charZero_rat_character_descent {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    letI : Finite (ratRootPairing b).weylGroup := finite_weylGroup (P := ratRootPairing b)
    letI : Fintype (ratRootPairing b).weylGroup := Fintype.ofFinite _
    ∃ (lamQ : RatVec b.support) (χQ : AddMonoidAlgebra ℤ (RatVec b.support)),
      weightEmb b lamQ = lam ∧ embAlg b χQ = formalChar H M ∧
      weylAlt (ratRootPairing b) (weylRho (ratBase b)) * χQ = weylAlt (ratRootPairing b) (lamQ + weylRho (ratBase b)) ∧
      weylDenom (ratRootPairing b) (ratBase b) * χQ = weylAlt (ratRootPairing b) (lamQ + weylRho (ratBase b)) := by
  classical
  have : Finite (ratRootPairing b).weylGroup := finite_weylGroup (P := ratRootPairing b)
  let _ : Fintype (ratRootPairing b).weylGroup := Fintype.ofFinite _
  let lamQ : RatVec b.support := ⟨fun i => ((hv.isDominantIntegral b i.1 i.2).choose : ℚ)⟩
  have hlamQ : weightEmb b lamQ = lam := (weightEmb_eq_iff b _ _).mpr fun i => by simpa [lamQ] using (hv.isDominantIntegral b i.1 i.2).choose_spec
  let χQ : AddMonoidAlgebra ℤ (RatVec b.support) := AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (weightEmb b) (formalChar H M).coeff (weightEmb_injective b).injOn)
  have hχQ_coeff (x : RatVec b.support) : χQ.coeff x = (formalChar H M).coeff (weightEmb b x) := rfl
  have hemb_χQ : embAlg b χQ = formalChar H M := by
    ext μ; change (Finsupp.mapDomain (weightEmb b) χQ.coeff) μ = (formalChar H M).coeff μ
    by_cases hμ : ∃ x : RatVec b.support, weightEmb b x = μ
    · obtain ⟨x, rfl⟩ := hμ; rw [Finsupp.mapDomain_apply (weightEmb_injective b), hχQ_coeff]
    · have h0 : (formalChar H M).coeff μ = 0 := by
        by_contra hne; obtain ⟨dQ, -, hdQ⟩ := exists_rat_nonnegSimpleCone b (formalChar_support_le_highestWeight b hv μ (Finsupp.mem_support_iff.mpr hne))
        exact hμ ⟨lamQ - dQ, by rw [map_sub, hlamQ, hdQ, sub_sub_cancel]⟩
      rw [h0]; exact Finsupp.notMem_support_iff.mp fun h => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h); exact hμ ⟨x, rfl⟩
  have hB : ∀ i ∈ (ratBase b).support, 0 < (ratKillingForm b).form ((ratRootPairing b).root i) ((ratRootPairing b).root i) :=
    fun i _ => ratKillingBilin_pos_of_ne_zero b ((ratRootPairing b).ne_zero i)
  have hdom : IsDominant (ratBase b) lamQ := fun i hi => by
    have hcor : corootQ b i = RatVec.single ⟨i, hi⟩ 1 := corootEmb_injective b (by rw [corootEmb_corootQ, corootEmb_single])
    change (0 : ℚ) ≤ ∑ j : b.support, lamQ.val j * (corootQ b i).val j; rw [hcor]; simp [RatVec.single, Pi.single_apply, lamQ]
  have hinv : IsWeylInvariant (ratRootPairing b) χQ := fun w => by
    ext x; rw [weylAction_coeff, hχQ_coeff, hχQ_coeff, weightEmb_weylGroup_smul, map_inv]
    have hinvK := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) => f.coeff (weightEmb b x)) (formalChar_weylGroup_invariant H (M := M) (weylEquiv b w))
    have hweyl : (AddMonoidAlgebra.mapDomain (weylEquiv b w • ·) (formalChar H M)).coeff (weightEmb b x) = (formalChar H M).coeff ((weylEquiv b w)⁻¹ • weightEmb b x) := by
      rw [AddMonoidAlgebra.coeff_mapDomain]; conv_lhs => rw [(smul_inv_smul (weylEquiv b w) (weightEmb b x)).symm]
      exact Finsupp.mapDomain_apply (MulAction.injective _) _ _
    exact hweyl.symm.trans hinvK
  have hcoeff : χQ.coeff lamQ = 1 := by rw [hχQ_coeff, hlamQ]; exact formalChar_highestWeight_coeff_eq_one b hv
  have hsupp : ∀ ν ∈ χQ.coeff.support, lamQ - ν ∈ NonnegSimpleCone (ratBase b) := fun ν hν => by
    have hνK : weightEmb b ν ∈ (formalChar H M).coeff.support := Finsupp.mem_support_iff.mpr (by simpa [hχQ_coeff] using Finsupp.mem_support_iff.mp hν)
    obtain ⟨dQ, hdQ, hdeq⟩ := exists_rat_nonnegSimpleCone b (formalChar_support_le_highestWeight b hv (weightEmb b ν) hνK)
    rwa [show lamQ - ν = dQ from weightEmb_injective b (by rw [map_sub, hlamQ, hdeq])]
  have hfreud : SatisfiesFreudenthal (ratBase b) (ratKillingForm b).form lamQ (toCoeffField ℚ (RatVec b.support) χQ) := by
    intro ν N hcut; apply Rat.cast_injective (α := K)
    have hbot : ∀ α ∈ posRoots b, genWeightSpace M (weightEmb b ν + (N + 1) • α.1.toLinear) = ⊥ := fun α hα => by
      by_contra hne; have h0 := hcut α (posRoots_ratBase b ▸ hα) (N + 1) (Nat.lt_succ_self N)
      rw [toCoeffField_coeff, Int.cast_eq_zero, hχQ_coeff, map_add, map_nsmul, ratRootPairing_root, show weightEmb b (rootQ b α) = α.1.toLinear from weightEmb_rootQ b α] at h0
      exact Finsupp.mem_support_iff.mp ((formalChar_support_iff H M _).mpr hne) h0
    have hF := freudenthal_multiplicity_formula H b hv (weightEmb b ν) hbot
    change (((ratKillingBilin b (lamQ + weylRho (ratBase b)) (lamQ + weylRho (ratBase b)) -
        ratKillingBilin b (ν + weylRho (ratBase b)) (ν + weylRho (ratBase b))) * (toCoeffField ℚ (RatVec b.support) χQ).coeff ν : ℚ) : K) =
      ((2 * ∑ α ∈ posRoots (ratBase b), ∑ k ∈ Finset.Icc 1 N, ratKillingBilin b (ν + k • (ratRootPairing b).root α) ((ratRootPairing b).root α) *
        (toCoeffField ℚ (RatVec b.support) χQ).coeff (ν + k • (ratRootPairing b).root α) : ℚ) : K)
    simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_sum, Rat.cast_ofNat, ratKillingBilin_cast, toCoeffField_coeff, hχQ_coeff, formalChar_apply,
      posRoots_ratBase, ratRootPairing_root, Int.cast_natCast, Rat.cast_natCast, AddMonoidHom.map_add, AddMonoidHom.map_nsmul, hlamQ,
      weightEmb_weylRho, show ∀ α : H.root, weightEmb b (rootQ b α) = α.1.toLinear from fun α => weightEmb_rootQ b α]
    exact hF
  have hnorm : ∀ μ ∈ (weylAlt (ratRootPairing b) (weylRho (ratBase b)) * χQ).coeff.support, IsStrictlyDominant (ratBase b) μ →
      (ratKillingForm b).form μ μ = (ratKillingForm b).form (lamQ + weylRho (ratBase b)) (lamQ + weylRho (ratBase b)) := fun μ hμ _ => by
    rw [← weylDenom_eq_weylAlt_weylRho (ratBase b)] at hμ; exact mem_support_mul_weylDenom_norm_eq (ratBase b) (ratKillingForm b) lamQ χQ hfreud hμ
  obtain ⟨hcharQ, hdenomQ⟩ := weyl_character_formula_of_invariantForm (ratKillingForm b) hB hdom hinv hcoeff hsupp hnorm
  exact ⟨lamQ, χQ, hlamQ, hemb_χQ, hcharQ, hdenomQ⟩

/-- **General All-Rank Weyl Character Formula over Any Characteristic-Zero Field `K`.** -/
theorem charZero_weyl_character_formula [Fintype (IsKilling.rootSystem H).weylGroup]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    weylDenom (IsKilling.rootSystem H) b * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) := by
  have : Finite (ratRootPairing b).weylGroup := finite_weylGroup (P := ratRootPairing b)
  let _ : Fintype (ratRootPairing b).weylGroup := Fintype.ofFinite _
  obtain ⟨lamQ, χQ, hlamQ, hemb_χQ, hcharQ, hdenomQ⟩ := charZero_rat_character_descent b hv
  exact ⟨by have h := congrArg (embAlg b) hcharQ; rwa [map_mul, embAlg_weylAlt, embAlg_weylAlt, weightEmb_weylRho, map_add, hlamQ, weightEmb_weylRho, hemb_χQ] at h,
    by have h := congrArg (embAlg b) hdenomQ; rwa [map_mul, embAlg_weylDenom, embAlg_weylAlt, map_add, hlamQ, weightEmb_weylRho, hemb_χQ] at h⟩

/-- **General All-Rank Weyl Character and Dimension Formula over Any Characteristic-Zero Field `K`**
(for modules with `[IsTriangularizable K H M]`, which is automatic over `ℂ`). -/
theorem charZero_weyl_character_and_dimension_formula [IsTriangularizable K H M] [Fintype (IsKilling.rootSystem H).weylGroup]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    weylDenom (IsKilling.rootSystem H) b * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    (Module.finrank K M : K) = weylDim b lam := by
  classical
  have : Finite (ratRootPairing b).weylGroup := finite_weylGroup (P := ratRootPairing b)
  let _ : Fintype (ratRootPairing b).weylGroup := Fintype.ofFinite _
  obtain ⟨lamQ, χQ, hlamQ, hemb_χQ, hcharQ, -⟩ := charZero_rat_character_descent b hv
  obtain ⟨hcharK, hdenomK⟩ := charZero_weyl_character_formula b hv
  have hsum_eq : charDim χQ = (Module.finrank K M : ℤ) := by
    rw [← formalChar_sum_eq_finrank H M, ← hemb_χQ]
    change χQ.coeff.sum (fun _ c => c) = (Finsupp.mapDomain (weightEmb b) χQ.coeff).sum (fun _ c => c)
    rw [Finsupp.sum_mapDomain_index_inj (weightEmb_injective b)]
  have hdim_cast : ((weylDim (ratBase b) lamQ : ℚ) : K) = weylDim b lam := by
    unfold weylDim; rw [Rat.cast_prod, posRoots_ratBase]; refine Finset.prod_congr rfl fun α _ => ?_; rw [Rat.cast_div]
    change ((∑ i : b.support, (lamQ + weylRho (ratBase b)).val i * (corootQ b α).val i : ℚ) : K) /
      ((∑ i : b.support, (weylRho (ratBase b)).val i * (corootQ b α).val i : ℚ) : K) = _
    rw [← weightEmb_corootEmb, ← weightEmb_corootEmb, corootEmb_corootQ, map_add, hlamQ, weightEmb_weylRho]; rfl
  have hdimK : (Module.finrank K M : K) = weylDim b lam := by
    have h := congrArg (Rat.cast : ℚ → K) (weyl_dimension_from_character hcharQ)
    rwa [← charDim_cast (K := ℚ), hsum_eq, Rat.cast_intCast, Int.cast_natCast, hdim_cast] at h
  exact ⟨hcharK, hdenomK, hdimK⟩

/-- **General All-Rank Weyl Dimension Formula over Any Characteristic-Zero Field `K`**
(for modules with `[IsTriangularizable K H M]`, which is automatic over `ℂ`). -/
theorem charZero_weyl_dimension_formula [IsTriangularizable K H M] {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    (Module.finrank K M : K) = weylDim b lam := by
  have : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup_charZero (H := H)
  let _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite _
  exact (charZero_weyl_character_and_dimension_formula b hv).2.2
end CharZeroTheorems

section ComplexTheorems
/-- **Unconditional All-Rank Weyl Character and Dimension Formula over `ℂ`:** Cartan
triangularizability is automatic for every finite-dimensional `[LieAlgebra.IsKilling ℂ L]` Lie
algebra and finite-dimensional irreducible module `M`. -/
theorem complex_weyl_character_and_dimension_formula
    {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule L M] [LieModule ℂ L M] [LieModule.IsIrreducible ℂ L M]
    [Fintype (IsKilling.rootSystem H).weylGroup] {v : M} {lam : Dual ℂ H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    weylDenom (IsKilling.rootSystem H) b * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    (Module.finrank ℂ M : ℂ) = weylDim b lam :=
  charZero_weyl_character_and_dimension_formula b hv

/-- **Unconditional All-Rank Weyl Dimension Formula over `ℂ`.** -/
theorem complex_weyl_dimension_formula
    {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule L M] [LieModule ℂ L M] [LieModule.IsIrreducible ℂ L M]
    {v : M} {lam : Dual ℂ H} (hv : IsHighestWeightVector b v lam) :
    (Module.finrank ℂ M : ℂ) = weylDim b lam :=
  charZero_weyl_dimension_formula b hv
end ComplexTheorems

/-! ### 3. Concrete Non-Vacuity Checks over `ℂ` (`sl₂(ℂ)` and `sl₃(ℂ)`) -/

section ConcreteComplexChecks
local instance : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) := sl2FundLieRingModule ℂ
local instance : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) := sl2FundLieModule ℂ

/-- **Non-Vacuity Check 1 (`sl₂(ℂ)` Fundamental 2D Irrep):** `complex_weyl_character_and_dimension_formula` on `SL2Fund ℂ`. -/
theorem sl2_complex_fund_weyl_check :
    letI : Finite (IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup := finite_weylGroup_charZero (H := sl2CartanLie ℂ)
    letI : Fintype (IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup := Fintype.ofFinite _
    ∃ (b : (IsKilling.rootSystem (sl2CartanLie ℂ)).Base) (ω₁ : Dual ℂ (sl2CartanLie ℂ)) (v : SL2Fund ℂ),
      IsHighestWeightVector b v ω₁ ∧
      weylAlt (IsKilling.rootSystem (sl2CartanLie ℂ)) (weylRho b) * formalChar (sl2CartanLie ℂ) (SL2Fund ℂ) = weylAlt (IsKilling.rootSystem (sl2CartanLie ℂ)) (ω₁ + weylRho b) ∧
      weylDenom (IsKilling.rootSystem (sl2CartanLie ℂ)) b * formalChar (sl2CartanLie ℂ) (SL2Fund ℂ) = weylAlt (IsKilling.rootSystem (sl2CartanLie ℂ)) (ω₁ + weylRho b) ∧
      Module.finrank ℂ (SL2Fund ℂ) = 2 ∧ (Module.finrank ℂ (SL2Fund ℂ) : ℂ) = weylDim b ω₁ ∧ weylDim b ω₁ = 2 := by
  have : Finite (IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup := finite_weylGroup_charZero (H := sl2CartanLie ℂ)
  let _ : Fintype (IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) := sl2_fund_isIrreducible ℂ
  obtain ⟨b, ω₁, v, hv_ne, hwt, hpos, -⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℂ
  have hv : IsHighestWeightVector b v ω₁ := ⟨hv_ne, hwt, fun α hα => hpos α (mem_posRoots.mpr hα)⟩
  obtain ⟨hchar, hdenom, hdim⟩ := complex_weyl_character_and_dimension_formula b hv
  have hfr : Module.finrank ℂ (SL2Fund ℂ) = 2 := by simp [SL2Fund]
  exact ⟨b, ω₁, v, hv, hchar, hdenom, hfr, hdim, by rw [← hdim, hfr]; norm_num⟩

open EverythingIsALie.Lie.SL3AllIrredsBridge EverythingIsALie.Lie.SL3HarmonicIrreducibility EverythingIsALie.Lie.SL3IrredClassification

/-- **Non-Vacuity Check 2 (`sl₃(ℂ)` All Irreducible Representations `SL3Harmonic p q`):** instantiates
`complex_weyl_character_and_dimension_formula` on every irreducible `sl₃(ℂ)`-module. -/
theorem sl3_complex_harmonic_weyl_check (p q : ℕ) :
    letI : Finite (IsKilling.rootSystem sl3CartanLie).weylGroup := finite_weylGroup_charZero (H := sl3CartanLie)
    letI : Fintype (IsKilling.rootSystem sl3CartanLie).weylGroup := Fintype.ofFinite _
    weylAlt (IsKilling.rootSystem sl3CartanLie) (weylRho sl3PosBase) * formalChar sl3CartanLie (SL3Harmonic p q) = weylAlt (IsKilling.rootSystem sl3CartanLie) (sl3DomWeight p q + weylRho sl3PosBase) ∧
    weylDenom (IsKilling.rootSystem sl3CartanLie) sl3PosBase * formalChar sl3CartanLie (SL3Harmonic p q) = weylAlt (IsKilling.rootSystem sl3CartanLie) (sl3DomWeight p q + weylRho sl3PosBase) ∧
    Module.finrank ℂ (SL3Harmonic p q) = (p + 1) * (q + 1) * (p + q + 2) / 2 ∧ (Module.finrank ℂ (SL3Harmonic p q) : ℂ) = weylDim sl3PosBase (sl3DomWeight p q) := by
  have : Finite (IsKilling.rootSystem sl3CartanLie).weylGroup := finite_weylGroup_charZero (H := sl3CartanLie)
  let _ : Fintype (IsKilling.rootSystem sl3CartanLie).weylGroup := Fintype.ofFinite _
  obtain ⟨hchar, hdenom, hdim⟩ := complex_weyl_character_and_dimension_formula sl3PosBase (hwVec_isHighestWeightVector p q)
  exact ⟨hchar, hdenom, (sl3Harmonic_weyl_dimension p q).1, hdim⟩

/-- **Non-Vacuity Check 3 (`sl₃(ℂ)` Fundamental `3` and Adjoint `8`):** explicit dimension checks for `SL3Harmonic 1 0` and `SL3Harmonic 1 1`. -/
theorem sl3_complex_fund_and_adjoint_weyl_dim :
    Module.finrank ℂ (SL3Harmonic 1 0) = 3 ∧ weylDim sl3PosBase (sl3DomWeight 1 0) = 3 ∧
    Module.finrank ℂ (SL3Harmonic 1 1) = 8 ∧ weylDim sl3PosBase (sl3DomWeight 1 1) = 8 := by
  obtain ⟨-, -, hfr3, hdim3⟩ := sl3_complex_harmonic_weyl_check 1 0
  obtain ⟨-, -, hfr8, hdim8⟩ := sl3_complex_harmonic_weyl_check 1 1
  exact ⟨hfr3, by rw [← hdim3, hfr3]; norm_num, hfr8, by rw [← hdim8, hfr8]; norm_num⟩
end ConcreteComplexChecks

end
end EverythingIsALie.Lie.ComplexWeylCharacterTheorem
