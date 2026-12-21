/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.VermaModuleExistence
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem
/-!
# All-Rank Cartan–Weyl Existence and Classification Theorem
Proves the existence half of the Cartan–Weyl theorem of the highest weight for every
finite-dimensional semisimple `[LieAlgebra.IsKilling K L]` Lie algebra of arbitrary rank over a
characteristic-zero field `K` with a splitting Cartan subalgebra `H` (and unconditionally over `ℂ`):
for every dominant integral weight `lam : Module.Dual K H`, `SimpleHighestWeight b lam` is
finite-dimensional, triangularizable over `H`, and satisfies the Weyl character and dimension
formulas (Humphreys §21.2).
-/
namespace EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho weylAlt weylDenom weylDim posRoots mem_posRoots
  weylRho_pairing_simple reflection_weylRho_simple)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem

/-! ### 1. Submodule Helpers and Simultaneous Cartan Eigenspaces -/
private lemma biSup_ind {K H M ι : Type*} [CommRing K] [LieRing H] [LieAlgebra K H]
    [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M] {p : ι → Prop}
    {f : ι → LieSubmodule K H M} (Q : M → Prop) (h0 : Q 0) (ha : ∀ x y, Q x → Q y → Q (x + y))
    (hm : ∀ i, p i → ∀ x ∈ f i, Q x) {x : M} (hx : x ∈ ⨆ (i) (_ : p i), f i) : Q x := by
  induction hx using LieSubmodule.iSup_induction' with
  | zero => exact h0 | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | mem i _ hy => induction hy using LieSubmodule.iSup_induction' with
    | zero => exact h0 | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂ | mem hi z hz => exact hm i hi z hz
private lemma finiteDimensional_bracketSpan {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (A : Submodule K L) [FiniteDimensional K A] (B : Submodule K M) [FiniteDimensional K B] :
    FiniteDimensional K (Submodule.span K {m : M | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = m}) := by
  classical
  let eA := Module.finBasis K A; let eB := Module.finBasis K B
  let S : Finset M := (Finset.univ ×ˢ Finset.univ).image fun p => ⁅(eA p.1 : L), (eB p.2 : M)⁆
  let T : Submodule K M := Submodule.span K (S : Set M)
  have hle : Submodule.span K {m : M | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = m} ≤ T := Submodule.span_le.mpr <| by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : a = ∑ i, eA.repr ⟨a, ha⟩ i • (eA i : L) := by
      have h := congrArg Subtype.val (eA.sum_repr ⟨a, ha⟩).symm; rwa [AddSubmonoidClass.coe_finsetSum] at h
    have hb' : b = ∑ j, eB.repr ⟨b, hb⟩ j • (eB j : M) := by
      have h := congrArg Subtype.val (eB.sum_repr ⟨b, hb⟩).symm; rwa [AddSubmonoidClass.coe_finsetSum] at h
    rw [ha', hb']; refine Finset.sum_induction (p := fun x : L => ⁅x, ∑ j, eB.repr ⟨b, hb⟩ j • (eB j : M)⁆ ∈ T)
      _ (fun _ _ h₁ h₂ => by rw [add_lie]; exact add_mem h₁ h₂) (by simp) fun i _ => ?_
    rw [smul_lie]; refine T.smul_mem _ (Finset.sum_induction (p := fun y : M => ⁅(eA i : L), y⁆ ∈ T)
      _ (fun _ _ h₁ h₂ => by rw [lie_add]; exact add_mem h₁ h₂) (by simp) fun j _ => ?_)
    rw [lie_smul]; exact T.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩)))
  have : FiniteDimensional K T := FiniteDimensional.span_of_finite K S.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
private lemma finiteDimensional_finset_biSup {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    (s : Finset ι) (f : ι → Submodule K M) (hf : ∀ i ∈ s, FiniteDimensional K (f i)) :
    FiniteDimensional K (⨆ i ∈ s, f i : Submodule K M) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [show (⨆ i ∈ (∅ : Finset ι), f i : Submodule K M) = ⊥ by simp]; infer_instance
  | insert a t _ ih =>
    have := hf a (Finset.mem_insert_self a t); have := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [show (⨆ i ∈ insert a t, f i : Submodule K M) = f a ⊔ ⨆ i ∈ t, f i from le_antisymm
      (iSup₂_le fun i hi => (Finset.mem_insert.mp hi).elim (· ▸ le_sup_left)
        fun h => le_sup_of_le_right (le_iSup₂_of_le i h le_rfl))
      (sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a t) le_rfl)
        (iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl))]
    exact Submodule.finiteDimensional_sup (f a) (⨆ i ∈ t, f i)
/-- The simultaneous Cartan eigenspace of weight `μ : Dual K H` in `M`. -/
def eigenspaceH {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (μ : Dual K H) : Submodule K M where
  carrier := {u : M | ∀ h : H, ⁅h, u⁆ = μ h • u}; zero_mem' _ := by simp
  add_mem' {_ _} hu hv h := by rw [lie_add, hu h, hv h, smul_add]
  smul_mem' _ {_} hu h := by rw [lie_smul, hu h, smul_comm]
private lemma eigenspaceH_le_genWeightSpace {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (μ : Dual K H) :
    eigenspaceH (L := L) (H := H) M μ ≤ (genWeightSpace M μ).toSubmodule := fun u hu =>
  (mem_genWeightSpace M μ u).mpr fun h => ⟨1, by simp [hu h]⟩
private lemma lieSpan_eq_top_of_isIrreducible {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [LieModule.IsIrreducible K L M] {v : M} (hv : v ≠ 0) : LieSubmodule.lieSpan K L {v} = ⊤ :=
  (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hb => hv (by
    have h : v ∈ LieSubmodule.lieSpan K L {v} := LieSubmodule.subset_lieSpan rfl; rwa [hb] at h)

section HighestWeightFiniteness
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

private lemma lie_rootSpace_eigenspaceH {α : H.root} {ν : Dual K H} {y : L} {w : M}
    (hy : y ∈ rootSpace H α.1) (hw : w ∈ eigenspaceH (L := L) (H := H) M ν) :
    ⁅y, w⁆ ∈ eigenspaceH (L := L) (H := H) M (α.1.toLinear + ν) := fun h => by
  change ⁅(h : L), ⁅y, w⁆⁆ = (α.1 h + ν h) • ⁅y, w⁆
  rw [leibniz_lie, show ⁅(h : L), y⁆ = α.1 h • y from lie_eq_smul_of_mem_rootSpace hy h,
    smul_lie, show ⁅(h : L), w⁆ = ν h • w from hw h, lie_smul, add_smul]
private lemma exists_nat_sum_of_mem_closure {x : Dual K H}
    (hx : x ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support)) :
    ∃ c : b.support → ℕ, x = ∑ i : b.support, c i • (rootSystem H).root i.1 := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hy => obtain ⟨i, hi, rfl⟩ := hy; exact ⟨Pi.single ⟨i, hi⟩ 1, by
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ _) h)]; simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ => obtain ⟨c₁, rfl⟩ := ih₁; obtain ⟨c₂, rfl⟩ := ih₂
                           exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
private lemma weightHeight_of_weightLE {μ lam : Dual K H} (h : WeightLE b μ lam) :
    ∃ d : ℕ, weightHeight b (lam - μ) = (d : K) := by
  obtain ⟨c, hc⟩ := exists_nat_sum_of_mem_closure b h
  refine ⟨∑ i : b.support, c i, ?_⟩; rw [hc, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_nsmul, weightHeight_root, b.height_one_of_mem_support i.2, Int.cast_one, nsmul_eq_mul, mul_one]
private def AtLeastDepth (lam : Dual K H) (k : ℕ) (ν : Dual K H) : Prop :=
  WeightLE b ν lam ∧ ∃ m : ℕ, k ≤ m ∧ weightHeight b (lam - ν) = (m : K)
private lemma negSpanStep_finiteDimensional (v : M) :
    ∀ n : ℕ, FiniteDimensional K (negSpanStep b v n)
  | 0 => FiniteDimensional.span_of_finite K (Set.finite_singleton v)
  | n + 1 => have := negSpanStep_finiteDimensional v n
    finiteDimensional_bracketSpan (negRootSubmodule b).toSubmodule (negSpanStep b v n)
private lemma negSpanStep_le_iSup_eigenspace {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) :
    ∀ k : ℕ, negSpanStep b v k ≤ ⨆ (ν : Dual K H) (_ : AtLeastDepth b lam k ν),
      negSpanStep b v k ⊓ eigenspaceH (L := L) (H := H) M ν
  | 0 => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <| Submodule.mem_iSup_of_mem lam <|
      Submodule.mem_iSup_of_mem ⟨(isPartialOrder_weightLE b).refl lam, 0, le_rfl, by simp⟩
        ⟨Submodule.mem_span_singleton_self v, hv.lie_cartan⟩)
  | k + 1 => by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨y, hy, w, hw, rfl⟩
    have hw' := negSpanStep_le_iSup_eigenspace hv k hw; clear hw
    induction hw' using Submodule.iSup_induction' with
    | zero => simp | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
    | mem ν _ hν =>
      induction hν using Submodule.iSup_induction' with
      | zero => simp | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | mem hdepth z hz =>
        refine biSup_ind (fun u => ⁅u, z⁆ ∈ _) (by simp)
          (fun _ _ h₁ h₂ => by rw [add_lie]; exact add_mem h₁ h₂) (fun α hα u hu => ?_) hy
        have hmem_step : ⁅u, z⁆ ∈ negSpanStep b v (k + 1) := Submodule.subset_span
          ⟨u, LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hα hu), z, hz.1, rfl⟩
        have hle' : WeightLE b (α.1.toLinear + ν) lam := by
          let R := rootSystem H; let _ := R.indexNeg
          have hcl := ((R.root_reflectionPerm α α).trans (R.reflection_apply_self α)) ▸
            mem_closure_of_isPos b ((Base.IsPos.neg_iff_not b α).mpr hα)
          rw [WeightLE, show lam - (α.1.toLinear + ν) = (lam - ν) + -R.root α from by
            change lam - (α.1.toLinear + ν) = (lam - ν) + -α.1.toLinear; abel]
          exact AddSubmonoid.add_mem _ hdepth.1 hcl
        obtain ⟨m, hkm, hm⟩ := hdepth.2
        have hneg_ht : b.height α < 0 := lt_of_le_of_ne (not_lt.mp hα) (b.height_ne_zero α)
        refine Submodule.mem_iSup_of_mem (α.1.toLinear + ν) (Submodule.mem_iSup_of_mem
          ⟨hle', m + (-b.height α).toNat, by omega, ?_⟩
          ⟨hmem_step, lie_rootSpace_eigenspaceH (H := H) hu hz.2⟩)
        rw [show lam - (α.1.toLinear + ν) = (lam - ν) - (rootSystem H).root α by
          change lam - (α.1.toLinear + ν) = (lam - ν) - α.1.toLinear; abel, map_sub, hm, weightHeight_root]
        have hpos : ((-b.height α).toNat : ℤ) = -b.height α := Int.toNat_of_nonneg (by omega)
        push_cast; rw [show (((-b.height α).toNat : ℕ) : K) = (-(b.height α) : ℤ) by exact_mod_cast hpos]
        push_cast; ring
private lemma cyclic_genWeightSpace_decomp {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) (hcyc : LieSubmodule.lieSpan K L {v} = ⊤) :
    (⨆ μ : Dual K H, eigenspaceH (L := L) (H := H) M μ) = ⊤ ∧
    (∀ μ : Dual K H, (genWeightSpace M μ).toSubmodule = eigenspaceH (L := L) (H := H) M μ) ∧
    (∀ μ : Dual K H, FiniteDimensional K (genWeightSpace M μ)) := by
  have hneg_top : negSpan b v = ⊤ := by rw [← lieSpan_singleton_eq_negSpan b hv, hcyc, LieSubmodule.top_toSubmodule]
  have hiSup : (⨆ μ : Dual K H, eigenspaceH (L := L) (H := H) M μ) = ⊤ := by
    rw [eq_top_iff, ← hneg_top]; exact iSup_le fun k => (negSpanStep_le_iSup_eigenspace b hv k).trans
      (iSup₂_le fun ν _ => inf_le_right.trans (le_iSup _ ν))
  have hwt_bound (μ : Dual K H) (d : ℕ) (hd : weightHeight b (lam - μ) = (d : K)) :
      (genWeightSpace M μ).toSubmodule ≤
        (⨆ k ∈ Finset.range (d + 1), negSpanStep b v k) ⊓ eigenspaceH (L := L) (H := H) M μ := by
    set T : Submodule K M := ⨆ k ∈ Finset.range (d + 1), negSpanStep b v k
    have hsplit : (⊤ : Submodule K M) ≤ (T ⊓ eigenspaceH (L := L) (H := H) M μ) ⊔
        ⨆ (ν : Dual K H) (_ : ν ≠ μ), eigenspaceH (L := L) (H := H) M ν := by
      rw [← hneg_top]; refine iSup_le fun k => (negSpanStep_le_iSup_eigenspace b hv k).trans (iSup₂_le fun ν hν => ?_)
      by_cases hμν : ν = μ
      · subst hμν; obtain ⟨m, hkm, hm⟩ := hν.2
        have hmd : m = d := Nat.cast_injective (R := K) (hm.symm.trans hd)
        exact le_sup_of_le_left (inf_le_inf_right _ (le_iSup₂_of_le k (Finset.mem_range.mpr (by omega)) le_rfl))
      · exact le_sup_of_le_right (inf_le_right.trans (le_iSup₂_of_le ν hμν le_rfl))
    intro u hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hsplit (Submodule.mem_top : u ∈ ⊤))
    have hu₂_wt : u₂ ∈ genWeightSpace M μ := by simpa using sub_mem hu (eigenspaceH_le_genWeightSpace (L := L) (H := H) μ hu₁.2)
    have hu₂_other : u₂ ∈ ⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ :=
      (iSup₂_le fun ν hν x hx => LieSubmodule.mem_iSup_of_mem (ν : H → K)
        (LieSubmodule.mem_iSup_of_mem (fun h => hν (DFunLike.coe_injective h))
          (eigenspaceH_le_genWeightSpace (L := L) (H := H) ν hx)) :
        (⨆ (ν : Dual K H) (_ : ν ≠ μ), eigenspaceH (L := L) (H := H) M ν) ≤
          (⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ).toSubmodule) hu₂
    have hu₂_zero : u₂ = 0 := (disjoint_iff.mp (iSupIndep_genWeightSpace K H M (μ : H → K))).le ⟨hu₂_wt, hu₂_other⟩
    simpa [hu₂_zero] using hu₁
  have hle_wt {μ : Dual K H} (hne : genWeightSpace M μ ≠ ⊥) : WeightLE b μ lam :=
    weightLE_of_inf_genWeightSpace_ne_bot b hv (by
      have htop : (LieSubmodule.lieSpan K L {v}).restr H = ⊤ := by rw [hcyc]; ext; simp
      rwa [htop, top_inf_eq])
  refine ⟨hiSup, fun μ => le_antisymm ?_ (eigenspaceH_le_genWeightSpace (L := L) (H := H) μ), fun μ => ?_⟩
  · by_cases hbot : genWeightSpace M μ = ⊥
    · rw [hbot, LieSubmodule.bot_toSubmodule]; exact bot_le
    · obtain ⟨d, hd⟩ := weightHeight_of_weightLE b (hle_wt hbot); exact (hwt_bound μ d hd).trans inf_le_right
  · by_cases hbot : genWeightSpace M μ = ⊥
    · change FiniteDimensional K (genWeightSpace M μ).toSubmodule; rw [hbot, LieSubmodule.bot_toSubmodule]; infer_instance
    · obtain ⟨d, hd⟩ := weightHeight_of_weightLE b (hle_wt hbot); have hsub := (hwt_bound μ d hd).trans inf_le_left
      have := finiteDimensional_finset_biSup (Finset.range (d + 1)) (negSpanStep b v) fun k _ => negSpanStep_finiteDimensional b v k
      exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
/-- For any cyclic highest-weight module, the Cartan subalgebra acts triangularizably (diagonally). -/
theorem cyclic_isTriangularizable {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) (hcyc : LieSubmodule.lieSpan K L {v} = ⊤) :
    IsTriangularizable K H M where
  maxGenEigenspace_eq_top h := by
    rw [eq_top_iff, ← (cyclic_genWeightSpace_decomp b hv hcyc).1]
    exact iSup_le fun μ u hu => Submodule.mem_iSup_of_mem (μ h)
      ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [hu h]⟩)
/-- For every `lam : Dual K H`, `H` acts triangularizably on `SimpleHighestWeight b lam`. -/
theorem simpleHighestWeight_isTriangularizable (lam : Dual K H) :
    IsTriangularizable K H (SimpleHighestWeight b lam) := have := simpleHighestWeight_isIrreducible b lam
  cyclic_isTriangularizable b (simpleGen_isHighestWeightVector b lam) (lieSpan_eq_top_of_isIrreducible (simpleGen_ne_zero b lam))
/-- Every weight space of `SimpleHighestWeight b lam` is finite-dimensional. -/
theorem simpleHighestWeight_genWeightSpace_finiteDimensional (lam μ : Dual K H) :
    FiniteDimensional K (genWeightSpace (SimpleHighestWeight b lam) μ) := have := simpleHighestWeight_isIrreducible b lam
  (cyclic_genWeightSpace_decomp b (simpleGen_isHighestWeightVector b lam) (lieSpan_eq_top_of_isIrreducible (simpleGen_ne_zero b lam))).2.2 μ

/-! ### 2. Simple-Root Integrability and Local `sl₂`-Finiteness -/
private lemma lie_simple_pos_neg_eq_zero {α β : H.root} (hα : α ∈ b.support) (hβ : β ∈ b.support)
    (hne : β ≠ α) {x f : L} (hx : x ∈ rootSpace H β.1) (hf : f ∈ rootSpace H (-α.1)) : ⁅x, f⁆ = 0 := by
  by_contra hxf; have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hf
  let γ : Weight K H L := ⟨(β.1 : H → K) + (-α.1), fun hb => hxf (by simpa [hb] using hmem)⟩
  have hγ_ne : γ.IsNonZero := fun h0 => hne <| Subtype.ext <| Weight.ext fun h => by
    have := congrFun h0.eq h; simp only [γ, Pi.zero_apply] at this
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
  let γ' : H.root := ⟨γ, by simpa [LieSubalgebra.root] using hγ_ne⟩
  have hroot : (rootSystem H).root γ' = (rootSystem H).root β - (rootSystem H).root α := by
    ext h; change β.1 h + -α.1 h = β.1 h - α.1 h; ring
  have hht : ((b.height γ' : ℤ) : K) = 0 := by
    rw [← weightHeight_root b γ', hroot, map_sub, weightHeight_root, weightHeight_root,
      b.height_one_of_mem_support hβ, b.height_one_of_mem_support hα, sub_self]
  exact b.height_ne_zero γ' (by simpa using hht)
private lemma lie_cartan_pow_toEnd_neg_root {α : H.root} {f : L} (hf : f ∈ rootSpace H (-α.1))
    {v : M} {lam : Dual K H} (hv : ∀ h : H, ⁅h, v⁆ = lam h • v) :
    ∀ k : ℕ, ∀ h : H, ⁅h, (toEnd K L M f ^ k) v⁆ = (lam - k • α.1.toLinear) h • (toEnd K L M f ^ k) v
  | 0, h => by simpa using hv h
  | k + 1, h => by
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]; change ⁅(h : L), ⁅f, (toEnd K L M f ^ k) v⁆⁆ = _
    rw [leibniz_lie, show ⁅(h : L), f⁆ = (-(α.1 h)) • f by
      simpa [Pi.neg_apply] using lie_eq_smul_of_mem_rootSpace hf h, smul_lie,
      show ⁅(h : L), (toEnd K L M f ^ k) v⁆ = (lam - k • α.1.toLinear) h • (toEnd K L M f ^ k) v
        from lie_cartan_pow_toEnd_neg_root hf hv k h, lie_smul, ← add_smul]
    congr 1; simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change -(α.1 h) + (lam h - (k : K) * α.1 h) = lam h - ((k : K) + 1) * α.1 h; ring
/-- **Simple-Root Integrability:** `f_α^{m_α + 1} · v = 0` for every simple root `α`. -/
theorem simple_lowering_pow_eq_zero [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam)
    {α : H.root} (hα : α ∈ b.support) {h_α e f : L} (ht : IsSl2Triple h_α e f)
    (he : e ∈ rootSpace H α.1) (hf : f ∈ rootSpace H (-α.1))
    {m : ℕ} (hm : lam (coroot α.1) = (m : K)) : (toEnd K L M f ^ (m + 1)) v = 0 := by
  by_contra hw_ne; set w : M := (toEnd K L M f ^ (m + 1)) v
  have hα0 := LieSubalgebra.isNonZero_coe_root α
  have hprim : ht.HasPrimitiveVectorWith v (m : K) :=
    ⟨hv.ne_zero, by rw [ht.h_eq_coroot hα0 he hf, ← hm]; exact hv.lie_cartan (coroot α.1),
      hv.lie_pos_root α (b.isPos_of_mem_support hα) e he⟩
  have hw_simp : ∀ β ∈ b.support, ∀ x ∈ rootSpace H β.1, ⁅x, w⁆ = 0 := fun β hβ x hx => by
    rcases eq_or_ne β α with rfl | hβα
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H β.1)
        (by simpa using ht.e_ne_zero)).mp (finrank_rootSpace_eq_one β.1 hα0) ⟨x, hx⟩
      have hce : c • e = x := congrArg Subtype.val hc
      rw [← hce, smul_lie, hprim.lie_e_pow_succ_toEnd_f m, sub_self, mul_zero, zero_smul, smul_zero]
    · have hcomm : ∀ k : ℕ, ⁅x, (toEnd K L M f ^ k) v⁆ = (toEnd K L M f ^ k) ⁅x, v⁆ := fun k => by
        induction k with | zero => simp | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, toEnd_apply_apply,
            toEnd_apply_apply, leibniz_lie, lie_simple_pos_neg_eq_zero b hα hβ hβα hx hf,
            zero_lie, zero_add, ih]
      rw [hcomm (m + 1), hv.lie_pos_root β (b.isPos_of_mem_support hβ) x hx, map_zero]
  have hw : IsHighestWeightVector b w (lam - (m + 1) • α.1.toLinear) := (isHighestWeightVector_iff_simple b).mpr
    ⟨hw_ne, lie_cartan_pow_toEnd_neg_root hf hv.lie_cartan (m + 1), hw_simp⟩
  have hzero : ((m + 1 : ℕ) : K) • (rootSystem H).root α = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact sub_eq_self.mp (hv.weight_eq_of_isIrreducible b hw).symm
  exact (rootSystem H).ne_zero α ((smul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
/-- **Local `sl₂(α)`-Finiteness:** Every element lies in a finite-dimensional `⟨H, e_α, f_α⟩`-submodule. -/
theorem exists_finiteDimensional_sl2_submodule [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam)
    {α : H.root} (hα : α ∈ b.support) {h_α e f : L} (ht : IsSl2Triple h_α e f)
    (he : e ∈ rootSpace H α.1) (hf : f ∈ rootSpace H (-α.1))
    {m : ℕ} (hm : lam (coroot α.1) = (m : K)) :
    let Lα : LieSubalgebra K L := LieSubalgebra.lieSpan K L ((H : Set L) ∪ {e, f})
    ∀ u : M, ∃ U : LieSubmodule K Lα M, FiniteDimensional K U ∧ u ∈ U := by
  intro Lα; have hα0 := LieSubalgebra.isNonZero_coe_root α
  have hprim : ht.HasPrimitiveVectorWith v (m : K) :=
    ⟨hv.ne_zero, by rw [ht.h_eq_coroot hα0 he hf, ← hm]; exact hv.lie_cartan (coroot α.1),
      hv.lie_pos_root α (b.isPos_of_mem_support hα) e he⟩
  have hpow0 := simple_lowering_pow_eq_zero b hv hα ht he hf hm
  let locFin : LieSubmodule K L M :=
    { carrier := {u : M | ∃ U : LieSubmodule K Lα M, FiniteDimensional K U ∧ u ∈ U}
      zero_mem' := ⟨⊥, inferInstance, rfl⟩
      add_mem' := fun {_ _} ⟨U₁, _, hu₁⟩ ⟨U₂, _, hu₂⟩ =>
        ⟨U₁ ⊔ U₂, by change FiniteDimensional K (U₁ ⊔ U₂).toSubmodule; rw [LieSubmodule.sup_toSubmodule]
                     exact Submodule.finiteDimensional_sup U₁.toSubmodule U₂.toSubmodule,
          add_mem (LieSubmodule.mem_sup_left hu₁) (LieSubmodule.mem_sup_right hu₂)⟩
      smul_mem' := fun c {_} ⟨U, hU, hu⟩ => ⟨U, hU, U.smul_mem c hu⟩
      lie_mem := fun {x u} ⟨U, _, hu⟩ => by
        let W₀ : Submodule K M := Submodule.span K
          {w : M | ∃ y ∈ (⊤ : Submodule K L), ∃ z ∈ U.toSubmodule, ⁅y, z⁆ = w}
        let W : LieSubmodule K Lα M := { W₀ with
          lie_mem := fun {z w} hw => show ⁅z, w⁆ ∈ W₀ from
            Submodule.span_induction (fun _ ⟨y, _, u', hu', h⟩ => h ▸ by
              change ⁅(z : L), ⁅y, u'⁆⁆ ∈ W₀; rw [leibniz_lie]
              exact add_mem (Submodule.subset_span ⟨⁅(z : L), y⁆, trivial, u', hu', rfl⟩)
                (Submodule.subset_span ⟨y, trivial, ⁅z, u'⁆, U.lie_mem hu', rfl⟩))
              (by simp) (fun _ _ _ _ h₁ h₂ => by rw [lie_add]; exact add_mem h₁ h₂)
              (fun c _ _ h => by rw [lie_smul]; exact Submodule.smul_mem _ c h) hw }
        exact ⟨W, finiteDimensional_bracketSpan (⊤ : Submodule K L) U.toSubmodule,
          Submodule.subset_span ⟨x, trivial, u, hu, rfl⟩⟩ }
  let U₀sub : Submodule K M := Submodule.span K (Set.range fun k : Fin (m + 1) => (toEnd K L M f ^ k.1) v)
  have hgen (x : L) (hx : ∀ k : Fin (m + 1), ⁅x, (toEnd K L M f ^ k.1) v⁆ ∈ U₀sub) :
      ∀ w ∈ U₀sub, ⁅x, w⁆ ∈ U₀sub := fun w hw => Submodule.span_induction (fun _ ⟨k, hk⟩ => hk ▸ hx k)
    (by simp) (fun _ _ _ _ h₁ h₂ => by rw [lie_add]; exact add_mem h₁ h₂)
    (fun c _ _ h => by rw [lie_smul]; exact Submodule.smul_mem _ c h) hw
  have hU₀_stab : Lα ≤
      { carrier := {x : L | ∀ w ∈ U₀sub, ⁅x, w⁆ ∈ U₀sub}, zero_mem' := fun _ _ => by simp
        add_mem' := fun {_ _} hx hy w hw => by rw [add_lie]; exact add_mem (hx w hw) (hy w hw)
        smul_mem' := fun c {_} hx w hw => by rw [smul_lie]; exact Submodule.smul_mem _ c (hx w hw)
        lie_mem' := fun {_ _} hx hy w hw => by rw [lie_lie]; exact sub_mem (hx _ (hy w hw)) (hy _ (hx w hw)) :
          LieSubalgebra K L } := by
    have hH (x : L) (hxH : x ∈ H) := hgen x fun k => by
      change ⁅(⟨x, hxH⟩ : H), (toEnd K L M f ^ k.1) v⁆ ∈ U₀sub
      rw [lie_cartan_pow_toEnd_neg_root hf hv.lie_cartan k.1 ⟨x, hxH⟩]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hE := hgen e fun k => by
      cases hk0 : k.1 with
      | zero => simpa using (show ⁅e, v⁆ ∈ U₀sub by rw [hprim.lie_e]; exact zero_mem _)
      | succ j => rw [hprim.lie_e_pow_succ_toEnd_f j]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩)
    have hF := hgen f fun k => by
      rw [show ⁅f, (toEnd K L M f ^ k.1) v⁆ = (toEnd K L M f ^ (k.1 + 1)) v by simp [pow_succ']]
      by_cases hlt : k.1 + 1 < m + 1
      · exact Submodule.subset_span ⟨⟨k.1 + 1, hlt⟩, rfl⟩
      · rw [show k.1 + 1 = m + 1 by omega, hpow0]; exact zero_mem _
    exact LieSubalgebra.lieSpan_le.mpr fun x hx => by rcases hx with hxH | rfl | rfl <;> [exact hH x hxH; exact hE; exact hF]
  let U₀ : LieSubmodule K Lα M := { U₀sub with lie_mem := fun {z w} hw => hU₀_stab z.2 w hw }
  have hv_mem : v ∈ locFin := ⟨U₀, FiniteDimensional.span_of_finite K (Set.finite_range _), Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩⟩
  have htop : locFin = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top locFin).resolve_left fun hb => hv.ne_zero (by rwa [hb] at hv_mem)
  exact fun u => show u ∈ locFin by rw [htop]; trivial

/-! ### 3. Weyl-Reflection Invariance, Dual-`ρ` Height Descent, and Finite-Dimensionality -/
/-- Simple reflections preserve the nonzero weight set of any dominant-integral irreducible module. -/
theorem genWeightSpace_reflection_ne_bot [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) (hdom : IsDominantIntegral b lam)
    {α : H.root} (hα : α ∈ b.support) {μ : Dual K H} (hμ : genWeightSpace M μ ≠ ⊥) :
    genWeightSpace M ((rootSystem H).reflection α μ) ≠ ⊥ := by
  have hα0 := LieSubalgebra.isNonZero_coe_root α
  obtain ⟨h_α, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα0
  obtain ⟨m, hm⟩ := hdom α hα; have hh_eq : h_α = (coroot α.1 : L) := ht.h_eq_coroot hα0 he hf
  have hcyc := lieSpan_eq_top_of_isIrreducible (K := K) (L := L) hv.ne_zero
  obtain ⟨u, hu_wt, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (genWeightSpace M μ).toSubmodule)
    (by rwa [← LieSubmodule.bot_toSubmodule (R := K) (L := H) (M := M), ne_eq, LieSubmodule.toSubmodule_inj])
  have hu_eig : ∀ h : H, ⁅h, u⁆ = μ h • u := ((cyclic_genWeightSpace_decomp b hv hcyc).2.1 μ).le hu_wt
  let Lα : LieSubalgebra K L := LieSubalgebra.lieSpan K L ((H : Set L) ∪ {e, f})
  obtain ⟨U, _, huU⟩ := exists_finiteDimensional_sl2_submodule b hv hα ht he hf hm u
  let h' : Lα := ⟨h_α, LieSubalgebra.subset_lieSpan (Or.inl (hh_eq ▸ (coroot α.1).2))⟩
  let e' : Lα := ⟨e, LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl))⟩
  let f' : Lα := ⟨f, LieSubalgebra.subset_lieSpan (Or.inr (Or.inr rfl))⟩
  have ht' : IsSl2Triple h' e' f' := ⟨fun h0 => ht.h_ne_zero (congrArg Subtype.val h0),
    Subtype.ext ht.lie_e_f, Subtype.ext ht.lie_h_e_nsmul, Subtype.ext ht.lie_h_f_nsmul⟩
  obtain ⟨w, hw⟩ := sl2Triple_weyl_conj_cartan K (LieModule.toEnd K Lα U) ht'
  let v' : U := w ⟨u, huU⟩
  have hv'_ne : (v' : M) ≠ 0 := fun h0 =>
    hu_ne (congrArg Subtype.val (w.injective ((Subtype.ext h0).trans (map_zero w).symm)))
  have hv'_eig : ∀ h : H, ⁅h, (v' : M)⁆ = ((rootSystem H).reflection α μ) h • (v' : M) := fun h => by
    set sh : H := (rootSystem H).coreflection α h
    let sh' : Lα := ⟨(sh : L), LieSubalgebra.subset_lieSpan (Or.inl sh.2)⟩
    have hconj := hw sh' (α.1 sh) (Subtype.ext (lie_eq_smul_of_mem_rootSpace he sh))
      (Subtype.ext (by simpa [Pi.neg_apply] using lie_eq_smul_of_mem_rootSpace hf sh))
    have hrefl_sh : sh' - α.1 sh • h' = ⟨(h : L), LieSubalgebra.subset_lieSpan (Or.inl h.2)⟩ := Subtype.ext <| by
      change (sh : L) - α.1 sh • h_α = (h : L); rw [hh_eq]
      have hss : (rootSystem H).coreflection α sh = h := (rootSystem H).coreflection_same α h
      rw [RootPairing.coreflection_apply] at hss; exact congrArg Subtype.val hss
    have happ := LinearMap.congr_fun hconj v'
    rw [LinearEquiv.conj_apply] at happ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, v', LinearEquiv.symm_apply_apply, hrefl_sh] at happ
    rw [show (LieModule.toEnd K Lα U sh') ⟨u, huU⟩ = μ sh • ⟨u, huU⟩ from Subtype.ext (hu_eig sh), map_smul] at happ
    have hμsh : μ sh = ((rootSystem H).reflection α μ) h := by
      rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      change μ (h - α.1 h • coroot α.1) = μ h - μ (coroot α.1) * α.1 h; rw [map_sub, map_smul, smul_eq_mul, mul_comm]
    simpa [hμsh, v'] using congrArg Subtype.val happ.symm
  intro hbot; have hmem := eigenspaceH_le_genWeightSpace (L := L) (H := H) _ hv'_eig
  rw [hbot] at hmem; exact hv'_ne hmem
private lemma apply_weylRho_flip_eq_weightHeight (x : Dual K H) :
    x (weylRho b.flip) = weightHeight b x := by
  classical
  exact LinearMap.congr_fun (b.toWeightBasis.ext fun i => by
    rw [RootPairing.Base.toWeightBasis_apply, LinearMap.applyₗ_apply_apply, weightHeight_root,
      b.height_one_of_mem_support i.2, Int.cast_one]
    exact weylRho_pairing_simple (b := b.flip) i.2 :
    (LinearMap.applyₗ (R := K) (weylRho b.flip) : Dual K H →ₗ[K] K) = weightHeight b) x
private lemma exists_nat_two_mul_apply_weylRho_flip {ν : Dual K H} (hν : IsDominantIntegral b ν) :
    ∃ B : ℕ, 2 * ν (weylRho b.flip) = (B : K) := by
  classical
  have hpos_coroot (i : H.root) (hi : i ∈ posRoots b.flip) :
      ∃ f : H.root → ℕ, (rootSystem H).coroot i = ∑ j ∈ b.support, f j • (rootSystem H).coroot j := by
    obtain ⟨f, -, hf | hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg i
    · exact ⟨f, hf⟩
    · exfalso; have hpos : 0 < b.flip.height i := mem_posRoots.mp hi
      have hroot : (rootSystem H).flip.root i = ∑ j ∈ b.flip.support, (-(f j : ℤ)) • (rootSystem H).flip.root j := by
        rw [hf, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [neg_smul, natCast_zsmul]
      rw [b.flip.height_eq_sum hroot] at hpos
      have : ∑ j ∈ b.flip.support, (-(f j : ℤ)) ≤ 0 := Finset.sum_nonpos fun _ _ => by omega
      omega
  have h2ρ : (2 : K) • weylRho b.flip = ∑ i ∈ posRoots b.flip, (rootSystem H).coroot i := by
    change (2 : K) • ((2 : K)⁻¹ • ∑ i ∈ posRoots b.flip, (rootSystem H).coroot i) = _
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  choose f hf using hpos_coroot; choose k hk using hν
  refine ⟨∑ i ∈ (posRoots b.flip).attach, ∑ j ∈ b.support.attach, f i.1 i.2 j.1 * k j.1 j.2, ?_⟩
  rw [← smul_eq_mul, ← map_smul, h2ρ, map_sum, ← Finset.sum_attach (posRoots b.flip), Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf i.1 i.2, map_sum, ← Finset.sum_attach b.support, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_nsmul, show ν ((rootSystem H).coroot j.1) = (k j.1 j.2 : K) from hk j.1 j.2, nsmul_eq_mul, Nat.cast_mul]
private lemma exists_int_apply_coroot_of_weightLE {lam μ : Dual K H}
    (hdom : IsDominantIntegral b lam) (hle : WeightLE b μ lam) {α : H.root} (hα : α ∈ b.support) :
    ∃ z : ℤ, μ (coroot α.1) = (z : K) := by
  obtain ⟨m, hm⟩ := hdom α hα; obtain ⟨c, hc⟩ := exists_nat_sum_of_mem_closure b hle
  refine ⟨(m : ℤ) - ∑ i : b.support, (c i : ℤ) * (rootSystem H).pairingIn ℤ i.1 α, ?_⟩
  rw [show μ (coroot α.1) = lam (coroot α.1) - (lam - μ) (coroot α.1) by simp, hm, hc,
    LinearMap.sum_apply, Int.cast_sub, Int.cast_natCast, Int.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; congr 1
  change (rootSystem H).pairing i.1 α = ((rootSystem H).pairingIn ℤ i.1 α : K)
  rw [← (rootSystem H).algebraMap_pairingIn ℤ i.1 α]; rfl
/-- Only finitely many dominant integral weights lie below a given dominant integral weight `lam`. -/
theorem finite_dominantIntegral_weightLE {lam : Dual K H} (hdom : IsDominantIntegral b lam) :
    {ν : Dual K H | WeightLE b ν lam ∧ IsDominantIntegral b ν}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_two_mul_apply_weylRho_flip b hdom
  refine (Set.finite_range (fun f : b.support → Fin (B + 1) =>
    lam - ∑ i : b.support, (f i : ℕ) • (rootSystem H).root i.1)).subset ?_
  rintro ν ⟨hle, hνdom⟩; obtain ⟨c, hc⟩ := exists_nat_sum_of_mem_closure b hle
  obtain ⟨Bν, hBν⟩ := exists_nat_two_mul_apply_weylRho_flip b hνdom
  have hht : weightHeight b (lam - ν) = ((∑ i : b.support, c i : ℕ) : K) := by
    rw [hc, map_sum, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => by
      rw [map_nsmul, weightHeight_root, b.height_one_of_mem_support i.2, Int.cast_one, nsmul_eq_mul, mul_one]
  have hsum_le : 2 * (∑ i : b.support, c i) + Bν = B := Nat.cast_injective (R := K) <| by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hht,
      ← apply_weylRho_flip_eq_weightHeight b (lam - ν), LinearMap.sub_apply, mul_sub, hB, hBν, sub_add_cancel]
  have hci : ∀ i : b.support, c i < B + 1 := fun i => by
    have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  exact ⟨fun i => ⟨c i, hci i⟩, by
    change lam - ∑ i : b.support, c i • (rootSystem H).root i.1 = ν; rw [← hc, sub_sub_cancel]⟩
/-- **All-Rank Cartan–Weyl Finite-Dimensionality Theorem:** Every irreducible highest-weight module
with dominant integral highest weight is finite-dimensional. -/
theorem isIrreducible_highestWeight_finiteDimensional [LieModule.IsIrreducible K L M]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) (hdom : IsDominantIntegral b lam) :
    FiniteDimensional K M := by
  classical
  have hcyc := lieSpan_eq_top_of_isIrreducible (K := K) (L := L) hv.ne_zero
  obtain ⟨hiSup_eig, heig, hfd_wt⟩ := cyclic_genWeightSpace_decomp b hv hcyc
  let Wts : Set (Dual K H) := {μ : Dual K H | genWeightSpace M μ ≠ ⊥}
  have hle_of_mem : ∀ μ ∈ Wts, WeightLE b μ lam := fun μ hμ => weightLE_of_inf_genWeightSpace_ne_bot b hv
    (by have htop : (LieSubmodule.lieSpan K L {v}).restr H = ⊤ := by rw [hcyc]; ext; simp
        rwa [htop, top_inf_eq])
  have hdesc : ∀ d : ℕ, ∀ μ ∈ Wts, weightHeight b (lam - μ) = (d : K) →
      ∃ w : (rootSystem H).weylGroup, w • μ ∈ Wts ∧ IsDominantIntegral b (w • μ) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro μ hμ hd; by_cases hμdom : IsDominantIntegral b μ
      · exact ⟨1, by simpa using hμ, by simpa using hμdom⟩
      · unfold IsDominantIntegral at hμdom; push Not at hμdom; obtain ⟨α, hα, hnotnat⟩ := hμdom
        obtain ⟨z, hz⟩ := exists_int_apply_coroot_of_weightLE b hdom (hle_of_mem μ hμ) hα
        have hz_neg : z < 0 := by
          by_contra hge
          exact hnotnat z.toNat (by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg (not_lt.mp hge)).symm)
        set μ' : Dual K H := (rootSystem H).reflection α μ
        have hμ' : μ' ∈ Wts := genWeightSpace_reflection_ne_bot b hv hdom hα hμ
        obtain ⟨d', hd'⟩ := weightHeight_of_weightLE b (hle_of_mem μ' hμ')
        have hstep : (d' : ℤ) = (d : ℤ) + z := Int.cast_injective (α := K) <| by
          push_cast; rw [← hd', ← hd, ← hz, ← apply_weylRho_flip_eq_weightHeight b (lam - μ'),
            ← apply_weylRho_flip_eq_weightHeight b (lam - μ), LinearMap.sub_apply, LinearMap.sub_apply]
          have h1 : μ' (weylRho b.flip) = μ ((rootSystem H).coreflection α (weylRho b.flip)) := by
            dsimp only [μ']; rw [RootPairing.reflection_apply, RootPairing.coreflection_apply,
              LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
          have hrefl_ρ : μ' (weylRho b.flip) = μ (weylRho b.flip) - μ (coroot α.1) := by
            rw [h1]; change μ ((rootSystem H).flip.reflection α (weylRho b.flip)) = _
            rw [reflection_weylRho_simple (b := b.flip) hα, map_sub]; rfl
          rw [hrefl_ρ]; ring
        obtain ⟨w', hw'W, hw'dom⟩ := ih d' (by omega) μ' hμ' hd'
        exact ⟨w' * weylGroup.ofIdx (rootSystem H) α,
          by simpa [mul_smul, weylGroup.ofIdx_smul, μ'] using hw'W,
          by simpa [mul_smul, weylGroup.ofIdx_smul, μ'] using hw'dom⟩
  let WtsDom : Set (Dual K H) := {ν : Dual K H | WeightLE b ν lam ∧ IsDominantIntegral b ν}
  have : Finite (rootSystem H).weylGroup := finite_weylGroup_charZero (H := H)
  have : Finite WtsDom := (finite_dominantIntegral_weightLE b hdom).to_subtype
  have hWts_fin : Wts.Finite :=
    (Set.finite_range (fun p : (rootSystem H).weylGroup × WtsDom => p.1⁻¹ • p.2.1)).subset fun μ hμ => by
      obtain ⟨d, hd⟩ := weightHeight_of_weightLE b (hle_of_mem μ hμ)
      obtain ⟨w, hwW, hwdom⟩ := hdesc d μ hμ hd
      exact ⟨(w, ⟨w • μ, hle_of_mem _ hwW, hwdom⟩), inv_smul_smul w μ⟩
  have htop_eq : (⨆ μ ∈ hWts_fin.toFinset, (genWeightSpace M μ).toSubmodule) = ⊤ := by
    rw [eq_top_iff, ← hiSup_eig]; refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ Wts
    · rw [← heig μ]; exact le_iSup₂_of_le μ (hWts_fin.mem_toFinset.mpr hμ) le_rfl
    · rw [← heig μ, show genWeightSpace M μ = ⊥ by simpa [Wts] using hμ, LieSubmodule.bot_toSubmodule]; exact bot_le
  have := finiteDimensional_finset_biSup hWts_fin.toFinset (fun μ => (genWeightSpace M μ).toSubmodule) fun μ _ => hfd_wt μ
  rw [htop_eq] at this; exact Module.Finite.equiv Submodule.topEquiv
/-- **Cartan–Weyl Existence Theorem:** `SimpleHighestWeight b lam` is finite-dimensional for every
dominant integral weight `lam`. -/
theorem simpleHighestWeight_finiteDimensional {lam : Dual K H} (hdom : IsDominantIntegral b lam) :
    FiniteDimensional K (SimpleHighestWeight b lam) :=
  have := simpleHighestWeight_isIrreducible b lam
  isIrreducible_highestWeight_finiteDimensional b (simpleGen_isHighestWeightVector b lam) hdom
end HighestWeightFiniteness

/-! ### 4. Complete All-Rank Cartan–Weyl Classification Theorems & `sl₃(ℂ)` Check -/
section Classification
universe u v
/-- **All-Rank Cartan–Weyl Existence and Weyl Dimension Formula over any Characteristic-Zero Field `K`**. -/
theorem cartan_weyl_existence_charZero {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (rootSystem H).Base) {lam : Dual K H} (hdom : IsDominantIntegral b lam) :
    FiniteDimensional K (SimpleHighestWeight b lam) ∧ LieModule.IsIrreducible K L (SimpleHighestWeight b lam) ∧
    IsTriangularizable K H (SimpleHighestWeight b lam) ∧ IsHighestWeightVector b (simpleGen b lam) lam ∧
    (Module.finrank K (SimpleHighestWeight b lam) : K) = weylDim b lam := by
  have := simpleHighestWeight_finiteDimensional b hdom; have := simpleHighestWeight_isIrreducible b lam
  have := simpleHighestWeight_isTriangularizable b lam
  exact ⟨inferInstance, inferInstance, inferInstance, simpleGen_isHighestWeightVector b lam,
    charZero_weyl_dimension_formula b (simpleGen_isHighestWeightVector b lam)⟩
/-- **Complete All-Rank Cartan–Weyl Classification over any Characteristic-Zero Field `K`:**
`lam` is the highest weight of a finite-dimensional irreducible `H`-triangularizable `L`-module iff
`IsDominantIntegral b lam`, unique up to `L`-module isomorphism. -/
theorem cartan_weyl_classification_charZero {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (rootSystem H).Base) (lam : Dual K H) :
    (IsDominantIntegral b lam ↔
      ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
        (_ : LieRingModule L M) (_ : LieModule K L M) (_ : LieModule.IsIrreducible K L M)
        (_ : IsTriangularizable K H M) (v : M), IsHighestWeightVector b v lam) ∧
    (∀ {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
        [LieModule.IsIrreducible K L M₁] [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂]
        [LieModule K L M₂] [LieModule.IsIrreducible K L M₂] {v₁ : M₁} {v₂ : M₂},
        IsHighestWeightVector b v₁ lam → IsHighestWeightVector b v₂ lam → Nonempty (M₁ ≃ₗ⁅K, L⁆ M₂)) :=
  ⟨⟨fun hdom => ⟨SimpleHighestWeight b lam, inferInstance, inferInstance,
      simpleHighestWeight_finiteDimensional b hdom, inferInstance, inferInstance,
      simpleHighestWeight_isIrreducible b lam, simpleHighestWeight_isTriangularizable b lam,
      simpleGen b lam, simpleGen_isHighestWeightVector b lam⟩,
    fun ⟨_, _, _, _, _, _, _, _, _, hv⟩ => hv.isDominantIntegral b⟩,
    fun hv₁ hv₂ => ⟨equivOfIsHighestWeightVector b hv₁ hv₂⟩⟩
/-- **Unconditional All-Rank Cartan–Weyl Classification over `ℂ`:**
every dominant integral weight `lam : Dual ℂ H` is realized by `SimpleHighestWeight b lam`,
satisfying the Weyl character and dimension formulas, and unique up to `L`-module isomorphism. -/
theorem cartan_weyl_classification_complex {L : Type v} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) [Fintype (rootSystem H).weylGroup]
    {lam : Dual ℂ H} (hdom : IsDominantIntegral b lam) :
    letI : FiniteDimensional ℂ (SimpleHighestWeight b lam) := simpleHighestWeight_finiteDimensional b hdom
    FiniteDimensional ℂ (SimpleHighestWeight b lam) ∧ LieModule.IsIrreducible ℂ L (SimpleHighestWeight b lam) ∧
    IsHighestWeightVector b (simpleGen b lam) lam ∧
    weylAlt (rootSystem H) (weylRho b) * formalChar H (SimpleHighestWeight b lam) =
      weylAlt (rootSystem H) (lam + weylRho b) ∧
    weylDenom (rootSystem H) b * formalChar H (SimpleHighestWeight b lam) =
      weylAlt (rootSystem H) (lam + weylRho b) ∧
    (Module.finrank ℂ (SimpleHighestWeight b lam) : ℂ) = weylDim b lam ∧
    (∀ {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
      [LieModule.IsIrreducible ℂ L M] {v : M}, IsHighestWeightVector b v lam →
      Nonempty (M ≃ₗ⁅ℂ, L⁆ SimpleHighestWeight b lam)) := by
  have := simpleHighestWeight_finiteDimensional b hdom; have := simpleHighestWeight_isIrreducible b lam
  have hv := simpleGen_isHighestWeightVector b lam
  obtain ⟨hchar, hdenom, hdim⟩ := complex_weyl_character_and_dimension_formula b hv
  exact ⟨inferInstance, inferInstance, hv, hchar, hdenom, hdim, fun hv' => ⟨equivOfIsHighestWeightVector b hv' hv⟩⟩
open EverythingIsALie.Lie.SL3AllIrredsBridge EverythingIsALie.Lie.SL3HarmonicIrreducibility
  EverythingIsALie.Lie.SL3IrredClassification
/-- Non-vacuity check on `sl₃(ℂ)`: `SimpleHighestWeight sl3PosBase (sl3DomWeight p q)` is isomorphic
to `SL3Harmonic p q` and has dimension `(p + 1) * (q + 1) * (p + q + 2) / 2`. -/
theorem sl3_simpleHighestWeight_check (p q : ℕ) :
    Nonempty (SimpleHighestWeight sl3PosBase (sl3DomWeight p q) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ SL3Harmonic p q) ∧
    Module.finrank ℂ (SimpleHighestWeight sl3PosBase (sl3DomWeight p q)) = (p + 1) * (q + 1) * (p + q + 2) / 2 := by
  have := simpleHighestWeight_finiteDimensional sl3PosBase ((hwVec_isHighestWeightVector p q).isDominantIntegral sl3PosBase)
  have := simpleHighestWeight_isIrreducible sl3PosBase (sl3DomWeight p q)
  let e := equivOfIsHighestWeightVector sl3PosBase (simpleGen_isHighestWeightVector sl3PosBase (sl3DomWeight p q))
    (hwVec_isHighestWeightVector p q)
  exact ⟨⟨e⟩, by rw [e.toLinearEquiv.finrank_eq]; exact (sl3Harmonic_weyl_dimension p q).1⟩
end Classification
end
end EverythingIsALie.Lie.CartanWeylExistence
