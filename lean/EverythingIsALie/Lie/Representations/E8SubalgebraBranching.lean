/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.Reduced
import EverythingIsALie.Lie.Representations.E8AdjointRepBridge

/-! # Concrete Lie-Subalgebra Embeddings & Adjoint Decompositions Inside `e8LieAlgebra`
Builds a general root-subset subalgebra and invariant-submodule engine for any split Killing Lie
algebra `L` with Cartan subalgebra `H`, and instantiates it directly inside Mathlib's 248-dim
`e8LieAlgebra` for `so(16)` (`120 ⊕ 128`, exact `ℤ₂`-grading), `e₆ ⊕ su(3)` (`(78 ⊕ 8) ⊕ 81 ⊕ 81`),
and `so(10) ⊕ su(4)` (`(45 ⊕ 15) ⊕ 60 ⊕ 64 ⊕ 64`). -/

namespace EverythingIsALie.Lie.E8SubalgebraBranching
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module EverythingIsALie.Lie E8AdjointRepBridge
noncomputable section

/-! ### 1. Universal Root-Subset Subalgebra, Invariant Module & Direct-Sum Engine -/
section RootSubsetEngine
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

abbrev cartanIncl : H →ₗ[K] L := H.incl.toLinearMap
def negRoot (α : H.root) : H.root := ⟨-α.1, by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and, Weight.isNonZero_neg]; exact H.isNonZero_coe_root α⟩
def rootCartanSubmodule (P : H.root → Prop) : Submodule K H := Submodule.span K ((fun α : H.root => coroot α.1) '' {α : H.root | P α})
def rootSpanSubmodule (P : H.root → Prop) : Submodule K L := ⨆ (α : H.root) (_ : P α), (rootSpace H α.1).toSubmodule
def rootSubalgCarrier (P : H.root → Prop) : Submodule K L := (rootCartanSubmodule H P).map (cartanIncl H) ⊔ rootSpanSubmodule H P

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in private lemma rootSpace_le_rootSpan {P : H.root → Prop} {α : H.root} (hα : P α) : (rootSpace H α.1).toSubmodule ≤ rootSpanSubmodule H P := le_iSup₂_of_le α hα le_rfl
omit [CharZero K] [IsTriangularizable K H L] in private lemma rootSpace_le_rootSubalg {P : H.root → Prop} {α : H.root} (hα : P α) : (rootSpace H α.1).toSubmodule ≤ rootSubalgCarrier H P := (rootSpace_le_rootSpan H hα).trans le_sup_right
omit [CharZero K] [IsTriangularizable K H L] in private lemma coe_coroot_mem_rootCartan {P : H.root → Prop} {α : H.root} (hα : P α) : (coroot α.1 : L) ∈ (rootCartanSubmodule H P).map (cartanIncl H) := Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_image_of_mem _ hα))
omit [CharZero K] [IsTriangularizable K H L] in private lemma cartan_comm (a b : H) : ⁅(a : L), (b : L)⁆ = 0 := congrArg Subtype.val (by simp [trivial_lie_zero] : ⁅a, b⁆ = 0)
omit [CharZero K] in private lemma eq_negRoot_of_add_zero {α β : H.root} (h0 : (α.1 : H → K) + β.1 = 0) : β = negRoot H α := Subtype.ext <| Weight.ext fun t => by have ht := congrFun h0 t; simp only [Pi.add_apply, Pi.zero_apply] at ht; simpa [negRoot] using eq_neg_of_add_eq_zero_right ht
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootSpan_induction {P : H.root → Prop} (p : L → Prop) (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b)) (hsmul : ∀ (c : K) a, p a → p (c • a)) (hmem : ∀ α : H.root, P α → ∀ x ∈ rootSpace H α.1, p x) {x : L} (hx : x ∈ rootSpanSubmodule H P) : p x := (iSup₂_le fun α hα z hz => hmem α hα z hz : rootSpanSubmodule H P ≤ ⟨⟨⟨p, fun ha hb => hadd _ _ ha hb⟩, h0⟩, fun c _ ha => hsmul c _ ha⟩) hx
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootSpan_bracket_mem {A B : H.root → Prop} {M : Submodule K L}
    (h0 : ∀ α β : H.root, A α → B β → (α.1 : H → K) + β.1 = 0 → ∀ x ∈ rootSpace H α.1, ∀ y ∈ rootSpace H β.1, ⁅x, y⁆ ∈ M)
    (hγ : ∀ α β γ : H.root, A α → B β → (α.1 : H → K) + β.1 = γ.1 → (rootSpace H γ.1).toSubmodule ≤ M) {x y : L} (hx : x ∈ rootSpanSubmodule H A) (hy : y ∈ rootSpanSubmodule H B) : ⁅x, y⁆ ∈ M :=
  rootSpan_induction H (fun a => ⁅a, y⁆ ∈ M) (by simp) (fun _ _ h1 h2 => by rw [add_lie]; exact M.add_mem h1 h2) (fun _ _ h1 => by rw [smul_lie]; exact M.smul_mem _ h1)
    (fun α hα u hu => rootSpan_induction H (fun b => ⁅u, b⁆ ∈ M) (by simp) (fun _ _ h1 h2 => by rw [lie_add]; exact M.add_mem h1 h2) (fun _ _ h1 => by rw [lie_smul]; exact M.smul_mem _ h1)
      (fun β hβ v hv => by
        have hm : ⁅u, v⁆ ∈ rootSpace H ((α.1 : H → K) + β.1) := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L α.1 β.1 hu hv
        by_cases hsum0 : (α.1 : H → K) + β.1 = 0; · exact h0 α β hα hβ hsum0 u hu v hv
        · by_cases hbot : rootSpace H ((α.1 : H → K) + β.1) = ⊥; · rw [hbot] at hm; rw [show ⁅u, v⁆ = 0 by simpa using hm]; exact M.zero_mem
          · exact hγ α β ⟨⟨(α.1 : H → K) + β.1, hbot⟩, by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and, Weight.IsNonZero]; exact hsum0⟩ hα hβ rfl hm) hy) hx
private lemma bracket_rootSpace_neg_mem_cartan {P : H.root → Prop} {α : H.root} (hα : P α) {x y : L} (hx : x ∈ rootSpace H α.1) (hy : y ∈ rootSpace H (-α.1 : Weight K H L)) : ⁅x, y⁆ ∈ (rootCartanSubmodule H P).map (cartanIncl H) := by
  rw [lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hx hy]; set α' : H := (cartanEquivDual H).symm α.1; have hne : α.1 α' ≠ 0 := root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α)
  have hcor : (coroot α.1 : L) = (2 * (α.1 α')⁻¹) • (α' : L) := by simp only [coroot, α', ← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.cast_ofNat, SetLike.val_smul]
  rw [show (α' : L) = ((2 : K)⁻¹ * α.1 α') • (coroot α.1 : L) by rw [hcor, smul_smul]; field_simp [hne]; simp, smul_smul]; exact Submodule.smul_mem _ _ (coe_coroot_mem_rootCartan H hα)
private lemma cartan_mem_lie_rootSpan {P : H.root → Prop} {h : H} {y : L} (hy : y ∈ rootSpanSubmodule H P) : ⁅(h : L), y⁆ ∈ rootSpanSubmodule H P :=
  rootSpan_induction H (fun z => ⁅(h : L), z⁆ ∈ rootSpanSubmodule H P) (by simp) (fun _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb) (fun _ _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ _ ha) (fun α hα z hz => by rw [← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hz h]; exact Submodule.smul_mem _ _ (rootSpace_le_rootSpan H hα hz)) hy

/-- Genuine `LieSubalgebra K L` associated to any root-addition-closed subset of roots `P`. -/
def rootSubalg (P : H.root → Prop) (hadd : ∀ α β γ : H.root, P α → P β → (α.1 : H → K) + β.1 = γ.1 → P γ) : LieSubalgebra K L where
  __ := rootSubalgCarrier H P
  lie_mem' {x y} hx hy := by
    have hHR : ∀ a ∈ (rootCartanSubmodule H P).map (cartanIncl H), ∀ b ∈ rootSpanSubmodule H P, ⁅a, b⁆ ∈ rootSubalgCarrier H P := by rintro _ ⟨a, _, rfl⟩ b hb; exact Submodule.mem_sup_right (cartan_mem_lie_rootSpan H hb)
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy; rw [add_lie, lie_add, lie_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ (by obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hx₁; obtain ⟨b, _, rfl⟩ := Submodule.mem_map.mp hy₁; change ⁅(a : L), (b : L)⁆ ∈ _; rw [cartan_comm]; exact (rootSubalgCarrier H P).zero_mem) (hHR x₁ hx₁ y₂ hy₂))
      (Submodule.add_mem _ (by rw [← lie_skew]; exact Submodule.neg_mem _ (hHR y₁ hy₁ x₂ hx₂)) (rootSpan_bracket_mem H (fun α β hα _ h0 _ hu _ hv => Submodule.mem_sup_left (bracket_rootSpace_neg_mem_cartan H hα hu (by simpa [eq_negRoot_of_add_zero H h0, negRoot] using hv))) (fun α β γ hα hβ hγ => rootSpace_le_rootSubalg H (hadd α β γ hα hβ hγ)) hx₂ hy₂))

/-- Genuine `(rootSubalg H P)`-invariant `LieSubmodule` of `L` for any disjoint `P`-closed root subset `Q`. -/
def rootMod (P Q : H.root → Prop) (haddP : ∀ α β γ : H.root, P α → P β → (α.1 : H → K) + β.1 = γ.1 → P γ) (hnegP : ∀ α : H.root, P α → P (negRoot H α))
    (hdisj : ∀ α : H.root, ¬(P α ∧ Q α)) (haddPQ : ∀ α β γ : H.root, P α → Q β → (α.1 : H → K) + β.1 = γ.1 → Q γ) : LieSubmodule K (rootSubalg H P haddP) L where
  __ := rootSpanSubmodule H Q
  lie_mem {x y} hy := by
    change ⁅(x : L), y⁆ ∈ rootSpanSubmodule H Q; obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := Submodule.mem_sup.mp x.2; rw [← hx, add_lie]
    exact Submodule.add_mem _ (by obtain ⟨h, _, rfl⟩ := Submodule.mem_map.mp hx₁; exact cartan_mem_lie_rootSpan H hy)
      (rootSpan_bracket_mem H (fun α β hα hβ h0 _ _ _ _ => (hdisj β ⟨eq_negRoot_of_add_zero H h0 ▸ hnegP α hα, hβ⟩).elim) (fun α β γ hα hβ hγ => rootSpace_le_rootSpan H (haddPQ α β γ hα hβ hγ)) hx₂ hy)

/-- Elementwise commutativity of two orthogonal, cross-sum-free root-subset subalgebras. -/
theorem rootSubalg_comm {P₁ P₂ : H.root → Prop} {hadd₁ hadd₂} (hneg₁ : ∀ α : H.root, P₁ α → P₁ (negRoot H α)) (hdisj : ∀ α : H.root, ¬(P₁ α ∧ P₂ α))
    (hno : ∀ α β γ : H.root, P₁ α → P₂ β → (α.1 : H → K) + β.1 ≠ γ.1) (horth : ∀ α β : H.root, P₁ α → P₂ β → β.1 (coroot α.1) = 0 ∧ α.1 (coroot β.1) = 0) :
    ∀ x ∈ rootSubalg H P₁ hadd₁, ∀ y ∈ rootSubalg H P₂ hadd₂, ⁅x, y⁆ = 0 := by
  have hHR : ∀ (A B : H.root → Prop), (∀ α β, A α → B β → β.1 (coroot α.1) = 0) → ∀ a ∈ (rootCartanSubmodule H A).map (cartanIncl H), ∀ b ∈ rootSpanSubmodule H B, ⁅a, b⁆ = 0 := by
    rintro A B hAB _ ⟨h, hh, rfl⟩ b hb
    refine rootSpan_induction H (fun z => ⁅(h : L), z⁆ = 0) (by simp) (fun _ _ h1 h2 => by rw [lie_add, h1, h2, add_zero]) (fun _ _ h1 => by rw [lie_smul, h1, smul_zero]) (fun β hβ z hz => by
      rw [← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hz h]; suffices β.1 h = 0 by rw [this, zero_smul]
      exact Submodule.span_induction (fun _ ⟨α, hα, hcor⟩ => hcor ▸ hAB α β hα hβ) (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h1 => by simp [h1]) hh) hb
  intro x hx y hy; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  have h11 : ⁅x₁, y₁⁆ = 0 := by obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hx₁; obtain ⟨b, _, rfl⟩ := Submodule.mem_map.mp hy₁; exact cartan_comm H a b
  have h22 : ⁅x₂, y₂⁆ = 0 := (Submodule.mem_bot K).mp <| rootSpan_bracket_mem H (M := ⊥) (fun α β hα hβ h0 _ _ _ _ => (hdisj β ⟨eq_negRoot_of_add_zero H h0 ▸ hneg₁ α hα, hβ⟩).elim) (fun α β γ hα hβ hγ => (hno α β γ hα hβ hγ).elim) hx₂ hy₂
  rw [add_lie, lie_add, lie_add, h11, hHR P₁ P₂ (fun α β hα hβ => (horth α β hα hβ).1) x₁ hx₁ y₂ hy₂, show ⁅x₂, y₁⁆ = 0 by rw [← lie_skew, hHR P₂ P₁ (fun β α hβ hα => (horth α β hα hβ).2) y₁ hy₁ x₂ hx₂, neg_zero], h22]; simp

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
lemma comm_sup_toSubmodule {S₁ S₂ : LieSubalgebra K L} (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, ⁅x, y⁆ = 0) : (S₁ ⊔ S₂ : LieSubalgebra K L).toSubmodule = S₁.toSubmodule ⊔ S₂.toSubmodule := by
  let S : LieSubalgebra K L :=
    { __ := S₁.toSubmodule ⊔ S₂.toSubmodule,
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
        rw [add_lie, lie_add, lie_add, hcomm x₁ hx₁ y₂ hy₂, show ⁅x₂, y₁⁆ = 0 by rw [← lie_skew, hcomm y₁ hy₁ x₂ hx₂, neg_zero]]
        simpa using Submodule.add_mem _ (Submodule.mem_sup_left (S₁.lie_mem hx₁ hy₁)) (Submodule.mem_sup_right (S₂.lie_mem hx₂ hy₂)) }
  exact le_antisymm (sup_le (fun _ hx => Submodule.mem_sup_left hx) (fun _ hx => Submodule.mem_sup_right hx) : S₁ ⊔ S₂ ≤ S) (sup_le (fun _ hx => (le_sup_left : S₁ ≤ S₁ ⊔ S₂) hx) (fun _ hx => (le_sup_right : S₂ ≤ S₁ ⊔ S₂) hx))

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
/-- Genuine Lie algebra equivalence `S₁ × S₂ ≃ₗ⁅K⁆ (S₁ ⊔ S₂)` for disjoint commuting subalgebras. -/
def comm_prodLieEquiv {S₁ S₂ : LieSubalgebra K L} (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, ⁅x, y⁆ = 0) (hdisj : Disjoint S₁.toSubmodule S₂.toSubmodule) : (S₁ × S₂) ≃ₗ⁅K⁆ (S₁ ⊔ S₂ : LieSubalgebra K L) :=
  LieEquiv.ofBijective
    { toFun := fun p => ⟨p.1.1 + p.2.1, by rw [← LieSubalgebra.mem_toSubmodule, comm_sup_toSubmodule hcomm]; exact Submodule.add_mem _ (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩,
      map_add' := fun _ _ => Subtype.ext (by simp [add_add_add_comm]), map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]),
      map_lie' := fun {p q} => Subtype.ext <| by change ⁅p.1.1, q.1.1⁆ + ⁅p.2.1, q.2.1⁆ = ⁅p.1.1 + p.2.1, q.1.1 + q.2.1⁆; rw [add_lie, lie_add, lie_add, hcomm p.1.1 p.1.2 q.2.1 q.2.2, show ⁅p.2.1, q.1.1⁆ = 0 by rw [← lie_skew, hcomm q.1.1 q.1.2 p.2.1 p.2.2, neg_zero]]; simp }
    ⟨fun p q h => by
        have hd : p.1.1 - q.1.1 = q.2.1 - p.2.1 := sub_eq_sub_iff_add_eq_add.mpr ((congrArg Subtype.val h).trans (add_comm _ _))
        have h1 : p.1.1 - q.1.1 ∈ S₁.toSubmodule ⊓ S₂.toSubmodule := ⟨S₁.sub_mem p.1.2 q.1.2, hd ▸ S₂.sub_mem q.2.2 p.2.2⟩
        rw [hdisj.eq_bot, Submodule.mem_bot] at h1; exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp (hd.symm.trans h1)).symm),
     fun ⟨_, hz⟩ => by rw [← LieSubalgebra.mem_toSubmodule, comm_sup_toSubmodule hcomm] at hz; obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz; exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩

/-- Invariant `LieSubmodule` for the join `S₁ ⊔ S₂` of two commuting root subalgebras. -/
def rootModSup {P₁ P₂ : H.root → Prop} (Q : H.root → Prop) {hadd₁ hadd₂} (hneg₁ : ∀ α, P₁ α → P₁ (negRoot H α)) (hneg₂ : ∀ α, P₂ α → P₂ (negRoot H α)) (hcomm : ∀ x ∈ rootSubalg H P₁ hadd₁, ∀ y ∈ rootSubalg H P₂ hadd₂, ⁅x, y⁆ = 0) (hdisj₁ : ∀ α, ¬(P₁ α ∧ Q α)) (hadd₁Q : ∀ α β γ : H.root, P₁ α → Q β → (α.1 : H → K) + β.1 = γ.1 → Q γ) (hdisj₂ : ∀ α, ¬(P₂ α ∧ Q α)) (hadd₂Q : ∀ α β γ : H.root, P₂ α → Q β → (α.1 : H → K) + β.1 = γ.1 → Q γ) : LieSubmodule K (rootSubalg H P₁ hadd₁ ⊔ rootSubalg H P₂ hadd₂ : LieSubalgebra K L) L where
  __ := rootSpanSubmodule H Q
  lie_mem {x y} hy := by
    have hx := x.2; rw [← LieSubalgebra.mem_toSubmodule, comm_sup_toSubmodule hcomm] at hx; obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp hx; change ⁅(x : L), y⁆ ∈ rootSpanSubmodule H Q; rw [← hxsum, add_lie]
    exact Submodule.add_mem _ ((rootMod H P₁ Q hadd₁ hneg₁ hdisj₁ hadd₁Q).lie_mem (x := ⟨x₁, hx₁⟩) hy) ((rootMod H P₂ Q hadd₂ hneg₂ hdisj₂ hadd₂Q).lie_mem (x := ⟨x₂, hx₂⟩) hy)
/-- `ℤ₂`-grading lemma: `[rootSpan Q, rootSpan Q] ≤ rootSubalg P` when `Q + Q ⊆ P` and `H_P = ⊤`. -/
lemma rootMod_z2_grading {P Q : H.root → Prop} {haddP} (hQQ : ∀ α β γ : H.root, Q α → Q β → (α.1 : H → K) + β.1 = γ.1 → P γ) (hH : rootCartanSubmodule H P = ⊤) : ∀ x ∈ rootSpanSubmodule H Q, ∀ y ∈ rootSpanSubmodule H Q, ⁅x, y⁆ ∈ rootSubalg H P haddP := fun _ hx _ hy =>
  rootSpan_bracket_mem H (fun α β _ _ h0 u hu v hv => by have hm : ⁅u, v⁆ ∈ rootSpace H (0 : H → K) := (by rw [← h0]; exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L α.1 β.1 hu hv); rw [rootSpace_zero_eq] at hm; exact Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨⟨⁅u, v⁆, hm⟩, hH.symm ▸ trivial, rfl⟩)) (fun α β γ hα hβ hγ => rootSpace_le_rootSubalg H (hQQ α β γ hα hβ hγ)) hx hy
private def cartanRootFamily : Option H.root → Submodule K L | none => H.toSubmodule | some α => (rootSpace H α.1).toSubmodule
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma iSupIndep_cartanRootFamily : iSupIndep (cartanRootFamily H) := by
  let f : Option H.root → (H → K) := Option.elim' 0 (fun α => (α.1 : H → K))
  have hfinj : Function.Injective f := by rintro (_ | α) (_ | β) h; rfl; exact absurd h.symm (H.isNonZero_coe_root β); exact absurd h (H.isNonZero_coe_root α); exact congrArg some (Subtype.ext (Weight.ext (congrFun h)))
  rw [show cartanRootFamily H = (fun χ : H → K => (rootSpace H χ).toSubmodule) ∘ f from funext fun x => by cases x; simp [cartanRootFamily, f, rootSpace_zero_eq]; rfl]; exact (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H L)).comp hfinj
omit [CharZero K] [IsKilling K L] in
private lemma iSup_cartanRootFamily_eq_top : ⨆ x, cartanRootFamily H x = ⊤ := by
  rw [eq_top_iff, ← LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' K H L)]; exact iSup_le fun χ => if hχ : χ.IsNonZero then le_iSup_of_le (some ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩) le_rfl else le_iSup_of_le none (by simp [cartanRootFamily, not_not.mp hχ, rootSpace_zero_eq])
lemma finrank_rootSpanSubmodule (Q : H.root → Prop) : Module.finrank K (rootSpanSubmodule H Q) = Nat.card {α : H.root // Q α} := by
  classical
  have hind : iSupIndep (fun α : {α : H.root // Q α} => (rootSpace H α.1.1).toSubmodule) := ((iSupIndep_cartanRootFamily H).comp (Option.some_injective H.root)).comp Subtype.val_injective
  let g : {α : H.root // Q α} → Submodule K (rootSpanSubmodule H Q) := fun α => ((rootSpace H α.1.1).toSubmodule).comap (rootSpanSubmodule H Q).subtype
  have hg_map : ∀ α, (g α).map (rootSpanSubmodule H Q).subtype = (rootSpace H α.1.1).toSubmodule := fun α => Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact rootSpace_le_rootSpan H α.2)
  have hind_g : iSupIndep g := iSupIndep_def.mpr fun i => disjoint_iff.mpr <| (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx2⟩ => by
    have hmap : (⨆ (j) (_ : j ≠ i), g j).map (rootSpanSubmodule H Q).subtype = ⨆ (j) (_ : j ≠ i), (rootSpace H j.1.1).toSubmodule := by simp_rw [Submodule.map_iSup, hg_map]
    have hx' : (x : L) ∈ (rootSpace H i.1.1).toSubmodule ⊓ ⨆ (j) (_ : j ≠ i), (rootSpace H j.1.1).toSubmodule := ⟨hx1, hmap ▸ Submodule.mem_map_of_mem hx2⟩; rw [(iSupIndep_def.mp hind i).eq_bot, Submodule.mem_bot] at hx'; exact Subtype.ext hx'
  have htop_g : ⨆ α, g α = ⊤ := eq_top_iff.mpr fun x _ => by
    have hmap : (⨆ α, g α).map (rootSpanSubmodule H Q).subtype = rootSpanSubmodule H Q := by simp_rw [Submodule.map_iSup, hg_map, rootSpanSubmodule, iSup_subtype]
    have hx : (x : L) ∈ (⨆ α, g α).map (rootSpanSubmodule H Q).subtype := by rw [hmap]; exact x.2
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx; exact (Subtype.ext hyx) ▸ hy
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind_g htop_g)).finrank_eq, Module.finrank_directSum, Nat.card_eq_fintype_card]
  have h1 : ∀ α : {α : H.root // Q α}, Module.finrank K (g α) = 1 := fun α => by rw [(Submodule.equivMapOfInjective (rootSpanSubmodule H Q).subtype Subtype.val_injective (g α)).finrank_eq, hg_map]; exact finrank_rootSpace_eq_one α.1.1 (H.isNonZero_coe_root α.1)
  simp [h1]
lemma finrank_rootSubalg (P : H.root → Prop) {hadd} : Module.finrank K (rootSubalg H P hadd) = Module.finrank K (rootCartanSubmodule H P) + Nat.card {α : H.root // P α} := by
  change Module.finrank K (rootSubalgCarrier H P) = _; rw [rootSubalgCarrier, ← finrank_rootSpanSubmodule H P]
  have hdisj : Disjoint ((rootCartanSubmodule H P).map (cartanIncl H)) (rootSpanSubmodule H P) := (iSupIndep_def.mp (iSupIndep_cartanRootFamily H) none).mono (fun _ ⟨h, _, heq⟩ => heq ▸ h.2) (iSup₂_le fun α _ => le_iSup₂_of_le (some α) (Option.some_ne_none α) le_rfl)
  have h := Submodule.finrank_sup_add_finrank_inf_eq ((rootCartanSubmodule H P).map (cartanIncl H)) (rootSpanSubmodule H P); rw [hdisj.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective (cartanIncl H) Subtype.val_injective (rootCartanSubmodule H P)).finrank_eq] at h; exact h
omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
lemma isInternal_of_fiber_partition {α ι : Type*} [Finite α] [DecidableEq ι] {g : α → Submodule K L} (hg : iSupIndep g) (htop : ⨆ x, g x = ⊤) (π : α → ι) : DirectSum.IsInternal (fun i : ι => ⨆ (x : α) (_ : π x = i), g x) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.mpr fun i => (hg.disjoint_biSup_biSup' (s := {x | π x = i}) (t := {x | π x ≠ i}) (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1) (Set.toFinite _)).mono_right (iSup₂_le fun _ hji => iSup₂_le fun x hxj => le_iSup₂_of_le x (show π x ≠ i from hxj.symm ▸ hji) le_rfl)) (eq_top_iff.mpr <| htop ▸ iSup_le fun x => le_iSup_of_le (π x) (le_iSup₂_of_le x rfl le_rfl))

omit [CharZero K] [IsKilling K L] in
lemma isInternal_cartan_split_partition {n : ℕ} {H₁ H₂ : Submodule K H} (hc : IsCompl H₁ H₂)
    (P : Fin (n + 2) → H.root → Prop) (hexh : ∀ α, ∃ i, P i α) (hdisj : ∀ α i j, P i α → P j α → i = j)
    (F : Fin (n + 2) → Submodule K L) (h0 : F 0 = H₁.map (cartanIncl H) ⊔ rootSpanSubmodule H (P 0))
    (h1 : F 1 = H₂.map (cartanIncl H) ⊔ rootSpanSubmodule H (P 1)) (hrest : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ 1 → F i = rootSpanSubmodule H (P i)) : DirectSum.IsInternal F := by
  let g : Bool ⊕ H.root → Submodule K L := Sum.elim (fun b => (if b then H₂ else H₁).map (cartanIncl H)) (fun α => (rootSpace H α.1).toSubmodule)
  have hmap_disj : Disjoint (H₁.map (cartanIncl H)) (H₂.map (cartanIncl H)) := by rw [disjoint_iff, ← Submodule.map_inf _ Subtype.val_injective, hc.disjoint.eq_bot, Submodule.map_bot]
  have hmap_sup : H₁.map (cartanIncl H) ⊔ H₂.map (cartanIncl H) = H.toSubmodule := by rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top]; ext x; simp [cartanIncl]
  have hg_ind : iSupIndep g := by
    have hind := iSupIndep_cartanRootFamily H; have hdR := iSupIndep_def.mp hind none
    have hleH : ∀ A : Submodule K H, A.map (cartanIncl H) ≤ H.toSubmodule := fun _ _ ⟨h, _, heq⟩ => heq ▸ h.2
    have hhalf : ∀ (A B : Submodule K H), Disjoint (A.map (cartanIncl H)) (B.map (cartanIncl H)) →
        Disjoint (A.map (cartanIncl H)) (B.map (cartanIncl H) ⊔ ⨆ (x : Option H.root) (_ : x ≠ none), cartanRootFamily H x) := fun A B hAB =>
      Submodule.disjoint_def.mpr fun x hxA hxBR => by
        obtain ⟨b, hb, r, hr, rfl⟩ := Submodule.mem_sup.mp hxBR
        have hr0 : r = 0 := Submodule.disjoint_def.mp hdR r (by rw [show r = b + r - b by abel]; exact H.toSubmodule.sub_mem (hleH A hxA) (hleH B hb)) hr
        rw [hr0, add_zero] at hxA ⊢; exact Submodule.disjoint_def.mp hAB b hxA hb
    have hsome : ∀ β : H.root, (rootSpace H β.1).toSubmodule ≤ ⨆ (x : Option H.root) (_ : x ≠ none), cartanRootFamily H x := fun β => le_iSup₂_of_le (some β) (Option.some_ne_none β) le_rfl
    rw [iSupIndep_def]; rintro (b | α)
    · cases b
      · exact (hhalf H₁ H₂ hmap_disj).mono_right (iSup₂_le fun y hne => match y, hne with | Sum.inl false, h => absurd rfl h | Sum.inl true, _ => le_sup_left | Sum.inr β, _ => (hsome β).trans le_sup_right)
      · exact (hhalf H₂ H₁ hmap_disj.symm).mono_right (iSup₂_le fun y hne => match y, hne with | Sum.inl true, h => absurd rfl h | Sum.inl false, _ => le_sup_left | Sum.inr β, _ => (hsome β).trans le_sup_right)
    · exact (iSupIndep_def.mp hind (some α)).mono_right (iSup₂_le fun y hne => match y, hne with | Sum.inl _, _ => (hleH _).trans (le_iSup₂_of_le none (Option.some_ne_none α).symm le_rfl) | Sum.inr β, hne => le_iSup₂_of_le (some β) (fun h => hne (congrArg Sum.inr (Option.some.inj h))) le_rfl)
  have hg_top : ⨆ x, g x = ⊤ := eq_top_iff.mpr <| (iSup_cartanRootFamily_eq_top H) ▸ iSup_le fun x => match x with | none => by change H.toSubmodule ≤ _; rw [← hmap_sup]; exact sup_le (le_iSup_of_le (Sum.inl false) le_rfl) (le_iSup_of_le (Sum.inl true) le_rfl) | some α => le_iSup_of_le (Sum.inr α) le_rfl
  let cls : H.root → Fin (n + 2) := fun α => (hexh α).choose; have hcls : ∀ α i, cls α = i ↔ P i α := fun α i => ⟨fun h => h ▸ (hexh α).choose_spec, fun h => hdisj α _ _ (hexh α).choose_spec h⟩
  let π : Bool ⊕ H.root → Fin (n + 2) := Sum.elim (fun b => if b then 1 else 0) cls
  have hEq : (fun i : Fin (n + 2) => ⨆ (x : Bool ⊕ H.root) (_ : π x = i), g x) = F := funext fun i => by
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; exact le_antisymm (iSup₂_le fun x h => match x, h with | Sum.inl false, _ => le_sup_left | Sum.inl true, h => absurd h (by simp [π]) | Sum.inr α, h => (rootSpace_le_rootSpan H ((hcls α 0).mp h)).trans le_sup_right) (sup_le (le_iSup₂_of_le (Sum.inl false) rfl le_rfl) (iSup₂_le fun α hα => le_iSup₂_of_le (Sum.inr α) ((hcls α 0).mpr hα) le_rfl))
    · by_cases hi1 : i = 1
      · subst hi1; rw [h1]; exact le_antisymm (iSup₂_le fun x h => match x, h with | Sum.inl false, h => absurd h (by simp [π]) | Sum.inl true, _ => le_sup_left | Sum.inr α, h => (rootSpace_le_rootSpan H ((hcls α 1).mp h)).trans le_sup_right) (sup_le (le_iSup₂_of_le (Sum.inl true) rfl le_rfl) (iSup₂_le fun α hα => le_iSup₂_of_le (Sum.inr α) ((hcls α 1).mpr hα) le_rfl))
      · rw [hrest i hi0 hi1]; exact le_antisymm (iSup₂_le fun x h => match x, h with | Sum.inl false, h => absurd h.symm hi0 | Sum.inl true, h => absurd h.symm hi1 | Sum.inr α, h => rootSpace_le_rootSpan H ((hcls α i).mp h)) (iSup₂_le fun α hα => le_iSup₂_of_le (Sum.inr α) ((hcls α i).mpr hα) le_rfl)
  exact hEq ▸ isInternal_of_fiber_partition hg_ind hg_top π

/-- Any closed, negation-symmetric root-subset subalgebra whose coroots are nondegenerate on `H_P` has `IsKilling K S`. -/
theorem rootSubalg_isKilling (P : H.root → Prop) {hadd} (hneg : ∀ α : H.root, P α → P (negRoot H α))
    (hnondeg : ∀ h ∈ rootCartanSubmodule H P, (∀ α : H.root, P α → α.1 h = 0) → h = 0) : IsKilling K (rootSubalg H P hadd) := by
  classical
  let S := rootSubalg H P hadd
  have hdist : ∀ α β : H.root, P α → P β → (∀ h ∈ rootCartanSubmodule H P, α.1 h = β.1 h) → α = β := fun α β hα hβ heq =>
    ((rootSystem H).pairing_two_two_iff (i := α) (j := β)).mp ⟨by change α.1 (coroot β.1) = 2; rw [heq _ (Submodule.subset_span (Set.mem_image_of_mem _ hβ))]; exact root_apply_coroot (H.isNonZero_coe_root β), by change β.1 (coroot α.1) = 2; rw [← heq _ (Submodule.subset_span (Set.mem_image_of_mem _ hα))]; exact root_apply_coroot (H.isNonZero_coe_root α)⟩
  have : HasTrivialRadical K S := (hasTrivialRadical_iff_no_abelian_ideals K S).mpr fun I hI => by
    have hrz : ∀ (α : H.root), P α → ∀ x : S, x ∈ I → (x : L) ∈ rootSpace H α.1 → x = 0 := fun α hα x hxI hxα => by
      by_contra hx0; have hx0L : (x : L) ≠ 0 := fun h => hx0 (Subtype.ext h)
      obtain ⟨y, hyneg, hkf⟩ : ∃ y ∈ rootSpace H (-α.1), killingForm K L (x : L) y ≠ 0 := by contrapose! hx0L; have := mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H hxα hx0L; rwa [ker_killingForm_eq_bot, Submodule.mem_bot] at this
      let yS : S := ⟨y, rootSpace_le_rootSubalg H (hneg α hα) hyneg⟩; have hxyI : ⁅x, yS⁆ ∈ I := lie_mem_left K S I x yS hxI
      have hcomm : ⁅((⁅x, yS⁆ : S) : L), (x : L)⁆ = 0 := congrArg (fun z : I => (z.1 : L)) (trivial_lie_zero _ _ (⟨⁅x, yS⁆, hxyI⟩ : I) ⟨x, hxI⟩)
      rw [show ((⁅x, yS⁆ : S) : L) = killingForm K L (x : L) y • ((cartanEquivDual H).symm α.1 : L) from lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hxα hyneg, smul_lie, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hxα, smul_smul, smul_eq_zero] at hcomm
      exact hcomm.elim (mul_ne_zero hkf (root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α))) hx0L
    have hdecomp : ∀ (s : Finset H.root), (∀ α ∈ s, P α) → ∀ (h : H), h ∈ rootCartanSubmodule H P → ∀ (f : H.root → L), (∀ α ∈ s, f α ∈ rootSpace H α.1) → ∀ (x : S), x ∈ I → (x : L) = (h : L) + ∑ α ∈ s, f α → (∀ α ∈ s, f α = 0) ∧ h = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro _ h hh _ _ x hxI hx; simp only [Finset.sum_empty, add_zero] at hx; refine ⟨fun _ hm => (Finset.notMem_empty _ hm).elim, hnondeg h hh fun α hα => ?_⟩
        obtain ⟨e, heα, he0⟩ := α.1.exists_ne_zero; let eS : S := ⟨e, rootSpace_le_rootSubalg H hα heα⟩
        have hhe_val : ((⁅x, eS⁆ : S) : L) = α.1 h • e := by change ⁅(x : L), e⁆ = _; rw [hx, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace heα h]
        exact (smul_eq_zero.mp (hhe_val.symm.trans (congrArg Subtype.val (hrz α hα ⁅x, eS⁆ (lie_mem_left K S I x eS hxI) (by rw [hhe_val]; exact Submodule.smul_mem _ _ heα))))).resolve_right he0
      | @insert γ s' hγnot ih =>
        intro hs h hh f hf x hxI hx; have hγP : P γ := hs γ (Finset.mem_insert_self γ s')
        have hkill : ∀ (t : Finset H.root), t ⊆ s' → ∃ (c : K) (g : H.root → K) (z : S), c ≠ 0 ∧ z ∈ I ∧ (z : L) = c • f γ + ∑ β ∈ s' \ t, g β • f β := by
          intro t ht; induction t using Finset.induction_on with
          | empty =>
            refine ⟨2, fun β => β.1 (coroot γ.1), ⁅(⟨coroot γ.1, Submodule.mem_sup_left (coe_coroot_mem_rootCartan H hγP)⟩ : S), x⁆, two_ne_zero, I.lie_mem hxI, ?_⟩; change ⁅(coroot γ.1 : L), (x : L)⁆ = _
            rw [hx, Finset.sdiff_empty, Finset.sum_insert hγnot, lie_add, lie_add, cartan_comm H, zero_add, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf γ (Finset.mem_insert_self _ _)), root_apply_coroot (H.isNonZero_coe_root γ), ← ad_apply (R := K), map_sum]
            congr 1; exact Finset.sum_congr rfl fun β hβ => by rw [ad_apply, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf β (Finset.mem_insert_of_mem hβ))]
          | @insert δ t' hδt' ih' =>
            obtain ⟨c, g, z, hc0, hzI, hz⟩ := ih' (Finset.Subset.trans (Finset.subset_insert δ t') ht); have hδs' : δ ∈ s' := ht (Finset.mem_insert_self δ t')
            obtain ⟨u, huP, hu_ne⟩ : ∃ u ∈ rootCartanSubmodule H P, γ.1 u ≠ δ.1 u := by by_contra hall; push Not at hall; exact (fun h : δ = γ => hγnot (h ▸ hδs')) (hdist δ γ (hs δ (Finset.mem_insert_of_mem hδs')) hγP fun u hu => (hall u hu).symm)
            refine ⟨(γ.1 u - δ.1 u) * c, fun β => (β.1 u - δ.1 u) * g β, ⁅(⟨u, Submodule.mem_sup_left (Submodule.mem_map_of_mem huP)⟩ : S), z⁆ - δ.1 u • z, mul_ne_zero (sub_ne_zero.mpr hu_ne) hc0, I.sub_mem (I.lie_mem hzI) (I.smul_mem _ hzI), ?_⟩; change ⁅(u : L), (z : L)⁆ - δ.1 u • (z : L) = _
            rw [hz, lie_add, lie_smul, smul_add, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf γ (Finset.mem_insert_self _ _)) u, ← ad_apply (R := K), map_sum, Finset.smul_sum, add_sub_add_comm, show c • γ.1 u • f γ - δ.1 u • c • f γ = ((γ.1 u - δ.1 u) * c) • f γ by rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring]
            congr 1; rw [← Finset.sum_sub_distrib, Finset.sdiff_insert, ← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hδs', hδt'⟩), show ad K L (u : L) (g δ • f δ) - δ.1 u • (g δ • f δ) = 0 by rw [ad_apply, lie_smul, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf δ (Finset.mem_insert_of_mem hδs')) u, smul_comm, sub_self], zero_add]
            exact Finset.sum_congr rfl fun β hβ => by have hβs' : β ∈ s' := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hβ).2).1; rw [ad_apply, lie_smul, ← H.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf β (Finset.mem_insert_of_mem hβs')) u, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
        obtain ⟨c, _, z, hc0, hzI, hz⟩ := hkill s' (Finset.Subset.refl s'); simp only [Finset.sdiff_self, Finset.sum_empty, add_zero] at hz
        have hfγ0 : f γ = 0 := (smul_eq_zero.mp (hz.symm.trans (congrArg Subtype.val (hrz γ hγP z hzI (by rw [hz]; exact Submodule.smul_mem _ _ (hf γ (Finset.mem_insert_self _ _))))))).resolve_left hc0
        rw [Finset.sum_insert hγnot, hfγ0, zero_add] at hx; obtain ⟨hrest, hh0⟩ := ih (fun α hα => hs α (Finset.mem_insert_of_mem hα)) h hh f (fun α hα => hf α (Finset.mem_insert_of_mem hα)) x hxI hx
        exact ⟨fun α hα => (Finset.mem_insert.mp hα).elim (fun h => h ▸ hfγ0) (hrest α), hh0⟩
    ext x; simp only [LieSubmodule.mem_bot]; refine ⟨fun hxI => ?_, fun h => h ▸ I.zero_mem⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp x.2; obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hx₁
    obtain ⟨d, hd⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x₂).mp (show x₂ ∈ ⨆ α : {α : H.root // P α}, (rootSpace H α.1.1).toSubmodule by rw [iSup_subtype]; exact hx₂)
    let s : Finset H.root := d.support.image Subtype.val; let f : H.root → L := fun α => if hα : P α then (d ⟨α, hα⟩ : L) else 0
    have hsum : x₂ = ∑ α ∈ s, f α := by rw [← hd, DFinsupp.sum, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]; exact Finset.sum_congr rfl fun α _ => by simp [f, α.2]
    obtain ⟨hf0, hh0⟩ := hdecomp s (fun _ hα => by obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hα; exact β.2) h hh f (fun _ hα => by obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hα; simp [f, β.2]) x hxI (by rw [← hxsum, hsum]; rfl)
    exact Subtype.ext (by rw [← hxsum, hh0, hsum, Finset.sum_eq_zero hf0]; simp [cartanIncl])
  exact LieAlgebra.HasTrivialRadical.instIsKilling K S
end RootSubsetEngine

/-! ### 2. Generic `E₈` Branching Engine (Over Any Split Killing `E₈` Lie Algebra) -/
section E8Generic
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L] (e : (e8RootPairing ℂ).Equiv (rootSystem H))

def coweightEquiv8 : H ≃ₗ[ℂ] (Fin 8 → ℂ) := (RootPairing.Equiv.coweightEquiv _ _ e).trans Submodule.topEquiv
def rootVec8 (α : H.root) : Fin 8 → ℤ := (e.indexEquiv.symm α).1
abbrev lift8 (P : (Fin 8 → ℤ) → Prop) : H.root → Prop := fun α => P (rootVec8 H e α)
private lemma rootVec8_isE8 (α : H.root) : isE8Vec (rootVec8 H e α) := (e.indexEquiv.symm α).2.1
private lemma coweightEquiv8_coroot (α : H.root) : coweightEquiv8 H e (coroot α.1) = halfVec ℂ (rootVec8 H e α) := congrArg Subtype.val (e.toHom.coroot_coweightMap_apply (e8RootPairing ℂ) (rootSystem H) α)
private lemma root8_apply_eq_dot (α : H.root) (h : H) : α.1 h = ∑ i : Fin 8, halfVec ℂ (rootVec8 H e α) i * coweightEquiv8 H e h i := by
  have hr : e.weightMap ((e8RootPairing ℂ).root (e.indexEquiv.symm α)) = (rootSystem H).root α := by simpa using e.toHom.root_weightMap_apply (e8RootPairing ℂ) (rootSystem H) (e.indexEquiv.symm α)
  have ht := LinearMap.congr_fun (e.toHom.weight_coweight_transpose_apply (e8RootPairing ℂ) (rootSystem H) h) ((e8RootPairing ℂ).root (e.indexEquiv.symm α))
  change ((rootSystem H).root α) h = _; rw [← hr]; exact ht
private lemma rootVec8_add {α β γ : H.root} (h : (α.1 : H → ℂ) + β.1 = γ.1) : rootVec8 H e α + rootVec8 H e β = rootVec8 H e γ := by
  apply halfVec_injective ℂ; funext i; have hpt := congrFun h ((coweightEquiv8 H e).symm (Pi.single i 1))
  simp only [Pi.add_apply] at hpt; rw [root8_apply_eq_dot H e, root8_apply_eq_dot H e, root8_apply_eq_dot H e] at hpt
  simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpt; simpa [halfVec, add_div] using hpt
private lemma rootVec8_neg (α : H.root) : rootVec8 H e (negRoot H α) = -rootVec8 H e α := by
  apply halfVec_injective ℂ; funext i; have h1 := root8_apply_eq_dot H e (negRoot H α) ((coweightEquiv8 H e).symm (Pi.single i 1)); have h2 := root8_apply_eq_dot H e α ((coweightEquiv8 H e).symm (Pi.single i 1))
  change -(α.1 _) = _ at h1; rw [h2] at h1; simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1; simpa [halfVec, neg_div] using h1.symm
private lemma lift8_add {P : (Fin 8 → ℤ) → Prop} (h : ∀ u v, P u → P v → P (u + v)) : ∀ α β γ : H.root, lift8 H e P α → lift8 H e P β → (α.1 : H → ℂ) + β.1 = γ.1 → lift8 H e P γ := fun _ _ _ hα hβ hγ => by unfold lift8; rw [← rootVec8_add H e hγ]; exact h _ _ hα hβ
private lemma lift8_neg {P : (Fin 8 → ℤ) → Prop} (h : ∀ u, P u → P (-u)) : ∀ α : H.root, lift8 H e P α → lift8 H e P (negRoot H α) := fun α hα => by unfold lift8; rw [rootVec8_neg H e α]; exact h _ hα
private lemma natCard_lift8 (P : (Fin 8 → ℤ) → Prop) [DecidablePred P] : Nat.card {α : H.root // lift8 H e P α} = Fintype.card {v : E8SubIdx 8 // P v.1} := by
  have eqv : {α : H.root // lift8 H e P α} ≃ {v : E8SubIdx 8 // P v.1} := Equiv.subtypeEquiv e.indexEquiv.symm fun _ => Iff.rfl; rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
private lemma finrank_mod8 (P : (Fin 8 → ℤ) → Prop) [DecidablePred P] : Module.finrank ℂ (rootSpanSubmodule H (lift8 H e P)) = Fintype.card {v : E8SubIdx 8 // P v.1} := (finrank_rootSpanSubmodule H _).trans (natCard_lift8 H e P)
private lemma root8_orth_and_no_sum {α β : H.root} (hdot : dotZ (rootVec8 H e α) (rootVec8 H e β) = 0) : β.1 (coroot α.1) = 0 ∧ α.1 (coroot β.1) = 0 ∧ ∀ γ : H.root, (α.1 : H → ℂ) + β.1 ≠ γ.1 := by
  have hc : dotZ (rootVec8 H e β) (rootVec8 H e α) = 0 := by simpa [dotZ, mul_comm] using hdot
  refine ⟨by rw [root8_apply_eq_dot H e, coweightEquiv8_coroot, dot_halfVec_eq_int ℂ (rootVec8_isE8 H e β) (rootVec8_isE8 H e α), hc]; simp, by rw [root8_apply_eq_dot H e, coweightEquiv8_coroot, dot_halfVec_eq_int ℂ (rootVec8_isE8 H e α) (rootVec8_isE8 H e β), hdot]; simp, fun γ hγ => ?_⟩
  have h16 : dotZ (rootVec8 H e γ) (rootVec8 H e γ) = 16 := by rw [← rootVec8_add H e hγ, show dotZ (rootVec8 H e α + rootVec8 H e β) (rootVec8 H e α + rootVec8 H e β) = dotZ (rootVec8 H e α) (rootVec8 H e α) + 2 * dotZ (rootVec8 H e α) (rootVec8 H e β) + dotZ (rootVec8 H e β) (rootVec8 H e β) by simp only [dotZ, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, (rootVec8_isE8 H e α).1, (rootVec8_isE8 H e β).1, hdot]; norm_num
  have h8 := (rootVec8_isE8 H e γ).1; omega
private lemma coweight_map_cartan8 (P : (Fin 8 → ℤ) → Prop) : (rootCartanSubmodule H (lift8 H e P)).map (coweightEquiv8 H e).toLinearMap = Submodule.span ℂ ((fun v : E8SubIdx 8 => halfVec ℂ v.1) '' {v | P v.1}) := by
  rw [rootCartanSubmodule, Submodule.map_span]; congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨α, hα, rfl⟩, h⟩ => ⟨e.indexEquiv.symm α, hα, h ▸ (coweightEquiv8_coroot H e α).symm⟩, fun ⟨v, hv, hy⟩ => ⟨coroot (e.indexEquiv v).1, ⟨e.indexEquiv v, by change P (e.indexEquiv.symm (e.indexEquiv v)).1; rwa [Equiv.symm_apply_apply], rfl⟩, by change coweightEquiv8 H e (coroot (e.indexEquiv v).1) = y; rw [coweightEquiv8_coroot, rootVec8, Equiv.symm_apply_apply]; exact hy⟩⟩
private lemma isKilling8 {P : (Fin 8 → ℤ) → Prop} {W : Submodule ℂ (Fin 8 → ℂ)} {hadd} (hneg : ∀ u, P u → P (-u)) (hW : (rootCartanSubmodule H (lift8 H e P)).map (coweightEquiv8 H e).toLinearMap = W) (hnd : ∀ x ∈ W, (∀ y ∈ W, ∑ i : Fin 8, y i * x i = 0) → x = 0) : IsKilling ℂ (rootSubalg H (lift8 H e P) hadd) :=
  rootSubalg_isKilling H (lift8 H e P) (lift8_neg H e hneg) fun h hh hall => by
    apply (coweightEquiv8 H e).injective; rw [map_zero]; refine hnd _ (hW ▸ Submodule.mem_map_of_mem hh) fun y hy => ?_; rw [← hW, coweight_map_cartan8] at hy
    refine Submodule.span_induction (fun _ ⟨v, hv, hz⟩ => ?_) (by simp) (fun _ _ _ _ ha hb => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]) (fun _ _ _ ha => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]) hy
    have hα := hall (e.indexEquiv v) (by change P (e.indexEquiv.symm (e.indexEquiv v)).1; rwa [Equiv.symm_apply_apply]); rw [root8_apply_eq_dot H e, rootVec8, Equiv.symm_apply_apply] at hα; rw [← hz]; exact hα
private lemma finrank_cartan8 {P : (Fin 8 → ℤ) → Prop} {W : Submodule ℂ (Fin 8 → ℂ)} (hW : (rootCartanSubmodule H (lift8 H e P)).map (coweightEquiv8 H e).toLinearMap = W) : Module.finrank ℂ (rootCartanSubmodule H (lift8 H e P)) = Module.finrank ℂ W := by rw [← hW]; exact (Submodule.equivMapOfInjective (coweightEquiv8 H e).toLinearMap (coweightEquiv8 H e).injective _).finrank_eq
private lemma cartan_isCompl8 {P₁ P₂ : (Fin 8 → ℤ) → Prop} {W₁ W₂ : Submodule ℂ (Fin 8 → ℂ)} (h1 : (rootCartanSubmodule H (lift8 H e P₁)).map (coweightEquiv8 H e).toLinearMap = W₁) (h2 : (rootCartanSubmodule H (lift8 H e P₂)).map (coweightEquiv8 H e).toLinearMap = W₂) (hc : IsCompl W₁ W₂) : IsCompl (rootCartanSubmodule H (lift8 H e P₁)) (rootCartanSubmodule H (lift8 H e P₂)) := by
  rw [show rootCartanSubmodule H (lift8 H e P₁) = W₁.comap (coweightEquiv8 H e).toLinearMap by rw [← h1]; exact (Submodule.comap_map_eq_of_injective (coweightEquiv8 H e).injective _).symm, show rootCartanSubmodule H (lift8 H e P₂) = W₂.comap (coweightEquiv8 H e).toLinearMap by rw [← h2]; exact (Submodule.comap_map_eq_of_injective (coweightEquiv8 H e).injective _).symm]
  exact ⟨disjoint_iff.mpr (by rw [← Submodule.comap_inf, hc.disjoint.eq_bot, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (coweightEquiv8 H e).injective]), codisjoint_iff.mpr (eq_top_iff.mpr fun h _ => by obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ trivial : coweightEquiv8 H e h ∈ W₁ ⊔ W₂); rw [show h = (coweightEquiv8 H e).symm a + (coweightEquiv8 H e).symm b from (coweightEquiv8 H e).injective (by simp [hab])]; exact Submodule.add_mem _ (Submodule.mem_sup_left (by simpa using ha)) (Submodule.mem_sup_right (by simpa using hb)))⟩
private lemma pairRoot_mem_span {P : (Fin 8 → ℤ) → Prop} {a b : Fin 8} (hab : a ≠ b) (h1 : P (pairRootVec a b 1)) (h2 : P (pairRootVec a b (-1))) : (Pi.single a (1 : ℂ) : Fin 8 → ℂ) ∈ Submodule.span ℂ ((fun v : E8SubIdx 8 => halfVec ℂ v.1) '' {v | P v.1}) := by
  let u₁ : E8SubIdx 8 := ⟨pairRootVec a b 1, pairRootVec_isE8Vec hab (Or.inl rfl), trivial⟩; let u₂ : E8SubIdx 8 := ⟨pairRootVec a b (-1), pairRootVec_isE8Vec hab (Or.inr rfl), trivial⟩
  rw [show (Pi.single a (1 : ℂ) : Fin 8 → ℂ) = (2 : ℂ)⁻¹ • (halfVec ℂ u₁.1 + halfVec ℂ u₂.1) from funext fun i => by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, halfVec, u₁, u₂, pairRootVec, Pi.single_apply]; split_ifs <;> norm_num]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ h1)) (Submodule.subset_span (Set.mem_image_of_mem _ h2)))
private def coordZeroSub (S : Finset (Fin 8)) : Submodule ℂ (Fin 8 → ℂ) := { carrier := {x | ∀ i ∈ S, x i = 0}, zero_mem' := fun _ _ => rfl, add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi], smul_mem' := fun _ _ hx i hi => by simp [hx i hi] }
private lemma coordZeroSub_nondeg (S : Finset (Fin 8)) : ∀ x ∈ coordZeroSub S, (∀ y ∈ coordZeroSub S, ∑ i : Fin 8, y i * x i = 0) → x = 0 := fun x hx hall => funext fun i => if hi : i ∈ S then hx i hi else by simpa [Pi.single_apply] using hall (Pi.single i 1) fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]

/-! #### 2A. `so(16) ⊂ e₈` (`248 = 120 ⊕ 128`) & Exact `ℤ₂`-Grading -/
abbrev isD8RootVec (v : Fin 8 → ℤ) : Prop := v 0 % 2 = 0
abbrev isSpin128Vec (v : Fin 8 → ℤ) : Prop := v 0 % 2 ≠ 0
private lemma isD8_coweightMap : (rootCartanSubmodule H (lift8 H e isD8RootVec)).map (coweightEquiv8 H e).toLinearMap = ⊤ := by
  rw [coweight_map_cartan8, eq_top_iff]; intro x _; rw [show x = ∑ i : Fin 8, x i • Pi.single i (1 : ℂ) from funext fun j => by simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pairRoot_mem_span (b := if i = 0 then 1 else 0) (by fin_cases i <;> decide) (by unfold isD8RootVec pairRootVec; split_ifs <;> omega) (by unfold isD8RootVec pairRootVec; split_ifs <;> omega))
private lemma isD8_cartan_top : rootCartanSubmodule H (lift8 H e isD8RootVec) = ⊤ := eq_top_iff.mpr fun h _ => by
  have hm : coweightEquiv8 H e h ∈ (rootCartanSubmodule H (lift8 H e isD8RootVec)).map (coweightEquiv8 H e).toLinearMap := by rw [isD8_coweightMap H e]; trivial
  obtain ⟨h', hh', heq⟩ := Submodule.mem_map.mp hm; exact ((coweightEquiv8 H e).injective heq) ▸ hh'
def subD8 : LieSubalgebra ℂ L := rootSubalg H (lift8 H e isD8RootVec) (lift8_add H e fun _ _ ha hb => by simp only [isD8RootVec, Pi.add_apply] at ha hb ⊢; omega)
def modSpin128 : LieSubmodule ℂ (subD8 H e) L :=
  rootMod H (lift8 H e isD8RootVec) (lift8 H e isSpin128Vec) _ (lift8_neg H e fun _ h => by simp only [isD8RootVec, Pi.neg_apply] at h ⊢; omega) (fun _ ⟨h1, h2⟩ => h2 h1)
    (fun α β γ hα hβ hγ => by have h := congrFun (rootVec8_add H e hγ) 0; simp only [Pi.add_apply] at h; have := hα; have := hβ; unfold isD8RootVec isSpin128Vec at *; omega)
private lemma d8_spin128_isCompl : IsCompl (subD8 H e).toSubmodule (modSpin128 H e).toSubmodule := by
  let π : Option H.root → Bool := Option.elim' true (fun α => decide (isD8RootVec (rootVec8 H e α)))
  have hI := isInternal_of_fiber_partition (iSupIndep_cartanRootFamily H) (iSup_cartanRootFamily_eq_top H) π
  have hT : (⨆ (x : Option H.root) (_ : π x = true), cartanRootFamily H x) = (subD8 H e).toSubmodule := by
    refine le_antisymm (iSup₂_le ?_) (sup_le (le_trans (fun _ ⟨h, _, heq⟩ => heq ▸ h.2) (le_iSup₂_of_le none rfl le_rfl)) (iSup₂_le fun α hα => le_iSup₂_of_le (some α) (decide_eq_true hα) le_rfl))
    rintro (_ | α) h; · change H.toSubmodule ≤ rootSubalgCarrier H (lift8 H e isD8RootVec); rw [rootSubalgCarrier, isD8_cartan_top]; exact le_trans (fun x hx => Submodule.mem_map.mpr ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩) le_sup_left
    · exact rootSpace_le_rootSubalg H (of_decide_eq_true h)
  have hF : (⨆ (x : Option H.root) (_ : π x = false), cartanRootFamily H x) = (modSpin128 H e).toSubmodule :=
    le_antisymm (iSup₂_le fun x h => match x, h with | none, h => absurd h (by simp [π]) | some α, h => rootSpace_le_rootSpan H (of_decide_eq_false h)) (iSup₂_le fun α hα => le_iSup₂_of_le (some α) (decide_eq_false hα) le_rfl)
  exact ⟨by rw [← hT, ← hF]; exact (iSupIndep_def.mp hI.submodule_iSupIndep true).mono_right (le_iSup₂_of_le false (by decide) le_rfl),
    codisjoint_iff.mpr (eq_top_iff.mpr (by rw [← hT, ← hF, ← hI.submodule_iSup_eq_top]; exact iSup_le fun b => by cases b; exact le_sup_right; exact le_sup_left))⟩

/-! #### 2B. Heterotic `e₆ ⊕ su(3) ⊂ e₈` (`248 = (78 ⊕ 8) ⊕ 81 ⊕ 81`) -/
private def a2Space : Submodule ℂ (Fin 8 → ℂ) :=
  { carrier := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 + x 6 - x 7 = 0}, zero_mem' := by simp,
    add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2.1, hb.2.2.2.2.1], by linear_combination ha.2.2.2.2.2 + hb.2.2.2.2.2⟩,
    smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2.1], by simp [hx.2.2.2.2.1], by linear_combination c * hx.2.2.2.2.2⟩ }
private lemma e6_neg_v {u : Fin 8 → ℤ} (h : isE6RootVec u) : isE6RootVec (-u) := ⟨by simp [h.1], by simp only [Pi.neg_apply]; have := h.2; omega⟩
private lemma a2_neg_v {u : Fin 8 → ℤ} (h : isA2RootVec u) : isA2RootVec (-u) := ⟨⟨by simp [h.1.1], by simp [h.1.2.1], by simp [h.1.2.2.1], by simp [h.1.2.2.2.1], by simp [h.1.2.2.2.2]⟩, by simp only [Pi.neg_apply]; have := h.2; omega⟩
private lemma e6Cartan_map : (rootCartanSubmodule H (lift8 H e isE6RootVec)).map (coweightEquiv8 H e).toLinearMap = e6Space ℂ := by
  rw [coweight_map_cartan8]; refine le_antisymm (Submodule.span_le.mpr fun _ ⟨v, hv, h⟩ => h ▸ ⟨by change (v.1 5 : ℂ) / 2 = (v.1 6 : ℂ) / 2; rw [hv.1], by change (v.1 6 : ℂ) / 2 + (v.1 7 : ℂ) / 2 = 0; rw [← add_div, ← Int.cast_add, hv.2]; simp⟩) fun x hx => ?_
  have h6 : e8CoordsK ℂ x 6 = 0 := by change x 5 + x 6 + 2 * x 7 = 0; linear_combination hx.1 + 2 * hx.2
  rw [show x = ∑ k : Fin 6, e8CoordsK ℂ x ⟨k.1, by omega⟩ • halfVec ℂ (e8SimpleVec ⟨k.1, by omega⟩) by (conv_lhs => rw [e8_linear_decomp_K ℂ x]); rw [Fin.sum_univ_eight, Fin.sum_univ_six, h6, show e8CoordsK ℂ x 7 = 0 from hx.2]; simp]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e8SimpleVec ⟨k.1, by omega⟩, e8SimpleVec_isE8Vec _, trivial⟩, by fin_cases k <;> decide, rfl⟩)
private lemma a2Cartan_map : (rootCartanSubmodule H (lift8 H e isA2RootVec)).map (coweightEquiv8 H e).toLinearMap = a2Space := by
  rw [coweight_map_cartan8]; refine le_antisymm (Submodule.span_le.mpr ?_) fun x ⟨h0, h1, h2, h3, h4, h567⟩ => ?_
  · rintro _ ⟨v, hv, rfl⟩; refine ⟨by simp [halfVec, hv.1.1], by simp [halfVec, hv.1.2.1], by simp [halfVec, hv.1.2.2.1], by simp [halfVec, hv.1.2.2.2.1], by simp [halfVec, hv.1.2.2.2.2], ?_⟩
    have hc : ((v.1 5 + v.1 6 - v.1 7 : ℤ) : ℂ) = 0 := by exact_mod_cast hv.2
    push_cast at hc; change (v.1 5 : ℂ) / 2 + (v.1 6 : ℂ) / 2 - (v.1 7 : ℂ) / 2 = 0; linear_combination hc / 2
  · let r₁ : E8SubIdx 8 := ⟨pairRootVec 5 6 (-1), pairRootVec_isE8Vec (by decide) (Or.inr rfl), trivial⟩; let r₂ : E8SubIdx 8 := ⟨pairRootVec 6 7 1, pairRootVec_isE8Vec (by decide) (Or.inl rfl), trivial⟩
    rw [show x = x 5 • halfVec ℂ r₁.1 + x 7 • halfVec ℂ r₂.1 from funext fun i => by fin_cases i <;> simp [r₁, r₂, halfVec, pairRootVec, h0, h1, h2, h3, h4]; linear_combination h567]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₁, by decide, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₂, by decide, rfl⟩))
private lemma e6_a2_space_isCompl : IsCompl (e6Space ℂ) a2Space := by
  refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨⟨h56, h67⟩, ⟨h0, h1, h2', h3, h4, h567⟩⟩ => funext fun i => ?_), codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
  · have hx6 : x 6 = 0 := (mul_eq_zero.mp (by linear_combination h567 - h56 + h67 : (3 : ℂ) * x 6 = 0)).resolve_left (by norm_num)
    fin_cases i <;> first | exact h0 | exact h1 | exact h2' | exact h3 | exact h4 | (change x 5 = 0; linear_combination h56 + hx6) | exact hx6 | (change x 7 = 0; linear_combination h67 - hx6)
  · set c : ℂ := (x 5 + x 6 - x 7) / 3; let u : Fin 8 → ℂ := fun i => if i = 5 then c else if i = 6 then c else if i = 7 then -c else x i; let v : Fin 8 → ℂ := fun i => if i = 5 then x 5 - c else if i = 6 then x 6 - c else if i = 7 then x 7 + c else 0
    rw [show x = u + v from funext fun i => by fin_cases i <;> simp [u, v]]; exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨by simp [u], by simp [u]⟩) (Submodule.mem_sup_right ⟨by simp [v], by simp [v], by simp [v], by simp [v], by simp [v], by simp [v, c]; ring⟩)
def subE6 : LieSubalgebra ℂ L := rootSubalg H (lift8 H e isE6RootVec) (lift8_add H e fun _ _ ha hb => ⟨by simp [ha.1, hb.1], by simp only [Pi.add_apply]; have := ha.2; have := hb.2; omega⟩)
def subA2 : LieSubalgebra ℂ L := rootSubalg H (lift8 H e isA2RootVec) (lift8_add H e fun _ _ ha hb => ⟨⟨by simp [ha.1.1, hb.1.1], by simp [ha.1.2.1, hb.1.2.1], by simp [ha.1.2.2.1, hb.1.2.2.1], by simp [ha.1.2.2.2.1, hb.1.2.2.2.1], by simp [ha.1.2.2.2.2, hb.1.2.2.2.2]⟩, by simp only [Pi.add_apply]; have := ha.2; have := hb.2; omega⟩)
private lemma subA2_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule H (lift8 H e isA2RootVec)) = 2 := by
  rw [finrank_cartan8 H e (a2Cartan_map H e)]
  let eqv : a2Space ≃ₗ[ℂ] (Fin 2 → ℂ) := { toFun := fun x => ![x.1 5, x.1 7], map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl, map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl, invFun := fun f => ⟨fun i => if i = 5 then f 0 else if i = 6 then f 1 - f 0 else if i = 7 then f 1 else 0, by simp [a2Space]⟩, left_inv := fun x => Subtype.ext <| funext fun i => by rcases x.2 with ⟨h0, h1, h2, h3, h4, h567⟩; fin_cases i <;> simp [h0, h1, h2, h3, h4]; linear_combination -h567, right_inv := fun f => funext fun i => by fin_cases i <;> simp }
  rw [eqv.finrank_eq, Module.finrank_fin_fun]
private lemma subE6_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule H (lift8 H e isE6RootVec)) = 6 := by
  have hc := cartan_isCompl8 H e (e6Cartan_map H e) (a2Cartan_map H e) e6_a2_space_isCompl; have h := Submodule.finrank_sup_add_finrank_inf_eq (rootCartanSubmodule H (lift8 H e isE6RootVec)) (rootCartanSubmodule H (lift8 H e isA2RootVec))
  rw [hc.sup_eq_top, hc.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, (coweightEquiv8 H e).finrank_eq, Module.finrank_fin_fun, subA2_cartan_finrank] at h; omega
private lemma subE6_subA2_comm : ∀ x ∈ subE6 H e, ∀ y ∈ subA2 H e, ⁅x, y⁆ = 0 :=
  have hdot : ∀ {α β}, lift8 H e isE6RootVec α → lift8 H e isA2RootVec β → dotZ (rootVec8 H e α) (rootVec8 H e β) = 0 := fun {α β} hα hβ => by simp only [dotZ, Fin.sum_univ_eight, hβ.1.1, hβ.1.2.1, hβ.1.2.2.1, hβ.1.2.2.2.1, hβ.1.2.2.2.2, mul_zero, zero_add]; linear_combination hα.1 * rootVec8 H e β 5 + hα.2 * rootVec8 H e β 7 + rootVec8 H e α 6 * hβ.2
  rootSubalg_comm H (lift8_neg H e fun _ => e6_neg_v) (fun α h => (e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α)).1 h) (fun _ _ γ hα hβ => (root8_orth_and_no_sum H e (hdot hα hβ)).2.2 γ) (fun _ _ hα hβ => ⟨(root8_orth_and_no_sum H e (hdot hα hβ)).1, (root8_orth_and_no_sum H e (hdot hα hβ)).2.1⟩)
private lemma e6_a2_grade_add {r : ℤ} (α β γ : H.root) (hα : lift8 H e isE6RootVec α ∨ lift8 H e isA2RootVec α) (hβ : (rootVec8 H e β 5 - 2 * rootVec8 H e β 6 - rootVec8 H e β 7) % 6 = r) (hγ : (α.1 : H → ℂ) + β.1 = γ.1) : (rootVec8 H e γ 5 - 2 * rootVec8 H e γ 6 - rootVec8 H e γ 7) % 6 = r := by
  have h := fun i => congrFun (rootVec8_add H e hγ) i; have h5 := h 5; have h6 := h 6; have h7 := h 7; simp only [Pi.add_apply] at h5 h6 h7
  rcases hα with h6' | h2'; · have := h6'.1; have := h6'.2; omega
  · have hpar := (rootVec8_isE8 H e α).2.1 6; rw [h2'.1.1] at hpar; have := h2'.2; omega
def modE6A2Pos : LieSubmodule ℂ (subE6 H e ⊔ subA2 H e : LieSubalgebra ℂ L) L :=
  rootModSup H (lift8 H e isE6A2BiFundVec) (lift8_neg H e fun _ => e6_neg_v) (lift8_neg H e fun _ => a2_neg_v) (subE6_subA2_comm H e) (fun α h => (e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α)).2.1 h) (fun α β γ hα hβ hγ => e6_a2_grade_add H e α β γ (Or.inl hα) hβ hγ) (fun α h => (e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α)).2.2.2.1 h) (fun α β γ hα hβ hγ => e6_a2_grade_add H e α β γ (Or.inr hα) hβ hγ)
def modE6A2Neg : LieSubmodule ℂ (subE6 H e ⊔ subA2 H e : LieSubalgebra ℂ L) L :=
  rootModSup H (lift8 H e isE6A2BiAntifundVec) (lift8_neg H e fun _ => e6_neg_v) (lift8_neg H e fun _ => a2_neg_v) (subE6_subA2_comm H e) (fun α h => (e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α)).2.2.1 h) (fun α β γ hα hβ hγ => e6_a2_grade_add H e α β γ (Or.inl hα) hβ hγ) (fun α h => (e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α)).2.2.2.2.1 h) (fun α β γ hα hβ hγ => e6_a2_grade_add H e α β γ (Or.inr hα) hβ hγ)
private lemma e6_a2_isInternal : DirectSum.IsInternal ![(subE6 H e).toSubmodule, (subA2 H e).toSubmodule, (modE6A2Pos H e).toSubmodule, (modE6A2Neg H e).toSubmodule] :=
  isInternal_cartan_split_partition H (cartan_isCompl8 H e (e6Cartan_map H e) (a2Cartan_map H e) e6_a2_space_isCompl) ![lift8 H e isE6RootVec, lift8 H e isA2RootVec, lift8 H e isE6A2BiFundVec, lift8 H e isE6A2BiAntifundVec]
    (fun α => by rcases e8_e6_su3_root_partition.1 (e.indexEquiv.symm α) with h | h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩)
    (fun α i j hi hj => by have hd := e8_e6_su3_root_partition.2.1 (e.indexEquiv.symm α); fin_cases i <;> fin_cases j <;> first | rfl | exact (hd.1 ⟨hi, hj⟩).elim | exact (hd.1 ⟨hj, hi⟩).elim | exact (hd.2.1 ⟨hi, hj⟩).elim | exact (hd.2.1 ⟨hj, hi⟩).elim | exact (hd.2.2.1 ⟨hi, hj⟩).elim | exact (hd.2.2.1 ⟨hj, hi⟩).elim | exact (hd.2.2.2.1 ⟨hi, hj⟩).elim | exact (hd.2.2.2.1 ⟨hj, hi⟩).elim | exact (hd.2.2.2.2.1 ⟨hi, hj⟩).elim | exact (hd.2.2.2.2.1 ⟨hj, hi⟩).elim | exact (hd.2.2.2.2.2 ⟨hi, hj⟩).elim | exact (hd.2.2.2.2.2 ⟨hj, hi⟩).elim)
    _ rfl rfl (fun i hi0 hi1 => by fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi1 | rfl)
def subE6A2Equiv : (subE6 H e × subA2 H e) ≃ₗ⁅ℂ⁆ (subE6 H e ⊔ subA2 H e : LieSubalgebra ℂ L) := comm_prodLieEquiv (subE6_subA2_comm H e) ((e6_a2_isInternal H e).submodule_iSupIndep.pairwiseDisjoint (by decide : (0 : Fin 4) ≠ 1))

/-! #### 2C. GUT `so(10) ⊕ su(4) ⊂ e₈` (`248 = (45 ⊕ 15) ⊕ 60 ⊕ 64 ⊕ 64`) -/
private abbrev d5Space : Submodule ℂ (Fin 8 → ℂ) := coordZeroSub {5, 6, 7}
private abbrev a3Space : Submodule ℂ (Fin 8 → ℂ) := coordZeroSub {0, 1, 2, 3, 4}
private lemma d5_neg_v {u : Fin 8 → ℤ} (h : isD5RootVec u) : isD5RootVec (-u) := ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2]⟩
private lemma a3_neg_v {u : Fin 8 → ℤ} (h : isA3RootVec u) : isA3RootVec (-u) := ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2.1], by simp [h.2.2.2.1], by simp [h.2.2.2.2]⟩
private lemma d5Cartan_map : (rootCartanSubmodule H (lift8 H e isD5RootVec)).map (coweightEquiv8 H e).toLinearMap = d5Space := by
  rw [coweight_map_cartan8]; refine le_antisymm (Submodule.span_le.mpr fun _ ⟨v, hv, h⟩ i hi => by rw [← h]; fin_cases i <;> simp_all [halfVec, hv.1, hv.2.1, hv.2.2]) fun x hx => ?_
  rw [show x = ∑ k : Fin 5, x ⟨k.1, by omega⟩ • Pi.single (⟨k.1, by omega⟩ : Fin 8) (1 : ℂ) from funext fun i => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, Pi.single_apply]; fin_cases i <;> simp [hx 5 (by decide), hx 6 (by decide), hx 7 (by decide)]]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pairRoot_mem_span (b := if k.1 = 0 then 1 else 0) (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
private lemma a3Cartan_map : (rootCartanSubmodule H (lift8 H e isA3RootVec)).map (coweightEquiv8 H e).toLinearMap = a3Space := by
  rw [coweight_map_cartan8]; refine le_antisymm (Submodule.span_le.mpr fun _ ⟨v, hv, h⟩ i hi => by rw [← h]; fin_cases i <;> simp_all [halfVec, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]) fun x hx => ?_
  rw [show x = ∑ k : Fin 3, x ⟨k.1 + 5, by omega⟩ • Pi.single (⟨k.1 + 5, by omega⟩ : Fin 8) (1 : ℂ) from funext fun i => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Pi.single_apply]; fin_cases i <;> simp [hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), hx 4 (by decide)]]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pairRoot_mem_span (b := if k.1 = 0 then 6 else 5) (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
private lemma d5_a3_space_isCompl : IsCompl d5Space a3Space :=
  ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun _ ⟨h5, h3⟩ => funext fun i => by fin_cases i <;> first | exact h3 _ (by decide) | exact h5 _ (by decide)),
   codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by let u : Fin 8 → ℂ := fun i => if i.1 < 5 then x i else 0; let v : Fin 8 → ℂ := fun i => if i.1 < 5 then 0 else x i; rw [show x = u + v from funext fun i => by by_cases h : i.1 < 5 <;> simp [u, v, h]]; exact Submodule.add_mem _ (Submodule.mem_sup_left fun i hi => by fin_cases i <;> simp_all [u]) (Submodule.mem_sup_right fun i hi => by fin_cases i <;> simp_all [v]))⟩
def subD5 : LieSubalgebra ℂ L := rootSubalg H (lift8 H e isD5RootVec) (lift8_add H e fun _ _ ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩)
def subA3 : LieSubalgebra ℂ L := rootSubalg H (lift8 H e isA3RootVec) (lift8_add H e fun _ _ ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2, hb.2.2.2.2]⟩)
private lemma subD5_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule H (lift8 H e isD5RootVec)) = 5 := by
  rw [finrank_cartan8 H e (d5Cartan_map H e)]
  let eqv : d5Space ≃ₗ[ℂ] (Fin 5 → ℂ) := { toFun := fun x k => x.1 ⟨k.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, invFun := fun f => ⟨fun i => if h : i.1 < 5 then f ⟨i.1, h⟩ else 0, fun i hi => by fin_cases i <;> simp_all⟩, left_inv := fun x => Subtype.ext <| funext fun i => by fin_cases i <;> simp [x.2 5 (by decide), x.2 6 (by decide), x.2 7 (by decide)], right_inv := fun f => funext fun k => by simp [k.2] }
  rw [eqv.finrank_eq, Module.finrank_fin_fun]
private lemma subA3_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule H (lift8 H e isA3RootVec)) = 3 := by
  have hc := cartan_isCompl8 H e (d5Cartan_map H e) (a3Cartan_map H e) d5_a3_space_isCompl; have h := Submodule.finrank_sup_add_finrank_inf_eq (rootCartanSubmodule H (lift8 H e isD5RootVec)) (rootCartanSubmodule H (lift8 H e isA3RootVec))
  rw [hc.sup_eq_top, hc.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, (coweightEquiv8 H e).finrank_eq, Module.finrank_fin_fun, subD5_cartan_finrank] at h; omega
private lemma subD5_subA3_comm : ∀ x ∈ subD5 H e, ∀ y ∈ subA3 H e, ⁅x, y⁆ = 0 :=
  have hdot : ∀ {α β}, lift8 H e isD5RootVec α → lift8 H e isA3RootVec β → dotZ (rootVec8 H e α) (rootVec8 H e β) = 0 := fun hα hβ => by simp only [dotZ, Fin.sum_univ_eight, hα.1, hα.2.1, hα.2.2, hβ.1, hβ.2.1, hβ.2.2.1, hβ.2.2.2.1, hβ.2.2.2.2]; ring
  rootSubalg_comm H (lift8_neg H e fun _ => d5_neg_v) (fun α h => (e8_so10_su4_root_partition.2.1 (e.indexEquiv.symm α)).1 h) (fun _ _ γ hα hβ => (root8_orth_and_no_sum H e (hdot hα hβ)).2.2 γ) (fun _ _ hα hβ => ⟨(root8_orth_and_no_sum H e (hdot hα hβ)).1, (root8_orth_and_no_sum H e (hdot hα hβ)).2.1⟩)
private lemma d5_a3_vec_add {u v : Fin 8 → ℤ} (hu : isE8Vec u) (hv : isE8Vec v) (h53 : isD5RootVec u ∨ isA3RootVec u) (hvec : isD5A3VecVec v) : isD5A3VecVec (u + v) := by
  have hd1 := hu.1; have hd2 := hv.1; rcases h53 with h5 | h3
  · have hpar : u 0 % 2 = 0 := by have := hu.2.1 5; rw [h5.1] at this; omega
    refine ⟨by simp only [Pi.add_apply]; have := hvec.1; omega, fun ⟨g5, g6, g7⟩ => hvec.2.1 ⟨by simp only [Pi.add_apply] at g5; omega, by simp only [Pi.add_apply] at g6; omega, by simp only [Pi.add_apply] at g7; omega⟩, fun ⟨g0, g1, g2, g3, g4⟩ => hvec.2.1 ?_⟩
    simp only [Pi.add_apply] at g0 g1 g2 g3 g4; simp only [dotZ, Fin.sum_univ_eight, h5.1, h5.2.1, h5.2.2] at hd1 hd2
    have hs : v 5 * v 5 + v 6 * v 6 + v 7 * v 7 = 0 := by linear_combination hd2 - hd1 + (u 0 - v 0) * g0 + (u 1 - v 1) * g1 + (u 2 - v 2) * g2 + (u 3 - v 3) * g3 + (u 4 - v 4) * g4
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨by simp only [Pi.add_apply, h3.1, zero_add]; exact hvec.1, fun ⟨g5, g6, g7⟩ => hvec.2.2 ?_, fun ⟨g0, g1, g2, g3, g4⟩ => hvec.2.2 ⟨by simp only [Pi.add_apply] at g0; omega, by simp only [Pi.add_apply] at g1; omega, by simp only [Pi.add_apply] at g2; omega, by simp only [Pi.add_apply] at g3; omega, by simp only [Pi.add_apply] at g4; omega⟩⟩
    simp only [Pi.add_apply] at g5 g6 g7; simp only [dotZ, Fin.sum_univ_eight, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2] at hd1 hd2
    have hs : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 = 0 := by linear_combination hd2 - hd1 + (u 5 - v 5) * g5 + (u 6 - v 6) * g6 + (u 7 - v 7) * g7
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
private lemma d5_a3_spin_add_even (α β γ : H.root) (hα : lift8 H e isD5RootVec α ∨ lift8 H e isA3RootVec α) (hodd : rootVec8 H e β 0 % 2 ≠ 0) (hγ : (α.1 : H → ℂ) + β.1 = γ.1) :
    rootVec8 H e γ 0 % 2 ≠ 0 ∧ (Even (Finset.univ.filter fun j : Fin 3 => rootVec8 H e γ ⟨j.1 + 5, by omega⟩ = 1).card ↔ Even (Finset.univ.filter fun j : Fin 3 => rootVec8 H e β ⟨j.1 + 5, by omega⟩ = 1).card) := by
  have h := fun i => congrFun (rootVec8_add H e hγ) i
  have hparα : rootVec8 H e α 0 % 2 = 0 := hα.elim (fun h5 => by have := (rootVec8_isE8 H e α).2.1 5; rw [h5.1] at this; omega) (fun h3 => by rw [h3.1]; rfl)
  have hoddγ : rootVec8 H e γ 0 % 2 ≠ 0 := by have h0 := h 0; simp only [Pi.add_apply] at h0; omega
  refine ⟨hoddγ, ?_⟩; rcases hα with h5 | h3
  · rw [show (Finset.univ.filter fun j : Fin 3 => rootVec8 H e γ ⟨j.1 + 5, by omega⟩ = 1) = (Finset.univ.filter fun j : Fin 3 => rootVec8 H e β ⟨j.1 + 5, by omega⟩ = 1) by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hj := h ⟨j.1 + 5, by omega⟩; simp only [Pi.add_apply] at hj; have h0j : rootVec8 H e α ⟨j.1 + 5, by omega⟩ = 0 := (by fin_cases j <;> [exact h5.1; exact h5.2.1; exact h5.2.2]); rw [← hj, h0j, zero_add]]
  · have hpar : ∀ (v : Fin 8 → ℤ), isE8Vec v → v 0 % 2 ≠ 0 → v 5 + v 6 + v 7 = 2 * ((Finset.univ.filter fun j : Fin 3 => v ⟨j.1 + 5, by omega⟩ = 1).card : ℤ) - 3 := fun v hv ho => by
      have b : ∀ j : Fin 3, -2 ≤ v ⟨j.1 + 5, by omega⟩ ∧ v ⟨j.1 + 5, by omega⟩ ≤ 2 ∧ v ⟨j.1 + 5, by omega⟩ % 2 = v 0 % 2 := fun j => ⟨(isE8Vec_bounds hv _).1, (isE8Vec_bounds hv _).2, hv.2.1 _⟩
      have b0 := b 0; have b1 := b 1; have b2 := b 2; rw [Finset.card_filter, Fin.sum_univ_three]; push_cast
      change v ⟨(0 : Fin 3).1 + 5, by omega⟩ + v ⟨(1 : Fin 3).1 + 5, by omega⟩ + v ⟨(2 : Fin 3).1 + 5, by omega⟩ = _; split_ifs <;> omega
    have hβp := hpar _ (rootVec8_isE8 H e β) hodd; have hγp := hpar _ (rootVec8_isE8 H e γ) hoddγ
    obtain ⟨m, hm⟩ : 4 ∣ rootVec8 H e α 5 + rootVec8 H e α 6 + rootVec8 H e α 7 := by simpa [Fin.sum_univ_eight, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2] using (rootVec8_isE8 H e α).2.2
    have h5 := h 5; have h6 := h 6; have h7 := h 7; simp only [Pi.add_apply] at h5 h6 h7; rw [Nat.even_iff, Nat.even_iff]; omega
def modD5A3Vec : LieSubmodule ℂ (subD5 H e ⊔ subA3 H e : LieSubalgebra ℂ L) L :=
  rootModSup H (lift8 H e isD5A3VecVec) (lift8_neg H e fun _ => d5_neg_v) (lift8_neg H e fun _ => a3_neg_v) (subD5_subA3_comm H e) (fun _ ⟨h1, h2⟩ => h2.2.1 h1) (fun α β γ hα hβ hγ => by unfold lift8; rw [← rootVec8_add H e hγ]; exact d5_a3_vec_add (rootVec8_isE8 H e α) (rootVec8_isE8 H e β) (Or.inl hα) hβ) (fun _ ⟨h1, h2⟩ => h2.2.2 h1) (fun α β γ hα hβ hγ => by unfold lift8; rw [← rootVec8_add H e hγ]; exact d5_a3_vec_add (rootVec8_isE8 H e α) (rootVec8_isE8 H e β) (Or.inr hα) hβ)
def modD5A3SpinPos : LieSubmodule ℂ (subD5 H e ⊔ subA3 H e : LieSubalgebra ℂ L) L :=
  rootModSup H (lift8 H e isD5A3SpinPosVec) (lift8_neg H e fun _ => d5_neg_v) (lift8_neg H e fun _ => a3_neg_v) (subD5_subA3_comm H e) (fun α ⟨h1, h2⟩ => h2.1 (by have := (rootVec8_isE8 H e α).2.1 5; rw [h1.1] at this; omega)) (fun α β γ hα hβ hγ => let h := d5_a3_spin_add_even H e α β γ (Or.inl hα) hβ.1 hγ; ⟨h.1, h.2.mpr hβ.2⟩) (fun _ ⟨h1, h2⟩ => h2.1 (by rw [h1.1]; rfl)) (fun α β γ hα hβ hγ => let h := d5_a3_spin_add_even H e α β γ (Or.inr hα) hβ.1 hγ; ⟨h.1, h.2.mpr hβ.2⟩)
def modD5A3SpinNeg : LieSubmodule ℂ (subD5 H e ⊔ subA3 H e : LieSubalgebra ℂ L) L :=
  rootModSup H (lift8 H e isD5A3SpinNegVec) (lift8_neg H e fun _ => d5_neg_v) (lift8_neg H e fun _ => a3_neg_v) (subD5_subA3_comm H e) (fun α ⟨h1, h2⟩ => h2.1 (by have := (rootVec8_isE8 H e α).2.1 5; rw [h1.1] at this; omega)) (fun α β γ hα hβ hγ => let h := d5_a3_spin_add_even H e α β γ (Or.inl hα) hβ.1 hγ; ⟨h.1, Nat.not_even_iff_odd.mp fun he => Nat.not_even_iff_odd.mpr hβ.2 (h.2.mp he)⟩) (fun _ ⟨h1, h2⟩ => h2.1 (by rw [h1.1]; rfl)) (fun α β γ hα hβ hγ => let h := d5_a3_spin_add_even H e α β γ (Or.inr hα) hβ.1 hγ; ⟨h.1, Nat.not_even_iff_odd.mp fun he => Nat.not_even_iff_odd.mpr hβ.2 (h.2.mp he)⟩)
private lemma d5_a3_isInternal : DirectSum.IsInternal ![(subD5 H e).toSubmodule, (subA3 H e).toSubmodule, (modD5A3Vec H e).toSubmodule, (modD5A3SpinPos H e).toSubmodule, (modD5A3SpinNeg H e).toSubmodule] :=
  isInternal_cartan_split_partition H (cartan_isCompl8 H e (d5Cartan_map H e) (a3Cartan_map H e) d5_a3_space_isCompl) ![lift8 H e isD5RootVec, lift8 H e isA3RootVec, lift8 H e isD5A3VecVec, lift8 H e isD5A3SpinPosVec, lift8 H e isD5A3SpinNegVec]
    (fun α => by rcases e8_so10_su4_root_partition.1 (e.indexEquiv.symm α) with h | h | h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩; exact ⟨4, h⟩)
    (fun α i j hi hj => by
      have hd := e8_so10_su4_root_partition.2.1 (e.indexEquiv.symm α); have hev5 : isD5RootVec (rootVec8 H e α) → rootVec8 H e α 0 % 2 = 0 := fun h => by have := (rootVec8_isE8 H e α).2.1 5; rw [h.1] at this; omega
      have hev3 : isA3RootVec (rootVec8 H e α) → rootVec8 H e α 0 % 2 = 0 := fun h => by rw [h.1]; rfl
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hd.1 ⟨hi, hj⟩).elim | exact (hd.1 ⟨hj, hi⟩).elim | exact (hd.2 ⟨hi, hj⟩).elim | exact (hd.2 ⟨hj, hi⟩).elim | exact (hj.2.1 hi).elim | exact (hi.2.1 hj).elim | exact (hj.2.2 hi).elim | exact (hi.2.2 hj).elim | exact (hj.1 (hev5 hi)).elim | exact (hi.1 (hev5 hj)).elim | exact (hj.1 (hev3 hi)).elim | exact (hi.1 (hev3 hj)).elim | exact (hj.1 hi.1).elim | exact (hi.1 hj.1).elim)
    _ rfl rfl (fun i hi0 hi1 => by fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi1 | rfl)
def subD5A3Equiv : (subD5 H e × subA3 H e) ≃ₗ⁅ℂ⁆ (subD5 H e ⊔ subA3 H e : LieSubalgebra ℂ L) := comm_prodLieEquiv (subD5_subA3_comm H e) ((d5_a3_isInternal H e).submodule_iSupIndep.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 1))

private lemma branching_master_gen :
    (Module.finrank ℂ (subD8 H e) = 120 ∧ Module.finrank ℂ (modSpin128 H e) = 128 ∧ Module.finrank ℂ (subD8 H e) + Module.finrank ℂ (modSpin128 H e) = Module.finrank ℂ L ∧ IsCompl (subD8 H e).toSubmodule (modSpin128 H e).toSubmodule ∧ (∀ x ∈ modSpin128 H e, ∀ y ∈ modSpin128 H e, ⁅x, y⁆ ∈ subD8 H e) ∧ IsKilling ℂ (subD8 H e)) ∧
    (Module.finrank ℂ (subE6 H e) = 78 ∧ Module.finrank ℂ (subA2 H e) = 8 ∧ Module.finrank ℂ (subE6 H e ⊔ subA2 H e : LieSubalgebra ℂ L) = 86 ∧ Module.finrank ℂ (modE6A2Pos H e) = 81 ∧ Module.finrank ℂ (modE6A2Neg H e) = 81 ∧ Module.finrank ℂ (subE6 H e) + Module.finrank ℂ (subA2 H e) + Module.finrank ℂ (modE6A2Pos H e) + Module.finrank ℂ (modE6A2Neg H e) = Module.finrank ℂ L ∧ (∀ x ∈ subE6 H e, ∀ y ∈ subA2 H e, ⁅x, y⁆ = 0) ∧ subE6 H e ⊓ subA2 H e = ⊥ ∧ DirectSum.IsInternal ![(subE6 H e).toSubmodule, (subA2 H e).toSubmodule, (modE6A2Pos H e).toSubmodule, (modE6A2Neg H e).toSubmodule] ∧ IsKilling ℂ (subE6 H e) ∧ IsKilling ℂ (subA2 H e)) ∧
    (Module.finrank ℂ (subD5 H e) = 45 ∧ Module.finrank ℂ (subA3 H e) = 15 ∧ Module.finrank ℂ (subD5 H e ⊔ subA3 H e : LieSubalgebra ℂ L) = 60 ∧ Module.finrank ℂ (modD5A3Vec H e) = 60 ∧ Module.finrank ℂ (modD5A3SpinPos H e) = 64 ∧ Module.finrank ℂ (modD5A3SpinNeg H e) = 64 ∧ Module.finrank ℂ (subD5 H e) + Module.finrank ℂ (subA3 H e) + Module.finrank ℂ (modD5A3Vec H e) + Module.finrank ℂ (modD5A3SpinPos H e) + Module.finrank ℂ (modD5A3SpinNeg H e) = Module.finrank ℂ L ∧ (∀ x ∈ subD5 H e, ∀ y ∈ subA3 H e, ⁅x, y⁆ = 0) ∧ subD5 H e ⊓ subA3 H e = ⊥ ∧ DirectSum.IsInternal ![(subD5 H e).toSubmodule, (subA3 H e).toSubmodule, (modD5A3Vec H e).toSubmodule, (modD5A3SpinPos H e).toSubmodule, (modD5A3SpinNeg H e).toSubmodule] ∧ IsKilling ℂ (subD5 H e) ∧ IsKilling ℂ (subA3 H e)) := by
  have hd8 : Module.finrank ℂ (subD8 H e) = 120 := by rw [subD8, finrank_rootSubalg, isD8_cartan_top, finrank_top, (coweightEquiv8 H e).finrank_eq, Module.finrank_fin_fun, natCard_lift8, d8Roots_card]
  have hsp : Module.finrank ℂ (modSpin128 H e) = 128 := (finrank_mod8 H e isSpin128Vec).trans e8SpinorRoots_card
  have hL : Module.finrank ℂ L = 248 := by have h := Submodule.finrank_sup_add_finrank_inf_eq (subD8 H e).toSubmodule (modSpin128 H e).toSubmodule; rw [(d8_spin128_isCompl H e).sup_eq_top, (d8_spin128_isCompl H e).disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h; rw [h]; exact congrArg₂ (· + ·) hd8 hsp
  have he6 : Module.finrank ℂ (subE6 H e) = 78 := by rw [subE6, finrank_rootSubalg, subE6_cartan_finrank, natCard_lift8, e8_e6_su3_root_partition.2.2.1]
  have ha2 : Module.finrank ℂ (subA2 H e) = 8 := by rw [subA2, finrank_rootSubalg, subA2_cartan_finrank, natCard_lift8, e8_e6_su3_root_partition.2.2.2.1]
  have hp81 : Module.finrank ℂ (modE6A2Pos H e) = 81 := (finrank_mod8 H e isE6A2BiFundVec).trans e8_e6_su3_root_partition.2.2.2.2.1; have hn81 : Module.finrank ℂ (modE6A2Neg H e) = 81 := (finrank_mod8 H e isE6A2BiAntifundVec).trans e8_e6_su3_root_partition.2.2.2.2.2
  have hd5 : Module.finrank ℂ (subD5 H e) = 45 := by rw [subD5, finrank_rootSubalg, subD5_cartan_finrank, natCard_lift8, e8_so10_su4_root_partition.2.2.1]
  have ha3 : Module.finrank ℂ (subA3 H e) = 15 := by rw [subA3, finrank_rootSubalg, subA3_cartan_finrank, natCard_lift8, e8_so10_su4_root_partition.2.2.2.1]
  have hv60 : Module.finrank ℂ (modD5A3Vec H e) = 60 := (finrank_mod8 H e isD5A3VecVec).trans e8_so10_su4_root_partition.2.2.2.2.1; have hp64 : Module.finrank ℂ (modD5A3SpinPos H e) = 64 := (finrank_mod8 H e isD5A3SpinPosVec).trans e8_so10_su4_root_partition.2.2.2.2.2.1; have hn64 : Module.finrank ℂ (modD5A3SpinNeg H e) = 64 := (finrank_mod8 H e isD5A3SpinNegVec).trans e8_so10_su4_root_partition.2.2.2.2.2.2
  refine ⟨⟨hd8, hsp, by omega, d8_spin128_isCompl H e, rootMod_z2_grading H (fun α β γ hα hβ hγ => by have h := congrFun (rootVec8_add H e hγ) 0; simp only [Pi.add_apply] at h; have := hα; have := hβ; unfold isD8RootVec isSpin128Vec at *; omega) (isD8_cartan_top H e), isKilling8 H e (fun _ h => by simp only [isD8RootVec, Pi.neg_apply] at h ⊢; omega) (isD8_coweightMap H e) fun x _ hall => funext fun i => by simpa [Pi.single_apply] using hall (Pi.single i 1) trivial⟩,
    ⟨he6, ha2, by rw [← (subE6A2Equiv H e).toLinearEquiv.finrank_eq, Module.finrank_prod, he6, ha2], hp81, hn81, by omega, subE6_subA2_comm H e, LieSubalgebra.toSubmodule_injective <| ((e6_a2_isInternal H e).submodule_iSupIndep.pairwiseDisjoint (by decide : (0 : Fin 4) ≠ 1)).eq_bot, e6_a2_isInternal H e,
      isKilling8 H e (fun _ => e6_neg_v) (e6Cartan_map H e) fun x hx hall => funext fun i => by
        have hs : ∀ k : Fin 8, k ≠ 5 → k ≠ 6 → k ≠ 7 → x k = 0 := fun k h5 h6 h7 => by simpa [Pi.single_apply] using hall (Pi.single k 1) ⟨by simp [h5.symm, h6.symm], by simp [h6.symm, h7.symm]⟩
        have hy : x 5 + x 6 - x 7 = 0 := by have h := hall (Pi.single 5 1 + Pi.single 6 1 - Pi.single 7 1) ⟨by simp, by simp⟩; rw [Fin.sum_univ_eight] at h; simp at h; linear_combination h
        have hx6 : x 6 = 0 := (mul_eq_zero.mp (by linear_combination hy - hx.1 + hx.2 : (3 : ℂ) * x 6 = 0)).resolve_left (by norm_num)
        fin_cases i <;> first | exact hs _ (by decide) (by decide) (by decide) | (change x 5 = 0; linear_combination hx.1 + hx6) | exact hx6 | (change x 7 = 0; linear_combination hx.2 - hx6),
      isKilling8 H e (fun _ => a2_neg_v) (a2Cartan_map H e) fun x ⟨h0, h1', h2', h3, h4, h567⟩ hall => funext fun i => by
        have h1 := hall (fun j => if j = 5 then 1 else if j = 6 then -1 else 0) (by simp [a2Space]); have h2 := hall (fun j => if j = 6 then 1 else if j = 7 then 1 else 0) (by simp [a2Space])
        rw [Fin.sum_univ_eight] at h1 h2; simp at h1 h2; have hx6 : x 6 = 0 := (mul_eq_zero.mp (by linear_combination h567 - h1 + h2 : (3 : ℂ) * x 6 = 0)).resolve_left (by norm_num)
        fin_cases i <;> first | exact h0 | exact h1' | exact h2' | exact h3 | exact h4 | (change x 5 = 0; linear_combination h1 + hx6) | exact hx6 | (change x 7 = 0; linear_combination h2 - hx6)⟩,
    ⟨hd5, ha3, by rw [← (subD5A3Equiv H e).toLinearEquiv.finrank_eq, Module.finrank_prod, hd5, ha3], hv60, hp64, hn64, by omega, subD5_subA3_comm H e, LieSubalgebra.toSubmodule_injective <| ((d5_a3_isInternal H e).submodule_iSupIndep.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 1)).eq_bot, d5_a3_isInternal H e, isKilling8 H e (fun _ => d5_neg_v) (d5Cartan_map H e) (coordZeroSub_nondeg _), isKilling8 H e (fun _ => a3_neg_v) (a3Cartan_map H e) (coordZeroSub_nondeg _)⟩⟩
end E8Generic

/-! ### 3. Concrete Instantiation Inside Mathlib's `e8LieAlgebra` & Master Summary Theorem -/
section ConcreteE8
def e8Equiv : (e8RootPairing ℂ).Equiv (rootSystem e8Cartan) := RootPairing.GeckConstruction.equivRootSystem (e8Base ℂ)
abbrev e8SubD8 : LieSubalgebra ℂ e8LieAlgebra := subD8 e8Cartan e8Equiv
abbrev e8ModSpin128 : LieSubmodule ℂ e8SubD8 e8LieAlgebra := modSpin128 e8Cartan e8Equiv
abbrev e8SubE6 : LieSubalgebra ℂ e8LieAlgebra := subE6 e8Cartan e8Equiv
abbrev e8SubA2 : LieSubalgebra ℂ e8LieAlgebra := subA2 e8Cartan e8Equiv
abbrev e8ModE6A2Pos : LieSubmodule ℂ (e8SubE6 ⊔ e8SubA2 : LieSubalgebra ℂ e8LieAlgebra) e8LieAlgebra := modE6A2Pos e8Cartan e8Equiv
abbrev e8ModE6A2Neg : LieSubmodule ℂ (e8SubE6 ⊔ e8SubA2 : LieSubalgebra ℂ e8LieAlgebra) e8LieAlgebra := modE6A2Neg e8Cartan e8Equiv
abbrev e8SubE6A2Equiv : (e8SubE6 × e8SubA2) ≃ₗ⁅ℂ⁆ (e8SubE6 ⊔ e8SubA2 : LieSubalgebra ℂ e8LieAlgebra) := subE6A2Equiv e8Cartan e8Equiv
abbrev e8SubD5 : LieSubalgebra ℂ e8LieAlgebra := subD5 e8Cartan e8Equiv
abbrev e8SubA3 : LieSubalgebra ℂ e8LieAlgebra := subA3 e8Cartan e8Equiv
abbrev e8ModD5A3Vec : LieSubmodule ℂ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) e8LieAlgebra := modD5A3Vec e8Cartan e8Equiv
abbrev e8ModD5A3SpinPos : LieSubmodule ℂ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) e8LieAlgebra := modD5A3SpinPos e8Cartan e8Equiv
abbrev e8ModD5A3SpinNeg : LieSubmodule ℂ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) e8LieAlgebra := modD5A3SpinNeg e8Cartan e8Equiv
abbrev e8SubD5A3Equiv : (e8SubD5 × e8SubA3) ≃ₗ⁅ℂ⁆ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) := subD5A3Equiv e8Cartan e8Equiv

/-- **Master `E₈` Concrete Lie-Subalgebra & Adjoint-Module Branching Theorem:** -/
theorem e8_subalgebra_branching_master :
    (Module.finrank ℂ e8SubD8 = 120 ∧ Module.finrank ℂ e8ModSpin128 = 128 ∧ Module.finrank ℂ e8SubD8 + Module.finrank ℂ e8ModSpin128 = Module.finrank ℂ e8LieAlgebra ∧
     IsCompl e8SubD8.toSubmodule e8ModSpin128.toSubmodule ∧ (∀ x ∈ e8ModSpin128, ∀ y ∈ e8ModSpin128, ⁅x, y⁆ ∈ e8SubD8) ∧ IsKilling ℂ e8SubD8) ∧
    (Module.finrank ℂ e8SubE6 = 78 ∧ Module.finrank ℂ e8SubA2 = 8 ∧ Module.finrank ℂ (e8SubE6 ⊔ e8SubA2 : LieSubalgebra ℂ e8LieAlgebra) = 86 ∧
     Module.finrank ℂ e8ModE6A2Pos = 81 ∧ Module.finrank ℂ e8ModE6A2Neg = 81 ∧
     Module.finrank ℂ e8SubE6 + Module.finrank ℂ e8SubA2 + Module.finrank ℂ e8ModE6A2Pos + Module.finrank ℂ e8ModE6A2Neg = Module.finrank ℂ e8LieAlgebra ∧
     (∀ x ∈ e8SubE6, ∀ y ∈ e8SubA2, ⁅x, y⁆ = 0) ∧ e8SubE6 ⊓ e8SubA2 = ⊥ ∧
     DirectSum.IsInternal ![e8SubE6.toSubmodule, e8SubA2.toSubmodule, e8ModE6A2Pos.toSubmodule, e8ModE6A2Neg.toSubmodule] ∧
     IsKilling ℂ e8SubE6 ∧ IsKilling ℂ e8SubA2) ∧
    (Module.finrank ℂ e8SubD5 = 45 ∧ Module.finrank ℂ e8SubA3 = 15 ∧ Module.finrank ℂ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) = 60 ∧
     Module.finrank ℂ e8ModD5A3Vec = 60 ∧ Module.finrank ℂ e8ModD5A3SpinPos = 64 ∧ Module.finrank ℂ e8ModD5A3SpinNeg = 64 ∧
     Module.finrank ℂ e8SubD5 + Module.finrank ℂ e8SubA3 + Module.finrank ℂ e8ModD5A3Vec + Module.finrank ℂ e8ModD5A3SpinPos + Module.finrank ℂ e8ModD5A3SpinNeg = Module.finrank ℂ e8LieAlgebra ∧
     (∀ x ∈ e8SubD5, ∀ y ∈ e8SubA3, ⁅x, y⁆ = 0) ∧ e8SubD5 ⊓ e8SubA3 = ⊥ ∧
     DirectSum.IsInternal ![e8SubD5.toSubmodule, e8SubA3.toSubmodule, e8ModD5A3Vec.toSubmodule, e8ModD5A3SpinPos.toSubmodule, e8ModD5A3SpinNeg.toSubmodule] ∧
     IsKilling ℂ e8SubD5 ∧ IsKilling ℂ e8SubA3) :=
  branching_master_gen e8Cartan e8Equiv

theorem e8SubD8_finrank : Module.finrank ℂ e8SubD8 = 120 := e8_subalgebra_branching_master.1.1
theorem e8ModSpin128_finrank : Module.finrank ℂ e8ModSpin128 = 128 := e8_subalgebra_branching_master.1.2.1
theorem e8_d8_spin128_isCompl : IsCompl e8SubD8.toSubmodule e8ModSpin128.toSubmodule := e8_subalgebra_branching_master.1.2.2.2.1
theorem e8_d8_spin128_z2_grading : ∀ x ∈ e8ModSpin128, ∀ y ∈ e8ModSpin128, ⁅x, y⁆ ∈ e8SubD8 := e8_subalgebra_branching_master.1.2.2.2.2.1
instance e8SubD8_isKilling : IsKilling ℂ e8SubD8 := e8_subalgebra_branching_master.1.2.2.2.2.2
theorem e8SubE6_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule e8Cartan (lift8 e8Cartan e8Equiv isE6RootVec)) = 6 := subE6_cartan_finrank e8Cartan e8Equiv
theorem e8SubA2_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule e8Cartan (lift8 e8Cartan e8Equiv isA2RootVec)) = 2 := subA2_cartan_finrank e8Cartan e8Equiv
theorem e8SubE6_finrank : Module.finrank ℂ e8SubE6 = 78 := e8_subalgebra_branching_master.2.1.1
theorem e8SubA2_finrank : Module.finrank ℂ e8SubA2 = 8 := e8_subalgebra_branching_master.2.1.2.1
theorem e8SubE6A2_finrank : Module.finrank ℂ (e8SubE6 ⊔ e8SubA2 : LieSubalgebra ℂ e8LieAlgebra) = 86 := e8_subalgebra_branching_master.2.1.2.2.1
theorem e8ModE6A2Pos_finrank : Module.finrank ℂ e8ModE6A2Pos = 81 := e8_subalgebra_branching_master.2.1.2.2.2.1
theorem e8ModE6A2Neg_finrank : Module.finrank ℂ e8ModE6A2Neg = 81 := e8_subalgebra_branching_master.2.1.2.2.2.2.1
theorem e8SubE6_e8SubA2_comm : ∀ x ∈ e8SubE6, ∀ y ∈ e8SubA2, ⁅x, y⁆ = 0 := e8_subalgebra_branching_master.2.1.2.2.2.2.2.2.1
theorem e8SubE6_inf_e8SubA2 : e8SubE6 ⊓ e8SubA2 = ⊥ := e8_subalgebra_branching_master.2.1.2.2.2.2.2.2.2.1
theorem e8_e6_a2_isInternal : DirectSum.IsInternal ![e8SubE6.toSubmodule, e8SubA2.toSubmodule, e8ModE6A2Pos.toSubmodule, e8ModE6A2Neg.toSubmodule] := e8_subalgebra_branching_master.2.1.2.2.2.2.2.2.2.2.1
instance e8SubE6_isKilling : IsKilling ℂ e8SubE6 := e8_subalgebra_branching_master.2.1.2.2.2.2.2.2.2.2.2.1
instance e8SubA2_isKilling : IsKilling ℂ e8SubA2 := e8_subalgebra_branching_master.2.1.2.2.2.2.2.2.2.2.2.2
theorem e8SubD5_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule e8Cartan (lift8 e8Cartan e8Equiv isD5RootVec)) = 5 := subD5_cartan_finrank e8Cartan e8Equiv
theorem e8SubA3_cartan_finrank : Module.finrank ℂ (rootCartanSubmodule e8Cartan (lift8 e8Cartan e8Equiv isA3RootVec)) = 3 := subA3_cartan_finrank e8Cartan e8Equiv
theorem e8SubD5_finrank : Module.finrank ℂ e8SubD5 = 45 := e8_subalgebra_branching_master.2.2.1
theorem e8SubA3_finrank : Module.finrank ℂ e8SubA3 = 15 := e8_subalgebra_branching_master.2.2.2.1
theorem e8SubD5A3_finrank : Module.finrank ℂ (e8SubD5 ⊔ e8SubA3 : LieSubalgebra ℂ e8LieAlgebra) = 60 := e8_subalgebra_branching_master.2.2.2.2.1
theorem e8ModD5A3Vec_finrank : Module.finrank ℂ e8ModD5A3Vec = 60 := e8_subalgebra_branching_master.2.2.2.2.2.1
theorem e8ModD5A3SpinPos_finrank : Module.finrank ℂ e8ModD5A3SpinPos = 64 := e8_subalgebra_branching_master.2.2.2.2.2.2.1
theorem e8ModD5A3SpinNeg_finrank : Module.finrank ℂ e8ModD5A3SpinNeg = 64 := e8_subalgebra_branching_master.2.2.2.2.2.2.2.1
theorem e8SubD5_e8SubA3_comm : ∀ x ∈ e8SubD5, ∀ y ∈ e8SubA3, ⁅x, y⁆ = 0 := e8_subalgebra_branching_master.2.2.2.2.2.2.2.2.2.1
theorem e8SubD5_inf_e8SubA3 : e8SubD5 ⊓ e8SubA3 = ⊥ := e8_subalgebra_branching_master.2.2.2.2.2.2.2.2.2.2.1
theorem e8_d5_a3_isInternal : DirectSum.IsInternal ![e8SubD5.toSubmodule, e8SubA3.toSubmodule, e8ModD5A3Vec.toSubmodule, e8ModD5A3SpinPos.toSubmodule, e8ModD5A3SpinNeg.toSubmodule] := e8_subalgebra_branching_master.2.2.2.2.2.2.2.2.2.2.2.1
instance e8SubD5_isKilling : IsKilling ℂ e8SubD5 := e8_subalgebra_branching_master.2.2.2.2.2.2.2.2.2.2.2.2.1
instance e8SubA3_isKilling : IsKilling ℂ e8SubA3 := e8_subalgebra_branching_master.2.2.2.2.2.2.2.2.2.2.2.2.2
end ConcreteE8
end
end EverythingIsALie.Lie.E8SubalgebraBranching
