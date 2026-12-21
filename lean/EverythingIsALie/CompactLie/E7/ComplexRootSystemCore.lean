/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.ComplexWitt133

/-!
# Complex Root System of `𝔢₇(ℂ)`: 126 Roots, Uniform Coroots, and Positive Base `e7PosBase`

Builds on `E7ComplexWitt133` to establish:
1. Weight functionals `e7WtFun` and fundamental-weight lattice embedding `e7LatWt : (Fin 7 → ℤ) → Dual ℂ e7CartanC`.
2. Exact bijection between the 126 roots `CompactE7.e7Roots` and `e7CartanC.root` (`e7MkRoot`,
   `e7Root_eq_mkRoot`, `card_e7Root = 126`).
3. Uniform simply-laced coroot formula
   `IsKilling.coroot (e7MkRoot c hc).1 = e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (c i : ℂ)))`
   and simple coroot pairing `e7LatWt x (IsKilling.coroot (e7SimpleRoot' i).1) = (x i : ℂ)`.
4. Positive base `e7PosBase : (IsKilling.rootSystem e7CartanC).Base` matching `e7SimpleRoot` and
   `e7PosRoots`, together with `weylRho_e7_eq : weylRho e7PosBase = e7LatWt e7Rho`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev e7RootSet : Finset (Fin 7 → ℤ) := CompactE7.e7Roots
local instance instDecEqE7Root : DecidableEq e7CartanC.root := Classical.decEq _

lemma e7PosRoots_subset : ∀ c ∈ e7PosRoots, c ∈ e7RootSet := fun c hc => by
  rw [e7RootSet, ← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ hc

lemma e7Roots_ne_zero (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) : c ≠ 0 := fun h0 => by
  have h4 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 c hc).1
  rw [h0, Matrix.mulVec_zero, dotProduct_zero] at h4; norm_num at h4

lemma e7Roots_dvd2 (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) (j : Fin 7) : (2 : ℤ) ∣ (e7Gram *ᵥ c) j := by
  have hcent : e7CenterCharge c = 0 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 c hc).2
  have h2 : (2 : ℤ) ∣ (c 1 + c 4 + c 6) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (c 1 + c 4 + c 6) 2).mp hcent
  obtain ⟨m, hm⟩ := h2
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e7Gram, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ⟨2 * c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 + 3 * c 4 + 2 * c 5 + c 6, by ring⟩
  · exact ⟨2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 4 * c 4 + 3 * c 5 + c 6 + m, by linarith⟩
  · exact ⟨3 * c 0 + 4 * c 1 + 6 * c 2 + 8 * c 3 + 6 * c 4 + 4 * c 5 + 2 * c 6, by ring⟩
  · exact ⟨4 * c 0 + 6 * c 1 + 8 * c 2 + 12 * c 3 + 9 * c 4 + 6 * c 5 + 3 * c 6, by ring⟩
  · exact ⟨3 * c 0 + 4 * c 1 + 6 * c 2 + 9 * c 3 + 7 * c 4 + 5 * c 5 + 2 * c 6 + m, by linarith⟩
  · exact ⟨2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 5 * c 4 + 4 * c 5 + 2 * c 6, by ring⟩
  · exact ⟨c 0 + c 1 + 2 * c 2 + 3 * c 3 + 2 * c 4 + 2 * c 5 + c 6 + m, by linarith⟩

lemma e7Roots_expand_simple (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    c = ∑ i : Fin 7, ((e7Gram *ᵥ c) i / 2) • e7SimpleRoot i := by
  have h2c : (2 : ℤ) • c = e7Cartan *ᵥ (e7Gram *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, e7Cartan_mul_e7Gram, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext j
  have hj := congrFun h2c j
  have hsym (i : Fin 7) : e7Cartan j i = e7Cartan i j := by fin_cases j <;> fin_cases i <;> decide
  have hrhs : (e7Cartan *ᵥ (e7Gram *ᵥ c)) j = 2 * ∑ i : Fin 7, ((e7Gram *ᵥ c) i / 2) * e7SimpleRoot i j := by
    rw [Finset.mul_sum]
    change ∑ i : Fin 7, e7Cartan j i * (e7Gram *ᵥ c) i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i, e7SimpleRoot, mul_comm (e7Cartan i j), ← mul_assoc, Int.mul_ediv_cancel' (e7Roots_dvd2 c hc i)]
  rw [hrhs] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  linarith

lemma e7Roots_mem_or_neg (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) : c ∈ e7PosRoots ∨ -c ∈ e7PosRoots := by
  rw [e7RootSet, ← e7_root_and_weight_cards.2.2.2.2.1] at hc
  rcases Finset.mem_union.mp hc with hp | hn
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [e7NegRoots, List.mem_toFinset, e7NegRootsList] at hn
    rw [e7PosRoots, List.mem_toFinset, e7PosRootsList]
    rcases List.mem_append.mp hn with h0 | hm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
      refine List.mem_append_left _ (List.mem_map.mpr ⟨-a, ?_, ?_⟩)
      · have hneg6 : ∀ b ∈ e6NegRootsList, -b ∈ e6PosRootsList := by decide
        exact hneg6 a ha
      · exact e7Proj6_chargeQ_injective
          (by ext k; simp [e7Proj6, e7FromE6Q])
          (by have hz : e6CenterCharge a = 0 := (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr (List.mem_filter.mp ha).1)).2
              have hq1 : e7ChargeQ (e7FromE6Q (-a) 0) = 0 := e7ChargeQ_e7FromE6Q (by rw [map_neg, hz]; simp)
              have hq2 : e7ChargeQ (e7FromE6Q a 0) = 0 := e7ChargeQ_e7FromE6Q (by rw [hz]; simp)
              rw [show e7ChargeQ (-e7FromE6Q a 0) = -e7ChargeQ (e7FromE6Q a 0) by simpa using e7ChargeQ_smul (-1) _, hq1, hq2, neg_zero])
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      refine List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, ?_⟩)
      exact e7Proj6_chargeQ_injective
        (by ext k; simp [e7Proj6, e7FromE6Q])
        (by have hz : e6CenterCharge x = 1 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).2
            have hq1 : e7ChargeQ (e7FromE6Q x 2) = 2 := e7ChargeQ_e7FromE6Q (by rw [hz]; decide)
            have hq2 : e7ChargeQ (e7FromE6Q (-x) (-2)) = -2 := e7ChargeQ_e7FromE6Q (by rw [map_neg, hz]; decide)
            rw [show e7ChargeQ (-e7FromE6Q (-x) (-2)) = -e7ChargeQ (e7FromE6Q (-x) (-2)) by simpa using e7ChargeQ_smul (-1) _, hq1, hq2]; ring)

lemma e7PosRoots_height_pos (c : Fin 7 → ℤ) (hc : c ∈ e7PosRoots) :
    0 < ∑ i : Fin 7, (e7Gram *ᵥ c) i / 2 := by
  have hnn : ∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ c) i / 2 := fun i =>
    Int.ediv_nonneg (e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 c hc i) (by norm_num)
  have hne : ∃ j : Fin 7, 0 < (e7Gram *ᵥ c) j / 2 := by
    by_contra hall; push Not at hall
    have hz : e7Gram *ᵥ c = 0 := funext fun i => by
      have h0 : (e7Gram *ᵥ c) i / 2 = 0 := le_antisymm (hall i) (hnn i)
      have := Int.mul_ediv_cancel' (e7Roots_dvd2 c (e7PosRoots_subset c hc) i)
      simp only [Pi.zero_apply]; omega
    have h4 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 c (e7PosRoots_subset c hc)).1
    rw [hz, dotProduct_zero] at h4; norm_num at h4
  obtain ⟨j, hj⟩ := hne
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨j, Finset.mem_univ j, hj⟩

/-! ### 1. Weight Functionals and `E₇` Fundamental-Weight Lattice Embedding `e7LatWt` -/

/-- Weight functional `H(v) ↦ w ⬝ᵥ v` and `E₇` lattice-weight embedding `e7LatWt c`. -/
def e7WtFun (w : Fin 7 → ℂ) : Module.Dual ℂ e7CartanC where
  toFun H := dotProduct w (e7CartanEquiv.symm H)
  map_add' _ _ := by rw [map_add, dotProduct_add]
  map_smul' _ _ := by simp [dotProduct_smul]
def e7LatWt (c : Fin 7 → ℤ) : Module.Dual ℂ e7CartanC := e7WtFun (fun i => (c i : ℂ))

@[simp] lemma e7CartanEquiv_eq_H' (v : Fin 7 → ℂ) : e7CartanEquiv v = e7CartanH' v := rfl
@[simp] lemma e7WtFun_cartanH' (w v : Fin 7 → ℂ) : e7WtFun w (e7CartanH' v) = dotProduct w v := by
  change dotProduct w (e7CartanEquiv.symm (e7CartanEquiv v)) = _; rw [LinearEquiv.symm_apply_apply]
@[simp] lemma e7LatWt_zero : e7LatWt 0 = 0 := LinearMap.ext fun H => by simp [e7LatWt, e7WtFun]
lemma e7WtFun_add (w₁ w₂ : Fin 7 → ℂ) : e7WtFun (w₁ + w₂) = e7WtFun w₁ + e7WtFun w₂ :=
  LinearMap.ext fun H => by simp [e7WtFun, add_dotProduct]
lemma e7WtFun_smul (a : ℂ) (w : Fin 7 → ℂ) : e7WtFun (a • w) = a • e7WtFun w :=
  LinearMap.ext fun H => by simp [e7WtFun, smul_dotProduct]
lemma e7WtFun_injective : Function.Injective e7WtFun := fun w₁ w₂ h => funext fun k => by
  have hk := LinearMap.congr_fun h (e7CartanH' (Pi.single k 1)); simpa [dotProduct_single] using hk
lemma e7LatWt_add (a b : Fin 7 → ℤ) : e7LatWt (a + b) = e7LatWt a + e7LatWt b :=
  LinearMap.ext fun H => by simp [e7LatWt, e7WtFun, dotProduct, Finset.sum_add_distrib, add_mul]
lemma e7LatWt_neg (a : Fin 7 → ℤ) : e7LatWt (-a) = -e7LatWt a :=
  LinearMap.ext fun H => by simp [e7LatWt, e7WtFun, dotProduct, Finset.sum_neg_distrib]
lemma e7LatWt_zsmul (m : ℤ) (a : Fin 7 → ℤ) : e7LatWt (m • a) = (m : ℂ) • e7LatWt a :=
  LinearMap.ext fun H => by simp [e7LatWt, e7WtFun, dotProduct, Finset.mul_sum, mul_assoc]
lemma e7LatWt_smul (n : ℕ) (a : Fin 7 → ℤ) : e7LatWt ((n : ℤ) • a) = n • e7LatWt a := by
  rw [e7LatWt_zsmul]; simp [Nat.cast_smul_eq_nsmul]
lemma e7LatWt_injective : Function.Injective e7LatWt := fun _ _ h => funext fun k =>
  Int.cast_injective (α := ℂ) (congrFun (e7WtFun_injective h) k)

lemma e7Dual_eq_sum_latWt (μ : Module.Dual ℂ e7CartanC) :
    μ = ∑ i : Fin 7, μ (e7CartanH' (Pi.single i 1)) • e7LatWt (Pi.single i 1) := LinearMap.ext fun H => by
  obtain ⟨v, rfl⟩ := e7CartanEquiv.surjective H; rw [e7CartanEquiv_eq_H']
  have hv : v = ∑ i : Fin 7, v i • Pi.single i (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  have hH : e7CartanH' v = ∑ i : Fin 7, v i • e7CartanH' (Pi.single i 1) := by
    change e7CartanEquiv v = _; conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul e7CartanEquiv _ _
  conv_lhs => rw [hH, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, e7LatWt, e7WtFun_cartanH']
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : (fun j => ((Pi.single i (1 : ℤ) : Fin 7 → ℤ) j : ℂ)) ⬝ᵥ v = v i := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, mul_comm]

/-! ### 2. Witt Root Basis, All 126 Roots, Uniform Coroots, and `e7PosBase` -/

/-- The 133 Witt basis vectors of `E7C` (7 Cartan + 126 root vectors). -/
def e7Basis133 (k : Fin 133) : E7C := e7ToVec133C.symm (e7WittU133.col k)

lemma e7Basis133_bracket (H : e7CartanC) (k : Fin 133) :
    ⁅(H : E7C), e7Basis133 k⁆ = e7LatWt (e7Wt133Int k) H • e7Basis133 k := by
  obtain ⟨v, rfl⟩ := e7CartanEquiv.surjective H; rw [e7CartanEquiv_eq_H']; apply e7ToVec133C.injective
  rw [map_smul, ← e7AdMatC_mulVec, e7Basis133, e7ToVec133C.apply_symm_apply]
  have h1 : e7WittU133ᴴ *ᵥ (e7AdMatC (e7CartanH v) *ᵥ e7WittU133.col k) =
      e7LatWt (e7Wt133Int k) (e7CartanH' v) • Pi.single k 1 := by
    have heq : (e7WittU133ᴴ * e7AdMatC (e7CartanH v) * e7WittU133) *ᵥ Pi.single k 1 =
        e7WittU133ᴴ *ᵥ (e7AdMatC (e7CartanH v) *ᵥ e7WittU133.col k) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    rw [← heq, e7StdLie133_cartanH]; funext j; rw [Matrix.mulVec_diagonal]; by_cases hjk : j = k
    · subst hjk; simp [e7LatWt]
    · simp [hjk]
  have h2 := congrArg (e7WittU133 *ᵥ ·) h1
  rwa [Matrix.mulVec_mulVec, e7WittU133_mul_conjTranspose, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h2

lemma e7Basis133_ne_zero (k : Fin 133) : e7Basis133 k ≠ 0 := fun h0 => by
  have hc : e7WittU133.col k = 0 := by have := congrArg e7ToVec133C h0; rwa [e7Basis133, e7ToVec133C.apply_symm_apply, map_zero] at this
  have h1 := congrFun (congrFun e7WittU133_conjTranspose_mul k) k; simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hz : ∑ i : Fin 133, e7WittU133ᴴ k i * e7WittU133 i k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [show e7WittU133 i k = 0 from congrFun hc i, mul_zero]
  rw [hz] at h1; norm_num at h1

lemma e7Basis133_span_top : Submodule.span ℂ (Set.range e7Basis133) = ⊤ := eq_top_iff.mpr fun Z _ => by
  let c : Vec133C := e7WittU133ᴴ *ᵥ e7ToVec133C Z
  have hZ : Z = ∑ k : Fin 133, c k • e7Basis133 k := e7ToVec133C.injective <| by
    rw [map_sum]; simp_rw [map_smul, e7Basis133, e7ToVec133C.apply_symm_apply]
    have h1 : e7WittU133 *ᵥ c = e7ToVec133C Z := by dsimp only [c]; rw [Matrix.mulVec_mulVec, e7WittU133_mul_conjTranspose, Matrix.one_mulVec]
    rw [← h1]; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hZ]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma e7_mem_rootSpace (k : Fin 133) : e7Basis133 k ∈ rootSpace e7CartanC (⇑(e7LatWt (e7Wt133Int k))) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : E7C), e7Basis133 k⁆ - e7LatWt (e7Wt133Int k) H • e7Basis133 k = 0; rw [e7Basis133_bracket, sub_self]⟩

/-- Explicit bijection between the 126 roots `CompactE7.e7Roots` and `e7CartanC.root`. -/
def e7MkRoot (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) : e7CartanC.root :=
  have hmem : c ∈ (Finset.univ.image e7Wt133Int).erase 0 := e7Wt133Int_image_erase_zero.symm ▸ hc
  ⟨⟨⇑(e7LatWt c), fun hbot => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      have hm := hk ▸ e7_mem_rootSpace k; rw [rootSpace, hbot] at hm; exact e7Basis133_ne_zero k (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0; exact (Finset.mem_erase.mp hmem).1 (e7LatWt_injective (LinearMap.ext fun H => by
        rw [e7LatWt_zero, LinearMap.zero_apply]; exact congrFun h0 H))⟩

lemma e7RootSystem_root_mk (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    (IsKilling.rootSystem e7CartanC).root (e7MkRoot c hc) = e7LatWt c := LinearMap.ext fun _ => rfl

theorem e7Root_eq_mkRoot (α : e7CartanC.root) : ∃ (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet), α = e7MkRoot c hc := by
  by_contra hnot; push Not at hnot
  set U := ⨆ (χ : e7CartanC → ℂ) (_ : χ ≠ (α.1 : e7CartanC → ℂ)), genWeightSpace E7C χ
  have hgen (k : Fin 133) : e7Basis133 k ∈ U := by
    have hne : (⇑(e7LatWt (e7Wt133Int k)) : e7CartanC → ℂ) ≠ (α.1 : e7CartanC → ℂ) := fun heq => by
      by_cases h0 : e7Wt133Int k = 0
      · exact LieSubalgebra.isNonZero_coe_root α (by ext H; rw [← heq, h0, e7LatWt_zero]; rfl)
      · have hc : e7Wt133Int k ∈ e7RootSet := e7Wt133Int_mem_roots_of_ne_zero h0
        exact hnot (e7Wt133Int k) hc (Subtype.ext (by ext H; exact (congrFun heq H).symm))
    exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (e7_mem_rootSpace k))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen) (e7Basis133_span_top.symm ▸ Submodule.mem_top)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ e7CartanC E7C (α.1 : e7CartanC → ℂ)
  change Disjoint (genWeightSpace E7C (α.1 : e7CartanC → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

theorem card_e7Root : Fintype.card e7CartanC.root = 126 := by
  let e : {c // c ∈ e7RootSet} ≃ e7CartanC.root := Equiv.ofBijective (fun p => e7MkRoot p.1 p.2)
    ⟨fun p q h => Subtype.ext (e7LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e7CartanC.root => (r.1 : e7CartanC → ℂ)) h) H)),
     fun α => by obtain ⟨c, hc, rfl⟩ := e7Root_eq_mkRoot α; exact ⟨⟨c, hc⟩, rfl⟩⟩
  rw [← Fintype.card_congr e, Fintype.card_coe, e7_root_and_weight_cards.1]

/-- **Exact Uniform Simply-Laced Coroot Formula for ALL 126 Roots of `E7C`:**
`IsKilling.coroot (e7MkRoot c hc) = e7CartanH' ((1/2) • (e7GramCMat *ᵥ c))`. -/
theorem e7_coroot_eq (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    IsKilling.coroot (e7MkRoot c hc).1 = e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (c i : ℂ))) := by
  let gc : Fin 7 → ℂ := e7GramCMat *ᵥ fun i => (c i : ℂ)
  have hinv : (IsKilling.cartanEquivDual e7CartanC).symm (e7MkRoot c hc).1.toLinear = e7CartanH' ((1 / 72 : ℂ) • gc) := by
    apply (IsKilling.cartanEquivDual e7CartanC).injective; rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun H => ?_; obtain ⟨v, rfl⟩ := e7CartanEquiv.surjective H; rw [e7CartanEquiv_eq_H']; symm
    change killingForm ℂ E7C (e7CartanH ((1 / 72 : ℂ) • gc)) (e7CartanH v) = e7LatWt c (e7CartanH' v)
    rw [killingForm_e7CartanH, smul_dotProduct, smul_eq_mul, e7LatWt, e7WtFun_cartanH']
    have hgc : gc ⬝ᵥ (e7CartanCMat *ᵥ v) = (2 : ℂ) * ((fun i => (c i : ℂ)) ⬝ᵥ v) := by
      dsimp only [gc]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show e7CartanCMatᵀ = e7CartanCMat from Matrix.ext fun i j => e7CartanCMat_symm j i,
        Matrix.mulVec_mulVec, e7CartanCMat_mul_gram, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    rw [hgc]; ring
  have hnorm : (fun i => (c i : ℂ)) ⬝ᵥ gc = 4 := by
    have hZ : c ⬝ᵥ (e7Gram *ᵥ c) = 4 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 c hc).1
    have hcast : (fun i => (c i : ℂ)) ⬝ᵥ gc = ((c ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) := by
      simp [gc, e7GramCMat, dotProduct, Matrix.mulVec]
    rw [hcast, hZ]; norm_num
  rw [IsKilling.coroot, hinv]
  change (2 : ℕ) • (e7LatWt c (e7CartanH' ((1 / 72 : ℂ) • gc)))⁻¹ • e7CartanH' ((1 / 72 : ℂ) • gc) = _
  rw [e7LatWt, e7WtFun_cartanH', dotProduct_smul, smul_eq_mul, hnorm]
  rw [show ((1 / 72 : ℂ) * 4)⁻¹ = (18 : ℂ) by norm_num]
  apply Subtype.ext; change (2 : ℕ) • (18 : ℂ) • e7CartanH ((1 / 72 : ℂ) • gc) = e7CartanH ((1 / 2 : ℂ) • gc)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, e7CartanH_smul, e7CartanH_smul, smul_smul]; norm_num

lemma e7_pairing_coroot (x c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    e7LatWt x (IsKilling.coroot (e7MkRoot c hc).1) = ((x ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) / 2 := by
  rw [e7_coroot_eq, e7LatWt, e7WtFun_cartanH', dotProduct_smul, smul_eq_mul]
  have hcast : (fun i => (x i : ℂ)) ⬝ᵥ (e7GramCMat *ᵥ fun i => (c i : ℂ)) = ((x ⬝ᵥ (e7Gram *ᵥ c) : ℤ) : ℂ) := by
    simp [e7GramCMat, dotProduct, Matrix.mulVec]
  rw [hcast]; ring

lemma e7SimpleRoot_mem (i : Fin 7) : e7SimpleRoot i ∈ e7RootSet :=
  CompactE7.e7_mem_roots_of_norm4 (by fin_cases i <;> decide)
def e7SimpleRoot' (i : Fin 7) : e7CartanC.root := e7MkRoot (e7SimpleRoot i) (e7SimpleRoot_mem i)
lemma e7SimpleRoot'_injective : Function.Injective e7SimpleRoot' := fun x y h => by
  have h1 := e7LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e7CartanC.root => (r.1 : e7CartanC → ℂ)) h) H)
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h1 (by decide)

lemma e7SimpleRoot_coroot_eq (i : Fin 7) :
    IsKilling.coroot (e7SimpleRoot' i).1 = e7CartanH' (Pi.single i 1) := by
  rw [e7SimpleRoot', e7_coroot_eq]; congr 1
  funext j
  have h1 : (e7GramCMat *ᵥ fun k => (e7SimpleRoot i k : ℂ)) j = (2 : ℂ) * ((Pi.single i (1 : ℂ) : Fin 7 → ℂ) j) := by
    have hZ : (e7Gram *ᵥ e7SimpleRoot i) j = if j = i then 2 else 0 := by fin_cases i <;> fin_cases j <;> decide
    have hc : (e7GramCMat *ᵥ fun k => (e7SimpleRoot i k : ℂ)) j = (((e7Gram *ᵥ e7SimpleRoot i) j : ℤ) : ℂ) := by
      simp [e7GramCMat, Matrix.mulVec, dotProduct]
    rw [hc, hZ]; by_cases hji : j = i <;> simp [hji]
  simp only [Pi.smul_apply, smul_eq_mul, h1]; ring

lemma e7SimpleRoot_coroot_pairing (x : Fin 7 → ℤ) (i : Fin 7) :
    e7LatWt x (IsKilling.coroot (e7SimpleRoot' i).1) = (x i : ℂ) := by
  rw [e7SimpleRoot_coroot_eq, e7LatWt, e7WtFun_cartanH', dotProduct_single, mul_one]

/-- Standard positive base `{α₀, …, α₆}` of `IsKilling.rootSystem e7CartanC`. -/
def e7PosBase : (IsKilling.rootSystem e7CartanC).Base where
  support := Finset.univ.image e7SimpleRoot'
  linearIndepOn_root := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    let Hi : e7CartanC := e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ Pi.single i 1))
    have h0 := LinearMap.congr_fun hsum Hi; rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    have hpair (j : Fin 7) : e7LatWt (e7SimpleRoot j) Hi = if j = i then 1 else 0 := by
      have hZ : e7SimpleRoot j ⬝ᵥ (e7Gram *ᵥ Pi.single i 1) = if j = i then 2 else 0 := by
        fin_cases j <;> fin_cases i <;> decide
      have hc : (fun k => (e7SimpleRoot j k : ℂ)) ⬝ᵥ (e7GramCMat *ᵥ Pi.single i 1) =
          ((e7SimpleRoot j ⬝ᵥ (e7Gram *ᵥ Pi.single i 1) : ℤ) : ℂ) := by
        simp [e7GramCMat, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [e7LatWt, e7WtFun_cartanH', dotProduct_smul, smul_eq_mul, hc, hZ]; split_ifs <;> norm_num
    have hterm (x : e7CartanC.root) (hx : x ∈ s) : (a x • (IsKilling.rootSystem e7CartanC).root x) Hi =
        if x = e7SimpleRoot' i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hrt : (IsKilling.rootSystem e7CartanC).root (e7SimpleRoot' j) = e7LatWt (e7SimpleRoot j) := LinearMap.ext fun _ => rfl
      rw [LinearMap.smul_apply, smul_eq_mul, hrt, hpair j]
      by_cases hji : j = i; · subst hji; simp
      · simp [hji, show e7SimpleRoot' j ≠ e7SimpleRoot' i from fun h => hji (e7SimpleRoot'_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    have h0 := congrArg (e7LatWt (Pi.single i 1)) hsum; rw [map_sum, map_zero] at h0
    have hterm (x : e7CartanC.root) (hx : x ∈ s) : e7LatWt (Pi.single i 1) (a x • (IsKilling.rootSystem e7CartanC).coroot x) =
        if x = e7SimpleRoot' i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      rw [map_smul, smul_eq_mul]; change a (e7SimpleRoot' j) * e7LatWt (Pi.single i 1) (IsKilling.coroot (e7SimpleRoot' j).1) = _
      rw [e7SimpleRoot_coroot_pairing]
      by_cases hji : j = i; · subst hji; simp
      · simp [Ne.symm hji, show e7SimpleRoot' j ≠ e7SimpleRoot' i from fun h => hji (e7SimpleRoot'_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  root_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e7Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e7CartanC).root '' ↑(Finset.univ.image e7SimpleRoot'))
    have hgen (i : Fin 7) : e7LatWt (e7SimpleRoot i) ∈ S := by
      rw [← e7RootSystem_root_mk _ (e7SimpleRoot_mem i)]; exact AddSubmonoid.subset_closure ⟨e7SimpleRoot' i, by simp, rfl⟩
    have hpos (d : Fin 7 → ℤ) (hd : d ∈ e7PosRoots) : e7LatWt d ∈ S := by
      have hnn (i : Fin 7) : (((e7Gram *ᵥ d) i / 2).toNat : ℤ) = (e7Gram *ᵥ d) i / 2 :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 d hd i) (by norm_num))
      have hdec : d = ∑ i : Fin 7, (((e7Gram *ᵥ d) i / 2).toNat : ℤ) • e7SimpleRoot i := by
        conv_lhs => rw [e7Roots_expand_simple d (e7PosRoots_subset d hd)]
        exact Finset.sum_congr rfl fun i _ => by rw [hnn i]
      rw [hdec, show e7LatWt (∑ i : Fin 7, (((e7Gram *ᵥ d) i / 2).toNat : ℤ) • e7SimpleRoot i) =
          ∑ i : Fin 7, ((e7Gram *ᵥ d) i / 2).toNat • e7LatWt (e7SimpleRoot i) by
        simp only [Fin.sum_univ_seven, e7LatWt_add, e7LatWt_smul]]
      exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) _
    rcases e7Roots_mem_or_neg c hc with hp | hn
    · exact Or.inl (by rw [e7RootSystem_root_mk]; exact hpos c hp)
    · exact Or.inr (by rw [e7RootSystem_root_mk, ← e7LatWt_neg]; exact hpos (-c) hn)
  coroot_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e7Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e7CartanC).coroot '' ↑(Finset.univ.image e7SimpleRoot'))
    have hgen (i : Fin 7) : e7CartanH' (Pi.single i 1) ∈ S := by
      rw [← e7SimpleRoot_coroot_eq i]; exact AddSubmonoid.subset_closure ⟨e7SimpleRoot' i, by simp, rfl⟩
    have hpos (d : Fin 7 → ℤ) (hd : d ∈ e7PosRoots) :
        e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (d i : ℂ))) ∈ S := by
      have hnn (i : Fin 7) : (((e7Gram *ᵥ d) i / 2).toNat : ℤ) = (e7Gram *ᵥ d) i / 2 :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 d hd i) (by norm_num))
      have hvec : (1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (d i : ℂ)) =
          ∑ i : Fin 7, (((e7Gram *ᵥ d) i / 2).toNat : ℂ) • Pi.single i (1 : ℂ) := funext fun j => by
        have hdiv := e7Roots_dvd2 d (e7PosRoots_subset d hd) j
        have hq : (((e7Gram *ᵥ d) j / 2 : ℤ) : ℂ) = ((e7Gram *ᵥ d) j : ℂ) / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv
        have hmc : (e7GramCMat *ᵥ fun i => (d i : ℂ)) j = (((e7Gram *ᵥ d) j : ℤ) : ℂ) := by
          simp [e7GramCMat, Matrix.mulVec, dotProduct]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hmc]
        rw [← Int.cast_natCast, hnn j, hq]; ring
      have hH : e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (d i : ℂ))) =
          ∑ i : Fin 7, ((e7Gram *ᵥ d) i / 2).toNat • e7CartanH' (Pi.single i 1) := by
        change e7CartanEquiv _ = _; rw [hvec, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Nat.cast_smul_eq_nsmul]; rfl
      rw [hH]; exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) _
    rcases e7Roots_mem_or_neg c hc with hp | hn
    · exact Or.inl (by change IsKilling.coroot (e7MkRoot c hc).1 ∈ S; rw [e7_coroot_eq]; exact hpos c hp)
    · refine Or.inr ?_; change -IsKilling.coroot (e7MkRoot c hc).1 ∈ S
      rw [e7_coroot_eq, show -e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => (c i : ℂ))) =
          e7CartanH' ((1 / 2 : ℂ) • (e7GramCMat *ᵥ fun i => ((-c) i : ℂ))) by
        change -e7CartanEquiv _ = e7CartanEquiv _; rw [← map_neg]; congr 1
        funext j; simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]]
      exact hpos (-c) hn

/-- **Half-Sum of Positive Roots of `E7C`:** `weylRho e7PosBase = e7LatWt e7Rho`. -/
theorem weylRho_e7_eq : weylRho e7PosBase = e7LatWt e7Rho := by
  refine e7PosBase.flip.toWeightBasis.ext fun i => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ e7PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem e7CartanC).toLinearMap (weylRho e7PosBase) ((IsKilling.rootSystem e7CartanC).coroot i.1) = _
  rw [weylRho_pairing_simple (b := e7PosBase) hi]
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; rw [← hj]
  change (1 : ℂ) = e7LatWt e7Rho (IsKilling.coroot (e7SimpleRoot' j).1)
  rw [e7SimpleRoot_coroot_pairing]; fin_cases j <;> simp [e7Rho]

lemma e7PosRoots_iff_mem_posRoots (c : Fin 7 → ℤ) (hc : c ∈ e7RootSet) :
    e7MkRoot c hc ∈ posRoots e7PosBase ↔ c ∈ e7PosRoots := by
  have hdec : (IsKilling.rootSystem e7CartanC).root (e7MkRoot c hc) =
      ∑ r ∈ e7PosBase.support, (∑ i : Fin 7, if e7SimpleRoot' i = r then ((e7Gram *ᵥ c) i / 2 : ℤ) else 0) •
        (IsKilling.rootSystem e7CartanC).root r := by
    have hsum : ∑ r ∈ e7PosBase.support, (∑ i : Fin 7, if e7SimpleRoot' i = r then ((e7Gram *ᵥ c) i / 2 : ℤ) else 0) •
        (IsKilling.rootSystem e7CartanC).root r =
        ∑ i : Fin 7, ((e7Gram *ᵥ c) i / 2) • (IsKilling.rootSystem e7CartanC).root (e7SimpleRoot' i) := by
      rw [e7PosBase, Finset.sum_image (fun a _ b _ h => e7SimpleRoot'_injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg (fun h => hij (e7SimpleRoot'_injective h))) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    rw [hsum]; conv_lhs => rw [e7RootSystem_root_mk, e7Roots_expand_simple c hc]
    simp only [Fin.sum_univ_seven, e7LatWt_add, e7LatWt_zsmul, e7SimpleRoot', e7RootSystem_root_mk]
    simp only [Int.cast_smul_eq_zsmul]
  have hsum_ht : e7PosBase.height (e7MkRoot c hc) = ∑ j : Fin 7, (e7Gram *ᵥ c) j / 2 := by
    rw [e7PosBase.height_eq_sum hdec, e7PosBase, Finset.sum_image (fun a _ b _ h => e7SimpleRoot'_injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun i _ hij => if_neg (fun h => hij (e7SimpleRoot'_injective h))) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
  rw [mem_posRoots, RootPairing.Base.isPos_iff, hsum_ht]
  constructor
  · intro hp; rcases e7Roots_mem_or_neg c hc with hpos | hneg
    · exact hpos
    · exfalso; have hpos_neg := e7PosRoots_height_pos (-c) hneg
      have hneg_sum : ∑ j : Fin 7, (e7Gram *ᵥ (-c)) j / 2 = -(∑ j : Fin 7, (e7Gram *ᵥ c) j / 2) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_neg, Pi.neg_apply, Int.neg_ediv_of_dvd (e7Roots_dvd2 c hc j)]
      omega
  · intro hpos; exact e7PosRoots_height_pos c hpos

end
end EverythingIsALie.CompactLie.E7Haar
