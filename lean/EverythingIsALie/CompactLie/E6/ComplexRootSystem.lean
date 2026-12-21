/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.ComplexWitt78
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Root System of `𝔢₆(ℂ)`: 72 Roots, Uniform Coroots, and Positive Base `e6PosBase`

Builds on `E6ComplexWitt78` to establish:
1. Exact bijection between the 72 roots `CompactE6.e6Roots` and `e6CartanC.root` (`e6MkRoot`,
   `e6Root_eq_mkRoot`, `card_e6Root = 72`).
2. Uniform simply-laced coroot formula `IsKilling.coroot (e6MkRoot c hc).1 = e6CartanH' (e6LatVec c)`
   and simple coroot pairing `e6LatWt x (IsKilling.coroot (e6SimpleRoot' i).1) = (x i : ℂ)`.
3. Positive base `e6PosBase : (IsKilling.rootSystem e6CartanC).Base` matching `e6SimpleRoot` and
   `e6PosRoots`, and `weylRho e6PosBase = e6LatWt e6Rho`.
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev e6RootSet : Finset (Fin 6 → ℤ) := CompactE6.e6Roots
local instance instDecEqE6Root : DecidableEq e6CartanC.root := Classical.decEq _

lemma e6PosRoots_subset : ∀ c ∈ e6PosRoots, c ∈ e6RootSet := fun c hc => by
  rw [e6RootSet, ← e6_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ hc
lemma e6Roots_mem_or_neg (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) : c ∈ e6PosRoots ∨ -c ∈ e6PosRoots := by
  have h1 : ∀ d ∈ e6RootsList, d ∈ e6PosRootsList ∨ -d ∈ e6PosRootsList := by decide
  simpa only [e6PosRoots, List.mem_toFinset] using h1 c (List.mem_toFinset.mp hc)
lemma e6Roots_neg_mem (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) : -c ∈ e6RootSet := by
  have h1 : ∀ d ∈ e6RootsList, -d ∈ e6RootsList := by decide
  exact List.mem_toFinset.mpr (h1 c (List.mem_toFinset.mp hc))
lemma e6Roots_ne_zero (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) : c ≠ 0 := by
  have h1 : ∀ d ∈ e6RootsList, d ≠ 0 := by decide
  exact h1 c (List.mem_toFinset.mp hc)
lemma e6Roots_dvd3 (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) (j : Fin 6) : (3 : ℤ) ∣ (e6Gram *ᵥ c) j := by
  have h1 : ∀ d ∈ e6RootsList, ∀ k : Fin 6, (3 : ℤ) ∣ (e6Gram *ᵥ d) k := by decide
  exact h1 c (List.mem_toFinset.mp hc) j

/-! ### 1. Weight Functionals and `E₆` Weight-Lattice Embedding `e6LatWt` -/

/-- Weight functional `H(v) ↦ w ⬝ᵥ v` and `E₆` weight-lattice embedding `e6LatWt c = e6WtFun (e6LatVec c)`. -/
def e6WtFun (w : Fin 6 → ℂ) : Module.Dual ℂ e6CartanC where
  toFun H := dotProduct w (e6CartanEquiv.symm H)
  map_add' _ _ := by rw [map_add, dotProduct_add]
  map_smul' _ _ := by simp [dotProduct_smul]
def e6LatWt (c : Fin 6 → ℤ) : Module.Dual ℂ e6CartanC := e6WtFun (e6LatVec c)

@[simp] lemma e6CartanEquiv_eq_H' (v : Fin 6 → ℂ) : e6CartanEquiv v = e6CartanH' v := rfl
@[simp] lemma e6WtFun_cartanH' (w v : Fin 6 → ℂ) : e6WtFun w (e6CartanH' v) = dotProduct w v := by
  change dotProduct w (e6CartanEquiv.symm (e6CartanEquiv v)) = _; rw [LinearEquiv.symm_apply_apply]
lemma e6LatVec_zero : e6LatVec 0 = 0 := funext fun k => by fin_cases k <;> simp [e6LatVec, e6LatVecR, e6ToU]
@[simp] lemma e6LatWt_zero : e6LatWt 0 = 0 := LinearMap.ext fun H => by simp [e6LatWt, e6LatVec_zero, e6WtFun]
lemma e6LatVec_add (a b : Fin 6 → ℤ) : e6LatVec (a + b) = e6LatVec a + e6LatVec b := funext fun k => by
  fin_cases k <;> (simp [e6LatVec, e6LatVecR, e6ToU]; ring)
lemma e6LatVec_neg (a : Fin 6 → ℤ) : e6LatVec (-a) = -e6LatVec a := funext fun k => by
  fin_cases k <;> (simp [e6LatVec, e6LatVecR, e6ToU]; ring)
lemma e6LatVec_zsmul (m : ℤ) (a : Fin 6 → ℤ) : e6LatVec (m • a) = (m : ℂ) • e6LatVec a := funext fun k => by
  fin_cases k <;> (simp [e6LatVec, e6LatVecR, e6ToU]; ring)
lemma e6WtFun_add (w₁ w₂ : Fin 6 → ℂ) : e6WtFun (w₁ + w₂) = e6WtFun w₁ + e6WtFun w₂ :=
  LinearMap.ext fun H => by simp [e6WtFun, add_dotProduct]
lemma e6WtFun_smul (a : ℂ) (w : Fin 6 → ℂ) : e6WtFun (a • w) = a • e6WtFun w :=
  LinearMap.ext fun H => by simp [e6WtFun, smul_dotProduct]
lemma e6WtFun_injective : Function.Injective e6WtFun := fun w₁ w₂ h => funext fun k => by
  have hk := LinearMap.congr_fun h (e6CartanH' (Pi.single k 1)); simpa [dotProduct_single] using hk
lemma e6LatWt_add (a b : Fin 6 → ℤ) : e6LatWt (a + b) = e6LatWt a + e6LatWt b := by
  rw [e6LatWt, e6LatVec_add, e6WtFun_add]; rfl
lemma e6LatWt_neg (a : Fin 6 → ℤ) : e6LatWt (-a) = -e6LatWt a := LinearMap.ext fun H => by
  simp only [e6LatWt, e6LatVec_neg, e6WtFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, neg_dotProduct]
lemma e6LatWt_zsmul (m : ℤ) (a : Fin 6 → ℤ) : e6LatWt (m • a) = (m : ℂ) • e6LatWt a := by
  rw [e6LatWt, e6LatVec_zsmul, e6WtFun_smul]; rfl
lemma e6LatWt_smul (n : ℕ) (a : Fin 6 → ℤ) : e6LatWt ((n : ℤ) • a) = n • e6LatWt a := by
  rw [e6LatWt_zsmul]; simp [Nat.cast_smul_eq_nsmul]
lemma e6LatWt_injective : Function.Injective e6LatWt := fun a b h => e6ToU_injective <| funext fun k => by
  have hk := congrFun (e6WtFun_injective h) k
  fin_cases k <;> (simp [e6LatVec, e6LatVecR] at hk; exact hk)

private lemma e6CartanH'_expand_simple (v : Fin 6 → ℂ) :
    v = ∑ i : Fin 6, dotProduct (e6LatVec (Pi.single i 1)) v • e6LatVec (e6SimpleRoot i) := by
  have hs3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv3 : (Real.sqrt 3 : ℂ)⁻¹ ^ 2 = (3 : ℂ)⁻¹ := by rw [sq, ← mul_inv, hs3]
  funext k; fin_cases k <;>
    (simp [dotProduct, Fin.sum_univ_six, e6LatVec, e6LatVecR, e6ToU, e6SimpleRoot, e6Cartan, div_eq_mul_inv];
     ring_nf; try simp only [hinv3]; try ring)

lemma e6CartanH'_expand (v : Fin 6 → ℂ) :
    e6CartanH' v = ∑ i : Fin 6, dotProduct (e6LatVec (Pi.single i 1)) v • e6CartanH' (e6LatVec (e6SimpleRoot i)) := by
  change e6CartanEquiv v = ∑ i : Fin 6, _ • e6CartanEquiv (e6LatVec (e6SimpleRoot i))
  conv_lhs => rw [e6CartanH'_expand_simple v, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul e6CartanEquiv _ _

lemma e6Dual_eq_sum_latWt (μ : Module.Dual ℂ e6CartanC) :
    μ = ∑ i : Fin 6, μ (e6CartanH' (e6LatVec (e6SimpleRoot i))) • e6LatWt (Pi.single i 1) := LinearMap.ext fun H => by
  obtain ⟨v, rfl⟩ := e6CartanEquiv.surjective H; rw [e6CartanEquiv_eq_H']
  conv_lhs => rw [e6CartanH'_expand v, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, e6LatWt, e6WtFun_cartanH']
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### 2. Witt Root Basis, All 72 Roots, Uniform Coroots, and `e6PosBase` -/

/-- The 78 Witt basis vectors of `E6C` (6 Cartan + 72 root vectors). -/
def e6Basis78 (k : Fin 78) : E6C := e6ToVec78C.symm (e6WittU78.col k)

lemma e6Basis78_bracket (H : e6CartanC) (k : Fin 78) :
    ⁅(H : E6C), e6Basis78 k⁆ = e6LatWt (e6Wt78Int k) H • e6Basis78 k := by
  obtain ⟨v, rfl⟩ := e6CartanEquiv.surjective H; rw [e6CartanEquiv_eq_H']; apply e6ToVec78C.injective
  rw [map_smul, ← e6AdMatC_mulVec, e6Basis78, e6ToVec78C.apply_symm_apply]
  have h1 : e6WittU78ᴴ *ᵥ (e6AdMatC (e6CartanH v) *ᵥ e6WittU78.col k) =
      e6LatWt (e6Wt78Int k) (e6CartanH' v) • Pi.single k 1 := by
    have heq : e6StdLie78 (e6CartanH v) *ᵥ Pi.single k 1 = e6WittU78ᴴ *ᵥ (e6AdMatC (e6CartanH v) *ᵥ e6WittU78.col k) := by
      rw [e6StdLie78, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    rw [← heq, e6StdLie78_cartanH]; funext j; rw [Matrix.mulVec_diagonal]; by_cases hjk : j = k
    · subst hjk; simp [e6LatWt]
    · simp [hjk]
  have h2 := congrArg (e6WittU78 *ᵥ ·) h1
  rwa [Matrix.mulVec_mulVec, e6WittU78_mul_conjTranspose, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h2

lemma e6Basis78_ne_zero (k : Fin 78) : e6Basis78 k ≠ 0 := fun h0 => by
  have hc : e6WittU78.col k = 0 := by have := congrArg e6ToVec78C h0; rwa [e6Basis78, e6ToVec78C.apply_symm_apply, map_zero] at this
  have h1 := congrFun (congrFun e6WittU78_conjTranspose_mul k) k; simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hz : ∑ i : Fin 78, e6WittU78ᴴ k i * e6WittU78 i k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [show e6WittU78 i k = 0 from congrFun hc i, mul_zero]
  rw [hz] at h1; norm_num at h1

lemma e6Basis78_span_top : Submodule.span ℂ (Set.range e6Basis78) = ⊤ := eq_top_iff.mpr fun Z _ => by
  let c : Vec78C := e6WittU78ᴴ *ᵥ e6ToVec78C Z
  have hZ : Z = ∑ k : Fin 78, c k • e6Basis78 k := e6ToVec78C.injective <| by
    rw [map_sum]; simp_rw [map_smul, e6Basis78, e6ToVec78C.apply_symm_apply]
    have h1 : e6WittU78 *ᵥ c = e6ToVec78C Z := by dsimp only [c]; rw [Matrix.mulVec_mulVec, e6WittU78_mul_conjTranspose, Matrix.one_mulVec]
    rw [← h1]; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hZ]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma e6Wt78Int_image_eq_roots : (Finset.univ.image e6Wt78Int).erase 0 = e6RootSet := by
  let gA : Fin 6 → Fin 6 → ℤ := fun k => e6ToC fun m => e6PairDiff6 e6TriA6 k m / 3
  let gB : Fin 6 → Fin 6 → ℤ := fun k => e6ToC fun m => e6PairDiff6 e6TriB6 k m / 3
  let gC : Fin 6 → Fin 6 → ℤ := fun k => e6ToC fun m => e6PairDiff6 e6TriC6 k m / 3
  let gT : Fin 3 → Fin 3 → Fin 3 → Fin 2 → Fin 6 → ℤ := fun j k l p =>
    e6ToC fun m => ((if p = 0 then (1 : ℤ) else -1) * (e6TriA6 j m + e6TriB6 k m + e6TriC6 l m)) / 3
  have hA : ∀ k : Fin 6, gA k ∈ e6RootsList := by decide
  have hB : ∀ k : Fin 6, gB k ∈ e6RootsList := by decide
  have hC : ∀ k : Fin 6, gC k ∈ e6RootsList := by decide
  have hT : ∀ j k l : Fin 3, ∀ p : Fin 2, gT j k l p ∈ e6RootsList := by decide
  have hcov : ∀ d ∈ e6RootsList, (∃ k : Fin 6, gA k = d) ∨ (∃ k : Fin 6, gB k = d) ∨
      (∃ k : Fin 6, gC k = d) ∨ (∃ j k l : Fin 3, ∃ p : Fin 2, gT j k l p = d) := by decide
  ext c; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, e6RootSet, CompactE6.e6Roots, List.mem_toFinset]
  constructor
  · rintro ⟨hne, idx, rfl⟩; unfold e6Wt78Int e6RootDiff6 at hne ⊢
    cases h : e6Idx78.symm idx with
    | inl _ => exfalso; exact hne (by simp [h]; decide)
    | inr s => cases s with
      | inl k => exact hA k
      | inr s2 => cases s2 with
        | inl k => exact hB k
        | inr s3 => cases s3 with
          | inl k => exact hC k
          | inr p => rcases p with ⟨j, k, l, q⟩; exact hT j k l q
  · intro hc; refine ⟨e6Roots_ne_zero c (List.mem_toFinset.mpr hc), ?_⟩
    rcases hcov c hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨j, k, l, p, rfl⟩
    · exact ⟨e6Idx78 (Sum.inr (Sum.inl k)), by simp [e6Wt78Int, e6RootDiff6, gA]⟩
    · exact ⟨e6Idx78 (Sum.inr (Sum.inr (Sum.inl k))), by simp [e6Wt78Int, e6RootDiff6, gB]⟩
    · exact ⟨e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))), by simp [e6Wt78Int, e6RootDiff6, gC]⟩
    · exact ⟨e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, p))))), by simp [e6Wt78Int, e6RootDiff6, gT]⟩

lemma e6_mem_rootSpace (k : Fin 78) : e6Basis78 k ∈ rootSpace e6CartanC (⇑(e6LatWt (e6Wt78Int k))) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : E6C), e6Basis78 k⁆ - e6LatWt (e6Wt78Int k) H • e6Basis78 k = 0; rw [e6Basis78_bracket, sub_self]⟩

/-- Explicit bijection between the 72 roots `CompactE6.e6Roots` and `e6CartanC.root`. -/
def e6MkRoot (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) : e6CartanC.root :=
  have hmem : c ∈ (Finset.univ.image e6Wt78Int).erase 0 := e6Wt78Int_image_eq_roots.symm ▸ hc
  ⟨⟨⇑(e6LatWt c), fun hbot => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      have hm := hk ▸ e6_mem_rootSpace k; rw [rootSpace, hbot] at hm; exact e6Basis78_ne_zero k (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0; exact (Finset.mem_erase.mp hmem).1 (e6LatWt_injective (LinearMap.ext fun H => by
        rw [e6LatWt_zero, LinearMap.zero_apply]; exact congrFun h0 H))⟩

lemma e6RootSystem_root_mk (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) :
    (IsKilling.rootSystem e6CartanC).root (e6MkRoot c hc) = e6LatWt c := LinearMap.ext fun _ => rfl

theorem e6Root_eq_mkRoot (α : e6CartanC.root) : ∃ (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet), α = e6MkRoot c hc := by
  by_contra hnot; push Not at hnot
  set U := ⨆ (χ : e6CartanC → ℂ) (_ : χ ≠ (α.1 : e6CartanC → ℂ)), genWeightSpace E6C χ
  have hgen (k : Fin 78) : e6Basis78 k ∈ U := by
    have hne : (⇑(e6LatWt (e6Wt78Int k)) : e6CartanC → ℂ) ≠ (α.1 : e6CartanC → ℂ) := fun heq => by
      by_cases h0 : e6Wt78Int k = 0
      · exact LieSubalgebra.isNonZero_coe_root α (by ext H; rw [← heq, h0, e6LatWt_zero]; rfl)
      · have hc : e6Wt78Int k ∈ e6RootSet := e6Wt78Int_image_eq_roots ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        exact hnot (e6Wt78Int k) hc (Subtype.ext (by ext H; exact (congrFun heq H).symm))
    exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (e6_mem_rootSpace k))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen) (e6Basis78_span_top.symm ▸ Submodule.mem_top)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ e6CartanC E6C (α.1 : e6CartanC → ℂ)
  change Disjoint (genWeightSpace E6C (α.1 : e6CartanC → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

theorem card_e6Root : Fintype.card e6CartanC.root = 72 := by
  let e : {c // c ∈ e6RootSet} ≃ e6CartanC.root := Equiv.ofBijective (fun p => e6MkRoot p.1 p.2)
    ⟨fun p q h => Subtype.ext (e6LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e6CartanC.root => (r.1 : e6CartanC → ℂ)) h) H)),
     fun α => by obtain ⟨c, hc, rfl⟩ := e6Root_eq_mkRoot α; exact ⟨⟨c, hc⟩, rfl⟩⟩
  rw [← Fintype.card_congr e, Fintype.card_coe, e6_root_and_weight_cards.1]

/-- **Exact Simply-Laced Coroot Formula for ALL 72 Roots of `E6C`:** `coroot α = H'(e6LatVec α)`. -/
theorem e6_coroot_eq (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) :
    IsKilling.coroot (e6MkRoot c hc).1 = e6CartanH' (e6LatVec c) := by
  have hinv : (IsKilling.cartanEquivDual e6CartanC).symm (e6MkRoot c hc).1.toLinear = e6CartanH' ((1 / 24 : ℂ) • e6LatVec c) := by
    apply (IsKilling.cartanEquivDual e6CartanC).injective; rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun H => ?_; obtain ⟨v, rfl⟩ := e6CartanEquiv.surjective H; rw [e6CartanEquiv_eq_H']; symm
    change killingForm ℂ E6C (e6CartanH ((1 / 24 : ℂ) • e6LatVec c)) (e6CartanH v) = e6LatWt c (e6CartanH' v)
    rw [killingForm_e6CartanH, smul_dotProduct, smul_eq_mul, e6LatWt, e6WtFun_cartanH']; ring
  have hnorm : c ⬝ᵥ (e6Gram *ᵥ c) = 6 := (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 c hc).1
  rw [IsKilling.coroot, hinv]
  change (2 : ℕ) • (e6LatWt c (e6CartanH' ((1 / 24 : ℂ) • e6LatVec c)))⁻¹ • e6CartanH' ((1 / 24 : ℂ) • e6LatVec c) = _
  rw [e6LatWt, e6WtFun_cartanH', dotProduct_smul, smul_eq_mul, dotProduct_e6LatVec, hnorm]
  rw [show ((1 / 24 : ℂ) * (((6 : ℤ) : ℂ) / 3))⁻¹ = (12 : ℂ) by norm_num]
  apply Subtype.ext; change (2 : ℕ) • (12 : ℂ) • e6CartanH ((1 / 24 : ℂ) • e6LatVec c) = e6CartanH (e6LatVec c)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show e6CartanH ((1 / 24 : ℂ) • e6LatVec c) = (1 / 24 : ℂ) • e6CartanH (e6LatVec c) from
    congrArg Subtype.val (map_smul e6CartanEquiv (1 / 24 : ℂ) (e6LatVec c)), smul_smul]; norm_num

lemma e6_pairing_coroot (x c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) :
    e6LatWt x (IsKilling.coroot (e6MkRoot c hc).1) = ((x ⬝ᵥ (e6Gram *ᵥ c) : ℤ) : ℂ) / 3 := by
  rw [e6_coroot_eq, e6LatWt, e6WtFun_cartanH', dotProduct_e6LatVec]

lemma e6SimpleRoot_mem (i : Fin 6) : e6SimpleRoot i ∈ e6RootSet :=
  List.mem_toFinset.mpr (by fin_cases i <;> decide)
def e6SimpleRoot' (i : Fin 6) : e6CartanC.root := e6MkRoot (e6SimpleRoot i) (e6SimpleRoot_mem i)
lemma e6SimpleRoot'_injective : Function.Injective e6SimpleRoot' := fun x y h => by
  have h1 := e6LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e6CartanC.root => (r.1 : e6CartanC → ℂ)) h) H)
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h1 (by decide)

lemma e6SimpleRoot_coroot_pairing (x : Fin 6 → ℤ) (i : Fin 6) :
    e6LatWt x (IsKilling.coroot (e6SimpleRoot' i).1) = (x i : ℂ) := by
  rw [e6SimpleRoot', e6_pairing_coroot]
  have hZ : x ⬝ᵥ (e6Gram *ᵥ e6SimpleRoot i) = 3 * x i := by
    fin_cases i <;> (simp [e6SimpleRoot, e6Cartan, e6Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring)
  rw [hZ]; push_cast; ring

/-- Standard positive base `{α₀, …, α₅}` of `IsKilling.rootSystem e6CartanC`. -/
def e6PosBase : (IsKilling.rootSystem e6CartanC).Base where
  support := Finset.univ.image e6SimpleRoot'
  linearIndepOn_root := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    let Hi : e6CartanC := e6CartanH' (e6LatVec (Pi.single i 1))
    have h0 := LinearMap.congr_fun hsum Hi; rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    have hpair (j : Fin 6) : e6LatWt (e6SimpleRoot j) Hi = if j = i then 1 else 0 := by
      have hZ : e6SimpleRoot j ⬝ᵥ (e6Gram *ᵥ Pi.single i 1) = if j = i then 3 else 0 := by
        fin_cases j <;> fin_cases i <;> decide
      rw [e6LatWt, e6WtFun_cartanH', dotProduct_e6LatVec, hZ]; split_ifs <;> norm_num
    have hterm (x : e6CartanC.root) (hx : x ∈ s) : (a x • (IsKilling.rootSystem e6CartanC).root x) Hi =
        if x = e6SimpleRoot' i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hrt : (IsKilling.rootSystem e6CartanC).root (e6SimpleRoot' j) = e6LatWt (e6SimpleRoot j) := LinearMap.ext fun _ => rfl
      rw [LinearMap.smul_apply, smul_eq_mul, hrt, hpair j]
      by_cases hji : j = i; · subst hji; simp
      · simp [hji, show e6SimpleRoot' j ≠ e6SimpleRoot' i from fun h => hji (e6SimpleRoot'_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    have h0 := congrArg (e6LatWt (Pi.single i 1)) hsum; rw [map_sum, map_zero] at h0
    have hterm (x : e6CartanC.root) (hx : x ∈ s) : e6LatWt (Pi.single i 1) (a x • (IsKilling.rootSystem e6CartanC).coroot x) =
        if x = e6SimpleRoot' i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      rw [map_smul, smul_eq_mul]; change a (e6SimpleRoot' j) * e6LatWt (Pi.single i 1) (IsKilling.coroot (e6SimpleRoot' j).1) = _
      rw [e6SimpleRoot_coroot_pairing]
      by_cases hji : j = i; · subst hji; simp
      · simp [Ne.symm hji, show e6SimpleRoot' j ≠ e6SimpleRoot' i from fun h => hji (e6SimpleRoot'_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  root_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e6Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e6CartanC).root '' ↑(Finset.univ.image e6SimpleRoot'))
    have hgen (i : Fin 6) : e6LatWt (e6SimpleRoot i) ∈ S := by
      rw [← e6RootSystem_root_mk _ (e6SimpleRoot_mem i)]; exact AddSubmonoid.subset_closure ⟨e6SimpleRoot' i, by simp, rfl⟩
    have hpos (d : Fin 6 → ℤ) (hd : d ∈ e6PosRoots) : e6LatWt d ∈ S := by
      have hex : ∃ n : Fin 6 → ℕ, d = ∑ i : Fin 6, (n i : ℤ) • e6SimpleRoot i := by
        refine ⟨fun i => ((e6Gram *ᵥ d) i / 3).toNat, ?_⟩; revert d hd
        have : ∀ x ∈ e6PosRootsList, x = ∑ i : Fin 6, (((e6Gram *ᵥ x) i / 3).toNat : ℤ) • e6SimpleRoot i := by decide
        exact fun x hx => this x (List.mem_toFinset.mp hx)
      obtain ⟨n, rfl⟩ := hex
      rw [show e6LatWt (∑ i : Fin 6, (n i : ℤ) • e6SimpleRoot i) = ∑ i : Fin 6, n i • e6LatWt (e6SimpleRoot i) by
        simp only [Fin.sum_univ_six, e6LatWt_add, e6LatWt_smul]]
      exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) (n i)
    rcases e6Roots_mem_or_neg c hc with hp | hn
    · exact Or.inl (by rw [e6RootSystem_root_mk]; exact hpos c hp)
    · exact Or.inr (by rw [e6RootSystem_root_mk, ← e6LatWt_neg]; exact hpos (-c) hn)
  coroot_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e6Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e6CartanC).coroot '' ↑(Finset.univ.image e6SimpleRoot'))
    have hgen (i : Fin 6) : e6CartanH' (e6LatVec (e6SimpleRoot i)) ∈ S := by
      rw [← e6_coroot_eq _ (e6SimpleRoot_mem i)]; exact AddSubmonoid.subset_closure ⟨e6SimpleRoot' i, by simp, rfl⟩
    have hpos (d : Fin 6 → ℤ) (hd : d ∈ e6PosRoots) : e6CartanH' (e6LatVec d) ∈ S := by
      have hdec : d = ∑ i : Fin 6, (((e6Gram *ᵥ d) i / 3).toNat : ℤ) • e6SimpleRoot i :=
        (show ∀ x ∈ e6PosRootsList, x = ∑ i : Fin 6, (((e6Gram *ᵥ x) i / 3).toNat : ℤ) • e6SimpleRoot i by decide) d (List.mem_toFinset.mp hd)
      have hvec : e6LatVec d = ∑ i : Fin 6, (((e6Gram *ᵥ d) i / 3).toNat : ℂ) • e6LatVec (e6SimpleRoot i) := by
        conv_lhs => rw [hdec]
        simp only [Fin.sum_univ_six, e6LatVec_add, e6LatVec_zsmul, Int.cast_natCast]
      have hH : e6CartanH' (e6LatVec d) = ∑ i : Fin 6, ((e6Gram *ᵥ d) i / 3).toNat • e6CartanH' (e6LatVec (e6SimpleRoot i)) := by
        change e6CartanEquiv (e6LatVec d) = _; rw [hvec, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Nat.cast_smul_eq_nsmul]; rfl
      rw [hH]; exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) _
    rcases e6Roots_mem_or_neg c hc with hp | hn
    · exact Or.inl (by change IsKilling.coroot (e6MkRoot c hc).1 ∈ S; rw [e6_coroot_eq]; exact hpos c hp)
    · refine Or.inr ?_; change -IsKilling.coroot (e6MkRoot c hc).1 ∈ S
      rw [e6_coroot_eq, show -e6CartanH' (e6LatVec c) = e6CartanH' (e6LatVec (-c)) by
        change -e6CartanEquiv (e6LatVec c) = e6CartanEquiv (e6LatVec (-c)); rw [e6LatVec_neg, map_neg]]
      exact hpos (-c) hn

/-- **Half-Sum of Positive Roots of `E6C`:** `weylRho e6PosBase = e6LatWt e6Rho`. -/
theorem weylRho_e6_eq : weylRho e6PosBase = e6LatWt e6Rho := by
  refine e6PosBase.flip.toWeightBasis.ext fun i => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ e6PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem e6CartanC).toLinearMap (weylRho e6PosBase) ((IsKilling.rootSystem e6CartanC).coroot i.1) = _
  rw [weylRho_pairing_simple (b := e6PosBase) hi]
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; rw [← hj]
  change (1 : ℂ) = e6LatWt e6Rho (IsKilling.coroot (e6SimpleRoot' j).1)
  rw [e6SimpleRoot_coroot_pairing]; fin_cases j <;> simp [e6Rho]

lemma e6PosRoots_iff_mem_posRoots (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) :
    e6MkRoot c hc ∈ posRoots e6PosBase ↔ c ∈ e6PosRoots := by
  have hht : ∀ d ∈ e6PosRootsList, 0 < ∑ i : Fin 6, (e6Gram *ᵥ d) i / 3 := by decide
  have hZ_all : ∀ d ∈ e6RootsList, d = ∑ i : Fin 6, ((e6Gram *ᵥ d) i / 3) • e6SimpleRoot i := by decide
  have hdec : (IsKilling.rootSystem e6CartanC).root (e6MkRoot c hc) =
      ∑ r ∈ e6PosBase.support, (∑ i : Fin 6, if e6SimpleRoot' i = r then ((e6Gram *ᵥ c) i / 3 : ℤ) else 0) •
        (IsKilling.rootSystem e6CartanC).root r := by
    have hsum : ∑ r ∈ e6PosBase.support, (∑ i : Fin 6, if e6SimpleRoot' i = r then ((e6Gram *ᵥ c) i / 3 : ℤ) else 0) •
        (IsKilling.rootSystem e6CartanC).root r =
        ∑ i : Fin 6, ((e6Gram *ᵥ c) i / 3) • (IsKilling.rootSystem e6CartanC).root (e6SimpleRoot' i) := by
      rw [e6PosBase, Finset.sum_image (fun a _ b _ h => e6SimpleRoot'_injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg (fun h => hij (e6SimpleRoot'_injective h))) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    rw [hsum]; conv_lhs => rw [e6RootSystem_root_mk, hZ_all c (List.mem_toFinset.mp hc)]
    simp only [Fin.sum_univ_six, e6LatWt_add, e6LatWt_zsmul, e6SimpleRoot', e6RootSystem_root_mk]
    simp only [Int.cast_smul_eq_zsmul]
  have hsum_ht : e6PosBase.height (e6MkRoot c hc) = ∑ j : Fin 6, (e6Gram *ᵥ c) j / 3 := by
    rw [e6PosBase.height_eq_sum hdec, e6PosBase, Finset.sum_image (fun a _ b _ h => e6SimpleRoot'_injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun i _ hij => if_neg (fun h => hij (e6SimpleRoot'_injective h))) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
  rw [mem_posRoots, RootPairing.Base.isPos_iff, hsum_ht]
  constructor
  · intro hp; rcases e6Roots_mem_or_neg c hc with hpos | hneg
    · exact hpos
    · exfalso; have hpos_neg := hht (-c) (List.mem_toFinset.mp hneg)
      have hneg_sum : ∑ j : Fin 6, (e6Gram *ᵥ (-c)) j / 3 = -(∑ j : Fin 6, (e6Gram *ᵥ c) j / 3) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_neg, Pi.neg_apply, Int.neg_ediv_of_dvd (e6Roots_dvd3 c hc j)]
      omega
  · intro hpos; exact hht c (List.mem_toFinset.mp hpos)

end
end EverythingIsALie.CompactLie.E6Haar
