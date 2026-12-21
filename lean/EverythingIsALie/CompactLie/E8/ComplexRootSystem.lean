/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.ComplexWitt248
import EverythingIsALie.CompactLie.E8.AllWeightChars

/-!
# Complex Root System of `𝔢₈(ℂ)`: 240 Roots/Coroots, `W(E₈)`, and Weyl Character Bridge

Builds on `E8ComplexWitt248` and `CompactE8AllWeightChars` to establish:
1. Exact bijection between the 240 Bourbaki roots `CompactE8.e8Roots` and `e8CartanC.root`,
   uniform coroot formula `IsKilling.coroot (e8MkRoot c hc).1 = e8CartanH' (e8LatVec c)` via
   `killingForm_e8CartanH`, positive base `e8PosBase` matching `e8SimpleRoot` / `e8PosRoots`,
   and `weylRho e8PosBase = e8LatWt e8Rho`.
2. Exact Weyl group isomorphism `e8WeylGroupEquiv : E8Weyl ≃* (IsKilling.rootSystem e8CartanC).weylGroup`
   matching the weight action and `weylSign = e8WeylSign`.
3. Universal `ComplexWeylCharacterTheorem` bridge: for EVERY finite-dimensional irreducible
   `E8C`-module `M` of highest weight `e8LatWt (e8DomWeight lam)`,
   `evalE8Torus θ (formalChar e8CartanC M) = e8WeylChar lam θ` and
   `(finrank ℂ M : ℂ) = e8WeylChar lam 0`.
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie
open EverythingIsALie.Lie.E8AdjointRepBridge EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.CompactLie.E8Group hiding E8C
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

local instance instDecEqE8Root : DecidableEq e8CartanC.root := Classical.decEq _

/-! ### 1. All 240 Roots, Uniform Coroots, Positive Base `e8PosBase`, and `weylRho` -/

private lemma e8Wt248_eq_latVec (idx : Fin 248) : (fun k => (e8Wt248 idx k : ℂ)) = e8LatVec (e8Wt248Int idx) := by
  have hroot (α : E8Root) : (fun i => (halfVec ℝ α.1 i : ℂ)) = e8LatVec (e8Cartan *ᵥ e8CoordsZ α.1) := funext fun i => by
    have hg : e8Gram *ᵥ (e8Cartan *ᵥ e8CoordsZ α.1) = e8CoordsZ α.1 := by
      rw [Matrix.mulVec_mulVec, e8Gram_mul_e8Cartan, Matrix.one_mulVec]
    have hd := congrFun (e8_decomp_Z α.2.1) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hd
    simp only [e8LatVec, hg, halfVec, hd, Int.cast_sum, Int.cast_mul, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e8Wt248, e8Wt248Int]
  cases e8IdxEquiv248.symm idx with
  | inl _ => funext k; simp
  | inr p => cases p with
    | inl r => exact hroot r.1
    | inr r => rw [e8LatVec_neg, ← hroot r.1]; funext k; simp

/-- The 248 Witt basis vectors of `E8C` (8 Cartan + 240 root vectors). -/
def e8Basis248 (k : Fin 248) : E8C := e8ToVec248C.symm (e8WittU248.col k)

lemma e8Basis248_bracket (H : e8CartanC) (k : Fin 248) :
    ⁅(H : E8C), e8Basis248 k⁆ = e8LatWt (e8Wt248Int k) H • e8Basis248 k := by
  obtain ⟨v, rfl⟩ := e8CartanEquiv.surjective H; rw [e8CartanEquiv_eq_H']; apply e8ToVec248C.injective
  rw [map_smul, ← e8C_mulVec_toVec248C, e8Basis248, e8ToVec248C.apply_symm_apply]
  have h1 : e8WittU248ᴴ *ᵥ ((e8CartanH v).1 *ᵥ e8WittU248.col k) = e8LatWt (e8Wt248Int k) (e8CartanH' v) • Pi.single k 1 := by
    have heq : e8StdLie248 (e8CartanH v) *ᵥ Pi.single k 1 = e8WittU248ᴴ *ᵥ ((e8CartanH v).1 *ᵥ e8WittU248.col k) := by
      rw [e8StdLie248, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    rw [← heq, e8StdLie248_cartanH]; funext j; rw [Matrix.mulVec_diagonal]; by_cases hjk : j = k
    · subst hjk; simp [e8LatWt, e8Wt248_eq_latVec]
    · simp [hjk]
  have h2 := congrArg (e8WittU248 *ᵥ ·) h1
  rwa [Matrix.mulVec_mulVec, e8WittU248_mul_conjTranspose, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h2

lemma e8Basis248_ne_zero (k : Fin 248) : e8Basis248 k ≠ 0 := fun h0 => by
  have hc : e8WittU248.col k = 0 := by have := congrArg e8ToVec248C h0; rwa [e8Basis248, e8ToVec248C.apply_symm_apply, map_zero] at this
  have h1 := congrFun (congrFun e8WittU248_conjTranspose_mul k) k
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hz : ∑ i : Fin 248, e8WittU248ᴴ k i * e8WittU248 i k = 0 := Finset.sum_eq_zero fun i _ => by rw [show e8WittU248 i k = 0 from congrFun hc i, mul_zero]
  rw [hz] at h1; norm_num at h1

lemma e8Basis248_span_top : Submodule.span ℂ (Set.range e8Basis248) = ⊤ := eq_top_iff.mpr fun Z _ => by
  let c : Vec248C := e8WittU248ᴴ *ᵥ e8ToVec248C Z
  have hZ : Z = ∑ k : Fin 248, c k • e8Basis248 k := e8ToVec248C.injective <| by
    rw [map_sum]; simp_rw [map_smul, e8Basis248, e8ToVec248C.apply_symm_apply]
    have h1 : e8WittU248 *ᵥ c = e8ToVec248C Z := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, e8WittU248_mul_conjTranspose, Matrix.one_mulVec]
    rw [← h1]; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hZ]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma e8Wt248Int_image_eq_roots : (Finset.univ.image e8Wt248Int).erase 0 = CompactE8.e8Roots := by
  let toWt : E8Root → Fin 8 → ℤ := fun α => e8Cartan *ᵥ e8CoordsZ α.1
  have hmem (α : E8Root) : toWt α ∈ CompactE8.e8Roots := by
    rw [← e8_mem_roots_of_norm2, Matrix.mulVec_mulVec, e8Gram_mul_e8Cartan, Matrix.one_mulVec,
      dotProduct_comm, e8CoordsZ_cartan_dot, rootDot_self]
  have hinj : Function.Injective toWt := fun α β h => Subtype.ext <| by
    have hc : e8CoordsZ α.1 = e8CoordsZ β.1 := by
      simpa [toWt, Matrix.mulVec_mulVec, e8Gram_mul_e8Cartan] using congrArg (e8Gram *ᵥ ·) h
    rw [e8_decomp_Z α.2.1, e8_decomp_Z β.2.1, hc]
  have hsurj : Function.Surjective (fun α : E8Root => (⟨toWt α, hmem α⟩ : {c // c ∈ CompactE8.e8Roots})) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), by rw [e8Roots_card, Fintype.card_coe, CompactE8.card_e8Roots]⟩).2
  ext c; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, idx, rfl⟩; unfold e8Wt248Int at hne ⊢
    cases h : e8IdxEquiv248.symm idx with
    | inl _ => simp [h] at hne
    | inr p => cases p with
      | inl r => exact hmem r.1
      | inr r =>
        dsimp only
        have heq : -(e8Cartan *ᵥ e8CoordsZ r.1.1) = toWt (negE8Root r.1) := by
          simp only [toWt, negE8Root_val, e8CoordsZ_neg r.1.2.1, Matrix.mulVec_neg]
        rw [heq]; exact hmem (negE8Root r.1)
  · intro hc
    have hne : c ≠ 0 := fun h0 => by
      have hn := (e8_mem_roots_of_norm2 c).mpr hc; rw [h0, zero_dotProduct] at hn; norm_num at hn
    obtain ⟨α, hα⟩ := hsurj ⟨c, hc⟩
    have hα' : toWt α = c := congrArg Subtype.val hα
    refine ⟨hne, ?_⟩
    by_cases hp : isPosE8Root α
    · exact ⟨e8IdxEquiv248 (Sum.inr (Sum.inl ⟨α, hp⟩)), by simp [e8Wt248Int, ← hα', toWt]⟩
    · refine ⟨e8IdxEquiv248 (Sum.inr (Sum.inr ⟨negE8Root α, isPosE8Root_neg_of_not hp⟩)), ?_⟩
      simp only [e8Wt248Int, Equiv.symm_apply_apply, negE8Root_val, e8CoordsZ_neg α.2.1, Matrix.mulVec_neg, neg_neg]
      exact hα'

lemma e8_mem_rootSpace (k : Fin 248) : e8Basis248 k ∈ rootSpace e8CartanC (⇑(e8LatWt (e8Wt248Int k))) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : E8C), e8Basis248 k⁆ - e8LatWt (e8Wt248Int k) H • e8Basis248 k = 0
    rw [e8Basis248_bracket, sub_self]⟩

/-- Explicit bijection between the 240 Bourbaki roots `CompactE8.e8Roots` and `e8CartanC.root`. -/
def e8MkRoot (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) : e8CartanC.root :=
  have hmem : c ∈ (Finset.univ.image e8Wt248Int).erase 0 := e8Wt248Int_image_eq_roots.symm ▸ hc
  have hne0 : c ≠ 0 := (Finset.mem_erase.mp hmem).1
  ⟨⟨⇑(e8LatWt c), fun hbot => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      have hm := hk ▸ e8_mem_rootSpace k; rw [rootSpace, hbot] at hm; exact e8Basis248_ne_zero k (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0; exact hne0 (e8LatWt_injective (LinearMap.ext fun H => by rw [e8LatWt_zero, LinearMap.zero_apply]; exact congrFun h0 H))⟩

private lemma e8RootSystem_root_mk (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) :
    (IsKilling.rootSystem e8CartanC).root (e8MkRoot c hc) = e8LatWt c := LinearMap.ext fun _ => rfl

theorem e8Root_eq_mkRoot (α : e8CartanC.root) : ∃ (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots), α = e8MkRoot c hc := by
  by_contra hnot; push Not at hnot
  set U := ⨆ (χ : e8CartanC → ℂ) (_ : χ ≠ (α.1 : e8CartanC → ℂ)), genWeightSpace E8C χ
  have hgen (k : Fin 248) : e8Basis248 k ∈ U := by
    have hne : (⇑(e8LatWt (e8Wt248Int k)) : e8CartanC → ℂ) ≠ (α.1 : e8CartanC → ℂ) := fun heq => by
      by_cases h0 : e8Wt248Int k = 0
      · exact LieSubalgebra.isNonZero_coe_root α (by ext H; rw [← heq, h0, e8LatWt_zero]; rfl)
      · have hc : e8Wt248Int k ∈ CompactE8.e8Roots := e8Wt248Int_image_eq_roots ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        exact hnot (e8Wt248Int k) hc (Subtype.ext (by ext H; exact (congrFun heq H).symm))
    exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (e8_mem_rootSpace k))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen) (e8Basis248_span_top.symm ▸ Submodule.mem_top)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ e8CartanC E8C (α.1 : e8CartanC → ℂ)
  change Disjoint (genWeightSpace E8C (α.1 : e8CartanC → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

/-- Exact root count of `E8C`: `Fintype.card e8CartanC.root = 240`. -/
theorem card_e8CartanC_root : Fintype.card e8CartanC.root = 240 := by
  have hbij : Function.Bijective (fun x : {c // c ∈ CompactE8.e8Roots} => e8MkRoot x.1 x.2) :=
    ⟨fun x y h => Subtype.ext <| e8LatWt_injective <| LinearMap.ext fun H =>
        congrFun (congrArg (fun r : e8CartanC.root => (r.1 : e8CartanC → ℂ)) h) H,
     fun α => by obtain ⟨c, hc, rfl⟩ := e8Root_eq_mkRoot α; exact ⟨⟨c, hc⟩, rfl⟩⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ hbij), Fintype.card_coe, CompactE8.card_e8Roots]

/-- **Exact Uniform Coroot Formula for ALL 240 Roots of `E8C`:** `α∨ = e8CartanH' (e8LatVec α)`. -/
theorem e8_coroot_eq (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) :
    IsKilling.coroot (e8MkRoot c hc).1 = e8CartanH' (e8LatVec c) := by
  have hinv : (IsKilling.cartanEquivDual e8CartanC).symm (e8MkRoot c hc).1.toLinear = e8CartanH' ((1 / 60 : ℂ) • e8LatVec c) := by
    apply (IsKilling.cartanEquivDual e8CartanC).injective; rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun H => ?_; obtain ⟨v, rfl⟩ := e8CartanEquiv.surjective H; rw [e8CartanEquiv_eq_H']; symm
    change killingForm ℂ E8C (e8CartanH ((1 / 60 : ℂ) • e8LatVec c)) (e8CartanH v) = e8LatWt c (e8CartanH' v)
    rw [killingForm_e8CartanH, smul_dotProduct, smul_eq_mul, e8LatWt, e8WtFun_cartanH']; ring
  have hnorm : e8Inner c c = 2 := (e8_mem_roots_of_norm2 c).mpr hc
  rw [IsKilling.coroot, hinv]
  change (2 : ℕ) • (e8LatWt c (e8CartanH' ((1 / 60 : ℂ) • e8LatVec c)))⁻¹ • e8CartanH' ((1 / 60 : ℂ) • e8LatVec c) = _
  rw [e8LatWt, e8WtFun_cartanH', dotProduct_smul, smul_eq_mul, e8LatVec_dot, hnorm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  apply Subtype.ext; change _ • e8CartanH ((1 / 60 : ℂ) • e8LatVec c) = e8CartanH (e8LatVec c)
  rw [e8CartanH_smul, smul_smul]; norm_num

lemma e8_pairing_coroot (x c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) :
    e8LatWt x (IsKilling.coroot (e8MkRoot c hc).1) = (e8Inner x c : ℂ) := by
  rw [e8_coroot_eq, e8LatWt, e8WtFun_cartanH', e8LatVec_dot]

lemma e8SimpleRoot_mem (i : Fin 8) : e8SimpleRoot i ∈ CompactE8.e8Roots := by
  rw [← e8_root_partition_and_positivity.2.2.2.2.1]; exact Finset.mem_union_left _ (e8Refl_posRoots i).2.2.1

def e8SimpleRootC (i : Fin 8) : e8CartanC.root := e8MkRoot (e8SimpleRoot i) (e8SimpleRoot_mem i)

lemma e8SimpleRootC_injective : Function.Injective e8SimpleRootC := fun x y h => by
  have h1 := e8LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e8CartanC.root => (r.1 : e8CartanC → ℂ)) h) H)
  have h2 := congrArg (e8Gram *ᵥ ·) h1
  rw [e8Gram_mulVec_simpleRoot, e8Gram_mulVec_simpleRoot] at h2
  by_contra hne
  have := congrFun h2 x; simp [hne] at this

lemma e8SimpleRootC_coroot_pairing (x : Fin 8 → ℤ) (i : Fin 8) :
    e8LatWt x (IsKilling.coroot (e8SimpleRootC i).1) = (x i : ℂ) := by
  rw [e8SimpleRootC, e8_pairing_coroot, e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one]

private lemma e8_decomp_simpleRoots (c : Fin 8 → ℤ) :
    c = ∑ k : Fin 8, (e8Gram *ᵥ c) k • e8SimpleRoot k := funext fun j => by
  have hm := congrFun (congrArg (· *ᵥ c) e8Cartan_mul_e8Gram) j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hm
  simpa [e8SimpleRoot, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, e8Cartan_symm j] using hm.symm

/-- Standard positive base `{α₀, …, α₇}` of `IsKilling.rootSystem e8CartanC`. -/
def e8PosBase : (IsKilling.rootSystem e8CartanC).Base where
  support := Finset.univ.image e8SimpleRootC
  linearIndepOn_root := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    let Hi : e8CartanC := e8CartanH' (e8LatVec (e8FundWeight i))
    have h0 := LinearMap.congr_fun hsum Hi; rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    have hterm (x : e8CartanC.root) (hx : x ∈ s) :
        (a x • (IsKilling.rootSystem e8CartanC).root x) Hi = if x = e8SimpleRootC i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hrt : (IsKilling.rootSystem e8CartanC).root (e8SimpleRootC j) = e8LatWt (e8SimpleRoot j) := LinearMap.ext fun _ => rfl
      dsimp only [Hi]
      rw [LinearMap.smul_apply, smul_eq_mul, hrt, e8LatWt, e8WtFun_cartanH', e8LatVec_dot,
        e8Inner_comm, e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one, e8FundWeight, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, show e8SimpleRootC j ≠ e8SimpleRootC i from fun h => hji (e8SimpleRootC_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    have h0 := congrArg (e8LatWt (e8FundWeight i)) hsum; rw [map_sum, map_zero] at h0
    have hterm (x : e8CartanC.root) (hx : x ∈ s) :
        e8LatWt (e8FundWeight i) (a x • (IsKilling.rootSystem e8CartanC).coroot x) = if x = e8SimpleRootC i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      rw [map_smul, smul_eq_mul]; change a (e8SimpleRootC j) * e8LatWt (e8FundWeight i) (IsKilling.coroot (e8SimpleRootC j).1) = _
      rw [e8SimpleRootC_coroot_pairing, e8FundWeight, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, show e8SimpleRootC j ≠ e8SimpleRootC i from fun h => hji (e8SimpleRootC_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  root_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e8Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e8CartanC).root '' ↑(Finset.univ.image e8SimpleRootC))
    have hgen (i : Fin 8) : e8LatWt (e8SimpleRoot i) ∈ S := by
      rw [← e8RootSystem_root_mk _ (e8SimpleRoot_mem i)]; exact AddSubmonoid.subset_closure ⟨e8SimpleRootC i, by simp, rfl⟩
    have hpos (d : Fin 8 → ℤ) (hge : ∀ k : Fin 8, 0 ≤ (e8Gram *ᵥ d) k) : e8LatWt d ∈ S := by
      let n : Fin 8 → ℕ := fun k => ((e8Gram *ᵥ d) k).toNat
      have hd : d = ∑ k : Fin 8, (n k : ℤ) • e8SimpleRoot k := by
        conv_lhs => rw [e8_decomp_simpleRoots d]
        exact Finset.sum_congr rfl fun k _ => by rw [show ((n k : ℕ) : ℤ) = (e8Gram *ᵥ d) k from Int.toNat_of_nonneg (hge k)]
      rw [hd, show e8LatWt (∑ k : Fin 8, (n k : ℤ) • e8SimpleRoot k) = ∑ k : Fin 8, n k • e8LatWt (e8SimpleRoot k) by
        simp only [Fin.sum_univ_eight, e8LatWt_add, e8LatWt_smul]]
      exact AddSubmonoid.sum_mem S fun k _ => AddSubmonoid.nsmul_mem S (hgen k) (n k)
    rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hc
    rcases Finset.mem_union.mp hc with hp | hn
    · exact Or.inl (by rw [e8RootSystem_root_mk]; exact hpos c (e8_root_partition_and_positivity.2.2.2.2.2.2.1 c hp))
    · refine Or.inr ?_
      rw [e8RootSystem_root_mk, ← e8LatWt_neg]
      exact hpos (-c) fun k => by
        have hle := e8_root_partition_and_positivity.2.2.2.2.2.2.2 c hn k
        rw [Matrix.mulVec_neg, Pi.neg_apply]; omega
  coroot_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := e8Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem e8CartanC).coroot '' ↑(Finset.univ.image e8SimpleRootC))
    have hgen (i : Fin 8) : e8CartanH' (e8LatVec (e8SimpleRoot i)) ∈ S := by
      rw [← e8_coroot_eq _ (e8SimpleRoot_mem i)]; exact AddSubmonoid.subset_closure ⟨e8SimpleRootC i, by simp, rfl⟩
    have hpos (d : Fin 8 → ℤ) (hge : ∀ k : Fin 8, 0 ≤ (e8Gram *ᵥ d) k) : e8CartanH' (e8LatVec d) ∈ S := by
      let n : Fin 8 → ℕ := fun k => ((e8Gram *ᵥ d) k).toNat
      have hd : d = ∑ k : Fin 8, (n k : ℤ) • e8SimpleRoot k := by
        conv_lhs => rw [e8_decomp_simpleRoots d]
        exact Finset.sum_congr rfl fun k _ => by rw [show ((n k : ℕ) : ℤ) = (e8Gram *ᵥ d) k from Int.toNat_of_nonneg (hge k)]
      have hlin : e8CartanH' (e8LatVec d) = ∑ k : Fin 8, n k • e8CartanH' (e8LatVec (e8SimpleRoot k)) := by
        apply Subtype.ext; rw [hd]; simp only [Fin.sum_univ_eight, e8LatVec_add, e8LatVec_zsmul, e8CartanH'_coe,
          e8CartanH_add, e8CartanH_smul]
        simp [Nat.cast_smul_eq_nsmul]
      rw [hlin]; exact AddSubmonoid.sum_mem S fun k _ => AddSubmonoid.nsmul_mem S (hgen k) (n k)
    change IsKilling.coroot (e8MkRoot c hc).1 ∈ S ∨ -IsKilling.coroot (e8MkRoot c hc).1 ∈ S
    rw [e8_coroot_eq]
    rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hc
    rcases Finset.mem_union.mp hc with hp | hn
    · exact Or.inl (hpos c (e8_root_partition_and_positivity.2.2.2.2.2.2.1 c hp))
    · refine Or.inr ?_
      have hneg : -e8CartanH' (e8LatVec c) = e8CartanH' (e8LatVec (-c)) := Subtype.ext <| by
        simp only [NegMemClass.coe_neg, e8CartanH'_coe, e8LatVec_neg,
          show -e8LatVec c = (-1 : ℂ) • e8LatVec c by simp, e8CartanH_smul]; simp
      rw [hneg]; exact hpos (-c) fun k => by
        have hle := e8_root_partition_and_positivity.2.2.2.2.2.2.2 c hn k
        rw [Matrix.mulVec_neg, Pi.neg_apply]; omega

/-- **Half-Sum of Positive Roots of `E8C`:** `weylRho e8PosBase = e8LatWt e8Rho`. -/
theorem weylRho_e8_eq : weylRho e8PosBase = e8LatWt e8Rho := by
  refine e8PosBase.flip.toWeightBasis.ext fun i => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ e8PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem e8CartanC).toLinearMap (weylRho e8PosBase) ((IsKilling.rootSystem e8CartanC).coroot i.1) = _
  rw [weylRho_pairing_simple (b := e8PosBase) hi]
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; rw [← hj]
  change (1 : ℂ) = e8LatWt e8Rho (IsKilling.coroot (e8SimpleRootC j).1)
  rw [e8SimpleRootC_coroot_pairing]; fin_cases j <;> simp [e8Rho]

/-! ### 2. Weyl Group Isomorphism `E8Weyl ≃* weylGroup` and `ComplexWeylCharacterTheorem` Bridge -/

private abbrev e8WG := (IsKilling.rootSystem e8CartanC).weylGroup

private lemma e8WG_ext {g₁ g₂ : e8WG} (h : ∀ x : Fin 8 → ℤ, g₁ • e8LatWt x = g₂ • e8LatWt x) : g₁ = g₂ :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem e8CartanC) <| LinearEquiv.ext fun μ => by
    rw [e8Dual_eq_sum_latWt μ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul]; exact congrArg (_ • ·) (h _)

private lemma e8WG_ofIdx_smul (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) (x : Fin 8 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e8CartanC) (e8MkRoot c hc)) • e8LatWt x =
      e8LatWt x - e8LatWt x (IsKilling.coroot (e8MkRoot c hc).1) • e8LatWt c := LinearMap.ext fun _ => rfl

private lemma e8SimpleRefl_wg_smul (i : Fin 8) (x : Fin 8 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e8CartanC) (e8SimpleRootC i)) • e8LatWt x = e8LatWt (e8Refl i • x) := by
  rw [e8SimpleRootC, e8WG_ofIdx_smul, ← e8SimpleRootC, e8SimpleRootC_coroot_pairing, e8Refl_mulVec]
  simp only [sub_eq_add_neg, e8LatWt_add, e8LatWt_neg, e8LatWt_zsmul]

private def e8ReflRootMat (c : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - c i * (e8Gram *ᵥ c) j

private lemma e8ReflRootMat_mulVec (c x : Fin 8 → ℤ) :
    e8ReflRootMat c *ᵥ x = x - e8Inner x c • c := funext fun i => by
  simp only [e8ReflRootMat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e8Inner]
  congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma e8ReflRootMat_orth (c : Fin 8 → ℤ) (hc : c ∈ CompactE8.e8Roots) :
    (e8ReflRootMat c)ᵀ * e8Gram * e8ReflRootMat c = e8Gram := by
  have hnorm : e8Inner c c = 2 := (e8_mem_roots_of_norm2 c).mpr hc
  have hnegR (a b : Fin 8 → ℤ) : e8Inner a (-b) = -e8Inner a b := by rw [e8Inner_comm, e8Inner_neg_left, e8Inner_comm]
  have hsmulR (k : ℤ) (a b : Fin 8 → ℤ) : e8Inner a (k • b) = k * e8Inner a b := by rw [e8Inner_comm, e8Inner_smul_left, e8Inner_comm]
  have hinner (x y : Fin 8 → ℤ) : e8Inner (e8ReflRootMat c *ᵥ x) (e8ReflRootMat c *ᵥ y) = e8Inner x y := by
    rw [e8ReflRootMat_mulVec, e8ReflRootMat_mulVec, sub_eq_add_neg, sub_eq_add_neg,
      e8Inner_add_left, e8Inner_add_right, e8Inner_add_right, e8Inner_neg_left, e8Inner_neg_left,
      hnegR, hnegR, e8Inner_smul_left, e8Inner_smul_left, hsmulR, hsmulR, e8Inner_comm c y, hnorm]; ring
  ext i j
  have h := hinner (Pi.single i 1) (Pi.single j 1)
  simp only [e8Inner] at h
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single] using h

private lemma e8_weylGroup_equiv_aux {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (lat : (Fin 8 → ℤ) → M) (hlat_inj : Function.Injective lat)
    (hext : ∀ (g₁ g₂ : P.weylGroup), (∀ x : Fin 8 → ℤ, g₁ • lat x = g₂ • lat x) → g₁ = g₂)
    (hgen : ∀ i : Fin 8, ∃ g : P.weylGroup, ∀ x : Fin 8 → ℤ, g • lat x = lat (e8Refl i • x))
    (hrefl : ∀ α : ι, ∃ w : E8Weyl, ∀ x : Fin 8 → ℤ, (weylGroup.ofIdx P α) • lat x = lat (w • x)) :
    ∃ e : E8Weyl ≃* P.weylGroup, ∀ (w : E8Weyl) (c : Fin 8 → ℤ), (e w) • lat c = lat (w • c) := by
  have hw_ex (w : E8Weyl) : ∃ g : P.weylGroup, ∀ x : Fin 8 → ℤ, g • lat x = lat (w • x) := by
    let S : Subgroup E8Weyl :=
      { carrier := {u | ∃ g : P.weylGroup, ∀ x : Fin 8 → ℤ, g • lat x = lat (u • x)}
        one_mem' := ⟨1, fun x => by rw [one_smul, one_smul]⟩
        mul_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun x => by rw [mul_smul, mul_smul, h₂, h₁]⟩
        inv_mem' := fun {u} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by have h := hg (u⁻¹ • x); rw [smul_inv_smul] at h; rw [← h, inv_smul_smul]⟩ }
    have hle : (⊤ : Subgroup E8Weyl) ≤ S := by
      rw [← e8Weyl_generated_by_simple_refls, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hgen i
    exact hle (Subgroup.mem_top w)
  have hg_ex (g : P.weylGroup) : ∃ w : E8Weyl, ∀ x : Fin 8 → ℤ, g • lat x = lat (w • x) := by
    rcases g with ⟨g, hg⟩
    induction hg using RootPairing.weylGroup.induction with
    | mem α => exact hrefl α
    | one => exact ⟨1, fun x => by change (1 : P.weylGroup) • lat x = lat ((1 : E8Weyl) • x); rw [one_smul, one_smul]⟩
    | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, fun x => by change (⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ : P.weylGroup) • lat x = _; rw [mul_smul, mul_smul, hw₂, hw₁]⟩
  have hweyl_ext {w₁ w₂ : E8Weyl} (h : ∀ x : Fin 8 → ℤ, lat (w₁ • x) = lat (w₂ • x)) : w₁ = w₂ :=
    E8Weyl.ext <| Matrix.ext_of_mulVec_single fun j => hlat_inj (h (Pi.single j 1))
  let f : E8Weyl →* P.weylGroup :=
    { toFun := fun w => (hw_ex w).choose
      map_one' := hext _ _ fun x => by rw [(hw_ex 1).choose_spec, one_smul, one_smul]
      map_mul' := fun u v => hext _ _ fun x => by
        rw [(hw_ex (u * v)).choose_spec, mul_smul, mul_smul, (hw_ex v).choose_spec, (hw_ex u).choose_spec] }
  have hf (w : E8Weyl) (x : Fin 8 → ℤ) : f w • lat x = lat (w • x) := (hw_ex w).choose_spec x
  refine ⟨MulEquiv.ofBijective f
    ⟨fun u v h => hweyl_ext fun x => by rw [← hf u, ← hf v, h],
     fun g => by obtain ⟨w, hw⟩ := hg_ex g; exact ⟨w, hext _ _ fun x => (hf w x).trans (hw x).symm⟩⟩,
    hf⟩

private lemma e8Refl_exists_weyl (α : e8CartanC.root) :
    ∃ w : E8Weyl, ∀ x : Fin 8 → ℤ, (weylGroup.ofIdx (IsKilling.rootSystem e8CartanC) α) • e8LatWt x = e8LatWt (w • x) := by
  obtain ⟨c, hc, rfl⟩ := e8Root_eq_mkRoot α
  refine ⟨⟨e8ReflRootMat c, e8ReflRootMat_orth c hc⟩, fun x => ?_⟩
  rw [e8WG_ofIdx_smul, e8_pairing_coroot]
  change _ = e8LatWt (e8ReflRootMat c *ᵥ x)
  rw [e8ReflRootMat_mulVec]; simp only [sub_eq_add_neg, e8LatWt_add, e8LatWt_neg, e8LatWt_zsmul]

private lemma e8WeylGroupEquiv_exists :
    ∃ e : E8Weyl ≃* e8WG, ∀ (w : E8Weyl) (c : Fin 8 → ℤ), (e w) • e8LatWt c = e8LatWt (w • c) :=
  e8_weylGroup_equiv_aux (IsKilling.rootSystem e8CartanC) e8LatWt e8LatWt_injective
    (fun _ _ h => e8WG_ext h) (fun i => ⟨weylGroup.ofIdx _ (e8SimpleRootC i), e8SimpleRefl_wg_smul i⟩) e8Refl_exists_weyl

/-- **Exact Weyl Group Isomorphism:** `E8Weyl ≃* (IsKilling.rootSystem e8CartanC).weylGroup`. -/
def e8WeylGroupEquiv : E8Weyl ≃* e8WG := e8WeylGroupEquiv_exists.choose

lemma e8WeylGroupEquiv_smul (w : E8Weyl) (c : Fin 8 → ℤ) : (e8WeylGroupEquiv w) • e8LatWt c = e8LatWt (w • c) :=
  e8WeylGroupEquiv_exists.choose_spec w c

lemma e8WeylGroupEquiv_sign (w : E8Weyl) :
    weylSign (IsKilling.rootSystem e8CartanC) (e8WeylGroupEquiv w) = (e8WeylSign w : ℤ) := by
  have hw : w ∈ Subgroup.closure (Set.range e8Refl) := by rw [e8Weyl_generated_by_simple_refls]; trivial
  have hsign1 : weylSign (IsKilling.rootSystem e8CartanC) 1 = 1 := by
    unfold weylSign
    rw [show LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem e8CartanC) (1 : e8WG).1).toLinearMap = 1 from LinearMap.det_id]
    norm_num
  have hgen (i : Fin 8) : e8WeylGroupEquiv (e8Refl i) = weylGroup.ofIdx (IsKilling.rootSystem e8CartanC) (e8SimpleRootC i) :=
    e8WG_ext fun x => (e8WeylGroupEquiv_smul (e8Refl i) x).trans (e8SimpleRefl_wg_smul i x).symm
  refine Subgroup.closure_induction (p := fun u _ => weylSign (IsKilling.rootSystem e8CartanC) (e8WeylGroupEquiv u) = (e8WeylSign u : ℤ))
    (by rintro _ ⟨i, rfl⟩; rw [hgen i, weylSign_ofIdx, e8Refl_sign]; simp)
    (by rw [map_one, hsign1, map_one]; simp)
    (fun a b _ _ ha hb => by rw [map_mul, weylSign_mul, ha, hb, map_mul, Units.val_mul])
    (fun a _ ha => by
      have h1 : weylSign (IsKilling.rootSystem e8CartanC) (e8WeylGroupEquiv a) * weylSign (IsKilling.rootSystem e8CartanC) (e8WeylGroupEquiv a⁻¹) = 1 := by
        rw [← weylSign_mul, ← map_mul, mul_inv_cancel, map_one, hsign1]
      have h2 : (e8WeylSign a : ℤ) * (e8WeylSign a⁻¹ : ℤ) = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      rw [ha] at h1; rcases Int.units_eq_one_or (e8WeylSign a) with hs | hs <;> simp [hs] at h1 h2 ⊢ <;> omega) hw

/-- Torus evaluation ring homomorphism `evalE8Torus θ : ℤ[h*] →ₐ[ℤ] ℂ`. -/
def e8TorusLie (θ : Fin 8 → ℝ) : e8CartanC := Complex.I • e8CartanH' (fun i => (e8AngleFromCartan θ i : ℂ))
def evalE8Torus (θ : Fin 8 → ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ e8CartanC) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ e8CartanC)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (e8TorusLie θ)),
      map_one' := by simp, map_mul' := fun _ _ => by simp [Complex.exp_add] }

lemma evalE8Torus_single (θ : Fin 8 → ℝ) (μ : Module.Dual ℂ e8CartanC) (c : ℤ) :
    evalE8Torus θ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (e8TorusLie θ)) := by simp [evalE8Torus]

lemma evalE8Torus_latWt (θ : Fin 8 → ℝ) (c : Fin 8 → ℤ) :
    Complex.exp (e8LatWt c (e8TorusLie θ)) = torusChar 8 c θ := by
  have htc : torusChar 8 c θ = Complex.exp ((((∑ i : Fin 8, (c i : ℝ) * θ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
  have hdot : dotProduct (e8LatVec c) (fun i => (e8AngleFromCartan θ i : ℂ)) = ∑ i : Fin 8, (c i : ℂ) * (θ i : ℂ) := by
    have hs (k : Fin 8) : dotProduct (halfVec ℂ (e8SimpleVec k)) (fun i => (e8AngleFromCartan θ i : ℂ)) =
        ∑ m : Fin 8, (e8Cartan k m : ℂ) * (θ m : ℂ) := by
      have hr := congrFun (e8SimpleRootPair_angleFromCartan θ) k
      have hrC : ((dotProduct (halfVec ℝ (e8SimpleVec k)) (e8AngleFromCartan θ) : ℝ) : ℂ) =
          (((e8CartanR *ᵥ θ) k : ℝ) : ℂ) := congrArg Complex.ofReal hr
      simpa only [dotProduct, halfVec, e8CartanR, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hrC
    have h1 : dotProduct (e8LatVec c) (fun i => (e8AngleFromCartan θ i : ℂ)) =
        ∑ k : Fin 8, ((e8Gram *ᵥ c) k : ℂ) * dotProduct (halfVec ℂ (e8SimpleVec k)) (fun i => (e8AngleFromCartan θ i : ℂ)) := by
      simp only [e8LatVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; simp_rw [hs, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hgc : ∑ k : Fin 8, ((e8Gram *ᵥ c) k : ℂ) * (e8Cartan k m : ℂ) = (c m : ℂ) := by
      have hz : ∑ k : Fin 8, (e8Gram *ᵥ c) k * e8Cartan k m = c m := by
        have hm := congrFun (congrArg (· *ᵥ c) e8Cartan_mul_e8Gram) m
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hm
        simpa [Matrix.mulVec, dotProduct, e8Cartan_symm m, mul_comm] using hm
      exact_mod_cast hz
    rw [← hgc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [htc]; congr 1
  simp only [e8TorusLie, map_smul, e8LatWt, e8WtFun_cartanH', smul_eq_mul, hdot,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- **Universal `E₈` Complex Weyl Character & Dimension Bridge:** for EVERY finite-dimensional
irreducible `E8C`-module `M` of dominant highest weight `e8LatWt (e8DomWeight lam)`,
`evalE8Torus θ (formalChar e8CartanC M) = e8WeylChar lam θ` and `(finrank ℂ M : ℂ) = e8WeylChar lam 0`. -/
theorem e8_irred_formalChar_eq_weylChar {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule E8C M] [LieModule ℂ E8C M] [LieModule.IsIrreducible ℂ E8C M]
    {lam : Fin 8 → ℕ} {v : M} (hv : IsHighestWeightVector e8PosBase v (e8LatWt (e8DomWeight lam))) :
    (∀ θ : Fin 8 → ℝ, evalE8Torus θ (formalChar e8CartanC M) = e8WeylChar lam θ) ∧
    (Module.finrank ℂ M : ℂ) = e8WeylChar lam 0 := by
  have : Finite e8WG := finite_weylGroup_charZero (H := e8CartanC)
  let _ : Fintype e8WG := Fintype.ofFinite _
  have hW := (charZero_weyl_character_formula e8PosBase hv).1
  have hevalAlt (s : Fin 8 → ℤ) (θ : Fin 8 → ℝ) :
      evalE8Torus θ (WeylDimension.weylAlt (IsKilling.rootSystem e8CartanC) (e8LatWt s)) = e8WeylAlt s θ := by
    unfold WeylDimension.weylAlt; rw [map_sum]; symm; unfold e8WeylAlt weylAlt
    refine Fintype.sum_equiv e8WeylGroupEquiv.toEquiv _ _ fun w => ?_
    change ((e8WeylSign w : ℤ) : ℂ) * torusChar 8 (w • s) θ =
      evalE8Torus θ (weylSign (IsKilling.rootSystem e8CartanC) (e8WeylGroupEquiv w) • AddMonoidAlgebra.single ((e8WeylGroupEquiv w) • e8LatWt s) 1)
    rw [e8WeylGroupEquiv_sign, e8WeylGroupEquiv_smul, map_zsmul, evalE8Torus_single, zsmul_eq_mul, Int.cast_one, one_mul, evalE8Torus_latWt]
  have hsum (θ : Fin 8 → ℝ) : evalE8Torus θ (formalChar e8CartanC M) =
      ∑ μ ∈ (formalChar e8CartanC M).coeff.support, ((formalChar e8CartanC M).coeff μ : ℂ) * Complex.exp (μ (e8TorusLie θ)) := by
    rw [evalE8Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun μ _ => by simp [zsmul_eq_mul]
  have hcont_eval : Continuous fun θ : Fin 8 → ℝ => evalE8Torus θ (formalChar e8CartanC M) := by
    simp_rw [hsum]; refine continuous_finsetSum _ fun μ _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
    have hlin (θ : Fin 8 → ℝ) : μ (e8TorusLie θ) =
        ∑ j : Fin 8, (θ j : ℂ) * (Complex.I * μ (e8CartanH' (halfVec ℂ (e8SimpleVec j)))) := by
      have hang : (fun i => (e8AngleFromCartan θ i : ℂ)) = ∑ j : Fin 8, (θ j : ℂ) • halfVec ℂ (e8SimpleVec j) := funext fun i => by
        simp only [e8AngleFromCartan, halfVec, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e8TorusLie, map_smul, hang]
      change Complex.I * μ (e8CartanEquiv (∑ j : Fin 8, (θ j : ℂ) • halfVec ℂ (e8SimpleVec j))) = _
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [map_smul, map_smul, smul_eq_mul, e8CartanEquiv_eq_H']; ring
    simp_rw [hlin]
    exact continuous_finsetSum _ fun j _ => (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
  have hθ (θ : Fin 8 → ℝ) : evalE8Torus θ (formalChar e8CartanC M) = e8WeylChar lam θ :=
    eq_of_e8WeylDenom_mul_eq hcont_eval (e8WeylChar_props lam).1 (fun φ => by
      have hev := congrArg (evalE8Torus φ) hW
      rw [map_mul, weylRho_e8_eq, ← e8LatWt_add, add_comm (e8DomWeight lam) e8Rho, hevalAlt, hevalAlt] at hev
      have hden : e8WeylDenom φ = e8WeylAlt e8Rho φ := rfl
      rw [hden, hev, ← (e8WeylChar_props lam).2.2.2.2 φ, mul_comm, hden]) θ
  refine ⟨hθ, ?_⟩
  have h0 := hθ 0
  have hev0 : evalE8Torus 0 (formalChar e8CartanC M) = (Module.finrank ℂ M : ℂ) := by
    have ht0 : e8TorusLie 0 = 0 := by
      rw [e8TorusLie, show (fun i => (e8AngleFromCartan 0 i : ℂ)) = 0 from funext fun _ => by simp [e8AngleFromCartan_zero],
        show e8CartanH' 0 = 0 from map_zero e8CartanEquiv, smul_zero]
    rw [hsum 0]; simp only [ht0, map_zero, Complex.exp_zero, mul_one]
    have hs : ∑ μ ∈ (formalChar e8CartanC M).coeff.support, ((formalChar e8CartanC M).coeff μ : ℂ) =
        (((formalChar e8CartanC M).coeff.sum fun _ c => c : ℤ) : ℂ) := by simp [Finsupp.sum]
    rw [hs, formalChar_sum_eq_finrank e8CartanC M]; simp
  rwa [hev0] at h0

/-- Non-vacuity check: `E8C` has dimension `248`, `240` roots, `8` simple roots in `e8PosBase`,
and exact adjoint character dimension `248`. -/
theorem e8_complex_root_system_sanity :
    Module.finrank ℂ E8C = 248 ∧ Fintype.card e8CartanC.root = 240 ∧
    e8PosBase.support.card = 8 ∧ e8WeylChar e8AdjFundWt 0 = 248 :=
  ⟨finrank_E8C, card_e8CartanC_root, by
    change (Finset.univ.image e8SimpleRootC).card = 8
    rw [Finset.card_image_of_injective _ e8SimpleRootC_injective, Finset.card_fin],
   (e8_char248_sq_and_dims 0).1.2.1⟩

end
end EverythingIsALie.CompactLie.E8Haar
