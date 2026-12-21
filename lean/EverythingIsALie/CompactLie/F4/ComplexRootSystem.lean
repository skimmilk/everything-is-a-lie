/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.ComplexWitt52
import EverythingIsALie.CompactLie.F4.AllWeightChars

/-!
# Complex Root System of `𝔣₄(ℂ)`: 48 Roots/Coroots, `W(F₄)`, and Weyl Character Bridge

Builds on `F4ComplexWitt52` and `CompactF4AllWeightChars` to establish:
1. Exact bijection between the 48 Hurwitz-lattice roots `CompactF4Chars.f4Roots` and `f4CartanC.root`,
   uniform coroot formula `IsKilling.coroot` via `killingForm_f4CartanH`, positive base `f4PosBase`
   matching `f4SimpleRoots`/`f4PosRoots`, and `weylRho f4PosBase = f4LatWt f4Rho`.
2. Exact Weyl group isomorphism `f4WeylGroupEquiv : F4Weyl ≃* (IsKilling.rootSystem f4CartanC).weylGroup`
   matching action on weights and `weylSign = f4WeylSign`.
3. Universal `ComplexWeylCharacterTheorem` bridge: for EVERY finite-dimensional irreducible
   `F4C`-module `M` of highest weight `f4LatWt (f4DomWeight lam)`, `evalF4Torus ψ (formalChar M) =
   f4WeylChar lam (f4SO8ToTorus ψ)` and `(finrank ℂ M : ℂ) = f4WeylChar lam 0`.
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.CompactLie.F4Weyl EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

private def f4RootSet : Finset (Fin 4 → ℤ) := f4PosRoots ∪ f4PosRoots.image Neg.neg
local instance instDecEqF4Root : DecidableEq f4CartanC.root := Classical.decEq _

private lemma f4PosRoots_subset_rootSet : ∀ d ∈ f4PosRoots, d ∈ f4RootSet := fun _ hd => Finset.mem_union_left _ hd
private lemma f4RootSet_neg_mem : ∀ c ∈ f4RootSet, -c ∈ f4RootSet := fun c hc => by
  rcases Finset.mem_union.mp hc with hp | hn
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn; rw [neg_neg]; exact Finset.mem_union_left _ hd
private lemma f4RootSet_mem_or_neg (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) : c ∈ f4PosRoots ∨ -c ∈ f4PosRoots := by
  rcases Finset.mem_union.mp hc with hp | hn
  · exact Or.inl hp
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn; rw [neg_neg]; exact Or.inr hd

/-! ### 1. Weight Functionals, All 48 Roots, Uniform Coroots, and `f4PosBase` -/

/-- Weight functional `H(v) ↦ w ⬝ᵥ v` and Hurwitz-lattice embedding `f4LatWt c = f4WtFun (f4ToU c / 2)`. -/
def f4WtFun (w : Fin 4 → ℂ) : Module.Dual ℂ f4CartanC where
  toFun H := dotProduct w (f4CartanEquiv.symm H)
  map_add' _ _ := by rw [map_add, dotProduct_add]
  map_smul' _ _ := by simp [dotProduct_smul]
def f4LatVec (c : Fin 4 → ℤ) : Fin 4 → ℂ := fun k => (f4ToU c k : ℂ) / 2
def f4LatWt (c : Fin 4 → ℤ) : Module.Dual ℂ f4CartanC := f4WtFun (f4LatVec c)

@[simp] lemma f4CartanEquiv_eq_H' (v : Fin 4 → ℂ) : f4CartanEquiv v = f4CartanH' v := rfl
@[simp] lemma f4WtFun_cartanH' (w v : Fin 4 → ℂ) : f4WtFun w (f4CartanH' v) = dotProduct w v := by
  change dotProduct w (f4CartanEquiv.symm (f4CartanEquiv v)) = _; rw [LinearEquiv.symm_apply_apply]
@[simp] lemma f4LatVec_zero : f4LatVec 0 = 0 := funext fun k => by fin_cases k <;> simp [f4LatVec, f4ToU]
@[simp] lemma f4LatWt_zero : f4LatWt 0 = 0 := LinearMap.ext fun H => by simp [f4LatWt, f4WtFun]
lemma f4WtFun_add (w₁ w₂ : Fin 4 → ℂ) : f4WtFun (w₁ + w₂) = f4WtFun w₁ + f4WtFun w₂ :=
  LinearMap.ext fun H => by simp [f4WtFun, add_dotProduct]
lemma f4WtFun_smul (a : ℂ) (w : Fin 4 → ℂ) : f4WtFun (a • w) = a • f4WtFun w :=
  LinearMap.ext fun H => by simp [f4WtFun, smul_dotProduct]
lemma f4WtFun_injective : Function.Injective f4WtFun := fun w₁ w₂ h => funext fun k => by
  have hk := LinearMap.congr_fun h (f4CartanH' (Pi.single k 1)); simpa [dotProduct_single] using hk
lemma f4LatWt_add (a b : Fin 4 → ℤ) : f4LatWt (a + b) = f4LatWt a + f4LatWt b := LinearMap.ext fun H => by
  have hv : f4LatVec (a + b) = f4LatVec a + f4LatVec b := funext fun k => by fin_cases k <;> (simp [f4LatVec, f4ToU]; ring)
  simp only [f4LatWt, hv, f4WtFun_add]
lemma f4LatWt_neg (a : Fin 4 → ℤ) : f4LatWt (-a) = -f4LatWt a := LinearMap.ext fun H => by
  have hv : f4LatVec (-a) = -f4LatVec a := funext fun k => by fin_cases k <;> (simp [f4LatVec, f4ToU]; ring)
  simp only [f4LatWt, hv, f4WtFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, neg_dotProduct]
lemma f4LatWt_zsmul (k : ℤ) (a : Fin 4 → ℤ) : f4LatWt (k • a) = (k : ℂ) • f4LatWt a := LinearMap.ext fun H => by
  have hv : f4LatVec (k • a) = (k : ℂ) • f4LatVec a := funext fun r => by fin_cases r <;> (simp [f4LatVec, f4ToU]; ring)
  simp only [f4LatWt, hv, f4WtFun_smul]
lemma f4LatWt_smul (n : ℕ) (a : Fin 4 → ℤ) : f4LatWt ((n : ℤ) • a) = n • f4LatWt a := by
  rw [f4LatWt_zsmul]; simp [Nat.cast_smul_eq_nsmul]
lemma f4LatWt_injective : Function.Injective f4LatWt := fun a b h => f4ToU_injective <| funext fun k => by
  have hk := congrFun (f4WtFun_injective h) k; simp only [f4LatVec] at hk
  exact Int.cast_injective (α := ℂ) (by linear_combination 2 * hk)

private lemma f4CartanH'_expand (v : Fin 4 → ℂ) :
    f4CartanH' v = ∑ k : Fin 4, v k • f4CartanH' (Pi.single k 1) := by
  have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : ℂ) := funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
  change f4CartanEquiv v = ∑ k : Fin 4, v k • f4CartanEquiv (Pi.single k 1)
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul f4CartanEquiv _ _

private lemma f4Dual_eq_sum_latWt (μ : Module.Dual ℂ f4CartanC) :
    μ = ∑ k : Fin 4, μ (f4CartanH' (Pi.single k 1)) • f4LatWt (f4ToC fun j => if j = k then 2 else 0) := LinearMap.ext fun H => by
  obtain ⟨v, rfl⟩ := f4CartanEquiv.surjective H
  have hu (k : Fin 4) : f4LatVec (f4ToC fun j => if j = k then 2 else 0) = Pi.single k 1 := funext fun j => by
    fin_cases k <;> fin_cases j <;> simp [f4LatVec, f4ToU, f4ToC]
  rw [f4CartanEquiv_eq_H']; conv_lhs => rw [f4CartanH'_expand v, map_sum]
  simp [f4LatWt, hu, single_dotProduct, map_smul, mul_comm]

/-- Integer lattice weight of each Witt basis index `idx : Fin 52`. -/
def f4Wt52Int (idx : Fin 52) : Fin 4 → ℤ :=
  match f4Idx52.symm idx with
  | Sum.inl q => if q.1.1.1 / 2 = q.1.2.1 / 2 then 0 else
      f4ToC fun k => (if k.1 = q.1.1.1 / 2 then (if q.1.1.1 % 2 = 0 then 2 else -2) else 0) +
        (if k.1 = q.1.2.1 / 2 then (if q.1.2.1 % 2 = 0 then 2 else -2) else 0)
  | Sum.inr (Sum.inl i) => f4ToC fun k => if k.1 = i.1 / 2 then (if i.1 % 2 = 0 then 2 else -2) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => f4ToC fun k => (if i.1 % 2 = 0 then 1 else -1) *
      (![![-1, 1, 1, 1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) ⟨i.1 / 2, by omega⟩ k
  | Sum.inr (Sum.inr (Sum.inr i)) => f4ToC fun k => (if i.1 % 2 = 0 then 1 else -1) *
      (![![-1, -1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) ⟨i.1 / 2, by omega⟩ k

private lemma f4Wt52_eq_latVec (idx : Fin 52) : (fun k => (f4Wt52 idx k : ℂ)) = f4LatVec (f4Wt52Int idx) := by
  have h2 (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) : b + 2 * ((a - b) / 2) = a := by omega
  have hU (u : Fin 4 → ℤ) (hpar : ∀ k : Fin 4, u k % 2 = 0) : f4ToU (f4ToC u) = u := funext fun k => by
    fin_cases k
    · rfl
    · exact h2 (u 1) (u 0) (hpar 1) (hpar 0)
    · exact h2 (u 2) (u 0) (hpar 2) (hpar 0)
    · exact h2 (u 3) (u 0) (hpar 3) (hpar 0)
  funext k; simp only [f4Wt52, f4Wt52Int, f4LatVec]
  cases f4Idx52.symm idx with
  | inl q =>
    by_cases h : q.1.1.1 / 2 = q.1.2.1 / 2
    · simp only [f4Wt28, h, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero]
      have hz := congrFun f4LatVec_zero k; simpa [f4LatVec] using hz.symm
    · simp only [f4Wt28, h, ↓reduceIte]
      rw [hU _ (fun m => by
        have ha : (if m.1 = q.1.1.1 / 2 then (if q.1.1.1 % 2 = 0 then (2 : ℤ) else -2) else 0) % 2 = 0 := by split_ifs <;> decide
        have hb : (if m.1 = q.1.2.1 / 2 then (if q.1.2.1 % 2 = 0 then (2 : ℤ) else -2) else 0) % 2 = 0 := by split_ifs <;> decide
        omega)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, f4Sign8]
      split_ifs <;> push_cast <;> ring
  | inr r => cases r with
    | inl i =>
      rw [hU _ (fun m => by split_ifs <;> decide)]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, f4Sign8]
      split_ifs <;> push_cast <;> ring
    | inr r2 => cases r2 with
      | inl i => fin_cases i <;> fin_cases k <;> (simp [f4Sign8, f4Ang2Weight, f4ToU, f4ToC]; try norm_num)
      | inr i => fin_cases i <;> fin_cases k <;> (simp [f4Sign8, f4Ang3Weight, f4ToU, f4ToC]; try norm_num)

/-- The 52 Witt basis vectors of `F4C` (4 Cartan + 48 root vectors). -/
def f4Basis52 (k : Fin 52) : F4C := f4ToVec52C.symm (f4WittU52.col k)

lemma f4Basis52_bracket (H : f4CartanC) (k : Fin 52) : ⁅(H : F4C), f4Basis52 k⁆ = f4LatWt (f4Wt52Int k) H • f4Basis52 k := by
  obtain ⟨v, rfl⟩ := f4CartanEquiv.surjective H; rw [f4CartanEquiv_eq_H']; apply f4ToVec52C.injective
  rw [map_smul, ← f4AdMatC_mulVec, f4Basis52, f4ToVec52C.apply_symm_apply]
  have h1 : f4WittU52ᴴ *ᵥ (f4AdMatC (f4CartanH v) *ᵥ f4WittU52.col k) = f4LatWt (f4Wt52Int k) (f4CartanH' v) • Pi.single k 1 := by
    have heq : f4StdLie52 (f4CartanH v) *ᵥ Pi.single k 1 = f4WittU52ᴴ *ᵥ (f4AdMatC (f4CartanH v) *ᵥ f4WittU52.col k) := by
      rw [f4StdLie52, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    rw [← heq, f4StdLie52_cartanH]; funext j; rw [Matrix.mulVec_diagonal]; by_cases hjk : j = k
    · subst hjk; simp [f4LatWt, f4Wt52_eq_latVec]
    · simp [hjk]
  have h2 := congrArg (f4WittU52 *ᵥ ·) h1
  rwa [Matrix.mulVec_mulVec, f4WittU52_mul_conjTranspose, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h2

lemma f4Basis52_ne_zero (k : Fin 52) : f4Basis52 k ≠ 0 := fun h0 => by
  have hc : f4WittU52.col k = 0 := by have := congrArg f4ToVec52C h0; rwa [f4Basis52, f4ToVec52C.apply_symm_apply, map_zero] at this
  have h1 := congrFun (congrFun f4WittU52_conjTranspose_mul k) k
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hz : ∑ i : Fin 52, f4WittU52ᴴ k i * f4WittU52 i k = 0 := Finset.sum_eq_zero fun i _ => by rw [show f4WittU52 i k = 0 from congrFun hc i, mul_zero]
  rw [hz] at h1; norm_num at h1

lemma f4Basis52_span_top : Submodule.span ℂ (Set.range f4Basis52) = ⊤ := eq_top_iff.mpr fun Z _ => by
  let c : Vec52C := f4WittU52ᴴ *ᵥ f4ToVec52C Z
  have hZ : Z = ∑ k : Fin 52, c k • f4Basis52 k := f4ToVec52C.injective <| by
    rw [map_sum]; simp_rw [map_smul, f4Basis52, f4ToVec52C.apply_symm_apply]
    have h1 : f4WittU52 *ᵥ c = f4ToVec52C Z := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, f4WittU52_mul_conjTranspose, Matrix.one_mulVec]
    rw [← h1]; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hZ]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma f4Wt52Int_image_eq_roots : (Finset.univ.image f4Wt52Int).erase 0 = f4RootSet := by
  let g1' : Fin 8 → Fin 8 → Fin 4 → ℤ := fun a b => if a.1 / 2 = b.1 / 2 then 0 else
    f4ToC fun k => (if k.1 = a.1 / 2 then (if a.1 % 2 = 0 then 2 else -2) else 0) +
      (if k.1 = b.1 / 2 then (if b.1 % 2 = 0 then 2 else -2) else 0)
  let g2 : Fin 8 → Fin 4 → ℤ := fun i => f4ToC fun k => if k.1 = i.1 / 2 then (if i.1 % 2 = 0 then 2 else -2) else 0
  let g3 : Fin 8 → Fin 4 → ℤ := fun i => f4ToC fun k => (if i.1 % 2 = 0 then 1 else -1) *
    (![![-1, 1, 1, 1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) ⟨i.1 / 2, by omega⟩ k
  let g4 : Fin 8 → Fin 4 → ℤ := fun i => f4ToC fun k => (if i.1 % 2 = 0 then 1 else -1) *
    (![![-1, -1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) ⟨i.1 / 2, by omega⟩ k
  have hg1 : ∀ a b : Fin 8, a < b → g1' a b = 0 ∨ g1' a b ∈ f4PosRoots ∨ -(g1' a b) ∈ f4PosRoots := by decide
  have hg2 : ∀ i : Fin 8, g2 i ∈ f4PosRoots ∨ -(g2 i) ∈ f4PosRoots := by decide
  have hg3 : ∀ i : Fin 8, g3 i ∈ f4PosRoots ∨ -(g3 i) ∈ f4PosRoots := by decide
  have hg4 : ∀ i : Fin 8, g4 i ∈ f4PosRoots ∨ -(g4 i) ∈ f4PosRoots := by decide
  have hmemOf (x : Fin 4 → ℤ) (h : x ∈ f4PosRoots ∨ -x ∈ f4PosRoots) : x ∈ f4RootSet := by
    rcases h with hp | hn
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x, hn, neg_neg x⟩)
  ext c; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, idx, rfl⟩; unfold f4Wt52Int at hne ⊢
    cases h : f4Idx52.symm idx with
    | inl q => exact hmemOf _ ((hg1 q.1.1 q.1.2 q.2).resolve_left (by simpa [h, g1'] using hne))
    | inr r => cases r with | inl i => exact hmemOf _ (hg2 i) | inr r2 => cases r2 with | inl i => exact hmemOf _ (hg3 i) | inr i => exact hmemOf _ (hg4 i)
  · intro hc
    have hpos_cov : ∀ d ∈ f4PosRoots, d ≠ 0 ∧ -d ≠ 0 ∧
        ((∃ a b : Fin 8, a < b ∧ g1' a b = d) ∨ (∃ i : Fin 8, g2 i = d) ∨ (∃ i : Fin 8, g3 i = d) ∨ (∃ i : Fin 8, g4 i = d)) ∧
        ((∃ a b : Fin 8, a < b ∧ g1' a b = -d) ∨ (∃ i : Fin 8, g2 i = -d) ∨ (∃ i : Fin 8, g3 i = -d) ∨ (∃ i : Fin 8, g4 i = -d)) := by decide
    have hcov : c ≠ 0 ∧ ((∃ a b : Fin 8, a < b ∧ g1' a b = c) ∨ (∃ i : Fin 8, g2 i = c) ∨ (∃ i : Fin 8, g3 i = c) ∨ (∃ i : Fin 8, g4 i = c)) := by
      rcases f4RootSet_mem_or_neg c hc with hp | hn
      · exact ⟨(hpos_cov c hp).1, (hpos_cov c hp).2.2.1⟩
      · have h := hpos_cov (-c) hn; rw [neg_neg] at h; exact ⟨h.2.1, h.2.2.2⟩
    refine ⟨hcov.1, ?_⟩
    rcases hcov.2 with ⟨a, b, hab, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨f4Idx52 (Sum.inl ⟨(a, b), hab⟩), by simp [f4Wt52Int, g1']⟩
    · exact ⟨f4Idx52 (Sum.inr (Sum.inl i)), by simp [f4Wt52Int, g2]⟩
    · exact ⟨f4Idx52 (Sum.inr (Sum.inr (Sum.inl i))), by simp [f4Wt52Int, g3]⟩
    · exact ⟨f4Idx52 (Sum.inr (Sum.inr (Sum.inr i))), by simp [f4Wt52Int, g4]⟩

lemma f4_mem_rootSpace (k : Fin 52) : f4Basis52 k ∈ rootSpace f4CartanC (⇑(f4LatWt (f4Wt52Int k))) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; change ⁅(H : F4C), f4Basis52 k⁆ - f4LatWt (f4Wt52Int k) H • f4Basis52 k = 0; rw [f4Basis52_bracket, sub_self]⟩

/-- Explicit bijection between the 48 Hurwitz-lattice roots `CompactF4Chars.f4Roots` and `f4CartanC.root`. -/
def f4MkRoot (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) : f4CartanC.root :=
  have hmem : c ∈ (Finset.univ.image f4Wt52Int).erase 0 := f4Wt52Int_image_eq_roots.symm ▸ hc
  have hne0 : c ≠ 0 := (Finset.mem_erase.mp hmem).1
  ⟨⟨⇑(f4LatWt c), fun hbot => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      have hm := hk ▸ f4_mem_rootSpace k; rw [rootSpace, hbot] at hm; exact f4Basis52_ne_zero k (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0; exact hne0 (f4LatWt_injective (LinearMap.ext fun H => by rw [f4LatWt_zero, LinearMap.zero_apply]; exact congrFun h0 H))⟩

private lemma f4RootSystem_root_mk (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) :
    (IsKilling.rootSystem f4CartanC).root (f4MkRoot c hc) = f4LatWt c := LinearMap.ext fun _ => rfl

theorem f4Root_eq_mkRoot (α : f4CartanC.root) : ∃ (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet), α = f4MkRoot c hc := by
  by_contra hnot; push Not at hnot
  set U := ⨆ (χ : f4CartanC → ℂ) (_ : χ ≠ (α.1 : f4CartanC → ℂ)), genWeightSpace F4C χ
  have hgen (k : Fin 52) : f4Basis52 k ∈ U := by
    have hne : (⇑(f4LatWt (f4Wt52Int k)) : f4CartanC → ℂ) ≠ (α.1 : f4CartanC → ℂ) := fun heq => by
      by_cases h0 : f4Wt52Int k = 0
      · exact LieSubalgebra.isNonZero_coe_root α (by ext H; rw [← heq, h0, f4LatWt_zero]; rfl)
      · have hc : f4Wt52Int k ∈ f4RootSet := f4Wt52Int_image_eq_roots ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        exact hnot (f4Wt52Int k) hc (Subtype.ext (by ext H; exact (congrFun heq H).symm))
    exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (f4_mem_rootSpace k))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen) (f4Basis52_span_top.symm ▸ Submodule.mem_top)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ f4CartanC F4C (α.1 : f4CartanC → ℂ)
  change Disjoint (genWeightSpace F4C (α.1 : f4CartanC → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

/-- **Exact Uniform Coroot Formula for ALL 48 Roots of `F4C`:** via `killingForm_f4CartanH`. -/
theorem f4_coroot_eq (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) :
    IsKilling.coroot (f4MkRoot c hc).1 = (4 / (f4NormSq c : ℂ)) • f4CartanH' (fun k => (f4ToU c k : ℂ)) := by
  have hinv : (IsKilling.cartanEquivDual f4CartanC).symm (f4MkRoot c hc).1.toLinear = f4CartanH' ((1 / 18 : ℂ) • f4LatVec c) := by
    apply (IsKilling.cartanEquivDual f4CartanC).injective; rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun H => ?_; obtain ⟨v, rfl⟩ := f4CartanEquiv.surjective H; rw [f4CartanEquiv_eq_H']; symm
    change killingForm ℂ F4C (f4CartanH ((1 / 18 : ℂ) • f4LatVec c)) (f4CartanH v) = f4LatWt c (f4CartanH' v)
    rw [killingForm_f4CartanH, smul_dotProduct, smul_eq_mul, f4LatWt, f4WtFun_cartanH']; ring
  have hdot : dotProduct (f4LatVec c) (f4LatVec c) = (f4NormSq c : ℂ) / 4 := by
    simp only [f4LatVec, f4NormSq, dotProduct, Int.cast_sum, Int.cast_mul]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hns : (f4NormSq c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by
    have hpos : ∀ d ∈ f4PosRoots, f4NormSq d ≠ 0 := by decide
    rcases Finset.mem_union.mp hc with hp | hn
    · exact hpos c hp
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
      rw [show f4NormSq (-d) = f4NormSq d by simp [f4NormSq, f4ToU, dotProduct, Fin.sum_univ_four]; ring]; exact hpos d hd)
  rw [IsKilling.coroot, hinv]; change (2 : ℕ) • (f4LatWt c (f4CartanH' ((1 / 18 : ℂ) • f4LatVec c)))⁻¹ • f4CartanH' ((1 / 18 : ℂ) • f4LatVec c) = _
  rw [f4LatWt, f4WtFun_cartanH', dotProduct_smul, smul_eq_mul, hdot, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  apply Subtype.ext; change _ • f4CartanH ((1 / 18 : ℂ) • f4LatVec c) = (4 / (f4NormSq c : ℂ)) • f4CartanH (fun k => (f4ToU c k : ℂ))
  rw [f4CartanH_smul, smul_smul, show f4LatVec c = (2⁻¹ : ℂ) • (fun k => (f4ToU c k : ℂ)) from funext fun k => by simp [f4LatVec, div_eq_inv_mul], f4CartanH_smul, smul_smul]
  congr 1; field_simp [hns]; ring

lemma f4_pairing_coroot (x c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) :
    f4LatWt x (IsKilling.coroot (f4MkRoot c hc).1) = (2 * (f4ToU x ⬝ᵥ f4ToU c : ℤ) : ℂ) / (f4NormSq c : ℂ) := by
  rw [f4_coroot_eq, map_smul, f4LatWt, f4WtFun_cartanH', smul_eq_mul]
  have hd : dotProduct (f4LatVec x) (fun k => (f4ToU c k : ℂ)) = ((f4ToU x ⬝ᵥ f4ToU c : ℤ) : ℂ) / 2 := by
    simp only [f4LatVec, dotProduct, Int.cast_sum, Int.cast_mul]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hd]; ring

lemma f4SimpleRoots_mem (i : Fin 4) : f4SimpleRoots i ∈ f4RootSet := by fin_cases i <;> decide
def f4SimpleRoot (i : Fin 4) : f4CartanC.root := f4MkRoot (f4SimpleRoots i) (f4SimpleRoots_mem i)
lemma f4SimpleRoot_injective : Function.Injective f4SimpleRoot := fun x y h => by
  have h1 := f4LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : f4CartanC.root => (r.1 : f4CartanC → ℂ)) h) H)
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h1 (by decide)

lemma f4SimpleRoot_coroot_pairing (x : Fin 4 → ℤ) (i : Fin 4) :
    f4LatWt x (IsKilling.coroot (f4SimpleRoot i).1) = ((f4SimpleCoroots i ⬝ᵥ x : ℤ) : ℂ) := by
  rw [f4SimpleRoot, f4_pairing_coroot]
  have hZ : 2 * (f4ToU x ⬝ᵥ f4ToU (f4SimpleRoots i)) = (f4SimpleCoroots i ⬝ᵥ x) * f4NormSq (f4SimpleRoots i) := by
    fin_cases i <;> (simp [f4ToU, f4SimpleRoots, f4SimpleCoroots, f4NormSq, dotProduct, Fin.sum_univ_four]; ring)
  have hns : (f4NormSq (f4SimpleRoots i) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by fin_cases i <;> decide)
  have hC : (2 * (f4ToU x ⬝ᵥ f4ToU (f4SimpleRoots i) : ℤ) : ℂ) = ((f4SimpleCoroots i ⬝ᵥ x : ℤ) : ℂ) * (f4NormSq (f4SimpleRoots i) : ℂ) := by exact_mod_cast hZ
  rw [hC, mul_div_cancel_right₀ _ hns]

/-- Standard positive base `{α₀, α₁, α₂, α₃}` of `IsKilling.rootSystem f4CartanC`. -/
def f4PosBase : (IsKilling.rootSystem f4CartanC).Base where
  support := Finset.univ.image f4SimpleRoot
  linearIndepOn_root := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    let Hi : f4CartanC := f4CartanH' (fun k => (f4ToU (f4FundWeight i) k : ℂ))
    have h0 := LinearMap.congr_fun hsum Hi; rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    have hpair (j : Fin 4) : f4LatWt (f4SimpleRoots j) Hi = if j = i then ((f4ToU (f4SimpleRoots j) ⬝ᵥ f4ToU (f4FundWeight j) : ℤ) : ℂ) / 2 else 0 := by
      have hd : f4LatWt (f4SimpleRoots j) Hi = ((f4ToU (f4SimpleRoots j) ⬝ᵥ f4ToU (f4FundWeight i) : ℤ) : ℂ) / 2 := by
        simp only [f4LatWt, Hi, f4WtFun_cartanH', f4LatVec, dotProduct, Int.cast_sum, Int.cast_mul]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd]; by_cases hji : j = i
      · subst hji; simp
      · have hz : f4ToU (f4SimpleRoots j) ⬝ᵥ f4ToU (f4FundWeight i) = 0 := by
          fin_cases j <;> fin_cases i <;> first | exact absurd rfl hji | decide
        simp [hji, hz]
    have hterm (x : f4CartanC.root) (hx : x ∈ s) : (a x • (IsKilling.rootSystem f4CartanC).root x) Hi =
        if x = f4SimpleRoot i then a x * (((f4ToU (f4SimpleRoots i) ⬝ᵥ f4ToU (f4FundWeight i) : ℤ) : ℂ) / 2) else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hrt : (IsKilling.rootSystem f4CartanC).root (f4SimpleRoot j) = f4LatWt (f4SimpleRoots j) := LinearMap.ext fun _ => rfl
      rw [LinearMap.smul_apply, smul_eq_mul, hrt, hpair j]
      by_cases hji : j = i; · subst hji; simp
      · simp [hji, show f4SimpleRoot j ≠ f4SimpleRoot i from fun h => hji (f4SimpleRoot_injective h)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hr] at h0
    have hne : ((f4ToU (f4SimpleRoots i) ⬝ᵥ f4ToU (f4FundWeight i) : ℤ) : ℂ) / 2 ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (by fin_cases i <;> decide)) two_ne_zero
    exact (mul_eq_zero.mp h0).resolve_right hne
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff']; intro s a hs hsum r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
    have h0 := congrArg (f4LatWt (f4FundWeight i)) hsum; rw [map_sum, map_zero] at h0
    have hterm (x : f4CartanC.root) (hx : x ∈ s) : f4LatWt (f4FundWeight i) (a x • (IsKilling.rootSystem f4CartanC).coroot x) = if x = f4SimpleRoot i then a x else 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      rw [map_smul, smul_eq_mul]; change a (f4SimpleRoot j) * f4LatWt (f4FundWeight i) (IsKilling.coroot (f4SimpleRoot j).1) = _
      rw [f4SimpleRoot_coroot_pairing, f4_coroot_fundWeight]
      by_cases hij : j = i; · subst hij; simp
      · simp [hij, show f4SimpleRoot j ≠ f4SimpleRoot i from fun h => hij (f4SimpleRoot_injective h)]
    rw [Finset.sum_congr rfl hterm] at h0; simpa [hr] using h0
  root_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := f4Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem f4CartanC).root '' ↑(Finset.univ.image f4SimpleRoot))
    have hgen (i : Fin 4) : f4LatWt (f4SimpleRoots i) ∈ S := by
      rw [← f4RootSystem_root_mk _ (f4SimpleRoots_mem i)]; exact AddSubmonoid.subset_closure ⟨f4SimpleRoot i, by simp, rfl⟩
    have hpos (d : Fin 4 → ℤ) (hd : d ∈ f4PosRoots) : f4LatWt d ∈ S := by
      have hex : ∃ n : Fin 4 → ℕ, d = ∑ i : Fin 4, (n i : ℤ) • f4SimpleRoots i := by
        let Minv : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 2, 3, 1], ![1, 1, 1, 0], ![0, 1, 1, 0], ![0, 0, 1, 0]]
        refine ⟨fun i => (d ᵥ* Minv) i |>.toNat, ?_⟩; revert d hd; decide
      obtain ⟨n, rfl⟩ := hex
      rw [show f4LatWt (∑ i : Fin 4, (n i : ℤ) • f4SimpleRoots i) = ∑ i : Fin 4, n i • f4LatWt (f4SimpleRoots i) by simp only [Fin.sum_univ_four, f4LatWt_add, f4LatWt_smul]]
      exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) (n i)
    rcases f4RootSet_mem_or_neg c hc with hp | hn
    · exact Or.inl (by rw [f4RootSystem_root_mk]; exact hpos c hp)
    · exact Or.inr (by rw [f4RootSystem_root_mk, ← f4LatWt_neg]; exact hpos (-c) hn)
  coroot_mem_or_neg_mem α := by
    obtain ⟨c, hc, rfl⟩ := f4Root_eq_mkRoot α
    set S := AddSubmonoid.closure ((IsKilling.rootSystem f4CartanC).coroot '' ↑(Finset.univ.image f4SimpleRoot))
    have hgen (i : Fin 4) : IsKilling.coroot (f4SimpleRoot i).1 ∈ S := AddSubmonoid.subset_closure ⟨f4SimpleRoot i, by simp, rfl⟩
    have hpos (d : Fin 4 → ℤ) (hd : d ∈ f4PosRoots) : IsKilling.coroot (f4MkRoot d (f4PosRoots_subset_rootSet d hd)).1 ∈ S := by
      have hdiv0 : ∀ j : Fin 4, f4NormSq d ∣ 2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d) := by revert d hd; decide
      have hnsZ : f4NormSq d ≠ 0 := by revert d hd; decide
      let n : Fin 4 → ℕ := fun i => ((2 * (f4ToU (f4FundWeight i) ⬝ᵥ f4ToU d)) / f4NormSq d).toNat
      have hbasis : ∀ j : Fin 4, (2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d)) / f4NormSq d =
          ∑ i : Fin 4, (n i : ℤ) * (f4SimpleCoroots i ⬝ᵥ Pi.single j 1) := by revert d hd; decide
      have hn (x : Fin 4 → ℤ) : (2 * (f4ToU x ⬝ᵥ f4ToU d)) / f4NormSq d = ∑ i : Fin 4, (n i : ℤ) * (f4SimpleCoroots i ⬝ᵥ x) := by
        have hlin : (2 * (f4ToU x ⬝ᵥ f4ToU d)) = (∑ j : Fin 4, x j * ((2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d)) / f4NormSq d)) * f4NormSq d := by
          rw [Finset.sum_mul, show 2 * (f4ToU x ⬝ᵥ f4ToU d) = ∑ j : Fin 4, x j * (2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d)) by simp [f4ToU, dotProduct, Fin.sum_univ_four]; ring]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, Int.ediv_mul_cancel (hdiv0 j)]
        rw [hlin, Int.mul_ediv_cancel _ hnsZ]; simp_rw [hbasis, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by simp only [dotProduct, Fin.sum_univ_four, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; ring
      have heq : IsKilling.coroot (f4MkRoot d (f4PosRoots_subset_rootSet d hd)).1 = ∑ i : Fin 4, n i • IsKilling.coroot (f4SimpleRoot i).1 := by
        apply f4CartanEquiv.symm.injective; funext k
        have hev (x : Fin 4 → ℤ) : f4LatWt x (IsKilling.coroot (f4MkRoot d (f4PosRoots_subset_rootSet d hd)).1) = f4LatWt x (∑ i : Fin 4, n i • IsKilling.coroot (f4SimpleRoot i).1) := by
          rw [f4_pairing_coroot, map_sum]; simp_rw [map_nsmul, f4SimpleRoot_coroot_pairing, nsmul_eq_mul]
          have hdiv : f4NormSq d ∣ 2 * (f4ToU x ⬝ᵥ f4ToU d) := by
            rw [show 2 * (f4ToU x ⬝ᵥ f4ToU d) = ∑ j : Fin 4, x j * (2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d)) by simp [f4ToU, dotProduct, Fin.sum_univ_four]; ring]
            exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv0 j) _
          have hmulZ : 2 * (f4ToU x ⬝ᵥ f4ToU d) = (∑ i : Fin 4, (n i : ℤ) * (f4SimpleCoroots i ⬝ᵥ x)) * f4NormSq d := by
            rw [← hn x]; exact (Int.ediv_mul_cancel hdiv).symm
          have hmul : (2 * (f4ToU x ⬝ᵥ f4ToU d : ℤ) : ℂ) = (∑ i : Fin 4, ((n i : ℕ) : ℂ) * ((f4SimpleCoroots i ⬝ᵥ x : ℤ) : ℂ)) * (f4NormSq d : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hmulZ; simpa [Int.cast_sum, Int.cast_mul] using this
          rw [hmul, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hnsZ)]
        have hk := hev (f4ToC (fun j => if j = k then 2 else 0))
        have hu : f4LatVec (f4ToC (fun j => if j = k then 2 else 0)) = Pi.single k 1 := funext fun j => by fin_cases k <;> fin_cases j <;> simp [f4LatVec, f4ToU, f4ToC]
        simpa [f4LatWt, f4WtFun, hu, single_dotProduct] using hk
      rw [heq]; exact AddSubmonoid.sum_mem S fun i _ => AddSubmonoid.nsmul_mem S (hgen i) (n i)
    rcases f4RootSet_mem_or_neg c hc with hp | hn
    · exact Or.inl (hpos c hp)
    · refine Or.inr ?_; change -IsKilling.coroot (f4MkRoot c hc).1 ∈ S
      have hneg : -IsKilling.coroot (f4MkRoot c hc).1 = IsKilling.coroot (f4MkRoot (-c) (f4RootSet_neg_mem c hc)).1 := by
        rw [f4_coroot_eq, f4_coroot_eq, show f4NormSq (-c) = f4NormSq c by simp [f4NormSq, f4ToU, dotProduct, Fin.sum_univ_four]; ring]
        apply Subtype.ext; simp only [NegMemClass.coe_neg, SetLike.val_smul, f4CartanH'_coe, ← smul_neg]
        congr 1; rw [show -f4CartanH (fun k => (f4ToU c k : ℂ)) = (-1 : ℂ) • f4CartanH (fun k => (f4ToU c k : ℂ)) by simp, ← f4CartanH_smul]
        congr 1; funext k; fin_cases k <;> (simp [f4ToU]; try ring)
      rw [hneg]; exact hpos (-c) hn

/-- **Half-Sum of Positive Roots of `F4C`:** `weylRho f4PosBase = f4LatWt f4Rho`. -/
theorem weylRho_f4_eq : weylRho f4PosBase = f4LatWt f4Rho := by
  refine f4PosBase.flip.toWeightBasis.ext fun i => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hi : i.1 ∈ f4PosBase.support := by simpa [RootPairing.Base.flip_support] using i.2
  change (IsKilling.rootSystem f4CartanC).toLinearMap (weylRho f4PosBase) ((IsKilling.rootSystem f4CartanC).coroot i.1) = _
  rw [weylRho_pairing_simple (b := f4PosBase) hi]
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; rw [← hj]
  change (1 : ℂ) = f4LatWt f4Rho (IsKilling.coroot (f4SimpleRoot j).1)
  rw [f4SimpleRoot_coroot_pairing, f4_coroot_rho]; simp

/-! ### 2. Weyl Group Isomorphism `F4Weyl ≃* weylGroup` and `ComplexWeylCharacterTheorem` Bridge -/

private abbrev f4WG := (IsKilling.rootSystem f4CartanC).weylGroup

private lemma f4WG_ext {g₁ g₂ : f4WG} (h : ∀ x : Fin 4 → ℤ, g₁ • f4LatWt x = g₂ • f4LatWt x) : g₁ = g₂ :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem f4CartanC) <| LinearEquiv.ext fun μ => by
    rw [f4Dual_eq_sum_latWt μ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul]; exact congrArg (_ • ·) (h _)

private lemma f4WG_ofIdx_smul (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) (x : Fin 4 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem f4CartanC) (f4MkRoot c hc)) • f4LatWt x =
      f4LatWt x - f4LatWt x (IsKilling.coroot (f4MkRoot c hc).1) • f4LatWt c := LinearMap.ext fun _ => rfl

private lemma f4SimpleRefl_wg_smul (i : Fin 4) (x : Fin 4 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem f4CartanC) (f4SimpleRoot i)) • f4LatWt x = f4LatWt (f4SimpleRefl i • x) := by
  rw [f4SimpleRoot, f4WG_ofIdx_smul, ← f4SimpleRoot, f4SimpleRoot_coroot_pairing, f4SimpleRefl_smul]
  simp only [sub_eq_add_neg, f4LatWt_add, f4LatWt_neg, f4LatWt_zsmul]

private def f4ReflMat (c : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - ((2 * (f4ToU (Pi.single j 1) ⬝ᵥ f4ToU c)) / f4NormSq c) * c i

private lemma f4ReflMat_props (c : Fin 4 → ℤ) (hc : c ∈ f4RootSet) :
    (f4ReflMat c)ᵀ * f4Gram * f4ReflMat c = f4Gram ∧
    (∀ j : Fin 4, f4NormSq c ∣ 2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c)) ∧ f4NormSq c ≠ 0 := by
  have hpos : ∀ d ∈ f4PosRoots, (f4ReflMat d)ᵀ * f4Gram * f4ReflMat d = f4Gram ∧
      (∀ j : Fin 4, f4NormSq d ∣ 2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU d)) ∧ f4NormSq d ≠ 0 := by decide
  rcases f4RootSet_mem_or_neg c hc with hp | hn
  · exact hpos c hp
  · have hd := hpos (-c) hn
    have hns : f4NormSq (-c) = f4NormSq c := by simp [f4NormSq, f4ToU, dotProduct, Fin.sum_univ_four]; ring
    have hdot (j : Fin 4) : 2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU (-c)) = -(2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c)) := by
      simp [f4ToU, dotProduct, Fin.sum_univ_four]; ring
    have hdiv (j : Fin 4) : f4NormSq c ∣ 2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c) := by
      have h1 := hd.2.1 j; rw [hns, hdot] at h1; exact dvd_neg.mp h1
    have hMat : f4ReflMat c = f4ReflMat (-c) := Matrix.ext fun i j => by
      simp only [f4ReflMat, Matrix.of_apply, hns, hdot, Pi.neg_apply, Int.neg_ediv_of_dvd (hdiv j)]; ring
    exact ⟨hMat ▸ hd.1, hdiv, hns ▸ hd.2.2⟩

private lemma f4_weylGroup_equiv_aux {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (lat : (Fin 4 → ℤ) → M) (hlat_inj : Function.Injective lat)
    (hext : ∀ (g₁ g₂ : P.weylGroup), (∀ x : Fin 4 → ℤ, g₁ • lat x = g₂ • lat x) → g₁ = g₂)
    (hgen : ∀ i : Fin 4, ∃ g : P.weylGroup, ∀ x : Fin 4 → ℤ, g • lat x = lat (f4SimpleRefl i • x))
    (hrefl : ∀ α : ι, ∃ w : F4Weyl, ∀ x : Fin 4 → ℤ, (weylGroup.ofIdx P α) • lat x = lat (w • x)) :
    ∃ e : F4Weyl ≃* P.weylGroup, ∀ (w : F4Weyl) (c : Fin 4 → ℤ), (e w) • lat c = lat (w • c) := by
  have hw_ex (w : F4Weyl) : ∃ g : P.weylGroup, ∀ x : Fin 4 → ℤ, g • lat x = lat (w • x) := by
    let S : Subgroup F4Weyl :=
      { carrier := {u | ∃ g : P.weylGroup, ∀ x : Fin 4 → ℤ, g • lat x = lat (u • x)}
        one_mem' := ⟨1, fun x => by rw [one_smul, one_smul]⟩
        mul_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun x => by rw [mul_smul, mul_smul, h₂, h₁]⟩
        inv_mem' := fun {u} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by have h := hg (u⁻¹ • x); rw [smul_inv_smul] at h; rw [← h, inv_smul_smul]⟩ }
    have hle : (⊤ : Subgroup F4Weyl) ≤ S := by
      rw [← f4SimpleRefl_closure_eq_top, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hgen i
    exact hle (Subgroup.mem_top w)
  have hg_ex (g : P.weylGroup) : ∃ w : F4Weyl, ∀ x : Fin 4 → ℤ, g • lat x = lat (w • x) := by
    rcases g with ⟨g, hg⟩
    induction hg using RootPairing.weylGroup.induction with
    | mem α => exact hrefl α
    | one => exact ⟨1, fun x => by change (1 : P.weylGroup) • lat x = lat ((1 : F4Weyl) • x); rw [one_smul, one_smul]⟩
    | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, fun x => by change (⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ : P.weylGroup) • lat x = _; rw [mul_smul, mul_smul, hw₂, hw₁]⟩
  have hweyl_ext {w₁ w₂ : F4Weyl} (h : ∀ x : Fin 4 → ℤ, lat (w₁ • x) = lat (w₂ • x)) : w₁ = w₂ :=
    F4Weyl.ext <| Matrix.ext_of_mulVec_single fun j => hlat_inj (h (Pi.single j 1))
  let f : F4Weyl →* P.weylGroup :=
    { toFun := fun w => (hw_ex w).choose
      map_one' := hext _ _ fun x => by rw [(hw_ex 1).choose_spec, one_smul, one_smul]
      map_mul' := fun u v => hext _ _ fun x => by
        rw [(hw_ex (u * v)).choose_spec, mul_smul, mul_smul, (hw_ex v).choose_spec, (hw_ex u).choose_spec] }
  have hf (w : F4Weyl) (x : Fin 4 → ℤ) : f w • lat x = lat (w • x) := (hw_ex w).choose_spec x
  refine ⟨MulEquiv.ofBijective f
    ⟨fun u v h => hweyl_ext fun x => by rw [← hf u, ← hf v, h],
     fun g => by obtain ⟨w, hw⟩ := hg_ex g; exact ⟨w, hext _ _ fun x => (hf w x).trans (hw x).symm⟩⟩,
    hf⟩

private lemma f4Refl_exists_weyl (α : f4CartanC.root) :
    ∃ w : F4Weyl, ∀ x : Fin 4 → ℤ, (weylGroup.ofIdx (IsKilling.rootSystem f4CartanC) α) • f4LatWt x = f4LatWt (w • x) := by
  obtain ⟨c, hc, rfl⟩ := f4Root_eq_mkRoot α
  obtain ⟨hMorth, hdiv, hnsZ⟩ := f4ReflMat_props c hc
  let w : F4Weyl := ⟨f4ReflMat c, hMorth⟩
  refine ⟨w, fun x => ?_⟩
  rw [f4WG_ofIdx_smul, f4_pairing_coroot]
  have hMx : w • x = x - ((2 * (f4ToU x ⬝ᵥ f4ToU c)) / f4NormSq c) • c := funext fun i => by
    have hlin : 2 * (f4ToU x ⬝ᵥ f4ToU c) = (∑ j : Fin 4, x j * ((2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c)) / f4NormSq c)) * f4NormSq c := by
      rw [Finset.sum_mul, show 2 * (f4ToU x ⬝ᵥ f4ToU c) = ∑ j : Fin 4, x j * (2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c)) by simp [f4ToU, dotProduct, Fin.sum_univ_four]; ring]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, Int.ediv_mul_cancel (hdiv j)]
    change ∑ j : Fin 4, ((if i = j then 1 else 0) - ((2 * (f4ToU (Pi.single j 1) ⬝ᵥ f4ToU c)) / f4NormSq c) * c i) * x j = _
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlin, Int.mul_ediv_cancel _ hnsZ, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hdivx : f4NormSq c ∣ 2 * (f4ToU x ⬝ᵥ f4ToU c) := by
    rw [show 2 * (f4ToU x ⬝ᵥ f4ToU c) = ∑ j : Fin 4, x j * (2 * (f4ToU (Pi.single j (1 : ℤ)) ⬝ᵥ f4ToU c)) by simp [f4ToU, dotProduct, Fin.sum_univ_four]; ring]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv j) _
  have hq : ((2 * (f4ToU x ⬝ᵥ f4ToU c) / f4NormSq c : ℤ) : ℂ) = (2 * (f4ToU x ⬝ᵥ f4ToU c : ℤ) : ℂ) / (f4NormSq c : ℂ) := by
    rw [eq_div_iff (Int.cast_ne_zero.mpr hnsZ)]; exact_mod_cast Int.ediv_mul_cancel hdivx
  rw [hMx]; simp only [sub_eq_add_neg, f4LatWt_add, f4LatWt_neg, f4LatWt_zsmul, hq]

private lemma f4WeylGroupEquiv_exists :
    ∃ e : F4Weyl ≃* f4WG, ∀ (w : F4Weyl) (c : Fin 4 → ℤ), (e w) • f4LatWt c = f4LatWt (w • c) :=
  f4_weylGroup_equiv_aux (IsKilling.rootSystem f4CartanC) f4LatWt f4LatWt_injective
    (fun _ _ h => f4WG_ext h) (fun i => ⟨weylGroup.ofIdx _ (f4SimpleRoot i), f4SimpleRefl_wg_smul i⟩) f4Refl_exists_weyl

/-- **Exact Weyl Group Isomorphism:** `F4Weyl ≃* (IsKilling.rootSystem f4CartanC).weylGroup`. -/
def f4WeylGroupEquiv : F4Weyl ≃* f4WG := f4WeylGroupEquiv_exists.choose

lemma f4WeylGroupEquiv_smul (w : F4Weyl) (c : Fin 4 → ℤ) : (f4WeylGroupEquiv w) • f4LatWt c = f4LatWt (w • c) :=
  f4WeylGroupEquiv_exists.choose_spec w c

lemma f4WeylGroupEquiv_sign (w : F4Weyl) : weylSign (IsKilling.rootSystem f4CartanC) (f4WeylGroupEquiv w) = (f4WeylSign w : ℤ) := by
  have hw : w ∈ Subgroup.closure (Set.range f4SimpleRefl) := by rw [f4SimpleRefl_closure_eq_top]; trivial
  have hsign1 : weylSign (IsKilling.rootSystem f4CartanC) 1 = 1 := by
    unfold weylSign; rw [show LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem f4CartanC) (1 : f4WG).1).toLinearMap = 1 from LinearMap.det_id]; norm_num
  have hgen (i : Fin 4) : f4WeylGroupEquiv (f4SimpleRefl i) = weylGroup.ofIdx (IsKilling.rootSystem f4CartanC) (f4SimpleRoot i) :=
    f4WG_ext fun x => (f4WeylGroupEquiv_smul (f4SimpleRefl i) x).trans (f4SimpleRefl_wg_smul i x).symm
  refine Subgroup.closure_induction (p := fun u _ => weylSign (IsKilling.rootSystem f4CartanC) (f4WeylGroupEquiv u) = (f4WeylSign u : ℤ))
    (by rintro _ ⟨i, rfl⟩; rw [hgen i, weylSign_ofIdx, f4SimpleRefl_sign]; simp)
    (by rw [map_one, hsign1, map_one]; simp)
    (fun a b _ _ ha hb => by rw [map_mul, weylSign_mul, ha, hb, map_mul, Units.val_mul])
    (fun a _ ha => by
      have h1 : weylSign (IsKilling.rootSystem f4CartanC) (f4WeylGroupEquiv a) * weylSign (IsKilling.rootSystem f4CartanC) (f4WeylGroupEquiv a⁻¹) = 1 := by
        rw [← weylSign_mul, ← map_mul, mul_inv_cancel, map_one, hsign1]
      have h2 : (f4WeylSign a : ℤ) * (f4WeylSign a⁻¹ : ℤ) = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      rw [ha] at h1; rcases Int.units_eq_one_or (f4WeylSign a) with hs | hs <;> simp [hs] at h1 h2 ⊢ <;> omega) hw

/-- Torus evaluation ring homomorphism `evalF4Torus ψ : ℤ[h*] →ₐ[ℤ] ℂ`. -/
def f4TorusLie (ψ : Fin 4 → ℝ) : f4CartanC := Complex.I • f4CartanH' (fun k => (ψ k : ℂ))
def evalF4Torus (ψ : Fin 4 → ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ f4CartanC) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ f4CartanC)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (f4TorusLie ψ)), map_one' := by simp, map_mul' := fun _ _ => by simp [Complex.exp_add] }

lemma evalF4Torus_single (ψ : Fin 4 → ℝ) (μ : Module.Dual ℂ f4CartanC) (c : ℤ) :
    evalF4Torus ψ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (f4TorusLie ψ)) := by simp [evalF4Torus]
lemma evalF4Torus_latWt (ψ : Fin 4 → ℝ) (c : Fin 4 → ℤ) :
    Complex.exp (f4LatWt c (f4TorusLie ψ)) = torusChar 4 c (f4SO8ToTorus ψ) := by
  have htc : torusChar 4 c (f4SO8ToTorus ψ) = Complex.exp ((((∑ i : Fin 4, (c i : ℝ) * f4SO8ToTorus ψ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
  have hdot : (∑ i : Fin 4, (c i : ℝ) * f4SO8ToTorus ψ i) = (1 / 2 : ℝ) * (∑ i : Fin 4, (f4ToU c i : ℝ) * ψ i) := by
    simp only [f4SO8ToTorus, f4ToU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  rw [htc, hdot]; congr 1; simp only [f4TorusLie, map_smul, f4LatWt, f4WtFun_cartanH', smul_eq_mul, f4LatVec, dotProduct, Fin.sum_univ_four]; push_cast; ring

/-- **Universal `F₄` Complex Weyl Character & Dimension Bridge:** for EVERY finite-dimensional
irreducible `F4C`-module `M` of dominant highest weight `f4LatWt (f4DomWeight lam)`,
`evalF4Torus ψ (formalChar f4CartanC M) = f4WeylChar lam (f4SO8ToTorus ψ)` and `finrank ℂ M = f4WeylDim lam`. -/
theorem f4_irred_formalChar_eq_weylChar {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule F4C M] [LieModule ℂ F4C M] [LieModule.IsIrreducible ℂ F4C M]
    {lam : Fin 4 → ℕ} {v : M} (hv : IsHighestWeightVector f4PosBase v (f4LatWt (f4DomWeight lam))) :
    (∀ ψ : Fin 4 → ℝ, evalF4Torus ψ (formalChar f4CartanC M) = f4WeylChar lam (f4SO8ToTorus ψ)) ∧
    (Module.finrank ℂ M : ℂ) = f4WeylChar lam 0 := by
  have : Finite f4WG := finite_weylGroup_charZero (H := f4CartanC)
  let _ : Fintype f4WG := Fintype.ofFinite _
  have hW := (charZero_weyl_character_formula f4PosBase hv).1
  have hevalAlt (s : Fin 4 → ℤ) (ψ : Fin 4 → ℝ) :
      evalF4Torus ψ (WeylDimension.weylAlt (IsKilling.rootSystem f4CartanC) (f4LatWt s)) = f4WeylAlt s (f4SO8ToTorus ψ) := by
    unfold WeylDimension.weylAlt; rw [map_sum]; symm; unfold f4WeylAlt weylAlt
    refine Fintype.sum_equiv f4WeylGroupEquiv.toEquiv _ _ fun w => ?_
    change ((f4WeylSign w : ℤ) : ℂ) * torusChar 4 (w • s) (f4SO8ToTorus ψ) =
      evalF4Torus ψ (weylSign (IsKilling.rootSystem f4CartanC) (f4WeylGroupEquiv w) • AddMonoidAlgebra.single ((f4WeylGroupEquiv w) • f4LatWt s) 1)
    rw [f4WeylGroupEquiv_sign, f4WeylGroupEquiv_smul, map_zsmul, evalF4Torus_single, zsmul_eq_mul, Int.cast_one, one_mul, evalF4Torus_latWt]
  let toSO8 (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![2 * θ 0 - θ 1 - θ 2 - θ 3, θ 1, θ 2, θ 3]
  have hinv (θ : Fin 4 → ℝ) : f4SO8ToTorus (toSO8 θ) = θ := funext fun i => by fin_cases i <;> (simp [f4SO8ToTorus, toSO8]; try ring)
  have hsum (ψ : Fin 4 → ℝ) : evalF4Torus ψ (formalChar f4CartanC M) =
      ∑ μ ∈ (formalChar f4CartanC M).coeff.support, ((formalChar f4CartanC M).coeff μ : ℂ) * Complex.exp (μ (f4TorusLie ψ)) := by
    rw [evalF4Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun μ _ => by simp [zsmul_eq_mul]
  have hcont_eval : Continuous fun θ : Fin 4 → ℝ => evalF4Torus (toSO8 θ) (formalChar f4CartanC M) := by
    simp_rw [hsum]; refine continuous_finsetSum _ fun μ _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
    have hlin (θ : Fin 4 → ℝ) : μ (f4TorusLie (toSO8 θ)) = ∑ k : Fin 4, ((toSO8 θ k : ℝ) : ℂ) * (Complex.I * μ (f4CartanH' (Pi.single k 1))) := by
      rw [f4TorusLie, map_smul, f4CartanH'_expand, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hlin]; refine continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp ?_).mul continuous_const
    fin_cases k
    · exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)).sub (continuous_apply 2)).sub (continuous_apply 3))
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_apply 3
  have hθ (θ : Fin 4 → ℝ) : evalF4Torus (toSO8 θ) (formalChar f4CartanC M) = f4WeylChar lam θ :=
    eq_of_f4WeylDenom_mul_eq hcont_eval (f4WeylChar_props lam).1 (fun φ => by
      have hev := congrArg (evalF4Torus (toSO8 φ)) hW
      rw [map_mul, weylRho_f4_eq, ← f4LatWt_add, add_comm (f4DomWeight lam) f4Rho, hevalAlt, hevalAlt, hinv] at hev
      have hden : f4WeylDenom φ = f4WeylAlt f4Rho φ := rfl
      rw [hden, hev, ← (f4WeylChar_props lam).2.2.2.2.2 φ, mul_comm, hden]) θ
  have hψ (ψ : Fin 4 → ℝ) : evalF4Torus ψ (formalChar f4CartanC M) = f4WeylChar lam (f4SO8ToTorus ψ) := by
    have hto : toSO8 (f4SO8ToTorus ψ) = ψ := funext fun i => by fin_cases i <;> (simp [toSO8, f4SO8ToTorus]; try ring)
    simpa [hto] using hθ (f4SO8ToTorus ψ)
  refine ⟨hψ, ?_⟩
  have h0 := hψ 0
  have hev0 : evalF4Torus 0 (formalChar f4CartanC M) = (Module.finrank ℂ M : ℂ) := by
    have ht0 : f4TorusLie 0 = 0 := by
      rw [f4TorusLie, show (fun k : Fin 4 => (((0 : Fin 4 → ℝ) k : ℝ) : ℂ)) = 0 from funext fun _ => by simp, show f4CartanH' 0 = 0 from map_zero f4CartanEquiv, smul_zero]
    rw [hsum 0]; simp only [ht0, map_zero, Complex.exp_zero, mul_one]
    have hs : ∑ μ ∈ (formalChar f4CartanC M).coeff.support, ((formalChar f4CartanC M).coeff μ : ℂ) = (((formalChar f4CartanC M).coeff.sum fun _ c => c : ℤ) : ℂ) := by
      simp [Finsupp.sum]
    rw [hs, formalChar_sum_eq_finrank f4CartanC M]; simp
  rw [hev0, show f4SO8ToTorus 0 = 0 from funext fun i => by fin_cases i <;> simp [f4SO8ToTorus]] at h0
  exact h0

end
end EverythingIsALie.CompactLie.F4Haar
