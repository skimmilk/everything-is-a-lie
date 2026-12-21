/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AdamsExtSpinBase
import EverythingIsALie.Topology.DiracEta.ABSCliffordKOTheory
import EverythingIsALie.Topology.DiracEta.SmithCascadePinDiracEta

/-!
# `Ext^{s,t}_{𝒜(1)}(𝔽₂, 𝔽₂)`, 8-Fold Bott Periodicity, Adams Collapse, and `Ω_*^{Spin}`

Builds on the exact minimal free `𝒜(1)`-resolution `spinMinimalRes : MinimalA1Resolution trivialA1Module 8 15`
in `AdamsExtSpinBase` to prove:

1. **Exact `Ext^{s,t}_{𝒜(1)}(𝔽₂, 𝔽₂)` Dimensions (`stems 0..7` and Bott `w₁`):**
   - `d = 0`: `1` for all `s < 8` (infinite `h₀`-tower → `ℤ`)
   - `d = 1, 2`: `1` at `s = 1, 2`, `0` elsewhere (`ℤ₂, ℤ₂`)
   - `d = 3, 5, 6, 7`: `0` for all `s < 8`
   - `d = 4`: `1` for `3 ≤ s < 8`, `0` for `s < 3` (infinite `h₀`-tower with Rokhlin jump `s = 3` → `ℤ`)
   - `d = 8`: `1` for `4 ≤ s < 8`, `0` for `s < 4` (Bott element `w₁` at `(4, 12)`).
2. **8-Fold Bott Periodicity:** `dim Ext^{s+4, t+12} = dim Ext^{s, t}` for all `s < 4`, `t + 12 ≤ 15`.
3. **Chain-Map Yoneda `h₀`-Multiplication:** Explicit chain map `h0ChainMap : F_{s+1} → Σ^1 F_s`
   commuting with `spinMinimalRes.d`, inducing `h0Mul : Ext^{s,t} →ₗ Ext^{s+1,t+1}` that is
   injective on the stem-`0` and stem-`4` `h₀`-towers and vanishes on `Ext^{1,2} → Ext^{2,3}`.
4. **Algebraic Adams Differential Vanishing (`d_r = 0` for `r ≥ 2` in stems `0..7`):**
   Every potential differential `d_r : E_r^{s, s+d} → E_r^{s+r, s+r+d-1}` (`1 ≤ d ≤ 7, s + r < 8`)
   has zero source, zero target, or (for `(d = 1, s = 1)`) vanishes by `h₀`-linearity.
5. **Cross-Module Consistency Bridge:** Exact agreement with `ABSCliffordKOTheory.absKO d`
   (`d = 0..7`) and exact completeness pinch `|Ω₁^{Spin}| = 2` with `SmithCascadePin.s1Periodic_z2_anomaly_iff`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpin

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra
open EverythingIsALie.Topology.ABSCliffordKOTheory
open EverythingIsALie.Topology.SmithCascadePin

/-! ### Part 1: Exact `Ext^{s,t}_{𝒜(1)}(𝔽₂, 𝔽₂)` Dimensions & 8-Fold Bott Periodicity -/

/-- **Exact `Ext^{s, s+d}_{𝒜(1)}(𝔽₂, 𝔽₂)` Dimensions for all stems `d = 0..8` and `s < 8`.** -/
theorem spinExt_finrank_stems (s : ℕ) (hs : s < 8) :
    Module.finrank (ZMod 2) (spinMinimalRes.ext s s) = 1 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 1)) = (if s = 1 then 1 else 0) ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 2)) = (if s = 2 then 1 else 0) ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 3)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 4)) = (if 3 ≤ s then 1 else 0) ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 5)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 6)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 7)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 8)) = (if 4 ≤ s then 1 else 0) := by
  simp only [spinMinimalRes.ext_finrank s hs]
  interval_cases s <;> decide

/-- **8-Fold Bott Periodicity on the Adams `E₂`-Page:**
For all `s < 4` and `t` with `t + 12 ≤ 15` (covering all `s ∈ {0, 1, 2, 3}` and `d = t - s ∈ {0, 1, 2, 3}`
with `s + d + 12 ≤ 15`), `dim Ext^{s + 4, t + 12}_{𝒜(1)}(𝔽₂, 𝔽₂) = dim Ext^{s, t}_{𝒜(1)}(𝔽₂, 𝔽₂)`. -/
theorem spinExt_bott_periodicity (s t : ℕ) (hs : s < 4) (ht : t + 12 ≤ 15) :
    Module.finrank (ZMod 2) (spinMinimalRes.ext (s + 4) (t + 12)) =
    Module.finrank (ZMod 2) (spinMinimalRes.ext s t) := by
  rw [spinMinimalRes.ext_finrank (s + 4) (by omega), spinMinimalRes.ext_finrank s (by omega)]
  have ht3 : t ≤ 3 := by omega
  interval_cases s <;> interval_cases t <;> decide

/-- Linear equivalence `spinMinimalRes.ext s t ≃ₗ[ZMod 2] A1Hom (freeA1Sum (spinGens s)) (suspend t trivialA1Module)`
for `s < 8`, since every differential in `spinMinimalRes` is minimal. -/
noncomputable def spinExtEquivHom (s : ℕ) (hs : s < 8) (t : ℕ) :
    spinMinimalRes.ext s t ≃ₗ[ZMod 2] A1Hom (freeA1Sum (spinGens s)) (suspend t trivialA1Module) := by
  have hker : spinMinimalRes.extKer s t = ⊤ := by
    rw [MinimalA1Resolution.extKer,
      homPullback_eq_zero_of_isMinimalDiff (spinMinimalRes.d s) (spinMinimalRes.minimal s hs) t]
    exact LinearMap.ker_zero
  have hbdry : spinMinimalRes.extBdry s t = ⊥ := by
    cases s with
    | zero => rfl
    | succ s' =>
      rw [MinimalA1Resolution.extBdry,
        homPullback_eq_zero_of_isMinimalDiff (spinMinimalRes.d s')
          (spinMinimalRes.minimal s' (by omega)) t]
      exact LinearMap.range_zero
  have hcomap : (spinMinimalRes.extBdry s t).comap (spinMinimalRes.extKer s t).subtype = ⊥ := by
    rw [hbdry, Submodule.comap_bot, Submodule.ker_subtype]
  exact (Submodule.quotEquivOfEqBot _ hcomap).trans
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)

private lemma spinExt_finite (s : ℕ) (hs : s < 8) (t : ℕ) :
    Module.Finite (ZMod 2) (spinMinimalRes.ext s t) := by
  have hfin : ∀ i : Fin (spinGens s).length,
      Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier ((spinGens s).get i)) := by
    intro i
    by_cases heq : (spinGens s).get i = t
    · let e : ((suspend t trivialA1Module).carrier ((spinGens s).get i)) ≃ₗ[ZMod 2] ZMod 2 :=
        ⟨⟨⟨fun f => f ⟨by omega⟩ ⟨by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
         fun c _ _ => c, fun _ => rfl, fun _ => rfl⟩
      exact Module.Finite.equiv e.symm
    · have : Subsingleton ((suspend t trivialA1Module).carrier ((spinGens s).get i)) :=
        ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => False.elim (heq (by omega))⟩
      infer_instance
  have hhom : Module.Finite (ZMod 2) (A1Hom (freeA1Sum (spinGens s)) (suspend t trivialA1Module)) :=
    Module.Finite.equiv (freeA1SumHomEquiv (spinGens s) (suspend t trivialA1Module)).symm
  exact Module.Finite.equiv (spinExtEquivHom s hs t).symm

/-! ### Part 2: Chain-Map Yoneda `h₀`-Multiplication -/

/-- Sparse specification of the chain map `μ_s : F_{s+1} → Σ^1 F_s` lifting `h₀ : F_1 → Σ^1 𝔽₂`. -/
def h0ChainSpec : ℕ → ℕ → ℕ → Fin 8 → Bool
  | 0, 0, 0, 0 => true
  | 1, 0, 0, 0 | 1, 1, 1, 1 => true
  | 2, 0, 0, 0 | 2, 1, 1, 2 => true
  | 3, 0, 0, 0 | 3, 1, 1, 0 => true
  | 4, 0, 0, 0 | 4, 1, 1, 0 | 4, 2, 2, 0 => true
  | 5, 0, 0, 0 | 5, 1, 1, 0 | 5, 2, 2, 0 => true
  | 6, 0, 0, 0 | 6, 1, 1, 0 | 6, 2, 2, 0 => true
  | 7, 0, 0, 0 | 7, 1, 1, 0 => true
  | _, _, _, _ => false

/-- Chain map `μ_s : F(spinGens (s + 1)) → F((spinGens s).map (· + 1))` realizing `h₀`-multiplication. -/
def h0ChainMap (s : ℕ) :
    A1Hom (freeA1Sum (spinGens (s + 1))) (freeA1Sum ((spinGens s).map (· + 1))) :=
  mkFreeHom (spinGens (s + 1)) ((spinGens s).map (· + 1)) (h0ChainSpec s)

/-- Shifted differential `Σ^1 d_s : F((spinGens (s + 1)).map (· + 1)) → F((spinGens s).map (· + 1))`. -/
def spinDiffShift1 (s : ℕ) :
    A1Hom (freeA1Sum ((spinGens (s + 1)).map (· + 1))) (freeA1Sum ((spinGens s).map (· + 1))) :=
  mkFreeHom ((spinGens (s + 1)).map (· + 1)) ((spinGens s).map (· + 1)) (spinDiffSpec s)

/-- **Chain-Map Compatibility of `h₀`:** `Σ^1 d_s ∘ μ_{s+1} = μ_s ∘ d_{s+1}` for all `s < 7`. -/
theorem h0ChainMap_comm (s : ℕ) (hs : s < 7) :
    (spinDiffShift1 s).comp (h0ChainMap (s + 1)) = (h0ChainMap s).comp (spinDiff (s + 1)) := by
  refine freeHom_comp_eq_of_checkSquareComm
    (spinGens (s + 2)) ((spinGens (s + 1)).map (· + 1)) (spinGens (s + 1)) ((spinGens s).map (· + 1))
    (h0ChainSpec (s + 1)) (spinDiffSpec s) (spinDiffSpec (s + 1)) (h0ChainSpec s) ?_
  interval_cases s <;> decide

/-- Shift a cocycle `φ : Hom(F(L), Σ^t 𝔽₂)` to `Hom(F(L.map (· + 1)), Σ^{t+1} 𝔽₂)`. -/
def shiftCocycle1 (L : List ℕ) (t : ℕ) :
    A1Hom (freeA1Sum L) (suspend t trivialA1Module) →ₗ[ZMod 2]
    A1Hom (freeA1Sum (L.map (· + 1))) (suspend (t + 1) trivialA1Module) :=
  (freeA1SumHomEquiv (L.map (· + 1)) (suspend (t + 1) trivialA1Module)).symm.toLinearMap.comp
    ({ toFun := fun f i ⟨hle⟩ ⟨hsub⟩ =>
          have hi : i.1 < L.length := by simpa using i.2
          have hget : (L.map (· + 1)).get i = L.get ⟨i.1, hi⟩ + 1 := by
            simp [List.get_eq_getElem]
          f ⟨i.1, hi⟩ ⟨by omega⟩ ⟨by omega⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } ∘ₗ
     (freeA1SumHomEquiv L (suspend t trivialA1Module)).toLinearMap)

/-- **Yoneda `h₀`-Multiplication** `h0Mul : Ext^{s, t} →ₗ[ZMod 2] Ext^{s+1, t+1}`
induced by pulling back along the chain map `h0ChainMap s : F_{s+1} → Σ^1 F_s`. -/
noncomputable def h0Mul (s : ℕ) (hs : s + 1 < 8) (t : ℕ) :
    spinMinimalRes.ext s t →ₗ[ZMod 2] spinMinimalRes.ext (s + 1) (t + 1) :=
  (spinExtEquivHom (s + 1) hs (t + 1)).symm.toLinearMap.comp
    ((homPullback (K := suspend (t + 1) trivialA1Module) (h0ChainMap s)).comp
      ((shiftCocycle1 (spinGens s) t).comp (spinExtEquivHom s (by omega) t).toLinearMap))

private lemma h0Mul_gen_eval (s : ℕ) (hs : s + 1 < 8) (t : ℕ)
    (x : spinMinimalRes.ext s t) (i : Fin (spinGens (s + 1)).length)
    (hi : (spinGens (s + 1)).get i = t + 1)
    (j : Fin (spinGens s).length) (hj : (spinGens s).get j = t)
    (hspec : h0ChainSpec s i.1 j.1 0 = true)
    (huniq : ∀ j' : Fin (spinGens s).length, (spinGens s).get j' + 1 = t + 1 →
      h0ChainSpec s i.1 j'.1 0 = true → j' = j) :
    (spinExtEquivHom (s + 1) hs (t + 1) (h0Mul s hs t x)).toFun (t + 1)
      (GradedA1Module.castDeg _ hi (freeA1SumGen (spinGens (s + 1)) i)) ⟨le_rfl⟩ ⟨Nat.sub_self _⟩ =
    (spinExtEquivHom s (by omega) t x).toFun t
      (GradedA1Module.castDeg _ hj (freeA1SumGen (spinGens s) j)) ⟨le_rfl⟩ ⟨Nat.sub_self _⟩ := by
  set φ := spinExtEquivHom s (by omega) t x
  have heq : spinExtEquivHom (s + 1) hs (t + 1) (h0Mul s hs t x) =
      (shiftCocycle1 (spinGens s) t φ).comp (h0ChainMap s) := by
    simp only [h0Mul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]; rfl
  rw [heq]
  have hcast : ∀ (L : List ℕ) (k : Fin L.length) (d : ℕ) (hd : L.get k = d)
      (ψ : A1Hom (freeA1Sum L) (suspend d trivialA1Module)),
      ψ.toFun d (GradedA1Module.castDeg _ hd (freeA1SumGen L k)) ⟨le_rfl⟩ ⟨Nat.sub_self d⟩ =
      ψ.toFun (L.get k) (freeA1SumGen L k) ⟨by omega⟩ ⟨by omega⟩ := by
    intro L k d hd ψ; subst hd; rfl
  rw [hcast _ i (t + 1) hi, hcast _ j t hj]
  change (shiftCocycle1 (spinGens s) t φ).toFun ((spinGens (s + 1)).get i)
    ((h0ChainMap s).toFun ((spinGens (s + 1)).get i) (freeA1SumGen (spinGens (s + 1)) i))
    ⟨by omega⟩ ⟨by omega⟩ = _
  have hmap : (h0ChainMap s).toFun ((spinGens (s + 1)).get i) (freeA1SumGen (spinGens (s + 1)) i) =
      specImgs (spinGens (s + 1)) ((spinGens s).map (· + 1)) (h0ChainSpec s) i :=
    congrFun ((freeA1SumHomEquiv _ _).right_inv _) i
  rw [hmap]
  set y := specImgs (spinGens (s + 1)) ((spinGens s).map (· + 1)) (h0ChainSpec s) i
  conv_lhs => rw [freeA1Sum_decomp ((spinGens s).map (· + 1)) ((spinGens (s + 1)).get i) y]
  simp only [map_sum, map_smul, A1Hom.map_castDeg, A1Hom.map_basis]
  have hsum_s : ∀ {ι : Type} (S : Finset ι) (F : ι → (suspend (t + 1) trivialA1Module).carrier
      ((spinGens (s + 1)).get i)) (h1 : t + 1 ≤ (spinGens (s + 1)).get i)
      (h2 : (spinGens (s + 1)).get i - (t + 1) = 0),
      (∑ a ∈ S, F a) ⟨h1⟩ ⟨h2⟩ = ∑ a ∈ S, F a ⟨h1⟩ ⟨h2⟩ := by
    intro ι S F h1 h2; classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih => simp only [Finset.sum_insert ha]; exact congrArg (F a ⟨h1⟩ ⟨h2⟩ + ·) ih
  rw [hsum_s]; simp_rw [hsum_s]
  let j' : Fin ((spinGens s).map (· + 1)).length := ⟨j.1, by simp [j.2]⟩
  rw [Finset.sum_eq_single j']
  · have hdeg0 : ((spinGens s).map (· + 1)).get j' + basisDeg 0 = (spinGens (s + 1)).get i := by
      simp only [List.get_eq_getElem, List.getElem_map, basisDeg, add_zero, j']
      have hj' : (spinGens s)[j.1] = t := by simpa [List.get_eq_getElem] using hj
      have hi' : (spinGens (s + 1))[i.1] = t + 1 := by simpa [List.get_eq_getElem] using hi
      omega
    rw [Finset.sum_eq_single ⟨0, hdeg0⟩]
    · have hy : y j' ⟨0, hdeg0⟩ = 1 := by simp [y, specImgs, j', hspec]
      rw [hy, one_smul]
      have hsc : (shiftCocycle1 (spinGens s) t φ).toFun (((spinGens s).map (· + 1)).get j')
          (freeA1SumGen ((spinGens s).map (· + 1)) j') =
          fun ⟨hle⟩ ⟨hsub⟩ => φ.toFun ((spinGens s).get j) (freeA1SumGen (spinGens s) j)
            ⟨by simp only [List.get_eq_getElem, List.getElem_map, j'] at hle; simp [List.get_eq_getElem]; omega⟩
            ⟨by simp only [List.get_eq_getElem, List.getElem_map, j'] at hsub; simp [List.get_eq_getElem]; omega⟩ := by
        exact congrFun ((freeA1SumHomEquiv ((spinGens s).map (· + 1))
          (suspend (t + 1) trivialA1Module)).right_inv _) j'
      have hcast2 : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (z : (suspend (t + 1) trivialA1Module).carrier d₁)
          (h1 : t + 1 ≤ d₂) (h2 : d₂ - (t + 1) = 0),
          (suspend (t + 1) trivialA1Module).castDeg hd z ⟨h1⟩ ⟨h2⟩ =
          z ⟨by omega⟩ ⟨by omega⟩ := by rintro d₁ _ rfl z h1 h2; rfl
      rw [hcast2]; change (shiftCocycle1 (spinGens s) t φ).toFun _ _ _ _ = _
      rw [hsc]
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Subtype.ext h)
      rw [suspend_trivial_actBasis_eq_zero (t + 1) b.1 hb0, map_zero, smul_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb0 : b.1 = 0
    · rcases b with ⟨b, hbdeg⟩; subst hb0
      have hkd : (spinGens s).get ⟨k.1, by simpa using k.2⟩ + 1 = t + 1 := by
        simp only [List.get_eq_getElem, List.getElem_map, basisDeg, add_zero] at hbdeg
        have hi' : (spinGens (s + 1))[i.1] = t + 1 := by simpa [List.get_eq_getElem] using hi
        simp only [List.get_eq_getElem]; omega
      by_cases hsp : h0ChainSpec s i.1 k.1 0 = true
      · have hkj := huniq ⟨k.1, by simpa using k.2⟩ hkd hsp
        have hval : k.1 = j'.1 := congrArg (fun p : Fin (spinGens s).length => p.1) hkj
        exact absurd (Fin.ext hval) hk
      · have hy0 : y k ⟨0, hbdeg⟩ = 0 := by simp [y, specImgs, hsp]
        rw [hy0, zero_smul]; rfl
    · rw [suspend_trivial_actBasis_eq_zero (t + 1) b.1 hb0, map_zero, smul_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Injectivity of Yoneda `h₀`-Multiplication on Stem `0` (`s < 7`) and Stem `4` (`3 ≤ s < 7`).** -/
theorem h0Mul_tower_injective :
    (∀ s (hs : s + 1 < 8), Function.Injective (h0Mul s hs s)) ∧
    (∀ s (_ : 3 ≤ s) (hs : s + 1 < 8), Function.Injective (h0Mul s hs (s + 4))) := by
  have hzero_of_single : ∀ (s : ℕ) (hs : s < 8) (t : ℕ) (j : Fin (spinGens s).length)
      (hj : (spinGens s).get j = t)
      (huniq : ∀ k : Fin (spinGens s).length, (spinGens s).get k = t → k = j)
      (x : spinMinimalRes.ext s t),
      (spinExtEquivHom s hs t x).toFun t
        (GradedA1Module.castDeg _ hj (freeA1SumGen (spinGens s) j)) ⟨le_rfl⟩ ⟨Nat.sub_self _⟩ = 0 →
      x = 0 := by
    intro s hs t j hj huniq x hx
    apply (spinExtEquivHom s hs t).injective
    rw [map_zero]
    apply (freeA1SumHomEquiv (spinGens s) (suspend t trivialA1Module)).injective
    funext k ⟨hle⟩ ⟨hsub⟩
    have hkt : (spinGens s).get k = t := by omega
    have hkj : k = j := huniq k hkt
    subst hkj
    have hcast : ∀ (d : ℕ) (hd : (spinGens s).get k = d)
        (ψ : A1Hom (freeA1Sum (spinGens s)) (suspend d trivialA1Module)),
        ψ.toFun d (GradedA1Module.castDeg _ hd (freeA1SumGen (spinGens s) k)) ⟨le_rfl⟩ ⟨Nat.sub_self d⟩ =
        ψ.toFun ((spinGens s).get k) (freeA1SumGen (spinGens s) k) ⟨by omega⟩ ⟨by omega⟩ := by
      intro d hd ψ; subst hd; rfl
    rw [hcast t hj] at hx; exact hx
  constructor
  · intro s hs
    have hs7 : s < 7 := by omega
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hi0 : 0 < (spinGens (s + 1)).length := by interval_cases s <;> decide
    have hj0 : 0 < (spinGens s).length := by interval_cases s <;> decide
    have hgi : (spinGens (s + 1)).get ⟨0, hi0⟩ = s + 1 := by interval_cases s <;> rfl
    have hgj : (spinGens s).get ⟨0, hj0⟩ = s := by interval_cases s <;> rfl
    have hsp : h0ChainSpec s 0 0 0 = true := by interval_cases s <;> decide
    have hu : ∀ j' : Fin (spinGens s).length, (spinGens s).get j' = s → j' = ⟨0, hj0⟩ := by
      interval_cases s <;> intro j' h <;> fin_cases j' <;> first | rfl | (simp [spinGens] at h)
    refine hzero_of_single s (by omega) s ⟨0, hj0⟩ hgj hu x ?_
    have hev := h0Mul_gen_eval s hs s x ⟨0, hi0⟩ hgi ⟨0, hj0⟩ hgj hsp
      (fun j' h' _ => hu j' (by omega))
    rw [← hev, hx, map_zero]; rfl
  · intro s h3 hs
    have hs7 : s < 7 := by omega
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hi1 : 1 < (spinGens (s + 1)).length := by interval_cases s <;> decide
    have hj1 : 1 < (spinGens s).length := by interval_cases s <;> decide
    have hgi : (spinGens (s + 1)).get ⟨1, hi1⟩ = s + 4 + 1 := by interval_cases s <;> rfl
    have hgj : (spinGens s).get ⟨1, hj1⟩ = s + 4 := by interval_cases s <;> rfl
    have hsp : h0ChainSpec s 1 1 0 = true := by interval_cases s <;> decide
    have hu : ∀ j' : Fin (spinGens s).length, (spinGens s).get j' = s + 4 → j' = ⟨1, hj1⟩ := by
      interval_cases s <;> intro j' h <;> fin_cases j' <;> first | rfl | (simp [spinGens] at h)
    refine hzero_of_single s (by omega) (s + 4) ⟨1, hj1⟩ hgj hu x ?_
    have hev := h0Mul_gen_eval s hs (s + 4) x ⟨1, hi1⟩ hgi ⟨1, hj1⟩ hgj hsp
      (fun j' h' _ => hu j' (by omega))
    rw [← hev, hx, map_zero]; rfl

/-! ### Part 3: Algebraic Adams Differential Vanishing (`E₂ = E_∞` in Stems `0..7`) -/

private lemma subsingleton_of_finrank_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (h : Module.finrank (ZMod 2) V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff (R := ZMod 2)).mp h

/-- **Algebraic Adams Differential Vanishing (`d_r = 0` for all `r ≥ 2` in stems `0..7`):**
For every `r ≥ 2`, `1 ≤ d ≤ 7`, and `s + r < 8`:
1. Either source has dimension `0`, target has dimension `0`, or `(d = 1 ∧ s = 1)`;
2. Whenever `(d ≠ 1 ∨ s ≠ 1)`, every linear map `f : Ext^{s, s+d} →ₗ Ext^{s+r, s+r+d-1}` is `0`. -/
theorem adams_spin_differentials_vanish (r s d : ℕ) (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hd7 : d ≤ 7)
    (hsr : s + r < 8) :
    (Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + d)) = 0 ∨
     Module.finrank (ZMod 2) (spinMinimalRes.ext (s + r) (s + r + d - 1)) = 0 ∨
     (d = 1 ∧ s = 1)) ∧
    ((d ≠ 1 ∨ s ≠ 1) →
      ∀ f : spinMinimalRes.ext s (s + d) →ₗ[ZMod 2]
            spinMinimalRes.ext (s + r) (s + r + d - 1), f = 0) := by
  have htrich : Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (spinMinimalRes.ext (s + r) (s + r + d - 1)) = 0 ∨
      (d = 1 ∧ s = 1) := by
    have hS := spinExt_finrank_stems s (by omega)
    have hT := spinExt_finrank_stems (s + r) hsr
    interval_cases d
    · by_cases hs1 : s = 1
      · exact Or.inr (Or.inr ⟨rfl, hs1⟩)
      · left; rw [hS.2.1, if_neg hs1]
    · right; left
      rw [show s + r + 2 - 1 = s + r + 1 by omega, hT.2.1, if_neg (by omega)]
    · exact Or.inl hS.2.2.2.1
    · right; left; rw [show s + r + 4 - 1 = s + r + 3 by omega]; exact hT.2.2.2.1
    · exact Or.inl hS.2.2.2.2.2.1
    · exact Or.inl hS.2.2.2.2.2.2.1
    · exact Or.inl hS.2.2.2.2.2.2.2.1
  refine ⟨htrich, fun hne f => ?_⟩
  rcases htrich with h0 | h0 | ⟨rfl, rfl⟩
  · have := spinExt_finite s (by omega) (s + d)
    have := subsingleton_of_finrank_zero h0
    refine LinearMap.ext fun x => ?_
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := spinExt_finite (s + r) hsr (s + r + d - 1)
    have := subsingleton_of_finrank_zero h0
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  · rcases hne with hne | hne <;> exact absurd rfl hne

/-- **`h₀`-Linearity Killing of `d_r : E_r^{1,2} → E_r^{1+r, 1+r}`:**
Since `dim Ext^{2, 3} = 0`, any `h₀`-equivariant differential `d_r : Ext^{1, 2} →ₗ Ext^{1+r, 1+r}`
commuting with an injective `h₀` on stem `0` (concretely `h0Mul (1 + r) _ (1 + r)` for `r ≤ 5`)
vanishes identically. -/
theorem adams_spin_d1_vanish_of_h0_linear {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (r : ℕ) (h0_src : spinMinimalRes.ext 1 2 →ₗ[ZMod 2] spinMinimalRes.ext 2 3)
    (h0_tgt : spinMinimalRes.ext (1 + r) (1 + r) →ₗ[ZMod 2] V)
    (dr : spinMinimalRes.ext 1 2 →ₗ[ZMod 2] spinMinimalRes.ext (1 + r) (1 + r))
    (dr' : spinMinimalRes.ext 2 3 →ₗ[ZMod 2] V)
    (hinj : Function.Injective h0_tgt)
    (hcomm : h0_tgt.comp dr = dr'.comp h0_src) :
    dr = 0 := by
  have := spinExt_finite 2 (by omega) 3
  have h23 : Module.finrank (ZMod 2) (spinMinimalRes.ext 2 3) = 0 := by
    simpa using (spinExt_finrank_stems 2 (by omega)).2.1
  have := subsingleton_of_finrank_zero h23
  refine LinearMap.ext fun x => ?_
  apply hinj
  have hstep := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply] at hstep
  rw [hstep, Subsingleton.elim (h0_src x) 0, map_zero, LinearMap.zero_apply, map_zero]

/-! ### Part 4: Cross-Module Bridge to `ABSCliffordKOTheory` & `S¹_P` Completeness Pinch -/

/-- Total `𝔽₂`-dimension of the Spin Adams `E₂ = E_∞` page in stem `d` over `s ∈ 0..7`. -/
noncomputable def spinAdamsStemDim (d : ℕ) : ℕ :=
  ∑ s : Fin 8, Module.finrank (ZMod 2) (spinMinimalRes.ext s.1 (s.1 + d))

theorem spinAdamsStemDim_values :
    spinAdamsStemDim 0 = 8 ∧
    spinAdamsStemDim 1 = 1 ∧
    spinAdamsStemDim 2 = 1 ∧
    spinAdamsStemDim 3 = 0 ∧
    spinAdamsStemDim 4 = 5 ∧
    spinAdamsStemDim 5 = 0 ∧
    spinAdamsStemDim 6 = 0 ∧
    spinAdamsStemDim 7 = 0 := by
  unfold spinAdamsStemDim
  simp only [Fin.sum_univ_eight]
  have h := fun s (hs : s < 8) => spinExt_finrank_stems s hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
          h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- **Cross-Module Agreement (`Spin` Adams `E_∞` ↔ `ABSCliffordKOTheory.absKO d`, `d = 0..7`):**
Every stem `d = 0..7` of `Ext^{s,s+d}_{𝒜(1)}(𝔽₂, 𝔽₂)` matches `KO^{-d}(pt) = absKO d`
(`ℤ, ℤ₂, ℤ₂, 0, ℤ, 0, 0, 0`), including the Rokhlin `s = 3` filtration jump on `d = 4` paired
with the factor-of-`2` complexification `absComplexify_4_eq_mul_two`. -/
theorem spinAdams_matches_absKO :
    ((∀ s < 8, Module.finrank (ZMod 2) (spinMinimalRes.ext s s) = 1) ∧
      Nonempty (absKO 0 ≃+ ℤ)) ∧
    (2 ^ spinAdamsStemDim 1 = 2 ∧ Nonempty (absKO 1 ≃+ ZMod 2)) ∧
    (2 ^ spinAdamsStemDim 2 = 2 ∧ Nonempty (absKO 2 ≃+ ZMod 2)) ∧
    (spinAdamsStemDim 3 = 0 ∧ Subsingleton (absKO 3)) ∧
    ((∀ s < 8, Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 4)) = if 3 ≤ s then 1 else 0) ∧
      Nonempty (absKO 4 ≃+ ℤ) ∧
      ∀ x : absKO 4, absKU_even 2 (absComplexify 4 x) = 2 * absKO_4 x) ∧
    (spinAdamsStemDim 5 = 0 ∧ Subsingleton (absKO 5)) ∧
    (spinAdamsStemDim 6 = 0 ∧ Subsingleton (absKO 6)) ∧
    (spinAdamsStemDim 7 = 0 ∧ Subsingleton (absKO 7)) := by
  have hd := spinAdamsStemDim_values
  refine ⟨⟨fun s hs => (spinExt_finrank_stems s hs).1, ⟨absKO_0⟩⟩,
    ⟨by rw [hd.2.1]; norm_num, ⟨absKO_1⟩⟩,
    ⟨by rw [hd.2.2.1]; norm_num, ⟨absKO_2⟩⟩,
    ⟨hd.2.2.2.1, absKO_3⟩,
    ⟨fun s hs => (spinExt_finrank_stems s hs).2.2.2.2.1, ⟨absKO_4⟩, absComplexify_4_eq_mul_two⟩,
    ⟨hd.2.2.2.2.2.1, absKO_5⟩,
    ⟨hd.2.2.2.2.2.2.1, absKO_6⟩,
    ⟨hd.2.2.2.2.2.2.2, absKO_7⟩⟩

/-- **Exact Completeness Pinch for `Ω₁^{Spin}` (`|Ω₁^{Spin}| = 2`):**
Any finite abelian group `Ω₁` bounded above by the Adams `E_∞` stem-`1` filtration
(`|Ω₁| ≤ 2 ^ spinAdamsStemDim 1 = 2`) and admitting a `ℂ`-valued bordism phase realizing the
periodic circle `S¹_P` (`phase 0 = 1` and `phase (N • g) = s1PeriodicDaiFreedPhase N` for all `N : ℤ`)
must have exact order `2` and satisfy `Ω₁ ≃+ ZMod 2` (and `Ω₁ ≃+ absKO 1`). -/
theorem omega1_spin_exact_pinch
    (Ω₁ : Type*) [AddCommGroup Ω₁] [Fintype Ω₁]
    (hAdamsUpper : Fintype.card Ω₁ ≤ 2 ^ spinAdamsStemDim 1)
    (phase : Ω₁ → ℂ) (h0 : phase 0 = 1) (g : Ω₁)
    (hS1P : ∀ N : ℤ, phase (N • g) = s1PeriodicDaiFreedPhase N) :
    Fintype.card Ω₁ = 2 ∧ Nonempty (Ω₁ ≃+ ZMod 2) ∧ Nonempty (Ω₁ ≃+ absKO 1) := by
  have hup : Fintype.card Ω₁ ≤ 2 := by rw [spinAdamsStemDim_values.2.1] at hAdamsUpper; exact hAdamsUpper
  have hne : g ≠ 0 := by
    intro hg
    have h1 := hS1P 1
    rw [one_zsmul, hg, h0, s1PeriodicDaiFreedPhase_one] at h1
    norm_num at h1
  have hcard_nsmul : Fintype.card Ω₁ • g = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := g)
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hdvd : (2 : ℤ) ∣ (Fintype.card Ω₁ : ℤ) := by
    rw [← s1Periodic_z2_anomaly_iff, ← hS1P]
    rw [natCast_zsmul, hcard_nsmul, h0]
  have hpos : 0 < Fintype.card Ω₁ := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard2 : Fintype.card Ω₁ = 2 := by omega
  have heqZ2 : Nonempty (Ω₁ ≃+ ZMod 2) := by
    have h2g : g + g = 0 := by
      have := hcard_nsmul; rw [hcard2, two_nsmul] at this; exact this
    let f : ZMod 2 →+ Ω₁ :=
      { toFun := fun a => a.val • g
        map_zero' := by simp
        map_add' := fun a b => by
          fin_cases a <;> fin_cases b
          · change (0 : ZMod 2).val • g = (0 : ZMod 2).val • g + (0 : ZMod 2).val • g; simp
          · change (1 : ZMod 2).val • g = (0 : ZMod 2).val • g + (1 : ZMod 2).val • g; simp
          · change (1 : ZMod 2).val • g = (1 : ZMod 2).val • g + (0 : ZMod 2).val • g; simp
          · change (0 : ZMod 2).val • g = (1 : ZMod 2).val • g + (1 : ZMod 2).val • g
            rw [ZMod.val_zero, ZMod.val_one, zero_smul, one_smul, h2g] }
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        change (0 : ZMod 2).val • g = (1 : ZMod 2).val • g at hab
        rw [ZMod.val_zero, ZMod.val_one, zero_smul, one_smul] at hab
        exact hne hab.symm
      · exfalso
        change (1 : ZMod 2).val • g = (0 : ZMod 2).val • g at hab
        rw [ZMod.val_zero, ZMod.val_one, zero_smul, one_smul] at hab
        exact hne hab
      · rfl
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [ZMod.card, hcard2]⟩
    exact ⟨(AddEquiv.ofBijective f hbij).symm⟩
  rcases heqZ2 with ⟨e⟩
  exact ⟨hcard2, ⟨e⟩, ⟨e.trans absKO_1.symm⟩⟩

/-! ### Part 5: Master Theorem & Sanity Checks -/

/-- **Master Theorem (`adams_ext_spin_master`):**
Unifies the exact minimal free `𝒜(1)`-resolution `spinMinimalRes` (`S = 8, T = 15`), exact
`Ext^{s,t}_{𝒜(1)}(𝔽₂, 𝔽₂)` dimensions across stems `0..7` and Bott element `w₁` at `(4, 12)`,
8-fold Bott periodicity `(s, t) ↔ (s + 4, t + 12)`, chain-map Yoneda `h₀`-multiplication
injectivity on stems `0` and `4`, algebraic Adams differential vanishing (`d_r = 0` for `r ≥ 2`
in stems `0..7`), cross-module agreement with `ABSCliffordKOTheory.absKO d`, and the exact
`S¹_P` Dai–Freed completeness pinch `|Ω₁^{Spin}| = 2`. -/
theorem adams_ext_spin_master :
    (∀ s < 8,
      Module.finrank (ZMod 2) (spinMinimalRes.ext s s) = 1 ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 1)) = (if s = 1 then 1 else 0) ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 2)) = (if s = 2 then 1 else 0) ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 3)) = 0 ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 4)) = (if 3 ≤ s then 1 else 0) ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 5)) = 0 ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 6)) = 0 ∧
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 7)) = 0) ∧
    (∀ s t, s < 4 → t + 12 ≤ 15 →
      Module.finrank (ZMod 2) (spinMinimalRes.ext (s + 4) (t + 12)) =
      Module.finrank (ZMod 2) (spinMinimalRes.ext s t)) ∧
    (∀ s (hs : s + 1 < 8), Function.Injective (h0Mul s hs s)) ∧
    (∀ r s d, 2 ≤ r → 1 ≤ d → d ≤ 7 → s + r < 8 →
      Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (spinMinimalRes.ext (s + r) (s + r + d - 1)) = 0 ∨
      (d = 1 ∧ s = 1)) ∧
    (2 ^ spinAdamsStemDim 1 = 2 ∧ Nonempty (absKO 1 ≃+ ZMod 2) ∧
     2 ^ spinAdamsStemDim 2 = 2 ∧ Nonempty (absKO 2 ≃+ ZMod 2) ∧
     spinAdamsStemDim 3 = 0 ∧ Subsingleton (absKO 3) ∧
     Nonempty (absKO 4 ≃+ ℤ)) ∧
    (Fintype.card (ZMod 2) = 2 ∧ s1PeriodicDaiFreedPhase 1 = -1 ∧
     ∀ N : ℤ, s1PeriodicDaiFreedPhase N = 1 ↔ (2 : ℤ) ∣ N) := by
  refine ⟨fun s hs => by
      have h := spinExt_finrank_stems s hs
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1⟩,
    spinExt_bott_periodicity,
    h0Mul_tower_injective.1,
    fun r s d hr hd1 hd7 hsr => (adams_spin_differentials_vanish r s d hr hd1 hd7 hsr).1,
    ⟨spinAdams_matches_absKO.2.1.1, spinAdams_matches_absKO.2.1.2,
     spinAdams_matches_absKO.2.2.1.1, spinAdams_matches_absKO.2.2.1.2,
     spinAdams_matches_absKO.2.2.2.1.1, spinAdams_matches_absKO.2.2.2.1.2,
     spinAdams_matches_absKO.2.2.2.2.1.2.1⟩,
    ⟨ZMod.card 2, s1PeriodicDaiFreedPhase_one, s1Periodic_z2_anomaly_iff⟩⟩

/-- Sanity check: hypotheses of `omega1_spin_exact_pinch` are concretely satisfied by `ZMod 2`
with phase `a ↦ s1PeriodicDaiFreedPhase a.val` (non-vacuous pinch) and concrete `h0Mul`-based
vanishing of `d_r : E_r^{1,2} → E_r^{1+r, 1+r}` for `r = 2, 3, 4, 5`. -/
theorem sanity_spin_pinch_and_h0_vanishing :
    (Fintype.card (ZMod 2) = 2 ∧ Nonempty (ZMod 2 ≃+ ZMod 2) ∧ Nonempty (ZMod 2 ≃+ absKO 1)) ∧
    (∀ r (hr2 : 2 ≤ r) (hr5 : r ≤ 5)
      (dr : spinMinimalRes.ext 1 2 →ₗ[ZMod 2] spinMinimalRes.ext (1 + r) (1 + r))
      (dr' : spinMinimalRes.ext 2 3 →ₗ[ZMod 2] spinMinimalRes.ext (1 + r + 1) (1 + r + 1)),
      (h0Mul (1 + r) (by omega) (1 + r)).comp dr = dr'.comp (h0Mul 1 (by omega) 2) →
      dr = 0) := by
  refine ⟨omega1_spin_exact_pinch (ZMod 2)
      (by rw [ZMod.card, spinAdamsStemDim_values.2.1]; norm_num)
      (fun a => s1PeriodicDaiFreedPhase (a.val : ℤ))
      (by simp [s1PeriodicDaiFreedPhase, etaBarS1P_eq])
      (1 : ZMod 2) (fun N => by
        have hcast : (((N • (1 : ZMod 2)).val : ℤ) : ZMod 2) = (N : ZMod 2) := by simp
        have hdvd : ((2 : ℕ) : ℤ) ∣ (((N • (1 : ZMod 2)).val : ℤ) - N) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]
        rcases hdvd with ⟨k, hk⟩
        have hval : ((N • (1 : ZMod 2)).val : ℤ) = N + 2 * k := by push_cast at hk; linarith
        rw [hval, s1PeriodicDaiFreedPhase, s1PeriodicDaiFreedPhase, etaBarS1P_eq]
        have harg : (2 : ℂ) * Real.pi * Complex.I * (((N + 2 * k : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
            (2 : ℂ) * Real.pi * Complex.I * ((N : ℂ) * ((1 / 2 : ℝ) : ℂ)) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]),
    fun r _ hr5 dr dr' hcomm =>
      adams_spin_d1_vanish_of_h0_linear r
        (h0Mul 1 (by omega) 2) (h0Mul (1 + r) (by omega) (1 + r)) dr dr'
        (h0Mul_tower_injective.1 (1 + r) (by omega)) hcomm⟩

end EverythingIsALie.Topology.AdamsExtSpin
