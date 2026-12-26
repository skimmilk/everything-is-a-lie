/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalKZSerreHelpers

/-!
# Rational Cohomology of `K(ℤ, m)` and `K(ℤ, k) ⊗ K(ℤ, 4 + k)`

Completes Serre's computation of the rational cohomology of Eilenberg–MacLane spaces `K(ℤ, m)`
(`m ≥ 1`) and the product `K(ℤ, k) ⊗ K(ℤ, 4 + k)` (`k ≥ 6`):

1. **Even-to-odd step (`kzStepEven`):** propagates polynomial `H^*(K(ℤ, m); ℚ) = ℚ[x]` (`m ≥ 2`
   even) to exterior `H^*(K(ℤ, m + 1); ℚ) = Λ(y)` via `d_{m+1}(x^{r+1}) = (r + 1) · x^r · y`.
2. **Full induction and stable range (`em_Z_ratNormCohomology_ring`, `em_Z_ratCohomology_self`,
   `em_Z_ratCohomology_ne_stable`):** for all `m ≥ 1` and `1 ≤ d < 2 * m`,
   `H^m(K(ℤ, m); ℚ) ≃ₗ[ℚ] ℚ` and `H^d(K(ℤ, m); ℚ) = 0` for `d ≠ m`.
3. **Product (`em_Z_prod_ratCohomology_vanish`, `em_Z_prod_ratCohomology_k`,
   `em_Z_prod_ratCohomology_k_add_4`):** computes `H^d(K(ℤ, k) ⊗ K(ℤ, 4 + k); ℚ)` for all
   `1 ≤ d ≤ k + 5` (`k ≥ 6`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open SymmetryPhysics.Topology.GeometricBordism KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop
open SimplicialEMPathSerre SimplicialSerre KanLoop RationalTopology RationalFilteredDGA RationalSerre RationalSerreExact
open scoped SSet.modelCategoryQuillen BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalKZ

/-! ### 1. Even-to-Odd Serre Inductive Step -/

private lemma pageCast_id {C : FilteredRatDGA} {r p n : ℕ} (hp : p = p) (hn : n = n) (x : C.Page r p n) :
    C.pageCast r hp hn x = x := rfl

private lemma ratNormCohomologyCast_id {S : SSet.{0}} {n : ℕ} (h : n = n) (x : RatNormCohomology S n) :
    ratNormCohomologyCast S h x = x := rfl

private lemma kzStepEven_hdX_pow {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0)
    (eF : ∀ r : ℕ, RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ)
    (y : RatNormCohomology (simplicialEM ℤ (m + 1)) (m + 1))
    (X : ∀ r : ℕ, (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) 0 (r * m))
    (X1 : (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) 0 m)
    (Y : ∀ r : ℕ, (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) (m + 1) (r * m))
    (hX1_def : X1 = (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) rfl (by ring : 0 + 1 * m = 0 + m) (X 1))
    (hY_def : ∀ r : ℕ, Y r = (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1)
      (p₁ := 0 + (m + 1)) (p₂ := m + 1) (n₁ := (0 + (m + 1)) + (r * m + 0)) (n₂ := (m + 1) + r * m)
      (Nat.zero_add (m + 1)) (by omega)
      ((ratSerreDGA (emPathFibration ℤ m)).eMul (m + 1) (q₁ := r * m) (q₂ := 0) (X r)
        (ratBaseClassEr (emPathFibration ℤ m) (m + 1) (m + 1) (by omega) y)))
    (hT : ∀ q, HasRatTrivialMonodromyAt (emPathTrivialFibration ℤ m) q)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E 2 p' q'))
    (hX_e2 : ∀ r, ratSerreE2Equiv (emPathTrivialFibration ℤ m) 0 (r * m) (hT (r * m)) (eF r)
      (pageM1Equiv (by omega : 1 ≤ m) hgap 0 (r * m) (dvd_mul_left m r) (X r)) = ratNormCohomologyOne _)
    (hY_e2 : ∀ r, ratSerreE2Equiv (emPathTrivialFibration ℤ m) (m + 1) (r * m) (hT (r * m)) (eF r)
      (pageM1Equiv (by omega : 1 ≤ m) hgap (m + 1) (r * m) (dvd_mul_left m r) (Y r)) = y)
    (hY0 : (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) rfl (by ring : (m + 1) + 0 * m = m + 1) (Y 0) =
      ratBaseClassEr (emPathFibration ℤ m) (m + 1) (m + 1) (by omega) y)
    (hdX1 : (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega)
      ((ratSerreDGA (emPathFibration ℤ m)).diff (m + 1) 0 (0 + m) X1) =
        ratBaseClassEr (emPathFibration ℤ m) (m + 1) (m + 1) (by omega) y)
    (hX_succ : ∀ r : ℕ, (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) rfl
      (by ring : (0 + 0) + (m + r * m) = 0 + (r + 1) * m)
      ((ratSerreDGA (emPathFibration ℤ m)).eMul (m + 1) X1 (X r)) = X (r + 1))
    (r : ℕ) :
    (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) (Nat.zero_add (m + 1)) (by ring : 0 + (r + 1) * m + 1 = (m + 1) + r * m)
      ((ratSerreDGA (emPathFibration ℤ m)).diff (m + 1) 0 (0 + (r + 1) * m) (X (r + 1))) = ((r + 1 : ℚ)) • Y r := by
  let p := emPathFibration ℤ m; let T := emPathTrivialFibration ℤ m; let C := ratSerreDGA p
  have hm1 : 1 ≤ m := by omega
  induction r with
  | zero =>
    apply (C.pageCast (m + 1) rfl (by ring : (m + 1) + 0 * m = m + 1)).injective
    rw [map_smul, show (((0 : ℕ) : ℚ) + 1) = 1 by norm_num, one_smul, hY0, ← hdX1, hX1_def,
      pageCast_diff, pageCast_trans, pageCast_trans]
  | succ r ih =>
    rw [← hX_succ (r + 1)]
    change C.pageCast (m + 1) _ _ (C.diff (m + 1) _ _ (C.pageCast (m + 1) _ _ (C.pageCast (m + 1) _ _ (C.pageMul (m + 1) X1 (X (r + 1)))))) = _
    rw [pageCast_trans, pageCast_diff, pageCast_trans, C.diff_pageMul, map_add, map_smul, pageCast_trans, pageCast_trans]
    have hsign1 : (-1 : ℚ) ^ (0 + m) = 1 := by
      rw [zero_add]; obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩; rw [hk, pow_mul]; norm_num
    rw [hsign1, one_smul]
    have hT1 : C.pageCast (m + 1) (p₁ := (0 + (m + 1)) + 0) (p₂ := m + 1)
        (n₁ := (0 + m + 1) + (0 + (r + 1) * m)) (n₂ := (m + 1) + (r + 1) * m) (by omega) (by ring)
        (C.pageMul (m + 1) (C.diff (m + 1) 0 (0 + m) X1) (X (r + 1))) = Y (r + 1) := by
      apply (pageM1Equiv hm1 hgap (m + 1) ((r + 1) * m) (dvd_mul_left m (r + 1))).injective
      apply (ratSerreE2Equiv T (m + 1) ((r + 1) * m) (hT _) (eF (r + 1))).injective
      rw [hY_e2 (r + 1)]
      have h1 : C.pageCast (m + 1) (p₁ := (0 + (m + 1)) + 0) (p₂ := m + 1)
          (n₁ := (0 + m + 1) + (0 + (r + 1) * m)) (n₂ := (m + 1) + (r + 1) * m) (by omega) (by ring)
          (C.pageMul (m + 1) (C.diff (m + 1) 0 (0 + m) X1) (X (r + 1))) =
          C.pageCast (m + 1) (p₁ := (m + 1) + 0) (p₂ := m + 1) (n₁ := ((m + 1) + 0) + (0 + (r + 1) * m)) (n₂ := (m + 1) + (r + 1) * m)
            (Nat.add_zero (m + 1)) (by omega)
            (C.eMul (m + 1) (q₁ := 0) (q₂ := (r + 1) * m) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y) (X (r + 1))) := by
        dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [← hdX1, pageCast_pageMul_left, pageCast_trans, pageCast_trans]
      rw [h1]
      have hpm : pageM1Equiv hm1 hgap (m + 1) ((r + 1) * m) (dvd_mul_left m (r + 1))
          (C.pageCast (m + 1) (p₁ := (m + 1) + 0) (p₂ := m + 1) (n₁ := ((m + 1) + 0) + (0 + (r + 1) * m)) (n₂ := (m + 1) + (r + 1) * m)
            (Nat.add_zero (m + 1)) (by omega)
            (C.eMul (m + 1) (q₁ := 0) (q₂ := (r + 1) * m) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y) (X (r + 1)))) =
          C.pageCast 2 (p₁ := (m + 1) + 0) (p₂ := m + 1) (n₁ := ((m + 1) + 0) + (0 + (r + 1) * m)) (n₂ := (m + 1) + (r + 1) * m)
            (Nat.add_zero (m + 1)) (by omega)
            (C.eMul 2 (q₁ := 0) (q₂ := (r + 1) * m) (ratBaseClassEr p 2 (m + 1) le_rfl y)
              (pageM1Equiv hm1 hgap 0 ((r + 1) * m) (dvd_mul_left m (r + 1)) (X (r + 1)))) := by
        have := pageM1Equiv_eMul hm1 hgap (dvd_zero m) (dvd_mul_left m (r + 1)) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y) (X (r + 1))
        rw [pageM1Equiv_baseClass] at this; rw [← this]
        generalize C.eMul (m + 1) (q₁ := 0) (q₂ := (r + 1) * m) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y) (X (r + 1)) = w
        refine Quotient.inductionOn' w fun z => by
          change pageM1Equiv hm1 hgap (m + 1) ((r + 1) * m) _ (C.pageCast (m + 1) _ _ (C.pageMk (m + 1) _ _ z)) =
            C.pageCast 2 _ _ (pageM1Equiv hm1 hgap ((m + 1) + 0) (0 + (r + 1) * m) _ (C.pageMk (m + 1) _ _ z))
          rw [C.pageCast_mk, pageM1Equiv_mk, pageM1Equiv_mk, C.pageCast_mk]
      rw [hpm, ratSerreE2Equiv_mul_horiz_vert T (m + 1) ((r + 1) * m) (hT _) (eF (r + 1)) (hX_e2 (r + 1)) y]
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [show (m + 1) * ((r + 1) * m) = 2 * ((m + 1) * (r + 1) * k) by rw [hk]; ring, pow_mul]; norm_num
    have hT2 : C.pageCast (m + 1) (p₁ := 0 + (0 + (m + 1))) (p₂ := m + 1)
        (n₁ := (0 + m) + (0 + (r + 1) * m + 1)) (n₂ := (m + 1) + (r + 1) * m) (by omega) (by ring)
        (C.pageMul (m + 1) X1 (C.diff (m + 1) 0 (0 + (r + 1) * m) (X (r + 1)))) =
        ((r + 1 : ℚ)) • Y (r + 1) := by
      have hih' : C.diff (m + 1) 0 (0 + (r + 1) * m) (X (r + 1)) =
          C.pageCast (m + 1) (Nat.zero_add (m + 1)).symm (by ring : (m + 1) + r * m = 0 + (r + 1) * m + 1) (((r + 1 : ℚ)) • Y r) :=
        (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by ring : 0 + (r + 1) * m + 1 = (m + 1) + r * m)).injective
          (by rw [ih, pageCast_trans, pageCast_id])
      rw [hih', pageCast_pageMul_right, pageCast_trans, map_smul, map_smul]; congr 1
      rw [hY_def r, hY_def (r + 1)]
      dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [pageCast_trans, pageCast_pageMul_right, pageCast_trans, ← ratSerreDGA_pageMul_assoc p X1 (X r), pageCast_trans, ← hX_succ r]
      dsimp only [FilteredRatDGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [pageCast_trans, pageCast_pageMul_left, pageCast_trans]; rw [pageCast_pageMul_left, pageCast_trans]
    rw [hT1, hT2, Nat.cast_add, Nat.cast_one]; module

private lemma kzStepEven_hhigh {m : ℕ} (hm : 2 ≤ m)
    (eF : ∀ r : ℕ, RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ)
    (eF0 : RatNormCohomology (simplicialEM ℤ m) 0 ≃ₗ[ℚ] ℚ)
    (hT : ∀ q, HasRatTrivialMonodromyAt (emPathTrivialFibration ℤ m) q)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E 2 p' q'))
    (hlow : ∀ d, 0 < d → d < m + 1 → Subsingleton (RatNormCohomology (simplicialEM ℤ (m + 1)) d))
    (hd_pow_bij : ∀ r : ℕ, Function.Bijective ((ratSerreDGA (emPathFibration ℤ m)).diff (m + 1) 0 (0 + (r + 1) * m)))
    (d : ℕ) (hd0 : d ≠ 0) (hdm1 : d ≠ m + 1) :
    Subsingleton (RatNormCohomology (simplicialEM ℤ (m + 1)) d) := by
  let p := emPathFibration ℤ m; let T := emPathTrivialFibration ℤ m; let C := ratSerreDGA p
  let B := simplicialEM ℤ (m + 1); have hm1 : 1 ≤ m := by omega
  have hEm2_col0 : ∀ q > 0, Subsingleton (C.E (m + 2) 0 q) := fun q hq => by
    by_cases hdiv : m ∣ q
    · rcases hdiv with ⟨r, rfl⟩; obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by rcases r with _ | r'; simp at hq; omega⟩
      have hker0 : Subsingleton (LinearMap.ker (C.diff (m + 1) 0 (0 + (r' + 1) * m))) :=
        ⟨fun a b => Subtype.ext ((hd_pow_bij r').1 (a.2.trans b.2.symm))⟩
      have : Subsingleton (C.E (m + 2) 0 ((r' + 1) * m)) :=
        (C.pageSuccEquiv (m + 1) 0 (0 + (r' + 1) * m)).toEquiv.subsingleton_congr.mpr
          ⟨fun a b => Submodule.Quotient.induction_on _ a fun u => Submodule.Quotient.induction_on _ b fun v =>
            (Submodule.Quotient.eq _).mpr (by rw [hker0.elim u v, sub_self]; exact Submodule.zero_mem _)⟩
      rwa [mul_comm]
    · exact C.subsingleton_E_of_E2 (hgap 0 q hdiv) (m + 2) (by omega)
  have hEm2_colm1 : ∀ q, Subsingleton (C.E (m + 2) (m + 1) q) := fun q => by
    by_cases hdiv : m ∣ q
    · rcases hdiv with ⟨r, rfl⟩
      have hsurj : ∀ w : C.E (m + 1) (m + 1) (r * m), w ∈ C.incomingRange (m + 1) (m + 1) ((m + 1) + r * m) := fun w => by
        obtain ⟨u, hu⟩ := (hd_pow_bij r).2 (C.pageCast (m + 1) (Nat.zero_add (m + 1)).symm (by ring) w)
        unfold FilteredRatDGA.incomingRange; rw [dif_pos (by omega)]
        refine ⟨C.pageCast (m + 1) (by omega) (by trans (m + r * m); ring; omega) u, ?_⟩
        rw [LinearMap.comp_apply, pageCast_diff]; dsimp only [LinearEquiv.coe_coe]
        rw [pageCast_trans, hu, pageCast_trans, pageCast_id]
      have : Subsingleton (C.E (m + 2) (m + 1) (r * m)) :=
        (C.pageSuccEquiv (m + 1) (m + 1) ((m + 1) + r * m)).toEquiv.subsingleton_congr.mpr
          ⟨fun a b => Submodule.Quotient.induction_on _ a fun u => Submodule.Quotient.induction_on _ b fun v =>
            (Submodule.Quotient.eq _).mpr (Submodule.sub_mem _ (hsurj u.1) (hsurj v.1))⟩
      rwa [mul_comm]
    · exact C.subsingleton_E_of_E2 (hgap (m + 1) q hdiv) (m + 2) (by omega)
  revert hd0 hdm1
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd0 hdm1
    by_cases hlt : d < m + 1
    · exact hlow d (by omega) hlt
    · have hge : m + 2 ≤ d := by omega
      have hEm2_lt : ∀ p' q', p' < d → 0 < q' → Subsingleton (C.E (m + 2) p' q') := fun p' q' hp' hq' => by
        by_cases hp0 : p' = 0; · subst hp0; exact hEm2_col0 q' hq'
        by_cases hpm1 : p' = m + 1; · subst hpm1; exact hEm2_colm1 q'
        by_cases hdiv : m ∣ q'
        · rcases hdiv with ⟨r, rfl⟩
          have : Subsingleton (RatNormCohomology B p') := ih p' hp' hp0 hpm1
          have : Subsingleton (C.E (m + 2) p' (r * m)) := C.subsingleton_E_of_E2 (ratSerreE2Equiv T p' (r * m) (hT _) (eF r)).toEquiv.subsingleton (m + 2) (by omega)
          rwa [mul_comm]
        · exact C.subsingleton_E_of_E2 (hgap p' q' hdiv) (m + 2) (by omega)
      have hinc_m1 : ∀ z ∈ C.incomingRange (m + 1) d d, z = 0 := fun z hz => by
        unfold FilteredRatDGA.incomingRange at hz; rw [dif_pos (by omega)] at hz; rcases hz with ⟨w, rfl⟩
        by_cases h2m : d - (m + 1) = m + 1
        · let w' : C.E (m + 1) (m + 1) (1 * m) := C.pageCast (m + 1) h2m (by omega) w
          obtain ⟨u, hu⟩ := (hd_pow_bij 1).2 (C.pageCast (m + 1) (Nat.zero_add (m + 1)).symm (by ring) w')
          have hw_eq : w = C.pageCast (m + 1) (by omega : 0 + (m + 1) = d - (m + 1)) (by omega : 0 + (1 + 1) * m + 1 = d - 1) (C.diff (m + 1) 0 (0 + 2 * m) u) := by
            have h1 := congrArg (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega : 0 + (1 + 1) * m + 1 = (m + 1) + 1 * m)) hu
            rw [pageCast_trans, pageCast_id] at h1
            exact (C.pageCast (m + 1) h2m (by omega : d - 1 = (m + 1) + 1 * m)).injective
              (by dsimp only [w'] at h1; rw [← h1, pageCast_trans])
          rw [hw_eq, LinearMap.comp_apply, pageCast_diff]; dsimp only [LinearEquiv.coe_coe]; rw [pageCast_trans]
          refine Quotient.inductionOn' u fun α => ?_
          change C.pageCast (m + 1) _ _ (C.diff (m + 1) _ _ (C.diff (m + 1) _ _ (C.pageMk (m + 1) _ _ α))) = 0
          rw [FilteredRatDGA.diff_mk, FilteredRatDGA.diff_mk, map_eq_zero_iff _ (LinearEquiv.injective _),
            FilteredRatDGA.pageMk_eq_zero_iff]
          change C.d _ (C.d _ α.1) ∈ C.denom _ _ _; rw [C.d_d]; exact (C.denom _ _ _).zero_mem
        · have : Subsingleton (RatNormCohomology B (d - (m + 1))) := ih (d - (m + 1)) (by omega) (by omega) h2m
          have h2 : Subsingleton (C.E 2 (d - (m + 1)) (1 * m)) := (ratSerreE2Equiv T _ (1 * m) (hT _) (eF 1)).toEquiv.subsingleton
          have hE := C.subsingleton_E_of_E2 h2 (m + 1) (by omega)
          have hw0 : w = 0 := (C.pageCast (m + 1) rfl (by omega : d - 1 = (d - (m + 1)) + 1 * m)).injective
            (hE.elim _ (C.pageCast (m + 1) rfl (by omega) 0))
          rw [hw0, map_zero]
      have hiso_m1 : C.E (m + 2) d 0 ≃ₗ[ℚ] C.E (m + 1) d 0 :=
        C.pageSuccIsoOfZero (m + 1) d d hinc_m1 fun w => Quotient.inductionOn' w fun z => by
          change C.diff (m + 1) d d (C.pageMk (m + 1) d d z) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
          change C.d d z.1 ∈ C.denom _ _ _; rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem
      have hstab : ∀ k : ℕ, C.E (m + 2 + k) d 0 ≃ₗ[ℚ] C.E (m + 2) d 0 := fun k => by
        induction k with
        | zero => exact LinearEquiv.refl ℚ _
        | succ k ihk =>
          let t := m + 2 + k
          refine (C.pageSuccIsoOfZero t d d (fun x hx => ?_) (fun y => Quotient.inductionOn' y fun z => by
            change C.diff t d d (C.pageMk t d d z) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
            change C.d d z.1 ∈ C.denom _ _ _; rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)).trans ihk
          unfold FilteredRatDGA.incomingRange at hx
          by_cases htd : t ≤ d ∧ 1 ≤ d
          · rw [dif_pos htd] at hx; rcases hx with ⟨w, rfl⟩
            have hprop : ∀ j, Subsingleton (C.E (m + 2) (d - t) (t - 1)) → Subsingleton (C.E (m + 2 + j) (d - t) (t - 1)) := fun j h0 => by
              induction j with
              | zero => exact h0
              | succ j ihj =>
                have hker : Subsingleton (LinearMap.ker (C.diff (m + 2 + j) (d - t) ((d - t) + (t - 1)))) := ⟨fun a b => Subtype.ext (ihj.elim a.1 b.1)⟩
                exact (C.pageSuccEquiv _ _ _).toEquiv.subsingleton_congr.mpr ⟨fun a b => Submodule.Quotient.induction_on _ a fun u =>
                  Submodule.Quotient.induction_on _ b fun v => (Submodule.Quotient.eq _).mpr (by rw [hker.elim u v, sub_self]; exact Submodule.zero_mem _)⟩
            have hEt := hprop k (hEm2_lt (d - t) (t - 1) (by omega) (by omega))
            have hw0 : w = 0 := (C.pageCast t rfl (by omega : d - 1 = (d - t) + (t - 1))).injective (hEt.elim _ (C.pageCast t rfl (by omega) 0))
            rw [hw0, map_zero]
          · rw [dif_neg htd, Submodule.mem_bot] at hx; exact hx
      have hEm2_0 : Subsingleton (C.E (m + 2) d 0) :=
        (hstab (d + 1)).toEquiv.subsingleton_congr.mp (emPath_E_subsingleton_of_large m (by omega) (by omega) (by omega))
      exact ((pageM1Equiv hm1 hgap d 0 (dvd_zero m)).trans (ratSerreE2Equiv T d 0 (hT 0) eF0)).toEquiv.subsingleton_congr.mp
        (hiso_m1.toEquiv.subsingleton_congr.mp hEm2_0)

private lemma kzStepEven_hd_m1_bij {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective ((ratSerreDGA (emPathFibration ℤ m)).diff (m + 1) 0 (0 + m)) := by
  let C := ratSerreDGA (emPathFibration ℤ m)
  have hEm2_0m : Subsingleton (C.E (m + 2) 0 m) := by
    have hstab : ∀ k : ℕ, C.E (m + 2 + k) 0 m ≃ₗ[ℚ] C.E (m + 2) 0 m := fun k => by
      induction k with
      | zero => exact LinearEquiv.refl ℚ _
      | succ k ih => exact (pageStep_iso_of_E2_zero (m + 2 + k) 0 m (by omega) (fun h => by omega) (fun h => by omega)).trans ih
    exact (hstab (m + 1)).toEquiv.subsingleton_congr.mp (emPath_E_subsingleton_of_large m (by omega) (by omega) (by omega))
  have hEm2_m10 : Subsingleton (C.E (m + 2) (m + 1) 0) := by
    have hstab : ∀ k : ℕ, C.E (m + 2 + k) (m + 1) 0 ≃ₗ[ℚ] C.E (m + 2) (m + 1) 0 := fun k => by
      induction k with
      | zero => exact LinearEquiv.refl ℚ _
      | succ k ih => exact (pageStep_iso_of_E2_zero (m + 2 + k) (m + 1) 0 (by omega) (fun h => by omega) (fun h => by omega)).trans ih
    exact (hstab (m + 2)).toEquiv.subsingleton_congr.mp (emPath_E_subsingleton_of_large m (by omega) (by omega) (by omega))
  constructor
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz => ?_)
    let S := Submodule.comap (LinearMap.ker (C.diff (m + 1) 0 (0 + m))).subtype (C.incomingRange (m + 1) 0 (0 + m))
    have hinc : z ∈ C.incomingRange (m + 1) 0 (0 + m) := Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero S).mp
      (((C.pageSuccEquiv (m + 1) 0 (0 + m)).toEquiv.subsingleton_congr.mp hEm2_0m).elim (Submodule.Quotient.mk (p := S) ⟨z, hz⟩) 0))
    unfold FilteredRatDGA.incomingRange at hinc; rw [dif_neg (by omega), Submodule.mem_bot] at hinc; exact hinc
  · intro w
    let w' : C.E (m + 1) (m + 1) 0 := C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) w
    have hdw' : C.diff (m + 1) (m + 1) (m + 1) w' = 0 := Quotient.inductionOn' w' fun z => by
      change C.diff (m + 1) _ _ (C.pageMk (m + 1) _ _ z) = 0; rw [FilteredRatDGA.diff_mk, FilteredRatDGA.pageMk_eq_zero_iff]
      change C.d _ z.1 ∈ C.denom _ _ _; rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem
    let S := Submodule.comap (LinearMap.ker (C.diff (m + 1) (m + 1) (m + 1))).subtype (C.incomingRange (m + 1) (m + 1) (m + 1))
    have hinc : w' ∈ C.incomingRange (m + 1) (m + 1) (m + 1) := Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero S).mp
      (((C.pageSuccEquiv (m + 1) (m + 1) (m + 1)).toEquiv.subsingleton_congr.mp hEm2_m10).elim (Submodule.Quotient.mk (p := S) ⟨w', hdw'⟩) 0))
    unfold FilteredRatDGA.incomingRange at hinc; rw [dif_pos (by omega)] at hinc; rcases hinc with ⟨u, hu⟩
    refine ⟨C.pageCast (m + 1) (by omega) (by omega : m + 1 - 1 = 0 + m) u,
      (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega : 0 + m + 1 = (m + 1) + 0)).injective ?_⟩
    change C.pageCast (m + 1) _ _ (C.diff (m + 1) 0 (0 + m) (C.pageCast (m + 1) _ _ u)) = w'
    rw [pageCast_diff, pageCast_trans]; exact hu

private lemma kzStepEven_hcup1 {m : ℕ}
    (x : RatNormCohomology (simplicialEM ℤ m) m)
    (eF : ∀ r : ℕ, RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ)
    (heF : ∀ r : ℕ, eF r (ratNormPow _ x r) = 1) (r : ℕ) :
    let F := simplicialEM ℤ m
    let eF1 : RatNormCohomology F m ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast F (one_mul m).symm).trans (eF 1)
    let eF1r : RatNormCohomology F (m + r * m) ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast F (by ring : m + r * m = (r + 1) * m)).trans (eF (r + 1))
    eF1r (ratNormCohomologyCup F (eF1.symm 1) ((eF r).symm 1)) = 1 := by
  let F := simplicialEM ℤ m
  let eF1 : RatNormCohomology F m ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast F (one_mul m).symm).trans (eF 1)
  have hx1 : eF1.symm 1 = x := eF1.injective (by
    rw [eF1.apply_symm_apply]; dsimp only [eF1, LinearEquiv.trans_apply]
    have hx1' : ratNormPow F x 1 = ratNormCohomologyCast F (one_mul m).symm x := by
      have h0c : ∀ {a : ℕ} (ha : 0 = a), ratNormCohomologyCast F (by omega : m + a = m)
          (ratNormCohomologyCup F x (ratNormCohomologyCast F ha (ratNormCohomologyOne F))) = x := by
        rintro _ rfl; exact ratNormCohomologyCup_one_right F x
      have htrans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : RatNormCohomology F a),
          ratNormCohomologyCast F (h1.trans h2) z = ratNormCohomologyCast F h2 (ratNormCohomologyCast F h1 z) := by
        rintro _ _ _ rfl rfl z; rfl
      change ratNormCohomologyCast F _ (ratNormCohomologyCup F x (ratNormCohomologyCast F (Nat.zero_mul m).symm (ratNormCohomologyOne F))) = _
      rw [htrans (by ring : m + 0 * m = m) (one_mul m).symm]; exact congrArg (ratNormCohomologyCast F (one_mul m).symm) (h0c (Nat.zero_mul m).symm)
    rw [← hx1']; exact (heF 1).symm)
  have hxr : (eF r).symm 1 = ratNormPow F x r := (eF r).injective (by rw [(eF r).apply_symm_apply, heF r])
  change ((ratNormCohomologyCast F (by ring : m + r * m = (r + 1) * m)).trans (eF (r + 1))) (ratNormCohomologyCup F (eF1.symm 1) ((eF r).symm 1)) = 1
  rw [hx1, hxr]; exact heF (r + 1)

private lemma ratSerreE2Equiv_pageM1_cast {m : ℕ} (hm : 1 ≤ m)
    (hT : ∀ q, HasRatTrivialMonodromyAt (emPathTrivialFibration ℤ m) q)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E 2 p' q'))
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (hd₁ : m ∣ q₁) (hd₂ : m ∣ q₂)
    (e₁ : RatNormCohomology (simplicialEM ℤ m) q₁ ≃ₗ[ℚ] ℚ)
    (e₂ : RatNormCohomology (simplicialEM ℤ m) q₂ ≃ₗ[ℚ] ℚ)
    (he : ∀ z, e₁ z = e₂ (ratNormCohomologyCast _ hq z))
    (u : (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) p₁ q₁) :
    ratSerreE2Equiv (emPathTrivialFibration ℤ m) p₂ q₂ (hT q₂) e₂
      (pageM1Equiv hm hgap p₂ q₂ hd₂ ((ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) hp (congrArg₂ (· + ·) hp hq) u)) =
    ratNormCohomologyCast _ hp (ratSerreE2Equiv (emPathTrivialFibration ℤ m) p₁ q₁ (hT q₁) e₁ (pageM1Equiv hm hgap p₁ q₁ hd₁ u)) := by
  subst hp; subst hq
  rw [show e₁ = e₂ from LinearEquiv.ext fun z => he z, pageCast_id]; rfl

private lemma kzStepEven_hX_succ {m : ℕ} (hm1 : 1 ≤ m)
    (x : RatNormCohomology (simplicialEM ℤ m) m)
    (eF : ∀ r : ℕ, RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ)
    (heF : ∀ r : ℕ, eF r (ratNormPow _ x r) = 1)
    (hT : ∀ q, HasRatTrivialMonodromyAt (emPathTrivialFibration ℤ m) q)
    (hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton ((ratSerreDGA (emPathFibration ℤ m)).E 2 p' q'))
    (X : ∀ r : ℕ, (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) 0 (r * m))
    (X1 : (ratSerreDGA (emPathFibration ℤ m)).E (m + 1) 0 m)
    (hX1_def : X1 = (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) rfl (by ring : 0 + 1 * m = 0 + m) (X 1))
    (hX_e2 : ∀ r, ratSerreE2Equiv (emPathTrivialFibration ℤ m) 0 (r * m) (hT (r * m)) (eF r)
      (pageM1Equiv hm1 hgap 0 (r * m) (dvd_mul_left m r) (X r)) = ratNormCohomologyOne _)
    (r : ℕ) :
    (ratSerreDGA (emPathFibration ℤ m)).pageCast (m + 1) rfl (by ring : (0 + 0) + (m + r * m) = 0 + (r + 1) * m)
      ((ratSerreDGA (emPathFibration ℤ m)).eMul (m + 1) X1 (X r)) = X (r + 1) := by
  apply (pageM1Equiv hm1 hgap 0 ((r + 1) * m) (dvd_mul_left m (r + 1))).injective
  apply (ratSerreE2Equiv (emPathTrivialFibration ℤ m) 0 ((r + 1) * m) (hT _) (eF (r + 1))).injective
  rw [hX_e2 (r + 1)]
  let eF1 : RatNormCohomology (simplicialEM ℤ m) m ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast _ (one_mul m).symm).trans (eF 1)
  let eF1r : RatNormCohomology (simplicialEM ℤ m) (m + r * m) ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast _ (by ring : m + r * m = (r + 1) * m)).trans (eF (r + 1))
  have hX1_e2 : ratSerreE2Equiv (emPathTrivialFibration ℤ m) 0 m (hT m) eF1 (pageM1Equiv hm1 hgap 0 m (dvd_refl m) X1) = ratNormCohomologyOne _ := by
    rw [hX1_def, ratSerreE2Equiv_pageM1_cast hm1 hT hgap rfl (one_mul m) (dvd_mul_left m 1) (dvd_refl m) (eF 1) eF1
      (fun z => by change eF 1 z = eF 1 (ratNormCohomologyCast _ (one_mul m).symm (ratNormCohomologyCast _ (one_mul m) z)); congr 1; exact (show ∀ {a b : ℕ} (h : a = b) (w : RatNormCohomology (simplicialEM ℤ m) a), w = ratNormCohomologyCast _ h.symm (ratNormCohomologyCast _ h w) by rintro _ _ rfl w; rfl) (one_mul m) z)
      (X 1), ratNormCohomologyCast_id]
    exact hX_e2 1
  have hmul := ratSerreE2Equiv_mul_vert_vert (emPathTrivialFibration ℤ m) (hT m) (hT (r * m)) (hT (m + r * m)) eF1 (eF r) eF1r (kzStepEven_hcup1 x eF heF r) hX1_e2 (hX_e2 r)
  rw [← pageM1Equiv_eMul hm1 hgap (dvd_refl m) (dvd_mul_left m r) X1 (X r)] at hmul
  rw [ratSerreE2Equiv_pageM1_cast hm1 hT hgap (rfl : 0 + 0 = 0) (by ring : m + r * m = (r + 1) * m) (dvd_add (dvd_refl m) (dvd_mul_left m r)) (dvd_mul_left m (r + 1)) eF1r (eF (r + 1)) (fun _ => rfl) ((ratSerreDGA (emPathFibration ℤ m)).eMul (m + 1) X1 (X r)),
    ratNormCohomologyCast_id, hmul]

private theorem kzStepEven (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0)
    (x : RatNormCohomology (simplicialEM ℤ m) m)
    (eF : ∀ r : ℕ, RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ)
    (heF : ∀ r : ℕ, eF r (ratNormPow _ x r) = 1)
    (hvan : ∀ q : ℕ, ¬ m ∣ q → Subsingleton (RatNormCohomology (simplicialEM ℤ m) q)) :
    Nonempty (RatNormCohomology (simplicialEM ℤ (m + 1)) (m + 1) ≃ₗ[ℚ] ℚ) ∧
      (∀ d : ℕ, d ≠ 0 → d ≠ m + 1 → Subsingleton (RatNormCohomology (simplicialEM ℤ (m + 1)) d)) := by
  let p := emPathFibration ℤ m; let T := emPathTrivialFibration ℤ m; let C := ratSerreDGA p
  let F := simplicialEM ℤ m; let B := simplicialEM ℤ (m + 1)
  have hm1 : 1 ≤ m := by omega
  have hT : ∀ q, HasRatTrivialMonodromyAt T q := fun q _ _ b ι => emPath_transition_ratRelCohomology_id ℤ m hm1 b ι _
  have hgap : ∀ p' q', ¬ m ∣ q' → Subsingleton (C.E 2 p' q') := fun p' q' hnd => by
    have := hvan q' hnd; exact ratSerreE2_subsingleton T p' q'
  let eF0 : RatNormCohomology F 0 ≃ₗ[ℚ] ℚ := (ratNormCohomologyCast F (Nat.zero_mul m).symm).trans (eF 0)
  have heF0_one : eF0 (ratNormCohomologyOne F) = 1 := heF 0
  let hB0 : RatNormCohomology B 0 ≃ₗ[ℚ] ℚ := em_Z_ratNormH0_equiv (m + 1) (by omega)
  have hlow : ∀ d, 0 < d → d < m + 1 → Subsingleton (RatNormCohomology B d) := fun d hd1 hd2 => by
    have hstab : ∀ k : ℕ, C.E (m + 1 + k) d 0 ≃ₗ[ℚ] C.E (m + 1) d 0 := fun k => by
      induction k with
      | zero => exact LinearEquiv.refl ℚ _
      | succ k ih => exact (pageStep_iso_of_E2_zero (m + 1 + k) d 0 (by omega) (fun h => by omega) (fun h => by omega)).trans ih
    have hEm1 : Subsingleton (C.E (m + 1) d 0) :=
      (hstab (d + 1)).toEquiv.subsingleton_congr.mp (emPath_E_subsingleton_of_large m (by omega) (by omega) (by omega))
    exact ((pageM1Equiv hm1 hgap d 0 (dvd_zero m)).trans (ratSerreE2Equiv T d 0 (hT 0) eF0)).toEquiv.subsingleton_congr.mp hEm1
  have hd_m1_bij : Function.Bijective (C.diff (m + 1) 0 (0 + m)) := kzStepEven_hd_m1_bij hm
  let X : ∀ r : ℕ, C.E (m + 1) 0 (r * m) := fun r =>
    (pageM1Equiv hm1 hgap 0 (r * m) (dvd_mul_left m r)).symm
      ((ratSerreE2Equiv T 0 (r * m) (hT (r * m)) (eF r)).symm (ratNormCohomologyOne B))
  have hX_e2 : ∀ r, ratSerreE2Equiv T 0 (r * m) (hT (r * m)) (eF r) (pageM1Equiv hm1 hgap 0 (r * m) (dvd_mul_left m r) (X r)) =
      ratNormCohomologyOne B := fun r => by
    dsimp only [X]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let X1 : C.E (m + 1) 0 m := C.pageCast (m + 1) rfl (by ring : 0 + 1 * m = 0 + m) (X 1)
  have hX_succ : ∀ r : ℕ, C.pageCast (m + 1) rfl (by ring : (0 + 0) + (m + r * m) = 0 + (r + 1) * m) (C.eMul (m + 1) X1 (X r)) = X (r + 1) :=
    kzStepEven_hX_succ hm1 x eF heF hT hgap X X1 rfl hX_e2
  let y : RatNormCohomology B (m + 1) :=
    ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0
      (pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m) (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) (C.diff (m + 1) 0 (0 + m) X1)))
  have hdX1 : C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) (C.diff (m + 1) 0 (0 + m) X1) = ratBaseClassEr p (m + 1) (m + 1) (by omega) y := by
    apply (pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m)).injective
    apply (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0).injective
    rw [pageM1Equiv_baseClass, ratSerreE2Equiv_baseClass T _ (hT 0) eF0 heF0_one]
  let eB_m1 : RatNormCohomology B (m + 1) ≃ₗ[ℚ] ℚ :=
    ((pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m)).trans (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0)).symm.trans <|
      (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega)).symm.trans <|
        (LinearEquiv.ofBijective (C.diff (m + 1) 0 (0 + m)) hd_m1_bij).symm.trans <|
          (C.pageCast (m + 1) rfl (by ring : 0 + 1 * m = 0 + m)).symm.trans <|
            (pageM1Equiv hm1 hgap 0 (1 * m) (dvd_mul_left m 1)).trans <|
              (ratSerreE2Equiv T 0 (1 * m) (hT _) (eF 1)).trans hB0
  have heB_m1_y : eB_m1 y = 1 := by
    have hy' : ((pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m)).trans (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0)).symm y =
        C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by omega) (C.diff (m + 1) 0 (0 + m) X1) :=
      ((pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m)).trans (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0)).symm_apply_apply _
    dsimp only [eB_m1, LinearEquiv.trans_apply]
    rw [hy', LinearEquiv.symm_apply_apply]
    have hinv : (LinearEquiv.ofBijective (C.diff (m + 1) 0 (0 + m)) hd_m1_bij).symm (C.diff (m + 1) 0 (0 + m) X1) = X1 :=
      (LinearEquiv.ofBijective (C.diff (m + 1) 0 (0 + m)) hd_m1_bij).symm_apply_apply X1
    rw [hinv]; dsimp only [X1]; rw [LinearEquiv.symm_apply_apply, hX_e2 1]; exact em_Z_ratNormH0_equiv_one (m + 1) (by omega)
  let Y : ∀ r : ℕ, C.E (m + 1) (m + 1) (r * m) := fun r =>
    C.pageCast (m + 1) (p₁ := 0 + (m + 1)) (p₂ := m + 1) (n₁ := (0 + (m + 1)) + (r * m + 0)) (n₂ := (m + 1) + r * m)
      (Nat.zero_add (m + 1)) (by omega) (C.eMul (m + 1) (q₁ := r * m) (q₂ := 0) (X r) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y))
  have hY_e2 : ∀ r, ratSerreE2Equiv T (m + 1) (r * m) (hT (r * m)) (eF r) (pageM1Equiv hm1 hgap (m + 1) (r * m) (dvd_mul_left m r) (Y r)) = y := fun r => by
    have hpm : pageM1Equiv hm1 hgap (m + 1) (r * m) (dvd_mul_left m r) (Y r) =
        C.pageCast 2 (p₁ := 0 + (m + 1)) (p₂ := m + 1) (n₁ := (0 + (m + 1)) + (r * m + 0)) (n₂ := (m + 1) + r * m)
          (Nat.zero_add (m + 1)) (by omega)
          (C.eMul 2 (q₁ := r * m) (q₂ := 0) (pageM1Equiv hm1 hgap 0 (r * m) (dvd_mul_left m r) (X r)) (ratBaseClassEr p 2 (m + 1) le_rfl y)) := by
      have := pageM1Equiv_eMul hm1 hgap (dvd_mul_left m r) (dvd_zero m) (X r) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y)
      rw [pageM1Equiv_baseClass] at this; rw [← this]; dsimp only [Y]
      generalize C.eMul (m + 1) (q₁ := r * m) (q₂ := 0) (X r) (ratBaseClassEr p (m + 1) (m + 1) (by omega) y) = w
      refine Quotient.inductionOn' w fun z => by
        change pageM1Equiv hm1 hgap (m + 1) (r * m) _ (C.pageCast (m + 1) _ _ (C.pageMk (m + 1) _ _ z)) =
          C.pageCast 2 _ _ (pageM1Equiv hm1 hgap (0 + (m + 1)) (r * m + 0) _ (C.pageMk (m + 1) _ _ z))
        rw [C.pageCast_mk, pageM1Equiv_mk, pageM1Equiv_mk, C.pageCast_mk]
    rw [hpm]; exact ratSerreE2Equiv_mul_vert_horiz T (r * m) (m + 1) (hT _) (eF r) (hX_e2 r) y
  have hY0 : C.pageCast (m + 1) rfl (by ring : (m + 1) + 0 * m = m + 1) (Y 0) = ratBaseClassEr p (m + 1) (m + 1) (by omega) y := by
    apply (pageM1Equiv hm1 hgap (m + 1) 0 (dvd_zero m)).injective
    apply (ratSerreE2Equiv T (m + 1) 0 (hT 0) eF0).injective
    rw [ratSerreE2Equiv_pageM1_cast hm1 hT hgap rfl (Nat.zero_mul m) (dvd_mul_left m 0) (dvd_zero m) (eF 0) eF0
      (fun z => by change eF 0 z = eF 0 (ratNormCohomologyCast F (Nat.zero_mul m).symm (ratNormCohomologyCast F (Nat.zero_mul m) z)); congr 1; exact (show ∀ {a b : ℕ} (h : a = b) (w : RatNormCohomology F a), w = ratNormCohomologyCast F h.symm (ratNormCohomologyCast F h w) by rintro _ _ rfl w; rfl) (Nat.zero_mul m) z)
      (Y 0), ratNormCohomologyCast_id, hY_e2 0, pageM1Equiv_baseClass, ratSerreE2Equiv_baseClass T _ (hT 0) eF0 heF0_one]
  have hdX_pow : ∀ r : ℕ, C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by ring : 0 + (r + 1) * m + 1 = (m + 1) + r * m)
      (C.diff (m + 1) 0 (0 + (r + 1) * m) (X (r + 1))) = ((r + 1 : ℚ)) • Y r :=
    kzStepEven_hdX_pow hm heven eF y X X1 Y rfl (fun _ => rfl) hT hgap hX_e2 hY_e2 hY0 hdX1 hX_succ
  have hd_pow_bij : ∀ r : ℕ, Function.Bijective (C.diff (m + 1) 0 (0 + (r + 1) * m)) := fun r => by
    let eDom : C.E (m + 1) 0 ((r + 1) * m) ≃ₗ[ℚ] ℚ :=
      (pageM1Equiv hm1 hgap 0 ((r + 1) * m) (dvd_mul_left m (r + 1))).trans ((ratSerreE2Equiv T 0 ((r + 1) * m) (hT _) (eF (r + 1))).trans hB0)
    let eCod : C.Page (m + 1) (0 + (m + 1)) (0 + (r + 1) * m + 1) ≃ₗ[ℚ] ℚ :=
      (C.pageCast (m + 1) (Nat.zero_add (m + 1)) (by ring)).trans <|
        (pageM1Equiv hm1 hgap (m + 1) (r * m) (dvd_mul_left m r)).trans ((ratSerreE2Equiv T (m + 1) (r * m) (hT _) (eF r)).trans eB_m1)
    have hX1' : eDom (X (r + 1)) = 1 := by
      dsimp only [eDom, LinearEquiv.trans_apply]; rw [hX_e2 (r + 1)]; exact em_Z_ratNormH0_equiv_one (m + 1) (by omega)
    have hY1' : eCod (C.diff (m + 1) 0 (0 + (r + 1) * m) (X (r + 1))) = (r + 1 : ℚ) := by
      dsimp only [eCod, LinearEquiv.trans_apply]; rw [hdX_pow r, map_smul, map_smul, map_smul, hY_e2 r, heB_m1_y, smul_eq_mul, mul_one]
    have hformula : ∀ z, eCod (C.diff (m + 1) 0 (0 + (r + 1) * m) z) = (r + 1 : ℚ) * eDom z := fun z => by
      have hz : z = eDom z • X (r + 1) := eDom.injective (by rw [map_smul, hX1', smul_eq_mul, mul_one])
      conv_lhs => rw [hz]
      rw [map_smul, map_smul, hY1', smul_eq_mul, mul_comm]
    have hr0 : (r + 1 : ℚ) ≠ 0 := by positivity
    refine ⟨fun a b h => eDom.injective (mul_left_cancel₀ hr0 (by rw [← hformula a, ← hformula b, h])), fun w => ?_⟩
    exact ⟨((r + 1 : ℚ)⁻¹ * eCod w) • X (r + 1), eCod.injective (by
      rw [hformula, map_smul, hX1', smul_eq_mul, mul_one, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul])⟩
  exact ⟨⟨eB_m1⟩, kzStepEven_hhigh hm eF eF0 hT hgap hlow hd_pow_bij⟩
/-! ### 2. Serre's Rational Cohomology of `K(ℤ, m)` and `K(ℤ, k) ⊗ K(ℤ, 4 + k)` -/
/-- Full rational cohomology ring structure of `K(ℤ, m)` for all `m ≥ 1`. -/
theorem em_Z_ratNormCohomology_ring (m : ℕ) (hm : 1 ≤ m) :
    (m % 2 = 1 → Nonempty (RatNormCohomology (simplicialEM ℤ m) m ≃ₗ[ℚ] ℚ) ∧
      ∀ d, d ≠ 0 → d ≠ m → Subsingleton (RatNormCohomology (simplicialEM ℤ m) d)) ∧
    (m % 2 = 0 → ∃ x : RatNormCohomology (simplicialEM ℤ m) m,
      (∀ r : ℕ, ∃ e : RatNormCohomology (simplicialEM ℤ m) (r * m) ≃ₗ[ℚ] ℚ, e (ratNormPow _ x r) = 1) ∧
      (∀ d : ℕ, ¬ m ∣ d → Subsingleton (RatNormCohomology (simplicialEM ℤ m) d))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ => ⟨⟨em_Z_one_ratNormCohomology_one⟩, fun d hd0 hd1 => by
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
        exact em_Z_one_ratNormCohomology_vanish k⟩, fun h => by omega⟩
    | succ m' =>
      obtain ⟨ihOdd, ihEven⟩ := ih (by omega)
      refine ⟨fun hodd => ?_, fun heven => ?_⟩
      · obtain ⟨x, hpow, hvan⟩ := ihEven (by omega); choose eF heF using hpow
        exact kzStepEven (m' + 1) (by omega) (by omega) x eF heF hvan
      · obtain ⟨⟨eFm⟩, hvan⟩ := ihOdd (by omega)
        exact kzStepOdd (m' + 1) (by omega) (em_Z_ratNormH0_equiv (m' + 1) (by omega))
          (em_Z_ratNormH0_equiv_one (m' + 1) (by omega)) eFm hvan

/-- `H^m(K(ℤ, m); ℚ) ≃ₗ[ℚ] ℚ` for all `m ≥ 1`. -/
def em_Z_ratCohomology_self (m : ℕ) (hm : 1 ≤ m) : RatCohomology (simplicialEM ℤ m) m ≃ₗ[ℚ] ℚ := by
  have hring := em_Z_ratNormCohomology_ring m hm
  by_cases hodd : m % 2 = 1
  · exact (ratNormCohomologyEquiv _ m).symm.trans (Classical.choice (hring.1 hodd).1)
  · exact (ratNormCohomologyEquiv _ m).symm.trans
      ((ratNormCohomologyCast _ (one_mul m).symm).trans ((hring.2 (by omega)).choose_spec.1 1).choose)

/-- `H^d(K(ℤ, m); ℚ) = 0` for all `m ≥ 1` and `1 ≤ d < 2 * m` with `d ≠ m`. -/
theorem em_Z_ratCohomology_ne_stable (m : ℕ) (hm : 1 ≤ m) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 2 * m) (hne : d ≠ m) :
    Subsingleton (RatCohomology (simplicialEM ℤ m) d) := by
  have hring := em_Z_ratNormCohomology_ring m hm
  have hN : Subsingleton (RatNormCohomology (simplicialEM ℤ m) d) := by
    by_cases hodd : m % 2 = 1
    · exact (hring.1 hodd).2 d (by omega) hne
    · refine (hring.2 (by omega)).choose_spec.2 d fun ⟨c, hc⟩ => ?_
      rcases c with _ | _ | c
      · omega
      · exact hne (by omega)
      · have : 2 * m ≤ m * (c + 1 + 1) := by nlinarith
        omega
  exact (ratNormCohomologyEquiv _ d).toEquiv.subsingleton_congr.mp hN

private instance instFibrationFst {X Y : SSet.{0}} [KanComplex Y] : HomotopicalAlgebra.Fibration (fst X Y) :=
  (fibration_iff_hornLift (fst X Y)).mpr fun k i u v huv => by
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (u ≫ snd X Y)
    exact ⟨CartesianMonoidalCategory.lift v σ, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst]; exact huv.symm) (by rw [Category.assoc, lift_snd]; exact hσ.symm), lift_fst v σ⟩

private def prodFiberIso (X Y : SSet.{0}) (x₀ : X _⦋0⦌) : Y ≅ (kanFiber (fst X Y) x₀ : SSet.{0}) where
  hom := { app := fun q => TypeCat.ofHom fun y => ⟨(KanLoop.constSimplex X x₀ q.unop, y), (kanFiber_mem_iff (fst X Y) x₀ _).mpr rfl⟩
           naturality := fun _ _ φ => by ext y; exact Subtype.ext (Prod.ext (KanLoop.constSimplex_map X x₀ φ.unop).symm rfl) }
  inv := (kanFiber (fst X Y) x₀).ι ≫ snd X Y
  hom_inv_id := rfl
  inv_hom_id := by ext q z; exact Subtype.ext (Prod.ext ((kanFiber_mem_iff (fst X Y) x₀ z.1).mp z.2).symm rfl)

/-- **Rational cohomology of `K(ℤ, k) ⊗ K(ℤ, 4 + k)` vanishes outside degrees `k` and `4 + k`**
for `k ≥ 6` and `1 ≤ d ≤ k + 5`. -/
theorem em_Z_prod_ratCohomology_vanish (k : ℕ) (hk : 6 ≤ k) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ k + 5)
    (hdk : d ≠ k) (hdk4 : d ≠ 4 + k) :
    Subsingleton (RatCohomology (simplicialEM ℤ k ⊗ simplicialEM ℤ (4 + k)) d) := by
  let X := simplicialEM ℤ k; let Y := simplicialEM ℤ (4 + k)
  let x₀ := simplicialEMBase ℤ k; let eFib := prodFiberIso X Y x₀
  have hB : ∀ j < k, Subsingleton (kanPi X x₀ j) := fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)
  let f₀ : (kanFiber (fst X Y) x₀ : SSet.{0}) _⦋0⦌ := eFib.hom.app (op ⦋0⦌) (simplicialEMBase ℤ (4 + k))
  have hF0 : Subsingleton (kanPi (kanFiber (fst X Y) x₀) f₀ 0) :=
    Mod2Whitehead.kanPi_subsingleton_of_iso eFib.symm rfl (kanPi_simplicialEM_ne ℤ (k := 0) (by omega))
  have hF : ∀ q, 0 < q → q < 4 + k → Subsingleton (RatCohomology (kanFiber (fst X Y) x₀ : SSet.{0}) q) := fun q hq1 hq2 =>
    (ratCohomologyEquivOfIso eFib q).toEquiv.subsingleton_congr.mpr (em_Z_ratCohomology_ne_stable (4 + k) (by omega) hq1 (by omega) (by omega))
  have hB0 : Subsingleton (RatCohomology X d) := em_Z_ratCohomology_ne_stable k (by omega) hd1 (by omega) hdk
  have hF0d : Subsingleton (RatCohomology (kanFiber (fst X Y) x₀ : SSet.{0}) d) :=
    (ratCohomologyEquivOfIso eFib d).toEquiv.subsingleton_congr.mpr (em_Z_ratCohomology_ne_stable (4 + k) (by omega) hd1 (by omega) hdk4)
  have hex := ratSerre_exact_at_total (fst X Y) x₀ (m := k) (n := 4 + k) (by omega) hB f₀ hF0 hF hd1 (by omega)
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ u : RatCohomology (X ⊗ Y) d, u = 0 := fun u => by
    have hker : u ∈ LinearMap.ker (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι d) := hF0d.elim _ 0
    rw [← hex] at hker; rcases hker with ⟨v, rfl⟩; rw [hB0.elim v 0, map_zero]
  rw [h0 a, h0 b]

/-- `fst^* : H^k(K(ℤ, k); ℚ) → H^k(K(ℤ, k) ⊗ K(ℤ, 4 + k); ℚ)` is bijective (`k ≥ 6`). -/
theorem em_Z_prod_ratCohomology_k (k : ℕ) (hk : 6 ≤ k) :
    Function.Bijective (ratCohomologyMap (fst (simplicialEM ℤ k) (simplicialEM ℤ (4 + k))) k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let X := simplicialEM ℤ (k' + 1); let Y := simplicialEM ℤ (4 + (k' + 1))
  let x₀ := simplicialEMBase ℤ (k' + 1); let eFib := prodFiberIso X Y x₀
  have hB : ∀ j < k' + 1, Subsingleton (kanPi X x₀ j) := fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)
  let f₀ : (kanFiber (fst X Y) x₀ : SSet.{0}) _⦋0⦌ := eFib.hom.app (op ⦋0⦌) (simplicialEMBase ℤ (4 + (k' + 1)))
  have hF0 : Subsingleton (kanPi (kanFiber (fst X Y) x₀) f₀ 0) :=
    Mod2Whitehead.kanPi_subsingleton_of_iso eFib.symm rfl (kanPi_simplicialEM_ne ℤ (k := 0) (by omega))
  have hF : ∀ q, 0 < q → q < 4 + (k' + 1) → Subsingleton (RatCohomology (kanFiber (fst X Y) x₀ : SSet.{0}) q) := fun q hq1 hq2 =>
    (ratCohomologyEquivOfIso eFib q).toEquiv.subsingleton_congr.mpr (em_Z_ratCohomology_ne_stable (4 + (k' + 1)) (by omega) hq1 (by omega) (by omega))
  have hex_tot := ratSerre_exact_at_total (fst X Y) x₀ (m := k' + 1) (n := 4 + (k' + 1)) (by omega) hB f₀ hF0 hF (by omega : 1 ≤ k' + 1) (by omega)
  have hex_bas := ratSerre_exact_at_base (fst X Y) x₀ (m := k' + 1) (n := 4 + (k' + 1)) (by omega) hB f₀ hF0 hF (k := k') (by omega) (by omega)
  constructor
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_)
    change u ∈ LinearMap.ker (ratCohomologyMap (fst X Y) (k' + 1)) at hu
    rw [hex_bas] at hu; rcases hu with ⟨w, rfl⟩
    have hw0 : w = 0 := (hF k' (by omega) (by omega)).elim w 0
    rw [hw0, map_zero]; exact Submodule.zero_mem _
  · intro u
    have hker : u ∈ LinearMap.ker (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (k' + 1)) := (hF (k' + 1) (by omega) (by omega)).elim _ 0
    rw [← hex_tot] at hker; exact hker

/-- `snd^* : H^{4+k}(K(ℤ, 4 + k); ℚ) → H^{4+k}(K(ℤ, k) ⊗ K(ℤ, 4 + k); ℚ)` is bijective (`k ≥ 6`). -/
theorem em_Z_prod_ratCohomology_k_add_4 (k : ℕ) (hk : 6 ≤ k) :
    Function.Bijective (ratCohomologyMap (snd (simplicialEM ℤ k) (simplicialEM ℤ (4 + k))) (4 + k)) := by
  let X := simplicialEM ℤ k; let Y := simplicialEM ℤ (4 + k)
  let x₀ := simplicialEMBase ℤ k; let eFib := prodFiberIso X Y x₀
  have hB : ∀ j < k, Subsingleton (kanPi X x₀ j) := fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)
  let f₀ : (kanFiber (fst X Y) x₀ : SSet.{0}) _⦋0⦌ := eFib.hom.app (op ⦋0⦌) (simplicialEMBase ℤ (4 + k))
  have hF0 : Subsingleton (kanPi (kanFiber (fst X Y) x₀) f₀ 0) :=
    Mod2Whitehead.kanPi_subsingleton_of_iso eFib.symm rfl (kanPi_simplicialEM_ne ℤ (k := 0) (by omega))
  have hF : ∀ q, 0 < q → q < 4 + k → Subsingleton (RatCohomology (kanFiber (fst X Y) x₀ : SSet.{0}) q) := fun q hq1 hq2 =>
    (ratCohomologyEquivOfIso eFib q).toEquiv.subsingleton_congr.mpr (em_Z_ratCohomology_ne_stable (4 + k) (by omega) hq1 (by omega) (by omega))
  have hex_tot := ratSerre_exact_at_total (fst X Y) x₀ (m := k) (n := 4 + k) (by omega) hB f₀ hF0 hF (by omega : 1 ≤ 4 + k) (by omega)
  have hex_fib := ratSerre_exact_at_fiber (fst X Y) x₀ (m := k) (n := 4 + k) (by omega) hB f₀ hF0 hF (by omega : 1 ≤ 4 + k) (by omega)
  have hι_bij : Function.Bijective (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k)) := by
    constructor
    · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_)
      rw [← hex_tot] at hu; rcases hu with ⟨v, rfl⟩
      rw [(em_Z_ratCohomology_ne_stable k (by omega) (by omega) (by omega) (by omega)).elim v 0, map_zero]
      exact Submodule.zero_mem _
    · intro w
      have hker : w ∈ LinearMap.ker (ratSerreTransgression (fst X Y) x₀ (m := k) (n := 4 + k) (by omega) hB f₀ hF0 hF (by omega) (by omega)) :=
        (em_Z_ratCohomology_ne_stable k (by omega) (by omega) (by omega) (by omega)).elim _ 0
      rw [← hex_fib] at hker; exact hker
  have hcomp : ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k) ∘ ratCohomologyMap (snd X Y) (4 + k) =
      (ratCohomologyEquivOfIso eFib (4 + k)).symm := funext fun u => by
    change ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k) (ratCohomologyMap (snd X Y) (4 + k) u) =
      ratCohomologyMap eFib.inv (4 + k) u
    rw [← LinearMap.comp_apply, ← ratCohomologyMap_comp]; rfl
  have hcbij : Function.Bijective (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k) ∘ ratCohomologyMap (snd X Y) (4 + k)) :=
    hcomp ▸ (ratCohomologyEquivOfIso eFib (4 + k)).symm.bijective
  exact ⟨fun a b h => hcbij.1 (congrArg (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k)) h), fun y => by
    obtain ⟨u, hu⟩ := hcbij.2 (ratCohomologyMap (TransgressionSS.fiberSubcomplex (fst X Y) x₀).ι (4 + k) y); exact ⟨u, hι_bij.1 hu⟩⟩

/-- Non-vacuous sanity check: `H^2(K(ℤ, 2); ℚ) ≃ ℚ`, `H^3(K(ℤ, 2); ℚ) = 0`, and `H^3(K(ℤ, 3); ℚ) ≃ ℚ`. -/
theorem rationalKZ_sanity :
    Nonempty (RatCohomology (simplicialEM ℤ 2) 2 ≃ₗ[ℚ] ℚ) ∧ Subsingleton (RatCohomology (simplicialEM ℤ 2) 3) ∧
    Nonempty (RatCohomology (simplicialEM ℤ 3) 3 ≃ₗ[ℚ] ℚ) :=
  ⟨⟨em_Z_ratCohomology_self 2 (by omega)⟩, em_Z_ratCohomology_ne_stable 2 (by omega) (by omega) (by omega) (by omega), ⟨em_Z_ratCohomology_self 3 (by omega)⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.RationalKZ
