/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPKZMid

/-!
# Odd-Primary Cohomology of `K(ℤ, m)` for `m ≥ 4`

Completes the mod-`p` cohomology vanishing ladder for `K(ℤ, m)` (`p` any odd prime):

1. **`kz4_modP_vanish`:** `H^q(K(ℤ, 4); 𝔽_p) = 0` at `q ∈ {1, 2, 3, 5, 6, 7, 10}`.
2. **`kz5_modP_vanish`:** `H^q(K(ℤ, 5); 𝔽_p) = 0` at `q ∈ {6, 7, 8, 11}`.
3. **`kz6_modP_cohomology`:** `H^q(K(ℤ, 6); 𝔽_p) = 0` at `q ∈ {7, 8, 9}`, and `H^{12}(K(ℤ, 6); 𝔽_p)`
   is spanned by `ι_6²`.
4. **`kz7_modP_vanish`:** `H^q(K(ℤ, 7); 𝔽_p) = 0` at `q ∈ {8, 9, 10, 13}` (via
   `d_7(1 ⊗ ι_6²) = 2 c · (ι_7 ⊗ ι_6) ≠ 0`).
5. **`kz_modP_vanish_ge_seven`:** for all `m ≥ 7` and every odd prime `p`,
   `H^{m+d}(K(ℤ, m); 𝔽_p) = 0` for `d ∈ {1, 2, 3, 6}`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical TensorProduct
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
open SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.ModPSerre

namespace SymmetryPhysics.Topology.GeometricBordism.ModPKZ

section KZGe4

variable (p : ℕ) [Fact (Nat.Prime p)]

private lemma emPathEilenberg_E2_vanish_base {m s q : ℕ} (hm : 1 ≤ m)
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) q)]
    (hB : Subsingleton (ModPCohomology p (simplicialEM ℤ (m + 1)) s)) :
    Subsingleton ((modPSerreDGA p (emPathEilenbergProj m)).E 2 s q) := by
  have hBs : Subsingleton (ModPCohomology p (eilenbergSub (simplicialEM ℤ (m + 1)) (simplicialEMBase ℤ (m + 1)) (m + 1) : SSet.{0}) s) :=
    (eilenbergBase_modPCohomologyEquiv p (simplicialEMBase ℤ (m + 1)) (m + 1) (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)) s).toEquiv.subsingleton_congr.mp hB
  exact (modPSerreE2EquivGen p (emPathEilenbergTriv m) s q
    (hasTrivialModPMonodromyAt_eilenbergPullback p _ _ _ q (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm q))).toEquiv.subsingleton_congr.mpr
    ⟨fun a b => by
      have hz : ∀ x : ModPCohomology p _ s ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ m) q, x = 0 := fun x =>
        TensorProduct.induction_on x rfl (fun u _ => by rw [hBs.elim u 0, TensorProduct.zero_tmul]) (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
      exact (hz a).trans (hz b).symm⟩

/-- For every odd prime `p`, `H^q(K(ℤ, 4); 𝔽_p) = 0` at `q ∈ {1, 2, 3, 5, 6, 7, 10}`. -/
theorem kz4_modP_vanish (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 1) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 2) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 3) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 5) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 6) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 7) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 10) := by
  obtain ⟨k1, k2, k4, k5, k6, k9⟩ := kz3_modP_vanish p hp2
  let C := modPSerreDGA p (emPathEilenbergProj 3)
  have h1 := em_modP_vanish_lt p ℤ (by omega : 0 < 1) (by omega : 1 < 4)
  have h2 := em_modP_vanish_lt p ℤ (by omega : 0 < 2) (by omega : 2 < 4)
  have h3 := em_modP_vanish_lt p ℤ (by omega : 0 < 3) (by omega : 3 < 4)
  have hlow : ∀ q ∈ ({5, 6, 7} : Finset ℕ), Subsingleton (ModPCohomology p (simplicialEM ℤ 4) q) := fun q hq => by
    have hqb : 5 ≤ q ∧ q ≤ 7 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
    refine emPathEilenberg_base_vanish p (m := 3) (by omega) (by omega) fun t ht htn => ?_
    by_cases htl : t = q
    · subst htl; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k4) 5 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k5) 6 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
    · by_cases hlt : q - t < 4
      · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) hlt (t - 1)) t (by omega)
      · have : t = 2 ∨ t = 3 := by omega
        rcases this with rfl | rfl
        · exact emPathEilenberg_E2_vanish_fiber p k1
        · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k2) 3 (by omega)
  have h5 := hlow 5 (by simp); have h6 := hlow 6 (by simp); have h7 := hlow 7 (by simp)
  have h10 : Subsingleton (ModPCohomology p (simplicialEM ℤ 4) 10) := emPathEilenberg_base_vanish p (m := 3) (by omega) (by omega) fun t ht htn => by
    have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ (8 ≤ t ∧ t ≤ 9) ∨ t = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ | rfl
    · exact emPathEilenberg_E2_vanish_fiber p k1
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k2) 3 (by omega)
    · have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 3) 3) :=
        finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 3).trans (kz_modP_Hm_equiv p 3 (by omega)))
      exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_base p (by omega) h6) 4 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k4) 5 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k5) 6 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) (t - 1)) t (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k9) 10 (by omega)
  exact ⟨h1, h2, h3, h5, h6, h7, h10⟩

/-- For every odd prime `p`, `H^q(K(ℤ, 5); 𝔽_p) = 0` at `q ∈ {6, 7, 8, 11}`. -/
theorem kz5_modP_vanish (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 5) 6) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 5) 7) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 5) 8) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 5) 11) := by
  obtain ⟨k1, k2, k3, k5, k6, k7, k10⟩ := kz4_modP_vanish p hp2
  let C := modPSerreDGA p (emPathEilenbergProj 4)
  have hlow : ∀ q ∈ ({6, 7, 8} : Finset ℕ), Subsingleton (ModPCohomology p (simplicialEM ℤ 5) q) := fun q hq => by
    have hqb : 6 ≤ q ∧ q ≤ 8 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
    refine emPathEilenberg_base_vanish p (m := 4) (by omega) (by omega) fun t ht htn => ?_
    by_cases htl : t = q
    · subst htl; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k5) 6 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
    · by_cases hlt : q - t < 5
      · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) hlt (t - 1)) t (by omega)
      · have : t = 2 ∨ t = 3 := by omega
        rcases this with rfl | rfl
        · exact emPathEilenberg_E2_vanish_fiber p k1
        · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k2) 3 (by omega)
  have h6 := hlow 6 (by simp); have h7 := hlow 7 (by simp); have h8 := hlow 8 (by simp)
  have h11 : Subsingleton (ModPCohomology p (simplicialEM ℤ 5) 11) := emPathEilenberg_base_vanish p (m := 4) (by omega) (by omega) fun t ht htn => by
    have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ (9 ≤ t ∧ t ≤ 10) ∨ t = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ | rfl
    · exact emPathEilenberg_E2_vanish_fiber p k1
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k2) 3 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k3) 4 (by omega)
    · have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 4) 4) :=
        finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 4).trans (kz_modP_Hm_equiv p 4 (by omega)))
      exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_base p (by omega) h6) 5 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k5) 6 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) (t - 1)) t (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k10) 11 (by omega)
  exact ⟨h6, h7, h8, h11⟩

private lemma kz6_vanish_low (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 7) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 8) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 9) := by
  obtain ⟨k6, k7, k8, _⟩ := kz5_modP_vanish p hp2
  let C := modPSerreDGA p (emPathEilenbergProj 5)
  have hvan : ∀ q ∈ ({7, 8, 9} : Finset ℕ), Subsingleton (ModPCohomology p (simplicialEM ℤ 6) q) := fun q hq => by
    have hqb : 7 ≤ q ∧ q ≤ 9 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
    refine emPathEilenberg_base_vanish p (m := 5) (by omega) (by omega) fun t ht htn => ?_
    by_cases htl : t = q
    · subst htl; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k8) 9 (by omega)
    · by_cases hlt : q - t < 6
      · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) hlt (t - 1)) t (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t (by omega)
  exact ⟨hvan 7 (by simp), hvan 8 (by simp), hvan 9 (by simp)⟩

private def kz6_iso05 : (modPSerreDGA p (emPathEilenbergProj 5)).E 6 0 5 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 5)).E 2 0 5 :=
  (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange (by omega) 0 (0 + 5)
    (fun t ht _ => emPath_incoming_zero_of_sub p fun h => absurd h (by omega))
    (fun t ht ht6 => emPath_outgoing_zero_of_sub p (((modPSerreDGA p (emPathEilenbergProj 5)).pageCast t rfl (by omega : 0 + 5 + 1 = (0 + t) + (5 + 1 - t))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 5)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega))))
private def kz6_iso60 : (modPSerreDGA p (emPathEilenbergProj 5)).E 6 6 0 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 5)).E 2 6 0 :=
  (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange (by omega) 6 (6 + 0)
    (fun t ht ht6 => emPath_incoming_zero_of_sub p fun _ => ((modPSerreDGA p (emPathEilenbergProj 5)).pageCast t rfl (by omega : 6 + 0 - 1 = (6 - t) + (t - 1))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 5)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)))
    (fun t _ _ => emPath_outgoing_zero_of_sub p (page_subsingleton_of_lt p (by omega)))
private def kz6_iso65 : (modPSerreDGA p (emPathEilenbergProj 5)).E 6 6 5 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 5)).E 2 6 5 :=
  (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange (by omega) 6 (6 + 5)
    (fun t ht ht6 => emPath_incoming_zero_of_sub p fun _ => ((modPSerreDGA p (emPathEilenbergProj 5)).pageCast t rfl (by omega : 6 + 5 - 1 = (6 - t) + (5 + t - 1))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 5)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)))
    (fun t ht ht6 => emPath_outgoing_zero_of_sub p (((modPSerreDGA p (emPathEilenbergProj 5)).pageCast t rfl (by omega : 6 + 5 + 1 = (6 + t) + (5 + 1 - t))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 5)).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht)))
private def kz6_iso120 : (modPSerreDGA p (emPathEilenbergProj 5)).E 6 12 0 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 5)).E 2 12 0 :=
  (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange (by omega) 12 (12 + 0)
    (fun t ht ht6 => emPath_incoming_zero_of_sub p fun _ => ((modPSerreDGA p (emPathEilenbergProj 5)).pageCast t rfl (by omega : 12 + 0 - 1 = (12 - t) + (t - 1))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 5)).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht))
    (fun t _ _ => emPath_outgoing_zero_of_sub p (page_subsingleton_of_lt p (by omega)))

omit [Fact (Nat.Prime p)] in
private lemma hasTrivialModPMonodromyAt_emPathEilenberg (m q : ℕ) (hm : 1 ≤ m) :
    HasTrivialModPMonodromyAt p (emPathEilenbergTriv m) q :=
  hasTrivialModPMonodromyAt_eilenbergPullback p (emPathTrivialFibration ℤ m) (simplicialEMBase ℤ (m + 1)) (m + 1) q
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm q)

private def emBaseE (m k : ℕ) :
    ModPCohomology p (simplicialEM ℤ (m + 1)) k ≃ₗ[ZMod p]
      ModPCohomology p (eilenbergSub (simplicialEM ℤ (m + 1)) (simplicialEMBase ℤ (m + 1)) (m + 1) : SSet.{0}) k :=
  eilenbergBase_modPCohomologyEquiv p (simplicialEMBase ℤ (m + 1)) (m + 1) (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)) k

private lemma emPathEilenberg_base_equiv_E2_symm_tmul {m r : ℕ} (hm : 1 ≤ m)
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv m) 0)
    (v : ModPCohomology p (simplicialEM ℤ (m + 1)) r) :
    emPathEilenberg_base_equiv_E2 p (m := m) (r := r) hm
      ((modPSerreE2EquivGen p (emPathEilenbergTriv m) r 0 hM0).symm
        (emBaseE p m r v ⊗ₜ modPCohomologyOne p (simplicialEM ℤ m))) = v := by
  unfold emPathEilenberg_base_equiv_E2 emBaseE
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
    TensorProduct.rid_tmul, em_modP_H0_equiv_one, one_smul, LinearEquiv.symm_apply_apply]

private lemma emBaseE_zero_span {m : ℕ} (hm : 1 ≤ m)
    (a : ModPCohomology p (eilenbergSub (simplicialEM ℤ (m + 1)) (simplicialEMBase ℤ (m + 1)) (m + 1) : SSet.{0}) 0) :
    ∃ c : ZMod p, a = c • modPCohomologyOne p _ :=
  ⟨em_modP_H0_equiv p ℤ (m + 1) (by omega) ((emBaseE p m 0).symm a), (emBaseE p m 0).symm.injective (by
    rw [map_smul]; have h1 : (emBaseE p m 0).symm (modPCohomologyOne p _) = modPCohomologyOne p _ :=
      (emBaseE p m 0).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    rw [h1]; exact (em_modP_H0_equiv p ℤ (m + 1) (by omega)).injective (by simp [em_modP_H0_equiv_one]))⟩

private def kz6_gen : ModPCohomology p (eilenbergSub (simplicialEM ℤ (5 + 1)) (simplicialEMBase ℤ (5 + 1)) (5 + 1) : SSet.{0}) 6 :=
  emBaseE p 5 6 (kzGen p 6 (by omega))

private lemma pageEquiv_eMul_cast {C : FilteredModPDGA p} {r s₁ q₁ s₂ q₂ s q : ℕ} (hr : 2 ≤ r)
    (hs : s₁ + s₂ = s) (hq : q₁ + q₂ = q)
    (e₁ : C.E r s₁ q₁ ≃ₗ[ZMod p] C.E 2 s₁ q₁)
    (he₁ : ∀ z, e₁ (C.pageMk r s₁ (s₁ + q₁) z) = C.pageMk 2 s₁ (s₁ + q₁) ⟨z.1, C.Z_antitone_r hr _ _ z.2⟩)
    (e₂ : C.E r s₂ q₂ ≃ₗ[ZMod p] C.E 2 s₂ q₂)
    (he₂ : ∀ z, e₂ (C.pageMk r s₂ (s₂ + q₂) z) = C.pageMk 2 s₂ (s₂ + q₂) ⟨z.1, C.Z_antitone_r hr _ _ z.2⟩)
    (e₁₂ : C.E r s q ≃ₗ[ZMod p] C.E 2 s q)
    (he₁₂ : ∀ z, e₁₂ (C.pageMk r s (s + q) z) = C.pageMk 2 s (s + q) ⟨z.1, C.Z_antitone_r hr _ _ z.2⟩)
    (x : C.E r s₁ q₁) (y : C.E r s₂ q₂) :
    e₁₂ (C.pageCast r hs (by omega : (s₁ + s₂) + (q₁ + q₂) = s + q) (C.eMul r x y)) =
      C.pageCast 2 hs (by omega : (s₁ + s₂) + (q₁ + q₂) = s + q) (C.eMul 2 (e₁ x) (e₂ y)) := by
  subst hs; subst hq
  refine Quotient.inductionOn' x fun z₁ => Quotient.inductionOn' y fun z₂ => ?_
  change e₁₂ (C.pageCast r rfl rfl (C.pageCast r rfl (by omega)
    (C.pageMul r (C.pageMk r s₁ (s₁ + q₁) z₁) (C.pageMk r s₂ (s₂ + q₂) z₂)))) =
    C.pageCast 2 rfl rfl (C.pageCast 2 rfl (by omega)
      (C.pageMul 2 (e₁ (C.pageMk r s₁ (s₁ + q₁) z₁)) (e₂ (C.pageMk r s₂ (s₂ + q₂) z₂))))
  rw [C.pageMul_mk, C.pageCast_mk, C.pageCast_mk, he₁₂, he₁, he₂, C.pageMul_mk, C.pageCast_mk, C.pageCast_mk]

private lemma kz6_iso05_mk (z) : kz6_iso05 p ((modPSerreDGA p (emPathEilenbergProj 5)).pageMk 6 0 (0 + 5) z) = (modPSerreDGA p (emPathEilenbergProj 5)).pageMk 2 0 (0 + 5) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 5)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz6_iso60_mk (z) : kz6_iso60 p ((modPSerreDGA p (emPathEilenbergProj 5)).pageMk 6 6 (6 + 0) z) = (modPSerreDGA p (emPathEilenbergProj 5)).pageMk 2 6 (6 + 0) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 5)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz6_iso65_mk (z) : kz6_iso65 p ((modPSerreDGA p (emPathEilenbergProj 5)).pageMk 6 6 (6 + 5) z) = (modPSerreDGA p (emPathEilenbergProj 5)).pageMk 2 6 (6 + 5) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 5)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz6_iso120_mk (z) : kz6_iso120 p ((modPSerreDGA p (emPathEilenbergProj 5)).pageMk 6 12 (12 + 0) z) = (modPSerreDGA p (emPathEilenbergProj 5)).pageMk 2 12 (12 + 0) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 5)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 5)).pageIsoOfRange_mk _ _ _ _ _ z

private lemma kz6_hmul [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 5)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 5) 0) (hM5 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 5) 5) :
    (modPSerreDGA p (emPathEilenbergProj 5)).pageCast 6 (rfl : 6 + 0 = 6) (by omega)
      ((modPSerreDGA p (emPathEilenbergProj 5)).eMul 6
        ((kz6_iso60 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 0 hM0).symm (kz6_gen p ⊗ₜ modPCohomologyOne p _)))
        ((kz6_iso05 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 0 5 hM5).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 5 (by omega))))) =
      (kz6_iso65 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 5 hM5).symm (kz6_gen p ⊗ₜ kzGen p 5 (by omega))) := by
  apply (kz6_iso65 p).injective; rw [LinearEquiv.apply_symm_apply]
  have hp := pageEquiv_eMul_cast p (C := modPSerreDGA p (emPathEilenbergProj 5)) (r := 6) (by omega) rfl (Nat.zero_add 5)
    (kz6_iso60 p) (kz6_iso60_mk p) (kz6_iso05 p) (kz6_iso05_mk p) (kz6_iso65 p) (kz6_iso65_mk p)
    ((kz6_iso60 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 0 hM0).symm (kz6_gen p ⊗ₜ modPCohomologyOne p _)))
    ((kz6_iso05 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 0 5 hM5).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 5 (by omega))))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hp
  have hm := eMul_E2_symm_cast p (emPathEilenbergTriv 5) 6 0 0 5 6 5 rfl (Nat.zero_add 5) hM0 hM5 hM5 (kz6_gen p) (modPCohomologyOne p _) (modPCohomologyOne p _) (kzGen p 5 (by omega))
  rw [modPCup_one_right, modPCohomologyCast_rfl, modPCup_one_left, show (-1 : ZMod p) ^ (6 * 5) = 1 by ring, one_smul] at hm; exact hp.trans hm

private lemma kz6_d6_val [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 5)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 5) 0) (hM5 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 5) 5) :
    ∃ c₀ : ZMod p, kz6_iso120 p ((modPSerreDGA p (emPathEilenbergProj 5)).dPage 6 6 5 (by omega)
        ((kz6_iso65 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 5 hM5).symm (kz6_gen p ⊗ₜ kzGen p 5 (by omega))))) =
        (modPSerreE2EquivGen p (emPathEilenbergTriv 5) 12 0 hM0).symm ((c₀ • modPCup p _ (kz6_gen p) (kz6_gen p)) ⊗ₜ modPCohomologyOne p _) := by
  let C := modPSerreDGA p (emPathEilenbergProj 5)
  set y5 := (kz6_iso05 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 0 5 hM5).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 5 (by omega))) with hy5_def
  set u6 := (kz6_iso60 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 0 hM0).symm (kz6_gen p ⊗ₜ modPCohomologyOne p _)) with hu6_def
  have hu6' : kz6_iso60 p u6 = (modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 0 hM0).symm (kz6_gen p ⊗ₜ modPCohomologyOne p _) := by rw [hu6_def, LinearEquiv.apply_symm_apply]
  let c₀ : ZMod p := kz_modP_Hm_equiv p 6 (by omega) (emPathEilenberg_base_equiv_E2 p (m := 5) (r := 6) (by omega) (kz6_iso60 p (C.dPage 6 0 5 (by omega) y5)))
  refine ⟨c₀, ?_⟩
  have hdy5 : kz6_iso60 p (C.dPage 6 0 5 (by omega) y5) = (modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 0 hM0).symm ((c₀ • kz6_gen p) ⊗ₜ modPCohomologyOne p _) := by
    apply (emPathEilenberg_base_equiv_E2 p (m := 5) (r := 6) (by omega)).injective; apply (kz_modP_Hm_equiv p 6 (by omega)).injective
    have h1 : c₀ • kz6_gen p = emBaseE p 5 6 (c₀ • kzGen p 6 (by omega)) := (map_smul (emBaseE p 5 6) c₀ _).symm
    rw [h1, emPathEilenberg_base_equiv_E2_symm_tmul p (m := 5) (r := 6) (by omega) hM0, map_smul]
    change c₀ = c₀ • (kz_modP_Hm_equiv p 6 (by omega) ((kz_modP_Hm_equiv p 6 (by omega)).symm 1)); rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hleib := dPage_eMul_base p (C := C) (r := 6) (s := 6) (q := 5) (by omega) (by omega) u6 y5
  rw [hu6_def, hy5_def] at hleib; rw [kz6_hmul p hM0 hM5, show (-1 : ZMod p) ^ 6 = 1 by ring, one_smul] at hleib; rw [hleib]
  have hp := pageEquiv_eMul_cast p (C := C) (r := 6) (by omega) (rfl : 6 + 6 = 12) (rfl : 0 + 0 = 0)
    (kz6_iso60 p) (kz6_iso60_mk p) (kz6_iso60 p) (kz6_iso60_mk p) (kz6_iso120 p) (kz6_iso120_mk p) u6 (C.dPage 6 0 5 (by omega) y5)
  rw [hu6', hdy5] at hp
  have hm := eMul_E2_symm_cast p (emPathEilenbergTriv 5) 6 0 6 0 12 0 rfl rfl hM0 hM0 hM0 (kz6_gen p) (modPCohomologyOne p _) (c₀ • kz6_gen p) (modPCohomologyOne p _)
  have hsm : modPCohomologyCast p _ rfl (modPCup p _ (kz6_gen p) (c₀ • kz6_gen p)) = c₀ • modPCup p _ (kz6_gen p) (kz6_gen p) := by rw [modPCohomologyCast_rfl, LinearMap.map_smul]
  have h1 : modPCohomologyCast p (simplicialEM ℤ 5) rfl (modPCup p (simplicialEM ℤ 5) (modPCohomologyOne p (simplicialEM ℤ 5)) (modPCohomologyOne p (simplicialEM ℤ 5))) = modPCohomologyOne p (simplicialEM ℤ 5) := by rw [modPCup_one_right, modPCohomologyCast_rfl]
  rw [hsm, h1, show (-1 : ZMod p) ^ (6 * 0) = 1 by ring, one_smul] at hm; exact hp.trans hm

/-- For every odd prime `p`, `H^q(K(ℤ, 6); 𝔽_p) = 0` at `q ∈ {7, 8, 9}`, and `H^{12}(K(ℤ, 6); 𝔽_p)`
is spanned by `ι_6²`. -/
theorem kz6_modP_cohomology (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 7) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 8) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 6) 9) ∧
    ∀ u : ModPCohomology p (simplicialEM ℤ 6) 12,
      ∃ c : ZMod p, u = c • modPCup p (simplicialEM ℤ 6) (kzGen p 6 (by omega)) (kzGen p 6 (by omega)) := by
  obtain ⟨h7, h8, h9⟩ := kz6_vanish_low p hp2
  obtain ⟨k6, k7, k8, k11⟩ := kz5_modP_vanish p hp2
  refine ⟨h7, h8, h9, fun u => ?_⟩
  let C := modPSerreDGA p (emPathEilenbergProj 5)
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 0) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 0).trans (em_modP_H0_equiv p ℤ 5 (by omega)))
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 5) 5) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 5).trans (kz_modP_Hm_equiv p 5 (by omega)))
  have hM0 := hasTrivialModPMonodromyAt_emPathEilenberg p 5 0 (by omega)
  have hM5 := hasTrivialModPMonodromyAt_emPathEilenberg p 5 5 (by omega)
  obtain ⟨c₀, hd_val⟩ := kz6_d6_val p hM0 hM5
  have hsurj12 := C.diff_to_base_surjective_of_acyclic (n := 12) (r₀ := 6) (by omega) (by omega) (emPathEilenberg_total_subsingleton p (by omega))
    (fun t ht htn hne => by
      have : (2 ≤ t ∧ t ≤ 5) ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ (10 ≤ t ∧ t ≤ 11) ∨ t = 12 := by omega
      rcases this with ⟨_, _⟩ | rfl | rfl | rfl | ⟨_, _⟩ | rfl
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k6) 7 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k8) 9 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k11) 12 (by omega))
  obtain ⟨w, hw⟩ := hsurj12 ((kz6_iso120 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 12 0 hM0).symm (emBaseE p 5 12 u ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 5))))
  have hspan65 : ∀ z : ModPCohomology p _ 6 ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 5) 5, ∃ c : ZMod p, z = c • (kz6_gen p ⊗ₜ kzGen p 5 (by omega)) := fun z =>
    TensorProduct.induction_on z ⟨0, by simp⟩
      (fun a b => by
        have ha : a = (kz_modP_Hm_equiv p 6 (by omega) ((emBaseE p 5 6).symm a)) • kz6_gen p := (emBaseE p 5 6).symm.injective (by
          rw [map_smul]; change (emBaseE p 5 6).symm a = _ • (emBaseE p 5 6).symm (emBaseE p 5 6 (kzGen p 6 (by omega)))
          rw [LinearEquiv.symm_apply_apply]; exact (kz_modP_Hm_equiv p 6 (by omega)).injective (by simp [kzGen]))
        have hb : b = (kz_modP_Hm_equiv p 5 (by omega) b) • kzGen p 5 (by omega) := (kz_modP_Hm_equiv p 5 (by omega)).injective (by simp [kzGen])
        rw [ha, hb]; exact ⟨kz_modP_Hm_equiv p 6 (by omega) ((emBaseE p 5 6).symm a) * kz_modP_Hm_equiv p 5 (by omega) b,
          by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]⟩)
      (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
  obtain ⟨c, hc⟩ := hspan65 (modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 5 hM5 (kz6_iso65 p (C.pageCast 6 rfl rfl w)))
  have hw_eq : C.pageCast 6 rfl rfl w = c • (kz6_iso65 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 5 hM5).symm (kz6_gen p ⊗ₜ kzGen p 5 (by omega))) :=
    (kz6_iso65 p).injective ((modPSerreE2EquivGen p (emPathEilenbergTriv 5) 6 5 hM5).injective (by rw [hc, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
  have hfin := congrArg (emPathEilenberg_base_equiv_E2 p (m := 5) (r := 12) (by omega)) (congrArg (kz6_iso120 p) hw.symm)
  have hdw : kz6_iso120 p (((C.pageCast 6 (by omega : 12 - 6 + 6 = 12) (by omega : 12 - 1 + 1 = 12 + 0)).toLinearMap ∘ₗ C.diff 6 (12 - 6) (12 - 1)) w) =
      c • (modPSerreE2EquivGen p (emPathEilenbergTriv 5) 12 0 hM0).symm ((c₀ • modPCup p _ (kz6_gen p) (kz6_gen p)) ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 5)) := by
    have : ((C.pageCast 6 (by omega : 12 - 6 + 6 = 12) (by omega : 12 - 1 + 1 = 12 + 0)).toLinearMap ∘ₗ C.diff 6 (12 - 6) (12 - 1)) w = C.dPage 6 6 5 (by omega) (C.pageCast 6 rfl rfl w) := by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, pageCast_self p rfl rfl]; rfl
    rw [this, hw_eq, map_smul, map_smul, hd_val]
  rw [LinearEquiv.apply_symm_apply, hdw, map_smul] at hfin
  have hcup_eB : c₀ • modPCup p _ (kz6_gen p) (kz6_gen p) = emBaseE p 5 12 (c₀ • modPCup p (simplicialEM ℤ 6) (kzGen p 6 (by omega)) (kzGen p 6 (by omega))) := by
    rw [map_smul]; exact congrArg (c₀ • ·) (modPCohomologyMap_cup p (eilenbergSub (simplicialEM ℤ (5 + 1)) (simplicialEMBase ℤ (5 + 1)) (5 + 1)).ι (kzGen p 6 (by omega)) (kzGen p 6 (by omega))).symm
  have hL := emPathEilenberg_base_equiv_E2_symm_tmul p (m := 5) (r := 12) (by omega) hM0 u
  have hR := emPathEilenberg_base_equiv_E2_symm_tmul p (m := 5) (r := 12) (by omega) hM0 (c₀ • modPCup p (simplicialEM ℤ 6) (kzGen p 6 (by omega)) (kzGen p 6 (by omega)))
  rw [hcup_eB] at hfin
  exact ⟨c * c₀, (hL.symm.trans (hfin.trans (by rw [hR, smul_smul])))⟩

private def kz7_gen : ModPCohomology p (eilenbergSub (simplicialEM ℤ (6 + 1)) (simplicialEMBase ℤ (6 + 1)) (6 + 1) : SSet.{0}) 7 :=
  emBaseE p 6 7 (kzGen p 7 (by omega))

private def kz6_sq : ModPCohomology p (simplicialEM ℤ 6) 12 :=
  modPCup p (simplicialEM ℤ 6) (kzGen p 6 (by omega)) (kzGen p 6 (by omega))

private lemma kz7_vanish_low (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 8) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 9) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 10) := by
  obtain ⟨k7, k8, k9, _⟩ := kz6_modP_cohomology p hp2
  let C := modPSerreDGA p (emPathEilenbergProj 6)
  have hvan : ∀ q ∈ ({8, 9, 10} : Finset ℕ), Subsingleton (ModPCohomology p (simplicialEM ℤ 7) q) := fun q hq => by
    have hqb : 8 ≤ q ∧ q ≤ 10 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
    refine emPathEilenberg_base_vanish p (m := 6) (by omega) (by omega) fun t ht htn => ?_
    by_cases htl : t = q
    · subst htl; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k8) 9 (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k9) 10 (by omega)
    · by_cases hlt : q - t < 7
      · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) hlt (t - 1)) t (by omega)
      · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t (by omega)
  exact ⟨hvan 8 (by simp), hvan 9 (by simp), hvan 10 (by simp)⟩

private def kz7_iso06 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 0 6 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 6)).E 2 0 6 :=
  (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange (by omega) 0 (0 + 6)
    (fun t ht _ => emPath_incoming_zero_of_sub p fun h => absurd h (by omega))
    (fun t ht ht7 => emPath_outgoing_zero_of_sub p (((modPSerreDGA p (emPathEilenbergProj 6)).pageCast t rfl (by omega : 0 + 6 + 1 = (0 + t) + (6 + 1 - t))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 6)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega))))
private def kz7_iso70 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 7 0 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 6)).E 2 7 0 :=
  (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange (by omega) 7 (7 + 0)
    (fun t ht ht7 => emPath_incoming_zero_of_sub p fun _ => ((modPSerreDGA p (emPathEilenbergProj 6)).pageCast t rfl (by omega : 7 + 0 - 1 = (7 - t) + (t - 1))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 6)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)))
    (fun t _ _ => emPath_outgoing_zero_of_sub p (page_subsingleton_of_lt p (by omega)))
private def kz7_iso012 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 0 12 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 6)).E 2 0 12 :=
  (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange (by omega) 0 (0 + 12)
    (fun t ht _ => emPath_incoming_zero_of_sub p fun h => absurd h (by omega))
    (fun t ht ht7 => emPath_outgoing_zero_of_sub p (((modPSerreDGA p (emPathEilenbergProj 6)).pageCast t rfl (by omega : 0 + 12 + 1 = (0 + t) + (12 + 1 - t))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 6)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega))))
private def kz7_iso76 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 7 6 ≃ₗ[ZMod p] (modPSerreDGA p (emPathEilenbergProj 6)).E 2 7 6 :=
  (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange (by omega) 7 (7 + 6)
    (fun t ht ht7 => emPath_incoming_zero_of_sub p fun _ => ((modPSerreDGA p (emPathEilenbergProj 6)).pageCast t rfl (by omega : 7 + 6 - 1 = (7 - t) + (6 + t - 1))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 6)).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)))
    (fun t ht ht7 => emPath_outgoing_zero_of_sub p (((modPSerreDGA p (emPathEilenbergProj 6)).pageCast t rfl (by omega : 7 + 6 + 1 = (7 + t) + (6 + 1 - t))).toEquiv.subsingleton_congr.mpr
      ((modPSerreDGA p (emPathEilenbergProj 6)).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht)))

private lemma kz7_iso06_mk (z) : kz7_iso06 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageMk 7 0 (0 + 6) z) = (modPSerreDGA p (emPathEilenbergProj 6)).pageMk 2 0 (0 + 6) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 6)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz7_iso70_mk (z) : kz7_iso70 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageMk 7 7 (7 + 0) z) = (modPSerreDGA p (emPathEilenbergProj 6)).pageMk 2 7 (7 + 0) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 6)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz7_iso012_mk (z) : kz7_iso012 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageMk 7 0 (0 + 12) z) = (modPSerreDGA p (emPathEilenbergProj 6)).pageMk 2 0 (0 + 12) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 6)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange_mk _ _ _ _ _ z
private lemma kz7_iso76_mk (z) : kz7_iso76 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageMk 7 7 (7 + 6) z) = (modPSerreDGA p (emPathEilenbergProj 6)).pageMk 2 7 (7 + 6) ⟨z.1, (modPSerreDGA p (emPathEilenbergProj 6)).Z_antitone_r (by omega) _ _ z.2⟩ := (modPSerreDGA p (emPathEilenbergProj 6)).pageIsoOfRange_mk _ _ _ _ _ z

private lemma kz7_d7_gen
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 0)
    (hM6 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 6) :
    ∃ c₀ : ZMod p, c₀ ≠ 0 ∧
      kz7_iso70 p ((modPSerreDGA p (emPathEilenbergProj 6)).dPage 7 0 6 (by omega)
        ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm
          (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))) =
        (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 0 hM0).symm ((c₀ • kz7_gen p) ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 6)) := by
  let C := modPSerreDGA p (emPathEilenbergProj 6)
  set y6 := (kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))) with hy6_def
  have hy6' : kz7_iso06 p y6 = (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega)) := by
    rw [hy6_def, LinearEquiv.apply_symm_apply]
  let c₀ : ZMod p := kz_modP_Hm_equiv p 7 (by omega) (emPathEilenberg_base_equiv_E2 p (m := 6) (r := 7) (by omega) (kz7_iso70 p (C.dPage 7 0 6 (by omega) y6)))
  have hdy6 : kz7_iso70 p (C.dPage 7 0 6 (by omega) y6) = (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 0 hM0).symm ((c₀ • kz7_gen p) ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 6)) := by
    apply (emPathEilenberg_base_equiv_E2 p (m := 6) (r := 7) (by omega)).injective; apply (kz_modP_Hm_equiv p 7 (by omega)).injective
    have h1 : c₀ • kz7_gen p = emBaseE p 6 7 (c₀ • kzGen p 7 (by omega)) := (map_smul (emBaseE p 6 7) c₀ _).symm
    rw [h1, emPathEilenberg_base_equiv_E2_symm_tmul p (m := 6) (r := 7) (by omega) hM0, map_smul]
    change c₀ = c₀ • (kz_modP_Hm_equiv p 7 (by omega) ((kz_modP_Hm_equiv p 7 (by omega)).symm 1))
    rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  refine ⟨c₀, ?_, hdy6⟩
  intro h0
  have hsurj := C.diff_to_base_surjective_of_acyclic (n := 7) (r₀ := 7) (by omega) (by omega) (emPathEilenberg_total_subsingleton p (by omega))
    (fun t ht htn hne => C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega))
  obtain ⟨w, hw⟩ := hsurj ((kz7_iso70 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 0 hM0).symm (kz7_gen p ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 6))))
  have hsp : ∀ z : ModPCohomology p (eilenbergSub (simplicialEM ℤ (6 + 1)) (simplicialEMBase ℤ (6 + 1)) (6 + 1) : SSet.{0}) 0 ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 6) 6,
      ∃ c : ZMod p, z = c • (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega)) := fun z =>
    TensorProduct.induction_on z ⟨0, by simp⟩
      (fun a b => by
        obtain ⟨ca, rfl⟩ := emBaseE_zero_span p (m := 6) (by omega) a
        have hb : b = (kz_modP_Hm_equiv p 6 (by omega) b) • kzGen p 6 (by omega) := (kz_modP_Hm_equiv p 6 (by omega)).injective (by simp [kzGen])
        rw [hb]; exact ⟨ca * kz_modP_Hm_equiv p 6 (by omega) b, by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]⟩)
      (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
  obtain ⟨c, hc⟩ := hsp (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6 (kz7_iso06 p (C.pageCast 7 rfl rfl w)))
  have hw_eq : C.pageCast 7 rfl rfl w = c • y6 := (kz7_iso06 p).injective ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).injective
    (by rw [hc, map_smul, map_smul, hy6', LinearEquiv.apply_symm_apply]))
  have hdy0 : C.dPage 7 0 6 (by omega) y6 = 0 := (kz7_iso70 p).injective (by rw [hdy6, h0, zero_smul, TensorProduct.zero_tmul, map_zero, map_zero])
  have hw0 : ((C.pageCast 7 (by omega : 7 - 7 + 7 = 7) (by omega : 7 - 1 + 1 = 7 + 0)).toLinearMap ∘ₗ C.diff 7 (7 - 7) (7 - 1)) w = 0 := by
    have : ((C.pageCast 7 (by omega : 7 - 7 + 7 = 7) (by omega : 7 - 1 + 1 = 7 + 0)).toLinearMap ∘ₗ C.diff 7 (7 - 7) (7 - 1)) w = C.dPage 7 0 6 (by omega) (C.pageCast 7 rfl rfl w) := by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, pageCast_self p rfl rfl]; rfl
    rw [this, hw_eq, map_smul, hdy0, smul_zero]
  have hgen0 : kzGen p 7 (by omega) = 0 := by
    have h1 := congrArg (emPathEilenberg_base_equiv_E2 p (m := 6) (r := 7) (by omega)) (congrArg (kz7_iso70 p) (hw.symm.trans hw0))
    rw [LinearEquiv.apply_symm_apply, map_zero, map_zero, show kz7_gen p = emBaseE p 6 7 (kzGen p 7 (by omega)) from rfl,
      emPathEilenberg_base_equiv_E2_symm_tmul p (m := 6) (r := 7) (by omega) hM0] at h1
    exact h1
  exact kzGen_ne_zero p 7 (by omega) hgen0

private lemma kz7_hmul [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 12)]
    (hM6 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 6) (hM12 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 12) :
    (modPSerreDGA p (emPathEilenbergProj 6)).pageCast 7 (rfl : 0 + 0 = 0) (by omega : (0 + 0) + (6 + 6) = 0 + 12)
      ((modPSerreDGA p (emPathEilenbergProj 6)).eMul 7
        ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))
        ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))) =
      (kz7_iso012 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 12 hM12).symm (modPCohomologyOne p _ ⊗ₜ kz6_sq p)) := by
  let C := modPSerreDGA p (emPathEilenbergProj 6)
  apply (kz7_iso012 p).injective; rw [LinearEquiv.apply_symm_apply]
  have hp := pageEquiv_eMul_cast p (C := C) (r := 7) (by omega) (rfl : 0 + 0 = 0) (rfl : 6 + 6 = 12)
    (kz7_iso06 p) (kz7_iso06_mk p) (kz7_iso06 p) (kz7_iso06_mk p) (kz7_iso012 p) (kz7_iso012_mk p)
    ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))
    ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))
  rw [LinearEquiv.apply_symm_apply] at hp
  have hm := eMul_E2_symm_cast p (emPathEilenbergTriv 6) 0 6 0 6 0 12 rfl rfl hM6 hM6 hM12 (modPCohomologyOne p _) (kzGen p 6 (by omega)) (modPCohomologyOne p _) (kzGen p 6 (by omega))
  rw [modPCup_one_right, modPCohomologyCast_rfl, modPCohomologyCast_rfl, zero_mul, pow_zero, one_smul] at hm; exact hp.trans hm

private lemma kz7_d7_T1 [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 0) (hM6 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 6)
    (c₀ : ZMod p) (dy6 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 7 0)
    (hdy6 : kz7_iso70 p dy6 = (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 0 hM0).symm ((c₀ • kz7_gen p) ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 6))) :
    kz7_iso76 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageCast 7 (rfl : 7 + 0 = 7) (by omega)
      ((modPSerreDGA p (emPathEilenbergProj 6)).eMul 7 dy6 ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega)))))) =
      (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 6 hM6).symm ((c₀ • kz7_gen p) ⊗ₜ kzGen p 6 (by omega)) := by
  have hp := pageEquiv_eMul_cast p (C := modPSerreDGA p (emPathEilenbergProj 6)) (r := 7) (by omega) (rfl : 7 + 0 = 7) (Nat.zero_add 6)
    (kz7_iso70 p) (kz7_iso70_mk p) (kz7_iso06 p) (kz7_iso06_mk p) (kz7_iso76 p) (kz7_iso76_mk p) dy6
    ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))))
  rw [hdy6, LinearEquiv.apply_symm_apply] at hp
  have hm := eMul_E2_symm_cast p (emPathEilenbergTriv 6) 7 0 0 6 7 6 rfl (Nat.zero_add 6) hM0 hM6 hM6 (c₀ • kz7_gen p) (modPCohomologyOne p (simplicialEM ℤ 6)) (modPCohomologyOne p _) (kzGen p 6 (by omega))
  rw [modPCup_one_right, modPCohomologyCast_rfl, modPCup_one_left, show (-1 : ZMod p) ^ (7 * 6) = 1 by ring, one_smul] at hm; exact hp.trans hm

private lemma kz7_d7_T2 [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 0) (hM6 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 6)
    (c₀ : ZMod p) (dy6 : (modPSerreDGA p (emPathEilenbergProj 6)).E 7 7 0)
    (hdy6 : kz7_iso70 p dy6 = (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 0 hM0).symm ((c₀ • kz7_gen p) ⊗ₜ modPCohomologyOne p (simplicialEM ℤ 6))) :
    kz7_iso76 p ((modPSerreDGA p (emPathEilenbergProj 6)).pageCast 7 (Nat.zero_add 7) (by omega)
      ((modPSerreDGA p (emPathEilenbergProj 6)).eMul 7 ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega)))) dy6)) =
      (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 6 hM6).symm ((c₀ • kz7_gen p) ⊗ₜ kzGen p 6 (by omega)) := by
  have hp := pageEquiv_eMul_cast p (C := modPSerreDGA p (emPathEilenbergProj 6)) (r := 7) (by omega) (Nat.zero_add 7) (rfl : 6 + 0 = 6)
    (kz7_iso06 p) (kz7_iso06_mk p) (kz7_iso70 p) (kz7_iso70_mk p) (kz7_iso76 p) (kz7_iso76_mk p)
    ((kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega)))) dy6
  rw [LinearEquiv.apply_symm_apply, hdy6] at hp
  have hm := eMul_E2_symm_cast p (emPathEilenbergTriv 6) 0 6 7 0 7 6 (Nat.zero_add 7) rfl hM6 hM0 hM6 (modPCohomologyOne p _) (kzGen p 6 (by omega)) (c₀ • kz7_gen p) (modPCohomologyOne p (simplicialEM ℤ 6))
  rw [modPCup_one_left, modPCup_one_right, modPCohomologyCast_rfl, show (-1 : ZMod p) ^ (0 * 0) = 1 by ring, one_smul] at hm; exact hp.trans hm

private lemma kz7_d7_sq [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 0)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6)]
    [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 12)]
    (hM0 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 0) (hM6 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 6)
    (hM12 : HasTrivialModPMonodromyAt p (emPathEilenbergTriv 6) 12) :
    ∃ c₀ : ZMod p, c₀ ≠ 0 ∧
      kz7_iso76 p ((modPSerreDGA p (emPathEilenbergProj 6)).dPage 7 0 12 (by omega)
        ((kz7_iso012 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 12 hM12).symm (modPCohomologyOne p _ ⊗ₜ kz6_sq p)))) =
        (2 : ZMod p) • (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 6 hM6).symm ((c₀ • kz7_gen p) ⊗ₜ kzGen p 6 (by omega)) := by
  let C := modPSerreDGA p (emPathEilenbergProj 6)
  set y6 := (kz7_iso06 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 6 hM6).symm (modPCohomologyOne p _ ⊗ₜ kzGen p 6 (by omega))) with hy6_def
  obtain ⟨c₀, hc₀, hdy6⟩ := kz7_d7_gen p hM0 hM6
  refine ⟨c₀, hc₀, ?_⟩
  have hleib := dPage_eMul_zero p (C := C) (r := 7) (q₁ := 6) (q₂ := 6) (q := 12) rfl (by omega) (by omega) (by omega) y6 y6
  rw [hy6_def] at hleib; rw [kz7_hmul p hM6 hM12, show (-1 : ZMod p) ^ 6 = 1 by ring, one_smul] at hleib
  rw [hleib, map_add, kz7_d7_T1 p hM0 hM6 c₀ _ hdy6, kz7_d7_T2 p hM0 hM6 c₀ _ hdy6, two_smul]

/-- For every odd prime `p`, `H^q(K(ℤ, 7); 𝔽_p) = 0` at `q ∈ {8, 9, 10, 13}`. -/
theorem kz7_modP_vanish (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 8) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 9) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 10) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 7) 13) := by
  obtain ⟨h8, h9, h10⟩ := kz7_vanish_low p hp2
  obtain ⟨k7, k8, k9, h12span⟩ := kz6_modP_cohomology p hp2
  refine ⟨h8, h9, h10, ?_⟩
  let C := modPSerreDGA p (emPathEilenbergProj 6)
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 0) := finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 0).trans (em_modP_H0_equiv p ℤ 6 (by omega)))
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 6) := finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 6).trans (kz_modP_Hm_equiv p 6 (by omega)))
  have : Module.Finite (ZMod p) (ModPCohomology p (simplicialEM ℤ 6) 12) := finite_of_span_one p _ h12span
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 6) 12) := Module.Finite.equiv (modPNormCohomologyEquiv p _ 12).symm
  have hM0 := hasTrivialModPMonodromyAt_emPathEilenberg p 6 0 (by omega)
  have hM6 := hasTrivialModPMonodromyAt_emPathEilenberg p 6 6 (by omega)
  have hM12 := hasTrivialModPMonodromyAt_emPathEilenberg p 6 12 (by omega)
  obtain ⟨c₀, hc₀, hd_sq⟩ := kz7_d7_sq p hM0 hM6 hM12
  have hspan0 : ∀ z : ModPCohomology p (eilenbergSub (simplicialEM ℤ (6 + 1)) (simplicialEMBase ℤ (6 + 1)) (6 + 1) : SSet.{0}) 0 ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 6) 12,
      ∃ c : ZMod p, z = c • (modPCohomologyOne p _ ⊗ₜ kz6_sq p) := fun z =>
    TensorProduct.induction_on z ⟨0, by simp⟩
      (fun a b => by obtain ⟨ca, rfl⟩ := emBaseE_zero_span p (m := 6) (by omega) a; obtain ⟨cb, rfl⟩ := h12span b
                     exact ⟨ca * cb, by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]; rfl⟩)
      (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
  have hE8_012 : Subsingleton (C.E 8 0 12) := emPath_E_succ_subsingleton_of_inj p (dPage_inj_of_span_one_ne_zero p (r := 7) (s := 0) (q := 12) (by omega)
    ((kz7_iso012 p).symm ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 12 hM12).symm (modPCohomologyOne p _ ⊗ₜ kz6_sq p)))
    (fun u => by
      obtain ⟨c, hc⟩ := hspan0 (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 12 hM12 (kz7_iso012 p u))
      exact ⟨c, (kz7_iso012 p).injective ((modPSerreE2EquivGen p (emPathEilenbergTriv 6) 0 12 hM12).injective (by rw [hc, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))⟩)
    (fun h0 => by
      have h2 := congrArg (modPSerreE2EquivGen p (emPathEilenbergTriv 6) 7 6 hM6) ((congrArg (kz7_iso76 p) h0).symm.trans hd_sq)
      rw [map_zero, map_zero, map_smul, LinearEquiv.apply_symm_apply, ← TensorProduct.smul_tmul', smul_smul] at h2
      have hι7ne : kz7_gen p ≠ 0 := fun hz => kzGen_ne_zero p 7 (by omega) ((emBaseE p 6 7).injective (hz.trans (map_zero _).symm))
      exact tmul_ne_zero_zmodP p (smul_ne_zero (mul_ne_zero (two_ne_zero_zmodP p hp2) hc₀) hι7ne) (kzGen_ne_zero p 6 (by omega)) h2.symm))
  exact emPathEilenberg_base_vanish p (m := 6) (by omega) (by omega) fun t ht htn => by
    have : (2 ≤ t ∧ t ≤ 6) ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ (11 ≤ t ∧ t ≤ 12) ∨ t = 13 := by omega
    rcases this with ⟨_, _⟩ | rfl | rfl | rfl | rfl | ⟨_, _⟩ | rfl
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht
    · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) 6) 7 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k7) 8 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k8) 9 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p k9) 10 (by omega)
    · exact C.subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) (by omega) _) t (by omega)
    · exact C.subsingleton_E_of_page hE8_012 13 (by omega)

/-- **Main Odd-Primary `K(ℤ, m)` Vanishing Theorem:** for every odd prime `p` and every `m ≥ 7`,
`H^{m+d}(K(ℤ, m); 𝔽_p) = 0` for `d ∈ {1, 2, 3, 6}`. -/
theorem kz_modP_vanish_ge_seven (hp2 : p ≠ 2) :
    ∀ m : ℕ, 7 ≤ m →
      Subsingleton (ModPCohomology p (simplicialEM ℤ m) (m + 1)) ∧
      Subsingleton (ModPCohomology p (simplicialEM ℤ m) (m + 2)) ∧
      Subsingleton (ModPCohomology p (simplicialEM ℤ m) (m + 3)) ∧
      Subsingleton (ModPCohomology p (simplicialEM ℤ m) (m + 6)) := by
  intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  induction k with
  | zero => exact kz7_modP_vanish p hp2
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3, ih6⟩ := ih (by omega)
    have hstep : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ), Subsingleton (ModPCohomology p (simplicialEM ℤ (k + 7 + 1)) (k + 7 + 1 + d)) := fun d hd => by
      refine emPathEilenberg_base_vanish p (m := k + 7) (by omega) (by omega) fun t ht htn => ?_
      by_cases htl : t = k + 7 + 1 + d
      · subst htl; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p ih1) _ (by omega)
        · exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p ih2) _ (by omega)
        · exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p ih3) _ (by omega)
        · exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page (emPathEilenberg_E2_vanish_fiber p ih6) _ (by omega)
      · by_cases hlt : k + 7 + 1 + d - t < k + 7 + 1
        · exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page (emPathEilenberg_E1_vanish_lt p (by omega) hlt (t - 1)) t (by omega)
        · have hd6 : d ≤ 6 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
          exact (modPSerreDGA p (emPathEilenbergProj (k + 7))).subsingleton_E_of_page
            (emPathEilenberg_E2_vanish_fiber p (em_modP_vanish_lt p ℤ (by omega) (by omega))) t ht
    exact ⟨hstep 1 (by simp), hstep 2 (by simp), hstep 3 (by simp), hstep 6 (by simp)⟩

/-- Concrete non-vacuous sanity check at `p = 3` and `p = 5`: `H^7(K(ℤ, 7); 𝔽_3)` is nontrivial
while `H^{13}(K(ℤ, 7); 𝔽_3) = 0` and `H^{14}(K(ℤ, 8); 𝔽_5) = 0`. -/
theorem modPKZCohomology_sanity :
    kzGen 3 7 (by omega) ≠ 0 ∧
    Subsingleton (ModPCohomology 3 (simplicialEM ℤ 7) 13) ∧
    Subsingleton (ModPCohomology 5 (simplicialEM ℤ 8) 14) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨kzGen_ne_zero 3 7 (by omega), (kz_modP_vanish_ge_seven 3 (by decide) 7 le_rfl).2.2.2,
    (kz_modP_vanish_ge_seven 5 (by decide) 8 (by omega)).2.2.2⟩

end KZGe4

end SymmetryPhysics.Topology.GeometricBordism.ModPKZ
