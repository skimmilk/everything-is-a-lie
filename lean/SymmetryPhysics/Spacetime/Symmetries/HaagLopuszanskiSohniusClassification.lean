/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.HaagLopuszanskiSohniusOdd

/-!
# Algebraic Haag–Łopuszański–Sohnius Classification for Spin-`1/2` `𝒩`-Extended 4D Super-Poincaré Algebras

Proves the algebraic Haag–Łopuszański–Sohnius (1975) classification theorem
(`hls_classification_N_extended`) for any `𝒩`-extended 4D super-Poincaré algebra
`S : PoincareSuperExt B (ExtendedSuperOdd N)` over a reductive internal Lie algebra `B` commuting
with 4D Poincaré, under four explicit hypotheses:
- spin-`1/2` Weyl Lorentz action `(1/2, 0) ⊕ (0, 1/2)` (`hLor`; higher-spin exclusion is proved
  separately in `HaagLopuszanskiSohniusNoGo`),
- translation commutativity `[P_μ, Q] = 0` (`hTrans`; derived automatically for `N = 1` in
  `HaagLopuszanskiSohniusOdd.n1_trans_commutes_Q`, assumed explicitly here for general `N`),
- canonical conjugation `extConj` (`hConj`), and
- anticommutator positivity `∀ x, {x, x†} = 0 → x = 0` (`hpos`):

1. All odd anticommutators have zero Lorentz component: `({x, y}).1.1 = 0`.
2. There exists an invertible matrix `M : Matrix (Fin N) (Fin N) ℂ` (`IsUnit M.det`) such that
   `{Q_α^I, Q̄_{β̇}^J} = 2 M_{I J} ∑_μ σ̄^μ_{αβ̇} P_μ`.
3. There exist antisymmetric internal generators `Z, Z̄ : Fin N → Fin N → B` (`Z^{IJ} = -Z^{JI}`,
   `Z̄^{IJ} = -Z̄^{JI}`, vanishing identically for `N = 1`) such that
   `{Q_α^I, Q_β^J} = ε_{αβ} Z^{I J}` and `{Q̄_{α̇}^I, Q̄_{β̇}^J} = ε_{α̇β̇} Z̄^{I J}`.
4. Every `Z^{I J}` and `Z̄^{I J}` is strictly central in the entire superalgebra
   `𝔤 = (SuperEven × B) ⊕ ExtendedSuperOdd N`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

private lemma hls_pauli_matrix_exists {N : ℕ} {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B (ExtendedSuperOdd N))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd N), S.bracketBF (evenM L) x = extLorentzAct L x)
    (hLor0 : ∀ x y : ExtendedSuperOdd N, (S.anticommFF x y).1.1 = 0) :
    ∃ M : Matrix (Fin N) (Fin N) ℂ, ∀ (I J : Fin N) (α β : Fin 2),
      S.anticommFF (extQ I α) (extQBar J β) = evenP (fun τ => 2 * M I J * pauliSigmaBar τ α β) := by
  have hQQBar_B0 (I J : Fin N) (α β : Fin 2) : (S.anticommFF (extQ I α) (extQBar J β)).2 = 0 := by
    have hL := S.superJacobi_BFF (evenM lorentzHL) (extQ I α) (extQBar J β)
    have h1 : extLorentzAct lorentzHL (extQ I α) = (if α = 0 then (1 : ℂ) else -1) • extQ I α := by
      refine Prod.ext (funext fun K => funext fun γ => ?_) (funext fun _ => by split_ifs <;> simp [extLorentzAct, extQ])
      simp only [extLorentzAct, extQ, weylL_lorentz_chevalley.1]
      by_cases hKI : K = I
      · subst hKI; fin_cases α <;> fin_cases γ <;> simp [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · split_ifs <;> simp [hKI]
    have h2 : extLorentzAct lorentzHL (extQBar J β) = 0 :=
      Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar])
        (funext fun K => funext fun γ => by simp [extLorentzAct, extQBar, weylR_lorentz_chevalley.1])
    rw [hLor, hLor, h1, h2, map_smul, LinearMap.smul_apply, map_zero, add_zero] at hL
    have hb := congr_arg Prod.snd hL
    simp only [bracketEven, evenM, zero_lie, Prod.smul_snd] at hb
    exact (smul_eq_zero.mp hb.symm).resolve_left (by split_ifs <;> norm_num)
  have hIJ (I J : Fin N) : ∃ c : ℂ, ∀ (α β : Fin 2) (τ : Fin 4),
      (S.anticommFF (extQ I α) (extQBar J β)).1.2 τ = c * pauliSigmaBar τ α β := by
    let Φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      LinearMap.mk₂ ℂ (fun q qbar => (S.anticommFF (Pi.single I q, 0) (0, Pi.single J qbar)).1.2)
        (fun a b qbar => by
          have h : ((Pi.single I (a + b), 0) : ExtendedSuperOdd N) = (Pi.single I a, 0) + (Pi.single I b, 0) :=
            Prod.ext (Pi.single_add _ _ _) (by simp)
          rw [h, map_add]; rfl)
        (fun c a qbar => by
          have h : ((Pi.single I (c • a), 0) : ExtendedSuperOdd N) = c • (Pi.single I a, 0) :=
            Prod.ext (Pi.single_smul _ _ _) (by simp)
          rw [h, map_smul]; rfl)
        (fun q a b => by
          have h : ((0, Pi.single J (a + b)) : ExtendedSuperOdd N) = (0, Pi.single J a) + (0, Pi.single J b) :=
            Prod.ext (by simp) (Pi.single_add _ _ _)
          rw [h, map_add]; rfl)
        (fun c q a => by
          have h : ((0, Pi.single J (c • a)) : ExtendedSuperOdd N) = c • (0, Pi.single J a) :=
            Prod.ext (by simp) (Pi.single_smul _ _ _)
          rw [h, map_smul]; rfl)
    exact lorentz_weyl_bilinear_to_vec_unique Φ fun L q qbar => by
      have hjac := S.superJacobi_BFF (evenM L) (Pi.single I q, 0) (0, Pi.single J qbar)
      rw [hLor, hLor] at hjac
      have h1 : extLorentzAct L (Pi.single I q, 0) = (Pi.single I (-(weylL L)ᵀ *ᵥ q), 0) :=
        Prod.ext (funext fun K => by by_cases h : K = I <;> simp [extLorentzAct, h])
          (funext fun _ => by simp [extLorentzAct])
      have h2 : extLorentzAct L (0, Pi.single J qbar) = (0, Pi.single J (weylR L *ᵥ qbar)) :=
        Prod.ext (funext fun _ => by simp [extLorentzAct])
          (funext fun K => by by_cases h : K = J <;> simp [extLorentzAct, h])
      rw [h1, h2] at hjac
      simpa [Φ, bracketEven, evenM, bracketBB] using congr_arg (fun Y : SuperEven × B => Y.1.2) hjac
  choose c hc using hIJ
  refine ⟨fun I J => c I J / 2, fun I J α β => ?_⟩
  refine Prod.ext (Prod.ext (hLor0 _ _) (funext fun τ => ?_)) (hQQBar_B0 I J α β)
  rw [hc I J α β τ]; change _ = 2 * (c I J / 2) * pauliSigmaBar τ α β; ring

private lemma hls_central_charges_form {N : ℕ} {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B (ExtendedSuperOdd N))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd N), S.bracketBF (evenM L) x = extLorentzAct L x)
    (hLor0 : ∀ x y : ExtendedSuperOdd N, (S.anticommFF x y).1.1 = 0) :
    let Z : Fin N → Fin N → B := fun I J => (S.anticommFF (extQ I 0) (extQ J 1)).2
    let Zbar : Fin N → Fin N → B := fun I J => (S.anticommFF (extQBar I 0) (extQBar J 1)).2
    (∀ I J α β, S.anticommFF (extQ I α) (extQ J β) = evenB (eps2 α β • Z I J)) ∧
    (∀ I J α β, S.anticommFF (extQBar I α) (extQBar J β) = evenB (eps2 α β • Zbar I J)) ∧
    (∀ I J, Z I J = -Z J I ∧ Zbar I J = -Zbar J I) := by
  have hQQ_P0 (I J : Fin N) (α β : Fin 2) : (S.anticommFF (extQ I α) (extQ J β)).1.2 = 0 := by
    have hR := S.superJacobi_BFF (evenM lorentzHR) (extQ I α) (extQ J β)
    have h0 (K : Fin N) (γ : Fin 2) : extLorentzAct lorentzHR (extQ K γ) = 0 :=
      Prod.ext (funext fun M' => funext fun δ => by simp [extLorentzAct, extQ, weylL_lorentz_chevalley.2.2.2.1])
        (funext fun _ => by simp [extLorentzAct, extQ])
    rw [hLor, hLor, h0, h0, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hR
    exact vec_eq_zero_of_lorentzHR_zero (by simpa [bracketEven, evenM, bracketBB] using congr_arg (fun Y : SuperEven × B => Y.1.2) hR)
  have hQBQB_P0 (I J : Fin N) (α β : Fin 2) : (S.anticommFF (extQBar I α) (extQBar J β)).1.2 = 0 := by
    have hL := S.superJacobi_BFF (evenM lorentzHL) (extQBar I α) (extQBar J β)
    have h0 (K : Fin N) (γ : Fin 2) : extLorentzAct lorentzHL (extQBar K γ) = 0 :=
      Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar])
        (funext fun M' => funext fun δ => by simp [extLorentzAct, extQBar, weylR_lorentz_chevalley.1])
    rw [hLor, hLor, h0, h0, map_zero, LinearMap.zero_apply, map_zero, add_zero] at hL
    exact vec_eq_zero_of_lorentzHL_zero (by simpa [bracketEven, evenM, bracketBB] using congr_arg (fun Y : SuperEven × B => Y.1.2) hL)
  dsimp only
  have hQQ_Z (I J : Fin N) (α β : Fin 2) :
      S.anticommFF (extQ I α) (extQ J β) = evenB (eps2 α β • (S.anticommFF (extQ I 0) (extQ J 1)).2) := by
    refine Prod.ext (Prod.ext (hLor0 _ _) (hQQ_P0 I J α β)) ?_
    let ω : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] B :=
      LinearMap.mk₂ ℂ (fun u v => (S.anticommFF (Pi.single I u, 0) (Pi.single J v, 0)).2)
        (fun a b v => by
          have h : ((Pi.single I (a + b), 0) : ExtendedSuperOdd N) = (Pi.single I a, 0) + (Pi.single I b, 0) :=
            Prod.ext (Pi.single_add _ _ _) (by simp)
          rw [h, map_add]; rfl)
        (fun c a v => by
          have h : ((Pi.single I (c • a), 0) : ExtendedSuperOdd N) = c • (Pi.single I a, 0) :=
            Prod.ext (Pi.single_smul _ _ _) (by simp)
          rw [h, map_smul]; rfl)
        (fun u a b => by
          have h : ((Pi.single J (a + b), 0) : ExtendedSuperOdd N) = (Pi.single J a, 0) + (Pi.single J b, 0) :=
            Prod.ext (Pi.single_add _ _ _) (by simp)
          rw [h, map_add]; rfl)
        (fun c u a => by
          have h : ((Pi.single J (c • a), 0) : ExtendedSuperOdd N) = c • (Pi.single J a, 0) :=
            Prod.ext (Pi.single_smul _ _ _) (by simp)
          rw [h, map_smul]; rfl)
    exact weylL_invariant_bilinear_eq_smul_eps2 ω (fun L u v => by
      have hjac := S.superJacobi_BFF (evenM L) (Pi.single I u, 0) (Pi.single J v, 0)
      rw [hLor, hLor] at hjac
      have h1 : extLorentzAct L (Pi.single I u, 0) = (Pi.single I (-(weylL L)ᵀ *ᵥ u), 0) :=
        Prod.ext (funext fun K => by by_cases h : K = I <;> simp [extLorentzAct, h])
          (funext fun _ => by simp [extLorentzAct])
      have h2 : extLorentzAct L (Pi.single J v, 0) = (Pi.single J (-(weylL L)ᵀ *ᵥ v), 0) :=
        Prod.ext (funext fun K => by by_cases h : K = J <;> simp [extLorentzAct, h])
          (funext fun _ => by simp [extLorentzAct])
      rw [h1, h2] at hjac
      simpa [ω, bracketEven, evenM] using (congr_arg Prod.snd hjac).symm) α β
  have hQBQB_Zb (I J : Fin N) (α β : Fin 2) :
      S.anticommFF (extQBar I α) (extQBar J β) = evenB (eps2 α β • (S.anticommFF (extQBar I 0) (extQBar J 1)).2) := by
    refine Prod.ext (Prod.ext (hLor0 _ _) (hQBQB_P0 I J α β)) ?_
    let ω : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] B :=
      LinearMap.mk₂ ℂ (fun u v => (S.anticommFF (0, Pi.single I u) (0, Pi.single J v)).2)
        (fun a b v => by
          have h : ((0, Pi.single I (a + b)) : ExtendedSuperOdd N) = (0, Pi.single I a) + (0, Pi.single I b) :=
            Prod.ext (by simp) (Pi.single_add _ _ _)
          rw [h, map_add]; rfl)
        (fun c a v => by
          have h : ((0, Pi.single I (c • a)) : ExtendedSuperOdd N) = c • (0, Pi.single I a) :=
            Prod.ext (by simp) (Pi.single_smul _ _ _)
          rw [h, map_smul]; rfl)
        (fun u a b => by
          have h : ((0, Pi.single J (a + b)) : ExtendedSuperOdd N) = (0, Pi.single J a) + (0, Pi.single J b) :=
            Prod.ext (by simp) (Pi.single_add _ _ _)
          rw [h, map_add]; rfl)
        (fun c u a => by
          have h : ((0, Pi.single J (c • a)) : ExtendedSuperOdd N) = c • (0, Pi.single J a) :=
            Prod.ext (by simp) (Pi.single_smul _ _ _)
          rw [h, map_smul]; rfl)
    exact weylR_invariant_bilinear_eq_smul_eps2 ω (fun L u v => by
      have hjac := S.superJacobi_BFF (evenM L) (0, Pi.single I u) (0, Pi.single J v)
      rw [hLor, hLor] at hjac
      have h1 : extLorentzAct L (0, Pi.single I u) = (0, Pi.single I (weylR L *ᵥ u)) :=
        Prod.ext (funext fun _ => by simp [extLorentzAct])
          (funext fun K => by by_cases h : K = I <;> simp [extLorentzAct, h])
      have h2 : extLorentzAct L (0, Pi.single J v) = (0, Pi.single J (weylR L *ᵥ v)) :=
        Prod.ext (funext fun _ => by simp [extLorentzAct])
          (funext fun K => by by_cases h : K = J <;> simp [extLorentzAct, h])
      rw [h1, h2] at hjac
      simpa [ω, bracketEven, evenM] using (congr_arg Prod.snd hjac).symm) α β
  refine ⟨hQQ_Z, hQBQB_Zb, fun I J => ⟨?_, ?_⟩⟩
  · have h2 := congr_arg Prod.snd (hQQ_Z J I 1 0)
    rw [S.anticommFF_symm] at h2
    simpa [eps2, evenB] using h2
  · have h2 := congr_arg Prod.snd (hQBQB_Zb J I 1 0)
    rw [S.anticommFF_symm] at h2
    simpa [eps2, evenB] using h2

/-- **Algebraic Haag–Łopuszański–Sohnius (1975) Classification Theorem (Spin-`1/2` `𝒩`-Extended 4D SUSY):**
Let `S : PoincareSuperExt B (ExtendedSuperOdd N)` be any `ℤ₂`-graded super-Poincaré extension over
a reductive internal Lie algebra `B` commuting with 4D Poincaré, with spin-`1/2` Weyl Lorentz
action `(1/2, 0) ⊕ (0, 1/2)`, `[P_μ, Q] = 0`, canonical conjugation `extConj`, and anticommutator
positivity (`∀ x, {x, x†} = 0 → x = 0`). Then:
1. All odd anticommutators have zero Lorentz component: `({x, y}).1.1 = 0`.
2. There exists an invertible matrix `M : Matrix (Fin N) (Fin N) ℂ` (`IsUnit M.det`) such that
   `{Q_α^I, Q̄_{β̇}^J} = 2 M_{I J} ∑_μ σ̄^μ_{αβ̇} P_μ`.
3. There exist antisymmetric internal generators `Z, Z̄ : Fin N → Fin N → B` (`Z^{IJ} = -Z^{JI}`,
   `Z̄^{IJ} = -Z̄^{JI}`, vanishing for `N = 1`) such that
   `{Q_α^I, Q_β^J} = ε_{αβ} Z^{I J}` and `{Q̄_{α̇}^I, Q̄_{β̇}^J} = ε_{α̇β̇} Z̄^{I J}`.
4. Every `Z^{I J}` and `Z̄^{I J}` is strictly central in the entire superalgebra
   `𝔤 = (SuperEven × B) ⊕ ExtendedSuperOdd N`. -/
theorem hls_classification_N_extended {N : ℕ} {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (hred : IsReductiveLieAlg B)
    (S : PoincareSuperExt B (ExtendedSuperOdd N))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd N), S.bracketBF (evenM L) x = extLorentzAct L x)
    (hTrans : ∀ (v : Fin 4 → ℂ) (x : ExtendedSuperOdd N), S.bracketBF (evenP v) x = 0)
    (hConj : S.conj = extConj)
    (hpos : ∀ x : ExtendedSuperOdd N, S.anticommFF x (S.conj x) = 0 → x = 0) :
    (∀ x y : ExtendedSuperOdd N, (S.anticommFF x y).1.1 = 0) ∧
    (∃ M : Matrix (Fin N) (Fin N) ℂ, IsUnit M.det ∧ ∀ (I J : Fin N) (α β : Fin 2),
      S.anticommFF (extQ I α) (extQBar J β) = evenP (fun τ => 2 * M I J * pauliSigmaBar τ α β)) ∧
    (∃ Z Zbar : Fin N → Fin N → B,
      (∀ I J α β, S.anticommFF (extQ I α) (extQ J β) = evenB (eps2 α β • Z I J)) ∧
      (∀ I J α β, S.anticommFF (extQBar I α) (extQBar J β) = evenB (eps2 α β • Zbar I J)) ∧
      (∀ I J, Z I J = -Z J I ∧ Zbar I J = -Zbar J I) ∧
      (∀ I J x, S.bracketBF (evenB (Z I J)) x = 0 ∧ S.bracketBF (evenB (Zbar I J)) x = 0) ∧
      (∀ I J X, bracketEven X (evenB (Z I J)) = 0 ∧ bracketEven X (evenB (Zbar I J)) = 0)) := by
  have hLor0 : ∀ x y : ExtendedSuperOdd N, (S.anticommFF x y).1.1 = 0 := fun x y =>
    even_centralizer_trans_lorentz_zero fun v => by
      rw [S.superJacobi_BFF, hTrans, hTrans, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  obtain ⟨M, hM⟩ := hls_pauli_matrix_exists S hLor hLor0
  have hM_unit : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
    have hinj : Function.Injective (Matrix.mulVecLin M) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let Qv : ExtendedSuperOdd N := ∑ I : Fin N, star (v I) • extQ I 0
      have hconj_Qv : S.conj Qv = ∑ J : Fin N, v J • extQBar J 0 := by
        rw [hConj]; simp only [Qv, map_sum, map_smulₛₗ, extConj_extQ, Complex.star_def, starRingEnd_self_apply]
      have hanti0 : S.anticommFF Qv (S.conj Qv) = 0 := by
        rw [hconj_Qv]; simp only [Qv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hM]
        refine Prod.ext (Prod.ext (by simp [evenP, Prod.fst_sum]) (funext fun τ => ?_)) (by simp [evenP, Prod.snd_sum])
        simp only [evenP, Prod.snd_sum, Prod.fst_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        calc ∑ J : Fin N, v J * ∑ I : Fin N, star (v I) * (2 * M I J * pauliSigmaBar τ 0 0)
            = ∑ I : Fin N, star (v I) * (2 * pauliSigmaBar τ 0 0 * (M *ᵥ v) I) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun I _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun J _ => by ring
          _ = 0 := Finset.sum_eq_zero fun I _ => by
              have hI : (M *ᵥ v) I = 0 := congr_fun hv I
              rw [hI, mul_zero, mul_zero]
      have hQ0 : Qv = 0 := hpos Qv hanti0
      ext I; have hI := congr_fun (congr_fun (congr_arg Prod.fst hQ0) I) 0
      simp only [Qv, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Prod.fst_zero, Pi.zero_apply] at hI
      rw [Finset.sum_eq_single I] at hI
      · simpa [extQ] using congr_arg star hI
      · intro J _ hJI; simp [extQ, hJI.symm]
      · intro h; exact absurd (Finset.mem_univ I) h
    have hbij : Function.Bijective (Matrix.mulVecLin M) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
    exact ⟨LinearMap.toMatrix' e.symm.toLinearMap, by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro w
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one, LinearMap.id_apply]
      exact e.apply_symm_apply w⟩
  obtain ⟨hQQ_Z, hQBQB_Zb, hZ_anti⟩ := hls_central_charges_form S hLor hLor0
  let Z : Fin N → Fin N → B := fun I J => (S.anticommFF (extQ I 0) (extQ J 1)).2
  let Zbar : Fin N → Fin N → B := fun I J => (S.anticommFF (extQBar I 0) (extQBar J 1)).2
  have hZ_comm_QBar : ∀ I J K γ, S.bracketBF (evenB (Z I J)) (extQBar K γ) = 0 := fun I J K γ => by
    have hjac := S.superJacobi_FFF (extQ I 0) (extQ J 1) (extQBar K γ)
    rw [hQQ_Z I J 0 1, hM J K 1 γ, S.anticommFF_symm (extQBar K γ) (extQ I 0), hM I K 0 γ,
      hTrans, hTrans, zero_add, zero_add] at hjac
    simpa [eps2] using hjac
  have hZb_comm_Q : ∀ I J K γ, S.bracketBF (evenB (Zbar I J)) (extQ K γ) = 0 := fun I J K γ => by
    have hjac := S.superJacobi_FFF (extQBar I 0) (extQBar J 1) (extQ K γ)
    rw [hQBQB_Zb I J 0 1, S.anticommFF_symm (extQBar J 1) (extQ K γ), hM K J γ 1, hM K I γ 0,
      hTrans, hTrans, zero_add, zero_add] at hjac
    simpa [eps2] using hjac
  have hZ_comm_Q : ∀ I J K γ, S.bracketBF (evenB (Z I J)) (extQ K γ) = 0 := fun I J K γ => by
    obtain ⟨rL, hrL⟩ := (internal_acts_flavor_only S hLor (Z I J)).1
    have hrM : rL * M = 0 := by
      ext A L
      have hjac := S.superJacobi_BFF (evenB (Z I J)) (extQ A 0) (extQBar L 0)
      rw [hM A L 0 0, hrL A 0, hZ_comm_QBar I J L 0, map_zero, add_zero] at hjac
      have hL0 : bracketEven (evenB (Z I J)) (evenP (fun τ => 2 * M A L * pauliSigmaBar τ 0 0)) = 0 := by
        simp [bracketEven, evenB, evenP, bracketBB]
      rw [hL0] at hjac
      have h0 := congr_fun (congr_arg (fun Y : SuperEven × B => Y.1.2) hjac.symm) 0
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hM,
        evenP, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, pauliSigmaBar, pauliSigma, etaDiag,
        Matrix.cons_val_zero, Complex.ofReal_one, one_smul, Matrix.of_apply, mul_one,
        Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h0
      change ∑ R : Fin N, rL A R * M R L = 0
      have h2 : (2 : ℂ) * ∑ R : Fin N, rL A R * M R L = 0 := by
        rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun R _ => by ring).trans h0
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hr0 : rL = 0 := by
      calc rL = rL * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
        _ = (rL * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hrM, Matrix.zero_mul]
    rw [hrL K γ, hr0]; simp
  have hZb_comm_QBar : ∀ I J K γ, S.bracketBF (evenB (Zbar I J)) (extQBar K γ) = 0 := fun I J K γ => by
    obtain ⟨rR, hrR⟩ := (internal_acts_flavor_only S hLor (Zbar I J)).2
    have hMr : M * rRᵀ = 0 := by
      ext A L
      have hjac := S.superJacobi_BFF (evenB (Zbar I J)) (extQ A 0) (extQBar L 0)
      rw [hM A L 0 0, hZb_comm_Q I J A 0, map_zero, LinearMap.zero_apply, zero_add, hrR L 0] at hjac
      have hL0 : bracketEven (evenB (Zbar I J)) (evenP (fun τ => 2 * M A L * pauliSigmaBar τ 0 0)) = 0 := by
        simp [bracketEven, evenB, evenP, bracketBB]
      rw [hL0] at hjac
      have h0 := congr_fun (congr_arg (fun Y : SuperEven × B => Y.1.2) hjac.symm) 0
      simp only [map_sum, map_smul, hM, evenP, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pauliSigmaBar, pauliSigma,
        etaDiag, Matrix.cons_val_zero, Complex.ofReal_one, one_smul, Matrix.of_apply, mul_one,
        Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h0
      change ∑ R : Fin N, M A R * rR L R = 0
      have h2 : (2 : ℂ) * ∑ R : Fin N, M A R * rR L R = 0 := by
        rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun R _ => by ring).trans h0
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hr0 : rR = 0 := by
      have htr : rRᵀ = 0 := by
        calc rRᵀ = (M⁻¹ * M) * rRᵀ := by rw [Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]
          _ = M⁻¹ * (M * rRᵀ) := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [hMr, Matrix.mul_zero]
      exact Matrix.transpose_injective (by simpa using htr)
    rw [hrR K γ, hr0]; simp
  have hZ_comm_odd : ∀ I J x, S.bracketBF (evenB (Z I J)) x = 0 := fun I J x => by
    rw [extOdd_decomp x, map_add, map_sum, map_sum]
    simp [map_smul, hZ_comm_Q, hZ_comm_QBar]
  have hZb_comm_odd : ∀ I J x, S.bracketBF (evenB (Zbar I J)) x = 0 := fun I J x => by
    rw [extOdd_decomp x, map_add, map_sum, map_sum]
    simp [map_smul, hZb_comm_Q, hZb_comm_QBar]
  let ZSub : Submodule ℂ B := Submodule.span ℂ (Set.range fun p : Fin N × Fin N => Z p.1 p.2)
  let ZIdeal : LieIdeal ℂ B :=
    { toSubmodule := ZSub
      lie_mem := fun {b x} hx => by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact ZSub.add_mem h1 h2)
          (fun c _ _ h1 => by rw [lie_smul]; exact ZSub.smul_mem c h1) hx
        rintro _ ⟨⟨I, J⟩, rfl⟩
        obtain ⟨rL, hrL⟩ := (internal_acts_flavor_only S hLor b).1
        have hjac := congr_arg Prod.snd (S.superJacobi_BFF (evenB b) (extQ I 0) (extQ J 1))
        rw [hQQ_Z I J 0 1, hrL I 0, hrL J 1] at hjac
        simp only [bracketEven, evenB, eps2, one_smul, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, Prod.snd_add, Prod.snd_sum, Prod.smul_snd] at hjac
        rw [hjac]
        exact ZSub.add_mem (ZSub.sum_mem fun K _ => ZSub.smul_mem _ (Submodule.subset_span ⟨(K, J), rfl⟩))
          (ZSub.sum_mem fun K _ => ZSub.smul_mem _ (Submodule.subset_span ⟨(I, K), rfl⟩)) }
  have hZIdeal_ab : ∀ x ∈ ZIdeal, ∀ y ∈ ZIdeal, ⁅x, y⁆ = 0 := fun x hx y hy => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [add_lie, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_lie, h1, smul_zero]) hx
    rintro _ ⟨⟨I, J⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [lie_smul, h1, smul_zero]) hy
    rintro _ ⟨⟨K, L⟩, rfl⟩
    have hjac := congr_arg Prod.snd (S.superJacobi_BFF (evenB (Z I J)) (extQ K 0) (extQ L 1))
    rw [hQQ_Z K L 0 1, hZ_comm_odd, hZ_comm_odd] at hjac
    simpa [bracketEven, evenB, eps2] using hjac
  have hZ_central_B : ∀ I J (b : B), ⁅b, Z I J⁆ = 0 := fun I J b =>
    abelian_ideal_central_of_reductive hred ZIdeal hZIdeal_ab b (Z I J) (Submodule.subset_span ⟨(I, J), rfl⟩)
  let ZbSub : Submodule ℂ B := Submodule.span ℂ (Set.range fun p : Fin N × Fin N => Zbar p.1 p.2)
  let ZbIdeal : LieIdeal ℂ B :=
    { toSubmodule := ZbSub
      lie_mem := fun {b x} hx => by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact ZbSub.add_mem h1 h2)
          (fun c _ _ h1 => by rw [lie_smul]; exact ZbSub.smul_mem c h1) hx
        rintro _ ⟨⟨I, J⟩, rfl⟩
        obtain ⟨rR, hrR⟩ := (internal_acts_flavor_only S hLor b).2
        have hjac := congr_arg Prod.snd (S.superJacobi_BFF (evenB b) (extQBar I 0) (extQBar J 1))
        rw [hQBQB_Zb I J 0 1, hrR I 0, hrR J 1] at hjac
        simp only [bracketEven, evenB, eps2, one_smul, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, Prod.snd_add, Prod.snd_sum, Prod.smul_snd] at hjac
        rw [hjac]
        exact ZbSub.add_mem (ZbSub.sum_mem fun K _ => ZbSub.smul_mem _ (Submodule.subset_span ⟨(K, J), rfl⟩))
          (ZbSub.sum_mem fun K _ => ZbSub.smul_mem _ (Submodule.subset_span ⟨(I, K), rfl⟩)) }
  have hZbIdeal_ab : ∀ x ∈ ZbIdeal, ∀ y ∈ ZbIdeal, ⁅x, y⁆ = 0 := fun x hx y hy => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [add_lie, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_lie, h1, smul_zero]) hx
    rintro _ ⟨⟨I, J⟩, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [lie_smul, h1, smul_zero]) hy
    rintro _ ⟨⟨K, L⟩, rfl⟩
    have hjac := congr_arg Prod.snd (S.superJacobi_BFF (evenB (Zbar I J)) (extQBar K 0) (extQBar L 1))
    rw [hQBQB_Zb K L 0 1, hZb_comm_odd, hZb_comm_odd] at hjac
    simpa [bracketEven, evenB, eps2] using hjac
  have hZb_central_B : ∀ I J (b : B), ⁅b, Zbar I J⁆ = 0 := fun I J b =>
    abelian_ideal_central_of_reductive hred ZbIdeal hZbIdeal_ab b (Zbar I J) (Submodule.subset_span ⟨(I, J), rfl⟩)
  exact ⟨hLor0, ⟨M, hM_unit, hM⟩, ⟨Z, Zbar, hQQ_Z, hQBQB_Zb, hZ_anti,
    fun I J x => ⟨hZ_comm_odd I J x, hZb_comm_odd I J x⟩,
    fun I J X => ⟨Prod.ext (by simp [bracketEven, evenB, bracketBB]) (hZ_central_B I J X.2),
                  Prod.ext (by simp [bracketEven, evenB, bracketBB]) (hZb_central_B I J X.2)⟩⟩⟩

end
end SymmetryPhysics.Spacetime.Symmetries
