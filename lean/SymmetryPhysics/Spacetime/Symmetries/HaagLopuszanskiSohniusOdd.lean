/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.HaagLopuszanskiSohniusNoGo

/-!
# Reductive Internal Algebras & `𝒩`-Extended Weyl Odd Sector for HLS Classification

Provides the structural odd-sector ingredients for the algebraic Haag–Łopuszański–Sohnius (1975)
classification:

1. **Reductive Internal Lie Algebras (`IsReductiveLieAlg`, `abelian_ideal_central_of_reductive`,
   `isReductiveLieAlg_of_isLieAbelian`):**
   Every abelian ideal of a reductive complex Lie algebra is central, and every abelian Lie
   algebra is reductive.
2. **`𝒩`-Extended Spin-`1/2` Odd Sector (`ExtendedSuperOdd`, `extQ`, `extQBar`, `extLorentzAct`,
   `extConj`):**
   `(ℂ^N ⊗ (1/2, 0)) ⊕ (ℂ^N ⊗ (0, 1/2))` with canonical Weyl Lorentz action and real-Lorentz
   antilinear involution `extConj`.
3. **Automatic Translation Commutation for `𝒩 = 1` (`n1_trans_commutes_Q`):**
   Proves `[P_μ, Q] = 0` and `[P_μ, Q̄] = 0` unconditionally for `𝒩 = 1` from `[P_μ, P_ν] = 0`,
   Lorentz equivariance, and real-translation conjugation.
4. **Flavor-Only Internal Action (`internal_acts_flavor_only`):**
   Every internal generator `b ∈ B` commuting with Lorentz acts purely on the flavor index `I`,
   preserving the `(1/2, 0)` and `(0, 1/2)` spinor components independently.
-/

namespace SymmetryPhysics.Spacetime.Symmetries

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### Section 1: Reductive Lie Algebras & Abelian-Ideal Centrality -/

/-- A complex Lie algebra `B` is reductive if every ideal `I : LieIdeal ℂ B` admits a
complementary ideal `J : LieIdeal ℂ B` with `I ⊓ J = ⊥` and `I ⊔ J = ⊤`. -/
def IsReductiveLieAlg (B : Type*) [LieRing B] [LieAlgebra ℂ B] : Prop :=
  ∀ I : LieIdeal ℂ B, ∃ J : LieIdeal ℂ B, I ⊓ J = ⊥ ∧ I ⊔ J = ⊤

/-- Every abelian ideal of a reductive Lie algebra is central. -/
theorem abelian_ideal_central_of_reductive {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (hred : IsReductiveLieAlg B) (I : LieIdeal ℂ B)
    (hab : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) :
    ∀ (b : B) (x : B), x ∈ I → ⁅b, x⁆ = 0 := by
  obtain ⟨J, hinf, hsup⟩ := hred I
  intro b x hx
  have hb : b ∈ (I : Submodule ℂ B) ⊔ (J : Submodule ℂ B) := by
    have : b ∈ (⊤ : LieIdeal ℂ B) := trivial
    rw [← hsup] at this; exact this
  rcases Submodule.mem_sup.mp hb with ⟨u, hu, v, hv, rfl⟩
  rw [add_lie, hab u hu x hx, zero_add]
  have hmemI : ⁅v, x⁆ ∈ I := I.lie_mem hx
  have hmemJ : ⁅v, x⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hv)
  have hmem : ⁅v, x⁆ ∈ I ⊓ J := ⟨hmemI, hmemJ⟩
  rw [hinf] at hmem; exact hmem

/-- Every abelian complex Lie algebra is reductive. -/
theorem isReductiveLieAlg_of_isLieAbelian (B : Type*) [LieRing B] [LieAlgebra ℂ B]
    [IsLieAbelian B] : IsReductiveLieAlg B := fun I => by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (I : Submodule ℂ B)
  let J : LieIdeal ℂ B :=
    { toSubmodule := K
      lie_mem := fun {_ _} _ => by rw [trivial_lie_zero]; exact K.zero_mem }
  refine ⟨J, ?_, ?_⟩
  · apply LieSubmodule.ext; intro x
    change x ∈ (I : Submodule ℂ B) ⊓ K ↔ x = 0
    rw [hK.inf_eq_bot]; simp
  · apply LieSubmodule.ext; intro x
    change x ∈ (I : Submodule ℂ B) ⊔ K ↔ True
    rw [hK.sup_eq_top]; simp

/-! ### Section 2: `𝒩`-Extended Weyl Odd Sector & Basis Lemmas -/

/-- `𝒩`-extended spin-`1/2` Weyl odd sector `(ℂ^N ⊗ (1/2, 0)) ⊕ (ℂ^N ⊗ (0, 1/2))`. -/
abbrev ExtendedSuperOdd (N : ℕ) := (Fin N → Fin 2 → ℂ) × (Fin N → Fin 2 → ℂ)

def extQ {N : ℕ} (I : Fin N) (α : Fin 2) : ExtendedSuperOdd N := (Pi.single I (Pi.single α 1), 0)
def extQBar {N : ℕ} (I : Fin N) (β : Fin 2) : ExtendedSuperOdd N := (0, Pi.single I (Pi.single β 1))

def extLorentzAct {N : ℕ} (L : LorentzAlgC) (x : ExtendedSuperOdd N) : ExtendedSuperOdd N :=
  (fun I => -(weylL L)ᵀ *ᵥ x.1 I, fun I => weylR L *ᵥ x.2 I)

def extConj {N : ℕ} : ExtendedSuperOdd N →ₗ⋆[ℂ] ExtendedSuperOdd N where
  toFun x := (fun I α => star (x.2 I α), fun I α => star (x.1 I α))
  map_add' _ _ := Prod.ext (funext fun _ => funext fun _ => star_add _ _)
    (funext fun _ => funext fun _ => star_add _ _)
  map_smul' _ _ := Prod.ext (funext fun _ => funext fun _ => by simp)
    (funext fun _ => funext fun _ => by simp)

lemma extConj_involutive {N : ℕ} (x : ExtendedSuperOdd N) : extConj (extConj x) = x :=
  Prod.ext (funext fun _ => funext fun _ => star_star _)
    (funext fun _ => funext fun _ => star_star _)

lemma extConj_extQ {N : ℕ} (I : Fin N) (α : Fin 2) : extConj (extQ I α) = extQBar I α := by
  refine Prod.ext (funext fun J => funext fun β => by simp [extConj, extQ, extQBar])
    (funext fun J => funext fun β => ?_)
  simp only [extConj, extQ, extQBar, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hIJ : J = I
  · subst hIJ; by_cases hαβ : β = α <;> simp [hαβ]
  · simp [hIJ]

lemma extConj_real_lorentz {N : ℕ} (L : LorentzAlg) (x : ExtendedSuperOdd N) :
    extLorentzAct (lorentzOfReal L) (extConj x) = extConj (extLorentzAct (lorentzOfReal L) x) := by
  have hrel := weylR_lorentzOfReal_eq_star_neg_transpose_weylL L
  refine Prod.ext (funext fun I => funext fun α => ?_) (funext fun I => funext fun α => ?_)
  · simp only [extLorentzAct, extConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun β _ => ?_
    have hent : (-(weylL (lorentzOfReal L))ᵀ) α β = star (weylR (lorentzOfReal L) α β) := by
      rw [hrel, Matrix.map_apply, star_star]
    rw [hent]
  · simp only [extLorentzAct, extConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun β _ => ?_
    have hent : weylR (lorentzOfReal L) α β = star ((-(weylL (lorentzOfReal L))ᵀ) α β) := by
      rw [hrel, Matrix.map_apply]
    rw [hent]

lemma extOdd_decomp {N : ℕ} (x : ExtendedSuperOdd N) :
    x = (∑ I : Fin N, ∑ α : Fin 2, x.1 I α • extQ I α) +
        (∑ I : Fin N, ∑ β : Fin 2, x.2 I β • extQBar I β) := by
  refine Prod.ext (funext fun I => funext fun α => ?_) (funext fun I => funext fun β => ?_)
  · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, extQBar, Prod.smul_fst,
      Pi.smul_apply, smul_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single I]
    · fin_cases α <;> simp [extQ, Fin.sum_univ_two]
    · intro J _ hJI; simp [extQ, hJI.symm]
    · intro h; exact absurd (Finset.mem_univ I) h
  · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, extQ, Prod.smul_snd,
      Pi.smul_apply, smul_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single I]
    · fin_cases β <;> simp [extQBar, Fin.sum_univ_two]
    · intro J _ hJI; simp [extQBar, hJI.symm]
    · intro h; exact absurd (Finset.mem_univ I) h

/-! ### Section 3: Automatic Translation Commutation for `𝒩 = 1` -/

private lemma pauliSigmaBar_n1_vecs :
    (pauliSigmaBar 0 *ᵥ ![-((Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 0] = ![0, 1]) ∧
    (pauliSigmaBar 3 *ᵥ ![-((Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 0] = ![0, 1]) ∧
    (pauliSigmaBar 0 *ᵥ ![-((Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 0] = ![-1, 0]) ∧
    (pauliSigmaBar 3 *ᵥ ![-((Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) 0] = ![1, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext β; fin_cases β <;> simp [pauliSigmaBar, pauliSigma, etaDiag])

private lemma n1_trans_Q_components {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B (ExtendedSuperOdd 1))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd 1), S.bracketBF (evenM L) x = extLorentzAct L x) :
    (∀ (v : Fin 4 → ℂ) (q : Fin 2 → ℂ), (S.bracketBF (evenP v) (fun _ => q, 0)).1 0 = 0) ∧
    (∃ c : ℂ, ∀ (μ : Fin 4) (α : Fin 2),
      (S.bracketBF (evenP (Pi.single μ 1)) (extQ 0 α)).2 0 =
        c • (pauliSigmaBar μ *ᵥ ![-((Pi.single α (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single α (1 : ℂ) : Fin 2 → ℂ) 0])) := by
  have hevenP_add (v₁ v₂ : Fin 4 → ℂ) : (evenP (v₁ + v₂) : SuperEven × B) = evenP v₁ + evenP v₂ :=
    Prod.ext (Prod.ext (by simp [evenP]) rfl) (by simp [evenP])
  have hevenP_smul (c : ℂ) (v : Fin 4 → ℂ) : (evenP (c • v) : SuperEven × B) = c • evenP v :=
    Prod.ext (Prod.ext (by simp [evenP]) rfl) (by simp [evenP])
  have hbrMP (L : LorentzAlgC) (v : Fin 4 → ℂ) :
      bracketEven (evenM L) (evenP v) = (evenP (L.1 *ᵥ v) : SuperEven × B) :=
    Prod.ext (Prod.ext (by simp [bracketEven, evenM, evenP, bracketBB])
      (by simp [bracketEven, evenM, evenP, bracketBB]))
      (by simp [bracketEven, evenM, evenP])
  have hactL (L : LorentzAlgC) (q : Fin 2 → ℂ) :
      extLorentzAct L (fun _ : Fin 1 => q, 0) = (fun _ : Fin 1 => -(weylL L)ᵀ *ᵥ q, 0) :=
    Prod.ext rfl (funext fun _ => by simp [extLorentzAct])
  refine ⟨?_, ?_⟩
  · let Ψ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v =>
          { toFun := fun q => (S.bracketBF (evenP v) (fun _ => q, 0)).1 0
            map_add' := fun q₁ q₂ => by
              have h : ((fun _ : Fin 1 => q₁ + q₂, (0 : Fin 1 → Fin 2 → ℂ)) : ExtendedSuperOdd 1) =
                (fun _ => q₁, 0) + (fun _ => q₂, 0) := Prod.ext rfl (by simp)
              rw [h, map_add]; rfl
            map_smul' := fun c q => by
              have h : ((fun _ : Fin 1 => c • q, (0 : Fin 1 → Fin 2 → ℂ)) : ExtendedSuperOdd 1) =
                c • (fun _ => q, 0) := Prod.ext rfl (by simp)
              rw [h, map_smul]; rfl }
        map_add' := fun v₁ v₂ => LinearMap.ext fun q => by
          rw [hevenP_add, map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c v => LinearMap.ext fun q => by
          rw [hevenP_smul, map_smul, LinearMap.smul_apply]; rfl }
    have hΨ0 : Ψ = 0 := lorentz_vec_weylL_to_weylL_eq_zero Ψ fun L v q => by
      have hjac := S.superJacobi_BBF (evenM L) (evenP v) (fun _ => q, 0)
      rw [hbrMP, hLor, hLor, hactL] at hjac
      have h1 := congr_fun (congr_arg Prod.fst hjac) 0
      simpa [Ψ, extLorentzAct] using (sub_eq_iff_eq_add.mp h1)
    intro v q; exact congr_arg (fun f => f v q) hΨ0
  · let Ψ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v =>
          { toFun := fun q => (S.bracketBF (evenP v) (fun _ => q, 0)).2 0
            map_add' := fun q₁ q₂ => by
              have h : ((fun _ : Fin 1 => q₁ + q₂, (0 : Fin 1 → Fin 2 → ℂ)) : ExtendedSuperOdd 1) =
                (fun _ => q₁, 0) + (fun _ => q₂, 0) := Prod.ext rfl (by simp)
              rw [h, map_add]; rfl
            map_smul' := fun c q => by
              have h : ((fun _ : Fin 1 => c • q, (0 : Fin 1 → Fin 2 → ℂ)) : ExtendedSuperOdd 1) =
                c • (fun _ => q, 0) := Prod.ext rfl (by simp)
              rw [h, map_smul]; rfl }
        map_add' := fun v₁ v₂ => LinearMap.ext fun q => by
          rw [hevenP_add, map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c v => LinearMap.ext fun q => by
          rw [hevenP_smul, map_smul, LinearMap.smul_apply]; rfl }
    obtain ⟨c, hc⟩ := lorentz_vec_weylL_to_weylR_unique Ψ fun L v q => by
      have hjac := S.superJacobi_BBF (evenM L) (evenP v) (fun _ => q, 0)
      rw [hbrMP, hLor, hLor, hactL] at hjac
      have h2 := congr_fun (congr_arg Prod.snd hjac) 0
      simpa [Ψ, extLorentzAct] using (sub_eq_iff_eq_add.mp h2)
    refine ⟨c, fun μ α => ?_⟩
    have hq_eq : (extQ (0 : Fin 1) α) = (fun _ : Fin 1 => Pi.single α 1, 0) :=
      Prod.ext (funext fun i => by fin_cases i; simp [extQ]) rfl
    rw [hq_eq]; exact hc μ α

/-- **Automatic Translation Commutation for `𝒩 = 1`:**
In any `𝒩 = 1` super-Poincaré extension where real translations commute with conjugation,
`[P_μ, Q] = 0` and `[P_μ, Q̄] = 0` follow unconditionally from `[P_μ, P_ν] = 0` and Lorentz
equivariance. -/
theorem n1_trans_commutes_Q {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B (ExtendedSuperOdd 1))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd 1), S.bracketBF (evenM L) x = extLorentzAct L x)
    (hConj : S.conj = extConj)
    (hConjP : ∀ (v : Fin 4 → ℝ) (x : ExtendedSuperOdd 1),
      S.bracketBF (evenP (fun μ => (v μ : ℂ))) (S.conj x) =
        S.conj (S.bracketBF (evenP (fun μ => (v μ : ℂ))) x)) :
    ∀ (v : Fin 4 → ℂ) (x : ExtendedSuperOdd 1), S.bracketBF (evenP v) x = 0 := by
  obtain ⟨hP_L, c, hc⟩ := n1_trans_Q_components S hLor
  have hQ_eq (μ : Fin 4) (α : Fin 2) :
      S.bracketBF (evenP (Pi.single μ 1)) (extQ 0 α) =
        (0, fun _ => c • (pauliSigmaBar μ *ᵥ ![-((Pi.single α (1 : ℂ) : Fin 2 → ℂ) 1), (Pi.single α (1 : ℂ) : Fin 2 → ℂ) 0])) := by
    refine Prod.ext (funext fun i => by
      fin_cases i
      have hq_eq : (extQ (0 : Fin 1) α) = (fun _ : Fin 1 => Pi.single α 1, 0) :=
        Prod.ext (funext fun j => by fin_cases j; simp [extQ]) rfl
      rw [hq_eq]; exact hP_L _ _)
      (funext fun i => by fin_cases i; exact hc μ α)
  have hQBar_eq (μ : Fin 4) (α : Fin 2) :
      S.bracketBF (evenP (Pi.single μ 1)) (extQBar 0 α) =
        extConj (S.bracketBF (evenP (Pi.single μ 1)) (extQ 0 α)) := by
    have hreal : (Pi.single μ (1 : ℂ) : Fin 4 → ℂ) = fun ν => ((Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν : ℂ) := by
      ext ν; by_cases h : ν = μ <;> simp [h]
    rw [hreal, ← extConj_extQ 0 α, ← hConj, hConjP]
  have hc0 : c = 0 := by
    have hjac := S.superJacobi_BBF (evenP (Pi.single 0 1)) (evenP (Pi.single 3 1)) (extQ 0 0)
    have hbr : bracketEven (evenP (Pi.single 0 1)) (evenP (Pi.single 3 1)) = (0 : SuperEven × B) :=
      Prod.ext (Prod.ext (by simp [bracketEven, evenP, bracketBB])
        (funext fun μ => by simp [bracketEven, evenP, bracketBB]))
        (by simp [bracketEven, evenP])
    rw [hbr, map_zero, LinearMap.zero_apply, sub_eq_zero] at hjac
    obtain ⟨hv00, hv30, hv01, hv31⟩ := pauliSigmaBar_n1_vecs
    have h00 : S.bracketBF (evenP (Pi.single 0 1)) (extQ 0 0) = c • extQBar 0 1 := by
      rw [hQ_eq 0 0, hv00]; refine Prod.ext (by simp [extQBar]) (funext fun i => funext fun β => ?_)
      fin_cases i; fin_cases β <;> simp [extQBar]
    have h30 : S.bracketBF (evenP (Pi.single 3 1)) (extQ 0 0) = c • extQBar 0 1 := by
      rw [hQ_eq 3 0, hv30]; refine Prod.ext (by simp [extQBar]) (funext fun i => funext fun β => ?_)
      fin_cases i; fin_cases β <;> simp [extQBar]
    have h01 : S.bracketBF (evenP (Pi.single 0 1)) (extQBar 0 1) = (-star c) • extQ 0 0 := by
      rw [hQBar_eq 0 1, hQ_eq 0 1, hv01]
      refine Prod.ext (funext fun i => funext fun β => ?_) (funext fun i => funext fun β => by simp [extConj, extQ])
      fin_cases i; fin_cases β <;> simp [extConj, extQ]
    have h31 : S.bracketBF (evenP (Pi.single 3 1)) (extQBar 0 1) = (star c) • extQ 0 0 := by
      rw [hQBar_eq 3 1, hQ_eq 3 1, hv31]
      refine Prod.ext (funext fun i => funext fun β => ?_) (funext fun i => funext fun β => by simp [extConj, extQ])
      fin_cases i; fin_cases β <;> simp [extConj, extQ]
    rw [h30, h00, map_smul, map_smul, h01, h31, smul_smul, smul_smul] at hjac
    have hent := congr_fun (congr_fun (congr_arg Prod.fst hjac) 0) 0
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, extQ, Pi.single_eq_same, mul_one] at hent
    have hmul : c * star c = 0 := by linear_combination -hent / 2
    have hsq : ((‖c‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hmul]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast hsq))
  intro v x
  have hv : v = ∑ μ : Fin 4, v μ • Pi.single μ 1 := by ext μ; simp [Finset.sum_apply, Pi.single_apply]
  have hPe : (evenP v : SuperEven × B) = ∑ μ : Fin 4, v μ • evenP (Pi.single μ 1) := by
    refine Prod.ext (Prod.ext (by simp [evenP, Prod.fst_sum]) ?_) (by simp [evenP, Prod.snd_sum])
    simp only [evenP, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]; exact hv
  rw [hPe, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [map_smul, LinearMap.smul_apply, extOdd_decomp x, map_add, map_sum, map_sum]
  have h1 : ∀ I : Fin 1, ∑ α : Fin 2, S.bracketBF (evenP (Pi.single μ 1)) (x.1 I α • extQ I α) = 0 := fun I => by
    rw [Fin.eq_zero I]; refine Finset.sum_eq_zero fun α _ => ?_
    rw [map_smul, hQ_eq μ α, hc0, zero_smul]; exact smul_zero _
  have h2 : ∀ I : Fin 1, ∑ β : Fin 2, S.bracketBF (evenP (Pi.single μ 1)) (x.2 I β • extQBar I β) = 0 := fun I => by
    rw [Fin.eq_zero I]; refine Finset.sum_eq_zero fun β _ => ?_
    rw [map_smul, hQBar_eq μ β, hQ_eq μ β, hc0, zero_smul,
      show ((0, fun _ : Fin 1 => (0 : Fin 2 → ℂ)) : ExtendedSuperOdd 1) = 0 from rfl,
      map_zero, smul_zero]
  simp only [map_sum, h1, h2, Finset.sum_const_zero, add_zero, smul_zero]

/-! ### Section 4: Flavor-Only Action of Internal Symmetries -/

lemma internal_acts_flavor_only {N : ℕ} {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B (ExtendedSuperOdd N))
    (hLor : ∀ (L : LorentzAlgC) (x : ExtendedSuperOdd N), S.bracketBF (evenM L) x = extLorentzAct L x)
    (b : B) :
    (∃ rL : Matrix (Fin N) (Fin N) ℂ, ∀ I α, S.bracketBF (evenB b) (extQ I α) = ∑ K : Fin N, rL I K • extQ K α) ∧
    (∃ rR : Matrix (Fin N) (Fin N) ℂ, ∀ I β, S.bracketBF (evenB b) (extQBar I β) = ∑ K : Fin N, rR I K • extQBar K β) := by
  have hcomm (L : LorentzAlgC) (x : ExtendedSuperOdd N) :
      extLorentzAct L (S.bracketBF (evenB b) x) = S.bracketBF (evenB b) (extLorentzAct L x) := by
    have hjac := S.superJacobi_BBF (evenM L) (evenB b) x
    have hbr : bracketEven (evenM L) (evenB b) = (0 : SuperEven × B) := by simp [bracketEven, evenM, evenB, bracketBB]
    rw [hbr, map_zero, LinearMap.zero_apply, sub_eq_zero, hLor, hLor] at hjac; exact hjac
  have hQ_R0 (I : Fin N) (α : Fin 2) : (S.bracketBF (evenB b) (extQ I α)).2 = 0 := by
    have h := congr_arg Prod.snd (hcomm lorentzHR (extQ I α))
    have h0 : extLorentzAct lorentzHR (extQ I α) = 0 :=
      Prod.ext (funext fun K => funext fun γ => by simp [extLorentzAct, extQ, weylL_lorentz_chevalley.2.2.2.1])
        (funext fun _ => by simp [extLorentzAct, extQ])
    rw [h0, map_zero] at h
    ext K γ; have hK := congr_fun (congr_fun h K) γ
    simp only [extLorentzAct, weylR_lorentz_chevalley.2.2.2.1, Prod.snd_zero, Pi.zero_apply] at hK
    fin_cases γ <;> simpa [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK
  have hQB_L0 (I : Fin N) (β : Fin 2) : (S.bracketBF (evenB b) (extQBar I β)).1 = 0 := by
    have h := congr_arg Prod.fst (hcomm lorentzHL (extQBar I β))
    have h0 : extLorentzAct lorentzHL (extQBar I β) = 0 :=
      Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar])
        (funext fun K => funext fun γ => by simp [extLorentzAct, extQBar, weylR_lorentz_chevalley.1])
    rw [h0, map_zero] at h
    ext K γ; have hK := congr_fun (congr_fun h K) γ
    simp only [extLorentzAct, weylL_lorentz_chevalley.1, Prod.fst_zero, Pi.zero_apply] at hK
    fin_cases γ <;> simpa [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK
  refine ⟨⟨fun I K => (S.bracketBF (evenB b) (extQ I 0)).1 K 0, fun I α => ?_⟩,
          ⟨fun I K => (S.bracketBF (evenB b) (extQBar I 0)).2 K 0, fun I β => ?_⟩⟩
  · have hH0 : extLorentzAct lorentzHL (extQ I 0) = extQ I 0 := by
      refine Prod.ext (funext fun K => funext fun γ => ?_) (funext fun _ => by simp [extLorentzAct, extQ])
      simp only [extLorentzAct, extQ, weylL_lorentz_chevalley.1]
      by_cases hKI : K = I
      · subst hKI; fin_cases γ <;> simp [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [hKI]
    have hF0 : extLorentzAct lorentzFL (extQ I 0) = extQ I 1 := by
      refine Prod.ext (funext fun K => funext fun γ => ?_) (funext fun _ => by simp [extLorentzAct, extQ])
      simp only [extLorentzAct, extQ, weylL_lorentz_chevalley.2.2.1]
      by_cases hKI : K = I
      · subst hKI; fin_cases γ <;> simp [sl2F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [hKI]
    have h01 (K : Fin N) : (S.bracketBF (evenB b) (extQ I 0)).1 K 1 = 0 := by
      have h := congr_fun (congr_fun (congr_arg Prod.fst (hcomm lorentzHL (extQ I 0))) K) 1
      rw [hH0] at h
      simp [extLorentzAct, weylL_lorentz_chevalley.1, sl2H, dotProduct, Fin.sum_univ_two] at h
      linear_combination -h / 2
    match α with
    | 0 =>
      refine Prod.ext (funext fun K => funext fun γ => ?_) (by rw [hQ_R0]; simp [extQ, Prod.snd_sum])
      rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single K]
      · match γ with
        | 0 => simp [extQ]
        | 1 => rw [h01 K]; simp [extQ]
      · intro J _ hJK; simp [extQ, hJK.symm]
      · intro h; exact absurd (Finset.mem_univ K) h
    | 1 =>
      have h1 := hcomm lorentzFL (extQ I 0); rw [hF0] at h1; rw [← h1]
      refine Prod.ext (funext fun K => funext fun γ => ?_)
        (funext fun _ => by simp [extLorentzAct, extQ, Prod.snd_sum, weylR_lorentz_chevalley.2.2.1])
      rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single K]
      · simp only [extLorentzAct, weylL_lorentz_chevalley.2.2.1]
        fin_cases γ <;> simp [sl2F, extQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro J _ hJK; simp [extQ, hJK.symm]
      · intro h; exact absurd (Finset.mem_univ K) h
  · have hH0 : extLorentzAct lorentzHR (extQBar I 0) = extQBar I 0 := by
      refine Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar]) (funext fun K => funext fun γ => ?_)
      simp only [extLorentzAct, extQBar, weylR_lorentz_chevalley.2.2.2.1]
      by_cases hKI : K = I
      · subst hKI; fin_cases γ <;> simp [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [hKI]
    have hF0 : extLorentzAct lorentzFR (extQBar I 0) = extQBar I 1 := by
      refine Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar]) (funext fun K => funext fun γ => ?_)
      simp only [extLorentzAct, extQBar, weylR_lorentz_chevalley.2.2.2.2.2]
      by_cases hKI : K = I
      · subst hKI; fin_cases γ <;> simp [sl2F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [hKI]
    have h01 (K : Fin N) : (S.bracketBF (evenB b) (extQBar I 0)).2 K 1 = 0 := by
      have h := congr_fun (congr_fun (congr_arg Prod.snd (hcomm lorentzHR (extQBar I 0))) K) 1
      rw [hH0] at h
      simp [extLorentzAct, weylR_lorentz_chevalley.2.2.2.1, sl2H, dotProduct, Fin.sum_univ_two] at h
      linear_combination -h / 2
    match β with
    | 0 =>
      refine Prod.ext (by rw [hQB_L0]; simp [extQBar, Prod.fst_sum]) (funext fun K => funext fun γ => ?_)
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single K]
      · match γ with
        | 0 => simp [extQBar]
        | 1 => rw [h01 K]; simp [extQBar]
      · intro J _ hJK; simp [extQBar, hJK.symm]
      · intro h; exact absurd (Finset.mem_univ K) h
    | 1 =>
      have h1 := hcomm lorentzFR (extQBar I 0); rw [hF0] at h1; rw [← h1]
      refine Prod.ext (funext fun _ => by simp [extLorentzAct, extQBar, Prod.fst_sum, weylL_lorentz_chevalley.2.2.2.2.2])
        (funext fun K => funext fun γ => ?_)
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single K]
      · simp only [extLorentzAct, weylR_lorentz_chevalley.2.2.2.2.2]
        fin_cases γ <;> simp [sl2F, extQBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro J _ hJK; simp [extQBar, hJK.symm]
      · intro h; exact absurd (Finset.mem_univ K) h

end
end SymmetryPhysics.Spacetime.Symmetries
