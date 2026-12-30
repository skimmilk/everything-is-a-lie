/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.SMEFTFlavorTensors

/-!
# Symmetry-Constrained Hermitian Four-Fermion Flavor Tensor Spaces

Constructs the concrete real vector spaces of `N_f`-generation Wilson coefficient tensors
for the two symmetry-constrained Hermitian four-fermion classes in the Warsaw basis and
proves their exact CP-even, CP-odd, and total real dimensions (`Module.finrank ℝ`):

1. `HermSwapTen4Space N_f` (`Q_ll, Q_qq^(1), Q_qq^(3), Q_uu, Q_dd`):
   Hermitian + bilinear exchange `(p,r) ↔ (s,t)`:
   `N_f²(N_f²+3)/4` CP-even, `N_f²(N_f²-1)/4` CP-odd, `N_f²(N_f²+1)/2` total.
2. `HermFierzTen4Space N_f` (`Q_ee`):
   Hermitian + Fierz exchange `p ↔ s` and `r ↔ t`:
   `K(K+1)/2` CP-even, `K(K-1)/2` CP-odd, `K²` total with `K = N_f(N_f+1)/2`.
-/

namespace EverythingIsALie.Parameters
noncomputable section

/-! ## 1. Hermitian Bilinear-Swap 4-Fermion Space (`Q_ll, Q_qq^(1), Q_qq^(3), Q_uu, Q_dd`) -/

/-- Hermitian bilinear-swap 4-index tensor space: `T_{rpts} = T_{prst}^*` and `T_{stpr} = T_{prst}`. -/
def HermSwapTen4Space (N_f : ℕ) :
    Submodule ℝ ((Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℂ) where
  carrier := {T | (∀ A B, T (A.swap, B.swap) = star (T (A, B))) ∧ (∀ A B, T (B, A) = T (A, B))}
  add_mem' h1 h2 := ⟨fun A B => by simp [h1.1 A B, h2.1 A B], fun A B => by simp [h1.2 A B, h2.2 A B]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun A B => by simp [h.1 A B, Complex.real_smul], fun A B => by simp [h.2 A B]⟩

def HermSwapTen4CPEven (N_f : ℕ) :
    Submodule ℝ ((Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℝ) where
  carrier := {R | (∀ A B, R (A.swap, B.swap) = R (A, B)) ∧ (∀ A B, R (B, A) = R (A, B))}
  add_mem' h1 h2 := ⟨fun A B => by simp [h1.1 A B, h2.1 A B], fun A B => by simp [h1.2 A B, h2.2 A B]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun A B => by simp [h.1 A B], fun A B => by simp [h.2 A B]⟩

def HermSwapTen4CPOdd (N_f : ℕ) :
    Submodule ℝ ((Fin N_f × Fin N_f) × (Fin N_f × Fin N_f) → ℝ) where
  carrier := {I | (∀ A B, I (A.swap, B.swap) = -I (A, B)) ∧ (∀ A B, I (B, A) = I (A, B))}
  add_mem' h1 h2 :=
    ⟨fun A B => by simp [h1.1 A B, h2.1 A B]; ring, fun A B => by simp [h1.2 A B, h2.2 A B]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun A B => by simp [h.1 A B], fun A B => by simp [h.2 A B]⟩

private def pairRev {N_f : ℕ} (i : Fin (N_f * N_f)) : Fin (N_f * N_f) :=
  finProdFinEquiv (finProdFinEquiv.symm i).swap

private lemma pairRev_invol {N_f : ℕ} (i : Fin (N_f * N_f)) : pairRev (pairRev i) = i := by
  simp only [pairRev, Equiv.symm_apply_apply, Prod.swap_swap, Equiv.apply_symm_apply]

private def symPairRev {N_f : ℕ} (x : SymPair (N_f * N_f)) : SymPair (N_f * N_f) :=
  mkSymPair (pairRev x.1.1) (pairRev x.1.2)

private lemma symPairRev_mkSymPair {N_f : ℕ} (a b : Fin (N_f * N_f)) :
    symPairRev (mkSymPair a b) = mkSymPair (pairRev a) (pairRev b) := by
  by_cases h : a ≤ b
  · simp only [mkSymPair, dif_pos h, symPairRev]
  · simp only [mkSymPair, dif_neg h, symPairRev]
    exact mkSymPair_comm (pairRev b) (pairRev a)

private lemma symPairRev_invol {N_f : ℕ} (x : SymPair (N_f * N_f)) :
    symPairRev (symPairRev x) = x := by
  conv_lhs => rw [← mkSymPair_self_le x]
  rw [symPairRev_mkSymPair, symPairRev_mkSymPair, pairRev_invol, pairRev_invol, mkSymPair_self_le]

private lemma card_symPairRev_fixed (N_f : ℕ) :
    (Finset.univ.filter fun x : SymPair (N_f * N_f) => symPairRev x = x).card = N_f * N_f := by
  let e := finProdFinEquiv (m := N_f) (n := N_f)
  let φ : Fin N_f × Fin N_f → SymPair (N_f * N_f) := fun p =>
    if p.1 ≤ p.2 then mkSymPair (e (p.1, p.1)) (e (p.2, p.2))
    else mkSymPair (e (p.1, p.2)) (e (p.2, p.1))
  have hbij : (Finset.univ : Finset (Fin N_f × Fin N_f)).card =
      (Finset.univ.filter fun x : SymPair (N_f * N_f) => symPairRev x = x).card :=
    Finset.card_bij (fun p _ => φ p)
      (fun p _ => by
        rcases p with ⟨p, r⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [φ]; split_ifs with hpr
        · rw [symPairRev_mkSymPair]; simp only [pairRev, e, Equiv.symm_apply_apply, Prod.swap_prod_mk]
        · rw [symPairRev_mkSymPair]
          simp only [pairRev, e, Equiv.symm_apply_apply, Prod.swap_prod_mk]
          exact mkSymPair_comm _ _)
      (fun a _ b _ h => by
        rcases a with ⟨p1, r1⟩; rcases b with ⟨p2, r2⟩
        dsimp only [φ] at h
        split_ifs at h with h1 h2 h2
        · rw [mkSymPair_eq_iff] at h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext (Prod.mk.inj (e.injective ha)).1 (Prod.mk.inj (e.injective hb)).1
          · have hp : p1 = r2 := (Prod.mk.inj (e.injective ha)).1
            have hr : r1 = p2 := (Prod.mk.inj (e.injective hb)).1
            have hle1 : p1 ≤ r1 := h1
            have hle2 : p2 ≤ r2 := h2
            have hp2 : p1 = p2 := le_antisymm (hr ▸ hle1) (hp ▸ hle2)
            exact Prod.ext hp2 (hr.trans (hp2.symm.trans hp))
        · rw [mkSymPair_eq_iff] at h
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            [have := Prod.mk.inj (e.injective ha); have := Prod.mk.inj (e.injective ha)] <;> omega
        · rw [mkSymPair_eq_iff] at h
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            [have := Prod.mk.inj (e.injective ha); have := Prod.mk.inj (e.injective ha)] <;> omega
        · rw [mkSymPair_eq_iff] at h
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact e.injective ha
          · have := Prod.mk.inj (e.injective ha); omega)
      (fun x hx => by
        rcases x with ⟨⟨i, j⟩, hij⟩
        have hfix : mkSymPair (pairRev i) (pairRev j) = mkSymPair i j := by
          have hfx := (Finset.mem_filter.mp hx).2
          simpa only [symPairRev, mkSymPair_self_le] using hfx.trans (mkSymPair_self_le ⟨(i, j), hij⟩).symm
        rw [mkSymPair_eq_iff] at hfix
        rcases hfix with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · rcases hi' : e.symm i with ⟨p, p'⟩; rcases hj' : e.symm j with ⟨r, r'⟩
          have hp : p' = p := by
            have := congrArg e.symm hi; simp only [pairRev, e, Equiv.symm_apply_apply, hi'] at this
            exact (Prod.mk.inj this).1
          have hr : r' = r := by
            have := congrArg e.symm hj; simp only [pairRev, e, Equiv.symm_apply_apply, hj'] at this
            exact (Prod.mk.inj this).1
          rw [hp] at hi'; rw [hr] at hj'
          have hiE : e (p, p) = i := by rw [← hi', Equiv.apply_symm_apply]
          have hjE : e (r, r) = j := by rw [← hj', Equiv.apply_symm_apply]
          by_cases hpr : p ≤ r
          · refine ⟨(p, r), Finset.mem_univ _, ?_⟩
            simp only [φ, hpr, ↓reduceIte, hiE, hjE]; exact mkSymPair_self_le ⟨(i, j), hij⟩
          · refine ⟨(r, p), Finset.mem_univ _, ?_⟩
            simp only [φ, le_of_not_ge hpr, ↓reduceIte, hiE, hjE]
            rw [mkSymPair_comm]; exact mkSymPair_self_le ⟨(i, j), hij⟩
        · rcases hi' : e.symm i with ⟨p, r⟩
          have hjE : e (r, p) = j := by simpa [pairRev, e, hi'] using hi
          have hiE : e (p, r) = i := by rw [← hi', Equiv.apply_symm_apply]
          rcases lt_trichotomy p r with hpr | rfl | hpr
          · refine ⟨(r, p), Finset.mem_univ _, ?_⟩
            simp only [φ, not_le_of_gt hpr, ↓reduceIte, hiE, hjE]
            rw [mkSymPair_comm]; exact mkSymPair_self_le ⟨(i, j), hij⟩
          · have hij_eq : i = j := hiE.symm.trans hjE
            subst hij_eq
            refine ⟨(p, p), Finset.mem_univ _, ?_⟩
            simp only [φ, le_rfl, ↓reduceIte, hiE]
            exact mkSymPair_self_le ⟨(i, i), hij⟩
          · refine ⟨(p, r), Finset.mem_univ _, ?_⟩
            simp only [φ, not_le_of_gt hpr, ↓reduceIte, hiE, hjE]
            exact mkSymPair_self_le ⟨(i, j), hij⟩)
  simpa using hbij.symm

theorem finrank_hermSwapTen4 (N_f : ℕ) :
    Module.finrank ℝ (HermSwapTen4CPEven N_f) = N_f ^ 2 * (N_f ^ 2 + 3) / 4 ∧
      Module.finrank ℝ (HermSwapTen4CPOdd N_f) = N_f ^ 2 * (N_f ^ 2 - 1) / 4 ∧
      Module.finrank ℝ (HermSwapTen4Space N_f) = N_f ^ 2 * (N_f ^ 2 + 1) / 2 := by
  let e := finProdFinEquiv (m := N_f) (n := N_f)
  have hrev : ∀ A B : Fin N_f × Fin N_f,
      symPairRev (mkSymPair (e A) (e B)) = mkSymPair (e A.swap) (e B.swap) := fun A B => by
    rw [symPairRev_mkSymPair]; simp only [pairRev, e, Equiv.symm_apply_apply]
  let eqEv : HermSwapTen4CPEven N_f ≃ₗ[ℝ] invEvenSubmodule (symPairRev (N_f := N_f)) :=
    { toFun := fun R => ⟨fun x => R.1 (e.symm x.1.1, e.symm x.1.2), fun x => by
        dsimp only [symPairRev, mkSymPair]; split_ifs
        · simpa only [pairRev, e, Equiv.symm_apply_apply] using R.2.1 (e.symm x.1.1) (e.symm x.1.2)
        · rw [R.2.2]
          simpa only [pairRev, e, Equiv.symm_apply_apply] using R.2.1 (e.symm x.1.1) (e.symm x.1.2)⟩
      invFun := fun f => ⟨fun p => f.1 (mkSymPair (e p.1) (e p.2)),
        ⟨fun A B => by have h := f.2 (mkSymPair (e A) (e B)); rwa [hrev A B] at h,
         fun A B => by dsimp only; rw [mkSymPair_comm]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun R => Subtype.ext <| funext fun ⟨A, B⟩ => by
        dsimp only [mkSymPair]; split_ifs
        · simp only [Equiv.symm_apply_apply]
        · simpa only [Equiv.symm_apply_apply] using R.2.2 A B
      right_inv := fun f => Subtype.ext <| funext fun x => by
        simp only [Equiv.apply_symm_apply, mkSymPair_self_le] }
  let eqOd : HermSwapTen4CPOdd N_f ≃ₗ[ℝ] invOddSubmodule (symPairRev (N_f := N_f)) :=
    { toFun := fun I => ⟨fun x => I.1 (e.symm x.1.1, e.symm x.1.2), fun x => by
        dsimp only [symPairRev, mkSymPair]; split_ifs
        · simpa only [pairRev, e, Equiv.symm_apply_apply] using I.2.1 (e.symm x.1.1) (e.symm x.1.2)
        · rw [I.2.2]
          simpa only [pairRev, e, Equiv.symm_apply_apply] using I.2.1 (e.symm x.1.1) (e.symm x.1.2)⟩
      invFun := fun f => ⟨fun p => f.1 (mkSymPair (e p.1) (e p.2)),
        ⟨fun A B => by have h := f.2 (mkSymPair (e A) (e B)); rwa [hrev A B] at h,
         fun A B => by dsimp only; rw [mkSymPair_comm]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun I => Subtype.ext <| funext fun ⟨A, B⟩ => by
        dsimp only [mkSymPair]; split_ifs
        · simp only [Equiv.symm_apply_apply]
        · simpa only [Equiv.symm_apply_apply] using I.2.2 A B
      right_inv := fun f => Subtype.ext <| funext fun x => by
        simp only [Equiv.apply_symm_apply, mkSymPair_self_le] }
  let eqSplit : HermSwapTen4Space N_f ≃ₗ[ℝ] HermSwapTen4CPEven N_f × HermSwapTen4CPOdd N_f :=
    { toFun := fun T =>
        (⟨fun p => (T.1 p).re, ⟨fun A B => by simpa using congrArg Complex.re (T.2.1 A B),
            fun A B => congrArg Complex.re (T.2.2 A B)⟩⟩,
         ⟨fun p => (T.1 p).im, ⟨fun A B => by simpa using congrArg Complex.im (T.2.1 A B),
            fun A B => congrArg Complex.im (T.2.2 A B)⟩⟩)
      invFun := fun P =>
        ⟨fun p => (P.1.1 p : ℂ) + (P.2.1 p : ℂ) * Complex.I,
         ⟨fun A B => by apply Complex.ext <;> simp [P.1.2.1 A B, P.2.2.1 A B],
          fun A B => by simp [P.1.2.2 A B, P.2.2.2 A B]⟩⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c T => Prod.ext
        (Subtype.ext (funext fun p => by simp [Complex.real_smul]))
        (Subtype.ext (funext fun p => by simp [Complex.real_smul]))
      left_inv := fun T => Subtype.ext (funext fun p => Complex.re_add_im (T.1 p))
      right_inv := fun P => Prod.ext (Subtype.ext (funext fun _ => by simp))
        (Subtype.ext (funext fun _ => by simp)) }
  have h := involution_herm_finrank (σ := symPairRev (N_f := N_f)) symPairRev_invol
  dsimp only at h
  rw [card_symPairRev_fixed] at h
  have hN : 2 * Fintype.card (SymPair (N_f * N_f)) = (N_f * N_f) * ((N_f * N_f) + 1) :=
    card_symPair_mul_two (N_f * N_f)
  have hEv2 : 2 * Module.finrank ℝ (invEvenSubmodule (symPairRev (N_f := N_f))) =
      Fintype.card (SymPair (N_f * N_f)) + N_f * N_f := h.2.2.2.1
  have hOd2 : 2 * Module.finrank ℝ (invOddSubmodule (symPairRev (N_f := N_f))) =
      Fintype.card (SymPair (N_f * N_f)) - N_f * N_f := h.2.2.2.2
  have hMC : N_f * N_f ≤ Fintype.card (SymPair (N_f * N_f)) := by nlinarith
  have hEv4 : 4 * Module.finrank ℝ (invEvenSubmodule (symPairRev (N_f := N_f))) =
      (N_f * N_f) * (N_f * N_f + 3) := by nlinarith
  have hOd4 : 4 * Module.finrank ℝ (invOddSubmodule (symPairRev (N_f := N_f))) =
      (N_f * N_f) * (N_f * N_f - 1) := by
    have h4 : 4 * Module.finrank ℝ (invOddSubmodule (symPairRev (N_f := N_f))) + 2 * (N_f * N_f) =
        (N_f * N_f) * (N_f * N_f + 1) := by omega
    have hsub : (N_f * N_f) * (N_f * N_f - 1) + 2 * (N_f * N_f) =
        (N_f * N_f) * (N_f * N_f + 1) := by
      cases N_f with
      | zero => simp
      | succ k => zify [show 1 ≤ (k + 1) * (k + 1) by nlinarith]; ring
    omega
  rw [eqSplit.finrank_eq, Module.finrank_prod, eqEv.finrank_eq, eqOd.finrank_eq, sq]
  exact ⟨by omega, by omega, by omega⟩

/-! ## 2. Hermitian Fierz-Symmetric 4-Fermion Space (`Q_ee`) -/

/-- Hermitian Fierz-symmetric 4-index tensor space (`Q_ee`):
`T_{rpts} = T_{prst}^*`, `T_{srpt} = T_{prst}`, and `T_{ptsr} = T_{prst}`. -/
def HermFierzTen4Space (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℂ) where
  carrier := {T | (∀ p r s t, T r p t s = star (T p r s t)) ∧
    (∀ p r s t, T s r p t = T p r s t) ∧ (∀ p r s t, T p t s r = T p r s t)}
  add_mem' h1 h2 := ⟨fun p r s t => by simp [h1.1 p r s t, h2.1 p r s t],
    fun p r s t => by simp [h1.2.1 p r s t, h2.2.1 p r s t],
    fun p r s t => by simp [h1.2.2 p r s t, h2.2.2 p r s t]⟩
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun p r s t => by simp [h.1 p r s t, Complex.real_smul],
    fun p r s t => by simp [h.2.1 p r s t], fun p r s t => by simp [h.2.2 p r s t]⟩

def HermFierzTen4CPEven (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℝ) where
  carrier := {R | (∀ p r s t, R r p t s = R p r s t) ∧
    (∀ p r s t, R s r p t = R p r s t) ∧ (∀ p r s t, R p t s r = R p r s t)}
  add_mem' h1 h2 := ⟨fun p r s t => by simp [h1.1 p r s t, h2.1 p r s t],
    fun p r s t => by simp [h1.2.1 p r s t, h2.2.1 p r s t],
    fun p r s t => by simp [h1.2.2 p r s t, h2.2.2 p r s t]⟩
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun p r s t => by simp [h.1 p r s t],
    fun p r s t => by simp [h.2.1 p r s t], fun p r s t => by simp [h.2.2 p r s t]⟩

def HermFierzTen4CPOdd (N_f : ℕ) :
    Submodule ℝ (Fin N_f → Fin N_f → Fin N_f → Fin N_f → ℝ) where
  carrier := {I | (∀ p r s t, I r p t s = -I p r s t) ∧
    (∀ p r s t, I s r p t = I p r s t) ∧ (∀ p r s t, I p t s r = I p r s t)}
  add_mem' h1 h2 := ⟨fun p r s t => by simp [h1.1 p r s t, h2.1 p r s t]; ring,
    fun p r s t => by simp [h1.2.1 p r s t, h2.2.1 p r s t],
    fun p r s t => by simp [h1.2.2 p r s t, h2.2.2 p r s t]⟩
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' c _ h := ⟨fun p r s t => by simp [h.1 p r s t],
    fun p r s t => by simp [h.2.1 p r s t], fun p r s t => by simp [h.2.2 p r s t]⟩

theorem finrank_hermFierzTen4 (N_f : ℕ) :
    let K := N_f * (N_f + 1) / 2
    Module.finrank ℝ (HermFierzTen4CPEven N_f) = K * (K + 1) / 2 ∧
      Module.finrank ℝ (HermFierzTen4CPOdd N_f) = K * (K - 1) / 2 ∧
      Module.finrank ℝ (HermFierzTen4Space N_f) = K ^ 2 := by
  intro K
  let eqEv : HermFierzTen4CPEven N_f ≃ₗ[ℝ]
      invEvenSubmodule (α := SymPair N_f × SymPair N_f) Prod.swap :=
    { toFun := fun R => ⟨fun xy => R.1 xy.1.1.1 xy.2.1.1 xy.1.1.2 xy.2.1.2,
        fun xy => R.2.1 xy.1.1.1 xy.2.1.1 xy.1.1.2 xy.2.1.2⟩
      invFun := fun f => ⟨fun p r s t => f.1 (mkSymPair p s, mkSymPair r t),
        ⟨fun p r s t => f.2 (mkSymPair p s, mkSymPair r t),
         fun p r s t => by dsimp only; rw [mkSymPair_comm s p],
         fun p r s t => by dsimp only; rw [mkSymPair_comm t r]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun R => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => by
          dsimp only [mkSymPair]; split_ifs
          · rfl
          · exact R.2.2.2 p r s t
          · exact R.2.2.1 p r s t
          · rw [R.2.2.1, R.2.2.2]
      right_inv := fun f => Subtype.ext <| funext fun ⟨x, y⟩ => by simp [mkSymPair_self_le] }
  let eqOd : HermFierzTen4CPOdd N_f ≃ₗ[ℝ]
      invOddSubmodule (α := SymPair N_f × SymPair N_f) Prod.swap :=
    { toFun := fun I => ⟨fun xy => I.1 xy.1.1.1 xy.2.1.1 xy.1.1.2 xy.2.1.2,
        fun xy => I.2.1 xy.1.1.1 xy.2.1.1 xy.1.1.2 xy.2.1.2⟩
      invFun := fun f => ⟨fun p r s t => f.1 (mkSymPair p s, mkSymPair r t),
        ⟨fun p r s t => f.2 (mkSymPair p s, mkSymPair r t),
         fun p r s t => by dsimp only; rw [mkSymPair_comm s p],
         fun p r s t => by dsimp only; rw [mkSymPair_comm t r]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun I => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => by
          dsimp only [mkSymPair]; split_ifs
          · rfl
          · exact I.2.2.2 p r s t
          · exact I.2.2.1 p r s t
          · rw [I.2.2.1, I.2.2.2]
      right_inv := fun f => Subtype.ext <| funext fun ⟨x, y⟩ => by simp [mkSymPair_self_le] }
  let eqSplit : HermFierzTen4Space N_f ≃ₗ[ℝ] HermFierzTen4CPEven N_f × HermFierzTen4CPOdd N_f :=
    { toFun := fun T =>
        (⟨fun p r s t => (T.1 p r s t).re,
          ⟨fun p r s t => by simpa using congrArg Complex.re (T.2.1 p r s t),
           fun p r s t => congrArg Complex.re (T.2.2.1 p r s t),
           fun p r s t => congrArg Complex.re (T.2.2.2 p r s t)⟩⟩,
         ⟨fun p r s t => (T.1 p r s t).im,
          ⟨fun p r s t => by simpa using congrArg Complex.im (T.2.1 p r s t),
           fun p r s t => congrArg Complex.im (T.2.2.1 p r s t),
           fun p r s t => congrArg Complex.im (T.2.2.2 p r s t)⟩⟩)
      invFun := fun P =>
        ⟨fun p r s t => (P.1.1 p r s t : ℂ) + (P.2.1 p r s t : ℂ) * Complex.I,
         ⟨fun p r s t => by apply Complex.ext <;> simp [P.1.2.1 p r s t, P.2.2.1 p r s t],
          fun p r s t => by simp [P.1.2.2.1 p r s t, P.2.2.2.1 p r s t],
          fun p r s t => by simp [P.1.2.2.2 p r s t, P.2.2.2.2 p r s t]⟩⟩
      map_add' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c T => Prod.ext
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
        (Subtype.ext <| funext fun p => funext fun r => funext fun s => funext fun t => by
          simp [Complex.real_smul])
      left_inv := fun T => Subtype.ext <| funext fun p => funext fun r => funext fun s =>
        funext fun t => Complex.re_add_im (T.1 p r s t)
      right_inv := fun P => Prod.ext
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp)
        (Subtype.ext <| funext fun _ => funext fun _ => funext fun _ => funext fun _ => by simp) }
  have h := involution_herm_finrank (α := SymPair N_f × SymPair N_f) (σ := Prod.swap)
    (fun p => Prod.swap_swap p)
  have hFix : (Finset.univ.filter fun p : SymPair N_f × SymPair N_f => p.swap = p).card = K :=
    (Finset.card_bij (s := Finset.univ) (fun (a : SymPair N_f) _ => (a, a))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (Prod.mk.inj (Finset.mem_filter.mp hp).2).1.symm⟩)).symm.trans
      (by simp [K, card_symPair])
  dsimp only at h
  rw [hFix, Fintype.card_prod, card_symPair] at h
  change Module.finrank ℝ _ = (K * K + K) / 2 ∧ Module.finrank ℝ _ = (K * K - K) / 2 ∧
    Module.finrank ℝ _ = K * K ∧ 2 * Module.finrank ℝ _ = K * K + K ∧
    2 * Module.finrank ℝ _ = K * K - K at h
  rw [eqSplit.finrank_eq, Module.finrank_prod, eqEv.finrank_eq, eqOd.finrank_eq]
  have h1 : K * K + K = K * (K + 1) := by ring
  have h2 : K * K - K = K * (K - 1) := by
    cases K with | zero => simp | succ m => simp [Nat.mul_succ]
  have hKle : K ≤ K * K := by cases K with | zero => simp | succ m => nlinarith
  exact ⟨by rw [h.1, h1], by rw [h.2.1, h2], by rw [sq]; have := h.2.2.2.1; have := h.2.2.2.2; omega⟩

end
end EverythingIsALie.Parameters
