/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.ComplexRootSystem

/-!
# Weyl Group Identification `W(E₆)` and Universal `ComplexWeylCharacterTheorem` Bridge

Builds on `E6ComplexRootSystem` to establish:
1. Simple-reflection generation `e6Refl_closure_eq_top : Subgroup.closure (Set.range e6Refl) = ⊤`
   for all `51,840` elements of `W(E₆)`.
2. Exact Weyl group isomorphism
   `e6WeylGroupEquiv : E6Weyl ≃* (IsKilling.rootSystem e6CartanC).weylGroup` matching the action
   on weights (`e6WeylGroupEquiv_smul`) and signs (`e6WeylGroupEquiv_sign`).
3. Universal `ComplexWeylCharacterTheorem` bridge `e6_irred_formalChar_and_dim`: for EVERY
   finite-dimensional irreducible `E6C`-module `M` of dominant highest weight
   `e6LatWt (e6DomWeight lam)`,
   - `evalE6Torus θ (formalChar e6CartanC M) * e6WeylDenom θ = weylAlt e6CompactWeylData (e6Rho + e6DomWeight lam) θ`,
   - `Module.finrank ℂ M = e6WeylDim lam`.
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

/-! ### 1. Simple-Reflection Generation of `W(E₆)` (`51,840` Elements) -/

private lemma even_false5' : Even (Finset.univ.filter fun _ : Fin 5 => false = true).card := by decide
private def espSwap' (a b : Fin 5) : EvenSignedPerm 5 := ⟨(Equiv.swap a b, fun _ => false), even_false5'⟩
private def espFlip0' (k : Fin 4) : EvenSignedPerm 5 :=
  ⟨(1, fun m => decide (m = 0 ∨ m = k.succ)), by fin_cases k <;> decide⟩
private def e6TenStab' (j : Fin 5) (b : Bool) : EvenSignedPerm 5 :=
  ⟨(Equiv.swap (0 : Fin 5) j, if b then fun _ => false else fun k => decide (k = j ∨ k = if j = 0 then 1 else 0)),
   by fin_cases j <;> cases b <;> decide⟩
private lemma e6TenStab'_act (j : Fin 5) (b : Bool) : e6UStabAct (e6TenStab' j b) ![-2, 0, 0, 0, 0, -2] = e6TenU j b := by
  ext i; fin_cases j <;> cases b <;> fin_cases i <;> decide

private lemma e6Stab_id' : e6Stab ⟨(1, fun _ => false), even_false5'⟩ = 1 :=
  E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
    change e6ToU (e6StabMat _ *ᵥ Pi.single j 1) = e6ToU ((1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ Pi.single j 1)
    rw [e6ToU_stabMat, Matrix.one_mulVec]
    ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, show (1 : Equiv.Perm (Fin 5)).symm k = k from rfl]) i

private lemma e6Stab_comp' (a b c : EvenSignedPerm 5)
    (hσ : a.1.1 = b.1.1 * c.1.1) (hε : ∀ k, a.1.2 k = xor (b.1.2 k) (c.1.2 (b.1.1.symm k))) :
    e6Stab a = e6Stab b * e6Stab c :=
  E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
    change e6ToU (e6StabMat a *ᵥ Pi.single j 1) = e6ToU ((e6StabMat b * e6StabMat c) *ᵥ Pi.single j 1)
    rw [← Matrix.mulVec_mulVec, e6ToU_stabMat, e6ToU_stabMat, e6ToU_stabMat]
    ext i; refine Fin.lastCases rfl (fun k => ?_) i
    simp only [e6UStabAct, Fin.lastCases_castSucc, hσ, hε, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    cases b.1.2 k <;> cases c.1.2 (b.1.1.symm k) <;> simp

/-- **The 6 simple reflections `e6Refl 0 .. e6Refl 5` generate all 51,840 elements of `W(E₆)`.** -/
theorem e6Refl_closure_eq_top : Subgroup.closure (Set.range e6Refl) = ⊤ := by
  set S : Subgroup E6Weyl := Subgroup.closure (Set.range e6Refl)
  have hr (i : Fin 6) : e6Refl i ∈ S := Subgroup.subset_closure ⟨i, rfl⟩
  have hsw01 : e6Stab (espSwap' 0 1) ∈ S := by rw [show e6Stab (espSwap' 0 1) = e6Refl 2 by decide]; exact hr 2
  have hsw12 : e6Stab (espSwap' 1 2) ∈ S := by rw [show e6Stab (espSwap' 1 2) = e6Refl 3 by decide]; exact hr 3
  have hsw23 : e6Stab (espSwap' 2 3) ∈ S := by rw [show e6Stab (espSwap' 2 3) = e6Refl 4 by decide]; exact hr 4
  have hsw34 : e6Stab (espSwap' 3 4) ∈ S := by rw [show e6Stab (espSwap' 3 4) = e6Refl 5 by decide]; exact hr 5
  have hsw02 : e6Stab (espSwap' 0 2) ∈ S := by rw [show e6Stab (espSwap' 0 2) = e6Stab (espSwap' 1 2) * e6Stab (espSwap' 0 1) * e6Stab (espSwap' 1 2) by decide]; exact mul_mem (mul_mem hsw12 hsw01) hsw12
  have hsw03 : e6Stab (espSwap' 0 3) ∈ S := by rw [show e6Stab (espSwap' 0 3) = e6Stab (espSwap' 2 3) * e6Stab (espSwap' 0 2) * e6Stab (espSwap' 2 3) by decide]; exact mul_mem (mul_mem hsw23 hsw02) hsw23
  have hsw04 : e6Stab (espSwap' 0 4) ∈ S := by rw [show e6Stab (espSwap' 0 4) = e6Stab (espSwap' 3 4) * e6Stab (espSwap' 0 3) * e6Stab (espSwap' 3 4) by decide]; exact mul_mem (mul_mem hsw34 hsw03) hsw34
  have hsw13 : e6Stab (espSwap' 1 3) ∈ S := by rw [show e6Stab (espSwap' 1 3) = e6Stab (espSwap' 2 3) * e6Stab (espSwap' 1 2) * e6Stab (espSwap' 2 3) by decide]; exact mul_mem (mul_mem hsw23 hsw12) hsw23
  have hsw14 : e6Stab (espSwap' 1 4) ∈ S := by rw [show e6Stab (espSwap' 1 4) = e6Stab (espSwap' 3 4) * e6Stab (espSwap' 1 3) * e6Stab (espSwap' 3 4) by decide]; exact mul_mem (mul_mem hsw34 hsw13) hsw34
  have hsw24 : e6Stab (espSwap' 2 4) ∈ S := by rw [show e6Stab (espSwap' 2 4) = e6Stab (espSwap' 3 4) * e6Stab (espSwap' 2 3) * e6Stab (espSwap' 3 4) by decide]; exact mul_mem (mul_mem hsw34 hsw23) hsw34
  have hrefl (a : Fin 5) : e6Stab (espSwap' a a) ∈ S := by
    rw [show espSwap' a a = ⟨(1, fun _ => false), even_false5'⟩ from Subtype.ext (Prod.ext (Equiv.swap_self a) rfl), e6Stab_id']; exact one_mem _
  have hsym {a b : Fin 5} (h : e6Stab (espSwap' a b) ∈ S) : e6Stab (espSwap' b a) ∈ S := by
    rwa [show espSwap' b a = espSwap' a b from Subtype.ext (Prod.ext (Equiv.swap_comm b a) rfl)]
  have hswap (a b : Fin 5) : e6Stab (espSwap' a b) ∈ S := by
    fin_cases a <;> fin_cases b <;>
      [ exact hrefl 0; exact hsw01; exact hsw02; exact hsw03; exact hsw04; exact hsym hsw01; exact hrefl 1; exact hsw12; exact hsw13; exact hsw14;
        exact hsym hsw02; exact hsym hsw12; exact hrefl 2; exact hsw23; exact hsw24; exact hsym hsw03; exact hsym hsw13; exact hsym hsw23; exact hrefl 3; exact hsw34;
        exact hsym hsw04; exact hsym hsw14; exact hsym hsw24; exact hsym hsw34; exact hrefl 4 ]
  have hperm (σ : Equiv.Perm (Fin 5)) : e6Stab ⟨(σ, fun _ => false), even_false5'⟩ ∈ S := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [e6Stab_id']; exact one_mem _
    | swap_mul f x y _ ih =>
      rw [e6Stab_comp' ⟨(Equiv.swap x y * f, fun _ => false), even_false5'⟩ (espSwap' x y) ⟨(f, fun _ => false), even_false5'⟩ rfl (fun _ => rfl)]
      exact mul_mem (hswap x y) ih
  have hf01 : e6Stab (espFlip0' 0) ∈ S := by rw [show e6Stab (espFlip0' 0) = e6Refl 1 * e6Refl 2 by decide]; exact mul_mem (hr 1) (hr 2)
  have hf0 (k : Fin 4) : e6Stab (espFlip0' k) ∈ S := by
    rw [show e6Stab (espFlip0' k) = e6Stab (espSwap' 1 k.succ) * e6Stab (espFlip0' 0) * e6Stab (espSwap' 1 k.succ) by fin_cases k <;> decide]
    exact mul_mem (mul_mem (hswap 1 k.succ) hf01) (hswap 1 k.succ)
  have hstab (s : EvenSignedPerm 5) : e6Stab s ∈ S := by
    rcases s with ⟨⟨σ, ε⟩, hε⟩
    rw [e6Stab_comp' ⟨(σ, ε), hε⟩ ⟨(1, ε), hε⟩ ⟨(σ, fun _ => false), even_false5'⟩ (by simp) (fun _ => by simp)]
    refine mul_mem ?_ (hperm σ)
    let gF (k : Fin 4) : E6Weyl := if ε k.succ then e6Stab (espFlip0' k) else 1
    have hgF (k : Fin 4) : gF k ∈ S := by dsimp only [gF]; split_ifs; exact hf0 k; exact one_mem _
    have hpar : ε 0 = xor (xor (ε 1) (ε 2)) (xor (ε 3) (ε 4)) := by
      rw [Finset.card_filter, Fin.sum_univ_five] at hε
      cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;>
        simp [h0, h1, h2, h3, h4] at hε ⊢ <;> exact absurd hε (by decide)
    have hact (k : Fin 4) (c : Fin 6 → ℤ) : e6ToU ((gF k) • c) =
        Fin.lastCases (e6ToU c 5) (fun m => (if ε k.succ && (m == 0 || m == k.succ) then -1 else 1) * e6ToU c m.castSucc) := by
      dsimp only [gF]; split_ifs with hk
      · change e6ToU (e6StabMat (espFlip0' k) *ᵥ c) = _; rw [e6ToU_stabMat]
        ext i; refine Fin.lastCases rfl (fun m => by simp [e6UStabAct, espFlip0', hk, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]) i
      · rw [one_smul]; ext i; refine Fin.lastCases rfl (fun m => by simp [hk]) i
    have hprod : e6Stab ⟨(1, ε), hε⟩ = gF 0 * gF 1 * gF 2 * gF 3 := by
      apply E6Weyl.ext; apply Matrix.ext_of_mulVec_single; intro j; apply e6ToU_injective
      change e6ToU (e6StabMat ⟨(1, ε), hε⟩ *ᵥ Pi.single j 1) = e6ToU ((gF 0 * gF 1 * gF 2 * gF 3) • Pi.single j 1)
      rw [e6ToU_stabMat, mul_smul, mul_smul, mul_smul, hact 0, hact 1, hact 2, hact 3]
      ext i; refine Fin.lastCases rfl (fun m => ?_) i
      simp only [e6UStabAct, Fin.lastCases_castSucc, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]
      fin_cases m <;> (cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;> simp [hpar, h1, h2, h3, h4])
    rw [hprod]; exact mul_mem (mul_mem (mul_mem (hgF 0) (hgF 1)) (hgF 2)) (hgF 3)
  rw [eq_top_iff]; intro M _
  have hmem := e6Weyl_mem_weights27 M (List.mem_toFinset.mpr (by decide) : e6Omega0 ∈ e6Weights27)
  have hcases : ∀ x ∈ e6Weights27List, e6ToU x = ![0, 0, 0, 0, 0, 4] ∨
      (e6ToU x 5 = 1 ∧ ∀ k : Fin 5, e6ToU x k.castSucc = -1 ∨ e6ToU x k.castSucc = 1) ∨ (∃ j b, e6ToU x = e6TenU j b) := by decide
  rcases hcases _ (List.mem_toFinset.mp hmem) with h4 | ⟨h1, hpm⟩ | ⟨j, b, hj⟩
  · obtain ⟨w, rfl⟩ := e6Weyl_eq_stab_of_fix_omega0 (e6ToU_injective (h4.trans (by decide))); exact hstab w
  · let f : Fin 4 → Bool := fun j => decide (e6ToU (M • e6Omega0) j.succ.castSucc = -1)
    let oddBit : Bool := decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card)
    let s : EvenSignedPerm 5 := ⟨(1, Fin.cons oddBit f), by
      have hc : (Finset.univ.filter fun i : Fin 5 => (Fin.cons oddBit f : Fin 5 → Bool) i = true).card =
          (if oddBit = true then 1 else 0) + (Finset.univ.filter fun j : Fin 4 => f j = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl
      rw [hc]; by_cases ho : Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card
      · rw [show oddBit = true from decide_eq_true ho, if_pos rfl]; exact Odd.add_odd odd_one ho
      · rw [show oddBit = false from decide_eq_false ho]; simpa using Nat.not_odd_iff_even.mp ho⟩
    let C : E6Weyl := e6Stab s * e6Refl 0
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hs0 : e6ToU ((e6Refl 0) • e6Omega0) = ![-1, 1, 1, 1, 1, 1] := by decide
      have hCu : e6ToU (C • e6Omega0) = e6UStabAct s ![-1, 1, 1, 1, 1, 1] := by
        simp only [C, mul_smul]; change e6ToU (e6StabMat s *ᵥ _) = _; rw [e6ToU_stabMat, hs0]
      have hrest (j : Fin 4) : e6ToU (C • e6Omega0) j.succ.castSucc = e6ToU (M • e6Omega0) j.succ.castSucc := by
        rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_succ]
        rw [show (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm j.succ).castSucc = 1 by fin_cases j <;> rfl, mul_one]
        rcases hpm j.succ with hp | hp
        · rw [if_pos (by simp only [f, decide_eq_true_eq]; exact hp), hp]
        · rw [if_neg (by simp only [f, decide_eq_true_eq]; omega), hp]
      have h5 : e6ToU (C • e6Omega0) 5 = 1 := by rw [hCu]; rfl
      have h0 : e6ToU (C • e6Omega0) 0 = e6ToU (M • e6Omega0) 0 := by
        obtain ⟨q1, hq1⟩ := (isE6U_e6ToU (C • e6Omega0)).2; obtain ⟨q2, hq2⟩ := (isE6U_e6ToU (M • e6Omega0)).2
        have h0c : e6ToU (C • e6Omega0) 0 = -1 ∨ e6ToU (C • e6Omega0) 0 = 1 := by
          change e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = -1 ∨ e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = 1
          rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_zero]
          rw [show (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm 0).castSucc = -1 from rfl]
          by_cases ho : oddBit = true <;> simp [ho]
        have hpm0 : e6ToU (M • e6Omega0) 0 = -1 ∨ e6ToU (M • e6Omega0) 0 = 1 := hpm 0
        have e1 : e6ToU (C • e6Omega0) 1 = e6ToU (M • e6Omega0) 1 := hrest 0
        have e2 : e6ToU (C • e6Omega0) 2 = e6ToU (M • e6Omega0) 2 := hrest 1
        have e3 : e6ToU (C • e6Omega0) 3 = e6ToU (M • e6Omega0) 3 := hrest 2
        have e4 : e6ToU (C • e6Omega0) 4 = e6ToU (M • e6Omega0) 4 := hrest 3
        rw [e1, e2, e3, e4, h5] at hq1; rw [h1] at hq2
        rcases h0c with ha | ha <;> rcases hpm0 with hb | hb <;> omega
      ext i; fin_cases i; exact h0; exact hrest 0; exact hrest 1; exact hrest 2; exact hrest 3; exact h5.trans h1.symm
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab s) (hr 0)) (hstab w)
  · let sFlip4 : EvenSignedPerm 5 := ⟨(1, ![false, true, true, true, true]), by decide⟩
    let g10 : E6Weyl := e6Refl 0 * e6Stab sFlip4 * e6Refl 0
    let C : E6Weyl := e6Stab (e6TenStab' j b) * g10
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hg : e6ToU (g10 • e6Omega0) = ![-2, 0, 0, 0, 0, -2] := by decide
      rw [hj, show C • e6Omega0 = e6Stab (e6TenStab' j b) • (g10 • e6Omega0) from mul_smul _ _ _]
      change e6ToU (e6StabMat (e6TenStab' j b) *ᵥ _) = _; rw [e6ToU_stabMat, hg, e6TenStab'_act]
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab (e6TenStab' j b)) (mul_mem (mul_mem (hr 0) (hstab sFlip4)) (hr 0))) (hstab w)

/-! ### 2. Exact Weyl Group Isomorphism `E6Weyl ≃* (IsKilling.rootSystem e6CartanC).weylGroup` -/

private abbrev e6WG := (IsKilling.rootSystem e6CartanC).weylGroup

private lemma e6WG_ext {g₁ g₂ : e6WG} (h : ∀ x : Fin 6 → ℤ, g₁ • e6LatWt x = g₂ • e6LatWt x) : g₁ = g₂ :=
  Subtype.ext <| RootPairing.Equiv.weightHom_injective (IsKilling.rootSystem e6CartanC) <| LinearEquiv.ext fun μ => by
    rw [e6Dual_eq_sum_latWt μ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul]; exact congrArg (_ • ·) (h _)

private lemma e6WG_ofIdx_smul (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) (x : Fin 6 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e6CartanC) (e6MkRoot c hc)) • e6LatWt x =
      e6LatWt x - e6LatWt x (IsKilling.coroot (e6MkRoot c hc).1) • e6LatWt c := LinearMap.ext fun _ => rfl

private lemma e6SimpleRefl_wg_smul (i : Fin 6) (x : Fin 6 → ℤ) :
    (weylGroup.ofIdx (IsKilling.rootSystem e6CartanC) (e6SimpleRoot' i)) • e6LatWt x = e6LatWt (e6Refl i • x) := by
  rw [e6SimpleRoot', e6WG_ofIdx_smul, ← e6SimpleRoot', e6SimpleRoot_coroot_pairing, e6Refl_mulVec]
  simp only [sub_eq_add_neg, e6LatWt_add, e6LatWt_neg, e6LatWt_zsmul]

private def e6RootReflMat (c : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - ((e6Gram *ᵥ c) j / 3) * c i

private lemma e6RootReflMat_mulVec (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) (x : Fin 6 → ℤ) :
    e6RootReflMat c *ᵥ x = x - ((x ⬝ᵥ (e6Gram *ᵥ c)) / 3) • c := funext fun i => by
  have hlin : (x ⬝ᵥ (e6Gram *ᵥ c)) / 3 = ∑ j : Fin 6, x j * ((e6Gram *ᵥ c) j / 3) := by
    have h3 : (3 : ℤ) * ∑ j : Fin 6, x j * ((e6Gram *ᵥ c) j / 3) = x ⬝ᵥ (e6Gram *ᵥ c) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        rw [mul_left_comm, Int.mul_ediv_cancel' (e6Roots_dvd3 c hc j)]
    rw [← h3, Int.mul_ediv_cancel_left _ (by norm_num)]
  change ∑ j : Fin 6, ((if i = j then 1 else 0) - ((e6Gram *ᵥ c) j / 3) * c i) * x j = _
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlin, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma e6RootReflMat_props (c : Fin 6 → ℤ) (hc : c ∈ e6RootSet) :
    (e6RootReflMat c)ᵀ * e6Gram * e6RootReflMat c = e6Gram ∧
    ∀ j : Fin 6, e6CenterCharge (fun i => e6RootReflMat c i j) = e6CenterCharge (Pi.single j 1) := by
  obtain ⟨hnorm, hcent⟩ := e6_root_and_weight_cards.2.2.2.2.2.2.2.1 c hc
  have hsym : e6Gramᵀ = e6Gram := by decide
  have hdot_sym (x y : Fin 6 → ℤ) : x ⬝ᵥ (e6Gram *ᵥ y) = y ⬝ᵥ (e6Gram *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  have hq3 (x : Fin 6 → ℤ) : 3 * ((x ⬝ᵥ (e6Gram *ᵥ c)) / 3) = x ⬝ᵥ (e6Gram *ᵥ c) :=
    Int.mul_ediv_cancel' (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e6Roots_dvd3 c hc j) _)
  refine ⟨Matrix.ext fun i j => ?_, fun j => ?_⟩
  · have hpair (x y : Fin 6 → ℤ) : (e6RootReflMat c *ᵥ x) ⬝ᵥ (e6Gram *ᵥ (e6RootReflMat c *ᵥ y)) = x ⬝ᵥ (e6Gram *ᵥ y) := by
      rw [e6RootReflMat_mulVec c hc x, e6RootReflMat_mulVec c hc y, Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hnorm]
      have hcy : c ⬝ᵥ (e6Gram *ᵥ y) = y ⬝ᵥ (e6Gram *ᵥ c) := hdot_sym c y
      have hqx := hq3 x; have hqy := hq3 y
      rw [hcy]; linear_combination ((y ⬝ᵥ (e6Gram *ᵥ c)) / 3) * hqx + ((x ⬝ᵥ (e6Gram *ᵥ c)) / 3) * hqy
    have hij := hpair (Pi.single i 1) (Pi.single j 1)
    have htr : (e6RootReflMat c *ᵥ Pi.single i 1) ⬝ᵥ (e6Gram *ᵥ (e6RootReflMat c *ᵥ Pi.single j 1)) =
        Pi.single i 1 ⬝ᵥ (((e6RootReflMat c)ᵀ * e6Gram * e6RootReflMat c) *ᵥ Pi.single j 1) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [htr] at hij; simpa [Matrix.mulVec_single, dotProduct_single] using hij
  · rw [show (fun i => e6RootReflMat c i j) = e6RootReflMat c *ᵥ Pi.single j 1 from funext fun i => by simp [Matrix.mulVec_single],
      e6RootReflMat_mulVec c hc, map_sub, map_zsmul, hcent, zsmul_zero, sub_zero]

private lemma e6Refl_exists_weyl (α : e6CartanC.root) :
    ∃ w : E6Weyl, ∀ x : Fin 6 → ℤ, (weylGroup.ofIdx (IsKilling.rootSystem e6CartanC) α) • e6LatWt x = e6LatWt (w • x) := by
  obtain ⟨c, hc, rfl⟩ := e6Root_eq_mkRoot α
  obtain ⟨hMorth, hMcent⟩ := e6RootReflMat_props c hc
  let w : E6Weyl := ⟨e6RootReflMat c, hMorth, hMcent⟩
  refine ⟨w, fun x => ?_⟩
  rw [e6WG_ofIdx_smul, e6_pairing_coroot]
  have hdiv : (3 : ℤ) ∣ x ⬝ᵥ (e6Gram *ᵥ c) := Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e6Roots_dvd3 c hc j) _
  have hq : (((x ⬝ᵥ (e6Gram *ᵥ c)) / 3 : ℤ) : ℂ) = ((x ⬝ᵥ (e6Gram *ᵥ c) : ℤ) : ℂ) / 3 := by
    rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv
  change _ = e6LatWt (e6RootReflMat c *ᵥ x)
  rw [e6RootReflMat_mulVec c hc x]; simp only [sub_eq_add_neg, e6LatWt_add, e6LatWt_neg, e6LatWt_zsmul, hq]

private lemma e6_weylGroup_equiv_aux {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (lat : (Fin 6 → ℤ) → M) (hlat_inj : Function.Injective lat)
    (hext : ∀ (g₁ g₂ : P.weylGroup), (∀ x : Fin 6 → ℤ, g₁ • lat x = g₂ • lat x) → g₁ = g₂)
    (hgen : ∀ i : Fin 6, ∃ g : P.weylGroup, ∀ x : Fin 6 → ℤ, g • lat x = lat (e6Refl i • x))
    (hrefl : ∀ α : ι, ∃ w : E6Weyl, ∀ x : Fin 6 → ℤ, (weylGroup.ofIdx P α) • lat x = lat (w • x)) :
    ∃ e : E6Weyl ≃* P.weylGroup, ∀ (w : E6Weyl) (c : Fin 6 → ℤ), (e w) • lat c = lat (w • c) := by
  have hw_ex (w : E6Weyl) : ∃ g : P.weylGroup, ∀ x : Fin 6 → ℤ, g • lat x = lat (w • x) := by
    let S : Subgroup E6Weyl :=
      { carrier := {u | ∃ g : P.weylGroup, ∀ x : Fin 6 → ℤ, g • lat x = lat (u • x)}
        one_mem' := ⟨1, fun x => by rw [one_smul, one_smul]⟩
        mul_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun x => by rw [mul_smul, mul_smul, h₂, h₁]⟩
        inv_mem' := fun {u} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by have h := hg (u⁻¹ • x); rw [smul_inv_smul] at h; rw [← h, inv_smul_smul]⟩ }
    have hle : (⊤ : Subgroup E6Weyl) ≤ S := by
      rw [← e6Refl_closure_eq_top, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hgen i
    exact hle (Subgroup.mem_top w)
  have hg_ex (g : P.weylGroup) : ∃ w : E6Weyl, ∀ x : Fin 6 → ℤ, g • lat x = lat (w • x) := by
    rcases g with ⟨g, hg⟩
    induction hg using RootPairing.weylGroup.induction with
    | mem α => exact hrefl α
    | one => exact ⟨1, fun x => by change (1 : P.weylGroup) • lat x = lat ((1 : E6Weyl) • x); rw [one_smul, one_smul]⟩
    | mul g₁ g₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, fun x => by change (⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ : P.weylGroup) • lat x = _; rw [mul_smul, mul_smul, hw₂, hw₁]⟩
  have hweyl_ext {w₁ w₂ : E6Weyl} (h : ∀ x : Fin 6 → ℤ, lat (w₁ • x) = lat (w₂ • x)) : w₁ = w₂ :=
    E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => hlat_inj (h (Pi.single j 1))
  let f : E6Weyl →* P.weylGroup :=
    { toFun := fun w => (hw_ex w).choose
      map_one' := hext _ _ fun x => by rw [(hw_ex 1).choose_spec, one_smul, one_smul]
      map_mul' := fun u v => hext _ _ fun x => by
        rw [(hw_ex (u * v)).choose_spec, mul_smul, mul_smul, (hw_ex v).choose_spec, (hw_ex u).choose_spec] }
  have hf (w : E6Weyl) (x : Fin 6 → ℤ) : f w • lat x = lat (w • x) := (hw_ex w).choose_spec x
  exact ⟨MulEquiv.ofBijective f
    ⟨fun u v h => hweyl_ext fun x => by rw [← hf u, ← hf v, h],
     fun g => by obtain ⟨w, hw⟩ := hg_ex g; exact ⟨w, hext _ _ fun x => (hf w x).trans (hw x).symm⟩⟩, hf⟩

private lemma e6WeylGroupEquiv_exists :
    ∃ e : E6Weyl ≃* e6WG, ∀ (w : E6Weyl) (c : Fin 6 → ℤ), (e w) • e6LatWt c = e6LatWt (w • c) :=
  e6_weylGroup_equiv_aux (IsKilling.rootSystem e6CartanC) e6LatWt e6LatWt_injective
    (fun _ _ h => e6WG_ext h) (fun i => ⟨weylGroup.ofIdx _ (e6SimpleRoot' i), e6SimpleRefl_wg_smul i⟩) e6Refl_exists_weyl

/-- **Exact Weyl Group Isomorphism:** `E6Weyl ≃* (IsKilling.rootSystem e6CartanC).weylGroup`. -/
def e6WeylGroupEquiv : E6Weyl ≃* e6WG := e6WeylGroupEquiv_exists.choose
lemma e6WeylGroupEquiv_smul (w : E6Weyl) (c : Fin 6 → ℤ) : (e6WeylGroupEquiv w) • e6LatWt c = e6LatWt (w • c) :=
  e6WeylGroupEquiv_exists.choose_spec w c

lemma e6WeylGroupEquiv_sign (w : E6Weyl) : weylSign (IsKilling.rootSystem e6CartanC) (e6WeylGroupEquiv w) = (e6WeylSign w : ℤ) := by
  have hw : w ∈ Subgroup.closure (Set.range e6Refl) := by rw [e6Refl_closure_eq_top]; trivial
  have hsign1 : weylSign (IsKilling.rootSystem e6CartanC) 1 = 1 := by
    unfold weylSign; rw [show LinearMap.det (RootPairing.Equiv.weightHom (IsKilling.rootSystem e6CartanC) (1 : e6WG).1).toLinearMap = 1 from LinearMap.det_id]; norm_num
  have hgen (i : Fin 6) : e6WeylGroupEquiv (e6Refl i) = weylGroup.ofIdx (IsKilling.rootSystem e6CartanC) (e6SimpleRoot' i) :=
    e6WG_ext fun x => (e6WeylGroupEquiv_smul (e6Refl i) x).trans (e6SimpleRefl_wg_smul i x).symm
  refine Subgroup.closure_induction (p := fun u _ => weylSign (IsKilling.rootSystem e6CartanC) (e6WeylGroupEquiv u) = (e6WeylSign u : ℤ))
    (by rintro _ ⟨i, rfl⟩; rw [hgen i, weylSign_ofIdx, e6Refl_sign]; simp)
    (by rw [map_one, hsign1, map_one]; simp)
    (fun a b _ _ ha hb => by rw [map_mul, weylSign_mul, ha, hb, map_mul, Units.val_mul])
    (fun a _ ha => by
      have h1 : weylSign (IsKilling.rootSystem e6CartanC) (e6WeylGroupEquiv a) * weylSign (IsKilling.rootSystem e6CartanC) (e6WeylGroupEquiv a⁻¹) = 1 := by
        rw [← weylSign_mul, ← map_mul, mul_inv_cancel, map_one, hsign1]
      have h2 : (e6WeylSign a : ℤ) * (e6WeylSign a⁻¹ : ℤ) = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      rw [ha] at h1; rcases Int.units_eq_one_or (e6WeylSign a) with hs | hs <;> simp [hs] at h1 h2 ⊢ <;> omega) hw

/-! ### 3. Torus Evaluation and Universal `ComplexWeylCharacterTheorem` Bridge -/

def e6DomWeight (lam : Fin 6 → ℕ) : Fin 6 → ℤ := fun i => (lam i : ℤ)
def e6TorusLie (θ : Fin 6 → ℝ) : e6CartanC := Complex.I • e6CartanH' (fun k => (e6AngleToCartan θ k : ℂ))
def evalE6Torus (θ : Fin 6 → ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ e6CartanC) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ e6CartanC)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (e6TorusLie θ)), map_one' := by simp, map_mul' := fun _ _ => by simp [Complex.exp_add] }

lemma evalE6Torus_single (θ : Fin 6 → ℝ) (μ : Module.Dual ℂ e6CartanC) (c : ℤ) :
    evalE6Torus θ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (e6TorusLie θ)) := by simp [evalE6Torus]

lemma evalE6Torus_latWt (θ : Fin 6 → ℝ) (c : Fin 6 → ℤ) :
    Complex.exp (e6LatWt c (e6TorusLie θ)) = torusChar 6 c θ := by
  have htc : torusChar 6 c θ = Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * θ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
  have hdot : dotProduct (e6LatVec c) (fun k => (e6AngleToCartan θ k : ℂ)) = ((dotProduct (e6LatVecR c) (e6AngleToCartan θ) : ℝ) : ℂ) := by
    simp only [dotProduct, e6LatVec, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [htc]; congr 1
  rw [e6TorusLie, map_smul, e6LatWt, e6WtFun_cartanH', smul_eq_mul, hdot, dotProduct_e6LatVecR_eq_angle, e6CartanToAngle_e6AngleToCartan]
  ring

/-- **Universal `E₆` Complex Weyl Character & Dimension Bridge:** for EVERY finite-dimensional
irreducible `E6C`-module `M` of dominant highest weight `e6LatWt (e6DomWeight lam)`,
`evalE6Torus θ (formalChar e6CartanC M) * e6WeylDenom θ = weylAlt e6CompactWeylData (e6Rho + e6DomWeight lam) θ`
and `Module.finrank ℂ M = e6WeylDim lam`. -/
theorem e6_irred_formalChar_and_dim {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule E6C M] [LieModule ℂ E6C M] [LieModule.IsIrreducible ℂ E6C M]
    {lam : Fin 6 → ℕ} {v : M} (hv : IsHighestWeightVector e6PosBase v (e6LatWt (e6DomWeight lam))) :
    (∀ θ : Fin 6 → ℝ, evalE6Torus θ (formalChar e6CartanC M) * e6WeylDenom θ =
        weylAlt e6CompactWeylData (e6Rho + e6DomWeight lam) θ) ∧
    Module.finrank ℂ M = e6WeylDim lam := by
  have : Finite e6WG := finite_weylGroup_charZero (H := e6CartanC)
  let _ : Fintype e6WG := Fintype.ofFinite _
  obtain ⟨hW, -, hdim⟩ := complex_weyl_character_and_dimension_formula e6PosBase hv
  have hevalAlt (s : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
      evalE6Torus θ (WeylDimension.weylAlt (IsKilling.rootSystem e6CartanC) (e6LatWt s)) = weylAlt e6CompactWeylData s θ := by
    unfold WeylDimension.weylAlt; rw [map_sum]; symm; unfold weylAlt
    refine Fintype.sum_equiv e6WeylGroupEquiv.toEquiv _ _ fun w => ?_
    change ((e6WeylSign w : ℤ) : ℂ) * torusChar 6 (w • s) θ =
      evalE6Torus θ (weylSign (IsKilling.rootSystem e6CartanC) (e6WeylGroupEquiv w) • AddMonoidAlgebra.single ((e6WeylGroupEquiv w) • e6LatWt s) 1)
    rw [e6WeylGroupEquiv_sign, e6WeylGroupEquiv_smul, map_zsmul, evalE6Torus_single, zsmul_eq_mul, Int.cast_one, one_mul, evalE6Torus_latWt]
  refine ⟨fun θ => ?_, ?_⟩
  · have hev := congrArg (evalE6Torus θ) hW
    rw [map_mul, weylRho_e6_eq, ← e6LatWt_add, add_comm (e6DomWeight lam) e6Rho, hevalAlt, hevalAlt, mul_comm] at hev
    exact hev
  · have hprod : weylDim e6PosBase (e6LatWt (e6DomWeight lam)) =
        (((e6PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod : ℤ) : ℂ) /
        (((e6PosRootsList.map fun α => (e6Rho ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod : ℤ) : ℂ) := by
      have hnd : e6PosRootsList.Nodup := e6RootsList_nodup.filter _
      have hbij : ∏ α ∈ posRoots e6PosBase,
          ((e6LatWt (e6DomWeight lam) + weylRho e6PosBase) ((IsKilling.rootSystem e6CartanC).coroot α)) /
          ((weylRho e6PosBase) ((IsKilling.rootSystem e6CartanC).coroot α)) =
          ∏ c ∈ e6PosRoots, ((((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ c)) / 3 : ℤ) : ℂ) /
            (((e6Rho ⬝ᵥ (e6Gram *ᵥ c)) / 3 : ℤ) : ℂ) := by
        symm
        refine Finset.prod_bij (fun c hc => e6MkRoot c (e6PosRoots_subset c hc))
          (fun c hc => (e6PosRoots_iff_mem_posRoots c (e6PosRoots_subset c hc)).mpr hc)
          (fun c₁ _ c₂ _ h => e6LatWt_injective (LinearMap.ext fun H => congrFun (congrArg (fun r : e6CartanC.root => (r.1 : e6CartanC → ℂ)) h) H))
          (fun α hα => by obtain ⟨c, hc, rfl⟩ := e6Root_eq_mkRoot α; exact ⟨c, (e6PosRoots_iff_mem_posRoots c hc).mp hα, rfl⟩)
          fun c hc => ?_
        have hsum_eq : e6DomWeight lam + e6Rho = fun i => (lam i : ℤ) + 1 := funext fun i => by fin_cases i <;> simp [e6DomWeight, e6Rho]
        have hdiv1 : (3 : ℤ) ∣ (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ c) :=
          Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e6Roots_dvd3 c (e6PosRoots_subset c hc) j) _
        have hdiv2 : (3 : ℤ) ∣ e6Rho ⬝ᵥ (e6Gram *ᵥ c) :=
          Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (e6Roots_dvd3 c (e6PosRoots_subset c hc) j) _
        have hq1 : ((((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ c)) / 3 : ℤ) : ℂ) = (((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ c) : ℤ) : ℂ) / 3 := by
          rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv1
        have hq2 : (((e6Rho ⬝ᵥ (e6Gram *ᵥ c)) / 3 : ℤ) : ℂ) = ((e6Rho ⬝ᵥ (e6Gram *ᵥ c) : ℤ) : ℂ) / 3 := by
          rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]; exact_mod_cast Int.ediv_mul_cancel hdiv2
        rw [weylRho_e6_eq, ← e6LatWt_add, hsum_eq]
        change _ = (e6LatWt _ (IsKilling.coroot (e6MkRoot c _).1)) / (e6LatWt e6Rho (IsKilling.coroot (e6MkRoot c _).1))
        rw [e6_pairing_coroot, e6_pairing_coroot, hq1, hq2]
      unfold weylDim
      change ∏ α ∈ posRoots e6PosBase,
        ((e6LatWt (e6DomWeight lam) + weylRho e6PosBase) ((IsKilling.rootSystem e6CartanC).coroot α)) /
        ((weylRho e6PosBase) ((IsKilling.rootSystem e6CartanC).coroot α)) = _
      rw [hbij, Finset.prod_div_distrib, ← Int.cast_prod, ← Int.cast_prod]
      rw [e6PosRoots, List.prod_toFinset _ hnd, List.prod_toFinset _ hnd]
    rw [hprod] at hdim
    set num : ℤ := (e6PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod
    set den : ℤ := (e6PosRootsList.map fun α => (e6Rho ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod
    have hden_ne : den ≠ 0 := List.prod_ne_zero (by
      intro h0; obtain ⟨α, hα, hα0⟩ := List.mem_map.mp h0
      exact (show ∀ d ∈ e6PosRootsList, (e6Rho ⬝ᵥ (e6Gram *ᵥ d)) / 3 ≠ 0 by decide) α hα hα0)
    have hmulC : ((Module.finrank ℂ M : ℤ) : ℂ) * (den : ℂ) = (num : ℂ) := by
      have hneC : (den : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
      simpa using (eq_div_iff hneC).mp hdim
    have hmulZ : (Module.finrank ℂ M : ℤ) * den = num := Int.cast_injective (α := ℂ) (by simpa using hmulC)
    change Module.finrank ℂ M = (num / den).toNat
    rw [← hmulZ, Int.mul_ediv_cancel _ hden_ne, Int.toNat_natCast]

end
end EverythingIsALie.CompactLie.E6Haar
