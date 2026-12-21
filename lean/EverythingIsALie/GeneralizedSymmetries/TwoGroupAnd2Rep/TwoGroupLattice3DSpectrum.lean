/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoGroupLattice3DOperators
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoGroupLattice3DSectors
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.DijkgraafWitten4DCohomology

/-!
# 3+1D Discrete 2-Group Lattice Gauge Theory on `T³(Lx, Ly, Lz)`: Spectral Gap & Exact Postnikov GSD

Proves the unconditional spectral gap and exact volume-independent topological ground-state
degeneracy of the 3+1D discrete abelian 2-group `(G = ℤ₂³, A = ℤ₂, β_c)` commuting-projector
Hamiltonian `H_2G c` on `T³(Lx, Ly, Lz)` (`Lx, Ly, Lz ≥ 2`):

1. **Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`):** Proves
   `Re ⟨ψ, ψ⟩ ≤ Re ⟨ψ, H_2G c ψ⟩` for every `ψ ⊥ groundSpace2G c` and `1 ≤ E` for every excited
   eigenstate `H_2G c ψ = E • ψ` (`ψ ∉ groundSpace2G c`), uniformly for all `Lx, Ly, Lz ≥ 2`.
2. **Exact Ground-State Sector Space `Sector2G c`:** Defines the unobstructed holonomy-coset space
   `Sector2G c = Σ H : {H // c * detMat H = 0}, H²(T³; ℤ₂) / W(c, H)` and proves
   `Fintype.card (Sector2G 0) = 4096` and `Fintype.card (Sector2G 1) = 1576`.
3. **Exact Topological GSD & Postnikov Reduction (`1576 < 4096`):** Constructs the explicit
   `ℂ`-linear isomorphism `groundSpace2GEquiv : groundSpace2G c Lx Ly Lz ≃ₗ[ℂ] (Sector2G c → ℂ)`
   and proves `Module.finrank ℂ (groundSpace2G 0 Lx Ly Lz) = 4096` vs.
   `Module.finrank ℂ (groundSpace2G 1 Lx Ly Lz) = 1576` for ALL `Lx, Ly, Lz ≥ 2`.
4. **Master Theorem `higher_4d_dw_and_two_group_lattice_master`:** Combines 4D `H⁴(ℤ₂⁴, U(1))`
   Type-IV SPT cohomology with the 3+1D Postnikov-twisted 2-group lattice gauge theory on `T³`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.ToricCode3DZN
open EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten EverythingIsALie.GeneralizedSymmetries.DijkgraafWittenTypeIII

/-! ### 1. Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`) -/

section SpectralGapAndGSD
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma sub_proj_comm2G {A B : Op2G Lx Ly Lz} (h : A * B = B * A) :
    (1 - A) * (1 - B) = (1 - B) * (1 - A) := by
  calc (1 - A) * (1 - B) = 1 - A - B + A * B := by simp [sub_mul, mul_sub]; abel
    _ = 1 - B - A + B * A := by rw [h]; abel
    _ = (1 - B) * (1 - A) := by simp [sub_mul, mul_sub]; abel

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma one_sub_pairwise {ι : Type*} (Q : ι → Op2G Lx Ly Lz)
    (hcm : ∀ i j, Q i * Q j = Q j * Q i) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => (1 : Op2G Lx Ly Lz) - Q i) :=
  fun i _ j _ _ => sub_proj_comm2G (hcm i j)

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma termProj_pairwise (c : ZMod 2) (S : Finset (TermIdx Lx Ly Lz)) :
    (S : Set (TermIdx Lx Ly Lz)).Pairwise (Function.onFun Commute (termProj (Lx := Lx) (Ly := Ly) (Lz := Lz) c)) :=
  fun α _ β _ _ => termProj_comm c α β

private lemma comm_proj2G_one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (Q : ι → Op2G Lx Ly Lz)
    (hsq : ∀ i, Q i * Q i = Q i) (hcm : ∀ i j, Q i * Q j = Q j * Q i)
    (hh : ∀ i ψ φ, innerProd2G (Q i ψ) φ = innerProd2G ψ (Q i φ)) (S : Finset ι) (ψ : Hilb2G Lx Ly Lz) :
    (innerProd2G ψ ((1 - S.noncommProd (fun i => 1 - Q i) (one_sub_pairwise Q hcm S)) ψ)).re ≤
      (innerProd2G ψ ((∑ i ∈ S, Q i) ψ)).re := by
  have hsplit : ∀ (R T : Op2G Lx Ly Lz), R * R = R → (∀ u v, innerProd2G (R u) v = innerProd2G u (R v)) →
      R * T = T * R → ∀ φ, innerProd2G φ (T φ) =
        innerProd2G ((1 - R) φ) (T ((1 - R) φ)) + innerProd2G (R φ) (T (R φ)) := by
    intro R T hR2 hRh hRT φ
    have h1Rh : ∀ u v, innerProd2G ((1 - R) u) v = innerProd2G u ((1 - R) v) := fun u v => by
      simp [innerProd2G_sub_left, innerProd2G_sub_right, hRh]
    have hc1 : innerProd2G ((1 - R) φ) (T (R φ)) = 0 := by
      rw [h1Rh]; change innerProd2G φ (((1 - R) * T * R) φ) = 0
      rw [show (1 - R) * T = T * (1 - R) by rw [sub_mul, mul_sub, one_mul, mul_one, hRT],
        mul_assoc, show (1 - R) * R = 0 by rw [sub_mul, one_mul, hR2, sub_self], mul_zero]; simp [innerProd2G]
    have hc2 : innerProd2G (R φ) (T ((1 - R) φ)) = 0 := by
      rw [hRh]; change innerProd2G φ ((R * T * (1 - R)) φ) = 0
      rw [hRT, mul_assoc, show R * (1 - R) = 0 by rw [mul_sub, mul_one, hR2, sub_self], mul_zero]; simp [innerProd2G]
    conv_lhs => rw [show φ = (1 - R) φ + R φ by simp]
    rw [map_add, innerProd2G_add_left, innerProd2G_add_right, innerProd2G_add_right, hc1, hc2]; ring
  induction S using Finset.induction_on generalizing ψ with
  | empty => rw [Finset.noncommProd_empty, sub_self, Finset.sum_empty]
  | insert a S ha ih =>
    set P0S := S.noncommProd (fun i => 1 - Q i) (one_sub_pairwise Q hcm S)
    set DS := ∑ i ∈ S, Q i
    have hP0ins : (insert a S).noncommProd (fun i => 1 - Q i) (one_sub_pairwise Q hcm (insert a S)) =
        (1 - Q a) * P0S := Finset.noncommProd_insert_of_notMem S a _ _ ha
    have hQa_P0S : Q a * P0S = P0S * Q a := comm_noncommProd2G S _ _ (Q a) fun i _ => by simp [mul_sub, sub_mul, hcm a i]
    have hQa_DS : Q a * DS = DS * Q a := by simp only [DS, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hcm a i
    have h1a : (1 - Q a) * (1 - Q a) = 1 - Q a := by simp [sub_mul, mul_sub, hsq a]
    have h0a : (1 - Q a) * Q a = 0 := by simp [sub_mul, hsq a]
    have ha0 : Q a * (1 - Q a) = 0 := by simp [mul_sub, hsq a]
    have hcmL : Q a * (1 - (1 - Q a) * P0S) = (1 - (1 - Q a) * P0S) * Q a := by
      have hz1 : Q a * ((1 - Q a) * P0S) = 0 := by rw [← mul_assoc, ha0, zero_mul]
      have hz2 : ((1 - Q a) * P0S) * Q a = 0 := by rw [mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]
      calc Q a * (1 - (1 - Q a) * P0S) = Q a - Q a * ((1 - Q a) * P0S) := by rw [mul_sub, mul_one]
        _ = Q a := by rw [hz1, sub_zero]
        _ = (1 - (1 - Q a) * P0S) * Q a := by rw [sub_mul, one_mul, hz2, sub_zero]
    rw [hP0ins, Finset.sum_insert ha, hsplit (Q a) _ (hsq a) (hh a) hcmL ψ,
      hsplit (Q a) _ (hsq a) (hh a) (by rw [mul_add, add_mul, hQa_DS]) ψ, Complex.add_re, Complex.add_re]
    set ψ₀ := (1 - Q a) ψ; set ψ₁ := Q a ψ
    have hL0 : (1 - (1 - Q a) * P0S) ψ₀ = (1 - P0S) ψ₀ := by
      have hp : ((1 - Q a) * P0S) ψ₀ = P0S ψ₀ := by
        change ((1 - Q a) * P0S * (1 - Q a)) ψ = (P0S * (1 - Q a)) ψ
        rw [mul_assoc, show P0S * (1 - Q a) = (1 - Q a) * P0S by simp [mul_sub, sub_mul, hQa_P0S], ← mul_assoc, h1a]
      simp [hp]
    have hR0 : (Q a + DS) ψ₀ = DS ψ₀ := by change ((Q a + DS) * (1 - Q a)) ψ = (DS * (1 - Q a)) ψ; rw [add_mul, ha0, zero_add]
    have hL1 : (1 - (1 - Q a) * P0S) ψ₁ = ψ₁ := by
      have h0 : ((1 - Q a) * P0S) ψ₁ = 0 := by change ((1 - Q a) * P0S * Q a) ψ = 0; rw [mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]; rfl
      simp [h0]
    have hR1 : (Q a + DS) ψ₁ = ψ₁ + DS ψ₁ := by simp only [LinearMap.add_apply, ψ₁]; rw [← Module.End.mul_apply, hsq a]
    have hnn : 0 ≤ (innerProd2G ψ₁ (DS ψ₁)).re := by
      rw [LinearMap.sum_apply, innerProd2G_sum_right, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by
        rw [show innerProd2G ψ₁ (Q i ψ₁) = innerProd2G (Q i ψ₁) (Q i ψ₁) by
          rw [hh i]; exact congrArg (innerProd2G ψ₁) (by rw [← Module.End.mul_apply (Q i) (Q i), hsq i])]
        exact innerProd2G_self_re_nonneg _
    rw [hL0, hR0, hL1, hR1, innerProd2G_add_right, Complex.add_re]; linarith [ih ψ₀]

/-- **Unconditional Volume-Uniform Variational Spectral Gap (`Δ ≥ 1`):**
For every state `ψ ⊥ groundSpace2G c Lx Ly Lz`, `Re ⟨ψ, ψ⟩ ≤ Re ⟨ψ, H_2G c ψ⟩`. -/
theorem rayleigh_gap_2G_ge_one (c : ZMod 2) {ψ : Hilb2G Lx Ly Lz}
    (horth : ∀ φ ∈ groundSpace2G c Lx Ly Lz, innerProd2G φ ψ = 0) :
    (innerProd2G ψ ψ).re ≤ (innerProd2G ψ (H_2G c Lx Ly Lz ψ)).re := by
  classical
  let Q : TermIdx Lx Ly Lz → Op2G Lx Ly Lz := fun α => 1 - termProj c α
  have hQsq : ∀ α, Q α * Q α = Q α := fun α => by simp [Q, sub_mul, mul_sub, termProj_sq]
  have hQcm : ∀ α β, Q α * Q β = Q β * Q α := fun α β => sub_proj_comm2G (termProj_comm c α β)
  have hQh : ∀ α u v, innerProd2G (Q α u) v = innerProd2G u (Q α v) := fun α u v => by
    simp [Q, innerProd2G_sub_left, innerProd2G_sub_right, termProj_herm]
  let Pgs := (Finset.univ : Finset (TermIdx Lx Ly Lz)).noncommProd (fun α => 1 - Q α) (one_sub_pairwise Q hQcm Finset.univ)
  have hPgs_eq : Pgs = (Finset.univ : Finset (TermIdx Lx Ly Lz)).noncommProd (termProj c) (termProj_pairwise c Finset.univ) :=
    Finset.noncommProd_congr rfl (fun α _ => by simp [Q]) _
  have hmem : Pgs ψ ∈ groundSpace2G c Lx Ly Lz := fun α => by
    have hins : insert α ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α) = Finset.univ := Finset.insert_erase (Finset.mem_univ α)
    have hfac : Pgs = termProj c α * ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α).noncommProd (termProj c)
        (termProj_pairwise c _) := by
      rw [hPgs_eq]
      simpa only [hins] using Finset.noncommProd_insert_of_notMem ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α) α
        (termProj c) (by rw [hins]; exact termProj_pairwise c Finset.univ) (Finset.notMem_erase α _)
    change (termProj c α * Pgs) ψ = Pgs ψ; rw [hfac, ← mul_assoc, termProj_sq]
  have hPgs0 : Pgs ψ = 0 := by
    have h0 := horth (Pgs ψ) hmem
    have hsq : Pgs * Pgs = Pgs := by rw [hPgs_eq]; exact sq_noncommProd2G _ _ _ fun α _ => termProj_sq c α
    have hh : ∀ u v, innerProd2G (Pgs u) v = innerProd2G u (Pgs v) := by
      rw [hPgs_eq]; exact herm_noncommProd2G _ _ _ fun α _ => termProj_herm c α
    have hself : innerProd2G (Pgs ψ) (Pgs ψ) = 0 := by
      rw [hh, ← Module.End.mul_apply, hsq, ← innerProd2G_conj_symm, h0, star_zero]
    exact (innerProd2G_self_eq_zero_iff _).mp hself
  have hbd := comm_proj2G_one_sub_prod_le_sum Q hQsq hQcm hQh Finset.univ ψ
  have hH : (∑ α : TermIdx Lx Ly Lz, Q α) = H_2G c Lx Ly Lz := rfl
  dsimp only [Pgs] at hPgs0; rw [hH] at hbd
  simpa only [LinearMap.sub_apply, Module.End.one_apply, hPgs0, sub_zero] using hbd

/-- **Unconditional Eigenvalue Gap (`Δ ≥ 1`):** Every eigenstate `H_2G c ψ = E • ψ` outside
`groundSpace2G c` has energy `1 ≤ E`, uniformly for all `Lx, Ly, Lz ≥ 2` and `c : ZMod 2`. -/
theorem spectral_gap_2G_ge_one (c : ZMod 2) {ψ : Hilb2G Lx Ly Lz}
    (hnot : ψ ∉ groundSpace2G c Lx Ly Lz) {E : ℝ} (hE : H_2G c Lx Ly Lz ψ = (E : ℂ) • ψ) : 1 ≤ E := by
  classical
  let Pgs := (Finset.univ : Finset (TermIdx Lx Ly Lz)).noncommProd (termProj c) (termProj_pairwise c Finset.univ)
  have hPgs_fix : ∀ φ ∈ groundSpace2G c Lx Ly Lz, Pgs φ = φ := fun φ hφ => by
    have hind : ∀ S : Finset (TermIdx Lx Ly Lz), S.noncommProd (termProj c) (termProj_pairwise c S) φ = φ := fun S => by
      induction S using Finset.induction_on with
      | empty => rw [Finset.noncommProd_empty]; rfl
      | insert α S hα ih => rw [Finset.noncommProd_insert_of_notMem S α _ _ hα, Module.End.mul_apply, ih, hφ α]
    exact hind Finset.univ
  have hPgs_mem : Pgs ψ ∈ groundSpace2G c Lx Ly Lz := fun α => by
    have hins : insert α ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α) = Finset.univ := Finset.insert_erase (Finset.mem_univ α)
    have hfac : Pgs = termProj c α * ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α).noncommProd (termProj c)
        (termProj_pairwise c _) := by
      simpa only [hins] using Finset.noncommProd_insert_of_notMem ((Finset.univ : Finset (TermIdx Lx Ly Lz)).erase α) α
        (termProj c) (by rw [hins]; exact termProj_pairwise c Finset.univ) (Finset.notMem_erase α _)
    change (termProj c α * Pgs) ψ = Pgs ψ; rw [hfac, ← mul_assoc, termProj_sq]
  set ψ' := ψ - Pgs ψ
  have hne : ψ' ≠ 0 := fun h0 => hnot (by rw [sub_eq_zero.mp h0]; exact hPgs_mem)
  have horth : ∀ φ ∈ groundSpace2G c Lx Ly Lz, innerProd2G φ ψ' = 0 := fun φ hφ => by
    have hPgs_h : innerProd2G φ (Pgs ψ) = innerProd2G (Pgs φ) ψ :=
      (herm_noncommProd2G _ _ _ (fun α _ => termProj_herm c α) φ ψ).symm
    rw [innerProd2G_sub_right, hPgs_h, hPgs_fix φ hφ, sub_self]
  have hcomm : Pgs * H_2G c Lx Ly Lz = H_2G c Lx Ly Lz * Pgs := by
    unfold H_2G; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ =>
      (comm_noncommProd2G _ _ _ (1 - termProj c α) fun β _ => by simp [sub_mul, mul_sub, termProj_comm c α β]).symm
  have hE' : H_2G c Lx Ly Lz ψ' = (E : ℂ) • ψ' := by
    simp only [ψ', map_sub, smul_sub, hE]; rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, hE, map_smul]
  have hbd := rayleigh_gap_2G_ge_one c horth
  rw [hE', innerProd2G_smul_right, Complex.re_ofReal_mul] at hbd
  have hpos := innerProd2G_self_re_pos hne; nlinarith

end SpectralGapAndGSD

/-! ### 2. Exact Topological Ground-State Degeneracy (`4096` vs. `1576`) on Every `T³(Lx, Ly, Lz)` -/

section ExactGSD
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

private lemma z2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by revert x h; decide

/-- Characterization of `groundSpace2G c`: supported on `IsFlat2G c`, `d₁`-invariant, and `S_{v,i}^c`-invariant. -/
theorem mem_groundSpace2G_iff (c : ZMod 2) (ψ : Hilb2G Lx Ly Lz) :
    ψ ∈ groundSpace2G c Lx Ly Lz ↔
      (∀ cfg, ¬ IsFlat2G c cfg.1 cfg.2 → ψ cfg = 0) ∧
      (∀ g b α, ψ (g, b + d1 α) = ψ (g, b)) ∧
      (∀ v i cfg, ψ (vertShiftMap c v i cfg) = ψ cfg) := by
  constructor
  · intro hψ
    have hfl1 : ∀ g b, ¬ IsFlat1 g → ψ (g, b) = 0 := fun g b hnot => by
      have hex : ∃ p i, d1 (g i) p ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot fun i => funext fun p => hall p i
      rcases hex with ⟨p, i, hp⟩
      have hbp := congrFun (hψ (.inl p)) (g, b)
      simp only [termProj, plaqProj2G, diagProj, LinearMap.coe_mk, AddHom.coe_mk] at hbp
      rw [if_neg (fun h => hp (h i))] at hbp; exact hbp.symm
    have hsupp : ∀ cfg, ¬ IsFlat2G c cfg.1 cfg.2 → ψ cfg = 0 := fun ⟨g, b⟩ hnot => by
      by_cases hg : IsFlat1 g
      · have hex : ∃ q, d2 b q ≠ betaCube c g q := by
          by_contra hall; push Not at hall; exact hnot ⟨hg, funext hall⟩
        rcases hex with ⟨q, hq⟩
        have hbq := congrFun (hψ (.inr (.inl q))) (g, b)
        simp only [termProj, cubeProj2G, diagProj, LinearMap.coe_mk, AddHom.coe_mk, if_neg hq] at hbq
        exact hbq.symm
      · exact hfl1 g b hg
    have hedge : ∀ e cfg, ψ (edgeShiftMap e cfg) = ψ cfg := fun e cfg => by
      have h := congrFun (hψ (.inr (.inr (.inl e)))) cfg
      simp only [termProj, edgeProj2G, edgeShift2G, permOp, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h
      linear_combination 2 * h
    have hd1_inv : ∀ g b α, ψ (g, b + d1 α) = ψ (g, b) := fun g b α => by
      have hα : α = ∑ e ∈ (Finset.univ.filter fun e => α e = 1), Pi.single e (1 : ZMod 2) := by
        funext e; rw [Finset.sum_apply]
        by_cases h1 : α e = 1
        · rw [Finset.sum_eq_single e (fun e' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp [h1])]; simp [h1]
        · rw [z2_eq_zero_of_ne_one h1, Finset.sum_eq_zero]; intro e' he'
          have hne : e ≠ e' := fun h => h1 (h ▸ (Finset.mem_filter.mp he').2)
          exact Pi.single_eq_of_ne hne _
      have hind : ∀ S : Finset (E Lx Ly Lz), ∀ b', ψ (g, b' + d1 (∑ e ∈ S, Pi.single e (1 : ZMod 2))) = ψ (g, b') := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => intro b'; simp [d1_zero]
        | insert e S heS ih => intro b'; rw [Finset.sum_insert heS, d1_add, ← add_assoc, ih]; exact hedge e (g, b')
      rw [hα]; exact hind _ b
    have hvert : ∀ v i cfg, ψ (vertShiftMap c v i cfg) = ψ cfg := fun v i cfg => by
      have hloc : locPlaqProj v ψ = ψ := funext fun ⟨g, b⟩ => by
        simp only [locPlaqProj, diagProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h
        · rfl
        · exact (hfl1 g b fun hfl => h fun j p _ => congrFun (hfl j) p).symm
      have hstar : starEdgeProj v ψ = ψ := by
        have hind : ∀ S : Finset (E Lx Ly Lz), S.noncommProd edgeProj2G (edgeProj2G_pairwise S) ψ = ψ := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => simp [Finset.noncommProd_empty]
          | insert e S heS ih => rw [Finset.noncommProd_insert_of_notMem S e _ _ heS, Module.End.mul_apply, ih]; exact hψ (.inr (.inr (.inl e)))
        exact hind (starEdges v)
      have hv := hψ (.inr (.inr (.inr (v, i))))
      have hv_def : vertProj2G c v i = locPlaqProj v * starEdgeProj v * (((1 : ℂ) / 2) • (1 + vertShift2G c v i)) := rfl
      have hcomm : (locPlaqProj v * starEdgeProj v) * (((1 : ℂ) / 2) • (1 + vertShift2G c v i)) =
          (((1 : ℂ) / 2) • (1 + vertShift2G c v i)) * (locPlaqProj v * starEdgeProj v) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
        refine congrArg (((1 : ℂ) / 2) • ·) (congrArg (locPlaqProj v * starEdgeProj v + ·) ?_)
        rw [mul_assoc, ← vertShift2G_comm_starEdge, ← mul_assoc, ← vertShift2G_comm_locPlaq, mul_assoc]
      simp only [termProj] at hv
      rw [hv_def, hcomm, Module.End.mul_apply, Module.End.mul_apply, hstar, hloc] at hv
      have hpt := congrFun hv cfg
      simp only [vertShift2G, permOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hpt
      linear_combination 2 * hpt
    exact ⟨hsupp, hd1_inv, hvert⟩
  · rintro ⟨hsupp, hd1_inv, hvert⟩ α
    rcases α with p | q | e | ⟨v, i⟩
    · funext ⟨g, b⟩; simp only [termProj, plaqProj2G, diagProj, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rfl
      · exact (hsupp (g, b) fun hfl => h fun i => congrFun (hfl.1 i) p).symm
    · funext ⟨g, b⟩; simp only [termProj, cubeProj2G, diagProj, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rfl
      · exact (hsupp (g, b) fun hfl => h (congrFun hfl.2 q)).symm
    · funext ⟨g, b⟩
      simp only [termProj, edgeProj2G, edgeShift2G, permOp, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        edgeShiftMap, hd1_inv g b (Pi.single e 1)]; ring
    · have hS : (((1 : ℂ) / 2) • (1 + vertShift2G c v i)) ψ = ψ := funext fun cfg => by
        simp only [vertShift2G, permOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hvert v i cfg]; ring
      have hstar : starEdgeProj v ψ = ψ := by
        have hind : ∀ S : Finset (E Lx Ly Lz), S.noncommProd edgeProj2G (edgeProj2G_pairwise S) ψ = ψ := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => simp [Finset.noncommProd_empty]
          | insert e S heS ih =>
            rw [Finset.noncommProd_insert_of_notMem S e _ _ heS, Module.End.mul_apply, ih]
            funext ⟨g, b⟩; simp only [edgeProj2G, edgeShift2G, permOp, LinearMap.smul_apply, LinearMap.add_apply,
              Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              edgeShiftMap, hd1_inv g b (Pi.single e 1)]; ring
        exact hind (starEdges v)
      have hloc : locPlaqProj v ψ = ψ := funext fun ⟨g, b⟩ => by
        simp only [locPlaqProj, diagProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h
        · rfl
        · exact (hsupp (g, b) fun hfl => h fun j p _ => congrFun (hfl.1 j) p).symm
      have hv_def : termProj c (.inr (.inr (.inr (v, i)))) =
          locPlaqProj v * starEdgeProj v * (((1 : ℂ) / 2) • (1 + vertShift2G c v i)) := rfl
      rw [hv_def, Module.End.mul_apply, Module.End.mul_apply, hS, hstar, hloc]

private lemma vertShift_sum_inv {c : ZMod 2} {ψ : Hilb2G Lx Ly Lz}
    (hvert : ∀ v i cfg, ψ (vertShiftMap c v i cfg) = ψ cfg) (i : Fin 3) (lam : C0 Lx Ly Lz)
    (g : Cfg1 Lx Ly Lz) (b : C2 Lx Ly Lz) :
    ψ (shift1Comp g i lam, b + zetaComp c g i lam) = ψ (g, b) := by
  have hlam : lam = ∑ v ∈ (Finset.univ.filter fun v => lam v = 1), deltaV v := by
    funext w; rw [Finset.sum_apply]
    by_cases h1 : lam w = 1
    · rw [Finset.sum_eq_single w (fun v _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp [h1])]; simp [deltaV, h1]
    · rw [z2_eq_zero_of_ne_one h1, Finset.sum_eq_zero]; intro v hv
      have hne : w ≠ v := fun h => h1 (h ▸ (Finset.mem_filter.mp hv).2)
      exact Pi.single_eq_of_ne hne _
  have hind : ∀ S : Finset (V Lx Ly Lz),
      ψ (shift1Comp g i (∑ v ∈ S, deltaV v), b + zetaComp c g i (∑ v ∈ S, deltaV v)) = ψ (g, b) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty =>
      have h0 : shift1Comp g i 0 = g := by funext j e; simp [shift1Comp, d0_zero]
      have hz0 : zetaComp c g i 0 = 0 := by match i with | 0 | 1 | 2 => funext p; simp [zetaComp, cup02, cup10, cup11, cup20]
      simp [h0, hz0]
    | insert v S hvS ih =>
      rw [Finset.sum_insert hvS]
      have hstep := hvert v i (shift1Comp g i (∑ w ∈ S, deltaV w), b + zetaComp c g i (∑ w ∈ S, deltaV w))
      have h1 : shift1Comp (shift1Comp g i (∑ w ∈ S, deltaV w)) i (deltaV v) =
          shift1Comp g i (deltaV v + ∑ w ∈ S, deltaV w) := by
        funext j e; simp only [shift1Comp]; split_ifs
        · simp only [d0_add, Pi.add_apply]; abel
        · rfl
      have h2 : b + zetaComp c g i (∑ w ∈ S, deltaV w) +
          zetaComp c (shift1Comp g i (∑ w ∈ S, deltaV w)) i (deltaV v) =
          b + zetaComp c g i (deltaV v + ∑ w ∈ S, deltaV w) := by
        rw [zetaComp_shift1Comp_same, zetaComp_add_same]; abel
      dsimp only [vertShiftMap] at hstep; rw [h1, h2] at hstep; exact hstep.trans ih
  rw [hlam]; exact hind _

/-- Unnormalized canonical ground-state basis vector `gsVec2G c s` for each sector `s : Sector2G c`. -/
noncomputable def gsVec2G (c : ZMod 2) (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (s : Sector2G c) : Hilb2G Lx Ly Lz :=
  open Classical in fun ⟨g, b⟩ =>
    if h : IsFlat2G c g b then
      if (⟨⟨hol1Mat g, (exists_flat2G_iff hLx hLy hLz c h.1).mp ⟨b, h⟩⟩,
          Quotient.mk (cosetSetoid c (hol1Mat g)) (hol2 (b + zetaFix c g))⟩ : Sector2G c) = s
      then 1 else 0
    else 0

theorem gsVec2G_mem_groundSpace2G (c : ZMod 2) (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (s : Sector2G c) : gsVec2G (Lx := Lx) (Ly := Ly) (Lz := Lz) c hLx hLy hLz s ∈ groundSpace2G c Lx Ly Lz := by
  classical
  rw [mem_groundSpace2G_iff]; refine ⟨fun ⟨g, b⟩ h => by simp [gsVec2G, h], fun g b α => ?_, fun v i ⟨g, b⟩ => ?_⟩
  · have hfl : IsFlat2G c g (b + d1 α) ↔ IsFlat2G c g b := by simp [IsFlat2G, d2_add, d2_comp_d1]
    have hhol : hol2 (b + d1 α + zetaFix c g) = hol2 (b + zetaFix c g) := by
      rw [add_right_comm, hol2_add, hol2_d1, add_zero]
    simp only [gsVec2G, hfl, hhol]
  · dsimp only [vertShiftMap]
    have hfl : IsFlat2G c (shift1Comp g i (deltaV v)) (b + zetaComp c g i (deltaV v)) ↔ IsFlat2G c g b := by
      have hf1 : IsFlat1 (shift1Comp g i (deltaV v)) ↔ IsFlat1 g := by simp [IsFlat1, d1_shift1Comp]
      constructor <;> rintro ⟨hg1, hq⟩
      · have hg : IsFlat1 g := hf1.mp hg1
        have hd := d2_zetaComp_deltaV c v i g (fun j p _ => congrFun (hg j) p)
        refine ⟨hg, ?_⟩; funext q; have hq' := congrFun hq q; have hd' := congrFun hd q
        rw [d2_add] at hq'; simp only [Pi.add_apply] at hq' hd'
        exact z2_eq_of_add_eq_zero (by
          calc d2 b q + betaCube c g q = (d2 b q + d2 (zetaComp c g i (deltaV v)) q + betaCube c (shift1Comp g i (deltaV v)) q) +
                (d2 (zetaComp c g i (deltaV v)) q + (betaCube c (shift1Comp g i (deltaV v)) q + betaCube c g q)) := by ring_nf; simp [z2_two]
            _ = 0 := by rw [hq', hd', z2_add_self, z2_add_self, add_zero])
      · have hd := d2_zetaComp_deltaV c v i g (fun j p _ => congrFun (hg1 j) p)
        refine ⟨hf1.mpr hg1, ?_⟩; rw [d2_add, hq, hd]; funext q; simp only [Pi.add_apply]; ring_nf; simp [z2_two]
    simp only [gsVec2G, hfl]; by_cases h : IsFlat2G c g b
    · simp only [dif_pos h]
      have heq : (⟨⟨hol1Mat (shift1Comp g i (deltaV v)),
          (exists_flat2G_iff hLx hLy hLz c (hfl.mpr h).1).mp ⟨_, hfl.mpr h⟩⟩,
          Quotient.mk (cosetSetoid c (hol1Mat (shift1Comp g i (deltaV v))))
            (hol2 (b + zetaComp c g i (deltaV v) + zetaFix c (shift1Comp g i (deltaV v))))⟩ : Sector2G c) =
        ⟨⟨hol1Mat g, (exists_flat2G_iff hLx hLy hLz c h.1).mp ⟨b, h⟩⟩,
          Quotient.mk (cosetSetoid c (hol1Mat g)) (hol2 (b + zetaFix c g))⟩ := by
        have hH := hol1Mat_shift1Comp g i (deltaV v)
        refine Sigma.ext (Subtype.ext hH) ?_
        have hq : ∀ (H₁ H₂ : HolMat) (h12 : H₁ = H₂) (m₁ m₂ : Vec3), inShiftSubspace c H₂ (m₁ + m₂) →
            HEq (Quotient.mk (cosetSetoid c H₁) m₁) (Quotient.mk (cosetSetoid c H₂) m₂) := by
          rintro H _ rfl m₁ m₂ hm; exact heq_of_eq (Quotient.sound hm)
        apply hq _ _ hH
        have hdiff : hol2 (b + zetaComp c g i (deltaV v) + zetaFix c (shift1Comp g i (deltaV v))) +
            hol2 (b + zetaFix c g) = deltaV v (0, 0, 0) • shiftVec c (hol1Mat g) i := by
          rw [← hol2_add, show b + zetaComp c g i (deltaV v) + zetaFix c (shift1Comp g i (deltaV v)) +
            (b + zetaFix c g) = zetaComp c g i (deltaV v) + zetaFix c (shift1Comp g i (deltaV v)) + zetaFix c g by
            funext p; simp only [Pi.add_apply]; ring_nf; simp [z2_two]]
          exact hol2_zetaFix_shift hLx hLy hLz c v i h.1
        rw [hdiff]
        match i with
        | 0 => exact ⟨deltaV v (0, 0, 0), 0, 0, by simp⟩
        | 1 => exact ⟨0, deltaV v (0, 0, 0), 0, by simp⟩
        | 2 => exact ⟨0, 0, deltaV v (0, 0, 0), by simp⟩
      rw [heq]
    · simp only [dif_neg h]

/-- **Exact `ℂ`-Linear Isomorphism `groundSpace2G c Lx Ly Lz ≃ₗ[ℂ] (Sector2G c → ℂ)`:**
valid for ALL `Lx, Ly, Lz ≥ 2` and both untwisted (`c = 0`) and Postnikov-twisted (`c = 1`) theories. -/
noncomputable def groundSpace2GEquiv (c : ZMod 2) (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    groundSpace2G c Lx Ly Lz ≃ₗ[ℂ] (Sector2G c → ℂ) := by
  classical
  have hcanon_flat : ∀ (H : HolMat) (hH : c * detMat H = 0) (m : Vec3),
      IsFlat2G c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) (canonFlat2 m) := fun H hH m =>
    ⟨isFlat1_canonFlat1 H, by rw [d2_canonFlat2]; funext q; rw [betaCube_canonFlat1, hH, ite_self]; rfl⟩
  have hcanon_inv : ∀ (ψ : Hilb2G Lx Ly Lz), ψ ∈ groundSpace2G c Lx Ly Lz →
      ∀ (H : HolMat) (hH : c * detMat H = 0) (m₁ m₂ : Vec3), inShiftSubspace c H (m₁ + m₂) →
        ψ (canonFlat1 H, canonFlat2 m₁) = ψ (canonFlat1 H, canonFlat2 m₂) := by
    intro ψ hψ H hH m₁ m₂ hm
    rcases (mem_groundSpace2G_iff c ψ).mp hψ with ⟨_, hd1_inv, hvert⟩
    have hstep : ∀ (i : Fin 3) (m : Vec3),
        ψ (canonFlat1 H, canonFlat2 (m + shiftVec c H i)) = ψ (canonFlat1 H, canonFlat2 m) := fun i m => by
      have h1 := vertShift_sum_inv hvert i (fun _ => (1 : ZMod 2)) (canonFlat1 H) (canonFlat2 m)
      have hsh : shift1Comp (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) i (fun _ => 1) = canonFlat1 H := by
        funext j e; simp only [shift1Comp]; split_ifs
        · rw [d0_const, add_zero]
        · rfl
      have hzeta_d2 : d2 (zetaComp c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) i (fun _ => 1)) = 0 := by
        match i with
        | 0 => simp [zetaComp, cup02_one_left, d2_smul_z2, d2_cup11, isFlat1_canonFlat1 H 1, isFlat1_canonFlat1 H 2, cup21_zero_left, cup12_zero_right]
        | 1 => simp [zetaComp, cup10_one_right, d2_smul_z2, d2_cup11, isFlat1_canonFlat1 H 0, isFlat1_canonFlat1 H 2, cup21_zero_left, cup12_zero_right]
        | 2 => simp [zetaComp, cup20_one_right, d2_smul_z2, d2_cup11, isFlat1_canonFlat1 H 0, isFlat1_canonFlat1 H 1, cup21_zero_left, cup12_zero_right]
      have hzeta_hol : hol2 (zetaComp c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) i (fun _ => 1)) = shiftVec c H i := by
        match i with
        | 0 => simp [zetaComp, cup02_one_left, hol2_smul, canonFlat1, hol2_cup11_canonFlat, shiftVec]
        | 1 => simp [zetaComp, cup10_one_right, hol2_smul, canonFlat1, hol2_cup11_canonFlat, shiftVec]
        | 2 => simp [zetaComp, cup20_one_right, hol2_smul, canonFlat1, hol2_cup11_canonFlat, shiftVec]
      have htot_d2 : d2 (canonFlat2 m + zetaComp c (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H) i (fun _ => 1)) = 0 := by
        rw [d2_add, d2_canonFlat2, hzeta_d2, add_zero]
      have hfix := cocycle2_eq_canonFlat2_add_d1 hLx hLy hLz htot_d2
      rw [hol2_add, hol2_canonFlat2, hzeta_hol] at hfix
      rw [hsh, hfix, hd1_inv] at h1; exact h1
    rcases hm with ⟨a₀, a₁, a₂, hsum⟩
    have hm1 : m₁ = m₂ + (a₀ • shiftVec c H 0 + a₁ • shiftVec c H 1 + a₂ • shiftVec c H 2) := by
      rw [← hsum]; rcases m₁ with ⟨x1, x2, x3⟩; rcases m₂ with ⟨y1, y2, y3⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf <;> simp [z2_two]
    rw [hm1]
    have hmul : ∀ (i : Fin 3) (a : ZMod 2) (m : Vec3),
        ψ (canonFlat1 H, canonFlat2 (m + a • shiftVec c H i)) = ψ (canonFlat1 H, canonFlat2 m) := fun i a m => by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
      · simp
      · simpa using hstep i m
    rw [← add_assoc, ← add_assoc, hmul 2, hmul 1, hmul 0]
  have hgs_eq : ∀ (ψ : Hilb2G Lx Ly Lz), ψ ∈ groundSpace2G c Lx Ly Lz →
      ∀ (g : Cfg1 Lx Ly Lz) (b : C2 Lx Ly Lz), IsFlat2G c g b →
        ψ (g, b) = ψ (canonFlat1 (hol1Mat g), canonFlat2 (hol2 (b + zetaFix c g))) := by
    intro ψ hψ g b hfl
    rcases (mem_groundSpace2G_iff c ψ).mp hψ with ⟨_, hd1_inv, hvert⟩
    set gc : Cfg1 Lx Ly Lz := canonFlat1 (hol1Mat g)
    have h0 : shift1Comp g 0 (gaugePot (g 0)) = fun j => if j = 0 then gc 0 else g j := by
      funext j e; simp only [shift1Comp]; split_ifs with hj
      · subst hj; have hf := congrFun (flat_eq_canonFlat_add_d0 hLx hLy hLz (hfl.1 0)) e
        simp only [Pi.add_apply] at hf ⊢; rw [hf]; ring_nf; simp [z2_two, gc, canonFlat1, hol1Mat, hol1Vec]
      · rfl
    have h1 : shift1Comp (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1)) =
        fun j => if j = 0 then gc 0 else if j = 1 then gc 1 else g 2 := by
      funext j e; rw [h0]; simp only [shift1Comp]; match j with
      | 0 | 2 => simp
      | 1 =>
        simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
        have hf := congrFun (flat_eq_canonFlat_add_d0 hLx hLy hLz (hfl.1 1)) e
        simp only [Pi.add_apply] at hf ⊢; rw [hf]; ring_nf; simp [z2_two, gc, canonFlat1, hol1Mat, hol1Vec]
    have h2 : shift1Comp (shift1Comp (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1))) 2 (gaugePot (g 2)) = gc := by
      funext j e; rw [h1]; simp only [shift1Comp]; match j with
      | 0 | 1 => simp
      | 2 =>
        simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        have hf := congrFun (flat_eq_canonFlat_add_d0 hLx hLy hLz (hfl.1 2)) e
        simp only [Pi.add_apply] at hf ⊢; rw [hf]; ring_nf; simp [z2_two, gc, canonFlat1, hol1Mat, hol1Vec]
    have hred : ψ (g, b) = ψ (gc, b + zetaFix c g) := by
      have s0 := (vertShift_sum_inv hvert 0 (gaugePot (g 0)) g b).symm
      have s1 := (vertShift_sum_inv hvert 1 (gaugePot (g 1))
        (shift1Comp g 0 (gaugePot (g 0))) (b + zetaComp c g 0 (gaugePot (g 0)))).symm
      have s2 := (vertShift_sum_inv hvert 2 (gaugePot (g 2))
        (shift1Comp (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1)))
        (b + zetaComp c g 0 (gaugePot (g 0)) +
          zetaComp c (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1)))).symm
      have hzeq : b + zetaComp c g 0 (gaugePot (g 0)) +
          zetaComp c (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1)) +
          zetaComp c (shift1Comp (shift1Comp g 0 (gaugePot (g 0))) 1 (gaugePot (g 1))) 2 (gaugePot (g 2)) =
          b + zetaFix c g := by
        rw [h1, h0]; unfold zetaFix
        simp only [zetaComp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
        rw [add_assoc b, add_assoc b, ← smul_add, ← smul_add, add_assoc]
      rw [s0, s1, s2, h2, hzeq]
    have hdet : c * detMat (hol1Mat g) = 0 := (exists_flat2G_iff hLx hLy hLz c hfl.1).mp ⟨b, hfl⟩
    have hd2_0 : d2 (b + zetaFix c g) = 0 := by
      rw [d2_add, hfl.2, d2_zetaFix hLx hLy hLz c hfl.1]
      funext q; simp only [Pi.add_apply, betaCube_canonFlat1, hdet, ite_self, add_zero, z2_add_self]; rfl
    conv_lhs => rw [hred, cocycle2_eq_canonFlat2_add_d1 hLx hLy hLz hd2_0, hd1_inv]
  let toF : groundSpace2G c Lx Ly Lz →ₗ[ℂ] (Sector2G c → ℂ) :=
    { toFun := fun ψ ⟨⟨H, hH⟩, q⟩ => Quotient.lift (fun m => ψ.1 (canonFlat1 H, canonFlat2 m))
        (fun m₁ m₂ hm => hcanon_inv ψ.1 ψ.2 H hH m₁ m₂ hm) q
      map_add' := fun ψ φ => funext fun ⟨⟨H, hH⟩, q⟩ => Quotient.inductionOn q fun m => rfl
      map_smul' := fun r ψ => funext fun ⟨⟨H, hH⟩, q⟩ => Quotient.inductionOn q fun m => rfl }
  let invF : (Sector2G c → ℂ) →ₗ[ℂ] groundSpace2G c Lx Ly Lz :=
    { toFun := fun f => ⟨∑ s : Sector2G c, f s • gsVec2G c hLx hLy hLz s,
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (gsVec2G_mem_groundSpace2G c hLx hLy hLz s)⟩
      map_add' := fun f₁ f₂ => Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have hgs_canon : ∀ (H : HolMat) (hH : c * detMat H = 0) (m : Vec3) (s : Sector2G c),
      gsVec2G (Lx := Lx) (Ly := Ly) (Lz := Lz) c hLx hLy hLz s (canonFlat1 H, canonFlat2 m) =
        if (⟨⟨H, hH⟩, Quotient.mk (cosetSetoid c H) m⟩ : Sector2G c) = s then 1 else 0 := by
    intro H hH m s
    have hfl := hcanon_flat H hH m
    simp only [gsVec2G, dif_pos hfl]
    have hsec : (⟨⟨hol1Mat (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H),
        (exists_flat2G_iff hLx hLy hLz c hfl.1).mp ⟨canonFlat2 m, hfl⟩⟩,
        Quotient.mk (cosetSetoid c (hol1Mat (canonFlat1 (Lx := Lx) (Ly := Ly) (Lz := Lz) H)))
          (hol2 (canonFlat2 (Lx := Lx) (Ly := Ly) (Lz := Lz) m + zetaFix c (canonFlat1 H)))⟩ : Sector2G c) =
        ⟨⟨H, hH⟩, Quotient.mk (cosetSetoid c H) m⟩ := by
      refine Sigma.ext (Subtype.ext (hol1Mat_canonFlat1 H)) ?_
      have hq : ∀ (H₁ H₂ : HolMat) (h12 : H₁ = H₂) (m₁ m₂ : Vec3), m₁ = m₂ →
          HEq (Quotient.mk (cosetSetoid c H₁) m₁) (Quotient.mk (cosetSetoid c H₂) m₂) := by
        rintro _ _ rfl _ _ rfl; exact HEq.rfl
      exact hq _ _ (hol1Mat_canonFlat1 H) _ _ (by simp [zetaFix_canonFlat1, hol2_canonFlat2])
    rw [hsec]
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · refine LinearMap.ext fun f => funext fun ⟨⟨H, hH⟩, q⟩ => Quotient.inductionOn q fun m => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk, AddHom.coe_mk,
      Quotient.lift_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgs_canon H hH m]
    rw [Finset.sum_eq_single ⟨⟨H, hH⟩, Quotient.mk (cosetSetoid c H) m⟩
      (fun s _ hs => by rw [if_neg hs.symm, mul_zero]) (by simp)]
    simp
  · refine LinearMap.ext fun ψ => Subtype.ext <| funext fun ⟨g, b⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hfl : IsFlat2G c g b
    · let s0 : Sector2G c := ⟨⟨hol1Mat g, (exists_flat2G_iff hLx hLy hLz c hfl.1).mp ⟨b, hfl⟩⟩,
          Quotient.mk (cosetSetoid c (hol1Mat g)) (hol2 (b + zetaFix c g))⟩
      rw [Finset.sum_eq_single s0
        (fun s _ hs => by
          have hne : (⟨⟨hol1Mat g, (exists_flat2G_iff hLx hLy hLz c hfl.1).mp ⟨b, hfl⟩⟩,
              Quotient.mk (cosetSetoid c (hol1Mat g)) (hol2 (b + zetaFix c g))⟩ : Sector2G c) ≠ s := hs.symm
          simp only [gsVec2G, dif_pos hfl, if_neg hne, mul_zero]) (by simp)]
      simp only [gsVec2G, dif_pos hfl, ↓reduceIte, mul_one, s0, toF, LinearMap.coe_mk, AddHom.coe_mk, Quotient.lift_mk]
      exact (hgs_eq ψ.1 ψ.2 g b hfl).symm
    · rw [((mem_groundSpace2G_iff c ψ.1).mp ψ.2).1 (g, b) hfl, Finset.sum_eq_zero]
      intro s _; simp [gsVec2G, hfl]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
/-- **Exact Untwisted 2-Group GSD (`β = 0`):** `dim ker H_2G(0) = 4096 = 8³ · 2³` for ALL `Lx, Ly, Lz ≥ 2`. -/
theorem finrank_groundSpace2G_untwisted (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace2G 0 Lx Ly Lz) = 4096 := by
  have : NeZero Lx := ⟨by omega⟩; have : NeZero Ly := ⟨by omega⟩; have : NeZero Lz := ⟨by omega⟩
  rw [(groundSpace2GEquiv (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 hLx hLy hLz).finrank_eq,
    Module.finrank_pi, card_sector2G_zero]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
/-- **Exact Postnikov-Twisted 2-Group GSD (`β = β_III`):**
`dim ker H_2G(1) = 1576 = 1·8 + 49·8 + 294·4 + 168·0` for ALL `Lx, Ly, Lz ≥ 2`. -/
theorem finrank_groundSpace2G_twisted (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace2G 1 Lx Ly Lz) = 1576 := by
  have : NeZero Lx := ⟨by omega⟩; have : NeZero Ly := ⟨by omega⟩; have : NeZero Lz := ⟨by omega⟩
  rw [(groundSpace2GEquiv (Lx := Lx) (Ly := Ly) (Lz := Lz) 1 hLx hLy hLz).finrank_eq,
    Module.finrank_pi, card_sector2G_one]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
/-- **Volume-Independent Postnikov GSD Reduction (`1576 < 4096`):** strictly separates the
Postnikov-twisted 3+1D 2-group lattice gauge theory from the untwisted one on every `T³(Lx, Ly, Lz)`. -/
theorem twoGroup3D_postnikov_gsd_separation (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace2G 1 Lx Ly Lz) < Module.finrank ℂ (groundSpace2G 0 Lx Ly Lz) := by
  rw [finrank_groundSpace2G_twisted hLx hLy hLz, finrank_groundSpace2G_untwisted hLx hLy hLz]; omega

end ExactGSD

/-! ### 3. Grand Master Theorem: 4D Dijkgraaf–Witten `H⁴(ℤ₂⁴, U(1))` SPT & 3+1D 2-Group Lattice Gauge Theory -/

theorem higher_4d_dw_and_two_group_lattice_master :
    (Is4Cocycle omegaIV ∧ ¬ Is4Coboundary omegaIV ∧ Nontrivial (H4U1 G4) ∧
      (∀ a b c : G3, slant4 omegaIV (e4 0) (embedG3 a) (embedG3 b) (embedG3 c) = omegaTypeIII a b c) ∧
      ¬ Is3Coboundary (slant4 omegaIV (e4 0)) ∧ comm4 omegaIV (e4 0) (e4 1) (e4 2) (e4 3) = -1 ∧
      Subsingleton (H4U1 (ZMod 2))) ∧
    (¬ IsTwistedCoboundary (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) (postnikovBeta 1).toFun) ∧
    (∀ (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz], 2 ≤ Lx → 2 ≤ Ly → 2 ≤ Lz →
      (∀ (c : ZMod 2) (α β : TermIdx Lx Ly Lz), termProj c α * termProj c β = termProj c β * termProj c α) ∧
      (∀ (c : ZMod 2) {ψ : Hilb2G Lx Ly Lz}, ψ ∉ groundSpace2G c Lx Ly Lz →
        ∀ {E : ℝ}, H_2G c Lx Ly Lz ψ = (E : ℂ) • ψ → 1 ≤ E) ∧
      Module.finrank ℂ (groundSpace2G 0 Lx Ly Lz) = 4096 ∧
      Module.finrank ℂ (groundSpace2G 1 Lx Ly Lz) = 1576 ∧
      Module.finrank ℂ (groundSpace2G 1 Lx Ly Lz) < Module.finrank ℂ (groundSpace2G 0 Lx Ly Lz)) :=
  ⟨dijkgraaf_witten_4d_master, postnikovBeta_one_nontrivial, fun _Lx _Ly _Lz _ _ _ hLx hLy hLz =>
    ⟨fun c => termProj_comm c, fun c _ hnot _ hE => spectral_gap_2G_ge_one c hnot hE,
     finrank_groundSpace2G_untwisted hLx hLy hLz, finrank_groundSpace2G_twisted hLx hLy hLz,
     twoGroup3D_postnikov_gsd_separation hLx hLy hLz⟩⟩

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
