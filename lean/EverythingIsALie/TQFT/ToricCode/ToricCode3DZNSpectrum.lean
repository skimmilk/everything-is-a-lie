/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DZNCohomology

/-!
# 3+1D `ℤ_N` Toric Code Spectrum: Unconditional Variational Spectral Gap (`Δ = 2`) & Tight Witnesses

Proves on every periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`N ≥ 2`, `Lx, Ly, Lz ≥ 2`):

1. **Commuting Orthogonal-Projection Spectral Inequality:** Finite-set induction proving
   `2 * Re ⟨ψ, (1 - P₀ - P₁) ψ⟩ ≤ Re ⟨ψ, (∑ Qᵢ - P₁) ψ⟩` for commuting Hermitian projections.
2. **Gauss/Bianchi Elimination & Unconditional Spectral Gap (`Δ = 2`):** Global Gauss's law
   `∏_v starShift v k = 1` forces `P₁^{star} = 0` and the 3-cube Bianchi identity `d2 (d1 A) = 0`
   forces every non-flat configuration to violate at least 2 plaquettes, yielding the unconditional
   variational bound `2 Re ⟨ψ, ψ⟩ ≤ Re ⟨ψ, (H_3D_ZN - E₀ • 1) ψ⟩` for all `ψ ⊥ groundSpace3DZN`
   and `E₀ + 2 ≤ E` for every excited eigenstate.
3. **Tight Excitations:** Single-edge `clockOp` gives an electric-dipole eigenstate at `E₀ + 2`
   (tight gap `Δ = 2`), and single-edge `ketShift` gives a 4-plaquette magnetic loop at `E₀ + 4`.
-/

namespace EverythingIsALie.TQFT.ToricCode3DZN

section SpectralGap
variable {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-! ### 1. Commuting Hermitian Projection Algebra -/

private lemma innerProd_comm_proj_split {R T : Op3D N Lx Ly Lz}
    (hR2 : R * R = R) (hRherm : ∀ ψ φ, innerProd (R ψ) φ = innerProd ψ (R φ))
    (hRT : R * T = T * R) (ψ : Hilb3D N Lx Ly Lz) :
    innerProd ψ (T ψ) =
      innerProd ((1 - R) ψ) (T ((1 - R) ψ)) + innerProd (R ψ) (T (R ψ)) := by
  have h1R_R : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR2, sub_self]
  have hR_1R : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR2, sub_self]
  have h1Rherm : ∀ φ₁ φ₂, innerProd ((1 - R) φ₁) φ₂ = innerProd φ₁ ((1 - R) φ₂) := fun φ₁ φ₂ => by
    simp [innerProd_sub_left, innerProd_sub_right, hRherm]
  have hcomm1 : (1 - R) * T = T * (1 - R) := by rw [sub_mul, mul_sub, one_mul, mul_one, hRT]
  have hcross1 : innerProd ((1 - R) ψ) (T (R ψ)) = 0 := by
    rw [h1Rherm]; change innerProd ψ (((1 - R) * T * R) ψ) = 0
    rw [hcomm1, mul_assoc, h1R_R, mul_zero]; simp [innerProd]
  have hcross2 : innerProd (R ψ) (T ((1 - R) ψ)) = 0 := by
    rw [hRherm]; change innerProd ψ ((R * T * (1 - R)) ψ) = 0
    rw [hRT, mul_assoc, hR_1R, mul_zero]; simp [innerProd]
  have hsum : (1 - R) ψ + R ψ = ψ := by simp
  conv_lhs => rw [← hsum]
  rw [map_add, innerProd_add_left, innerProd_add_right, innerProd_add_right, hcross1, hcross2]; ring

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma sub_proj_comm {A B : Op3D N Lx Ly Lz} (h : A * B = B * A) :
    (1 - A) * (1 - B) = (1 - B) * (1 - A) := by
  calc (1 - A) * (1 - B) = 1 - A - B + A * B := by simp [sub_mul, mul_sub]; abel
    _ = 1 - B - A + B * A := by rw [h]; abel
    _ = (1 - B) * (1 - A) := by simp [sub_mul, mul_sub]; abel

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma commuting_proj_prod_comm {ι : Type*} (Q : ι → Op3D N Lx Ly Lz)
    (hcm : ∀ i j, Q i * Q j = Q j * Q i) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => (1 : Op3D N Lx Ly Lz) - Q i) :=
  fun i _ j _ _ => sub_proj_comm (hcm i j)

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma comm_noncommProd_left {ι : Type*} (S : Finset ι) (f : ι → Op3D N Lx Ly Lz)
    (hpair : (S : Set ι).Pairwise (Function.onFun Commute f)) (T : Op3D N Lx Ly Lz)
    (hT : ∀ i ∈ S, T * f i = f i * T) :
    T * S.noncommProd f hpair = S.noncommProd f hpair * T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hpair' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hpair (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    rw [Finset.noncommProd_insert_of_notMem S a f hpair ha, ← mul_assoc,
      hT a (Finset.mem_insert_self a S), mul_assoc,
      ih hpair' (fun i hi => hT i (Finset.mem_insert_of_mem hi)), ← mul_assoc]

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma noncommProd_extract {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Op3D N Lx Ly Lz)
    (hpair : (S : Set ι).Pairwise (Function.onFun Commute f)) {a : ι} (ha : a ∈ S) :
    S.noncommProd f hpair = f a * (S.erase a).noncommProd f
      (fun _ hi _ hj hij => hpair (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hij) := by
  have hins : insert a (S.erase a) = S := Finset.insert_erase ha
  have h1 := Finset.noncommProd_insert_of_notMem (S.erase a) a f
    (fun _ hi _ hj hij => by rw [hins] at hi hj; exact hpair hi hj hij) (Finset.notMem_erase a S)
  simpa only [hins] using h1

private lemma herm_noncommProd {ι : Type*} (S : Finset ι) (f : ι → Op3D N Lx Ly Lz)
    (hpair : (S : Set ι).Pairwise (Function.onFun Commute f))
    (hherm : ∀ i ∈ S, ∀ ψ φ, innerProd (f i ψ) φ = innerProd ψ (f i φ)) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (S.noncommProd f hpair ψ) φ = innerProd ψ (S.noncommProd f hpair φ) := by
  classical
  induction S using Finset.induction_on generalizing ψ φ with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hpair' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hpair (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    have hcomm_a : f a * S.noncommProd f hpair' = S.noncommProd f hpair' * f a :=
      comm_noncommProd_left S f hpair' (f a) fun i hi =>
        hpair (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Finset.noncommProd_insert_of_notMem S a f hpair ha, Module.End.mul_apply,
      hherm a (Finset.mem_insert_self a S),
      ih hpair' (fun i hi => hherm i (Finset.mem_insert_of_mem hi)), ← Module.End.mul_apply,
      ← hcomm_a]

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma sq_noncommProd {ι : Type*} (S : Finset ι) (f : ι → Op3D N Lx Ly Lz)
    (hpair : (S : Set ι).Pairwise (Function.onFun Commute f))
    (hsq : ∀ i ∈ S, f i * f i = f i) :
    S.noncommProd f hpair * S.noncommProd f hpair = S.noncommProd f hpair := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hpair' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hpair (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    have hcomm_a : S.noncommProd f hpair' * f a = f a * S.noncommProd f hpair' :=
      (comm_noncommProd_left S f hpair' (f a) fun i hi =>
        hpair (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))).symm
    rw [Finset.noncommProd_insert_of_notMem S a f hpair ha]
    calc (f a * S.noncommProd f hpair') * (f a * S.noncommProd f hpair')
        = f a * (S.noncommProd f hpair' * f a) * S.noncommProd f hpair' := by simp [mul_assoc]
      _ = (f a * f a) * (S.noncommProd f hpair' * S.noncommProd f hpair') := by rw [hcomm_a]; simp [mul_assoc]
      _ = f a * S.noncommProd f hpair' := by
          rw [hsq a (Finset.mem_insert_self a S), ih hpair' (fun i hi => hsq i (Finset.mem_insert_of_mem hi))]

private lemma comm_proj_sum_re_nonneg {ι : Type*} (Q : ι → Op3D N Lx Ly Lz)
    (hsq : ∀ i, Q i * Q i = Q i) (hherm : ∀ i ψ φ, innerProd (Q i ψ) φ = innerProd ψ (Q i φ))
    (S : Finset ι) (ψ : Hilb3D N Lx Ly Lz) : 0 ≤ (innerProd ψ ((∑ i ∈ S, Q i) ψ)).re := by
  rw [LinearMap.sum_apply, innerProd_sum_right, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [show innerProd ψ (Q i ψ) = innerProd (Q i ψ) (Q i ψ) by rw [hherm i, ← Module.End.mul_apply, hsq i]]
    exact innerProd_self_re_nonneg _

private lemma comm_proj_one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (Q : ι → Op3D N Lx Ly Lz)
    (hsq : ∀ i, Q i * Q i = Q i) (hcm : ∀ i j, Q i * Q j = Q j * Q i)
    (hherm : ∀ i ψ φ, innerProd (Q i ψ) φ = innerProd ψ (Q i φ))
    (S : Finset ι) (ψ : Hilb3D N Lx Ly Lz) :
    (innerProd ψ ((1 - S.noncommProd (fun i => 1 - Q i) (commuting_proj_prod_comm Q hcm S)) ψ)).re ≤
      (innerProd ψ ((∑ i ∈ S, Q i) ψ)).re := by
  induction S using Finset.induction_on generalizing ψ with
  | empty => simp [Finset.noncommProd_empty, innerProd_zero_right]
  | insert a S ha ih =>
    set P0S := S.noncommProd (fun i => 1 - Q i) (commuting_proj_prod_comm Q hcm S)
    set DS := ∑ i ∈ S, Q i
    have hP0ins : (insert a S).noncommProd (fun i => 1 - Q i)
        (commuting_proj_prod_comm Q hcm (insert a S)) = (1 - Q a) * P0S :=
      Finset.noncommProd_insert_of_notMem S a _ _ ha
    have hQa_P0S : Q a * P0S = P0S * Q a := comm_noncommProd_left S _ _ (Q a) fun i _ => by
      simp [mul_sub, sub_mul, hcm a i]
    have hQa_DS : Q a * DS = DS * Q a := by
      simp only [DS, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hcm a i
    have h1a : (1 - Q a) * (1 - Q a) = 1 - Q a := by simp [sub_mul, mul_sub, hsq a]
    have h0a : (1 - Q a) * Q a = 0 := by simp [sub_mul, hsq a]
    have ha0 : Q a * (1 - Q a) = 0 := by simp [mul_sub, hsq a]
    have hcmP0' : Q a * ((1 - Q a) * P0S) = ((1 - Q a) * P0S) * Q a := by
      rw [← mul_assoc, ha0, zero_mul, mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]
    have hcmL : Q a * (1 - (1 - Q a) * P0S) = (1 - (1 - Q a) * P0S) * Q a := by
      calc Q a * (1 - (1 - Q a) * P0S) = Q a - Q a * ((1 - Q a) * P0S) := by rw [mul_sub, mul_one]
        _ = Q a - ((1 - Q a) * P0S) * Q a := by rw [hcmP0']
        _ = (1 - (1 - Q a) * P0S) * Q a := by rw [sub_mul 1 ((1 - Q a) * P0S) (Q a), one_mul]
    have hcmR : Q a * (Q a + DS) = (Q a + DS) * Q a := by rw [mul_add, add_mul, hQa_DS]
    rw [hP0ins, Finset.sum_insert ha, innerProd_comm_proj_split (hsq a) (hherm a) hcmL ψ,
      innerProd_comm_proj_split (hsq a) (hherm a) hcmR ψ, Complex.add_re, Complex.add_re]
    set ψ₀ := (1 - Q a) ψ; set ψ₁ := Q a ψ
    have hP0_0 : ((1 - Q a) * P0S) ψ₀ = P0S ψ₀ := by
      change (((1 - Q a) * P0S) * (1 - Q a)) ψ = (P0S * (1 - Q a)) ψ
      rw [mul_assoc, show P0S * (1 - Q a) = (1 - Q a) * P0S by simp [mul_sub, sub_mul, hQa_P0S],
        ← mul_assoc, h1a]
    have hL0 : (1 - (1 - Q a) * P0S) ψ₀ = (1 - P0S) ψ₀ := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, hP0_0]
    have hR0 : (Q a + DS) ψ₀ = DS ψ₀ := by
      change ((Q a + DS) * (1 - Q a)) ψ = (DS * (1 - Q a)) ψ; rw [add_mul, ha0, zero_add]
    have hL1 : (1 - (1 - Q a) * P0S) ψ₁ = ψ₁ := by
      have h0 : ((1 - Q a) * P0S) ψ₁ = 0 := by
        change (((1 - Q a) * P0S) * Q a) ψ = 0
        rw [mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]; rfl
      simp only [LinearMap.sub_apply, Module.End.one_apply, h0, sub_zero]
    have hR1 : (Q a + DS) ψ₁ = ψ₁ + DS ψ₁ := by
      simp only [LinearMap.add_apply, ψ₁]; rw [← Module.End.mul_apply, hsq a]
    rw [hL0, hR0, hL1, hR1, innerProd_add_right, Complex.add_re]
    linarith [ih ψ₀, comm_proj_sum_re_nonneg Q hsq hherm S ψ₁]

private lemma comm_proj_two_mul_le_sum {ι : Type*} [DecidableEq ι] (Q : ι → Op3D N Lx Ly Lz)
    (hsq : ∀ i, Q i * Q i = Q i) (hcm : ∀ i j, Q i * Q j = Q j * Q i)
    (hherm : ∀ i ψ φ, innerProd (Q i ψ) φ = innerProd ψ (Q i φ))
    (S : Finset ι) (ψ : Hilb3D N Lx Ly Lz) :
    let P0 := S.noncommProd (fun i => 1 - Q i) (commuting_proj_prod_comm Q hcm S)
    let P1 := ∑ i ∈ S, Q i * (S.erase i).noncommProd (fun j => 1 - Q j)
      (commuting_proj_prod_comm Q hcm (S.erase i))
    2 * (innerProd ψ ((1 - P0 - P1) ψ)).re ≤ (innerProd ψ (((∑ i ∈ S, Q i) - P1) ψ)).re := by
  induction S using Finset.induction_on generalizing ψ with
  | empty => simp [Finset.noncommProd_empty, innerProd_zero_right]
  | insert a S ha ih =>
    set P0S := S.noncommProd (fun i => 1 - Q i) (commuting_proj_prod_comm Q hcm S)
    set P1S := ∑ i ∈ S, Q i * (S.erase i).noncommProd (fun j => 1 - Q j)
      (commuting_proj_prod_comm Q hcm (S.erase i))
    set DS := ∑ i ∈ S, Q i
    set P0' := (insert a S).noncommProd (fun i => 1 - Q i) (commuting_proj_prod_comm Q hcm (insert a S))
    set P1' := ∑ i ∈ insert a S, Q i * ((insert a S).erase i).noncommProd (fun j => 1 - Q j)
      (commuting_proj_prod_comm Q hcm ((insert a S).erase i))
    have hP0' : P0' = (1 - Q a) * P0S := Finset.noncommProd_insert_of_notMem S a _ _ ha
    have hP1' : P1' = Q a * P0S + (1 - Q a) * P1S := by
      simp only [P1', Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have her : (insert a S).erase i = insert a (S.erase i) := Finset.erase_insert_of_ne (fun h => ha (h ▸ hi))
      have hpr : ((insert a S).erase i).noncommProd (fun j => 1 - Q j)
          (commuting_proj_prod_comm Q hcm ((insert a S).erase i)) =
          (1 - Q a) * (S.erase i).noncommProd (fun j => 1 - Q j)
            (commuting_proj_prod_comm Q hcm (S.erase i)) := by
        simp only [her]; exact Finset.noncommProd_insert_of_notMem (S.erase i) a _ _ (fun h => ha (Finset.mem_of_mem_erase h))
      rw [hpr, ← mul_assoc, show Q i * (1 - Q a) = (1 - Q a) * Q i by simp [mul_sub, sub_mul, hcm i a], mul_assoc]
    have hQa_P0S : Q a * P0S = P0S * Q a := comm_noncommProd_left S _ _ (Q a) fun i _ => by
      simp [mul_sub, sub_mul, hcm a i]
    have hQa_P1S : Q a * P1S = P1S * Q a := by
      simp only [P1S, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : Q a * (S.erase i).noncommProd (fun j => 1 - Q j)
          (commuting_proj_prod_comm Q hcm (S.erase i)) =
          (S.erase i).noncommProd (fun j => 1 - Q j) (commuting_proj_prod_comm Q hcm (S.erase i)) * Q a :=
        comm_noncommProd_left (S.erase i) _ _ (Q a) fun j _ => by simp [mul_sub, sub_mul, hcm a j]
      rw [← mul_assoc, hcm a i, mul_assoc, h1, ← mul_assoc]
    have hQa_DS : Q a * DS = DS * Q a := by
      simp only [DS, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => hcm a i
    have h1a : (1 - Q a) * (1 - Q a) = 1 - Q a := by simp [sub_mul, mul_sub, hsq a]
    have h0a : (1 - Q a) * Q a = 0 := by simp [sub_mul, hsq a]
    have ha0 : Q a * (1 - Q a) = 0 := by simp [mul_sub, hsq a]
    have hQa_P0' : Q a * P0' = P0' * Q a := by
      rw [hP0', ← mul_assoc, ha0, zero_mul, mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]
    have hQa_P1' : Q a * P1' = P1' * Q a := by
      have hL1 : Q a * (Q a * P0S) = (Q a * P0S) * Q a := by
        rw [← mul_assoc, hsq a, mul_assoc, ← hQa_P0S, ← mul_assoc, hsq a]
      have hL2 : Q a * ((1 - Q a) * P1S) = ((1 - Q a) * P1S) * Q a := by
        rw [← mul_assoc, ha0, zero_mul, mul_assoc, ← hQa_P1S, ← mul_assoc, h0a, zero_mul]
      rw [hP1', mul_add, add_mul, hL1, hL2]
    have hcmL : Q a * (1 - P0' - P1') = (1 - P0' - P1') * Q a := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hQa_P0', hQa_P1']
    have hcmR : Q a * ((Q a + DS) - P1') = ((Q a + DS) - P1') * Q a := by
      simp only [mul_sub, sub_mul, mul_add, add_mul, hQa_DS, hQa_P1']
    dsimp only
    rw [Finset.sum_insert ha, innerProd_comm_proj_split (hsq a) (hherm a) hcmL ψ,
      innerProd_comm_proj_split (hsq a) (hherm a) hcmR ψ, Complex.add_re, Complex.add_re]
    set ψ₀ := (1 - Q a) ψ; set ψ₁ := Q a ψ
    have hP0'_0 : P0' ψ₀ = P0S ψ₀ := by
      change (P0' * (1 - Q a)) ψ = (P0S * (1 - Q a)) ψ
      rw [hP0', mul_assoc, show P0S * (1 - Q a) = (1 - Q a) * P0S by simp [mul_sub, sub_mul, hQa_P0S],
        ← mul_assoc, h1a]
    have hP1'_0 : P1' ψ₀ = P1S ψ₀ := by
      change (P1' * (1 - Q a)) ψ = (P1S * (1 - Q a)) ψ
      rw [hP1', add_mul, mul_assoc,
        show P0S * (1 - Q a) = (1 - Q a) * P0S by simp [mul_sub, sub_mul, hQa_P0S],
        ← mul_assoc, ha0, zero_mul, zero_add, mul_assoc,
        show P1S * (1 - Q a) = (1 - Q a) * P1S by simp [mul_sub, sub_mul, hQa_P1S], ← mul_assoc, h1a]
    have hD_0 : (Q a + DS) ψ₀ = DS ψ₀ := by
      change ((Q a + DS) * (1 - Q a)) ψ = (DS * (1 - Q a)) ψ; rw [add_mul, ha0, zero_add]
    have hP0'_1 : P0' ψ₁ = 0 := by
      change (P0' * Q a) ψ = 0; rw [hP0', mul_assoc, ← hQa_P0S, ← mul_assoc, h0a, zero_mul]; rfl
    have hP1'_1 : P1' ψ₁ = P0S ψ₁ := by
      change (P1' * Q a) ψ = (P0S * Q a) ψ
      rw [hP1', add_mul, mul_assoc, ← hQa_P0S, ← mul_assoc, hsq a, mul_assoc, ← hQa_P1S,
        ← mul_assoc, h0a, zero_mul, add_zero, hQa_P0S]
    have hD_1 : (Q a + DS) ψ₁ = ψ₁ + DS ψ₁ := by
      simp only [LinearMap.add_apply, ψ₁]; rw [← Module.End.mul_apply, hsq a]
    have hL0 : (1 - P0' - P1') ψ₀ = (1 - P0S - P1S) ψ₀ := by simp [hP0'_0, hP1'_0]
    have hR0 : (Q a + DS - P1') ψ₀ = (DS - P1S) ψ₀ := by simp [hD_0, hP1'_0]
    have hL1 : (1 - P0' - P1') ψ₁ = (1 - P0S) ψ₁ := by simp [hP0'_1, hP1'_1]
    have hR1 : (Q a + DS - P1') ψ₁ = (1 - P0S) ψ₁ + DS ψ₁ := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, hD_1, hP1'_1]; abel
    rw [hL0, hR0, hL1, hR1, innerProd_add_right, Complex.add_re]
    linarith [ih ψ₀, comm_proj_one_sub_prod_le_sum Q hsq hcm hherm S ψ₁]

/-! ### 2. Global Ground-State Projectors, Gauss/Bianchi Elimination, and Exact Gap `Δ = 2` -/

private lemma starProj_pairwise_comm (S : Finset (V Lx Ly Lz)) :
    (S : Set (V Lx Ly Lz)).Pairwise (Function.onFun Commute fun v => starProj N Lx Ly Lz v) :=
  fun u _ v _ _ => starProj_comm u v

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma starShift_pairwise_comm (S : Finset (V Lx Ly Lz)) (k : ZMod N) :
    (S : Set (V Lx Ly Lz)).Pairwise (Function.onFun Commute fun v => starShift (N := N) v k) :=
  fun u _ v _ _ => starShift_comm u v k k

/-- Product of all vertex projectors `P_star = ∏_v starProj v`. -/
noncomputable def starProdProj (N Lx Ly Lz : ℕ) [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    Op3D N Lx Ly Lz :=
  Finset.univ.noncommProd (fun v : V Lx Ly Lz => starProj N Lx Ly Lz v)
    (starProj_pairwise_comm Finset.univ)

/-- Flatness projector `(P_plaq ψ) A = if IsFlat A then ψ A else 0`. -/
noncomputable def plaqProdProj (N Lx Ly Lz : ℕ) : Op3D N Lx Ly Lz :=
  open Classical in
  { toFun := fun ψ A => if IsFlat A then ψ A else 0
    map_add' := fun ψ φ => by funext A; dsimp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun r ψ => by
      funext A; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

private lemma starProdProj_sq :
    starProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz = starProdProj N Lx Ly Lz :=
  sq_noncommProd _ _ _ fun v _ => starProj_sq v

private lemma starProdProj_herm (φ₁ φ₂ : Hilb3D N Lx Ly Lz) :
    innerProd (starProdProj N Lx Ly Lz φ₁) φ₂ = innerProd φ₁ (starProdProj N Lx Ly Lz φ₂) :=
  herm_noncommProd _ _ _ (fun v _ => innerProd_starProj v) φ₁ φ₂

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma plaqProdProj_sq :
    plaqProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz = plaqProdProj N Lx Ly Lz :=
  op3D_ext fun φ A => by
    simp only [Module.End.mul_apply, plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl

private lemma plaqProdProj_herm (φ₁ φ₂ : Hilb3D N Lx Ly Lz) :
    innerProd (plaqProdProj N Lx Ly Lz φ₁) φ₂ = innerProd φ₁ (plaqProdProj N Lx Ly Lz φ₂) := by
  unfold innerProd; refine Finset.sum_congr rfl fun A _ => ?_
  simp only [plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

private lemma starProj_plaqProdProj_comm (v : V Lx Ly Lz) :
    starProj N Lx Ly Lz v * plaqProdProj N Lx Ly Lz = plaqProdProj N Lx Ly Lz * starProj N Lx Ly Lz v :=
  op3D_ext fun φ A => by
    simp only [Module.End.mul_apply, starProj_apply, plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hinv : ∀ k : ZMod N, IsFlat (A - d0 (Pi.single v k)) ↔ IsFlat A := fun k => by
      simp [IsFlat, d1_sub_d0]
    by_cases hfl : IsFlat A <;> simp [hfl, hinv]

private lemma starProdProj_plaqProdProj_comm :
    starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz = plaqProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz :=
  (comm_noncommProd_left Finset.univ _ _ (plaqProdProj N Lx Ly Lz)
    fun v _ => (starProj_plaqProdProj_comm v).symm).symm

private lemma gsProj_mem_groundSpace (ψ : Hilb3D N Lx Ly Lz) :
    (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ ∈ groundSpace3DZN N Lx Ly Lz := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · have hfac : starProj N Lx Ly Lz v * starProdProj N Lx Ly Lz = starProdProj N Lx Ly Lz := by
      rw [starProdProj, noncommProd_extract Finset.univ _ _ (Finset.mem_univ v), ← mul_assoc, starProj_sq]
    change (starProj N Lx Ly Lz v * (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz)) ψ = _
    rw [← mul_assoc, hfac]
  · change (plaqProj N Lx Ly Lz p * (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz)) ψ = _
    rw [starProdProj_plaqProdProj_comm, ← mul_assoc]
    have hpp : plaqProj N Lx Ly Lz p * plaqProdProj N Lx Ly Lz = plaqProdProj N Lx Ly Lz :=
      op3D_ext fun φ A => by
        simp only [Module.End.mul_apply, plaqProj_apply, plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hfl : IsFlat A
        · have hp : d1 A p = 0 := congrFun hfl p
          rw [if_pos hfl, if_pos hp]
        · rw [if_neg hfl]; split_ifs <;> rfl
    rw [hpp]

private lemma starDef_erase_zero (v₀ : V Lx Ly Lz) :
    (1 - starProj N Lx Ly Lz v₀) *
      ((Finset.univ : Finset (V Lx Ly Lz)).erase v₀).noncommProd
        (fun v => starProj N Lx Ly Lz v) (starProj_pairwise_comm _) = 0 := by
  refine op3D_ext fun ψ A => ?_
  set Pex := ((Finset.univ : Finset (V Lx Ly Lz)).erase v₀).noncommProd
    (fun v => starProj N Lx Ly Lz v) (starProj_pairwise_comm _)
  set φ := Pex ψ
  have hfix_v : ∀ v : V Lx Ly Lz, v ≠ v₀ → starProj N Lx Ly Lz v φ = φ := fun v hv => by
    have hmem : v ∈ (Finset.univ : Finset (V Lx Ly Lz)).erase v₀ := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    have hfac : starProj N Lx Ly Lz v * Pex = Pex := by
      rw [show Pex = starProj N Lx Ly Lz v * _ from noncommProd_extract _ _ _ hmem, ← mul_assoc, starProj_sq]
    change (starProj N Lx Ly Lz v * Pex) ψ = Pex ψ; rw [hfac]
  have hshift_other : ∀ (v : V Lx Ly Lz), v ≠ v₀ → ∀ k : ZMod N, starShift v k φ = φ := fun v hv k => by
    calc starShift v k φ = (starShift v k * starProj N Lx Ly Lz v) φ := by rw [Module.End.mul_apply, hfix_v v hv]
      _ = φ := by rw [starShift_mul_starProj, hfix_v v hv]
  have hshift_v0 : ∀ k : ZMod N, starShift v₀ k φ = φ := fun k => by
    have hfac : starShift v₀ k * ((Finset.univ : Finset (V Lx Ly Lz)).erase v₀).noncommProd
          (fun v => starShift (N := N) v k) (starShift_pairwise_comm _ k) = 1 := by
      rw [← noncommProd_extract Finset.univ (fun v => starShift (N := N) v k)
        (starShift_pairwise_comm Finset.univ k) (Finset.mem_univ v₀)]
      exact prod_starShift k
    have hrest : ((Finset.univ : Finset (V Lx Ly Lz)).erase v₀).noncommProd
        (fun v => starShift (N := N) v k) (starShift_pairwise_comm _ k) φ = φ := by
      have hind : ∀ S : Finset (V Lx Ly Lz), (∀ v ∈ S, v ≠ v₀) →
          S.noncommProd (fun v => starShift (N := N) v k) (starShift_pairwise_comm S k) φ = φ := by
        intro S hS; classical
        induction S using Finset.induction_on with
        | empty => rw [Finset.noncommProd_empty]; rfl
        | insert v S hv ih =>
          rw [Finset.noncommProd_insert_of_notMem S v _ _ hv, Module.End.mul_apply,
            ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)),
            hshift_other v (hS v (Finset.mem_insert_self v S)) k]
      exact hind _ fun v hv => (Finset.mem_erase.mp hv).1
    calc starShift v₀ k φ
        = (starShift v₀ k * ((Finset.univ : Finset (V Lx Ly Lz)).erase v₀).noncommProd
            (fun v => starShift (N := N) v k) (starShift_pairwise_comm _ k)) φ := by rw [Module.End.mul_apply, hrest]
      _ = φ := by rw [hfac]; rfl
  have hfix_v0 : starProj N Lx Ly Lz v₀ φ = φ := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [starProj, LinearMap.smul_apply, LinearMap.sum_apply, hshift_v0,
      Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul,
      show (1 : ℂ) / (N : ℂ) * (N : ℂ) = 1 by field_simp [hN], one_smul]
  change ((1 - starProj N Lx Ly Lz v₀) φ) A = 0; simp [hfix_v0]

omit [NeZero N] in
private lemma plaq_defect_card_ge_two (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {A : Cfg3D N Lx Ly Lz} (hnot : ¬ IsFlat A) :
    2 ≤ (Finset.univ.filter fun p : P Lx Ly Lz => d1 A p ≠ 0).card := by
  have hex : ∃ p₀ : P Lx Ly Lz, d1 A p₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hnot (funext hall)
  rcases hex with ⟨⟨c, d⟩, hcd⟩
  have hbianchi := congrFun (d2_comp_d1 A) c; simp only [d2, Pi.zero_apply] at hbianchi
  have hex2 : ∃ p₁ : P Lx Ly Lz, p₁ ≠ (c, d) ∧ d1 A p₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hother : ∀ μ : Fin 3,
        d1 A (step μ c, μ) - d1 A (c, μ) = if μ = d then -d1 A (c, d) else 0 := fun μ => by
      rw [hall _ (fun h => step_ne_self hLx hLy hLz μ c (congrArg Prod.fst h))]
      by_cases hμ : μ = d
      · subst hμ; simp
      · rw [if_neg hμ, hall _ (fun h => hμ (congrArg Prod.snd h)), sub_self]
    rw [Finset.sum_congr rfl fun μ _ => hother μ, Finset.sum_ite_eq' Finset.univ d] at hbianchi
    simp only [Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hbianchi; exact hcd hbianchi
  rcases hex2 with ⟨p₁, hne, hp₁⟩
  have hsub : ({(c, d), p₁} : Finset (P Lx Ly Lz)) ⊆ Finset.univ.filter (fun p => d1 A p ≠ 0) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [hcd, hp₁]
  have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne.symm] at hc

/-- **Unconditional Volume-Uniform Variational Spectral Gap (`Δ ≥ 2`):**
For every state `ψ ⊥ groundSpace3DZN`, `2 Re ⟨ψ, ψ⟩ ≤ Re ⟨ψ, (H_3D_ZN - E₀ • 1) ψ⟩`. -/
theorem rayleigh_gap_ge_two (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {ψ : Hilb3D N Lx Ly Lz} (horth : ∀ φ ∈ groundSpace3DZN N Lx Ly Lz, innerProd φ ψ = 0) :
    2 * (innerProd ψ ψ).re ≤
      (innerProd ψ ((H_3D_ZN N Lx Ly Lz - (groundEnergy3DZN Lx Ly Lz : ℂ) • 1) ψ)).re := by
  classical
  let Qv : V Lx Ly Lz → Op3D N Lx Ly Lz := fun v => 1 - starProj N Lx Ly Lz v
  have hQv_sq : ∀ v, Qv v * Qv v = Qv v := fun v => by simp [Qv, sub_mul, mul_sub, starProj_sq]
  have hQv_cm : ∀ u v, Qv u * Qv v = Qv v * Qv u := fun u v => sub_proj_comm (starProj_comm u v)
  have hQv_herm : ∀ v φ₁ φ₂, innerProd (Qv v φ₁) φ₂ = innerProd φ₁ (Qv v φ₂) := fun v φ₁ φ₂ => by
    simp [Qv, innerProd_sub_left, innerProd_sub_right, innerProd_starProj]
  have hsub1 : ∀ v : V Lx Ly Lz, (1 : Op3D N Lx Ly Lz) - Qv v = starProj N Lx Ly Lz v := fun v => by simp [Qv]
  have hP0_eq : (Finset.univ : Finset (V Lx Ly Lz)).noncommProd (fun v => 1 - Qv v)
      (commuting_proj_prod_comm Qv hQv_cm Finset.univ) = starProdProj N Lx Ly Lz :=
    Finset.noncommProd_congr rfl (fun v _ => hsub1 v) _
  have hP1_zero : ∑ v : V Lx Ly Lz, Qv v * ((Finset.univ : Finset (V Lx Ly Lz)).erase v).noncommProd
      (fun w => 1 - Qv w) (commuting_proj_prod_comm Qv hQv_cm _) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      have hcongr : ((Finset.univ : Finset (V Lx Ly Lz)).erase v).noncommProd
          (fun w => 1 - Qv w) (commuting_proj_prod_comm Qv hQv_cm _) =
          ((Finset.univ : Finset (V Lx Ly Lz)).erase v).noncommProd
            (fun w => starProj N Lx Ly Lz w) (starProj_pairwise_comm _) :=
        Finset.noncommProd_congr rfl (fun w _ => hsub1 w) _
      rw [hcongr]; exact starDef_erase_zero v
  have hstar_bd : 2 * (innerProd ψ ((1 - starProdProj N Lx Ly Lz) ψ)).re ≤
      (innerProd ψ ((∑ v : V Lx Ly Lz, Qv v) ψ)).re := by
    have h := comm_proj_two_mul_le_sum Qv hQv_sq hQv_cm hQv_herm Finset.univ ψ
    dsimp only at h; rwa [hP0_eq, hP1_zero, sub_zero, sub_zero] at h
  have hplaq_bd : 2 * (innerProd ψ ((1 - plaqProdProj N Lx Ly Lz) ψ)).re ≤
      (innerProd ψ ((∑ p : P Lx Ly Lz, (1 - plaqProj N Lx Ly Lz p)) ψ)).re := by
    have hL : (innerProd ψ ((1 - plaqProdProj N Lx Ly Lz) ψ)).re =
        ∑ A : Cfg3D N Lx Ly Lz, if IsFlat A then 0 else (star (ψ A) * ψ A).re := by
      unfold innerProd; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun A _ => ?_
      simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, plaqProdProj,
        LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp
    have hR : (innerProd ψ ((∑ p : P Lx Ly Lz, (1 - plaqProj N Lx Ly Lz p)) ψ)).re =
        ∑ A : Cfg3D N Lx Ly Lz,
          ((Finset.univ.filter fun p : P Lx Ly Lz => d1 A p ≠ 0).card : ℝ) *
            (star (ψ A) * ψ A).re := by
      unfold innerProd; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun A _ => ?_
      have hval : ((∑ p : P Lx Ly Lz, (1 - plaqProj N Lx Ly Lz p)) ψ) A =
          (((Finset.univ.filter fun p : P Lx Ly Lz => d1 A p ≠ 0).card : ℝ) : ℂ) * ψ A := by
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.sub_apply,
          Module.End.one_apply, Pi.sub_apply, plaqProj_apply]
        have hterm : ∀ p : P Lx Ly Lz, (ψ A - if d1 A p = 0 then ψ A else 0) =
            (if d1 A p ≠ 0 then (1 : ℂ) else 0) * ψ A := fun p => by by_cases h : d1 A p = 0 <;> simp [h]
        rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_mul, Finset.sum_boole]; simp
      rw [hval, ← mul_assoc, mul_comm (star (ψ A)), mul_assoc, Complex.re_ofReal_mul]
    rw [hL, hR, Finset.mul_sum]; refine Finset.sum_le_sum fun A _ => ?_
    have hnn : 0 ≤ (star (ψ A) * ψ A).re := by
      have : (star (ψ A) * ψ A).re = (ψ A).re ^ 2 + (ψ A).im ^ 2 := by simp [Complex.mul_re]; ring
      rw [this]; positivity
    by_cases hfl : IsFlat A
    · rw [if_pos hfl, mul_zero]; positivity
    · rw [if_neg hfl]
      have hge2 : (2 : ℝ) ≤ ((Finset.univ.filter fun p : P Lx Ly Lz => d1 A p ≠ 0).card : ℝ) := by
        exact_mod_cast plaq_defect_card_ge_two hLx hLy hLz hfl
      nlinarith
  have hH_decomp : H_3D_ZN N Lx Ly Lz - (groundEnergy3DZN Lx Ly Lz : ℂ) • 1 =
      (∑ v : V Lx Ly Lz, Qv v) + (∑ p : P Lx Ly Lz, (1 - plaqProj N Lx Ly Lz p)) :=
    op3D_ext fun φ A => by
      simp only [H_3D_ZN, groundEnergy3DZN, Qv, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply,
        Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_V_eq, card_P_eq]
      simp; ring
  have hPgs_zero : (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ = 0 := by
    have h0 := horth _ (gsProj_mem_groundSpace ψ)
    have hself : innerProd ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ)
        ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ) = 0 := by
      have hid : plaqProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz *
          (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) =
          starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz := by
        calc _ = plaqProdProj N Lx Ly Lz * (starProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz) *
              plaqProdProj N Lx Ly Lz := by simp [mul_assoc]
          _ = (plaqProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz) * plaqProdProj N Lx Ly Lz := by
              rw [starProdProj_sq]
          _ = starProdProj N Lx Ly Lz * (plaqProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) := by
              rw [← starProdProj_plaqProdProj_comm, mul_assoc]
          _ = starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz := by rw [plaqProdProj_sq]
      calc innerProd ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ)
              ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ)
          = innerProd ψ ((plaqProdProj N Lx Ly Lz * starProdProj N Lx Ly Lz *
              (starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz)) ψ) := by
            rw [Module.End.mul_apply, starProdProj_herm, plaqProdProj_herm]; rfl
        _ = innerProd ψ ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) ψ) := by rw [hid]
        _ = 0 := by rw [← innerProd_conj_symm, h0, star_zero]
    exact (innerProd_self_eq_zero_iff _).mp hself
  have hcross_nn : 0 ≤ (innerProd ψ (((1 - starProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz)) ψ)).re := by
    set R := (1 - starProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz)
    have hcm1 : (1 - plaqProdProj N Lx Ly Lz) * (1 - starProdProj N Lx Ly Lz) = R :=
      (sub_proj_comm starProdProj_plaqProdProj_comm).symm
    have hR2 : R * R = R := by
      have h1s : (1 - starProdProj N Lx Ly Lz) * (1 - starProdProj N Lx Ly Lz) = 1 - starProdProj N Lx Ly Lz := by
        simp [sub_mul, mul_sub, starProdProj_sq]
      have h1p : (1 - plaqProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz) = 1 - plaqProdProj N Lx Ly Lz := by
        simp [sub_mul, mul_sub, plaqProdProj_sq]
      calc R * R = (1 - starProdProj N Lx Ly Lz) * ((1 - plaqProdProj N Lx Ly Lz) * (1 - starProdProj N Lx Ly Lz)) *
            (1 - plaqProdProj N Lx Ly Lz) := by simp [R, mul_assoc]
        _ = ((1 - starProdProj N Lx Ly Lz) * (1 - starProdProj N Lx Ly Lz)) *
            ((1 - plaqProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz)) := by rw [hcm1]; simp [R, mul_assoc]
        _ = R := by rw [h1s, h1p]
    have h1sh : ∀ u v, innerProd ((1 - starProdProj N Lx Ly Lz) u) v = innerProd u ((1 - starProdProj N Lx Ly Lz) v) :=
      fun u v => by simp [innerProd_sub_left, innerProd_sub_right, starProdProj_herm]
    have h1ph : ∀ u v, innerProd ((1 - plaqProdProj N Lx Ly Lz) u) v = innerProd u ((1 - plaqProdProj N Lx Ly Lz) v) :=
      fun u v => by simp [innerProd_sub_left, innerProd_sub_right, plaqProdProj_herm]
    have hRh : ∀ φ₁ φ₂, innerProd (R φ₁) φ₂ = innerProd φ₁ (R φ₂) := fun φ₁ φ₂ => by
      change innerProd ((1 - starProdProj N Lx Ly Lz) ((1 - plaqProdProj N Lx Ly Lz) φ₁)) φ₂ = _
      rw [h1sh, h1ph]
      change innerProd φ₁ (((1 - plaqProdProj N Lx Ly Lz) * (1 - starProdProj N Lx Ly Lz)) φ₂) = _
      rw [hcm1]
    rw [show innerProd ψ (R ψ) = innerProd (R ψ) (R ψ) by rw [hRh, ← Module.End.mul_apply, hR2]]
    exact innerProd_self_re_nonneg _
  have hsum_id : (1 - starProdProj N Lx Ly Lz) + (1 - plaqProdProj N Lx Ly Lz) =
      (1 - starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) +
        (1 - starProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  have hcomb : (innerProd ψ ψ).re ≤
      (innerProd ψ ((1 - starProdProj N Lx Ly Lz) ψ)).re +
        (innerProd ψ ((1 - plaqProdProj N Lx Ly Lz) ψ)).re := by
    have h1 : innerProd ψ ((1 - starProdProj N Lx Ly Lz) ψ) + innerProd ψ ((1 - plaqProdProj N Lx Ly Lz) ψ) =
        innerProd ψ ψ + innerProd ψ (((1 - starProdProj N Lx Ly Lz) * (1 - plaqProdProj N Lx Ly Lz)) ψ) := by
      rw [← innerProd_add_right, ← LinearMap.add_apply, hsum_id, LinearMap.add_apply,
        LinearMap.sub_apply, Module.End.one_apply, hPgs_zero, sub_zero, innerProd_add_right]
    have hre := congrArg Complex.re h1; simp only [Complex.add_re] at hre; linarith
  rw [hH_decomp, LinearMap.add_apply, innerProd_add_right, Complex.add_re]; linarith

/-- **Unconditional Eigenvalue Gap (`Δ ≥ 2`):** Every eigenstate `H_3D_ZN ψ = E • ψ` outside
`groundSpace3DZN` has real energy `E ≥ E₀ + 2`, uniformly in `N ≥ 2` and `Lx, Ly, Lz ≥ 2`. -/
theorem spectral_gap_ge_two (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {ψ : Hilb3D N Lx Ly Lz} (hnot : ψ ∉ groundSpace3DZN N Lx Ly Lz)
    {E : ℝ} (hE : H_3D_ZN N Lx Ly Lz ψ = (E : ℂ) • ψ) :
    groundEnergy3DZN Lx Ly Lz + 2 ≤ E := by
  set Pgs := starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz
  set ψ' := ψ - Pgs ψ
  have hPgs_fix : ∀ φ ∈ groundSpace3DZN N Lx Ly Lz, Pgs φ = φ := fun φ hφ => by
    have hpl : plaqProdProj N Lx Ly Lz φ = φ := by
      funext A; simp only [plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hfl
      · rfl
      · exact ((mem_groundSpace3DZN_iff hLx hLy hLz φ).mp hφ).1 A hfl |>.symm
    have hst : starProdProj N Lx Ly Lz φ = φ := by
      have hind : ∀ S : Finset (V Lx Ly Lz),
          S.noncommProd (fun v => starProj N Lx Ly Lz v) (starProj_pairwise_comm S) φ = φ := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => rw [Finset.noncommProd_empty]; rfl
        | insert v S hv ih =>
          rw [Finset.noncommProd_insert_of_notMem S v _ _ hv, Module.End.mul_apply, ih, hφ.1 v]
      exact hind Finset.univ
    change starProdProj N Lx Ly Lz (plaqProdProj N Lx Ly Lz φ) = φ; rw [hpl, hst]
  have hψ'_ne : ψ' ≠ 0 := fun h0 => hnot (by rw [sub_eq_zero.mp h0]; exact gsProj_mem_groundSpace ψ)
  have horth : ∀ φ ∈ groundSpace3DZN N Lx Ly Lz, innerProd φ ψ' = 0 := fun φ hφ => by
    have hPgs_herm : innerProd φ (Pgs ψ) = innerProd (Pgs φ) ψ := by
      change innerProd φ (starProdProj N Lx Ly Lz (plaqProdProj N Lx Ly Lz ψ)) =
        innerProd ((starProdProj N Lx Ly Lz * plaqProdProj N Lx Ly Lz) φ) ψ
      rw [← starProdProj_herm, ← plaqProdProj_herm, starProdProj_plaqProdProj_comm]; rfl
    rw [innerProd_sub_right, hPgs_herm, hPgs_fix φ hφ, sub_self]
  have hH_ψ' : H_3D_ZN N Lx Ly Lz ψ' = (E : ℂ) • ψ' := by
    have hcomm : Pgs * H_3D_ZN N Lx Ly Lz = H_3D_ZN N Lx Ly Lz * Pgs :=
      comm_H_3D_ZN Pgs
        (fun v => by
          have h1 : starProdProj N Lx Ly Lz * starProj N Lx Ly Lz v = starProj N Lx Ly Lz v * starProdProj N Lx Ly Lz :=
            (comm_noncommProd_left Finset.univ _ _ (starProj N Lx Ly Lz v) fun w _ => starProj_comm v w).symm
          rw [mul_assoc, (starProj_plaqProdProj_comm v).symm, ← mul_assoc, h1, mul_assoc])
        (fun p => by
          have h1 : starProdProj N Lx Ly Lz * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p * starProdProj N Lx Ly Lz :=
            (comm_noncommProd_left Finset.univ _ _ (plaqProj N Lx Ly Lz p) fun w _ => (starProj_plaqProj_comm w p).symm).symm
          have h2 : plaqProdProj N Lx Ly Lz * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p * plaqProdProj N Lx Ly Lz :=
            op3D_ext fun φ A => by
              simp only [Module.End.mul_apply, plaqProj_apply, plaqProdProj, LinearMap.coe_mk, AddHom.coe_mk]
              split_ifs <;> rfl
          rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc])
    simp only [ψ', map_sub, smul_sub, hE]
    rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, hE, map_smul]
  have hbd := rayleigh_gap_ge_two hLx hLy hLz horth
  have hval : (H_3D_ZN N Lx Ly Lz - (groundEnergy3DZN Lx Ly Lz : ℂ) • 1) ψ' =
      ((E - groundEnergy3DZN Lx Ly Lz : ℝ) : ℂ) • ψ' := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hH_ψ', Complex.ofReal_sub, sub_smul]
  rw [hval, innerProd_smul_right, Complex.re_ofReal_mul] at hbd
  have hpos := innerProd_self_re_pos hψ'_ne; nlinarith

end SpectralGap

end EverythingIsALie.TQFT.ToricCode3DZN
