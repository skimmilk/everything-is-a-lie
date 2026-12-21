/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Dualities.Torus2DCohomology

/-!
# Exact 2D `T²(Lx, Ly)` Ising Kramers–Wannier 0-Form Gauging Self-Duality

Builds on `Torus2DCohomology.lean` to prove for every periodic 2-torus `T²(Lx, Ly)`
(`[NeZero Lx] [NeZero Ly]`, in particular `2 ≤ Lx`, `2 ≤ Ly`):

1. **Twisted 2D Ising Partition Function & 0-Form Gauge Invariance:**
   `Z_Ising Lx Ly β A := ∑ σ : C0, ∏ e : E2, exp(β * z2Spin (d0 σ e + A e))` satisfies
   `0 < Z_Ising Lx Ly β A` and `Z_Ising β (A + d0 λ) = Z_Ising β A`, descending cleanly to
   `Z_Ising_Quot` on `H¹(T²; ℤ₂)` and `Z_Ising_H1` on `H1T2 = ZMod 2 × ZMod 2`.
2. **High-Temperature Dual-Cocycle Expansion:**
   `Z_Ising Lx Ly β A = 2^(Lx*Ly) * (cosh β)^(2*Lx*Ly) * ∑ C ∈ ker d1, (-1)^{⟨A, ★C⟩} (tanh β)^|C|`.
3. **Exact Kramers–Wannier 0-Form Gauging Self-Duality (`kramers_wannier_2d_torus_duality`):**
   `(1 / 2) * ∑ A : H1T2, z2Spin (t2Pairing A B) * Z_Ising_H1 Lx Ly β A =`
   `(Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Ising_H1 Lx Ly (dualBeta β) B`.
4. **Exact Critical Self-Duality (`kramers_wannier_2d_self_dual_critical`):**
   At `β = betaCrit = (1/2) log(1 + √2)`, `Z_Ising_H1 β_c` is an exact eigenvalue-`1` eigenvector
   of the 0-form gauging Fourier transform.
-/

namespace EverythingIsALie.LatticeGauge.Ising2DDuality

open scoped BigOperators
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.WegnerDuality4D

/-! ### 1. Twisted 2D Ising Partition Function and Exact 0-Form Gauge Invariance -/

/-- Twisted 2D Ising partition function on `T²(Lx, Ly)` coupled to a background `ℤ₂` 1-cochain `A`. -/
noncomputable def Z_Ising (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (A : C1 Lx Ly) : ℝ :=
  ∑ σ : C0 Lx Ly, ∏ e : E2 Lx Ly, Real.exp (β * z2Spin (d0 Lx Ly σ e + A e))

theorem Z_Ising_pos (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (A : C1 Lx Ly) :
    0 < Z_Ising Lx Ly β A :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

/-- **Exact Background 0-Form Gauge Invariance:** `Z_Ising β (A + d₀ λ) = Z_Ising β A`. -/
theorem Z_Ising_gauge_invariant (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ)
    (A : C1 Lx Ly) (lam : C0 Lx Ly) :
    Z_Ising Lx Ly β (A + d0 Lx Ly lam) = Z_Ising Lx Ly β A := by
  unfold Z_Ising
  refine Fintype.sum_equiv (Equiv.addRight lam) _ _ fun σ => Finset.prod_congr rfl fun e _ => ?_
  have harg : d0 Lx Ly σ e + (A + d0 Lx Ly lam) e = d0 Lx Ly (σ + lam) e + A e := by
    simp only [Pi.add_apply, map_add]; ring
  change Real.exp (β * z2Spin (d0 Lx Ly σ e + (A + d0 Lx Ly lam) e)) =
    Real.exp (β * z2Spin (d0 Lx Ly (σ + lam) e + A e))
  rw [harg]

/-- Twisted 2D Ising partition function descended to `H¹(T²; ℤ₂)` quotient classes. -/
noncomputable def Z_Ising_Quot (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) : H1Quot Lx Ly → ℝ :=
  Quotient.lift (fun A : LinearMap.ker (d1 Lx Ly) => Z_Ising Lx Ly β A.1) (by
    intro A₁ A₂ hrel
    rcases (Submodule.quotientRel_def (coboundarySubmodule2 Lx Ly)).mp hrel with ⟨lam, hlam⟩
    have hEq : A₁.1 = A₂.1 + d0 Lx Ly lam := by
      have h1 : A₁.1 + A₂.1 = d0 Lx Ly lam := by simpa [z2fun_sub_eq_add] using hlam.symm
      calc A₁.1 = A₂.1 + (A₁.1 + A₂.1) := by
            rw [add_comm A₁.1 A₂.1, ← add_assoc, z2fun_add_self, zero_add]
        _ = A₂.1 + d0 Lx Ly lam := by rw [h1]
    rw [hEq, Z_Ising_gauge_invariant])

/-- Twisted 2D Ising partition function indexed by period coordinates `A ∈ H¹(T²; ℤ₂) ≃ ZMod 2 × ZMod 2`. -/
noncomputable def Z_Ising_H1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (a : H1T2) : ℝ :=
  Z_Ising_Quot Lx Ly β ((h1QuotEquiv Lx Ly).symm a)

lemma Z_Ising_H1_eq_canon (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (a : H1T2) :
    Z_Ising_H1 Lx Ly β a = Z_Ising Lx Ly β (canon1 Lx Ly a) := rfl

lemma Z_Ising_eq_Z_Ising_H1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ)
    (A : C1 Lx Ly) (hA : d1 Lx Ly A = 0) :
    Z_Ising Lx Ly β A = Z_Ising_H1 Lx Ly β (period1 Lx Ly A) := by
  change Z_Ising_Quot Lx Ly β (mkH1 Lx Ly A hA) =
    Z_Ising_Quot Lx Ly β ((h1QuotEquiv Lx Ly).symm (h1QuotEquiv Lx Ly (mkH1 Lx Ly A hA)))
  rw [(h1QuotEquiv Lx Ly).symm_apply_apply]

theorem Z_Ising_H1_pos (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (a : H1T2) :
    0 < Z_Ising_H1 Lx Ly β a := Z_Ising_pos Lx Ly β (canon1 Lx Ly a)

/-! ### 2. Exact High-Temperature Dual-Cocycle Expansion on `T²(Lx, Ly)` -/

private instance instDecidableMemKerD0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    DecidablePred (· ∈ LinearMap.ker (d0 Lx Ly)) :=
  fun σ => decidable_of_iff (d0 Lx Ly σ = 0) LinearMap.mem_ker.symm

private instance instDecidableMemKerD0T (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    DecidablePred (· ∈ LinearMap.ker (d0T Lx Ly)) :=
  fun γ => decidable_of_iff (d0T Lx Ly γ = 0) LinearMap.mem_ker.symm

private instance instDecidableMemKerD1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    DecidablePred (· ∈ LinearMap.ker (d1 Lx Ly)) :=
  fun A => decidable_of_iff (d1 Lx Ly A = 0) LinearMap.mem_ker.symm

private lemma exp_z2Spin_char_2d (β : ℝ) (x : ZMod 2) :
    Real.exp (β * z2Spin x) =
      Real.cosh β * ∑ s : ZMod 2, (if s = 1 then Real.tanh β else 1) * z2Spin (s * x) := by
  rw [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have hne : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
  simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_mul, z2Spin_zero, mul_one, one_mul]
  rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; field_simp [hne]

private lemma sum_z2Spin_dot0 {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i) =
      if u = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, z2Spin_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hu]
    rcases Function.ne_iff.mp hu with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (z2_cases (u i₀)).resolve_left hi₀
    let δ : ι → ZMod 2 := Pi.single (M := fun _ => ZMod 2) i₀ 1
    let S := ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i)
    have hneg : S = -S := by
      calc S = ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * (a + δ) i) :=
            (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl).symm
        _ = ∑ a : ι → ZMod 2, -z2Spin (∑ i : ι, u i * a i) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hsum : (∑ i : ι, u i * (a + δ) i) = (∑ i : ι, u i * a i) + 1 := by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
              rw [Finset.sum_eq_single i₀]
              · simp [δ, hui]
              · intro i _ hi; simp [δ, Pi.single_eq_of_ne hi]
              · intro hm; exact absurd (Finset.mem_univ i₀) hm
            rw [hsum, z2Spin_add, z2Spin_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- **Exact High-Temperature Dual-Cocycle Expansion on `T²(Lx, Ly)`:**
summing over spins projects onto closed 1-cycles `ker d₀ᵀ ≃ ker d₁`. -/
theorem Z_Ising_dual_cocycle_expansion (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (A : C1 Lx Ly) :
    Z_Ising Lx Ly β A =
      (2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
        ∑ C : LinearMap.ker (d1 Lx Ly),
          z2Spin (dot1 Lx Ly A (hodge1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1 := by
  unfold Z_Ising
  have hprod : ∀ σ : C0 Lx Ly,
      ∏ e : E2 Lx Ly, Real.exp (β * z2Spin (d0 Lx Ly σ e + A e)) =
        (Real.cosh β) ^ (2 * (Lx * Ly)) *
          ∑ γ : C1 Lx Ly, (Real.tanh β) ^ hammingWeight γ *
            z2Spin (dot1 Lx Ly γ A) * z2Spin (dot0 Lx Ly (d0T Lx Ly γ) σ) := fun σ => by
    simp_rw [exp_z2Spin_char_2d]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_E2, Fintype.prod_sum]
    congr 1; refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, ← z2Spin_sum]
    have hdot : (∑ e : E2 Lx Ly, γ e * (d0 Lx Ly σ e + A e)) =
        dot1 Lx Ly γ A + dot0 Lx Ly (d0T Lx Ly γ) σ := by
      have h1 : (∑ e : E2 Lx Ly, γ e * (d0 Lx Ly σ e + A e)) =
          dot1 Lx Ly γ (d0 Lx Ly σ) + dot1 Lx Ly γ A := by
        simp [dot1, mul_add, Finset.sum_add_distrib]
      rw [h1, dot1_comm Lx Ly γ (d0 Lx Ly σ), dot1_d0, dot0_comm Lx Ly σ (d0T Lx Ly γ), add_comm]
    rw [hdot, z2Spin_add]; change _ = (Real.tanh β) ^ hammingWeight γ * _ * _
    unfold hammingWeight; ring
  simp_rw [hprod, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ γ : C1 Lx Ly,
      (∑ σ : C0 Lx Ly, (Real.tanh β) ^ hammingWeight γ * z2Spin (dot1 Lx Ly γ A) *
          z2Spin (dot0 Lx Ly (d0T Lx Ly γ) σ)) =
        if d0T Lx Ly γ = 0 then
          (2 : ℝ) ^ (Lx * Ly) * (z2Spin (dot1 Lx Ly γ A) * (Real.tanh β) ^ hammingWeight γ)
        else 0 := fun γ => by
    rw [← Finset.mul_sum]
    change _ * (∑ σ : C0 Lx Ly, z2Spin (∑ v : V2 Lx Ly, d0T Lx Ly γ v * σ v)) = _
    rw [sum_z2Spin_dot0 (d0T Lx Ly γ), card_V2]; split_ifs <;> ring
  simp_rw [hinner]; rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hbij :
      (∑ γ ∈ Finset.univ.filter (fun γ : C1 Lx Ly => d0T Lx Ly γ = 0),
          z2Spin (dot1 Lx Ly γ A) * (Real.tanh β) ^ hammingWeight γ) =
        ∑ C : LinearMap.ker (d1 Lx Ly),
          z2Spin (dot1 Lx Ly A (hodge1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1 := by
    have h1 : (∑ γ ∈ Finset.univ.filter (fun γ : C1 Lx Ly => d0T Lx Ly γ = 0),
          z2Spin (dot1 Lx Ly γ A) * (Real.tanh β) ^ hammingWeight γ) =
        ∑ γ : LinearMap.ker (d0T Lx Ly),
          z2Spin (dot1 Lx Ly γ.1 A) * (Real.tanh β) ^ hammingWeight γ.1 := by
      refine Finset.sum_bij (fun γ hγ => ⟨γ, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hγ).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) ?_ (fun _ _ => rfl)
      intro γ _; exact ⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp γ.2⟩, rfl⟩
    rw [h1]
    refine Fintype.sum_equiv (hodge1KerEquiv Lx Ly).toEquiv _ _ fun γ => ?_
    change z2Spin (dot1 Lx Ly γ.1 A) * (Real.tanh β) ^ hammingWeight γ.1 =
      z2Spin (dot1 Lx Ly A (hodge1 Lx Ly (hodge1 Lx Ly γ.1))) *
        (Real.tanh β) ^ hammingWeight (hodge1 Lx Ly γ.1)
    rw [hodge1_involutive, dot1_comm, hammingWeight_hodge1]
  rw [hbij]; ring

/-! ### 3. Exact 2D Kramers–Wannier 0-Form Gauging Self-Duality -/

private lemma sum_z2Spin_t2Pairing (x : H1T2) :
    ∑ a : H1T2, z2Spin (t2Pairing a x) = if x = 0 then 4 else 0 := by
  rcases x with ⟨x₁, x₂⟩
  rw [Fintype.sum_prod_type]
  simp only [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases z2_cases x₁ with rfl | rfl <;> rcases z2_cases x₂ with rfl | rfl <;>
    (simp [t2Pairing, z2Spin, show (1 : ZMod 2) + 1 = 0 by decide]; try norm_num)

private lemma sum_coset_eq_half_spin_sum (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (B : C1 Lx Ly) (hB : d1 Lx Ly B = 0) (f : C1 Lx Ly → ℝ) :
    (∑ C : LinearMap.ker (d1 Lx Ly), if period1 Lx Ly C.1 = period1 Lx Ly B then f C.1 else 0) =
      (1 / 2 : ℝ) * ∑ σ : C0 Lx Ly, f (d0 Lx Ly σ + B) := by
  let φ : C0 Lx Ly → LinearMap.ker (d1 Lx Ly) := fun σ =>
    ⟨d0 Lx Ly σ + B, by
      rw [LinearMap.mem_ker, map_add, hB, add_zero]
      exact congrFun (congrArg DFunLike.coe (d1_comp_d0 Lx Ly)) σ⟩
  have hfib : (∑ σ : C0 Lx Ly, f (d0 Lx Ly σ + B)) =
      ∑ C : LinearMap.ker (d1 Lx Ly), ∑ σ ∈ Finset.univ.filter (fun σ : C0 Lx Ly => φ σ = C), f C.1 := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (C0 Lx Ly))) (g := φ) (f := fun σ => f (φ σ).1)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun σ hσ => by
      rw [(Finset.mem_filter.mp hσ).2]
  have hcard_fib : ∀ C : LinearMap.ker (d1 Lx Ly),
      (∑ σ ∈ Finset.univ.filter (fun σ : C0 Lx Ly => φ σ = C), f C.1) =
        2 * (if period1 Lx Ly C.1 = period1 Lx Ly B then f C.1 else 0) := fun C => by
    by_cases hC : period1 Lx Ly C.1 = period1 Lx Ly B
    · rw [if_pos hC, Finset.sum_const, nsmul_eq_mul]
      have hd : d1 Lx Ly (C.1 + B) = 0 := by rw [map_add, LinearMap.mem_ker.mp C.2, hB, add_zero]
      have hp : period1 Lx Ly (C.1 + B) = 0 := by
        rw [map_add, hC]; ext <;> exact CharTwo.add_self_eq_zero _
      rcases ker_d1_eq_d0_of_period1_zero Lx Ly (C.1 + B) hd hp with ⟨σ₀, hσ₀⟩
      have hφσ₀ : φ σ₀ = C := Subtype.ext (by
        change d0 Lx Ly σ₀ + B = C.1; rw [hσ₀, add_assoc, z2fun_add_self, add_zero])
      have hcard : (Finset.univ.filter (fun σ : C0 Lx Ly => φ σ = C)).card = 2 := by
        calc (Finset.univ.filter (fun σ : C0 Lx Ly => φ σ = C)).card
            = Fintype.card (LinearMap.ker (d0 Lx Ly)) := by
              refine Finset.card_bij (fun σ hσ => ⟨σ + σ₀, ?_⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => add_right_cancel (congrArg Subtype.val h)) ?_
              · rw [LinearMap.mem_ker, map_add]
                have hEq : d0 Lx Ly σ + B = d0 Lx Ly σ₀ + B :=
                  congrArg Subtype.val ((Finset.mem_filter.mp hσ).2.trans hφσ₀.symm)
                rw [add_right_cancel hEq, z2fun_add_self]
              · intro k _
                refine ⟨k.1 + σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, Subtype.ext ?_⟩
                · change d0 Lx Ly (k.1 + σ₀) + B = C.1
                  rw [map_add, LinearMap.mem_ker.mp k.2, zero_add]; exact congrArg Subtype.val hφσ₀
                · change k.1 + σ₀ + σ₀ = k.1; rw [add_assoc, z2fun_add_self, add_zero]
          _ = Nat.card (LinearMap.ker (d0 Lx Ly)) := Fintype.card_eq_nat_card
          _ = 2 := card_ker_d0 Lx Ly
      rw [hcard]; norm_cast
    · rw [if_neg hC, mul_zero]
      have hempty : Finset.univ.filter (fun σ : C0 Lx Ly => φ σ = C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro σ _ hφσ; apply hC
        have hEq : d0 Lx Ly σ + B = C.1 := congrArg Subtype.val hφσ
        rw [← hEq, map_add, period1_d0, zero_add]
      rw [hempty, Finset.sum_empty]
  rw [hfib]; simp_rw [hcard_fib, ← Finset.mul_sum]; ring

private lemma tanh_pow_hammingWeight_2d (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    {β : ℝ} (hβ : 0 < β) (F : C1 Lx Ly) :
    (Real.tanh β) ^ hammingWeight F =
      Real.exp (-dualBeta β * (2 * (Lx * Ly))) *
        ∏ e : E2 Lx Ly, Real.exp (dualBeta β * z2Spin (F e)) := by
  have hexp_card : Real.exp (-dualBeta β * (2 * (Lx * Ly))) =
      ∏ _e : E2 Lx Ly, Real.exp (-dualBeta β) := by
    rw [Finset.prod_const, Finset.card_univ, card_E2, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hprod_tanh : (Real.tanh β) ^ hammingWeight F =
      ∏ e : E2 Lx Ly, (if F e = 1 then Real.tanh β else 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]
  rw [hexp_card, ← Finset.prod_mul_distrib, hprod_tanh]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  rcases z2_cases (F e) with h | h
  · simp [h, z2Spin_zero]
  · simp only [h, ↓reduceIte, z2Spin_one]
    have harg : -dualBeta β + dualBeta β * -1 = -2 * dualBeta β := by ring
    rw [harg, exp_neg_two_mul_dualBeta hβ]

/-- **Exact 2D Kramers–Wannier 0-Form Gauging Self-Duality on `T²(Lx, Ly)`:**
for EVERY `Lx, Ly ≥ 1` (in particular `Lx, Ly ≥ 2`), EVERY `β > 0`, and EVERY background class
`B ∈ H¹(T²; ℤ₂)`, gauging the 0-form `ℤ₂` symmetry with the exact Poincaré pairing `t2Pairing`
maps `Z_Ising_H1 β` to `Z_Ising_H1 (dualBeta β)` with exact prefactor `(sinh(2β))^(Lx * Ly)`. -/
theorem kramers_wannier_2d_torus_duality (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    {β : ℝ} (hβ : 0 < β) (B : H1T2) :
    (1 / 2 : ℝ) * ∑ A : H1T2, z2Spin (t2Pairing A B) * Z_Ising_H1 Lx Ly β A =
      (Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Ising_H1 Lx Ly (dualBeta β) B := by
  have hexp : ∀ A : H1T2,
      Z_Ising_H1 Lx Ly β A = (2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
        ∑ C : LinearMap.ker (d1 Lx Ly),
          z2Spin (t2Pairing A (period1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1 := fun A => by
    rw [Z_Ising_H1_eq_canon, Z_Ising_dual_cocycle_expansion]; congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 2
    have hp := h1QuotPairing_eq_t2Pairing Lx Ly
      (mkH1 Lx Ly (canon1 Lx Ly A) (d1_canon1 Lx Ly A))
      (mkH1 Lx Ly C.1 (LinearMap.mem_ker.mp C.2))
    have he1 : h1QuotEquiv Lx Ly (mkH1 Lx Ly (canon1 Lx Ly A) (d1_canon1 Lx Ly A)) = A :=
      period1_canon1 Lx Ly A
    have he2 : h1QuotEquiv Lx Ly (mkH1 Lx Ly C.1 (LinearMap.mem_ker.mp C.2)) = period1 Lx Ly C.1 := rfl
    rw [h1QuotPairing_mk, he1, he2] at hp; exact hp
  simp_rw [hexp, mul_left_comm (z2Spin _) ((2 : ℝ) ^ _ * _), ← Finset.mul_sum]
  have hswap : (∑ A : H1T2, z2Spin (t2Pairing A B) *
      ∑ C : LinearMap.ker (d1 Lx Ly),
        z2Spin (t2Pairing A (period1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1) =
    ∑ C : LinearMap.ker (d1 Lx Ly), ∑ A : H1T2, z2Spin (t2Pairing A B) *
      (z2Spin (t2Pairing A (period1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ C : LinearMap.ker (d1 Lx Ly),
      (∑ A : H1T2, z2Spin (t2Pairing A B) *
          (z2Spin (t2Pairing A (period1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1)) =
        4 * (if period1 Lx Ly C.1 = B then (Real.tanh β) ^ hammingWeight C.1 else 0) := fun C => by
    have hrew : ∀ A : H1T2,
        z2Spin (t2Pairing A B) *
          (z2Spin (t2Pairing A (period1 Lx Ly C.1)) * (Real.tanh β) ^ hammingWeight C.1) =
        z2Spin (t2Pairing A (period1 Lx Ly C.1 + B)) * (Real.tanh β) ^ hammingWeight C.1 := fun A => by
      rw [t2Pairing_add_right, z2Spin_add]; ring
    simp_rw [hrew, ← Finset.sum_mul, sum_z2Spin_t2Pairing]
    have hzero : period1 Lx Ly C.1 + B = 0 ↔ period1 Lx Ly C.1 = B := by
      constructor
      · intro h; ext
        · have h1 : (period1 Lx Ly C.1).1 + B.1 = 0 := congrArg Prod.fst h
          calc (period1 Lx Ly C.1).1 = ((period1 Lx Ly C.1).1 + B.1) + B.1 := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = B.1 := by rw [h1, zero_add]
        · have h2 : (period1 Lx Ly C.1).2 + B.2 = 0 := congrArg Prod.snd h
          calc (period1 Lx Ly C.1).2 = ((period1 Lx Ly C.1).2 + B.2) + B.2 := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = B.2 := by rw [h2, zero_add]
      · rintro rfl; ext <;> exact CharTwo.add_self_eq_zero _
    by_cases hC : period1 Lx Ly C.1 = B
    · rw [if_pos (hzero.mpr hC), if_pos hC]
    · rw [if_neg (mt hzero.mp hC), if_neg hC]; ring
  rw [Finset.sum_congr rfl (fun C _ => hinner C), ← Finset.mul_sum]
  have hperB : period1 Lx Ly (canon1 Lx Ly B) = B := period1_canon1 Lx Ly B
  have hcoset := sum_coset_eq_half_spin_sum Lx Ly (canon1 Lx Ly B) (d1_canon1 Lx Ly B)
    (fun F => (Real.tanh β) ^ hammingWeight F)
  rw [hperB] at hcoset; rw [hcoset]
  simp_rw [tanh_pow_hammingWeight_2d Lx Ly hβ, ← Finset.mul_sum]
  rw [Z_Ising_H1_eq_canon]; unfold Z_Ising
  set S_dual := ∑ σ : C0 Lx Ly,
    ∏ e : E2 Lx Ly, Real.exp (dualBeta β * z2Spin (d0 Lx Ly σ e + canon1 Lx Ly B e))
  have hpair : 2 * (Real.cosh β * Real.exp (-dualBeta β)) ^ 2 = Real.sinh (2 * β) := by
    have hsq : Real.exp (-dualBeta β) ^ 2 = Real.tanh β := by
      rw [sq, ← Real.exp_add]
      have : -dualBeta β + -dualBeta β = -2 * dualBeta β := by ring
      rw [this, exp_neg_two_mul_dualBeta hβ]
    rw [mul_pow, hsq, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    have hcn : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
    field_simp [hcn]
  have hcomb : (2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
      Real.exp (-dualBeta β * (2 * (Lx * Ly))) = (Real.sinh (2 * β)) ^ (Lx * Ly) := by
    have hexp_pow : Real.exp (-dualBeta β * (2 * (Lx * Ly))) =
        (Real.exp (-dualBeta β)) ^ (2 * (Lx * Ly)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
          Real.exp (-dualBeta β * (2 * (Lx * Ly)))
        = (2 : ℝ) ^ (Lx * Ly) * ((Real.cosh β * Real.exp (-dualBeta β)) ^ (2 * (Lx * Ly))) := by
            rw [hexp_pow, mul_assoc, ← mul_pow]
      _ = (2 : ℝ) ^ (Lx * Ly) * (((Real.cosh β * Real.exp (-dualBeta β)) ^ 2) ^ (Lx * Ly)) := by
            congr 1; rw [pow_mul]
      _ = (2 * (Real.cosh β * Real.exp (-dualBeta β)) ^ 2) ^ (Lx * Ly) := by rw [← mul_pow]
      _ = (Real.sinh (2 * β)) ^ (Lx * Ly) := by rw [hpair]
  calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
        (4 * (1 / 2 * (Real.exp (-dualBeta β * (2 * (Lx * Ly))) * S_dual))))
      = ((2 : ℝ) ^ (Lx * Ly) * (Real.cosh β) ^ (2 * (Lx * Ly)) *
        Real.exp (-dualBeta β * (2 * (Lx * Ly)))) * S_dual := by ring
    _ = (Real.sinh (2 * β)) ^ (Lx * Ly) * S_dual := by rw [hcomb]

/-- Quotient-form 2D Kramers–Wannier 0-form gauging self-duality on `H¹(T²; ℤ₂)`. -/
theorem kramers_wannier_2d_quot_duality (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    {β : ℝ} (hβ : 0 < β) (B : H1Quot Lx Ly) :
    (1 / 2 : ℝ) * ∑ A : H1Quot Lx Ly,
        z2Spin (h1QuotPairing Lx Ly A B) * Z_Ising_Quot Lx Ly β A =
      (Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Ising_Quot Lx Ly (dualBeta β) B := by
  have h := kramers_wannier_2d_torus_duality Lx Ly hβ (h1QuotEquiv Lx Ly B)
  have hrhs : Z_Ising_H1 Lx Ly (dualBeta β) (h1QuotEquiv Lx Ly B) =
      Z_Ising_Quot Lx Ly (dualBeta β) B := by simp [Z_Ising_H1]
  rw [hrhs] at h; rw [← h]; congr 1
  refine Fintype.sum_equiv (h1QuotEquiv Lx Ly).toEquiv _ _ fun A => ?_
  rw [h1QuotPairing_eq_t2Pairing]; simp [Z_Ising_H1]

/-- **Exact Critical Self-Duality at `β_c = (1/2) log(1 + √2)`:**
`Z_Ising_H1 β_c` is an exact eigenvector with eigenvalue `1` of the 2D 0-form gauging transform. -/
theorem kramers_wannier_2d_self_dual_critical (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (B : H1T2) :
    (1 / 2 : ℝ) * ∑ A : H1T2, z2Spin (t2Pairing A B) * Z_Ising_H1 Lx Ly betaCrit A =
      Z_Ising_H1 Lx Ly betaCrit B := by
  have h := kramers_wannier_2d_torus_duality Lx Ly betaCrit_pos B
  rwa [sinh_two_mul_betaCrit, one_pow, one_mul, dualBeta_betaCrit] at h

end EverythingIsALie.LatticeGauge.Ising2DDuality
