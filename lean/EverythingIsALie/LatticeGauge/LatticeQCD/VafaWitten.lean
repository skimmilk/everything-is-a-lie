/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.MatthewsSalam
import EverythingIsALie.LatticeGauge.LatticeQCD.HoppingDecay

/-!
# Vafa–Witten / Weingarten Pion Positivity & Exact Meson Dominance via Fermionic Wick's Theorem

Connects the exact Grassmann–Berezin calculus (`GrassmannMatthewsSalam.lean`) to the 4D gauged
Wilson Dirac operator (`WilsonDiracAlgebra4D.lean`, `WilsonFermionsHoppingDecay.lean`) for
two-flavor (`u, d`) and single-flavor (`u`) Lattice QCD:

1. **Exact `N_f = 2` Grassmann–Matthews–Salam Determinant Positivity:**
   In `Grassmann (2 * n + 2 * n)` (`n = |Site4D L × Fin 4 × Fin N|`), proves
   `berezinInt (gExp (-twoFlavorWilsonAction U κ)) = ((det D_W(U, κ)).re ^ 2 : ℂ)`, which is
   real and nonnegative for all `κ ∈ ℝ` and strictly positive for all `|κ| < 1/8`.
2. **Exact Fermionic Wick Contraction for Charged & Neutral Meson Bilinears:**
   - Using `fermionicExpect_wick_one` on the `u` and `d` factors independently, proves
     `⟨(ū Γ₁ d)(x) (d̄ Γ₂ u)(y)⟩_U = -Tr((Γ₁ ⊗ I_N) S_U(x, y) (Γ₂ ⊗ I_N) S_U(y, x))`.
   - Using `fermionicExpect_wick_two`, proves the exact single-flavor (`η'`-type) formula with both
     disconnected and connected quark-loop contractions:
     `⟨(ū Γ₁ u)(x) (ū Γ₂ u)(y)⟩_U = Tr((Γ₁ ⊗ I_N) S_U(x, x)) Tr((Γ₂ ⊗ I_N) S_U(y, y)) - C_{Γ₁, Γ₂}(U; x, y)`.
3. **Vafa–Witten / Weingarten Pion Positivity & Exact Meson Dominance:**
   - Pointwise in `U` and after integrating over the strictly positive `N_f = 2` `SU(N)` Lattice QCD
     gauge+Grassmann measure (`|κ| < 1/8`), the Grassmann-integrated pseudoscalar (pion) correlator
     `⟨(ū (iγ₅) d)(x) (d̄ (iγ₅) u)(y)⟩` is real and nonnegative (`‖S_U(x, y)‖_F² ≥ 0`).
   - For every unitary Dirac matrix `Γ₁, Γ₂` (`Γ₁ᴴ Γ₁ = 1`, `Γ₂ᴴ Γ₂ = 1`, explicitly verified for
     scalar `1`, pseudoscalar `γ₅`, vector `γ_μ`, axial-vector `γ₅ γ_μ`, and tensor `i γ_μ γ_ν`),
     `‖⟨(ū Γ₁ d)(x) (d̄ Γ₂ u)(y)⟩_{QCD}‖ ≤ ⟨(ū (iγ₅) d)(x) (d̄ (iγ₅) u)(y)⟩_{QCD}.re`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Finite-Index Wilson Dirac Operator & Two-Flavor Grassmann Setup -/

section GrassmannSetup

variable (L : Fin 4 → ℕ) (N : ℕ)

/-- Total single-flavor fermion mode count `|Site4D L × Fin 4 × Fin N|`. -/
def fermionCard : ℕ := Fintype.card (FermionIdx L N)

/-- Canonical bijection `Fin (fermionCard L N) ≃ FermionIdx L N`. -/
def fermionEquiv : Fin (fermionCard L N) ≃ FermionIdx L N :=
  (Fintype.equivFin (FermionIdx L N)).symm

/-- Reindexed 4D gauged Wilson Dirac matrix on `Fin (fermionCard L N)`. -/
def wilsonDiracFin {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    Matrix (Fin (fermionCard L N)) (Fin (fermionCard L N)) ℂ :=
  (wilsonDirac U κ).submatrix (fermionEquiv L N) (fermionEquiv L N)

theorem wilsonDiracFin_det {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    (wilsonDiracFin U κ).det = (wilsonDirac U κ).det :=
  Matrix.det_submatrix_equiv_self (fermionEquiv L N) (wilsonDirac U κ)

theorem wilsonDiracFin_det_ne_zero {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L)
    {κ : ℝ} (hκ : |κ| < 1 / 8) : (wilsonDiracFin U κ).det ≠ 0 := by
  rw [wilsonDiracFin_det]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ))

theorem wilsonDiracFin_inv_eq {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L)
    {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (wilsonDiracFin U κ)⁻¹ = (wilsonDirac U κ)⁻¹.submatrix (fermionEquiv L N) (fermionEquiv L N) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)
  refine Matrix.inv_eq_right_inv ?_
  rw [wilsonDiracFin, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv (wilsonDirac U κ) hu]
  ext i j
  simp [Matrix.one_apply, (fermionEquiv L N).injective.eq_iff]

/-- Single-flavor Grassmann Wilson action `∑_{i, j} (D_W)_{ij} ψ̄_i ψ_j` in `Grassmann (2 * n)`. -/
def singleFlavorWilsonAction {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    Grassmann (2 * fermionCard L N) :=
  fermionAction (wilsonDiracFin U κ)

/-- Two-flavor (`u, d`) Grassmann generators in `Grassmann (2 * n + 2 * n)`. -/
def uBar (i : FermionIdx L N) : Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  embedL (n := 2 * fermionCard L N) (psiBar ((fermionEquiv L N).symm i))

def uField (i : FermionIdx L N) : Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  embedL (n := 2 * fermionCard L N) (psi ((fermionEquiv L N).symm i))

def dBar (i : FermionIdx L N) : Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  embedR (m := 2 * fermionCard L N) (psiBar ((fermionEquiv L N).symm i))

def dField (i : FermionIdx L N) : Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  embedR (m := 2 * fermionCard L N) (psi ((fermionEquiv L N).symm i))

/-- Two-flavor (`N_f = 2`) Grassmann Wilson action `ū D_W(U, κ) u + d̄ D_W(U, κ) d`. -/
def twoFlavorWilsonAction {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  embedL (n := 2 * fermionCard L N) (singleFlavorWilsonAction U κ) +
    embedR (m := 2 * fermionCard L N) (singleFlavorWilsonAction U κ)

/-- Exact exponential factorization `gExp(-S_{u, d}) = embedL(gExp(-S_u)) * embedR(gExp(-S_d))`. -/
theorem gExp_neg_twoFlavorWilsonAction {L : Fin 4 → ℕ} {N : ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    gExp (-twoFlavorWilsonAction U κ) =
      embedL (n := 2 * fermionCard L N) (gExp (-singleFlavorWilsonAction U κ)) *
        embedR (m := 2 * fermionCard L N) (gExp (-singleFlavorWilsonAction U κ)) := by
  have hS0 : (-singleFlavorWilsonAction U κ) ∅ = 0 := by
    simp [singleFlavorWilsonAction, fermionAction_apply_empty]
  have hL0 : embedL (n := 2 * fermionCard L N) (-singleFlavorWilsonAction U κ) ∅ = 0 := by
    simp [singleFlavorWilsonAction, fermionAction, psiBar, psi, map_neg, map_sum, map_smul,
      map_mul, embedL_gen, mul_apply_empty (gen_apply_empty _)]
  have hR0 : embedR (m := 2 * fermionCard L N) (-singleFlavorWilsonAction U κ) ∅ = 0 := by
    simp [singleFlavorWilsonAction, fermionAction, psiBar, psi, map_neg, map_sum, map_smul,
      map_mul, embedR_gen, mul_apply_empty (gen_apply_empty _)]
  have hLeven : IsEven (embedL (n := 2 * fermionCard L N) (-singleFlavorWilsonAction U κ)) := by
    simp only [singleFlavorWilsonAction, fermionAction, map_neg, map_sum, map_smul, map_mul,
      psiBar, psi, embedL_gen]
    exact (IsEven.sum fun i _ => IsEven.sum fun j _ => (isEven_gen_mul_gen _ _).smul _).neg
  rw [twoFlavorWilsonAction, neg_add, ← map_neg embedL, ← map_neg embedR,
    gExp_add hL0 hR0 (hLeven.mul_comm _),
    map_gExp (Nat.le_add_right _ _) embedL hS0,
    map_gExp (Nat.le_add_left _ _) embedR hS0]

/-- **Exact `N_f = 2` Grassmann–Matthews–Salam Determinant Identity & Positivity:**
`∫ exp(-ū D_W(U, κ) u - d̄ D_W(U, κ) d) = ((det D_W(U, κ)).re ^ 2 : ℂ)` for ALL `κ ∈ ℝ`,
which is real and nonnegative everywhere, and strictly positive for all `|κ| < 1/8`. -/
theorem berezinInt_twoFlavor_wilson_eq_det_sq {L : Fin 4 → ℕ} {N : ℕ}
    (U : SUNConfig4D N L) (κ : ℝ) :
    berezinInt (gExp (-twoFlavorWilsonAction U κ)) = (((wilsonDirac U κ).det.re ^ 2 : ℝ) : ℂ) := by
  rw [gExp_neg_twoFlavorWilsonAction, berezinInt_embedL_mul_embedR, singleFlavorWilsonAction,
    berezinInt_exp_neg_fermionAction, wilsonDiracFin_det]
  have hsq : (-1 : ℂ) ^ fermionCard L N * (-1 : ℂ) ^ fermionCard L N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    ((-1 : ℂ) ^ fermionCard L N * (wilsonDirac U κ).det) *
        ((-1 : ℂ) ^ fermionCard L N * (wilsonDirac U κ).det)
        = ((-1 : ℂ) ^ fermionCard L N * (-1 : ℂ) ^ fermionCard L N) *
            ((wilsonDirac U κ).det * (wilsonDirac U κ).det) := by ring
    _ = (wilsonDirac U κ).det * (wilsonDirac U κ).det := by rw [hsq, one_mul]
    _ = (((wilsonDirac U κ).det.re ^ 2 : ℝ) : ℂ) := by
          conv_lhs => rw [wilsonDirac_det_eq_ofReal]
          push_cast; ring

theorem berezinInt_twoFlavor_wilson_nonneg {L : Fin 4 → ℕ} {N : ℕ}
    (U : SUNConfig4D N L) (κ : ℝ) :
    (berezinInt (gExp (-twoFlavorWilsonAction U κ))).im = 0 ∧
      0 ≤ (berezinInt (gExp (-twoFlavorWilsonAction U κ))).re := by
  rw [berezinInt_twoFlavor_wilson_eq_det_sq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

theorem berezinInt_twoFlavor_wilson_pos {L : Fin 4 → ℕ} {N : ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    0 < (berezinInt (gExp (-twoFlavorWilsonAction U κ))).re := by
  rw [berezinInt_twoFlavor_wilson_eq_det_sq, Complex.ofReal_re]
  exact wilsonDirac_two_flavor_det_pos U hκ

theorem berezinInt_twoFlavor_wilson_ne_zero {L : Fin 4 → ℕ} {N : ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    berezinInt (gExp (-twoFlavorWilsonAction U κ)) ≠ 0 := by
  rw [berezinInt_twoFlavor_wilson_eq_det_sq]
  exact Complex.ofReal_ne_zero.mpr (wilsonDirac_two_flavor_det_pos U hκ).ne'

end GrassmannSetup

/-! ### 2. Charged & Neutral Meson Bilinears and Exact Fermionic Wick Contractions -/

section WickMesons

variable {L : Fin 4 → ℕ} {N : ℕ}

/-- Charged isovector quark bilinear `M_Γ(x) = ∑_{α, β, a} Γ_{αβ} ū(x, α, a) d(x, β, a)`. -/
def chargedMesonOp (Γ : Matrix (Fin 4) (Fin 4) ℂ) (x : Site4D L) :
    Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, Γ α β • (uBar L N (x, α, a) * dField L N (x, β, a))

/-- Conjugate charged quark bilinear `M̄_Γ(y) = ∑_{γ, δ, b} Γ_{γδ} d̄(y, γ, b) u(y, δ, b)`. -/
def chargedMesonBarOp (Γ : Matrix (Fin 4) (Fin 4) ℂ) (y : Site4D L) :
    Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ b : Fin N, Γ γ δ • (dBar L N (y, γ, b) * uField L N (y, δ, b))

/-- Euclidean pseudoscalar (charged pion) operators `P(x) = ū(x) (i γ₅) d(x)` and
`P̄(y) = d̄(y) (i γ₅) u(y)`. -/
def chargedPionOp (x : Site4D L) :
    Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  chargedMesonOp (Complex.I • γ5E) x

def chargedPionBarOp (y : Site4D L) :
    Grassmann (2 * fermionCard L N + 2 * fermionCard L N) :=
  chargedMesonBarOp (Complex.I • γ5E) y

/-- Normalized two-flavor Grassmann expectation at fixed gauge field `U`. -/
def twoFlavorFermionicExpect (U : SUNConfig4D N L) (κ : ℝ)
    (O : Grassmann (2 * fermionCard L N + 2 * fermionCard L N)) : ℂ :=
  berezinInt (O * gExp (-twoFlavorWilsonAction U κ)) /
    berezinInt (gExp (-twoFlavorWilsonAction U κ))

private lemma embedL_isEven_of_isEven {m n : ℕ} {a : Grassmann m} (ha : IsEven a) :
    IsEven (embedL (n := n) a) := by
  intro U' hU'; conv_lhs => rw [eq_sum_monomial a]
  rw [map_sum, sum_apply]; refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSc : Odd S.card; · simp [ha S hSc]
  · rw [map_smul, smul_apply]
    have hLmono : embedL (n := n) (monomial S) = monomial (S.map (Fin.castAddEmb n)) := by
      rw [embedL, evalOdd_monomial]
      have hmap : (S.sort (· ≤ ·)).map (fun i => gen (Fin.castAdd n i)) = ((S.sort (· ≤ ·)).map (Fin.castAdd n)).map gen := by
        rw [List.map_map]; rfl
      have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
        ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      have hlt : ((S.sort (· ≤ ·)).map (Fin.castAdd n)).Pairwise (· < ·) :=
        List.pairwise_map.mpr (hSlt.imp fun h => h)
      rw [hmap, list_prod_gen_of_pairwise_lt _ hlt]
      congr 1; ext x; simp
    rw [hLmono, monomial_apply]
    simp [show U' ≠ S.map (Fin.castAddEmb n) from fun hEq => hSc (by rw [← Finset.card_map (Fin.castAddEmb n), ← hEq]; exact hU')]

private lemma isEven_gExp_neg_action (U : SUNConfig4D N L) (κ : ℝ) :
    IsEven (gExp (-singleFlavorWilsonAction U κ)) := by
  have hS : IsEven (-singleFlavorWilsonAction U κ) := (isEven_fermionAction _).neg
  have hpow : ∀ k : ℕ, IsEven ((-singleFlavorWilsonAction U κ) ^ k) := fun k => by
    induction k with
    | zero => exact isEven_one
    | succ k ih =>
      rw [pow_succ]; intro U' hU'; rw [mul_apply]; refine Finset.sum_eq_zero fun S hSmem => ?_
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hSmem)
      rcases Nat.even_or_odd S.card with hSe | hSo
      · simp [hS (U' \ S) (by rcases hU' with ⟨m, hm⟩; rcases hSe with ⟨j, hj⟩; exact ⟨m - j, by omega⟩)]
      · simp [ih S hSo]
  exact IsEven.sum fun k _ => (hpow k).smul _

private lemma mesonCorrelator_eq_sum (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (U : SUNConfig4D N L) (κ : ℝ) (x y : Site4D L) :
    mesonCorrelator Γ₁ Γ₂ U κ x y =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ b : Fin N,
        (Γ₁ α β * Γ₂ γ δ) * ((wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, b) *
          (wilsonDirac U κ)⁻¹ (y, δ, b) (x, α, a)) := by
  simp only [mesonCorrelator, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, spinColorMat, quarkPropBlock, siteBlock]
  have hinner : ∀ (α : Fin 4) (a : Fin N) (δ : Fin 4) (b : Fin N),
      (∑ γ : Fin 4, ∑ c : Fin N,
        (∑ β : Fin 4, ∑ d : Fin N, (if a = d then Γ₁ α β else 0) * (wilsonDirac U κ)⁻¹ (x, β, d) (y, γ, c)) *
          (if c = b then Γ₂ γ δ else 0)) * (wilsonDirac U κ)⁻¹ (y, δ, b) (x, α, a) =
      ∑ β : Fin 4, ∑ γ : Fin 4,
        (Γ₁ α β * Γ₂ γ δ) * ((wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, b) * (wilsonDirac U κ)⁻¹ (y, δ, b) (x, α, a)) :=
    fun α a δ b => by
      have h1 : ∀ (γ : Fin 4) (c : Fin N), (∑ β : Fin 4, ∑ d : Fin N,
          (if a = d then Γ₁ α β else 0) * (wilsonDirac U κ)⁻¹ (x, β, d) (y, γ, c)) =
          ∑ β : Fin 4, Γ₁ α β * (wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, c) := fun γ c =>
        Finset.sum_congr rfl fun β _ => by
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun d _ hda => by simp [Ne.symm hda]]; simp
      simp_rw [h1]
      have h2 : (∑ γ : Fin 4, ∑ c : Fin N, (∑ β : Fin 4, Γ₁ α β * (wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, c)) *
          (if c = b then Γ₂ γ δ else 0)) = ∑ γ : Fin 4, (∑ β : Fin 4, Γ₁ α β * (wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, b)) * Γ₂ γ δ :=
        Finset.sum_congr rfl fun γ _ => by
          rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ hcb => by simp [hcb]]; simp
      rw [h2, Finset.sum_mul]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun α _ => ?_
  trans ∑ a : Fin N, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ b : Fin N,
      (Γ₁ α β * Γ₂ γ δ) * ((wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, b) * (wilsonDirac U κ)⁻¹ (y, δ, b) (x, α, a))
  · refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ δ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ b : Fin N,
        (Γ₁ α β * Γ₂ γ δ) * ((wilsonDirac U κ)⁻¹ (x, β, a) (y, γ, b) * (wilsonDirac U κ)⁻¹ (y, δ, b) (x, α, a))
    · refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
  · rw [Finset.sum_comm]

/-- **Exact Fermionic Wick Contraction for Two-Flavor Charged Mesons:**
For every `|κ| < 1/8`, every gauge field `U`, every `4 × 4` Dirac matrices `Γ₁, Γ₂`, and sites `x, y`:
`⟨(ū Γ₁ d)(x) (d̄ Γ₂ u)(y)⟩_U = -mesonCorrelator Γ₁ Γ₂ U κ x y`. -/
theorem twoFlavorFermionicExpect_meson (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    twoFlavorFermionicExpect U κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y) =
      -mesonCorrelator Γ₁ Γ₂ U κ x y := by
  set n := fermionCard L N
  set e := fermionEquiv L N
  have hMdet : (wilsonDiracFin U κ).det ≠ 0 := wilsonDiracFin_det_ne_zero U hκ
  have hLeven : IsEven (embedL (n := 2 * n) (gExp (-singleFlavorWilsonAction U κ))) :=
    embedL_isEven_of_isEven (isEven_gExp_neg_action U κ)
  have hterm : ∀ (i j k l : FermionIdx L N),
      berezinInt ((uBar L N i * dField L N j) * (dBar L N k * uField L N l) * gExp (-twoFlavorWilsonAction U κ)) /
        berezinInt (gExp (-twoFlavorWilsonAction U κ)) = -((wilsonDirac U κ)⁻¹ j k * (wilsonDirac U κ)⁻¹ l i) :=
    fun i j k l => by
      have hdj_dk_even : IsEven (dField L N j * dBar L N k) := by
        simp only [dField, dBar, psi, psiBar, embedR_gen]; exact isEven_gen_mul_gen _ _
      have hprod_eq : (uBar L N i * dField L N j) * (dBar L N k * uField L N l) =
          -(embedL (n := 2 * n) (psi (e.symm l) * psiBar (e.symm i)) *
            embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k))) := by
        calc (uBar L N i * dField L N j) * (dBar L N k * uField L N l)
            = (uBar L N i * uField L N l) * (dField L N j * dBar L N k) := by
                rw [mul_assoc (uBar L N i), ← mul_assoc (dField L N j), hdj_dk_even.mul_comm]; simp [mul_assoc]
          _ = embedL (n := 2 * n) (psiBar (e.symm i) * psi (e.symm l)) *
                embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k)) := by simp [uBar, uField, dBar, dField, e, n, map_mul]
          _ = _ := by rw [psi_mul_psiBar_eq_neg (e.symm l) (e.symm i), map_neg, neg_mul, neg_neg]
      rw [hprod_eq, gExp_neg_twoFlavorWilsonAction, neg_mul, map_neg]
      have hrearr : embedL (n := 2 * n) (psi (e.symm l) * psiBar (e.symm i)) *
          embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k)) *
          (embedL (n := 2 * n) (gExp (-singleFlavorWilsonAction U κ)) * embedR (m := 2 * n) (gExp (-singleFlavorWilsonAction U κ))) =
          embedL (n := 2 * n) (psi (e.symm l) * psiBar (e.symm i) * gExp (-singleFlavorWilsonAction U κ)) *
          embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k) * gExp (-singleFlavorWilsonAction U κ)) := by
        calc _ = embedL (n := 2 * n) (psi (e.symm l) * psiBar (e.symm i)) *
              ((embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k)) *
                embedL (n := 2 * n) (gExp (-singleFlavorWilsonAction U κ))) * embedR (m := 2 * n) (gExp (-singleFlavorWilsonAction U κ))) := by simp [mul_assoc]
          _ = embedL (n := 2 * n) (psi (e.symm l) * psiBar (e.symm i)) *
              ((embedL (n := 2 * n) (gExp (-singleFlavorWilsonAction U κ)) *
                embedR (m := 2 * n) (psi (e.symm j) * psiBar (e.symm k))) * embedR (m := 2 * n) (gExp (-singleFlavorWilsonAction U κ))) := by rw [hLeven.mul_comm]
          _ = _ := by simp [map_mul, mul_assoc]
      rw [hrearr, berezinInt_embedL_mul_embedR, berezinInt_embedL_mul_embedR, neg_div, mul_div_mul_comm,
        singleFlavorWilsonAction, fermionicExpect_wick_one (wilsonDiracFin U κ) hMdet (e.symm l) (e.symm i),
        fermionicExpect_wick_one (wilsonDiracFin U κ) hMdet (e.symm j) (e.symm k), wilsonDiracFin_inv_eq U hκ]
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, e]; ring
  have hexp : chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ b : Fin N,
        (Γ₁ α β * Γ₂ γ δ) • ((uBar L N (x, α, a) * dField L N (x, β, a)) *
          (dBar L N (y, γ, b) * uField L N (y, δ, b))) := by
    unfold chargedMesonOp chargedMesonBarOp
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  unfold twoFlavorFermionicExpect
  rw [hexp]
  simp_rw [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_div, smul_eq_mul,
    mul_div_assoc, hterm]
  rw [mesonCorrelator_eq_sum]
  simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- **Exact Pointwise Grassmann-Integrated Pion Positivity (`P(x) = ū(x) (i γ₅) d(x)`):**
`⟨P(x) P̄(y)⟩_U = ‖S_U(x, y)‖_F² ≥ 0` (real and nonnegative at every gauge field `U`). -/
theorem twoFlavorFermionicExpect_pion (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (x y : Site4D L) :
    twoFlavorFermionicExpect U κ (chargedPionOp x * chargedPionBarOp y) =
      ((frobNormSq (quarkPropBlock U κ x y) : ℝ) : ℂ) := by
  rw [chargedPionOp, chargedPionBarOp, twoFlavorFermionicExpect_meson _ _ U hκ x y]
  have hI : mesonCorrelator (Complex.I • γ5E) (Complex.I • γ5E) U κ x y =
      -pionCorrelator U κ x y := by
    unfold pionCorrelator mesonCorrelator
    have hsm : spinColorMat (Complex.I • γ5E) N = Complex.I • spinColorMat γ5E N := by
      ext ⟨α, a⟩ ⟨β, b⟩; simp only [spinColorMat, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.neg_mul, Matrix.trace_neg]
  rw [hI, neg_neg, pionCorrelator_eq_frobNormSq U hκ x y]

/-- Equivalent `γ₅` form without `i`: `-⟨(ū γ₅ d)(x) (d̄ γ₅ u)(y)⟩_U = ‖S_U(x, y)‖_F² ≥ 0`. -/
theorem neg_twoFlavorFermionicExpect_gamma5 (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (x y : Site4D L) :
    -(twoFlavorFermionicExpect U κ (chargedMesonOp γ5E x * chargedMesonBarOp γ5E y)) =
      ((frobNormSq (quarkPropBlock U κ x y) : ℝ) : ℂ) := by
  rw [twoFlavorFermionicExpect_meson γ5E γ5E U hκ x y, neg_neg]
  exact pionCorrelator_eq_frobNormSq U hκ x y

/-- **Pointwise Vafa–Witten / Weingarten Pion-Dominance Inequality (Grassmann Wick Form):**
For every unitary `4 × 4` Dirac matrices `Γ₁, Γ₂` (`Γ₁ᴴ Γ₁ = 1`, `Γ₂ᴴ Γ₂ = 1`),
`‖⟨(ū Γ₁ d)(x) (d̄ Γ₂ u)(y)⟩_U‖ ≤ ⟨(ū (iγ₅) d)(x) (d̄ (iγ₅) u)(y)⟩_U.re` at every `U`. -/
theorem norm_twoFlavorFermionicExpect_meson_le_pion {Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΓ₁ : Γ₁ᴴ * Γ₁ = 1) (hΓ₂ : Γ₂ᴴ * Γ₂ = 1)
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    ‖twoFlavorFermionicExpect U κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y)‖ ≤
      (twoFlavorFermionicExpect U κ (chargedPionOp x * chargedPionBarOp y)).re := by
  rw [twoFlavorFermionicExpect_meson Γ₁ Γ₂ U hκ x y, norm_neg,
    twoFlavorFermionicExpect_pion U hκ x y, Complex.ofReal_re,
    ← pionCorrelator_re_eq_frobNormSq U hκ x y]
  exact norm_mesonCorrelator_le_pion hΓ₁ hΓ₂ U hκ x y

/-- Single-flavor neutral quark bilinear `N_Γ(x) = ∑_{α, β, a} Γ_{αβ} ψ̄(x, α, a) ψ(x, β, a)`. -/
def neutralMesonOp (Γ : Matrix (Fin 4) (Fin 4) ℂ) (x : Site4D L) :
    Grassmann (2 * fermionCard L N) :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N,
    Γ α β • (psiBar ((fermionEquiv L N).symm (x, α, a)) *
      psi ((fermionEquiv L N).symm (x, β, a)))

/-- Normalized single-flavor Grassmann expectation at fixed gauge field `U`. -/
def singleFlavorFermionicExpect (U : SUNConfig4D N L) (κ : ℝ)
    (O : Grassmann (2 * fermionCard L N)) : ℂ :=
  berezinInt (O * gExp (-singleFlavorWilsonAction U κ)) /
    berezinInt (gExp (-singleFlavorWilsonAction U κ))

/-- **Exact Single-Flavor (`η'`-type) Wick Formula via `fermionicExpect_wick_two`:**
Contains both the disconnected quark-loop product and the connected meson diagram:
`⟨(ū Γ₁ u)(x) (ū Γ₂ u)(y)⟩_U = Tr((Γ₁ ⊗ I) S_U(x, x)) * Tr((Γ₂ ⊗ I) S_U(y, y)) - C_{Γ₁, Γ₂}(U; x, y)`. -/
theorem singleFlavorFermionicExpect_meson (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    singleFlavorFermionicExpect U κ (neutralMesonOp Γ₁ x * neutralMesonOp Γ₂ y) =
      (spinColorMat Γ₁ N * quarkPropBlock U κ x x).trace *
        (spinColorMat Γ₂ N * quarkPropBlock U κ y y).trace -
      mesonCorrelator Γ₁ Γ₂ U κ x y := by
  have hMdet : (wilsonDiracFin U κ).det ≠ 0 := wilsonDiracFin_det_ne_zero U hκ
  have hterm : ∀ (i₁ j₁ i₂ j₂ : FermionIdx L N),
      berezinInt ((psiBar ((fermionEquiv L N).symm i₁) * psi ((fermionEquiv L N).symm j₁)) *
          (psiBar ((fermionEquiv L N).symm i₂) * psi ((fermionEquiv L N).symm j₂)) * gExp (-singleFlavorWilsonAction U κ)) /
        berezinInt (gExp (-singleFlavorWilsonAction U κ)) =
        (wilsonDirac U κ)⁻¹ j₁ i₁ * (wilsonDirac U κ)⁻¹ j₂ i₂ - (wilsonDirac U κ)⁻¹ j₁ i₂ * (wilsonDirac U κ)⁻¹ j₂ i₁ :=
    fun i₁ j₁ i₂ j₂ => by
      have hswap : (psiBar ((fermionEquiv L N).symm i₁) * psi ((fermionEquiv L N).symm j₁)) *
          (psiBar ((fermionEquiv L N).symm i₂) * psi ((fermionEquiv L N).symm j₂)) =
          (psi ((fermionEquiv L N).symm j₁) * psiBar ((fermionEquiv L N).symm i₁)) *
            (psi ((fermionEquiv L N).symm j₂) * psiBar ((fermionEquiv L N).symm i₂)) := by
        rw [psi_mul_psiBar_eq_neg, psi_mul_psiBar_eq_neg, neg_mul_neg]
      rw [hswap, singleFlavorWilsonAction, fermionicExpect_wick_two (wilsonDiracFin U κ) hMdet, wilsonDiracFin_inv_eq U hκ]
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  unfold singleFlavorFermionicExpect neutralMesonOp; simp_rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    Finset.sum_div, smul_eq_mul, mul_div_assoc, hterm, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have htr : ∀ (Γ : Matrix (Fin 4) (Fin 4) ℂ) (z : Site4D L),
        (spinColorMat Γ N * quarkPropBlock U κ z z).trace =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, Γ α β * (wilsonDirac U κ)⁻¹ (z, β, a) (z, α, a) := fun Γ z => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, spinColorMat, quarkPropBlock, siteBlock]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun c _ hca => by simp [Ne.symm hca]]; simp
    rw [htr Γ₁ x, htr Γ₂ y]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [mesonCorrelator_eq_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end WickMesons

/-! ### 3. Full Gauge+Grassmann Integrated `N_f = 2` Lattice QCD Vafa–Witten / Weingarten Theorems -/

section FullQCDVafaWitten

variable {L : Fin 4 → ℕ}

/-- Full coupled gauge+Grassmann `N_f = 2` Lattice QCD partition function:
`Z_{QCD, 2} = ∫ dμ(U) exp(β S_W(U)) ∫ dū du dd̄ dd exp(-ū D_W u - d̄ D_W d)`. -/
def qcdTwoFlavorGrassmannZ (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) : ℂ :=
  ∫ U, (wilsonBoltzmannSUN_4D N β U : ℂ) * berezinInt (gExp (-twoFlavorWilsonAction U κ))
    ∂(suNConfigMeasure4D N L)

/-- Full coupled gauge+Grassmann `N_f = 2` Lattice QCD expectation of any Grassmann observable `O`. -/
def qcdTwoFlavorGrassmannExpect (N : ℕ) {L : Fin 4 → ℕ} (β κ : ℝ)
    (O : Grassmann (2 * fermionCard L N + 2 * fermionCard L N)) : ℂ :=
  (∫ U, (wilsonBoltzmannSUN_4D N β U : ℂ) * berezinInt (O * gExp (-twoFlavorWilsonAction U κ))
      ∂(suNConfigMeasure4D N L)) /
    qcdTwoFlavorGrassmannZ N L β κ

/-- Exact identification of the coupled gauge+Grassmann `N_f = 2` partition function with `qcdPartitionFn`. -/
theorem qcdTwoFlavorGrassmannZ_eq (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) :
    qcdTwoFlavorGrassmannZ N L β κ = (qcdPartitionFn N L β κ 1 : ℂ) := by
  unfold qcdTwoFlavorGrassmannZ qcdPartitionFn
  have hEq : (fun U : SUNConfig4D N L =>
      (wilsonBoltzmannSUN_4D N β U : ℂ) * berezinInt (gExp (-twoFlavorWilsonAction U κ))) =
      fun U => (qcdBoltzmannWeight N β κ 1 U : ℂ) := funext fun U => by
    rw [berezinInt_twoFlavor_wilson_eq_det_sq, qcdBoltzmannWeight, pow_one, Complex.ofReal_mul]
  rw [hEq]
  exact integral_ofReal (𝕜 := ℂ)

/-- Exact gauge-integrated Grassmann expectation of any charged meson correlator. -/
theorem qcdTwoFlavorGrassmannExpect_meson_eq (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) (x y : Site4D L) :
    qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y) =
      -(∫ U, (qcdBoltzmannWeight N β κ 1 U : ℂ) * mesonCorrelator Γ₁ Γ₂ U κ x y
          ∂(suNConfigMeasure4D N L)) /
        (qcdPartitionFn N L β κ 1 : ℂ) := by
  unfold qcdTwoFlavorGrassmannExpect
  rw [qcdTwoFlavorGrassmannZ_eq]
  congr 1
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hZne := berezinInt_twoFlavor_wilson_ne_zero U hκ
  have hWick := twoFlavorFermionicExpect_meson Γ₁ Γ₂ U hκ x y
  unfold twoFlavorFermionicExpect at hWick
  have hnum : berezinInt ((chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y) *
      gExp (-twoFlavorWilsonAction U κ)) =
      -mesonCorrelator Γ₁ Γ₂ U κ x y * berezinInt (gExp (-twoFlavorWilsonAction U κ)) :=
    (div_eq_iff hZne).mp hWick
  rw [hnum, berezinInt_twoFlavor_wilson_eq_det_sq, qcdBoltzmannWeight, pow_one, Complex.ofReal_mul]
  ring

/-- **Exact Full Gauge+Grassmann `N_f = 2` Pion Positivity:**
The full gauge+Grassmann pion two-point correlator equals `qcdExpect ... (pionCorrelator).re`,
has zero imaginary part, and is nonnegative for all `β ∈ ℝ`, `|κ| < 1/8`, and all `x, y`. -/
theorem qcdTwoFlavorGrassmannExpect_pion_eq_and_nonneg (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (x y : Site4D L) :
    qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y) =
      (qcdExpect N β κ 1 (fun U => (pionCorrelator U κ x y).re) : ℂ) ∧
    (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).im = 0 ∧
    0 ≤ (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re := by
  have hEq : qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y) =
      (qcdExpect N β κ 1 (fun U => (pionCorrelator U κ x y).re) : ℂ) := by
    unfold qcdTwoFlavorGrassmannExpect qcdExpect
    rw [qcdTwoFlavorGrassmannZ_eq, Complex.ofReal_div]
    congr 1
    trans ∫ U, ((qcdBoltzmannWeight N β κ 1 U * (pionCorrelator U κ x y).re : ℝ) : ℂ)
        ∂(suNConfigMeasure4D N L)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      have hZne := berezinInt_twoFlavor_wilson_ne_zero U hκ
      have hWick := twoFlavorFermionicExpect_pion U hκ x y
      unfold twoFlavorFermionicExpect at hWick
      have hnum : berezinInt ((chargedPionOp x * chargedPionBarOp y) *
          gExp (-twoFlavorWilsonAction U κ)) =
          ((frobNormSq (quarkPropBlock U κ x y) : ℝ) : ℂ) *
            berezinInt (gExp (-twoFlavorWilsonAction U κ)) := (div_eq_iff hZne).mp hWick
      rw [hnum, berezinInt_twoFlavor_wilson_eq_det_sq, qcdBoltzmannWeight, pow_one,
        pionCorrelator_re_eq_frobNormSq U hκ x y]
      push_cast; ring
    · exact integral_ofReal (𝕜 := ℂ)
  have hnn : 0 ≤ qcdExpect N β κ 1 (fun U => (pionCorrelator U κ x y).re) :=
    qcdExpect_ge_of_ge N β hκ 1 (Complex.continuous_re.comp (continuous_mesonCorrelator γ5E γ5E hκ x y))
      fun U => by
        change 0 ≤ (pionCorrelator U κ x y).re
        rw [pionCorrelator_re_eq_frobNormSq U hκ x y]
        exact frobNormSq_nonneg _
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, rfl, hnn⟩

/-- **Flagship Theorem: Exact Vafa–Witten / Weingarten Pion-Dominance Inequality in Full
Two-Flavor Grassmann Lattice QCD:**
For every gauge rank `N`, box `L`, coupling `β ∈ ℝ`, `|κ| < 1/8`, sites `x, y`, and EVERY
unitary Dirac matrices `Γ₁, Γ₂` (`Γ₁ᴴ Γ₁ = 1`, `Γ₂ᴴ Γ₂ = 1`):
`‖⟨(ū Γ₁ d)(x) (d̄ Γ₂ u)(y)⟩_{QCD}‖ ≤ ⟨(ū (iγ₅) d)(x) (d̄ (iγ₅) u)(y)⟩_{QCD}.re ≤ (4N/(1-8|κ|)²) (8|κ|)^{2 dist1 x y}`. -/
theorem vafa_witten_weingarten_pion_dominance (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    {Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ} (hΓ₁ : Γ₁ᴴ * Γ₁ = 1) (hΓ₂ : Γ₂ᴴ * Γ₂ = 1)
    (x y : Site4D L) :
    ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y)‖ ≤
      (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re ∧
    (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re ≤
      (4 * (N : ℝ) / (1 - 8 * |κ|) ^ 2) * (8 * |κ|) ^ (2 * dist1 x y) := by
  have hZpos := qcdPartitionFn_pos N L β hκ 1
  have hpi := qcdTwoFlavorGrassmannExpect_pion_eq_and_nonneg N β hκ x y
  have hdom : ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y)‖ ≤
      qcdExpect N β κ 1 (fun U => (pionCorrelator U κ x y).re) := by
    rw [qcdTwoFlavorGrassmannExpect_meson_eq N β hκ Γ₁ Γ₂ x y, norm_div, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos, qcdExpect]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have hcontM : Continuous (fun U : SUNConfig4D N L =>
        (qcdBoltzmannWeight N β κ 1 U : ℂ) * mesonCorrelator Γ₁ Γ₂ U κ x y) :=
      (Complex.continuous_ofReal.comp (continuous_qcdBoltzmannWeight N β κ 1)).mul
        (continuous_mesonCorrelator Γ₁ Γ₂ hκ x y)
    have hcontP : Continuous (fun U : SUNConfig4D N L =>
        qcdBoltzmannWeight N β κ 1 U * (pionCorrelator U κ x y).re) :=
      (continuous_qcdBoltzmannWeight N β κ 1).mul
        (Complex.continuous_re.comp (continuous_mesonCorrelator γ5E γ5E hκ x y))
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (integrable_of_continuous_compact hcontM.norm)
      (integrable_of_continuous_compact hcontP) fun U => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (qcdBoltzmannWeight_pos N β hκ 1 U)]
    exact mul_le_mul_of_nonneg_left (norm_mesonCorrelator_le_pion hΓ₁ hΓ₂ U hκ x y)
      (qcdBoltzmannWeight_pos N β hκ 1 U).le
  have hdec : qcdExpect N β κ 1 (fun U => (pionCorrelator U κ x y).re) ≤
      (4 * (N : ℝ) / (1 - 8 * |κ|) ^ 2) * (8 * |κ|) ^ (2 * dist1 x y) :=
    qcdExpect_le_of_le N β hκ 1
      (Complex.continuous_re.comp (continuous_mesonCorrelator γ5E γ5E hκ x y)) fun U => by
        change (pionCorrelator U κ x y).re ≤ _
        rw [pionCorrelator_re_eq_frobNormSq U hκ x y]
        exact quarkPropBlock_frobNormSq_le U hκ x y
  rw [hpi.1, Complex.ofReal_re]
  exact ⟨hdom, hdec⟩

/-- Explicit unitarity verification for all five standard 4D Dirac meson channels:
scalar `1`, pseudoscalar `γ₅`, vector `γ_μ`, axial-vector `γ₅ γ_μ`, and tensor `i γ_μ γ_ν`. -/
theorem dirac_meson_channels_unitary (μ ν : Fin 4) :
    (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * 1 = 1 ∧
    γ5Eᴴ * γ5E = 1 ∧
    (γE μ)ᴴ * γE μ = 1 ∧
    (γ5E * γE μ)ᴴ * (γ5E * γE μ) = 1 ∧
    (Complex.I • (γE μ * γE ν))ᴴ * (Complex.I • (γE μ * γE ν)) = 1 := by
  refine ⟨by simp, by rw [γ5E_conjTranspose, γ5E_sq], by rw [γE_conjTranspose, γE_sq], ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, γE_conjTranspose, γ5E_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc γ5E γ5E, γ5E_sq, Matrix.one_mul, γE_sq]
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
      γE_conjTranspose, γE_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (γE μ) (γE μ),
      γE_sq, Matrix.one_mul, γE_sq]

/-- Concrete corollary: scalar (`a₀`), vector (`ρ`), axial-vector (`a₁`), and tensor (`b₁`)
Grassmann-integrated two-flavor meson correlators are ALL dominated by the pion correlator. -/
theorem vafa_witten_standard_channels_dominated (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (μ ν : Fin 4) (x y : Site4D L) :
    let Cpi := (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re
    0 ≤ Cpi ∧
    ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp 1 x * chargedMesonBarOp 1 y)‖ ≤ Cpi ∧
    ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp (γE μ) x * chargedMesonBarOp (γE μ) y)‖ ≤ Cpi ∧
    ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp (γ5E * γE μ) x * chargedMesonBarOp (γ5E * γE μ) y)‖ ≤ Cpi ∧
    ‖qcdTwoFlavorGrassmannExpect N β κ
      (chargedMesonOp (Complex.I • (γE μ * γE ν)) x *
        chargedMesonBarOp (Complex.I • (γE μ * γE ν)) y)‖ ≤ Cpi := by
  have hu := dirac_meson_channels_unitary μ ν
  exact ⟨(qcdTwoFlavorGrassmannExpect_pion_eq_and_nonneg N β hκ x y).2.2,
    (vafa_witten_weingarten_pion_dominance N β hκ hu.1 hu.1 x y).1,
    (vafa_witten_weingarten_pion_dominance N β hκ hu.2.2.1 hu.2.2.1 x y).1,
    (vafa_witten_weingarten_pion_dominance N β hκ hu.2.2.2.1 hu.2.2.2.1 x y).1,
    (vafa_witten_weingarten_pion_dominance N β hκ hu.2.2.2.2 hu.2.2.2.2 x y).1⟩

end FullQCDVafaWitten

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
