/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Phi42DClusterOS
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Infinite-Volume 2D Lattice Large-Bare-Mass `φ⁴` OS Hilbert Space, Transfer Operator, and Mass Gap

Constructs the Osterwalder–Schrader physical Hilbert space, self-adjoint contraction transfer
operator, unconditional spectral mass gap, and unique vacuum for the infinite-volume 2D lattice
`φ⁴` model in the explicit lattice large-bare-mass / small-hopping regime `IsSmallHopping2D a lam β`
(`0 < a`, `0 < lam`, `0 ≤ β`, `4 * β < a`, valid for arbitrary quartic coupling `lam > 0`):

1. **Positive-Time Lattice Algebra & OS Bilinear Form (`PosLatPoly`, `phi4LatOSBilin`):**
   defines the positive-time lattice polynomial algebra, proves symmetry, OS reflection
   positivity, and time-shift symmetry of `phi4LatOSBilin`, and establishes the discrete iterated
   Cauchy–Schwarz prefactor-elimination bound `bilin_iter_bound`.
2. **OS Hilbert Space & Transfer Operator (`Phi4LatOSHilbert`, `phi4LatOSVacuum`,
   `phi4LatTransferCLM`):**
   completes the pre-Hilbert quotient with unit vacuum `‖Ω‖ = 1` and lifts the unit time shift to
   a self-adjoint contraction `T : Phi4LatOSHilbert h →L[ℝ] Phi4LatOSHilbert h` (`‖T‖ ≤ 1`,
   `⟪T u, v⟫ = ⟪u, T v⟫`, `T Ω = Ω`).
3. **Unconditional Lattice Spectral Mass Gap & Unique Vacuum (`phi4_2d_lattice_small_hopping_mass_gap`,
   `phi4_2d_lattice_small_hopping_mass_gap_exp`, `phi4_2d_lattice_small_hopping_unique_vacuum`):**
   proves `‖(T ^ n) u‖ ≤ (4 * β / a) ^ n * ‖u‖ = exp (-μ * n) * ‖u‖` for every `u ∈ (ℝ ∙ Ω)ᗮ`
   with explicit strictly positive mass gap `μ = -Real.log (4 * β / a) > 0`, and unique vacuum
   `(T ^ n) u = u ↔ u ∈ ℝ ∙ Ω` for every `n ≥ 1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Positive-Time Lattice Polynomial Algebra and OS Bilinear Form -/

/-- Positive-time lattice site `(t, s) ∈ ℕ × ℤ`, embedded into `ℤ × ℤ` as `((t : ℤ), s)`. -/
abbrev PosLatSite := ℕ × ℤ

/-- Finitely supported multi-index on positive-time lattice sites `ℕ × ℤ`. -/
abbrev PosLatMultiIdx := PosLatSite →₀ ℕ

/-- Positive-time lattice polynomial algebra (finite real linear combinations of monomials). -/
abbrev PosLatPoly := PosLatMultiIdx →₀ ℝ

/-- Canonical embedding `ℕ × ℤ ↪ ℤ × ℤ` into the nonnegative-time half-lattice. -/
def embedPosLat (p : PosLatSite) : ℤ × ℤ := ((p.1 : ℤ), p.2)

theorem embedPosLat_injective : Function.Injective embedPosLat := fun p q h => by
  rcases p with ⟨t₁, s₁⟩; rcases q with ⟨t₂, s₂⟩
  simp only [embedPosLat, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2

/-- Pushforward of a positive-time multi-index to `LatMultiIdx`. -/
def posLatToLat (α : PosLatMultiIdx) : LatMultiIdx := α.mapDomain embedPosLat

/-- Constant polynomial `1 ∈ PosLatPoly`. -/
def posLatOne : PosLatPoly := Finsupp.single (0 : PosLatMultiIdx) 1

/-- Positive-time site shift `(t, s) ↦ (t + n, s)` for `n : ℕ`. -/
def posLatSiteShift (n : ℕ) (p : PosLatSite) : PosLatSite := (p.1 + n, p.2)

theorem posLatSiteShift_injective (n : ℕ) : Function.Injective (posLatSiteShift n) := fun p q h => by
  rcases p with ⟨t₁, s₁⟩; rcases q with ⟨t₂, s₂⟩
  simp only [posLatSiteShift, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2

/-- Positive-time multi-index shift `τ_n α` pushing every site `(t, s)` to `(t + n, s)`. -/
def posLatIdxShift (n : ℕ) (α : PosLatMultiIdx) : PosLatMultiIdx :=
  α.mapDomain (posLatSiteShift n)

/-- Linear time-shift operator `τ_n : PosLatPoly →ₗ[ℝ] PosLatPoly`. -/
def posLatTimeShift (n : ℕ) : PosLatPoly →ₗ[ℝ] PosLatPoly :=
  Finsupp.lmapDomain ℝ ℝ (posLatIdxShift n)

theorem posLatToLat_zero : posLatToLat 0 = 0 := Finsupp.mapDomain_zero

theorem posLatToLat_support_nonneg (α : PosLatMultiIdx) {u : ℤ × ℤ} (hu : u ∈ (posLatToLat α).support) :
    0 ≤ u.1 := by
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨p, _, rfl⟩
  exact Int.natCast_nonneg p.1

theorem posLatToLat_idxShift (n : ℕ) (α : PosLatMultiIdx) :
    posLatToLat (posLatIdxShift n α) = (posLatToLat α).mapDomain (latTranslateEquiv ((n : ℤ), 0)) := by
  unfold posLatToLat posLatIdxShift
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; ext ⟨t, s⟩ <;> simp [embedPosLat, posLatSiteShift, latTranslateEquiv]

theorem posLatToLat_deg (α : PosLatMultiIdx) : latMultiDeg (posLatToLat α) = α.sum fun _ k => k := by
  unfold latMultiDeg posLatToLat
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem posLatTimeShift_zero : posLatTimeShift 0 = LinearMap.id := by
  refine LinearMap.ext fun P => ?_
  have hid : posLatIdxShift 0 = id := by
    ext γ p; unfold posLatIdxShift
    have h0 : posLatSiteShift 0 = id := by ext ⟨t, s⟩ <;> simp [posLatSiteShift]
    rw [h0, Finsupp.mapDomain_id]; rfl
  simp [posLatTimeShift, hid]

theorem posLatTimeShift_add (m n : ℕ) :
    posLatTimeShift (m + n) = (posLatTimeShift m).comp (posLatTimeShift n) := by
  refine LinearMap.ext fun P => ?_
  have hcomp : posLatIdxShift (m + n) = posLatIdxShift m ∘ posLatIdxShift n := by
    ext γ p; unfold posLatIdxShift; rw [Function.comp_apply, ← Finsupp.mapDomain_comp]
    congr 2; ext ⟨t, s⟩ <;> simp [posLatSiteShift]; omega
  simp [posLatTimeShift, hcomp, Finsupp.mapDomain_comp]

theorem posLatTimeShift_one (n : ℕ) : posLatTimeShift n posLatOne = posLatOne := by
  simp [posLatTimeShift, posLatOne, posLatIdxShift]

/-- Infinite-volume lattice OS bilinear form `B(P, Q) = ∑_{α, γ} P α · Q γ · S^∞(θ α + γ)`. -/
def phi4LatOSBilinFun (a lam β : ℝ) (P Q : PosLatPoly) : ℝ :=
  P.sum fun α w₁ => Q.sum fun γ w₂ =>
    w₁ * w₂ * phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat γ)

/-- `phi4LatOSBilinFun` packaged as a `LinearMap.BilinForm ℝ PosLatPoly`. -/
def phi4LatOSBilin (a lam β : ℝ) : LinearMap.BilinForm ℝ PosLatPoly :=
  LinearMap.mk₂ ℝ (phi4LatOSBilinFun a lam β)
    (fun P₁ P₂ Q => by
      unfold phi4LatOSBilinFun
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun α b₁ b₂ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by ring)])
    (fun c P Q => by
      unfold phi4LatOSBilinFun
      rw [Finsupp.sum_smul_index' (fun _ => by simp)]; simp only [smul_eq_mul]
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun α _ => by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun γ _ => by ring)
    (fun P Q₁ Q₂ => by
      unfold phi4LatOSBilinFun; rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun α _ =>
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring))
    (fun c P Q => by
      unfold phi4LatOSBilinFun; simp only [smul_eq_mul]; rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun α _ => by
        rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
        exact Finsupp.sum_congr fun γ _ => by simp only [smul_eq_mul]; ring)

theorem phi4LatOSBilin_apply (a lam β : ℝ) (P Q : PosLatPoly) :
    phi4LatOSBilin a lam β P Q = phi4LatOSBilinFun a lam β P Q := rfl

theorem phi4LatOSBilin_one {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    phi4LatOSBilin a lam β posLatOne posLatOne = 1 := by
  simp [phi4LatOSBilin_apply, phi4LatOSBilinFun, posLatOne, posLatToLat_zero, phi4LatSchwinger_zero h]

theorem phi4LatOSBilin_isSymm {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    (phi4LatOSBilin a lam β).IsSymm :=
  ⟨fun P Q => by
    simp only [phi4LatOSBilin_apply, phi4LatOSBilinFun]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun γ _ => Finsupp.sum_congr fun α _ => ?_
    have hr := phi4LatSchwinger_reflect h ((posLatToLat γ).mapDomain latReflect + posLatToLat α)
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
      show latReflect ∘ latReflect = id from funext latReflectEquiv.left_inv,
      Finsupp.mapDomain_id, add_comm] at hr
    rw [hr]; ring⟩

theorem phi4LatOSBilin_pos {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (P : PosLatPoly) :
    0 ≤ phi4LatOSBilin a lam β P P := by
  let Q : LatMultiIdx →₀ ℝ := P.mapDomain posLatToLat
  have hQ_supp : ∀ α ∈ Q.support, ∀ u ∈ α.support, 0 ≤ u.1 := fun α hα u hu => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hα) with ⟨β₀, _, rfl⟩
    exact posLatToLat_support_nonneg β₀ hu
  have hQ_eq : Q.sum (fun α w₁ => Q.sum fun γ w₂ => w₁ * w₂ *
      phi4LatSchwinger a lam β (α.mapDomain latReflect + γ)) = phi4LatOSBilin a lam β P P := by
    simp only [phi4LatOSBilin_apply, phi4LatOSBilinFun]
    have h1 : (P.mapDomain posLatToLat).sum (fun α w₁ => Q.sum fun γ w₂ => w₁ * w₂ *
        phi4LatSchwinger a lam β (α.mapDomain latReflect + γ)) =
        P.sum (fun α w₁ => Q.sum fun γ w₂ => w₁ * w₂ *
          phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + γ)) :=
      Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by
        unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    change (P.mapDomain posLatToLat).sum _ = _; rw [h1]
    refine Finsupp.sum_congr fun α _ => ?_
    exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)
  rw [← hQ_eq]; exact phi4LatSchwinger_os_pos h Q hQ_supp

private lemma phi4LatSchwinger_shift_reflect {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (n : ℕ)
    (α γ : PosLatMultiIdx) :
    phi4LatSchwinger a lam β ((posLatToLat (posLatIdxShift n α)).mapDomain latReflect + posLatToLat γ) =
      phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift n γ)) := by
  rw [posLatToLat_idxShift, posLatToLat_idxShift]
  have hfn : ((latTranslateEquiv ((n : ℤ), 0) : ℤ × ℤ → ℤ × ℤ) ∘ latReflect ∘
      (latTranslateEquiv ((n : ℤ), 0) : ℤ × ℤ → ℤ × ℤ)) = latReflect := by
    funext ⟨t, s⟩; simp [latTranslateEquiv, latReflect]; omega
  have hcancel : (((posLatToLat α).mapDomain (latTranslateEquiv ((n : ℤ), 0))).mapDomain latReflect).mapDomain
      (latTranslateEquiv ((n : ℤ), 0)) = (posLatToLat α).mapDomain latReflect := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (fun f => (posLatToLat α).mapDomain f) hfn
  have ht := phi4LatSchwinger_translate h ((n : ℤ), 0)
    (((posLatToLat α).mapDomain (latTranslateEquiv ((n : ℤ), 0))).mapDomain latReflect + posLatToLat γ)
  rw [Finsupp.mapDomain_add, hcancel] at ht; exact ht.symm

theorem phi4LatOSBilin_timeShift_symm {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (n : ℕ)
    (P Q : PosLatPoly) :
    phi4LatOSBilin a lam β (posLatTimeShift n P) Q =
      phi4LatOSBilin a lam β P (posLatTimeShift n Q) := by
  simp only [phi4LatOSBilin_apply, phi4LatOSBilinFun, posLatTimeShift, Finsupp.lmapDomain_apply]
  have hL : (P.mapDomain (posLatIdxShift n)).sum (fun α w₁ => Q.sum fun γ w₂ => w₁ * w₂ *
      phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat γ)) =
      P.sum (fun α w₁ => Q.sum fun γ w₂ => w₁ * w₂ *
        phi4LatSchwinger a lam β ((posLatToLat (posLatIdxShift n α)).mapDomain latReflect + posLatToLat γ)) :=
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by
      unfold Finsupp.sum; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
  rw [hL]; refine Finsupp.sum_congr fun α _ => ?_
  have hR : (Q.mapDomain (posLatIdxShift n)).sum (fun γ w₂ => P α * w₂ *
      phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat γ)) =
      Q.sum (fun γ w₂ => P α * w₂ *
        phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift n γ))) :=
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)
  rw [hR]; exact Finsupp.sum_congr fun γ _ => by rw [phi4LatSchwinger_shift_reflect h n α γ]

/-! ### 2. Discrete Iterated Cauchy–Schwarz and Contraction Bound -/

/-- **Discrete Pre-Hilbert Iterated Cauchy–Schwarz Bound (`bilin_iter_bound`):**
for a symmetric positive semidefinite bilinear form `B` and symmetric semigroup `τ : ℕ → V →ₗ[ℝ] V`,
if `|B x (τ m x)| ≤ C * r ^ m` for all `m : ℕ` (`0 ≤ C`, `0 ≤ r`), then
`B (τ n x) (τ n x) ≤ r ^ (2 * n) * B x x` for all `n : ℕ`, with NO prefactor `C`. -/
private lemma bilin_iter_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (hPos : ∀ x, 0 ≤ B x x)
    (τ : ℕ → V →ₗ[ℝ] V) (hτ0 : ∀ x, τ 0 x = x) (hτAdd : ∀ m n x, τ (m + n) x = τ m (τ n x))
    (hτSymm : ∀ n x y, B (τ n x) y = B x (τ n y))
    {x : V} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hdec : ∀ m : ℕ, |B x (τ m x)| ≤ C * r ^ m) (n : ℕ) :
    B (τ n x) (τ n x) ≤ r ^ (2 * n) * B x x := by
  have hCS : ∀ y z : V, (B y z) ^ 2 ≤ B y y * B z z := fun y z => by
    have h1 := abs_real_inner_le_norm (osPreHilbertMk B hSymm hPos y) (osPreHilbertMk B hSymm hPos z)
    have h2 : |B y z| ^ 2 ≤ (Real.sqrt (B y y) * Real.sqrt (B z z)) ^ 2 := by
      rw [osPreHilbert_norm_mk, osPreHilbert_norm_mk] at h1
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (hPos y), Real.sq_sqrt (hPos z)] at h2
  have hdiag : ∀ m : ℕ, B (τ m x) (τ m x) = B x (τ (2 * m) x) := fun m => by
    rw [hτSymm m x (τ m x), ← hτAdd m m x, two_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hτ0]
  rcases hr.eq_or_lt with rfl | hrPos
  · have hle := (le_abs_self (B x (τ (2 * n) x))).trans (hdec (2 * n))
    rw [zero_pow (by omega : 2 * n ≠ 0), mul_zero] at hle
    rw [zero_pow (by omega : 2 * n ≠ 0), zero_mul, hdiag]; exact hle
  rcases (hPos x).eq_or_lt with hB0 | hBPos
  · have hsq : (B x (τ (2 * n) x)) ^ 2 ≤ 0 := by
      have := hCS x (τ (2 * n) x); rw [← hB0, zero_mul] at this; exact this
    have h0 : B x (τ (2 * n) x) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    rw [hdiag, h0, ← hB0, mul_zero]
  by_contra hlt; push Not at hlt
  have hBnPos : 0 < B (τ n x) (τ n x) := lt_trans (mul_pos (pow_pos hrPos _) hBPos) hlt
  have hiter : ∀ k : ℕ, (B (τ n x) (τ n x)) ^ (2 ^ k) ≤
      (B x x) ^ (2 ^ k - 1) * B (τ (2 ^ k * n) x) (τ (2 ^ k * n) x) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hExp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
        have hStep : (B (τ (2 ^ k * n) x) (τ (2 ^ k * n) x)) ^ 2 ≤
            B x x * B (τ (2 ^ (k + 1) * n) x) (τ (2 ^ (k + 1) * n) x) := by
          rw [hdiag (2 ^ k * n), show 2 * (2 ^ k * n) = 2 ^ (k + 1) * n by ring]
          exact hCS x (τ (2 ^ (k + 1) * n) x)
        calc (B (τ n x) (τ n x)) ^ (2 ^ (k + 1))
            = ((B (τ n x) (τ n x)) ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, pow_succ]
          _ ≤ ((B x x) ^ (2 ^ k - 1) * B (τ (2 ^ k * n) x) (τ (2 ^ k * n) x)) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (hPos _) _) ih 2
          _ = (B x x) ^ (2 * (2 ^ k - 1)) * (B (τ (2 ^ k * n) x) (τ (2 ^ k * n) x)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
          _ ≤ (B x x) ^ (2 * (2 ^ k - 1)) * (B x x * B (τ (2 ^ (k + 1) * n) x) (τ (2 ^ (k + 1) * n) x)) :=
              mul_le_mul_of_nonneg_left hStep (pow_nonneg (hPos _) _)
          _ = (B x x) ^ (2 ^ (k + 1) - 1) * B (τ (2 ^ (k + 1) * n) x) (τ (2 ^ (k + 1) * n) x) := by
              rw [← mul_assoc, ← pow_succ, hExp]
  let K : ℝ := C + 1
  have hKPos : 0 < K := by dsimp [K]; linarith
  have hLogLt : (2 * n : ℝ) * Real.log r + Real.log (B x x) < Real.log (B (τ n x) (τ n x)) := by
    have h1 := Real.log_lt_log (mul_pos (pow_pos hrPos _) hBPos) hlt
    rw [Real.log_mul (pow_pos hrPos _).ne' hBPos.ne', Real.log_pow] at h1
    simpa [Nat.cast_mul] using h1
  set ε : ℝ := Real.log (B (τ n x) (τ n x)) - ((2 * n : ℝ) * Real.log r + Real.log (B x x))
  have hεPos : 0 < ε := sub_pos.mpr hLogLt
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log K - Real.log (B x x)) / ε)
  have htail : B (τ (2 ^ k * n) x) (τ (2 ^ k * n) x) ≤ K * r ^ (2 * (2 ^ k * n)) := by
    rw [hdiag]; exact ((le_abs_self _).trans (hdec _)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg hrPos.le _))
  have hComb := (hiter k).trans (mul_le_mul_of_nonneg_left htail (pow_nonneg hBPos.le _))
  have hLog := Real.log_le_log (pow_pos hBnPos _) hComb
  rw [Real.log_pow, Real.log_mul (pow_pos hBPos _).ne' (mul_pos hKPos (pow_pos hrPos _)).ne',
    Real.log_pow, Real.log_mul hKPos.ne' (pow_pos hrPos _).ne', Real.log_pow] at hLog
  have hCastSub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]; norm_num
  have hPow2Cast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
  have hMulCast : ((2 * (2 ^ k * n) : ℕ) : ℝ) = (2 : ℝ) ^ k * (2 * n : ℝ) := by push_cast; ring
  rw [hPow2Cast, hCastSub, hMulCast] at hLog
  have hBound : (2 : ℝ) ^ k * ε ≤ Real.log K - Real.log (B x x) := by dsimp [ε]; linarith
  have hKlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  linarith [(div_lt_iff₀ hεPos).mp (hk.trans hKlt)]

theorem phi4LatOSBilin_timeShift_le {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (P : PosLatPoly) :
    phi4LatOSBilin a lam β (posLatTimeShift 1 P) (posLatTimeShift 1 P) ≤
      1 ^ 2 * phi4LatOSBilin a lam β P P := by
  let C : ℝ := P.sum fun α _ => P.sum fun γ _ =>
    |P α| * |P γ| * momentBound a β (latMultiDeg (posLatToLat α) + latMultiDeg (posLatToLat γ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun γ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (momentBound_nonneg h _)
  have hdec : ∀ m : ℕ, |phi4LatOSBilin a lam β P (posLatTimeShift m P)| ≤ C * (1 : ℝ) ^ m := fun m => by
    rw [one_pow, mul_one]
    simp only [phi4LatOSBilin_apply, phi4LatOSBilinFun, posLatTimeShift, Finsupp.lmapDomain_apply]
    have hrew : (P.sum fun α w₁ => (P.mapDomain (posLatIdxShift m)).sum fun γ w₂ =>
        w₁ * w₂ * phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat γ)) =
        P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
          phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift m γ)) :=
      Finsupp.sum_congr fun α _ => Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)
    rw [hrew]; unfold Finsupp.sum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_))
    rw [abs_mul, abs_mul]
    have hS := tendsto_phi4LatSchwinger h ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift m γ))
    have hdeg : latMultiDeg ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift m γ)) =
        latMultiDeg (posLatToLat α) + latMultiDeg (posLatToLat γ) := by
      unfold latMultiDeg
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), posLatToLat_idxShift,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [abs_of_nonneg hS.2.1]
    exact mul_le_mul_of_nonneg_left (hdeg ▸ hS.2.2.1) (by positivity)
  simpa only [one_pow] using bilin_iter_bound (phi4LatOSBilin a lam β)
    (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h) posLatTimeShift
    (fun Q => by rw [posLatTimeShift_zero]; rfl) (fun m n Q => by rw [posLatTimeShift_add]; rfl)
    (phi4LatOSBilin_timeShift_symm h) hC zero_le_one hdec 1

/-! ### 3. Lattice OS Hilbert Space, Transfer Operator, Mass Gap, and Unique Vacuum -/

/-- Pre-Hilbert OS quotient space for infinite-volume small-hopping 2D lattice `φ⁴`. -/
abbrev Phi4LatOSPreHilbert {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :=
  OSPreHilbert (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h)

/-- Complete physical OS Hilbert space for infinite-volume small-hopping 2D lattice `φ⁴`. -/
abbrev Phi4LatOSHilbert {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :=
  UniformSpace.Completion (Phi4LatOSPreHilbert h)

/-- Canonical pre-Hilbert quotient map `PosLatPoly →ₗ[ℝ] Phi4LatOSPreHilbert h`. -/
def phi4LatOSPreMk {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    PosLatPoly →ₗ[ℝ] Phi4LatOSPreHilbert h :=
  osPreHilbertMk (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h)

/-- Canonical dense embedding `PosLatPoly →ₗ[ℝ] Phi4LatOSHilbert h`. -/
def phi4LatOSMk {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    PosLatPoly →ₗ[ℝ] Phi4LatOSHilbert h :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := Phi4LatOSPreHilbert h)).toLinearMap.comp
    (phi4LatOSPreMk h)

theorem phi4LatOSMk_inner {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (P Q : PosLatPoly) :
    ⟪phi4LatOSMk h P, phi4LatOSMk h Q⟫_ℝ = phi4LatOSBilin a lam β P Q := by
  change ⟪(phi4LatOSPreMk h P : Phi4LatOSHilbert h), (phi4LatOSPreMk h Q : Phi4LatOSHilbert h)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe]; rfl

theorem phi4LatOSMk_denseRange {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    DenseRange (phi4LatOSMk h) :=
  UniformSpace.Completion.denseRange_coe.comp
    (osPreHilbertMk_surjective _ _ _).denseRange (UniformSpace.Completion.continuous_coe _)

/-- Physical vacuum vector `Ω = [1] ∈ Phi4LatOSHilbert h`. -/
def phi4LatOSVacuum {a lam β : ℝ} (h : IsSmallHopping2D a lam β) : Phi4LatOSHilbert h :=
  phi4LatOSMk h posLatOne

theorem phi4LatOSVacuum_norm {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    ‖phi4LatOSVacuum h‖ = 1 := by
  have hsq : ‖phi4LatOSVacuum h‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, phi4LatOSVacuum, phi4LatOSMk_inner, phi4LatOSBilin_one h]
  nlinarith [norm_nonneg (phi4LatOSVacuum h)]

private def phi4LatTransferPreCLM {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    Phi4LatOSPreHilbert h →L[ℝ] Phi4LatOSPreHilbert h :=
  osTransferCLM (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h)
    (posLatTimeShift 1) 1 zero_le_one (phi4LatOSBilin_timeShift_le h)

/-- Unit-step self-adjoint contraction transfer operator `T : Phi4LatOSHilbert h →L[ℝ] Phi4LatOSHilbert h`. -/
def phi4LatTransferCLM {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    Phi4LatOSHilbert h →L[ℝ] Phi4LatOSHilbert h :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp (phi4LatTransferPreCLM h)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem phi4LatTransferCLM_coe {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (u : Phi4LatOSPreHilbert h) :
    phi4LatTransferCLM h (u : Phi4LatOSHilbert h) = (phi4LatTransferPreCLM h u : Phi4LatOSHilbert h) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem phi4LatTransferCLM_mk {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (P : PosLatPoly) :
    phi4LatTransferCLM h (phi4LatOSMk h P) = phi4LatOSMk h (posLatTimeShift 1 P) :=
  phi4LatTransferCLM_coe h (phi4LatOSPreMk h P)

theorem phi4LatTransferCLM_pow_mk {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (n : ℕ) (P : PosLatPoly) :
    ((phi4LatTransferCLM h) ^ n) (phi4LatOSMk h P) = phi4LatOSMk h (posLatTimeShift n P) := by
  induction n with
  | zero => simp [posLatTimeShift_zero]
  | succ n ih =>
      rw [pow_succ']
      change (phi4LatTransferCLM h) (((phi4LatTransferCLM h) ^ n) (phi4LatOSMk h P)) = _
      rw [ih, phi4LatTransferCLM_mk,
        show posLatTimeShift 1 (posLatTimeShift n P) = posLatTimeShift (1 + n) P by
          rw [posLatTimeShift_add]; rfl, add_comm]

theorem phi4LatTransferCLM_vacuum {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    phi4LatTransferCLM h (phi4LatOSVacuum h) = phi4LatOSVacuum h := by
  rw [phi4LatOSVacuum, phi4LatTransferCLM_mk, posLatTimeShift_one]

theorem phi4LatTransferCLM_pow_vacuum {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (n : ℕ) :
    ((phi4LatTransferCLM h) ^ n) (phi4LatOSVacuum h) = phi4LatOSVacuum h := by
  rw [phi4LatOSVacuum, phi4LatTransferCLM_pow_mk, posLatTimeShift_one]

theorem phi4LatTransferCLM_opNorm_le {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    ‖phi4LatTransferCLM h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (phi4LatTransferCLM h).continuous.norm continuous_norm) fun x => ?_
  rw [phi4LatTransferCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  simpa only [phi4LatTransferPreCLM, osTransferCLM, LinearMap.mkContinuous_apply, one_mul] using
    osTransferLin_norm_le (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h)
      (posLatTimeShift 1) 1 zero_le_one (phi4LatOSBilin_timeShift_le h) x

theorem phi4LatTransferCLM_symm {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (u v : Phi4LatOSHilbert h) :
    ⟪phi4LatTransferCLM h u, v⟫_ℝ = ⟪u, phi4LatTransferCLM h v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((phi4LatTransferCLM h).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((phi4LatTransferCLM h).continuous.comp continuous_snd))) fun x y => ?_
  rw [phi4LatTransferCLM_coe, phi4LatTransferCLM_coe, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe]
  exact osTransferCLM_symm (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h) (phi4LatOSBilin_pos h)
    (posLatTimeShift 1) (phi4LatOSBilin_timeShift_symm h 1) 1 zero_le_one _ x y

/-- **Lattice Small-Hopping 2D `φ⁴` Spectral Mass Gap (`phi4_2d_lattice_small_hopping_mass_gap`):**
in the explicit small-hopping regime `IsSmallHopping2D a lam β` (`4 * β < a`), EVERY vector
`u ∈ (ℝ ∙ Ω)ᗮ` in the infinite-volume 2D lattice `φ⁴` OS Hilbert space satisfies
`‖(T ^ n) u‖ ≤ (4 * β / a) ^ n * ‖u‖` for every `n : ℕ`. -/
theorem phi4_2d_lattice_small_hopping_mass_gap {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (n : ℕ)
    (u : Phi4LatOSHilbert h) (hu : u ∈ (ℝ ∙ phi4LatOSVacuum h)ᗮ) :
    ‖((phi4LatTransferCLM h) ^ n) u‖ ≤ (smallHoppingRatio a β) ^ n * ‖u‖ := by
  let Ω := phi4LatOSVacuum h
  let projPerp : Phi4LatOSHilbert h → Phi4LatOSHilbert h := fun w => w - ⟪Ω, w⟫_ℝ • Ω
  have hproj_cont : Continuous projPerp := by
    have hinner : Continuous (fun w : Phi4LatOSHilbert h => ⟪Ω, w⟫_ℝ) := continuous_const.inner continuous_id
    exact continuous_id.sub (hinner.smul continuous_const)
  have hclosed : IsClosed {w : Phi4LatOSHilbert h |
      ‖((phi4LatTransferCLM h) ^ n) (projPerp w)‖ ≤ (smallHoppingRatio a β) ^ n * ‖projPerp w‖} :=
    isClosed_le ((((phi4LatTransferCLM h) ^ n).continuous.comp hproj_cont).norm)
      (continuous_const.mul hproj_cont.norm)
  have hdense : ∀ w : Phi4LatOSHilbert h,
      ‖((phi4LatTransferCLM h) ^ n) (projPerp w)‖ ≤ (smallHoppingRatio a β) ^ n * ‖projPerp w‖ := fun w => by
    refine (phi4LatOSMk_denseRange h).induction_on w hclosed fun P => ?_
    let cP : ℝ := phi4LatOSBilin a lam β posLatOne P
    let Pc : PosLatPoly := P - cP • posLatOne
    have hPc_eq : projPerp (phi4LatOSMk h P) = phi4LatOSMk h Pc := by
      dsimp only [projPerp, Pc, cP, Ω]; rw [map_sub, map_smul, phi4LatOSVacuum, phi4LatOSMk_inner]
    rw [hPc_eq, phi4LatTransferCLM_pow_mk]
    let C : ℝ := P.sum fun α _ => P.sum fun γ _ =>
      |P α| * |P γ| * covDecayConst a β (latMultiDeg (posLatToLat α)) (latMultiDeg (posLatToLat γ))
    have hC : 0 ≤ C := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun γ _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (covDecayConst_nonneg h _ _)
    have hdec : ∀ m : ℕ, |phi4LatOSBilin a lam β Pc (posLatTimeShift m Pc)| ≤ C * (smallHoppingRatio a β) ^ m := fun m => by
      have hcP_eq : cP = P.sum fun α w => w * phi4LatSchwinger a lam β (posLatToLat α) := by
        simp [cP, phi4LatOSBilin_apply, phi4LatOSBilinFun, posLatOne, posLatToLat_zero]
      have hPc_bilin : phi4LatOSBilin a lam β Pc (posLatTimeShift m Pc) =
          phi4LatOSBilin a lam β P (posLatTimeShift m P) - cP ^ 2 := by
        have h1 : phi4LatOSBilin a lam β posLatOne (posLatTimeShift m P) = cP := by
          rw [← phi4LatOSBilin_timeShift_symm h m, posLatTimeShift_one]
        have h2 : phi4LatOSBilin a lam β P posLatOne = cP := (phi4LatOSBilin_isSymm h).eq P posLatOne
        have hshift : posLatTimeShift m Pc = posLatTimeShift m P - cP • posLatOne := by
          dsimp only [Pc]; rw [map_sub, map_smul, posLatTimeShift_one]
        rw [hshift]; dsimp only [Pc]
        rw [map_sub, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, phi4LatOSBilin_one h, h1, h2]
        simp only [smul_eq_mul]; ring
      have hconn : phi4LatOSBilin a lam β Pc (posLatTimeShift m Pc) =
          P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
            (phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift m γ)) -
              phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect) *
              phi4LatSchwinger a lam β (posLatToLat (posLatIdxShift m γ))) := by
        rw [hPc_bilin]
        have hT1 : phi4LatOSBilin a lam β P (posLatTimeShift m P) =
            P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
              phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect + posLatToLat (posLatIdxShift m γ)) := by
          simp only [phi4LatOSBilin_apply, phi4LatOSBilinFun, posLatTimeShift, Finsupp.lmapDomain_apply]
          exact Finsupp.sum_congr fun α _ => Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)
        have hT2 : cP ^ 2 = P.sum fun α w₁ => P.sum fun γ w₂ => w₁ * w₂ *
            (phi4LatSchwinger a lam β ((posLatToLat α).mapDomain latReflect) *
              phi4LatSchwinger a lam β (posLatToLat (posLatIdxShift m γ))) := by
          rw [sq, hcP_eq]; unfold Finsupp.sum; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_; dsimp only
          rw [phi4LatSchwinger_reflect h, posLatToLat_idxShift, phi4LatSchwinger_translate h]; ring
        rw [hT1, hT2]; unfold Finsupp.sum; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun γ _ => by dsimp only; ring
      rw [hconn]; dsimp only [C]; unfold Finsupp.sum; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      dsimp only; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
      have hsep : ∀ u ∈ ((posLatToLat α).mapDomain latReflect).support,
          ∀ v ∈ (posLatToLat (posLatIdxShift m γ)).support, m ≤ l1Dist u v := fun u hu v hv => by
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨u₀, hu₀, rfl⟩
        have hu0 : 0 ≤ u₀.1 := posLatToLat_support_nonneg α hu₀
        rw [posLatToLat_idxShift] at hv
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hv) with ⟨v₀, hv₀, rfl⟩
        have hv0 : 0 ≤ v₀.1 := posLatToLat_support_nonneg γ hv₀
        unfold l1Dist latReflect latTranslateEquiv; dsimp; omega
      have hcov := phi4LatSchwinger_cov_exp_decay h ((posLatToLat α).mapDomain latReflect)
        (posLatToLat (posLatIdxShift m γ)) m hsep
      have hdeg1 : latMultiDeg ((posLatToLat α).mapDomain latReflect) = latMultiDeg (posLatToLat α) := by
        unfold latMultiDeg; exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      have hdeg2 : latMultiDeg (posLatToLat (posLatIdxShift m γ)) = latMultiDeg (posLatToLat γ) := by
        unfold latMultiDeg; rw [posLatToLat_idxShift]
        exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hdeg1, hdeg2] at hcov
      rw [abs_mul, abs_mul, abs_of_nonneg hcov.1]
      exact (mul_le_mul_of_nonneg_left hcov.2 (by positivity)).trans_eq (by ring)
    have hB := bilin_iter_bound (phi4LatOSBilin a lam β) (phi4LatOSBilin_isSymm h)
      (phi4LatOSBilin_pos h) posLatTimeShift (fun Q => by rw [posLatTimeShift_zero]; rfl)
      (fun m k Q => by rw [posLatTimeShift_add]; rfl) (phi4LatOSBilin_timeShift_symm h)
      hC (smallHoppingRatio_nonneg h) hdec n
    have hsq : ‖phi4LatOSMk h (posLatTimeShift n Pc)‖ ^ 2 ≤ ((smallHoppingRatio a β) ^ n * ‖phi4LatOSMk h Pc‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, phi4LatOSMk_inner, mul_pow, ← pow_mul, mul_comm n 2,
        ← real_inner_self_eq_norm_sq, phi4LatOSMk_inner]; exact hB
    nlinarith [norm_nonneg (phi4LatOSMk h (posLatTimeShift n Pc)),
      mul_nonneg (pow_nonneg (smallHoppingRatio_nonneg h) n) (norm_nonneg (phi4LatOSMk h Pc))]
  have h0 : ⟪Ω, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
  simpa [projPerp, h0] using hdense u

/-- Exponential form of `phi4_2d_lattice_small_hopping_mass_gap` when `0 < β`:
`‖(T ^ n) u‖ ≤ exp (-smallHoppingGap a β * n) * ‖u‖` with `smallHoppingGap a β = -Real.log (4 * β / a) > 0`. -/
theorem phi4_2d_lattice_small_hopping_mass_gap_exp {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (hβ : 0 < β)
    (n : ℕ) (u : Phi4LatOSHilbert h) (hu : u ∈ (ℝ ∙ phi4LatOSVacuum h)ᗮ) :
    ‖((phi4LatTransferCLM h) ^ n) u‖ ≤ Real.exp (-smallHoppingGap a β * n) * ‖u‖ := by
  have hrPos : 0 < 4 * β / a := by have := h.1; positivity
  have hexp : Real.exp (-smallHoppingGap a β * n) = (smallHoppingRatio a β) ^ n := by
    unfold smallHoppingGap smallHoppingRatio; rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hrPos]
  rw [hexp]; exact phi4_2d_lattice_small_hopping_mass_gap h n u hu

/-- **Unique Vacuum (`phi4_2d_lattice_small_hopping_unique_vacuum`):**
in the small-hopping regime `IsSmallHopping2D a lam β`, for any `n ≥ 1`,
`(T ^ n) u = u ↔ u ∈ ℝ ∙ Ω`. -/
theorem phi4_2d_lattice_small_hopping_unique_vacuum {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    {n : ℕ} (hn : 1 ≤ n) (u : Phi4LatOSHilbert h) :
    ((phi4LatTransferCLM h) ^ n) u = u ↔ u ∈ ℝ ∙ phi4LatOSVacuum h := by
  constructor
  · intro hfix
    let Ω := phi4LatOSVacuum h
    let c : ℝ := ⟪Ω, u⟫_ℝ
    let v : Phi4LatOSHilbert h := u - c • Ω
    have hv_perp : v ∈ (ℝ ∙ Ω)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; dsimp only [v, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, phi4LatOSVacuum_norm h]; ring
    have hv_fix : ((phi4LatTransferCLM h) ^ n) v = v := by
      dsimp only [v]; rw [map_sub, map_smul, hfix, phi4LatTransferCLM_pow_vacuum h n]
    have hbd : ‖v‖ ≤ (smallHoppingRatio a β) ^ n * ‖v‖ := by
      simpa [hv_fix] using phi4_2d_lattice_small_hopping_mass_gap h n v hv_perp
    have hr_lt : (smallHoppingRatio a β) ^ n < 1 :=
      pow_lt_one₀ (smallHoppingRatio_nonneg h) (smallHoppingRatio_lt_one h) (by omega)
    have hu_eq : u = c • Ω := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
    rw [hu_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    rw [map_smul, phi4LatTransferCLM_pow_vacuum h n]

end

end SymmetryPhysics.QFT2D.Phi42D
