/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CHarishChandra
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Canonical Gel'fand–Naimark `(𝔰𝔩(2, ℂ), SU(2))`-Module Basis, Coefficients & Operators

Defines the `SU(2)` `K`-type basis carrier `SL2CModelCarrier F` (with orthonormal basis `|n, d⟩`,
`j = n/2`, `m = d/2`, `F.hasKType n`, `d = n - 2r`), the Gel'fand–Naimark boost coefficients
`gnA`, `gnC` and their quadratic identities, and the six explicit `𝔰𝔩(2, ℂ)` linear operators
`gnJ3`, `gnJp`, `gnJm`, `gnK3`, `gnKp`, `gnKm` together with their unitarity/Hermiticity adjoint
relations for every `F : SL2CUnitaryFamily` (trivial, principal `(n, ρ)`, and complementary `(0, σ)`).

The 15 `𝔰𝔩(2, ℂ)` commutators, `SL2CUnitaryGKModule` packaging (admissibility and `SU(2)`-finiteness),
irreducibility, and unitary `(𝔤, K)`-isomorphism classification are proved in the companion modules
`ZeroSL2CGKModelsProof`, `ZeroSL2CGKModelsComm`, `ZeroSL2CGKModelsPack`, `ZeroSL2CGKModelsIrred`,
`ZeroSL2CGKModelsBasis`, and `ZeroSL2CGKModelsEquiv`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

/-! ### Section 1: `SU(2)` `K`-Type Basis Carrier & Gel'fand–Naimark Coefficients -/

/-- Valid `(2j, 2m)` index pairs for the `SU(2)` `K`-type basis of `F : SL2CUnitaryFamily`. -/
def sl2cModelIndices (F : SL2CUnitaryFamily) : Set (ℕ × ℤ) :=
  {p | F.hasKType p.1 ∧ ∃ r : ℕ, r ≤ p.1 ∧ p.2 = (p.1 : ℤ) - 2 * (r : ℤ)}

lemma mem_sl2cModelIndices_iff {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ} :
    (n, d) ∈ sl2cModelIndices F ↔ F.hasKType n ∧ ∃ r : ℕ, r ≤ n ∧ d = (n : ℤ) - 2 * (r : ℤ) := Iff.rfl

lemma sl2cModelIndices_bounds {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ} (h : (n, d) ∈ sl2cModelIndices F) :
    -(n : ℤ) ≤ d ∧ d ≤ (n : ℤ) := by
  rcases h.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq; omega

lemma sl2cModelIndices_top (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) :
    (n, (n : ℤ)) ∈ sl2cModelIndices F := ⟨hn, 0, Nat.zero_le n, by omega⟩

lemma sl2cModelIndices_add_two_d {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ}
    (h : (n, d) ∈ sl2cModelIndices F) (hd : d < (n : ℤ)) :
    (n, d + 2) ∈ sl2cModelIndices F := by
  rcases h with ⟨hn, r, hr, hdeq⟩; dsimp only at hn hr hdeq
  exact ⟨hn, r - 1, by omega, by omega⟩

lemma sl2cModelIndices_sub_two_d {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ}
    (h : (n, d) ∈ sl2cModelIndices F) (hd : -(n : ℤ) < d) :
    (n, d - 2) ∈ sl2cModelIndices F := by
  rcases h with ⟨hn, r, hr, hdeq⟩; dsimp only at hn hr hdeq
  exact ⟨hn, r + 1, by omega, by omega⟩

lemma sl2cModelIndices_add_two_n {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ}
    (h : (n, d) ∈ sl2cModelIndices F) (hn2 : F.hasKType (n + 2)) :
    (n + 2, d) ∈ sl2cModelIndices F := by
  rcases h with ⟨_, r, hr, hdeq⟩; dsimp only at hr hdeq
  exact ⟨hn2, r + 1, by omega, by omega⟩

lemma sl2cModelIndices_sub_two_n {F : SL2CUnitaryFamily} {n : ℕ} {d : ℤ}
    (h : (n, d) ∈ sl2cModelIndices F) (hn2 : F.hasKType (n - 2)) (h2 : 2 ≤ n)
    (hd1 : -(n : ℤ) + 2 ≤ d) (hd2 : d ≤ (n : ℤ) - 2) :
    (n - 2, d) ∈ sl2cModelIndices F := by
  rcases h with ⟨_, r, hr, hdeq⟩; dsimp only at hr hdeq
  exact ⟨hn2, r - 1, by omega, by omega⟩

/-- Ambient Hilbert space `ℓ²(ℕ × ℤ, ℂ)` and `K`-finite linear span carrier for `sl2cGKModel F`. -/
abbrev SL2CModelAmbient := lp (fun _ : ℕ × ℤ => ℂ) 2

def sl2cBasisVec (p : ℕ × ℤ) : SL2CModelAmbient := lp.single 2 p (1 : ℂ)

def SL2CModelCarrier (F : SL2CUnitaryFamily) : Type :=
  Submodule.span ℂ (Set.range fun p : sl2cModelIndices F => sl2cBasisVec p.1)

instance (F : SL2CUnitaryFamily) : NormedAddCommGroup (SL2CModelCarrier F) :=
  inferInstanceAs (NormedAddCommGroup (Submodule.span ℂ _))
instance (F : SL2CUnitaryFamily) : InnerProductSpace ℂ (SL2CModelCarrier F) :=
  inferInstanceAs (InnerProductSpace ℂ (Submodule.span ℂ _))

def sl2cBasis (F : SL2CUnitaryFamily) (p : ℕ × ℤ) (hp : p ∈ sl2cModelIndices F) : SL2CModelCarrier F :=
  ⟨sl2cBasisVec p, Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩⟩

def sl2cBasisOrZero (F : SL2CUnitaryFamily) (p : ℕ × ℤ) : SL2CModelCarrier F :=
  if hp : p ∈ sl2cModelIndices F then sl2cBasis F p hp else 0

lemma sl2cBasis_inner (F : SL2CUnitaryFamily) {p q : ℕ × ℤ}
    (hp : p ∈ sl2cModelIndices F) (hq : q ∈ sl2cModelIndices F) :
    ⟪sl2cBasis F p hp, sl2cBasis F q hq⟫_ℂ = if p = q then 1 else 0 := by
  change ⟪lp.single (E := fun _ : ℕ × ℤ => ℂ) 2 p (1 : ℂ), lp.single 2 q (1 : ℂ)⟫_ℂ = _
  rw [lp.inner_single_left]
  by_cases h : p = q
  · subst h; simp [lp.single_apply]
  · simp [h, lp.single_apply]

lemma sl2cBasisOrZero_inner (F : SL2CUnitaryFamily) {p : ℕ × ℤ} (hp : p ∈ sl2cModelIndices F) (q : ℕ × ℤ) :
    ⟪sl2cBasis F p hp, sl2cBasisOrZero F q⟫_ℂ = if p = q then 1 else 0 := by
  unfold sl2cBasisOrZero; by_cases hq : q ∈ sl2cModelIndices F
  · rw [dif_pos hq]; exact sl2cBasis_inner F hp hq
  · rw [dif_neg hq, inner_zero_right, if_neg (fun h : p = q => hq (h ▸ hp))]

def sl2cCoord (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) (p : ℕ × ℤ) : ℂ := (v.1 : ℕ × ℤ → ℂ) p

@[simp] lemma sl2cCoord_basis (F : SL2CUnitaryFamily) {p : ℕ × ℤ} (hp : p ∈ sl2cModelIndices F) (q : ℕ × ℤ) :
    sl2cCoord F (sl2cBasis F p hp) q = if q = p then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ × ℤ => ℂ) 2 p (1 : ℂ) : ℕ × ℤ → ℂ) q = _
  rw [lp.single_apply]; by_cases h : q = p <;> simp [h]

private lemma sl2cCoord_sum {ι : Type*} (F : SL2CUnitaryFamily) (s : Finset ι)
    (f : ι → SL2CModelCarrier F) (q : ℕ × ℤ) :
    sl2cCoord F (∑ i ∈ s, f i) q = ∑ i ∈ s, sl2cCoord F (f i) q := by
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg (sl2cCoord F (f a) q + ·) ih

lemma sl2c_finite_supp (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) :
    Set.Finite {p : ℕ × ℤ | sl2cCoord F v p ≠ 0} ∧ ∀ p, sl2cCoord F v p ≠ 0 → p ∈ sl2cModelIndices F := by
  have hmain : ∀ x ∈ Submodule.span ℂ (Set.range fun p : sl2cModelIndices F => sl2cBasisVec p.1),
      Set.Finite {p : ℕ × ℤ | (x : ℕ × ℤ → ℂ) p ≠ 0} ∧ ∀ p, (x : ℕ × ℤ → ℂ) p ≠ 0 → p ∈ sl2cModelIndices F :=
    fun x hx => Submodule.span_induction
      (fun _ ⟨⟨p₀, hp₀⟩, h⟩ => by
        subst h
        have hsub : {p : ℕ × ℤ | (sl2cBasisVec p₀ : ℕ × ℤ → ℂ) p ≠ 0} ⊆ {p₀} := fun p hp => by
          by_contra hne; apply hp; simp [sl2cBasisVec, lp.single_apply, Ne.symm hne]
        exact ⟨(Set.finite_singleton p₀).subset hsub, fun p hp => by rw [Set.mem_singleton_iff.mp (hsub hp)]; exact hp₀⟩)
      ⟨by simp, fun _ h => absurd rfl h⟩
      (fun x y _ _ ⟨hxF, hxW⟩ ⟨hyF, hyW⟩ => by
        have hsub : {p : ℕ × ℤ | ((x + y : SL2CModelAmbient) : ℕ × ℤ → ℂ) p ≠ 0} ⊆
            {p | (x : ℕ × ℤ → ℂ) p ≠ 0} ∪ {p | (y : ℕ × ℤ → ℂ) p ≠ 0} := fun p hp => by
          by_contra h
          have h1 : (x : ℕ × ℤ → ℂ) p = 0 := by by_contra hne; exact h (Or.inl hne)
          have h2 : (y : ℕ × ℤ → ℂ) p = 0 := by by_contra hne; exact h (Or.inr hne)
          apply hp; simp [h1, h2]
        exact ⟨(hxF.union hyF).subset hsub, fun p hp => (hsub hp).elim (hxW p) (hyW p)⟩)
      (fun c x _ ⟨hxF, hxW⟩ => by
        have hsub : {p : ℕ × ℤ | ((c • x : SL2CModelAmbient) : ℕ × ℤ → ℂ) p ≠ 0} ⊆ {p | (x : ℕ × ℤ → ℂ) p ≠ 0} :=
          fun p hp h0 => hp (by simp [h0])
        exact ⟨hxF.subset hsub, fun p hp => hxW p (hsub hp)⟩)
      hx
  exact hmain v.1 v.2

/-- Construct a `ℂ`-linear map out of `SL2CModelCarrier F` from its values on basis vectors. -/
def sl2cLiftLinear {E : Type*} [AddCommGroup E] [Module ℂ E] (F : SL2CUnitaryFamily)
    (f : ℕ × ℤ → E) : SL2CModelCarrier F →ₗ[ℂ] E where
  toFun v := ∑ p ∈ (sl2c_finite_supp F v).1.toFinset, sl2cCoord F v p • f p
  map_add' u v := by
    let s := (sl2c_finite_supp F u).1.toFinset ∪ (sl2c_finite_supp F v).1.toFinset
    have hsum (w : SL2CModelCarrier F) (hw : (sl2c_finite_supp F w).1.toFinset ⊆ s) :
        ∑ p ∈ (sl2c_finite_supp F w).1.toFinset, sl2cCoord F w p • f p = ∑ p ∈ s, sl2cCoord F w p • f p :=
      Finset.sum_subset hw fun p _ hp => by
        have h0 : sl2cCoord F w p = 0 := by by_contra hne; exact hp (Set.Finite.mem_toFinset _ |>.mpr hne)
        rw [h0, zero_smul]
    have huv : (sl2c_finite_supp F (u + v)).1.toFinset ⊆ s := fun p hp => by
      have hne : sl2cCoord F (u + v) p ≠ 0 := (Set.Finite.mem_toFinset _).mp hp
      by_contra hmem; apply hne
      have hu : sl2cCoord F u p = 0 := by by_contra h; exact hmem (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
      have hv : sl2cCoord F v p = 0 := by by_contra h; exact hmem (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
      change (u.1 : ℕ × ℤ → ℂ) p + (v.1 : ℕ × ℤ → ℂ) p = 0; simp [sl2cCoord] at hu hv; simp [hu, hv]
    rw [hsum (u + v) huv, hsum u Finset.subset_union_left, hsum v Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [← add_smul]; congr 1
  map_smul' c v := by
    dsimp only [RingHom.id_apply]
    let s := (sl2c_finite_supp F v).1.toFinset
    have hcv : (sl2c_finite_supp F (c • v)).1.toFinset ⊆ s := fun p hp =>
      (Set.Finite.mem_toFinset _).mpr fun h0 => ((Set.Finite.mem_toFinset _).mp hp) (by change c * sl2cCoord F v p = 0; rw [h0, mul_zero])
    rw [Finset.sum_subset hcv fun p _ hp => by
      have h0 : sl2cCoord F (c • v) p = 0 := by by_contra hne; exact hp ((Set.Finite.mem_toFinset _).mpr hne)
      rw [h0, zero_smul], Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_smul]; rfl

@[simp] lemma sl2cLiftLinear_basis {E : Type*} [AddCommGroup E] [Module ℂ E] (F : SL2CUnitaryFamily)
    (f : ℕ × ℤ → E) {p : ℕ × ℤ} (hp : p ∈ sl2cModelIndices F) :
    sl2cLiftLinear F f (sl2cBasis F p hp) = f p := by
  change ∑ q ∈ (sl2c_finite_supp F (sl2cBasis F p hp)).1.toFinset, sl2cCoord F (sl2cBasis F p hp) q • f q = f p
  have hp_mem : p ∈ (sl2c_finite_supp F (sl2cBasis F p hp)).1.toFinset :=
    (Set.Finite.mem_toFinset _).mpr (by simp [sl2cCoord_basis])
  rw [Finset.sum_eq_single p (fun q _ hqp => by simp [sl2cCoord_basis, hqp]) (fun h => absurd hp_mem h)]
  simp [sl2cCoord_basis]

lemma sl2cModel_linear_eq {E : Type*} [AddCommGroup E] [Module ℂ E] (F : SL2CUnitaryFamily)
    {L₁ L₂ : SL2CModelCarrier F →ₗ[ℂ] E}
    (h : ∀ p (hp : p ∈ sl2cModelIndices F), L₁ (sl2cBasis F p hp) = L₂ (sl2cBasis F p hp)) :
    L₁ = L₂ := by
  ext v
  have hv : v = ∑ p ∈ (sl2c_finite_supp F v).1.toFinset, sl2cCoord F v p • sl2cBasisOrZero F p := by
    apply Subtype.ext; apply lp.ext; funext q; change sl2cCoord F v q = sl2cCoord F _ q
    rw [sl2cCoord_sum]
    by_cases hq : sl2cCoord F v q = 0
    · rw [hq]; symm; refine Finset.sum_eq_zero fun p _ => ?_
      change sl2cCoord F v p * sl2cCoord F (sl2cBasisOrZero F p) q = 0
      unfold sl2cBasisOrZero; split_ifs with hp
      · rw [sl2cCoord_basis]; split_ifs with hqp
        · subst hqp; simp [hq]
        · simp
      · exact mul_eq_zero.mpr (Or.inr rfl)
    · have hqm : q ∈ (sl2c_finite_supp F v).1.toFinset := (Set.Finite.mem_toFinset _).mpr hq
      have hqi : q ∈ sl2cModelIndices F := (sl2c_finite_supp F v).2 q hq
      rw [Finset.sum_eq_single q (fun p _ hpq => by
        change sl2cCoord F v p * sl2cCoord F (sl2cBasisOrZero F p) q = 0
        unfold sl2cBasisOrZero; split_ifs with hp
        · rw [sl2cCoord_basis, if_neg (Ne.symm hpq), mul_zero]
        · exact mul_eq_zero.mpr (Or.inr rfl)) (fun h0 => absurd hqm h0)]
      change sl2cCoord F v q = sl2cCoord F v q * sl2cCoord F (sl2cBasisOrZero F q) q
      simp [sl2cBasisOrZero, hqi]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun p hp => ?_
  have hpi : p ∈ sl2cModelIndices F := (sl2c_finite_supp F v).2 p ((Set.Finite.mem_toFinset _).mp hp)
  simp only [sl2cBasisOrZero, hpi, ↓reduceDIte, map_smul, h p hpi]

lemma sl2cModel_adj_of_basis (F : SL2CUnitaryFamily) (L₁ L₂ : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F)
    (h : ∀ p (hp : p ∈ sl2cModelIndices F) q (hq : q ∈ sl2cModelIndices F),
      ⟪L₁ (sl2cBasis F p hp), sl2cBasis F q hq⟫_ℂ = ⟪sl2cBasis F p hp, L₂ (sl2cBasis F q hq)⟫_ℂ)
    (u v : SL2CModelCarrier F) : ⟪L₁ u, v⟫_ℂ = ⟪u, L₂ v⟫_ℂ := by
  have h_right (p : ℕ × ℤ) (hp : p ∈ sl2cModelIndices F) :
      ∀ w : SL2CModelCarrier F, ⟪L₁ (sl2cBasis F p hp), w⟫_ℂ = ⟪sl2cBasis F p hp, L₂ w⟫_ℂ := by
    let φ₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
      { toFun := fun w => ⟪L₁ (sl2cBasis F p hp), w⟫_ℂ
        map_add' := fun a b => inner_add_right _ a b, map_smul' := fun c a => inner_smul_right _ a c }
    let φ₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
      { toFun := fun w => ⟪sl2cBasis F p hp, L₂ w⟫_ℂ
        map_add' := fun a b => by rw [map_add, inner_add_right]
        map_smul' := fun c a => by rw [map_smul, inner_smul_right]; rfl }
    exact fun w => LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := φ₁) (L₂ := φ₂) fun q hq => h p hp q hq) w
  let ψ₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => starRingEnd ℂ ⟪L₁ w, v⟫_ℂ
      map_add' := fun a b => by rw [map_add, inner_add_left, map_add]
      map_smul' := fun c a => by rw [map_smul, inner_smul_left, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; simp }
  let ψ₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => starRingEnd ℂ ⟪w, L₂ v⟫_ℂ
      map_add' := fun a b => by rw [inner_add_left, map_add]
      map_smul' := fun c a => by rw [inner_smul_left, map_mul]; simp }
  have hstar : starRingEnd ℂ ⟪L₁ u, v⟫_ℂ = starRingEnd ℂ ⟪u, L₂ v⟫_ℂ :=
    LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := ψ₁) (L₂ := ψ₂) fun p hp => congr_arg (starRingEnd ℂ) (h_right p hp v)) u
  exact (starRingEnd ℂ).injective hstar

/-! ### Section 2: Exact Gel'fand–Naimark Matrix Elements & Operators -/

/-- Diagonal boost coefficient `A_n = c₂ / (j (j + 1))` (`j = n / 2`, `0` at `n = 0`). -/
def gnA (F : SL2CUnitaryFamily) (n : ℕ) : ℝ :=
  if n = 0 then 0 else F.casimir2Val / (((n : ℝ) / 2) * ((n : ℝ) / 2 + 1))

/-- Off-diagonal boost coupling `C_n = √(P(n/2) / ((n/2)² (n - 1)(n + 1)))` (`0` at `n ≤ n₀` or trivial). -/
def gnC (F : SL2CUnitaryFamily) (n : ℕ) : ℝ :=
  if n ≤ F.minSpinTwo ∨ F = .trivial then 0
  else Real.sqrt (naimarkPoly F.casimir1Val F.casimir2Val ((n : ℝ) / 2) /
    (((n : ℝ) / 2) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)))

lemma gnC_nonneg (F : SL2CUnitaryFamily) (n : ℕ) : 0 ≤ gnC F n := by
  unfold gnC; split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

lemma gnC_sq_eq (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) (hgt : F.minSpinTwo < n) :
    gnC F n ^ 2 = naimarkPoly F.casimir1Val F.casimir2Val ((n : ℝ) / 2) /
      (((n : ℝ) / 2) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)) ∧ 0 < gnC F n := by
  have hnt : F ≠ .trivial := fun h => by
    subst h; simp [SL2CUnitaryFamily.hasKType] at hn; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
  have hcond : ¬(n ≤ F.minSpinTwo ∨ F = .trivial) := by push Not; exact ⟨hgt, hnt⟩
  have hn2 : 2 ≤ n := by
    cases F with
    | trivial => exact absurd rfl hnt
    | principal n₀ _ _ =>
      rcases hn with ⟨k, rfl⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
    | complementary _ _ _ =>
      rcases hn with ⟨k, rfl⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hden : 0 < ((n : ℝ) / 2) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by linarith)
  have hP : 0 < naimarkPoly F.casimir1Val F.casimir2Val ((n : ℝ) / 2) := by
    unfold naimarkPoly
    cases F with
    | trivial => exact absurd rfl hnt
    | principal n₀ ρ _ =>
      simp only [SL2CUnitaryFamily.minSpinTwo, SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hgt ⊢
      have hgt' : (n₀ : ℝ) / 2 < (n : ℝ) / 2 := by
        have hlt : (n₀ : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        linarith
      rw [show ((n : ℝ) / 2) ^ 4 - (((n₀ : ℝ) / 2) ^ 2 - ρ ^ 2 - 1 + 1) * ((n : ℝ) / 2) ^ 2 - ((n₀ : ℝ) / 2 * ρ) ^ 2 =
        (((n : ℝ) / 2) ^ 2 - ((n₀ : ℝ) / 2) ^ 2) * (((n : ℝ) / 2) ^ 2 + ρ ^ 2) by ring]
      exact mul_pos (by nlinarith [show (0 : ℝ) ≤ (n₀ : ℝ) / 2 by positivity]) (by positivity)
    | complementary σ hσ0 hσ1 =>
      simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val]
      rw [show ((n : ℝ) / 2) ^ 4 - (σ ^ 2 - 1 + 1) * ((n : ℝ) / 2) ^ 2 - 0 ^ 2 =
        ((n : ℝ) / 2) ^ 2 * (((n : ℝ) / 2) ^ 2 - σ ^ 2) by ring]
      exact mul_pos (by positivity) (by nlinarith)
  have hfrac : 0 < naimarkPoly F.casimir1Val F.casimir2Val ((n : ℝ) / 2) /
      (((n : ℝ) / 2) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)) := div_pos hP hden
  unfold gnC; rw [if_neg hcond]
  exact ⟨Real.sq_sqrt hfrac.le, Real.sqrt_pos.mpr hfrac⟩

/-- Key Naimark algebraic identity for `gnA` (`A_{n+2} (n/2 + 2) = A_n (n/2)` for all `n ≥ 1`). -/
lemma gnA_step (F : SL2CUnitaryFamily) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 2 + 2) * gnA F (n + 2) = ((n : ℝ) / 2) * gnA F n := by
  have hn0 : n ≠ 0 := by omega
  have hn2 : n + 2 ≠ 0 := by omega
  have h1 : (n : ℝ) / 2 ≠ 0 := by positivity
  have h2 : (n : ℝ) / 2 + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) / 2 + 2 ≠ 0 := by positivity
  simp only [gnA, hn0, hn2, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
  rw [show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring, show (n : ℝ) / 2 + 1 + 1 = (n : ℝ) / 2 + 2 by ring]
  field_simp [h1, h2, h3]

/-- Key Naimark quadratic identity: `(n - 1) C_n² - (n + 3) C_{n+2}² + A_n² = -1` for all `n ≥ 1`
with `F.hasKType n`! (Proves `[K₃, K₊] = -J₊` across all three families simultaneously!) -/
lemma gnC_gnA_quad_id (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) (h1 : 1 ≤ n) :
    ((n : ℝ) - 1) * gnC F n ^ 2 - ((n : ℝ) + 3) * gnC F (n + 2) ^ 2 + gnA F n ^ 2 = -1 := by
  have hnt : F ≠ .trivial := fun h => by subst h; simp [SL2CUnitaryFamily.hasKType] at hn; omega
  have hn2_has : F.hasKType (n + 2) := by
    cases F with
    | trivial => exact absurd rfl hnt
    | principal n₀ _ _ => rcases hn with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    | complementary _ _ _ => rcases hn with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hgt2 : F.minSpinTwo < n + 2 := Nat.lt_of_le_of_lt (F.minSpinTwo_le_of_hasKType hn) (by omega)
  have hC2 := (gnC_sq_eq F hn2_has hgt2).1
  set j : ℝ := (n : ℝ) / 2
  have hj_pos : 0 < j := by dsimp only [j]; positivity
  have hjn : (n : ℝ) = 2 * j := by dsimp only [j]; ring
  have h1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have hj1 : j + 1 ≠ 0 := by positivity
  have h2j1 : 2 * j + 1 ≠ 0 := by positivity
  have h2j3 : 2 * j + 3 ≠ 0 := by positivity
  have hterm2 : ((n : ℝ) + 3) * gnC F (n + 2) ^ 2 =
      naimarkPoly F.casimir1Val F.casimir2Val (j + 1) / ((j + 1) ^ 2 * (2 * j + 1)) := by
    rw [hC2]; push_cast
    rw [hjn, show (2 * j + 2) / 2 = j + 1 by ring, show 2 * j + 2 - 1 = 2 * j + 1 by ring,
      show 2 * j + 2 + 1 = 2 * j + 3 by ring]
    field_simp [hj1, h2j1, h2j3]
  have hterm1 : ((n : ℝ) - 1) * gnC F n ^ 2 =
      naimarkPoly F.casimir1Val F.casimir2Val j / (j ^ 2 * (2 * j + 1)) := by
    by_cases hgt : F.minSpinTwo < n
    · rw [(gnC_sq_eq F hn hgt).1, hjn]
      have h2jm1 : 2 * j - 1 ≠ 0 := by
        have hn2 : 2 ≤ n := by
          cases F with
          | trivial => exact absurd rfl hnt
          | principal n₀ _ _ => rcases hn with ⟨k, rfl⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
          | complementary _ _ _ => rcases hn with ⟨k, rfl⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      field_simp [hj_pos.ne', h2j1, h2jm1]
    · have heq : n = F.minSpinTwo := le_antisymm (not_lt.mp hgt) (F.minSpinTwo_le_of_hasKType hn)
      have hC0 : gnC F n = 0 := by unfold gnC; rw [if_pos (Or.inl heq.le)]
      have hP0 : naimarkPoly F.casimir1Val F.casimir2Val j = 0 := by
        unfold naimarkPoly
        cases F with
        | trivial => exact absurd rfl hnt
        | principal n₀ ρ _ =>
          simp only [SL2CUnitaryFamily.minSpinTwo] at heq; subst heq
          simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val, j]; ring
        | complementary _ _ _ => simp only [SL2CUnitaryFamily.minSpinTwo] at heq; omega
      rw [hC0, hP0]; simp
  have hA : gnA F n ^ 2 = F.casimir2Val ^ 2 / (j ^ 2 * (j + 1) ^ 2) := by
    have hn0 : n ≠ 0 := by omega
    simp only [gnA, hn0, ↓reduceIte]
    change (F.casimir2Val / (j * (j + 1))) ^ 2 = _
    field_simp [hj_pos.ne', hj1]
  rw [hterm1, hterm2, hA]; unfold naimarkPoly
  field_simp [hj_pos.ne', hj1, h2j1]; ring

/-- Standard `SU(2)` ladder amplitude `√((n - d)(n + d + 2)) / 2` for `J₊ |n, d⟩`. -/
def su2JpAmp (n : ℕ) (d : ℤ) : ℝ := Real.sqrt (((n : ℝ) - (d : ℝ)) * ((n : ℝ) + (d : ℝ) + 2)) / 2
def su2JmAmp (n : ℕ) (d : ℤ) : ℝ := Real.sqrt (((n : ℝ) + (d : ℝ)) * ((n : ℝ) - (d : ℝ) + 2)) / 2
def gnDiagRad (n : ℕ) (d : ℤ) : ℝ := Real.sqrt ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) / 2

lemma su2JpAmp_eq_Jm (n : ℕ) (d : ℤ) : su2JpAmp n d = su2JmAmp n (d + 2) := by
  unfold su2JpAmp su2JmAmp; congr 2; push_cast; ring

/-- The four primitive generators `J₃, J₊, J₋, K₃` on `SL2CModelCarrier F`; `K₊` and `K₋` are
defined as `K₃ ∘ J₊ - J₊ ∘ K₃` and `J₋ ∘ K₃ - K₃ ∘ J₋` so `K₊† = K₋` and `[J_±, K₃] = ∓K_±` hold identically! -/
def gnJ3 (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  sl2cLiftLinear F fun p => (((p.2 : ℝ) / 2 : ℝ) : ℂ) • sl2cBasisOrZero F p

def gnJp (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  sl2cLiftLinear F fun p => ((su2JpAmp p.1 p.2 : ℝ) : ℂ) • sl2cBasisOrZero F (p.1, p.2 + 2)

def gnJm (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  sl2cLiftLinear F fun p => ((su2JmAmp p.1 p.2 : ℝ) : ℂ) • sl2cBasisOrZero F (p.1, p.2 - 2)

def gnK3 (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  sl2cLiftLinear F fun p =>
    (((gnA F p.1 * ((p.2 : ℝ) / 2) : ℝ) : ℂ) • sl2cBasisOrZero F p) -
    (((gnC F (p.1 + 2) * gnDiagRad (p.1 + 2) p.2 : ℝ) : ℂ) • sl2cBasisOrZero F (p.1 + 2, p.2)) -
    (((gnC F p.1 * gnDiagRad p.1 p.2 : ℝ) : ℂ) • sl2cBasisOrZero F (p.1 - 2, p.2))

def gnKp (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  (gnK3 F).comp (gnJp F) - (gnJp F).comp (gnK3 F)

def gnKm (F : SL2CUnitaryFamily) : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F :=
  (gnJm F).comp (gnK3 F) - (gnK3 F).comp (gnJm F)

/-! ### Section 3: Explicit Basis Action of `gnKp`, Hermiticity & `𝔰𝔩(2, ℂ)` Commutation Relations -/

lemma gnJ3_herm (F : SL2CUnitaryFamily) (u v : SL2CModelCarrier F) : ⟪gnJ3 F u, v⟫_ℂ = ⟪u, gnJ3 F v⟫_ℂ :=
  sl2cModel_adj_of_basis F _ _ (fun p hp q hq => by
    simp only [gnJ3, sl2cLiftLinear_basis, sl2cBasisOrZero, hp, hq, ↓reduceDIte,
      inner_smul_left, inner_smul_right, sl2cBasis_inner, Complex.conj_ofReal]
    split_ifs with h
    · subst h; rfl
    · simp) u v

lemma gnJp_adj (F : SL2CUnitaryFamily) (u v : SL2CModelCarrier F) : ⟪gnJp F u, v⟫_ℂ = ⟪u, gnJm F v⟫_ℂ :=
  sl2cModel_adj_of_basis F _ _ (fun p hp q hq => by
    simp only [gnJp, gnJm, sl2cLiftLinear_basis, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← inner_conj_symm _ (sl2cBasis F q hq), sl2cBasisOrZero_inner F hq, sl2cBasisOrZero_inner F hp]
    by_cases h : q.1 = p.1 ∧ q.2 = p.2 + 2
    · rcases h with ⟨h1, h2⟩
      have heq1 : q = (p.1, p.2 + 2) := Prod.ext h1 h2
      have heq2 : p = (q.1, q.2 - 2) := Prod.ext h1.symm (by omega)
      rw [if_pos heq1, if_pos heq2, map_one, mul_one, mul_one, h1, h2, su2JpAmp_eq_Jm]
    · have hne1 : q ≠ (p.1, p.2 + 2) := fun heq => h ⟨by simpa using congr_arg Prod.fst heq, by simpa using congr_arg Prod.snd heq⟩
      have hne2 : p ≠ (q.1, q.2 - 2) := fun heq => h ⟨by simpa using (congr_arg Prod.fst heq).symm, by have := congr_arg Prod.snd heq; dsimp only at this; omega⟩
      rw [if_neg hne1, if_neg hne2, map_zero, mul_zero, mul_zero]) u v

lemma gnK3_herm (F : SL2CUnitaryFamily) (u v : SL2CModelCarrier F) : ⟪gnK3 F u, v⟫_ℂ = ⟪u, gnK3 F v⟫_ℂ :=
  sl2cModel_adj_of_basis F _ _ (fun p hp q hq => by
    simp only [gnK3, sl2cLiftLinear_basis, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [show sl2cBasisOrZero F p = sl2cBasis F p hp from dif_pos hp,
      show sl2cBasisOrZero F q = sl2cBasis F q hq from dif_pos hq]
    have hL1 : ⟪sl2cBasisOrZero F (p.1 + 2, p.2), sl2cBasis F q hq⟫_ℂ = if q = (p.1 + 2, p.2) then 1 else 0 := by
      rw [← inner_conj_symm, sl2cBasisOrZero_inner F hq]; split_ifs <;> simp
    have hL2 : ⟪sl2cBasisOrZero F (p.1 - 2, p.2), sl2cBasis F q hq⟫_ℂ = if q = (p.1 - 2, p.2) then 1 else 0 := by
      rw [← inner_conj_symm, sl2cBasisOrZero_inner F hq]; split_ifs <;> simp
    rw [sl2cBasis_inner F hp hq, sl2cBasisOrZero_inner F hp, sl2cBasisOrZero_inner F hp, hL1, hL2]
    have hmatch1 : (q = (p.1 + 2, p.2)) ↔ (p = (q.1 - 2, q.2) ∧ 2 ≤ q.1) := by
      constructor
      · rintro rfl; exact ⟨Prod.ext (by simp) rfl, by omega⟩
      · rintro ⟨rfl, h2⟩; exact Prod.ext (by omega) rfl
    have hmatch2 : (q = (p.1 - 2, p.2) ∧ 2 ≤ p.1) ↔ (p = (q.1 + 2, q.2)) := by
      constructor
      · rintro ⟨rfl, h2⟩; exact Prod.ext (by omega) rfl
      · rintro rfl; exact ⟨Prod.ext (by simp) rfl, by omega⟩
    have hsmall (n : ℕ) (d : ℤ) (h : n < 2) (hnd : (n, d) ∈ sl2cModelIndices F) : gnC F n * gnDiagRad n d = 0 := by
      have h0 : gnC F n = 0 ∨ gnDiagRad n d = 0 := by
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · left; unfold gnC; rw [if_pos (Or.inl (Nat.zero_le _))]
        · right; rcases hnd.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq
          rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> rw [hdeq] <;> simp [gnDiagRad]
      rcases h0 with h0 | h0 <;> simp [h0]
    by_cases hpq : p = q
    · subst hpq; rfl
    · rw [if_neg hpq]
      by_cases h1 : q = (p.1 + 2, p.2)
      · have hq2 : 2 ≤ q.1 := by rw [h1]; omega
        have hp_eq : p = (q.1 - 2, q.2) := (hmatch1.mp h1).1
        have hne_a : p ≠ (q.1 + 2, q.2) := fun h => by have := congr_arg Prod.fst h; have := congr_arg Prod.fst h1; omega
        have hne_b : q ≠ (p.1 - 2, p.2) := fun h => by have := congr_arg Prod.fst h; have := congr_arg Prod.fst h1; omega
        rw [if_pos h1, if_pos hp_eq, if_neg hne_a, if_neg hne_b, h1]; simp
      · rw [if_neg h1]
        by_cases h2 : p = (q.1 + 2, q.2)
        · have hq_eq : q = (p.1 - 2, p.2) := (hmatch2.mpr h2).1
          have hne_c : p ≠ (q.1 - 2, q.2) := fun h => by have := congr_arg Prod.fst h; have := congr_arg Prod.fst h2; omega
          rw [if_pos h2, if_pos hq_eq, if_neg hne_c, h2]; simp
        · rw [if_neg h2]
          have hA : ((gnC F p.1 * gnDiagRad p.1 p.2 : ℝ) : ℂ) * (if q = (p.1 - 2, p.2) then 1 else 0) = 0 := by
            split_ifs with hq'
            · have hlt : p.1 < 2 := by by_contra hge; exact h2 (hmatch2.mp ⟨hq', not_lt.mp hge⟩)
              rw [hsmall p.1 p.2 hlt hp]; simp
            · simp
          have hB : ((gnC F q.1 * gnDiagRad q.1 q.2 : ℝ) : ℂ) * (if p = (q.1 - 2, q.2) then 1 else 0) = 0 := by
            split_ifs with hp'
            · have hlt : q.1 < 2 := by by_contra hge; exact h1 (hmatch1.mpr ⟨hp', not_lt.mp hge⟩)
              rw [hsmall q.1 q.2 hlt hq]; simp
            · simp
          rw [hA, hB]; simp) u v

lemma gnKp_adj (F : SL2CUnitaryFamily) (u v : SL2CModelCarrier F) : ⟪gnKp F u, v⟫_ℂ = ⟪u, gnKm F v⟫_ℂ := by
  simp only [gnKp, gnKm, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right]
  rw [gnK3_herm, gnJp_adj, gnJp_adj, gnK3_herm]

end
end SymmetryPhysics.Spacetime.Wigner
