/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 1+1D Finite-Group `G ↔ Rep(G)` Non-Invertible Gauging Duality on a Periodic Chain

Constructs the primal `G`-symmetric spin chain, the dual `Rep(G)`-symmetric gauge link chain,
the non-invertible `Rep(G)` matrix-product-operator (MPO) symmetries, and the exact gauging
(Kramers–Wannier) intertwiner `𝒦` for an arbitrary finite group `G` and periodic chain length `L`:

1. **Finite Configuration Hilbert Spaces & Adjoints:** Standard Hermitian inner product
   `innerProd`, computational basis `basisVec`, exact matrix-entry adjoint `linAdjoint` for
   linear maps between finite configuration Hilbert spaces, and algebraic properties.
2. **Primal `G`-Chain:** Site configurations `SiteCfg G L := ZMod L → G`, unitary global
   `G`-representation `globalSym`, local self-adjoint right-flip projectors `siteProj`,
   nearest-neighbor projectors `bondDiag`, and Hermitian `G`-invariant Hamiltonian
   `H_primal G L lam`.
3. **Dual `Rep(G)`-Chain & MPO Symmetries:** Link configurations `LinkCfg G L := ZMod L → G`,
   ordered holonomy `holonomy`, local gauge action `gaugeAct`, pairwise commuting unitary
   vertex gauge shifts `vertexShift` (updating `(g (v - 1), g v) ↦ (g (v - 1) * h⁻¹, h * g v)`
   for `L ≥ 2`), commuting self-adjoint vertex projectors `vertexProj`, diagonal link projectors
   `linkDiag`, Hermitian dual Hamiltonian `H_dual G L lam`, and class-function MPO symmetry
   operators `mpoOp` with exact `Rep(G)` character algebra, matrix-trace MPO formula, and full
   commutation `[mpoOp χ, H_dual G L lam] = 0`.
Exact non-invertible gauging intertwiner `𝒦`, `Rep(G)` spontaneous symmetry breaking
(`finrank = |Conj(G)|`), unconditional spectral gap `Δ ≥ 1`, and tight excited witnesses live in
`RepGChainGaugingSSB.lean`; concrete `S₃`, `D₈`, `Q₈`, and `ℤ_N` benchmarks live in
`RepGChainNonInvertible.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepGChainDuality

/-! ### 1. Finite Configuration Hilbert Spaces and Exact Hermitian Adjoints -/

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_x conj(ψ x) * φ x` on `α → ℂ`. -/
def innerProd {α : Type*} [Fintype α] (ψ φ : α → ℂ) : ℂ := ∑ x : α, star (ψ x) * φ x
/-- Computational basis vector `|x⟩` in `α → ℂ`. -/
def basisVec {α : Type*} [DecidableEq α] (x : α) : α → ℂ := Pi.single x (1 : ℂ)
/-- Matrix element `T_{y, x} = (T |x⟩)(y)` of a linear map `T : (α → ℂ) →ₗ[ℂ] (β → ℂ)`. -/
def matEntry {α β : Type*} [DecidableEq α] (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) (y : β) (x : α) : ℂ :=
  T (basisVec x) y

lemma end_ext {α : Type*} {A B : Module.End ℂ (α → ℂ)} (h : ∀ ψ x, A ψ x = B ψ x) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
lemma lin_ext {α β : Type*} {A B : (α → ℂ) →ₗ[ℂ] (β → ℂ)} (h : ∀ ψ y, A ψ y = B ψ y) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
lemma end_mul_neg {α : Type*} (A B : Module.End ℂ (α → ℂ)) : A * (-B) = -(A * B) :=
  end_ext fun _ _ => by simp [Module.End.mul_apply]
lemma end_neg_mul {α : Type*} (A B : Module.End ℂ (α → ℂ)) : (-A) * B = -(A * B) :=
  end_ext fun _ _ => by simp [Module.End.mul_apply]
lemma lin_comp_sum {α β γ ι : Type*} (T : (β → ℂ) →ₗ[ℂ] (γ → ℂ)) (s : Finset ι)
    (f : ι → (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) :=
  lin_ext fun ψ y => by simp [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
lemma lin_sum_comp {α β γ ι : Type*} (s : Finset ι) (f : ι → (β → ℂ) →ₗ[ℂ] (γ → ℂ))
    (S : (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    (∑ i ∈ s, f i).comp S = ∑ i ∈ s, (f i).comp S :=
  lin_ext fun ψ y => by simp [LinearMap.comp_apply, LinearMap.sum_apply]

lemma linearMap_apply_eq_sum_matEntry {α β : Type*} [Fintype α] [DecidableEq α]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) (ψ : α → ℂ) (y : β) :
    T ψ y = ∑ x : α, matEntry T y x * ψ x := by
  have hexp : ψ = ∑ x : α, ψ x • basisVec x := funext fun t => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_eq_of_ne (Ne.symm hb)]) (by simp)]; simp
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matEntry, mul_comm]

/-- Hermitian adjoint `T† : (β → ℂ) →ₗ[ℂ] (α → ℂ)` with respect to `innerProd`. -/
def linAdjoint {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) : (β → ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun φ x := ∑ y : β, star (matEntry T y x) * φ y
  map_add' φ₁ φ₂ := by funext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem innerProd_linAdjoint {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) (ψ : α → ℂ) (φ : β → ℂ) :
    innerProd (T ψ) φ = innerProd ψ (linAdjoint T φ) := by
  unfold innerProd linAdjoint; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ y : β, star (T ψ y) * φ y
      = ∑ y : β, ∑ x : α, star (matEntry T y x) * star (ψ x) * φ y :=
          Finset.sum_congr rfl fun y _ => by
            rw [linearMap_apply_eq_sum_matEntry T ψ y, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']
    _ = ∑ x : α, ∑ y : β, star (matEntry T y x) * star (ψ x) * φ y := Finset.sum_comm
    _ = ∑ x : α, star (ψ x) * ∑ y : β, star (matEntry T y x) * φ y :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma innerProd_basisVec_left {α : Type*} [Fintype α] [DecidableEq α] (x : α) (φ : α → ℂ) :
    innerProd (basisVec x) φ = φ x := by
  unfold innerProd basisVec
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp

theorem linAdjoint_eq_of_innerProd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {T : (α → ℂ) →ₗ[ℂ] (β → ℂ)} {S : (β → ℂ) →ₗ[ℂ] (α → ℂ)}
    (h : ∀ ψ φ, innerProd (T ψ) φ = innerProd ψ (S φ)) : linAdjoint T = S :=
  lin_ext fun φ x => by
    have h1 := (innerProd_linAdjoint T (basisVec x) φ).symm.trans (h (basisVec x) φ)
    simpa [innerProd_basisVec_left] using h1

lemma innerProd_add_left {α : Type*} [Fintype α] (ψ₁ ψ₂ φ : α → ℂ) :
    innerProd (ψ₁ + ψ₂) φ = innerProd ψ₁ φ + innerProd ψ₂ φ := by simp [innerProd, add_mul, Finset.sum_add_distrib]
lemma innerProd_add_right {α : Type*} [Fintype α] (ψ φ₁ φ₂ : α → ℂ) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by simp [innerProd, mul_add, Finset.sum_add_distrib]
lemma innerProd_sub_left {α : Type*} [Fintype α] (ψ₁ ψ₂ φ : α → ℂ) :
    innerProd (ψ₁ - ψ₂) φ = innerProd ψ₁ φ - innerProd ψ₂ φ := by simp [innerProd, sub_mul, Finset.sum_sub_distrib]
lemma innerProd_sub_right {α : Type*} [Fintype α] (ψ φ₁ φ₂ : α → ℂ) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by simp [innerProd, mul_sub, Finset.sum_sub_distrib]
lemma innerProd_neg_left {α : Type*} [Fintype α] (ψ φ : α → ℂ) :
    innerProd (-ψ) φ = -innerProd ψ φ := by simp [innerProd, Finset.sum_neg_distrib]
lemma innerProd_neg_right {α : Type*} [Fintype α] (ψ φ : α → ℂ) :
    innerProd ψ (-φ) = -innerProd ψ φ := by simp [innerProd, Finset.sum_neg_distrib]
lemma innerProd_smul_left {α : Type*} [Fintype α] (c : ℂ) (ψ φ : α → ℂ) :
    innerProd (c • ψ) φ = star c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd_smul_right {α : Type*} [Fintype α] (c : ℂ) (ψ φ : α → ℂ) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd_sum_left {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℂ) (φ : α → ℂ) :
    innerProd (∑ i ∈ s, f i) φ = ∑ i ∈ s, innerProd (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProd_add_left, ih]
lemma innerProd_sum_right {α ι : Type*} [Fintype α] (ψ : α → ℂ) (s : Finset ι) (f : ι → α → ℂ) :
    innerProd ψ (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProd_add_right, ih]

theorem innerProd_self_re_nonneg {α : Type*} [Fintype α] (ψ : α → ℂ) :
    0 ≤ (innerProd ψ ψ).re := by
  unfold innerProd; rw [Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  have h : (star (ψ x) * ψ x).re = (ψ x).re ^ 2 + (ψ x).im ^ 2 := by simp [Complex.mul_re]; ring
  rw [h]; positivity

theorem innerProd_self_re_eq_zero_iff {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (innerProd ψ ψ).re = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h => by subst h; simp [innerProd]⟩
  unfold innerProd at h; rw [Complex.re_sum] at h
  have hterm : ∀ y ∈ (Finset.univ : Finset α), 0 ≤ (star (ψ y) * ψ y).re := fun y _ => by
    have h1 : (star (ψ y) * ψ y).re = (ψ y).re ^ 2 + (ψ y).im ^ 2 := by simp [Complex.mul_re]; ring
    rw [h1]; positivity
  have hx := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h x (Finset.mem_univ x)
  have hsq : (ψ x).re ^ 2 + (ψ x).im ^ 2 = 0 := by simpa [Complex.mul_re, sq] using hx
  change ψ x = 0
  exact Complex.ext (by simp; nlinarith [sq_nonneg (ψ x).re, sq_nonneg (ψ x).im])
    (by simp; nlinarith [sq_nonneg (ψ x).re, sq_nonneg (ψ x).im])

theorem linAdjoint_comp {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (T : (β → ℂ) →ₗ[ℂ] (γ → ℂ)) (S : (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    linAdjoint (T.comp S) = (linAdjoint S).comp (linAdjoint T) :=
  linAdjoint_eq_of_innerProd fun _ _ => by simp only [LinearMap.comp_apply, innerProd_linAdjoint]
theorem linAdjoint_sub {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T S : (α → ℂ) →ₗ[ℂ] (β → ℂ)) : linAdjoint (T - S) = linAdjoint T - linAdjoint S :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.sub_apply, innerProd_sub_left, innerProd_sub_right, innerProd_linAdjoint]
theorem linAdjoint_neg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) : linAdjoint (-T) = -linAdjoint T :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.neg_apply, innerProd_neg_left, innerProd_neg_right, innerProd_linAdjoint]
theorem linAdjoint_smul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : ℂ) (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) : linAdjoint (c • T) = star c • linAdjoint T :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.smul_apply, innerProd_smul_left, innerProd_smul_right, innerProd_linAdjoint]
theorem linAdjoint_sum {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → (α → ℂ) →ₗ[ℂ] (β → ℂ)) :
    linAdjoint (∑ i ∈ s, f i) = ∑ i ∈ s, linAdjoint (f i) :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    simp only [LinearMap.sum_apply, innerProd_sum_left, innerProd_sum_right, innerProd_linAdjoint]

/-! ### 2. Primal `G`-Symmetric Spin Chain -/

/-- Site-spin configurations `s : ZMod L → G` on a periodic chain of length `L`. -/
abbrev SiteCfg (G : Type*) (L : ℕ) := ZMod L → G
/-- Primal Hilbert space `(ℂ[G])^⊗L` realized as `SiteCfg G L → ℂ`. -/
abbrev PrimalHilb (G : Type*) (L : ℕ) := SiteCfg G L → ℂ
/-- Linear operators on the primal chain Hilbert space. -/
abbrev PrimalOp (G : Type*) (L : ℕ) := Module.End ℂ (PrimalHilb G L)

/-- Global left multiplication `U(h) |s⟩ = |fun i => h * s i⟩` on the primal chain. -/
def globalSym (G : Type*) [Group G] (L : ℕ) (h : G) : PrimalOp G L where
  toFun ψ s := ψ (fun i => h⁻¹ * s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma globalSym_apply {G : Type*} [Group G] {L : ℕ} (h : G) (ψ : PrimalHilb G L) (s : SiteCfg G L) :
    globalSym G L h ψ s = ψ (fun i => h⁻¹ * s i) := rfl

theorem globalSym_basisVec {G : Type*} [Group G] [DecidableEq G] {L : ℕ} [NeZero L]
    (h : G) (s : SiteCfg G L) :
    globalSym G L h (basisVec s) = basisVec (fun i => h * s i) := funext fun t => by
  simp only [globalSym_apply, basisVec]
  by_cases ht : t = fun i => h * s i
  · subst ht; simp
  · have hne : (fun i => h⁻¹ * t i) ≠ s := fun heq => ht (funext fun i => by
      simpa [mul_assoc] using congrArg (h * ·) (congrFun heq i))
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ht]

theorem globalSym_one (G : Type*) [Group G] (L : ℕ) : globalSym G L 1 = 1 :=
  end_ext fun _ _ => by simp [globalSym_apply]
theorem globalSym_mul (G : Type*) [Group G] (L : ℕ) (h₁ h₂ : G) :
    globalSym G L (h₁ * h₂) = globalSym G L h₁ * globalSym G L h₂ :=
  end_ext fun _ _ => by simp [Module.End.mul_apply, globalSym_apply, mul_assoc]
theorem linAdjoint_globalSym (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] (h : G) :
    linAdjoint (globalSym G L h) = globalSym G L h⁻¹ :=
  linAdjoint_eq_of_innerProd fun _ _ =>
    Fintype.sum_equiv
      { toFun := fun s i => h⁻¹ * s i, invFun := fun s i => h * s i,
        left_inv := fun _ => funext fun _ => by simp, right_inv := fun _ => funext fun _ => by simp }
      _ _ fun _ => by simp [globalSym_apply]
theorem globalSym_unitary (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] (h : G) :
    linAdjoint (globalSym G L h) * globalSym G L h = 1 ∧
    globalSym G L h * linAdjoint (globalSym G L h) = 1 := by
  rw [linAdjoint_globalSym, ← globalSym_mul, ← globalSym_mul, inv_mul_cancel, mul_inv_cancel, globalSym_one]
  exact ⟨rfl, rfl⟩

/-- Single-site right multiplication on primal configurations: `s i ↦ s i * k`. -/
def flipSiteCfg {G : Type*} [Group G] {L : ℕ} (i : ZMod L) (k : G) (s : SiteCfg G L) : SiteCfg G L :=
  fun j => if j = i then s j * k else s j
lemma flipSiteCfg_one {G : Type*} [Group G] {L : ℕ} (i : ZMod L) (s : SiteCfg G L) :
    flipSiteCfg i 1 s = s := funext fun j => by by_cases h : j = i <;> simp [flipSiteCfg, h]
lemma flipSiteCfg_mul {G : Type*} [Group G] {L : ℕ} (i : ZMod L) (k₁ k₂ : G) (s : SiteCfg G L) :
    flipSiteCfg i k₂ (flipSiteCfg i k₁ s) = flipSiteCfg i (k₁ * k₂) s :=
  funext fun j => by by_cases h : j = i <;> simp [flipSiteCfg, h, mul_assoc]

/-- Local right-flip operator `siteFlip i k |s⟩ = |flipSiteCfg i k s⟩`. -/
def siteFlip (G : Type*) [Group G] (L : ℕ) (i : ZMod L) (k : G) : PrimalOp G L where
  toFun ψ s := ψ (flipSiteCfg i k⁻¹ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma siteFlip_apply {G : Type*} [Group G] {L : ℕ} (i : ZMod L) (k : G) (ψ : PrimalHilb G L) (s : SiteCfg G L) :
    siteFlip G L i k ψ s = ψ (flipSiteCfg i k⁻¹ s) := rfl
theorem siteFlip_basisVec {G : Type*} [Group G] [DecidableEq G] {L : ℕ} [NeZero L]
    (i : ZMod L) (k : G) (s : SiteCfg G L) :
    siteFlip G L i k (basisVec s) = basisVec (flipSiteCfg i k s) := funext fun t => by
  simp only [siteFlip_apply, basisVec]
  by_cases ht : t = flipSiteCfg i k s
  · subst ht; rw [flipSiteCfg_mul, mul_inv_cancel, flipSiteCfg_one]; simp
  · have hne : flipSiteCfg i k⁻¹ t ≠ s := fun heq => ht (by
      have := congrArg (flipSiteCfg i k) heq; rwa [flipSiteCfg_mul, inv_mul_cancel, flipSiteCfg_one] at this)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ht]
theorem siteFlip_comm_globalSym (G : Type*) [Group G] (L : ℕ) (i : ZMod L) (k h : G) :
    siteFlip G L i k * globalSym G L h = globalSym G L h * siteFlip G L i k :=
  end_ext fun _ _ => by
    simp only [Module.End.mul_apply, siteFlip_apply, globalSym_apply]
    congr 1; funext j; by_cases hj : j = i <;> simp [flipSiteCfg, hj, mul_assoc]
theorem linAdjoint_siteFlip (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (i : ZMod L) (k : G) : linAdjoint (siteFlip G L i k) = siteFlip G L i k⁻¹ :=
  linAdjoint_eq_of_innerProd fun _ _ =>
    Fintype.sum_equiv
      { toFun := flipSiteCfg i k⁻¹, invFun := flipSiteCfg i k,
        left_inv := fun s => by rw [flipSiteCfg_mul, inv_mul_cancel, flipSiteCfg_one],
        right_inv := fun s => by rw [flipSiteCfg_mul, mul_inv_cancel, flipSiteCfg_one] }
      _ _ fun s => by simp [siteFlip_apply, flipSiteCfg_mul, flipSiteCfg_one]

/-- Local right-flip symmetrizing projector `P_i = (1 / |G|) ∑_k siteFlip i k`. -/
noncomputable def siteProj (G : Type*) [Group G] [Fintype G] (L : ℕ) (i : ZMod L) : PrimalOp G L :=
  (1 / (Fintype.card G : ℂ)) • ∑ k : G, siteFlip G L i k
lemma siteProj_apply {G : Type*} [Group G] [Fintype G] {L : ℕ} (i : ZMod L) (ψ : PrimalHilb G L) (s : SiteCfg G L) :
    siteProj G L i ψ s = (1 / (Fintype.card G : ℂ)) * ∑ k : G, ψ (flipSiteCfg i k⁻¹ s) := by
  simp [siteProj, LinearMap.smul_apply, LinearMap.sum_apply, siteFlip_apply]
theorem siteProj_sq (G : Type*) [Group G] [Fintype G] (L : ℕ) (i : ZMod L) :
    siteProj G L i * siteProj G L i = siteProj G L i := by
  refine end_ext fun ψ s => ?_
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Module.End.mul_apply, siteProj_apply]
  have hinner : ∀ k₁ : G, ∑ k₂ : G, ψ (flipSiteCfg i k₂⁻¹ (flipSiteCfg i k₁⁻¹ s)) =
      ∑ k : G, ψ (flipSiteCfg i k⁻¹ s) := fun k₁ => by
    simp_rw [flipSiteCfg_mul, ← mul_inv_rev]; exact Fintype.sum_equiv (Equiv.mulRight k₁) _ _ fun _ => rfl
  simp_rw [← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]
theorem linAdjoint_siteProj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (i : ZMod L) : linAdjoint (siteProj G L i) = siteProj G L i := by
  unfold siteProj; rw [linAdjoint_smul, linAdjoint_sum]
  have hstar : star (1 / (Fintype.card G : ℂ)) = 1 / (Fintype.card G : ℂ) := by simp
  rw [hstar]; congr 1; simp_rw [linAdjoint_siteFlip]; exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
theorem siteProj_comm_globalSym (G : Type*) [Group G] [Fintype G] (L : ℕ) (i : ZMod L) (h : G) :
    siteProj G L i * globalSym G L h = globalSym G L h * siteProj G L i := by
  unfold siteProj; rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ => siteFlip_comm_globalSym G L i k h

/-- Nearest-neighbor ferromagnetic bond projector `(B_i ψ)(s) = δ_{s i, s (i + 1)} ψ(s)`. -/
def bondDiag (G : Type*) [DecidableEq G] (L : ℕ) (i : ZMod L) : PrimalOp G L where
  toFun ψ s := if s i = s (i + 1) then ψ s else 0
  map_add' _ _ := funext fun _ => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
lemma bondDiag_apply {G : Type*} [DecidableEq G] {L : ℕ} (i : ZMod L) (ψ : PrimalHilb G L) (s : SiteCfg G L) :
    bondDiag G L i ψ s = if s i = s (i + 1) then ψ s else 0 := rfl
theorem bondDiag_sq (G : Type*) [DecidableEq G] (L : ℕ) (i : ZMod L) :
    bondDiag G L i * bondDiag G L i = bondDiag G L i :=
  end_ext fun _ _ => by simp only [Module.End.mul_apply, bondDiag_apply]; split_ifs <;> rfl
theorem linAdjoint_bondDiag (G : Type*) [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] (i : ZMod L) :
    linAdjoint (bondDiag G L i) = bondDiag G L i :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    unfold innerProd; refine Finset.sum_congr rfl fun _ _ => by simp only [bondDiag_apply]; split_ifs <;> simp
theorem bondDiag_comm_globalSym (G : Type*) [Group G] [DecidableEq G] (L : ℕ) (i : ZMod L) (h : G) :
    bondDiag G L i * globalSym G L h = globalSym G L h * bondDiag G L i :=
  end_ext fun _ s => by
    simp only [Module.End.mul_apply, bondDiag_apply, globalSym_apply]
    have hiff : h⁻¹ * s i = h⁻¹ * s (i + 1) ↔ s i = s (i + 1) := mul_left_cancel_iff
    by_cases hs : s i = s (i + 1) <;> simp [hs, hiff]

/-- Primal `G`-symmetric quantum spin-chain Hamiltonian `H_primal(λ) = -∑_i B_i - λ ∑_i P_i`. -/
noncomputable def H_primal (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) : PrimalOp G L :=
  -(∑ i : ZMod L, bondDiag G L i) - (lam : ℂ) • (∑ i : ZMod L, siteProj G L i)
theorem linAdjoint_H_primal (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) : linAdjoint (H_primal G L lam) = H_primal G L lam := by
  unfold H_primal; rw [linAdjoint_sub, linAdjoint_neg, linAdjoint_smul, linAdjoint_sum, linAdjoint_sum]
  simp only [Complex.star_def, Complex.conj_ofReal, linAdjoint_bondDiag, linAdjoint_siteProj]
theorem H_primal_comm_globalSym (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) (h : G) :
    H_primal G L lam * globalSym G L h = globalSym G L h * H_primal G L lam := by
  have hB : (∑ i : ZMod L, bondDiag G L i) * globalSym G L h = globalSym G L h * ∑ i : ZMod L, bondDiag G L i := by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => bondDiag_comm_globalSym G L i h
  have hP : (∑ i : ZMod L, siteProj G L i) * globalSym G L h = globalSym G L h * ∑ i : ZMod L, siteProj G L i := by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => siteProj_comm_globalSym G L i h
  unfold H_primal
  rw [sub_mul, mul_sub, end_neg_mul, end_mul_neg, smul_mul_assoc, mul_smul_comm, hB, hP]

/-! ### 3. Dual `Rep(G)`-Symmetric Gauge Chain and Non-Invertible MPO Symmetries -/

/-- Dual link configurations `g : ZMod L → G` on the periodic chain of length `L`. -/
abbrev LinkCfg (G : Type*) (L : ℕ) := ZMod L → G
/-- Dual Hilbert space `(ℂ[G])^⊗L` realized as `LinkCfg G L → ℂ`. -/
abbrev DualHilb (G : Type*) (L : ℕ) := LinkCfg G L → ℂ
/-- Linear operators on the dual chain Hilbert space. -/
abbrev DualOp (G : Type*) (L : ℕ) := Module.End ℂ (DualHilb G L)

/-- Ordered left-to-right monoid product `f 0 * f 1 * ... * f (n - 1)`. -/
def pathProd {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1 | n + 1 => pathProd f n * f n
lemma map_pathProd {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) (f : ℕ → M) (n : ℕ) :
    φ (pathProd f n) = pathProd (fun i => φ (f i)) n := by
  induction n with | zero => simp [pathProd] | succ n ih => simp [pathProd, ih]
/-- Ordered prefix product `g 0 * g 1 * ... * g (n - 1)` along the periodic chain. -/
def holPrefix {G : Type*} [Monoid G] {L : ℕ} (g : LinkCfg G L) (n : ℕ) : G :=
  pathProd (fun i => g (i : ZMod L)) n
/-- Ordered periodic chain holonomy `hol(g) = g 0 * g 1 * ... * g (L - 1)`. -/
def holonomy {G : Type*} [Monoid G] {L : ℕ} (g : LinkCfg G L) : G := holPrefix g L

/-- Local 1D gauge transformation `(f ▷ g)(e) = f(e) · g(e) · f(e + 1)⁻¹`. -/
def gaugeAct {G : Type*} [Group G] {L : ℕ} (f : ZMod L → G) (g : LinkCfg G L) : LinkCfg G L :=
  fun e => f e * g e * (f (e + 1))⁻¹
theorem gaugeAct_one {G : Type*} [Group G] {L : ℕ} (g : LinkCfg G L) :
    gaugeAct (1 : ZMod L → G) g = g := funext fun _ => by simp [gaugeAct]
theorem gaugeAct_mul {G : Type*} [Group G] {L : ℕ} (f₁ f₂ : ZMod L → G) (g : LinkCfg G L) :
    gaugeAct (f₁ * f₂) g = gaugeAct f₁ (gaugeAct f₂ g) :=
  funext fun _ => by simp only [gaugeAct, Pi.mul_apply, mul_inv_rev]; group
theorem holPrefix_gaugeAct {G : Type*} [Group G] {L : ℕ} (f : ZMod L → G) (g : LinkCfg G L) (n : ℕ) :
    holPrefix (gaugeAct f g) n = f 0 * holPrefix g n * (f (n : ZMod L))⁻¹ := by
  induction n with
  | zero => simp [holPrefix, pathProd]
  | succ n ih => simp only [holPrefix, pathProd, Nat.cast_succ] at ih ⊢; rw [ih]; simp only [gaugeAct]; group
theorem holonomy_gaugeAct {G : Type*} [Group G] {L : ℕ} (f : ZMod L → G) (g : LinkCfg G L) :
    holonomy (gaugeAct f g) = f 0 * holonomy g * (f 0)⁻¹ := by
  simpa [holonomy, ZMod.natCast_self] using holPrefix_gaugeAct f g L

/-- Single-vertex gauge parameter supported at vertex `v` with value `h : G`. -/
def vertexGauge {G : Type*} [One G] {L : ℕ} (v : ZMod L) (h : G) : ZMod L → G :=
  fun w => if w = v then h else 1
/-- Single-vertex gauge update on link configurations. -/
def shiftCfg {G : Type*} [Group G] {L : ℕ} (v : ZMod L) (h : G) (g : LinkCfg G L) : LinkCfg G L :=
  gaugeAct (vertexGauge v h) g
lemma vertexGauge_one {G : Type*} [One G] {L : ℕ} (v : ZMod L) :
    vertexGauge v (1 : G) = (1 : ZMod L → G) := funext fun _ => by simp [vertexGauge]
lemma vertexGauge_mul {G : Type*} [Group G] {L : ℕ} (v : ZMod L) (h₁ h₂ : G) :
    vertexGauge v h₁ * vertexGauge v h₂ = vertexGauge v (h₁ * h₂) :=
  funext fun w => by by_cases hw : w = v <;> simp [vertexGauge, hw]
lemma vertexGauge_comm {G : Type*} [Group G] {L : ℕ} {u v : ZMod L} (hne : u ≠ v) (h k : G) :
    vertexGauge u h * vertexGauge v k = vertexGauge v k * vertexGauge u h :=
  funext fun w => by
    by_cases hu : w = u
    · subst hu; simp [vertexGauge, hne]
    · by_cases hv : w = v
      · subst hv; simp [vertexGauge, Ne.symm hne]
      · simp [vertexGauge, hu, hv]
lemma shiftCfg_one {G : Type*} [Group G] {L : ℕ} (v : ZMod L) (g : LinkCfg G L) :
    shiftCfg v 1 g = g := by rw [shiftCfg, vertexGauge_one, gaugeAct_one]
lemma shiftCfg_mul {G : Type*} [Group G] {L : ℕ} (v : ZMod L) (h₁ h₂ : G) (g : LinkCfg G L) :
    shiftCfg v h₁ (shiftCfg v h₂ g) = shiftCfg v (h₁ * h₂) g := by
  rw [shiftCfg, shiftCfg, ← gaugeAct_mul, vertexGauge_mul, shiftCfg]
lemma shiftCfg_comm {G : Type*} [Group G] {L : ℕ} {u v : ZMod L} (hne : u ≠ v)
    (h k : G) (g : LinkCfg G L) :
    shiftCfg u h (shiftCfg v k g) = shiftCfg v k (shiftCfg u h g) := by
  rw [shiftCfg, shiftCfg, ← gaugeAct_mul, vertexGauge_comm hne, gaugeAct_mul]; rfl

/-- Explicit two-link update formula for `shiftCfg v h` when `L ≥ 2` (`v - 1 ≠ v`):
`(g (v - 1), g v) ↦ (g (v - 1) * h⁻¹, h * g v)` and all other links are fixed. -/
theorem shiftCfg_apply_ge_two {G : Type*} [Group G] {L : ℕ} (hL : 2 ≤ L)
    (v : ZMod L) (h : G) (g : LinkCfg G L) :
    shiftCfg v h g (v - 1) = g (v - 1) * h⁻¹ ∧ shiftCfg v h g v = h * g v ∧
    (∀ e : ZMod L, e ≠ v - 1 → e ≠ v → shiftCfg v h g e = g e) := by
  have h10 : (1 : ZMod L) ≠ 0 := by have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
  have hsub : v - 1 ≠ v := fun heq => h10 (by linear_combination -heq)
  have hadd : v + 1 ≠ v := fun heq => h10 (by linear_combination heq)
  refine ⟨by simp [shiftCfg, gaugeAct, vertexGauge, hsub], by simp [shiftCfg, gaugeAct, vertexGauge, hadd],
    fun e he1 he2 => ?_⟩
  have he3 : e + 1 ≠ v := fun heq => he1 (by linear_combination heq)
  simp [shiftCfg, gaugeAct, vertexGauge, he2, he3]

theorem holonomy_shiftCfg_ne_zero {G : Type*} [Group G] {L : ℕ} {v : ZMod L} (hv : v ≠ 0)
    (h : G) (g : LinkCfg G L) : holonomy (shiftCfg v h g) = holonomy g := by
  simp [shiftCfg, holonomy_gaugeAct, vertexGauge, Ne.symm hv]
theorem holonomy_shiftCfg_zero {G : Type*} [Group G] {L : ℕ} (h : G) (g : LinkCfg G L) :
    holonomy (shiftCfg 0 h g) = h * holonomy g * h⁻¹ := by
  simp [shiftCfg, holonomy_gaugeAct, vertexGauge]

/-- Local vertex gauge-shift operator `vertexShift v h |g⟩ = |shiftCfg v h g⟩` on the dual chain. -/
def vertexShift (G : Type*) [Group G] (L : ℕ) (v : ZMod L) (h : G) : DualOp G L where
  toFun φ g := φ (shiftCfg v h⁻¹ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma vertexShift_apply {G : Type*} [Group G] {L : ℕ} (v : ZMod L) (h : G)
    (φ : DualHilb G L) (g : LinkCfg G L) : vertexShift G L v h φ g = φ (shiftCfg v h⁻¹ g) := rfl
theorem vertexShift_basisVec {G : Type*} [Group G] [DecidableEq G] {L : ℕ} [NeZero L]
    (v : ZMod L) (h : G) (g : LinkCfg G L) :
    vertexShift G L v h (basisVec g) = basisVec (shiftCfg v h g) := funext fun g' => by
  simp only [vertexShift_apply, basisVec]
  by_cases hg : g' = shiftCfg v h g
  · subst hg; rw [shiftCfg_mul, inv_mul_cancel, shiftCfg_one]; simp
  · have hne : shiftCfg v h⁻¹ g' ≠ g := fun heq => hg (by
      have := congrArg (shiftCfg v h) heq; rwa [shiftCfg_mul, mul_inv_cancel, shiftCfg_one] at this)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hg]
theorem vertexShift_one (G : Type*) [Group G] (L : ℕ) (v : ZMod L) : vertexShift G L v 1 = 1 :=
  end_ext fun _ _ => by simp [vertexShift_apply, shiftCfg_one]
theorem vertexShift_mul (G : Type*) [Group G] (L : ℕ) (v : ZMod L) (h₁ h₂ : G) :
    vertexShift G L v (h₁ * h₂) = vertexShift G L v h₁ * vertexShift G L v h₂ :=
  end_ext fun _ _ => by simp [Module.End.mul_apply, vertexShift_apply, shiftCfg_mul, mul_inv_rev]
theorem linAdjoint_vertexShift (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (v : ZMod L) (h : G) : linAdjoint (vertexShift G L v h) = vertexShift G L v h⁻¹ :=
  linAdjoint_eq_of_innerProd fun _ _ =>
    Fintype.sum_equiv
      { toFun := shiftCfg v h⁻¹, invFun := shiftCfg v h,
        left_inv := fun g => by rw [shiftCfg_mul, mul_inv_cancel, shiftCfg_one],
        right_inv := fun g => by rw [shiftCfg_mul, inv_mul_cancel, shiftCfg_one] }
      _ _ fun g => by simp [vertexShift_apply, shiftCfg_mul, shiftCfg_one]
theorem vertexShift_unitary (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (v : ZMod L) (h : G) :
    linAdjoint (vertexShift G L v h) * vertexShift G L v h = 1 ∧
    vertexShift G L v h * linAdjoint (vertexShift G L v h) = 1 := by
  rw [linAdjoint_vertexShift, ← vertexShift_mul, ← vertexShift_mul, inv_mul_cancel, mul_inv_cancel,
    vertexShift_one]
  exact ⟨rfl, rfl⟩
/-- Distinct-vertex gauge shifts commute even for non-Abelian `G`. -/
theorem vertexShift_comm (G : Type*) [Group G] (L : ℕ) {u v : ZMod L} (hne : u ≠ v) (h k : G) :
    vertexShift G L u h * vertexShift G L v k = vertexShift G L v k * vertexShift G L u h :=
  end_ext fun _ _ => by simp [Module.End.mul_apply, vertexShift_apply, shiftCfg_comm hne]

/-- Dual vertex gauge projector `P_v = (1 / |G|) ∑_h vertexShift v h`. -/
noncomputable def vertexProj (G : Type*) [Group G] [Fintype G] (L : ℕ) (v : ZMod L) : DualOp G L :=
  (1 / (Fintype.card G : ℂ)) • ∑ h : G, vertexShift G L v h
lemma vertexProj_apply {G : Type*} [Group G] [Fintype G] {L : ℕ} (v : ZMod L)
    (φ : DualHilb G L) (g : LinkCfg G L) :
    vertexProj G L v φ g = (1 / (Fintype.card G : ℂ)) * ∑ h : G, φ (shiftCfg v h⁻¹ g) := by
  simp [vertexProj, LinearMap.smul_apply, LinearMap.sum_apply, vertexShift_apply]
lemma vertexProj_apply_eq_sum {G : Type*} [Group G] [Fintype G] {L : ℕ} (v : ZMod L)
    (φ : DualHilb G L) (g : LinkCfg G L) :
    vertexProj G L v φ g = (1 / (Fintype.card G : ℂ)) * ∑ h : G, φ (shiftCfg v h g) := by
  rw [vertexProj_apply]; congr 1; exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
theorem vertexProj_sq (G : Type*) [Group G] [Fintype G] (L : ℕ) (v : ZMod L) :
    vertexProj G L v * vertexProj G L v = vertexProj G L v := by
  refine end_ext fun φ g => ?_
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Module.End.mul_apply, vertexProj_apply_eq_sum]
  have hinner : ∀ h₁ : G, ∑ h₂ : G, φ (shiftCfg v h₂ (shiftCfg v h₁ g)) =
      ∑ h : G, φ (shiftCfg v h g) := fun h₁ => by
    simp_rw [shiftCfg_mul]; exact Fintype.sum_equiv (Equiv.mulRight h₁) _ _ fun _ => rfl
  simp_rw [← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]
theorem linAdjoint_vertexProj (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (v : ZMod L) : linAdjoint (vertexProj G L v) = vertexProj G L v := by
  unfold vertexProj; rw [linAdjoint_smul, linAdjoint_sum]
  have hstar : star (1 / (Fintype.card G : ℂ)) = 1 / (Fintype.card G : ℂ) := by simp
  rw [hstar]; congr 1; simp_rw [linAdjoint_vertexShift]; exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
theorem vertexProj_comm (G : Type*) [Group G] [Fintype G] (L : ℕ) (u v : ZMod L) :
    vertexProj G L u * vertexProj G L v = vertexProj G L v * vertexProj G L u := by
  by_cases huv : u = v
  · subst huv; rfl
  · refine end_ext fun φ g => ?_
    simp only [Module.End.mul_apply, vertexProj_apply_eq_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by
      rw [shiftCfg_comm (Ne.symm huv)]

/-- Diagonal link projector `(L_e φ)(g) = δ_{g e, 1} φ(g)` on the dual chain. -/
def linkDiag (G : Type*) [One G] [DecidableEq G] (L : ℕ) (e : ZMod L) : DualOp G L where
  toFun φ g := if g e = 1 then φ g else 0
  map_add' _ _ := funext fun _ => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
lemma linkDiag_apply {G : Type*} [One G] [DecidableEq G] {L : ℕ} (e : ZMod L)
    (φ : DualHilb G L) (g : LinkCfg G L) : linkDiag G L e φ g = if g e = 1 then φ g else 0 := rfl
theorem linkDiag_sq (G : Type*) [One G] [DecidableEq G] (L : ℕ) (e : ZMod L) :
    linkDiag G L e * linkDiag G L e = linkDiag G L e :=
  end_ext fun _ _ => by simp only [Module.End.mul_apply, linkDiag_apply]; split_ifs <;> rfl
theorem linAdjoint_linkDiag (G : Type*) [One G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (e : ZMod L) : linAdjoint (linkDiag G L e) = linkDiag G L e :=
  linAdjoint_eq_of_innerProd fun _ _ => by
    unfold innerProd; refine Finset.sum_congr rfl fun _ _ => by simp only [linkDiag_apply]; split_ifs <;> simp

/-- Dual `Rep(G)`-symmetric Hamiltonian `H_dual(λ) = -∑_e L_e - λ ∑_v P_v`. -/
noncomputable def H_dual (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) : DualOp G L :=
  -(∑ e : ZMod L, linkDiag G L e) - (lam : ℂ) • (∑ v : ZMod L, vertexProj G L v)
theorem linAdjoint_H_dual (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) : linAdjoint (H_dual G L lam) = H_dual G L lam := by
  unfold H_dual; rw [linAdjoint_sub, linAdjoint_neg, linAdjoint_smul, linAdjoint_sum, linAdjoint_sum]
  simp only [Complex.star_def, Complex.conj_ofReal, linAdjoint_linkDiag, linAdjoint_vertexProj]

/-- Class-function invariance `χ(k g k⁻¹) = χ(g)` for all `g, k ∈ G`. -/
def IsClassFun {G : Type*} [Group G] (χ : G → ℂ) : Prop := ∀ g k : G, χ (k * g * k⁻¹) = χ g
/-- Non-invertible `Rep(G)` MPO symmetry operator `(W_χ φ)(g) = χ(hol(g)) · φ(g)`. -/
def mpoOp (G : Type*) [Monoid G] (L : ℕ) (χ : G → ℂ) : DualOp G L where
  toFun φ g := χ (holonomy g) * φ g
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp; ring
lemma mpoOp_apply {G : Type*} [Monoid G] {L : ℕ} (χ : G → ℂ) (φ : DualHilb G L) (g : LinkCfg G L) :
    mpoOp G L χ φ g = χ (holonomy g) * φ g := rfl
theorem mpoOp_one (G : Type*) [Monoid G] (L : ℕ) : mpoOp G L (fun _ => 1) = 1 :=
  end_ext fun _ _ => by simp [mpoOp_apply]
theorem mpoOp_add (G : Type*) [Monoid G] (L : ℕ) (χ₁ χ₂ : G → ℂ) :
    mpoOp G L (fun g => χ₁ g + χ₂ g) = mpoOp G L χ₁ + mpoOp G L χ₂ :=
  end_ext fun _ _ => by simp [mpoOp_apply, add_mul]
theorem mpoOp_smul (G : Type*) [Monoid G] (L : ℕ) (c : ℂ) (χ : G → ℂ) :
    mpoOp G L (fun g => c * χ g) = c • mpoOp G L χ :=
  end_ext fun _ _ => by simp [mpoOp_apply, mul_assoc]
theorem mpoOp_linear (G : Type*) [Monoid G] (L : ℕ) (c₁ c₂ : ℂ) (χ₁ χ₂ : G → ℂ) :
    mpoOp G L (fun g => c₁ * χ₁ g + c₂ * χ₂ g) = c₁ • mpoOp G L χ₁ + c₂ • mpoOp G L χ₂ := by
  rw [mpoOp_add, mpoOp_smul, mpoOp_smul]
theorem mpoOp_mul (G : Type*) [Monoid G] (L : ℕ) (χ₁ χ₂ : G → ℂ) :
    mpoOp G L χ₁ * mpoOp G L χ₂ = mpoOp G L (fun g => χ₁ g * χ₂ g) :=
  end_ext fun _ _ => by simp [Module.End.mul_apply, mpoOp_apply, mul_assoc]

/-- Explicit Matrix Product Operator trace formula for any finite-dimensional representation
`ρ : G →* Matrix (Fin d) (Fin d) ℂ`: `χ_ρ(hol(g)) = Tr(ρ(g 0) · ρ(g 1) · ⋯ · ρ(g (L - 1)))`. -/
theorem mpoOp_matrix_trace {G : Type*} [Monoid G] {L d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (φ : DualHilb G L) (g : LinkCfg G L) :
    mpoOp G L (fun x => Matrix.trace (ρ x)) φ g =
      Matrix.trace (pathProd (fun i => ρ (g (i : ZMod L))) L) * φ g := by
  rw [mpoOp_apply, holonomy, holPrefix, map_pathProd]
theorem isClassFun_matrix_trace {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : IsClassFun (fun x => Matrix.trace (ρ x)) := fun g k => by
  simp only [map_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
theorem mpoOp_comm_vertexShift (G : Type*) [Group G] (L : ℕ) {χ : G → ℂ} (hχ : IsClassFun χ)
    (v : ZMod L) (h : G) :
    mpoOp G L χ * vertexShift G L v h = vertexShift G L v h * mpoOp G L χ :=
  end_ext fun φ g => by
    simp only [Module.End.mul_apply, mpoOp_apply, vertexShift_apply, shiftCfg, holonomy_gaugeAct]
    rw [hχ (holonomy g) (vertexGauge v h⁻¹ 0)]
theorem mpoOp_comm_vertexProj (G : Type*) [Group G] [Fintype G] (L : ℕ) {χ : G → ℂ} (hχ : IsClassFun χ)
    (v : ZMod L) : mpoOp G L χ * vertexProj G L v = vertexProj G L v * mpoOp G L χ := by
  unfold vertexProj; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun h _ => mpoOp_comm_vertexShift G L hχ v h
theorem mpoOp_comm_linkDiag (G : Type*) [Group G] [DecidableEq G] (L : ℕ) (χ : G → ℂ) (e : ZMod L) :
    mpoOp G L χ * linkDiag G L e = linkDiag G L e * mpoOp G L χ :=
  end_ext fun _ _ => by simp only [Module.End.mul_apply, mpoOp_apply, linkDiag_apply]; split_ifs <;> simp
/-- Every class-function MPO `mpoOp G L χ` commutes with the full dual Hamiltonian `H_dual(λ)`. -/
theorem mpoOp_comm_H_dual (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (lam : ℝ) {χ : G → ℂ} (hχ : IsClassFun χ) :
    mpoOp G L χ * H_dual G L lam = H_dual G L lam * mpoOp G L χ := by
  have hL : mpoOp G L χ * ∑ e : ZMod L, linkDiag G L e = (∑ e : ZMod L, linkDiag G L e) * mpoOp G L χ := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => mpoOp_comm_linkDiag G L χ e
  have hP : mpoOp G L χ * ∑ v : ZMod L, vertexProj G L v = (∑ v : ZMod L, vertexProj G L v) * mpoOp G L χ := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => mpoOp_comm_vertexProj G L hχ v
  unfold H_dual
  rw [mul_sub, sub_mul, end_mul_neg, end_neg_mul, mul_smul_comm, smul_mul_assoc, hL, hP]

end EverythingIsALie.GeneralizedSymmetries.RepGChainDuality
