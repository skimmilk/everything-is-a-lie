/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kitaev's Finite-Group Quantum Double Lattice Model `H_{𝒟(G)}` on `T²(L_x, L_y)`

Constructs Kitaev's non-Abelian quantum double lattice gauge theory `H_{𝒟(G)}` on an arbitrary
periodic square torus `T²(L_x, L_y)` for any finite group `G`:

1. **Lattice, Local Gauge Action, and Commuting Projectors:** Oriented torus edges `E`,
   gauge configurations `Config G Lx Ly`, Hilbert space `Hilb G Lx Ly`, left group action
   `gaugeAct` of `V → G`, self-adjoint vertex Gauss-law projectors `starProj v`, gauge-covariant
   plaquette holonomies `plaqHol`, self-adjoint zero-flux projectors `plaqProj p`, exact
   commutativity `[starProj v, plaqProj p] = 0`, and Hamiltonian `H_QD = -∑_v A_v - ∑_p B_p`.
2. **2D Spanning-Tree Gauge Fixing & Exact Topological Ground-State Degeneracy:** Every flat
   connection is gauge-equivalent to `canonFlat (holX U) (holY U)` with commuting holonomies,
   and two canonical flat connections are gauge-equivalent iff their holonomy pairs are
   simultaneously conjugate in `G`. Proves the volume-independent exact degeneracy formula
   `Module.finrank ℂ (groundSpaceQD G Lx Ly) = Fintype.card (Quotient (commPairConjSetoid G))`.

Unconditional volume-uniform spectral gap (`Δ ≥ 1`), excited-state witnesses (`E₀ + 2` for all
nontrivial `G` and tight `E₀ + 1` for `S₃`), concrete group benchmarks (`ℤ_N`, `S₃`, `D₈`, `Q₈`),
non-Abelian `Rep(G)` Wilson-loop operators, and the master theorem live in
`KitaevQuantumDoubleLattice.lean`.
-/

namespace EverythingIsALie.Gauge.QuantumDoubleLattice

/-! ### 1. 2D Periodic Torus Lattice, Gauge Action, Projectors, and Hamiltonian -/

/-- Vertices of the periodic `L_x × L_y` square torus. -/
abbrev V (Lx Ly : ℕ) := ZMod Lx × ZMod Ly
/-- Plaquettes of the periodic `L_x × L_y` square torus, indexed by bottom-left vertex. -/
abbrev P (Lx Ly : ℕ) := ZMod Lx × ZMod Ly
/-- Oriented edges: `false` = horizontal `(x, y) → (x + 1, y)`, `true` = vertical `(x, y) → (x, y + 1)`. -/
abbrev E (Lx Ly : ℕ) := V Lx Ly × Bool
/-- `G`-valued lattice gauge configurations on `T²(L_x, L_y)`. -/
abbrev Config (G : Type*) (Lx Ly : ℕ) := E Lx Ly → G
/-- Many-body Hilbert space `(ℂ[G])^⊗|E|` realized as `Config G Lx Ly → ℂ`. -/
abbrev Hilb (G : Type*) (Lx Ly : ℕ) := Config G Lx Ly → ℂ
/-- Linear operators on `Hilb G Lx Ly`. -/
abbrev Op (G : Type*) (Lx Ly : ℕ) := Module.End ℂ (Hilb G Lx Ly)

/-- Source vertex of an oriented edge. -/
def src {Lx Ly : ℕ} (e : E Lx Ly) : V Lx Ly := e.1
/-- Target vertex of an oriented edge. -/
def dst {Lx Ly : ℕ} : E Lx Ly → V Lx Ly
  | ((x, y), false) => (x + 1, y)
  | ((x, y), true)  => (x, y + 1)

lemma op_ext {G : Type*} {Lx Ly : ℕ} {A B : Op G Lx Ly}
    (h : ∀ (ψ : Hilb G Lx Ly) (U : Config G Lx Ly), A ψ U = B ψ U) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_U conj(ψ(U)) φ(U)` on `Hilb G Lx Ly`. -/
def innerProd {G : Type*} [Fintype G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (ψ φ : Hilb G Lx Ly) : ℂ := ∑ U : Config G Lx Ly, star (ψ U) * φ U
/-- Local gauge transformation `(g ▷ U)(u → w) = g(u) · U(u → w) · g(w)⁻¹`. -/
def gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ} (g : V Lx Ly → G) (U : Config G Lx Ly) :
    Config G Lx Ly := fun e => g (src e) * U e * (g (dst e))⁻¹
theorem gaugeAct_one {G : Type*} [Group G] {Lx Ly : ℕ} (U : Config G Lx Ly) :
    gaugeAct (1 : V Lx Ly → G) U = U := by funext e; simp [gaugeAct]
theorem gaugeAct_mul {G : Type*} [Group G] {Lx Ly : ℕ} (g₁ g₂ : V Lx Ly → G) (U : Config G Lx Ly) :
    gaugeAct (g₁ * g₂) U = gaugeAct g₁ (gaugeAct g₂ U) := by
  funext e; simp only [gaugeAct, Pi.mul_apply, mul_inv_rev]; group

/-- Gauge parameter supported at a single vertex `v` with value `k : G`. -/
def vertexGauge {G : Type*} [One G] {Lx Ly : ℕ} (v : V Lx Ly) (k : G) : V Lx Ly → G :=
  fun w => if w = v then k else 1
/-- Single-vertex local gauge transformation at `v` by `k : G`. -/
def vertexAct {G : Type*} [Group G] {Lx Ly : ℕ} (v : V Lx Ly) (k : G) (U : Config G Lx Ly) :
    Config G Lx Ly := gaugeAct (vertexGauge v k) U
lemma vertexGauge_one {G : Type*} [One G] {Lx Ly : ℕ} (v : V Lx Ly) :
    vertexGauge v (1 : G) = (1 : V Lx Ly → G) := by funext w; simp [vertexGauge]
lemma vertexGauge_mul {G : Type*} [Group G] {Lx Ly : ℕ} (v : V Lx Ly) (k₁ k₂ : G) :
    vertexGauge v k₁ * vertexGauge v k₂ = vertexGauge v (k₁ * k₂) := by
  funext w; by_cases h : w = v <;> simp [vertexGauge, h]
lemma vertexGauge_comm {G : Type*} [Group G] {Lx Ly : ℕ} {v w : V Lx Ly} (hne : v ≠ w) (k₁ k₂ : G) :
    vertexGauge v k₁ * vertexGauge w k₂ = vertexGauge w k₂ * vertexGauge v k₁ := by
  funext u; by_cases hv : u = v
  · subst hv; simp [vertexGauge, hne]
  · by_cases hw : u = w
    · subst hw; simp [vertexGauge, Ne.symm hne]
    · simp [vertexGauge, hv, hw]
lemma vertexAct_one {G : Type*} [Group G] {Lx Ly : ℕ} (v : V Lx Ly) (U : Config G Lx Ly) :
    vertexAct v 1 U = U := by rw [vertexAct, vertexGauge_one, gaugeAct_one]
lemma vertexAct_mul {G : Type*} [Group G] {Lx Ly : ℕ} (v : V Lx Ly) (k₁ k₂ : G) (U : Config G Lx Ly) :
    vertexAct v k₁ (vertexAct v k₂ U) = vertexAct v (k₁ * k₂) U := by
  rw [vertexAct, vertexAct, ← gaugeAct_mul, vertexGauge_mul, vertexAct]
lemma vertexAct_comm {G : Type*} [Group G] {Lx Ly : ℕ} {v w : V Lx Ly} (hne : v ≠ w)
    (k₁ k₂ : G) (U : Config G Lx Ly) :
    vertexAct v k₁ (vertexAct w k₂ U) = vertexAct w k₂ (vertexAct v k₁ U) := by
  rw [vertexAct, vertexAct, ← gaugeAct_mul, vertexGauge_comm hne, gaugeAct_mul]; rfl

/-- Bijection on `Config G Lx Ly` induced by `vertexAct v k`. -/
def vertexActEquiv {G : Type*} [Group G] {Lx Ly : ℕ} (v : V Lx Ly) (k : G) :
    Config G Lx Ly ≃ Config G Lx Ly where
  toFun := vertexAct v k; invFun := vertexAct v k⁻¹
  left_inv U := by rw [vertexAct_mul, inv_mul_cancel, vertexAct_one]
  right_inv U := by rw [vertexAct_mul, mul_inv_cancel, vertexAct_one]
/-- Vertex Gauss-law projector `(A_v ψ)(U) = (1 / |G|) ∑_{k ∈ G} ψ(vertexAct v k U)`. -/
noncomputable def starProj (G : Type*) [Group G] [Fintype G] (Lx Ly : ℕ) (v : V Lx Ly) :
    Op G Lx Ly where
  toFun ψ U := (1 / (Fintype.card G : ℂ)) * ∑ k : G, ψ (vertexAct v k U)
  map_add' ψ φ := by funext U; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c ψ := by funext U; simp [Finset.mul_sum]; ring_nf
lemma starProj_apply {G : Type*} [Group G] [Fintype G] {Lx Ly : ℕ}
    (v : V Lx Ly) (ψ : Hilb G Lx Ly) (U : Config G Lx Ly) :
    starProj G Lx Ly v ψ U = (1 / (Fintype.card G : ℂ)) * ∑ k : G, ψ (vertexAct v k U) := rfl
theorem starProj_sq (G : Type*) [Group G] [Fintype G] (Lx Ly : ℕ) (v : V Lx Ly) :
    starProj G Lx Ly v * starProj G Lx Ly v = starProj G Lx Ly v := by
  refine op_ext fun ψ U => ?_
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Module.End.mul_apply, starProj_apply]
  have hinner : ∀ k₁ : G, ∑ k₂ : G, ψ (vertexAct v k₂ (vertexAct v k₁ U)) =
      ∑ k : G, ψ (vertexAct v k U) := fun k₁ => by
    simp_rw [vertexAct_mul]; exact Fintype.sum_equiv (Equiv.mulRight k₁) _ _ fun _ => rfl
  simp_rw [← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
theorem starProj_comm (G : Type*) [Group G] [Fintype G] (Lx Ly : ℕ) (v w : V Lx Ly) :
    starProj G Lx Ly v * starProj G Lx Ly w = starProj G Lx Ly w * starProj G Lx Ly v := by
  by_cases hvw : v = w
  · subst hvw; rfl
  · refine op_ext fun ψ U => ?_
    simp only [Module.End.mul_apply, starProj_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1; congr 1
    exact Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => by
      rw [vertexAct_comm (Ne.symm hvw)]

/-- `starProj v` is self-adjoint with respect to `innerProd`. -/
theorem innerProd_starProj {G : Type*} [Group G] [Fintype G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : V Lx Ly) (ψ φ : Hilb G Lx Ly) :
    innerProd (starProj G Lx Ly v ψ) φ = innerProd ψ (starProj G Lx Ly v φ) := by
  unfold innerProd
  have htermL : ∀ U : Config G Lx Ly, star (starProj G Lx Ly v ψ U) * φ U =
      ∑ k : G, (1 / (Fintype.card G : ℂ)) * (star (ψ (vertexAct v k U)) * φ U) := fun U => by
    simp only [starProj_apply, Complex.star_def, map_mul, map_div₀, map_one, map_natCast,
      map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have htermR : ∀ U : Config G Lx Ly, star (ψ U) * starProj G Lx Ly v φ U =
      ∑ k : G, (1 / (Fintype.card G : ℂ)) * (star (ψ U) * φ (vertexAct v k U)) := fun U => by
    simp only [starProj_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [htermL, htermR]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have hreindex : ∀ k : G,
      ∑ U : Config G Lx Ly, (1 / (Fintype.card G : ℂ)) * (star (ψ (vertexAct v k U)) * φ U) =
      ∑ U : Config G Lx Ly, (1 / (Fintype.card G : ℂ)) * (star (ψ U) * φ (vertexAct v k⁻¹ U)) := fun k =>
    Fintype.sum_equiv (vertexActEquiv v k) _ _ fun U => by
      change _ = (1 / (Fintype.card G : ℂ)) * (star (ψ (vertexAct v k U)) * φ (vertexAct v k⁻¹ (vertexAct v k U)))
      rw [vertexAct_mul, inv_mul_cancel, vertexAct_one]
  exact (Finset.sum_congr rfl fun k _ => hreindex k).trans
    (Fintype.sum_equiv (Equiv.inv G) _ _ fun k => by simp)

/-- Oriented plaquette holonomy `W_p(U) = U(bot) · U(right) · U(top)⁻¹ · U(left)⁻¹`. -/
def plaqHol {G : Type*} [Group G] {Lx Ly : ℕ} (U : Config G Lx Ly) (p : P Lx Ly) : G :=
  U ((p.1, p.2), false) * U ((p.1 + 1, p.2), true) *
    (U ((p.1, p.2 + 1), false))⁻¹ * (U ((p.1, p.2), true))⁻¹
/-- Gauge covariance of plaquette holonomy: `W_p(g ▷ U) = g(p) · W_p(U) · g(p)⁻¹`. -/
theorem plaqHol_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ}
    (g : V Lx Ly → G) (U : Config G Lx Ly) (p : P Lx Ly) :
    plaqHol (gaugeAct g U) p = g p * plaqHol U p * (g p)⁻¹ := by
  simp only [plaqHol, gaugeAct, src, dst, mul_inv_rev, inv_inv]; group
/-- Zero-flux condition `W_p(U) = 1` is strictly gauge-invariant. -/
theorem plaqHol_gaugeAct_eq_one_iff {G : Type*} [Group G] {Lx Ly : ℕ}
    (g : V Lx Ly → G) (U : Config G Lx Ly) (p : P Lx Ly) :
    plaqHol (gaugeAct g U) p = 1 ↔ plaqHol U p = 1 := by
  rw [plaqHol_gaugeAct]
  exact ⟨fun h => by simpa [mul_assoc] using congrArg (fun x => (g p)⁻¹ * x * g p) h, fun h => by simp [h]⟩
/-- Plaquette zero-flux projector `(B_p ψ)(U) = δ_{W_p(U), 1} ψ(U)`. -/
def plaqProj (G : Type*) [Group G] [DecidableEq G] (Lx Ly : ℕ) (p : P Lx Ly) : Op G Lx Ly where
  toFun ψ U := if plaqHol U p = 1 then ψ U else 0
  map_add' ψ φ := by funext U; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by funext U; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma plaqProj_apply {G : Type*} [Group G] [DecidableEq G] {Lx Ly : ℕ}
    (p : P Lx Ly) (ψ : Hilb G Lx Ly) (U : Config G Lx Ly) :
    plaqProj G Lx Ly p ψ U = if plaqHol U p = 1 then ψ U else 0 := rfl
theorem plaqProj_sq (G : Type*) [Group G] [DecidableEq G] (Lx Ly : ℕ) (p : P Lx Ly) :
    plaqProj G Lx Ly p * plaqProj G Lx Ly p = plaqProj G Lx Ly p :=
  op_ext fun ψ U => by simp only [Module.End.mul_apply, plaqProj_apply]; split_ifs <;> rfl
theorem plaqProj_comm (G : Type*) [Group G] [DecidableEq G] (Lx Ly : ℕ) (p q : P Lx Ly) :
    plaqProj G Lx Ly p * plaqProj G Lx Ly q = plaqProj G Lx Ly q * plaqProj G Lx Ly p :=
  op_ext fun ψ U => by simp only [Module.End.mul_apply, plaqProj_apply]; split_ifs <;> rfl
/-- `plaqProj p` is self-adjoint with respect to `innerProd`. -/
theorem innerProd_plaqProj {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (p : P Lx Ly) (ψ φ : Hilb G Lx Ly) :
    innerProd (plaqProj G Lx Ly p ψ) φ = innerProd ψ (plaqProj G Lx Ly p φ) := by
  unfold innerProd; refine Finset.sum_congr rfl fun U _ => ?_
  simp only [plaqProj_apply]; split_ifs <;> simp
/-- Exact commutativity `[A_v, B_p] = 0` for every vertex `v` and plaquette `p`. -/
theorem starProj_plaqProj_comm (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) (v : V Lx Ly) (p : P Lx Ly) :
    starProj G Lx Ly v * plaqProj G Lx Ly p = plaqProj G Lx Ly p * starProj G Lx Ly v := by
  refine op_ext fun ψ U => ?_; simp only [Module.End.mul_apply, starProj_apply, plaqProj_apply]
  have hinv : ∀ k : G, plaqHol (vertexAct v k U) p = 1 ↔ plaqHol U p = 1 :=
    fun k => plaqHol_gaugeAct_eq_one_iff (vertexGauge v k) U p
  by_cases hp : plaqHol U p = 1 <;> simp [hp, hinv]

/-- Kitaev's finite-group Quantum Double Hamiltonian `H_{𝒟(G)} = -∑_v A_v - ∑_p B_p`. -/
noncomputable def H_QD (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Op G Lx Ly :=
  -(∑ v : V Lx Ly, starProj G Lx Ly v) - (∑ p : P Lx Ly, plaqProj G Lx Ly p)
/-- Exact ground-state energy `E₀ = -2 L_x L_y`. -/
def groundEnergyQD (Lx Ly : ℕ) : ℝ := -(2 * (Lx : ℝ) * (Ly : ℝ))
/-- Ground-state subspace `{ψ | ∀ v, A_v ψ = ψ ∧ ∀ p, B_p ψ = ψ}`. -/
def groundSpaceQD (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) : Submodule ℂ (Hilb G Lx Ly) where
  carrier := {ψ | (∀ v, starProj G Lx Ly v ψ = ψ) ∧ (∀ p, plaqProj G Lx Ly p ψ = ψ)}
  add_mem' hψ hφ := ⟨fun v => by rw [map_add, hψ.1 v, hφ.1 v], fun p => by rw [map_add, hψ.2 p, hφ.2 p]⟩
  zero_mem' := ⟨fun v => by simp, fun p => by simp⟩
  smul_mem' _ _ hψ := ⟨fun v => by rw [map_smul, hψ.1 v], fun p => by rw [map_smul, hψ.2 p]⟩

lemma comm_H_QD {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (T : Op G Lx Ly)
    (hA : ∀ v, T * starProj G Lx Ly v = starProj G Lx Ly v * T)
    (hB : ∀ p, T * plaqProj G Lx Ly p = plaqProj G Lx Ly p * T) :
    T * H_QD G Lx Ly = H_QD G Lx Ly * T := by
  have hS : T * ∑ v : V Lx Ly, starProj G Lx Ly v = (∑ v : V Lx Ly, starProj G Lx Ly v) * T := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => hA v
  have hP : T * ∑ p : P Lx Ly, plaqProj G Lx Ly p = (∑ p : P Lx Ly, plaqProj G Lx Ly p) * T := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => hB p
  refine op_ext fun ψ U => ?_
  have h1 := congrFun (LinearMap.congr_fun hS ψ) U; have h2 := congrFun (LinearMap.congr_fun hP ψ) U
  simp only [H_QD, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    map_sub, map_neg, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢
  rw [h1, h2]

theorem H_QD_groundSpace {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {ψ : Hilb G Lx Ly} (hψ : ψ ∈ groundSpaceQD G Lx Ly) :
    H_QD G Lx Ly ψ = (groundEnergyQD Lx Ly : ℂ) • ψ := by
  simp only [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    hψ.1, hψ.2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, groundEnergyQD]
  ext U; simp; ring

theorem innerProd_H_QD {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ψ φ : Hilb G Lx Ly) :
    innerProd (H_QD G Lx Ly ψ) φ = innerProd ψ (H_QD G Lx Ly φ) := by
  have hL : innerProd (H_QD G Lx Ly ψ) φ =
      -(∑ v : V Lx Ly, innerProd (starProj G Lx Ly v ψ) φ) -
       (∑ p : P Lx Ly, innerProd (plaqProj G Lx Ly p ψ) φ) := by
    unfold innerProd
    simp only [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Complex.star_def, map_sub, map_neg, map_sum,
      sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1; · congr 1; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hR : innerProd ψ (H_QD G Lx Ly φ) =
      -(∑ v : V Lx Ly, innerProd ψ (starProj G Lx Ly v φ)) -
       (∑ p : P Lx Ly, innerProd ψ (plaqProj G Lx Ly p φ)) := by
    unfold innerProd
    simp only [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1; · congr 1; exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hL, hR]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun v _ => innerProd_starProj v ψ φ
  · exact Finset.sum_congr rfl fun p _ => innerProd_plaqProj p ψ φ

/-! ### 2. 2D Spanning-Tree Gauge Fixing & Exact Topological Ground-State Degeneracy -/

/-- Flat `G`-gauge connections (`W_p(U) = 1` on every plaquette). -/
abbrev IsFlat {G : Type*} [Group G] {Lx Ly : ℕ} (U : Config G Lx Ly) : Prop :=
  ∀ p : P Lx Ly, plaqHol U p = 1
lemma isFlat_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ}
    (g : V Lx Ly → G) {U : Config G Lx Ly} (hU : IsFlat U) : IsFlat (gaugeAct g U) :=
  fun p => (plaqHol_gaugeAct_eq_one_iff g U p).mpr (hU p)
/-- Ordered left-to-right product `f 0 * f 1 * ... * f (n - 1)`. -/
def pathProd {G : Type*} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1 | n + 1 => pathProd f n * f n
private lemma pathProd_eq_pred {G : Type*} [Monoid G] (f : ℕ → G) {n : ℕ} (hn : 0 < n) :
    pathProd f n = pathProd f (n - 1) * f (n - 1) := by cases n with | zero => omega | succ _ => rfl
/-- Horizontal parallel transport from `(0, 0)` to `(n, 0)` along `y = 0`. -/
def horizPath {G : Type*} [Monoid G] {Lx Ly : ℕ} (U : Config G Lx Ly) (n : ℕ) : G :=
  pathProd (fun i => U (((i : ZMod Lx), 0), false)) n
/-- Vertical parallel transport from `(x, 0)` to `(x, m)` along column `x`. -/
def vertPath {G : Type*} [Monoid G] {Lx Ly : ℕ} (U : Config G Lx Ly) (x : ZMod Lx) (m : ℕ) : G :=
  pathProd (fun j => U ((x, (j : ZMod Ly)), true)) m
/-- Non-contractible `x`-cycle holonomy `∏_{i=0}^{L_x - 1} U((i, 0), false)`. -/
def holX {G : Type*} [Monoid G] {Lx Ly : ℕ} (U : Config G Lx Ly) : G := horizPath U Lx
/-- Non-contractible `y`-cycle holonomy `∏_{j=0}^{L_y - 1} U((0, j), true)`. -/
def holY {G : Type*} [Monoid G] {Lx Ly : ℕ} (U : Config G Lx Ly) : G := vertPath U 0 Ly
/-- Spanning-tree parallel transport `g_T(x, y)` rooted at `(0, 0)`. -/
def treeTrans {G : Type*} [Monoid G] {Lx Ly : ℕ} (U : Config G Lx Ly) (v : V Lx Ly) : G :=
  horizPath U v.1.val * vertPath U v.1 v.2.val
/-- Canonical flat connection supported on the seams `x = -1` and `y = -1`. -/
def canonFlat {G : Type*} [One G] {Lx Ly : ℕ} (a b : G) : Config G Lx Ly
  | ((x, _), false) => if x = -1 then a else 1
  | ((_, y), true)  => if y = -1 then b else 1

theorem isFlat_canonFlat_iff {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (a b : G) :
    IsFlat (canonFlat (Lx := Lx) (Ly := Ly) a b) ↔ a * b = b * a := by
  constructor
  · intro hfl; have h := hfl (-1, -1); simp only [plaqHol, canonFlat, ite_true] at h
    simpa [mul_assoc] using congrArg (· * b * a) h
  · intro hcomm ⟨x, y⟩; simp only [plaqHol, canonFlat]
    by_cases hx : x = -1 <;> by_cases hy : y = -1
    · simp only [hx, hy, ite_true]
      calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [hcomm]
        _ = 1 := by group
    all_goals simp [hx, hy]

private lemma horizPath_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ}
    (g : V Lx Ly → G) (U : Config G Lx Ly) (n : ℕ) :
    horizPath (gaugeAct g U) n = g (0, 0) * horizPath U n * (g ((n : ZMod Lx), 0))⁻¹ := by
  induction n with
  | zero => simp [horizPath, pathProd]
  | succ n ih => simp only [horizPath, pathProd, Nat.cast_succ] at ih ⊢; rw [ih]; simp only [gaugeAct, src, dst]; group
private lemma vertPath_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ}
    (g : V Lx Ly → G) (U : Config G Lx Ly) (x : ZMod Lx) (m : ℕ) :
    vertPath (gaugeAct g U) x m = g (x, 0) * vertPath U x m * (g (x, (m : ZMod Ly)))⁻¹ := by
  induction m with
  | zero => simp [vertPath, pathProd]
  | succ m ih => simp only [vertPath, pathProd, Nat.cast_succ] at ih ⊢; rw [ih]; simp only [gaugeAct, src, dst]; group
theorem holX_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ} (g : V Lx Ly → G) (U : Config G Lx Ly) :
    holX (gaugeAct g U) = g (0, 0) * holX U * (g (0, 0))⁻¹ := by
  simpa [holX, ZMod.natCast_self] using horizPath_gaugeAct g U Lx
theorem holY_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ} (g : V Lx Ly → G) (U : Config G Lx Ly) :
    holY (gaugeAct g U) = g (0, 0) * holY U * (g (0, 0))⁻¹ := by
  simpa [holY, ZMod.natCast_self] using vertPath_gaugeAct g U 0 Ly
private lemma zmod_natCast_ne_neg_one {L : ℕ} [NeZero L] {k : ℕ} (hk : k + 1 < L) : (k : ZMod L) ≠ -1 := by
  intro h; have h0 : ((k + 1 : ℕ) : ZMod L) = 0 := by push_cast; rw [h]; ring
  have hval := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hval; omega
private lemma zmod_val_add_one_of_ne_neg_one {L : ℕ} [NeZero L] {x : ZMod L} (hx : x ≠ -1) :
    (x + 1).val = x.val + 1 := by
  have hlt : x.val + 1 < L := by
    have h1 := ZMod.val_lt x; by_contra hge
    have heq : x.val + 1 = L := by omega
    apply hx
    have h0 : x + 1 = 0 := by
      calc x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by push_cast; simp
        _ = (L : ZMod L) := by rw [heq]
        _ = 0 := ZMod.natCast_self L
    linear_combination h0
  have hc : ((x.val + 1 : ℕ) : ZMod L) = x + 1 := by push_cast; simp
  rw [← hc, ZMod.val_natCast_of_lt hlt]
private lemma zmod_neg_one_val {L : ℕ} [NeZero L] : (-1 : ZMod L).val = L - 1 := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hc : ((L - 1 : ℕ) : ZMod L) = -1 := by
    have hadd : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
      rw [show ((L - 1 : ℕ) : ZMod L) + 1 = (((L - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl,
        Nat.sub_add_cancel hpos, ZMod.natCast_self]
    linear_combination hadd
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]
lemma holX_canonFlat {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] (a b : G) :
    holX (canonFlat (Lx := Lx) (Ly := Ly) a b) = a := by
  have hpos : 0 < Lx := Nat.pos_of_ne_zero (NeZero.ne Lx)
  have hpre : ∀ n ≤ Lx - 1, horizPath (canonFlat (Lx := Lx) (Ly := Ly) a b) n = 1 := fun n hn => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [horizPath, pathProd, ← horizPath, ih (by omega), one_mul]
      have hne : (n : ZMod Lx) ≠ -1 := zmod_natCast_ne_neg_one (by omega); simp [canonFlat, hne]
  have hcast : ((Lx - 1 : ℕ) : ZMod Lx) = -1 := by rw [← zmod_neg_one_val (L := Lx), ZMod.natCast_zmod_val]
  rw [holX, horizPath, pathProd_eq_pred _ hpos, ← horizPath, hpre (Lx - 1) le_rfl, one_mul]; simp [canonFlat, hcast]
lemma holY_canonFlat {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Ly] (a b : G) :
    holY (canonFlat (Lx := Lx) (Ly := Ly) a b) = b := by
  have hpos : 0 < Ly := Nat.pos_of_ne_zero (NeZero.ne Ly)
  have hpre : ∀ m ≤ Ly - 1, vertPath (canonFlat (Lx := Lx) (Ly := Ly) a b) 0 m = 1 := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [vertPath, pathProd, ← vertPath, ih (by omega), one_mul]
      have hne : (m : ZMod Ly) ≠ -1 := zmod_natCast_ne_neg_one (by omega); simp [canonFlat, hne]
  have hcast : ((Ly - 1 : ℕ) : ZMod Ly) = -1 := by rw [← zmod_neg_one_val (L := Ly), ZMod.natCast_zmod_val]
  rw [holY, vertPath, pathProd_eq_pred _ hpos, ← vertPath, hpre (Ly - 1) le_rfl, one_mul]; simp [canonFlat, hcast]

/-- **2D Non-Abelian Spanning-Tree Gauge Fixing:** Every flat `G`-gauge configuration `U`
is gauge-equivalent via `treeTrans U` to `canonFlat (holX U) (holY U)`, and its cycle
holonomies commute (`holX U * holY U = holY U * holX U`). -/
theorem flat_gauge_equiv_canonFlat {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {U : Config G Lx Ly} (hU : IsFlat U) :
    gaugeAct (treeTrans U) U = canonFlat (holX U) (holY U) ∧
    holX U * holY U = holY U * holX U := by
  set U' : Config G Lx Ly := gaugeAct (treeTrans U) U
  have hU'_flat : IsFlat U' := isFlat_gaugeAct (treeTrans U) hU
  have hsq : ∀ x y, U' ((x, y), false) * U' ((x + 1, y), true) =
      U' ((x, y), true) * U' ((x, y + 1), false) := fun x y => by
    have h := hU'_flat (x, y); simp only [plaqHol] at h
    simpa [mul_assoc] using congrArg (· * U' ((x, y), true) * U' ((x, y + 1), false)) h
  have hvert_nonseam : ∀ x : ZMod Lx, ∀ y : ZMod Ly, y ≠ -1 → U' ((x, y), true) = 1 := fun x y hy => by
    simp only [U', gaugeAct, src, dst, treeTrans, zmod_val_add_one_of_ne_neg_one hy, vertPath, pathProd,
      ZMod.natCast_zmod_val]; group
  have hhoriz0_nonseam : ∀ x : ZMod Lx, x ≠ -1 → U' ((x, 0), false) = 1 := fun x hx => by
    simp only [U', gaugeAct, src, dst, treeTrans, ZMod.val_zero, vertPath, pathProd, mul_one,
      zmod_val_add_one_of_ne_neg_one hx, horizPath, ZMod.natCast_zmod_val]; group
  have hhoriz_const : ∀ x : ZMod Lx, ∀ y : ZMod Ly, U' ((x, y), false) = U' ((x, 0), false) := fun x y => by
    have hind : ∀ j : ℕ, j < Ly → U' ((x, (j : ZMod Ly)), false) = U' ((x, 0), false) := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        have hjne : (j : ZMod Ly) ≠ -1 := zmod_natCast_ne_neg_one hj
        have hstep := hsq x (j : ZMod Ly)
        rw [hvert_nonseam x _ hjne, hvert_nonseam (x + 1) _ hjne, mul_one, one_mul] at hstep
        simpa [Nat.cast_succ] using hstep.symm.trans (ih (by omega))
    simpa [ZMod.natCast_zmod_val] using hind y.val (ZMod.val_lt y)
  have hvert_seam_const : ∀ x : ZMod Lx, U' ((x, -1), true) = U' ((0, -1), true) := fun x => by
    have hind : ∀ i : ℕ, i < Lx → U' (((i : ZMod Lx), -1), true) = U' ((0, -1), true) := fun i hi => by
      induction i with
      | zero => simp
      | succ i ih =>
        have hine : (i : ZMod Lx) ≠ -1 := zmod_natCast_ne_neg_one hi
        have hstep := hsq (i : ZMod Lx) (-1)
        rw [neg_add_cancel, hhoriz_const _ (-1), hhoriz0_nonseam _ hine, one_mul, mul_one] at hstep
        simpa [Nat.cast_succ] using hstep.trans (ih (by omega))
    simpa [ZMod.natCast_zmod_val] using hind x.val (ZMod.val_lt x)
  have hA : U' ((-1, 0), false) = holX U := by
    have hpos : 0 < Lx := Nat.pos_of_ne_zero (NeZero.ne Lx)
    have hcast : ((Lx - 1 : ℕ) : ZMod Lx) = -1 := by rw [← zmod_neg_one_val (L := Lx), ZMod.natCast_zmod_val]
    simp only [U', gaugeAct, src, dst, treeTrans, neg_add_cancel, ZMod.val_zero, vertPath, pathProd,
      mul_one, horizPath, inv_one, zmod_neg_one_val]
    rw [holX, horizPath, pathProd_eq_pred _ hpos, hcast]
  have hB : U' ((0, -1), true) = holY U := by
    have hpos : 0 < Ly := Nat.pos_of_ne_zero (NeZero.ne Ly)
    have hcast : ((Ly - 1 : ℕ) : ZMod Ly) = -1 := by rw [← zmod_neg_one_val (L := Ly), ZMod.natCast_zmod_val]
    simp only [U', gaugeAct, src, dst, treeTrans, neg_add_cancel, ZMod.val_zero, horizPath, pathProd,
      one_mul, zmod_neg_one_val]
    change vertPath U 0 (Ly - 1) * U ((0, -1), true) * (1 : G)⁻¹ = holY U
    rw [inv_one, mul_one, holY]; unfold vertPath; rw [pathProd_eq_pred _ hpos, hcast]
  have hcanon : U' = canonFlat (holX U) (holY U) := by
    funext ⟨⟨x, y⟩, b⟩; cases b
    · rw [hhoriz_const x y]
      by_cases hx : x = -1
      · subst hx; simp [canonFlat, hA]
      · simp [canonFlat, hx, hhoriz0_nonseam x hx]
    · by_cases hy : y = -1
      · subst hy; simp [canonFlat, hvert_seam_const x, hB]
      · simp [canonFlat, hy, hvert_nonseam x y hy]
  exact ⟨hcanon, (isFlat_canonFlat_iff (holX U) (holY U)).mp (hcanon ▸ hU'_flat)⟩

/-- Any gauge transformation mapping one canonical flat connection to another is constant. -/
theorem gaugeAct_canonFlat_const {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {a₁ b₁ a₂ b₂ : G} {g : V Lx Ly → G}
    (hg : gaugeAct g (canonFlat a₁ b₁) = canonFlat a₂ b₂) :
    (∀ v : V Lx Ly, g v = g (0, 0)) ∧
    g (0, 0) * a₁ * (g (0, 0))⁻¹ = a₂ ∧ g (0, 0) * b₁ * (g (0, 0))⁻¹ = b₂ := by
  have hy_const : ∀ x : ZMod Lx, ∀ y : ZMod Ly, g (x, y) = g (x, 0) := fun x y => by
    have hind : ∀ j : ℕ, j < Ly → g (x, (j : ZMod Ly)) = g (x, 0) := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        have hjne : (j : ZMod Ly) ≠ -1 := zmod_natCast_ne_neg_one hj
        have he := congrFun hg ((x, (j : ZMod Ly)), true)
        simp only [gaugeAct, src, dst, canonFlat, hjne, ite_false, mul_one] at he
        simpa [Nat.cast_succ] using (mul_inv_eq_one.mp he).symm.trans (ih (by omega))
    simpa [ZMod.natCast_zmod_val] using hind y.val (ZMod.val_lt y)
  have hx_const : ∀ x : ZMod Lx, g (x, 0) = g (0, 0) := fun x => by
    have hind : ∀ i : ℕ, i < Lx → g ((i : ZMod Lx), 0) = g (0, 0) := fun i hi => by
      induction i with
      | zero => simp
      | succ i ih =>
        have hine : (i : ZMod Lx) ≠ -1 := zmod_natCast_ne_neg_one hi
        have he := congrFun hg (((i : ZMod Lx), 0), false)
        simp only [gaugeAct, src, dst, canonFlat, hine, ite_false, mul_one] at he
        simpa [Nat.cast_succ] using (mul_inv_eq_one.mp he).symm.trans (ih (by omega))
    simpa [ZMod.natCast_zmod_val] using hind x.val (ZMod.val_lt x)
  have hconst : ∀ v : V Lx Ly, g v = g (0, 0) := fun ⟨x, y⟩ => (hy_const x y).trans (hx_const x)
  have hA := congrFun hg ((-1, 0), false); have hB := congrFun hg ((0, -1), true)
  simp only [gaugeAct, src, dst, canonFlat, ite_true, hconst] at hA hB
  exact ⟨hconst, hA, hB⟩

/-- Two canonical flat connections are gauge-equivalent iff their holonomy pairs are
simultaneously conjugate in `G`. -/
theorem canonFlat_gauge_equiv_iff {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (a₁ b₁ a₂ b₂ : G) :
    (∃ g : V Lx Ly → G, gaugeAct g (canonFlat (Lx := Lx) (Ly := Ly) a₁ b₁) = canonFlat a₂ b₂) ↔
    (∃ k : G, k * a₁ * k⁻¹ = a₂ ∧ k * b₁ * k⁻¹ = b₂) :=
  ⟨fun ⟨g, hg⟩ => let ⟨_, hA, hB⟩ := gaugeAct_canonFlat_const hg; ⟨g (0, 0), hA, hB⟩,
   fun ⟨k, hA, hB⟩ => ⟨fun _ => k, by
     funext ⟨⟨x, y⟩, b⟩; cases b <;> (simp only [gaugeAct, canonFlat]; split_ifs <;> simp [hA, hB])⟩⟩

/-- Commuting pairs `{(a, b) ∈ G × G : a * b = b * a}`. -/
abbrev CommPair (G : Type*) [Group G] := {p : G × G // p.1 * p.2 = p.2 * p.1}
/-- Simultaneous `G`-conjugation equivalence relation on `CommPair G`. -/
def commPairConjSetoid (G : Type*) [Group G] : Setoid (CommPair G) where
  r p q := ∃ k : G, k * p.1.1 * k⁻¹ = q.1.1 ∧ k * p.1.2 * k⁻¹ = q.1.2
  iseqv :=
    ⟨fun _ => ⟨1, by simp, by simp⟩,
     fun ⟨k, h1, h2⟩ => ⟨k⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩,
     fun ⟨k₁, h1a, h1b⟩ ⟨k₂, h2a, h2b⟩ =>
       ⟨k₂ * k₁, by rw [← h2a, ← h1a]; group, by rw [← h2b, ← h1b]; group⟩⟩
instance commPairConjSetoid_decidableRel (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    DecidableRel (commPairConjSetoid G).r := fun _ _ => Fintype.decidableExistsFintype
/-- Conjugacy orbit of `(holX U, holY U)` for a flat configuration `U`. -/
def flatOrbitClass {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (U : Config G Lx Ly) (hU : IsFlat U) : Quotient (commPairConjSetoid G) :=
  Quotient.mk (commPairConjSetoid G) ⟨(holX U, holY U), (flat_gauge_equiv_canonFlat hU).2⟩
lemma flatOrbitClass_gaugeAct {G : Type*} [Group G] {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (g : V Lx Ly → G) {U : Config G Lx Ly} (hU : IsFlat U) :
    flatOrbitClass (gaugeAct g U) (isFlat_gaugeAct g hU) = flatOrbitClass U hU :=
  Quotient.sound ⟨(g (0, 0))⁻¹, by simp only [holX_gaugeAct]; group, by simp only [holY_gaugeAct]; group⟩
/-- Unnormalized topological ground-state vector supported on flat connections in orbit `q`. -/
noncomputable def gsVecQD (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (q : Quotient (commPairConjSetoid G)) : Hilb G Lx Ly :=
  fun U => if hU : IsFlat U then (if flatOrbitClass U hU = q then 1 else 0) else 0

theorem gsVecQD_mem_groundSpaceQD {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : Quotient (commPairConjSetoid G)) :
    gsVecQD G Lx Ly q ∈ groundSpaceQD G Lx Ly := by
  refine ⟨fun v => funext fun U => ?_, fun p => funext fun U => ?_⟩
  · have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : ∀ k : G, gsVecQD G Lx Ly q (vertexAct v k U) = gsVecQD G Lx Ly q U := fun k => by
      unfold vertexAct gsVecQD
      by_cases hU : IsFlat U
      · have hUk : IsFlat (gaugeAct (vertexGauge v k) U) := isFlat_gaugeAct (vertexGauge v k) hU
        rw [dif_pos hU, dif_pos hUk, flatOrbitClass_gaugeAct]
      · have hUk : ¬ IsFlat (gaugeAct (vertexGauge v k) U) := fun h => hU fun p =>
          (plaqHol_gaugeAct_eq_one_iff (vertexGauge v k) U p).mp (h p)
        rw [dif_neg hU, dif_neg hUk]
    simp only [starProj_apply, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  · simp only [plaqProj_apply, gsVecQD]
    by_cases hU : IsFlat U
    · rw [dif_pos hU, if_pos (hU p)]
    · rw [dif_neg hU]; split_ifs <;> rfl

theorem gsVecQD_ne_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : Quotient (commPairConjSetoid G)) :
    gsVecQD G Lx Ly q ≠ 0 := by
  refine Quotient.inductionOn q fun ⟨⟨a, b⟩, hab⟩ hzero => ?_
  have hfl : IsFlat (canonFlat (Lx := Lx) (Ly := Ly) a b) := (isFlat_canonFlat_iff a b).mpr hab
  have horb : flatOrbitClass (canonFlat (Lx := Lx) (Ly := Ly) a b) hfl =
      Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩ :=
    Quotient.sound ⟨1, by simp [holX_canonFlat], by simp [holY_canonFlat]⟩
  have h1 := congrFun hzero (canonFlat a b)
  simp only [gsVecQD, dif_pos hfl, horb, ite_true, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Every ground-state vector is invariant under arbitrary local gauge transformations `g : V → G`. -/
theorem groundSpaceQD_gauge_inv {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {ψ : Hilb G Lx Ly} (hψ : ψ ∈ groundSpaceQD G Lx Ly)
    (g : V Lx Ly → G) (U : Config G Lx Ly) : ψ (gaugeAct g U) = ψ U := by
  have hv_inv : ∀ (v : V Lx Ly) (k : G) (W : Config G Lx Ly), ψ (vertexAct v k W) = ψ W := by
    intro v k W; have h1 := congrFun (hψ.1 v) (vertexAct v k W); have h2 := congrFun (hψ.1 v) W
    rw [← h1, ← h2, starProj_apply, starProj_apply]; congr 1; simp_rw [vertexAct_mul]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun _ => rfl
  let restrictGauge (S : Finset (V Lx Ly)) : V Lx Ly → G := fun w => if w ∈ S then g w else 1
  have hind : ∀ S : Finset (V Lx Ly), ∀ W, ψ (gaugeAct (restrictGauge S) W) = ψ W := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro W; have h1 : restrictGauge ∅ = (1 : V Lx Ly → G) := by funext w; simp [restrictGauge]
      rw [h1, gaugeAct_one]
    | insert v S hv ih =>
      intro W
      have hmul : restrictGauge (insert v S) = vertexGauge v (g v) * restrictGauge S := by
        funext w; by_cases hw : w = v
        · subst hw; simp [restrictGauge, vertexGauge, hv]
        · simp [restrictGauge, vertexGauge, hw]
      rw [hmul, gaugeAct_mul]; exact (hv_inv v (g v) _).trans (ih W)
  have huniv : restrictGauge Finset.univ = g := by funext w; simp [restrictGauge]
  simpa [huniv] using hind Finset.univ U

/-- Explicit linear isomorphism `groundSpaceQD G Lx Ly ≃ₗ[ℂ] (Quotient (commPairConjSetoid G) → ℂ)`. -/
noncomputable def groundSpaceEquivQD (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    groundSpaceQD G Lx Ly ≃ₗ[ℂ] (Quotient (commPairConjSetoid G) → ℂ) where
  toFun ψ q := Quotient.lift (fun p : CommPair G => ψ.1 (canonFlat p.1.1 p.1.2))
    (fun p₁ p₂ h => by
      rcases h with ⟨k, h1, h2⟩
      have hact : gaugeAct (fun _ : V Lx Ly => k) (canonFlat p₁.1.1 p₁.1.2) = canonFlat p₂.1.1 p₂.1.2 := by
        funext ⟨⟨x, y⟩, b⟩; cases b <;> (simp only [gaugeAct, canonFlat]; split_ifs <;> simp [h1, h2])
      rw [← hact, groundSpaceQD_gauge_inv ψ.2]) q
  map_add' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  map_smul' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  invFun c := ⟨∑ q : Quotient (commPairConjSetoid G), c q • gsVecQD G Lx Ly q,
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (gsVecQD_mem_groundSpaceQD q)⟩
  left_inv ψ := by
    apply Subtype.ext; funext U; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hU : IsFlat U
    · rw [Finset.sum_eq_single (flatOrbitClass U hU)
        (fun q _ hq => by simp only [gsVecQD, dif_pos hU, if_neg hq.symm, mul_zero]) (by simp)]
      simp only [gsVecQD, dif_pos hU, ite_true, mul_one, flatOrbitClass, Quotient.lift_mk]
      rw [← (flat_gauge_equiv_canonFlat hU).1, groundSpaceQD_gauge_inv ψ.2]
    · have hψ0 : ψ.1 U = 0 := by
        rcases (show ∃ p, plaqHol U p ≠ 1 by simpa [IsFlat] using hU) with ⟨p, hp⟩
        have hbp := congrFun (ψ.2.2 p) U; simp [plaqProj_apply, hp] at hbp; exact hbp.symm
      rw [hψ0, Finset.sum_eq_zero]
      exact fun q _ => by simp only [gsVecQD, dif_neg hU, mul_zero]
  right_inv c := funext fun q => Quotient.inductionOn q fun ⟨⟨a, b⟩, hab⟩ => by
    have hfl : IsFlat (canonFlat (Lx := Lx) (Ly := Ly) a b) := (isFlat_canonFlat_iff a b).mpr hab
    have horb : flatOrbitClass (canonFlat (Lx := Lx) (Ly := Ly) a b) hfl =
        Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩ :=
      Quotient.sound ⟨1, by simp [holX_canonFlat], by simp [holY_canonFlat]⟩
    simp only [Quotient.lift_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩)
      (fun q' _ hq' => by simp only [gsVecQD, dif_pos hfl, horb, if_neg hq'.symm, mul_zero]) (by simp)]
    simp only [gsVecQD, dif_pos hfl, horb, ite_true, mul_one]

/-- **Exact Non-Abelian Topological Ground-State Degeneracy on `T²(L_x, L_y)`:**
For every finite group `G` and every torus size `L_x, L_y ≥ 1`, the ground-state degeneracy
equals the number of `G`-conjugacy orbits of commuting pairs in `G × G`, independent of volume. -/
theorem finrank_groundSpaceQD (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD G Lx Ly) = Fintype.card (Quotient (commPairConjSetoid G)) := by
  rw [(groundSpaceEquivQD G Lx Ly).finrank_eq, Module.finrank_pi]

end EverythingIsALie.Gauge.QuantumDoubleLattice
