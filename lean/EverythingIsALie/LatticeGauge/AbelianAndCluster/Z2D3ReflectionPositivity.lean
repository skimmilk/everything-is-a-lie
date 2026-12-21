/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D3Plaquette
import EverythingIsALie.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct

/-!
# Osterwalder–Seiler Reflection Positivity on the 3D `ℤ₂` Lattice Gauge Path Integral

Proves **exact Osterwalder–Seiler site-plane reflection
positivity** and **OS Cauchy–Schwarz** directly on the finite-volume 3D `ℤ₂` Wegner lattice gauge
Boltzmann path integral on `Lx × Ly × (2 * T)` (reusing `Link3D`, `Plaq3D`, `Z2Config3D`, `plaq3D`,
`boltzmannWeight3D`, `partitionFn3D`, and `z2Spin` from `LatticeZ2D3Plaquette.lean`), and bridging
the resulting positive-semidefinite Euclidean bilinear form directly into `OSBilinearForm` and the
Mathlib-native `InnerProductSpace ℝ` `OSPreHilbert` of `MathlibOSInnerProduct.lean`.

## Scope

This module proves:
1. Exact site-plane reflection involutions `reflectLink3D`, `reflectPlaq3D`, and `reflectConfig3D`
   across the hyperplane `z = T` on `Lx × Ly × (2 * T)`, with exact plaquette equivariance
   (`plaq3D_reflectConfig`) and Boltzmann invariance (`boltzmannWeight3D_reflect`).
2. Exact three-way link/plaquette partition (`Mid`, `Pos`, `Neg`) and bijective configuration
   splitting `configSplitEquiv` under which reflection acts as `(u0, uPlus, uMinus) ↦ (u0, uMinus, uPlus)`,
   yielding exact Boltzmann factorization `boltzmannWeight3D_split_factorization`.
3. **Genuine Osterwalder–Seiler reflection positivity** directly on the 3D `ℤ₂` lattice Boltzmann
   measure (`z2_3d_reflection_positivity_sum`, `z2_3d_reflection_positivity`: `0 ≤ osExpect3D β F F`
   for every positive-half observable `SupportedInPosHalf F` and every `β : ℝ`).
4. Direct instantiation of `OSBilinearForm` (`z2D3OSBilinearForm`) and Mathlib `InnerProductSpace ℝ`
   (`z2D3OSPreHilbert`), yielding **3D OS Cauchy–Schwarz** (`z2_3d_os_cauchy_schwarz`) and concrete
   non-vacuous plaquette correlator witnesses on `1 × 1 × 2` (`z2_3d_plaquette_correlator_nonneg`,
   `z2_3d_mid_plaquette_correlator_eq_one`, `z2_3d_os_prehilbert_nontrivial_witness`).

**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap. It
establishes exact finite-volume lattice reflection positivity for 3D Abelian `ℤ₂` gauge theory;
4D non-Abelian continuum reconstruction and mass-gap bounds remain open.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators InnerProductSpace

/-! ### 1. Exact Site-Plane Reflection Involution `θ` Across `z = T` on `Lx × Ly × (2 * T)` -/

/-- Site-coordinate reflection `z ↦ 2 * T - z` across `z = T` and edge reflection `z ↦ 2 * T - 1 - z`. -/
def reflectZ {T : ℕ} (z : Fin (2 * T + 1)) : Fin (2 * T + 1) := ⟨2 * T - z.1, by omega⟩
def reflectZEdge {T : ℕ} (z : Fin (2 * T)) : Fin (2 * T) := ⟨2 * T - 1 - z.1, by omega⟩

@[simp] theorem reflectZ_invol {T : ℕ} (z : Fin (2 * T + 1)) : reflectZ (reflectZ z) = z := by
  apply Fin.ext; simp only [reflectZ]; omega
@[simp] theorem reflectZEdge_invol {T : ℕ} (z : Fin (2 * T)) : reflectZEdge (reflectZEdge z) = z := by
  apply Fin.ext; simp only [reflectZEdge]; omega
private lemma reflectZ_castSucc {T : ℕ} (z : Fin (2 * T)) : reflectZ z.castSucc = (reflectZEdge z).succ := by
  apply Fin.ext; simp only [reflectZ, reflectZEdge, Fin.val_castSucc, Fin.val_succ]; omega
private lemma reflectZ_succ {T : ℕ} (z : Fin (2 * T)) : reflectZ z.succ = (reflectZEdge z).castSucc := by
  apply Fin.ext; simp only [reflectZ, reflectZEdge, Fin.val_castSucc, Fin.val_succ]; omega

/-- Exact site-plane reflection equivalences on `Link3D` and `Plaq3D`. -/
def reflectLink3D {Lx Ly T : ℕ} : Link3D Lx Ly (2 * T) ≃ Link3D Lx Ly (2 * T) where
  toFun | .x (x, y, z) => .x (x, y, reflectZ z) | .y (x, y, z) => .y (x, y, reflectZ z) | .z (x, y, z) => .z (x, y, reflectZEdge z)
  invFun | .x (x, y, z) => .x (x, y, reflectZ z) | .y (x, y, z) => .y (x, y, reflectZ z) | .z (x, y, z) => .z (x, y, reflectZEdge z)
  left_inv e := by rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp
  right_inv e := by rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp
@[simp] theorem reflectLink3D_invol {Lx Ly T : ℕ} (e : Link3D Lx Ly (2 * T)) : reflectLink3D (reflectLink3D e) = e := reflectLink3D.left_inv e
def reflectPlaq3D {Lx Ly T : ℕ} : Plaq3D Lx Ly (2 * T) ≃ Plaq3D Lx Ly (2 * T) where
  toFun | .xy (x, y, z) => .xy (x, y, reflectZ z) | .yz (x, y, z) => .yz (x, y, reflectZEdge z) | .zx (x, y, z) => .zx (x, y, reflectZEdge z)
  invFun | .xy (x, y, z) => .xy (x, y, reflectZ z) | .yz (x, y, z) => .yz (x, y, reflectZEdge z) | .zx (x, y, z) => .zx (x, y, reflectZEdge z)
  left_inv p := by rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp
  right_inv p := by rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp
@[simp] theorem reflectPlaq3D_invol {Lx Ly T : ℕ} (p : Plaq3D Lx Ly (2 * T)) : reflectPlaq3D (reflectPlaq3D p) = p := reflectPlaq3D.left_inv p

/-- Site-plane reflection `θ` acting on 3D `ℤ₂` link configurations (`(θ U)(e) = U(θ e)`). -/
def reflectConfig3D {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) : Z2Config3D Lx Ly (2 * T) where
  ux e := U.ux (e.1, e.2.1, reflectZ e.2.2)
  uy e := U.uy (e.1, e.2.1, reflectZ e.2.2)
  uz e := U.uz (e.1, e.2.1, reflectZEdge e.2.2)
@[simp] theorem reflectConfig3D_eval {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) (e : Link3D Lx Ly (2 * T)) :
    (reflectConfig3D U).eval e = U.eval (reflectLink3D e) := by rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
@[simp] theorem reflectConfig3D_invol {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) :
    reflectConfig3D (reflectConfig3D U) = U := by ext ⟨_, _, _⟩ <;> simp [reflectConfig3D]
def reflectConfig3DEquiv (Lx Ly T : ℕ) : Z2Config3D Lx Ly (2 * T) ≃ Z2Config3D Lx Ly (2 * T) :=
  ⟨reflectConfig3D, reflectConfig3D, reflectConfig3D_invol, reflectConfig3D_invol⟩

/-- **Exact Plaquette Equivariance (`plaq3D_reflectConfig`):** `plaq3D (θ U) p = plaq3D U (θ p)`. -/
theorem plaq3D_reflectConfig {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) (p : Plaq3D Lx Ly (2 * T)) :
    plaq3D (reflectConfig3D U) p = plaq3D U (reflectPlaq3D p) := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · rfl
  · simp only [plaq3D, plaqYZ, reflectConfig3D, reflectPlaq3D, Equiv.coe_fn_mk, reflectZ_castSucc, reflectZ_succ]; ring
  · simp only [plaq3D, plaqZX, reflectConfig3D, reflectPlaq3D, Equiv.coe_fn_mk, reflectZ_castSucc, reflectZ_succ]; ring

theorem plaquetteAction3D_reflect {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) :
    plaquetteAction3D (reflectConfig3D U) = plaquetteAction3D U := by
  simp only [plaquetteAction3D, plaq3D_reflectConfig]
  exact Fintype.sum_equiv (reflectPlaq3D (Lx := Lx) (Ly := Ly) (T := T)) _ _ (fun _ => rfl)
/-- **Exact Boltzmann Weight Reflection Invariance (`boltzmannWeight3D_reflect`).** -/
theorem boltzmannWeight3D_reflect {Lx Ly T : ℕ} (β : ℝ) (U : Z2Config3D Lx Ly (2 * T)) :
    boltzmannWeight3D β (reflectConfig3D U) = boltzmannWeight3D β U := by simp only [boltzmannWeight3D, plaquetteAction3D_reflect]

/-! ### 2. Three-Way Hyperplane Partition, Configuration Splitting & Boltzmann Factorization -/

/-- Links strictly ON `z = T`, strictly in the positive half (`z > T` or `z`-link `z ≥ T`), or negative (`z < T`). -/
def isMidLink {Lx Ly T : ℕ} : Link3D Lx Ly (2 * T) → Prop
  | .x (_, _, z) => z.1 = T | .y (_, _, z) => z.1 = T | .z _ => False
def isPosLink {Lx Ly T : ℕ} : Link3D Lx Ly (2 * T) → Prop
  | .x (_, _, z) => T < z.1 | .y (_, _, z) => T < z.1 | .z (_, _, z) => T ≤ z.1
def isNegLink {Lx Ly T : ℕ} : Link3D Lx Ly (2 * T) → Prop
  | .x (_, _, z) => z.1 < T | .y (_, _, z) => z.1 < T | .z (_, _, z) => z.1 < T

instance instDecidablePredIsMidLink {Lx Ly T : ℕ} :
    DecidablePred (isMidLink (Lx := Lx) (Ly := Ly) (T := T)) := fun e => by
  rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isMidLink] <;> infer_instance
instance instDecidablePredIsPosLink {Lx Ly T : ℕ} :
    DecidablePred (isPosLink (Lx := Lx) (Ly := Ly) (T := T)) := fun e => by
  rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isPosLink] <;> infer_instance
instance instDecidablePredIsNegLink {Lx Ly T : ℕ} :
    DecidablePred (isNegLink (Lx := Lx) (Ly := Ly) (T := T)) := fun e => by
  rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isNegLink] <;> infer_instance

private lemma isMidLink_not_pos {Lx Ly T : ℕ} {e : Link3D Lx Ly (2 * T)} (h : isMidLink e) : ¬ isPosLink e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidLink, isPosLink] at h ⊢ <;> omega
private lemma isMidLink_not_neg {Lx Ly T : ℕ} {e : Link3D Lx Ly (2 * T)} (h : isMidLink e) : ¬ isNegLink e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidLink, isNegLink] at h ⊢ <;> omega
private lemma isPosLink_not_neg {Lx Ly T : ℕ} {e : Link3D Lx Ly (2 * T)} (h : isPosLink e) : ¬ isNegLink e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isPosLink, isNegLink] at h ⊢ <;> omega
private lemma isNegLink_of_not_mid_not_pos {Lx Ly T : ℕ} {e : Link3D Lx Ly (2 * T)}
    (hm : ¬ isMidLink e) (hp : ¬ isPosLink e) : isNegLink e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidLink, isPosLink, isNegLink] at hm hp ⊢ <;> omega

/-- Reflection fixes every hyperplane link pointwise and bijectively swaps positive and negative links. -/
theorem isMidLink_reflect_eq {Lx Ly T : ℕ} {e : Link3D Lx Ly (2 * T)} (h : isMidLink e) :
    reflectLink3D e = e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, _⟩
  · simp only [isMidLink] at h; simp only [reflectLink3D, Equiv.coe_fn_mk, Link3D.x.injEq, Prod.mk.injEq, true_and]
    apply Fin.ext; simp only [reflectZ]; omega
  · simp only [isMidLink] at h; simp only [reflectLink3D, Equiv.coe_fn_mk, Link3D.y.injEq, Prod.mk.injEq, true_and]
    apply Fin.ext; simp only [reflectZ]; omega
  · exact False.elim h
theorem isPosLink_reflect_iff {Lx Ly T : ℕ} (e : Link3D Lx Ly (2 * T)) :
    isPosLink (reflectLink3D e) ↔ isNegLink e := by
  rcases e with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;>
    simp only [reflectLink3D, Equiv.coe_fn_mk, isPosLink, isNegLink, reflectZ, reflectZEdge] <;> omega
theorem isNegLink_reflect_iff {Lx Ly T : ℕ} (e : Link3D Lx Ly (2 * T)) :
    isNegLink (reflectLink3D e) ↔ isPosLink e := by
  have h := isPosLink_reflect_iff (reflectLink3D e); rw [reflectLink3D_invol] at h; exact h.symm

abbrev MidLink (Lx Ly T : ℕ) := { e : Link3D Lx Ly (2 * T) // isMidLink e }
abbrev PosLink (Lx Ly T : ℕ) := { e : Link3D Lx Ly (2 * T) // isPosLink e }
abbrev NegLink (Lx Ly T : ℕ) := { e : Link3D Lx Ly (2 * T) // isNegLink e }

/-- Explicit bijection `PosLink Lx Ly T ≃ NegLink Lx Ly T` induced by site-plane reflection. -/
def posNegLinkEquiv (Lx Ly T : ℕ) : PosLink Lx Ly T ≃ NegLink Lx Ly T where
  toFun e := ⟨reflectLink3D e.1, (isNegLink_reflect_iff e.1).mpr e.2⟩
  invFun e := ⟨reflectLink3D e.1, (isPosLink_reflect_iff e.1).mpr e.2⟩
  left_inv e := Subtype.ext (reflectLink3D_invol e.1)
  right_inv e := Subtype.ext (reflectLink3D_invol e.1)

def mergeConfigFun {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    Link3D Lx Ly (2 * T) → ZMod 2 := fun e =>
  if h0 : isMidLink e then u0 ⟨e, h0⟩
  else if hp : isPosLink e then uPlus ⟨e, hp⟩
  else uMinus ⟨reflectLink3D e, (isPosLink_reflect_iff e).mpr (isNegLink_of_not_mid_not_pos h0 hp)⟩
def mergeConfig {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    Z2Config3D Lx Ly (2 * T) := (Z2Config3D.toLinkFunEquiv Lx Ly (2 * T)).symm (mergeConfigFun u0 uPlus uMinus)
def splitConfig {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) :
    (MidLink Lx Ly T → ZMod 2) × (PosLink Lx Ly T → ZMod 2) × (PosLink Lx Ly T → ZMod 2) :=
  (fun e => U.eval e.1, fun e => U.eval e.1, fun e => U.eval (reflectLink3D e.1))

private lemma mergeConfig_eval {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) (e : Link3D Lx Ly (2 * T)) :
    (mergeConfig u0 uPlus uMinus).eval e = mergeConfigFun u0 uPlus uMinus e :=
  congrFun ((Z2Config3D.toLinkFunEquiv Lx Ly (2 * T)).apply_symm_apply _) e
private lemma mergeConfig_eval_mid {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) {e : Link3D Lx Ly (2 * T)} (h0 : isMidLink e) :
    (mergeConfig u0 uPlus uMinus).eval e = u0 ⟨e, h0⟩ := by rw [mergeConfig_eval, mergeConfigFun, dif_pos h0]
private lemma mergeConfig_eval_pos {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) {e : Link3D Lx Ly (2 * T)} (hp : isPosLink e) :
    (mergeConfig u0 uPlus uMinus).eval e = uPlus ⟨e, hp⟩ := by
  rw [mergeConfig_eval, mergeConfigFun, dif_neg (fun h => isMidLink_not_pos h hp), dif_pos hp]
private lemma mergeConfig_eval_neg {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) {e : Link3D Lx Ly (2 * T)} (hn : isNegLink e) :
    (mergeConfig u0 uPlus uMinus).eval e = uMinus ⟨reflectLink3D e, (isPosLink_reflect_iff e).mpr hn⟩ := by
  rw [mergeConfig_eval, mergeConfigFun, dif_neg (fun h => isMidLink_not_neg h hn), dif_neg (fun h => isPosLink_not_neg h hn)]

/-- **Bijective Configuration Decomposition Across `z = T` (`configSplitEquiv`).** -/
def configSplitEquiv (Lx Ly T : ℕ) :
    Z2Config3D Lx Ly (2 * T) ≃
      (MidLink Lx Ly T → ZMod 2) × (PosLink Lx Ly T → ZMod 2) × (PosLink Lx Ly T → ZMod 2) where
  toFun := splitConfig
  invFun t := mergeConfig t.1 t.2.1 t.2.2
  left_inv U := by
    apply (Z2Config3D.toLinkFunEquiv Lx Ly (2 * T)).injective; funext e
    change (mergeConfig (splitConfig U).1 (splitConfig U).2.1 (splitConfig U).2.2).eval e = U.eval e
    by_cases h0 : isMidLink e
    · rw [mergeConfig_eval_mid _ _ _ h0]; rfl
    · by_cases hp : isPosLink e
      · rw [mergeConfig_eval_pos _ _ _ hp]; rfl
      · rw [mergeConfig_eval_neg _ _ _ (isNegLink_of_not_mid_not_pos h0 hp)]; simp [splitConfig]
  right_inv t := by
    rcases t with ⟨u0, uPlus, uMinus⟩
    refine Prod.ext (funext fun e => mergeConfig_eval_mid u0 uPlus uMinus e.2)
      (Prod.ext (funext fun e => mergeConfig_eval_pos u0 uPlus uMinus e.2) (funext fun e => ?_))
    have hn : isNegLink (reflectLink3D e.1) := (isNegLink_reflect_iff e.1).mpr e.2
    change (mergeConfig u0 uPlus uMinus).eval (reflectLink3D e.1) = uMinus e
    rw [mergeConfig_eval_neg u0 uPlus uMinus hn]; congr 1; exact Subtype.ext (reflectLink3D_invol e.1)

/-- Under `mergeConfig` / `configSplitEquiv`, site-plane reflection swaps `uPlus` and `uMinus`. -/
theorem reflectConfig3D_mergeConfig {Lx Ly T : ℕ}
    (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    reflectConfig3D (mergeConfig u0 uPlus uMinus) = mergeConfig u0 uMinus uPlus := by
  apply (Z2Config3D.toLinkFunEquiv Lx Ly (2 * T)).injective; funext e
  change (reflectConfig3D (mergeConfig u0 uPlus uMinus)).eval e = (mergeConfig u0 uMinus uPlus).eval e
  rw [reflectConfig3D_eval]
  by_cases h0 : isMidLink e
  · rw [isMidLink_reflect_eq h0, mergeConfig_eval_mid _ _ _ h0, mergeConfig_eval_mid _ _ _ h0]
  · by_cases hp : isPosLink e
    · rw [mergeConfig_eval_neg _ _ _ ((isNegLink_reflect_iff e).mpr hp), mergeConfig_eval_pos _ _ _ hp]
      congr 1; exact Subtype.ext (reflectLink3D_invol e)
    · have hn := isNegLink_of_not_mid_not_pos h0 hp
      rw [mergeConfig_eval_pos _ _ _ ((isPosLink_reflect_iff e).mpr hn), mergeConfig_eval_neg _ _ _ hn]

theorem reflectConfig_splitEquiv {Lx Ly T : ℕ} (U : Z2Config3D Lx Ly (2 * T)) :
    configSplitEquiv Lx Ly T (reflectConfig3D U) =
      ((configSplitEquiv Lx Ly T U).1, (configSplitEquiv Lx Ly T U).2.2, (configSplitEquiv Lx Ly T U).2.1) := by
  have hU : U = mergeConfig (splitConfig U).1 (splitConfig U).2.1 (splitConfig U).2.2 :=
    ((configSplitEquiv Lx Ly T).left_inv U).symm
  conv_lhs => rw [hU, reflectConfig3D_mergeConfig]
  exact (configSplitEquiv Lx Ly T).right_inv ((splitConfig U).1, (splitConfig U).2.2, (splitConfig U).2.1)

/-- Plaquettes ON `z = T`, in the positive half (`z ≥ T` off the hyperplane), or negative half (`z < T`). -/
def isMidPlaq {Lx Ly T : ℕ} : Plaq3D Lx Ly (2 * T) → Prop
  | .xy (_, _, z) => z.1 = T | .yz _ => False | .zx _ => False
def isPosPlaq {Lx Ly T : ℕ} : Plaq3D Lx Ly (2 * T) → Prop
  | .xy (_, _, z) => T < z.1 | .yz (_, _, z) => T ≤ z.1 | .zx (_, _, z) => T ≤ z.1
def isNegPlaq {Lx Ly T : ℕ} : Plaq3D Lx Ly (2 * T) → Prop
  | .xy (_, _, z) => z.1 < T | .yz (_, _, z) => z.1 < T | .zx (_, _, z) => z.1 < T

instance instDecidablePredIsMidPlaq {Lx Ly T : ℕ} :
    DecidablePred (isMidPlaq (Lx := Lx) (Ly := Ly) (T := T)) := fun p => by
  rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isMidPlaq] <;> infer_instance
instance instDecidablePredIsPosPlaq {Lx Ly T : ℕ} :
    DecidablePred (isPosPlaq (Lx := Lx) (Ly := Ly) (T := T)) := fun p => by
  rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isPosPlaq] <;> infer_instance
instance instDecidablePredIsNegPlaq {Lx Ly T : ℕ} :
    DecidablePred (isNegPlaq (Lx := Lx) (Ly := Ly) (T := T)) := fun p => by
  rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp [isNegPlaq] <;> infer_instance

theorem isMidPlaq_reflect_eq {Lx Ly T : ℕ} {p : Plaq3D Lx Ly (2 * T)} (h : isMidPlaq p) : reflectPlaq3D p = p := by
  rcases p with ⟨_, _, z⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  · simp only [isMidPlaq] at h; simp only [reflectPlaq3D, Equiv.coe_fn_mk, Plaq3D.xy.injEq, Prod.mk.injEq, true_and]
    apply Fin.ext; simp only [reflectZ]; omega
  · exact False.elim h
  · exact False.elim h
theorem isPosPlaq_reflect_iff {Lx Ly T : ℕ} (p : Plaq3D Lx Ly (2 * T)) :
    isPosPlaq (reflectPlaq3D p) ↔ isNegPlaq p := by
  rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;>
    simp only [reflectPlaq3D, Equiv.coe_fn_mk, isPosPlaq, isNegPlaq, reflectZ, reflectZEdge] <;> omega
theorem isNegPlaq_reflect_iff {Lx Ly T : ℕ} (p : Plaq3D Lx Ly (2 * T)) :
    isNegPlaq (reflectPlaq3D p) ↔ isPosPlaq p := by
  have h := isPosPlaq_reflect_iff (reflectPlaq3D p); rw [reflectPlaq3D_invol] at h; exact h.symm

private lemma plaq3D_trichotomy_sum {Lx Ly T : ℕ} (f : Plaq3D Lx Ly (2 * T) → ℝ) (p : Plaq3D Lx Ly (2 * T)) :
    f p = (if isMidPlaq p then f p else 0) + (if isPosPlaq p then f p else 0) + (if isNegPlaq p then f p else 0) := by
  by_cases h1 : isMidPlaq p
  · have h2 : ¬ isPosPlaq p := by rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidPlaq, isPosPlaq] at h1 ⊢; omega
    have h3 : ¬ isNegPlaq p := by rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidPlaq, isNegPlaq] at h1 ⊢; omega
    simp [h1, h2, h3]
  · by_cases h2 : isPosPlaq p
    · have h3 : ¬ isNegPlaq p := by rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isPosPlaq, isNegPlaq] at h2 ⊢ <;> omega
      simp [h1, h2, h3]
    · have h3 : isNegPlaq p := by rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;> simp only [isMidPlaq, isPosPlaq, isNegPlaq] at h1 h2 ⊢ <;> omega
      simp [h1, h2, h3]

private lemma boundary_mid_of_isMidPlaq {Lx Ly T : ℕ} {p : Plaq3D Lx Ly (2 * T)}
    (hp : isMidPlaq p) {e : Link3D Lx Ly (2 * T)} (he : e ∈ plaqBoundary p) : isMidLink e := by
  rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  · simp only [isMidPlaq] at hp; simp only [plaqBoundary, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact hp
  · exact False.elim hp
  · exact False.elim hp
private lemma boundary_not_neg_of_isPosPlaq {Lx Ly T : ℕ} {p : Plaq3D Lx Ly (2 * T)}
    (hp : isPosPlaq p) {e : Link3D Lx Ly (2 * T)} (he : e ∈ plaqBoundary p) : ¬ isNegLink e := by
  rcases p with ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, z⟩ <;>
    (simp only [isPosPlaq] at hp; simp only [plaqBoundary, Finset.mem_insert, Finset.mem_singleton] at he;
     rcases he with rfl | rfl | rfl | rfl <;> simp only [isNegLink, Fin.val_castSucc, Fin.val_succ] <;> omega)

private lemma plaq3D_mergeConfig_mid {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) {p : Plaq3D Lx Ly (2 * T)} (hp : isMidPlaq p) :
    plaq3D (mergeConfig u0 uPlus uMinus) p = plaq3D (mergeConfig u0 0 0) p := by
  rw [plaq3D_eq_sum_boundary, plaq3D_eq_sum_boundary]
  exact Finset.sum_congr rfl fun e he => by
    have hm := boundary_mid_of_isMidPlaq hp he; rw [mergeConfig_eval_mid _ _ _ hm, mergeConfig_eval_mid _ _ _ hm]
private lemma plaq3D_mergeConfig_pos {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2)
    (uPlus uMinus : PosLink Lx Ly T → ZMod 2) {p : Plaq3D Lx Ly (2 * T)} (hp : isPosPlaq p) :
    plaq3D (mergeConfig u0 uPlus uMinus) p = plaq3D (mergeConfig u0 uPlus 0) p := by
  rw [plaq3D_eq_sum_boundary, plaq3D_eq_sum_boundary]
  refine Finset.sum_congr rfl fun e he => ?_
  have hnn := boundary_not_neg_of_isPosPlaq hp he
  by_cases hm : isMidLink e
  · rw [mergeConfig_eval_mid _ _ _ hm, mergeConfig_eval_mid _ _ _ hm]
  · have hpos : isPosLink e := by by_contra hnp; exact hnn (isNegLink_of_not_mid_not_pos hm hnp)
    rw [mergeConfig_eval_pos _ _ _ hpos, mergeConfig_eval_pos _ _ _ hpos]

/-- Hyperplane (`mid`) and positive-half (`pos`) actions and Boltzmann weights. -/
noncomputable def midAction {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2) : ℝ :=
  ∑ p : Plaq3D Lx Ly (2 * T), if isMidPlaq p then z2Spin (plaq3D (mergeConfig u0 0 0) p) else 0
noncomputable def posAction {Lx Ly T : ℕ} (u0 : MidLink Lx Ly T → ZMod 2) (uPlus : PosLink Lx Ly T → ZMod 2) : ℝ :=
  ∑ p : Plaq3D Lx Ly (2 * T), if isPosPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus 0) p) else 0
noncomputable def midWeight {Lx Ly T : ℕ} (β : ℝ) (u0 : MidLink Lx Ly T → ZMod 2) : ℝ := Real.exp (β * midAction u0)
noncomputable def posWeight {Lx Ly T : ℕ} (β : ℝ) (u0 : MidLink Lx Ly T → ZMod 2) (uPlus : PosLink Lx Ly T → ZMod 2) : ℝ :=
  Real.exp (β * posAction u0 uPlus)
theorem midWeight_pos {Lx Ly T : ℕ} (β : ℝ) (u0 : MidLink Lx Ly T → ZMod 2) : 0 < midWeight β u0 := Real.exp_pos _
theorem posWeight_pos {Lx Ly T : ℕ} (β : ℝ) (u0 : MidLink Lx Ly T → ZMod 2) (uPlus : PosLink Lx Ly T → ZMod 2) :
    0 < posWeight β u0 uPlus := Real.exp_pos _

/-- Exact 3-way action decomposition `S(u0, uPlus, uMinus) = S_mid(u0) + S_pos(u0, uPlus) + S_pos(u0, uMinus)`. -/
theorem plaquetteAction3D_split {Lx Ly T : ℕ}
    (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    plaquetteAction3D (mergeConfig u0 uPlus uMinus) = midAction u0 + posAction u0 uPlus + posAction u0 uMinus := by
  unfold plaquetteAction3D
  have hTri : (∑ p : Plaq3D Lx Ly (2 * T), z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p)) =
      (∑ p, if isMidPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) +
      (∑ p, if isPosPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) +
      (∑ p, if isNegPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => plaq3D_trichotomy_sum (fun q => z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) q)) p
  have hMid : (∑ p, if isMidPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) = midAction u0 :=
    Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> [rw [plaq3D_mergeConfig_mid u0 uPlus uMinus hp]; rfl]
  have hPos : (∑ p, if isPosPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) = posAction u0 uPlus :=
    Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> [rw [plaq3D_mergeConfig_pos u0 uPlus uMinus hp]; rfl]
  have hNeg : (∑ p, if isNegPlaq p then z2Spin (plaq3D (mergeConfig u0 uPlus uMinus) p) else 0) = posAction u0 uMinus := by
    rw [← Fintype.sum_equiv (reflectPlaq3D (Lx := Lx) (Ly := Ly) (T := T)) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_; simp only [isNegPlaq_reflect_iff]
    split_ifs with hp <;> [rw [← plaq3D_reflectConfig, reflectConfig3D_mergeConfig, plaq3D_mergeConfig_pos u0 uMinus uPlus hp]; rfl]
  rw [hTri, hMid, hPos, hNeg]

/-- **Exact Boltzmann Weight Factorization Across `z = T` (`boltzmannWeight3D_split_factorization`).** -/
theorem boltzmannWeight3D_split_factorization {Lx Ly T : ℕ} (β : ℝ)
    (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    boltzmannWeight3D β (mergeConfig u0 uPlus uMinus) =
      midWeight β u0 * posWeight β u0 uPlus * posWeight β u0 uMinus := by
  simp only [boltzmannWeight3D, plaquetteAction3D_split, midWeight, posWeight, mul_add, Real.exp_add]

/-! ### 3. Genuine Osterwalder–Seiler Reflection Positivity on the 3D `ℤ₂` Path Integral -/

/-- Positive-half support: `F (mergeConfig u0 uPlus uMinus)` does not depend on `uMinus`. -/
def SupportedInPosHalf {Lx Ly T : ℕ} (F : Z2Config3D Lx Ly (2 * T) → ℝ) : Prop :=
  ∀ u0 uPlus uMinus₁ uMinus₂, F (mergeConfig u0 uPlus uMinus₁) = F (mergeConfig u0 uPlus uMinus₂)

private theorem partitionFn3D_pos_rp (Lx Ly Lz : ℕ) (β : ℝ) : 0 < partitionFn3D Lx Ly Lz β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, Finset.mem_univ _⟩

/-- Normalized Osterwalder–Seiler reflection pairing `⟨(θ F) · G⟩_β` on `Lx × Ly × (2 * T)`. -/
noncomputable def osExpect3D {Lx Ly T : ℕ} (β : ℝ) (F G : Z2Config3D Lx Ly (2 * T) → ℝ) : ℝ :=
  (∑ U : Z2Config3D Lx Ly (2 * T), boltzmannWeight3D β U * F (reflectConfig3D U) * G U) /
    partitionFn3D Lx Ly (2 * T) β

/-- **Exact Symmetry of `osExpect3D`:** `⟨(θ F) G⟩_β = ⟨(θ G) F⟩_β` for all observables `F, G`. -/
theorem osExpect3D_symm {Lx Ly T : ℕ} (β : ℝ) (F G : Z2Config3D Lx Ly (2 * T) → ℝ) :
    osExpect3D β F G = osExpect3D β G F := by
  unfold osExpect3D; congr 1
  rw [← Fintype.sum_equiv (reflectConfig3DEquiv Lx Ly T) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun U _ => ?_
  change boltzmannWeight3D β (reflectConfig3D U) * F (reflectConfig3D (reflectConfig3D U)) *
    G (reflectConfig3D U) = boltzmannWeight3D β U * G (reflectConfig3D U) * F U
  rw [boltzmannWeight3D_reflect, reflectConfig3D_invol]; ring

/-- Exact half-space sum factorization for any pair of positive-half observables `F, G`. -/
theorem z2_3d_os_bilinear_sum_factorization {Lx Ly T : ℕ} (β : ℝ)
    {F G : Z2Config3D Lx Ly (2 * T) → ℝ} (hF : SupportedInPosHalf F) (hG : SupportedInPosHalf G) :
    (∑ U : Z2Config3D Lx Ly (2 * T), boltzmannWeight3D β U * F (reflectConfig3D U) * G U) =
    ∑ u0 : MidLink Lx Ly T → ZMod 2, midWeight β u0 *
      (∑ uMinus : PosLink Lx Ly T → ZMod 2, posWeight β u0 uMinus * F (mergeConfig u0 uMinus uMinus)) *
      (∑ uPlus : PosLink Lx Ly T → ZMod 2, posWeight β u0 uPlus * G (mergeConfig u0 uPlus uPlus)) := by
  rw [← Fintype.sum_equiv (configSplitEquiv Lx Ly T).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u0 _ => ?_; rw [Fintype.sum_prod_type]
  calc (∑ uPlus, ∑ uMinus, boltzmannWeight3D β (mergeConfig u0 uPlus uMinus) *
          F (reflectConfig3D (mergeConfig u0 uPlus uMinus)) * G (mergeConfig u0 uPlus uMinus))
      = ∑ uPlus, ∑ uMinus, midWeight β u0 * (posWeight β u0 uMinus * F (mergeConfig u0 uMinus uMinus)) *
          (posWeight β u0 uPlus * G (mergeConfig u0 uPlus uPlus)) :=
        Finset.sum_congr rfl fun uPlus _ => Finset.sum_congr rfl fun uMinus _ => by
          rw [boltzmannWeight3D_split_factorization, reflectConfig3D_mergeConfig,
            hF u0 uMinus uPlus uMinus, hG u0 uPlus uMinus uPlus]; ring
    _ = ∑ uPlus, (midWeight β u0 * ∑ uMinus, posWeight β u0 uMinus * F (mergeConfig u0 uMinus uMinus)) *
          (posWeight β u0 uPlus * G (mergeConfig u0 uPlus uPlus)) :=
        Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [← Finset.mul_sum]

/-- **Osterwalder–Seiler Reflection Positivity Sum Identity (`z2_3d_reflection_positivity_sum`).** -/
theorem z2_3d_reflection_positivity_sum {Lx Ly T : ℕ} (β : ℝ)
    {F : Z2Config3D Lx Ly (2 * T) → ℝ} (hF : SupportedInPosHalf F) :
    (∑ U : Z2Config3D Lx Ly (2 * T), boltzmannWeight3D β U * F (reflectConfig3D U) * F U) =
    (∑ u0 : MidLink Lx Ly T → ZMod 2, midWeight β u0 *
      (∑ uPlus : PosLink Lx Ly T → ZMod 2, posWeight β u0 uPlus * F (mergeConfig u0 uPlus uPlus)) ^ 2) ∧
    0 ≤ ∑ U : Z2Config3D Lx Ly (2 * T), boltzmannWeight3D β U * F (reflectConfig3D U) * F U := by
  have hEq : (∑ U : Z2Config3D Lx Ly (2 * T), boltzmannWeight3D β U * F (reflectConfig3D U) * F U) =
      ∑ u0 : MidLink Lx Ly T → ZMod 2, midWeight β u0 *
        (∑ uPlus : PosLink Lx Ly T → ZMod 2, posWeight β u0 uPlus * F (mergeConfig u0 uPlus uPlus)) ^ 2 := by
    rw [z2_3d_os_bilinear_sum_factorization β hF hF]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨hEq, hEq ▸ Finset.sum_nonneg fun u0 _ => mul_nonneg (le_of_lt (midWeight_pos β u0)) (sq_nonneg _)⟩

/-- **Genuine Osterwalder–Seiler Reflection Positivity (`z2_3d_reflection_positivity`):** `0 ≤ osExpect3D β F F`. -/
theorem z2_3d_reflection_positivity {Lx Ly T : ℕ} (β : ℝ)
    {F : Z2Config3D Lx Ly (2 * T) → ℝ} (hF : SupportedInPosHalf F) : 0 ≤ osExpect3D β F F :=
  div_nonneg (z2_3d_reflection_positivity_sum β hF).2 (le_of_lt (partitionFn3D_pos_rp Lx Ly (2 * T) β))

/-! ### 4. Direct Bridge to `MathlibOSInnerProduct` (`OSBilinearForm`, `OSPreHilbert`) & Witnesses -/

abbrev PosHalfConfig (Lx Ly T : ℕ) := (MidLink Lx Ly T → ZMod 2) × (PosLink Lx Ly T → ZMod 2)
abbrev PosHalfObs (Lx Ly T : ℕ) := PosHalfConfig Lx Ly T → ℝ
def liftPosHalfObs {Lx Ly T : ℕ} (f : PosHalfObs Lx Ly T) (U : Z2Config3D Lx Ly (2 * T)) : ℝ :=
  f ((splitConfig U).1, (splitConfig U).2.1)
def restrictPosHalfObs {Lx Ly T : ℕ} (F : Z2Config3D Lx Ly (2 * T) → ℝ) : PosHalfObs Lx Ly T :=
  fun p => F (mergeConfig p.1 p.2 0)

private lemma liftPosHalfObs_mergeConfig {Lx Ly T : ℕ} (f : PosHalfObs Lx Ly T)
    (u0 : MidLink Lx Ly T → ZMod 2) (uPlus uMinus : PosLink Lx Ly T → ZMod 2) :
    liftPosHalfObs f (mergeConfig u0 uPlus uMinus) = f (u0, uPlus) := by
  have h : splitConfig (mergeConfig u0 uPlus uMinus) = (u0, uPlus, uMinus) :=
    (configSplitEquiv Lx Ly T).right_inv (u0, uPlus, uMinus)
  simp only [liftPosHalfObs, h]
theorem liftPosHalfObs_supported {Lx Ly T : ℕ} (f : PosHalfObs Lx Ly T) :
    SupportedInPosHalf (liftPosHalfObs f) := fun _ _ _ _ => by rw [liftPosHalfObs_mergeConfig, liftPosHalfObs_mergeConfig]
private lemma liftPosHalfObs_restrict_eq {Lx Ly T : ℕ} {F : Z2Config3D Lx Ly (2 * T) → ℝ}
    (hF : SupportedInPosHalf F) : liftPosHalfObs (restrictPosHalfObs F) = F := by
  funext U
  have hU : U = mergeConfig (splitConfig U).1 (splitConfig U).2.1 (splitConfig U).2.2 :=
    ((configSplitEquiv Lx Ly T).left_inv U).symm
  conv_rhs => rw [hU]
  exact hF (splitConfig U).1 (splitConfig U).2.1 0 (splitConfig U).2.2

/-- **Genuine 3D `ℤ₂` Lattice `OSBilinearForm` (`z2D3OSBilinearForm`).** -/
noncomputable def z2D3OSBilinearForm (Lx Ly T : ℕ) (β : ℝ) : OSBilinearForm (PosHalfObs Lx Ly T) where
  toFun f g := osExpect3D β (liftPosHalfObs f) (liftPosHalfObs g)
  add_left f₁ f₂ g := by
    simp only [osExpect3D, ← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun U _ => ?_
    change boltzmannWeight3D β U * (liftPosHalfObs f₁ (reflectConfig3D U) + liftPosHalfObs f₂ (reflectConfig3D U)) *
      liftPosHalfObs g U = _; ring
  smul_left c f g := by
    simp only [osExpect3D, mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun U _ => ?_
    change boltzmannWeight3D β U * (c * liftPosHalfObs f (reflectConfig3D U)) * liftPosHalfObs g U = _; ring
  symm f g := osExpect3D_symm β (liftPosHalfObs f) (liftPosHalfObs g)
  pos_semidef f := z2_3d_reflection_positivity β (liftPosHalfObs_supported f)

/-- Mathlib `LinearMap.BilinForm ℝ` and `InnerProductSpace ℝ` `OSPreHilbert` on 3D `ℤ₂` observables. -/
noncomputable abbrev z2D3MathlibBilinForm (Lx Ly T : ℕ) (β : ℝ) :
    LinearMap.BilinForm ℝ (PosHalfObs Lx Ly T) := (z2D3OSBilinearForm Lx Ly T β).toMathlibBilinForm
noncomputable abbrev z2D3OSPreHilbert (Lx Ly T : ℕ) (β : ℝ) :=
  OSPreHilbert (z2D3MathlibBilinForm Lx Ly T β)
    (z2D3OSBilinearForm Lx Ly T β).toMathlibBilinForm_isSymm (z2D3OSBilinearForm Lx Ly T β).toMathlibBilinForm_pos

/-- **Genuine 3D `ℤ₂` OS Cauchy–Schwarz Inequality (`z2_3d_os_cauchy_schwarz`).** -/
theorem z2_3d_os_cauchy_schwarz {Lx Ly T : ℕ} (β : ℝ)
    {F G : Z2Config3D Lx Ly (2 * T) → ℝ} (hF : SupportedInPosHalf F) (hG : SupportedInPosHalf G) :
    (osExpect3D β F G) ^ 2 ≤ osExpect3D β F F * osExpect3D β G G := by
  have hCS := bilinForm_cauchy_schwarz (z2D3MathlibBilinForm Lx Ly T β)
    (z2D3OSBilinearForm Lx Ly T β).toMathlibBilinForm_isSymm
    (z2D3OSBilinearForm Lx Ly T β).toMathlibBilinForm_pos (restrictPosHalfObs F) (restrictPosHalfObs G)
  simpa only [z2D3MathlibBilinForm, OSBilinearForm.toMathlibBilinForm_apply,
    z2D3OSBilinearForm, liftPosHalfObs_restrict_eq hF, liftPosHalfObs_restrict_eq hG] using hCS

/-- Plaquette spin observable `U ↦ σ(U_p) ∈ {-1, +1}` and its positive-half support. -/
def plaqSpinObs {Lx Ly T : ℕ} (p : Plaq3D Lx Ly (2 * T)) (U : Z2Config3D Lx Ly (2 * T)) : ℝ := z2Spin (plaq3D U p)

theorem plaqSpinObs_supported_of_pos_or_mid {Lx Ly T : ℕ} {p : Plaq3D Lx Ly (2 * T)}
    (hp : isMidPlaq p ∨ isPosPlaq p) : SupportedInPosHalf (plaqSpinObs p) := fun u0 uPlus uMinus₁ uMinus₂ => by
  unfold plaqSpinObs; rcases hp with hm | hpos
  · rw [plaq3D_mergeConfig_mid u0 uPlus uMinus₁ hm, plaq3D_mergeConfig_mid u0 uPlus uMinus₂ hm]
  · rw [plaq3D_mergeConfig_pos u0 uPlus uMinus₁ hpos, plaq3D_mergeConfig_pos u0 uPlus uMinus₂ hpos]

theorem osExpect3D_plaqSpinObs_eq_reflected_correlator {Lx Ly T : ℕ} (β : ℝ) (p : Plaq3D Lx Ly (2 * T)) :
    osExpect3D β (plaqSpinObs p) (plaqSpinObs p) =
      (∑ U : Z2Config3D Lx Ly (2 * T),
        boltzmannWeight3D β U * z2Spin (plaq3D U (reflectPlaq3D p)) * z2Spin (plaq3D U p)) /
        partitionFn3D Lx Ly (2 * T) β := by simp only [osExpect3D, plaqSpinObs, plaq3D_reflectConfig]

/-- **Positive-Half Plaquette Correlator Nonnegativity (`z2_3d_plaquette_correlator_nonneg`).** -/
theorem z2_3d_plaquette_correlator_nonneg {Lx Ly T : ℕ} (β : ℝ) {p : Plaq3D Lx Ly (2 * T)}
    (hp : isMidPlaq p ∨ isPosPlaq p) : 0 ≤ osExpect3D β (plaqSpinObs p) (plaqSpinObs p) :=
  z2_3d_reflection_positivity β (plaqSpinObs_supported_of_pos_or_mid hp)
private lemma z2Spin_mul_self (a : ZMod 2) : z2Spin a * z2Spin a = 1 := by rcases z2_cases a with rfl | rfl <;> simp [z2Spin_zero, z2Spin_one]
/-- **Hyperplane Plaquette Normalization (`z2_3d_mid_plaquette_correlator_eq_one`):** `⟨σ(θ p) σ(p)⟩_β = 1 > 0`. -/
theorem z2_3d_mid_plaquette_correlator_eq_one {Lx Ly T : ℕ} (β : ℝ) {p : Plaq3D Lx Ly (2 * T)} (hp : isMidPlaq p) :
    osExpect3D β (plaqSpinObs p) (plaqSpinObs p) = 1 ∧ 0 < osExpect3D β (plaqSpinObs p) (plaqSpinObs p) := by
  have hEq : osExpect3D β (plaqSpinObs p) (plaqSpinObs p) = 1 := by
    rw [osExpect3D_plaqSpinObs_eq_reflected_correlator, isMidPlaq_reflect_eq hp]
    have hNum : (∑ U : Z2Config3D Lx Ly (2 * T),
        boltzmannWeight3D β U * z2Spin (plaq3D U p) * z2Spin (plaq3D U p)) = partitionFn3D Lx Ly (2 * T) β :=
      Finset.sum_congr rfl fun U _ => by rw [mul_assoc, z2Spin_mul_self, mul_one]
    rw [hNum, div_self (ne_of_gt (partitionFn3D_pos_rp Lx Ly (2 * T) β))]
  exact ⟨hEq, by linarith⟩

/-- **Concrete `1 × 1 × 2` Non-Vacuity & Nontrivial OS Pre-Hilbert Witness:**
On `1 × 1 × 2` (`T = 1`, plane `z = 1`), `pMid = .xy (0,0,1)` yields `‖mk β fMid‖ = 1` in
`z2D3OSPreHilbert 1 1 1 β` for all `β`, `pPos = .xy (0,0,2)` obeys reflection positivity and OS
Cauchy–Schwarz against `pMid`, and at `β = 0` `fPos ≠ 0` lies in the OS null space (`mk 0 fPos = 0`). -/
theorem z2_3d_os_prehilbert_nontrivial_witness (β : ℝ) :
    let pMid : Plaq3D 1 1 (2 * 1) := .xy (0, 0, ⟨1, by omega⟩)
    let pPos : Plaq3D 1 1 (2 * 1) := .xy (0, 0, ⟨2, by omega⟩)
    let fMid : PosHalfObs 1 1 1 := restrictPosHalfObs (plaqSpinObs pMid)
    let fPos : PosHalfObs 1 1 1 := restrictPosHalfObs (plaqSpinObs pPos)
    let mk (b : ℝ) := osPreHilbertMk (z2D3MathlibBilinForm 1 1 1 b)
      (z2D3OSBilinearForm 1 1 1 b).toMathlibBilinForm_isSymm (z2D3OSBilinearForm 1 1 1 b).toMathlibBilinForm_pos
    ‖mk β fMid‖ = 1 ∧ 0 ≤ osExpect3D β (plaqSpinObs pPos) (plaqSpinObs pPos) ∧
      (osExpect3D β (plaqSpinObs pPos) (plaqSpinObs pMid)) ^ 2 ≤ osExpect3D β (plaqSpinObs pPos) (plaqSpinObs pPos) ∧
      fPos ≠ 0 ∧ mk 0 fPos = 0 ∧ ‖mk 0 fMid‖ = 1 := by
  intro pMid pPos fMid fPos mk
  have hMid : isMidPlaq pMid := rfl; have hPos : isPosPlaq pPos := by simp [pPos, isPosPlaq]
  have hMidSupp := plaqSpinObs_supported_of_pos_or_mid (Or.inl hMid)
  have hPosSupp := plaqSpinObs_supported_of_pos_or_mid (Or.inr hPos)
  have hNormMid : ∀ b : ℝ, ‖mk b fMid‖ = 1 := fun b => by
    rw [osPreHilbert_norm_mk]; change Real.sqrt (osExpect3D b (liftPosHalfObs fMid) (liftPosHalfObs fMid)) = 1
    rw [liftPosHalfObs_restrict_eq hMidSupp, (z2_3d_mid_plaquette_correlator_eq_one b hMid).1]; exact Real.sqrt_one
  have hCS := z2_3d_os_cauchy_schwarz β hPosSupp hMidSupp
  rw [(z2_3d_mid_plaquette_correlator_eq_one β hMid).1, mul_one] at hCS
  have hfPosNe : fPos ≠ 0 := fun h0 => by
    have hv := congrFun h0 (0, 0)
    have hZero : ∀ e : Link3D 1 1 (2 * 1), (mergeConfig (Lx := 1) (Ly := 1) (T := 1) 0 0 0).eval e = 0 := fun e => by
      by_cases hm : isMidLink e
      · rw [mergeConfig_eval_mid _ _ _ hm]; rfl
      · by_cases hp : isPosLink e
        · rw [mergeConfig_eval_pos _ _ _ hp]; rfl
        · rw [mergeConfig_eval_neg _ _ _ (isNegLink_of_not_mid_not_pos hm hp)]; rfl
    have hVal : fPos (0, 0) = 1 := by
      change z2Spin (plaq3D (mergeConfig (Lx := 1) (Ly := 1) (T := 1) 0 0 0) pPos) = 1
      rw [plaq3D_eq_sum_boundary]; simp [hZero, z2Spin_zero]
    rw [hVal] at hv; exact one_ne_zero hv
  have hPosZeroBeta : osExpect3D 0 (plaqSpinObs pPos) (plaqSpinObs pPos) = 0 := by
    rw [osExpect3D_plaqSpinObs_eq_reflected_correlator]
    have hNe : pPos ≠ reflectPlaq3D pPos := by decide
    have hS : (∑ U : Z2Config3D 1 1 (2 * 1),
        boltzmannWeight3D 0 U * z2Spin (plaq3D U (reflectPlaq3D pPos)) * z2Spin (plaq3D U pPos)) =
        ∑ U : Z2Config3D 1 1 (2 * 1), ∏ p ∈ ({pPos, reflectPlaq3D pPos} : Finset (Plaq3D 1 1 (2 * 1))),
          z2Spin (plaq3D U p) :=
      Finset.sum_congr rfl fun U _ => by rw [Finset.prod_pair hNe]; simp [boltzmannWeight3D]; ring
    rw [hS, sum_z2Spin_plaqSubset_eq_zero_of_open_boundary _ ⟨.x (0, 0, ⟨2, by omega⟩), by decide⟩, zero_div]
  have hMkPosZero : mk 0 fPos = 0 := by
    rw [osPreHilbertMk_eq_zero_iff]; change osExpect3D 0 (liftPosHalfObs fPos) (liftPosHalfObs fPos) = 0
    rw [liftPosHalfObs_restrict_eq hPosSupp, hPosZeroBeta]
  exact ⟨hNormMid β, z2_3d_plaquette_correlator_nonneg β (Or.inr hPos), hCS, hfPosNe, hMkPosZero, hNormMid 0⟩

end EverythingIsALie.LatticeGauge
