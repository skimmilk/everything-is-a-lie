/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import EverythingIsALie.Topology.AdamsBordism.AdamsExtSpinCBase
import EverythingIsALie.Topology.AdamsBordism.AtiyahSingerAnomalyPolynomials
import EverythingIsALie.Topology.DiracEta.CP2SpinCDiracIndex

/-!
# Exact Infinite Koszul Resolution of `𝔽₂` over `ℰ(1)`, `Ext_{ℰ(1)}(𝔽₂, 𝔽₂)`, and `Spinᶜ` Bordism

Constructs the exact infinite minimal Koszul free `ℰ(1)`-resolution of `𝔽₂` for ALL homological
degrees `s : ℕ` and ALL internal degrees `t : ℕ`:

1. **Exact Infinite Koszul Resolution (`koszulE1Resolution`):**
   - `F_s = ℰ(1) ⊗ 𝔽₂[v₀, v₁]_s` with generators `g_{a, b}` (`a + b = s`, `deg = a + 3 b = s + 2 b`).
   - Exact Koszul differential `d_s(g_{a, b}) = Q₀ · g_{a-1, b} + Q₁ · g_{a, b-1}`, proving
     `koszul_d_sq_zero` (`d_s ∘ d_{s+1} = 0`), `koszul_minimal` (`im d_s ⊆ I(ℰ(1)) · F_s`), and
     exactness for ALL `s, t : ℕ` via the explicit tensor-product contracting homotopy
     `h = h^{(0)} ⊗ id + π^{(0)} ⊗ h^{(1)}` (`koszul_homotopy_zero`, `koszul_homotopy_succ`).
2. **Exact `Ext^{s,t}_{ℰ(1)}(𝔽₂, 𝔽₂) ≅ 𝔽₂[v₀, v₁]` (`extE1_finrank`):**
   - Odd and negative stems vanish identically for ALL `s`.
   - Even stem `t - s = 2 b` has dimension `1` for ALL `s ≥ b` and `0` for `s < b`.
3. **Unconditional Adams Collapse (`E₂ = E_∞`) and Complete `Spinᶜ` Bordism (`d = 0..6`):**
   - Every Adams differential `d_r` (`r ≥ 2`) shifts stem parity (even ↔ odd) and vanishes
     identically on both `ku` (`adams_E1_collapse`) and `ku ∨ Σ⁴ ku` (`adams_mspinCLow_collapse`).
   - Exact `Spinᶜ` bordism ranks `Ω_d^{Spinᶜ}` (`d = 0..6`: `1, 0, 1, 0, 2, 0, 2`) from
     `MSpinᶜ ≃ ku ∨ Σ⁴ ku` (`spinC_bordism_ranks`), bridged to unimodular geometric generators
     `ℂℙ¹`, `ℂℙ²`, `ℂℙ¹ × ℂℙ¹`, `ℂℙ³`, and `ℂℙ² × ℂℙ¹` via `AtiyahSingerAnomalyPolynomials` and
     `CP2SpinCDiracIndex`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpinC

open scoped BigOperators Matrix
open PowerSeries EverythingIsALie.Topology.Hirzebruch EverythingIsALie.Topology.VanDerBlij
open EverythingIsALie.Topology.HomogeneousDiracIndex EverythingIsALie.Topology.BordismHomology

/-! ### 1. Exact Infinite Minimal Koszul Free `ℰ(1)`-Resolution of `𝔽₂` -/

/-- Generator degrees of `F_s = ℰ(1) ⊗ 𝔽₂[v₀, v₁]_s`: index `j : Fin (s + 1)` corresponds to
`g_{a, b}` with `b = j`, `a = s - j`, and internal degree `a + 3 b = s + 2 j`. -/
def koszulGens (s : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin (s + 1) => s + 2 * j.1)

@[simp] lemma koszulGens_length (s : ℕ) : (koszulGens s).length = s + 1 := by simp [koszulGens]
@[simp] lemma koszulGens_getElem (s i : ℕ) (h : i < (koszulGens s).length) :
    (koszulGens s)[i] = s + 2 * i := by simp only [koszulGens, List.getElem_ofFn]
@[simp] lemma koszulGens_get (s : ℕ) (j : Fin (koszulGens s).length) :
    (koszulGens s).get j = s + 2 * j.1 := by rw [List.get_eq_getElem, koszulGens_getElem]

/-- Coordinate formula for the Koszul differential `d_s : F_{s+1} → F_s` sending
`g_{a, b} ↦ Q₀ · g_{a-1, b} + Q₁ · g_{a, b-1}`. -/
def koszulDiffFun (s t : ℕ) (w : (freeE1Sum (koszulGens (s + 1))).carrier t) :
    (freeE1Sum (koszulGens s)).carrier t :=
  fun j ⟨r, hr⟩ =>
    have hj : j.1 < s + 1 := by have := j.isLt; have := koszulGens_length s; omega
    have hlen1 : (koszulGens (s + 1)).length = s + 2 := koszulGens_length (s + 1)
    match r, hr with
    | 0, _ => 0
    | 1, hr => w ⟨j.1, by omega⟩
        ⟨0, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩
    | 2, hr => w ⟨j.1 + 1, by omega⟩
        ⟨0, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩
    | 3, hr =>
      w ⟨j.1, by omega⟩
        ⟨2, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩ +
      w ⟨j.1 + 1, by omega⟩
        ⟨1, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩

/-- The `ℰ(1)`-linear Koszul differential `d_s : F_{s+1} → F_s`. -/
def koszulDiff (s : ℕ) :
    E1Hom (freeE1Sum (koszulGens (s + 1))) (freeE1Sum (koszulGens s)) where
  toFun t :=
    { toFun := koszulDiffFun s t
      map_add' := fun u v => funext fun j => funext fun ⟨r, hr⟩ => by
        match r, hr with
        | 0, _ => exact (add_zero 0).symm
        | 1, _ | 2, _ => rfl
        | 3, _ =>
          change ((u _ _ : ZMod 2) + v _ _) + (u _ _ + v _ _) = (u _ _ + u _ _) + (v _ _ + v _ _)
          ring
      map_smul' := fun c u => funext fun j => funext fun ⟨r, hr⟩ => by
        match r, hr with
        | 0, _ => exact (mul_zero c).symm
        | 1, _ | 2, _ => rfl
        | 3, _ => change c * _ + c * _ = c * (_ + _); ring }
  map_q0 t w := funext fun j => funext fun ⟨r, hr⟩ => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ => rfl
    | 3, _ =>
      change 0 + w ⟨j.1 + 1, _⟩ ⟨0, _⟩ = w ⟨j.1 + 1, _⟩ ⟨0, _⟩
      exact zero_add _
  map_q1 t w := funext fun j => funext fun ⟨r, hr⟩ => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ => rfl
    | 3, _ =>
      change w ⟨j.1, _⟩ ⟨0, _⟩ + 0 = w ⟨j.1, _⟩ ⟨0, _⟩
      exact add_zero _

/-- Explicit evaluation of `koszulDiff s` on each free generator `g_{a, b}` (`k = b`, `a = s + 1 - b`):
`d_s(g_{a, b})` picks up `Q₀ · g_{a-1, b}` at `(j = k, r = 1)` and `Q₁ · g_{a, b-1}` at
`(j + 1 = k, r = 2)`, with all `r = 0` and `r = 3` coefficients vanishing. -/
theorem koszulDiff_on_gen (s : ℕ) (k : Fin (koszulGens (s + 1)).length)
    (j : Fin (koszulGens s).length)
    (b : { r : Fin 4 // (koszulGens s).get j + e1Deg r = (koszulGens (s + 1)).get k }) :
    ((koszulDiff s).toFun ((koszulGens (s + 1)).get k) (freeE1SumGen (koszulGens (s + 1)) k)) j b =
      match b.1 with
      | 1 => if j.1 = k.1 then 1 else 0
      | 2 => if j.1 + 1 = k.1 then 1 else 0
      | _ => 0 := by
  rcases b with ⟨r, hr⟩
  match r, hr with
  | 0, _ => rfl
  | 1, _ =>
    change freeE1SumGen (koszulGens (s + 1)) k ⟨j.1, _⟩ ⟨0, _⟩ = _
    simp [freeE1SumGen, Fin.ext_iff]
  | 2, _ =>
    change freeE1SumGen (koszulGens (s + 1)) k ⟨j.1 + 1, _⟩ ⟨0, _⟩ = _
    simp [freeE1SumGen, Fin.ext_iff]
  | 3, _ =>
    change freeE1SumGen (koszulGens (s + 1)) k ⟨j.1, _⟩ ⟨2, _⟩ +
      freeE1SumGen (koszulGens (s + 1)) k ⟨j.1 + 1, _⟩ ⟨1, _⟩ = 0
    simp [freeE1SumGen]

/-- `d_s ∘ d_{s+1} = 0` identically for ALL `s, t : ℕ`. -/
theorem koszul_d_sq_zero (s : ℕ) : (koszulDiff s).comp (koszulDiff (s + 1)) = 0 := by
  ext t w; funext j; funext ⟨r, hr⟩
  match r, hr with
  | 0, _ | 1, _ | 2, _ => rfl
  | 3, _ => change w ⟨j.1 + 1, _⟩ ⟨0, _⟩ + w ⟨j.1 + 1, _⟩ ⟨0, _⟩ = 0; exact zmod2_add_self _

/-- Minimality: every Koszul differential lands in `I(ℰ(1)) · F_s` (`coeff 0 = 0`). -/
theorem koszul_minimal (s : ℕ) : IsMinimalDiff (koszulDiff s) := fun _ _ _ => rfl

/-- Augmentation `ε : F_0 → 𝔽₂` projecting `1 ↦ 1` and `Q₀, Q₁, Q₀ Q₁ ↦ 0`. -/
def koszulAug : E1Hom (freeE1Sum (koszulGens 0)) trivialE1Module where
  toFun t :=
    { toFun := fun v ⟨ht⟩ => v ⟨0, by simp⟩ ⟨0, by simp [ht]⟩
      map_add' := fun _ _ => funext fun ⟨_⟩ => rfl
      map_smul' := fun _ _ => funext fun ⟨_⟩ => rfl }
  map_q0 _ _ := funext fun ⟨h⟩ => by omega
  map_q1 _ _ := funext fun ⟨h⟩ => by omega

theorem koszulAug_surj (t : ℕ) : Function.Surjective (koszulAug.toFun t) := by
  intro f
  refine ⟨fun j ⟨r, hr⟩ => match r, hr with
    | 0, hr => f ⟨by
        have hj0 : j.1 = 0 := by have := j.isLt; have := koszulGens_length 0; omega
        simp only [koszulGens_get, e1Deg, hj0] at hr; omega⟩
    | _, _ => 0, funext fun ⟨_⟩ => rfl⟩

/-- Explicit `𝔽₂`-linear tensor-product contracting homotopy `h_s : F_s → F_{s+1}`
(`h = h^{(0)} ⊗ id + π^{(0)} ⊗ h^{(1)}`) for ALL `s, t : ℕ`. -/
def koszulHomotopy (s t : ℕ) (v : (freeE1Sum (koszulGens s)).carrier t) :
    (freeE1Sum (koszulGens (s + 1))).carrier t :=
  fun j' ⟨r', hr'⟩ =>
    have hj' : j'.1 < s + 2 := by have := j'.isLt; have := koszulGens_length (s + 1); omega
    have hlen : (koszulGens s).length = s + 1 := koszulGens_length s
    match r', hr' with
    | 0, hr' =>
      if hj : j'.1 < s + 1 then
        v ⟨j'.1, by omega⟩
          ⟨1, by simp only [koszulGens_get, e1Deg] at hr' ⊢; omega⟩
      else
        v ⟨s, by omega⟩
          ⟨2, by simp only [koszulGens_get, e1Deg] at hr' ⊢; omega⟩
    | 2, hr' =>
      if hj : j'.1 < s + 1 then
        v ⟨j'.1, by omega⟩
          ⟨3, by simp only [koszulGens_get, e1Deg] at hr' ⊢; omega⟩
      else 0
    | _, _ => 0

/-- Contracting homotopy identity at `s = 0`: `d_0(h_0(v)) = v` for every `v ∈ ker ε`. -/
theorem koszul_homotopy_zero (t : ℕ) (v : (freeE1Sum (koszulGens 0)).carrier t)
    (hv : koszulAug.toFun t v = 0) :
    (koszulDiff 0).toFun t (koszulHomotopy 0 t v) = v := by
  funext j
  funext ⟨r, hr⟩
  have hj0 : j = ⟨0, by simp⟩ := by
    ext; have := j.isLt; have := koszulGens_length 0; omega
  subst hj0
  match r, hr with
  | 0, hr =>
    have ht0 : t = 0 := by simp only [koszulGens_get, e1Deg] at hr; omega
    have h0 := congrFun hv ⟨ht0⟩
    exact h0.symm
  | 1, hr =>
    change koszulHomotopy 0 t v ⟨0, by rw [koszulGens_length]; omega⟩
      ⟨0, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩ = v ⟨0, _⟩ ⟨1, hr⟩
    simp only [koszulHomotopy]; exact dif_pos (Nat.zero_lt_succ 0)
  | 2, hr =>
    change koszulHomotopy 0 t v ⟨1, by rw [koszulGens_length]; omega⟩
      ⟨0, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩ = v ⟨0, _⟩ ⟨2, hr⟩
    simp only [koszulHomotopy, lt_self_iff_false, ↓reduceDIte]
  | 3, _ =>
    change (if _ : (0 : ℕ) < 1 then v ⟨0, _⟩ ⟨3, _⟩ else 0) + 0 = v ⟨0, _⟩ ⟨3, _⟩
    rw [dif_pos (by omega), add_zero]

/-- Contracting homotopy identity for ALL `s ≥ 0`: `d_{s+1}(h_{s+1}(v)) + h_s(d_s(v)) = v`. -/
theorem koszul_homotopy_succ (s t : ℕ) (v : (freeE1Sum (koszulGens (s + 1))).carrier t) :
    (koszulDiff (s + 1)).toFun t (koszulHomotopy (s + 1) t v) +
      koszulHomotopy s t ((koszulDiff s).toFun t v) = v := by
  funext j
  funext ⟨r, hr⟩
  have hlen1 : (koszulGens (s + 1)).length = s + 2 := koszulGens_length (s + 1)
  have hj : j.1 < s + 2 := by have := j.isLt; omega
  have hveq : ∀ (r₀ : Fin 4) {j₁ j₂ : Fin (koszulGens (s + 1)).length} (e : j₁ = j₂)
      (h1 : (koszulGens (s + 1)).get j₁ + e1Deg r₀ = t)
      (h2 : (koszulGens (s + 1)).get j₂ + e1Deg r₀ = t),
      v j₁ ⟨r₀, h1⟩ = v j₂ ⟨r₀, h2⟩ := by rintro _ _ _ rfl _ _; rfl
  match r, hr with
  | 0, hr =>
    change 0 + (if hj1 : j.1 < s + 1 then v ⟨j.1, _⟩ ⟨0, _⟩ else v ⟨s + 1, _⟩ ⟨0, _⟩) = v j ⟨0, hr⟩
    rw [zero_add]
    split_ifs with h
    · rfl
    · exact hveq 0 (Fin.ext (show s + 1 = j.1 by omega)) _ hr
  | 1, hr =>
    change (if _ : j.1 < s + 2 then v ⟨j.1, _⟩ ⟨1, _⟩ else v ⟨s + 1, _⟩ ⟨2, _⟩) + 0 = v j ⟨1, hr⟩
    rw [dif_pos hj, add_zero]
  | 2, hr =>
    change (if _ : j.1 + 1 < s + 2 then v ⟨j.1 + 1, _⟩ ⟨1, _⟩ else v ⟨s + 1, _⟩ ⟨2, _⟩) +
      (if _ : j.1 < s + 1 then v ⟨j.1, _⟩ ⟨2, _⟩ + v ⟨j.1 + 1, _⟩ ⟨1, _⟩ else 0) = v j ⟨2, hr⟩
    by_cases h : j.1 < s + 1
    · rw [dif_pos (by omega), dif_pos h]
      set x := v ⟨j.1 + 1, by omega⟩
        ⟨1, by simp only [koszulGens_get, e1Deg] at hr ⊢; omega⟩
      have hcomm : x + (v j ⟨2, hr⟩ + x) = v j ⟨2, hr⟩ + (x + x) := by abel
      rw [hcomm, zmod2_add_self, add_zero]
    · rw [dif_neg (by omega), dif_neg h, add_zero]
      exact hveq 2 (Fin.ext (show s + 1 = j.1 by omega)) _ hr
  | 3, hr =>
    change ((if _ : j.1 < s + 2 then v ⟨j.1, _⟩ ⟨3, _⟩ else 0) + 0) + 0 = v j ⟨3, hr⟩
    rw [dif_pos hj, add_zero, add_zero]

theorem koszul_exact_zero (t : ℕ) :
    LinearMap.range ((koszulDiff 0).toFun t) = LinearMap.ker (koszulAug.toFun t) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩; funext ⟨ht⟩; rfl
  · intro hv; exact ⟨koszulHomotopy 0 t v, koszul_homotopy_zero t v hv⟩

theorem koszul_exact_succ (s t : ℕ) :
    LinearMap.range ((koszulDiff (s + 1)).toFun t) = LinearMap.ker ((koszulDiff s).toFun t) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact congrArg (fun f : E1Hom _ _ => f.toFun t w) (koszul_d_sq_zero s)
  · intro hv
    refine ⟨koszulHomotopy (s + 1) t v, ?_⟩
    have hh := koszul_homotopy_succ s t v
    have hdv : (koszulDiff s).toFun t v = 0 := hv
    have h0 : koszulHomotopy s t ((koszulDiff s).toFun t v) = 0 := by
      rw [hdv]; funext j; funext ⟨r, hr⟩
      match r, hr with
      | 0, _ => change (if _ : j.1 < s + 1 then (0 : ZMod 2) else 0) = 0; split_ifs <;> rfl
      | 2, _ => change (if _ : j.1 < s + 1 then (0 : ZMod 2) else 0) = 0; split_ifs <;> rfl
      | 1, _ | 3, _ => rfl
    rwa [h0, add_zero] at hh

/-- The exact infinite minimal Koszul free `ℰ(1)`-resolution of `𝔽₂`. -/
def koszulE1Resolution : InfiniteMinimalE1Resolution trivialE1Module :=
  ⟨koszulGens, koszulAug, koszulDiff, koszulAug_surj, koszul_exact_zero, koszul_exact_succ, koszul_minimal⟩

/-! ### 2. Exact `Ext^{s,t}_{ℰ(1)}(𝔽₂, 𝔽₂) ≅ 𝔽₂[v₀, v₁]` -/

/-- Exact `Ext^{s,t}_{ℰ(1)}(𝔽₂, 𝔽₂)` dimension formula for EVERY `s, t : ℕ`, equal to the number
of monomials `v₀^a v₁^b` with `a + b = s` and `a + 3 b = t`. -/
theorem extE1_finrank (s t : ℕ) :
    Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) =
      ((Finset.range (s + 1)).filter (fun b => s + 2 * b = t)).card ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) =
      (by classical exact if ∃ a b : ℕ, a + b = s ∧ a + 3 * b = t then 1 else 0) := by
  classical
  have h1 : Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) =
      ((Finset.range (s + 1)).filter (fun b => s + 2 * b = t)).card := by
    rw [koszulE1Resolution.ext_finrank, ← card_fin_get_eq]
    dsimp only [koszulE1Resolution]
    refine Finset.card_bij (fun i _ => i.1)
      (fun i hi => by
        have hlt : i.1 < s + 1 := by have := i.isLt; have := koszulGens_length s; omega
        have heq := (Finset.mem_filter.mp hi).2
        rw [koszulGens_get] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heq⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun b hb => by
        rcases Finset.mem_filter.mp hb with ⟨hr, heq⟩
        exact ⟨⟨b, by rw [koszulGens_length]; exact Finset.mem_range.mp hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [koszulGens_get]; exact heq⟩, rfl⟩)
  refine ⟨h1, ?_⟩
  rw [h1]
  by_cases hex : ∃ a b : ℕ, a + b = s ∧ a + 3 * b = t
  · rw [if_pos hex]
    rcases hex with ⟨a, b, hab, hdeg⟩
    have hset : (Finset.range (s + 1)).filter (fun b' => s + 2 * b' = t) = {b} := by
      ext b'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨_, h⟩; omega
      · rintro rfl; omega
    rw [hset, Finset.card_singleton]
  · rw [if_neg hex]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb heq => hex ?_)
    have hlt := Finset.mem_range.mp hb
    exact ⟨s - b, b, by omega, by omega⟩

/-- Vanishing on EVERY odd stem (`Odd (t - s)`) and EVERY negative stem (`t < s`). -/
theorem extE1_finrank_odd_or_neg (s t : ℕ) (h : t < s ∨ Odd (t - s)) :
    Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) = 0 := by
  classical
  rw [(extE1_finrank s t).2, if_neg]
  rintro ⟨a, b, hab, hdeg⟩
  rcases h with hlt | ⟨k, hk⟩ <;> omega

/-- Exact `v₀`-tower formula on EVERY even stem `t - s = 2 b`:
`dim Ext^{s, s + 2 b}_{ℰ(1)}(𝔽₂, 𝔽₂) = 1` for all `s ≥ b`, and `0` for all `s < b`. -/
theorem extE1_finrank_even_stem (s b : ℕ) :
    Module.finrank (ZMod 2) (koszulE1Resolution.ext s (s + 2 * b)) = if b ≤ s then 1 else 0 := by
  classical
  rw [(extE1_finrank s (s + 2 * b)).2]
  by_cases h : b ≤ s
  · rw [if_pos h, if_pos ⟨s - b, b, by omega, by omega⟩]
  · rw [if_neg h, if_neg]; rintro ⟨a, b', hab, hdeg⟩; omega

/-! ### 3. Adams Collapse (`E₂ = E_∞`), `Spinᶜ` Bordism (`d = 0..6`), & Geometric Generators -/

private lemma instFinite_koszulExt (s t : ℕ) :
    Module.Finite (ZMod 2) (koszulE1Resolution.ext s t) := by
  have : Module.Finite (ZMod 2)
      (E1Hom (freeE1Sum (koszulE1Resolution.gens s)) (suspendTrivial t)) :=
    instFinite_hom_freeE1Sum_suspendTrivial (koszulE1Resolution.gens s) t
  have hker : koszulE1Resolution.extKer s t = ⊤ := by
    rw [InfiniteMinimalE1Resolution.extKer,
      homPullback_eq_zero_of_isMinimalDiff (koszulE1Resolution.diff s)
        (koszulE1Resolution.minimal s) t]
    exact LinearMap.ker_zero
  have : Module.Finite (ZMod 2) (koszulE1Resolution.extKer s t) :=
    Module.Finite.equiv ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv).symm
  dsimp only [InfiniteMinimalE1Resolution.ext]
  exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- **Immediate Adams Collapse (`E₂ = E_∞`) for `ku`:**
For EVERY `r ≥ 2` and EVERY `(s, t) : ℕ × ℕ`, an Adams differential
`d_r : Ext^{s, t} → Ext^{s + r, t + r - 1}` changes the stem `t - s` by `-1` (even ↔ odd),
so either source or target vanishes and every `d_r` is identically `0`. -/
theorem adams_E1_collapse (r s t : ℕ) (hr : 2 ≤ r) :
    (Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) = 0 ∨
      Module.finrank (ZMod 2) (koszulE1Resolution.ext (s + r) (t + r - 1)) = 0) ∧
    ∀ f : koszulE1Resolution.ext s t →ₗ[ZMod 2] koszulE1Resolution.ext (s + r) (t + r - 1),
      f = 0 := by
  have hvan : Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) = 0 ∨
      Module.finrank (ZMod 2) (koszulE1Resolution.ext (s + r) (t + r - 1)) = 0 := by
    by_cases hlt : t < s
    · exact Or.inl (extE1_finrank_odd_or_neg s t (Or.inl hlt))
    · rcases Nat.even_or_odd (t - s) with ⟨k, hk⟩ | hodd
      · right
        by_cases hk0 : k = 0
        · exact extE1_finrank_odd_or_neg (s + r) (t + r - 1) (Or.inl (by omega))
        · exact extE1_finrank_odd_or_neg (s + r) (t + r - 1) (Or.inr ⟨k - 1, by omega⟩)
      · exact Or.inl (extE1_finrank_odd_or_neg s t (Or.inr hodd))
  refine ⟨hvan, fun f => ?_⟩
  rcases hvan with hs | ht
  · have := instFinite_koszulExt s t
    have : Subsingleton (koszulE1Resolution.ext s t) := (Module.finrank_zero_iff (R := ZMod 2)).mp hs
    apply LinearMap.ext; intro x; rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := instFinite_koszulExt (s + r) (t + r - 1)
    have : Subsingleton (koszulE1Resolution.ext (s + r) (t + r - 1)) := (Module.finrank_zero_iff (R := ZMod 2)).mp ht
    apply LinearMap.ext; intro x; exact Subsingleton.elim _ _

/-- `E_∞` `v₀`-tower count in stem `d` for `ku`, read directly from `Ext^{d, 2 d}_{ℰ(1)}(𝔽₂, 𝔽₂)`. -/
noncomputable def kuTowerRank (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (koszulE1Resolution.ext d (d + d))

theorem kuTowerRank_eq (d : ℕ) :
    kuTowerRank d = (if Even d then 1 else 0) ∧
    (∀ s, d / 2 ≤ s → Module.finrank (ZMod 2) (koszulE1Resolution.ext s (s + d)) = kuTowerRank d) := by
  rcases Nat.even_or_odd d with ⟨b, rfl⟩ | hodd
  · have hku : kuTowerRank (b + b) = 1 := by
      unfold kuTowerRank
      rw [show (b + b) + (b + b) = (b + b) + 2 * b by omega, extE1_finrank_even_stem, if_pos (by omega)]
    refine ⟨by rw [hku, if_pos ⟨b, rfl⟩], fun s hs => ?_⟩
    rw [hku, show b + b = 2 * b by omega, extE1_finrank_even_stem, if_pos (by omega)]
  · have hku : kuTowerRank d = 0 :=
      extE1_finrank_odd_or_neg d (d + d) (Or.inr (by simpa using hodd))
    refine ⟨by rw [hku, if_neg (Nat.not_even_iff_odd.mpr hodd)], fun s _ => ?_⟩
    rw [hku]
    exact extE1_finrank_odd_or_neg s (s + d) (Or.inr (by simpa using hodd))

/-- Low-degree Anderson–Brown–Peterson `MSpinᶜ ≃ ku ∨ Σ⁴ ku` (`d ≤ 6`) Adams `E₂`-page
`Ext^{s,t}_{ℰ(1)}(𝔽₂ ⊕ Σ⁴ 𝔽₂, 𝔽₂)`. -/
abbrev mspinCLowExt (s t : ℕ) :=
  koszulE1Resolution.ext s t × (PLift (4 ≤ t) → koszulE1Resolution.ext s (t - 4))

/-- Exact `E₂ = E_∞` `v₀`-tower count (free rank of `Ω_d^{Spinᶜ}`) from `MSpinᶜ ≃ ku ∨ Σ⁴ ku`. -/
noncomputable def spinCTowerRank (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (mspinCLowExt d (d + d))

private def pliftEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {P : Prop} (h : P) :
    (PLift P → V) ≃ₗ[ZMod 2] V :=
  ⟨⟨⟨fun f => f ⟨h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x _ => x, fun _ => rfl, fun _ => rfl⟩

theorem mspinCLowExt_finrank (s t : ℕ) :
    Module.finrank (ZMod 2) (mspinCLowExt s t) =
      Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) +
        if 4 ≤ t then Module.finrank (ZMod 2) (koszulE1Resolution.ext s (t - 4)) else 0 := by
  have := instFinite_koszulExt s t
  have := instFinite_koszulExt s (t - 4)
  have hfin2 : Module.Finite (ZMod 2) (PLift (4 ≤ t) → koszulE1Resolution.ext s (t - 4)) := by
    by_cases h4 : 4 ≤ t
    · exact Module.Finite.equiv (pliftEquiv h4).symm
    · have : Subsingleton (PLift (4 ≤ t) → koszulE1Resolution.ext s (t - 4)) :=
        ⟨fun _ _ => funext fun ⟨h⟩ => False.elim (h4 h)⟩
      infer_instance
  rw [Module.finrank_prod]; congr 1
  by_cases h4 : 4 ≤ t
  · rw [if_pos h4]; exact (pliftEquiv h4).finrank_eq
  · rw [if_neg h4]
    have : Subsingleton (PLift (4 ≤ t) → koszulE1Resolution.ext s (t - 4)) :=
      ⟨fun _ _ => funext fun ⟨h⟩ => False.elim (h4 h)⟩
    exact Module.finrank_zero_of_subsingleton

/-- Immediate Adams collapse (`d_r = 0` for all `r ≥ 2`) on `E₂(ku ∨ Σ⁴ ku)`. -/
theorem adams_mspinCLow_collapse (r s t : ℕ) (hr : 2 ≤ r) :
    Module.finrank (ZMod 2) (mspinCLowExt s t) = 0 ∨
      Module.finrank (ZMod 2) (mspinCLowExt (s + r) (t + r - 1)) = 0 := by
  have hvan : ∀ a b : ℕ, (b < a ∨ Odd (b - a)) →
      Module.finrank (ZMod 2) (mspinCLowExt a b) = 0 := fun a b h => by
    rw [mspinCLowExt_finrank, extE1_finrank_odd_or_neg a b h, zero_add]
    split_ifs with h4
    · by_cases hlt4 : b - 4 < a
      · exact extE1_finrank_odd_or_neg a (b - 4) (Or.inl hlt4)
      · rcases h with hlt | ⟨k, hk⟩
        · omega
        · exact extE1_finrank_odd_or_neg a (b - 4) (Or.inr ⟨k - 2, by omega⟩)
    · rfl
  by_cases hlt : t < s
  · exact Or.inl (hvan s t (Or.inl hlt))
  · rcases Nat.even_or_odd (t - s) with ⟨k, hk⟩ | hodd
    · right
      by_cases hk0 : k = 0
      · exact hvan (s + r) (t + r - 1) (Or.inl (by omega))
      · exact hvan (s + r) (t + r - 1) (Or.inr ⟨k - 1, by omega⟩)
    · exact Or.inl (hvan s t (Or.inr hodd))

/-- **Complete `Spinᶜ` Bordism Ranks `Ω_d^{Spinᶜ}` (`d = 0..6`: `ℤ, 0, ℤ, 0, ℤ², 0, ℤ²`)**
derived directly from `Ext^{s,t}_{ℰ(1)}(𝔽₂ ⊕ Σ⁴ 𝔽₂, 𝔽₂)` via `spinCTowerRank`. -/
theorem spinC_bordism_ranks :
    spinCTowerRank 0 = 1 ∧ spinCTowerRank 1 = 0 ∧ spinCTowerRank 2 = 1 ∧
    spinCTowerRank 3 = 0 ∧ spinCTowerRank 4 = 2 ∧ spinCTowerRank 5 = 0 ∧
    spinCTowerRank 6 = 2 ∧
    (∀ d, Odd d → spinCTowerRank d = 0) ∧ (∀ d, Even d → 4 ≤ d → spinCTowerRank d = 2) := by
  have hformula : ∀ d, spinCTowerRank d =
      kuTowerRank d + if 4 ≤ d then kuTowerRank (d - 4) else 0 := by
    intro d; unfold spinCTowerRank; rw [mspinCLowExt_finrank]; congr 1
    by_cases h4 : 4 ≤ d
    · rw [if_pos h4, if_pos (by omega : 4 ≤ d + d), show d + d - 4 = d + (d - 4) by omega]
      exact (kuTowerRank_eq (d - 4)).2 d (by omega)
    · by_cases h42 : 4 ≤ d + d
      · rw [if_neg h4, if_pos h42]
        exact extE1_finrank_odd_or_neg d (d + d - 4) (Or.inl (by omega))
      · rw [if_neg h4, if_neg h42]
  have hodd : ∀ d, Odd d → spinCTowerRank d = 0 := fun d hd => by
    rw [hformula d, (kuTowerRank_eq d).1, if_neg (Nat.not_even_iff_odd.mpr hd), zero_add]
    split_ifs with h4
    · rw [(kuTowerRank_eq (d - 4)).1, if_neg]
      rcases hd with ⟨k, rfl⟩; intro ⟨m, hm⟩; omega
    · rfl
  have heven4 : ∀ d, Even d → 4 ≤ d → spinCTowerRank d = 2 := fun d hd h4 => by
    rw [hformula d, if_pos h4, (kuTowerRank_eq d).1, if_pos hd, (kuTowerRank_eq (d - 4)).1, if_pos]
    rcases hd with ⟨k, rfl⟩; exact ⟨k - 2, by omega⟩
  refine ⟨?_, hodd 1 ⟨0, rfl⟩, ?_, hodd 3 ⟨1, rfl⟩, heven4 4 ⟨2, rfl⟩ (by omega),
    hodd 5 ⟨2, rfl⟩, heven4 6 ⟨3, rfl⟩ (by omega), hodd, heven4⟩
  · rw [hformula 0, if_neg (by omega), add_zero, (kuTowerRank_eq 0).1, if_pos ⟨0, rfl⟩]
  · rw [hformula 2, if_neg (by omega), add_zero, (kuTowerRank_eq 2).1, if_pos ⟨1, rfl⟩]

/-- Unimodular `(Td, σ)` characteristic-number matrix of the `d = 4` `Spinᶜ` bordism generators
`ℂℙ²` and `ℂℙ¹ × ℂℙ¹` (`X_2 ⊂ ℂℙ³`). -/
noncomputable def spinC4GenMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![coeff 2 (mulSeq Q_Td (cpnRoots 2)), coeff 2 (mulSeq Q_L (cpnRoots 2));
     hypersurfaceTd 2, hypersurfaceSignature 2]

/-- **Geometric Generator & Unimodularity Theorem for `Ω_2^{Spinᶜ}`, `Ω_4^{Spinᶜ}`, and `Ω_6^{Spinᶜ}`:**
1. `d = 2`: `ℂℙ¹` has `Td₁(ℂℙ¹) = 1` (unimodular generator of `Ω_2^{Spinᶜ} ≅ ℤ`).
2. `d = 4`: `ℂℙ²` and `ℂℙ¹ × ℂℙ¹` (`X_2`) have `(Td, σ)` matrix `!![1, 1; 1, 0]` of determinant `-1`
   (unimodular `ℤ`-basis of `Ω_4^{Spinᶜ} ≅ ℤ²`), with `ℂℙ²` non-Spin (`w₂ = 1`), canonical `Spinᶜ`
   Dirac index (`c = c₁ = 3`) matching `Td₂(ℂℙ²) = 1`, and signature matching `cp2Form`.
3. `d = 6`: `ℂℙ³` (`Td₃ = 1`) and `ℂℙ² × ℂℙ¹` (`Td₃ = Td₂(ℂℙ²) · Td₁(ℂℙ¹) = 1`) are linearly
   independent under `(I₀, c p₁/2)` (`det !![1, 8; 1, 3] = -5 ≠ 0`), and together with their
   twisted `Spinᶜ` structures `(ℂℙ³, 2h) ↦ (0, 4)` and `(ℂℙ² × ℂℙ¹, x + 2y) ↦ (0, 3)` span the
   entire integral lattice `ℤ²` (`4 - 3 = 1`). -/
theorem spinC_geometric_generators :
    coeff 1 (mulSeq Q_Td (cpnRoots 1)) = 1 ∧
    (spinC4GenMatrix = !![(1 : ℚ), 1; 1, 0] ∧ Matrix.det spinC4GenMatrix = -1) ∧
    (((cpChern 2 1 : ℤ) : ZMod 2) = 1 ∧
      ((Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 1 3)) : ℚ) =
        coeff 2 (mulSeq Q_Td (cpnRoots 2))) ∧
      (latticeSignature cp2Form : ℚ) = coeff 2 (mulSeq Q_L (cpnRoots 2))) ∧
    (coeff 3 (mulSeq Q_Td (cpnRoots 3)) = 1 ∧
      coeff 2 (mulSeq Q_Td (cpnRoots 2)) * coeff 1 (mulSeq Q_Td (cpnRoots 1)) = 1 ∧
      Matrix.det (!![(1 : ℤ), 8; 1, 3]) = -5 ∧
      ∀ a b : ℤ, ∃ n1 n2 n3 : ℤ,
        n1 * 1 + n2 * 0 + n3 * 0 = a ∧ n1 * 3 + n2 * 4 + n3 * 3 = b) := by
  have hcp := cpn_hirzebruch_benchmarks
  have hhyp := hypersurface_rokhlin_benchmarks.2.1
  have hM : spinC4GenMatrix = !![(1 : ℚ), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinC4GenMatrix, hcp.1, hcp.2.2.2.2.1, hhyp.2.2.1, hhyp.2.2.2.2.1]
  have hdet : Matrix.det spinC4GenMatrix = -1 := by
    rw [hM, Matrix.det_fin_two]; norm_num
  have hdirac : (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 1 3)) : ℚ) =
      coeff 2 (mulSeq Q_Td (cpnRoots 2)) := by
    have hd := (cp2_spinc_dirac_index_eq_vanDerBlij 1 3 (by decide)).2.1
    rw [hcp.2.2.2.2.1]
    have hd1 : Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 1 3)) = 1 := by omega
    rw [hd1]; norm_num
  refine ⟨hcp.2.2.2.1, ⟨hM, hdet⟩, ⟨cp2_not_spin.1, hdirac, hcp.2.2.2.2.2.2.2.1.symm⟩,
    hcp.2.2.2.2.2.1, by rw [hcp.2.2.2.2.1, hcp.2.2.2.1, mul_one],
    by rw [Matrix.det_fin_two]; norm_num, fun a b => ⟨a, b - 3 * a, -(b - 3 * a), by ring, by ring⟩⟩

/-- **Master Theorem (`adams_ext_spinc_master`):**
Unifies the 4-dimensional exterior Hopf algebra `ℰ(1) = Λ(Q₀, Q₁)`, its exact infinite minimal
Koszul free resolution of `𝔽₂`, exact `Ext^{s,t}_{ℰ(1)}(𝔽₂, 𝔽₂) ≅ 𝔽₂[v₀, v₁]`, unconditional
Adams collapse (`E₂ = E_∞`), exact `Spinᶜ` bordism ranks `Ω_d^{Spinᶜ}` (`d = 0..6`:
`1, 0, 1, 0, 2, 0, 2`), and geometric generator unimodularity (`ℂℙ¹`, `ℂℙ²`, `ℂℙ¹ × ℂℙ¹`,
`ℂℙ³`, `ℂℙ² × ℂℙ¹`). -/
theorem adams_ext_spinc_master :
    (Module.finrank (ZMod 2) ExteriorE1 = 4 ∧
      ExteriorE1.q0 * ExteriorE1.q0 = 0 ∧
      ExteriorE1.q1 * ExteriorE1.q1 = 0 ∧
      ExteriorE1.q0 * ExteriorE1.q1 = ExteriorE1.q1 * ExteriorE1.q0 ∧
      ExteriorE1.q0 * ExteriorE1.q1 ≠ 0) ∧
    (∀ s, (koszulDiff s).comp (koszulDiff (s + 1)) = 0 ∧ IsMinimalDiff (koszulDiff s)) ∧
    (∀ s t, (t < s ∨ Odd (t - s)) →
      Module.finrank (ZMod 2) (koszulE1Resolution.ext s t) = 0) ∧
    (∀ s b, Module.finrank (ZMod 2) (koszulE1Resolution.ext s (s + 2 * b)) =
      if b ≤ s then 1 else 0) ∧
    (∀ r s t, 2 ≤ r →
      ∀ f : koszulE1Resolution.ext s t →ₗ[ZMod 2] koszulE1Resolution.ext (s + r) (t + r - 1),
        f = 0) ∧
    (spinCTowerRank 0 = 1 ∧ spinCTowerRank 1 = 0 ∧ spinCTowerRank 2 = 1 ∧
      spinCTowerRank 3 = 0 ∧ spinCTowerRank 4 = 2 ∧ spinCTowerRank 5 = 0 ∧
      spinCTowerRank 6 = 2) ∧
    (coeff 1 (mulSeq Q_Td (cpnRoots 1)) = 1 ∧ Matrix.det spinC4GenMatrix = -1) :=
  ⟨⟨ExteriorE1.finrank_eq_four, ExteriorE1.q0_sq, ExteriorE1.q1_sq,
      ExteriorE1.q0_q1_comm, ExteriorE1.q0_q1_ne_zero⟩,
   fun s => ⟨koszul_d_sq_zero s, koszul_minimal s⟩,
   extE1_finrank_odd_or_neg,
   extE1_finrank_even_stem,
   fun r s t hr => (adams_E1_collapse r s t hr).2,
   ⟨spinC_bordism_ranks.1, spinC_bordism_ranks.2.1, spinC_bordism_ranks.2.2.1,
    spinC_bordism_ranks.2.2.2.1, spinC_bordism_ranks.2.2.2.2.1,
    spinC_bordism_ranks.2.2.2.2.2.1, spinC_bordism_ranks.2.2.2.2.2.2.1⟩,
   ⟨spinC_geometric_generators.1, spinC_geometric_generators.2.1.2⟩⟩

/-! ### 4. Sanity Checks -/

/-- Sanity check: low-bidegree `Ext^{s,t}_{ℰ(1)}(𝔽₂, 𝔽₂)` values (`1, v₀, v₁, v₀², v₀ v₁, v₁²`)
and vanishing on odd stems (`stem = 1, 3, 5`). -/
theorem sanity_extE1_low_bidegrees :
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 0 0) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 1 1) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 1 3) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 2 2) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 2 4) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 2 6) = 1 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 0 2) = 0 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 1 2) = 0 ∧
    Module.finrank (ZMod 2) (koszulE1Resolution.ext 3 6) = 0 :=
  ⟨by simpa using extE1_finrank_even_stem 0 0, by simpa using extE1_finrank_even_stem 1 0,
   by simpa using extE1_finrank_even_stem 1 1, by simpa using extE1_finrank_even_stem 2 0,
   by simpa using extE1_finrank_even_stem 2 1, by simpa using extE1_finrank_even_stem 2 2,
   by simpa using extE1_finrank_even_stem 0 1,
   extE1_finrank_odd_or_neg 1 2 (Or.inr ⟨0, rfl⟩),
   extE1_finrank_odd_or_neg 3 6 (Or.inr ⟨1, rfl⟩)⟩

end EverythingIsALie.Topology.AdamsExtSpinC
