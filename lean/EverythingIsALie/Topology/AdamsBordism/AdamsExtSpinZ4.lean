/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AdamsExtSpinZ4Base
import EverythingIsALie.Topology.DiracEta.LensSpaceDiracEtaZ16
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# `Ext_{𝒜(1)}(M_{Spin-ℤ₄}, 𝔽₂)`, Algebraic `E₂ = E_∞` Collapse, and `Ω₅^{Spin-ℤ₄} ≃+ ℤ₁₆`

Builds on `AdamsExtSpinZ4Base` (`spinZ4Mod`, `spinZ4Res : MinimalA1Resolution spinZ4Mod 6 12`) and
`LensSpaceDiracEtaZ16` (`η_DF(ℝℙ⁵) = -1/16`):

1. **Exact `Ext^{s, s+d}_{𝒜(1)}(M_{Spin-ℤ₄}, 𝔽₂)` Chart (`d = 0..6`, `s < 6`):**
   `ℤ, ℤ₄, 0, 0, ℤ, ℤ₁₆, 0` (including the stem-4 tower starting at `s = 2` matching the Enriques
   surface `σ(E) = -8` and stem-5 total dot count `4` giving `|Ω₅^{Spin-ℤ₄}| ≤ 2⁴ = 16`).
2. **Algebraic `E₂ = E_∞` Collapse:**
   every differential `d_r` (`r ≥ 2`, `d ∈ 1..6`, `s + r < 6`) vanishes either by bidegree sparsity
   (`d ∈ {2, 3, 4, 6}`) or by `h₀`-linearity into the stem-0 and stem-4 `h₀`-towers (`d ∈ {1, 5}`).
3. **Wang–Wen–Witten `Ω₅^{Spin-ℤ₄} ≃+ ℤ₁₆` Completeness Pinch:**
   combines the first-principles Adams upper bound `|G| ≤ 16` from `spinZ4Res.ext_finrank` with the
   first-principles `ℝℙ⁵` Dirac `η`-invariant lower bound `16 ∣ addOrderOf [ℝℙ⁵]` from
   `LensSpaceDiracEtaZ16` to prove `Nat.card G = 16`, `Nonempty (G ≃+ ZMod 16)`, zero extra
   generators beyond `[ℝℙ⁵]`, and exact agreement with `wwwZ16Index`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpinZ4
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra
open EverythingIsALie.Lie

/-! ### Part 1: Exact `Ext^{s, s+d}_{𝒜(1)}(M_{Spin-ℤ₄}, 𝔽₂)` Chart (`d = 0..6`, `s < 6`) -/

/-- **Exact `Ext^{s, s+d}_{𝒜(1)}(M_{Spin-ℤ₄}, 𝔽₂)` Chart (`d = 0..6`, `s < 6`):**
`d = 0`: `ℤ`-tower (`1` for all `s < 6`);
`d = 1`: `ℤ₄` (`1` for `s ∈ {0, 1}`, `0` for `s ≥ 2`);
`d = 2, 3, 6`: `0` identically;
`d = 4`: `ℤ`-tower starting at `s = 2` (`0` for `s < 2`, `1` for `s ∈ 2..5`, matching `σ(E) = -8`);
`d = 5`: `ℤ₁₆` (`1` for `s ∈ {0, 1, 2, 3}`, `0` for `s ∈ {4, 5}`). -/
theorem spinZ4_ext_chart :
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 0)) = 1) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 1)) = if s < 2 then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 2)) = 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 3)) = 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 4)) = if 2 ≤ s then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5)) = if s < 4 then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 6)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro s hs; rw [spinZ4Res.ext_finrank s hs]; interval_cases s <;> decide

/-- Exact total `E₂` dot counts on torsion/vanishing stems `d = 1, 2, 3, 5, 6` (`s < 6`). -/
theorem spinZ4_ext_stem_sums :
    (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 1))) = 2 ∧
    (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 2))) = 0 ∧
    (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 3))) = 0 ∧
    (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) = 4 ∧
    (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 6))) = 0 := by
  have h := spinZ4_ext_chart
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun s hs => h.2.1 s (Finset.mem_range.mp hs)]; decide
  · rw [Finset.sum_congr rfl fun s hs => h.2.2.1 s (Finset.mem_range.mp hs)]; decide
  · rw [Finset.sum_congr rfl fun s hs => h.2.2.2.1 s (Finset.mem_range.mp hs)]; decide
  · rw [Finset.sum_congr rfl fun s hs => h.2.2.2.2.2.1 s (Finset.mem_range.mp hs)]; decide
  · rw [Finset.sum_congr rfl fun s hs => h.2.2.2.2.2.2 s (Finset.mem_range.mp hs)]; decide

/-- Exact `Sq¹`-entry (`h₀`-extension) profile read directly from `spinZ4Entry`:
stem-0 tower (`s = 0..5`), stem-1 height-2 extension (`s = 0`, zero at `s = 1`),
stem-4 tower (`s = 2..5`), and stem-5 height-4 extension (`s = 0..2`, zero at `s = 3`). -/
theorem spinZ4_h0_sq1_extensions :
    (∀ s : Fin 6, spinZ4Entry s.1 ⟨0, by fin_cases s <;> decide⟩ ⟨0, by fin_cases s <;> decide⟩ 1 = 1) ∧
    (spinZ4Entry 0 ⟨1, by decide⟩ ⟨1, by decide⟩ 1 = 1 ∧
      ∀ i : Fin (spinZ4Gens 2).length, spinZ4Entry 1 i ⟨1, by decide⟩ 1 = 0) ∧
    (spinZ4Entry 2 ⟨1, by decide⟩ ⟨1, by decide⟩ 1 = 1 ∧
      spinZ4Entry 3 ⟨1, by decide⟩ ⟨1, by decide⟩ 1 = 1 ∧
      spinZ4Entry 4 ⟨1, by decide⟩ ⟨1, by decide⟩ 1 = 1 ∧
      spinZ4Entry 5 ⟨1, by decide⟩ ⟨1, by decide⟩ 1 = 1) ∧
    (spinZ4Entry 0 ⟨2, by decide⟩ ⟨2, by decide⟩ 1 = 1 ∧
      spinZ4Entry 1 ⟨2, by decide⟩ ⟨2, by decide⟩ 1 = 1 ∧
      spinZ4Entry 2 ⟨2, by decide⟩ ⟨2, by decide⟩ 1 = 1 ∧
      ∀ i : Fin (spinZ4Gens 4).length, spinZ4Entry 3 i ⟨2, by decide⟩ 1 = 0) := by
  refine ⟨fun s => by fin_cases s <;> decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ### Part 2: Algebraic `E₂ = E_∞` Collapse (`d = 1..6`) -/

private instance instFinite_spinZ4Ext (s t : ℕ) :
    Module.Finite (ZMod 2) (spinZ4Res.ext s t) := by
  have hhom : Module.Finite (ZMod 2)
      (A1Hom (freeA1Sum (spinZ4Res.gens s)) (suspend t trivialA1Module)) := by
    have hpi : ∀ i : Fin (spinZ4Res.gens s).length,
        Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier ((spinZ4Res.gens s).get i)) := by
      intro i
      by_cases heq : (spinZ4Res.gens s).get i = t
      · let e : ((suspend t trivialA1Module).carrier ((spinZ4Res.gens s).get i)) ≃ₗ[ZMod 2] ZMod 2 :=
          ⟨⟨⟨fun f => f ⟨by omega⟩ ⟨by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
           fun c _ _ => c, fun _ => rfl, fun _ => rfl⟩
        exact Module.Finite.equiv e.symm
      · have : Subsingleton ((suspend t trivialA1Module).carrier ((spinZ4Res.gens s).get i)) :=
          ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => False.elim (heq (by omega))⟩
        infer_instance
    exact Module.Finite.equiv (freeA1SumHomEquiv (spinZ4Res.gens s) (suspend t trivialA1Module)).symm
  dsimp only [MinimalA1Resolution.ext]
  infer_instance

/-- **Bidegree Sparsity Collapse on `spinZ4Res.ext`:**
for `d ∈ {2, 3, 4, 6}`, `r ≥ 2`, and `s + r < 6`, either the source or the target of
`d_r : Ext^{s, s+d} → Ext^{s+r, s+r+d-1}` vanishes, so every linear map is `0`. -/
theorem adams_spinZ4_sparsity_collapse (d r s : ℕ)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) (hr : 2 ≤ r) (hsr : s + r < 6)
    (f : spinZ4Res.ext s (s + d) →ₗ[ZMod 2] spinZ4Res.ext (s + r) (s + r + d - 1)) :
    f = 0 := by
  have hchart := spinZ4_ext_chart
  have hs : s < 6 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · have : Subsingleton (spinZ4Res.ext s (s + 2)) :=
      (Module.finrank_zero_iff (R := ZMod 2)).mp (hchart.2.2.1 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have : Subsingleton (spinZ4Res.ext s (s + 3)) :=
      (Module.finrank_zero_iff (R := ZMod 2)).mp (hchart.2.2.2.1 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have : Subsingleton (spinZ4Res.ext (s + r) (s + r + 4 - 1)) :=
      (Module.finrank_zero_iff (R := ZMod 2)).mp (by
        simpa [show s + r + 4 - 1 = s + r + 3 by omega] using hchart.2.2.2.1 (s + r) hsr)
    exact LinearMap.ext fun x => Subsingleton.elim _ _
  · have : Subsingleton (spinZ4Res.ext s (s + 6)) :=
      (Module.finrank_zero_iff (R := ZMod 2)).mp (hchart.2.2.2.2.2.2 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- Iterated `h₀`-multiplication along fixed stem `d`: `h₀^k : E^{s, s+d} → E^{s+k, s+k+d}`. -/
def iterH0 {E : ℕ → ℕ → Type*} [∀ s t, AddCommGroup (E s t)] [∀ s t, Module (ZMod 2) (E s t)]
    (h0 : ∀ d s, E s (s + d) →ₗ[ZMod 2] E (s + 1) (s + 1 + d)) :
    ∀ k d s, E s (s + d) →ₗ[ZMod 2] E (s + k) (s + k + d)
  | 0, _, _ => LinearMap.id
  | k + 1, d, s => (h0 d (s + k)).comp (iterH0 h0 k d s)

private lemma iterH0_injective {E : ℕ → ℕ → Type*} [∀ s t, AddCommGroup (E s t)]
    [∀ s t, Module (ZMod 2) (E s t)]
    (h0 : ∀ d s, E s (s + d) →ₗ[ZMod 2] E (s + 1) (s + 1 + d))
    (d s k : ℕ) (hinj : ∀ m < k, Function.Injective (h0 d (s + m))) :
    Function.Injective (iterH0 h0 k d s) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact (hinj k (by omega)).comp (ih fun m hm => hinj m (by omega))

private lemma iterH0_comm_diff {E : ℕ → ℕ → Type*} [∀ s t, AddCommGroup (E s t)]
    [∀ s t, Module (ZMod 2) (E s t)]
    (h0 : ∀ d s, E s (s + d) →ₗ[ZMod 2] E (s + 1) (s + 1 + d))
    (r d : ℕ)
    (dr : ∀ s, E s (s + d) →ₗ[ZMod 2] E (s + r) (s + r + (d - 1)))
    (hcomm : ∀ s x, h0 (d - 1) (s + r) (dr s x) =
      cast (by rw [show s + 1 + r = s + r + 1 by omega]) (dr (s + 1) (h0 d s x))) :
    ∀ k s (x : E s (s + d)),
      iterH0 h0 k (d - 1) (s + r) (dr s x) =
      cast (by rw [show s + k + r = s + r + k by omega]) (dr (s + k) (iterH0 h0 k d s x)) := by
  intro k
  induction k with
  | zero => intro s x; rfl
  | succ k ih =>
    intro s x
    change h0 (d - 1) (s + r + k) (iterH0 h0 k (d - 1) (s + r) (dr s x)) = _
    rw [ih s x]
    have hpush : ∀ (a b : ℕ) (h : a = b) (y : E a (a + (d - 1))),
        h0 (d - 1) b (cast (by rw [h]) y) = cast (by rw [h]) (h0 (d - 1) a y) := by
      rintro _ _ rfl y; rfl
    rw [hpush (s + k + r) (s + r + k) (by omega), hcomm (s + k)]
    exact cast_cast _ _ _

/-- **Full Algebraic `E₂ = E_∞` Collapse (`d = 1..6`, `r ≥ 2`, `s + r < 6`):**
on any bigraded `𝔽₂[h₀]`-module `E` matching `spinZ4Res.ext` in the resolved range (`s < 6, t ≤ 12`)
with `h₀` injective on the stem-0 tower (`s ≥ 0`) and stem-4 tower (`s ≥ 2`), every `h₀`-linear
differential `d_r : E^{s, s+d} → E^{s+r, s+r+d-1}` (`d ∈ 1..6`, `r ≥ 2`, `s + r < 6`) vanishes. -/
theorem adams_spinZ4_collapse
    (E : ℕ → ℕ → Type*) [∀ s t, AddCommGroup (E s t)] [∀ s t, Module (ZMod 2) (E s t)]
    [∀ s t, Module.Finite (ZMod 2) (E s t)]
    (hdim : ∀ s < 6, ∀ t ≤ 12,
      Module.finrank (ZMod 2) (E s t) = Module.finrank (ZMod 2) (spinZ4Res.ext s t))
    (h0 : ∀ d s, E s (s + d) →ₗ[ZMod 2] E (s + 1) (s + 1 + d))
    (hh0_stem0 : ∀ s, Function.Injective (h0 0 s))
    (hh0_stem4 : ∀ s, 2 ≤ s → Function.Injective (h0 4 s))
    (r : ℕ) (hr : 2 ≤ r)
    (dr : ∀ d s, E s (s + d) →ₗ[ZMod 2] E (s + r) (s + r + (d - 1)))
    (hcomm : ∀ d, 1 ≤ d → ∀ s x,
      h0 (d - 1) (s + r) (dr d s x) =
        cast (by rw [show s + 1 + r = s + r + 1 by omega]) (dr d (s + 1) (h0 d s x))) :
    ∀ d ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∀ s, s + r < 6 → dr d s = 0 := by
  have hchart := spinZ4_ext_chart
  have hsub0 : ∀ s < 6, ∀ t ≤ 12, Module.finrank (ZMod 2) (spinZ4Res.ext s t) = 0 →
      Subsingleton (E s t) := fun s hs t ht hz =>
    (Module.finrank_zero_iff (R := ZMod 2)).mp ((hdim s hs t ht).trans hz)
  have hcast0 : ∀ (d a b : ℕ) (h : a = b),
      cast (by rw [h]) (0 : E a (a + d)) = (0 : E b (b + d)) := by
    rintro _ _ _ rfl; rfl
  intro d hd s hsr
  have hs : s < 6 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hs2 : 2 ≤ s
    · have := hsub0 s hs (s + 1) (by omega) (by rw [hchart.2.1 s hs, if_neg (by omega)])
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.zero_apply]
      apply iterH0_injective h0 0 (s + r) (2 - s) (fun m _ => hh0_stem0 (s + r + m))
      rw [map_zero, iterH0_comm_diff h0 r 1 (dr 1) (hcomm 1 (by omega)) (2 - s) s x]
      have : Subsingleton (E (s + (2 - s)) (s + (2 - s) + 1)) :=
        hsub0 (s + (2 - s)) (by omega) (s + (2 - s) + 1) (by omega)
          (by rw [hchart.2.1 (s + (2 - s)) (by omega), if_neg (by omega)])
      rw [Subsingleton.elim (iterH0 h0 (2 - s) 1 s x) 0, map_zero]
      exact hcast0 0 (s + (2 - s) + r) (s + r + (2 - s)) (by omega)
  · have := hsub0 s hs (s + 2) (by omega) (hchart.2.2.1 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := hsub0 s hs (s + 3) (by omega) (hchart.2.2.2.1 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := hsub0 (s + r) hsr (s + r + 3) (by omega) (hchart.2.2.2.1 (s + r) hsr)
    exact LinearMap.ext fun x => Subsingleton.elim _ _
  · by_cases hs4 : 4 ≤ s
    · have := hsub0 s hs (s + 5) (by omega) (by rw [hchart.2.2.2.2.2.1 s hs, if_neg (by omega)])
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.zero_apply]
      apply iterH0_injective h0 4 (s + r) (4 - s) (fun m _ => hh0_stem4 (s + r + m) (by omega))
      rw [map_zero, iterH0_comm_diff h0 r 5 (dr 5) (hcomm 5 (by omega)) (4 - s) s x]
      have : Subsingleton (E (s + (4 - s)) (s + (4 - s) + 5)) :=
        hsub0 (s + (4 - s)) (by omega) (s + (4 - s) + 5) (by omega)
          (by rw [hchart.2.2.2.2.2.1 (s + (4 - s)) (by omega), if_neg (by omega)])
      rw [Subsingleton.elim (iterH0 h0 (4 - s) 5 s x) 0, map_zero]
      exact hcast0 4 (s + (4 - s) + r) (s + r + (4 - s)) (by omega)
  · have := hsub0 s hs (s + 6) (by omega) (hchart.2.2.2.2.2.2 s hs)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-! ### Part 3: Adams Filtration Upper Bound & Wang–Wen–Witten `Ω₅^{Spin-ℤ₄} ≃+ ZMod 16` Pinch -/

/-- General Adams filtration cardinality bound: if a finite abelian group `G` has a descending
filtration `⊤ = F 0 ≥ F 1 ≥ … ≥ F n = ⊥` with `|F_s / F_{s+1}| ≤ 2 ^ e s`, then
`Nat.card G ≤ 2 ^ (∑ s ∈ range n, e s)`. -/
theorem natCard_le_two_pow_of_filtration {G : Type*} [AddCommGroup G] [Finite G]
    (n : ℕ) (F : ℕ → AddSubgroup G) (e : ℕ → ℕ)
    (h0 : F 0 = ⊤) (hn : F n = ⊥)
    (hanti : ∀ s < n, F (s + 1) ≤ F s)
    (hstep : ∀ s < n, Nat.card (F s ⧸ (F (s + 1)).addSubgroupOf (F s)) ≤ 2 ^ e s) :
    Nat.card G ≤ 2 ^ (∑ s ∈ Finset.range n, e s) := by
  have haux : ∀ k ≤ n, Nat.card (F 0) ≤ 2 ^ (∑ s ∈ Finset.range k, e s) * Nat.card (F k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hmul : Nat.card (F k) =
          Nat.card (F k ⧸ (F (k + 1)).addSubgroupOf (F k)) *
          Nat.card ((F (k + 1)).addSubgroupOf (F k)) := by
        simpa [mul_comm] using
          AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ((F (k + 1)).addSubgroupOf (F k))
      have heq : Nat.card ((F (k + 1)).addSubgroupOf (F k)) = Nat.card (F (k + 1)) :=
        Nat.card_congr ((AddSubgroup.addSubgroupOfEquivOfLe (hanti k (by omega))).toEquiv)
      rw [Finset.sum_range_succ, pow_add, mul_assoc]
      calc Nat.card (F 0)
          ≤ 2 ^ (∑ s ∈ Finset.range k, e s) * Nat.card (F k) := ih (by omega)
        _ = 2 ^ (∑ s ∈ Finset.range k, e s) *
              (Nat.card (F k ⧸ (F (k + 1)).addSubgroupOf (F k)) * Nat.card (F (k + 1))) := by
            rw [hmul, heq]
        _ ≤ 2 ^ (∑ s ∈ Finset.range k, e s) * (2 ^ e k * Nat.card (F (k + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hstep k (by omega)))
  have htop : Nat.card (F 0) = Nat.card G := by
    rw [h0]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hbot : Nat.card (F n) = 1 := by
    rw [hn]; exact Nat.card_unique
  have hfin := haux n le_rfl
  rw [htop, hbot, mul_one] at hfin
  exact hfin

/-- Stem-5 Adams upper bound directly from `spinZ4Res.ext`: `2 ^ (∑_{s < 6} dim Ext^{s, s+5}) = 16`. -/
theorem spinZ4_stem5_upper_bound_eq_sixteen :
    2 ^ (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) = 16 := by
  rw [spinZ4_ext_stem_sums.2.2.2.1]; rfl

/-- First-principles `ℝℙ⁵` Dai–Freed phase in `AddCircle (1 : ℝ)` has exact order `16`:
`m • (η_DF(ℝℙ⁵) mod ℤ) = 0 ↔ 16 ∣ m`, directly from `LensSpaceDiracEtaZ16.wwwDaiFreedPhase_int_iff`. -/
theorem rp5_addCircle_phase_zero_iff (m : ℕ) :
    (m • ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ))) = 0 ↔ 16 ∣ m := by
  rw [← wwwDaiFreedPhase_int_iff m]
  have hsmul : (m • ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ))) =
      (((wwwDaiFreedPhase m : ℚ) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1; unfold wwwDaiFreedPhase; push_cast; rfl
  rw [hsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hr : ((wwwDaiFreedPhase m : ℚ) : ℝ) = ((k : ℚ) : ℝ) := by
      simpa [zsmul_eq_mul] using hk.symm
    exact Rat.cast_injective hr
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [zsmul_eq_mul] using (congrArg (fun q : ℚ => (q : ℝ)) hk).symm⟩

private def zmod16Map {G : Type*} [AddCommGroup G] (g : G) (hg : (16 : ℕ) • g = 0) :
    ZMod 16 →+ G :=
  ZMod.lift 16 ⟨{ toFun := fun n : ℤ => n • g
                  map_zero' := zero_zsmul g
                  map_add' := fun a b => add_zsmul g a b },
    by change ((16 : ℕ) : ℤ) • g = 0; rw [natCast_zsmul]; exact hg⟩

private lemma zmod16Map_apply {G : Type*} [AddCommGroup G] (g : G) (hg : (16 : ℕ) • g = 0)
    (k : ZMod 16) : zmod16Map g hg k = k.val • g := by
  have hk : ((k.val : ℤ) : ZMod 16) = k := by simp
  conv_lhs => rw [← hk]
  unfold zmod16Map; rw [ZMod.lift_coe]
  change (k.val : ℤ) • g = k.val • g
  exact natCast_zsmul g k.val

/-- **Wang–Wen–Witten `Ω₅^{Spin-ℤ₄} ≃+ ZMod 16` Completeness Pinch:**
combining the Adams `Ext_{𝒜(1)}` upper bound `|G| ≤ 2^(∑_{s < 6} dim Ext^{s, s+5}) = 16` with the
first-principles `ℝℙ⁵` Dirac `η`-invariant homomorphism `φ : G →+ AddCircle 1` (`φ gRP5 = η_DF(ℝℙ⁵)`)
forces `Nat.card G = 16`, `addOrderOf gRP5 = 16`, `Nonempty (G ≃+ ZMod 16)`, zero additional
generators beyond `gRP5`, and exact equivalence with `wwwZ16Index nGen nNuR 0 = 0`. -/
theorem www_spinZ4_completeness_pinch {G : Type*} [AddCommGroup G] [Finite G]
    (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ))
    (hφ : φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)))
    (hupper : Nat.card G ≤
      2 ^ (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5)))) :
    Nat.card G = 16 ∧
    addOrderOf gRP5 = 16 ∧
    Nonempty (G ≃+ ZMod 16) ∧
    (∀ g : G, ∃ k : Fin 16, g = k.val • gRP5) ∧
    (∀ nGen nNuR : ℕ, φ ((15 * nGen + nNuR) • gRP5) = 0 ↔ wwwZ16Index nGen nNuR 0 = 0) := by
  rw [spinZ4_stem5_upper_bound_eq_sixteen] at hupper
  have h16_dvd_ord : 16 ∣ addOrderOf gRP5 := by
    rw [← rp5_addCircle_phase_zero_iff, ← hφ, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hord_dvd_card : addOrderOf gRP5 ∣ Nat.card G := addOrderOf_dvd_natCard gRP5
  have h16_dvd_card : 16 ∣ Nat.card G := dvd_trans h16_dvd_ord hord_dvd_card
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hcard16 : Nat.card G = 16 := le_antisymm hupper (Nat.le_of_dvd hcard_pos h16_dvd_card)
  have hord_pos : 0 < addOrderOf gRP5 := Nat.pos_of_dvd_of_pos hord_dvd_card hcard_pos
  have hord16 : addOrderOf gRP5 = 16 :=
    le_antisymm (hcard16 ▸ Nat.le_of_dvd hcard_pos hord_dvd_card) (Nat.le_of_dvd hord_pos h16_dvd_ord)
  have h16_zero : (16 : ℕ) • gRP5 = 0 := by rw [← hord16]; exact addOrderOf_nsmul_eq_zero gRP5
  let ψ : ZMod 16 →+ G := zmod16Map gRP5 h16_zero
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    rw [zmod16Map_apply] at hk
    have hdvd : 16 ∣ k.val := dvd_trans h16_dvd_ord (addOrderOf_dvd_of_nsmul_eq_zero hk)
    have hval0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
    rw [← ZMod.natCast_zmod_val k, hval0, Nat.cast_zero]
  have : Fintype G := Fintype.ofFinite G
  have hcard_eq : Fintype.card (ZMod 16) = Fintype.card G := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard16]
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  refine ⟨hcard16, hord16, ⟨(AddEquiv.ofBijective ψ hψ_bij).symm⟩, ?_, ?_⟩
  · intro g
    rcases hψ_bij.2 g with ⟨k, rfl⟩
    exact ⟨⟨k.val, ZMod.val_lt k⟩, zmod16Map_apply gRP5 h16_zero k⟩
  · intro nGen nNuR
    rw [map_nsmul, hφ, rp5_addCircle_phase_zero_iff, ← wwwDaiFreedPhase_int_iff,
      www_z16_matches_encoded_index]

/-- Filtration-bundled completeness pinch: any finite abelian group `G` carrying an Adams filtration
bounded by `spinZ4Res.ext s (s + 5)` and the `ℝℙ⁵` Dirac `η`-invariant homomorphism `φ` satisfies
`G ≃+ ZMod 16`. -/
theorem www_spinZ4_completeness_pinch_of_filtration {G : Type*} [AddCommGroup G] [Finite G]
    (F : ℕ → AddSubgroup G) (h0 : F 0 = ⊤) (h6 : F 6 = ⊥)
    (hanti : ∀ s < 6, F (s + 1) ≤ F s)
    (hstep : ∀ s < 6, Nat.card (F s ⧸ (F (s + 1)).addSubgroupOf (F s)) ≤
      2 ^ Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5)))
    (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ))
    (hφ : φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ))) :
    Nat.card G = 16 ∧ Nonempty (G ≃+ ZMod 16) ∧
    (∀ g : G, ∃ k : Fin 16, g = k.val • gRP5) := by
  have h := www_spinZ4_completeness_pinch gRP5 φ hφ
    (natCard_le_two_pow_of_filtration 6 F
      (fun s => Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) h0 h6 hanti hstep)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Part 4: Master Theorem and Sanity Checks -/

/-- **Master Theorem (`adams_ext_spin_z4_master`):**
unifies the `𝒜(1)`-module `M_{Spin-ℤ₄}`, its exact minimal free `𝒜(1)`-resolution through
`(S = 6, T = 12)`, the exact `Ext^{s, s+d}` chart for `d = 0..6` (`ℤ, ℤ₄, 0, 0, ℤ, ℤ₁₆, 0`),
algebraic `E₂ = E_∞` collapse (sparsity + `h₀`-linearity), and the Wang–Wen–Witten
`Ω₅^{Spin-ℤ₄} ≃+ ZMod 16` completeness pinch closing the `[ℝℙ⁵]` generator gap. -/
theorem adams_ext_spin_z4_master :
    (spinZ4Mod.actSq1 0 (1 : ZMod 2) = (0 : ZMod 2) ∧
      spinZ4Mod.actSq2 0 (1 : ZMod 2) = (1 : ZMod 2) ∧
      spinZ4Mod.actSq1 1 (1 : ZMod 2) = (1 : ZMod 2) ∧
      spinZ4Mod.actSq2 1 (1 : ZMod 2) = (1 : ZMod 2)) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 0)) = 1) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 1)) = if s < 2 then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 2)) = 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 3)) = 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 4)) = if 2 ≤ s then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5)) = if s < 4 then 1 else 0) ∧
    (∀ s < 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 6)) = 0) ∧
    ((∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 1))) = 2 ∧
      (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) = 4) ∧
    (∀ (d r s : ℕ), (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) → 2 ≤ r → s + r < 6 →
      ∀ f : spinZ4Res.ext s (s + d) →ₗ[ZMod 2] spinZ4Res.ext (s + r) (s + r + d - 1),
        f = 0) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ)),
      φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) →
      Nat.card G ≤ 2 ^ (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) →
      Nat.card G = 16 ∧ Nonempty (G ≃+ ZMod 16) ∧
      (∀ g : G, ∃ k : Fin 16, g = k.val • gRP5) ∧
      (∀ nGen nNuR : ℕ, φ ((15 * nGen + nNuR) • gRP5) = 0 ↔ nNuR ≡ nGen [MOD 16])) := by
  refine ⟨⟨spinZ4Mod_low_action.1, spinZ4Mod_low_action.2.1,
      spinZ4Mod_low_action.2.2.1, spinZ4Mod_low_action.2.2.2.1⟩,
    spinZ4_ext_chart.1, spinZ4_ext_chart.2.1, spinZ4_ext_chart.2.2.1,
    spinZ4_ext_chart.2.2.2.1, spinZ4_ext_chart.2.2.2.2.1,
    spinZ4_ext_chart.2.2.2.2.2.1, spinZ4_ext_chart.2.2.2.2.2.2,
    ⟨spinZ4_ext_stem_sums.1, spinZ4_ext_stem_sums.2.2.2.1⟩,
    adams_spinZ4_sparsity_collapse, ?_⟩
  intro G _ _ gRP5 φ hφ hup
  have h := www_spinZ4_completeness_pinch gRP5 φ hφ hup
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun nGen nNuR => by
    rw [h.2.2.2.2 nGen nNuR, www_z16_anomaly_cancellation]; simp⟩

/-- Sanity check 1 (non-vacuity of `www_spinZ4_completeness_pinch`):
`ZMod 16` with `gRP5 = 1` and `φ(k) = k • η_DF(ℝℙ⁵)` satisfies every hypothesis of the pinch. -/
theorem sanity_pinch_witness_zmod16 :
    ∃ (φ : ZMod 16 →+ AddCircle (1 : ℝ)),
      φ 1 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) ∧
      Nat.card (ZMod 16) ≤
        2 ^ (∑ s ∈ Finset.range 6, Module.finrank (ZMod 2) (spinZ4Res.ext s (s + 5))) := by
  let φ : ZMod 16 →+ AddCircle (1 : ℝ) :=
    zmod16Map (((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)))
      ((rp5_addCircle_phase_zero_iff 16).mpr dvd_rfl)
  refine ⟨φ, ?_, by rw [Nat.card_zmod, spinZ4_stem5_upper_bound_eq_sixteen]⟩
  dsimp only [φ]
  rw [zmod16Map_apply]
  change (1 : ℕ) • ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) = _
  exact one_nsmul _

/-- Sanity check 2 (both sides of the pinch are strictly necessary):
`ZMod 8` satisfies the Adams upper bound `|G| ≤ 16` but `|ZMod 8| ≠ 16`;
`ZMod 16 × ZMod 2` admits the `ℝℙ⁵` `η`-homomorphism `φ` of order `16` but `|G| = 32 ≠ 16`. -/
theorem sanity_pinch_both_bounds_needed :
    (Nat.card (ZMod 8) ≤ 16 ∧ Nat.card (ZMod 8) ≠ 16) ∧
    (∃ (gRP5 : ZMod 16 × ZMod 2) (φ : ZMod 16 × ZMod 2 →+ AddCircle (1 : ℝ)),
      φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) ∧
      Nat.card (ZMod 16 × ZMod 2) = 32) := by
  rcases sanity_pinch_witness_zmod16 with ⟨φ16, hφ16, _⟩
  refine ⟨⟨by rw [Nat.card_zmod]; omega, by rw [Nat.card_zmod]; omega⟩,
    (1, 0), φ16.comp (AddMonoidHom.fst (ZMod 16) (ZMod 2)), hφ16, ?_⟩
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private def modelDot (s t : ℕ) : Bool :=
  (t == s) || (t == s + 1 && s < 2) || (t == s + 4 && 2 ≤ s) || (t == s + 5 && s < 4) ||
    (t == s + 8 && 4 ≤ s) || (t == s + 9 && s < 4)

private abbrev modelE (s t : ℕ) : Type :=
  PLift (modelDot s t = true) → ZMod 2

/-- Sanity check 3 (non-vacuity of `adams_spinZ4_collapse`):
constructs a concrete bigraded `𝔽₂[h₀]`-module `modelE` matching `spinZ4Res.ext` on all
`s < 6, t ≤ 12` with `h₀` injective on stems `0` (`s ≥ 0`) and `4` (`s ≥ 2`). -/
theorem sanity_collapse_witness :
    (∀ s < 6, ∀ t ≤ 12,
      Module.finrank (ZMod 2) (modelE s t) = Module.finrank (ZMod 2) (spinZ4Res.ext s t)) ∧
    (∃ (h0 : ∀ d s, modelE s (s + d) →ₗ[ZMod 2] modelE (s + 1) (s + 1 + d)),
      (∀ s, Function.Injective (h0 0 s)) ∧
      (∀ s, 2 ≤ s → Function.Injective (h0 4 s))) := by
  have hdim : ∀ s < 6, ∀ t ≤ 12,
      Module.finrank (ZMod 2) (modelE s t) = Module.finrank (ZMod 2) (spinZ4Res.ext s t) := by
    intro s hs t ht
    rw [spinZ4Res.ext_finrank s hs]
    have hmod : Module.finrank (ZMod 2) (modelE s t) = if modelDot s t then 1 else 0 := by
      by_cases h : modelDot s t = true
      · rw [if_pos h]
        let e : modelE s t ≃ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun f => f ⟨h⟩, invFun := fun c _ => c,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, Module.finrank_self]
      · rw [if_neg h]
        have : Subsingleton (modelE s t) :=
          ⟨fun _ _ => funext fun ⟨hp⟩ => False.elim (h hp)⟩
        exact Module.finrank_zero_of_subsingleton
    rw [hmod]
    interval_cases s <;> interval_cases t <;> decide
  refine ⟨hdim, ?_⟩
  let h0 : ∀ d s, modelE s (s + d) →ₗ[ZMod 2] modelE (s + 1) (s + 1 + d) := fun d s =>
    if hd0 : d = 0 then
      { toFun := fun f _ => f ⟨by simp [modelDot, hd0]⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    else if hd4 : d = 4 ∧ 2 ≤ s then
      { toFun := fun f _ => f ⟨by simp [modelDot, hd4.1, hd4.2]⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    else 0
  refine ⟨h0, ?_, ?_⟩
  · intro s f g hfg
    dsimp only [h0] at hfg; rw [dif_pos rfl] at hfg
    funext ⟨_⟩
    exact congrFun hfg ⟨by simp [modelDot]⟩
  · intro s hs f g hfg
    have hne : (4 : ℕ) ≠ 0 := by decide
    dsimp only [h0] at hfg; rw [dif_neg hne, dif_pos ⟨rfl, hs⟩] at hfg
    funext ⟨_⟩
    exact congrFun hfg ⟨by simp [modelDot, show 2 ≤ s + 1 by omega]⟩

end EverythingIsALie.Topology.AdamsExtSpinZ4
