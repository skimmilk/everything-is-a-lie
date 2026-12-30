/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.MinimalSpanningArea
import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4CocyclePolymer

/-!
# Compactly-Supported Mod-2 Gauge Potentials & Bounding-Box Localization in `ℤ⁴`

Proves the topological localization ingredient needed for the general-loop large-`β` length
bound in 4D pure `ℤ₂` lattice gauge theory:

1. `sum_plaqZ2Z4_eq_boundary`: discrete mod-2 Stokes identity on `ℤ⁴` relating the plaquette
   curl `plaqZ2Z4 U` summed over any spanning surface `S` of `J : ClosedChainZ2` to `∑_{e ∈ J} U e`.
2. `exists_compact_potential_Z2`: every globally closed finite mod-2 2-cocycle `γ : Finset PlaqZ4`
   supported in a coordinate box `[a, b]` admits a mod-2 link potential `U : LinkZ4 → ZMod 2`
   whose curl equals `1_{p ∈ γ}` everywhere on `ℤ⁴` and whose support lies inside `[a, b]`.
3. `odd_globally_closed_meets_loop`: every globally closed 3-cube-connected cluster `γ` with odd
   intersection parity against a spanning surface of `J` lies within `ℓ^∞`-distance `|γ|` of
   some link `e ∈ J.1.support`.
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Mod-2 plaquette curl of a `ℤ⁴` link configuration `U : LinkZ4 → ZMod 2`. -/
def plaqZ2Z4 (U : LinkZ4 → ZMod 2) (p : PlaqZ4) : ZMod 2 :=
  ∑ e ∈ plaqEdgesZ4 p, U e

private lemma plaqZ2Z4_eq_four (U : LinkZ4 → ZMod 2) (μ ν : Fin 4) (hlt : μ < ν) (x : SiteZ4) :
    plaqZ2Z4 U (⟨(μ, ν), hlt⟩, x) =
      U (μ, x) + U (ν, stepZ4 x μ) + U (μ, stepZ4 x ν) + U (ν, x) := by
  have hne : μ ≠ ν := ne_of_lt hlt
  have hD : ∀ {c d : Fin 4} {u w : SiteZ4}, c ≠ d → (c, u) ≠ (d, w) := fun h hEq => h (congrArg Prod.fst hEq)
  have h13 : (μ, x) ≠ (μ, stepZ4 x ν) := fun h => (stepZ4_ne_self x ν).symm (congrArg Prod.snd h)
  have h24 : (ν, stepZ4 x μ) ≠ (ν, x) := fun h => stepZ4_ne_self x μ (congrArg Prod.snd h)
  unfold plaqZ2Z4 plaqEdgesZ4
  rw [Finset.sum_insert (by simp [hD hne, h13]), Finset.sum_insert (by simp [hD hne.symm, h24]),
      Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]; ring

private lemma stepZ4_comm_site (x : SiteZ4) (μ ν : Fin 4) :
    stepZ4 (stepZ4 x μ) ν = stepZ4 (stepZ4 x ν) μ := by
  funext ρ; by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
  · subst h1; subst h2; rfl
  · subst h1; simp [stepZ4, Function.update_of_ne h2]
  · subst h2; simp [stepZ4, Function.update_of_ne h1]
  · simp [stepZ4, Function.update_of_ne h1, Function.update_of_ne h2]

private lemma plaqZ2Z4_gauge (U : LinkZ4 → ZMod 2) (ψ : SiteZ4 → ZMod 2) (p : PlaqZ4) :
    plaqZ2Z4 (fun e => U e + ψ (stepZ4 e.2 e.1) + ψ e.2) p = plaqZ2Z4 U p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
  rw [plaqZ2Z4_eq_four, plaqZ2Z4_eq_four, stepZ4_comm_site x μ ν]
  have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self
  linear_combination h2 (ψ x) + h2 (ψ (stepZ4 x μ)) + h2 (ψ (stepZ4 x ν)) + h2 (ψ (stepZ4 (stepZ4 x ν) μ))

/-- Discrete mod-2 Stokes theorem on `ℤ⁴`: summing `plaqZ2Z4 U` over any spanning surface `S` of
`J : ClosedChainZ2` equals summing `U` over `J.1.support`. -/
lemma sum_plaqZ2Z4_eq_boundary (U : LinkZ4 → ZMod 2) {J : ClosedChainZ2} {S : Finset PlaqZ4}
    (hB : ∀ e : LinkZ4, boundaryZ4 S e = J.1 e) :
    (∑ p ∈ S, plaqZ2Z4 U p) = ∑ e ∈ J.1.support, U e := by
  classical
  let E := S.biUnion plaqEdgesZ4
  have hSub : J.1.support ⊆ E := fun e he => by
    have hne : boundaryZ4 S e ≠ 0 := by rw [hB e]; exact Finsupp.mem_support_iff.mp he
    unfold boundaryZ4 at hne
    obtain ⟨p, hp, hpe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact Finset.mem_biUnion.mpr ⟨p, hp, by by_contra hNot; exact hpe (if_neg hNot)⟩
  calc ∑ p ∈ S, plaqZ2Z4 U p
      = ∑ p ∈ S, ∑ e ∈ E, if e ∈ plaqEdgesZ4 p then U e else 0 := Finset.sum_congr rfl fun p hp => by
          rw [plaqZ2Z4, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem plaqEdgesZ4 hp)]
    _ = ∑ e ∈ E, ∑ p ∈ S, if e ∈ plaqEdgesZ4 p then U e else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, J.1 e * U e := Finset.sum_congr rfl fun e _ => by
          rw [← hB e, boundaryZ4, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    _ = ∑ e ∈ J.1.support, J.1 e * U e :=
          (Finset.sum_subset hSub fun e _ he => by rw [Finsupp.notMem_support_iff.mp he, zero_mul]).symm
    _ = ∑ e ∈ J.1.support, U e := Finset.sum_congr rfl fun e he => by
          have h1 : J.1 e = 1 := (z2_cases _).resolve_left (Finsupp.mem_support_iff.mp he)
          rw [h1, one_mul]

private lemma sum_Ico_int_succ_top (f : ℤ → ZMod 2) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a (b + 1), f i) = (∑ i ∈ Finset.Ico a b, f i) + f b := by
  have hIns : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIns, Finset.sum_insert (by simp), add_comm]

private lemma sum_Ico_z2_telescope (f : ℤ → ZMod 2) (a b : ℤ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i + 1) + f i)) = f b + f a := by
  have hNat : ∀ n : ℕ, (∑ i ∈ Finset.Ico a (a + n), (f (i + 1) + f i)) = f (a + n) + f a := by
    intro n; induction n with
    | zero => simp [z2_add_self]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, sum_Ico_int_succ_top _ (by omega), ih]
      have := z2_add_self (f (a + k)); linear_combination this
  have h := hNat (b - a).toNat
  rwa [show a + ((b - a).toNat : ℤ) = b by omega] at h

private lemma sum_six_z2 {α : Type*} [DecidableEq α] (f : α → ZMod 2) {a b c d e g : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g) (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    (∑ x ∈ ({a, b, c, d, e, g} : Finset α), f x) = f a + f b + f c + f d + f e + f g := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hab, hac, had, hae, hag, hbc, hbd, hbe, hbg, hcd, hce, hcg, hde, hdg, heg, or_self, not_false_eq_true]; ring

lemma coboundaryZ4_eq_six (γ : Finset PlaqZ4) (σ : Fin 4) (v : SiteZ4) :
    let μ := (cube3Dirs σ).1; let ν := (cube3Dirs σ).2.1; let ρ := (cube3Dirs σ).2.2
    let h := cube3Dirs_lt σ
    let ind : PlaqZ4 → ZMod 2 := fun p => if p ∈ γ then 1 else 0
    coboundaryZ4 γ (σ, v) =
      ind (⟨(μ, ν), h.1⟩, v) + ind (⟨(μ, ν), h.1⟩, stepZ4 v ρ) +
      ind (⟨(μ, ρ), lt_trans h.1 h.2⟩, v) + ind (⟨(μ, ρ), lt_trans h.1 h.2⟩, stepZ4 v ν) +
      ind (⟨(ν, ρ), h.2⟩, v) + ind (⟨(ν, ρ), h.2⟩, stepZ4 v μ) := by
  dsimp only; unfold coboundaryZ4 cube3FacesZ4
  have hS : ∀ {a b : Fin 4} {h1 : a < b} {d : Fin 4},
      ((⟨(a, b), h1⟩, v) : PlaqZ4) ≠ (⟨(a, b), h1⟩, stepZ4 v d) := fun hEq =>
    (stepZ4_ne_self v _).symm (congrArg Prod.snd hEq)
  have hD : ∀ {a b c d : Fin 4} {h1 : a < b} {h2 : c < d} {u w : SiteZ4},
      (a, b) ≠ (c, d) → ((⟨(a, b), h1⟩, u) : PlaqZ4) ≠ (⟨(c, d), h2⟩, w) := fun h hEq =>
    h (congrArg (fun p : PlaqZ4 => p.1.1) hEq)
  fin_cases σ <;> dsimp only [cube3Dirs] <;>
    exact sum_six_z2 _ hS (hD (by decide)) (hD (by decide)) (hD (by decide)) (hD (by decide))
      (hD (by decide)) (hD (by decide)) (hD (by decide)) (hD (by decide))
      hS (hD (by decide)) (hD (by decide)) (hD (by decide)) (hD (by decide)) hS

/-! ### Axial Mod-2 Potential & Compactification -/

private def rawPotZ2 (γ : Finset PlaqZ4) (a0 : ℤ) : LinkZ4 → ZMod 2 := fun ⟨μ, x⟩ =>
  if hμ : (0 : Fin 4) < μ then
    ∑ i ∈ Finset.Ico (a0 - 1) (x 0), if (⟨(0, μ), hμ⟩, Function.update x 0 i) ∈ γ then 1 else 0
  else 0

private lemma bianchi_0μν {γ : Finset PlaqZ4} (hCl : ∀ c : Cube3Z4, coboundaryZ4 γ c = 0)
    {μ ν : Fin 4} (h0μ : (0 : Fin 4) < μ) (hlt : μ < ν) (w : SiteZ4) :
    (if (⟨(0, μ), h0μ⟩, w) ∈ γ then (1 : ZMod 2) else 0) +
    (if (⟨(0, μ), h0μ⟩, stepZ4 w ν) ∈ γ then 1 else 0) +
    (if (⟨(0, ν), lt_trans h0μ hlt⟩, w) ∈ γ then 1 else 0) +
    (if (⟨(0, ν), lt_trans h0μ hlt⟩, stepZ4 w μ) ∈ γ then 1 else 0) +
    (if (⟨(μ, ν), hlt⟩, w) ∈ γ then 1 else 0) +
    (if (⟨(μ, ν), hlt⟩, stepZ4 w 0) ∈ γ then 1 else 0) = 0 := by
  fin_cases μ <;> fin_cases ν <;> dsimp only at h0μ hlt ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0μ hlt ⊢
  · exfalso; exact absurd h0μ (by decide)
  · exfalso; exact absurd h0μ (by decide)
  · exfalso; exact absurd h0μ (by decide)
  · exfalso; exact absurd h0μ (by decide)
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)
  · have hZ := hCl (3, w); rw [coboundaryZ4_eq_six] at hZ; exact hZ
  · have hZ := hCl (2, w); rw [coboundaryZ4_eq_six] at hZ; exact hZ
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)
  · have hZ := hCl (1, w); rw [coboundaryZ4_eq_six] at hZ; exact hZ
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)
  · exfalso; exact absurd hlt (by decide)

private lemma rawPotZ2_curl {γ : Finset PlaqZ4} (hCl : ∀ c : Cube3Z4, coboundaryZ4 γ c = 0)
    {a0 : ℤ} (hLow : ∀ p ∈ γ, a0 ≤ p.2 0) (p : PlaqZ4) :
    plaqZ2Z4 (rawPotZ2 γ a0) p = if p ∈ γ then 1 else 0 := by
  let ind : PlaqZ4 → ZMod 2 := fun q => if q ∈ γ then 1 else 0
  have hIndLow : ∀ q : PlaqZ4, q.2 0 < a0 → ind q = 0 := fun q hq =>
    if_neg fun hm => by have := hLow q hm; omega
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
  rw [plaqZ2Z4_eq_four]
  by_cases hμ0 : μ = 0
  · subst hμ0
    have h0a : rawPotZ2 γ a0 (0, x) = 0 := by simp [rawPotZ2]
    have h0b : rawPotZ2 γ a0 (0, stepZ4 x ν) = 0 := by simp [rawPotZ2]
    rw [h0a, h0b, zero_add, add_zero]
    dsimp only [rawPotZ2]; rw [dif_pos hlt, dif_pos hlt]
    have hUpd : ∀ i : ℤ, Function.update (stepZ4 x 0) 0 i = Function.update x 0 i := fun i => by
      funext ρ; by_cases hρ : ρ = 0
      · subst hρ; simp [Function.update]
      · simp [stepZ4, Function.update_of_ne hρ]
    rw [show stepZ4 x 0 0 = x 0 + 1 by simp [stepZ4]]; simp_rw [hUpd]
    by_cases hx : a0 - 1 ≤ x 0
    · rw [sum_Ico_int_succ_top _ hx, Function.update_eq_self]
      have := z2_add_self (∑ i ∈ Finset.Ico (a0 - 1) (x 0), ind (⟨(0, ν), hlt⟩, Function.update x 0 i))
      linear_combination this
    · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      exact (hIndLow (⟨(0, ν), hlt⟩, x) (by dsimp only; omega)).symm
  · have h0μ : (0 : Fin 4) < μ := Fin.pos_of_ne_zero hμ0
    have h0ν : (0 : Fin 4) < ν := lt_trans h0μ hlt
    simp only [rawPotZ2, dif_pos h0μ, dif_pos h0ν]
    have hSμ0 : stepZ4 x μ 0 = x 0 := by simp [stepZ4, Function.update_of_ne (Ne.symm hμ0)]
    have hSν0 : stepZ4 x ν 0 = x 0 := by simp [stepZ4, Function.update_of_ne (ne_of_lt h0ν)]
    rw [hSμ0, hSν0]
    have hStep : ∀ i : ℤ,
        ind (⟨(0, μ), h0μ⟩, Function.update x 0 i) + ind (⟨(0, ν), h0ν⟩, Function.update (stepZ4 x μ) 0 i) +
        ind (⟨(0, μ), h0μ⟩, Function.update (stepZ4 x ν) 0 i) + ind (⟨(0, ν), h0ν⟩, Function.update x 0 i) =
        ind (⟨(μ, ν), hlt⟩, Function.update x 0 (i + 1)) + ind (⟨(μ, ν), hlt⟩, Function.update x 0 i) := fun i => by
      let w : SiteZ4 := Function.update x 0 i
      have hw0 : stepZ4 w 0 = Function.update x 0 (i + 1) := by
        funext ρ; by_cases hρ : ρ = 0; (subst hρ; simp [w, stepZ4]); simp [w, stepZ4, Function.update_of_ne hρ]
      have hwμ : stepZ4 w μ = Function.update (stepZ4 x μ) 0 i := by
        funext ρ; by_cases hρ : ρ = 0
        · subst hρ; simp [w, stepZ4, Function.update_of_ne (Ne.symm hμ0)]
        · by_cases hρμ : ρ = μ
          · subst hρμ; simp [w, stepZ4, Function.update_of_ne hρ]
          · simp [w, stepZ4, Function.update_of_ne hρ, Function.update_of_ne hρμ]
      have hwν : stepZ4 w ν = Function.update (stepZ4 x ν) 0 i := by
        funext ρ; by_cases hρ : ρ = 0
        · subst hρ; simp [w, stepZ4, Function.update_of_ne (ne_of_lt h0ν)]
        · by_cases hρν : ρ = ν
          · subst hρν; simp [w, stepZ4, Function.update_of_ne hρ]
          · simp [w, stepZ4, Function.update_of_ne hρ, Function.update_of_ne hρν]
      have hZero' := bianchi_0μν hCl h0μ hlt w
      rw [← hw0, ← hwμ, ← hwν]
      dsimp only [ind]
      linear_combination hZero' - z2_add_self (if (⟨(μ, ν), hlt⟩, stepZ4 w 0) ∈ γ then (1 : ZMod 2) else 0) -
        z2_add_self (if (⟨(μ, ν), hlt⟩, w) ∈ γ then (1 : ZMod 2) else 0)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i _ => hStep i]
    by_cases hx : a0 - 1 ≤ x 0
    · rw [sum_Ico_z2_telescope (fun i => ind (⟨(μ, ν), hlt⟩, Function.update x 0 i)) (a0 - 1) (x 0) hx,
        Function.update_eq_self, hIndLow (⟨(μ, ν), hlt⟩, Function.update x 0 (a0 - 1)) (by simp), add_zero]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact (hIndLow (⟨(μ, ν), hlt⟩, x) (by dsimp only; omega)).symm

private def mkSite4 (x0 y z t : ℤ) : SiteZ4
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => y | ⟨2, _⟩ => z | ⟨3, _⟩ => t

/-- **Compactly-Supported Mod-2 Gauge Potential on `[a, b]`:**
Every globally closed finite 2-cocycle `γ` supported in `[a, b]` admits a mod-2 link potential
`U : LinkZ4 → ZMod 2` with `plaqZ2Z4 U p = 1_{p ∈ γ}` everywhere on `ℤ⁴` and
`U (μ, x) ≠ 0 → ∀ ρ, a ρ ≤ x ρ ∧ x ρ ≤ b ρ`. -/
theorem exists_compact_potential_Z2 {γ : Finset PlaqZ4}
    (hCl : ∀ c : Cube3Z4, coboundaryZ4 γ c = 0)
    {a b : SiteZ4} (hab : ∀ ρ, a ρ ≤ b ρ)
    (hSupp : ∀ p ∈ γ, ∀ ρ, a ρ ≤ p.2 ρ ∧ p.2 ρ ≤ b ρ) :
    ∃ U : LinkZ4 → ZMod 2,
      (∀ p : PlaqZ4, plaqZ2Z4 U p = if p ∈ γ then 1 else 0) ∧
      (∀ e : LinkZ4, U e ≠ 0 → ∀ ρ, a ρ ≤ e.2 ρ ∧ e.2 ρ ≤ b ρ) := by
  have hInd0 : ∀ (p : PlaqZ4) (ρ : Fin 4), (p.2 ρ < a ρ ∨ b ρ < p.2 ρ) → (if p ∈ γ then (1 : ZMod 2) else 0) = 0 :=
    fun p ρ hOut => if_neg fun hp => by have := hSupp p hp ρ; omega
  have hCurlRaw : ∀ p : PlaqZ4, plaqZ2Z4 (rawPotZ2 γ (a 0)) p = if p ∈ γ then 1 else 0 :=
    rawPotZ2_curl hCl fun p hp => (hSupp p hp 0).1
  let g : Fin 4 → ℤ → ℤ → ℤ → ZMod 2 := fun μ y z t => rawPotZ2 γ (a 0) (μ, mkSite4 (b 0 + 1) y z t)
  have hUrawHigh : ∀ (μ : Fin 4) (x : SiteZ4), b 0 < x 0 → rawPotZ2 γ (a 0) (μ, x) = g μ (x 1) (x 2) (x 3) := fun μ x hx => by
    dsimp only [g, rawPotZ2]
    by_cases hμ : (0 : Fin 4) < μ
    · rw [dif_pos hμ, dif_pos hμ]
      have hUpd : ∀ i : ℤ, Function.update x 0 i = Function.update (mkSite4 (b 0 + 1) (x 1) (x 2) (x 3)) 0 i := fun i => by
        funext ρ; fin_cases ρ <;> simp [Function.update, mkSite4]
      simp_rw [hUpd]
      change (∑ i ∈ Finset.Ico (a 0 - 1) (x 0), _) = ∑ i ∈ Finset.Ico (a 0 - 1) (b 0 + 1), _
      exact (Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun i hi hNot =>
        hInd0 _ 0 (Or.inr (by simp only [Finset.mem_Ico] at hi hNot; simp; omega))).symm
    · rw [dif_neg hμ, dif_neg hμ]
  have hUrawSupp : ∀ (μ : Fin 4) (x : SiteZ4) (ρ : Fin 4), ρ ≠ 0 → (x ρ < a ρ ∨ b ρ < x ρ) → rawPotZ2 γ (a 0) (μ, x) = 0 :=
    fun μ x ρ hρ hOut => by
      dsimp only [rawPotZ2]; split_ifs with hμ
      · exact Finset.sum_eq_zero fun i _ => hInd0 _ ρ (by simpa [Function.update_of_ne hρ] using hOut)
      · rfl
  have hUrawLow : ∀ (μ : Fin 4) (x : SiteZ4), x 0 ≤ a 0 → rawPotZ2 γ (a 0) (μ, x) = 0 := fun μ x hx => by
    dsimp only [rawPotZ2]; split_ifs with hμ
    · exact Finset.sum_eq_zero fun i hi => hInd0 _ 0 (Or.inl (by simp only [Finset.mem_Ico] at hi; simp; omega))
    · rfl
  have hGFlat : ∀ (μ ν : Fin 4) (hlt : μ < ν) (x : SiteZ4), x 0 = b 0 + 1 →
      rawPotZ2 γ (a 0) (μ, x) + rawPotZ2 γ (a 0) (ν, stepZ4 x μ) +
      rawPotZ2 γ (a 0) (μ, stepZ4 x ν) + rawPotZ2 γ (a 0) (ν, x) = 0 := fun μ ν hlt x hx => by
    rw [← plaqZ2Z4_eq_four _ μ ν hlt x, hCurlRaw]; exact hInd0 _ 0 (Or.inr (by simp [hx]))
  let φ : ℤ → ℤ → ℤ → ZMod 2 := fun y z t => ∑ j ∈ Finset.Ico (a 1 - 1) y, g 1 j z t
  have hPhiLow : ∀ y z t, y ≤ a 1 → φ y z t = 0 := fun y z t hy =>
    Finset.sum_eq_zero fun j hj => hUrawSupp 1 (mkSite4 (b 0 + 1) j z t) 1 (by decide)
      (Or.inl (by simp only [Finset.mem_Ico] at hj; simp [mkSite4]; omega))
  have hPhiZT : ∀ y z t, (z < a 2 ∨ b 2 < z ∨ t < a 3 ∨ b 3 < t) → φ y z t = 0 := fun y z t hOut =>
    Finset.sum_eq_zero fun j _ => by
      rcases hOut with hz | hz | ht | ht
      · exact hUrawSupp 1 (mkSite4 (b 0 + 1) j z t) 2 (by decide) (Or.inl (by simpa [mkSite4] using hz))
      · exact hUrawSupp 1 (mkSite4 (b 0 + 1) j z t) 2 (by decide) (Or.inr (by simpa [mkSite4] using hz))
      · exact hUrawSupp 1 (mkSite4 (b 0 + 1) j z t) 3 (by decide) (Or.inl (by simpa [mkSite4] using ht))
      · exact hUrawSupp 1 (mkSite4 (b 0 + 1) j z t) 3 (by decide) (Or.inr (by simpa [mkSite4] using ht))
  have hDPhi1 : ∀ y z t, φ (y + 1) z t + φ y z t = g 1 y z t := fun y z t => by
    dsimp only [φ]
    by_cases hy : a 1 - 1 ≤ y
    · rw [sum_Ico_int_succ_top _ hy]; linear_combination z2_add_self (∑ j ∈ Finset.Ico (a 1 - 1) y, g 1 j z t)
    · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      exact (hUrawSupp 1 (mkSite4 (b 0 + 1) y z t) 1 (by decide) (Or.inl (by simp [mkSite4]; omega))).symm
  have hDPhi2 : ∀ y z t, φ y (z + 1) t + φ y z t = g 2 y z t := fun y z t => by
    dsimp only [φ]; rw [← Finset.sum_add_distrib]
    have hStep : ∀ j : ℤ, g 1 j (z + 1) t + g 1 j z t = g 2 (j + 1) z t + g 2 j z t := fun j => by
      have hF := hGFlat 1 2 (by decide) (mkSite4 (b 0 + 1) j z t) rfl
      rw [show stepZ4 (mkSite4 (b 0 + 1) j z t) 1 = mkSite4 (b 0 + 1) (j + 1) z t from funext fun ρ => by fin_cases ρ <;> simp [stepZ4, mkSite4],
          show stepZ4 (mkSite4 (b 0 + 1) j z t) 2 = mkSite4 (b 0 + 1) j (z + 1) t from funext fun ρ => by fin_cases ρ <;> simp [stepZ4, mkSite4]] at hF
      dsimp only [g]; linear_combination hF - z2_add_self (g 2 (j + 1) z t) - z2_add_self (g 2 j z t)
    rw [Finset.sum_congr rfl fun j _ => hStep j]
    by_cases hy : a 1 - 1 ≤ y
    · rw [sum_Ico_z2_telescope (fun j => g 2 j z t) (a 1 - 1) y hy]
      dsimp only [g]; rw [hUrawSupp 2 (mkSite4 (b 0 + 1) (a 1 - 1) z t) 1 (by decide) (Or.inl (by simp [mkSite4])), add_zero]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact (hUrawSupp 2 (mkSite4 (b 0 + 1) y z t) 1 (by decide) (Or.inl (by simp [mkSite4]; omega))).symm
  have hDPhi3 : ∀ y z t, φ y z (t + 1) + φ y z t = g 3 y z t := fun y z t => by
    dsimp only [φ]; rw [← Finset.sum_add_distrib]
    have hStep : ∀ j : ℤ, g 1 j z (t + 1) + g 1 j z t = g 3 (j + 1) z t + g 3 j z t := fun j => by
      have hF := hGFlat 1 3 (by decide) (mkSite4 (b 0 + 1) j z t) rfl
      rw [show stepZ4 (mkSite4 (b 0 + 1) j z t) 1 = mkSite4 (b 0 + 1) (j + 1) z t from funext fun ρ => by fin_cases ρ <;> simp [stepZ4, mkSite4],
          show stepZ4 (mkSite4 (b 0 + 1) j z t) 3 = mkSite4 (b 0 + 1) j z (t + 1) from funext fun ρ => by fin_cases ρ <;> simp [stepZ4, mkSite4]] at hF
      dsimp only [g]; linear_combination hF - z2_add_self (g 3 (j + 1) z t) - z2_add_self (g 3 j z t)
    rw [Finset.sum_congr rfl fun j _ => hStep j]
    by_cases hy : a 1 - 1 ≤ y
    · rw [sum_Ico_z2_telescope (fun j => g 3 j z t) (a 1 - 1) y hy]
      dsimp only [g]; rw [hUrawSupp 3 (mkSite4 (b 0 + 1) (a 1 - 1) z t) 1 (by decide) (Or.inl (by simp [mkSite4])), add_zero]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact (hUrawSupp 3 (mkSite4 (b 0 + 1) y z t) 1 (by decide) (Or.inl (by simp [mkSite4]; omega))).symm
  have hPhiHigh : ∀ y z t, b 1 < y → φ y z t = 0 := fun y z t hy => by
    have hStepZ : ∀ z' : ℤ, φ y (z' + 1) t = φ y z' t := fun z' => by
      have h2 := hDPhi2 y z' t
      have hg2 : g 2 y z' t = 0 := hUrawSupp 2 (mkSite4 (b 0 + 1) y z' t) 1 (by decide) (Or.inr (by simpa [mkSite4] using hy))
      rw [hg2] at h2; linear_combination h2 - z2_add_self (φ y z' t)
    by_cases hz : a 2 - 1 ≤ z
    · have hConst : ∀ k : ℕ, φ y (a 2 - 1 + k) t = φ y (a 2 - 1) t := fun k => by
        induction k with | zero => simp | succ k ih => rw [Nat.cast_succ, ← add_assoc, hStepZ, ih]
      have hEq := hConst (z - (a 2 - 1)).toNat
      rw [show a 2 - 1 + ((z - (a 2 - 1)).toNat : ℤ) = z by omega] at hEq
      rw [hEq, hPhiZT y (a 2 - 1) t (Or.inl (by omega))]
    · exact hPhiZT y z t (Or.inl (by omega))
  let ψ : SiteZ4 → ZMod 2 := fun x => if b 0 < x 0 then φ (x 1) (x 2) (x 3) else 0
  let U' : LinkZ4 → ZMod 2 := fun e => rawPotZ2 γ (a 0) e + ψ (stepZ4 e.2 e.1) + ψ e.2
  refine ⟨U', fun p => by rw [plaqZ2Z4_gauge, hCurlRaw p], fun ⟨μ, x⟩ hne => ?_⟩
  have hX0Le : x 0 ≤ b 0 := by
    by_contra hGt; push Not at hGt; apply hne; dsimp only [U', ψ]; rw [hUrawHigh μ x hGt]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show g 0 (x 1) (x 2) (x 3) = 0 by simp [g, rawPotZ2], show stepZ4 x 0 0 = x 0 + 1 by simp [stepZ4],
        if_pos (by omega), if_pos hGt, show stepZ4 x 0 1 = x 1 by simp [stepZ4],
        show stepZ4 x 0 2 = x 2 by simp [stepZ4], show stepZ4 x 0 3 = x 3 by simp [stepZ4], zero_add, z2_add_self]
    · rw [show stepZ4 x 1 0 = x 0 by simp [stepZ4], if_pos hGt, if_pos hGt, show stepZ4 x 1 1 = x 1 + 1 by simp [stepZ4],
        show stepZ4 x 1 2 = x 2 by simp [stepZ4], show stepZ4 x 1 3 = x 3 by simp [stepZ4], add_assoc, hDPhi1, z2_add_self]
    · rw [show stepZ4 x 2 0 = x 0 by simp [stepZ4], if_pos hGt, if_pos hGt, show stepZ4 x 2 1 = x 1 by simp [stepZ4],
        show stepZ4 x 2 2 = x 2 + 1 by simp [stepZ4], show stepZ4 x 2 3 = x 3 by simp [stepZ4], add_assoc, hDPhi2, z2_add_self]
    · rw [show stepZ4 x 3 0 = x 0 by simp [stepZ4], if_pos hGt, if_pos hGt, show stepZ4 x 3 1 = x 1 by simp [stepZ4],
        show stepZ4 x 3 2 = x 2 by simp [stepZ4], show stepZ4 x 3 3 = x 3 + 1 by simp [stepZ4], add_assoc, hDPhi3, z2_add_self]
  have hX0Ge : a 0 ≤ x 0 := by
    by_contra hLt; push Not at hLt; apply hne; dsimp only [U', ψ]
    have hA0 := hab 0
    have hS0 : stepZ4 x μ 0 ≤ b 0 := by
      by_cases hμ : μ = 0
      · subst hμ; simp [stepZ4]; omega
      · simp only [stepZ4]; rw [Function.update_of_ne (Ne.symm hμ)]; omega
    rw [hUrawLow μ x (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  intro ρ; by_cases hρ0 : ρ = 0
  · subst hρ0; exact ⟨hX0Ge, hX0Le⟩
  · by_contra hOut
    dsimp only at hOut
    have hOut' : x ρ < a ρ ∨ b ρ < x ρ := by omega
    apply hne; dsimp only [U', ψ]
    rw [hUrawSupp μ x ρ hρ0 hOut', zero_add, if_neg (by omega : ¬ b 0 < x 0), add_zero]
    by_cases hμ0 : μ = 0
    · subst hμ0; split_ifs with hStep
      · rw [show stepZ4 x 0 1 = x 1 by simp [stepZ4], show stepZ4 x 0 2 = x 2 by simp [stepZ4],
          show stepZ4 x 0 3 = x 3 by simp [stepZ4]]
        fin_cases ρ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hρ0 hOut' ⊢
        · exact absurd trivial hρ0
        · rcases hOut' with h | h; (exact hPhiLow _ _ _ (by omega)); exact hPhiHigh _ _ _ h
        · exact hPhiZT _ _ _ (by rcases hOut' with h | h; (exact Or.inl h); exact Or.inr (Or.inl h))
        · exact hPhiZT _ _ _ (by rcases hOut' with h | h; (exact Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr h)))
      · rfl
    · have hS0 : stepZ4 x μ 0 = x 0 := by simp [stepZ4, Function.update_of_ne (Ne.symm hμ0)]
      exact if_neg (by omega)

/-- Coordinate distance between any two plaquettes in a 3-cube-connected cluster is at most its cardinality. -/
lemma cubeConnected_coord_dist_le (α : Fin 4) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S →
      Relation.ReflTransGen (cubeAdjInZ4 S) p q →
      p.2 α - (n : ℤ) ≤ q.2 α ∧ q.2 α ≤ p.2 α + (n : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; · subst hqp; omega
    have hLift : ∀ {b}, Relation.ReflTransGen (cubeAdjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesCubeZ4 p r ∧ Relation.ReflTransGen (cubeAdjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩
          exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn1 : 1 ≤ n := by have := Finset.card_pos.mpr ⟨p, hp⟩; omega
    have hIH := ih (n - 1) (by omega) (S.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have hStep := plaqSite_step_of_sharesCube hpr α; omega

/-- **Topological Bounding-Box Localization:**
If `γ : CubeClusterZ4` is globally closed in `ℤ⁴` and has odd intersection parity with a spanning
surface `S₀` of `J : ClosedChainZ2`, then `∃ e ∈ J.1.support` within `ℓ^∞`-distance `γ.plaqs.card`
of every plaquette of `γ`. -/
theorem odd_globally_closed_meets_loop {J : ClosedChainZ2} {S₀ : Finset PlaqZ4}
    (hB : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) {γ : CubeClusterZ4}
    (hCl : ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0)
    (hOdd : (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1) :
    ∃ e ∈ J.1.support, ∀ p ∈ γ.plaqs, ∀ ρ : Fin 4,
      e.2 ρ - (γ.plaqs.card : ℤ) ≤ p.2 ρ ∧ p.2 ρ ≤ e.2 ρ + (γ.plaqs.card : ℤ) := by
  have hNe := γ.nonempty
  let a : SiteZ4 := fun ρ => (γ.plaqs.image (fun p : PlaqZ4 => p.2 ρ)).min' (hNe.image _)
  let b : SiteZ4 := fun ρ => (γ.plaqs.image (fun p : PlaqZ4 => p.2 ρ)).max' (hNe.image _)
  have hSupp : ∀ p ∈ γ.plaqs, ∀ ρ, a ρ ≤ p.2 ρ ∧ p.2 ρ ≤ b ρ := fun p hp ρ =>
    ⟨Finset.min'_le (γ.plaqs.image (fun q : PlaqZ4 => q.2 ρ)) (p.2 ρ) (Finset.mem_image_of_mem _ hp),
     Finset.le_max' (γ.plaqs.image (fun q : PlaqZ4 => q.2 ρ)) (p.2 ρ) (Finset.mem_image_of_mem _ hp)⟩
  have hab : ∀ ρ, a ρ ≤ b ρ := fun ρ => by
    rcases hNe with ⟨p₀, hp₀⟩; have := hSupp p₀ hp₀ ρ; omega
  obtain ⟨U, hCurl, hUSupp⟩ := exists_compact_potential_Z2 hCl hab hSupp
  have hStokes := sum_plaqZ2Z4_eq_boundary U hB
  have hLHS : (∑ p ∈ S₀, plaqZ2Z4 U p) = 1 := by
    rw [Finset.sum_congr rfl fun p _ => hCurl p, ← Finset.sum_filter,
      show S₀.filter (fun p => p ∈ γ.plaqs) = γ.plaqs ∩ S₀ by ext p; simp [and_comm], hOdd]
  rw [hLHS] at hStokes
  obtain ⟨e, heJ, hUe⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hStokes]; decide)
  refine ⟨e, heJ, fun p hp ρ => ?_⟩
  have heBox := hUSupp e hUe ρ
  have haMem : a ρ ∈ γ.plaqs.image (fun q : PlaqZ4 => q.2 ρ) := Finset.min'_mem _ _
  have hbMem : b ρ ∈ γ.plaqs.image (fun q : PlaqZ4 => q.2 ρ) := Finset.max'_mem _ _
  rcases Finset.mem_image.mp haMem with ⟨pa, hpa, hpaEq⟩
  rcases Finset.mem_image.mp hbMem with ⟨pb, hpb, hpbEq⟩
  have hDistA := cubeConnected_coord_dist_le ρ γ.plaqs.card γ.plaqs rfl hpa (γ.connected pa hpa p hp)
  have hDistB := cubeConnected_coord_dist_le ρ γ.plaqs.card γ.plaqs rfl hp (γ.connected p hp pb hpb)
  omega

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
