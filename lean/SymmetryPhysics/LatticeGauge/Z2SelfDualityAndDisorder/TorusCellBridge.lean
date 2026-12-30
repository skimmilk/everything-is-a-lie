/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.TorusWilsonThooftDuality
import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.ColdBoxThooftDuality
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaTorusBC

/-!
# Isotropic 4-Torus `T⁴(L)` Cellular Bridge & Exact Correlator Identifications

Constructs exact equivalences between the cellular cochain complex `Cell (isoTorus L) k`
(`WegnerDuality4D`) and the concrete periodic 4-torus types `TorusLink4D L`, `TorusPlaq4D L`,
`TorusCube3 L` (`LatticeDLRAndLargeBetaBC`), intertwining `d₁` with `torusPlaqZ2` and `d₂` with
`torusCoboundary`, and derives exact finite-torus correlator identities:

1. `wilsonExpect_T4_eq_z2LocalTorusExpect`: exact identification of untwisted `wilsonExpect_T4`
   with `z2LocalTorusExpect L β (z2WilsonLoopObs (boundaryChainZ2 S₀).1)` for `4 ≤ L`.
2. `thooftExpect_T4_twistSum_eq_z2LocalTorusExpect`: exact identification of `H²`-twist-summed
   't Hooft disorder loops at `β` with `z2LocalTorusExpect` at `dualBeta β`.
3. `thooftExpect_T4_eq_polymerZR_ratio`: exact `torusCocyclePolymers L` polymer-ratio formula
   for untwisted `thooftExpect_T4` at `β > 0` (`2 ≤ L`).
4. `thooftExpect_T4_eq_im_symmDiff_ratio` & `thooftExpect_T4_twistSum_eq_closed_symmDiff_ratio`:
   exact `torusImPlaqs L` vs `torusClosedCocycles L` symmetric-difference ratios for untwisted
   and `H²`-twist-summed 't Hooft disorder loops on `T⁴(L)`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

noncomputable section

/-! ### 1. Isotropic 4-Torus Cell Equivalences and Coboundary Intertwining -/

/-- Isotropic 4-torus side-length vector `L ↦ (L, L, L, L)`. -/
abbrev isoTorus (L : ℕ) : Fin 4 → ℕ := fun _ => L

/-- Equivalence `Dir 1 ≃ Fin 4` sending `{μ}` to `μ`. -/
def dir1EquivFin4 : Dir 1 ≃ Fin 4 where
  toFun I := Classical.choose (Finset.card_eq_one.mp I.2)
  invFun μ := ⟨{μ}, Finset.card_singleton μ⟩
  left_inv I := Subtype.ext (Classical.choose_spec (Finset.card_eq_one.mp I.2)).symm
  right_inv μ := by
    have h := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton μ))
    exact Finset.singleton_injective h.symm

lemma dir1EquivFin4_symm_apply (μ : Fin 4) :
    dir1EquivFin4.symm μ = ⟨{μ}, Finset.card_singleton μ⟩ := rfl

/-- Equivalence `Dir 2 ≃ DirPair4` sending `{μ, ν}` (`μ < ν`) to `⟨(μ, ν), hlt⟩`. -/
def dir2EquivDirPair4 : Dir 2 ≃ DirPair4 where
  toFun I :=
    if (0 : Fin 4) ∈ I.1 ∧ (1 : Fin 4) ∈ I.1 then ⟨(0, 1), by decide⟩
    else if (0 : Fin 4) ∈ I.1 ∧ (2 : Fin 4) ∈ I.1 then ⟨(0, 2), by decide⟩
    else if (0 : Fin 4) ∈ I.1 ∧ (3 : Fin 4) ∈ I.1 then ⟨(0, 3), by decide⟩
    else if (1 : Fin 4) ∈ I.1 ∧ (2 : Fin 4) ∈ I.1 then ⟨(1, 2), by decide⟩
    else if (1 : Fin 4) ∈ I.1 ∧ (3 : Fin 4) ∈ I.1 then ⟨(1, 3), by decide⟩
    else ⟨(2, 3), by decide⟩
  invFun d := ⟨{d.1.1, d.1.2}, Finset.card_pair d.2.ne⟩
  left_inv I := by
    rcases I with ⟨S, hS⟩
    rcases Finset.card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
    refine Subtype.ext ?_
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (ext x; fin_cases x <;> simp)
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    refine Subtype.ext ?_
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

lemma dir2EquivDirPair4_symm_apply (d : DirPair4) :
    dir2EquivDirPair4.symm d = ⟨{d.1.1, d.1.2}, Finset.card_pair d.2.ne⟩ := rfl

/-- Equivalence `Dir 3 ≃ Fin 4` sending a 3-direction subset to its omitted coordinate axis. -/
def dir3EquivFin4 : Dir 3 ≃ Fin 4 where
  toFun I := dir1EquivFin4 (dirCompl (by decide : 3 + 1 = 4) I)
  invFun σ := ⟨({σ} : Finset (Fin 4))ᶜ, by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]⟩
  left_inv I := by
    refine Subtype.ext ?_
    have h1 : ({dir1EquivFin4 (dirCompl (by decide : 3 + 1 = 4) I)} : Finset (Fin 4)) = I.1ᶜ :=
      congrArg Subtype.val (dir1EquivFin4.symm_apply_apply (dirCompl (by decide : 3 + 1 = 4) I))
    dsimp only; rw [h1, compl_compl]
  right_inv σ := by
    have h1 : dirCompl (by decide : 3 + 1 = 4)
        ⟨({σ} : Finset (Fin 4))ᶜ, by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]⟩ =
        dir1EquivFin4.symm σ := Subtype.ext (by simp [dirCompl, dir1EquivFin4_symm_apply])
    dsimp only; rw [h1, dir1EquivFin4.apply_symm_apply]

/-- Canonical cell equivalences `Cell (isoTorus L) k ≃ TorusLink4D L / TorusPlaq4D L / TorusCube3 L`. -/
def cell1EquivTorusLink (L : ℕ) : Cell (isoTorus L) 1 ≃ TorusLink4D L :=
  Equiv.prodCongr dir1EquivFin4 (Equiv.refl _)

def cell2EquivTorusPlaq (L : ℕ) : Cell (isoTorus L) 2 ≃ TorusPlaq4D L :=
  Equiv.prodCongr dir2EquivDirPair4 (Equiv.refl _)

def cell3EquivTorusCube (L : ℕ) : Cell (isoTorus L) 3 ≃ TorusCube3 L :=
  Equiv.prodCongr dir3EquivFin4 (Equiv.refl _)

lemma cell1EquivTorusLink_apply (L : ℕ) (c : Cell (isoTorus L) 1) :
    cell1EquivTorusLink L c = (dir1EquivFin4 c.1, c.2) := rfl

lemma cell2EquivTorusPlaq_apply (L : ℕ) (c : Cell (isoTorus L) 2) :
    cell2EquivTorusPlaq L c = (dir2EquivDirPair4 c.1, c.2) := rfl

lemma cell2EquivTorusPlaq_symm (L : ℕ) (p : TorusPlaq4D L) :
    (cell2EquivTorusPlaq L).symm p = (dir2EquivDirPair4.symm p.1, p.2) := rfl

lemma cell3EquivTorusCube_symm (L : ℕ) (c : TorusCube3 L) :
    (cell3EquivTorusCube L).symm c = (dir3EquivFin4.symm c.1, c.2) := rfl

lemma add_stepVec_isoTorus (L : ℕ) (v : Vertex (isoTorus L)) (μ : Fin 4) :
    v + stepVec (isoTorus L) μ = torusStep L v μ := funext fun ρ => by
  by_cases h : ρ = μ
  · subst h; simp [stepVec, torusStep]
  · simp [stepVec, torusStep, h, Pi.single_eq_of_ne]

/-- Exact intertwining of `d₁` on `isoTorus L` with `torusPlaqZ2 L`. -/
lemma d1_eq_torusPlaqZ2 (L : ℕ) (U : TorusLink4D L → ZMod 2) (p : TorusPlaq4D L) :
    d1 (isoTorus L) (U ∘ cell1EquivTorusLink L) ((cell2EquivTorusPlaq L).symm p) =
      torusPlaqZ2 L U p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  simp only [d1, coboundary, cell2EquivTorusPlaq_symm, dir2EquivDirPair4_symm_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  rw [← Finset.sum_subset (s₁ := {μ, ν}) (Finset.subset_univ _) (fun α _ hα => by simp [hα])]
  rw [Finset.sum_pair hne, dif_pos (Finset.mem_insert_self μ {ν}),
      dif_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self ν))]
  have hEμ : (⟨({μ, ν} : Finset (Fin 4)).erase μ,
      card_erase_of_mem (Finset.card_pair hne) (Finset.mem_insert_self μ {ν})⟩ : Dir 1) =
      dir1EquivFin4.symm ν := Subtype.ext (by
    ext α; simp only [dir1EquivFin4_symm_apply, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ hne.symm, Or.inr h⟩⟩)
  have hEν : (⟨({μ, ν} : Finset (Fin 4)).erase ν,
      card_erase_of_mem (Finset.card_pair hne) (Finset.mem_insert_of_mem (Finset.mem_singleton_self ν))⟩ : Dir 1) =
      dir1EquivFin4.symm μ := Subtype.ext (by
    ext α; simp only [dir1EquivFin4_symm_apply, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hne, Or.inl h⟩⟩)
  rw [hEμ, hEν, add_stepVec_isoTorus, add_stepVec_isoTorus]
  simp only [cell1EquivTorusLink, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.apply_symm_apply]
  unfold torusPlaqZ2 torusPlaqEdge1 torusPlaqEdge2 torusPlaqEdge3 torusPlaqEdge4
  dsimp only; ring

/-- Exact intertwining of `d₂` on `isoTorus L` with `torusCoboundary L` (`2 ≤ L`). -/
lemma d2_eq_torusCoboundary {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ω : Finset (TorusPlaq4D L)) (c : TorusCube3 L) :
    d2 (isoTorus L) (fun q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0)
      ((cell3EquivTorusCube L).symm c) = torusCoboundary L ω c := by
  rcases c with ⟨σ, v⟩
  let f : TorusPlaq4D L → ZMod 2 := fun p => if p ∈ ω then 1 else 0
  have hStepNe : ∀ (α : Fin 4), torusStep L v α ≠ v := fun α hEq => by
    have hα := congrFun hEq α; simp only [torusStep, ↓reduceIte] at hα
    have h10 : (1 : ZMod L) = 0 := by simpa using hα
    have h1v : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
    rw [h10, ZMod.val_zero] at h1v; omega
  have hSix : ∀ {μ ν ρ : Fin 4} (h1 : μ < ν) (h2 : ν < ρ),
      let S : Finset (TorusPlaq4D L) := {(⟨(μ, ν), h1⟩, v), (⟨(μ, ν), h1⟩, torusStep L v ρ),
        (⟨(μ, ρ), lt_trans h1 h2⟩, v), (⟨(μ, ρ), lt_trans h1 h2⟩, torusStep L v ν),
        (⟨(ν, ρ), h2⟩, v), (⟨(ν, ρ), h2⟩, torusStep L v μ)}
      (∑ p ∈ S, f p) =
        f (⟨(μ, ν), h1⟩, torusStep L v ρ) + f (⟨(μ, ν), h1⟩, v) +
        (f (⟨(μ, ρ), lt_trans h1 h2⟩, torusStep L v ν) + f (⟨(μ, ρ), lt_trans h1 h2⟩, v)) +
        (f (⟨(ν, ρ), h2⟩, torusStep L v μ) + f (⟨(ν, ρ), h2⟩, v)) := fun {μ ν ρ} h1 h2 => by
    have hS : ∀ {a b : Fin 4} {hab : a < b} {d : Fin 4},
        ((⟨(a, b), hab⟩, v) : TorusPlaq4D L) ≠ (⟨(a, b), hab⟩, torusStep L v d) := fun hEq =>
      (hStepNe _).symm (congrArg Prod.snd hEq)
    have hD : ∀ {a b c d : Fin 4} {hab : a < b} {hcd : c < d} {u w : TorusSite4D L},
        (a, b) ≠ (c, d) → ((⟨(a, b), hab⟩, u) : TorusPlaq4D L) ≠ (⟨(c, d), hcd⟩, w) := fun h hEq =>
      h (congrArg (fun p : TorusPlaq4D L => p.1.1) hEq)
    have hne1 : (μ, ν) ≠ (μ, ρ) := fun h => ne_of_lt h2 (Prod.mk.inj h).2
    have hne2 : (μ, ν) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
    have hne3 : (μ, ρ) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hS, hD hne1, hD hne2, hD hne3, or_self, not_false_eq_true]
    ring
  have hRHS : torusCoboundary L ω (σ, v) =
      let μ := (cube3Dirs σ).1; let ν := (cube3Dirs σ).2.1; let ρ := (cube3Dirs σ).2.2
      let h := cube3Dirs_lt σ
      f (⟨(μ, ν), h.1⟩, torusStep L v ρ) + f (⟨(μ, ν), h.1⟩, v) +
      (f (⟨(μ, ρ), lt_trans h.1 h.2⟩, torusStep L v ν) + f (⟨(μ, ρ), lt_trans h.1 h.2⟩, v)) +
      (f (⟨(ν, ρ), h.2⟩, torusStep L v μ) + f (⟨(ν, ρ), h.2⟩, v)) := by
    unfold torusCoboundary torusCube3Faces
    exact hSix (cube3Dirs_lt σ).1 (cube3Dirs_lt σ).2
  rw [hRHS]
  have h01 : dir2EquivDirPair4 ⟨({0, 1} : Finset (Fin 4)), by decide⟩ = ⟨(0, 1), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have h02 : dir2EquivDirPair4 ⟨({0, 2} : Finset (Fin 4)), by decide⟩ = ⟨(0, 2), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have h03 : dir2EquivDirPair4 ⟨({0, 3} : Finset (Fin 4)), by decide⟩ = ⟨(0, 3), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have h12 : dir2EquivDirPair4 ⟨({1, 2} : Finset (Fin 4)), by decide⟩ = ⟨(1, 2), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have h13 : dir2EquivDirPair4 ⟨({1, 3} : Finset (Fin 4)), by decide⟩ = ⟨(1, 3), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have h23 : dir2EquivDirPair4 ⟨({2, 3} : Finset (Fin 4)), by decide⟩ = ⟨(2, 3), by decide⟩ := by
    simp [dir2EquivDirPair4]
  have hDir : ∀ (s t : Finset (Fin 4)) (hs : s.card = 2) (ht : t.card = 2),
      s = t → dir2EquivDirPair4 ⟨s, hs⟩ = dir2EquivDirPair4 ⟨t, ht⟩ :=
    fun _ _ _ _ h => congrArg dir2EquivDirPair4 (Subtype.ext h)
  have hF : (fun q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0) =
      fun q => f (cell2EquivTorusPlaq L q) := rfl
  rw [hF, cell3EquivTorusCube_symm]
  simp only [d2, coboundary, cell2EquivTorusPlaq_apply, dir3EquivFin4,
    Equiv.coe_fn_symm_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_four]
  fin_cases σ
  · simp only [cube3Dirs, Fin.zero_eta, Finset.mem_compl, Finset.mem_singleton, Fin.reduceEq,
      not_true_eq_false, not_false_eq_true, ↓reduceDIte, zero_add]
    simp_rw [add_stepVec_isoTorus]
    rw [hDir (({0} : Finset (Fin 4))ᶜ.erase 1) {2, 3} _ (by decide) (by decide),
        hDir (({0} : Finset (Fin 4))ᶜ.erase 2) {1, 3} _ (by decide) (by decide),
        hDir (({0} : Finset (Fin 4))ᶜ.erase 3) {1, 2} _ (by decide) (by decide), h23, h13, h12]; ring
  · simp only [cube3Dirs, Fin.mk_one, Finset.mem_compl, Finset.mem_singleton, Fin.reduceEq,
      not_true_eq_false, not_false_eq_true, ↓reduceDIte, add_zero]
    simp_rw [add_stepVec_isoTorus]
    rw [hDir (({1} : Finset (Fin 4))ᶜ.erase 0) {2, 3} _ (by decide) (by decide),
        hDir (({1} : Finset (Fin 4))ᶜ.erase 2) {0, 3} _ (by decide) (by decide),
        hDir (({1} : Finset (Fin 4))ᶜ.erase 3) {0, 2} _ (by decide) (by decide), h23, h03, h02]; ring
  · simp only [cube3Dirs, Fin.reduceFinMk, Finset.mem_compl, Finset.mem_singleton, Fin.reduceEq,
      not_true_eq_false, not_false_eq_true, ↓reduceDIte, add_zero]
    simp_rw [add_stepVec_isoTorus]
    rw [hDir (({2} : Finset (Fin 4))ᶜ.erase 0) {1, 3} _ (by decide) (by decide),
        hDir (({2} : Finset (Fin 4))ᶜ.erase 1) {0, 3} _ (by decide) (by decide),
        hDir (({2} : Finset (Fin 4))ᶜ.erase 3) {0, 1} _ (by decide) (by decide), h13, h03, h01]; ring
  · simp only [cube3Dirs, Fin.reduceFinMk, Finset.mem_compl, Finset.mem_singleton, Fin.reduceEq,
      not_true_eq_false, not_false_eq_true, ↓reduceDIte, add_zero]
    simp_rw [add_stepVec_isoTorus]
    rw [hDir (({3} : Finset (Fin 4))ᶜ.erase 0) {1, 2} _ (by decide) (by decide),
        hDir (({3} : Finset (Fin 4))ᶜ.erase 1) {0, 2} _ (by decide) (by decide),
        hDir (({3} : Finset (Fin 4))ᶜ.erase 2) {0, 1} _ (by decide) (by decide), h12, h02, h01]; ring

/-! ### 2. Exact Torus Correlator Identifications on `isoTorus L` -/

/-- Embedded spanning surface `S₀ : Finset PlaqZ4` as a 2-cochain on `T⁴(L)`. -/
def embSurfToTorus (L : ℕ) (S₀ : Finset PlaqZ4) : C2 (isoTorus L) :=
  fun q => if cell2EquivTorusPlaq L q ∈ S₀.image (embZ4PlaqToTorus L) then 1 else 0

/-- Support of a 2-cochain `C : C2 (isoTorus L)` in `TorusPlaq4D L`. -/
def cochain2Support {L : ℕ} [NeZero L] (C : C2 (isoTorus L)) : Finset (TorusPlaq4D L) :=
  Finset.univ.filter fun p : TorusPlaq4D L => C ((cell2EquivTorusPlaq L).symm p) = 1

lemma card_cochain2Support {L : ℕ} [NeZero L] (C : C2 (isoTorus L)) :
    (cochain2Support C).card = hammingWeight C := by
  unfold cochain2Support hammingWeight
  refine Finset.card_bij (fun p _ => (cell2EquivTorusPlaq L).symm p)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h => (cell2EquivTorusPlaq L).symm.injective h)
    (fun q hq => ⟨cell2EquivTorusPlaq L q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hq).2⟩, (cell2EquivTorusPlaq L).symm_apply_apply q⟩)

lemma cochain2Support_add {L : ℕ} [NeZero L] (C₁ C₂ : C2 (isoTorus L)) :
    cochain2Support (C₁ + C₂) = symmDiff (cochain2Support C₁) (cochain2Support C₂) := by
  ext p; simp only [cochain2Support, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
    true_and, Pi.add_apply]
  rcases z2_cases (C₁ ((cell2EquivTorusPlaq L).symm p)) with h1 | h1 <;>
    rcases z2_cases (C₂ ((cell2EquivTorusPlaq L).symm p)) with h2 | h2 <;>
    simp [h1, h2]

/-- Transport any sum over `LinearMap.ker (d2 (isoTorus L))` (with ANY `Fintype` instance)
to a sum over `torusClosedCocycles L` (`2 ≤ L`). -/
lemma sum_ker_d2_eq_sum_torusClosedCocycles {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (instF : Fintype (LinearMap.ker (d2 (isoTorus L))))
    (g : C2 (isoTorus L) → ℝ) :
    (@Finset.sum _ _ _ (@Finset.univ _ instF) fun C => g C.1) =
      ∑ ω ∈ torusClosedCocycles L, g (fun q => if cell2EquivTorusPlaq L q ∈ ω then 1 else 0) := by
  let toCoc : LinearMap.ker (d2 (isoTorus L)) → Finset (TorusPlaq4D L) := fun C => cochain2Support C.1
  have hRec : ∀ C : C2 (isoTorus L),
      (fun q => if cell2EquivTorusPlaq L q ∈ cochain2Support C then (1 : ZMod 2) else 0) = C := fun C =>
    funext fun q => by
      simp only [cochain2Support, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      rcases z2_cases (C q) with h | h <;> simp [h]
  refine Finset.sum_bij (fun C _ => toCoc C) ?_ ?_ ?_ ?_
  · intro C _
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun c => ?_⟩
    rw [← d2_eq_torusCoboundary hL, hRec C.1]
    exact congrFun (LinearMap.mem_ker.mp C.2) ((cell3EquivTorusCube L).symm c)
  · intro C₁ _ C₂ _ hEq
    exact Subtype.ext (by
      rw [← hRec C₁.1, ← hRec C₂.1]
      exact congrArg (fun ω q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0) hEq)
  · intro ω hω
    let C : C2 (isoTorus L) := fun q => if cell2EquivTorusPlaq L q ∈ ω then 1 else 0
    have hKer : C ∈ LinearMap.ker (d2 (isoTorus L)) := by
      rw [LinearMap.mem_ker]; ext c
      have hc := (Finset.mem_filter.mp hω).2 (cell3EquivTorusCube L c)
      rw [← d2_eq_torusCoboundary hL, Equiv.symm_apply_apply] at hc; exact hc
    refine ⟨⟨C, hKer⟩, @Finset.mem_univ _ instF _, ?_⟩
    ext p; simp [toCoc, cochain2Support, C]
  · intro C _; exact congrArg g (hRec C.1).symm

/-- Exact identification of `wilsonExpect_T4 (isoTorus L) β (d₁ᵀ (embSurfToTorus L S₀))` with
`z2LocalTorusExpect L β (z2WilsonLoopObs (boundaryChainZ2 S₀).1)` for `4 ≤ L`. -/
theorem wilsonExpect_T4_eq_z2LocalTorusExpect {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L))
    (β : ℝ) :
    wilsonExpect_T4 (isoTorus L) β (d1T (isoTorus L) (embSurfToTorus L S₀)) =
      z2LocalTorusExpect L β (z2WilsonLoopObs (boundaryChainZ2 S₀).1) := by
  set S₀_T : Finset (TorusPlaq4D L) := S₀.image (embZ4PlaqToTorus L)
  rw [z2LocalTorusExpect_eq_im_ratio hL hS₀Sub (fun e => (boundaryChainZ2_apply S₀ e).symm) β]
  unfold wilsonExpect_T4 Z_T4_Wilson Z_T4
  have hHalfNe : (1 / (2 : ℝ) ^ Fintype.card (Cell (isoTorus L) 1)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hHalfNe]
  let eCfg : C1 (isoTorus L) ≃ (TorusLink4D L → ZMod 2) :=
    Equiv.arrowCongr (cell1EquivTorusLink L) (Equiv.refl (ZMod 2))
  have hd1Eq : ∀ (U : TorusLink4D L → ZMod 2) (q : Cell (isoTorus L) 2),
      d1 (isoTorus L) (eCfg.symm U) q = torusPlaqZ2 L U (cell2EquivTorusPlaq L q) := fun U q => by
    have hEqU : eCfg.symm U = U ∘ cell1EquivTorusLink L := funext fun _ => rfl
    rw [hEqU]
    have := d1_eq_torusPlaqZ2 L U (cell2EquivTorusPlaq L q)
    simpa [Equiv.symm_apply_apply] using this
  have hBoltz : ∀ U : TorusLink4D L → ZMod 2,
      (∏ q : Cell (isoTorus L) 2, Real.exp (β * z2Spin (d1 (isoTorus L) (eCfg.symm U) q + (0 : C2 (isoTorus L)) q))) =
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card := fun U => by
    have h1 : ∀ q : Cell (isoTorus L) 2,
        Real.exp (β * z2Spin (d1 (isoTorus L) (eCfg.symm U) q + (0 : C2 (isoTorus L)) q)) =
        Real.exp β * (if cell2EquivTorusPlaq L q ∈ torusExcitedPlaqs L U then Real.exp (-2 * β) else 1) := fun q => by
      rw [Pi.zero_apply, add_zero, hd1Eq U q,
        (torusExcitedPlaqs_eq_iff L U (torusExcitedPlaqs L U)).mp rfl]
      by_cases hq : cell2EquivTorusPlaq L q ∈ torusExcitedPlaqs L U
      · simp only [hq, ↓reduceIte, z2Spin_one, ← Real.exp_add]; congr 1; ring
      · simp [hq, z2Spin_zero]
    rw [Finset.prod_congr rfl fun q _ => h1 q, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_congr (cell2EquivTorusPlaq L), ← Real.exp_nat_mul,
      mul_comm ((Fintype.card (TorusPlaq4D L) : ℕ) : ℝ) β]
    congr 1
    rw [Fintype.prod_equiv (cell2EquivTorusPlaq L) _ (fun p => if p ∈ torusExcitedPlaqs L U then Real.exp (-2 * β) else 1)
      (fun _ => rfl), Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hFilt : (Finset.univ.filter (· ∈ torusExcitedPlaqs L U)) = torusExcitedPlaqs L U := by ext p; simp
    rw [hFilt]
  have hDot : ∀ U : TorusLink4D L → ZMod 2,
      dot (isoTorus L) 1 (d1T (isoTorus L) (embSurfToTorus L S₀)) (eCfg.symm U) =
        ∑ _p ∈ torusExcitedPlaqs L U ∩ S₀_T, (1 : ZMod 2) := fun U => by
    rw [dot_comm, ← dot_coboundary]; unfold dot
    rw [Fintype.sum_equiv (cell2EquivTorusPlaq L) _
      (fun p => torusPlaqZ2 L U p * if p ∈ S₀_T then (1 : ZMod 2) else 0)
      (fun q => by rw [hd1Eq U q]; rfl)]
    have hEq : ∀ p : TorusPlaq4D L,
        torusPlaqZ2 L U p * (if p ∈ S₀_T then (1 : ZMod 2) else 0) =
        if p ∈ torusExcitedPlaqs L U ∩ S₀_T then 1 else 0 := fun p => by
      rw [(torusExcitedPlaqs_eq_iff L U (torusExcitedPlaqs L U)).mp rfl]
      by_cases h1 : p ∈ torusExcitedPlaqs L U <;> by_cases h2 : p ∈ S₀_T <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun p _ => hEq p, ← Finset.sum_filter]
    congr 1; ext p; simp
  set C : ℝ := ((torusGaugeKer L).card : ℝ) * Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ))
  have hCne : C ≠ 0 := ne_of_gt (mul_pos (Nat.cast_pos.mpr (torusGaugeKer_card_pos L)) (Real.exp_pos _))
  have hMapIm : ∀ U ∈ (Finset.univ : Finset (TorusLink4D L → ZMod 2)), torusExcitedPlaqs L U ∈ torusImPlaqs L :=
    fun U _ => Finset.mem_image.mpr ⟨U, Finset.mem_univ _, rfl⟩
  have hNum : (∑ a : C1 (isoTorus L),
      z2Spin (dot (isoTorus L) 1 (d1T (isoTorus L) (embSurfToTorus L S₀)) a) *
        ∏ p : Cell (isoTorus L) 2, Real.exp (β * z2Spin (d1 (isoTorus L) a p + (0 : C2 (isoTorus L)) p))) =
      C * ∑ ω ∈ torusImPlaqs L, z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card := by
    rw [Fintype.sum_equiv eCfg _
      (fun U => Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
        (z2Spin (∑ _p ∈ torusExcitedPlaqs L U ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card))
      (fun a => by
        have hEq := eCfg.symm_apply_apply a
        conv_lhs => rw [← hEq]
        rw [hDot, hBoltz]; ring)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := torusExcitedPlaqs L) hMapIm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ U ∈ Finset.univ.filter (fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω),
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (z2Spin (∑ _p ∈ torusExcitedPlaqs L U ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card) =
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) := fun U hU => by
      rw [(Finset.mem_filter.mp hU).2]
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, card_torusFiber L hω]; simp only [C]; ring
  have hDen : (∑ a : C1 (isoTorus L),
      ∏ p : Cell (isoTorus L) 2, Real.exp (β * z2Spin (d1 (isoTorus L) a p + (0 : C2 (isoTorus L)) p))) =
      C * ∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card := by
    rw [Fintype.sum_equiv eCfg _
      (fun U => Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) * (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card)
      (fun a => by conv_lhs => rw [← eCfg.symm_apply_apply a]; exact hBoltz _)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := torusExcitedPlaqs L) hMapIm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hF : ∀ U ∈ Finset.univ.filter (fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω),
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) * (Real.exp (-2 * β)) ^ (torusExcitedPlaqs L U).card =
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) * (Real.exp (-2 * β)) ^ ω.card := fun U hU => by
      rw [(Finset.mem_filter.mp hU).2]
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, card_torusFiber L hω]; simp only [C]; ring
  rw [hNum, hDen, mul_div_mul_left _ _ hCne]

/-- Exact identification of `H²`-twist-summed 't Hooft disorder loops on `T⁴(L)` at `β > 0`
with `z2LocalTorusExpect L (dualBeta β) (z2WilsonLoopObs (boundaryChainZ2 S₀).1)` (`4 ≤ L`). -/
theorem thooftExpect_T4_twistSum_eq_z2LocalTorusExpect {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L))
    {β : ℝ} (hβ : 0 < β) :
    thooftExpect_T4_twistSum (isoTorus L) β (hodge22 (isoTorus L) (embSurfToTorus L S₀)) =
      z2LocalTorusExpect L (dualBeta β) (z2WilsonLoopObs (boundaryChainZ2 S₀).1) := by
  have hD := wilsonExpect_T4_eq_thooft_twistSum (isoTorus L) (dualBeta_pos hβ) (embSurfToTorus L S₀)
  rw [dualBeta_involutive hβ] at hD
  rw [← hD, wilsonExpect_T4_eq_z2LocalTorusExpect hL hS₀Sub (dualBeta β)]

/-- Exact `torusCocyclePolymers L` polymer-ratio formula for untwisted `thooftExpect_T4` (`2 ≤ L`, `β > 0`). -/
theorem thooftExpect_T4_eq_polymerZR_ratio {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (S₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 < β) :
    let S₀_T : Finset (TorusPlaq4D L) := S₀.image (embZ4PlaqToTorus L)
    thooftExpect_T4 (isoTorus L) β (hodge22 (isoTorus L) (embSurfToTorus L S₀)) =
      polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T (dualBeta β)) (torusCocyclePolymers L) /
      polymerZR (incompatTorusCube L) (torusLowTempActivity (dualBeta β)) (torusCocyclePolymers L) := by
  intro S₀_T
  rw [thooftExpect_T4_eq_dual_cocycle_ratio (isoTorus L) hβ (embSurfToTorus L S₀)]
  rw [sum_ker_d2_eq_sum_torusClosedCocycles hL _ (fun C =>
        z2Spin (dot (isoTorus L) 2 (embSurfToTorus L S₀) C) *
          (Real.exp (-2 * dualBeta β)) ^ hammingWeight C),
      sum_ker_d2_eq_sum_torusClosedCocycles hL _ (fun C =>
        (Real.exp (-2 * dualBeta β)) ^ hammingWeight C)]
  have hNum : (∑ ω ∈ torusClosedCocycles L,
      z2Spin (dot (isoTorus L) 2 (embSurfToTorus L S₀) (fun q => if cell2EquivTorusPlaq L q ∈ ω then 1 else 0)) *
        (Real.exp (-2 * dualBeta β)) ^ hammingWeight (fun q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0)) =
      ∑ ω ∈ torusClosedCocycles L,
        z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * dualBeta β)) ^ ω.card := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hHW : hammingWeight (fun q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0) = ω.card := by
      rw [← card_cochain2Support]; congr 1; ext p; simp [cochain2Support]
    have hDot : dot (isoTorus L) 2 (embSurfToTorus L S₀) (fun q => if cell2EquivTorusPlaq L q ∈ ω then 1 else 0) =
        ∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2) := by
      unfold dot embSurfToTorus
      rw [Fintype.sum_equiv (cell2EquivTorusPlaq L) _
        (fun p => (if p ∈ S₀_T then (1 : ZMod 2) else 0) * (if p ∈ ω then 1 else 0)) (fun _ => rfl)]
      have hInd : ∀ p : TorusPlaq4D L,
          (if p ∈ S₀_T then (1 : ZMod 2) else 0) * (if p ∈ ω then 1 else 0) =
          if p ∈ ω ∩ S₀_T then 1 else 0 := fun p => by
        by_cases h1 : p ∈ ω <;> by_cases h2 : p ∈ S₀_T <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun p _ => hInd p, ← Finset.sum_filter]
      congr 1; ext p; simp
    rw [hHW, hDot]
  have hDen : (∑ ω ∈ torusClosedCocycles L,
      (Real.exp (-2 * dualBeta β)) ^ hammingWeight (fun q => if cell2EquivTorusPlaq L q ∈ ω then (1 : ZMod 2) else 0)) =
      ∑ ω ∈ torusClosedCocycles L, (Real.exp (-2 * dualBeta β)) ^ ω.card :=
    Finset.sum_congr rfl fun ω _ => by
      congr 1; rw [← card_cochain2Support]; congr 1; ext p; simp [cochain2Support]
  rw [hNum, hDen]
  rw [torusClosedCocycles_sum_eq_polymerZR L
      (fun ω => z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * dualBeta β)) ^ ω.card)
      (by simp [z2Spin_zero])
      (fun A B hAB => by
        have hDI : Disjoint (A ∩ S₀_T) (B ∩ S₀_T) := Finset.disjoint_left.mpr fun p h1 h2 =>
          Finset.disjoint_left.mp hAB (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
        rw [Finset.union_inter_distrib_right, Finset.sum_union hDI, z2Spin_add,
          Finset.card_union_of_disjoint hAB, pow_add]; ring),
    torusClosedCocycles_sum_eq_polymerZR L
      (fun ω => (Real.exp (-2 * dualBeta β)) ^ ω.card)
      (by simp)
      (fun A B hAB => by rw [Finset.card_union_of_disjoint hAB, pow_add])]
  rfl

/-- Exact `torusImPlaqs L` symmetric-difference ratio for untwisted `thooftExpect_T4` on `T⁴(L)`. -/
theorem thooftExpect_T4_eq_im_symmDiff_ratio {L : ℕ} [NeZero L] (β : ℝ) (D : C2 (isoTorus L)) :
    thooftExpect_T4 (isoTorus L) β D =
      (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ (symmDiff ω (cochain2Support D)).card) /
      (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card) := by
  set D_T := cochain2Support D
  unfold thooftExpect_T4 Z_T4
  have hHalfNe : (1 / (2 : ℝ) ^ Fintype.card (Cell (isoTorus L) 1)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hHalfNe]
  let eCfg : C1 (isoTorus L) ≃ (TorusLink4D L → ZMod 2) :=
    Equiv.arrowCongr (cell1EquivTorusLink L) (Equiv.refl (ZMod 2))
  have hd1Eq : ∀ (U : TorusLink4D L → ZMod 2) (q : Cell (isoTorus L) 2),
      d1 (isoTorus L) (eCfg.symm U) q = torusPlaqZ2 L U (cell2EquivTorusPlaq L q) := fun U q => by
    have hEqU : eCfg.symm U = U ∘ cell1EquivTorusLink L := funext fun _ => rfl
    rw [hEqU]
    have := d1_eq_torusPlaqZ2 L U (cell2EquivTorusPlaq L q)
    simpa [Equiv.symm_apply_apply] using this
  have hBoltz : ∀ (U : TorusLink4D L → ZMod 2) (F : C2 (isoTorus L)),
      (∏ q : Cell (isoTorus L) 2, Real.exp (β * z2Spin (d1 (isoTorus L) (eCfg.symm U) q + F q))) =
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (Real.exp (-2 * β)) ^ (symmDiff (torusExcitedPlaqs L U) (cochain2Support F)).card := fun U F => by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h1 : ∀ q : Cell (isoTorus L) 2,
        Real.exp (β * z2Spin (d1 (isoTorus L) (eCfg.symm U) q + F q)) =
        Real.exp β * (if cell2EquivTorusPlaq L q ∈ symmDiff (torusExcitedPlaqs L U) (cochain2Support F)
          then Real.exp (-2 * β) else 1) := fun q => by
      rw [hd1Eq U q, (torusExcitedPlaqs_eq_iff L U (torusExcitedPlaqs L U)).mp rfl]
      have hFq : F q = if cell2EquivTorusPlaq L q ∈ cochain2Support F then 1 else 0 := by
        simp only [cochain2Support, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rcases z2_cases (F q) with h | h <;> simp [h]
      rw [hFq]
      by_cases hA : cell2EquivTorusPlaq L q ∈ torusExcitedPlaqs L U <;>
        by_cases hB : cell2EquivTorusPlaq L q ∈ cochain2Support F <;>
        simp [Finset.mem_symmDiff, hA, hB, h11, z2Spin, ← Real.exp_add]
      all_goals ring
    rw [Finset.prod_congr rfl fun q _ => h1 q, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_congr (cell2EquivTorusPlaq L), ← Real.exp_nat_mul,
      mul_comm ((Fintype.card (TorusPlaq4D L) : ℕ) : ℝ) β]
    congr 1
    rw [Fintype.prod_equiv (cell2EquivTorusPlaq L) _
      (fun p => if p ∈ symmDiff (torusExcitedPlaqs L U) (cochain2Support F) then Real.exp (-2 * β) else 1)
      (fun _ => rfl), Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hFilt : (Finset.univ.filter (· ∈ symmDiff (torusExcitedPlaqs L U) (cochain2Support F))) =
        symmDiff (torusExcitedPlaqs L U) (cochain2Support F) := by ext p; simp
    rw [hFilt]
  set C : ℝ := ((torusGaugeKer L).card : ℝ) * Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ))
  have hCne : C ≠ 0 := ne_of_gt (mul_pos (Nat.cast_pos.mpr (torusGaugeKer_card_pos L)) (Real.exp_pos _))
  have hMapIm : ∀ U ∈ (Finset.univ : Finset (TorusLink4D L → ZMod 2)), torusExcitedPlaqs L U ∈ torusImPlaqs L :=
    fun U _ => Finset.mem_image.mpr ⟨U, Finset.mem_univ _, rfl⟩
  have hSum : ∀ F : C2 (isoTorus L),
      (∑ a : C1 (isoTorus L), ∏ q : Cell (isoTorus L) 2, Real.exp (β * z2Spin (d1 (isoTorus L) a q + F q))) =
      C * ∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ (symmDiff ω (cochain2Support F)).card := fun F => by
    rw [Fintype.sum_equiv eCfg _
      (fun U => Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
        (Real.exp (-2 * β)) ^ (symmDiff (torusExcitedPlaqs L U) (cochain2Support F)).card)
      (fun a => by conv_lhs => rw [← eCfg.symm_apply_apply a]; exact hBoltz _ F)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := torusExcitedPlaqs L) hMapIm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hEq : ∀ U ∈ Finset.univ.filter (fun U : TorusLink4D L → ZMod 2 => torusExcitedPlaqs L U = ω),
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (Real.exp (-2 * β)) ^ (symmDiff (torusExcitedPlaqs L U) (cochain2Support F)).card =
        Real.exp (β * (Fintype.card (TorusPlaq4D L) : ℝ)) *
          (Real.exp (-2 * β)) ^ (symmDiff ω (cochain2Support F)).card := fun U hU => by
      rw [(Finset.mem_filter.mp hU).2]
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, card_torusFiber L hω]; simp only [C]; ring
  rw [hSum D, hSum 0, mul_div_mul_left _ _ hCne]
  congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
  have hS0 : symmDiff ω (cochain2Support (0 : C2 (isoTorus L))) = ω := by
    ext p; simp [cochain2Support, Finset.mem_symmDiff]
  rw [hS0]

/-- Exact `torusClosedCocycles L` symmetric-difference ratio for `H²`-twist-summed 't Hooft
disorder loops on `T⁴(L)` (`2 ≤ L`, `β > 0`). -/
theorem thooftExpect_T4_twistSum_eq_closed_symmDiff_ratio {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 (isoTorus L)) :
    thooftExpect_T4_twistSum (isoTorus L) β (hodge22 (isoTorus L) S₀) =
      (∑ ω ∈ torusClosedCocycles L,
        (Real.exp (-2 * β)) ^ (symmDiff ω (cochain2Support (hodge22 (isoTorus L) S₀))).card) /
      (∑ ω ∈ torusClosedCocycles L, (Real.exp (-2 * β)) ^ ω.card) := by
  have hD := wilsonExpect_T4_eq_thooft_twistSum (isoTorus L) (dualBeta_pos hβ) S₀
  rw [dualBeta_involutive hβ] at hD
  rw [← hD]; unfold wilsonExpect_T4
  rw [← Z_T4_WilsonSurf_zero_bg, Z_T4_WilsonSurf_dual_cocycle_expansion, Z_T4_dual_cocycle_expansion]
  have hcNe : (Real.cosh (dualBeta β)) ^ Fintype.card (Cell (isoTorus L) 2) ≠ 0 :=
    pow_ne_zero _ (Real.cosh_pos _).ne'
  rw [mul_div_mul_left _ _ hcNe, tanh_dualBeta hβ]
  have hZ0 : ∀ C : LinearMap.ker (d2 (isoTorus L)),
      dot (isoTorus L) 2 (hodge22 (isoTorus L) C.1) 0 = 0 := fun _ => by simp [dot]
  simp_rw [hZ0, z2Spin_zero, one_mul]
  rw [sum_ker_d2_eq_sum_torusClosedCocycles hL _ (fun C =>
        (Real.exp (-2 * β)) ^ hammingWeight (hodge22 (isoTorus L) S₀ + C)),
      sum_ker_d2_eq_sum_torusClosedCocycles hL _ (fun C =>
        (Real.exp (-2 * β)) ^ hammingWeight C)]
  congr 1
  · refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    rw [← card_cochain2Support, cochain2Support_add, symmDiff_comm]
    congr 2; ext p; simp [cochain2Support]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; rw [← card_cochain2Support]; congr 1; ext p; simp [cochain2Support]

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
