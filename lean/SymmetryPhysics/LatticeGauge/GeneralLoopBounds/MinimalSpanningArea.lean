/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.PrismHomotopy

/-!
# Discrete Minimal Spanning-Surface Area on `ℤ⁴` & Box-to-Global Transfer

Defines the global `ℤ⁴` minimal spanning-surface areas `minSpanAreaZ2` (mod-2 plaquette cardinality)
and `minSpanAreaZ4` (integer 2-current `ℓ¹` area with multiplicity), and relates finite-box spanning
surfaces directly to the global `ℤ⁴` minimum:

1. **Global Minimal Spanning-Surface Areas (`minSpanAreaZ2`, `minSpanAreaZ4`):**
   Well-defined and attained via `PrismHomotopy`, with length bounds
   `J.1.support.card ≤ 4 * minSpanAreaZ2 J` and `l1NormCurrent J.1 ≤ 4 * minSpanAreaZ4 J`.
2. **Finite-Box to `ℤ⁴` Spanning-Surface Bridge (`minSpanAreaZ2_le_box_surface`,
   `minSpanAreaZ4_le_box_surface`, `exists_box_surface_of_currentInBox`):**
   Every finite-box spanning surface embeds into a global `ℤ⁴` spanning surface of identical area,
   and every box-supported closed current bounds an integer 2-cochain inside that box.
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. `ℓ¹` Norms, Minimal Spanning-Surface Areas & Basic Properties -/

/-- Discrete `ℓ¹` length `‖J‖₁ = ∑_e |J(e)|` of an integer 1-current on `ℤ⁴`. -/
def l1NormCurrent (J : CurrentZ4) : ℕ :=
  ∑ e ∈ J.support, (J e).natAbs

/-- Discrete `ℓ¹` area `∑_p |S(p)|` (total plaquette area with multiplicity) of an integer 2-current. -/
def l1AreaCurrent2 (S : Current2Z4) : ℕ :=
  ∑ p ∈ S.support, (S p).natAbs

lemma l1NormCurrent_zero : l1NormCurrent 0 = 0 := by simp [l1NormCurrent]

lemma l1NormCurrent_neg (J : CurrentZ4) : l1NormCurrent (-J) = l1NormCurrent J := by
  unfold l1NormCurrent; rw [Finsupp.support_neg]
  exact Finset.sum_congr rfl fun e _ => by simp

lemma l1NormCurrent_zsmul (q : ℤ) (J : CurrentZ4) :
    l1NormCurrent (q • J) = q.natAbs * l1NormCurrent J := by
  by_cases hq : q = 0
  · subst hq; simp [l1NormCurrent]
  · unfold l1NormCurrent
    have hSupp : (q • J).support = J.support := by
      ext e; simp [Finsupp.mem_support_iff, hq]
    rw [hSupp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp [Int.natAbs_mul]

lemma l1NormCurrent_plaqCurrentRaw (p : PlaqZ4) : l1NormCurrent (plaqCurrentRaw p) = 4 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hD : ∀ {a b : Fin 4} {u w : SiteZ4}, a ≠ b → (a, u) ≠ (b, w) := fun h hEq => h (congrArg Prod.fst hEq)
  have h13 : (μ, v) ≠ (μ, stepZ4 v ν) := fun h => (stepZ4_ne_self v ν).symm (congrArg Prod.snd h)
  have h24 : (ν, stepZ4 v μ) ≠ (ν, v) := fun h => stepZ4_ne_self v μ (congrArg Prod.snd h)
  let e1 : LinkZ4 := (μ, v); let e2 : LinkZ4 := (ν, stepZ4 v μ)
  let e3 : LinkZ4 := (μ, stepZ4 v ν); let e4 : LinkZ4 := (ν, v)
  have hSupp : (plaqCurrentRaw (⟨(μ, ν), hlt⟩, v)).support = {e1, e2, e3, e4} := by
    ext e; simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
      plaqCurrentRaw, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, e1, e2, e3, e4]
    by_cases h1 : e = (μ, v); · subst h1; simp [hne, hne.symm, stepZ4_ne_self]
    · by_cases h2 : e = (ν, stepZ4 v μ); · subst h2; simp [hne, hne.symm, (stepZ4_ne_self v μ).symm]
      · by_cases h3 : e = (μ, stepZ4 v ν); · subst h3; simp [hne, hne.symm, (stepZ4_ne_self v ν).symm]
        · by_cases h4 : e = (ν, v); · subst h4; simp [hne, hne.symm, stepZ4_ne_self]
          · simp [eq_comm, h1, h2, h3, h4]
  unfold l1NormCurrent; rw [hSupp]
  rw [Finset.sum_insert (by simp [e1, e2, e3, e4, hD hne, h13]),
      Finset.sum_insert (by simp [e2, e3, e4, hD hne.symm, h24]),
      Finset.sum_insert (by simp [e3, e4, hD hne]), Finset.sum_singleton]
  simp [plaqCurrentRaw, e1, e2, e3, e4, hD hne, hD hne.symm, h13, h13.symm, h24, h24.symm]

lemma l1NormCurrent_boundaryCurrent2Z4_le (S : Current2Z4) :
    l1NormCurrent (boundaryCurrent2Z4 S) ≤ 4 * l1AreaCurrent2 S := by
  have hTri : ∀ (a b : CurrentZ4), l1NormCurrent (a + b) ≤ l1NormCurrent a + l1NormCurrent b := fun a b => by
    unfold l1NormCurrent
    have h1 : ∑ e ∈ (a + b).support, (a e + b e).natAbs ≤ ∑ e ∈ a.support ∪ b.support, ((a e).natAbs + (b e).natAbs) :=
      (Finset.sum_le_sum_of_subset Finsupp.support_add).trans (Finset.sum_le_sum fun e _ => Int.natAbs_add_le _ _)
    rw [Finset.sum_add_distrib,
      ← Finset.sum_subset Finset.subset_union_left (fun e _ he => by simp [Finsupp.notMem_support_iff.mp he]),
      ← Finset.sum_subset Finset.subset_union_right (fun e _ he => by simp [Finsupp.notMem_support_iff.mp he])] at h1
    exact h1
  induction S using Finsupp.induction with
  | zero => simp [l1NormCurrent, l1AreaCurrent2]
  | single_add p c f hp hc ih =>
    have hArea : l1AreaCurrent2 (Finsupp.single p c + f) = c.natAbs + l1AreaCurrent2 f := by
      unfold l1AreaCurrent2; rw [Finsupp.support_single_add hp hc, Finset.sum_cons]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hp, add_zero]
      congr 1; exact Finset.sum_congr rfl fun q hq => by
        rw [Finsupp.single_eq_of_ne (by rintro rfl; exact hp hq), zero_add]
    rw [map_add, boundaryCurrent2Z4_single, hArea]
    have hS : l1NormCurrent (c • plaqCurrentRaw p) = c.natAbs * 4 := by
      rw [l1NormCurrent_zsmul, l1NormCurrent_plaqCurrentRaw]
    have hT := hTri (c • plaqCurrentRaw p) (boundaryCurrent2Z4 f); omega

lemma card_support_le_four_mul_card_of_boundaryZ4 {J : ChainZ2Z4} {S : Finset PlaqZ4}
    (hB : ∀ e : LinkZ4, boundaryZ4 S e = J e) : J.support.card ≤ 4 * S.card := by
  have hSub : J.support ⊆ S.biUnion plaqEdgesZ4 := fun e he => by
    have hne : boundaryZ4 S e ≠ 0 := by rw [hB e]; exact Finsupp.mem_support_iff.mp he
    by_contra hNot; apply hne; unfold boundaryZ4
    exact Finset.sum_eq_zero fun p hp => by
      simp [show e ∉ plaqEdgesZ4 p from fun hpe => hNot (Finset.mem_biUnion.mpr ⟨p, hp, hpe⟩)]
  calc J.support.card ≤ (S.biUnion plaqEdgesZ4).card := Finset.card_le_card hSub
    _ ≤ ∑ p ∈ S, (plaqEdgesZ4 p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, 4 := Finset.sum_le_sum fun p _ => by
        rcases p with ⟨⟨⟨μ, ν⟩, _⟩, v⟩; unfold plaqEdgesZ4
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    _ = 4 * S.card := by simp [mul_comm]

/-- Global `ℤ⁴` discrete minimal spanning-surface area for a closed mod-2 1-chain `J : ClosedChainZ2`:
the minimum cardinality `S.card` over all finite plaquette sets `S : Finset PlaqZ4` with `∂S = J`. -/
def minSpanAreaZ2 (J : ClosedChainZ2) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, ∃ S : Finset PlaqZ4, (∀ e, boundaryZ4 S e = J.1 e) ∧ S.card = n from
    let ⟨S, hS⟩ := exists_spanning_surface_Z2 J; ⟨S.card, S, hS, rfl⟩)

lemma exists_min_spanning_surface_Z2 (J : ClosedChainZ2) :
    ∃ S : Finset PlaqZ4, (∀ e : LinkZ4, boundaryZ4 S e = J.1 e) ∧ S.card = minSpanAreaZ2 J := by
  classical exact Nat.find_spec (show ∃ n : ℕ, ∃ S : Finset PlaqZ4, (∀ e, boundaryZ4 S e = J.1 e) ∧ S.card = n from
    let ⟨S, hS⟩ := exists_spanning_surface_Z2 J; ⟨S.card, S, hS, rfl⟩)

lemma minSpanAreaZ2_le {J : ClosedChainZ2} {S : Finset PlaqZ4} (hS : ∀ e, boundaryZ4 S e = J.1 e) :
    minSpanAreaZ2 J ≤ S.card := by
  classical exact Nat.find_min' _ ⟨S, hS, rfl⟩

lemma minSpanAreaZ2_zero : minSpanAreaZ2 0 = 0 :=
  Nat.eq_zero_of_le_zero (minSpanAreaZ2_le (S := ∅) fun _ => by simp [boundaryZ4])

lemma minSpanAreaZ2_pos_of_ne_zero {J : ClosedChainZ2} (hJ : J ≠ 0) : 1 ≤ minSpanAreaZ2 J := by
  by_contra h; push Not at h
  obtain ⟨S, hS, hCard⟩ := exists_min_spanning_surface_Z2 J
  have hEmp : S = ∅ := Finset.card_eq_zero.mp (by omega)
  apply hJ; apply Subtype.ext; ext e; rw [← hS e, hEmp]; simp [boundaryZ4]

lemma card_support_le_four_mul_minSpanAreaZ2 (J : ClosedChainZ2) :
    J.1.support.card ≤ 4 * minSpanAreaZ2 J := by
  obtain ⟨S, hS, hCard⟩ := exists_min_spanning_surface_Z2 J
  rw [← hCard]; exact card_support_le_four_mul_card_of_boundaryZ4 hS

/-- Global `ℤ⁴` discrete minimal spanning-surface `ℓ¹` area (with multiplicity) for a closed integer
1-current `J : ClosedCurrentZ4`: the minimum of `∑_p |S(p)|` over all finitely supported
`S : Current2Z4` with `boundaryCurrent2Z4 S = J.1`. -/
def minSpanAreaZ4 (J : ClosedCurrentZ4) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, ∃ S : Current2Z4, boundaryCurrent2Z4 S = J.1 ∧ l1AreaCurrent2 S = n from
    let ⟨S, hS⟩ := exists_spanning_current2_Z4 J; ⟨l1AreaCurrent2 S, S, hS, rfl⟩)

lemma exists_min_spanning_current2_Z4 (J : ClosedCurrentZ4) :
    ∃ S : Current2Z4, boundaryCurrent2Z4 S = J.1 ∧ l1AreaCurrent2 S = minSpanAreaZ4 J := by
  classical exact Nat.find_spec (show ∃ n : ℕ, ∃ S : Current2Z4, boundaryCurrent2Z4 S = J.1 ∧ l1AreaCurrent2 S = n from
    let ⟨S, hS⟩ := exists_spanning_current2_Z4 J; ⟨l1AreaCurrent2 S, S, hS, rfl⟩)

lemma minSpanAreaZ4_le {J : ClosedCurrentZ4} {S : Current2Z4} (hS : boundaryCurrent2Z4 S = J.1) :
    minSpanAreaZ4 J ≤ l1AreaCurrent2 S := by
  classical exact Nat.find_min' _ ⟨S, hS, rfl⟩

lemma minSpanAreaZ4_zero : minSpanAreaZ4 0 = 0 :=
  Nat.eq_zero_of_le_zero (minSpanAreaZ4_le (S := 0) (map_zero _))

lemma minSpanAreaZ4_pos_of_ne_zero {J : ClosedCurrentZ4} (hJ : J ≠ 0) : 1 ≤ minSpanAreaZ4 J := by
  by_contra h; push Not at h
  obtain ⟨S, hS, hArea⟩ := exists_min_spanning_current2_Z4 J
  have hS0 : S = 0 := by
    ext p; by_contra hne
    have hp : p ∈ S.support := Finsupp.mem_support_iff.mpr hne
    have hPos : 0 < (S p).natAbs := Int.natAbs_pos.mpr hne
    have hLe : (S p).natAbs ≤ l1AreaCurrent2 S := Finset.single_le_sum (f := fun q => (S q).natAbs) (fun _ _ => Nat.zero_le _) hp
    omega
  apply hJ; apply Subtype.ext; rw [← hS, hS0, map_zero]; rfl

lemma l1NormCurrent_le_four_mul_minSpanAreaZ4 (J : ClosedCurrentZ4) :
    l1NormCurrent J.1 ≤ 4 * minSpanAreaZ4 J := by
  obtain ⟨S, hS, hArea⟩ := exists_min_spanning_current2_Z4 J
  rw [← hArea, ← hS]; exact l1NormCurrent_boundaryCurrent2Z4_le S

lemma card_support_le_l1NormCurrent (J : CurrentZ4) : J.support.card ≤ l1NormCurrent J := by
  unfold l1NormCurrent
  calc J.support.card = ∑ _e ∈ J.support, 1 := by simp
    _ ≤ ∑ e ∈ J.support, (J e).natAbs := Finset.sum_le_sum fun e he =>
        Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp he)

/-! ### 2. Finite-Box to Global `ℤ⁴` Spanning-Surface Bridge -/

/-- Canonical embedding of a `U(1)` box 2-cell `p : BoxCell L 2` into `PlaqZ4` at offset `lo`. -/
def embedBoxCell2 (lo : SiteZ4) {L : Fin 4 → ℕ} (p : BoxCell L 2) : PlaqZ4 :=
  let a := p.1.1.1.min' (Finset.card_pos.mp (by rw [p.1.1.2]; omega))
  let b := p.1.1.1.max' (Finset.card_pos.mp (by rw [p.1.1.2]; omega))
  have hlt : a < b := by
    by_contra h; push Not at h
    have hab : a = b := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) h
    have hSub : p.1.1.1 ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (le_antisymm
      (hab ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx))
    have hCard := Finset.card_le_card hSub
    rw [p.1.1.2, Finset.card_singleton] at hCard; omega
  (⟨(a, b), hlt⟩, fun σ => lo σ + (p.1.2 σ).val)

lemma embedBoxCell2_dir_eq (lo : SiteZ4) {L : Fin 4 → ℕ} (p : BoxCell L 2) :
    ({(embedBoxCell2 lo p).1.1.1, (embedBoxCell2 lo p).1.1.2} : Finset (Fin 4)) = p.1.1.1 := by
  have hNe : p.1.1.1.Nonempty := Finset.card_pos.mp (by rw [p.1.1.2]; omega)
  set a := (embedBoxCell2 lo p).1.1.1; set b := (embedBoxCell2 lo p).1.1.2
  have ha : a ∈ p.1.1.1 := Finset.min'_mem p.1.1.1 hNe
  have hb : b ∈ p.1.1.1 := Finset.max'_mem p.1.1.1 hNe
  have hSub : ({a, b} : Finset (Fin 4)) ⊆ p.1.1.1 := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact ha; exact (Finset.mem_singleton.mp hx') ▸ hb
  have hne : a ≠ b := ne_of_lt (embedBoxCell2 lo p).1.2
  exact Finset.eq_of_subset_of_card_le hSub (by rw [p.1.1.2, Finset.card_pair hne])

lemma embedBoxCell2_injective (lo : SiteZ4) {L : Fin 4 → ℕ} :
    Function.Injective (embedBoxCell2 lo (L := L)) := fun p₁ p₂ hEq => by
  have hDir : p₁.1.1.1 = p₂.1.1.1 := by
    rw [← embedBoxCell2_dir_eq lo p₁, ← embedBoxCell2_dir_eq lo p₂, hEq]
  refine boxCell_ext hDir fun ρ => ?_
  have hv := congrFun (congrArg Prod.snd hEq) ρ
  dsimp only [embedBoxCell2] at hv; omega

/-- Lift a finite-box integer 2-cochain `m : BCochain ℤ L 2` to an ambient `Current2Z4`. -/
def liftBox2ToCurrent2 (lo : SiteZ4) {L : Fin 4 → ℕ} (m : BCochain ℤ L 2) : Current2Z4 :=
  ∑ p : BoxCell L 2, Finsupp.single (embedBoxCell2 lo p) (m p)

lemma l1AreaCurrent2_liftBox2 (lo : SiteZ4) {L : Fin 4 → ℕ} (m : BCochain ℤ L 2) :
    l1AreaCurrent2 (liftBox2ToCurrent2 lo m) = ∑ p : BoxCell L 2, (m p).natAbs := by
  have hEval : ∀ p : BoxCell L 2, liftBox2ToCurrent2 lo m (embedBoxCell2 lo p) = m p := fun p => by
    unfold liftBox2ToCurrent2; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; exact Finsupp.single_eq_of_ne (fun h => hqp (embedBoxCell2_injective lo h.symm))
    · intro h; exact absurd (Finset.mem_univ p) h
  unfold l1AreaCurrent2
  have hSub : (liftBox2ToCurrent2 lo m).support ⊆ Finset.univ.image (embedBoxCell2 lo) := fun q hq => by
    have hne := Finsupp.mem_support_iff.mp hq
    unfold liftBox2ToCurrent2 at hne; rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.single_apply] at hp
    have heq : embedBoxCell2 lo p = q := by by_contra h; exact hp (if_neg h)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, heq⟩
  rw [Finset.sum_subset hSub (fun q _ hq => by simp [Finsupp.notMem_support_iff.mp hq]),
    Finset.sum_image (fun _ _ _ _ h => embedBoxCell2_injective lo h)]
  exact Finset.sum_congr rfl fun p _ => by rw [hEval p]

lemma boundaryCurrent2Z4_single_boxCell (lo : SiteZ4) {L : Fin 4 → ℕ} (p : BoxCell L 2) (c : BoxCell L 1) :
    plaqCurrentRaw (embedBoxCell2 lo p) (embedBoxCell1 lo c) =
      bdAdj ℤ L 1 (Pi.single p 1) c := by
  set a := (embedBoxCell2 lo p).1.1.1; set b := (embedBoxCell2 lo p).1.1.2
  have hlt : a < b := (embedBoxCell2 lo p).1.2
  have hDirP : p.1.1.1 = {a, b} := (embedBoxCell2_dir_eq lo p).symm
  have hV : ∀ ρ : Fin 4, (embedBoxCell2 lo p).2 ρ = lo ρ + (p.1.2 ρ).val := fun _ => rfl
  set μ := dir1Equiv.symm c.1.1
  have hDirC : c.1.1.1 = {μ} := (congrArg Subtype.val (dir1Equiv.apply_symm_apply c.1.1)).symm
  have hSignA : orientSign a ({a, b} : Finset (Fin 4)) = 1 := by
    unfold orientSign
    have hF : ({a, b} : Finset (Fin 4)).filter (fun ρ => ρ < a) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ => by
        rcases Finset.mem_filter.mp hρ with ⟨hm, hl⟩
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact lt_irrefl _ hl
        · exact absurd (Finset.mem_singleton.mp hm' ▸ hl) (not_lt.mpr hlt.le)
    rw [hF]; simp
  have hSignB : orientSign b ({a, b} : Finset (Fin 4)) = -1 := by
    unfold orientSign
    have hF : ({a, b} : Finset (Fin 4)).filter (fun ρ => ρ < b) = {a} := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => lt_irrefl b (h ▸ h2)), fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
    rw [hF]; simp
  have hKill : ∀ ν : Fin 4, insert ν c.1.1.1 ≠ p.1.1.1 →
      (if h : ν ∉ c.1.1.1 then (orientSign ν (insert ν c.1.1.1) : ℤ) *
        ((if hpos : 0 < (c.1.2 ν).val then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceBack c ν h hpos) else 0) -
         (if hlt' : (c.1.2 ν).val + 1 < L ν then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceFwd c ν h hlt') else 0)) else 0) = 0 := by
    intro ν hne; by_cases hν : ν ∉ c.1.1.1
    · rw [dif_pos hν]
      have h1 : ∀ hpos, boxCofaceBack c ν hν hpos ≠ p := fun _ h => hne (congrArg (fun q : BoxCell L 2 => q.1.1.1) h)
      have h2 : ∀ hlt', boxCofaceFwd c ν hν hlt' ≠ p := fun _ h => hne (congrArg (fun q : BoxCell L 2 => q.1.1.1) h)
      have ht1 : (if hpos : 0 < (c.1.2 ν).val then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceBack c ν hν hpos) else 0) = 0 := by
        split_ifs with hpos; exact Pi.single_eq_of_ne (h1 hpos) _; rfl
      have ht2 : (if hlt' : (c.1.2 ν).val + 1 < L ν then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceFwd c ν hν hlt') else 0) = 0 := by
        split_ifs with hlt'; exact Pi.single_eq_of_ne (h2 hlt') _; rfl
      rw [ht1, ht2, sub_self, mul_zero]
    · rw [dif_neg hν]
  have hEqStep : ∀ (α : Fin 4) (hα : α ∈ p.1.1.1),
      (embedBoxCell1 lo c).2 = stepZ4 (embedBoxCell2 lo p).2 α ↔
      (∀ ρ : Fin 4, (c.1.2 ρ).val = (p.1.2 ρ).val + if ρ = α then 1 else 0) := fun α _ => by
    constructor
    · intro h ρ; have hρ := congrFun h ρ; by_cases h1 : ρ = α
      · subst h1; simp only [embedBoxCell1, hV, stepZ4, Function.update_self, ↓reduceIte] at hρ ⊢; omega
      · simp only [embedBoxCell1, hV, stepZ4, Function.update_of_ne h1, h1, ↓reduceIte] at hρ ⊢; omega
    · intro h; funext ρ; have hρ := h ρ; by_cases h1 : ρ = α
      · subst h1; simp only [embedBoxCell1, hV, stepZ4, Function.update_self, ↓reduceIte] at hρ ⊢; omega
      · simp only [embedBoxCell1, hV, stepZ4, Function.update_of_ne h1, h1, ↓reduceIte] at hρ ⊢; omega
  have hEqBase : (embedBoxCell1 lo c).2 = (embedBoxCell2 lo p).2 ↔ ∀ ρ : Fin 4, (c.1.2 ρ).val = (p.1.2 ρ).val := by
    constructor
    · intro h ρ; have hρ := congrFun h ρ; simp only [embedBoxCell1, hV] at hρ; omega
    · intro h; funext ρ; have hρ := h ρ; simp only [embedBoxCell1, hV]; omega
  have haEq : (embedBoxCell2 lo p).1.1.1 = a := rfl
  have hbEq : (embedBoxCell2 lo p).1.1.2 = b := rfl
  simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_id]
  by_cases hμa : μ = a
  · have hμneb : μ ≠ b := hμa ▸ ne_of_lt hlt
    rw [Finset.sum_eq_single b]
    · have hbNot : b ∉ c.1.1.1 := by rw [hDirC]; simp [hμneb.symm]
      have hIns : insert b c.1.1.1 = {a, b} := by rw [hDirC, hμa]; ext x; simp [or_comm]
      rw [dif_pos hbNot, hIns, hSignB]
      have hBack : (if hpos : 0 < (c.1.2 b).val then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceBack c b hbNot hpos) else 0) =
          if ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val + if ρ = b then 1 else 0 then 1 else 0 := by
        by_cases hpos : 0 < (c.1.2 b).val
        · rw [dif_pos hpos, Pi.single_apply]
          have hIff : boxCofaceBack c b hbNot hpos = p ↔ ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val + if ρ = b then 1 else 0 := by
            constructor
            · intro h ρ; have hρ := congrArg (fun q : BoxCell L 2 => (q.1.2 ρ).val) h
              dsimp only [boxCofaceBack] at hρ; by_cases h1 : ρ = b
              · subst h1; rw [boxStepBack_self] at hρ; simp; omega
              · rw [boxStepBack_ne _ _ h1] at hρ; simp [h1, hρ]
            · intro h; refine boxCell_ext (by dsimp [boxCofaceBack]; rw [hIns, hDirP]) fun ρ => ?_
              have hρ := h ρ; dsimp only [boxCofaceBack]; by_cases h1 : ρ = b
              · subst h1; rw [boxStepBack_self]; simp at hρ; omega
              · rw [boxStepBack_ne _ _ h1]; simp [h1] at hρ; exact hρ
          simp [hIff]
        · rw [dif_neg hpos]; symm; refine if_neg fun h => by have := h b; simp at this; omega
      have hFwd : (if hlt' : (c.1.2 b).val + 1 < L b then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceFwd c b hbNot hlt') else 0) =
          if ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val then 1 else 0 := by
        by_cases hlt' : (c.1.2 b).val + 1 < L b
        · rw [dif_pos hlt', Pi.single_apply]
          have hIff : boxCofaceFwd c b hbNot hlt' = p ↔ ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val :=
            ⟨fun h ρ => congrArg (fun q : BoxCell L 2 => (q.1.2 ρ).val) h,
             fun h => boxCell_ext (by dsimp [boxCofaceFwd]; rw [hIns, hDirP]) h⟩
          simp [hIff]
        · rw [dif_neg hlt']; symm; refine if_neg fun h => hlt' ?_
          rw [h b]; exact p.2 b (hDirP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [hBack, hFwd]; unfold plaqCurrentRaw
      rw [show embedBoxCell1 lo c = (a, (embedBoxCell1 lo c).2) from Prod.ext hμa rfl]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
        haEq, hbEq, eq_comm (b := (embedBoxCell1 lo c).2),
        hEqBase, hEqStep b (hDirP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)),
        (ne_of_lt hlt).symm, true_and, false_and, ↓reduceIte]
      ring
    · intro ν _ hνb; exact hKill ν fun h => hνb (by
        have hm : ν ∈ ({a, b} : Finset (Fin 4)) := hDirP ▸ h ▸ Finset.mem_insert_self ν c.1.1.1
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exfalso; have hbIn : b ∈ insert a c.1.1.1 := h ▸ hDirP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          rw [hDirC, hμa] at hbIn; simp [(ne_of_lt hlt).symm] at hbIn
        · exact Finset.mem_singleton.mp hm')
    · intro h; exact absurd (Finset.mem_univ b) h
  · by_cases hμb : μ = b
    · rw [Finset.sum_eq_single a]
      · have haNot : a ∉ c.1.1.1 := by rw [hDirC]; simp [hμb, ne_of_lt hlt]
        have hIns : insert a c.1.1.1 = {a, b} := by rw [hDirC, hμb]
        rw [dif_pos haNot, hIns, hSignA, one_mul]
        have hBack : (if hpos : 0 < (c.1.2 a).val then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceBack c a haNot hpos) else 0) =
            if ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val + if ρ = a then 1 else 0 then 1 else 0 := by
          by_cases hpos : 0 < (c.1.2 a).val
          · rw [dif_pos hpos, Pi.single_apply]
            have hIff : boxCofaceBack c a haNot hpos = p ↔ ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val + if ρ = a then 1 else 0 := by
              constructor
              · intro h ρ; have hρ := congrArg (fun q : BoxCell L 2 => (q.1.2 ρ).val) h
                dsimp only [boxCofaceBack] at hρ; by_cases h1 : ρ = a
                · subst h1; rw [boxStepBack_self] at hρ; simp; omega
                · rw [boxStepBack_ne _ _ h1] at hρ; simp [h1, hρ]
              · intro h; refine boxCell_ext (by dsimp [boxCofaceBack]; rw [hIns, hDirP]) fun ρ => ?_
                have hρ := h ρ; dsimp only [boxCofaceBack]; by_cases h1 : ρ = a
                · subst h1; rw [boxStepBack_self]; simp at hρ; omega
                · rw [boxStepBack_ne _ _ h1]; simp [h1] at hρ; exact hρ
            simp [hIff]
          · rw [dif_neg hpos]; symm; refine if_neg fun h => by have := h a; simp at this; omega
        have hFwd : (if hlt' : (c.1.2 a).val + 1 < L a then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceFwd c a haNot hlt') else 0) =
            if ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val then 1 else 0 := by
          by_cases hlt' : (c.1.2 a).val + 1 < L a
          · rw [dif_pos hlt', Pi.single_apply]
            have hIff : boxCofaceFwd c a haNot hlt' = p ↔ ∀ ρ, (c.1.2 ρ).val = (p.1.2 ρ).val :=
              ⟨fun h ρ => congrArg (fun q : BoxCell L 2 => (q.1.2 ρ).val) h,
               fun h => boxCell_ext (by dsimp [boxCofaceFwd]; rw [hIns, hDirP]) h⟩
            simp [hIff]
          · rw [dif_neg hlt']; symm; refine if_neg fun h => hlt' ?_
            rw [h a]; exact p.2 a (hDirP ▸ Finset.mem_insert_self a _)
        rw [hBack, hFwd]; unfold plaqCurrentRaw
        rw [show embedBoxCell1 lo c = (b, (embedBoxCell1 lo c).2) from Prod.ext hμb rfl]
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
          haEq, hbEq, eq_comm (b := (embedBoxCell1 lo c).2),
          hEqBase, hEqStep a (hDirP ▸ Finset.mem_insert_self a _),
          ne_of_lt hlt, true_and, false_and, ↓reduceIte]
        ring
      · intro ν _ hνa; exact hKill ν fun h => hνa (by
          have hm : ν ∈ ({a, b} : Finset (Fin 4)) := hDirP ▸ h ▸ Finset.mem_insert_self ν c.1.1.1
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · rfl
          · exfalso; have haIn : a ∈ insert ν c.1.1.1 := h ▸ hDirP ▸ Finset.mem_insert_self a _
            rw [Finset.mem_singleton.mp hm', hDirC, hμb] at haIn; simp [ne_of_lt hlt] at haIn)
      · intro h; exact absurd (Finset.mem_univ a) h
    · have hRHS : (∑ ν : Fin 4, if h : ν ∉ c.1.1.1 then (orientSign ν (insert ν c.1.1.1) : ℤ) *
          ((if hpos : 0 < (c.1.2 ν).val then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceBack c ν h hpos) else 0) -
           (if hlt' : (c.1.2 ν).val + 1 < L ν then (Pi.single p (1 : ℤ) : BCochain ℤ L 2) (boxCofaceFwd c ν h hlt') else 0)) else 0) = 0 :=
        Finset.sum_eq_zero fun ν _ => hKill ν fun h => by
          have hm : μ ∈ ({a, b} : Finset (Fin 4)) := hDirP ▸ h ▸ Finset.mem_insert_of_mem (hDirC ▸ Finset.mem_singleton_self μ)
          rcases Finset.mem_insert.mp hm with h1 | h2; exact hμa h1; exact hμb (Finset.mem_singleton.mp h2)
      rw [hRHS]; unfold plaqCurrentRaw
      rw [show embedBoxCell1 lo c = (μ, (embedBoxCell1 lo c).2) from rfl]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
        haEq, hbEq, Ne.symm hμa, Ne.symm hμb, false_and, ↓reduceIte]
      ring

lemma boundaryCurrent2Z4_liftBox2_apply (lo : SiteZ4) {L : Fin 4 → ℕ} (m : BCochain ℤ L 2)
    (c : BoxCell L 1) :
    boundaryCurrent2Z4 (liftBox2ToCurrent2 lo m) (embedBoxCell1 lo c) = bdAdj ℤ L 1 m c := by
  have hM : m = ∑ p : BoxCell L 2, m p • (Pi.single p (1 : ℤ) : BCochain ℤ L 2) := by
    ext q; rw [Finset.sum_apply, Finset.sum_eq_single q]
    · simp
    · intro p _ hp; simp [Pi.single_eq_of_ne (Ne.symm hp)]
    · intro h; exact absurd (Finset.mem_univ q) h
  conv_rhs => rw [hM, map_sum, Finset.sum_apply]
  unfold liftBox2ToCurrent2; rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [boundaryCurrent2Z4_single, Finsupp.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    boundaryCurrent2Z4_single_boxCell lo p c]

lemma boundaryCurrent2Z4_liftBox2_eq_zero_outside (lo : SiteZ4) {L : Fin 4 → ℕ} (m : BCochain ℤ L 2)
    {e : LinkZ4} (hNot : ¬ LinkInBoxU1 lo L e) :
    boundaryCurrent2Z4 (liftBox2ToCurrent2 lo m) e = 0 := by
  unfold liftBox2ToCurrent2; rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [boundaryCurrent2Z4_single, Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have hInPlaq : PlaqInBoxU1 lo L (embedBoxCell2 lo p) := fun σ => by
    have hNe : p.1.1.1.Nonempty := Finset.card_pos.mp (by rw [p.1.1.2]; omega)
    have hLt := (p.1.2 σ).isLt
    dsimp only [embedBoxCell2]; split_ifs with h
    · have hm : σ ∈ p.1.1.1 := by rcases h with rfl | rfl; exact Finset.min'_mem _ hNe; exact Finset.max'_mem _ hNe
      have hB := p.2 σ hm; omega
    · omega
  have hEdgeIn : ∀ f ∈ (plaqCurrentRaw (embedBoxCell2 lo p)).support, LinkInBoxU1 lo L f := fun f hf => by
    have hne := Finsupp.mem_support_iff.mp hf
    set q := embedBoxCell2 lo p
    unfold plaqCurrentRaw at hne
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
    have hCases : f = (q.1.1.1, q.2) ∨ f = (q.1.1.2, stepZ4 q.2 q.1.1.1) ∨
        f = (q.1.1.1, stepZ4 q.2 q.1.1.2) ∨ f = (q.1.1.2, q.2) := by
      by_contra hAll; push Not at hAll
      simp [hAll.1.symm, hAll.2.1.symm, hAll.2.2.1.symm, hAll.2.2.2.symm] at hne
    rcases hCases with rfl | rfl | rfl | rfl <;> intro σ <;>
      have hσ := hInPlaq σ <;> have hne12 := ne_of_lt q.1.2
    · by_cases h1 : σ = q.1.1.1
      · subst h1; simp at hσ ⊢; exact hσ
      · simp [h1] at hσ ⊢; split_ifs at hσ <;> omega
    · by_cases h1 : σ = q.1.1.1
      · subst h1; simp [stepZ4, hne12] at hσ ⊢; omega
      · by_cases h2 : σ = q.1.1.2
        · subst h2; simp [stepZ4, hne12.symm] at hσ ⊢; omega
        · simp [stepZ4, h1, h2] at hσ ⊢; omega
    · by_cases h1 : σ = q.1.1.2
      · subst h1; simp [stepZ4, hne12.symm] at hσ ⊢; omega
      · by_cases h2 : σ = q.1.1.1
        · subst h2; simp [stepZ4, hne12] at hσ ⊢; omega
        · simp [stepZ4, h1, h2] at hσ ⊢; omega
    · by_cases h1 : σ = q.1.1.2
      · subst h1; simp at hσ ⊢; exact hσ
      · simp [h1] at hσ ⊢; split_ifs at hσ <;> omega
  by_contra hne; exact hNot (hEdgeIn e (Finsupp.mem_support_iff.mpr hne))

/-- **Finite-Box to Global `ℤ⁴` Minimal Area Bound (`U(1)`):**
For every box `[lo, lo + L)` containing `J` and every box 2-cochain `m : BCochain ℤ L 2` with
`bdAdj ℤ L 1 m = -(restrictCurrentToBox lo L J.1)`, `minSpanAreaZ4 J ≤ ∑ p, |m p|`. -/
theorem minSpanAreaZ4_le_box_surface {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedCurrentZ4}
    (hIn : CurrentInBoxU1 lo L J.1) {m : BCochain ℤ L 2}
    (hm : bdAdj ℤ L 1 m = -(restrictCurrentToBox lo L J.1)) :
    minSpanAreaZ4 J ≤ ∑ p : BoxCell L 2, (m p).natAbs := by
  have hB : boundaryCurrent2Z4 (-(liftBox2ToCurrent2 lo m)) = J.1 := by
    ext e; rw [map_neg, Finsupp.neg_apply]
    by_cases he : LinkInBoxU1 lo L e
    · have hEx : ∃ c : BoxCell L 1, embedBoxCell1 lo c = e := by
        let v : BoxVertex L := fun ρ => ⟨(e.2 ρ - lo ρ).toNat, by have := he ρ; split_ifs at this <;> omega⟩
        have hB' : ∀ μ ∈ (dir1 e.1).1, (v μ).val + 1 < L μ := fun μ hμ => by
          have hμe : μ = e.1 := Finset.mem_singleton.mp hμ; subst hμe
          have := he e.1; simp only [↓reduceIte] at this; dsimp only [v]; omega
        refine ⟨⟨(dir1 e.1, v), hB'⟩, ?_⟩
        refine Prod.ext (dir1Equiv.symm_apply_apply e.1) (funext fun ρ => ?_)
        have := he ρ; dsimp only [embedBoxCell1, v]; omega
      rcases hEx with ⟨c, rfl⟩
      rw [boundaryCurrent2Z4_liftBox2_apply lo m c, hm, Pi.neg_apply, neg_neg]; rfl
    · rw [boundaryCurrent2Z4_liftBox2_eq_zero_outside lo m he, neg_zero]
      by_contra hne; exact he (hIn e (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hArea : l1AreaCurrent2 (-(liftBox2ToCurrent2 lo m)) = ∑ p : BoxCell L 2, (m p).natAbs := by
    unfold l1AreaCurrent2; rw [Finsupp.support_neg]
    calc ∑ p ∈ (liftBox2ToCurrent2 lo m).support, (-(liftBox2ToCurrent2 lo m) p).natAbs
        = l1AreaCurrent2 (liftBox2ToCurrent2 lo m) := Finset.sum_congr rfl fun _ _ => by simp
      _ = ∑ p : BoxCell L 2, (m p).natAbs := l1AreaCurrent2_liftBox2 lo m
  rw [← hArea]; exact minSpanAreaZ4_le hB

/-- Every closed integer 1-current `J` supported in `[lo, lo + L)` bounds a box 2-cochain
`S : BCochain ℤ L 2` with `bdAdj ℤ L 1 S = restrictCurrentToBox lo L J.1`. -/
theorem exists_box_surface_of_currentInBox {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedCurrentZ4}
    (hIn : CurrentInBoxU1 lo L J.1) :
    ∃ S : BCochain ℤ L 2, bdAdj ℤ L 1 S = restrictCurrentToBox lo L J.1 := by
  obtain ⟨S₀, hS₀, hSup⟩ := exists_spanning_current2_in_box hIn
  let S : BCochain ℤ L 2 := fun p => S₀ (embedBoxCell2 lo p)
  have hLift : liftBox2ToCurrent2 lo S = S₀ := by
    ext q; unfold liftBox2ToCurrent2; rw [Finsupp.finsetSum_apply]
    by_cases hq : q ∈ S₀.support
    · have hInP := hSup q hq
      let v : BoxVertex L := fun ρ => ⟨(q.2 ρ - lo ρ).toNat, by have := hInP ρ; split_ifs at this <;> omega⟩
      have hPair : ({q.1.1.1, q.1.1.2} : Finset (Fin 4)).card = 2 := Finset.card_pair (ne_of_lt q.1.2)
      let p : BoxCell L 2 := ⟨(⟨{q.1.1.1, q.1.1.2}, hPair⟩, v), fun μ hμ => by
        have := hInP μ; rcases Finset.mem_insert.mp hμ with rfl | h2
        · simp only [true_or, ↓reduceIte] at this; dsimp only [v]; omega
        · rw [Finset.mem_singleton.mp h2] at this ⊢; simp only [or_true, ↓reduceIte] at this; dsimp only [v]; omega⟩
      have hpEq : embedBoxCell2 lo p = q := by
        have hMin : ({q.1.1.1, q.1.1.2} : Finset (Fin 4)).min' _ = q.1.1.1 :=
          le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
            (Finset.le_min' _ _ _ fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx'; exact le_rfl; exact (Finset.mem_singleton.mp hx' ▸ q.1.2.le))
        have hMax : ({q.1.1.1, q.1.1.2} : Finset (Fin 4)).max' _ = q.1.1.2 :=
          le_antisymm (Finset.max'_le _ _ _ fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx'; exact q.1.2.le; exact (Finset.mem_singleton.mp hx' ▸ le_rfl))
            (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        refine Prod.ext (Subtype.ext (Prod.ext hMin hMax)) (funext fun ρ => ?_)
        have := hInP ρ; dsimp only [embedBoxCell2, p, v]; omega
      rw [Finset.sum_eq_single p]
      · simp [S, hpEq]
      · intro r _ hr; exact Finsupp.single_eq_of_ne (fun h => hr (embedBoxCell2_injective lo (h.symm.trans hpEq.symm)))
      · intro h; exact absurd (Finset.mem_univ p) h
    · rw [Finsupp.notMem_support_iff.mp hq]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases heq : embedBoxCell2 lo p = q
      · rw [heq, Finsupp.single_eq_same]; dsimp only [S]; rw [heq, Finsupp.notMem_support_iff.mp hq]
      · exact Finsupp.single_eq_of_ne (Ne.symm heq)
  refine ⟨S, funext fun c => ?_⟩
  rw [← boundaryCurrent2Z4_liftBox2_apply lo S c, hLift, hS₀]; rfl

/-- **Finite-Box to Global `ℤ⁴` Minimal Area Bound (`ℤ₂`):**
For every box `[lo, lo + L]` containing `J` and every finite-box spanning surface
`S : Finset (Plaq4D L)` with `boundary4D S e = 1 ↔ e ∈ restrictChainZ2 lo L J.1`,
`minSpanAreaZ2 J ≤ S.card`. -/
theorem minSpanAreaZ2_le_box_surface {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedChainZ2}
    (hIn : ChainInBoxZ2 lo L J.1) {S : Finset (Z2D4.Plaq4D L)}
    (hS : ∀ e : Link4D L, boundary4D S e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0) :
    minSpanAreaZ2 J ≤ S.card := by
  have hB : ∀ e : LinkZ4, boundaryZ4 (S.map (shiftedEmbedPlaq4D lo)) e = J.1 e := fun e => by
    by_cases hEx : ∃ e' : Link4D L, shiftedEmbedLink4D lo e' = e
    · rcases hEx with ⟨e', rfl⟩
      rw [boundaryZ4_shiftedMap_embedLink lo S e', hS e']
      simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases z2_cases (J.1 (shiftedEmbedLink4D lo e')) with h | h <;> simp [h]
    · push Not at hEx
      rw [boundaryZ4_shiftedMap_eq_zero_of_not_range lo S hEx]
      by_contra hne
      have hMem : e ∈ J.1.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      have hBox := hIn e hMem
      let v : Site4D L := fun ρ => ⟨(e.2 ρ - lo ρ).toNat, by have := hBox ρ; split_ifs at this <;> omega⟩
      have hLt : (v e.1).1 < L e.1 := by have := hBox e.1; simp only [↓reduceIte] at this; dsimp only [v]; omega
      exact hEx ⟨e.1, ⟨v, hLt⟩⟩ (Prod.ext rfl (funext fun ρ => by
        have := hBox ρ; simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, v]; omega))
  simpa using minSpanAreaZ2_le hB

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
