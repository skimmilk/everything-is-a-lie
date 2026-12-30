/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftObservable

/-!
# Plaquette-Disjoint 3-Cube Packing & Canonical Coset Factorization on `ker(d₁*)`

Provides the combinatorial and algebraic infrastructure for the all-`β` upper perimeter bound
on 4D compact `U(1)` Villain 't Hooft loops:

1. **Plaquette-Disjoint 3-Cube Packing (`exists_packed_plaqDisjoint_cubes`):**
   Every 3-cube in `Λ_L` has 6 boundary plaquettes (`cubeFaces`), each plaquette belongs to at
   most 4 3-cubes (`plaqCofaces`), so every 3-cube shares a plaquette with at most 18 other
   3-cubes (`card_cubeClosedNbhd_le`). Greedy selection extracts from any finite set `U` of
   3-cubes a pairwise plaquette-disjoint subset `S ⊆ U` with `U.card ≤ 19 * S.card`.
2. **Elementary Cube Boundaries (`cubeBdry`) & Canonical Coset Bijection (`dualClosed2Equiv`):**
   For any pairwise plaquette-disjoint set `S` of 3-cubes, shifting `m ∈ ker(d₁*)` by integer
   multiples of `cubeBdry c := bdAdj ℤ L 2 (Pi.single c 1)` (`c ∈ S`) induces an explicit
   bijection `DualCosetRep S × (S → ℤ) ≃ DualClosed2 L` onto canonical representatives `m₀`
   obeying `-2 ≤ bDot ℤ m₀.1 (cubeBdry c) ≤ 3` for all `c ∈ S`, with exact quadratic-form and
   linear-pairing factorization (`bDot_dualClosed2Equiv`, `bDot_real_dualClosed2Equiv`).
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. Cube Faces, Plaquette Cofaces & Greedy Plaquette-Disjoint Packing -/

section CubePacking

/-- The 6 boundary plaquettes of a 3-cube `c : BoxCell L 3`. -/
def cubeFaces {L : Fin 4 → ℕ} (c : BoxCell L 3) : Finset (BoxCell L 2) :=
  Finset.univ.biUnion fun μ : Fin 4 =>
    if h : μ ∈ c.1.1.1 then {boxFacePlus c μ h, boxFaceMinus c μ h} else ∅

/-- The (at most 4) 3-cubes containing a plaquette `p : BoxCell L 2` as a face. -/
def plaqCofaces {L : Fin 4 → ℕ} (p : BoxCell L 2) : Finset (BoxCell L 3) :=
  Finset.univ.biUnion fun μ : Fin 4 =>
    if h : μ ∉ p.1.1.1 then
      (if hpos : 0 < (p.1.2 μ).val then {boxCofaceBack p μ h hpos} else ∅) ∪
      (if hlt : (p.1.2 μ).val + 1 < L μ then {boxCofaceFwd p μ h hlt} else ∅)
    else ∅

lemma mem_cubeFaces_iff_mem_plaqCofaces {L : Fin 4 → ℕ} (c : BoxCell L 3) (p : BoxCell L 2) :
    p ∈ cubeFaces c ↔ c ∈ plaqCofaces p := by
  unfold cubeFaces plaqCofaces
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨μ, hμ⟩
    by_cases hIn : μ ∈ c.1.1.1
    · rw [dif_pos hIn, Finset.mem_insert, Finset.mem_singleton] at hμ
      refine ⟨μ, ?_⟩
      rcases hμ with rfl | rfl
      · have hNot : μ ∉ (boxFacePlus c μ hIn).1.1.1 := Finset.notMem_erase μ c.1.1.1
        have hpos : 0 < ((boxFacePlus c μ hIn).1.2 μ).val := by simp [boxFacePlus, boxStep]
        rw [dif_pos hNot, Finset.mem_union]; left; rw [dif_pos hpos, Finset.mem_singleton]
        refine boxCell_ext (Finset.insert_erase hIn).symm fun ρ => ?_
        by_cases hρ : ρ = μ
        · subst hρ
          change (c.1.2 ρ).val = (boxStepBack (boxFacePlus c ρ hIn).1.2 ρ hpos ρ).val
          rw [boxStepBack_self]; simp [boxFacePlus, boxStep]
        · change (c.1.2 ρ).val = (boxStepBack (boxFacePlus c μ hIn).1.2 μ hpos ρ).val
          rw [boxStepBack_ne _ _ hρ]; simp [boxFacePlus, boxStep, hρ]
      · have hNot : μ ∉ (boxFaceMinus c μ hIn).1.1.1 := Finset.notMem_erase μ c.1.1.1
        have hlt : ((boxFaceMinus c μ hIn).1.2 μ).val + 1 < L μ := c.2 μ hIn
        rw [dif_pos hNot, Finset.mem_union]; right; rw [dif_pos hlt, Finset.mem_singleton]
        refine boxCell_ext (Finset.insert_erase hIn).symm fun ρ => ?_
        simp [boxCofaceFwd, boxFaceMinus]
    · rw [dif_neg hIn] at hμ; exact absurd hμ (Finset.notMem_empty _)
  · rintro ⟨μ, hμ⟩
    by_cases hNot : μ ∉ p.1.1.1
    · rw [dif_pos hNot, Finset.mem_union] at hμ
      refine ⟨μ, ?_⟩
      rcases hμ with hBack | hFwd
      · by_cases hpos : 0 < (p.1.2 μ).val
        · rw [dif_pos hpos, Finset.mem_singleton] at hBack; subst hBack
          have hIn : μ ∈ (boxCofaceBack p μ hNot hpos).1.1.1 := Finset.mem_insert_self μ p.1.1.1
          rw [dif_pos hIn, Finset.mem_insert]; left
          refine boxCell_ext (Finset.erase_insert hNot).symm fun ρ => ?_
          by_cases hρ : ρ = μ
          · subst hρ; simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack_self]; omega
          · simp only [boxFacePlus, boxStep, Function.update_of_ne hρ]
            exact congrArg Fin.val (boxStepBack_ne p.1.2 hpos hρ).symm
        · rw [dif_neg hpos] at hBack; exact absurd hBack (Finset.notMem_empty _)
      · by_cases hlt : (p.1.2 μ).val + 1 < L μ
        · rw [dif_pos hlt, Finset.mem_singleton] at hFwd; subst hFwd
          have hIn : μ ∈ (boxCofaceFwd p μ hNot hlt).1.1.1 := Finset.mem_insert_self μ p.1.1.1
          rw [dif_pos hIn, Finset.mem_insert, Finset.mem_singleton]; right
          refine boxCell_ext (Finset.erase_insert hNot).symm fun ρ => ?_
          simp [boxFaceMinus, boxCofaceFwd]
        · rw [dif_neg hlt] at hFwd; exact absurd hFwd (Finset.notMem_empty _)
    · rw [dif_neg hNot] at hμ; exact absurd hμ (Finset.notMem_empty _)

lemma card_cubeFaces_le {L : Fin 4 → ℕ} (c : BoxCell L 3) : (cubeFaces c).card ≤ 6 := by
  unfold cubeFaces
  calc _ ≤ ∑ μ : Fin 4, (if h : μ ∈ c.1.1.1 then
            ({boxFacePlus c μ h, boxFaceMinus c μ h} : Finset (BoxCell L 2)) else ∅).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ μ : Fin 4, if μ ∈ c.1.1.1 then 2 else 0 := Finset.sum_le_sum fun μ _ => by
        by_cases h : μ ∈ c.1.1.1
        · rw [dif_pos h, if_pos h]; exact Finset.card_le_two
        · rw [dif_neg h, if_neg h]; simp
    _ = 2 * c.1.1.1.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        have hF : Finset.filter (fun μ : Fin 4 => μ ∈ c.1.1.1) Finset.univ = c.1.1.1 := by ext μ; simp
        rw [hF]
    _ = 6 := by rw [c.1.1.2]

lemma card_plaqCofaces_le {L : Fin 4 → ℕ} (p : BoxCell L 2) : (plaqCofaces p).card ≤ 4 := by
  unfold plaqCofaces
  calc _ ≤ ∑ μ : Fin 4, (if h : μ ∉ p.1.1.1 then
            ((if hpos : 0 < (p.1.2 μ).val then {boxCofaceBack p μ h hpos} else (∅ : Finset (BoxCell L 3))) ∪
             (if hlt : (p.1.2 μ).val + 1 < L μ then {boxCofaceFwd p μ h hlt} else ∅)) else ∅).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ μ : Fin 4, if μ ∉ p.1.1.1 then 2 else 0 := Finset.sum_le_sum fun μ _ => by
        by_cases h : μ ∉ p.1.1.1
        · rw [dif_pos h, if_pos h]
          refine (Finset.card_union_le _ _).trans ?_
          have h1 : (if hpos : 0 < (p.1.2 μ).val then ({boxCofaceBack p μ h hpos} : Finset (BoxCell L 3)) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          have h2 : (if hlt : (p.1.2 μ).val + 1 < L μ then ({boxCofaceFwd p μ h hlt} : Finset (BoxCell L 3)) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          omega
        · rw [dif_neg h, if_neg h]; simp
    _ = 2 * (Finset.univ \ p.1.1.1).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        have hF : Finset.filter (fun μ : Fin 4 => μ ∉ p.1.1.1) Finset.univ = Finset.univ \ p.1.1.1 := by
          ext μ; simp
        rw [hF]
    _ = 4 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, p.1.1.2]

/-- Closed plaquette-adjacency neighborhood of a 3-cube `c` in `Λ_L`. -/
def cubeClosedNbhd {L : Fin 4 → ℕ} (c : BoxCell L 3) : Finset (BoxCell L 3) :=
  Finset.univ.filter fun c' => ¬ Disjoint (cubeFaces c) (cubeFaces c')

lemma mem_cubeClosedNbhd_self {L : Fin 4 → ℕ} (c : BoxCell L 3) : c ∈ cubeClosedNbhd c := by
  obtain ⟨μ, hμ⟩ := Finset.card_pos.mp (by rw [c.1.1.2]; omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hD => ?_⟩
  have hp : boxFaceMinus c μ hμ ∈ cubeFaces c :=
    Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp⟩
  exact Finset.disjoint_left.mp hD hp hp

lemma card_cubeClosedNbhd_le {L : Fin 4 → ℕ} (c : BoxCell L 3) :
    (cubeClosedNbhd c).card ≤ 19 := by
  have hSub : cubeClosedNbhd c ⊆ insert c ((cubeFaces c).biUnion fun p => (plaqCofaces p).erase c) := by
    intro c' hc'
    by_cases hEq : c' = c
    · subst hEq; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc').2
      exact Finset.mem_biUnion.mpr ⟨p, hp1, Finset.mem_erase.mpr
        ⟨hEq, (mem_cubeFaces_iff_mem_plaqCofaces c' p).mp hp2⟩⟩
  calc (cubeClosedNbhd c).card
      ≤ (insert c ((cubeFaces c).biUnion fun p => (plaqCofaces p).erase c)).card :=
        Finset.card_le_card hSub
    _ ≤ 1 + ((cubeFaces c).biUnion fun p => (plaqCofaces p).erase c).card := by
        have := Finset.card_insert_le c ((cubeFaces c).biUnion fun p => (plaqCofaces p).erase c)
        omega
    _ ≤ 1 + ∑ p ∈ cubeFaces c, ((plaqCofaces p).erase c).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ _p ∈ cubeFaces c, 3 := Nat.add_le_add_left (Finset.sum_le_sum fun p hp => by
        have hMem : c ∈ plaqCofaces p := (mem_cubeFaces_iff_mem_plaqCofaces c p).mp hp
        rw [Finset.card_erase_of_mem hMem]
        have h4 := card_plaqCofaces_le p; omega) 1
    _ = 1 + 3 * (cubeFaces c).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 19 := by have h6 := card_cubeFaces_le c; omega

/-- **Greedy Plaquette-Disjoint 3-Cube Packing:**
Every finite set `U` of 3-cubes in `Λ_L` contains a pairwise plaquette-disjoint subset `S ⊆ U`
satisfying `U.card ≤ 19 * S.card`. -/
theorem exists_packed_plaqDisjoint_cubes {L : Fin 4 → ℕ} (U : Finset (BoxCell L 3)) :
    ∃ S : Finset (BoxCell L 3), S ⊆ U ∧
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (cubeFaces c₁) (cubeFaces c₂)) ∧
      U.card ≤ 19 * S.card := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
    · simp only [Finset.card_empty] at hn; subst hn
      exact ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    · let U' := U \ cubeClosedNbhd c₀
      have hSub : U' ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩
        exact (Finset.mem_sdiff.mp (hEq ▸ hc₀)).2 (mem_cubeClosedNbhd_self c₀)
      obtain ⟨S', hS'Sub, hS'Disj, hS'Card⟩ := ih U'.card (hn ▸ Finset.card_lt_card hSub) U' rfl
      have hc₀NotS' : c₀ ∉ S' := fun h =>
        (Finset.mem_sdiff.mp (hS'Sub h)).2 (mem_cubeClosedNbhd_self c₀)
      refine ⟨insert c₀ S', Finset.insert_subset_iff.mpr ⟨hc₀, hS'Sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · intro c₁ hc₁ c₂ hc₂ hne
        rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2
        · exact absurd rfl hne
        · have hNotN : c₂ ∉ cubeClosedNbhd c₁ := (Finset.mem_sdiff.mp (hS'Sub h2)).2
          by_contra hND; exact hNotN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hND⟩)
        · have hNotN : c₁ ∉ cubeClosedNbhd c₂ := (Finset.mem_sdiff.mp (hS'Sub h1)).2
          by_contra hND
          exact hNotN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hD => hND hD.symm⟩)
        · exact hS'Disj c₁ h1 c₂ h2 hne
      · have hULe : U.card ≤ U'.card + (cubeClosedNbhd c₀).card := by
          have hCov : U ⊆ U' ∪ cubeClosedNbhd c₀ := fun c hc => by
            by_cases hN : c ∈ cubeClosedNbhd c₀
            · exact Finset.mem_union_right _ hN
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hN⟩)
          exact (Finset.card_le_card hCov).trans (Finset.card_union_le _ _)
        rw [Finset.card_insert_of_notMem hc₀NotS']
        have h19 := card_cubeClosedNbhd_le c₀
        omega

end CubePacking

/-! ### 2. Elementary Cube Boundaries & Canonical Coset Bijection on `ker(d₁*)` -/

section CosetBijection

/-- Elementary closed integer 2-form `∂c := bdAdj ℤ L 2 (Pi.single c 1)` of a 3-cube `c`. -/
def cubeBdry {L : Fin 4 → ℕ} (c : BoxCell L 3) : BCochain ℤ L 2 :=
  bdAdj ℤ L 2 (Pi.single c 1)

lemma bdAdj1_cubeBdry {L : Fin 4 → ℕ} (c : BoxCell L 3) :
    bdAdj ℤ L 1 (cubeBdry c) = 0 :=
  bdAdj_comp_bdAdj ℤ (Pi.single c (1 : ℤ))

lemma cubeBdry_apply_eq_bd2 {L : Fin 4 → ℕ} (c : BoxCell L 3) (p : BoxCell L 2) :
    cubeBdry c p = bd ℤ L 2 (Pi.single p 1) c := by
  have h1 := bDot_bd_eq_bdAdj ℤ (Pi.single p (1 : ℤ)) (Pi.single c (1 : ℤ))
  have hL : bDot ℤ (bd ℤ L 2 (Pi.single p 1)) (Pi.single c 1) = bd ℤ L 2 (Pi.single p 1) c := by
    unfold bDot
    rw [Finset.sum_eq_single c (fun c' _ hne => by simp [Pi.single_eq_of_ne hne])
      (fun h => absurd (Finset.mem_univ c) h)]
    simp
  have hR : bDot ℤ (Pi.single p 1) (bdAdj ℤ L 2 (Pi.single c 1)) = cubeBdry c p := by
    unfold bDot cubeBdry
    rw [Finset.sum_eq_single p (fun p' _ hne => by simp [Pi.single_eq_of_ne hne])
      (fun h => absurd (Finset.mem_univ p) h)]
    simp
  rw [hL, hR] at h1; exact h1.symm

lemma cubeBdry_eq_zero_of_notMem {L : Fin 4 → ℕ} {c : BoxCell L 3} {p : BoxCell L 2}
    (hp : p ∉ cubeFaces c) : cubeBdry c p = 0 := by
  rw [cubeBdry_apply_eq_bd2]
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∈ c.1.1.1
  · rw [dif_pos hμ]
    have hNeP : boxFacePlus c μ hμ ≠ p := fun h => hp (h ▸ Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp⟩)
    have hNeM : boxFaceMinus c μ hμ ≠ p := fun h => hp (h ▸ Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ]; simp⟩)
    rw [Pi.single_eq_of_ne hNeP, Pi.single_eq_of_ne hNeM, sub_self, mul_zero]
  · rw [dif_neg hμ]

lemma bDot_cubeBdry_self {L : Fin 4 → ℕ} (c : BoxCell L 3) :
    bDot ℤ (cubeBdry c) (cubeBdry c) = 6 := by
  have hPair : ∀ μ : Fin 4, ∀ hμ : μ ∈ c.1.1.1,
      cubeBdry c (boxFacePlus c μ hμ) ^ 2 = 1 ∧ cubeBdry c (boxFaceMinus c μ hμ) ^ 2 = 1 := by
    intro μ hμ
    have hEval : ∀ (p : BoxCell L 2) (hDir : p.1.1.1 = c.1.1.1.erase μ),
        cubeBdry c p = orientSign μ c.1.1.1 *
          ((if boxFacePlus c μ hμ = p then (1 : ℤ) else 0) -
           (if boxFaceMinus c μ hμ = p then (1 : ℤ) else 0)) := fun p hDir => by
      rw [cubeBdry_apply_eq_bd2]; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single μ]
      · rw [dif_pos hμ]; simp [Pi.single_apply]
      · intro ν _ hν
        by_cases hνIn : ν ∈ c.1.1.1
        · rw [dif_pos hνIn]
          have hDirNe : c.1.1.1.erase ν ≠ p.1.1.1 := by
            rw [hDir]; intro hEq
            have hMem : μ ∈ c.1.1.1.erase ν := Finset.mem_erase.mpr ⟨Ne.symm hν, hμ⟩
            rw [hEq] at hMem; exact Finset.notMem_erase μ c.1.1.1 hMem
          have hNeP : boxFacePlus c ν hνIn ≠ p := fun h => hDirNe (by rw [← h]; rfl)
          have hNeM : boxFaceMinus c ν hνIn ≠ p := fun h => hDirNe (by rw [← h]; rfl)
          rw [Pi.single_eq_of_ne hNeP, Pi.single_eq_of_ne hNeM, sub_self, mul_zero]
        · rw [dif_neg hνIn]
      · intro h; exact absurd (Finset.mem_univ μ) h
    have hNePM : boxFacePlus c μ hμ ≠ boxFaceMinus c μ hμ := fun h => by
      have hv := congrArg (fun q : BoxCell L 2 => (q.1.2 μ).val) h
      simp [boxFacePlus, boxFaceMinus, boxStep] at hv
    have hSignSq : (orientSign μ c.1.1.1 : ℤ) ^ 2 = 1 := by rw [sq]; exact orientSign_sq μ c.1.1.1
    refine ⟨?_, ?_⟩
    · rw [hEval (boxFacePlus c μ hμ) rfl, if_pos rfl, if_neg hNePM.symm, sub_zero, mul_one, hSignSq]
    · rw [hEval (boxFaceMinus c μ hμ) rfl, if_neg hNePM, if_pos rfl, zero_sub, mul_neg_one, neg_sq, hSignSq]
  have hSq : ∀ p ∈ cubeFaces c, cubeBdry c p * cubeBdry c p = 1 := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨μ, _, hμ⟩
    by_cases hIn : μ ∈ c.1.1.1
    · rw [dif_pos hIn, Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl
      · simpa [sq] using (hPair μ hIn).1
      · simpa [sq] using (hPair μ hIn).2
    · rw [dif_neg hIn] at hμ; exact absurd hμ (Finset.notMem_empty _)
  have hCard6 : (cubeFaces c).card = 6 := by
    unfold cubeFaces
    rw [Finset.card_biUnion]
    · calc ∑ μ : Fin 4, (if h : μ ∈ c.1.1.1 then
              ({boxFacePlus c μ h, boxFaceMinus c μ h} : Finset (BoxCell L 2)) else ∅).card
          = ∑ μ : Fin 4, if μ ∈ c.1.1.1 then 2 else 0 := Finset.sum_congr rfl fun μ _ => by
              by_cases h : μ ∈ c.1.1.1
              · rw [dif_pos h, if_pos h]
                have hNe : boxFacePlus c μ h ≠ boxFaceMinus c μ h := fun hEq => by
                  have hv := congrArg (fun q : BoxCell L 2 => (q.1.2 μ).val) hEq
                  simp [boxFacePlus, boxFaceMinus, boxStep] at hv
                exact Finset.card_pair hNe
              · rw [dif_neg h, if_neg h]; simp
        _ = 2 * c.1.1.1.card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
              have hF : Finset.filter (fun μ : Fin 4 => μ ∈ c.1.1.1) Finset.univ = c.1.1.1 := by ext μ; simp
              rw [hF]
        _ = 6 := by rw [c.1.1.2]
    · intro μ₁ _ μ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      dsimp only at hp₁ hp₂
      by_cases h1 : μ₁ ∈ c.1.1.1
      · by_cases h2 : μ₂ ∈ c.1.1.1
        · rw [dif_pos h1, Finset.mem_insert, Finset.mem_singleton] at hp₁
          rw [dif_pos h2, Finset.mem_insert, Finset.mem_singleton] at hp₂
          have hd1 : p.1.1.1 = c.1.1.1.erase μ₁ := by rcases hp₁ with rfl | rfl <;> rfl
          have hd2 : p.1.1.1 = c.1.1.1.erase μ₂ := by rcases hp₂ with rfl | rfl <;> rfl
          have hMem : μ₁ ∈ c.1.1.1.erase μ₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
          rw [← hd2, hd1] at hMem; exact Finset.notMem_erase μ₁ c.1.1.1 hMem
        · rw [dif_neg h2] at hp₂; exact absurd hp₂ (Finset.notMem_empty _)
      · rw [dif_neg h1] at hp₁; exact absurd hp₁ (Finset.notMem_empty _)
  unfold bDot
  rw [← Finset.sum_subset (Finset.subset_univ (cubeFaces c))
      (fun p _ hp => by rw [cubeBdry_eq_zero_of_notMem hp, mul_zero]),
    Finset.sum_congr rfl hSq, Finset.sum_const, nsmul_eq_mul, mul_one, hCard6]
  norm_num

lemma bDot_cubeBdry_disjoint {L : Fin 4 → ℕ} {c₁ c₂ : BoxCell L 3}
    (hD : Disjoint (cubeFaces c₁) (cubeFaces c₂)) :
    bDot ℤ (cubeBdry c₁) (cubeBdry c₂) = 0 := by
  unfold bDot
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : p ∈ cubeFaces c₁
  · rw [cubeBdry_eq_zero_of_notMem (Finset.disjoint_left.mp hD h1), mul_zero]
  · rw [cubeBdry_eq_zero_of_notMem h1, zero_mul]

lemma bDot_cubeBdry_real_eq_bd2 {L : Fin 4 → ℕ} (c : BoxCell L 3) (f : BCochain ℝ L 2) :
    bDot ℝ (fun p => (cubeBdry c p : ℝ)) f = bd ℝ L 2 f c := by
  unfold cubeBdry
  rw [bDot_bdAdj2_eq_bd2]
  unfold bDot
  rw [Finset.sum_eq_single c (fun c' _ hne => by simp [Pi.single_eq_of_ne hne])
    (fun h => absurd (Finset.mem_univ c) h)]
  simp

/-- Closed dual 2-form subtype `M = ker(d₁*)` on `Λ_L`. -/
abbrev DualClosed2 (L : Fin 4 → ℕ) := { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }

/-- Canonical coset representatives modulo `⨁_{c ∈ S} ℤ · ∂c`: those `m₀ ∈ ker(d₁*)` satisfying
`-2 ≤ ⟨m₀, ∂c⟩ ≤ 3` for every `c ∈ S`. -/
abbrev DualCosetRep {L : Fin 4 → ℕ} (S : Finset (BoxCell L 3)) :=
  { m₀ : DualClosed2 L // ∀ c ∈ S, -2 ≤ bDot ℤ m₀.1 (cubeBdry c) ∧ bDot ℤ m₀.1 (cubeBdry c) ≤ 3 }

private lemma bDot_sum_left {L : Fin 4 → ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → BCochain ℤ L 2) (y : BCochain ℤ L 2) :
    bDot ℤ (∑ i ∈ s, g i) y = ∑ i ∈ s, bDot ℤ (g i) y := by
  unfold bDot
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma bDot_sum_right {L : Fin 4 → ℕ} {ι : Type*} (s : Finset ι)
    (x : BCochain ℤ L 2) (g : ι → BCochain ℤ L 2) :
    bDot ℤ x (∑ i ∈ s, g i) = ∑ i ∈ s, bDot ℤ x (g i) := by
  rw [bDot_comm, bDot_sum_left]; exact Finset.sum_congr rfl fun _ _ => bDot_comm _ _ _

private lemma bDot_sub_left' {L : Fin 4 → ℕ} (x y z : BCochain ℤ L 2) :
    bDot ℤ (x - y) z = bDot ℤ x z - bDot ℤ y z := by
  unfold bDot; simp [sub_mul, Finset.sum_sub_distrib]

/-- Canonical bijection `DualCosetRep S × (S → ℤ) ≃ DualClosed2 L` for any pairwise
plaquette-disjoint set `S` of 3-cubes. -/
def dualClosed2Equiv {L : Fin 4 → ℕ} {S : Finset (BoxCell L 3)}
    (hDisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (cubeFaces c₁) (cubeFaces c₂)) :
    DualCosetRep S × (S → ℤ) ≃ DualClosed2 L where
  toFun p :=
    ⟨p.1.1.1 + ∑ c : S, p.2 c • cubeBdry c.1, by
      rw [map_add, p.1.1.2, zero_add, map_sum]
      exact Finset.sum_eq_zero fun c _ => by rw [map_zsmul, bdAdj1_cubeBdry, smul_zero]⟩
  invFun m :=
    let q : S → ℤ := fun c => (bDot ℤ m.1 (cubeBdry c.1) + 2) / 6
    let m₀ : DualClosed2 L :=
      ⟨m.1 - ∑ c : S, q c • cubeBdry c.1, by
        rw [map_sub, m.2, zero_sub, map_sum, Finset.sum_eq_zero fun c _ => by
          rw [map_zsmul, bdAdj1_cubeBdry, smul_zero], neg_zero]⟩
    (⟨m₀, fun c hc => by
        have hSub : bDot ℤ m₀.1 (cubeBdry c) = bDot ℤ m.1 (cubeBdry c) - 6 * q ⟨c, hc⟩ := by
          dsimp only [m₀]
          rw [bDot_sub_left', bDot_sum_left, Finset.sum_eq_single ⟨c, hc⟩]
          · rw [bDot_smul_left, bDot_cubeBdry_self]; ring
          · intro c' _ hne
            rw [bDot_smul_left, bDot_cubeBdry_disjoint (hDisj c'.1 c'.2 c hc (fun h => hne (Subtype.ext h))),
              mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hSub]; dsimp only [q]; omega⟩, q)
  left_inv := fun ⟨m₀, k⟩ => by
    have hq : ∀ c : S,
        (bDot ℤ (m₀.1.1 + ∑ c' : S, k c' • cubeBdry c'.1) (cubeBdry c.1) + 2) / 6 = k c := fun c => by
      have hDot : bDot ℤ (m₀.1.1 + ∑ c' : S, k c' • cubeBdry c'.1) (cubeBdry c.1) =
          bDot ℤ m₀.1.1 (cubeBdry c.1) + 6 * k c := by
        rw [bDot_add_left, bDot_sum_left, Finset.sum_eq_single c]
        · rw [bDot_smul_left, bDot_cubeBdry_self]; ring
        · intro c' _ hne
          rw [bDot_smul_left, bDot_cubeBdry_disjoint (hDisj c'.1 c'.2 c.1 c.2 (fun h => hne (Subtype.ext h))),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hDot]
      have hB := m₀.2 c.1 c.2
      omega
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (funext hq)
    dsimp only; simp_rw [hq]; abel
  right_inv m := Subtype.ext (by dsimp only; abel)

lemma bDot_dualClosed2Equiv {L : Fin 4 → ℕ} {S : Finset (BoxCell L 3)}
    (hDisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (cubeFaces c₁) (cubeFaces c₂))
    (m₀ : DualCosetRep S) (k : S → ℤ) :
    bDot ℤ (dualClosed2Equiv hDisj (m₀, k)).1 (dualClosed2Equiv hDisj (m₀, k)).1 =
      bDot ℤ m₀.1.1 m₀.1.1 + ∑ c : S, (6 * (k c) ^ 2 + 2 * bDot ℤ m₀.1.1 (cubeBdry c.1) * k c) := by
  dsimp only [dualClosed2Equiv, Equiv.coe_fn_mk]
  rw [bDot_add_left, bDot_add_right, bDot_add_right, bDot_comm ℤ (∑ c : S, k c • cubeBdry c.1) m₀.1.1,
    bDot_sum_right, bDot_sum_left]
  have hCross : ∑ c : S, bDot ℤ (k c • cubeBdry c.1) (∑ c' : S, k c' • cubeBdry c'.1) =
      ∑ c : S, 6 * (k c) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bDot_sum_right, Finset.sum_eq_single c]
    · rw [bDot_smul_left, bDot_smul_right, bDot_cubeBdry_self]; ring
    · intro c' _ hne
      rw [bDot_smul_left, bDot_smul_right,
        bDot_cubeBdry_disjoint (hDisj c.1 c.2 c'.1 c'.2 (fun h => hne (Subtype.ext h).symm)),
        mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hLin : ∑ c : S, bDot ℤ m₀.1.1 (k c • cubeBdry c.1) =
      ∑ c : S, bDot ℤ m₀.1.1 (cubeBdry c.1) * k c :=
    Finset.sum_congr rfl fun c _ => by rw [bDot_smul_right, mul_comm]
  rw [hCross, hLin]
  have hSum : (∑ c : S, bDot ℤ m₀.1.1 (cubeBdry c.1) * k c) +
      (∑ c : S, bDot ℤ m₀.1.1 (cubeBdry c.1) * k c) + ∑ c : S, 6 * (k c) ^ 2 =
      ∑ c : S, (6 * (k c) ^ 2 + 2 * bDot ℤ m₀.1.1 (cubeBdry c.1) * k c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  linarith

lemma bDot_real_dualClosed2Equiv {L : Fin 4 → ℕ} {S : Finset (BoxCell L 3)}
    (hDisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (cubeFaces c₁) (cubeFaces c₂))
    (m₀ : DualCosetRep S) (k : S → ℤ) (f : BCochain ℝ L 2) :
    bDot ℝ (fun p => ((dualClosed2Equiv hDisj (m₀, k)).1 p : ℝ)) f =
      bDot ℝ (fun p => (m₀.1.1 p : ℝ)) f + ∑ c : S, (k c : ℝ) * bd ℝ L 2 f c.1 := by
  have hCast : (fun p => ((dualClosed2Equiv hDisj (m₀, k)).1 p : ℝ)) =
      (fun p => (m₀.1.1 p : ℝ)) + ∑ c : S, (k c : ℝ) • (fun p => (cubeBdry c.1 p : ℝ)) := by
    ext p
    simp only [dualClosed2Equiv, Equiv.coe_fn_mk, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Int.cast_add, Int.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by simp [smul_eq_mul]
  rw [hCast, bDot_add_left]
  congr 1
  unfold bDot
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← bDot_cubeBdry_real_eq_bd2 c.1 f]; unfold bDot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

end CosetBijection

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
