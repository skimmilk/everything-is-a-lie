/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterSuperBound
import SymmetryPhysics.LatticeGauge.FradkinShenker.SUNSuperKP

/-!
# Orbit-Atom Cluster Counting & Rectangle-Crossing Domination (`N ≥ 3`, All `N_f ≥ 1`)

Provides the purely combinatorial, volume-uniform, and loop-size-uniform orbit-atom counting and
domination estimates for 4D `SU(N)` dynamical Wilson-fermion Lattice QCD:

1. **Orbit-Atom Frontier Cluster Counting (`atomClusters`, `card_atomClusters_le`):**
   Klarner bound `(atomClusters F m).card ≤ 2 ^ F.card * (2 ^ 128) ^ m` uniform in 4D box size `L`.
2. **Pinned & Incompatible Domination (`pinned_e2_and_incompat_dom_orbit`):**
   Bounds pinned sums (`≤ 4 * u`) and `bulkIncompatR`-neighbor sums (`≤ 512 * u * |γ₁|`).
3. **Rectangle Boundary Crossing Domination (`crossDom_rectLoop_orbit`):**
   Matches `rectVertAt` against `rectLoopCoord03` up to translation and `ℓ¹` offset `≤ 1`, proving
   `∑ r ∈ (BulkBox L).filter (crossRelS rp γ₁), ε^|r| exp(2|r|) ≤ 18944 * u * |γ₁|` uniformly in
   `L, R, T`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Orbit-Atom Frontier Cluster Counting (`≤ 2^|F| · (2^128)^m`) -/

section OrbitAtomCounting
variable {L : Fin 4 → ℕ}

private def atomNbhd (a : OrbitAtom L) : Finset (OrbitAtom L) :=
  (allOrbitAtoms L).filter fun b => atomAdj a b

private lemma atomNbhd_subset (a : OrbitAtom L) : atomNbhd a ⊆ allOrbitAtoms L :=
  Finset.filter_subset _ _

private lemma card_atomNbhd_le {a : OrbitAtom L} (ha : a ∈ allOrbitAtoms L) :
    (atomNbhd a).card ≤ 128 :=
  card_atomNeighbors_le ha

/-- Connected clusters of `m` orbit-atoms in `allOrbitAtoms L` rooted at frontier `F`. -/
def atomClusters (F : Finset (OrbitAtom L)) (m : ℕ) : Finset (Finset (OrbitAtom L)) := by
  classical
  exact (allOrbitAtoms L).powerset.filter fun S =>
    S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (atomAdjIn S) p q

lemma mem_atomClusters_iff {F S : Finset (OrbitAtom L)} {m : ℕ} :
    S ∈ atomClusters F m ↔
      S ⊆ allOrbitAtoms L ∧ S.card = m ∧
        ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (atomAdjIn S) p q := by
  classical simp [atomClusters]

/-- Klarner cluster counting bound for `G_refl`-orbit atoms, uniform in 4D box size `L`. -/
theorem card_atomClusters_le :
    ∀ (m : ℕ) (F : Finset (OrbitAtom L)), F ⊆ allOrbitAtoms L →
      (atomClusters F m).card ≤ 2 ^ F.card * (2 ^ 128) ^ m
  | 0, F, _ => by
    classical
    have hSub : atomClusters F 0 ⊆ {∅} := fun S hS =>
      Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_atomClusters_iff.mp hS).2.1)
    calc (atomClusters F 0).card ≤ ({∅} : Finset (Finset (OrbitAtom L))).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ F.card * (2 ^ 128) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F, hF => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (OrbitAtom L)), G ⊆ allOrbitAtoms L → G.card = k →
        (atomClusters G (m + 1)).card ≤ 2 ^ k * (2 ^ 128) ^ (m + 1) from hRec F.card F hF rfl
    intro k; induction k with
    | zero =>
      intro G _ hG
      have hEmp : atomClusters G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_atomClusters_iff.mp hS with ⟨_, hCardS, hReach⟩
        rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩
        rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hGsub hG
      rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r
      have hG'Sub : G' ⊆ allOrbitAtoms L := (Finset.erase_subset r G).trans hGsub
      have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (atomClusters G (m + 1)).filter fun S => r ∈ S
      set C0 := (atomClusters G (m + 1)).filter fun S => r ∉ S
      have hSplit : (atomClusters G (m + 1)).card = C1.card + C0.card :=
        (Finset.card_filter_add_card_filter_not (s := atomClusters G (m + 1)) (p := fun S => r ∈ S)).symm
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 128) ^ (m + 1) :=
        le_trans (Finset.card_le_card fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩
          rcases mem_atomClusters_iff.mp hFC with ⟨hSub, hCard, hReach⟩
          refine mem_atomClusters_iff.mpr ⟨hSub, hCard, fun q hq => ?_⟩
          rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩
          exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩)
          (ihK G' hG'Sub hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 128) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ atomClusters (G' ∪ atomNbhd r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩
          rcases mem_atomClusters_iff.mp hFC with ⟨hSub, hCard, hReach⟩
          refine mem_atomClusters_iff.mpr ⟨(Finset.erase_subset r S).trans hSub,
            by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩
          rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (atomAdjIn S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ atomNbhd r ∧ Relation.ReflTransGen (atomAdjIn (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl =>
              intro hne
              exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩,
                Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har
                exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩,
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSub hac.2.1, hac.2.2⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩
                exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩,
                  Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (OrbitAtom L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ atomNbhd r).card ≤ k + 128 := by
          have := Finset.card_union_le G' (atomNbhd r)
          have := card_atomNbhd_le (hGsub hrG); omega
        calc C1.card ≤ (atomClusters (G' ∪ atomNbhd r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ atomNbhd r).card * (2 ^ 128) ^ m :=
              card_atomClusters_le m _ (Finset.union_subset hG'Sub (atomNbhd_subset r))
          _ ≤ 2 ^ (k + 128) * (2 ^ 128) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 128) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

end OrbitAtomCounting

/-! ### 2. Pinned, Incompatible & Rectangle-Crossing Orbit-Atom Domination -/

section OrbitDomination
variable {L : Fin 4 → ℕ}

private lemma geom_Icc_sum_le' {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
  by_cases hM : 1 ≤ M
  · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩)
        (fun k _ => by rw [pow_succ'])).symm
    rw [hRe, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (SU2D4Coupled.geom_sum_range_le' hu0 hu1 M) hu0
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)

theorem pinned_e2_and_incompat_dom_orbit (L : Fin 4 → ℕ) {ε u : ℝ} (hε0 : 0 ≤ ε)
    (huEq : u = (2 : ℝ) ^ 129 * Real.exp 2 * ε) (huHalf : u ≤ 1 / 2) :
    (∀ q₀ ∈ allOrbitAtoms L,
      ∑ γ' ∈ (BulkBox L).filter (fun γ' => q₀ ∈ γ'), ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 4 * u) ∧
    (∀ γ₁ ∈ BulkBox L,
      ∑ r ∈ (BulkBox L).filter (bulkIncompatR γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤
        512 * u * (γ₁.card : ℝ)) := by
  have hu0 : 0 ≤ u := by rw [huEq]; positivity
  have huDiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
  set Np := (allOrbitAtoms L).card
  have hPinned2 : ∀ q₀ ∈ allOrbitAtoms L,
      ∑ γ' ∈ (BulkBox L).filter (fun γ' => q₀ ∈ γ'), ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 4 * u := by
    intro q₀ hq₀
    set P₀ := (BulkBox L).filter fun γ' => q₀ ∈ γ'
    have hSub : P₀ ⊆ (Finset.Icc 1 Np).biUnion fun m => atomClusters {q₀} m := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀γ⟩
      rcases mem_BulkBox.mp hBox with ⟨hSubAll, hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card,
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_card hSubAll⟩,
        mem_atomClusters_iff.mpr ⟨hSubAll, rfl, fun q hq => ⟨q₀, hq₀γ, Finset.mem_singleton_self q₀, hConn q₀ hq₀γ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 Np : Set ℕ) fun m => atomClusters {q₀} m :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((mem_atomClusters_iff.mp h1).2.1.symm.trans (mem_atomClusters_iff.mp h2).2.1)
    have h2le : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 129 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hTerm : ∀ m ∈ Finset.Icc 1 Np,
        ∑ γ' ∈ atomClusters {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      have hcR : ((atomClusters {q₀} m).card : ℝ) ≤ 2 * ((2 : ℝ) ^ 128) ^ m := by
        have hc := card_atomClusters_le m ({q₀} : Finset (OrbitAtom L)) (Finset.singleton_subset_iff.mpr hq₀)
        simp only [Finset.card_singleton, pow_one] at hc
        have h := (Nat.cast_le (α := ℝ)).mpr hc
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      calc ∑ γ' ∈ atomClusters {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ))
          = ((atomClusters {q₀} m).card : ℝ) * (ε * Real.exp 2) ^ m := by
            rw [Finset.sum_congr rfl fun γ' hγ' => (show ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) = (ε * Real.exp 2) ^ m by
              rw [(mem_atomClusters_iff.mp hγ').2.1, mul_pow, ← Real.exp_nat_mul]; ring_nf)]; simp
        _ ≤ (2 * ((2 : ℝ) ^ 128) ^ m) * (ε * Real.exp 2) ^ m := mul_le_mul_of_nonneg_right hcR (by positivity)
        _ ≤ (2 * ((2 : ℝ) ^ 129) ^ m) * (ε * Real.exp 2) ^ m := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2le m) (by positivity)) (by positivity)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow, huEq, mul_comm ε, mul_assoc]
    calc ∑ γ' ∈ P₀, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 Np, ∑ γ' ∈ atomClusters {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans (by rw [Finset.sum_biUnion hDisjM])
      _ ≤ 2 * ∑ m ∈ Finset.Icc 1 Np, u ^ m := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hTerm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le' hu0 (by linarith) Np) (by norm_num)
      _ ≤ 4 * u := by linarith
  refine ⟨hPinned2, fun γ₁ hγ₁ => ?_⟩
  have hγ₁Sub := (mem_BulkBox.mp hγ₁).1
  have hSub : (BulkBox L).filter (bulkIncompatR γ₁) ⊆
      γ₁.biUnion fun p => (atomNbhd p).biUnion fun q₀ => (BulkBox L).filter fun r => q₀ ∈ r := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hBox, hInc⟩
    have hPair : ∃ p ∈ γ₁, ∃ q₀ ∈ r, atomAdj p q₀ := by
      rcases hInc with rfl | hNdisj
      · obtain ⟨p, hp⟩ := (mem_BulkBox.mp hγ₁).2.1
        obtain ⟨v, hv⟩ := atomSites_nonempty (hγ₁Sub hp)
        exact ⟨p, hp, p, hp, Finset.not_disjoint_iff.mpr ⟨v, hv, hv⟩⟩
      · rcases Finset.not_disjoint_iff.mp hNdisj with ⟨v, hv1, hv2⟩
        rcases Finset.mem_biUnion.mp hv1 with ⟨p, hp, hvp⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨q₀, hq₀, hvq⟩
        exact ⟨p, hp, q₀, hq₀, Finset.not_disjoint_iff.mpr ⟨v, hvp, hvq⟩⟩
    rcases hPair with ⟨p, hp, q₀, hq₀, hAdj⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀,
      Finset.mem_filter.mpr ⟨(mem_BulkBox.mp hBox).1 hq₀, hAdj⟩, Finset.mem_filter.mpr ⟨hBox, hq₀⟩⟩⟩
  calc ∑ r ∈ (BulkBox L).filter (bulkIncompatR γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ))
      ≤ ∑ p ∈ γ₁, ∑ q₀ ∈ atomNbhd p, ∑ r ∈ (BulkBox L).filter (fun r => q₀ ∈ r),
          ε ^ r.card * Real.exp (2 * (r.card : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans
          ((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
            (Finset.sum_le_sum fun _ _ => SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity))
    _ ≤ ∑ _p ∈ γ₁, (512 * u) := Finset.sum_le_sum fun p hp =>
        (Finset.sum_le_sum fun q₀ hq₀ => hPinned2 q₀ (atomNbhd_subset p hq₀)).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : ((atomNbhd p).card : ℝ) ≤ 128 := by exact_mod_cast card_atomNbhd_le (hγ₁Sub hp)
          nlinarith)
    _ = 512 * u * (γ₁.card : ℝ) := by simp [mul_comm]

private lemma d1_03_rectLoopCoord03_le_rectVertAt (rp : RectParams L) (a b : Fin rp.perim) :
    d1_03 (rectLoopCoord03 rp.R rp.T a.1) (rectLoopCoord03 rp.R rp.T b.1) ≤
      d1_03 ((rectVertAt rp a 0).1, (rectVertAt rp a 3).1) ((rectVertAt rp b 0).1, (rectVertAt rp b 3).1) + 2 := by
  have h1 : ∀ k : Fin rp.perim,
      d1_03 (rectLoopCoord03 rp.R rp.T k.1) ((rectVertAt rp k 0).1 - rp.x₀, (rectVertAt rp k 3).1 - rp.t₀) ≤ 1 := fun k => by
    have hk : k.1 < 2 * (rp.R + rp.T) := k.2
    unfold d1_03 rectLoopCoord03 rectVertAt
    split_ifs <;> simp <;> omega
  have hshift : d1_03 ((rectVertAt rp a 0).1 - rp.x₀, (rectVertAt rp a 3).1 - rp.t₀)
        ((rectVertAt rp b 0).1 - rp.x₀, (rectVertAt rp b 3).1 - rp.t₀) =
      d1_03 ((rectVertAt rp a 0).1, (rectVertAt rp a 3).1) ((rectVertAt rp b 0).1, (rectVertAt rp b 3).1) := by
    have hge : ∀ k : Fin rp.perim, rp.x₀ ≤ (rectVertAt rp k 0).1 ∧ rp.t₀ ≤ (rectVertAt rp k 3).1 := fun k => by
      unfold rectVertAt; split_ifs <;> simp
    have ha := hge a; have hb := hge b; unfold d1_03; omega
  have ht1 := d1_03_triangle (rectLoopCoord03 rp.R rp.T a.1)
    ((rectVertAt rp a 0).1 - rp.x₀, (rectVertAt rp a 3).1 - rp.t₀) (rectLoopCoord03 rp.R rp.T b.1)
  have ht2 := d1_03_triangle ((rectVertAt rp a 0).1 - rp.x₀, (rectVertAt rp a 3).1 - rp.t₀)
    ((rectVertAt rp b 0).1 - rp.x₀, (rectVertAt rp b 3).1 - rp.t₀) (rectLoopCoord03 rp.R rp.T b.1)
  have hsym := d1_03_symm ((rectVertAt rp b 0).1 - rp.x₀, (rectVertAt rp b 3).1 - rp.t₀) (rectLoopCoord03 rp.R rp.T b.1)
  have ha1 := h1 a; have hb1 := h1 b; omega

theorem crossDom_rectLoop_orbit (rp : RectParams L) {ε u : ℝ} (hε0 : 0 ≤ ε)
    (huEq : u = (2 : ℝ) ^ 129 * Real.exp 2 * ε) (huHalf : u ≤ 1 / 2) :
    ∀ γ₁ ∈ BulkBox L,
      ∑ r ∈ (BulkBox L).filter (crossRelS rp γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤
        18944 * u * (γ₁.card : ℝ) := by
  have hu0 : 0 ≤ u := by rw [huEq]; positivity
  have huDiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
  set Np := (allOrbitAtoms L).card
  intro γ₁ hγ₁
  by_cases hT1 : (touchIdx rp γ₁).Nonempty
  · set a₀ := (touchIdx rp γ₁).min' hT1
    have ha₀Mem := Finset.min'_mem _ hT1
    have ha₀Lt : a₀ < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp ha₀Mem).1
    have ha₀V : rectVertAt rp ⟨a₀, ha₀Lt⟩ ∈ polymerSites γ₁ := (Finset.mem_filter.mp ha₀Mem).2.2
    set p₀ := rectLoopCoord03 rp.R rp.T a₀
    set Slice : ℕ → Finset (Finset (OrbitAtom L)) := fun m₂ =>
      ((BulkBox L).filter (crossRelS rp γ₁)).filter fun r => r.card = m₂
    have hSubSlice : (BulkBox L).filter (crossRelS rp γ₁) ⊆ (Finset.Icc 1 Np).biUnion Slice := fun r hr =>
      Finset.mem_biUnion.mpr ⟨r.card,
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (mem_BulkBox.mp (Finset.mem_filter.mp hr).1).2.1,
          Finset.card_le_card (mem_BulkBox.mp (Finset.mem_filter.mp hr).1).1⟩,
        Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hDisjS : Set.PairwiseDisjoint (Finset.Icc 1 Np : Set ℕ) Slice :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hCardSlice : ∀ m₂ ∈ Finset.Icc 1 Np,
        ((Slice m₂).card : ℝ) ≤ 9472 * (γ₁.card : ℝ) * ((2 : ℝ) ^ 129) ^ m₂ := fun m₂ hm₂ => by
      have hm₁ : 1 ≤ γ₁.card := Finset.card_pos.mpr (mem_BulkBox.mp hγ₁).2.1
      have hm₂Pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      set D := 4 * γ₁.card + 2 * m₂ + 12
      set Ball := (Finset.range rp.perim).filter fun c => d1_03 p₀ (rectLoopCoord03 rp.R rp.T c) ≤ D
      have hCover : Slice m₂ ⊆ Ball.attach.biUnion fun c =>
          ((allOrbitAtoms L).filter fun q =>
            rectVertAt rp ⟨c.1, Finset.mem_range.mp (Finset.mem_filter.mp c.2).1⟩ ∈ atomSites q).biUnion
            fun q₀ => atomClusters {q₀} m₂ := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrF, hrm₂⟩
        rcases Finset.mem_filter.mp hrF with ⟨hrBox, ⟨a, ha, b, hb, c, hc, d, hd, hord⟩⟩
        have haLt : a < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbLt : b < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hcLt : c < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
        have hdLt : d < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        have hγ₁P := mem_BulkBox.mp hγ₁; have hrP := mem_BulkBox.mp hrBox
        have hd1ab : d1_03 (rectLoopCoord03 rp.R rp.T a) (rectLoopCoord03 rp.R rp.T b) ≤ 2 * γ₁.card + 2 :=
          (d1_03_rectLoopCoord03_le_rectVertAt rp ⟨a, haLt⟩ ⟨b, hbLt⟩).trans
            (Nat.add_le_add_right (d1_03_le_of_atom_connected hγ₁P.1 hγ₁P.2.2
              (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2) 2)
        have hd1cd : d1_03 (rectLoopCoord03 rp.R rp.T c) (rectLoopCoord03 rp.R rp.T d) ≤ 2 * m₂ + 2 :=
          (d1_03_rectLoopCoord03_le_rectVertAt rp ⟨c, hcLt⟩ ⟨d, hdLt⟩).trans
            (Nat.add_le_add_right (hrm₂ ▸ d1_03_le_of_atom_connected hrP.1 hrP.2.2
              (Finset.mem_filter.mp hc).2.2 (Finset.mem_filter.mp hd).2.2) 2)
        have hd1a0a : d1_03 p₀ (rectLoopCoord03 rp.R rp.T a) ≤ 2 * γ₁.card + 2 :=
          (d1_03_rectLoopCoord03_le_rectVertAt rp ⟨a₀, ha₀Lt⟩ ⟨a, haLt⟩).trans
            (Nat.add_le_add_right (d1_03_le_of_atom_connected hγ₁P.1 hγ₁P.2.2
              ha₀V (Finset.mem_filter.mp ha).2.2) 2)
        have hd1ac : d1_03 (rectLoopCoord03 rp.R rp.T a) (rectLoopCoord03 rp.R rp.T c) ≤ 2 * γ₁.card + 2 * m₂ + 10 := by
          rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact (rectLoopCoord03_crossing_d1_le h1 h2 h3 hdLt).trans (by omega)
          · rw [d1_03_symm]; exact (rectLoopCoord03_crossing_d1_le h1 h2 h3 hbLt).trans (by omega)
        have hcBall : c ∈ Ball := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcLt,
          (d1_03_triangle p₀ (rectLoopCoord03 rp.R rp.T a) (rectLoopCoord03 rp.R rp.T c)).trans (by omega)⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2.2 with ⟨q₀, hq₀r, hcq₀⟩
        refine Finset.mem_biUnion.mpr ⟨⟨c, hcBall⟩, Finset.mem_attach _ _,
          Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hrP.1 hq₀r, hcq₀⟩,
            mem_atomClusters_iff.mpr ⟨hrP.1, hrm₂, fun q hq => ⟨q₀, hq₀r, Finset.mem_singleton_self q₀, hrP.2.2 q₀ hq₀r q hq⟩⟩⟩⟩
      have hCardNat : (Slice m₂).card ≤ 9472 * γ₁.card * (2 ^ 129) ^ m₂ := by
        have hStep1 : (Slice m₂).card ≤ Ball.card * (32 * (2 * (2 ^ 128) ^ m₂)) :=
          (Finset.card_le_card hCover).trans <| Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun c _ =>
            Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun q₀ hq₀ => by
              have hc := card_atomClusters_le m₂ ({q₀} : Finset (OrbitAtom L))
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq₀).1)
              simpa using hc).trans (by
                simp only [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ (card_atomsTouchingSite_le _)))).trans (by simp)
        have hBallLe : Ball.card ≤ 148 * γ₁.card * m₂ :=
          (card_rectLoop_ball_le rp.R rp.T p₀ D).trans (by dsimp only [D]; nlinarith)
        calc (Slice m₂).card ≤ (148 * γ₁.card * m₂) * (32 * (2 * (2 ^ 128) ^ m₂)) :=
              hStep1.trans (Nat.mul_le_mul_right _ hBallLe)
          _ = 9472 * γ₁.card * (m₂ * (2 ^ 128) ^ m₂) := by ring
          _ ≤ 9472 * γ₁.card * (2 ^ m₂ * (2 ^ 128) ^ m₂) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
          _ = 9472 * γ₁.card * (2 ^ 129) ^ m₂ := by rw [← mul_pow, show 2 * 2 ^ 128 = 2 ^ 129 by rw [← pow_succ']]
      have h := (Nat.cast_le (α := ℝ)).mpr hCardNat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    calc ∑ r ∈ (BulkBox L).filter (crossRelS rp γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ))
        ≤ ∑ m₂ ∈ Finset.Icc 1 Np, ∑ r ∈ Slice m₂, ε ^ r.card * Real.exp (2 * (r.card : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSubSlice fun _ _ _ => by positivity).trans
            (by rw [Finset.sum_biUnion hDisjS])
      _ ≤ 9472 * (γ₁.card : ℝ) * ∑ m₂ ∈ Finset.Icc 1 Np, u ^ m₂ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₂ hm₂ => ?_
          rw [Finset.sum_congr rfl fun r hr => (show ε ^ r.card * Real.exp (2 * (r.card : ℝ)) = (ε * Real.exp 2) ^ m₂ by
            rw [(Finset.mem_filter.mp hr).2, mul_pow, ← Real.exp_nat_mul]; ring_nf)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ((Slice m₂).card : ℝ) * (ε * Real.exp 2) ^ m₂
              ≤ (9472 * (γ₁.card : ℝ) * ((2 : ℝ) ^ 129) ^ m₂) * (ε * Real.exp 2) ^ m₂ :=
                mul_le_mul_of_nonneg_right (hCardSlice m₂ hm₂) (by positivity)
            _ = 9472 * (γ₁.card : ℝ) * u ^ m₂ := by
                rw [mul_assoc, ← mul_pow, huEq, mul_comm ε, ← mul_assoc ((2 : ℝ) ^ 129)]
      _ ≤ 9472 * (γ₁.card : ℝ) * (u / (1 - u)) :=
          mul_le_mul_of_nonneg_left (geom_Icc_sum_le' hu0 (by linarith) Np) (by positivity)
      _ ≤ 18944 * u * (γ₁.card : ℝ) := by nlinarith
  · have hEmp : (BulkBox L).filter (crossRelS rp γ₁) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
      not_crosses_empty_right _ (crosses_symm (by
        simpa [crossRelS, Finset.not_nonempty_iff_eq_empty.mp hT1] using (Finset.mem_filter.mp hr).2))
    rw [hEmp, Finset.sum_empty]; positivity

end OrbitDomination

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
