/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4DiscretePoincare
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerLogTelescoping

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Low-Temperature 3-Cube Cocycle Polymers & Kotecký–Preiss Convergence

Constructs the low-temperature (large-`β`) excited-plaquette polymer representation of 4D pure
`ℤ₂` Wilson lattice gauge theory under 3-cube adjacency in `ℤ⁴`:

1. **3-Cube Incidence & Degree (`≤ 20`):** Every 4D plaquette lies in 4 elementary 3-cubes
   (`incidentCubesZ4`), each 3-cube has 6 faces, giving uniform 3-cube adjacency degree `≤ 20`
   (`card_cubeNeighborsZ4_le_twenty`) and unit coordinate step (`plaqSite_step_of_sharesCube`).
2. **Exact Low-Temperature Polymer Ratio (`wilsonRectBulkExpect_eq_polymerZR_ratio`):**
   Decomposing any mod-2 closed excited-plaquette set `ω ∈ closedCocyclesInBox lo L` into its
   `sharesCubeZ4`-connected components yields individually closed cocycle polymers
   `γ ∈ cocyclePolymers lo L` and rewrites `wilsonRectBulkExpect` identically as a ratio of
   `PolymerLogTelescoping.polymerZR` partition functions.
3. **Klarner–Peierls Counting & Uniform `KoteckyPreissCond` (`koteckyPreissCond_lowTemp`):**
   Proves uniform Kotecký–Preiss convergence whenever `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`,
   together with the exact two-activity comparison lower bound
   `polymerZR_ratio_ge_of_agree_outside`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open scoped BigOperators

/-! ### 1. 3-Cube Incidence, Adjacency & Uniform Degree Bound (`≤ 20`) -/

/-- The 4 elementary 3-cubes in `ℤ⁴` containing a given plaquette `p`. -/
def incidentCubesZ4 (p : PlaqZ4) : Finset Cube3Z4 :=
  match p.1.1.1.1, p.1.1.2.1 with
  | 0, 1 => {(3, p.2), (3, unstepZ4 p.2 2), (2, p.2), (2, unstepZ4 p.2 3)}
  | 0, 2 => {(3, p.2), (3, unstepZ4 p.2 1), (1, p.2), (1, unstepZ4 p.2 3)}
  | 0, 3 => {(2, p.2), (2, unstepZ4 p.2 1), (1, p.2), (1, unstepZ4 p.2 2)}
  | 1, 2 => {(3, p.2), (3, unstepZ4 p.2 0), (0, p.2), (0, unstepZ4 p.2 3)}
  | 1, 3 => {(2, p.2), (2, unstepZ4 p.2 0), (0, p.2), (0, unstepZ4 p.2 2)}
  | 2, 3 => {(1, p.2), (1, unstepZ4 p.2 0), (0, p.2), (0, unstepZ4 p.2 1)}
  | _, _ => ∅

lemma card_incidentCubesZ4_le_four (p : PlaqZ4) : (incidentCubesZ4 p).card ≤ 4 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  have h4 : ∀ (a b c d : Cube3Z4), ({a, b, c, d} : Finset Cube3Z4).card ≤ 4 := fun a b c d =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    try (exfalso; revert hlt; decide)
  all_goals exact h4 _ _ _ _

lemma mem_faces_of_mem_incidentCubesZ4 {p : PlaqZ4} {c : Cube3Z4} (h : c ∈ incidentCubesZ4 p) :
    p ∈ cube3FacesZ4 c := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    simp [incidentCubesZ4] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    simp [cube3FacesZ4, cube3Dirs, stepZ4_unstepZ4]

lemma mem_incidentCubesZ4_of_mem_faces {p : PlaqZ4} {c : Cube3Z4} (h : p ∈ cube3FacesZ4 c) :
    c ∈ incidentCubesZ4 p := by
  rcases c with ⟨σ, w⟩
  fin_cases σ <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    simp only [cube3FacesZ4, cube3Dirs, Finset.mem_insert, Finset.mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [incidentCubesZ4, unstepZ4_stepZ4]

lemma mem_incidentCubesZ4_iff {p : PlaqZ4} {c : Cube3Z4} :
    c ∈ incidentCubesZ4 p ↔ p ∈ cube3FacesZ4 c :=
  ⟨mem_faces_of_mem_incidentCubesZ4, mem_incidentCubesZ4_of_mem_faces⟩

/-- Two plaquettes in `ℤ⁴` are 3-cube adjacent iff they lie on a common elementary 3-cube. -/
def sharesCubeZ4 (p q : PlaqZ4) : Prop := ∃ c ∈ incidentCubesZ4 p, q ∈ cube3FacesZ4 c
instance instDecidableRelSharesCubeZ4 : DecidableRel sharesCubeZ4 := fun _ _ => by unfold sharesCubeZ4; infer_instance

lemma sharesCubeZ4_iff {p q : PlaqZ4} :
    sharesCubeZ4 p q ↔ ∃ c : Cube3Z4, p ∈ cube3FacesZ4 c ∧ q ∈ cube3FacesZ4 c :=
  ⟨fun ⟨c, hc, hq⟩ => ⟨c, mem_faces_of_mem_incidentCubesZ4 hc, hq⟩,
   fun ⟨c, hp, hq⟩ => ⟨c, mem_incidentCubesZ4_of_mem_faces hp, hq⟩⟩

lemma sharesCubeZ4_refl (p : PlaqZ4) : sharesCubeZ4 p p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    try (exfalso; revert hlt; decide)
  · exact ⟨(3, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩
  · exact ⟨(3, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩
  · exact ⟨(2, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩
  · exact ⟨(3, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩
  · exact ⟨(2, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩
  · exact ⟨(1, v), by simp [incidentCubesZ4], by simp [cube3FacesZ4, cube3Dirs]⟩

lemma sharesCubeZ4_symm {p q : PlaqZ4} (h : sharesCubeZ4 p q) : sharesCubeZ4 q p := by
  rw [sharesCubeZ4_iff] at h ⊢; rcases h with ⟨c, hp, hq⟩; exact ⟨c, hq, hp⟩

/-- The `≤ 20` plaquettes distinct from `p` that share an elementary 3-cube with `p`. -/
def cubeNeighborsZ4 (p : PlaqZ4) : Finset PlaqZ4 := ((incidentCubesZ4 p).biUnion cube3FacesZ4).erase p

lemma mem_cubeNeighborsZ4_iff {p q : PlaqZ4} : q ∈ cubeNeighborsZ4 p ↔ q ≠ p ∧ sharesCubeZ4 p q := by
  simp only [cubeNeighborsZ4, Finset.mem_erase, Finset.mem_biUnion, sharesCubeZ4]

/-- **Uniform 4D 3-Cube Adjacency Degree Bound (`≤ 20`):** Dual to the link-adjacency bound `≤ 20`. -/
theorem card_cubeNeighborsZ4_le_twenty (p : PlaqZ4) : (cubeNeighborsZ4 p).card ≤ 20 := by
  have hSub : cubeNeighborsZ4 p ⊆ (incidentCubesZ4 p).biUnion (fun c => (cube3FacesZ4 c).erase p) := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hB⟩; rcases Finset.mem_biUnion.mp hB with ⟨c, hc, hqc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_erase.mpr ⟨hne, hqc⟩⟩
  calc (cubeNeighborsZ4 p).card
      ≤ ((incidentCubesZ4 p).biUnion (fun c => (cube3FacesZ4 c).erase p)).card := Finset.card_le_card hSub
    _ ≤ ∑ c ∈ incidentCubesZ4 p, ((cube3FacesZ4 c).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ incidentCubesZ4 p, 5 := Finset.sum_le_sum fun c hc => by
        rw [Finset.card_erase_of_mem (mem_faces_of_mem_incidentCubesZ4 hc)]
        have := card_cube3FacesZ4_le_six c; omega
    _ = (incidentCubesZ4 p).card * 5 := by simp
    _ ≤ 20 := by have := card_incidentCubesZ4_le_four p; omega

/-- Unit coordinate step for `sharesCubeZ4`: base coordinates differ by at most `1`. -/
lemma plaqSite_step_of_sharesCube {p q : PlaqZ4} (h : sharesCubeZ4 p q) (α : Fin 4) :
    p.2 α - 1 ≤ q.2 α ∧ q.2 α ≤ p.2 α + 1 := by
  have hFace : ∀ {c : Cube3Z4} {r : PlaqZ4}, r ∈ cube3FacesZ4 c → c.2 α ≤ r.2 α ∧ r.2 α ≤ c.2 α + 1 := fun {c} {r} hr => by
    rcases c with ⟨σ, w⟩
    fin_cases σ <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      simp only [cube3FacesZ4, cube3Dirs, Finset.mem_insert, Finset.mem_singleton] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases α <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp [stepZ4]
  rcases sharesCubeZ4_iff.mp h with ⟨c, hp, hq⟩
  have := hFace hp; have := hFace hq; omega

/-! ### 2. 3-Cube Connected Clusters, Cocycle Polymers & Exact Polymer Ratio -/

def cubeAdjInZ4 (S : Finset PlaqZ4) (p q : PlaqZ4) : Prop := p ∈ S ∧ q ∈ S ∧ sharesCubeZ4 p q
def IsCubeConnectedZ4 (S : Finset PlaqZ4) : Prop := ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (cubeAdjInZ4 S) p q

lemma cubeAdjInZ4_symm {S : Finset PlaqZ4} {p q : PlaqZ4} (h : cubeAdjInZ4 S p q) : cubeAdjInZ4 S q p :=
  ⟨h.2.1, h.1, sharesCubeZ4_symm h.2.2⟩
lemma cubeReach_symm {S : Finset PlaqZ4} {p q : PlaqZ4} (h : Relation.ReflTransGen (cubeAdjInZ4 S) p q) :
    Relation.ReflTransGen (cubeAdjInZ4 S) q p := by
  induction h with | refl => exact .refl | @tail _ _ _ hab ih => exact .head (cubeAdjInZ4_symm hab) ih

/-- A nonempty 3-cube-connected plaquette cluster in `ℤ⁴`. -/
structure CubeClusterZ4 where
  plaqs : Finset PlaqZ4
  nonempty : plaqs.Nonempty
  connected : IsCubeConnectedZ4 plaqs

@[ext] lemma CubeClusterZ4.ext {γ₁ γ₂ : CubeClusterZ4} (h : γ₁.plaqs = γ₂.plaqs) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr
instance instDecidableEqCubeClusterZ4 : DecidableEq CubeClusterZ4 := fun γ₁ γ₂ =>
  decidable_of_iff (γ₁.plaqs = γ₂.plaqs) ⟨CubeClusterZ4.ext, congrArg CubeClusterZ4.plaqs⟩

/-- Two 3-cube clusters are incompatible iff they share a 3-cube. -/
def incompatCube (γ₁ γ₂ : CubeClusterZ4) : Prop := ∃ p ∈ γ₁.plaqs, ∃ q ∈ γ₂.plaqs, sharesCubeZ4 p q
instance instDecidableRelIncompatCube : DecidableRel incompatCube := fun _ _ => by unfold incompatCube; infer_instance
lemma incompatCube_refl (γ : CubeClusterZ4) : incompatCube γ γ := let ⟨p, hp⟩ := γ.nonempty; ⟨p, hp, p, hp, sharesCubeZ4_refl p⟩
lemma incompatCube_symm (γ₁ γ₂ : CubeClusterZ4) (h : incompatCube γ₁ γ₂) : incompatCube γ₂ γ₁ :=
  let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, sharesCubeZ4_symm hs⟩

/-- All mod-2 closed 3-cube-connected cocycle polymers in `[lo, lo + L]`. -/
noncomputable def cocyclePolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset CubeClusterZ4 := by
  classical
  exact (shiftedBoxPlaqs lo L).powerset.filterMap
    (fun S => if h : S.Nonempty ∧ IsCubeConnectedZ4 S ∧ (∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S c = 0)
      then some ⟨S, h.1, h.2.1⟩ else none)
    (fun S₁ S₂ γ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsCubeConnectedZ4 S₁ ∧ (∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S₁ c = 0)
      · by_cases c2 : S₂.Nonempty ∧ IsCubeConnectedZ4 S₂ ∧ (∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S₂ c = 0)
        · simp only [dif_pos c1, dif_pos c2, Option.mem_def, Option.some.injEq] at h₁ h₂
          exact (congrArg CubeClusterZ4.plaqs h₁).trans (congrArg CubeClusterZ4.plaqs h₂).symm
        · simp only [dif_neg c2, Option.not_mem_none] at h₂
      · simp only [dif_neg c1, Option.not_mem_none] at h₁)

lemma mem_cocyclePolymers_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {γ : CubeClusterZ4} :
    γ ∈ cocyclePolymers lo L ↔ γ.plaqs ⊆ shiftedBoxPlaqs lo L ∧ ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 γ.plaqs c = 0 := by
  classical simp only [cocyclePolymers, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, hSub, hEq⟩
    by_cases h : S.Nonempty ∧ IsCubeConnectedZ4 S ∧ (∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S c = 0)
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact ⟨hSub, h.2.2⟩
    · simp [dif_neg h] at hEq
  · rintro ⟨hSub, hCl⟩; exact ⟨γ.plaqs, hSub, by rw [dif_pos ⟨γ.nonempty, γ.connected, hCl⟩]⟩

/-- Low-temperature Boltzmann activity `e^{-2β |γ|}`. -/
noncomputable def lowTempActivity (β : ℝ) (γ : CubeClusterZ4) : ℝ :=
  (Real.exp (-2 * β)) ^ γ.plaqs.card

/-- Low-temperature Wilson-loop-signed activity `(-1)^{|γ ∩ rect|} e^{-2β |γ|}`. -/
noncomputable def lowTempWilsonActivity (rect : Finset PlaqZ4) (β : ℝ) (γ : CubeClusterZ4) : ℝ :=
  z2Spin (∑ _p ∈ γ.plaqs ∩ rect, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ γ.plaqs.card

lemma abs_lowTempWilsonActivity (rect : Finset PlaqZ4) (β : ℝ) (γ : CubeClusterZ4) :
    |lowTempWilsonActivity rect β γ| = lowTempActivity β γ := by
  unfold lowTempWilsonActivity lowTempActivity
  rw [abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)]
  rcases z2_cases (∑ _p ∈ γ.plaqs ∩ rect, (1 : ZMod 2)) with h | h <;> simp [h, z2Spin_zero, z2Spin_one]

lemma abs_lowTempActivity (β : ℝ) (γ : CubeClusterZ4) :
    |lowTempActivity β γ| = lowTempActivity β γ :=
  abs_of_pos (pow_pos (Real.exp_pos _) _)

private lemma cube_compatible_biUnion_inj {Γ₁ Γ₂ : Finset CubeClusterZ4}
    (h₁ : IsCompatible incompatCube Γ₁) (h₂ : IsCompatible incompatCube Γ₂)
    (hEq : Γ₁.biUnion CubeClusterZ4.plaqs = Γ₂.biUnion CubeClusterZ4.plaqs) : Γ₁ = Γ₂ := by
  have hSub : ∀ {A B : Finset CubeClusterZ4}, IsCompatible incompatCube A → IsCompatible incompatCube B →
      A.biUnion CubeClusterZ4.plaqs = B.biUnion CubeClusterZ4.plaqs → A ⊆ B := fun {A B} hA hB hAB γ₁ hγ₁ => by
    rcases γ₁.nonempty with ⟨p₀, hp₀⟩
    rcases Finset.mem_biUnion.mp (hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp₀⟩) with ⟨γ₂, hγ₂, hp₀γ₂⟩
    have hWalk : ∀ {C D : Finset CubeClusterZ4} {a b : CubeClusterZ4}, IsCompatible incompatCube D →
        C.biUnion CubeClusterZ4.plaqs = D.biUnion CubeClusterZ4.plaqs → a ∈ C → b ∈ D → p₀ ∈ b.plaqs →
        ∀ {q}, Relation.ReflTransGen (cubeAdjInZ4 a.plaqs) p₀ q → q ∈ b.plaqs := by
      intro C D a b hD hCD ha hb hp0b q hP; induction hP with
      | refl => exact hp0b
      | @tail x y _ hxy ih =>
        rcases Finset.mem_biUnion.mp (hCD ▸ Finset.mem_biUnion.mpr ⟨a, ha, hxy.2.1⟩) with ⟨b', hb', hyb'⟩
        exact (Classical.byContradiction fun hne => hD b hb b' hb' hne ⟨x, ih, y, hyb', hxy.2.2⟩ : b = b') ▸ hyb'
    exact CubeClusterZ4.ext (Finset.Subset.antisymm (fun q hq => hWalk hB hAB hγ₁ hγ₂ hp₀γ₂ (γ₁.connected p₀ hp₀ q hq))
      (fun q hq => hWalk hA hAB.symm hγ₂ hγ₁ hp₀ (γ₂.connected p₀ hp₀γ₂ q hq))) ▸ hγ₂
  exact Finset.Subset.antisymm (hSub h₁ h₂ hEq) (hSub h₂ h₁ hEq.symm)

private lemma cube_pairwiseDisjoint_of_compatible {Γ : Finset CubeClusterZ4} (h : IsCompatible incompatCube Γ) :
    (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
  Finset.disjoint_left.mpr fun p hp1 hp2 => h γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesCubeZ4_refl p⟩

private lemma exists_cube_compatible_decomp {lo : SiteZ4} {L : Fin 4 → ℕ} {ω : Finset PlaqZ4}
    (hω : ω ∈ closedCocyclesInBox lo L) :
    ∃ Γ, ∃ (_ : Γ ∈ (cocyclePolymers lo L).powerset.filter (IsCompatible incompatCube)),
      Γ.biUnion CubeClusterZ4.plaqs = ω := by
  classical
  rcases Finset.mem_filter.mp hω with ⟨hSubPow, hCl⟩; have hSub := Finset.mem_powerset.mp hSubPow
  let comp (p : PlaqZ4) : Finset PlaqZ4 := ω.filter (fun q => Relation.ReflTransGen (cubeAdjInZ4 ω) p q)
  have hCompMem : ∀ p ∈ ω, p ∈ comp p := fun p hp => Finset.mem_filter.mpr ⟨hp, .refl⟩
  have hCompConn : ∀ p ∈ ω, IsCubeConnectedZ4 (comp p) := fun p _ a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp p → Relation.ReflTransGen (cubeAdjInZ4 ω) x y → Relation.ReflTransGen (cubeAdjInZ4 (comp p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨Finset.mem_filter.mpr ⟨hstep.1, (Finset.mem_filter.mp hx).2.trans huv⟩,
          Finset.mem_filter.mpr ⟨hstep.2.1, (Finset.mem_filter.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((cubeReach_symm (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2)
  have hCompClosed : ∀ p ∈ ω, ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 (comp p) c = 0 := fun p _ c hc => by
    by_cases hHit : ∃ a ∈ comp p, a ∈ cube3FacesZ4 c
    · rcases hHit with ⟨a, ha, hac⟩
      have hRest : coboundaryZ4 (ω \ comp p) c = 0 := Finset.sum_eq_zero fun b hb => by
        simp [show b ∉ ω \ comp p from fun hb' => (Finset.mem_sdiff.mp hb').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb').1,
            (Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_sdiff.mp hb').1, sharesCubeZ4_iff.mpr ⟨c, hac, hb⟩⟩⟩)]
      have hC0 := hCl c hc
      rw [← Finset.union_sdiff_of_subset (Finset.filter_subset (fun q => Relation.ReflTransGen (cubeAdjInZ4 ω) p q) ω),
        coboundaryZ4_disjoint_union disjoint_sdiff_self_right, hRest, add_zero] at hC0; exact hC0
    · exact Finset.sum_eq_zero fun a ha => by simp [show a ∉ comp p from fun hac => hHit ⟨a, hac, ha⟩]
  let mkPoly : {p : PlaqZ4 // p ∈ ω} → CubeClusterZ4 := fun x => ⟨comp x.1, ⟨x.1, hCompMem x.1 x.2⟩, hCompConn x.1 x.2⟩
  let Γ : Finset CubeClusterZ4 := ω.attach.image mkPoly
  refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨⟨p, hp⟩, _, rfl⟩
    exact mem_cocyclePolymers_iff.mpr ⟨(Finset.filter_subset _ ω).trans hSub, hCompClosed p hp⟩
  · rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (cubeAdjInZ4 ω) p₁ p₂ :=
      ((Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hs⟩).trans
        (cubeReach_symm (Finset.mem_filter.mp hb).2)
    have hEqC : comp p₁ = comp p₂ := by
      ext q; simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hq, h1q⟩ => ⟨hq, (cubeReach_symm hp12).trans h1q⟩, fun ⟨hq, h2q⟩ => ⟨hq, hp12.trans h2q⟩⟩
    exact hne (CubeClusterZ4.ext hEqC)
  · ext q; simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨mkPoly ⟨q, hq⟩, ⟨q, hq, rfl⟩, hCompMem q hq⟩⟩

private lemma closedCocyclesInBox_sum_eq_polymerZR (lo : SiteZ4) (L : Fin 4 → ℕ)
    (f : Finset PlaqZ4 → ℝ) (hEmpty : f ∅ = 1)
    (hDisj : ∀ A B : Finset PlaqZ4, Disjoint A B → f (A ∪ B) = f A * f B) :
    (∑ ω ∈ closedCocyclesInBox lo L, f ω) =
      polymerZR incompatCube (fun γ => f γ.plaqs) (cocyclePolymers lo L) := by
  classical
  have hBiUnion : ∀ (Γ : Finset CubeClusterZ4), (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs →
      f (Γ.biUnion CubeClusterZ4.plaqs) = ∏ γ ∈ Γ, f γ.plaqs := by
    intro Γ; induction Γ using Finset.induction_on with
    | empty => intro _; simp [hEmpty]
    | insert γ Γ hγΓ ih =>
      intro hDisjP
      have hDisjSub : (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs :=
        fun a ha b hb hne => hDisjP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne
      have hD : Disjoint γ.plaqs (Γ.biUnion CubeClusterZ4.plaqs) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
          exact Finset.disjoint_left.mp (hDisjP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
            (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
      rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, hDisj _ _ hD, ih hDisjSub]
  unfold polymerZR
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion CubeClusterZ4.plaqs) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, fun c hc => ?_⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩
      exact (mem_cocyclePolymers_iff.mp (Finset.mem_powerset.mp hSub hγ)).1 hpγ
    · have hCobDisj : ∀ (Δ : Finset CubeClusterZ4), Δ ⊆ cocyclePolymers lo L →
          (Δ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs → coboundaryZ4 (Δ.biUnion CubeClusterZ4.plaqs) c = 0 := by
        intro Δ; induction Δ using Finset.induction_on with
        | empty => intro _ _; simp [coboundaryZ4]
        | insert γ Δ hγΔ ih =>
          intro hSubΔ hPΔ
          have hD : Disjoint γ.plaqs (Δ.biUnion CubeClusterZ4.plaqs) :=
            Finset.disjoint_left.mpr fun p hp1 hp2 => by
              rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
              exact Finset.disjoint_left.mp (hPΔ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ')
                (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
          rw [Finset.biUnion_insert, coboundaryZ4_disjoint_union hD,
            (mem_cocyclePolymers_iff.mp (hSubΔ (Finset.mem_insert_self _ _))).2 c hc,
            ih (fun x hx => hSubΔ (Finset.mem_insert_of_mem hx))
              (fun a ha b hb hne => hPΔ (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne),
            add_zero]
      exact hCobDisj Γ (Finset.mem_powerset.mp hSub) (cube_pairwiseDisjoint_of_compatible hComp)
  · intro Γ₁ h₁ Γ₂ h₂ hEq
    exact cube_compatible_biUnion_inj (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
  · intro ω hω; exact exists_cube_compatible_decomp hω
  · intro Γ hΓ; exact (hBiUnion Γ (cube_pairwiseDisjoint_of_compatible (Finset.mem_filter.mp hΓ).2)).symm

/-- **Exact Low-Temperature Polymer Partition-Function Ratio:** Expresses `wilsonRectBulkExpect`
on any box `[lo, lo + L]` containing `(v₀, R, T)` as an exact ratio of `polymerZR` over
`cocyclePolymers lo L`. -/
theorem wilsonRectBulkExpect_eq_polymerZR_ratio (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hIn : RectInBox lo L v₀ R T) (β : ℝ) :
    wilsonRectBulkExpect lo L v₀ R T β =
      polymerZR incompatCube (lowTempWilsonActivity (rectPlaqAtZ4 v₀ R T) β) (cocyclePolymers lo L) /
      polymerZR incompatCube (lowTempActivity β) (cocyclePolymers lo L) := by
  rw [wilsonRectBulkExpect_eq_cocycle_ratio lo L v₀ R T hIn β]
  have hNum := closedCocyclesInBox_sum_eq_polymerZR lo L
    (fun ω => z2Spin (∑ _p ∈ ω ∩ rectPlaqAtZ4 v₀ R T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card)
    (by simp [z2Spin_zero])
    (fun A B hAB => by
      have hDisjI : Disjoint (A ∩ rectPlaqAtZ4 v₀ R T) (B ∩ rectPlaqAtZ4 v₀ R T) :=
        Finset.disjoint_left.mpr fun p hpA hpB => Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hpA).1 (Finset.mem_inter.mp hpB).1
      rw [Finset.union_inter_distrib_right, Finset.sum_union hDisjI, z2Spin_add, Finset.card_union_of_disjoint hAB, pow_add]; ring)
  have hDen := closedCocyclesInBox_sum_eq_polymerZR lo L (fun ω => (Real.exp (-2 * β)) ^ ω.card)
    (by simp) (fun A B hAB => by rw [Finset.card_union_of_disjoint hAB, pow_add])
  rw [hNum, hDen]; rfl

/-! ### 3. 3-Cube Klarner–Peierls Counting & Uniform `KoteckyPreissCond` -/

noncomputable def cubeFrontierClusters (U F : Finset PlaqZ4) (m : ℕ) : Finset (Finset PlaqZ4) := by
  classical exact U.powerset.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (cubeAdjInZ4 S) p q

lemma mem_cubeFrontierClusters_iff {U F S : Finset PlaqZ4} {m : ℕ} :
    S ∈ cubeFrontierClusters U F m ↔ S ⊆ U ∧ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (cubeAdjInZ4 S) p q := by
  classical simp [cubeFrontierClusters]

/-- Uniform 4D Klarner–Peierls frontier counting under 3-cube adjacency (`degree ≤ 20`). -/
theorem card_cubeFrontierClusters_le (U : Finset PlaqZ4) :
    ∀ (m : ℕ) (F : Finset PlaqZ4), (cubeFrontierClusters U F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    calc (cubeFrontierClusters U F 0).card ≤ ({∅} : Finset (Finset PlaqZ4)).card :=
            Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_cubeFrontierClusters_iff.mp hS).2.1)
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset PlaqZ4), G.card = k → (cubeFrontierClusters U G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : cubeFrontierClusters U G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_cubeFrontierClusters_iff.mp hS with ⟨_, hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (cubeFrontierClusters U G (m + 1)).filter (fun S => r ∈ S); set C0 := (cubeFrontierClusters U G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (cubeFrontierClusters U G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (cubeFrontierClusters U G (m + 1)).card = ∑ _S ∈ cubeFrontierClusters U G (m + 1), 1 := by simp
          _ = ∑ S ∈ cubeFrontierClusters U G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_cubeFrontierClusters_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
        refine mem_cubeFrontierClusters_iff.mpr ⟨hSubU, hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ cubeFrontierClusters U (G' ∪ cubeNeighborsZ4 r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_cubeFrontierClusters_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
          refine mem_cubeFrontierClusters_iff.mpr ⟨(Finset.erase_subset r S).trans hSubU, by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (cubeAdjInZ4 S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ cubeNeighborsZ4 r ∧ Relation.ReflTransGen (cubeAdjInZ4 (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (mem_cubeNeighborsZ4_iff.mpr ⟨hcr, hac.2.2⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset PlaqZ4 => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ cubeNeighborsZ4 r).card ≤ k + 20 := by have := Finset.card_union_le G' (cubeNeighborsZ4 r); have := card_cubeNeighborsZ4_le_twenty r; omega
        calc C1.card ≤ (cubeFrontierClusters U (G' ∪ cubeNeighborsZ4 r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ cubeNeighborsZ4 r).card * (2 ^ 20) ^ m := card_cubeFrontierClusters_le U m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

def plaqCubeTouching (Λ : Finset CubeClusterZ4) (p₀ : PlaqZ4) : Finset CubeClusterZ4 :=
  Λ.filter (fun γ => ∃ q ∈ γ.plaqs, sharesCubeZ4 p₀ q)

lemma card_plaqCubeTouching_of_card_le {lo : SiteZ4} {L : Fin 4 → ℕ} (p₀ : PlaqZ4) (m : ℕ) :
    ((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card ≤ 42 * (2 ^ 20) ^ m := by
  classical
  let R := insert p₀ (cubeNeighborsZ4 p₀)
  have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_cubeNeighborsZ4_le_twenty p₀; omega)
  have hMaps : ∀ γ ∈ (plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m),
      γ.plaqs ∈ R.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m) := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hT, hCard⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, q, hqγ, hSh⟩
    have hqR : q ∈ R := by
      by_cases hqp : q = p₀
      · exact hqp ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_cubeNeighborsZ4_iff.mpr ⟨hqp, hSh⟩)
    exact Finset.mem_biUnion.mpr ⟨q, hqR, mem_cubeFrontierClusters_iff.mpr
      ⟨(mem_cocyclePolymers_iff.mp hIn).1, hCard, fun r hr => ⟨q, hqγ, Finset.mem_singleton_self q, γ.connected q hqγ r hr⟩⟩⟩
  calc ((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card
      ≤ (R.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m)).card :=
        Finset.card_le_card_of_injOn CubeClusterZ4.plaqs hMaps (fun _ _ _ _ h => CubeClusterZ4.ext h)
    _ ≤ ∑ p ∈ R, (cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_cubeFrontierClusters_le (shiftedBoxPlaqs lo L) m {p}
    _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
    _ = 42 * (2 ^ 20) ^ m := by ring

/-- Kotecký–Preiss weight `aLow γ = |γ|` for low-temperature cocycle polymers. -/
def aLow (γ : CubeClusterZ4) : ℝ := (γ.plaqs.card : ℝ)

lemma sum_plaqCubeTouching_le_one (lo : SiteZ4) (L : Fin 4 → ℕ) (p₀ : PlaqZ4) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    ∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (aLow γ) ≤ 1 := by
  classical
  set eβ := Real.exp (-2 * β); set q := (2 : ℝ) ^ 20 * Real.exp 1 * eβ
  have heβ : 0 < eβ := Real.exp_pos _; have hq0 : 0 ≤ q := by positivity
  have hqSmall : q < 1 / 256 := by
    have h1 := exp_one_le_four
    have : q ≤ (2 : ℝ) ^ 22 * eβ := by
      calc q = (2 : ℝ) ^ 20 * Real.exp 1 * eβ := rfl
        _ ≤ (2 : ℝ) ^ 20 * 4 * eβ := by nlinarith
        _ = (2 : ℝ) ^ 22 * eβ := by norm_num
    nlinarith [show (2 : ℝ) ^ 34 = 256 * (2 : ℝ) ^ 26 by norm_num, show (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 26 by norm_num]
  set N := (shiftedBoxPlaqs lo L).card
  have hGroup : (∑ γ ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ * Real.exp (aLow γ)) =
      ∑ m ∈ Finset.Icc 1 N, (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hTerm : ∀ γ ∈ (plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m),
          lowTempActivity β γ * Real.exp (aLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
        rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow, mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul (1 : ℝ) m, mul_one]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; refine Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
        Finset.card_le_card (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1⟩
  rw [hGroup]
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
        have hC : (((plaqCubeTouching (cocyclePolymers lo L) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast card_plaqCubeTouching_of_card_le (lo := lo) (L := L) p₀ m
        calc _ ≤ (42 * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = 42 * q ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ = 42 * ∑ m ∈ Finset.Icc 1 N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 N) (by norm_num)
    _ ≤ 1 := by
        rw [pow_one, ← mul_div_assoc, div_le_one (by linarith : 0 < 1 - q)]; linarith

/-- **Uniform Large-`β` Kotecký–Preiss Convergence:** Holds uniformly across ALL boxes `[lo, lo + L]`
for any real activity `zR` with `|zR γ| = lowTempActivity β γ` whenever `2^34 * exp(-2β) < 1`. -/
theorem koteckyPreissCond_lowTemp (lo : SiteZ4) (L : Fin 4 → ℕ) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {zR : CubeClusterZ4 → ℝ} (hAbs : ∀ γ, |zR γ| = lowTempActivity β γ) :
    KoteckyPreissCond incompatCube (fun γ => (zR γ : ℂ)) aLow (cocyclePolymers lo L) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun γ _ => ?_⟩
  have hSub : closedNbhd incompatCube (cocyclePolymers lo L) γ ⊆ γ.plaqs.biUnion (fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀) :=
    fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, q, hq, hSh⟩
      exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, q, hq, hSh⟩⟩
  have hNorm : ∀ γ', ‖(zR γ' : ℂ)‖ = lowTempActivity β γ' := fun γ' => by
    rw [Complex.norm_real, Real.norm_eq_abs, hAbs]
  simp_rw [hNorm]
  calc ∑ γ' ∈ closedNbhd incompatCube (cocyclePolymers lo L) γ, lowTempActivity β γ' * Real.exp (aLow γ')
      ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqCubeTouching (cocyclePolymers lo L) p₀), lowTempActivity β γ' * Real.exp (aLow γ') :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqCubeTouching (cocyclePolymers lo L) p₀, lowTempActivity β γ' * Real.exp (aLow γ') :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => by unfold lowTempActivity; positivity
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => sum_plaqCubeTouching_le_one lo L p₀ hLarge
    _ = aLow γ := by simp [aLow]

/-- **Two-Activity Kotecký–Preiss Comparison Lower Bound:** If `z₁, z₂ : P → ℝ` agree outside
`S ⊆ Λ` and both satisfy `KoteckyPreissCond` with `|z₁ γ| = |z₂ γ|`, then
`exp (-2 * ∑ γ ∈ S, |z₂ γ| * exp (a γ)) ≤ polymerZR z₁ Λ / polymerZR z₂ Λ`. -/
theorem polymerZR_ratio_ge_of_agree_outside {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z₁ z₂ : P → ℝ} {a : P → ℝ} {Λ S : Finset P} (hS : S ⊆ Λ)
    (hAgree : ∀ γ ∈ Λ \ S, z₁ γ = z₂ γ) (hAbs : ∀ γ ∈ Λ, |z₁ γ| = |z₂ γ|)
    (hKP₂ : KoteckyPreissCond incompat (fun γ => (z₂ γ : ℂ)) a Λ) :
    Real.exp (-2 * ∑ γ ∈ S, |z₂ γ| * Real.exp (a γ)) ≤
      polymerZR incompat z₁ Λ / polymerZR incompat z₂ Λ := by
  have hKP₁ : KoteckyPreissCond incompat (fun γ => (z₁ γ : ℂ)) a Λ := by
    refine ⟨hKP₂.1, fun γ hγ => ?_⟩
    have hEq : ∑ γ' ∈ closedNbhd incompat Λ γ, ‖(z₁ γ' : ℂ)‖ * Real.exp (a γ') =
        ∑ γ' ∈ closedNbhd incompat Λ γ, ‖(z₂ γ' : ℂ)‖ * Real.exp (a γ') :=
      Finset.sum_congr rfl fun γ' hγ' => by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hAbs γ' (closedNbhd_subset Λ γ hγ')]
    rw [hEq]; exact hKP₂.2 γ hγ
  have hSameSdiff : polymerZR incompat z₁ (Λ \ S) = polymerZR incompat z₂ (Λ \ S) := by
    unfold polymerZR; refine Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ =>
      hAgree γ (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)
  have hPos₁ := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP₁ Λ Finset.Subset.rfl).1
  have hPos₂ := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP₂ Λ Finset.Subset.rfl).1
  have hPosS := (polymerZR_pos_and_erase_bounds hRefl hSymm hKP₂ (Λ \ S) Finset.sdiff_subset).1
  have hB1 := (polymerZR_sdiff_ratio_bounds hRefl hSymm hKP₁ hS).2
  have hB2 := (polymerZR_sdiff_ratio_bounds hRefl hSymm hKP₂ hS).1
  set M : ℝ := ∑ γ ∈ S, |z₂ γ| * Real.exp (a γ)
  have hM1 : ∑ γ ∈ S, |z₁ γ| * Real.exp (a γ) = M :=
    Finset.sum_congr rfl fun γ hγ => by rw [hAbs γ (hS hγ)]
  rw [hM1] at hB1
  have hInv : Real.exp (-M) ≤ polymerZR incompat z₁ Λ / polymerZR incompat z₁ (Λ \ S) := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (div_pos (hSameSdiff ▸ hPosS) hPos₁) hB1
  have hProdEq : polymerZR incompat z₁ Λ / polymerZR incompat z₂ Λ =
      (polymerZR incompat z₁ Λ / polymerZR incompat z₁ (Λ \ S)) *
        (polymerZR incompat z₂ (Λ \ S) / polymerZR incompat z₂ Λ) := by
    rw [hSameSdiff]; field_simp [hPosS.ne', hPos₂.ne']
  rw [hProdEq, show -2 * M = -M + -M by ring, Real.exp_add]
  exact mul_le_mul hInv hB2 (Real.exp_nonneg _) (div_nonneg hPos₁.le (hSameSdiff ▸ hPosS).le)

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
