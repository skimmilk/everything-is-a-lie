/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.BouquetGraph

/-!
# Family 2B: Corner-Free Immersed `m`-Petal Rose Loops (`∀ odd m = 2k + 1 ≥ 1`)

Constructs the `(2k + 1)`-petal smooth transverse rose curve for **EVERY odd `m = 2k + 1 ≥ 1`**
and **EVERY** positive petal-area vector `A : Fin (2k + 1) → ℝ` (`∀ j, 0 < A j`) **purely as an
`ImmersedPiecewiseC1Loop`** — zero graph, vertex set, edge set, or rotation system supplied as
input, and zero corners at the `(0, 0)` crossing (`no_corner_on_crossing` holds identically because
traversing sectors in the coprime step `j ↦ (j + k + 1) mod (2k + 1)` pairs every incoming petal
ray `b_j` with its exact antipodal outgoing ray `a_{(j + k + 1) mod m} ≡ b_j + π`):

1. **Automatic Plane Graph & Planarity (`oddRosePlanarMap`):**
   proves automatically from `γ.toPlaneGraph` and its tangent-angle rotation system
   `V = 1, E = 2k + 1, F = 2k + 2` (`1 - (2k + 1) + (2k + 2) = 2`) and
   `faceSignedArea (petalFace i) = A (oddRoseSector k i) > 0`.
2. **Pairwise-Disjoint Open Polar `FaceEnclosure`s (`oddRoseFaceEnclosure`):**
   `2k + 1` pairwise-disjoint open polar regions `Ω_i` with `frontier Ω_i = faceBoundaryImage f_i`
   and `volume Ω_i = ENNReal.ofReal (A (oddRoseSector k i))`.
3. **Exact `U(N)` and `SU(N)` Large-`N` Limits (`oddRose_masterField_limit`):**
   proves `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)` as `N → ∞` for EVERY `k : ℕ`, specializing to the
   concrete `m = 3` (`k = 1`) three-leaf clover witness `oddRose3_clover_witness`.

**Parity obstruction for even `m = 2q ≥ 4`:** While this file constructs a corner-free
`ImmersedPiecewiseC1Loop` for every odd `m = 2k + 1 ≥ 1` (and `WitnessFigureEight.lean` handles
`m = 2`), for even `m = 2q ≥ 4` the combinatorial lemma `even_bouquet_antipodal_split` (proved in
`PiecewiseC1GeneralPlanarityMaster.lean`) shows that on `2m` cyclically ordered rays partitioned
into `m` consecutive sector pairs `{2j, 2j + 1}`, the antipodal map `r ↦ (r + m) mod 2m` pairs
sector `j` exclusively with sector `(j + q) mod m` and never visits all `m` sectors in one cycle
(the full topological reduction of an arbitrary corner-free immersed curve in disjoint sectors to
this cyclic ray-order model is not formalized here). General `m ≥ 1` bouquets (including even
`m ≥ 4`) are therefore handled as geometric plane graphs with closed bouquet walks in
`BouquetGraph.lean`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Coprime Sector Ordering for Odd `m = 2k + 1` -/

/-- Coprime sector ordering `i ↦ (i * (k + 1)) mod (2k + 1)` linking every petal exit ray `b_j`
straight through `(0, 0)` to its antipodal entry ray `a_{(j + k + 1) mod (2k + 1)}`. -/
def oddRoseSector (k : ℕ) (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(i.1 * (k + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

/-- Inverse sector ordering `j ↦ (2 * j) mod (2k + 1)`. -/
def oddRoseSectorInv (k : ℕ) (j : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(2 * j.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

/-- Bijection `Fin (2k + 1) ≃ Fin (2k + 1)` given by `oddRoseSector k`. -/
def oddRoseSectorEquiv (k : ℕ) : Fin (2 * k + 1) ≃ Fin (2 * k + 1) where
  toFun := oddRoseSector k
  invFun := oddRoseSectorInv k
  left_inv i := by
    apply Fin.ext
    dsimp only [oddRoseSector, oddRoseSectorInv]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrew : 2 * (i.1 * (k + 1)) = i.1 + i.1 * (2 * k + 1) := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    apply Fin.ext
    dsimp only [oddRoseSector, oddRoseSectorInv]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrew : 2 * j.1 * (k + 1) = j.1 + j.1 * (2 * k + 1) := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private lemma oddRoseSector_prev (k : ℕ) (i : Fin (2 * k + 1)) :
    let m := 2 * k + 1
    let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    (oddRoseSector k i).1 = ((oddRoseSector k prev).1 + k + 1) % m := by
  intro m prev
  dsimp only [oddRoseSector, prev]
  rw [add_assoc, Nat.mod_add_mod, ← add_assoc]
  have hprev_succ : ((i.1 + m - 1) % m + 1) % m = i.1 := by
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < m), show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt i.isLt]
  have h1 : (((i.1 + m - 1) % m) * (k + 1) + k + 1) % m =
      ((((i.1 + m - 1) % m + 1) % m) * (k + 1)) % m := by
    rw [show ((i.1 + m - 1) % m) * (k + 1) + k + 1 = ((i.1 + m - 1) % m + 1) * (k + 1) by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  rw [h1, hprev_succ]

private lemma oddRose_antipodal_trig (k : ℕ) (i : Fin (2 * k + 1)) :
    let m := 2 * k + 1
    let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    Real.cos (bouquetStart m (oddRoseSector k i)) = -Real.cos (bouquetEnd m (oddRoseSector k prev)) ∧
    Real.sin (bouquetStart m (oddRoseSector k i)) = -Real.sin (bouquetEnd m (oddRoseSector k prev)) := by
  intro m prev
  have hm : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  set j := oddRoseSector k prev
  have hstep : (oddRoseSector k i).1 = (j.1 + k + 1) % m := oddRoseSector_prev k i
  by_cases hj : j.1 < k
  · have hval : (oddRoseSector k i).1 = j.1 + k + 1 := by
      rw [hstep, Nat.mod_eq_of_lt (by omega)]
    have hdiff : bouquetStart m (oddRoseSector k i) = bouquetEnd m j + Real.pi := by
      rw [bouquetStart_eq m hm, bouquetEnd_eq m hm, hval]
      have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : m = 2 * k + 1)
      push_cast; field_simp [hm_ne]; linarith [hm_eq]
    rw [hdiff, Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
  · have hval : (oddRoseSector k i).1 = j.1 - k := by
      rw [hstep, show j.1 + k + 1 = (j.1 - k) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hdiff : bouquetStart m (oddRoseSector k i) = bouquetEnd m j - Real.pi := by
      rw [bouquetStart_eq m hm, bouquetEnd_eq m hm, hval]
      have hsub : ((j.1 - k : ℕ) : ℝ) = (j.1 : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
      have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : m = 2 * k + 1)
      rw [hsub]; field_simp [hm_ne]; linarith [hm_eq]
    rw [hdiff, Real.cos_sub_pi, Real.sin_sub_pi]; exact ⟨rfl, rfl⟩

/-! ### 2. Pure `ImmersedPiecewiseC1Loop` Construction for Every Odd `m = 2k + 1` -/

/-- Uniform knots `[0, 1/m, 2/m, ..., 1]` for the `(2k + 1)`-petal immersed rose loop. -/
def oddRoseKnots (k : ℕ) : List ℝ :=
  (List.range (2 * k + 2)).map (fun r : ℕ => (r : ℝ) / ((2 * k + 1 : ℕ) : ℝ))

private lemma oddRoseKnots_length (k : ℕ) : (oddRoseKnots k).length = 2 * k + 2 := by
  simp [oddRoseKnots]

private lemma oddRoseKnots_getElem (k r : ℕ) (hr : r < (oddRoseKnots k).length) :
    (oddRoseKnots k)[r]'hr = (r : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
  simp only [oddRoseKnots, List.getElem_map, List.getElem_range]

private lemma unitTangent_polar_pos {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    unitTangent (c * Real.cos θ, c * Real.sin θ) = (Real.cos θ, Real.sin θ) := by
  unfold unitTangent
  rw [norm_vecToComplex_polar hc.le]
  exact Prod.ext (mul_div_cancel_left₀ _ hc.ne') (mul_div_cancel_left₀ _ hc.ne')

/-- Corner-free `(2k + 1)`-petal immersed rose loop of arbitrary positive petal areas
`A : Fin (2k + 1) → ℝ`, constructed purely as an `ImmersedPiecewiseC1Loop` with zero graph or
rotation-system input. -/
def oddRoseImmersedLoop (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    ImmersedPiecewiseC1Loop :=
  let m := 2 * k + 1
  have hm : 1 ≤ m := by omega
  let arcOf : Fin m → PiecewiseC1Arc := fun i =>
    petalArc m hm (oddRoseSector k i) (A (oddRoseSector k i)) (hA (oddRoseSector k i))
  let localParam : ℕ → ℝ → ℝ := fun r t => (m : ℝ) * t - (r : ℝ)
  { pos := fun t =>
      if h : 0 ≤ t ∧ t < 1 then
        let r := Nat.floor ((m : ℝ) * t)
        have hr : r < m := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          exact (Nat.floor_lt (mul_nonneg hm_pos.le h.1)).mpr (by nlinarith [h.2])
        (arcOf ⟨r, hr⟩).pos (localParam r t)
      else (0, 0)
    closed := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 := ⟨le_rfl, zero_lt_one⟩
      have h1 : ¬((0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 1) := by intro h; exact lt_irrefl 1 h.2
      rw [dif_pos h0, dif_neg h1]
      simp only [mul_zero, Nat.floor_zero, localParam, Nat.cast_zero, sub_zero, arcOf]
      exact petalArc_pos_zero hm _ _
    knots := oddRoseKnots k
    knots_ge_two := by rw [oddRoseKnots_length]; omega
    knots_head := by rw [oddRoseKnots_getElem]; simp
    knots_last := by
      rw [oddRoseKnots_getElem]
      have hlen : (oddRoseKnots k).length - 1 = m := by rw [oddRoseKnots_length]; omega
      rw [hlen]
      exact div_self (by positivity : ((m : ℕ) : ℝ) ≠ 0)
    knots_strictMono := by
      rw [oddRoseKnots, List.pairwise_map]
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
      rw [List.getElem_range, List.getElem_range]
      exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)
    piecePos := fun i t =>
      let idx : Fin m := ⟨i.1, by have := i.isLt; have := oddRoseKnots_length k; omega⟩
      (arcOf idx).pos (localParam i.1 t)
    piecePos_eq := fun i t ht => by
      have hlen := oddRoseKnots_length k
      have hi_lt : i.1 < m := by have := i.isLt; omega
      have hlo : (i.1 : ℝ) / (m : ℝ) ≤ t := by
        simpa only [oddRoseKnots_getElem] using ht.1
      have hhi : t ≤ ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
        simpa only [oddRoseKnots_getElem] using ht.2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmt_lo : (i.1 : ℝ) ≤ (m : ℝ) * t := by
        have := (div_le_iff₀ hm_pos).mp hlo; linarith
      have hmt_hi : (m : ℝ) * t ≤ (i.1 : ℝ) + 1 := by
        have := (le_div_iff₀ hm_pos).mp hhi; push_cast at this; linarith
      by_cases hlt : t < ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ)
      · have hmt_lt : (m : ℝ) * t < (i.1 : ℝ) + 1 := by
          have := (lt_div_iff₀ hm_pos).mp hlt; push_cast at this; linarith
        have ht_ico : 0 ≤ t ∧ t < 1 :=
          ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hlo,
           lt_of_lt_of_le hlt ((div_le_one hm_pos).mpr (by exact_mod_cast hi_lt))⟩
        rw [dif_pos ht_ico]
        have hfl : Nat.floor ((m : ℝ) * t) = i.1 :=
          (Nat.floor_eq_iff (mul_nonneg hm_pos.le ht_ico.1)).mpr ⟨hmt_lo, hmt_lt⟩
        simp only [hfl]
      · have heq : t = ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := le_antisymm hhi (le_of_not_gt hlt)
        have hloc1 : localParam i.1 t = 1 := by
          dsimp only [localParam]; rw [heq, mul_div_cancel₀ _ hm_pos.ne']; push_cast; ring
        rw [hloc1]
        change (petalArc m hm _ _ _).pos 1 = _
        rw [petalArc_pos_one]
        by_cases hlast : i.1 + 1 = m
        · have ht1 : t = 1 := by rw [heq, hlast, div_self hm_pos.ne']
          rw [ht1, dif_neg (by intro h; exact lt_irrefl 1 h.2)]
        · have ht_ico : 0 ≤ t ∧ t < 1 :=
            ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hlo,
             by rw [heq, div_lt_one hm_pos]; exact_mod_cast (show i.1 + 1 < m by omega)⟩
          rw [dif_pos ht_ico]
          have hmt : (m : ℝ) * t = ((i.1 + 1 : ℕ) : ℝ) := by
            rw [heq, mul_div_cancel₀ _ hm_pos.ne']
          have hfl : Nat.floor ((m : ℝ) * t) = i.1 + 1 := by rw [hmt, Nat.floor_natCast]
          have hloc0 : localParam (i.1 + 1) t = 0 := by
            dsimp only [localParam]; rw [hmt, sub_self]
          simp only [hfl, hloc0, arcOf]
          exact (petalArc_pos_zero hm _ _).symm
    pieceVel := fun i t =>
      let idx : Fin m := ⟨i.1, by have := i.isLt; have := oddRoseKnots_length k; omega⟩
      ((m : ℝ) * ((arcOf idx).vel (localParam i.1 t)).1,
       (m : ℝ) * ((arcOf idx).vel (localParam i.1 t)).2)
    piece_hasDeriv := fun i t ht => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlo : (i.1 : ℝ) / (m : ℝ) ≤ t := by simpa only [oddRoseKnots_getElem] using ht.1
      have hhi : t ≤ ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by simpa only [oddRoseKnots_getElem] using ht.2
      have hloc_mem : localParam i.1 t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [localParam]
        have h1 := (div_le_iff₀ hm_pos).mp hlo
        have h2 := (le_div_iff₀ hm_pos).mp hhi; push_cast at h2
        exact ⟨by linarith, by linarith⟩
      have hd_loc : HasDerivAt (localParam i.1) (m : ℝ) t :=
        (((hasDerivAt_id t).const_mul (m : ℝ)).sub_const (i.1 : ℝ)).congr_deriv (mul_one _)
      let idx : Fin m := ⟨i.1, by have := i.isLt; have := oddRoseKnots_length k; omega⟩
      have hd := (arcOf idx).hasDeriv (localParam i.1 t) hloc_mem
      exact ⟨(hd.1.comp t hd_loc).congr_deriv (by ring), (hd.2.comp t hd_loc).congr_deriv (by ring)⟩
    piece_contVel := fun i => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmaps : Set.MapsTo (localParam i.1)
          (Set.Icc ((oddRoseKnots k)[i.1]'(by have := i.isLt; omega))
            ((oddRoseKnots k)[i.1 + 1]'(by have := i.isLt; omega)))
          (Set.Icc (0 : ℝ) 1) := fun t ht => by
        have hlo : (i.1 : ℝ) / (m : ℝ) ≤ t := by simpa only [oddRoseKnots_getElem] using ht.1
        have hhi : t ≤ ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by simpa only [oddRoseKnots_getElem] using ht.2
        have h1 := (div_le_iff₀ hm_pos).mp hlo
        have h2 := (le_div_iff₀ hm_pos).mp hhi; push_cast at h2
        exact ⟨by dsimp only [localParam]; linarith, by dsimp only [localParam]; linarith⟩
      let idx : Fin m := ⟨i.1, by have := i.isLt; have := oddRoseKnots_length k; omega⟩
      have hcomp := (arcOf idx).cont_vel.comp
        (by unfold localParam; fun_prop : ContinuousOn (localParam i.1) _) hmaps
      exact (continuousOn_const.mul (continuous_fst.comp_continuousOn hcomp)).prodMk
        (continuousOn_const.mul (continuous_snd.comp_continuousOn hcomp))
    piece_vel_ne_zero := fun i t ht h => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlo : (i.1 : ℝ) / (m : ℝ) ≤ t := by simpa only [oddRoseKnots_getElem] using ht.1
      have hhi : t ≤ ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by simpa only [oddRoseKnots_getElem] using ht.2
      have hloc_mem : localParam i.1 t ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 := (div_le_iff₀ hm_pos).mp hlo
        have h2 := (le_div_iff₀ hm_pos).mp hhi; push_cast at h2
        exact ⟨by dsimp only [localParam]; linarith, by dsimp only [localParam]; linarith⟩
      let idx : Fin m := ⟨i.1, by have := i.isLt; have := oddRoseKnots_length k; omega⟩
      apply (arcOf idx).vel_ne_zero (localParam i.1 t) hloc_mem
      exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hm_pos.ne')
        ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hm_pos.ne')
    selfIntersections_subset_knots := by
      intro t₁ t₂ ht₁ ht₂ hne hpos
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [dif_pos ⟨ht₁.1, ht₁.2⟩, dif_pos ⟨ht₂.1, ht₂.2⟩] at hpos
      set r₁ := Nat.floor ((m : ℝ) * t₁)
      set r₂ := Nat.floor ((m : ℝ) * t₂)
      have hr₁ : r₁ < m := (Nat.floor_lt (mul_nonneg hm_pos.le ht₁.1)).mpr (by nlinarith [ht₁.2])
      have hr₂ : r₂ < m := (Nat.floor_lt (mul_nonneg hm_pos.le ht₂.1)).mpr (by nlinarith [ht₂.2])
      change (arcOf ⟨r₁, hr₁⟩).pos (localParam r₁ t₁) = (arcOf ⟨r₂, hr₂⟩).pos (localParam r₂ t₂) at hpos
      have hloc₁_ge : 0 ≤ localParam r₁ t₁ := by
        dsimp only [localParam]; linarith [Nat.floor_le (mul_nonneg hm_pos.le ht₁.1)]
      have hloc₁_lt : localParam r₁ t₁ < 1 := by
        dsimp only [localParam]; linarith [Nat.lt_floor_add_one ((m : ℝ) * t₁)]
      have hloc₂_ge : 0 ≤ localParam r₂ t₂ := by
        dsimp only [localParam]; linarith [Nat.floor_le (mul_nonneg hm_pos.le ht₂.1)]
      have hloc₂_lt : localParam r₂ t₂ < 1 := by
        dsimp only [localParam]; linarith [Nat.lt_floor_add_one ((m : ℝ) * t₂)]
      have hmem_of_zero : ∀ {r : ℕ} {t : ℝ}, r < m → localParam r t = 0 → t ∈ oddRoseKnots k := by
        intro r t hr h0
        have ht_eq : t = (r : ℝ) / (m : ℝ) := by
          dsimp only [localParam] at h0; field_simp [hm_pos.ne']; linarith
        rw [ht_eq, oddRoseKnots, List.mem_map]
        exact ⟨r, List.mem_range.mpr (by omega), rfl⟩
      by_cases h1 : localParam r₁ t₁ = 0
      · by_cases h2 : localParam r₂ t₂ = 0
        · exact ⟨hmem_of_zero hr₁ h1, hmem_of_zero hr₂ h2⟩
        · exfalso
          have h2_pos : 0 < localParam r₂ t₂ := lt_of_le_of_ne hloc₂_ge (Ne.symm h2)
          rw [h1] at hpos
          have hp0 : (arcOf ⟨r₁, hr₁⟩).pos 0 = (0, 0) := petalArc_pos_zero hm _ _
          rw [hp0] at hpos
          obtain ⟨hr, _, hp⟩ := petalArc_interior_polar hm (oddRoseSector k ⟨r₂, hr₂⟩) (hA _)
            ⟨h2_pos, hloc₂_lt⟩
          rw [hp] at hpos
          have hsq : (petalAmp m (A (oddRoseSector k ⟨r₂, hr₂⟩)) *
              Real.sin (Real.pi * localParam r₂ t₂)) ^ 2 = 0 := by
            have hx := congrArg Prod.fst hpos.symm
            have hy := congrArg Prod.snd hpos.symm
            dsimp only at hx hy
            linear_combination
              (petalAmp m (A (oddRoseSector k ⟨r₂, hr₂⟩)) * Real.sin (Real.pi * localParam r₂ t₂) *
                Real.cos (bouquetStart m (oddRoseSector k ⟨r₂, hr₂⟩) +
                  Real.pi / (m : ℝ) * localParam r₂ t₂)) * hx +
              (petalAmp m (A (oddRoseSector k ⟨r₂, hr₂⟩)) * Real.sin (Real.pi * localParam r₂ t₂) *
                Real.sin (bouquetStart m (oddRoseSector k ⟨r₂, hr₂⟩) +
                  Real.pi / (m : ℝ) * localParam r₂ t₂)) * hy -
              (petalAmp m (A (oddRoseSector k ⟨r₂, hr₂⟩)) * Real.sin (Real.pi * localParam r₂ t₂)) ^ 2 *
                Real.sin_sq_add_cos_sq (bouquetStart m (oddRoseSector k ⟨r₂, hr₂⟩) +
                  Real.pi / (m : ℝ) * localParam r₂ t₂)
          nlinarith
      · exfalso
        have h1_pos : 0 < localParam r₁ t₁ := lt_of_le_of_ne hloc₁_ge (Ne.symm h1)
        by_cases h2 : localParam r₂ t₂ = 0
        · rw [h2] at hpos
          have hp0 : (arcOf ⟨r₂, hr₂⟩).pos 0 = (0, 0) := petalArc_pos_zero hm _ _
          rw [hp0] at hpos
          obtain ⟨hr, _, hp⟩ := petalArc_interior_polar hm (oddRoseSector k ⟨r₁, hr₁⟩) (hA _)
            ⟨h1_pos, hloc₁_lt⟩
          rw [hp] at hpos
          have hsq : (petalAmp m (A (oddRoseSector k ⟨r₁, hr₁⟩)) *
              Real.sin (Real.pi * localParam r₁ t₁)) ^ 2 = 0 := by
            have hx := congrArg Prod.fst hpos
            have hy := congrArg Prod.snd hpos
            dsimp only at hx hy
            linear_combination
              (petalAmp m (A (oddRoseSector k ⟨r₁, hr₁⟩)) * Real.sin (Real.pi * localParam r₁ t₁) *
                Real.cos (bouquetStart m (oddRoseSector k ⟨r₁, hr₁⟩) +
                  Real.pi / (m : ℝ) * localParam r₁ t₁)) * hx +
              (petalAmp m (A (oddRoseSector k ⟨r₁, hr₁⟩)) * Real.sin (Real.pi * localParam r₁ t₁) *
                Real.sin (bouquetStart m (oddRoseSector k ⟨r₁, hr₁⟩) +
                  Real.pi / (m : ℝ) * localParam r₁ t₁)) * hy -
              (petalAmp m (A (oddRoseSector k ⟨r₁, hr₁⟩)) * Real.sin (Real.pi * localParam r₁ t₁)) ^ 2 *
                Real.sin_sq_add_cos_sq (bouquetStart m (oddRoseSector k ⟨r₁, hr₁⟩) +
                  Real.pi / (m : ℝ) * localParam r₁ t₁)
          nlinarith
        · have h2_pos : 0 < localParam r₂ t₂ := lt_of_le_of_ne hloc₂_ge (Ne.symm h2)
          by_cases hreq : r₁ = r₂
          · have hfin : (⟨r₁, hr₁⟩ : Fin m) = ⟨r₂, hr₂⟩ := Fin.ext hreq
            rw [hfin] at hpos
            have hloc_eq := (arcOf ⟨r₂, hr₂⟩).injOn_Ioo ⟨h1_pos, hloc₁_lt⟩ ⟨h2_pos, hloc₂_lt⟩ hpos
            dsimp only [localParam] at hloc_eq
            rw [hreq] at hloc_eq
            exact hne (mul_left_cancel₀ hm_pos.ne' (sub_left_inj.mp hloc_eq))
          · have hsec_ne : oddRoseSector k ⟨r₁, hr₁⟩ ≠ oddRoseSector k ⟨r₂, hr₂⟩ := fun hs =>
              hreq (congrArg Fin.val ((oddRoseSectorEquiv k).injective hs))
            exact petalArc_interiors_disjoint hm hsec_ne (hA _) (hA _)
              ⟨h1_pos, hloc₁_lt⟩ ⟨h2_pos, hloc₂_lt⟩ hpos
    no_corner_on_crossing := fun i _ => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlen := oddRoseKnots_length k
      let idx : Fin m := ⟨i.1, by have := i.isLt; omega⟩
      let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hloc0 : localParam i.1 ((oddRoseKnots k)[i.1]'(by have := i.isLt; omega)) = 0 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
      have hprev_val : (i.1 + ((oddRoseKnots k).length - 1) - 1) % ((oddRoseKnots k).length - 1) = prev.1 := by
        dsimp only [prev]
        have hlen1 : (oddRoseKnots k).length - 1 = m := by omega
        exact congrArg₂ (· % ·) (by omega) hlen1
      have hloc1 : localParam prev.1 ((oddRoseKnots k)[prev.1 + 1]'(by omega)) = 1 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne']; push_cast; ring
      dsimp only
      simp only [hprev_val, hloc0, hloc1]
      have hv0 : ((m : ℝ) * ((arcOf idx).vel 0).1, (m : ℝ) * ((arcOf idx).vel 0).2) =
          (((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.cos (bouquetStart m (oddRoseSector k idx)),
           ((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.sin (bouquetStart m (oddRoseSector k idx))) := by
        simp only [arcOf, petalArc, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, sub_zero,
          add_zero, mul_one]; exact Prod.ext (by ring) (by ring)
      have hv1 : ((m : ℝ) * ((arcOf prev).vel 1).1, (m : ℝ) * ((arcOf prev).vel 1).2) =
          (((m : ℝ) * petalAmp m (A (oddRoseSector k prev)) * Real.pi) *
              (-Real.cos (bouquetEnd m (oddRoseSector k prev))),
           ((m : ℝ) * petalAmp m (A (oddRoseSector k prev)) * Real.pi) *
              (-Real.sin (bouquetEnd m (oddRoseSector k prev)))) := by
        simp only [arcOf, petalArc, mul_one, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul,
          sub_zero, add_zero]
        rw [show bouquetStart m (oddRoseSector k prev) + Real.pi / (m : ℝ) =
            bouquetEnd m (oddRoseSector k prev) by linarith [bouquetEnd_sub_start m hm (oddRoseSector k prev)]]
        exact Prod.ext (by ring) (by ring)
      rw [hv0, hv1]
      have hant := oddRose_antipodal_trig k idx
      rw [← hant.1, ← hant.2]
      rw [unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos),
          unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos)]
    no_cusp := fun i => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlen := oddRoseKnots_length k
      let idx : Fin m := ⟨i.1, by have := i.isLt; omega⟩
      let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hloc0 : localParam i.1 ((oddRoseKnots k)[i.1]'(by have := i.isLt; omega)) = 0 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
      have hprev_val : (i.1 + ((oddRoseKnots k).length - 1) - 1) % ((oddRoseKnots k).length - 1) = prev.1 := by
        dsimp only [prev]
        have hlen1 : (oddRoseKnots k).length - 1 = m := by omega
        exact congrArg₂ (· % ·) (by omega) hlen1
      have hloc1 : localParam prev.1 ((oddRoseKnots k)[prev.1 + 1]'(by omega)) = 1 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne']; push_cast; ring
      dsimp only
      simp only [hprev_val, hloc0, hloc1]
      have hv0 : ((m : ℝ) * ((arcOf idx).vel 0).1, (m : ℝ) * ((arcOf idx).vel 0).2) =
          (((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.cos (bouquetStart m (oddRoseSector k idx)),
           ((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.sin (bouquetStart m (oddRoseSector k idx))) := by
        simp only [arcOf, petalArc, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, sub_zero,
          add_zero, mul_one]; exact Prod.ext (by ring) (by ring)
      have hv1_neg : (-((m : ℝ) * ((arcOf prev).vel 1).1), -((m : ℝ) * ((arcOf prev).vel 1).2)) =
          (((m : ℝ) * petalAmp m (A (oddRoseSector k prev)) * Real.pi) *
              Real.cos (bouquetEnd m (oddRoseSector k prev)),
           ((m : ℝ) * petalAmp m (A (oddRoseSector k prev)) * Real.pi) *
              Real.sin (bouquetEnd m (oddRoseSector k prev))) := by
        simp only [arcOf, petalArc, mul_one, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul,
          sub_zero, add_zero]
        rw [show bouquetStart m (oddRoseSector k prev) + Real.pi / (m : ℝ) =
            bouquetEnd m (oddRoseSector k prev) by linarith [bouquetEnd_sub_start m hm (oddRoseSector k prev)]]
        exact Prod.ext (by ring) (by ring)
      rw [hv0, hv1_neg,
        unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos),
        unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos)]
      have hant := oddRose_antipodal_trig k idx
      intro heq
      have h1 : Real.cos (bouquetEnd m (oddRoseSector k prev)) = 0 := by
        have := congrArg Prod.fst heq; linarith [hant.1]
      have h2 : Real.sin (bouquetEnd m (oddRoseSector k prev)) = 0 := by
        have := congrArg Prod.snd heq; linarith [hant.2]
      have hsc := Real.sin_sq_add_cos_sq (bouquetEnd m (oddRoseSector k prev))
      rw [h1, h2] at hsc; norm_num at hsc
    transverse_crossings := fun i j hne _ => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlen := oddRoseKnots_length k
      let idx₁ : Fin m := ⟨i.1, by have := i.isLt; omega⟩
      let idx₂ : Fin m := ⟨j.1, by have := j.isLt; omega⟩
      have hloc₁ : localParam i.1 ((oddRoseKnots k)[i.1]'(by have := i.isLt; omega)) = 0 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
      have hloc₂ : localParam j.1 ((oddRoseKnots k)[j.1]'(by have := j.isLt; omega)) = 0 := by
        rw [oddRoseKnots_getElem]; dsimp only [localParam]
        rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
      dsimp only
      simp only [hloc₁, hloc₂]
      have hv : ∀ idx : Fin m,
          ((m : ℝ) * ((arcOf idx).vel 0).1, (m : ℝ) * ((arcOf idx).vel 0).2) =
          (((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.cos (bouquetStart m (oddRoseSector k idx)),
           ((m : ℝ) * petalAmp m (A (oddRoseSector k idx)) * Real.pi) *
              Real.sin (bouquetStart m (oddRoseSector k idx))) := fun idx => by
        simp only [arcOf, petalArc, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, sub_zero,
          add_zero, mul_one]; exact Prod.ext (by ring) (by ring)
      rw [hv idx₁, hv idx₂,
        unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos),
        unitTangent_polar_pos (mul_pos (mul_pos hm_pos (petalAmp_pos hm (hA _))) Real.pi_pos)]
      have hsec_ne : oddRoseSector k idx₁ ≠ oddRoseSector k idx₂ := fun hs =>
        hne (Fin.ext (by simpa [idx₁, idx₂] using congrArg Fin.val ((oddRoseSectorEquiv k).injective hs)))
      set θ₁ := bouquetStart m (oddRoseSector k idx₁)
      set θ₂ := bouquetStart m (oddRoseSector k idx₂)
      have hθ₁ : θ₁ ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨neg_pi_lt_bouquetStart hm _, (bouquetStart_lt_bouquetEnd hm _).trans (bouquetEnd_lt_pi hm _)⟩
      have hθ₂ : θ₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨neg_pi_lt_bouquetStart hm _, (bouquetStart_lt_bouquetEnd hm _).trans (bouquetEnd_lt_pi hm _)⟩
      constructor
      · intro heq
        have h1 : (1 * Real.cos θ₁, 1 * Real.sin θ₁) = (1 * Real.cos θ₂, 1 * Real.sin θ₂) := by
          simpa using heq
        have hθeq := (polar_pair_eq_of_Ioo zero_lt_one zero_lt_one hθ₁ hθ₂ h1).2
        rcases lt_or_gt_of_ne hsec_ne with hlt | hgt
        · linarith [bouquetStart_lt_bouquetEnd hm (oddRoseSector k idx₁),
            bouquetEnd_lt_bouquetStart_of_lt hm hlt]
        · linarith [bouquetStart_lt_bouquetEnd hm (oddRoseSector k idx₂),
            bouquetEnd_lt_bouquetStart_of_lt hm hgt]
      · intro heq
        have hdiff_cos : Real.cos (θ₁ - θ₂) = -1 := by
          have hc : Real.cos θ₁ = -Real.cos θ₂ := congrArg Prod.fst heq
          have hs : Real.sin θ₁ = -Real.sin θ₂ := congrArg Prod.snd heq
          rw [Real.cos_sub, hc, hs]
          linear_combination -Real.sin_sq_add_cos_sq θ₂
        have hdiff_val : θ₁ - θ₂ =
            2 * (((oddRoseSector k idx₁).1 : ℝ) - ((oddRoseSector k idx₂).1 : ℝ)) * Real.pi / (m : ℝ) := by
          dsimp only [θ₁, θ₂]
          rw [bouquetStart_eq m hm, bouquetStart_eq m hm]
          field_simp [hm_pos.ne']; ring
        have hlt_2pi : |θ₁ - θ₂| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
        have habs_eq_pi : |θ₁ - θ₂| = Real.pi := by
          by_contra hne_pi
          rcases lt_or_gt_of_ne hne_pi with hlt | hgt
          · have hgt1 : -1 < Real.cos |θ₁ - θ₂| := by
              rw [← Real.cos_pi]
              exact Real.strictAntiOn_cos ⟨abs_nonneg _, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
            rw [Real.cos_abs, hdiff_cos] at hgt1; exact lt_irrefl _ hgt1
          · have hgt1 : -1 < Real.cos (2 * Real.pi - |θ₁ - θ₂|) := by
              rw [← Real.cos_pi]
              exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by linarith)
            rw [Real.cos_two_pi_sub, Real.cos_abs, hdiff_cos] at hgt1; exact lt_irrefl _ hgt1
        have h2d : 2 * |(((oddRoseSector k idx₁).1 : ℝ) - ((oddRoseSector k idx₂).1 : ℝ))| = (m : ℝ) := by
          have habs : |θ₁ - θ₂| =
              2 * |(((oddRoseSector k idx₁).1 : ℝ) - ((oddRoseSector k idx₂).1 : ℝ))| * Real.pi / (m : ℝ) := by
            rw [hdiff_val, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
          rw [habs] at habs_eq_pi
          have h1 := (div_eq_iff hm_pos.ne').mp habs_eq_pi
          exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
        have hnat : 2 * ((oddRoseSector k idx₁).1 - (oddRoseSector k idx₂).1) = m ∨
            2 * ((oddRoseSector k idx₂).1 - (oddRoseSector k idx₁).1) = m := by
          rcases le_total ((oddRoseSector k idx₂).1) ((oddRoseSector k idx₁).1) with hle | hle
          · left
            have hnn : 0 ≤ (((oddRoseSector k idx₁).1 : ℝ) - ((oddRoseSector k idx₂).1 : ℝ)) := by
              have : ((oddRoseSector k idx₂).1 : ℝ) ≤ ((oddRoseSector k idx₁).1 : ℝ) := by exact_mod_cast hle
              linarith
            rw [abs_of_nonneg hnn] at h2d
            have hcast : ((2 * ((oddRoseSector k idx₁).1 - (oddRoseSector k idx₂).1) : ℕ) : ℝ) = (m : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_sub hle]; simpa using h2d
            exact_mod_cast hcast
          · right
            have hnp : (((oddRoseSector k idx₁).1 : ℝ) - ((oddRoseSector k idx₂).1 : ℝ)) ≤ 0 := by
              have : ((oddRoseSector k idx₁).1 : ℝ) ≤ ((oddRoseSector k idx₂).1 : ℝ) := by exact_mod_cast hle
              linarith
            rw [abs_of_nonpos hnp] at h2d
            have hcast : ((2 * ((oddRoseSector k idx₂).1 - (oddRoseSector k idx₁).1) : ℕ) : ℝ) = (m : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; linarith
            exact_mod_cast hcast
        rcases hnat with h | h <;> omega }

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
