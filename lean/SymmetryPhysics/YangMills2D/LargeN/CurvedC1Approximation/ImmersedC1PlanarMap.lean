/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimpleC1NormalBox
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1FaceAreaConv

/-!
# Automatic Planar Map Construction and Outer-Face Stabilization for Immersed `C¹` Loops

For EVERY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` crossings:
1. Applies `normalBox_subset_faceRegion` at the midpoint `t_mid r = (τ r + τ_next r) / 2` of every
   curved arc `r : Fin (2 K)` to establish a uniform positive lower bound `c₀ > 0` on EVERY
   non-outer face area `P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f)` for all
   sufficiently fine inscribed polygons (`exists_uniform_bounded_face_lower_bound`).
2. Combines `c₀ > 0` with the uniform `O(1/n)` per-face area convergence
   (`abs_faceShoelaceArea_sub_faceSignedArea_le`) and exact Green's-theorem cancellation
   (`sum_faceSignedArea_eq_zero`) to prove the existence of a **unique** outer face
   `f_out : (γ.toPlaneGraph hne).Face` with `faceSignedArea f_out < 0` and
   **strict positivity `0 < faceSignedArea f` for EVERY bounded face `f ≠ f_out`**
   (`exists_unique_outerFace_toPlaneGraph`).
3. Constructs **`γ.toPlanarMap hne : PlanarPiecewiseC1Map (Fin K) (Fin (2 K))`** automatically
   (using `euler_planar_toPlaneGraph` and `exists_unique_outerFace_toPlaneGraph`).
4. Proves that `D.faceEquiv` preserves `outerFace` for every sufficiently fine inscribed polygon
   (`outerFace_stabilizes`).
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

/-! ### 1. Arc Midpoints and Uniform Separation Outside Crossings -/

/-- Parameter midpoint `(τ r + τ_next r) / 2` of the `r`-th curved arc of `γ`. -/
def arcMid (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    (r : Fin (2 * γ.crossings.length)) : ℝ :=
  (γ.tau r + γ.tauNext hne r) / 2

lemma arcMid_mem_Ioo (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    (r : Fin (2 * γ.crossings.length)) :
    γ.arcMid hne r ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) := by
  have hlt := γ.tau_lt_tauNext hne r
  exact ⟨by unfold arcMid; linarith, by unfold arcMid; linarith⟩

/-- Uniform positive spatial separation of `γ.pos (γ.arcMid hne r)` from `γ.pos t` for all `t`
at circular parameter distance `≥ δ`. -/
lemma exists_sep_at_arcMid (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    (r : Fin (2 * γ.crossings.length)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, δ ≤ circDist t (γ.arcMid hne r) →
      η ≤ dist (γ.pos t) (γ.pos (γ.arcMid hne r)) := by
  set t_m := γ.arcMid hne r
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | δ ≤ circDist t t_m}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const
      (continuous_circDist.comp (continuous_id.prodMk continuous_const)))
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
  by_cases hneS : S.Nonempty
  · have hcont : ContinuousOn (fun t : ℝ => dist (γ.pos t) (γ.pos t_m)) S :=
      (γ.cont_pos.dist continuous_const).continuousOn
    obtain ⟨t₀, ht₀S, hmin⟩ := hS_compact.exists_isMinOn hneS hcont
    have hpos : 0 < dist (γ.pos t₀) (γ.pos t_m) := by
      rw [dist_pos]; intro heq
      have hfr_eq : γ.pos (Int.fract t₀) = γ.pos (Int.fract t_m) := by
        have h1 : γ.pos t₀ = γ.pos (Int.fract t₀) := by
          conv_lhs => rw [show t₀ = Int.fract t₀ + (⌊t₀⌋ : ℝ) by unfold Int.fract; ring, γ.pos_add_int]
        have h2 : γ.pos t_m = γ.pos (Int.fract t_m) := by
          conv_lhs => rw [show t_m = Int.fract t_m + (⌊t_m⌋ : ℝ) by unfold Int.fract; ring, γ.pos_add_int]
        exact h1.symm.trans (heq.trans h2)
      have hfr_ne : Int.fract t₀ ≠ Int.fract t_m := by
        intro hfeq
        have hcd0 : circDist t₀ t_m = 0 := by
          have h1 : t₀ = Int.fract t₀ + (⌊t₀⌋ : ℝ) := by unfold Int.fract; ring
          have h2 : t_m = Int.fract t_m + (⌊t_m⌋ : ℝ) := by unfold Int.fract; ring
          rw [h1, h2, hfeq, circDist_add_int_left, circDist_add_int_right, circDist_self]
        linarith only [ht₀S.2, hcd0, hδ]
      have hmem_p : Int.fract t_m ∈ γ.crossingParams := by
        rw [γ.mem_crossingParams_iff]
        rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
        · exact ⟨(Int.fract t₀, Int.fract t_m),
            γ.selfIntersections_complete (Int.fract_nonneg t₀) hlt (Int.fract_lt_one t_m) hfr_eq,
            Or.inr rfl⟩
        · exact ⟨(Int.fract t_m, Int.fract t₀),
            γ.selfIntersections_complete (Int.fract_nonneg t_m) hgt (Int.fract_lt_one t₀) hfr_eq.symm,
            Or.inl rfl⟩
      exact γ.no_crossing_in_open_arc hne r (γ.arcMid_mem_Ioo hne r) hmem_p
    refine ⟨dist (γ.pos t₀) (γ.pos t_m), hpos, fun t ht => ?_⟩
    have hfr_mem : Int.fract t ∈ S := by
      refine ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have h1 : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
      rwa [h1, circDist_add_int_left] at ht
    have hpos_fr : γ.pos t = γ.pos (Int.fract t) := by
      conv_lhs => rw [show t = Int.fract t + (⌊t⌋ : ℝ) by unfold Int.fract; ring, γ.pos_add_int]
    rw [hpos_fr]; exact hmin hfr_mem
  · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    exfalso; apply hneS; refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h1 : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
    rwa [h1, circDist_add_int_left] at ht

/-! ### 2. Uniform Positive Lower Bound on Every Bounded Polygonal Face Area -/

/-- **Uniform Normal-Box Lower Bound on All Non-Outer Polygonal Faces:**
there exist `c₀ > 0` and `N_box ≥ 1` (depending ONLY on `γ`) such that for EVERY `n ≥ N_box`,
EVERY `α : ℝ`, EVERY fine inscribed polygon `P` (`D : FineInscribedData γ hne n α P`), and EVERY
face `f : (γ.toPlaneGraph hne).Face` with `D.faceEquiv f ≠ P.toStraightLineGraph.outerFace ...`,
`c₀ ≤ P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f)`. -/
theorem exists_uniform_bounded_face_lower_bound (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []) :
    ∃ (c₀ : ℝ) (N_box : ℕ), 0 < c₀ ∧ 1 ≤ N_box ∧
      ∀ (n : ℕ), N_box ≤ n → ∀ (α : ℝ) (P : GenericPolygonalLoop)
        (D : γ.FineInscribedData hne n α P) (f : (γ.toPlaneGraph hne).Face),
        D.faceEquiv f ≠ P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected
            P.toStraightLineGraph_nonempty →
          c₀ ≤ P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) := by
  have h2K_pos : 0 < 2 * γ.crossings.length := by have := List.length_pos_of_ne_nil hne; omega
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  obtain ⟨δ₁, hδ₁_pos, _, huc⟩ := γ.toRegularC1ClosedCurve.uniformContinuous_vel
    (v_min ^ 2 / (32 * v_max)) (by positivity)
  -- For each arc `r : Fin (2K)`, construct normal boxes `QP_r, QM_r` of area `(2 * r_box)² > 0`
  -- and threshold `N_r`:
  have harc_box : ∀ r : Fin (2 * γ.crossings.length),
      ∃ (c_r : ℝ) (N_r : ℕ), 0 < c_r ∧ 1 ≤ N_r ∧
        ∀ (n : ℕ), N_r ≤ n → ∀ (α : ℝ) (P : GenericPolygonalLoop)
          (D : γ.FineInscribedData hne n α P) (b : Bool),
          D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ (r, b)) ≠
              P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected
                P.toStraightLineGraph_nonempty →
            c_r ≤ P.toStraightLineGraph.faceShoelaceArea
              (D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ (r, b))) := by
    intro r
    set t_m := γ.arcMid hne r
    obtain ⟨η_r, hη_pos, hsep_r⟩ := γ.exists_sep_at_arcMid hne r (δ := (δ₁ / 2) / 2) (by positivity)
    obtain ⟨ρ_r, r_r, hρ_pos, hr_pos, hbox⟩ := γ.toRegularC1ClosedCurve.normalBox_subset_faceRegion
      (t_star := t_m) hv_min hv_le hbnd (δ₁ := δ₁ / 2) (by positivity)
      (fun s hs => ⟨(huc s t_m (by linarith only [hs, hδ₁_pos])).1.le,
                    (huc s t_m (by linarith only [hs, hδ₁_pos])).2.le⟩)
      hη_pos hsep_r
    let len_r : ℝ := γ.tauNext hne r - γ.tau r
    have hlen_pos : 0 < len_r := sub_pos.mpr (γ.tau_lt_tauNext hne r)
    let B : ℝ := min (len_r / 4)
      (min (min ((δ₁ / 2) / 8) (η_r / (16 * v_max)))
        (min (r_r / (4 * v_max)) (ρ_r * v_min ^ 2 / (32 * v_max ^ 2))))
    have hB_pos : 0 < B := lt_min (by positivity)
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / B)
    refine ⟨(2 * r_r) ^ 2, max N₁ 1, by positivity, le_max_right _ _, fun n hn α P D b hne_out => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1n_B : (1 : ℝ) / (n : ℝ) < B := by
      have hgt : 1 / B < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
      rw [div_lt_iff₀ hn_rpos]; linarith only [(div_lt_iff₀ hB_pos).mp hgt]
    have h1n_len : (1 : ℝ) / (n : ℝ) < len_r / 4 := lt_of_lt_of_le h1n_B (min_le_left _ _)
    have h1n_box : (1 : ℝ) / (P.numVertices : ℝ) <
        min (min ((δ₁ / 2) / 8) (η_r / (16 * v_max)))
          (min (r_r / (4 * v_max)) (ρ_r * v_min ^ 2 / (32 * v_max ^ 2))) := by
      rw [D.hn_eq]; exact lt_of_lt_of_le h1n_B (min_le_right _ _)
    -- Find intermediate uncrossed segment `u_mid` of `D.fwdChain r` containing `t_m`:
    set m := P.numVertices
    have hm_eq : m = n := D.hn_eq
    set a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
    set L := D.arcSteps r
    have ha := D.startLift_spec r
    have hsp := D.arcSteps_spec r
    have hmn : (m : ℝ) = (n : ℝ) := congrArg Nat.cast D.hn_eq
    have ha_lo : a ≤ γ.tau r := ha.1
    have ha_hi : γ.tau r < a + 1 / (n : ℝ) := by rw [← hmn]; exact ha.2
    have hL_lo : a + (L : ℝ) / (n : ℝ) ≤ γ.tauNext hne r := by rw [← hmn]; exact hsp.2.2.1
    have hL_hi : γ.tauNext hne r < a + ((L : ℝ) + 1) / (n : ℝ) := by rw [← hmn]; exact hsp.2.2.2.1
    have htm_gt : a + 1 / (n : ℝ) < t_m := by
      have : t_m = γ.tau r + len_r / 2 := by dsimp only [t_m, arcMid, len_r]; ring
      linarith only [this, ha_lo, h1n_len, hlen_pos]
    have htm_lt : t_m < a + (L : ℝ) / (n : ℝ) := by
      have : t_m = γ.tauNext hne r - len_r / 2 := by dsimp only [t_m, arcMid, len_r]; ring
      have hdiv : ((L : ℝ) + 1) / (n : ℝ) = (L : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
      linarith only [this, hL_hi, hdiv, h1n_len, hlen_pos]
    set j_mid : ℕ := Nat.floor ((t_m - a) * (n : ℝ))
    have htm_a_pos : 0 < (t_m - a) * (n : ℝ) := by
      have h1 : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_rpos
      exact mul_pos (by linarith only [htm_gt, h1]) hn_rpos
    have hj_ge1 : 1 ≤ j_mid := by
      rw [Nat.one_le_iff_ne_zero]
      have hge1 : (1 : ℝ) ≤ (t_m - a) * (n : ℝ) := by
        have h1 : 1 / (n : ℝ) < t_m - a := by linarith only [htm_gt]
        have h2 := (div_lt_iff₀ hn_rpos).mp h1
        linarith only [h2]
      have := Nat.floor_le_floor hge1
      rw [Nat.floor_one] at this; omega
    have hj_ltL : j_mid < L := by
      rw [Nat.floor_lt htm_a_pos.le]
      have h1 : t_m - a < (L : ℝ) / (n : ℝ) := by linarith only [htm_lt]
      exact (lt_div_iff₀ hn_rpos).mp h1
    set u_mid : Fin m := ⟨((D.crSeg r).1 + j_mid) % m, Nat.mod_lt _ P.numVertices_pos⟩
    have hu_uncr : ∀ q, u_mid ≠ D.crSeg q := D.intermediate_uncrossed r hj_ge1 hj_ltL
    have hu_sub : P.numSub u_mid = 1 := D.numSub_uncrossed hu_uncr
    have hu_cd : circDist (α + (u_mid.1 : ℝ) / (m : ℝ)) t_m ≤ 1 / (m : ℝ) := by
      set q_div : ℕ := ((D.crSeg r).1 + j_mid) / m
      have hdiv_mod : ((D.crSeg r).1 : ℝ) + (j_mid : ℝ) = (m : ℝ) * (q_div : ℝ) + (u_mid.1 : ℝ) := by
        exact_mod_cast (Nat.div_add_mod ((D.crSeg r).1 + j_mid) m).symm
      have hshift : a + (j_mid : ℝ) / (m : ℝ) =
          (α + (u_mid.1 : ℝ) / (m : ℝ)) + ((D.startLift r + (q_div : ℤ) : ℤ) : ℝ) := by
        have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr P.numVertices_pos
        dsimp only [a]; push_cast; field_simp [hm_rpos.ne']; linarith only [hdiv_mod]
      have hflo : (j_mid : ℝ) ≤ (t_m - a) * (n : ℝ) := Nat.floor_le htm_a_pos.le
      have hfhi : (t_m - a) * (n : ℝ) < (j_mid : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo_t : a + (j_mid : ℝ) / (m : ℝ) ≤ t_m := by
        rw [hm_eq]; have := (div_le_iff₀ hn_rpos).mpr hflo; linarith only [this]
      have hhi_t : t_m < a + ((j_mid : ℝ) + 1) / (m : ℝ) := by
        rw [hm_eq]; have := (lt_div_iff₀ hn_rpos).mpr hfhi; linarith only [this]
      have hcd_eq : circDist (α + (u_mid.1 : ℝ) / (m : ℝ)) t_m = circDist (a + (j_mid : ℝ) / (m : ℝ)) t_m := by
        rw [hshift, circDist_add_int_left]
      rw [hcd_eq]
      have habs : |(a + (j_mid : ℝ) / (m : ℝ)) - t_m| ≤ 1 / (m : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hlo_t])]
        have hdiv : ((j_mid : ℝ) + 1) / (m : ℝ) = (j_mid : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
        linarith only [hhi_t, hdiv]
      exact (by simpa using circDist_le_abs_sub_int (a + (j_mid : ℝ) / (m : ℝ)) t_m 0 :
        circDist (a + (j_mid : ℝ) / (m : ℝ)) t_m ≤ |(a + (j_mid : ℝ) / (m : ℝ)) - t_m|).trans habs
    have hboxes := hbox P α u_mid D.hvert hu_sub h1n_box hu_cd
    -- Identify `permOrbitMk Gn.φ (⟨u_mid, 0⟩, b) = D.faceEquiv (permOrbitMk Gγ.φ (r, b))`!
    set e₀ : P.Edge := ⟨u_mid, ⟨0, Nat.succ_pos _⟩⟩
    have hmem_fwd : (e₀, true) ∈ D.fwdChain r :=
      (D.mem_fwdChain_iff r (e₀, true)).mpr (Or.inr (Or.inl ⟨j_mid, hj_ge1, hj_ltL, rfl⟩))
    have hmem_chain : (e₀, b) ∈ D.dartChain (r, b) := by
      cases b
      · dsimp only [FineInscribedData.dartChain]
        exact List.mem_map.mpr ⟨(e₀, true), List.mem_reverse.mpr hmem_fwd, rfl⟩
      · exact hmem_fwd
    have hface_eq : permOrbitMk P.toStraightLineGraph.φ (e₀, b) =
        D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ (r, b)) := by
      rw [(D.faceEquiv_spec).1 (r, b)]
      apply (mem_permOrbitList_iff P.toStraightLineGraph.φ _ _).mp
      rw [(D.faceEquiv_spec).2.1 (r, b), List.mem_flatMap]
      exact ⟨(r, b), (mem_permOrbitList_iff (γ.toPlaneGraph hne).φ (r, b) (r, b)).mpr rfl, hmem_chain⟩
    have hvol_box : ∀ q : ℝ × ℝ,
        volume (Set.Ioo (q.1 - r_r) (q.1 + r_r) ×ˢ Set.Ioo (q.2 - r_r) (q.2 + r_r)) =
          ENNReal.ofReal ((2 * r_r) ^ 2) := fun q => by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show q.1 + r_r - (q.1 - r_r) = 2 * r_r by ring, show q.2 + r_r - (q.2 - r_r) = 2 * r_r by ring,
        ← ENNReal.ofReal_mul (by positivity), sq]
    have hsub_reg : ∃ q : ℝ × ℝ,
        Set.Ioo (q.1 - r_r) (q.1 + r_r) ×ˢ Set.Ioo (q.2 - r_r) (q.2 + r_r) ⊆
          P.toStraightLineGraph.faceRegion P.toStraightLineGraph_isConnected
            P.toStraightLineGraph_nonempty (D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ (r, b))) := by
      rw [← hface_eq]; cases b
      · exact ⟨_, hboxes.2⟩
      · exact ⟨_, hboxes.1⟩
    rcases hsub_reg with ⟨q, hq_sub⟩
    have hvol_eq := P.genericPolygonalLoop_masterField_theorem.2.1 _ hne_out
    have hmono : ENNReal.ofReal ((2 * r_r) ^ 2) ≤
        ENNReal.ofReal (P.toStraightLineGraph.faceShoelaceArea
          (D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ (r, b)))) := by
      rw [← hvol_eq.2, ← hvol_box q]; exact measure_mono hq_sub
    exact (ENNReal.ofReal_le_ofReal_iff hvol_eq.1.le).mp hmono
  -- Take minimum `c₀` and maximum `N_box` over all `r : Fin (2K)`!
  choose c_fn N_fn hc_pos hN_pos hbox_fn using harc_box
  have huniv_ne : (Finset.univ : Finset (Fin (2 * γ.crossings.length))).Nonempty :=
    ⟨⟨0, h2K_pos⟩, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.inf' huniv_ne c_fn
  let N_box : ℕ := Finset.univ.sup' huniv_ne N_fn
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun r _ => hc_pos r
  have hN_ge1 : 1 ≤ N_box := (hN_pos ⟨0, h2K_pos⟩).trans (Finset.le_sup' N_fn (Finset.mem_univ _))
  refine ⟨c₀, N_box, hc₀_pos, hN_ge1, fun n hn α P D f hne_out => ?_⟩
  obtain ⟨⟨r, b⟩, rfl⟩ := permOrbitMk_surjective (γ.toPlaneGraph hne).φ f
  have hc_le : c₀ ≤ c_fn r := Finset.inf'_le c_fn (Finset.mem_univ r)
  have hN_le : N_fn r ≤ n := (Finset.le_sup' N_fn (Finset.mem_univ r)).trans hn
  exact hc_le.trans (hbox_fn r n hN_le α P D b hne_out)

/-! ### 3. Automatic Unique Outer Face, Strict Bounded-Face Positivity, and `toPlanarMap` -/

/-- **Automatic Unique Outer Face and Strict Positivity of EVERY Bounded Face of `γ.toPlaneGraph hne`:**
for EVERY `γ : GenericImmersedC1Loop` with `K ≥ 1` crossings, there exists a UNIQUE outer face
`f_out : (γ.toPlaneGraph hne).Face` with `faceSignedArea f_out < 0` and
`0 < faceSignedArea f` for EVERY bounded face `f ≠ f_out`! -/
theorem exists_unique_outerFace_toPlaneGraph (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []) :
    ∃! f_out : (γ.toPlaneGraph hne).Face,
      (γ.toPlaneGraph hne).faceSignedArea f_out < 0 ∧
      ∀ f : (γ.toPlaneGraph hne).Face, f ≠ f_out → 0 < (γ.toPlaneGraph hne).faceSignedArea f := by
  obtain ⟨c₀, N_box, hc₀_pos, _, hbox⟩ := γ.exists_uniform_bounded_face_lower_bound hne
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  set c_gap : ℝ := 1 / (2 * ((γ.crossingParams.length + 1 : ℕ) : ℝ))
  have hc_gap : 0 < c_gap := by positivity
  obtain ⟨v_max, N₀, hv_max, hN₀, hgen⟩ := γ.exists_inscribedPolygon_generic hc_gap
  let E_const : ℝ := (4 * (γ.crossings.length : ℝ)) * (4 * v_max * v_hi + v_hi ^ 2)
  have hE_nn : 0 ≤ E_const := by positivity
  obtain ⟨N_err, hN_err⟩ := exists_nat_gt (2 * E_const / c₀)
  let n : ℕ := max (max N₀ N_box) N_err
  have hn_ge0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_box : N_box ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨_, _, α, _, _, hadm⟩ := γ.exists_admissible_shift n hn_pos
  obtain ⟨P, hn_eq, hvert, hseg_inj, hcr_iff, hsign, hdist, hV, hE, hF⟩ := hgen n hn_ge0 α hadm
  let D : γ.FineInscribedData hne n α P :=
    { hn_eq, hvert, hseg_inj, hcr_iff, hsign, v_max, hv_max, hdist,
      hcard_V := hV, hcard_E := hE, hcard_F := hF }
  let f_out : (γ.toPlaneGraph hne).Face :=
    D.faceEquiv.symm (P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected
      P.toStraightLineGraph_nonempty)
  have herr_lt : E_const / (n : ℝ) < c₀ / 2 := by
    have hgt : 2 * E_const / c₀ < (n : ℝ) := lt_of_lt_of_le hN_err (Nat.cast_le.mpr (le_max_right _ _))
    have h1 := (div_lt_iff₀ hc₀_pos).mp hgt
    rw [div_lt_iff₀ hn_rpos]; linarith only [h1]
  have hpos_bnd : ∀ f : (γ.toPlaneGraph hne).Face, f ≠ f_out →
      0 < (γ.toPlaneGraph hne).faceSignedArea f := by
    intro f hf_ne
    have hne_out : D.faceEquiv f ≠ P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected
        P.toStraightLineGraph_nonempty := fun h => hf_ne (D.faceEquiv.injective (h.trans (D.faceEquiv.apply_symm_apply _).symm))
    have hlb := hbox n hn_box α P D f hne_out
    have herr := D.abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi (fun t => (hbnd t).2) f
    have hlt := herr.trans_lt herr_lt
    linarith only [hlb, (abs_lt.mp hlt).2, hc₀_pos]
  have hneg_out : (γ.toPlaneGraph hne).faceSignedArea f_out < 0 := by
    let : Fintype (γ.toPlaneGraph hne).Face := Fintype.ofFinite _
    have hsum0 : ∑ f : (γ.toPlaneGraph hne).Face, (γ.toPlaneGraph hne).faceSignedArea f = 0 :=
      (γ.toPlaneGraph hne).sum_faceSignedArea_eq_zero
    have hsplit : (γ.toPlaneGraph hne).faceSignedArea f_out +
        ∑ f ∈ Finset.univ.erase f_out, (γ.toPlaneGraph hne).faceSignedArea f = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ f_out)]; exact hsum0
    have hcard_ge : 2 ≤ Fintype.card (γ.toPlaneGraph hne).Face := by
      have hcf := (γ.euler_planar_toPlaneGraph hne).1
      rw [Nat.card_eq_fintype_card] at hcf; omega
    have herase_ne : (Finset.univ.erase f_out).Nonempty := by
      have hcard_e : 1 ≤ (Finset.univ.erase f_out).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      exact Finset.card_pos.mp hcard_e
    have hsum_pos : 0 < ∑ f ∈ Finset.univ.erase f_out, (γ.toPlaneGraph hne).faceSignedArea f :=
      Finset.sum_pos (fun f hf => hpos_bnd f (Finset.mem_erase.mp hf).1) herase_ne
    linarith only [hsplit, hsum_pos]
  refine ⟨f_out, ⟨hneg_out, hpos_bnd⟩, fun f' ⟨hneg', _⟩ => ?_⟩
  by_contra hne_f
  linarith only [hneg', hpos_bnd f' hne_f]

/-- **Automatic Planar Piecewise-`C¹` Map of ANY Generic Immersed `C¹` Closed Loop**
with `K = γ.crossings.length ≥ 1` crossings (zero hand-supplied Euler proof, outer face,
or bounded-face positivity assumptions). -/
def toPlanarMap (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []) :
    PlanarPiecewiseC1Map (Fin γ.crossings.length) (Fin (2 * γ.crossings.length)) where
  toEmbeddedPiecewiseC1Graph := γ.toPlaneGraph hne
  euler_planar := (γ.euler_planar_toPlaneGraph hne).2
  outerFace := Classical.choose (γ.exists_unique_outerFace_toPlaneGraph hne)
  boundedFace_area_pos := (Classical.choose_spec (γ.exists_unique_outerFace_toPlaneGraph hne)).1.2

lemma toPlanarMap_outerFace_neg (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ []) :
    (γ.toPlaneGraph hne).faceSignedArea (γ.toPlanarMap hne).outerFace < 0 :=
  (Classical.choose_spec (γ.exists_unique_outerFace_toPlaneGraph hne)).1.1

/-- **Outer-Face Stabilization:**
for any speed bound `v_bound > 0`, there exists `N_stab` such that for EVERY `n ≥ N_stab` and
EVERY fine inscribed polygon `P` (`D : FineInscribedData γ hne n α P` with `D.v_max ≤ v_bound`),
`D.faceEquiv` maps `(γ.toPlanarMap hne).outerFace` to `P.toStraightLineGraph.outerFace`. -/
theorem outerFace_stabilizes (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    (v_bound : ℝ) :
    ∃ N_stab : ℕ, 1 ≤ N_stab ∧
      ∀ (n : ℕ), N_stab ≤ n → ∀ (α : ℝ) (P : GenericPolygonalLoop)
        (D : γ.FineInscribedData hne n α P), D.v_max ≤ v_bound →
          D.faceEquiv (γ.toPlanarMap hne).outerFace =
            P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected
              P.toStraightLineGraph_nonempty := by
  obtain ⟨c₀, N_box, hc₀_pos, hN_box, hbox⟩ := γ.exists_uniform_bounded_face_lower_bound hne
  obtain ⟨v_min, v_hi, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_hi : 0 ≤ v_hi := hv_min.le.trans hv_le
  let E_const : ℝ := (4 * (γ.crossings.length : ℝ)) * (4 * v_bound * v_hi + v_hi ^ 2)
  obtain ⟨N_err, hN_err⟩ := exists_nat_gt (E_const / c₀)
  refine ⟨max N_box (max N_err 1), le_trans hN_box (le_max_left _ _), fun n hn α P D hv_le_b => ?_⟩
  by_contra hne_out
  have hn_box : N_box ≤ n := (le_max_left _ _).trans hn
  have hn_err : N_err ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlb := hbox n hn_box α P D (γ.toPlanarMap hne).outerFace hne_out
  have herr := D.abs_faceShoelaceArea_sub_faceSignedArea_le hv_hi (fun t => (hbnd t).2)
    (γ.toPlanarMap hne).outerFace
  have hmono : (4 * (γ.crossings.length : ℝ)) * (4 * D.v_max * v_hi + v_hi ^ 2) / (n : ℝ) ≤
      E_const / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hn_rpos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hv_le_b, hv_hi]) (by positivity)
  have hlt_c0 : E_const / (n : ℝ) < c₀ := by
    have hgt : E_const / c₀ < (n : ℝ) := lt_of_lt_of_le hN_err (Nat.cast_le.mpr hn_err)
    rw [div_lt_iff₀ hn_rpos]; linarith only [(div_lt_iff₀ hc₀_pos).mp hgt]
  have hneg := γ.toPlanarMap_outerFace_neg hne
  have hdiff := (abs_lt.mp (herr.trans_lt (hmono.trans_lt hlt_c0))).2
  linarith only [hlb, hneg, hdiff]

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
