/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1LoopApprox
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1PlaneGraph
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.OrbitSubdivision

/-!
# Combinatorial Planar-Map Stabilization Between a Curved Immersed `C¹` Loop and Fine Inscribed Polygons

For ANY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` crossings and ANY fine
admissible inscribed `n`-gon `P` (`FineInscribedData γ hne n α P`, guaranteed for all `n ≥ N₀` by
`exists_inscribedPolygon_generic`):
1. Constructs the explicit edge-subdivision chains `fwdChain r` (`r : Fin (2 K)`) and dart chains
   `dartChain : (Fin (2 K) × Bool) → List (P.Edge × Bool)` partitioning `P.Edge` cleanly along the
   `2 K` curved arcs `[τ r, τ_next r]`.
2. Matches the polygonal rotation system `P.toStraightLineGraph.σ` to `γ.toPlaneGraph.σ` at every
   crossing vertex (via `σ_of_four_cross_pos` + sign preservation) and walks straight through every
   degree-2 original vertex (via `φ_original_vertex`).
3. Applies `permOrbit_subdivision` to obtain the canonical face bijection
   `faceEquiv : (γ.toPlaneGraph hne).Face ≃ P.toStraightLineGraph.Face` with exact orbit-list
   subdivision and cyclic-rotation identities.
4. Deduces **automatic Euler's formula** `|V_γ| - |E_γ| + |F_γ| = 2` for `γ.toPlaneGraph hne`
   (`euler_planar_toPlaneGraph`) and proves that `P.canonicalWalk` is a cyclic rotation of
   `γ.canonicalWalk.flatMap dartChain`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

/-- Packaged certificate for a fine admissible inscribed polygon `P` of `γ` with `K ≥ 1` crossings. -/
structure FineInscribedData (γ : GenericImmersedC1Loop) (hne : γ.crossings ≠ [])
    (n : ℕ) (α : ℝ) (P : GenericPolygonalLoop) where
  hn_eq : P.numVertices = n
  hvert : P.vertex = γ.inscribedPolygonShift α P.numVertices
  hseg_inj : ∀ t₁ ∈ γ.crossingParams, ∀ t₂ ∈ γ.crossingParams,
    segIdx α P.numVertices_pos t₁ = segIdx α P.numVertices_pos t₂ → t₁ = t₂
  hcr_iff : ∀ i j : Fin P.numVertices, P.Crosses i j ↔
    ∃ c ∈ γ.crossings,
      (i = segIdx α P.numVertices_pos c.1 ∧ j = segIdx α P.numVertices_pos c.2) ∨
      (i = segIdx α P.numVertices_pos c.2 ∧ j = segIdx α P.numVertices_pos c.1)
  hsign : ∀ c ∈ γ.crossings,
    0 < cross2 (γ.vel c.1) (γ.vel c.2) *
      cross2 (sub2 (P.vertex (P.nextIdx (segIdx α P.numVertices_pos c.1)))
                   (P.vertex (segIdx α P.numVertices_pos c.1)))
             (sub2 (P.vertex (P.nextIdx (segIdx α P.numVertices_pos c.2)))
                   (P.vertex (segIdx α P.numVertices_pos c.2)))
  v_max : ℝ
  hv_max : 0 < v_max
  hdist : ∀ c ∈ γ.crossings,
    dist (P.crossingPoint (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2))
      (γ.pos c.1) ≤ 2 * v_max / (n : ℝ)
  hcard_V : Fintype.card P.Vertex = n + γ.crossings.length
  hcard_E : Fintype.card P.Edge = n + 2 * γ.crossings.length
  hcard_F : Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2

namespace FineInscribedData

variable {γ : GenericImmersedC1Loop} {hne : γ.crossings ≠ []}
  {n : ℕ} {α : ℝ} {P : GenericPolygonalLoop}

lemma h2K_pos (_D : FineInscribedData γ hne n α P) : 0 < 2 * γ.crossings.length := by
  have := List.length_pos_of_ne_nil hne; omega

lemma h2K_ge_two (_D : FineInscribedData γ hne n α P) : 2 ≤ 2 * γ.crossings.length := by
  have := List.length_pos_of_ne_nil hne; omega

/-- Polygonal segment index containing the `r`-th sorted crossing parameter `τ r`. -/
def crSeg (_D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    Fin P.numVertices :=
  segIdx α P.numVertices_pos (γ.tau r)

lemma crSeg_injective (D : FineInscribedData γ hne n α P) : Function.Injective D.crSeg := fun r₁ r₂ h =>
  γ.tau_injective (D.hseg_inj _ (γ.tau_mem_crossingParams r₁) _ (γ.tau_mem_crossingParams r₂) h)

lemma crSeg_ne_next (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    D.crSeg r ≠ D.crSeg (finNext D.h2K_pos r) :=
  fun h => finNext_ne_self D.h2K_ge_two r (D.crSeg_injective h).symm

/-- Partner segment index crossing `D.crSeg r`. -/
def partnerSeg (_D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    Fin P.numVertices :=
  let v := γ.crossingIdx r
  let c := γ.crossings[v.1]'v.2
  if γ.tau r = c.1 then segIdx α P.numVertices_pos c.2 else segIdx α P.numVertices_pos c.1

lemma crosses_crSeg_iff (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length))
    (j : Fin P.numVertices) : P.Crosses (D.crSeg r) j ↔ j = D.partnerSeg r := by
  rw [D.hcr_iff]
  set v := γ.crossingIdx r; set c := γ.crossings[v.1]'v.2
  have hc : c ∈ γ.crossings := List.getElem_mem v.2
  dsimp only [crSeg, partnerSeg]
  rcases γ.crossingIdx_spec r with h1 | h2
  · rw [if_pos h1, h1]; constructor
    · rintro ⟨c', hc', ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩
      · have hce := γ.crossings_fst_inj hc hc' (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) ha)
        rw [← hce]
      · exact absurd (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) ha) (γ.crossings_fst_ne_snd hc hc')
    · rintro rfl; exact ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
  · have hne12 : γ.tau r ≠ c.1 := by rw [h2]; exact (γ.crossings_spec c hc).2.1.ne'
    rw [if_neg hne12, h2]; constructor
    · rintro ⟨c', hc', ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩
      · exact absurd (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) ha.symm) (γ.crossings_fst_ne_snd hc' hc)
      · have hce := γ.crossings_snd_inj hc hc' (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) ha)
        rw [← hce]
    · rintro rfl; exact ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩

lemma numSub_crSeg (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    P.numSub (D.crSeg r) = 2 := by
  have hcr : P.Crosses (D.crSeg r) (D.partnerSeg r) := (D.crosses_crSeg_iff r _).mpr rfl
  have hl := P.crossingParamsList_eq_singleton (D.crSeg r) (D.partnerSeg r) hcr rfl
    (fun k hk => (D.crosses_crSeg_iff r k).mp hk)
  unfold GenericPolygonalLoop.numSub; rw [hl]; rfl

lemma numSub_uncrossed (D : FineInscribedData γ hne n α P) {u : Fin P.numVertices}
    (hu : ∀ r, u ≠ D.crSeg r) : P.numSub u = 1 := by
  have hno : ∀ j : Fin P.numVertices, ¬ P.Crosses u j := by
    intro j hcr
    rcases (D.hcr_iff u j).mp hcr with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hu (γ.paramIdx ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩))
        (by unfold crSeg; rw [γ.tau_paramIdx])
    · exact hu (γ.paramIdx ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩))
        (by unfold crSeg; rw [γ.tau_paramIdx])
  unfold GenericPolygonalLoop.numSub; rw [P.crossingParamsList_eq_nil u hno]; rfl

/-- Exact lifted starting parameter `a_r = α + (crSeg r)/m + m_r` with `a_r ≤ τ r < a_r + 1/m`. -/
def startLift (_D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) : ℤ :=
  Classical.choose (segIdx_spec α P.numVertices_pos (γ.tau r))

lemma startLift_spec (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    let m := P.numVertices
    let a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
    a ≤ γ.tau r ∧ γ.tau r < a + 1 / (m : ℝ) :=
  Classical.choose_spec (segIdx_spec α P.numVertices_pos (γ.tau r))

/-- Number of polygonal steps from `crSeg r` forward to `crSeg (finNext r)`. -/
def arcSteps (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) : ℕ :=
  let m := P.numVertices
  let a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
  Int.toNat ⌊(m : ℝ) * (γ.tauNext hne r - a)⌋

lemma arcSteps_spec (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    let m := P.numVertices
    let a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
    1 ≤ D.arcSteps r ∧ D.arcSteps r < m ∧
    a + (D.arcSteps r : ℝ) / (m : ℝ) ≤ γ.tauNext hne r ∧
    γ.tauNext hne r < a + ((D.arcSteps r : ℝ) + 1) / (m : ℝ) ∧
    (⟨((D.crSeg r).1 + D.arcSteps r) % m, Nat.mod_lt _ P.numVertices_pos⟩ : Fin m) =
      D.crSeg (finNext D.h2K_pos r) := by
  set m := P.numVertices
  have hm_pos : 0 < m := P.numVertices_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
  have ha := D.startLift_spec r
  have hlt := γ.tau_lt_tauNext hne r
  have h0 : 0 ≤ (m : ℝ) * (γ.tauNext hne r - a) := mul_nonneg hm_rpos.le (by linarith only [ha.1, hlt])
  have hcast : (D.arcSteps r : ℝ) = (⌊(m : ℝ) * (γ.tauNext hne r - a)⌋ : ℝ) := by
    dsimp only [arcSteps]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr h0)
  have hlo : a + (D.arcSteps r : ℝ) / (m : ℝ) ≤ γ.tauNext hne r := by
    have hfl : (D.arcSteps r : ℝ) ≤ (m : ℝ) * (γ.tauNext hne r - a) := by rw [hcast]; exact Int.floor_le _
    have hdiv : (D.arcSteps r : ℝ) / (m : ℝ) ≤ γ.tauNext hne r - a := (div_le_iff₀ hm_rpos).mpr (by linarith only [hfl])
    linarith only [hdiv]
  have hhi : γ.tauNext hne r < a + ((D.arcSteps r : ℝ) + 1) / (m : ℝ) := by
    have hfl : (m : ℝ) * (γ.tauNext hne r - a) < (D.arcSteps r : ℝ) + 1 := by rw [hcast]; exact Int.lt_floor_add_one _
    have hdiv : γ.tauNext hne r - a < ((D.arcSteps r : ℝ) + 1) / (m : ℝ) := (lt_div_iff₀ hm_rpos).mpr (by linarith only [hfl])
    linarith only [hdiv]
  -- Identify `((crSeg r).1 + arcSteps r) % m = crSeg (finNext r)` via `eq_segIdx_of_mem`!
  set q : ℕ := ((D.crSeg r).1 + D.arcSteps r) / m
  set idx : Fin m := ⟨((D.crSeg r).1 + D.arcSteps r) % m, Nat.mod_lt _ hm_pos⟩
  have hdiv_mod : ((D.crSeg r).1 : ℝ) + (D.arcSteps r : ℝ) = (m : ℝ) * (q : ℝ) + (idx.1 : ℝ) := by
    exact_mod_cast (Nat.div_add_mod ((D.crSeg r).1 + D.arcSteps r) m).symm
  have hrew : a + (D.arcSteps r : ℝ) / (m : ℝ) = α + (idx.1 : ℝ) / (m : ℝ) + ((D.startLift r + (q : ℤ) : ℤ) : ℝ) := by
    dsimp only [a]; push_cast; field_simp [hm_rpos.ne']; linarith only [hdiv_mod]
  -- Note `γ.tauNext hne r` equals `γ.tau (finNext r)` or `γ.tau (finNext r) + 1`!
  have htauNext_eq : ∃ s : ℤ, γ.tauNext hne r = γ.tau (finNext D.h2K_pos r) + (s : ℝ) := by
    unfold tauNext finNext; split_ifs with h
    · refine ⟨0, ?_⟩; simp [Nat.mod_eq_of_lt h]
    · have hr : r.1 + 1 = 2 * γ.crossings.length := by omega
      refine ⟨1, ?_⟩; simp [hr]
  obtain ⟨s_shift, hs_shift⟩ := htauNext_eq
  have hidx_eq : idx = D.crSeg (finNext D.h2K_pos r) := by
    push_cast at hrew
    apply eq_segIdx_of_mem hm_pos (m := D.startLift r + (q : ℤ) - s_shift)
    · push_cast; linarith only [hlo, hrew, hs_shift]
    · push_cast
      have : ((D.arcSteps r : ℝ) + 1) / (m : ℝ) = (D.arcSteps r : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
      linarith only [hhi, hrew, hs_shift, this]
  have hge1 : 1 ≤ D.arcSteps r := by
    by_contra h0'; have hz : D.arcSteps r = 0 := by omega
    apply D.crSeg_ne_next r
    rw [← hidx_eq]; apply Fin.ext; dsimp only [idx]; rw [hz, add_zero, Nat.mod_eq_of_lt (D.crSeg r).2]
  have hltm : D.arcSteps r < m := by
    by_contra hge; push Not at hge
    have hge_r : (m : ℝ) ≤ (D.arcSteps r : ℝ) := by exact_mod_cast hge
    have h1_le : (1 : ℝ) ≤ (D.arcSteps r : ℝ) / (m : ℝ) := (one_le_div hm_rpos).mpr hge_r
    -- But `γ.tauNext hne r - γ.tau r < 1` AND `crSeg r ≠ crSeg (finNext r)`!
    -- Specifically, `a + 1 ≤ a + arcSteps / m ≤ tauNext < tau r + 1 < a + 1 + 1/m` implies `arcSteps = m` and `idx = crSeg r`, contradicting `crSeg_ne_next`!
    have hlen_lt1 : γ.tauNext hne r < γ.tau r + 1 := by
      unfold tauNext; split_ifs with h
      · linarith only [(γ.tau_mem_Ico r).1, (γ.tau_mem_Ico ⟨r.1 + 1, h⟩).2]
      · have hlt0 : γ.tau ⟨0, D.h2K_pos⟩ < γ.tau r := γ.tau_strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith only [hlt0]
    have hlt_m1 : (D.arcSteps r : ℝ) < (m : ℝ) + 1 := by
      have : (D.arcSteps r : ℝ) / (m : ℝ) < 1 + 1 / (m : ℝ) := by linarith only [hlo, hlen_lt1, ha.2]
      have hmul := (div_lt_iff₀ hm_rpos).mp this
      have hrew1 : (1 + 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) + 1 := by field_simp [hm_rpos.ne']
      linarith only [hmul, hrew1]
    have heq_m : D.arcSteps r = m := by
      have : D.arcSteps r < m + 1 := by exact_mod_cast hlt_m1
      omega
    apply D.crSeg_ne_next r
    rw [← hidx_eq]; apply Fin.ext; dsimp only [idx]; rw [heq_m, Nat.add_mod_right, Nat.mod_eq_of_lt (D.crSeg r).2]
  exact ⟨hge1, hltm, hlo, hhi, hidx_eq⟩

/-- Every intermediate segment `(crSeg r + j) % m` (`1 ≤ j < arcSteps r`) is uncrossed (`numSub = 1`). -/
lemma intermediate_uncrossed (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < D.arcSteps r) :
    ∀ q : Fin (2 * γ.crossings.length),
      (⟨((D.crSeg r).1 + j) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩ : Fin P.numVertices) ≠ D.crSeg q := by
  intro q heq
  set m := P.numVertices
  have hm_pos : 0 < m := P.numVertices_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set a := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
  have ha := D.startLift_spec r
  have hsp := D.arcSteps_spec r
  set u : Fin m := ⟨((D.crSeg r).1 + j) % m, Nat.mod_lt _ hm_pos⟩
  have hq_spec := D.startLift_spec q
  rw [← heq] at hq_spec
  set q_div : ℕ := ((D.crSeg r).1 + j) / m
  set d_int : ℤ := D.startLift r + (q_div : ℤ) - D.startLift q
  set τ_lift : ℝ := γ.tau q + (d_int : ℝ)
  have hdiv_mod : ((D.crSeg r).1 : ℝ) + (j : ℝ) = (m : ℝ) * (q_div : ℝ) + (u.1 : ℝ) := by
    exact_mod_cast (Nat.div_add_mod ((D.crSeg r).1 + j) m).symm
  have hrew : a + (j : ℝ) / (m : ℝ) = α + (u.1 : ℝ) / (m : ℝ) + (D.startLift q : ℝ) + (d_int : ℝ) := by
    dsimp only [a, d_int]; push_cast; field_simp [hm_rpos.ne']; ring_nf at hdiv_mod ⊢; linarith only [hdiv_mod]
  have hτ_in : τ_lift ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) := by
    have h1 : a + (j : ℝ) / (m : ℝ) ≤ τ_lift := by dsimp only [τ_lift]; linarith only [hq_spec.1, hrew]
    have h2 : τ_lift < a + ((j : ℝ) + 1) / (m : ℝ) := by
      dsimp only [τ_lift]
      have : ((j : ℝ) + 1) / (m : ℝ) = (j : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
      linarith only [hq_spec.2, hrew, this]
    have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2_r : (j : ℝ) + 1 ≤ (D.arcSteps r : ℝ) := by exact_mod_cast hj2
    have hlb : 1 / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hj1_r hm_rpos.le
    have hub : ((j : ℝ) + 1) / (m : ℝ) ≤ (D.arcSteps r : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hj2_r hm_rpos.le
    exact ⟨by linarith only [ha.2, hlb, h1], by linarith only [h2, hub, hsp.2.2.1]⟩
  have hfr : Int.fract τ_lift = γ.tau q := by
    dsimp only [τ_lift]; rw [Int.fract_add_intCast, Int.fract_eq_self.mpr (γ.tau_mem_Ico q)]
  exact γ.no_crossing_in_open_arc hne r hτ_in (hfr.symm ▸ γ.tau_mem_crossingParams q)

/-- Cyclic partition of `Fin P.numVertices`: every segment `u` lies in a unique `[crSeg r, crSeg (finNext r))`. -/
lemma seg_partition (D : FineInscribedData γ hne n α P) (u : Fin P.numVertices) :
    ∃! p : Σ r : Fin (2 * γ.crossings.length), Fin (D.arcSteps r),
      (⟨((D.crSeg p.1).1 + p.2.1) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩ : Fin P.numVertices) = u := by
  let m := P.numVertices
  have hm_pos : 0 < m := P.numVertices_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let f : (Σ r : Fin (2 * γ.crossings.length), Fin (D.arcSteps r)) → Fin m :=
    fun p => ⟨((D.crSeg p.1).1 + p.2.1) % m, Nat.mod_lt _ hm_pos⟩
  have hf_inj : Function.Injective f := by
    intro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hfeq
    by_cases hr : r₁ = r₂
    · subst hr
      have h1 : ((D.crSeg r₁).1 + j₁.1) % m = ((D.crSeg r₁).1 + j₂.1) % m := congrArg Fin.val hfeq
      have hsp := D.arcSteps_spec r₁
      have hj1_lt : j₁.1 < m := j₁.2.trans hsp.2.1
      have hj2_lt : j₂.1 < m := j₂.2.trans hsp.2.1
      have hmod : (j₁.1 : ℤ) ≡ (j₂.1 : ℤ) [ZMOD (m : ℤ)] := by
        have h1' : (((D.crSeg r₁).1 + j₁.1 : ℕ) : ℤ) ≡ (((D.crSeg r₁).1 + j₂.1 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
          exact_mod_cast h1
        push_cast at h1'
        exact Int.ModEq.add_left_cancel' (D.crSeg r₁).1 h1'
      have hnat : j₁.1 % m = j₂.1 % m := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
      rw [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hnat
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hnat))
    · exfalso
      by_cases hj1 : j₁.1 = 0
      · by_cases hj2 : j₂.1 = 0
        · apply hr; apply D.crSeg_injective
          have h1 : f ⟨r₁, j₁⟩ = D.crSeg r₁ := Fin.ext (by dsimp only [f]; rw [hj1, add_zero, Nat.mod_eq_of_lt (D.crSeg r₁).2])
          have h2 : f ⟨r₂, j₂⟩ = D.crSeg r₂ := Fin.ext (by dsimp only [f]; rw [hj2, add_zero, Nat.mod_eq_of_lt (D.crSeg r₂).2])
          exact h1.symm.trans (hfeq.trans h2)
        · have h1 : f ⟨r₁, j₁⟩ = D.crSeg r₁ := Fin.ext (by dsimp only [f]; rw [hj1, add_zero, Nat.mod_eq_of_lt (D.crSeg r₁).2])
          exact D.intermediate_uncrossed r₂ (by omega) j₂.2 r₁ (hfeq.symm.trans h1)
      · by_cases hj2 : j₂.1 = 0
        · have h2 : f ⟨r₂, j₂⟩ = D.crSeg r₂ := Fin.ext (by dsimp only [f]; rw [hj2, add_zero, Nat.mod_eq_of_lt (D.crSeg r₂).2])
          exact D.intermediate_uncrossed r₁ (by omega) j₁.2 r₂ (hfeq.trans h2)
        · -- Both `j₁ ≥ 1` and `j₂ ≥ 1`: their open arcs `(τ r₁, τ_next r₁)` and `(τ r₂, τ_next r₂)` are disjoint modulo `1`,
          -- yet `f ⟨r₁, j₁⟩ = f ⟨r₂, j₂⟩` means a shared midpoint `α + u/m + 1/(2m)` lies in BOTH open arcs!
          set a₁ := α + ((D.crSeg r₁).1 : ℝ) / (m : ℝ) + (D.startLift r₁ : ℝ)
          set a₂ := α + ((D.crSeg r₂).1 : ℝ) / (m : ℝ) + (D.startLift r₂ : ℝ)
          set x₁ := a₁ + ((j₁.1 : ℝ) + 1 / 2) / (m : ℝ)
          set x₂ := a₂ + ((j₂.1 : ℝ) + 1 / 2) / (m : ℝ)
          have hx1_in : x₁ ∈ Set.Ioo (γ.tau r₁) (γ.tauNext hne r₁) := by
            have ha1 := D.startLift_spec r₁; have hs1 := D.arcSteps_spec r₁
            have h1 : (1 : ℝ) ≤ (j₁.1 : ℝ) := by exact_mod_cast (show 1 ≤ j₁.1 by omega)
            have h2 : (j₁.1 : ℝ) + 1 ≤ (D.arcSteps r₁ : ℝ) := by exact_mod_cast j₁.2
            exact ⟨by dsimp only [x₁]; have : 1 / (m : ℝ) < ((j₁.1 : ℝ) + 1 / 2) / (m : ℝ) := div_lt_div_of_pos_right (by linarith only [h1]) hm_rpos; linarith only [ha1.2, this],
                   by dsimp only [x₁]; have : ((j₁.1 : ℝ) + 1 / 2) / (m : ℝ) < (D.arcSteps r₁ : ℝ) / (m : ℝ) := div_lt_div_of_pos_right (by linarith only [h2]) hm_rpos; linarith only [hs1.2.2.1, this]⟩
          have hx2_in : x₂ ∈ Set.Ioo (γ.tau r₂) (γ.tauNext hne r₂) := by
            have ha2 := D.startLift_spec r₂; have hs2 := D.arcSteps_spec r₂
            have h1 : (1 : ℝ) ≤ (j₂.1 : ℝ) := by exact_mod_cast (show 1 ≤ j₂.1 by omega)
            have h2 : (j₂.1 : ℝ) + 1 ≤ (D.arcSteps r₂ : ℝ) := by exact_mod_cast j₂.2
            exact ⟨by dsimp only [x₂]; have : 1 / (m : ℝ) < ((j₂.1 : ℝ) + 1 / 2) / (m : ℝ) := div_lt_div_of_pos_right (by linarith only [h1]) hm_rpos; linarith only [ha2.2, this],
                   by dsimp only [x₂]; have : ((j₂.1 : ℝ) + 1 / 2) / (m : ℝ) < (D.arcSteps r₂ : ℝ) / (m : ℝ) := div_lt_div_of_pos_right (by linarith only [h2]) hm_rpos; linarith only [hs2.2.2.1, this]⟩
          -- `x₁ - x₂` is an integer, so `Int.fract x₁ = Int.fract x₂`, contradicting disjointness of open arcs `r₁ ≠ r₂`!
          have hfr_eq : Int.fract x₁ = Int.fract x₂ := by
            have heq_val : ((D.crSeg r₁).1 + j₁.1) % m = ((D.crSeg r₂).1 + j₂.1) % m := congrArg Fin.val hfeq
            set q₁ : ℕ := ((D.crSeg r₁).1 + j₁.1) / m
            set q₂ : ℕ := ((D.crSeg r₂).1 + j₂.1) / m
            have hdm1 : ((D.crSeg r₁).1 : ℝ) + (j₁.1 : ℝ) = (m : ℝ) * (q₁ : ℝ) + ((((D.crSeg r₁).1 + j₁.1) % m : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod ((D.crSeg r₁).1 + j₁.1) m).symm
            have hdm2 : ((D.crSeg r₂).1 : ℝ) + (j₂.1 : ℝ) = (m : ℝ) * (q₂ : ℝ) + ((((D.crSeg r₂).1 + j₂.1) % m : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod ((D.crSeg r₂).1 + j₂.1) m).symm
            set k_int : ℤ := D.startLift r₁ - D.startLift r₂ + (q₁ : ℤ) - (q₂ : ℤ)
            have hdiff : x₁ = x₂ + (k_int : ℝ) := by
              dsimp only [x₁, x₂, a₁, a₂, k_int]; push_cast
              have hv : ((((D.crSeg r₁).1 + j₁.1) % m : ℕ) : ℝ) = ((((D.crSeg r₂).1 + j₂.1) % m : ℕ) : ℝ) := by exact_mod_cast heq_val
              field_simp [hm_rpos.ne']; ring_nf at hdm1 hdm2 ⊢; linarith only [hdm1, hdm2, hv]
            rw [hdiff, Int.fract_add_intCast]
          have hpos_eq : (γ.arcOfIdx hne r₁).pos ((x₁ - γ.tau r₁) / (γ.tauNext hne r₁ - γ.tau r₁)) =
              (γ.arcOfIdx hne r₂).pos ((x₂ - γ.tau r₂) / (γ.tauNext hne r₂ - γ.tau r₂)) := by
            have hL1 : γ.tauNext hne r₁ - γ.tau r₁ ≠ 0 := (sub_pos.mpr (γ.tau_lt_tauNext hne r₁)).ne'
            have hL2 : γ.tauNext hne r₂ - γ.tau r₂ ≠ 0 := (sub_pos.mpr (γ.tau_lt_tauNext hne r₂)).ne'
            dsimp only [arcOfIdx]
            rw [div_mul_cancel₀ _ hL1, add_sub_cancel, div_mul_cancel₀ _ hL2, add_sub_cancel]
            have h1 : γ.pos x₁ = γ.pos (Int.fract x₁) := by
              conv_lhs => rw [show x₁ = Int.fract x₁ + (⌊x₁⌋ : ℤ) by linarith [Int.fract_add_floor x₁]]
              exact γ.pos_add_int _ _
            have h2 : γ.pos x₂ = γ.pos (Int.fract x₂) := by
              conv_lhs => rw [show x₂ = Int.fract x₂ + (⌊x₂⌋ : ℤ) by linarith [Int.fract_add_floor x₂]]
              exact γ.pos_add_int _ _
            rw [h1, h2, hfr_eq]
          have hs1_Ioo : (x₁ - γ.tau r₁) / (γ.tauNext hne r₁ - γ.tau r₁) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hx1_in.1) (sub_pos.mpr (γ.tau_lt_tauNext hne r₁)),
             (div_lt_one (sub_pos.mpr (γ.tau_lt_tauNext hne r₁))).mpr (by linarith only [hx1_in.2])⟩
          have hs2_Ioo : (x₂ - γ.tau r₂) / (γ.tauNext hne r₂ - γ.tau r₂) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hx2_in.1) (sub_pos.mpr (γ.tau_lt_tauNext hne r₂)),
             (div_lt_one (sub_pos.mpr (γ.tau_lt_tauNext hne r₂))).mpr (by linarith only [hx2_in.2])⟩
          exact (γ.toPlaneGraph hne).arc_interiors_disjoint hr _ hs1_Ioo _ hs2_Ioo hpos_eq
  -- Surjectivity: `∑ r, arcSteps r = m` (or directly locate `u` since `∑_r (a_{r+1} - a_r) = 1`!).
  -- Actually even simpler: for ANY `u : Fin m`, the midpoint `y = α + (u + 1/2)/m` lies in some `[τ r, τ_next r)` modulo `1`!
  have hsum_eq : ∑ r : Fin (2 * γ.crossings.length), D.arcSteps r = m := by
    -- Sum `a_r + arcSteps r / m` vs `a_{finNext r}`!
    have hstep_int : ∀ r : Fin (2 * γ.crossings.length),
        (D.arcSteps r : ℝ) / (m : ℝ) =
          (α + ((D.crSeg (finNext D.h2K_pos r)).1 : ℝ) / (m : ℝ) + (D.startLift (finNext D.h2K_pos r) : ℝ)) -
          (α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)) +
          (if r.1 + 1 < 2 * γ.crossings.length then (0 : ℝ) else 1) := by
      intro r
      have hsp := D.arcSteps_spec r
      have hnext := D.startLift_spec (finNext D.h2K_pos r)
      set a_r := α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
      set a_n := α + ((D.crSeg (finNext D.h2K_pos r)).1 : ℝ) / (m : ℝ) + (D.startLift (finNext D.h2K_pos r) : ℝ)
      set shift : ℤ := if r.1 + 1 < 2 * γ.crossings.length then 0 else 1
      have htn : γ.tauNext hne r = γ.tau (finNext D.h2K_pos r) + (shift : ℝ) := by
        unfold tauNext finNext; dsimp only [shift]; split_ifs with h
        · simp [Nat.mod_eq_of_lt h]
        · have hr : r.1 + 1 = 2 * γ.crossings.length := by omega
          simp [hr]
      -- Both `a_r + arcSteps r / m` and `a_n + shift` are grid points in `(τ_next - 1/m, τ_next]`, so they are EQUAL!
      have hgrid : ∃ k : ℤ, (a_r + (D.arcSteps r : ℝ) / (m : ℝ)) - (a_n + (shift : ℝ)) = (k : ℝ) / (m : ℝ) := by
        refine ⟨((D.crSeg r).1 : ℤ) + (D.arcSteps r : ℤ) - ((D.crSeg (finNext D.h2K_pos r)).1 : ℤ) +
          (D.startLift r - D.startLift (finNext D.h2K_pos r) - shift) * (m : ℤ), ?_⟩
        dsimp only [a_r, a_n]; push_cast; field_simp [hm_rpos.ne']; ring
      obtain ⟨k, hk⟩ := hgrid
      have hlt1 : |(k : ℝ) / (m : ℝ)| < 1 / (m : ℝ) := by
        rw [← hk, abs_lt]
        have h1 : ((D.arcSteps r : ℝ) + 1) / (m : ℝ) = (D.arcSteps r : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
        exact ⟨by linarith only [hsp.2.2.2.1, hnext.1, htn, h1], by linarith only [hsp.2.2.1, hnext.2, htn]⟩
      rw [abs_div, abs_of_pos hm_rpos] at hlt1
      have hk_abs : |(k : ℝ)| < 1 := (div_lt_div_iff_of_pos_right hm_rpos).mp hlt1
      have hk0 : k = 0 := abs_lt.mp (by exact_mod_cast hk_abs : |k| < 1) |> fun ⟨a, b⟩ => by omega
      rw [hk0, Int.cast_zero, zero_div] at hk
      have hsh : (shift : ℝ) = if r.1 + 1 < 2 * γ.crossings.length then 0 else 1 := by
        dsimp only [shift]; split_ifs <;> simp
      linarith only [hk, hsh]
    have hsum_r : (∑ r : Fin (2 * γ.crossings.length), (D.arcSteps r : ℝ)) / (m : ℝ) = 1 := by
      rw [Finset.sum_div]
      simp_rw [hstep_int, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      let g : Fin (2 * γ.crossings.length) → ℝ := fun r =>
        α + ((D.crSeg r).1 : ℝ) / (m : ℝ) + (D.startLift r : ℝ)
      have hbi : ∑ r : Fin (2 * γ.crossings.length), g (finNext D.h2K_pos r) =
          ∑ r : Fin (2 * γ.crossings.length), g r :=
        Fintype.sum_equiv ⟨finNext D.h2K_pos, finPrev D.h2K_pos, finPrev_finNext D.h2K_pos, finNext_finPrev D.h2K_pos⟩
          _ _ (fun _ => rfl)
      have htele : (∑ r : Fin (2 * γ.crossings.length), g (finNext D.h2K_pos r)) -
          (∑ r : Fin (2 * γ.crossings.length), g r) = 0 := sub_eq_zero.mpr hbi
      have hind : ∑ r : Fin (2 * γ.crossings.length), (if r.1 + 1 < 2 * γ.crossings.length then (0 : ℝ) else 1) = 1 := by
        set last : Fin (2 * γ.crossings.length) := ⟨2 * γ.crossings.length - 1, by have := D.h2K_pos; omega⟩
        rw [Finset.sum_eq_single last]
        · rw [if_neg (by dsimp only [last]; have := D.h2K_pos; omega)]
        · intro r _ hne_l
          rw [if_pos (by have := r.2; have : r.1 ≠ last.1 := fun h => hne_l (Fin.ext h); dsimp only [last] at this; omega)]
        · intro h; exact absurd (Finset.mem_univ last) h
      change (∑ r, g (finNext D.h2K_pos r)) - (∑ r, g r) + _ = 1
      rw [htele, zero_add, hind]
    have hmul : (∑ r : Fin (2 * γ.crossings.length), (D.arcSteps r : ℝ)) = (m : ℝ) := by
      have := (div_eq_one_iff_eq hm_rpos.ne').mp hsum_r; exact this
    exact_mod_cast hmul
  have hcard : Fintype.card (Σ r : Fin (2 * γ.crossings.length), Fin (D.arcSteps r)) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]; simp [hsum_eq]
  have himg : Finset.univ.image f = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard])
  have hu_mem : u ∈ Finset.univ.image f := himg ▸ Finset.mem_univ u
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hu_mem
  exact ⟨p, hp, fun q hq => hf_inj (hq.trans hp.symm)⟩

/-- Forward chain of polygonal darts (`all oriented true`) tracing the `r`-th curved arc
`[τ r, τ_next r]` from crossing vertex `crVert r` to `crVert (finNext r)`. -/
def fwdChain (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    List (P.Edge × Bool) :=
  let first : P.Edge × Bool := (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)
  let mids : List (P.Edge × Bool) :=
    (List.range (D.arcSteps r - 1)).map fun j =>
      (⟨⟨((D.crSeg r).1 + (j + 1)) % P.numVertices, Nat.mod_lt _ P.numVertices_pos⟩,
        ⟨0, Nat.succ_pos _⟩⟩, true)
  let last : P.Edge × Bool := (⟨D.crSeg (finNext D.h2K_pos r), ⟨0, Nat.succ_pos _⟩⟩, true)
  first :: mids ++ [last]

/-- Full dart subdivision map `dartChain : (Fin (2 K) × Bool) → List (P.Edge × Bool)`. -/
def dartChain (D : FineInscribedData γ hne n α P) (d : Fin (2 * γ.crossings.length) × Bool) :
    List (P.Edge × Bool) :=
  if d.2 then D.fwdChain d.1 else (D.fwdChain d.1).reverse.map P.toStraightLineGraph.α

lemma fwdChain_ne_nil (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    D.fwdChain r ≠ [] := by
  unfold fwdChain; simp

lemma dartChain_ne_nil (D : FineInscribedData γ hne n α P) (d : Fin (2 * γ.crossings.length) × Bool) :
    D.dartChain d ≠ [] := by
  rcases d with ⟨r, b⟩; cases b <;> simp [dartChain, D.fwdChain_ne_nil]

lemma fwdChain_length (D : FineInscribedData γ hne n α P) (r : Fin (2 * γ.crossings.length)) :
    (D.fwdChain r).length = D.arcSteps r + 1 := by
  unfold fwdChain; simp; have := (D.arcSteps_spec r).1; omega

/-- Helper: exact crossing-vertex rotation `P.toStraightLineGraph.σ` matching `γ.toPlaneGraph.σ`. -/
lemma crossing_σ_match (D : FineInscribedData γ hne n α P) (v : Fin γ.crossings.length) :
    let G := P.toStraightLineGraph
    let c := γ.crossings[v.1]'v.2
    let r₁ := γ.paramIdx ((γ.mem_crossingParams_iff c.1).mpr ⟨c, List.getElem_mem v.2, Or.inl rfl⟩)
    let r₂ := γ.paramIdx ((γ.mem_crossingParams_iff c.2).mpr ⟨c, List.getElem_mem v.2, Or.inr rfl⟩)
    let i₁ := D.crSeg r₁; let i₂ := D.crSeg r₂
    let p1p : P.Edge × Bool := (⟨i₁, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)
    let p1m : P.Edge × Bool := (⟨i₁, ⟨0, Nat.succ_pos _⟩⟩, false)
    let p2p : P.Edge × Bool := (⟨i₂, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)
    let p2m : P.Edge × Bool := (⟨i₂, ⟨0, Nat.succ_pos _⟩⟩, false)
    (0 < cross2 (γ.vel c.1) (γ.vel c.2) →
      G.σ p2p = p1p ∧ G.σ p1m = p2p ∧ G.σ p2m = p1m ∧ G.σ p1p = p2m) ∧
    (cross2 (γ.vel c.1) (γ.vel c.2) < 0 →
      G.σ p2m = p1p ∧ G.σ p1m = p2m ∧ G.σ p2p = p1m ∧ G.σ p1p = p2p) := by
  intro G c r₁ r₂ i₁ i₂ p1p p1m p2p p2m
  have hc : c ∈ γ.crossings := List.getElem_mem v.2
  have hr₁ : γ.tau r₁ = c.1 := γ.tau_paramIdx _
  have hr₂ : γ.tau r₂ = c.2 := γ.tau_paramIdx _
  have hi₁ : i₁ = segIdx α P.numVertices_pos c.1 := by dsimp only [i₁, crSeg]; rw [hr₁]
  have hi₂ : i₂ = segIdx α P.numVertices_pos c.2 := by dsimp only [i₂, crSeg]; rw [hr₂]
  have hcr : P.Crosses i₁ i₂ := (D.hcr_iff i₁ i₂).mpr ⟨c, hc, Or.inl ⟨hi₁, hi₂⟩⟩
  have hsp := P.crossing_spec hcr
  let vc : P.Vertex := ⟨P.crossingPoint i₁ i₂, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁,
      Finset.mem_image.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hcr⟩, rfl⟩⟩)⟩
  have hkl1 : P.knotList i₁ = [0, P.crossingParam i₁ i₂, 1] := by
    unfold GenericPolygonalLoop.knotList
    rw [P.crossingParamsList_eq_singleton i₁ i₂ hcr rfl (fun k hk => by
      have h' := (D.crosses_crSeg_iff r₁ k).mp hk
      rw [h']; dsimp only [partnerSeg]
      have hidx : γ.crossingIdx r₁ = v := γ.eq_crossingIdx_of_tau_eq (Or.inl hr₁)
      simp only [hidx]; rw [if_pos hr₁]; exact hi₂.symm)]
    rfl
  have hkl2 : P.knotList i₂ = [0, P.crossingParam i₂ i₁, 1] := by
    unfold GenericPolygonalLoop.knotList
    rw [P.crossingParamsList_eq_singleton i₂ i₁ (P.crosses_symm hcr) rfl (fun k hk => by
      have h' := (D.crosses_crSeg_iff r₂ k).mp hk
      rw [h']; dsimp only [partnerSeg]
      have hidx : γ.crossingIdx r₂ = v := γ.eq_crossingIdx_of_tau_eq (Or.inr hr₂)
      have hne12 : γ.tau r₂ ≠ c.1 := by rw [hr₂]; exact (γ.crossings_spec c hc).2.1.ne'
      simp only [hidx]; rw [if_neg hne12]; exact hi₁.symm)]
    rfl
  have hsub1 : P.numSub i₁ = 2 := D.numSub_crSeg r₁
  have hsub2 : P.numSub i₂ = 2 := D.numSub_crSeg r₂
  have hmem : ∀ d : P.Edge × Bool, G.dartVertex d = vc ↔ d = p1p ∨ d = p2p ∨ d = p1m ∨ d = p2m := by
    intro ⟨⟨e_seg, k⟩, b⟩
    have hdeg := (P.degree_crossing_vertex hcr).2 (⟨e_seg, k⟩, b)
    constructor
    · intro hdv
      rcases (hdeg hdv).1 with rfl | rfl
      · have hk2 : k.1 < 2 := hsub1 ▸ k.2
        have hp_eq : (G.dartVertex (⟨i₁, k⟩, b)).1 = P.crossingPoint i₁ i₂ := congrArg Subtype.val hdv
        cases b
        · have hk0 : k.1 = 0 := by
            by_contra hk1; have : k.1 = 1 := by omega
            have h1 : (P.knotList i₁)[k.1 + 1]'(by rw [P.knotList_length]; omega) = 1 := by simp [hkl1, this]
            change segPos _ _ ((P.knotList i₁)[k.1 + 1]'_) = segPos _ _ (P.crossingParam i₁ i₂) at hp_eq
            rw [h1] at hp_eq; linarith only [P.segPos_inj_on_seg i₁ hp_eq, hsp.2.1]
          right; right; left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk0))) rfl
        · have hk1 : k.1 = 1 := by
            by_contra hk0; have : k.1 = 0 := by omega
            have h0 : (P.knotList i₁)[k.1]'(by rw [P.knotList_length]; omega) = 0 := by simp [hkl1, this]
            change segPos _ _ ((P.knotList i₁)[k.1]'_) = segPos _ _ (P.crossingParam i₁ i₂) at hp_eq
            rw [h0] at hp_eq; linarith only [P.segPos_inj_on_seg i₁ hp_eq, hsp.1]
          left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk1))) rfl
      · have hk2 : k.1 < 2 := hsub2 ▸ k.2
        have hsp2 := P.crossing_spec (P.crosses_symm hcr)
        have hp_eq : (G.dartVertex (⟨i₂, k⟩, b)).1 = P.crossingPoint i₂ i₁ :=
          (congrArg Subtype.val hdv).trans hsp.2.2.1
        cases b
        · have hk0 : k.1 = 0 := by
            by_contra hk1; have : k.1 = 1 := by omega
            have h1 : (P.knotList i₂)[k.1 + 1]'(by rw [P.knotList_length]; omega) = 1 := by simp [hkl2, this]
            change segPos _ _ ((P.knotList i₂)[k.1 + 1]'_) = segPos _ _ (P.crossingParam i₂ i₁) at hp_eq
            rw [h1] at hp_eq; linarith only [P.segPos_inj_on_seg i₂ hp_eq, hsp2.2.1]
          right; right; right; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk0))) rfl
        · have hk1 : k.1 = 1 := by
            by_contra hk0; have : k.1 = 0 := by omega
            have h0 : (P.knotList i₂)[k.1]'(by rw [P.knotList_length]; omega) = 0 := by simp [hkl2, this]
            change segPos _ _ ((P.knotList i₂)[k.1]'_) = segPos _ _ (P.crossingParam i₂ i₁) at hp_eq
            rw [h0] at hp_eq; linarith only [P.segPos_inj_on_seg i₂ hp_eq, hsp2.1]
          right; left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk1))) rfl
    · rintro (h | h | h | h) <;> rw [h] <;> apply Subtype.ext
      · dsimp only [p1p, vc]; change segPos _ _ ((P.knotList i₁)[1]'_) = _; simp [hkl1, GenericPolygonalLoop.crossingPoint]
      · dsimp only [p2p, vc]; change segPos _ _ ((P.knotList i₂)[1]'_) = _; simp [hkl2]; exact hsp.2.2.1.symm
      · dsimp only [p1m, vc]; change segPos _ _ ((P.knotList i₁)[1]'_) = _; simp [hkl1, GenericPolygonalLoop.crossingPoint]
      · dsimp only [p2m, vc]; change segPos _ _ ((P.knotList i₂)[1]'_) = _; simp [hkl2]; exact hsp.2.2.1.symm
  set w₁ := sub2 (P.vertex (P.nextIdx i₁)) (P.vertex i₁)
  set w₂ := sub2 (P.vertex (P.nextIdx i₂)) (P.vertex i₂)
  have hsp2 := P.crossing_spec (P.crosses_symm hcr)
  have hv1p : ∃ s > 0, G.dartVel p1p = smul2 s w₁ := ⟨1 - P.crossingParam i₁ i₂, sub_pos.mpr hsp.2.1, by
    change sub2 (segPos _ _ ((P.knotList i₁)[2]'_)) (segPos _ _ ((P.knotList i₁)[1]'_)) = _
    simp only [hkl1, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₁, sub2, smul2, segPos]; ring)⟩
  have hv1m : ∃ s > 0, G.dartVel p1m = smul2 s (-w₁.1, -w₁.2) := ⟨P.crossingParam i₁ i₂, hsp.1, by
    change sub2 (segPos _ _ ((P.knotList i₁)[0]'_)) (segPos _ _ ((P.knotList i₁)[1]'_)) = _
    simp only [hkl1, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₁, sub2, smul2, segPos]; ring)⟩
  have hv2p : ∃ s > 0, G.dartVel p2p = smul2 s w₂ := ⟨1 - P.crossingParam i₂ i₁, sub_pos.mpr hsp2.2.1, by
    change sub2 (segPos _ _ ((P.knotList i₂)[2]'_)) (segPos _ _ ((P.knotList i₂)[1]'_)) = _
    simp only [hkl2, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₂, sub2, smul2, segPos]; ring)⟩
  have hv2m : ∃ s > 0, G.dartVel p2m = smul2 s (-w₂.1, -w₂.2) := ⟨P.crossingParam i₂ i₁, hsp2.1, by
    change sub2 (segPos _ _ ((P.knotList i₂)[0]'_)) (segPos _ _ ((P.knotList i₂)[1]'_)) = _
    simp only [hkl2, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₂, sub2, smul2, segPos]; ring)⟩
  have hsg := D.hsign c hc
  rw [← hi₁, ← hi₂] at hsg
  constructor
  · intro hpos
    have hw_pos : 0 < cross2 w₁ w₂ := pos_of_mul_pos_right hsg hpos.le
    exact G.σ_of_four_cross_pos hw_pos hmem hv1p hv2p hv1m hv2m
  · intro hneg
    have hw_neg : cross2 w₁ w₂ < 0 := neg_of_mul_pos_right hsg hneg.le
    have hw_pos' : 0 < cross2 w₁ (-w₂.1, -w₂.2) := by
      have : cross2 w₁ (-w₂.1, -w₂.2) = -cross2 w₁ w₂ := by unfold cross2; ring
      linarith only [this, hw_neg]
    have hmem' : ∀ d, G.dartVertex d = vc ↔ d = p1p ∨ d = p2m ∨ d = p1m ∨ d = p2p := fun d => by rw [hmem]; tauto
    exact G.σ_of_four_cross_pos hw_pos' hmem' hv1p hv2m hv1m (by simpa only [neg_neg] using hv2p)

end FineInscribedData

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
