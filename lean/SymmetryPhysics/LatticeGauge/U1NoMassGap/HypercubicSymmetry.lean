/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.InfiniteVolumeFieldCorr

/-!
# Exact `S₄` Hypercubic Axis-Permutation Invariance (`∀ β > 0`)

Proves that the infinite-volume free-BC 4D compact `U(1)` Villain Wilson-loop expectation
`u1BulkWilson β` and the field-strength two-point function `u1BulkFieldCorr β` are invariant under
EVERY coordinate permutation `σ : Equiv.Perm (Fin 4)` (in particular exchanging Euclidean time and
space):

1. `u1BulkWilson_permuteAxes`: `u1BulkWilson β (permuteCurrent σ J) = u1BulkWilson β J`.
2. `u1BulkFieldCorr_permuteAxes_sameDir`:
   `u1BulkFieldCorr β (permutePlaqZ4 σ (d, x)) (permutePlaqZ4 σ (d, y)) = u1BulkFieldCorr β (d, x) (d, y)`.
3. `u1BulkFieldCorr_diag_eq`: all single-plaquette diagonal variances `u1BulkFieldCorr β p p`
   are equal across all sites and all six plaquette orientations.
-/

open scoped Real BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

section HypercubicSymmetry

/-- Canonical plaquette direction pairs on `ℤ⁴`. -/
def dirPair01 : DirPair4 := ⟨(0, 1), by decide⟩
def dirPair02 : DirPair4 := ⟨(0, 2), by decide⟩
def dirPair03 : DirPair4 := ⟨(0, 3), by decide⟩
def dirPair12 : DirPair4 := ⟨(1, 2), by decide⟩
def dirPair13 : DirPair4 := ⟨(1, 3), by decide⟩
def dirPair23 : DirPair4 := ⟨(2, 3), by decide⟩

/-- Axis permutation `σ : Equiv.Perm (Fin 4)` acting on `ℤ⁴` sites via `(σ · v)_ρ = v_{σ⁻¹ ρ}`. -/
def permuteSiteZ4 (σ : Equiv.Perm (Fin 4)) (v : SiteZ4) : SiteZ4 := fun ρ => v (σ.symm ρ)

lemma permuteSiteZ4_stepZ4 (σ : Equiv.Perm (Fin 4)) (v : SiteZ4) (μ : Fin 4) :
    permuteSiteZ4 σ (stepZ4 v μ) = stepZ4 (permuteSiteZ4 σ v) (σ μ) := by
  funext ρ; by_cases hρ : ρ = σ μ
  · subst hρ; simp [permuteSiteZ4, stepZ4]
  · have hne : σ.symm ρ ≠ μ := fun h => hρ (by rw [← h, σ.apply_symm_apply])
    simp [permuteSiteZ4, stepZ4, hρ, hne]

lemma permuteSiteZ4_unstepZ4 (σ : Equiv.Perm (Fin 4)) (v : SiteZ4) (μ : Fin 4) :
    permuteSiteZ4 σ (unstepZ4 v μ) = unstepZ4 (permuteSiteZ4 σ v) (σ μ) := by
  funext ρ; by_cases hρ : ρ = σ μ
  · subst hρ; simp [permuteSiteZ4, unstepZ4]
  · have hne : σ.symm ρ ≠ μ := fun h => hρ (by rw [← h, σ.apply_symm_apply])
    simp [permuteSiteZ4, unstepZ4, hρ, hne]

/-- Axis permutation bijection on `LinkZ4`. -/
def permuteLinkZ4Equiv (σ : Equiv.Perm (Fin 4)) : LinkZ4 ≃ LinkZ4 where
  toFun e := (σ e.1, permuteSiteZ4 σ e.2)
  invFun e := (σ.symm e.1, permuteSiteZ4 σ.symm e.2)
  left_inv e := Prod.ext (σ.symm_apply_apply e.1) (funext fun ρ => by simp [permuteSiteZ4])
  right_inv e := Prod.ext (σ.apply_symm_apply e.1) (funext fun ρ => by simp [permuteSiteZ4])

/-- Axis permutation action on closed integer 1-currents `ClosedCurrentZ4`. -/
def permuteCurrent (σ : Equiv.Perm (Fin 4)) : ClosedCurrentZ4 →+ ClosedCurrentZ4 where
  toFun J := ⟨Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1, fun v => by
    unfold divCurrentZ4
    rw [← Equiv.sum_comp σ]
    have hEq : (∑ μ : Fin 4, (Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1 (σ μ, unstepZ4 v (σ μ)) -
        Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1 (σ μ, v))) =
        divCurrentZ4 J.1 (permuteSiteZ4 σ.symm v) := by
      unfold divCurrentZ4
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h1 : (permuteLinkZ4Equiv σ).symm (σ μ, unstepZ4 v (σ μ)) =
          (μ, unstepZ4 (permuteSiteZ4 σ.symm v) μ) := by
        refine Prod.ext (σ.symm_apply_apply μ) ?_
        have h := permuteSiteZ4_unstepZ4 σ.symm v (σ μ)
        simpa [permuteLinkZ4Equiv] using h
      have h2 : (permuteLinkZ4Equiv σ).symm (σ μ, v) = (μ, permuteSiteZ4 σ.symm v) :=
        Prod.ext (σ.symm_apply_apply μ) rfl
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, h1, h2]
    rw [hEq, J.2]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' J₁ J₂ := Subtype.ext (Finsupp.mapDomain_add)

/-- Axis permutation on ordered plaquette directions `DirPair4`. -/
def permuteDirPair4 (σ : Equiv.Perm (Fin 4)) (d : DirPair4) : DirPair4 :=
  if h : σ d.1.1 < σ d.1.2 then ⟨(σ d.1.1, σ d.1.2), h⟩
  else ⟨(σ d.1.2, σ d.1.1), lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne d.2.ne).symm⟩

/-- Axis permutation on `PlaqZ4`. -/
def permutePlaqZ4 (σ : Equiv.Perm (Fin 4)) (p : PlaqZ4) : PlaqZ4 :=
  (permuteDirPair4 σ p.1, permuteSiteZ4 σ p.2)

lemma permuteCurrent_plaqCurrentZ4 (σ : Equiv.Perm (Fin 4)) (p : PlaqZ4) :
    permuteCurrent σ (plaqCurrentZ4 p) =
      if σ p.1.1.1 < σ p.1.1.2 then plaqCurrentZ4 (permutePlaqZ4 σ p)
      else -plaqCurrentZ4 (permutePlaqZ4 σ p) := by
  have hMap : Finsupp.mapDomain (permuteLinkZ4Equiv σ) (plaqCurrentRaw p) =
      Finsupp.single (σ p.1.1.1, permuteSiteZ4 σ p.2) 1 +
      Finsupp.single (σ p.1.1.2, stepZ4 (permuteSiteZ4 σ p.2) (σ p.1.1.1)) 1 -
      Finsupp.single (σ p.1.1.1, stepZ4 (permuteSiteZ4 σ p.2) (σ p.1.1.2)) 1 -
      Finsupp.single (σ p.1.1.2, permuteSiteZ4 σ p.2) 1 := by
    let φ : CurrentZ4 →+ CurrentZ4 := Finsupp.mapDomain.addMonoidHom (permuteLinkZ4Equiv σ)
    change φ (plaqCurrentRaw p) = _
    unfold plaqCurrentRaw
    simp only [map_sub, map_add, φ, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      permuteLinkZ4Equiv, Equiv.coe_fn_mk, permuteSiteZ4_stepZ4]
  split_ifs with h
  · apply Subtype.ext; change Finsupp.mapDomain (permuteLinkZ4Equiv σ) (plaqCurrentRaw p) = _
    rw [hMap]; unfold plaqCurrentZ4 plaqCurrentRaw permutePlaqZ4 permuteDirPair4
    simp only [dif_pos h]
  · apply Subtype.ext; change Finsupp.mapDomain (permuteLinkZ4Equiv σ) (plaqCurrentRaw p) = -plaqCurrentRaw _
    rw [hMap]; unfold plaqCurrentRaw permutePlaqZ4 permuteDirPair4
    simp only [dif_neg h]; abel

/-- Axis permutation bijection on isotropic box `k`-cells `BoxCell (isoL N) k`. -/
def permBoxCell (σ : Equiv.Perm (Fin 4)) (N k : ℕ) :
    BoxCell (isoL N) k ≃ BoxCell (isoL N) k where
  toFun c := ⟨(⟨c.1.1.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, c.1.1.2]⟩,
      fun ρ => c.1.2 (σ.symm ρ)),
    fun μ hμ => by
      rcases Finset.mem_image.mp hμ with ⟨ν, hν, rfl⟩
      dsimp only; rw [σ.symm_apply_apply]; exact c.2 ν hν⟩
  invFun c := ⟨(⟨c.1.1.1.image σ.symm, by rw [Finset.card_image_of_injective _ σ.symm.injective, c.1.1.2]⟩,
      fun ρ => c.1.2 (σ ρ)),
    fun μ hμ => by
      rcases Finset.mem_image.mp hμ with ⟨ν, hν, rfl⟩
      dsimp only; rw [σ.apply_symm_apply]; exact c.2 ν hν⟩
  left_inv c := by
    refine boxCell_ext (by ext x; simp) fun ρ => ?_
    dsimp only; rw [σ.symm_apply_apply]
  right_inv c := by
    refine boxCell_ext (by ext x; simp) fun ρ => ?_
    dsimp only; rw [σ.apply_symm_apply]

/-- **Exact `S₄` Hypercubic Axis-Permutation Invariance of `u1BulkWilson β` (`∀ β > 0`):**
For every coordinate permutation `σ : Equiv.Perm (Fin 4)` and every closed current `J`,
`u1BulkWilson β (permuteCurrent σ J) = u1BulkWilson β J`. -/
theorem u1BulkWilson_permuteAxes {β : ℝ} (hβ : 0 < β) (σ : Equiv.Perm (Fin 4))
    (J : ClosedCurrentZ4) :
    u1BulkWilson β (permuteCurrent σ J) = u1BulkWilson β J := by
  have hEachN : ∀ n : ℕ,
      u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (permuteCurrent σ J).1 β =
        u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β := fun n => by
    set N := 2 * n + 1
    let e1 := permBoxCell σ N 1
    let e2 := permBoxCell σ N 2
    have hInIff : CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) (permuteCurrent σ J).1 ↔
        CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) J.1 := by
      have hLink : ∀ e : LinkZ4,
          LinkInBoxU1 (centeredBoxLo n) (centeredBoxL n) (permuteLinkZ4Equiv σ e) ↔
            LinkInBoxU1 (centeredBoxLo n) (centeredBoxL n) e := fun e => by
        constructor
        · intro h ρ
          have h' := h (σ ρ)
          simp only [permuteLinkZ4Equiv, Equiv.coe_fn_mk, permuteSiteZ4, centeredBoxLo, centeredBoxL,
            isoL, σ.symm_apply_apply] at h' ⊢
          have hEq : (σ ρ = σ e.1) ↔ (ρ = e.1) := σ.injective.eq_iff
          simpa only [hEq] using h'
        · intro h ρ
          have h' := h (σ.symm ρ)
          simp only [permuteLinkZ4Equiv, Equiv.coe_fn_mk, permuteSiteZ4, centeredBoxLo, centeredBoxL,
            isoL] at h' ⊢
          have hEq : (ρ = σ e.1) ↔ (σ.symm ρ = e.1) := by
            rw [eq_comm, ← σ.eq_symm_apply, eq_comm]
          simpa only [hEq] using h'
      constructor
      · intro h e he
        have hMem : permuteLinkZ4Equiv σ e ∈ (permuteCurrent σ J).1.support := by
          rw [Finsupp.mem_support_iff]; change Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1 _ ≠ 0
          rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]; exact Finsupp.mem_support_iff.mp he
        exact (hLink e).mp (h _ hMem)
      · intro h e he
        have hMem : (permuteLinkZ4Equiv σ).symm e ∈ J.1.support := by
          rw [Finsupp.mem_support_iff] at he ⊢; change Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1 e ≠ 0 at he
          rwa [Finsupp.mapDomain_equiv_apply] at he
        have hB := (hLink ((permuteLinkZ4Equiv σ).symm e)).mpr (h _ hMem)
        rwa [Equiv.apply_symm_apply] at hB
    have hEmb1 : ∀ c : BoxCell (isoL N) 1,
        embedBoxCell1 (centeredBoxLo n) (e1 c) = permuteLinkZ4Equiv σ (embedBoxCell1 (centeredBoxLo n) c) := fun c => by
      refine Prod.ext ?_ (funext fun ρ => rfl)
      apply dir1Equiv.injective; dsimp only [embedBoxCell1]; rw [dir1Equiv.apply_symm_apply]; apply Subtype.ext
      have hC : c.1.1.1 = {dir1Equiv.symm c.1.1} := (congrArg Subtype.val (dir1Equiv.apply_symm_apply c.1.1)).symm
      change c.1.1.1.image σ = {σ (dir1Equiv.symm c.1.1)}
      rw [hC, Finset.image_singleton]
    have hPlaq : ∀ (A : BoxConfig4D (isoL N)) (p : BoxCell (isoL N) 2),
        boxPlaqAngle (isoL N) (A ∘ e1) p = boxPlaqAngle (isoL N) A (e2 p) ∨
        boxPlaqAngle (isoL N) (A ∘ e1) p = -boxPlaqAngle (isoL N) A (e2 p) := fun A p => by
      let μ := (dir2EquivDirPair4 p.1.1).1.1
      let ν := (dir2EquivDirPair4 p.1.1).1.2
      have hDirP : p.1.1.1 = {μ, ν} := by
        ext x; exact (dir2EquivDirPair4_mem_iff p.1.1 x).trans (by simp [μ, ν])
      have hEmb2 : embedBoxCell2 (centeredBoxLo n) (e2 p) = permutePlaqZ4 σ (embedBoxCell2 (centeredBoxLo n) p) := by
        refine Prod.ext ?_ (funext fun ρ => rfl)
        apply dir2EquivDirPair4.symm.injective
        dsimp only [embedBoxCell2]
        rw [Equiv.symm_apply_apply]; apply Subtype.ext
        change p.1.1.1.image σ = (dir2EquivDirPair4.symm (permuteDirPair4 σ (dir2EquivDirPair4 p.1.1))).1
        rw [hDirP, Finset.image_insert, Finset.image_singleton]
        unfold permuteDirPair4 dir2EquivDirPair4; dsimp only [μ, ν]
        split_ifs <;> [rfl; exact Finset.pair_comm _ _]
      rw [boxPlaqAngle_eq_plaqCurrent_sum (centeredBoxLo n) p (A ∘ e1),
        boxPlaqAngle_eq_plaqCurrent_sum (centeredBoxLo n) (e2 p) A, hEmb2]
      have hReindex : (∑ e : BoxCell (isoL N) 1,
          restrictCurrentToBox (centeredBoxLo n) (isoL N) (plaqCurrentZ4 (embedBoxCell2 (centeredBoxLo n) p)).1 e • A (e1 e)) =
          ∑ e : BoxCell (isoL N) 1,
            restrictCurrentToBox (centeredBoxLo n) (isoL N) (permuteCurrent σ (plaqCurrentZ4 (embedBoxCell2 (centeredBoxLo n) p))).1 e • A e := by
        conv_rhs => rw [← Equiv.sum_comp e1]
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1; unfold restrictCurrentToBox
        change (plaqCurrentZ4 _).1 (embedBoxCell1 _ e) =
          Finsupp.mapDomain (permuteLinkZ4Equiv σ) (plaqCurrentZ4 _).1 (embedBoxCell1 _ (e1 e))
        rw [hEmb1 e, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
      change (∑ e : BoxCell (isoL N) 1, _ • A (e1 e)) = _ ∨ (∑ e : BoxCell (isoL N) 1, _ • A (e1 e)) = _
      rw [hReindex, permuteCurrent_plaqCurrentZ4 σ (embedBoxCell2 (centeredBoxLo n) p)]
      split_ifs
      · exact Or.inl rfl
      · right; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by simp [restrictCurrentToBox]
    have hWt : ∀ A : BoxConfig4D (isoL N), boxVillainWeight (isoL N) β (A ∘ e1) = boxVillainWeight (isoL N) β A := fun A => by
      unfold boxVillainWeight
      conv_rhs => rw [← Equiv.prod_comp e2]
      refine Finset.prod_congr rfl fun p _ => ?_
      rcases hPlaq A p with h | h
      · rw [h]
      · rw [h, villainWeightU1_neg]
    have hLoop : ∀ A : BoxConfig4D (isoL N),
        boxWilsonLoop (isoL N) 1 (restrictCurrentToBox (centeredBoxLo n) (isoL N) (permuteCurrent σ J).1) A =
          boxWilsonLoop (isoL N) 1 (restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1) (A ∘ e1) := fun A => by
      unfold boxWilsonLoop
      rw [← Equiv.prod_comp e1]
      refine Finset.prod_congr rfl fun c _ => ?_
      congr 1; congr 1
      unfold restrictCurrentToBox
      change Finsupp.mapDomain (permuteLinkZ4Equiv σ) J.1 (embedBoxCell1 (centeredBoxLo n) (e1 c)) =
        J.1 (embedBoxCell1 (centeredBoxLo n) c)
      rw [hEmb1 c, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
    have hMP : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => U1) e1.symm)
        (μBox4D (isoL N)) (μBox4D (isoL N)) :=
      measurePreserving_piCongrLeft (fun _ : BoxCell (isoL N) 1 => u1HaarMeasure) e1.symm
    have hCoe : ∀ A : BoxConfig4D (isoL N),
        (MeasurableEquiv.piCongrLeft (fun _ => U1) e1.symm) A = A ∘ e1 := fun A => by
      funext c; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hExpEq : boxVillainWilsonExpect (isoL N) β 1 (restrictCurrentToBox (centeredBoxLo n) (isoL N) (permuteCurrent σ J).1) =
        boxVillainWilsonExpect (isoL N) β 1 (restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1) := by
      unfold boxVillainWilsonExpect; congr 1
      have h1 := hMP.integral_comp' (g := fun B : BoxConfig4D (isoL N) =>
        boxWilsonLoop (isoL N) 1 (restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1) B *
          (boxVillainWeight (isoL N) β B : ℂ))
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      dsimp only; rw [hCoe A, hLoop A, hWt A]
    unfold u1CurrentBoxExpect
    by_cases hIn : CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) J.1
    · rw [if_pos (hInIff.mpr hIn), if_pos hIn]
      exact congrArg Complex.re hExpEq
    · rw [if_neg (mt hInIff.mp hIn), if_neg hIn]
  have h1 := tendsto_u1CurrentBoxExpect_centeredBox (permuteCurrent σ J) hβ
  have h2 := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  simp_rw [hEachN] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Exact `S₄` Hypercubic Invariance of `u1BulkFieldCorr β` on Same-Direction Plaquette Pairs (`∀ β > 0`):**
For every coordinate permutation `σ : Equiv.Perm (Fin 4)`, every plaquette orientation `d : DirPair4`,
and all sites `x, y ∈ ℤ⁴`, `G_β(σ·(d, x), σ·(d, y)) = G_β((d, x), (d, y))`. -/
theorem u1BulkFieldCorr_permuteAxes_sameDir {β : ℝ} (hβ : 0 < β) (σ : Equiv.Perm (Fin 4))
    (d : DirPair4) (x y : SiteZ4) :
    u1BulkFieldCorr β (permutePlaqZ4 σ (d, x)) (permutePlaqZ4 σ (d, y)) =
      u1BulkFieldCorr β (d, x) (d, y) := by
  unfold u1BulkFieldCorr
  refine congrArg Complex.re ?_
  refine tsum_congr fun mn => ?_
  have hW : u1BulkWilson β (mn.1 • plaqCurrentZ4 (permutePlaqZ4 σ (d, x)) +
        mn.2 • plaqCurrentZ4 (permutePlaqZ4 σ (d, y))) =
      u1BulkWilson β (mn.1 • plaqCurrentZ4 (d, x) + mn.2 • plaqCurrentZ4 (d, y)) := by
    rw [← u1BulkWilson_permuteAxes hβ σ (mn.1 • plaqCurrentZ4 (d, x) + mn.2 • plaqCurrentZ4 (d, y)),
      map_add, map_zsmul, map_zsmul, permuteCurrent_plaqCurrentZ4 σ (d, x),
      permuteCurrent_plaqCurrentZ4 σ (d, y)]
    by_cases h : σ d.1.1 < σ d.1.2
    · simp only [if_pos h]
    · simp only [if_neg h, smul_neg, ← neg_add, u1BulkWilson_neg _ hβ]
  rw [hW]

/-- All single-plaquette diagonal variances `u1BulkFieldCorr β p p` are equal (`∀ β > 0`). -/
theorem u1BulkFieldCorr_diag_eq {β : ℝ} (hβ : 0 < β) (p q : PlaqZ4) :
    u1BulkFieldCorr β p p = u1BulkFieldCorr β q q := by
  have hTrans : ∀ r : PlaqZ4, u1BulkFieldCorr β r r = u1BulkFieldCorr β (r.1, 0) (r.1, 0) := fun r => by
    have h := u1BulkFieldCorr_translate hβ (-r.2) r r
    have h0 : transSiteZ4 (-r.2) r.2 = 0 := funext fun ρ => by simp [transSiteZ4]
    rw [h0] at h; exact h.symm
  rw [hTrans p, hTrans q]
  have hPerm : ∀ d : DirPair4, ∃ σ : Equiv.Perm (Fin 4), permuteDirPair4 σ dirPair01 = d := fun d => by
    rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact ⟨1, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp⟩
    · exact ⟨Equiv.swap 1 2, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 1 3, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]⟩
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact ⟨Equiv.swap 0 2, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 3, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]⟩
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]⟩
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  have hEq01 : ∀ d : DirPair4, u1BulkFieldCorr β (d, 0) (d, 0) = u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) := fun d => by
    obtain ⟨σ, hσ⟩ := hPerm d
    have h := u1BulkFieldCorr_permuteAxes_sameDir hβ σ dirPair01 0 0
    have hP0 : permutePlaqZ4 σ (dirPair01, 0) = (d, 0) :=
      Prod.ext hσ (funext fun ρ => rfl)
    rwa [hP0] at h
  rw [hEq01 p.1, hEq01 q.1]

/-- Cauchy–Schwarz for the infinite-volume Villain field-strength two-point function (`∀ β > 0`). -/
theorem abs_u1BulkFieldCorr_le_sqrt_mul {β : ℝ} (hβ : 0 < β) (p q : PlaqZ4) :
    |u1BulkFieldCorr β p q| ≤ Real.sqrt (u1BulkFieldCorr β p p * u1BulkFieldCorr β q q) := by
  have hP0 : 0 ≤ u1BulkFieldCorr β p p := by
    have := u1BulkFieldQuad_nonneg hβ (Finsupp.single p 1)
    rwa [u1BulkFieldQuad_single, one_pow, one_mul] at this
  have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * u1BulkFieldCorr β p p + 2 * t * u1BulkFieldCorr β p q + u1BulkFieldCorr β q q := fun t => by
    have h := u1BulkFieldQuad_nonneg hβ (t • Finsupp.single p 1 + Finsupp.single q 1)
    rw [u1BulkFieldQuad_add hβ, u1BulkFieldQuad_smul, u1BulkFieldQuad_single, u1BulkFieldQuad_single] at h
    have hCross : ((t • Finsupp.single p (1 : ℝ)).sum fun r a => (Finsupp.single q (1 : ℝ)).sum fun s b =>
        a * b * u1BulkFieldCorr β r s) = t * u1BulkFieldCorr β p q := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; ring
    rw [hCross] at h; linarith
  have hDisc : (u1BulkFieldCorr β p q) ^ 2 ≤ u1BulkFieldCorr β p p * u1BulkFieldCorr β q q := by
    by_cases hp : u1BulkFieldCorr β p p = 0
    · by_contra hGt; push Not at hGt
      have hne : u1BulkFieldCorr β p q ≠ 0 := fun h0 => by rw [h0, hp] at hGt; norm_num at hGt
      have h1 := hQuad (-(u1BulkFieldCorr β q q + 1) / (2 * u1BulkFieldCorr β p q))
      rw [hp, mul_zero, zero_add] at h1
      have h2 : 2 * (-(u1BulkFieldCorr β q q + 1) / (2 * u1BulkFieldCorr β p q)) * u1BulkFieldCorr β p q =
          -(u1BulkFieldCorr β q q + 1) := by field_simp [hne]
      linarith
    · have hpPos : 0 < u1BulkFieldCorr β p p := lt_of_le_of_ne hP0 (Ne.symm hp)
      have h1 := hQuad (-u1BulkFieldCorr β p q / u1BulkFieldCorr β p p)
      have h2 : (-u1BulkFieldCorr β p q / u1BulkFieldCorr β p p) ^ 2 * u1BulkFieldCorr β p p +
          2 * (-u1BulkFieldCorr β p q / u1BulkFieldCorr β p p) * u1BulkFieldCorr β p q +
          u1BulkFieldCorr β q q =
          (u1BulkFieldCorr β p p * u1BulkFieldCorr β q q - (u1BulkFieldCorr β p q) ^ 2) / u1BulkFieldCorr β p p := by
        field_simp [hpPos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hDisc

/-- Triangle (Minkowski) inequality for `√(u1BulkFieldQuad β f)` (`∀ β > 0`). -/
theorem sqrt_u1BulkFieldQuad_add_le {β : ℝ} (hβ : 0 < β) (f g : PlaqZ4 →₀ ℝ) :
    Real.sqrt (u1BulkFieldQuad β (f + g)) ≤
      Real.sqrt (u1BulkFieldQuad β f) + Real.sqrt (u1BulkFieldQuad β g) := by
  let a := u1BulkFieldQuad β f
  let b := u1BulkFieldQuad β g
  let c := f.sum fun p x => g.sum fun q y => x * y * u1BulkFieldCorr β p q
  have ha0 : 0 ≤ a := u1BulkFieldQuad_nonneg hβ f
  have hb0 : 0 ≤ b := u1BulkFieldQuad_nonneg hβ g
  have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c + b := fun t => by
    have h := u1BulkFieldQuad_nonneg hβ (t • f + g)
    rw [u1BulkFieldQuad_add hβ, u1BulkFieldQuad_smul] at h
    have hCross : ((t • f).sum fun p x => g.sum fun q y => x * y * u1BulkFieldCorr β p q) = t * c := by
      dsimp only [c]
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => by simp)]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      unfold Finsupp.sum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hCross] at h; dsimp only [a, b]; linarith
  have hcLe : c ^ 2 ≤ a * b := by
    by_cases ha : a = 0
    · by_contra hGt; push Not at hGt
      have hne : c ≠ 0 := fun h0 => by rw [h0, ha] at hGt; norm_num at hGt
      have h1 := hQuad (-(b + 1) / (2 * c))
      rw [ha, mul_zero, zero_add] at h1
      have h2 : 2 * (-(b + 1) / (2 * c)) * c = -(b + 1) := by field_simp [hne]
      linarith
    · have haPos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have h1 := hQuad (-c / a)
      have h2 : (-c / a) ^ 2 * a + 2 * (-c / a) * c + b = (a * b - c ^ 2) / a := by
        field_simp [haPos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hcSqrt : c ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul ha0]
    exact (le_abs_self c).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcLe)
  have hSq : u1BulkFieldQuad β (f + g) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [u1BulkFieldQuad_add hβ]
    change a + b + 2 * c ≤ (Real.sqrt a + Real.sqrt b) ^ 2
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hSq⟩

end HypercubicSymmetry

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
