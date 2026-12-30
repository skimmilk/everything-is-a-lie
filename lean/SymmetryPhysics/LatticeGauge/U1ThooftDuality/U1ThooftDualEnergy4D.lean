/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftHodgeIdentity
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftSmallBetaPerimeter
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1BoxSpinWaveExactLimit

/-!
# Infinite-Volume 4D Dual Coulomb Energy & Centered-Box Convergence

Defines the global `ℤ⁴` exterior coboundary `coboundary2Z4 S`, its exact finite support
`coboundary2Z4Supp S` (exact dual-loop perimeter), and the infinite-volume 4D dual Coulomb energy
`dualCoulombEnergy4D S := surfaceNormSqZ4 S - coulombEnergy4D (boundaryClosedCurrent2Z4 S)` for
every finitely supported integer 2-current `S : Current2Z4`:

1. `boxLongProj_eq_spinWaveField2`: exact equality of the longitudinal Hodge projection
   `boxLongProj L f` and the spin-wave field `spinWaveField2 L f` on every finite box `Λ_L`.
2. `card_suppBd2_restrictSurface_eq`: whenever `[lo, lo + L)` contains `S` with 1-site margin,
   the finite-box coboundary support cardinality and `L²` norm match `coboundary2Z4Supp S` exactly.
3. `tendsto_boxDualCoulombEnergy_centeredBox`: exact centered-box convergence
   `boxDualCoulombEnergy (isoL (2n+1)) (restrictSurfaceToBox (centeredBoxLo n) (isoL (2n+1)) S) → dualCoulombEnergy4D S`.
4. `dualCoulombEnergy4D_pos_of_nonempty`: `0 < dualCoulombEnergy4D S` whenever `coboundary2Z4Supp S`
   is nonempty.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-- Oriented `PlaqZ4` determined by a 2-element direction set `I : Dir 2` and base site `v : SiteZ4`. -/
def dir2ToPlaqZ4 (I : Dir 2) (v : SiteZ4) : PlaqZ4 :=
  let hNe : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; omega)
  let a := I.1.min' hNe
  let b := I.1.max' hNe
  have hlt : a < b := by
    by_contra h; push Not at h
    have hab : a = b := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) h
    have hSub : I.1 ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (le_antisymm
      (hab ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx))
    have hCard := Finset.card_le_card hSub; rw [I.2, Finset.card_singleton] at hCard; omega
  (⟨(a, b), hlt⟩, v)

/-- Discrete exterior coboundary `(d₂ S)(I, v)` on `ℤ⁴` 3-cubes `Dir 3 × SiteZ4`. -/
def coboundary2Z4 (S : Current2Z4) (c : Dir 3 × SiteZ4) : ℤ :=
  ∑ μ : Fin 4, if hμ : μ ∈ c.1.1 then
    (orientSign μ c.1.1 : ℤ) *
      (S (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)) -
       S (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2))
  else 0

/-- All `ℤ⁴` 3-cubes containing a given plaquette `p : PlaqZ4` as a face (at most 4 cubes). -/
def plaqCofaceCubesZ4 (p : PlaqZ4) : Finset (Dir 3 × SiteZ4) :=
  let I : Finset (Fin 4) := {p.1.1.1, p.1.1.2}
  Finset.univ.biUnion fun μ : Fin 4 =>
    if hμ : μ ∉ I then
      {(⟨insert μ I, by rw [Finset.card_insert_of_notMem hμ, Finset.card_pair (ne_of_lt p.1.2)]⟩, p.2),
       (⟨insert μ I, by rw [Finset.card_insert_of_notMem hμ, Finset.card_pair (ne_of_lt p.1.2)]⟩,
        Function.update p.2 μ (p.2 μ - 1))}
    else ∅

/-- Exact finite support of the `ℤ⁴` dual-loop coboundary `d₂ S` (exact dual-loop perimeter). -/
def coboundary2Z4Supp (S : Current2Z4) : Finset (Dir 3 × SiteZ4) :=
  (S.support.biUnion plaqCofaceCubesZ4).filter fun c => coboundary2Z4 S c ≠ 0

lemma mem_coboundary2Z4Supp_iff (S : Current2Z4) (c : Dir 3 × SiteZ4) :
    c ∈ coboundary2Z4Supp S ↔ coboundary2Z4 S c ≠ 0 := by
  unfold coboundary2Z4Supp; rw [Finset.mem_filter]; refine ⟨fun h => h.2, fun hne => ⟨?_, hne⟩⟩
  unfold coboundary2Z4 at hne
  obtain ⟨μ, _, hμTerm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hμ : μ ∈ c.1.1 := by by_contra h; exact hμTerm (dif_neg h)
  rw [dif_pos hμ] at hμTerm
  have hDiffNe : S (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)) ≠ 0 ∨
      S (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2) ≠ 0 := by
    by_contra hBoth; push Not at hBoth; simp [hBoth.1, hBoth.2] at hμTerm
  have hDirEq : ∀ (v : SiteZ4),
      let p := dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ v
      ({p.1.1.1, p.1.1.2} : Finset (Fin 4)) = c.1.1.erase μ := fun v => by
    dsimp only [dir2ToPlaqZ4]
    have hNe : (c.1.1.erase μ).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem c.1.2 hμ]; omega)
    set a := (c.1.1.erase μ).min' hNe; set b := (c.1.1.erase μ).max' hNe
    have hSub : ({a, b} : Finset (Fin 4)) ⊆ c.1.1.erase μ := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact Finset.min'_mem _ hNe
      exact (Finset.mem_singleton.mp hx') ▸ Finset.max'_mem _ hNe
    have hlt : a < b := by
      by_contra h; push Not at h
      have hab : a = b := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) h
      have hSub' : c.1.1.erase μ ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (le_antisymm
        (hab ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx))
      have hCard := Finset.card_le_card hSub'; rw [card_erase_of_mem c.1.2 hμ, Finset.card_singleton] at hCard; omega
    exact Finset.eq_of_subset_of_card_le hSub (by rw [card_erase_of_mem c.1.2 hμ, Finset.card_pair (ne_of_lt hlt)])
  rcases hDiffNe with hP | hM
  · let p := dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)
    refine Finset.mem_biUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr hP, ?_⟩
    unfold plaqCofaceCubesZ4; refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, ?_⟩
    have hI : ({p.1.1.1, p.1.1.2} : Finset (Fin 4)) = c.1.1.erase μ := hDirEq (stepZ4 c.2 μ)
    have hμNot : μ ∉ ({p.1.1.1, p.1.1.2} : Finset (Fin 4)) := by rw [hI]; exact Finset.notMem_erase μ _
    rw [dif_pos hμNot]; refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
    refine Prod.ext (Subtype.ext (by
      change c.1.1 = insert μ {p.1.1.1, p.1.1.2}
      rw [hI, Finset.insert_erase hμ])) (funext fun ρ => ?_)
    by_cases hρ : ρ = μ
    · subst hρ; simp [p, dir2ToPlaqZ4, stepZ4]
    · simp [p, dir2ToPlaqZ4, stepZ4, hρ]
  · let p := dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2
    refine Finset.mem_biUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr hM, ?_⟩
    unfold plaqCofaceCubesZ4; refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, ?_⟩
    have hI : ({p.1.1.1, p.1.1.2} : Finset (Fin 4)) = c.1.1.erase μ := hDirEq c.2
    have hμNot : μ ∉ ({p.1.1.1, p.1.1.2} : Finset (Fin 4)) := by rw [hI]; exact Finset.notMem_erase μ _
    rw [dif_pos hμNot]; refine Finset.mem_insert.mpr (Or.inl ?_)
    exact Prod.ext (Subtype.ext (by change c.1.1 = insert μ {p.1.1.1, p.1.1.2}; rw [hI, Finset.insert_erase hμ])) rfl

/-- Squared `L²` norm `‖S‖₂² = ∑_{p ∈ supp(S)} S(p)²` of a `ℤ⁴` integer 2-current. -/
def surfaceNormSqZ4 (S : Current2Z4) : ℝ :=
  ∑ p ∈ S.support, (S p : ℝ) ^ 2

lemma surfaceNormSqZ4_nonneg (S : Current2Z4) : 0 ≤ surfaceNormSqZ4 S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Boundary closed 1-current `∂S : ClosedCurrentZ4` of a `ℤ⁴` integer 2-current `S`. -/
def boundaryClosedCurrent2Z4 (S : Current2Z4) : ClosedCurrentZ4 :=
  ⟨boundaryCurrent2Z4 S, divChainR_boundary2R ℤ S⟩

/-- Exact infinite-volume 4D dual Coulomb energy `E_dual(S) = ‖S‖₂² - E_Coul(∂S)`. -/
def dualCoulombEnergy4D (S : Current2Z4) : ℝ :=
  surfaceNormSqZ4 S - coulombEnergy4D (boundaryClosedCurrent2Z4 S)

/-- Box restriction of a `ℤ⁴` integer 2-current `S` to `[lo, lo + L)`. -/
def restrictSurfaceToBox (lo : SiteZ4) (L : Fin 4 → ℕ) (S : Current2Z4) : BCochain ℤ L 2 :=
  fun p => S (embedBoxCell2 lo p)

/-- Predicate that `S` lies strictly inside `[lo, lo + L)` with 1-site margin in every direction. -/
def SurfaceStrictInBox (lo : SiteZ4) (L : Fin 4 → ℕ) (S : Current2Z4) : Prop :=
  ∀ p ∈ S.support, ∀ σ : Fin 4, lo σ + 1 ≤ p.2 σ ∧ p.2 σ + 2 < lo σ + (L σ : ℤ)

lemma surfaceStrictInBox_eventually_centeredBox (S : Current2Z4) :
    ∀ᶠ n : ℕ in atTop, SurfaceStrictInBox (centeredBoxLo n) (isoL (2 * n + 1)) S := by
  let M : ℕ := S.support.sup fun p =>
    (Finset.univ : Finset (Fin 4)).sup fun σ => (|p.2 σ| + 3).toNat
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn p hp σ => ?_⟩
  have hle : (|p.2 σ| + 3).toNat ≤ n :=
    (Finset.le_sup (f := fun σ' => (|p.2 σ'| + 3).toNat) (Finset.mem_univ σ)).trans
      ((Finset.le_sup (f := fun p' => (Finset.univ : Finset (Fin 4)).sup fun σ' => (|p'.2 σ'| + 3).toNat) hp).trans hn)
  have hAbs : |p.2 σ| + 3 ≤ (n : ℤ) := by omega
  have h1 := abs_le.mp (show |p.2 σ| ≤ (n : ℤ) - 3 by omega)
  simp only [centeredBoxLo, isoL]; omega

lemma liftBox2_restrictSurface_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {S : Current2Z4}
    (hIn : SurfaceStrictInBox lo L S) :
    liftBox2ToCurrent2 lo (restrictSurfaceToBox lo L S) = S := by
  ext q
  unfold liftBox2ToCurrent2 restrictSurfaceToBox; rw [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ S.support
  · have hB := hIn q hq
    let I : Dir 2 := ⟨{q.1.1.1, q.1.1.2}, Finset.card_pair (ne_of_lt q.1.2)⟩
    let p : BoxCell L 2 := ⟨(I, fun σ => ⟨(q.2 σ - lo σ).toNat, by have := hB σ; omega⟩),
      fun σ _ => by dsimp only; have := hB σ; omega⟩
    have hEmb : embedBoxCell2 lo p = q := by
      refine Prod.ext ?_ (funext fun σ => by
        have := hB σ; change lo σ + ((q.2 σ - lo σ).toNat : ℤ) = q.2 σ; omega)
      have hSet : ({(embedBoxCell2 lo p).1.1.1, (embedBoxCell2 lo p).1.1.2} : Finset (Fin 4)) =
          {q.1.1.1, q.1.1.2} := embedBoxCell2_dir_eq lo p
      set a₁ := (embedBoxCell2 lo p).1.1.1; set b₁ := (embedBoxCell2 lo p).1.1.2
      have hlt₁ : a₁ < b₁ := (embedBoxCell2 lo p).1.2
      have hlt₂ : q.1.1.1 < q.1.1.2 := q.1.2
      have hA1 : a₁ = q.1.1.1 ∨ a₁ = q.1.1.2 := by
        have := (Finset.ext_iff.mp hSet a₁).mp (Finset.mem_insert_self _ _); simpa using this
      have hB1 : b₁ = q.1.1.1 ∨ b₁ = q.1.1.2 := by
        have := (Finset.ext_iff.mp hSet b₁).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); simpa using this
      have hA : a₁ = q.1.1.1 := by
        rcases hA1 with h | h
        · exact h
        · rcases hB1 with h' | h' <;> omega
      have hB' : b₁ = q.1.1.2 := by
        rcases hB1 with h | h
        · omega
        · exact h
      exact Subtype.ext (Prod.ext hA hB')
    rw [Finset.sum_eq_single p
        (fun p' _ hp' => Finsupp.single_eq_of_ne (fun h => hp' (embedBoxCell2_injective lo (hEmb.trans h).symm)))
        (fun h => absurd (Finset.mem_univ p) h),
      hEmb, Finsupp.single_eq_same]
  · have hS0 : S q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hS0]; refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hEq : embedBoxCell2 lo p = q
    · rw [hEq, hS0, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]
    · exact Finsupp.single_eq_of_ne (Ne.symm hEq)

lemma bDot_restrictSurface_eq_surfaceNormSqZ4 {lo : SiteZ4} {L : Fin 4 → ℕ} {S : Current2Z4}
    (hIn : SurfaceStrictInBox lo L S) :
    bDot ℝ (intToReal2 (restrictSurfaceToBox lo L S)) (intToReal2 (restrictSurfaceToBox lo L S)) =
      surfaceNormSqZ4 S := by
  have hLift := liftBox2_restrictSurface_eq hIn
  have hSub : S.support ⊆ Finset.univ.image (embedBoxCell2 lo (L := L)) := fun q hq => by
    have hne : liftBox2ToCurrent2 lo (restrictSurfaceToBox lo L S) q ≠ 0 := by rw [hLift]; exact Finsupp.mem_support_iff.mp hq
    unfold liftBox2ToCurrent2 at hne; rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.single_apply] at hp
    have heq : embedBoxCell2 lo p = q := by by_contra h; exact hp (if_neg h)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, heq⟩
  unfold surfaceNormSqZ4 bDot intToReal2 restrictSurfaceToBox
  rw [Finset.sum_subset hSub (fun q _ hq => by simp [Finsupp.notMem_support_iff.mp hq]),
    Finset.sum_image (fun _ _ _ _ h => embedBoxCell2_injective lo h)]
  exact Finset.sum_congr rfl fun p _ => (sq _).symm

lemma bdAdj1_restrictSurface_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {S : Current2Z4}
    (hIn : SurfaceStrictInBox lo L S) :
    bdAdj ℤ L 1 (restrictSurfaceToBox lo L S) = restrictCurrentToBox lo L (boundaryCurrent2Z4 S) := by
  ext c; rw [← boundaryCurrent2Z4_liftBox2_apply lo (restrictSurfaceToBox lo L S) c,
    liftBox2_restrictSurface_eq hIn]; rfl

lemma card_suppBd2_restrictSurface_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {S : Current2Z4}
    (hIn : SurfaceStrictInBox lo L S) :
    (suppBd2 L (intToReal2 (restrictSurfaceToBox lo L S))).card = (coboundary2Z4Supp S).card ∧
    bDot ℝ (bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)))
        (bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S))) =
      ∑ c ∈ coboundary2Z4Supp S, (coboundary2Z4 S c : ℝ) ^ 2 := by
  let emb3 (c : BoxCell L 3) : Dir 3 × SiteZ4 := (c.1.1, fun σ => lo σ + (c.1.2 σ).val)
  have hEmb3Inj : Function.Injective emb3 := fun c₁ c₂ h =>
    boxCell_ext (congrArg (fun x : Dir 3 × SiteZ4 => x.1.1) h) fun σ => by
      have hv := congrFun (congrArg Prod.snd h) σ; dsimp only [emb3] at hv; omega
  have hVal : ∀ c : BoxCell L 3,
      bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c = (coboundary2Z4 S (emb3 c) : ℝ) := fun c => by
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, coboundary2Z4, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ c.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]; push_cast
      have hP : embedBoxCell2 lo (boxFacePlus c μ hμ) =
          dir2ToPlaqZ4 ⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩ (stepZ4 (emb3 c).2 μ) :=
        Prod.ext rfl (funext fun σ => by
          by_cases hσ : σ = μ
          · subst hσ; simp [embedBoxCell2, boxFacePlus, boxStep, dir2ToPlaqZ4, stepZ4, emb3]; omega
          · simp [embedBoxCell2, boxFacePlus, boxStep, dir2ToPlaqZ4, stepZ4, emb3, hσ])
      have hM : embedBoxCell2 lo (boxFaceMinus c μ hμ) =
          dir2ToPlaqZ4 ⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩ (emb3 c).2 := rfl
      simp only [intToReal2, restrictSurfaceToBox, hP, hM]; ring
    · rw [dif_neg hμ, dif_neg hμ, Int.cast_zero]
  have hImg : (suppBd2 L (intToReal2 (restrictSurfaceToBox lo L S))).image emb3 = coboundary2Z4Supp S := by
    ext q; rw [Finset.mem_image, mem_coboundary2Z4Supp_iff]; constructor
    · rintro ⟨c, hc, rfl⟩
      have hne : bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c ≠ 0 := (Finset.mem_filter.mp hc).2
      rw [hVal c] at hne; exact_mod_cast hne
    · intro hne
      have hMem := (mem_coboundary2Z4Supp_iff S q).mpr hne
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hMem).1 with ⟨p, hpS, hqC⟩
      have hB := hIn p hpS
      have hqB : ∀ σ : Fin 4, lo σ ≤ q.2 σ ∧ q.2 σ + 1 < lo σ + (L σ : ℤ) := fun σ => by
        unfold plaqCofaceCubesZ4 at hqC; rcases Finset.mem_biUnion.mp hqC with ⟨μ, _, hμ⟩
        by_cases hNot : μ ∉ ({p.1.1.1, p.1.1.2} : Finset (Fin 4))
        · rw [dif_pos hNot, Finset.mem_insert, Finset.mem_singleton] at hμ
          have hσ := hB σ
          rcases hμ with hEq | hEq
          · rw [hEq]; dsimp only; omega
          · rw [hEq]; dsimp only
            by_cases hEq' : σ = μ
            · subst hEq'; simp; omega
            · simp [hEq']; omega
        · rw [dif_neg hNot] at hμ; exact absurd hμ (Finset.notMem_empty _)
      let c : BoxCell L 3 := ⟨(q.1, fun σ => ⟨(q.2 σ - lo σ).toNat, by have := hqB σ; omega⟩),
        fun σ _ => by dsimp only; have := hqB σ; omega⟩
      have hEq : emb3 c = q := Prod.ext rfl (funext fun σ => by
        have := hqB σ; change lo σ + ((q.2 σ - lo σ).toNat : ℤ) = q.2 σ; omega)
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
      rw [hVal c, hEq]; exact_mod_cast hne
  refine ⟨by rw [← hImg, Finset.card_image_of_injOn (fun _ _ _ _ h => hEmb3Inj h)], ?_⟩
  unfold bDot
  have hSubSupp : (∑ c : BoxCell L 3, bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c *
        bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c) =
      ∑ c ∈ suppBd2 L (intToReal2 (restrictSurfaceToBox lo L S)),
        bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c *
          bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
    have h0 : bd ℝ L 2 (intToReal2 (restrictSurfaceToBox lo L S)) c = 0 := by
      by_contra hne; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [h0]
  rw [hSubSupp, ← hImg, Finset.sum_image (fun _ _ _ _ h => hEmb3Inj h)]
  exact Finset.sum_congr rfl fun c _ => by rw [hVal c, sq]

/-- Exact equality of the longitudinal Hodge projection `boxLongProj L f` and the spin-wave
field `spinWaveField2 L f` on every finite box `Λ_L`. -/
theorem boxLongProj_eq_spinWaveField2 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (f : BCochain ℝ L 2) :
    boxLongProj L f = spinWaveField2 L f := by
  have hLongClosed : bd ℝ L 2 (boxLongProj L f) = 0 := by
    unfold boxLongProj; rw [map_sub, bd2_boxTransverseProj, sub_self]
  have hLongExact : ∃ A₁ : BCochain ℝ L 1, boxLongProj L f = bd ℝ L 1 A₁ :=
    ⟨poincareH ℝ L 1 (boxLongProj L f), (bd_poincareH_of_closed ℝ L hLongClosed).symm⟩
  obtain ⟨A₁, hA₁⟩ := hLongExact
  let rhs : Free1 L :=
    ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ L 1 f e), fun e he => by simp [he]⟩
  let A₂ : BCochain ℝ L 1 := (symmPosDefInv (freeOp1_isSymmetric L) (fun _ h => freeOp1_posDef L h) rhs).1.ofLp
  have hA₂ : spinWaveField2 L f = bd ℝ L 1 A₂ := rfl
  have hAdjLong : bdAdj ℝ L 1 (boxLongProj L f) = bdAdj ℝ L 1 f := by
    unfold boxLongProj boxTransverseProj
    have hAdj2 : bdAdj ℝ L 1 (bdAdj ℝ L 2 (op3Inv L (bd2ToW3 L f)).1.ofLp) = 0 := by
      ext e
      have h1 := bDot_bd_eq_bdAdj ℝ (Pi.single e (1 : ℝ)) (bdAdj ℝ L 2 (op3Inv L (bd2ToW3 L f)).1.ofLp)
      rw [← bDot_bd_eq_bdAdj, bd_comp_bd] at h1
      have h0 : bDot ℝ (0 : BCochain ℝ L 3) (op3Inv L (bd2ToW3 L f)).1.ofLp = 0 := by unfold bDot; simp
      rw [h0] at h1
      unfold bDot at h1; rw [Finset.sum_eq_single e (fun e' _ hne => by simp [Pi.single_eq_of_ne hne])
        (fun h => absurd (Finset.mem_univ e) h)] at h1
      simpa using h1.symm
    rw [map_sub, hAdj2, sub_zero]
  have hAdjSW : bdAdj ℝ L 1 (spinWaveField2 L f) = bdAdj ℝ L 1 f := bdAdj_spinWaveField2 L f
  have hDiffAdj : bdAdj ℝ L 1 (boxLongProj L f - spinWaveField2 L f) = 0 := by
    rw [map_sub, hAdjLong, hAdjSW, sub_self]
  have hDot0 : bDot ℝ (boxLongProj L f - spinWaveField2 L f) (boxLongProj L f - spinWaveField2 L f) = 0 := by
    have hDiffBd : boxLongProj L f - spinWaveField2 L f = bd ℝ L 1 (A₁ - A₂) := by
      rw [map_sub, hA₁, hA₂]
    calc bDot ℝ (boxLongProj L f - spinWaveField2 L f) (boxLongProj L f - spinWaveField2 L f)
        = bDot ℝ (bd ℝ L 1 (A₁ - A₂)) (boxLongProj L f - spinWaveField2 L f) := by rw [hDiffBd]
      _ = bDot ℝ (A₁ - A₂) (bdAdj ℝ L 1 (boxLongProj L f - spinWaveField2 L f)) := bDot_bd_eq_bdAdj ℝ _ _
      _ = 0 := by rw [hDiffAdj]; unfold bDot; simp
  ext p
  have hSq0 : (boxLongProj L f - spinWaveField2 L f) p * (boxLongProj L f - spinWaveField2 L f) p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg _).mp hDot0 p (Finset.mem_univ p)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hSq0)

/-- **Exact Centered-Box Infinite-Volume Dual Coulomb Energy Limit:**
For EVERY `S : Current2Z4`, `boxDualCoulombEnergy (isoL (2n+1)) (restrictSurfaceToBox ... S) → dualCoulombEnergy4D S`. -/
theorem tendsto_boxDualCoulombEnergy_centeredBox (S : Current2Z4) :
    Tendsto (fun n : ℕ =>
        boxDualCoulombEnergy (isoL (2 * n + 1)) (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S)))
      atTop (𝓝 (dualCoulombEnergy4D S)) := by
  have hLim : Tendsto (fun n : ℕ =>
      surfaceNormSqZ4 S - boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) (boundaryCurrent2Z4 S))
      atTop (𝓝 (dualCoulombEnergy4D S)) :=
    tendsto_const_nhds.sub (tendsto_boxSpinWaveEnergy_centeredBox (boundaryClosedCurrent2Z4 S))
  refine hLim.congr' ?_
  filter_upwards [surfaceStrictInBox_eventually_centeredBox S] with n hIn
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hAdd := boxDualCoulombEnergy_add_long (isoL (2 * n + 1))
    (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))
  have hNorm := bDot_restrictSurface_eq_surfaceNormSqZ4 hIn
  have hSW : boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) (boundaryCurrent2Z4 S) =
      bDot ℝ (spinWaveField2 (isoL (2 * n + 1)) (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S)))
        (spinWaveField2 (isoL (2 * n + 1)) (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S))) :=
    boxSpinWaveEnergy_eq_bDot_spinWaveField2 (centeredBoxLo n) (2 * n + 1)
      (boundaryCurrent2Z4 S) (bdAdj1_restrictSurface_eq hIn)
  rw [hNorm, boxLongProj_eq_spinWaveField2, ← hSW] at hAdd
  linarith

lemma dualCoulombEnergy4D_nonneg (S : Current2Z4) : 0 ≤ dualCoulombEnergy4D S :=
  ge_of_tendsto' (tendsto_boxDualCoulombEnergy_centeredBox S) fun _ => boxDualCoulombEnergy_nonneg _ _

lemma dualCoulombEnergy4D_le_normSq (S : Current2Z4) :
    dualCoulombEnergy4D S ≤ surfaceNormSqZ4 S := by
  unfold dualCoulombEnergy4D; linarith [coulombEnergy4D_nonneg (boundaryClosedCurrent2Z4 S)]

lemma dualCoulombEnergy4D_ge_inv24_coboundary (S : Current2Z4) :
    (1 / 24 : ℝ) * (∑ c ∈ coboundary2Z4Supp S, (coboundary2Z4 S c : ℝ) ^ 2) ≤ dualCoulombEnergy4D S := by
  refine ge_of_tendsto (tendsto_boxDualCoulombEnergy_centeredBox S) ?_
  filter_upwards [surfaceStrictInBox_eventually_centeredBox S] with n hIn
  rw [← (card_suppBd2_restrictSurface_eq hIn).2]
  exact boxDualCoulombEnergy_ge_inv24_bd2 (isoL (2 * n + 1)) _

/-- Whenever `coboundary2Z4Supp S` is nonempty, `0 < dualCoulombEnergy4D S`. -/
theorem dualCoulombEnergy4D_pos_of_nonempty (S : Current2Z4) (hNe : (coboundary2Z4Supp S).Nonempty) :
    0 < dualCoulombEnergy4D S := by
  obtain ⟨c₀, hc₀⟩ := hNe
  have hne : (coboundary2Z4 S c₀ : ℝ) ≠ 0 := by exact_mod_cast (mem_coboundary2Z4Supp_iff S c₀).mp hc₀
  have hPos : 0 < (coboundary2Z4 S c₀ : ℝ) ^ 2 := sq_pos_of_ne_zero hne
  have hSum : (coboundary2Z4 S c₀ : ℝ) ^ 2 ≤ ∑ c ∈ coboundary2Z4Supp S, (coboundary2Z4 S c : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun c => (coboundary2Z4 S c : ℝ) ^ 2) (fun _ _ => sq_nonneg _) hc₀
  linarith [dualCoulombEnergy4D_ge_inv24_coboundary S]

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
