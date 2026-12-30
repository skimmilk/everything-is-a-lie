/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsBCAndDLR
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.U1VillainBoxBridge
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralAreaLaw

/-!
# Small-`β` Boundary-Condition Independence, Periodic Torus Limit & DLR Uniqueness for 4D Compact `U(1)` Villain LGT

Establishes boundary-condition independence, periodic 4-torus convergence, and Dobrushin–Lanford–Ruelle
(DLR) uniqueness (at most one infinite-volume DLR Gibbs state) on ALL bounded continuous local link
observables `F : LocalLinkObsG U1` (both gauge-invariant Wilson loops and non-gauge-invariant local
link observables) throughout the explicit strong-coupling window
`U1VillainGapWindow β := 0 < β ∧ β ≤ 1 / 4 ∧ 84 * (2 ^ 20 * Real.exp 3 * (4 * Real.exp (-(1 / (2 * β))))) ≤ 1`:

1. `u1_smallBeta_fixedBC_exp_decay`: for EVERY `E_bdry ⊆ boxBoundaryLinks L`, EVERY prescribed
   boundary configuration `U_bdry` (covering cold/`0` BC and all fixed BCs), and EVERY
   `F : LocalLinkObsG U1` with margin `≥ d`,
   `|u1LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - u1LocalBoxExpectFree lo L β F| ≤
     F.bound * bcDiffPrefactor F.supp.card * exp (-d)`.
2. `u1_smallBeta_bc_independence` & `u1_smallBeta_wilson_bc_independence`: along ANY box
   exhaustion and ANY sequence of boundary configurations, expectations converge to
   `u1LocalInfExpect β F` (matching `u1BulkWilson β J` on every finite closed current `J`).
3. `u1_smallBeta_torus_exp_decay` & `u1_smallBeta_torus_convergence`: periodic `T⁴(L_k)`
   expectations converge exponentially to `u1LocalInfExpect β F` (`= u1BulkWilson β J` on loops).
4. `u1_smallBeta_unique_dlr_gibbs_state`: every probability measure `ν` on `LinkZ4 → U1`
   satisfying the finite-box DLR equations agrees with `u1LocalInfExpect β F` on every continuous
   local link observable `F` (at most one infinite-volume DLR Gibbs state).
5. Non-vacuous witnesses for single plaquette (`1 × 1`) and general `R × T` loops at `β = 1 / 100`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

/-! ### 1. 4-Link Villain Plaquette Perturbation & Exact Identification with `u1PlaqPerturb4D` -/

/-- 4-link Villain plaquette perturbation `φ(u₁, u₂, u₃, u₄) = villainPlaqPerturb β (u₁ + u₂ - u₃ - u₄)`. -/
def u1PlaqPhi (β : ℝ) : U1 × U1 × U1 × U1 → ℝ :=
  fun ⟨u₁, u₂, u₃, u₄⟩ => villainPlaqPerturb β (u₁ + u₂ - u₃ - u₄)

lemma continuous_u1PlaqPhi {β : ℝ} (hβ : 0 < β) : Continuous (u1PlaqPhi β) :=
  (continuous_villainPlaqPerturb hβ).comp
    ((((continuous_fst.add (continuous_fst.comp continuous_snd)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))

lemma abs_u1PlaqPhi_le {β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) (x : U1 × U1 × U1 × U1) :
    |u1PlaqPhi β x| ≤ 4 * Real.exp (-(1 / (2 * β))) :=
  abs_villainPlaqPerturb_le hβ hβ4 _

lemma boxPlaqAngle_plaq4DEquivBoxCell2 {L : Fin 4 → ℕ} (p : SUND4Gap.Plaq4D' L) (U : LinkCfg U1 L) :
    boxPlaqAngle (fun μ => L μ + 1) (U ∘ boxCell1EquivLink4D L) (plaq4DEquivBoxCell2 L p) =
      U (SU2D4Coupled.plaqEdge1 p) + U (SU2D4Coupled.plaqEdge2 p) -
        U (SU2D4Coupled.plaqEdge3 p) - U (SU2D4Coupled.plaqEdge4 p) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hSet : (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩).1.1.1 = {μ, ν} := rfl
  have hDirEq : ∀ {a : Fin 4} {d : Dir 1}, d.1 = {a} → dir1Equiv.symm d = a := fun {a} {d} h => by
    have hd : d = dir1Equiv a := Subtype.ext h
    rw [hd, dir1Equiv.symm_apply_apply]
  have hLinkEq : ∀ {e₁ e₂ : Link4D L}, e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
    intro ⟨a₁, ⟨v₁, _⟩⟩ ⟨a₂, ⟨v₂, _⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl
  have hSgnμ : orientSign μ ({μ, ν} : Finset (Fin 4)) = 1 := by
    unfold orientSign
    have hEmp : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < μ) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl)
      · exact lt_irrefl _
      · exact not_lt.mpr hlt.le
    rw [hEmp, Finset.card_empty]; norm_num
  have hSgnν : orientSign ν ({μ, ν} : Finset (Fin 4)) = -1 := by
    unfold orientSign
    have hSing : ({μ, ν} : Finset (Fin 4)).filter (fun σ => σ < ν) = {μ} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hlt'⟩ => h.resolve_right (ne_of_lt hlt'), fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
    rw [hSing, Finset.card_singleton]; norm_num
  have hμMem : μ ∈ (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩).1.1.1 := by simp [hSet]
  have hνMem : ν ∈ (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩).1.1.1 := by simp [hSet]
  have hErμ : ({μ, ν} : Finset (Fin 4)).erase μ = {ν} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => h.resolve_left hx, fun hx => ⟨hx ▸ hne.symm, Or.inr hx⟩⟩
  have hErν : ({μ, ν} : Finset (Fin 4)).erase ν = {μ} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => h.resolve_right hx, fun hx => ⟨hx ▸ hne, Or.inl hx⟩⟩
  have hF1 : boxCell1EquivLink4D L (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) ν hνMem) =
      SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := hLinkEq (hDirEq hErν) rfl
  have hF2 : boxCell1EquivLink4D L (boxFacePlus (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) μ hμMem) =
      SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := hLinkEq (hDirEq hErμ) (funext fun σ => by
    by_cases hσ : σ = μ <;> simp [boxCell1EquivLink4D, boxFacePlus, boxStep, stepSite, plaq4DEquivBoxCell2, SU2D4Coupled.plaqEdge2, hσ])
  have hF3 : boxCell1EquivLink4D L (boxFacePlus (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) ν hνMem) =
      SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := hLinkEq (hDirEq hErν) (funext fun σ => by
    by_cases hσ : σ = ν <;> simp [boxCell1EquivLink4D, boxFacePlus, boxStep, stepSite, plaq4DEquivBoxCell2, SU2D4Coupled.plaqEdge3, hσ])
  have hF4 : boxCell1EquivLink4D L (boxFaceMinus (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) μ hμMem) =
      SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := hLinkEq (hDirEq hErμ) rfl
  unfold boxPlaqAngle
  rw [← Finset.sum_subset (Finset.subset_univ ({μ, ν} : Finset (Fin 4)))
    (fun ρ _ hρ => by rw [dif_neg (by simpa [hSet] using hρ)])]
  rw [Finset.sum_pair hne, dif_pos hμMem, dif_pos hνMem]
  simp only [Function.comp_apply, hF1, hF2, hF3, hF4]
  rw [show orientSign μ (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩).1.1.1 = 1 from hSgnμ,
      show orientSign ν (plaq4DEquivBoxCell2 L ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩).1.1.1 = -1 from hSgnν]
  simp only [one_zsmul, neg_smul, one_zsmul]
  abel

lemma boxPlaqPerturbOf_u1PlaqPhi_eq {L : Fin 4 → ℕ} (β : ℝ) :
    boxPlaqPerturbOf (u1PlaqPhi β) (L := L) = u1PlaqPerturb4D β := by
  funext p U
  unfold boxPlaqPerturbOf u1PlaqPhi u1PlaqPerturb4D
  dsimp only
  rw [boxPlaqAngle_plaq4DEquivBoxCell2 p U]

/-! ### 2. Local Link Observables, Fixed-BC / Torus Expectations & Identification with `u1BulkWilson` -/

def u1LocalBoxExpectFree (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : LocalLinkObsG U1) : ℝ :=
  localBoxExpectFree u1HaarMeasure (u1PlaqPhi β) 0 lo L F

def u1LocalBoxExpectBC (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : LinkCfg U1 L) (ω_ext : LinkZ4 → U1) (β : ℝ) (F : LocalLinkObsG U1) : ℝ :=
  localBoxExpectBC u1HaarMeasure (u1PlaqPhi β) lo L E_bdry U_bdry ω_ext F

def u1GibbsKernel (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : LocalLinkObsG U1)
    (ω : LinkZ4 → U1) : ℝ :=
  localGibbsKernel u1HaarMeasure (u1PlaqPhi β) lo L F ω

def u1LocalTorusExpect (L : ℕ) [NeZero L] (β : ℝ) (F : LocalLinkObsG U1) : ℝ :=
  localTorusExpect u1HaarMeasure (u1PlaqPhi β) L F

def u1LocalInfExpect (β : ℝ) (F : LocalLinkObsG U1) : ℝ :=
  localInfExpect u1HaarMeasure (u1PlaqPhi β) 0 F

/-- Real part of the `U(1)` Wilson-loop observable `W_J(ω) = ∏_{e ∈ supp J} exp(i J(e) ω(e))`. -/
def u1WilsonLoopObsRe (J : CurrentZ4) : LocalLinkObsG U1 where
  fn ω := (∏ e ∈ J.support, u1Char (J e) (ω e)).re
  supp := J.support
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound ω := by
    calc |(∏ e ∈ J.support, u1Char (J e) (ω e)).re|
        ≤ ‖∏ e ∈ J.support, u1Char (J e) (ω e)‖ := Complex.abs_re_le_norm _
      _ = ∏ e ∈ J.support, ‖u1Char (J e) (ω e)‖ := norm_prod _ _
      _ = 1 := by simp [norm_u1Char]
  dep ω₁ ω₂ h := congrArg Complex.re (Finset.prod_congr rfl fun e he => congrArg (u1Char (J e)) (h e he))
  cont := Complex.continuous_re.comp
    (continuous_finsetProd J.support fun e _ => (continuous_u1Char (J e)).comp (continuous_apply e))

lemma u1LocalBoxExpectFree_wilsonLoop_eq {lo : SiteZ4} {L : Fin 4 → ℕ} {J : CurrentZ4}
    (hIn : CurrentInBoxU1 lo (fun μ => L μ + 1) J) {β : ℝ} (hβ : 0 < β) :
    u1LocalBoxExpectFree lo L β (u1WilsonLoopObsRe J) =
      u1CurrentBoxExpect lo (fun μ => L μ + 1) J β := by
  unfold u1CurrentBoxExpect; rw [if_pos hIn]
  rw [(boxVillainWilsonExpect_re_im_eq_ppExpect hβ (restrictCurrentToBox lo (fun μ => L μ + 1) J)).1]
  unfold u1LocalBoxExpectFree localBoxExpectFree
  rw [boxPlaqPerturbOf_u1PlaqPhi_eq β]
  change ppExpect u1HaarMeasure (u1PlaqPerturb4D β) _ = _
  congr 1; funext (U : LinkCfg U1 L)
  dsimp only [u1WilsonLoopObsRe]; unfold boxWilsonLoop
  congr 1
  have hSub : ∀ e : BoxCell (fun μ => L μ + 1) 1,
      embedBoxCell1 lo e ∉ J.support →
      u1Char (1 * restrictCurrentToBox lo (fun μ => L μ + 1) J e) ((U ∘ boxCell1EquivLink4D L) e) = 1 := fun e he => by
    have h0 : J (embedBoxCell1 lo e) = 0 := Finsupp.notMem_support_iff.mp he
    simp [restrictCurrentToBox, h0, u1Char_zero_charge]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter fun e : BoxCell (fun μ => L μ + 1) 1 =>
      embedBoxCell1 lo e ∈ J.support)) (fun e _ he => hSub e (by simpa using he))]
  refine (Finset.prod_bij (fun e _ => embedBoxCell1 lo e)
    (fun e he => (Finset.mem_filter.mp he).2)
    (fun e₁ _ e₂ _ h => embedBoxCell1_injective lo h)
    (fun x hx => ?_)
    (fun e _ => by
      simp only [one_mul, restrictCurrentToBox, Function.comp_apply]
      rw [embedBoxCell1_eq_shiftedEmbedLink4D, extendBoxG_apply_emb])).symm
  have hxIn := hIn x hx
  rcases x with ⟨μ, w⟩
  have hCoord : ∀ ρ : Fin 4, lo ρ ≤ w ρ ∧ w ρ + (if ρ = μ then 1 else 0) ≤ lo ρ + (L ρ : ℤ) := fun ρ => by
    have := hxIn ρ; dsimp only at this; split_ifs at this ⊢ <;> omega
  let v : Site4D L := fun ρ => ⟨(w ρ - lo ρ).toNat, by have := hCoord ρ; split_ifs at this <;> omega⟩
  have hLt : (v μ).val < L μ := by have := hCoord μ; simp only [↓reduceIte] at this; dsimp only [v]; omega
  let eL : Link4D L := ⟨μ, ⟨v, hLt⟩⟩
  have heL : shiftedEmbedLink4D lo eL = (μ, w) := by
    apply Prod.ext
    · rfl
    · funext ρ
      simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, Z2D4Thermo.embedSite4D, eL, v]
      have := hCoord ρ; split_ifs at this <;> omega
  let c : BoxCell (fun μ => L μ + 1) 1 := (boxCell1EquivLink4D L).symm eL
  have hc : embedBoxCell1 lo c = (μ, w) := by
    rw [embedBoxCell1_eq_shiftedEmbedLink4D, Equiv.apply_symm_apply, heL]
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm ▸ hx⟩, hc⟩

lemma u1LocalInfExpect_wilsonLoop_eq {β : ℝ} (hW : U1VillainGapWindow β) (J : ClosedCurrentZ4) :
    u1LocalInfExpect β (u1WilsonLoopObsRe J.1) = u1BulkWilson β J := by
  have h1 := tendsto_u1CurrentBoxExpect_centeredBox J hW.1
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hExh : IsBoxExhaustion (fun n => centeredBoxLo n) (fun n => fun _ => 2 * n) :=
    ⟨fun ρ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨(-b).toNat, fun n hn => by simp only [centeredBoxLo]; omega⟩,
     fun ρ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b.toNat, fun n hn => by simp only [centeredBoxLo]; omega⟩⟩
  have h2 := tendsto_localBoxExpectFree_arbitrary_exhaustion u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hExh (u1WilsonLoopObsRe J.1)
  have hEqEv : (fun n => localBoxExpectFree u1HaarMeasure (u1PlaqPhi β) 0 (centeredBoxLo n) (fun _ => 2 * n) (u1WilsonLoopObsRe J.1)) =ᶠ[atTop]
      (fun n => u1CurrentBoxExpect (centeredBoxLo n) (isoL (2 * n + 1)) J.1 β) := by
    filter_upwards [isExhaustionU1_centeredBox lo₀ L₀] with n hLe
    exact u1LocalBoxExpectFree_wilsonLoop_eq (currentInBoxU1_mono hLe hIn₀) hW.1
  exact tendsto_nhds_unique h2 (h1.congr' hEqEv.symm)

/-! ### 3. Headline Small-`β` BC Independence, Periodic Torus & Unique DLR Gibbs State Theorems -/

theorem u1_smallBeta_fixedBC_exp_decay {β : ℝ} (hW : U1VillainGapWindow β)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : LinkCfg U1 L) (ω_ext : LinkZ4 → U1) (F : LocalLinkObsG U1) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp d) :
    |u1LocalBoxExpectBC lo L E_bdry U_bdry ω_ext β F - u1LocalBoxExpectFree lo L β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localBoxExpectBC_diff_free_le u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hEsub U_bdry ω_ext F hM

theorem u1_smallBeta_bc_independence {β : ℝ} (hW : U1VillainGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, LinkCfg U1 (L k)) (ω_ext : ℕ → LinkZ4 → U1) (F : LocalLinkObsG U1) :
    Tendsto (fun k : ℕ => u1LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β F)
      atTop (𝓝 (u1LocalInfExpect β F)) :=
  tendsto_localBoxExpectBC_arbitrary_exhaustion u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hExh E_bdry hEsub U_bdry ω_ext F

theorem u1_smallBeta_wilson_bc_independence {β : ℝ} (hW : U1VillainGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, LinkCfg U1 (L k)) (ω_ext : ℕ → LinkZ4 → U1) (J : ClosedCurrentZ4) :
    Tendsto (fun k : ℕ => u1LocalBoxExpectBC (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β (u1WilsonLoopObsRe J.1))
      atTop (𝓝 (u1BulkWilson β J)) := by
  rw [← u1LocalInfExpect_wilsonLoop_eq hW J]
  exact u1_smallBeta_bc_independence hW hExh E_bdry hEsub U_bdry ω_ext (u1WilsonLoopObsRe J.1)

theorem u1_smallBeta_torus_exp_decay {β : ℝ} (hW : U1VillainGapWindow β)
    {L : ℕ} [NeZero L] (hL : 4 ≤ L) (F : LocalLinkObsG U1) {d : ℕ}
    (hM : BoxLinkMargin (torusCenterLo L) (torusInnerBoxL L) F.supp d) :
    |u1LocalTorusExpect L β F - u1LocalBoxExpectFree (torusCenterLo L) (torusInnerBoxL L) β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localTorusExpect_diff_free_le u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hL F hM

theorem u1_smallBeta_torus_convergence {β : ℝ} (hW : U1VillainGapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (F : LocalLinkObsG U1) :
    Tendsto (fun k : ℕ => u1LocalTorusExpect (L k) β F) atTop (𝓝 (u1LocalInfExpect β F)) :=
  tendsto_localTorusExpect u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hL F

theorem u1_smallBeta_wilson_torus_convergence {β : ℝ} (hW : U1VillainGapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (J : ClosedCurrentZ4) :
    Tendsto (fun k : ℕ => u1LocalTorusExpect (L k) β (u1WilsonLoopObsRe J.1))
      atTop (𝓝 (u1BulkWilson β J)) := by
  rw [← u1LocalInfExpect_wilsonLoop_eq hW J]
  exact u1_smallBeta_torus_convergence hW hL (u1WilsonLoopObsRe J.1)

/-- **4D Compact `U(1)` Villain DLR Uniqueness (At Most One Infinite-Volume DLR Gibbs State) in `U1VillainGapWindow β`:**
Every probability measure `ν` on `LinkZ4 → U1` satisfying the finite-box DLR equation
`∫ ω, F.fn ω ∂ν = ∫ ω, u1GibbsKernel (lo k) (L k) β F ω ∂ν` along a box exhaustion obeys
`∫ ω, F.fn ω ∂ν = u1LocalInfExpect β F` for EVERY continuous local link observable
`F : LocalLinkObsG U1`, and `= u1BulkWilson β J` on every Wilson loop `J`. -/
theorem u1_smallBeta_unique_dlr_gibbs_state {β : ℝ} (hW : U1VillainGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν : Measure (LinkZ4 → U1)) [IsProbabilityMeasure ν]
    (F : LocalLinkObsG U1)
    (hDLR : ∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, u1GibbsKernel (lo k) (L k) β F ω ∂ν) :
    ∫ ω, F.fn ω ∂ν = u1LocalInfExpect β F :=
  dlr_unique_gibbs_state_of_localPlaq u1HaarMeasure (u1PlaqPhi β) 0
    (continuous_u1PlaqPhi hW.1) (by positivity) (abs_u1PlaqPhi_le hW.1 hW.2.1) hW.2.2 hExh ν F hDLR

/-! ### 4. Concrete Non-Vacuous Witnesses (Single Plaquette & `R × T` Loop at `β = 1 / 100`) -/

theorem u1_bc_indep_witness_rect (R T : ℕ) :
    let β : ℝ := 1 / 100
    let J := rectCurrentZ4 0 1 R T
    U1VillainGapWindow β ∧
    0 < u1BulkWilson β J ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : LinkCfg U1 L) (d : ℕ),
      BoxLinkMargin lo L J.1.support d →
      |u1LocalBoxExpectBC lo L (boxBoundaryLinks L) U_bdry 0 β (u1WilsonLoopObsRe J.1) -
        u1LocalBoxExpectFree lo L β (u1WilsonLoopObsRe J.1)| ≤
        bcDiffPrefactor J.1.support.card * Real.exp (-(d : ℝ))) ∧
    Tendsto (fun n : ℕ => u1LocalTorusExpect (n + 4) β (u1WilsonLoopObsRe J.1))
      atTop (𝓝 (u1BulkWilson β J)) := by
  intro β J
  have hW : U1VillainGapWindow β := u1VillainGapWindow_witness
  have hSeq : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  refine ⟨hW, u1BulkWilson_pos J hW.1, fun lo L U_bdry d hM => ?_,
    u1_smallBeta_wilson_torus_convergence hW (L := fun n => n + 4) hSeq J⟩
  simpa only [u1WilsonLoopObsRe, one_mul] using
    u1_smallBeta_fixedBC_exp_decay hW Finset.Subset.rfl U_bdry 0 (u1WilsonLoopObsRe J.1) hM

theorem u1_bc_indep_witness_single_plaq :
    let β : ℝ := 1 / 100
    let J := rectCurrentZ4 0 1 1 1
    U1VillainGapWindow β ∧
    0 < u1BulkWilson β J ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : LinkCfg U1 L) (d : ℕ),
      BoxLinkMargin lo L J.1.support d →
      |u1LocalBoxExpectBC lo L (boxBoundaryLinks L) U_bdry 0 β (u1WilsonLoopObsRe J.1) -
        u1LocalBoxExpectFree lo L β (u1WilsonLoopObsRe J.1)| ≤
        bcDiffPrefactor J.1.support.card * Real.exp (-(d : ℝ))) ∧
    Tendsto (fun n : ℕ => u1LocalTorusExpect (n + 4) β (u1WilsonLoopObsRe J.1))
      atTop (𝓝 (u1BulkWilson β J)) :=
  u1_bc_indep_witness_rect 1 1

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
