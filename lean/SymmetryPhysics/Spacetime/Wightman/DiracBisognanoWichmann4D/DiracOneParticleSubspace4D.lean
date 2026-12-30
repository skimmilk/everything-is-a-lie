/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracOneParticleAnalytic4D
import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederCyclicity4D

/-!
# 1-Particle Self-Dual Dirac Wedge Real Subspaces, Cyclicity, & Boost Invariance

Defines the self-dual CAR 1-particle wedge real subspaces `K₀(W_R), K(W_R)` and `K₀(W_L), K(W_L)`,
proves `K(W_R) ≤ diracBWFixedSubspace hm`, 1-particle Reeh–Schlieder cyclicity
(`diracOneParticle_reeh_schlieder_cyclicity`), and boost invariance
(`diracDeltaOneIt_preserves_wedgeRealSubspace`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Self-Dual 1-Particle Wedge Real Subspaces & Symplectic Complement -/

/-- Self-dual 1-particle CAR wavepacket `vMode(α, f) + uMode(α, conjTestFn f)` of `ψ_α(f) + ψ_α(f)*`. -/
def diracWedgeSelfDualMode {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) : Lp ℂ 2 (diracModeMeasure m) :=
  diracVMode hm α f + diracUMode hm α (conjTestFn f)

/-- Raw right-wedge real subspace `K₀(W_R)` and its closure `K(W_R)`. -/
def diracWedgeRealSubspace0 {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) :=
  Submodule.span ℝ { h | ∃ (α : Fin 4) (f : TestFn4D), Function.support f ⊆ rightWedge ∧ h = diracWedgeSelfDualMode hm α f }

def diracWedgeRealSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) :=
  (diracWedgeRealSubspace0 hm).topologicalClosure

/-- Raw left-wedge real subspace `K₀(W_L)` and its closure `K(W_L)`. -/
def diracLeftWedgeRealSubspace0 {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) :=
  Submodule.span ℝ { h | ∃ (α : Fin 4) (f : TestFn4D), Function.support f ⊆ leftWedge ∧ h = diracWedgeSelfDualMode hm α f }

def diracLeftWedgeRealSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) :=
  (diracLeftWedgeRealSubspace0 hm).topologicalClosure

/-- Symplectic complement `K' = { ψ | ∀ h ∈ K, Im ⟪h, ψ⟫ = 0 }` and real-orthogonal complement `K^⊥_ℝ`. -/
def diracSympCompl {m : ℝ} (K : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m))) :
    Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) where
  carrier := { ψ | ∀ h ∈ K, (⟪h, ψ⟫_ℂ).im = 0 }
  zero_mem' _ _ := by simp
  add_mem' hx hy h hh := by rw [inner_add_right, Complex.add_im, hx h hh, hy h hh, add_zero]
  smul_mem' r _ hx h hh := by
    change (⟪h, (r : ℂ) • _⟫_ℂ).im = 0
    rw [inner_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hx h hh]; ring

def diracRealOrthCompl {m : ℝ} (K : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m))) :
    Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) where
  carrier := { ψ | ∀ h ∈ K, (⟪h, ψ⟫_ℂ).re = 0 }
  zero_mem' _ _ := by simp
  add_mem' hx hy h hh := by rw [inner_add_right, Complex.add_re, hx h hh, hy h hh, add_zero]
  smul_mem' r _ hx h hh := by
    change (⟪h, (r : ℂ) • _⟫_ℂ).re = 0
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hx h hh]; ring

/-- Closed real subspace `H_BW = { h ∈ dom(δ₁^{1/2}) | J₁ (δ₁^{1/2} h) = h }`. -/
def diracBWFixedSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)) where
  carrier := { h | ∃ hd : h ∈ diracDeltaOneHalfDomain hm, diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨h, hd⟩) = h }
  zero_mem' := ⟨(diracDeltaOneHalfDomain hm).zero_mem, by rw [show (⟨0, (diracDeltaOneHalfDomain hm).zero_mem⟩ : diracDeltaOneHalfDomain hm) = 0 from rfl, map_zero, map_zero]⟩
  add_mem' := by
    rintro u v ⟨hu, heu⟩ ⟨hv, hev⟩
    refine ⟨(diracDeltaOneHalfDomain hm).add_mem hu hv, ?_⟩
    have hsub : (⟨u + v, (diracDeltaOneHalfDomain hm).add_mem hu hv⟩ : diracDeltaOneHalfDomain hm) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hsub, map_add, map_add, heu, hev]
  smul_mem' := by
    rintro r u ⟨hu, heu⟩
    have hsm : (r : ℂ) • u ∈ diracDeltaOneHalfDomain hm := (diracDeltaOneHalfDomain hm).smul_mem (r : ℂ) hu
    refine ⟨hsm, ?_⟩
    have hsub : (⟨(r : ℂ) • u, hsm⟩ : diracDeltaOneHalfDomain hm) = (r : ℂ) • ⟨u, hu⟩ := rfl
    change diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨(r : ℂ) • u, hsm⟩) = (r : ℂ) • u
    rw [hsub, map_smul, map_smulₛₗ, Complex.conj_ofReal, heu]

lemma isClosed_diracBWFixedSubspace {m : ℝ} (hm : 0 < m) :
    IsClosed (diracBWFixedSubspace hm : Set (Lp ℂ 2 (diracModeMeasure m))) :=
  (diracWedgeConj_deltaOneHalf_closed hm).preimage (continuous_id.prodMk continuous_id)

lemma diracWedgeRealSubspace_le_bwFixedSubspace {m : ℝ} (hm : 0 < m) :
    diracWedgeRealSubspace hm ≤ diracBWFixedSubspace hm := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (isClosed_diracBWFixedSubspace hm)
  rintro _ ⟨α, f, hf, rfl⟩
  have hfc : Function.support (conjTestFn f) ⊆ rightWedge := fun x hx =>
    hf fun h0 => hx (by rw [conjTestFn_apply, h0, star_zero])
  obtain ⟨hv, hveq⟩ := diracVMode_mem_deltaOneHalfDomain_of_rightWedge hm α hf
  obtain ⟨hu, hueq⟩ := diracUMode_mem_deltaOneHalfDomain_of_rightWedge hm α hfc
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  rw [hcc] at hueq
  unfold diracWedgeSelfDualMode
  refine ⟨(diracDeltaOneHalfDomain hm).add_mem hv hu, ?_⟩
  have hsub : (⟨diracVMode hm α f + diracUMode hm α (conjTestFn f), (diracDeltaOneHalfDomain hm).add_mem hv hu⟩ : diracDeltaOneHalfDomain hm) =
      ⟨diracVMode hm α f, hv⟩ + ⟨diracUMode hm α (conjTestFn f), hu⟩ := rfl
  rw [hsub, map_add, hveq, hueq, map_add, diracWedgeConjOneParticle_involutive, diracWedgeConjOneParticle_involutive, add_comm]

private lemma fourierOnShell_smul_dirac {m : ℝ} (hm : 0 < m) (c : ℂ) (f : TestFn4D) (q : Fin 3 → ℝ) :
    fourierOnShell hm (⇑(c • f)) q = c * fourierOnShell hm (⇑f) q := by
  unfold fourierOnShell fourier4D
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp _ * (c * f x) = c * (Complex.exp _ * f x); ring

lemma diracVMode_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (α : Fin 4) (f : TestFn4D) :
    diracVMode hm α (c • f) = c • diracVMode hm α f := Lp.ext <| by
  filter_upwards [(memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (c • f) α)).coeFn_toLp,
    Lp.coeFn_smul c (diracVMode hm α f),
    (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x h1 hsm h2
  change (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (c • f) α)).toLp _ x = _
  rw [h1, hsm, Pi.smul_apply, smul_eq_mul]
  change _ = c * (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).toLp _ x; rw [h2]
  unfold diracSectorFn; split_ifs; · dsimp only; rw [fourierOnShell_smul_dirac]; ring
  · simp

lemma diracUMode_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (α : Fin 4) (f : TestFn4D) :
    diracUMode hm α (c • f) = c • diracUMode hm α f := Lp.ext <| by
  filter_upwards [(memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (c • f) α)).coeFn_toLp,
    Lp.coeFn_smul c (diracUMode hm α f),
    (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x h1 hsm h2
  change (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (c • f) α)).toLp _ x = _
  rw [h1, hsm, Pi.smul_apply, smul_eq_mul]
  change _ = c * (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).toLp _ x; rw [h2]
  unfold diracSectorFn; split_ifs; · dsimp only; rw [fourierOnShell_smul_dirac]; ring
  · simp

lemma diracVMode_mem_complexSpan_wedge0 {m : ℝ} (hm : 0 < m) (α : Fin 4) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    diracVMode hm α f ∈ Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set (Lp ℂ 2 (diracModeMeasure m))) := by
  have hfI : Function.support ((-I) • f) ⊆ rightWedge := fun x hx => hf fun h0 => hx (by simp [h0])
  have h1 : diracWedgeSelfDualMode hm α f ∈ Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set _) :=
    Submodule.subset_span (Submodule.subset_span ⟨α, f, hf, rfl⟩)
  have h2 : diracWedgeSelfDualMode hm α ((-I) • f) ∈ Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set _) :=
    Submodule.subset_span (Submodule.subset_span ⟨α, (-I) • f, hfI, rfl⟩)
  have hconjI : conjTestFn ((-I) • f) = I • conjTestFn f := by ext x; simp [conjTestFn_apply]
  have hcomb : ((1 / 2 : ℂ)) • (diracWedgeSelfDualMode hm α f + I • diracWedgeSelfDualMode hm α ((-I) • f)) =
      diracVMode hm α f := by
    unfold diracWedgeSelfDualMode
    rw [hconjI, diracVMode_smul, diracUMode_smul, smul_add, smul_add, smul_smul, smul_add, smul_smul, smul_smul]
    have hI1 : (1 / 2 : ℂ) * I * -I = 1 / 2 := by rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    have hI2 : (1 / 2 : ℂ) * I * I = -(1 / 2) := by rw [mul_assoc, Complex.I_mul_I]; ring
    rw [hI1, hI2]; module
  rw [← hcomb]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ I h2))

lemma diracUMode_mem_complexSpan_wedge0 {m : ℝ} (hm : 0 < m) (α : Fin 4) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    diracUMode hm α f ∈ Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set (Lp ℂ 2 (diracModeMeasure m))) := by
  have hfc : Function.support (conjTestFn f) ⊆ rightWedge := fun x hx =>
    hf fun h0 => hx (by rw [conjTestFn_apply, h0, star_zero])
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have hsd : diracWedgeSelfDualMode hm α (conjTestFn f) ∈ Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set _) :=
    Submodule.subset_span (Submodule.subset_span ⟨α, conjTestFn f, hfc, rfl⟩)
  have hv := diracVMode_mem_complexSpan_wedge0 hm α hfc
  have heq : diracWedgeSelfDualMode hm α (conjTestFn f) - diracVMode hm α (conjTestFn f) = diracUMode hm α f := by
    unfold diracWedgeSelfDualMode; rw [hcc]; abel
  rw [← heq]; exact Submodule.sub_mem _ hsd hv

/-! ### Section 2: 1-Particle Dirac Reeh–Schlieder Cyclicity & Boost Invariance -/

private lemma inner_create_vac_dirac (m : ℝ) (ψ φ : Lp ℂ 2 (diracModeMeasure m)) :
    ⟪(createSector (diracModeMeasure m) false ψ (vacSector (diracModeMeasure m) false)).1,
      (createSector (diracModeMeasure m) false φ (vacSector (diracModeMeasure m) false)).1⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h := fockInner_create_vac_create_vac (diracModeMeasure m) false ψ φ
  rw [fockVac, createOp_single, createOp_single,
    fockInner_eq_sum (diracModeMeasure m) _ _ (DFinsupp.support_single_subset : _ ⊆ ({1} : Finset ℕ)),
    Finset.sum_singleton, DFinsupp.single_eq_same, DFinsupp.single_eq_same] at h
  exact h

/-- **1-Particle Dirac Reeh–Schlieder Cyclicity:** `span_ℂ K₀(W_R)` is dense in `Lp ℂ 2 (diracModeMeasure m)`. -/
theorem diracOneParticle_reeh_schlieder_cyclicity {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set (Lp ℂ 2 (diracModeMeasure m))) :
      Set (Lp ℂ 2 (diracModeMeasure m))) := by
  set S₁ := Submodule.span ℂ (diracWedgeRealSubspace0 hm : Set (Lp ℂ 2 (diracModeMeasure m)))
  refine dense_span_of_orth_eq_zero fun ψ hψ => ?_
  have hψS₁ : ∀ φ ∈ S₁, ⟪ψ, φ⟫_ℂ = 0 := fun φ hφ => by
    refine Submodule.span_induction (fun x hx => hψ x hx) (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hφ
  let M : Submodule ℂ (FermionicFockDom m) :=
    Submodule.span ℂ { Φ | ∃ L : List (Lp ℂ 2 (diracModeMeasure m)), (∀ φ ∈ L, φ ∈ S₁) ∧
      Φ = L.foldr (fun φ u => fermiCreate m φ u) (diracVac m) }
  have hM_create : ∀ φ ∈ S₁, ∀ Φ ∈ M, fermiCreate m φ Φ ∈ M := fun φ hφ Φ hΦ =>
    Submodule.span_induction (fun _ ⟨L, hL, hEq⟩ => Submodule.subset_span ⟨φ :: L,
      fun u hu => by rcases List.mem_cons.mp hu with rfl | h; exact hφ; exact hL u h,
      by rw [hEq]; rfl⟩)
      (by rw [map_zero]; exact M.zero_mem)
      (fun x y _ _ hx hy => by rw [map_add]; exact M.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact M.smul_mem c hx) hΦ
  have hM_annihil : ∀ a : Lp ℂ 2 (diracModeMeasure m), ∀ Φ ∈ M, fermiAnnihil m a Φ ∈ M := fun a Φ hΦ => by
    have hfold : ∀ (L : List (Lp ℂ 2 (diracModeMeasure m))), (∀ φ ∈ L, φ ∈ S₁) →
        fermiAnnihil m a (L.foldr (fun x u => fermiCreate m x u) (diracVac m)) ∈ M := fun L hL => by
      induction L with
      | nil => change fermiAnnihil m a (diracVac m) ∈ M; rw [annihilOp_vac]; exact M.zero_mem
      | cons φ L' ih =>
        have hL' : ∀ u ∈ L', u ∈ S₁ := fun u hu => hL u (List.mem_cons_of_mem _ hu)
        have hφ : φ ∈ S₁ := hL φ List.mem_cons_self
        have hcar := fermi_car m a φ (L'.foldr (fun x u => fermiCreate m x u) (diracVac m))
        have heq : fermiAnnihil m a (fermiCreate m φ (L'.foldr (fun x u => fermiCreate m x u) (diracVac m))) =
            ⟪a, φ⟫_ℂ • (L'.foldr (fun x u => fermiCreate m x u) (diracVac m)) -
              fermiCreate m φ (fermiAnnihil m a (L'.foldr (fun x u => fermiCreate m x u) (diracVac m))) := eq_sub_of_add_eq hcar
        change fermiAnnihil m a (fermiCreate m φ (L'.foldr (fun x u => fermiCreate m x u) (diracVac m))) ∈ M
        rw [heq]; exact M.sub_mem (M.smul_mem _ (Submodule.subset_span ⟨L', hL', rfl⟩)) (hM_create φ hφ _ (ih hL'))
    exact Submodule.span_induction (fun _ ⟨L, hL, hEq⟩ => hEq ▸ hfold L hL)
      (by rw [map_zero]; exact M.zero_mem)
      (fun x y _ _ hx hy => by rw [map_add]; exact M.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact M.smul_mem c hx) hΦ
  have hM_word : ∀ w : List (Bool × Fin 4 × TestFn4D), (∀ p ∈ w, Function.support p.2.2 ⊆ rightWedge) →
      (fermionicDomEquiv m).symm (evalWord (freeDiracWightmanField hm) w) ∈ M := fun w hw => by
    rw [fermionicDomEquiv_symm_evalWord hm w]
    induction w with
    | nil => exact Submodule.subset_span ⟨[], fun _ h => by simp at h, rfl⟩
    | cons p w' ih =>
      have hp : Function.support p.2.2 ⊆ rightWedge := hw p List.mem_cons_self
      have hih : w'.foldr (fun q u => diracLetterOp hm q.1 q.2.1 q.2.2 u) (diracVac m) ∈ M :=
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
      have hc : diracCreateMode hm p.1 p.2.1 p.2.2 ∈ S₁ := by
        cases p.1
        · exact diracVMode_mem_complexSpan_wedge0 hm p.2.1 hp
        · exact diracUMode_mem_complexSpan_wedge0 hm p.2.1 hp
      exact M.add_mem (hM_annihil _ _ hih) (hM_create _ hc _ hih)
  let Ψ : FermionicFockHilbert m := fermionicDomEmbed m (fermiCreate m ψ (diracVac m))
  have hfold_single : ∀ L : List (Lp ℂ 2 (diracModeMeasure m)),
      ∃ g : SectorLp (diracModeMeasure m) false L.length,
        L.foldr (fun x u => fermiCreate m x u) (diracVac m) = DFinsupp.single L.length g := fun L => by
    induction L with
    | nil => exact ⟨vacSector (diracModeMeasure m) false, rfl⟩
    | cons φ L' ih =>
      rcases ih with ⟨g, hg⟩
      refine ⟨createSector (diracModeMeasure m) false φ g, ?_⟩
      change fermiCreate m φ (L'.foldr (fun x u => fermiCreate m x u) (diracVac m)) = _
      rw [hg, fermiCreate, createOp_single]; rfl
  have hΨ_orth_M : ∀ Φ ∈ M, ⟪Ψ, fermionicDomEmbed m Φ⟫_ℂ = 0 := fun Φ hΦ => by
    change ⟪fermionicDomEmbed m (fermiCreate m ψ (diracVac m)), fermionicDomEmbed m Φ⟫_ℂ = 0
    rw [fermionicDomEmbed_inner]
    refine Submodule.span_induction (fun _ ⟨L, hL, hEq⟩ => hEq ▸ by
      obtain ⟨g, hg⟩ := hfold_single L
      have hL1 : fermiCreate m ψ (diracVac m) =
          DFinsupp.single 1 (createSector (diracModeMeasure m) false ψ (vacSector (diracModeMeasure m) false)) := by
        rw [fermiCreate, diracVac, fockVac, createOp_single]
      rw [hL1, hg, fockInner_eq_sum (diracModeMeasure m) _ _ (DFinsupp.support_single_subset : _ ⊆ ({1} : Finset ℕ)),
        Finset.sum_singleton, DFinsupp.single_eq_same]
      cases L with
      | nil => simp
      | cons φ L' => cases L' with
        | nil =>
          have hg1 : g = createSector (diracModeMeasure m) false φ (vacSector (diracModeMeasure m) false) := by
            have h1 := congr_arg (fun u : FermionicFockDom m => u 1) hg
            simpa [fermiCreate, diracVac, fockVac, createOp_single] using h1.symm
          rw [hg1]; simp only [List.length_singleton, DFinsupp.single_eq_same]
          exact (inner_create_vac_dirac m ψ φ).trans (hψS₁ φ (hL φ List.mem_cons_self))
        | cons φ₂ L'' =>
          have hne : (1 : ℕ) ≠ (φ :: φ₂ :: L'').length := by simp
          rw [DFinsupp.single_eq_of_ne hne, Submodule.coe_zero, inner_zero_right])
      (by rw [fockInner_zero_right])
      (fun x y _ _ hx hy => by rw [fockInner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [fockInner_smul_right, hx, mul_zero]) hΦ
  have hΨ0 : Ψ = 0 := eq_zero_of_orth_dense_span
    (freeDirac_reeh_schlieder_local_cyclicity hm isOpen_rightWedge rightWedge_nonempty) fun v hv => by
    rcases hv with ⟨w, hw, rfl⟩
    have hcoe : (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m) =
        fermionicDomEmbed m ((fermionicDomEquiv m).symm (evalWord (freeDiracWightmanField hm) w)) :=
      fermionicFockDomain_coe_eq m _
    rw [hcoe]; exact hΨ_orth_M _ (hM_word w hw)
  have hψ0 : ⟪ψ, ψ⟫_ℂ = 0 := by
    have hΨ_in : ⟪Ψ, Ψ⟫_ℂ = 0 := by rw [hΨ0, inner_zero_left (𝕜 := ℂ)]
    have hEq : ⟪Ψ, Ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      change ⟪fermionicDomEmbed m (fermiCreate m ψ (diracVac m)),
        fermionicDomEmbed m (fermiCreate m ψ (diracVac m))⟫_ℂ = ⟪ψ, ψ⟫_ℂ
      rw [fermionicDomEmbed_inner]
      exact fockInner_create_vac_create_vac (diracModeMeasure m) false ψ ψ
    exact hEq.symm.trans hΨ_in
  exact inner_self_eq_zero.mp hψ0

private lemma rightWedge_of_boost01_neg (t : ℝ) {x : Momentum}
    (hx : sl2Act (boost01SL2C (-t)) x ∈ rightWedge) : x ∈ rightWedge := by
  change |sl2Act (boost01SL2C (-t)) x 0| < sl2Act (boost01SL2C (-t)) x 1 at hx
  rw [sl2Act_boost01SL2C] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cosh_neg, Real.sinh_neg, abs_lt] at hx
  change |x 0| < x 1; rw [abs_lt]
  have h1 : 0 < Real.exp t * (x 1 - x 0) := by
    have he : Real.exp t = Real.cosh t + Real.sinh t := (Real.cosh_add_sinh t).symm
    rw [he]; nlinarith [hx.2]
  have h2 : 0 < Real.exp (-t) * (x 1 + x 0) := by
    have he : Real.exp (-t) = Real.cosh t - Real.sinh t := by
      have := Real.cosh_add_sinh (-t); rw [Real.cosh_neg, Real.sinh_neg] at this; linarith
    rw [he]; nlinarith [hx.1]
  have hx1 : 0 < x 1 - x 0 := (mul_pos_iff_of_pos_left (Real.exp_pos t)).mp h1
  have hx2 : 0 < x 1 + x 0 := (mul_pos_iff_of_pos_left (Real.exp_pos (-t))).mp h2
  constructor <;> linarith

private lemma lp_coeFn_finset_sum_dirac {m : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → Lp ℂ 2 (diracModeMeasure m)) :
    ((∑ i ∈ s, F i : Lp ℂ 2 (diracModeMeasure m)) : DiracModeIdx → ℂ) =ᵐ[diracModeMeasure m]
      fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (diracModeMeasure m)] with x hx; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

lemma diracBoostOneParticle_preserves_wedge0 {m : ℝ} (hm : 0 < m) (t : ℝ)
    {h : Lp ℂ 2 (diracModeMeasure m)} (hh : h ∈ diracWedgeRealSubspace0 hm) :
    diracBoostOneParticle hm t h ∈ diracWedgeRealSubspace0 hm := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact (diracWedgeRealSubspace0 hm).zero_mem)
    (fun x y _ _ hx hy => by rw [map_add]; exact (diracWedgeRealSubspace0 hm).add_mem hx hy)
    (fun r x _ hx => by change diracBoostOneParticle hm t ((r : ℂ) • x) ∈ _; rw [map_smul]; exact (diracWedgeRealSubspace0 hm).smul_mem r hx) hh
  rintro _ ⟨α, f, hf, rfl⟩
  let g : PoincareCover := ⟨boost01SL2C t, 0⟩
  have hsup : Function.support (poincareTestAct g f) ⊆ rightWedge := fun x hx => by
    have hfx : f (sl2Act (boost01SL2C (-t)) x) ≠ 0 := by
      simpa [g, poincareTestAct_apply, boost01SL2C_inv] using hx
    exact rightWedge_of_boost01_neg t (hf hfx)
  have hreal (β : Fin 4) : star (diracSpinorMat (boost01SL2C t)⁻¹ α β) = diracSpinorMat (boost01SL2C t)⁻¹ α β := by
    rw [boost01SL2C_inv, ← diracBoostSpinorComplex_real (-t), Complex.star_def]
    have hch : Complex.cosh (-(t : ℂ) / 2) = (Real.cosh (-t / 2) : ℂ) := by
      rw [show -(t : ℂ) / 2 = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_cosh]
    have hsh : Complex.sinh (-(t : ℂ) / 2) = (Real.sinh (-t / 2) : ℂ) := by
      rw [show -(t : ℂ) / 2 = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sinh]
    fin_cases α <;> fin_cases β <;>
      simp [diracBoostSpinorComplex, block4, hch, hsh, -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  have hf_boost (h' : TestFn4D) (q : Fin 3 → ℝ) :
      fourierOnShell hm (poincareTestAct g h') q = fourierOnShell hm h' (boostSpatial hm (boost01SL2C t)⁻¹ q) := by
    have hsl : sl2Act g.rot⁻¹ (onShellFourMom hm q) = onShellFourMom hm (boostSpatial hm g.rot⁻¹ q) := by
      unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
    change fourier4D (poincareAct4D g h') (onShellFourMom hm q) = fourier4D h' (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q))
    rw [fourier4D_poincareAct4D, hsl]; simp [g, minkDot_zero_left]
  have hv_act : diracBoostOneParticle hm t (diracVMode hm α f) =
      ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β • diracVMode hm β (poincareTestAct g f) := Lp.ext <| by
    have hshift' (d : Fin 2) : ∀ᵐ x ∂(diracModeMeasure m),
        diracVMode hm α f (diracModeShift hm (boost01SL2C t)⁻¹ d x) =
          diracSectorFn true (fun s q => vSpinor hm q s α * fourierOnShell hm f q)
            (diracModeShift hm (boost01SL2C t)⁻¹ d x) :=
      (measurePreserving_diracModeShift hm (boost01SL2C t)⁻¹ d).quasiMeasurePreserving.ae
        (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp
    filter_upwards [diracOneParticleUnitary_coeFn hm g (diracVMode hm α f),
      ae_all_iff.mpr hshift',
      lp_coeFn_finset_sum_dirac Finset.univ (fun β => diracSpinorMat (boost01SL2C t)⁻¹ α β • diracVMode hm β (poincareTestAct g f)),
      ae_all_iff.mpr fun β : Fin 4 => Lp.coeFn_smul (diracSpinorMat (boost01SL2C t)⁻¹ α β) (diracVMode hm β (poincareTestAct g f)),
      ae_all_iff.mpr fun β : Fin 4 => (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct g f) β)).coeFn_toLp] with
      ⟨b, s, q⟩ h1 h2 hsum hsm hv
    change (diracOneParticleUnitary hm g (diracVMode hm α f)) (b, s, q) = _
    rw [h1, hsum, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hv' (β : Fin 4) : diracVMode hm β (poincareTestAct g f) (b, s, q) =
        diracSectorFn true (fun s' q' => vSpinor hm q' s' β * fourierOnShell hm (poincareTestAct g f) q') (b, s, q) := hv β
    have h2' (s' : Fin 2) : diracVMode hm α f (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) =
        diracSectorFn true (fun s₀ q₀ => vSpinor hm q₀ s₀ α * fourierOnShell hm f q₀)
          (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) := by
      have heq : (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) =
          diracModeShift hm (boost01SL2C t)⁻¹ (s' - s) (b, s, q) := by simp [diracModeShift]
      rw [heq]; exact h2 (s' - s)
    have hL : (∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
          diracVMode hm α f (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q)) =
        ∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
          diracSectorFn true (fun s₀ q₀ => vSpinor hm q₀ s₀ α * fourierOnShell hm f q₀)
            (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) :=
      Finset.sum_congr rfl fun s' _ => congr_arg _ (h2' s')
    have hR : (∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * diracVMode hm β (poincareTestAct g f) (b, s, q)) =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β *
          diracSectorFn true (fun s' q' => vSpinor hm q' s' β * fourierOnShell hm (poincareTestAct g f) q') (b, s, q) :=
      Finset.sum_congr rfl fun β _ => congr_arg _ (hv' β)
    change (∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
        diracVMode hm α f (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q)) = _
    rw [hL, hR]
    cases b with
    | false =>
      change ∑ s' : Fin 2, wignerSpinHalfMat false (diracWignerRot hm (boost01SL2C t) q) s s' * 0 =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * 0
      simp only [mul_zero, Finset.sum_const_zero]
    | true =>
      change ∑ s' : Fin 2, star ((diracWignerRot hm (boost01SL2C t) q).1.1 s s') *
          (vSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α * fourierOnShell hm f (boostSpatial hm (boost01SL2C t)⁻¹ q)) =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * (vSpinor hm q s β * fourierOnShell hm (poincareTestAct g f) q)
      simp_rw [hf_boost f q]
      have hint := vSpinor_wigner_intertwine hm (boost01SL2C t) q α s
      calc ∑ s' : Fin 2, star ((diracWignerRot hm (boost01SL2C t) q).1.1 s s') *
              (vSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α * fourierOnShell hm f (boostSpatial hm (boost01SL2C t)⁻¹ q))
          = (∑ s' : Fin 2, vSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α *
              star ((diracWignerRot hm (boost01SL2C t) q).1.1 s s')) * fourierOnShell hm f (boostSpatial hm (boost01SL2C t)⁻¹ q) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * vSpinor hm q s β) *
              fourierOnShell hm f (boostSpatial hm (boost01SL2C t)⁻¹ q) := by rw [← hint]
        _ = ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * (vSpinor hm q s β * fourierOnShell hm f (boostSpatial hm (boost01SL2C t)⁻¹ q)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hu_act : diracBoostOneParticle hm t (diracUMode hm α (conjTestFn f)) =
      ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β • diracUMode hm β (conjTestFn (poincareTestAct g f)) := Lp.ext <| by
    have hconj_act : poincareTestAct g (conjTestFn f) = conjTestFn (poincareTestAct g f) := by
      ext x; simp [poincareTestAct_apply, conjTestFn_apply]
    have hshift' (d : Fin 2) : ∀ᵐ x ∂(diracModeMeasure m),
        diracUMode hm α (conjTestFn f) (diracModeShift hm (boost01SL2C t)⁻¹ d x) =
          diracSectorFn false (fun s q => star (uSpinor hm q s α) * fourierOnShell hm (conjTestFn f) q)
            (diracModeShift hm (boost01SL2C t)⁻¹ d x) :=
      (measurePreserving_diracModeShift hm (boost01SL2C t)⁻¹ d).quasiMeasurePreserving.ae
        (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)).coeFn_toLp
    filter_upwards [diracOneParticleUnitary_coeFn hm g (diracUMode hm α (conjTestFn f)),
      ae_all_iff.mpr hshift',
      lp_coeFn_finset_sum_dirac Finset.univ (fun β => diracSpinorMat (boost01SL2C t)⁻¹ α β • diracUMode hm β (conjTestFn (poincareTestAct g f))),
      ae_all_iff.mpr fun β : Fin 4 => Lp.coeFn_smul (diracSpinorMat (boost01SL2C t)⁻¹ α β) (diracUMode hm β (conjTestFn (poincareTestAct g f))),
      ae_all_iff.mpr fun β : Fin 4 => (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn (poincareTestAct g f)) β)).coeFn_toLp] with
      ⟨b, s, q⟩ h1 h2 hsum hsm hu
    change (diracOneParticleUnitary hm g (diracUMode hm α (conjTestFn f))) (b, s, q) = _
    rw [h1, hsum, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hu' (β : Fin 4) : diracUMode hm β (conjTestFn (poincareTestAct g f)) (b, s, q) =
        diracSectorFn false (fun s' q' => star (uSpinor hm q' s' β) * fourierOnShell hm (conjTestFn (poincareTestAct g f)) q') (b, s, q) := hu β
    have h2' (s' : Fin 2) : diracUMode hm α (conjTestFn f) (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) =
        diracSectorFn false (fun s₀ q₀ => star (uSpinor hm q₀ s₀ α) * fourierOnShell hm (conjTestFn f) q₀)
          (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) := by
      have heq : (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) =
          diracModeShift hm (boost01SL2C t)⁻¹ (s' - s) (b, s, q) := by simp [diracModeShift]
      rw [heq]; exact h2 (s' - s)
    have hL : (∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
          diracUMode hm α (conjTestFn f) (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q)) =
        ∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
          diracSectorFn false (fun s₀ q₀ => star (uSpinor hm q₀ s₀ α) * fourierOnShell hm (conjTestFn f) q₀)
            (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q) :=
      Finset.sum_congr rfl fun s' _ => congr_arg _ (h2' s')
    have hR : (∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * diracUMode hm β (conjTestFn (poincareTestAct g f)) (b, s, q)) =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β *
          diracSectorFn false (fun s' q' => star (uSpinor hm q' s' β) * fourierOnShell hm (conjTestFn (poincareTestAct g f)) q') (b, s, q) :=
      Finset.sum_congr rfl fun β _ => congr_arg _ (hu' β)
    change (∑ s' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s s' *
        diracUMode hm α (conjTestFn f) (b, s', boostSpatial hm (boost01SL2C t)⁻¹ q)) = _
    rw [hL, hR]
    cases b with
    | true =>
      change ∑ s' : Fin 2, wignerSpinHalfMat true (diracWignerRot hm (boost01SL2C t) q) s s' * 0 =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * 0
      simp only [mul_zero, Finset.sum_const_zero]
    | false =>
      change ∑ s' : Fin 2, (diracWignerRot hm (boost01SL2C t) q).1.1 s s' *
          (star (uSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α) * fourierOnShell hm (conjTestFn f) (boostSpatial hm (boost01SL2C t)⁻¹ q)) =
        ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * (star (uSpinor hm q s β) * fourierOnShell hm (conjTestFn (poincareTestAct g f)) q)
      simp_rw [← hconj_act, hf_boost (conjTestFn f) q]
      have hint := congr_arg star (uSpinor_wigner_intertwine hm (boost01SL2C t) q α s)
      simp only [star_sum, star_mul', star_star, hreal] at hint
      calc ∑ s' : Fin 2, (diracWignerRot hm (boost01SL2C t) q).1.1 s s' *
              (star (uSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α) * fourierOnShell hm (conjTestFn f) (boostSpatial hm (boost01SL2C t)⁻¹ q))
          = (∑ s' : Fin 2, star (uSpinor hm (boostSpatial hm (boost01SL2C t)⁻¹ q) s' α) *
              (diracWignerRot hm (boost01SL2C t) q).1.1 s s') * fourierOnShell hm (conjTestFn f) (boostSpatial hm (boost01SL2C t)⁻¹ q) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ β : Fin 4, star (uSpinor hm q s β) * diracSpinorMat (boost01SL2C t)⁻¹ α β) *
              fourierOnShell hm (conjTestFn f) (boostSpatial hm (boost01SL2C t)⁻¹ q) := by
            rw [← hint]; exact congr_arg (· * _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
        _ = ∑ β : Fin 4, diracSpinorMat (boost01SL2C t)⁻¹ α β * (star (uSpinor hm q s β) * fourierOnShell hm (conjTestFn f) (boostSpatial hm (boost01SL2C t)⁻¹ q)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  unfold diracWedgeSelfDualMode; rw [map_add, hv_act, hu_act, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun β _ => ?_
  rw [← smul_add]
  have hre_eq : diracSpinorMat (boost01SL2C t)⁻¹ α β = ((diracSpinorMat (boost01SL2C t)⁻¹ α β).re : ℂ) := by
    apply Complex.ext; · rfl
    · have him := congr_arg Complex.im (hreal β); simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith
  rw [hre_eq]; exact (diracWedgeRealSubspace0 hm).smul_mem _ (Submodule.subset_span ⟨β, poincareTestAct g f, hsup, rfl⟩)

lemma diracDeltaOneIt_preserves_wedgeRealSubspace {m : ℝ} (hm : 0 < m) (t : ℝ)
    {h : Lp ℂ 2 (diracModeMeasure m)} (hh : h ∈ diracWedgeRealSubspace hm) :
    diracDeltaOneIt hm t h ∈ diracWedgeRealSubspace hm := by
  have hpre : (diracWedgeRealSubspace0 hm : Set _) ⊆ (diracDeltaOneIt hm t) ⁻¹' (diracWedgeRealSubspace hm : Set _) :=
    fun x hx => Submodule.le_topologicalClosure _ (diracBoostOneParticle_preserves_wedge0 hm (-2 * Real.pi * t) hx)
  exact closure_minimal hpre
    ((diracWedgeRealSubspace0 hm).isClosed_topologicalClosure.preimage (diracDeltaOneIt hm t).continuous) hh

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
