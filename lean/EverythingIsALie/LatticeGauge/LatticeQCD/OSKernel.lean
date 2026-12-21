/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.SchurFactor

/-!
# Osterwalder–Seiler Gauge-Decoupled Determinant Kernel & Complex OS Positivity Helpers

Establishes the positive-half gauge covariance of the boundary propagator `bdryPropOp`, the
gauge-decoupled Osterwalder–Seiler determinant kernel expansion, time-reflection invariance of
`det D_W(U, κ)`, nonnegativity of `(det D_W(U, κ)).re` up to the critical hopping `|κ| ≤ 1/8`,
and the complex-valued positive-definite kernel integral lemma used for 4D Lattice QCD OS
reflection positivity.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open MeasureTheory
open scoped BigOperators Matrix

noncomputable section
section OSKernel
variable {N Lx Ly Lz T : ℕ}

/-! ### 1. Positive-Half Spatial Gauge Covariance & Gauge-Decoupled OS Kernel -/

/-- Time-independent spatial gauge action on positive-half `SU(N)` configurations. -/
def gaugePosW (k : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T) :
    PosConfigSUN4D N Lx Ly Lz T :=
  fun e => k (crossLinkOf (linkSrc4D e.1)) * u e * (k (crossLinkOf (linkDst4D e.1)))⁻¹

def posGaugeOp (k : CrossConfigSUN4D N Lx Ly Lz T) :
    Matrix (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N) ℂ :=
  fun ⟨x, α, a⟩ ⟨y, β, b⟩ => if x = y ∧ α = β then (k (crossLinkOf x.1)).1 a b else 0

lemma posWilsonDirac_gauge_covariant (k : CrossConfigSUN4D N Lx Ly Lz T)
    (u : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) :
    posWilsonDirac (gaugePosW k u) κ = posGaugeOp k * posWilsonDirac u κ * (posGaugeOp k)ᴴ := by
  let g4 : Site4D (symL4 Lx Ly Lz T) → CompactSU N := fun v => k (crossLinkOf v)
  have hU_eq : ∀ e : SU2Link4D (symL4 Lx Ly Lz T), isPosLink4D e →
      mergeConfigSUN4D (fun _ => 1) (gaugePosW k u) (fun _ => 1) e =
      suNGaugeAct4D g4 (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1)) e := fun e hp => by
    rw [merge_pos_sym _ _ _ hp, suNGaugeAct4D, merge_pos_sym _ _ _ hp]; rfl
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  have hD : (wilsonDirac (mergeConfigSUN4D (fun _ => 1) (gaugePosW k u) (fun _ => 1)) κ) (x.1, α, a) (y.1, β, b) =
      (wilsonDirac (suNGaugeAct4D g4 (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1))) κ) (x.1, α, a) (y.1, β, b) := by
    simp only [wilsonDirac, wilsonHopping, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 2; refine Finset.sum_congr rfl fun μ _ => ?_; simp only [wilsonHoppingDir]; congr 1
    · split_ifs <;> try rfl
      rw [hU_eq _ (show isPosLink4D _ from x.2)]
    · split_ifs <;> try rfl
      rw [hU_eq _ (show isPosLink4D _ from y.2)]
  change (wilsonDirac (mergeConfigSUN4D (fun _ => 1) (gaugePosW k u) (fun _ => 1)) κ) (x.1, α, a) (y.1, β, b) = _
  rw [hD, wilsonDirac_gauge_covariant, gaugeOp_conj_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posGaugeOp, posWilsonDirac, Matrix.submatrix_apply,
    posEmbed, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
    Finset.sum_eq_single_of_mem β (Finset.mem_univ _) (fun γ _ hγ => by simp [Ne.symm hγ])]
  simp only [and_self, ↓reduceIte]
  trans ∑ d : Fin N, (∑ c : Fin N, (k (crossLinkOf x.1)).1 a c *
      wilsonDirac (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1)) κ (x.1, α, c) (y.1, β, d)) * star ((k (crossLinkOf y.1)).1 b d)
  · refine Finset.sum_congr rfl fun d _ => ?_; congr 1
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
      Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [Ne.symm hγ])]; simp
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]

lemma posGaugeOp_unit (k : CrossConfigSUN4D N Lx Ly Lz T) :
    posGaugeOp k * (posGaugeOp k)ᴴ = 1 ∧ (posGaugeOp k)ᴴ * posGaugeOp k = 1 := by
  refine ⟨?_, ?_⟩ <;> ext ⟨x, α, a⟩ ⟨y, β, b⟩ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posGaugeOp, Fintype.sum_prod_type]
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
      Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [Ne.symm hγ])]
    by_cases h : y = x ∧ β = α
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (k (crossLinkOf y.1)).2.1.2 a) b
    · simp [h, show (x, α, a) ≠ (y, β, b) from fun h0 => h ⟨(congrArg Prod.fst h0).symm, (congrArg (fun p => p.2.1) h0).symm⟩]
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [hz]),
      Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [hγ])]
    by_cases h : x = y ∧ α = β
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (k (crossLinkOf x.1)).2.1.1 a) b
    · simp [h, show (x, α, a) ≠ (y, β, b) from fun h0 => h ⟨congrArg Prod.fst h0, congrArg (fun p => p.2.1) h0⟩]

private lemma crossLinkOf_linkDst_cross (e : CrossLink4D Lx Ly Lz T) : crossLinkOf (linkDst4D e.1) = e := by
  rcases e with ⟨⟨μ, ⟨v, hv⟩⟩, ⟨hμ, ht⟩⟩; dsimp only at hμ ht; subst hμ
  apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp [linkDst4D, ht]
  · simp [linkDst4D, step4D_apply_ne _ _ hρ, Function.update_of_ne hρ]

lemma bdryInj_intertwine (f : Fin 2 → Fin 4) (k : CrossConfigSUN4D N Lx Ly Lz T) :
    posGaugeOp k * bdryInj f = bdryInj f * crossGaugeMat k := by
  ext ⟨x, α, a⟩ ⟨e, σ, b⟩; simp only [Matrix.mul_apply, posGaugeOp, bdryInj, crossGaugeMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hz => by simp [Ne.symm hz]),
    Finset.sum_eq_single_of_mem α (Finset.mem_univ _) (fun γ _ hγ => by simp [Ne.symm hγ]),
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun c _ hc => by simp [hc]),
    Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun e' _ he => by simp [he]),
    Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) (fun σ' _ hσ => by simp [hσ]),
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]
  by_cases hx : x.1 = linkDst4D e.1 <;> by_cases hα : α = f σ <;> simp [hx, hα, crossLinkOf_linkDst_cross]

lemma posGaugeOp_inv (k : CrossConfigSUN4D N Lx Ly Lz T) :
    posGaugeOp (fun e => (k e)⁻¹) = (posGaugeOp k)ᴴ := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.conjTranspose_apply, posGaugeOp]
  by_cases h0 : x = y ∧ α = β
  · rcases h0 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    change (star (k (crossLinkOf x.1)).1) a b = _; exact Matrix.star_apply _ _ _
  · simp [h0, show ¬ (y = x ∧ β = α) from fun ⟨h1, h2⟩ => h0 ⟨h1.symm, h2.symm⟩]

private lemma conjTranspose_intertwine {α β : Type*} [Fintype α] [Fintype β]
    (G : Matrix α α ℂ) (J : Matrix α β ℂ) (C : Matrix β β ℂ)
    (h : Gᴴ * J = J * Cᴴ) : Jᴴ * G = C * Jᴴ := by
  have h' := congrArg Matrix.conjTranspose h
  simpa [Matrix.conjTranspose_mul] using h'

private lemma bdry_gauge_cov_generic {α β : Type*} [Fintype α] [Fintype β]
    (Jm Jp : Matrix α β ℂ) (G A : Matrix α α ℂ) (C : Matrix β β ℂ)
    (hJm : Jmᴴ * G = C * Jmᴴ) (hJp : Gᴴ * Jp = Jp * Cᴴ) :
    Jmᴴ * (G * A * Gᴴ) * Jp = C * (Jmᴴ * A * Jp) * Cᴴ := by
  calc Jmᴴ * (G * A * Gᴴ) * Jp = (Jmᴴ * G) * A * (Gᴴ * Jp) := by simp only [Matrix.mul_assoc]
    _ = (C * Jmᴴ) * A * (Jp * Cᴴ) := by rw [hJm, hJp]
    _ = C * (Jmᴴ * A * Jp) * Cᴴ := by simp only [Matrix.mul_assoc]

private lemma det_schur_gauge_shift_full {β : Type*} [Fintype β] [DecidableEq β]
    (G H WM WP : Matrix β β ℂ) (κ : ℝ)
    (hG : G * Gᴴ = 1) (hH1 : H * Hᴴ = 1) (hH2 : Hᴴ * H = 1) :
    (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • ((Gᴴ * H)ᴴ * (Gᴴ * WM * Gᴴᴴ)ᴴ * (Gᴴ * H) * (Hᴴ * WP * Hᴴᴴ))).det =
      (1 + ((2 * κ : ℂ) • WM)ᴴ * ((2 * κ : ℂ) • WP)).det := by
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact det_schur_gauge_shift_generic G H WM WP κ hG hH1 hH2

private lemma det_reflect_schur_generic {β : Type*} [Fintype β] [DecidableEq β]
    (U WP WM : Matrix β β ℂ) (κ : ℝ) :
    (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • ((Uᴴ)ᴴ * WPᴴ * Uᴴ * WM)).det =
      star (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • (Uᴴ * WMᴴ * U * WP)).det := by
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.det_conjTranspose]
  have h4k : star (((4 * κ ^ 2 : ℝ) : ℂ)) = ((4 * κ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, h4k,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h1 : ((4 * κ ^ 2 : ℝ) : ℂ) • (U * WPᴴ * Uᴴ * WM) =
      U * (((4 * κ ^ 2 : ℝ) : ℂ) • (WPᴴ * Uᴴ * WM)) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : ((4 * κ ^ 2 : ℝ) : ℂ) • (WPᴴ * Uᴴ * WM * U) =
      (((4 * κ ^ 2 : ℝ) : ℂ) • (WPᴴ * Uᴴ * WM)) * U := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, det_one_add_mul_comm, ← h2]
  congr 2; simp only [Matrix.mul_assoc]

private lemma bdryPropOp_gauge_covariant (k : CrossConfigSUN4D N Lx Ly Lz T)
    (u : PosConfigSUN4D N Lx Ly Lz T) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    bdryPropOp (gaugePosW k u) κ = crossGaugeMat k * bdryPropOp u κ * (crossGaugeMat k)ᴴ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit u hκ)
  have huk := (Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit (gaugePosW k u) hκ)
  have hinv : (posWilsonDirac (gaugePosW k u) κ)⁻¹ = posGaugeOp k * (posWilsonDirac u κ)⁻¹ * (posGaugeOp k)ᴴ := by
    have hmul : (posGaugeOp k * (posWilsonDirac u κ)⁻¹ * (posGaugeOp k)ᴴ) * posWilsonDirac (gaugePosW k u) κ = 1 := by
      rw [posWilsonDirac_gauge_covariant]
      calc _ = posGaugeOp k * (posWilsonDirac u κ)⁻¹ * ((posGaugeOp k)ᴴ * posGaugeOp k) * posWilsonDirac u κ * (posGaugeOp k)ᴴ := by simp [Matrix.mul_assoc]
        _ = posGaugeOp k * ((posWilsonDirac u κ)⁻¹ * posWilsonDirac u κ) * (posGaugeOp k)ᴴ := by rw [(posGaugeOp_unit k).2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, (posGaugeOp_unit k).1]
    calc (posWilsonDirac (gaugePosW k u) κ)⁻¹
        = ((posGaugeOp k * (posWilsonDirac u κ)⁻¹ * (posGaugeOp k)ᴴ) * posWilsonDirac (gaugePosW k u) κ) * (posWilsonDirac (gaugePosW k u) κ)⁻¹ := by rw [hmul, Matrix.one_mul]
      _ = posGaugeOp k * (posWilsonDirac u κ)⁻¹ * (posGaugeOp k)ᴴ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huk, Matrix.mul_one]
  have hJm0 : (posGaugeOp k)ᴴ * (bdryInjMinus (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) =
      bdryInjMinus * (crossGaugeMat k)ᴴ := by
    have h := bdryInj_intertwine (fun σ => σ.addNat 2) (fun e => (k e)⁻¹)
    rwa [posGaugeOp_inv, crossGaugeMat_inv] at h
  have hJm := conjTranspose_intertwine (posGaugeOp k) bdryInjMinus (crossGaugeMat k) hJm0
  have hJp : (posGaugeOp k)ᴴ * (bdryInjPlus (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) = bdryInjPlus * (crossGaugeMat k)ᴴ := by
    have h := bdryInj_intertwine (fun σ => σ.castAdd 2) (fun e => (k e)⁻¹)
    rwa [posGaugeOp_inv, crossGaugeMat_inv] at h
  simp only [bdryPropOp, hinv]
  exact bdry_gauge_cov_generic bdryInjMinus bdryInjPlus (posGaugeOp k) (posWilsonDirac u κ)⁻¹ (crossGaugeMat k) hJm hJp

/-- Osterwalder–Seiler determinant kernel feature map `Φ_p(w, κ)` indexed by `DetMinorIdx (BdryIdx ...)`. -/
def osDetFeature (w : PosConfigSUN4D N Lx Ly Lz T) (κ : ℝ) (p : DetMinorIdx (BdryIdx Lx Ly Lz T N)) : ℂ :=
  (posWilsonDirac w κ).det * detMinorFactor ((2 * κ : ℂ) • bdryPropOp w κ) p

/-- **Exact Gauge-Decoupled Osterwalder–Seiler OS Kernel Expansion of `det D_W`:**
Under the temporal gauge shift `uC = g⁻¹ h`, `uM = gaugePosW g⁻¹ wM`, `uP = gaugePosW h⁻¹ wP`,
`det D_W = ∑ p, star (osDetFeature wM κ p) * osDetFeature wP κ p` (independent of `g, h`). -/
theorem wilsonDirac_det_gauge_shift_kernel (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (wM wP : PosConfigSUN4D N Lx Ly Lz T) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e)
      (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) κ).det =
      ∑ p : DetMinorIdx (BdryIdx Lx Ly Lz T N), star (osDetFeature wM κ p) * osDetFeature wP κ p := by
  have hdet_inv : ∀ (k : CrossConfigSUN4D N Lx Ly Lz T) (w : PosConfigSUN4D N Lx Ly Lz T),
      (posWilsonDirac (gaugePosW k w) κ).det = (posWilsonDirac w κ).det := fun k w => by
    rw [posWilsonDirac_gauge_covariant, Matrix.det_mul, Matrix.det_mul]
    have h1 : (posGaugeOp k).det * (posGaugeOp k)ᴴ.det = 1 := by rw [← Matrix.det_mul, (posGaugeOp_unit k).1, Matrix.det_one]
    calc _ = ((posGaugeOp k).det * (posGaugeOp k)ᴴ.det) * (posWilsonDirac w κ).det := by ring
      _ = _ := by rw [h1, one_mul]
  have hcb : (1 + ((2 * κ : ℂ) • bdryPropOp wM κ)ᴴ * ((2 * κ : ℂ) • bdryPropOp wP κ)).det =
      ∑ p : DetMinorIdx (BdryIdx Lx Ly Lz T N),
        star (detMinorFactor ((2 * κ : ℂ) • bdryPropOp wM κ) p) *
          detMinorFactor ((2 * κ : ℂ) • bdryPropOp wP κ) p := by
    refine (det_one_add_conjTranspose_mul_eq_sum ((2 * κ : ℂ) • bdryPropOp wM κ) ((2 * κ : ℂ) • bdryPropOp wP κ)).trans ?_
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl
  rw [wilsonDirac_det_schur_factorization _ _ _ hκ, hdet_inv, hdet_inv,
    bdryPropOp_gauge_covariant _ _ hκ, bdryPropOp_gauge_covariant _ _ hκ,
    crossGaugeMat_mul, crossGaugeMat_inv, crossGaugeMat_inv,
    det_schur_gauge_shift_full (crossGaugeMat g) (crossGaugeMat h) (bdryPropOp wM κ) (bdryPropOp wP κ) κ
      (crossGaugeMat_unit g).1 (crossGaugeMat_unit h).1 (crossGaugeMat_unit h).2,
    hcb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp only [osDetFeature, star_mul']; ring

theorem continuous_osDetFeature {κ : ℝ} (hκ : |κ| < 1 / 8) (p : DetMinorIdx (BdryIdx Lx Ly Lz T N)) :
    Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => osDetFeature w κ p) := by
  have hmerge_pos : Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D (fun _ => 1) w (fun _ => 1)) :=
    continuous_pi fun e => by
      unfold mergeConfigSUN4D; split_ifs
      · exact continuous_const
      · exact continuous_apply _
      · exact continuous_const
      · exact continuous_const
  have hentryA : ∀ i j, Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => posWilsonDirac w κ i j) := fun i j =>
    (continuous_wilsonDirac_entry κ (posEmbed i) (posEmbed j)).comp hmerge_pos
  have hdetA : Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => (posWilsonDirac w κ).det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun i _ => hentryA (σ i) i)
  have hinvA : ∀ i j, Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => (posWilsonDirac w κ)⁻¹ i j) := fun i j => by
    have heq : ∀ w, (posWilsonDirac w κ)⁻¹ i j = (posWilsonDirac w κ).det⁻¹ * (posWilsonDirac w κ).adjugate i j := fun w => by
      rw [Matrix.inv_def]; simp [Matrix.smul_apply]
    simp_rw [heq]; refine Continuous.mul (hdetA.inv₀ fun w =>
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (posWilsonDirac_isUnit w hκ))) ?_
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun k _ => by
      by_cases hk : σ k = j
      · simp [Matrix.updateRow_apply, hk]; exact continuous_const
      · simp [Matrix.updateRow_apply, hk]; exact hentryA (σ k) k)
  have hW : ∀ a b, Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => ((2 * κ : ℂ) • bdryPropOp w κ) a b) := fun a b => by
    simp only [bdryPropOp, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hinvA j i)).mul continuous_const)
  refine hdetA.mul (continuous_const.mul ?_)
  simp_rw [Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.smul
    (continuous_finsetProd _ fun k _ => hW (p.2 (σ k)) k.1)

/-! ### 2. Time-Reflection Invariance & Nonnegativity of `det D_W` at `|κ| ≤ 1/8` -/

/-- Time-reflection invariance `det D_W(Θ U, κ) = det D_W(U, κ)` for all `|κ| < 1/8`. -/
theorem wilsonDirac_det_reflect (U : SUNConfig4D N (symL4 Lx Ly Lz T)) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (wilsonDirac (reflectConfigSUN4D U) κ).det = (wilsonDirac U κ).det := by
  let uC : CrossConfigSUN4D N Lx Ly Lz T := fun e => U e.1
  let uP : PosConfigSUN4D N Lx Ly Lz T := fun e => U e.1
  let uM : PosConfigSUN4D N Lx Ly Lz T := fun e => if e.1.1 = 3 then (U (reflectLink4D e.1))⁻¹ else U (reflectLink4D e.1)
  have hU : U = mergeConfigSUN4D uC uP uM := by
    funext e; by_cases hc : isCrossLink4D e
    · rw [merge_cross_sym _ _ _ hc]
    · by_cases hp : isPosLink4D e
      · rw [merge_pos_sym _ _ _ hp]
      · have hn := isNegOfNot_sym hc hp
        rw [merge_neg_sym _ _ _ hn]; simp only [uM, reflectLink4D_fst_sym, reflectLink4D_invol]
        split_ifs <;> simp
  rw [hU, reflect_merge_sym]
  have hstar : (wilsonDirac (mergeConfigSUN4D (fun e => (uC e)⁻¹) uM uP) κ).det =
      star (wilsonDirac (mergeConfigSUN4D uC uP uM) κ).det := by
    rw [wilsonDirac_det_schur_factorization _ _ _ hκ, wilsonDirac_det_schur_factorization _ _ _ hκ,
      star_mul, star_mul, star_star, mul_comm _ ((posWilsonDirac uM κ).det * star (posWilsonDirac uP κ).det), crossGaugeMat_inv]
    exact congrArg ((posWilsonDirac uM κ).det * star (posWilsonDirac uP κ).det * ·)
      (det_reflect_schur_generic (crossGaugeMat uC) (bdryPropOp uP κ) (bdryPropOp uM κ) κ)
  rw [hstar]
  apply Complex.ext
  · simp
  · simp [wilsonDirac_det_im_eq_zero]

/-- Continuity of `κ ↦ (wilsonDirac U κ).det` and nonnegativity `0 ≤ (det D_W(U, κ)).re` on `|κ| ≤ 1/8`. -/
theorem continuous_wilsonDirac_det_kappa {L : Fin 4 → ℕ} (U : SUNConfig4D N L) :
    Continuous (fun κ : ℝ => (wilsonDirac U κ).det) := by
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun i _ => ?_)
  simp only [wilsonDirac, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)

theorem wilsonDirac_det_re_nonneg_le_eighth {L : Fin 4 → ℕ} (U : SUNConfig4D N L)
    {κ : ℝ} (hκ : |κ| ≤ 1 / 8) : 0 ≤ (wilsonDirac U κ).det.re := by
  let κn : ℕ → ℝ := fun n => κ * (1 - 1 / ((n : ℝ) + 2))
  have hlt : ∀ n : ℕ, |κn n| < 1 / 8 := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfac1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hpos]; linarith
    have hfac2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hpos]
    rw [abs_mul, abs_of_pos hfac1]
    by_cases h0 : |κ| = 0
    · rw [h0, zero_mul]; norm_num
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_right (lt_of_le_of_ne (abs_nonneg κ) (Ne.symm h0)) hfac2) hκ
  have htend : Filter.Tendsto κn Filter.atTop (nhds κ) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [κn] using Filter.Tendsto.const_mul κ ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  have htend_re := ((Complex.continuous_re.comp (continuous_wilsonDirac_det_kappa U)).continuousAt.tendsto).comp htend
  exact ge_of_tendsto htend_re (Filter.Eventually.of_forall fun n => (wilsonDirac_det_re_pos U (hlt n)).le)

/-! ### 3. Complex Positive-Definite Kernel & Power Expansion Helpers -/

theorem complex_hermitian_sum_pow {P : Type*} [Fintype P] (a b : P → ℂ) (k : ℕ) :
    (∑ p : P, star (a p) * b p) ^ k =
      ∑ q : Fin k → P, star (∏ j : Fin k, a (q j)) * (∏ j : Fin k, b (q j)) := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib, star_prod]

theorem exp_inner_pos_def_complex_sum {Ω ι P : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Fintype ι] [Fintype P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 ≤ β)
    {Φ : P → Ω → ℂ} (hΦ : ∀ p, Continuous (Φ p))
    {Ψ : Ω → ι → ℝ} (hΨ : ∀ i, Continuous fun w => Ψ w i) (hΨ_bound : ∀ w i, |Ψ w i| ≤ 1) :
    0 ≤ ∫ wM, ∫ wP, (∑ p : P, star (Φ p wM) * Φ p wP).re *
      Real.exp (β * ∑ i : ι, Ψ wM i * Ψ wP i) ∂μ ∂μ := by
  let K : Ω → Ω → ℝ := fun wM wP => Real.exp (β * ∑ i : ι, Ψ wM i * Ψ wP i)
  have hKc : Continuous (fun t : Ω × Ω => K t.1 t.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hΨ i).comp continuous_fst).mul ((hΨ i).comp continuous_snd)))
  have hre : ∀ wM wP, (∑ p : P, star (Φ p wM) * Φ p wP).re * K wM wP =
      ∑ p : P, ((Φ p wM).re * (Φ p wP).re * K wM wP + (Φ p wM).im * (Φ p wP).im * K wM wP) := fun wM wP => by
    rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  change 0 ≤ ∫ wM, ∫ wP, (∑ p : P, star (Φ p wM) * Φ p wP).re * K wM wP ∂μ ∂μ
  simp_rw [hre]
  have hint_term : ∀ (p : P) (wM : Ω), Integrable (fun wP => (Φ p wM).re * (Φ p wP).re * K wM wP +
      (Φ p wM).im * (Φ p wP).im * K wM wP) μ := fun p wM =>
    integrable_of_continuous_compact
      (((continuous_const.mul (Complex.continuous_re.comp (hΦ p))).mul (hKc.comp (continuous_const.prodMk continuous_id))).add
       ((continuous_const.mul (Complex.continuous_im.comp (hΦ p))).mul (hKc.comp (continuous_const.prodMk continuous_id))))
  have hint_outer : ∀ p : P, Integrable (fun wM => ∫ wP, ((Φ p wM).re * (Φ p wP).re * K wM wP +
      (Φ p wM).im * (Φ p wP).im * K wM wP) ∂μ) μ := fun p => by
    have hprod : Continuous (fun t : Ω × Ω => (Φ p t.1).re * (Φ p t.2).re * K t.1 t.2 +
        (Φ p t.1).im * (Φ p t.2).im * K t.1 t.2) :=
      ((((Complex.continuous_re.comp (hΦ p)).comp continuous_fst).mul ((Complex.continuous_re.comp (hΦ p)).comp continuous_snd)).mul hKc).add
      ((((Complex.continuous_im.comp (hΦ p)).comp continuous_fst).mul ((Complex.continuous_im.comp (hΦ p)).comp continuous_snd)).mul hKc)
    exact (integrable_of_continuous_compact (μ := μ.prod μ) hprod).integral_prod_left
  simp_rw [integral_finsetSum _ fun p _ => hint_term p _]
  rw [integral_finsetSum _ fun p _ => hint_outer p]
  refine Finset.sum_nonneg fun p _ => ?_
  have hre_int : ∀ wM, Integrable (fun wP => (Φ p wM).re * (Φ p wP).re * K wM wP) μ := fun wM =>
    integrable_of_continuous_compact ((continuous_const.mul (Complex.continuous_re.comp (hΦ p))).mul
      (hKc.comp (continuous_const.prodMk continuous_id)))
  have him_int : ∀ wM, Integrable (fun wP => (Φ p wM).im * (Φ p wP).im * K wM wP) μ := fun wM =>
    integrable_of_continuous_compact ((continuous_const.mul (Complex.continuous_im.comp (hΦ p))).mul
      (hKc.comp (continuous_const.prodMk continuous_id)))
  have hre_out : Integrable (fun wM => ∫ wP, (Φ p wM).re * (Φ p wP).re * K wM wP ∂μ) μ :=
    (integrable_of_continuous_compact (μ := μ.prod μ)
      ((((Complex.continuous_re.comp (hΦ p)).comp continuous_fst).mul
        ((Complex.continuous_re.comp (hΦ p)).comp continuous_snd)).mul hKc)).integral_prod_left
  have him_out : Integrable (fun wM => ∫ wP, (Φ p wM).im * (Φ p wP).im * K wM wP ∂μ) μ :=
    (integrable_of_continuous_compact (μ := μ.prod μ)
      ((((Complex.continuous_im.comp (hΦ p)).comp continuous_fst).mul
        ((Complex.continuous_im.comp (hΦ p)).comp continuous_snd)).mul hKc)).integral_prod_left
  simp_rw [integral_add (hre_int _) (him_int _)]
  rw [integral_add hre_out him_out]
  exact add_nonneg
    (exp_inner_pos_def_integral hβ (Complex.continuous_re.comp (hΦ p)) hΨ hΨ_bound)
    (exp_inner_pos_def_integral hβ (Complex.continuous_im.comp (hΦ p)) hΨ hΨ_bound)

end OSKernel
end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
