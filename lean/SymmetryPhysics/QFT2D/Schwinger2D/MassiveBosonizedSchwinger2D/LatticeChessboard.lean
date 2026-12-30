/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.AbstractChessboard1D

/-!
# Bond-Midpoint Reflection Positivity on the 2D Periodic Lattice

Proves real Gaussian bond decoupling (`exp_neg_half_sq_sub_eq_gaussian`) and half-lattice
bond-midpoint reflection positivity (`latCosine_half_rp`) on `Lat2D (2 * h)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- **Real Gaussian Bond Decoupling:** for `κ ≥ 0` and `u, v ∈ ℝ`,
`exp(-(κ/2)(u - v)²) = (1/√(2π)) ∫ exp(-t²/2) * exp(-κ u² + √κ t u) * exp(-κ v² + √κ t v) dt`. -/
theorem exp_neg_half_sq_sub_eq_gaussian {κ : ℝ} (hκ : 0 ≤ κ) (u v : ℝ) :
    Real.exp (-(κ / 2) * (u - v) ^ 2) =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) *
          Real.exp (-κ * u ^ 2 + Real.sqrt κ * t * u) *
          Real.exp (-κ * v ^ 2 + Real.sqrt κ * t * v) := by
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
  have hpt : ∀ t : ℝ,
      Real.exp (-(t ^ 2) / 2) * Real.exp (-κ * u ^ 2 + Real.sqrt κ * t * u) *
        Real.exp (-κ * v ^ 2 + Real.sqrt κ * t * v) =
      Real.exp (-(κ / 2) * (u - v) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * (t - Real.sqrt κ * (u + v)) ^ 2) := fun t => by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    have h1 : (t - Real.sqrt κ * (u + v)) ^ 2 = t ^ 2 - 2 * Real.sqrt κ * t * (u + v) + κ * (u + v) ^ 2 := by
      calc (t - Real.sqrt κ * (u + v)) ^ 2
          = t ^ 2 - 2 * Real.sqrt κ * t * (u + v) + (Real.sqrt κ) ^ 2 * (u + v) ^ 2 := by ring
        _ = t ^ 2 - 2 * Real.sqrt κ * t * (u + v) + κ * (u + v) ^ 2 := by rw [hsq]
    linarith
  simp_rw [hpt, integral_const_mul]
  rw [integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) (Real.sqrt κ * (u + v))]
  have hgauss : ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) = Real.sqrt (2 * Real.pi) := by
    have hg := integral_gaussian (1 / 2 : ℝ)
    simpa [div_eq_mul_inv, mul_comm, Real.sqrt_mul] using hg
  rw [hgauss]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpos]

/-- Left-half index set of `Lat2D (2 * h)`. -/
abbrev LatHalfIdx (h : ℕ) := {x : Lat2D (2 * h) // x.1.1 < h}

/-- Extract the left half `φ_L : LatHalfIdx h → ℝ` of a field `φ : LatField (2 * h)`. -/
def leftHalfField {h : ℕ} (φ : LatField (2 * h)) : LatHalfIdx h → ℝ := fun x => φ x.1

/-- Extract the horizontally mirrored right half `(Θ φ_R) : LatHalfIdx h → ℝ` of `φ : LatField (2 * h)`. -/
def mirRightHalfField {h : ℕ} (φ : LatField (2 * h)) : LatHalfIdx h → ℝ :=
  fun x => φ (⟨2 * h - 1 - x.1.1.1, by omega⟩, x.1.2)

/-- Product of `lintegral`s over a finite index type `ι`. -/
private lemma lintegral_fintype_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ t : ι → ℝ, ∏ i : ι, g i (t i) = ∏ i : ι, ∫⁻ s : ℝ, g i s := by
  classical
  have hfin : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ t : Fin n → ℝ, ∏ i : Fin n, f i (t i) = ∏ i : Fin n, ∫⁻ s : ℝ, f i s := by
    intro n; induction n with
    | zero => intro f _; simp [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl]
    | succ n ih =>
      intro f hf
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hrew : (fun p : ℝ × (Fin n → ℝ) => ∏ i : Fin (n + 1), f i (e.symm p i)) =
          fun p => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := funext fun ⟨s, v⟩ => by
        rw [Fin.prod_univ_succ]; simp [e]
      rw [hrew, lintegral_prod_mul (f := f 0) (g := fun v : Fin n → ℝ => ∏ j : Fin n, f j.succ (v j))
        (hf 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun (j : Fin n) _ => (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
        ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]
  let eqv := Fintype.equivFin ι
  let E : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqv
  have hmp : MeasurePreserving E volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqv
  rw [← hmp.symm.lintegral_comp_emb E.symm.measurableEmbedding]
  have hrew : (fun t : Fin (Fintype.card ι) → ℝ => ∏ i : ι, g i (E.symm t i)) =
      fun t => ∏ j : Fin (Fintype.card ι), g (eqv.symm j) (t j) := funext fun t =>
    Fintype.prod_equiv eqv _ _ fun i => by simp [E, MeasurableEquiv.piCongrLeft]
  rw [hrew, hfin _ _ fun j => hg (eqv.symm j)]
  exact (Fintype.prod_equiv eqv (fun i => ∫⁻ s : ℝ, g i s) (fun j => ∫⁻ s : ℝ, g (eqv.symm j) s)
    fun i => by simp).symm

/-- Elementary `ENNReal` Cauchy-Schwarz inequality `(∫⁻ a * b)² ≤ (∫⁻ a²) * (∫⁻ b²)`. -/
private lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, (a x) ^ 2 ∂μ) * (∫⁻ x, (b x) ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq ha.aemeasurable hb.aemeasurable
  have hpow := pow_le_pow_left' hcs 2
  rw [mul_pow] at hpow
  refine hpow.trans_eq ?_
  have hsq : ∀ f : α → ℝ≥0∞, ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 = ∫⁻ x, (f x) ^ 2 ∂μ := fun f => by
    rw [← ENNReal.rpow_natCast ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) 2, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    exact lintegral_congr fun x => by rw [← ENNReal.rpow_natCast (f x) 2]; norm_num
  rw [hsq a, hsq b]

/-- Boundary site of `LatHalfIdx h` along the two vertical cuts (`true` = col `0`, `false` = col `h - 1`). -/
private def latHalfBdSite {h : ℕ} (hh : 1 ≤ h) (b : Bool) (j : Fin (2 * h)) : LatHalfIdx h :=
  if b then ⟨(⟨0, by omega⟩, j), by dsimp; omega⟩ else ⟨(⟨h - 1, by omega⟩, j), by dsimp; omega⟩

/-- Half-lattice action `S_half(ψ)` including the diagonal boundary mass `+ κ ∑ bd²`. -/
private def latHalfAction {h : ℕ} (hh : 1 ≤ h) (κ m_γ μ β θ : ℝ) (ψ : LatHalfIdx h → ℝ) : ℝ :=
  (κ / 2) * (∑ j : Fin (2 * h), ∑ i : Fin (h - 1),
      (ψ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2) +
  (κ / 2) * (∑ x : LatHalfIdx h, (ψ ⟨(x.1.1, finSuccMod x.1.2), x.2⟩ - ψ x) ^ 2) +
  (∑ x : LatHalfIdx h, cosineSitePot m_γ μ β θ (ψ x)) +
  κ * ∑ b : Bool × Fin (2 * h), (ψ (latHalfBdSite hh b.1 b.2)) ^ 2

/-- Half-lattice Boltzmann kernel with auxiliary boundary Gaussian field `t : Bool × Fin (2 * h) → ℝ`. -/
private def latHalfKernel {h : ℕ} (hh : 1 ≤ h) (κ m_γ μ β θ : ℝ)
    (t : Bool × Fin (2 * h) → ℝ) (ψ : LatHalfIdx h → ℝ) : ℝ :=
  Real.exp (-latHalfAction hh κ m_γ μ β θ ψ +
    ∑ b : Bool × Fin (2 * h), Real.sqrt κ * t b * ψ (latHalfBdSite hh b.1 b.2))

/-- Combine left-half and mirrored right-half fields into a full field on `Lat2D (2 * h)`. -/
private def joinHalfFields {h : ℕ} (ψ₁ ψ₂ : LatHalfIdx h → ℝ) : LatField (2 * h) := fun x =>
  if hx : x.1.1 < h then ψ₁ ⟨x, hx⟩ else ψ₂ ⟨(⟨2 * h - 1 - x.1.1, by omega⟩, x.2), by dsimp; omega⟩

/-- Measure-preserving measurable equivalence `LatField (2 * h) ≃ᵐ (LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ)`. -/
private def latHalfEquiv (h : ℕ) : LatField (2 * h) ≃ᵐ (LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ) where
  toFun := fun φ => (leftHalfField φ, mirRightHalfField φ)
  invFun := fun p => joinHalfFields p.1 p.2
  left_inv := fun φ => funext fun ⟨x1, x2⟩ => by
    dsimp [joinHalfFields, leftHalfField, mirRightHalfField]
    split_ifs with hx
    · rfl
    · congr 1; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega
  right_inv := fun ⟨ψ₁, ψ₂⟩ => Prod.ext
    (funext fun x => by dsimp [joinHalfFields, leftHalfField]; exact dif_pos x.2)
    (funext fun x => by
      dsimp [joinHalfFields, mirRightHalfField]
      rw [dif_neg (by omega)]
      congr 1; apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega)
  measurable_toFun :=
    (measurable_pi_lambda _ fun x => measurable_pi_apply x.1).prodMk
      (measurable_pi_lambda _ fun x => measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun x => by
    dsimp [joinHalfFields]; split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma measurePreserving_latHalfEquiv (h : ℕ) :
    MeasurePreserving (latHalfEquiv h) (volume : Measure (LatField (2 * h)))
      ((volume : Measure (LatHalfIdx h → ℝ)).prod (volume : Measure (LatHalfIdx h → ℝ))) := by
  let RIdx := {x : Lat2D (2 * h) // ¬ x.1.1 < h}
  let sp : LatField (2 * h) ≃ᵐ (LatHalfIdx h → ℝ) × (RIdx → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D (2 * h) => ℝ) (fun x : Lat2D (2 * h) => x.1.1 < h)
  let mirIdx : LatHalfIdx h ≃ RIdx :=
    { toFun := fun ⟨x, hx⟩ => ⟨(⟨2 * h - 1 - x.1.1, by omega⟩, x.2), by dsimp; omega⟩
      invFun := fun ⟨x, hx⟩ => ⟨(⟨2 * h - 1 - x.1.1, by omega⟩, x.2), by dsimp; omega⟩
      left_inv := fun ⟨⟨x1, x2⟩, _⟩ => by apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega
      right_inv := fun ⟨⟨x1, x2⟩, _⟩ => by apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega }
  let mirField : (RIdx → ℝ) ≃ᵐ (LatHalfIdx h → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) mirIdx.symm
  have hmp_sp : MeasurePreserving sp (volume : Measure (LatField (2 * h)))
      ((volume : Measure (LatHalfIdx h → ℝ)).prod (volume : Measure (RIdx → ℝ))) := by
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Lat2D (2 * h) => ℝ) (fun x : Lat2D (2 * h) => x.1.1 < h)
    · rfl
    · exact (Measure.volume_eq_prod (LatHalfIdx h → ℝ) (RIdx → ℝ)).symm
  have hmp_mir : MeasurePreserving mirField (volume : Measure (RIdx → ℝ)) (volume : Measure (LatHalfIdx h → ℝ)) :=
    MeasureTheory.volume_measurePreserving_piCongrLeft _ _
  have hmp_comp : MeasurePreserving (sp.trans ((MeasurableEquiv.refl _).prodCongr mirField)) volume (volume.prod volume) :=
    ((MeasurePreserving.id _).prod hmp_mir).comp hmp_sp
  have hfun : (latHalfEquiv h : LatField (2 * h) → (LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ)) =
      (sp.trans ((MeasurableEquiv.refl _).prodCongr mirField)) := funext fun φ => by
    apply Prod.ext
    · rfl
    · funext x
      change mirRightHalfField φ x = (Equiv.piCongrLeft (fun _ => ℝ) mirIdx.symm (fun y : RIdx => φ y.1)) x
      rw [show x = mirIdx.symm (mirIdx x) from (mirIdx.symm_apply_apply x).symm, Equiv.piCongrLeft_apply]
      simp [mirRightHalfField, mirIdx]
  rw [hfun]; exact hmp_comp

/-- Exact decomposition of `latCosineAction (joinHalfFields ψ₁ ψ₂)` across the vertical cut. -/
private lemma latCosineAction_joinHalfFields {h : ℕ} (hh : 1 ≤ h) (κ m_γ μ β θ : ℝ)
    (ψ₁ ψ₂ : LatHalfIdx h → ℝ) :
    latCosineAction κ m_γ μ β θ (joinHalfFields ψ₁ ψ₂) =
      (latHalfAction hh κ m_γ μ β θ ψ₁ - κ * ∑ b : Bool × Fin (2 * h), (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) +
      (latHalfAction hh κ m_γ μ β θ ψ₂ - κ * ∑ b : Bool × Fin (2 * h), (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) +
      (κ / 2) * ∑ b : Bool × Fin (2 * h), (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 := by
  let φ := joinHalfFields ψ₁ ψ₂
  have hφL : ∀ x : LatHalfIdx h, φ x.1 = ψ₁ x := fun x => dif_pos x.2
  have hφR : ∀ x : LatHalfIdx h, φ (⟨2 * h - 1 - x.1.1.1, by omega⟩, x.1.2) = ψ₂ x := fun x => by
    dsimp [φ, joinHalfFields]; rw [dif_neg (by omega)]
    congr 1; apply Subtype.ext; apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega
  have hsum_LR : ∀ g : Lat2D (2 * h) → ℝ,
      ∑ x : Lat2D (2 * h), g x =
        (∑ x : LatHalfIdx h, g x.1) + ∑ x : LatHalfIdx h, g (⟨2 * h - 1 - x.1.1.1, by omega⟩, x.1.2) := fun g => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Lat2D (2 * h) => x.1.1 < h)]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter (fun x : Lat2D (2 * h) => x.1.1 < h))
        (p := fun x : Lat2D (2 * h) => x.1.1 < h) (fun x => by simp) g
    · refine (Finset.sum_bij (fun (x : LatHalfIdx h) _ => ((⟨2 * h - 1 - x.1.1.1, by omega⟩, x.1.2) : Lat2D (2 * h)))
        (fun x _ => by have hx := x.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun x₁ _ x₂ _ heq => by
          have h1 := congrArg (fun p : Lat2D (2 * h) => p.1.1) heq
          have h2 := congrArg Prod.snd heq; have hx1 := x₁.2; have hx2 := x₂.2; dsimp at h1 h2
          exact Subtype.ext (Prod.ext (Fin.ext (by omega)) h2))
        (fun y hy => by
          have hge := (Finset.mem_filter.mp hy).2; have hy2 := y.1.2
          exact ⟨⟨(⟨2 * h - 1 - y.1.1, by omega⟩, y.2), by dsimp; omega⟩, Finset.mem_univ _, by
            apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega⟩)
        (fun _ _ => rfl)).symm
  have hsite : ∑ x : Lat2D (2 * h), cosineSitePot m_γ μ β θ (φ x) =
      (∑ x : LatHalfIdx h, cosineSitePot m_γ μ β θ (ψ₁ x)) +
      (∑ x : LatHalfIdx h, cosineSitePot m_γ μ β θ (ψ₂ x)) := by
    rw [hsum_LR]; congr 1
    · exact Finset.sum_congr rfl fun x _ => by rw [hφL]
    · exact Finset.sum_congr rfl fun x _ => by rw [hφR]
  have hvert : ∑ x : Lat2D (2 * h), (φ (x.1, finSuccMod x.2) - φ x) ^ 2 =
      (∑ x : LatHalfIdx h, (ψ₁ ⟨(x.1.1, finSuccMod x.1.2), x.2⟩ - ψ₁ x) ^ 2) +
      (∑ x : LatHalfIdx h, (ψ₂ ⟨(x.1.1, finSuccMod x.1.2), x.2⟩ - ψ₂ x) ^ 2) := by
    rw [hsum_LR]; congr 1
    · exact Finset.sum_congr rfl fun x _ => by rw [← hφL ⟨(x.1.1, finSuccMod x.1.2), x.2⟩, ← hφL x]
    · exact Finset.sum_congr rfl fun x _ => by
        rw [← hφR ⟨(x.1.1, finSuccMod x.1.2), x.2⟩, ← hφR x]
  have hhoriz : ∑ x : Lat2D (2 * h), (φ (finSuccMod x.1, x.2) - φ x) ^ 2 =
      (∑ j : Fin (2 * h), ∑ i : Fin (h - 1),
        (ψ₁ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ₁ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2) +
      (∑ j : Fin (2 * h), ∑ i : Fin (h - 1),
        (ψ₂ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ₂ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2) +
      ∑ b : Bool × Fin (2 * h), (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 := by
    have hbd_sum : ∑ b : Bool × Fin (2 * h), (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 =
        ∑ j : Fin (2 * h), ((ψ₁ (latHalfBdSite hh false j) - ψ₂ (latHalfBdSite hh false j)) ^ 2 +
          (ψ₁ (latHalfBdSite hh true j) - ψ₂ (latHalfBdSite hh true j)) ^ 2) := by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_bool, add_comm]
    rw [Fintype.sum_prod_type_right, hbd_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let i_mid : Fin (2 * h) := ⟨h - 1, by omega⟩
    let i_end : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
    have hne_me : i_mid ≠ i_end := fun heq => by have := congrArg Fin.val heq; dsimp [i_mid, i_end] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_mid),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_me.symm, Finset.mem_univ i_end⟩)]
    have hmid_val : (φ (finSuccMod i_mid, j) - φ (i_mid, j)) ^ 2 =
        (ψ₁ (latHalfBdSite hh false j) - ψ₂ (latHalfBdSite hh false j)) ^ 2 := by
      have h1 : φ (i_mid, j) = ψ₁ (latHalfBdSite hh false j) := hφL (latHalfBdSite hh false j)
      have h2 : φ (finSuccMod i_mid, j) = ψ₂ (latHalfBdSite hh false j) := by
        have hp : (finSuccMod i_mid, j) = (⟨2 * h - 1 - (latHalfBdSite hh false j).1.1.1, by omega⟩, j) := by
          apply Prod.ext <;> [apply Fin.ext; rfl]
          dsimp [finSuccMod, i_mid, latHalfBdSite]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hp]; exact hφR (latHalfBdSite hh false j)
      rw [h1, h2]; ring
    have hend_val : (φ (finSuccMod i_end, j) - φ (i_end, j)) ^ 2 =
        (ψ₁ (latHalfBdSite hh true j) - ψ₂ (latHalfBdSite hh true j)) ^ 2 := by
      have h1 : φ (finSuccMod i_end, j) = ψ₁ (latHalfBdSite hh true j) := by
        have hp : (finSuccMod i_end, j) = (latHalfBdSite hh true j).1 := by
          apply Prod.ext <;> [apply Fin.ext; rfl]
          dsimp [finSuccMod, i_end, latHalfBdSite]; rw [show 2 * h - 1 + 1 = 2 * h by omega, Nat.mod_self]
        rw [hp]; exact hφL (latHalfBdSite hh true j)
      have h2 : φ (i_end, j) = ψ₂ (latHalfBdSite hh true j) := by
        have hp : (i_end, j) = (⟨2 * h - 1 - (latHalfBdSite hh true j).1.1.1, by omega⟩, j) := by
          apply Prod.ext <;> [apply Fin.ext; rfl]; simp [i_end, latHalfBdSite]
        rw [hp]; exact hφR (latHalfBdSite hh true j)
      rw [h1, h2]
    rw [hmid_val, hend_val]
    let rest := (Finset.univ.erase i_mid).erase i_end
    rw [← Finset.sum_filter_add_sum_filter_not rest (fun i : Fin (2 * h) => i.1 < h)]
    have hL_int : ∑ i ∈ rest.filter (fun i : Fin (2 * h) => i.1 < h), (φ (finSuccMod i, j) - φ (i, j)) ^ 2 =
        ∑ i : Fin (h - 1), (ψ₁ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ₁ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2 :=
      Finset.sum_bij (fun i hi => ⟨i.1, by
          have hf := Finset.mem_filter.mp hi
          have hne : i.1 ≠ h - 1 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp hf.1).2).1 (Fin.ext h0)
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [i_end] at this; omega,
           Finset.mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [i_mid] at this; omega,
             Finset.mem_univ _⟩⟩, by dsimp; omega⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hf := Finset.mem_filter.mp hi
          have hne : i.1 ≠ h - 1 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp hf.1).2).1 (Fin.ext h0)
          have h1 : (finSuccMod i, j) = (⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ : LatHalfIdx h).1 := by
            apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [finSuccMod]; rw [Nat.mod_eq_of_lt (by omega)]
          have hφ1 : φ (finSuccMod i, j) = ψ₁ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ := by
            rw [h1]; exact hφL _
          have hφ2 : φ (i, j) = ψ₁ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩ :=
            hφL ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩
          rw [hφ1, hφ2])
    have hR_int : ∑ i ∈ rest.filter (fun i : Fin (2 * h) => ¬ i.1 < h), (φ (finSuccMod i, j) - φ (i, j)) ^ 2 =
        ∑ i : Fin (h - 1), (ψ₂ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ₂ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2 :=
      Finset.sum_bij (fun i hi => ⟨2 * h - 2 - i.1, by
          have hf := Finset.mem_filter.mp hi
          have hne : i.1 ≠ 2 * h - 1 := fun h0 => (Finset.mem_erase.mp hf.1).1 (Fin.ext h0)
          have := i.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have hv := congrArg Fin.val heq; simp only at hv
          have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
          have he1 : i₁.1 ≠ 2 * h - 1 := fun h0 => (Finset.mem_erase.mp (Finset.mem_filter.mp hi₁).1).1 (Fin.ext h0)
          have he2 : i₂.1 ≠ 2 * h - 1 := fun h0 => (Finset.mem_erase.mp (Finset.mem_filter.mp hi₂).1).1 (Fin.ext h0)
          have := i₁.2; have := i₂.2; apply Fin.ext; omega)
        (fun k _ => ⟨⟨2 * h - 2 - k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [i_end] at this; omega,
           Finset.mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [i_mid] at this; omega,
             Finset.mem_univ _⟩⟩, by dsimp; omega⟩, by apply Fin.ext; dsimp; omega⟩)
        (fun i hi => by
          have hf := Finset.mem_filter.mp hi
          have hne : i.1 ≠ 2 * h - 1 := fun h0 => (Finset.mem_erase.mp hf.1).1 (Fin.ext h0)
          have hi2 := i.2; have hge : h ≤ i.1 := by omega
          have h1 : (finSuccMod i, j) = (⟨2 * h - 1 - (⟨(⟨2 * h - 2 - i.1, by omega⟩, j), by dsimp; omega⟩ : LatHalfIdx h).1.1.1, by omega⟩, j) := by
            apply Prod.ext <;> [apply Fin.ext; rfl]
            dsimp [finSuccMod]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : (i, j) = (⟨2 * h - 1 - (⟨(⟨2 * h - 2 - i.1 + 1, by omega⟩, j), by dsimp; omega⟩ : LatHalfIdx h).1.1.1, by omega⟩, j) := by
            apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp; omega
          rw [h1, h2, hφR, hφR]; ring)
    rw [hL_int, hR_int]; ring
  unfold latCosineAction latKinAction latHalfAction
  rw [Finset.sum_add_distrib, hhoriz, hvert, hsite]; ring

/-- Gaussian-decoupled `ENNReal` representation of `latCosineWeight (joinHalfFields ψ₁ ψ₂)`. -/
private lemma latHalfWeight_enn {h : ℕ} (hh : 1 ≤ h) {κ : ℝ} (hκ : 0 ≤ κ)
    (m_γ μ β θ : ℝ) (ψ₁ ψ₂ : LatHalfIdx h → ℝ) :
    ENNReal.ofReal (latCosineWeight κ m_γ μ β θ (joinHalfFields ψ₁ ψ₂)) =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card (Bool × Fin (2 * h))) *
        ∫⁻ t : (Bool × Fin (2 * h)) → ℝ, ENNReal.ofReal ((∏ b : Bool × Fin (2 * h), Real.exp (-(t b) ^ 2 / 2)) *
          latHalfKernel hh κ m_γ μ β θ t ψ₁ * latHalfKernel hh κ m_γ μ β θ t ψ₂) := by
  let BIdx := Bool × Fin (2 * h)
  have h1 : latCosineWeight κ m_γ μ β θ (joinHalfFields ψ₁ ψ₂) =
      Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₁ + κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) *
      Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₂ + κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) *
      ∏ b : BIdx, Real.exp (-(κ / 2) * (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) := by
    unfold latCosineWeight
    rw [latCosineAction_joinHalfFields hh κ m_γ μ β θ ψ₁ ψ₂, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Finset.mul_sum]
    congr 1; ring
  let gB : BIdx → ℝ → ℝ≥0∞ := fun b s => ENNReal.ofReal (Real.exp (-(s ^ 2) / 2) *
    Real.exp (-κ * (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₁ (latHalfBdSite hh b.1 b.2)) *
    Real.exp (-κ * (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₂ (latHalfBdSite hh b.1 b.2)))
  have hprod_g : ∀ b : BIdx,
      ENNReal.ofReal (Real.exp (-(κ / 2) * (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2)) =
      ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ∫⁻ s : ℝ, gB b s := fun b => by
    rw [exp_neg_half_sq_sub_eq_gaussian hκ, ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hint : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2) *
        Real.exp (-κ * (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₁ (latHalfBdSite hh b.1 b.2)) *
        Real.exp (-κ * (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₂ (latHalfBdSite hh b.1 b.2))) volume := by
      have hrew : (fun s : ℝ => Real.exp (-(s ^ 2) / 2) *
            Real.exp (-κ * (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₁ (latHalfBdSite hh b.1 b.2)) *
            Real.exp (-κ * (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * s * ψ₂ (latHalfBdSite hh b.1 b.2))) =
          fun s => Real.exp (-(κ / 2) * (ψ₁ (latHalfBdSite hh b.1 b.2) - ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * (s - Real.sqrt κ * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2))) ^ 2) :=
        funext fun s => by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
          have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
          have h2 : (s - Real.sqrt κ * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2))) ^ 2 =
              s ^ 2 - 2 * Real.sqrt κ * s * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2)) +
                κ * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 := by
            calc _ = s ^ 2 - 2 * Real.sqrt κ * s * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2)) +
                (Real.sqrt κ) ^ 2 * (ψ₁ (latHalfBdSite hh b.1 b.2) + ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 := by ring
              _ = _ := by rw [hsq]
          linarith
      rw [hrew]
      exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right _).const_mul _
    exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)
  have hgB_meas : ∀ b : BIdx, Measurable (gB b) := fun b => by
    dsimp only [gB]
    exact (((Real.continuous_exp.measurable.comp (((measurable_id.pow_const 2).neg.div_const 2))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.add ((measurable_const.mul measurable_id).mul measurable_const)))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.add ((measurable_const.mul measurable_id).mul measurable_const)))).ennreal_ofReal
  rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp_rw [hprod_g]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity),
    ← lintegral_fintype_prod gB hgB_meas]
  have hm_prod_t : Measurable (fun t : BIdx → ℝ => ∏ b : BIdx, gB b (t b)) :=
    Finset.measurable_prod Finset.univ fun b _ => (hgB_meas b).comp (measurable_pi_apply b)
  rw [mul_left_comm, ← lintegral_const_mul _ hm_prod_t]
  congr 1; refine lintegral_congr fun t => ?_
  dsimp only [gB]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpeq : (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2) *
        Real.exp (-κ * (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * t b * ψ₁ (latHalfBdSite hh b.1 b.2)) *
        Real.exp (-κ * (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2 + Real.sqrt κ * t b * ψ₂ (latHalfBdSite hh b.1 b.2))) =
      (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) *
      Real.exp (-(κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₁ (latHalfBdSite hh b.1 b.2)) *
      Real.exp (-(κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₂ (latHalfBdSite hh b.1 b.2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpeq]; unfold latHalfKernel
  have hcomb : ∀ a₁ a₂ b₁ : ℝ, Real.exp (a₁ + b₁) * Real.exp (-b₁ + a₂) = Real.exp (a₁ + a₂) := fun _ _ _ => by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₁ + κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) *
          Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₂ + κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) *
          ((∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) *
            Real.exp (-(κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₁ (latHalfBdSite hh b.1 b.2)) *
            Real.exp (-(κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₂ (latHalfBdSite hh b.1 b.2)))
      = (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) *
          (Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₁ + κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) *
            Real.exp (-(κ * ∑ b : BIdx, (ψ₁ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₁ (latHalfBdSite hh b.1 b.2))) *
          (Real.exp (-latHalfAction hh κ m_γ μ β θ ψ₂ + κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) *
            Real.exp (-(κ * ∑ b : BIdx, (ψ₂ (latHalfBdSite hh b.1 b.2)) ^ 2) + ∑ b : BIdx, Real.sqrt κ * t b * ψ₂ (latHalfBdSite hh b.1 b.2))) := by ring
    _ = _ := by rw [hcomb, hcomb]

private lemma measurable_latHalfKernel {h : ℕ} (hh : 1 ≤ h) (κ m_γ μ β θ : ℝ) :
    Measurable (fun p : ((Bool × Fin (2 * h)) → ℝ) × (LatHalfIdx h → ℝ) =>
      latHalfKernel hh κ m_γ μ β θ p.1 p.2) := by
  have hm_act : Measurable (fun ψ : LatHalfIdx h → ℝ => latHalfAction hh κ m_γ μ β θ ψ) := by
    unfold latHalfAction cosineSitePot
    have h1 : Measurable (fun ψ : LatHalfIdx h → ℝ =>
        ∑ j : Fin (2 * h), ∑ i : Fin (h - 1),
          (ψ ⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ - ψ ⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩) ^ 2) :=
      Finset.measurable_sum Finset.univ fun j _ => Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply (⟨(⟨i.1 + 1, by omega⟩, j), by dsimp; omega⟩ : LatHalfIdx h)).sub
         (measurable_pi_apply (⟨(⟨i.1, by omega⟩, j), by dsimp; omega⟩ : LatHalfIdx h))).pow_const 2
    have h2 : Measurable (fun ψ : LatHalfIdx h → ℝ =>
        ∑ x : LatHalfIdx h, (ψ ⟨(x.1.1, finSuccMod x.1.2), x.2⟩ - ψ x) ^ 2) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        ((measurable_pi_apply (⟨(x.1.1, finSuccMod x.1.2), x.2⟩ : LatHalfIdx h)).sub
         (measurable_pi_apply x)).pow_const 2
    have h3 : Measurable (fun ψ : LatHalfIdx h → ℝ =>
        ∑ b : Bool × Fin (2 * h), (ψ (latHalfBdSite hh b.1 b.2)) ^ 2) :=
      Finset.measurable_sum Finset.univ fun b _ => (measurable_pi_apply (latHalfBdSite hh b.1 b.2)).pow_const 2
    have h4 : Measurable (fun ψ : LatHalfIdx h → ℝ =>
        ∑ x : LatHalfIdx h, ((1 / 2 : ℝ) * m_γ ^ 2 * (ψ x) ^ 2 - μ * Real.cos (β * ψ x - θ))) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        (measurable_const.mul ((measurable_pi_apply x).pow_const 2)).sub
          (measurable_const.mul (Real.continuous_cos.measurable.comp
            ((measurable_const.mul (measurable_pi_apply x)).sub measurable_const)))
    exact (((measurable_const.mul h1).add (measurable_const.mul h2)).add h4).add (measurable_const.mul h3)
  unfold latHalfKernel
  exact Real.continuous_exp.measurable.comp ((hm_act.comp measurable_snd).neg.add
    (Finset.measurable_sum Finset.univ fun b _ =>
      (measurable_const.mul ((measurable_pi_apply b).comp measurable_fst)).mul
        ((measurable_pi_apply (latHalfBdSite hh b.1 b.2)).comp measurable_snd)))

/-- Factorization of `∫ G₁(φ_L) G₂(Θ φ_R) W(φ)` over the Gaussian auxiliary field `t`. -/
private lemma latHalf_factor {h : ℕ} (hh : 1 ≤ h) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (G₁ G₂ : (LatHalfIdx h → ℝ) → ℝ)
    (hG₁m : Measurable G₁) (hG₂m : Measurable G₂) (hG₁nn : ∀ ψ, 0 ≤ G₁ ψ) (hG₂nn : ∀ ψ, 0 ≤ G₂ ψ)
    (hG₁bd : ∃ C, ∀ ψ, G₁ ψ ≤ C) (hG₂bd : ∃ C, ∀ ψ, G₂ ψ ≤ C) :
    ENNReal.ofReal (∫ φ : LatField (2 * h), G₁ (leftHalfField φ) * G₂ (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ) =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card (Bool × Fin (2 * h))) *
        ∫⁻ t : (Bool × Fin (2 * h)) → ℝ, ENNReal.ofReal (∏ b : Bool × Fin (2 * h), Real.exp (-(t b) ^ 2 / 2)) *
          (∫⁻ ψ : LatHalfIdx h → ℝ, ENNReal.ofReal (G₁ ψ * latHalfKernel hh κ m_γ μ β θ t ψ)) *
          (∫⁻ ψ : LatHalfIdx h → ℝ, ENNReal.ofReal (G₂ ψ * latHalfKernel hh κ m_γ μ β θ t ψ)) := by
  let BIdx := Bool × Fin (2 * h)
  let cG : ℝ≥0∞ := ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card BIdx)
  have hK_meas := measurable_latHalfKernel hh κ m_γ μ β θ
  obtain ⟨C₁, hC₁⟩ := hG₁bd; obtain ⟨C₂, hC₂⟩ := hG₂bd
  have hC₁_nn : 0 ≤ C₁ := (hG₁nn 0).trans (hC₁ 0)
  have hC₂_nn : 0 ≤ C₂ := (hG₂nn 0).trans (hC₂ 0)
  have hint : Integrable (fun φ : LatField (2 * h) =>
      G₁ (leftHalfField φ) * G₂ (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ) volume := by
    refine ((integrable_latCosineWeight (N := 2 * h) hκ hm μ β θ).const_mul (C₁ * C₂)).mono' ?_
      (Eventually.of_forall fun φ => ?_)
    · exact (((hG₁m.comp (measurable_pi_lambda _ fun x => measurable_pi_apply x.1)).mul
        (hG₂m.comp (measurable_pi_lambda _ fun x => measurable_pi_apply _))).mul
        (continuous_latCosineWeight κ m_γ μ β θ).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hG₁nn _) (hG₂nn _)) (latCosineWeight_pos _ _ _ _ _ _).le)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (hC₁ _) (hC₂ _) (hG₂nn _) hC₁_nn)
        (latCosineWeight_pos _ _ _ _ _ _).le).trans_eq (by ring)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun φ =>
      mul_nonneg (mul_nonneg (hG₁nn _) (hG₂nn _)) (latCosineWeight_pos _ _ _ _ _ _).le)]
  rw [← (measurePreserving_latHalfEquiv h).symm.lintegral_comp_emb (latHalfEquiv h).symm.measurableEmbedding]
  have hrew : (fun p : (LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ) =>
        ENNReal.ofReal (G₁ (leftHalfField ((latHalfEquiv h).symm p)) * G₂ (mirRightHalfField ((latHalfEquiv h).symm p)) *
          latCosineWeight κ m_γ μ β θ ((latHalfEquiv h).symm p))) =
      fun p => cG * ∫⁻ t : BIdx → ℝ,
        ENNReal.ofReal (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) *
        ENNReal.ofReal (G₁ p.1 * latHalfKernel hh κ m_γ μ β θ t p.1) *
        ENNReal.ofReal (G₂ p.2 * latHalfKernel hh κ m_γ μ β θ t p.2) := funext fun ⟨ψ₁, ψ₂⟩ => by
    have hL1 : leftHalfField ((latHalfEquiv h).symm (ψ₁, ψ₂)) = ψ₁ :=
      congrArg Prod.fst ((latHalfEquiv h).apply_symm_apply (ψ₁, ψ₂))
    have hR2 : mirRightHalfField ((latHalfEquiv h).symm (ψ₁, ψ₂)) = ψ₂ :=
      congrArg Prod.snd ((latHalfEquiv h).apply_symm_apply (ψ₁, ψ₂))
    rw [hL1, hR2, ENNReal.ofReal_mul (mul_nonneg (hG₁nn _) (hG₂nn _))]
    change ENNReal.ofReal (G₁ ψ₁ * G₂ ψ₂) * ENNReal.ofReal (latCosineWeight κ m_γ μ β θ (joinHalfFields ψ₁ ψ₂)) = _
    have hKnn : ∀ t ψ, 0 ≤ latHalfKernel hh κ m_γ μ β θ t ψ := fun _ _ => (Real.exp_pos _).le
    have hm_gauss_t : Measurable (fun t : BIdx → ℝ => ∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) :=
      Finset.measurable_prod Finset.univ fun b _ =>
        Real.continuous_exp.measurable.comp ((((measurable_pi_apply b).pow_const 2).neg.div_const 2))
    have hm_wt_t : Measurable (fun t : BIdx → ℝ =>
        ENNReal.ofReal ((∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) *
          latHalfKernel hh κ m_γ μ β θ t ψ₁ * latHalfKernel hh κ m_γ μ β θ t ψ₂)) :=
      ((hm_gauss_t.mul (hK_meas.comp (measurable_id.prodMk measurable_const))).mul
        (hK_meas.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [latHalfWeight_enn hh hκ m_γ μ β θ ψ₁ ψ₂, mul_left_comm, ← lintegral_const_mul _ hm_wt_t]
    congr 1; refine lintegral_congr fun t => ?_
    dsimp only
    set g_t : ℝ := ∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)
    set k1 : ℝ := latHalfKernel hh κ m_γ μ β θ t ψ₁
    set k2 : ℝ := latHalfKernel hh κ m_γ μ β θ t ψ₂
    rw [← ENNReal.ofReal_mul (mul_nonneg (hG₁nn _) (hG₂nn _)),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        (mul_nonneg (hG₁nn _) (hKnn t ψ₁)))]
    congr 1; ring
  have hinner_m : Measurable (fun q : ((LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ)) × (BIdx → ℝ) =>
      ENNReal.ofReal (∏ b : BIdx, Real.exp (-(q.2 b) ^ 2 / 2)) *
      ENNReal.ofReal (G₁ q.1.1 * latHalfKernel hh κ m_γ μ β θ q.2 q.1.1) *
      ENNReal.ofReal (G₂ q.1.2 * latHalfKernel hh κ m_γ μ β θ q.2 q.1.2)) :=
    ((Finset.measurable_prod Finset.univ fun b _ =>
      Real.continuous_exp.measurable.comp ((((measurable_pi_apply b).comp measurable_snd).pow_const 2).neg.div_const 2)).ennreal_ofReal.mul
      (((hG₁m.comp (measurable_fst.comp measurable_fst)).mul
        (hK_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).ennreal_ofReal)).mul
      (((hG₂m.comp (measurable_snd.comp measurable_fst)).mul
        (hK_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).ennreal_ofReal)
  rw [hrew, lintegral_const_mul _ (Measurable.lintegral_prod_right' hinner_m)]
  congr 1; rw [lintegral_lintegral_swap hinner_m.aemeasurable]
  refine lintegral_congr fun t => ?_
  let f₁ : (LatHalfIdx h → ℝ) → ℝ≥0∞ := fun ψ₁ =>
      ENNReal.ofReal (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2)) * ENNReal.ofReal (G₁ ψ₁ * latHalfKernel hh κ m_γ μ β θ t ψ₁)
  let f₂ : (LatHalfIdx h → ℝ) → ℝ≥0∞ := fun ψ₂ => ENNReal.ofReal (G₂ ψ₂ * latHalfKernel hh κ m_γ μ β θ t ψ₂)
  have hm_g1k : Measurable (fun ψ₁ : LatHalfIdx h → ℝ => ENNReal.ofReal (G₁ ψ₁ * latHalfKernel hh κ m_γ μ β θ t ψ₁)) :=
    (hG₁m.mul (hK_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hm_t2 : Measurable f₂ := (hG₂m.mul (hK_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  change ∫⁻ p : (LatHalfIdx h → ℝ) × (LatHalfIdx h → ℝ), f₁ p.1 * f₂ p.2 ∂(volume.prod volume) = _
  rw [lintegral_prod_mul (f := f₁) (g := f₂) (measurable_const.mul hm_g1k).aemeasurable hm_t2.aemeasurable]
  dsimp only [f₁, f₂]; rw [lintegral_const_mul _ hm_g1k]

/-- **Half-Lattice Bond-Midpoint Reflection Positivity (`latCosine_half_rp`):**
for any even `N = 2 * h` (`h ≥ 1`), `κ ≥ 0`, `m_γ > 0`, `μ, β, θ ∈ ℝ`, and any bounded nonnegative
measurable half-lattice observables `FL, FR : (LatHalfIdx h → ℝ) → ℝ`:
`(∫ φ, FL(φ_L) FR(Θ φ_R) W(φ))² ≤ (∫ φ, FL(φ_L) FL(Θ φ_R) W(φ)) * (∫ φ, FR(φ_L) FR(Θ φ_R) W(φ))`. -/
theorem latCosine_half_rp {h : ℕ} (hh : 1 ≤ h) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (FL FR : (LatHalfIdx h → ℝ) → ℝ)
    (hFL_meas : Measurable FL) (hFR_meas : Measurable FR)
    (hFL_nn : ∀ ψ, 0 ≤ FL ψ) (hFR_nn : ∀ ψ, 0 ≤ FR ψ)
    (hFL_bd : ∃ C : ℝ, ∀ ψ, FL ψ ≤ C) (hFR_bd : ∃ C : ℝ, ∀ ψ, FR ψ ≤ C) :
    (∫ φ : LatField (2 * h), FL (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ) ^ 2 ≤
      (∫ φ : LatField (2 * h), FL (leftHalfField φ) * FL (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ) *
      (∫ φ : LatField (2 * h), FR (leftHalfField φ) * FR (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ) := by
  let BIdx := Bool × Fin (2 * h)
  let cG : ℝ≥0∞ := ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card BIdx)
  have hK_meas := measurable_latHalfKernel hh κ m_γ μ β θ
  have hL := latHalf_factor hh hκ hm μ β θ FL FR hFL_meas hFR_meas hFL_nn hFR_nn hFL_bd hFR_bd
  have hLL := latHalf_factor hh hκ hm μ β θ FL FL hFL_meas hFL_meas hFL_nn hFL_nn hFL_bd hFL_bd
  have hRR := latHalf_factor hh hκ hm μ β θ FR FR hFR_meas hFR_meas hFR_nn hFR_nn hFR_bd hFR_bd
  have hnn_int : ∀ (G₁ G₂ : (LatHalfIdx h → ℝ) → ℝ), (∀ ψ, 0 ≤ G₁ ψ) → (∀ ψ, 0 ≤ G₂ ψ) →
      0 ≤ ∫ φ : LatField (2 * h), G₁ (leftHalfField φ) * G₂ (mirRightHalfField φ) * latCosineWeight κ m_γ μ β θ φ :=
    fun _ _ h1 h2 => integral_nonneg fun _ => mul_nonneg (mul_nonneg (h1 _) (h2 _)) (latCosineWeight_pos _ _ _ _ _ _).le
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hnn_int FL FL hFL_nn hFL_nn) (hnn_int FR FR hFR_nn hFR_nn)),
    ENNReal.ofReal_pow (hnn_int FL FR hFL_nn hFR_nn), ENNReal.ofReal_mul (hnn_int FL FL hFL_nn hFL_nn),
    hL, hLL, hRR, mul_pow]
  let gE : (BIdx → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 2))
  let iL : (BIdx → ℝ) → ℝ≥0∞ := fun t => ∫⁻ ψ, ENNReal.ofReal (FL ψ * latHalfKernel hh κ m_γ μ β θ t ψ)
  let iR : (BIdx → ℝ) → ℝ≥0∞ := fun t => ∫⁻ ψ, ENNReal.ofReal (FR ψ * latHalfKernel hh κ m_γ μ β θ t ψ)
  calc cG ^ 2 * (∫⁻ t : BIdx → ℝ, gE t * iL t * iR t) ^ 2
      ≤ cG ^ 2 * ((∫⁻ t : BIdx → ℝ, gE t * iL t * iL t) * (∫⁻ t : BIdx → ℝ, gE t * iR t * iR t)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        let w : (BIdx → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (∏ b : BIdx, Real.exp (-(t b) ^ 2 / 4))
        let a : (BIdx → ℝ) → ℝ≥0∞ := fun t => w t * iL t
        let b : (BIdx → ℝ) → ℝ≥0∞ := fun t => w t * iR t
        have hw_sq : ∀ t : BIdx → ℝ, (w t) ^ 2 = gE t := fun t => by
          dsimp only [w, gE]
          rw [sq, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun b _ => by rw [← Real.exp_add]; congr 1; ring
        have hab : ∀ t, a t * b t = gE t * iL t * iR t := fun t => by dsimp only [a, b]; rw [← hw_sq t, sq]; ring
        have haa : ∀ t, (a t) ^ 2 = gE t * iL t * iL t := fun t => by dsimp only [a]; rw [mul_pow, hw_sq t, sq]; ring
        have hbb : ∀ t, (b t) ^ 2 = gE t * iR t * iR t := fun t => by dsimp only [b]; rw [mul_pow, hw_sq t, sq]; ring
        simp_rw [← hab, ← haa, ← hbb]
        have hw_m : Measurable w := (Finset.measurable_prod Finset.univ fun b _ =>
          Real.continuous_exp.measurable.comp ((((measurable_pi_apply b).pow_const 2).neg.div_const 4))).ennreal_ofReal
        have hFL_km : Measurable (fun p : (BIdx → ℝ) × (LatHalfIdx h → ℝ) =>
            ENNReal.ofReal (FL p.2 * latHalfKernel hh κ m_γ μ β θ p.1 p.2)) :=
          ((hFL_meas.comp measurable_snd).mul hK_meas).ennreal_ofReal
        have hFR_km : Measurable (fun p : (BIdx → ℝ) × (LatHalfIdx h → ℝ) =>
            ENNReal.ofReal (FR p.2 * latHalfKernel hh κ m_γ μ β θ p.1 p.2)) :=
          ((hFR_meas.comp measurable_snd).mul hK_meas).ennreal_ofReal
        exact lintegral_mul_sq_le (hw_m.mul (Measurable.lintegral_prod_right' hFL_km))
          (hw_m.mul (Measurable.lintegral_prod_right' hFR_km))
    _ = _ := by ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
