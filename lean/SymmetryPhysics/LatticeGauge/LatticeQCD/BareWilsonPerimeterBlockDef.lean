/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterSuper

/-!
# Innermost Block Operator, Bare-Arc Spin Non-Vanishing & Sandwich Reduction

Defines the innermost touching block operator `blockOpG` and its color-independent spin–flavor
kernel `blockMat`, proves `bareArcSpin_ne_zero` via cyclic trace invariance, and establishes the
exact sandwich reduction `blockOpG_eq_sandwich`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section InnermostBlockPullout
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-! ### 1. Bare-Arc Spin Non-Vanishing & `CommSpin12` Closure -/

lemma rectDirAt_dir03 (rp : RectParams L) (k : Fin rp.perim) :
    (revDir (rectDirAt rp k)).1 = 0 ∨ (revDir (rectDirAt rp k)).1 = 3 := by
  unfold rectDirAt; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma bareArcSpin_shift (rp : RectParams L) (a len : ℕ) :
    bareArcSpin rp a len = bareArcSpin rp (a % rp.perim) len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    have hidx : rectIdx rp (a + k) = rectIdx rp (a % rp.perim + k) :=
      Fin.ext (by change (a + k) % rp.perim = (a % rp.perim + k) % rp.perim; simp [Nat.add_mod])
    rw [bareArcSpin, bareArcSpin, ih, hidx]

lemma bareArcSpin_add (rp : RectParams L) (a len₁ len₂ : ℕ) :
    bareArcSpin rp a (len₁ + len₂) = bareArcSpin rp (a + len₁) len₂ * bareArcSpin rp a len₁ := by
  induction len₂ with
  | zero => simp [bareArcSpin]
  | succ k ih => rw [← Nat.add_assoc, bareArcSpin, bareArcSpin, ih, Matrix.mul_assoc, Nat.add_assoc]

lemma trace_bareArcSpin_full_shift (rp : RectParams L) (a : ℕ) :
    (bareArcSpin rp a rp.perim).trace = -((2 : ℂ) ^ (rp.perim - 1)) := by
  set r := a % rp.perim
  have hr : r < rp.perim := Nat.mod_lt a rp.perim_pos
  conv_lhs => rw [bareArcSpin_shift rp a rp.perim]
  have hsplit : rp.perim = (rp.perim - r) + r := by omega
  conv_lhs => arg 1; arg 3; rw [hsplit]
  rw [bareArcSpin_add, Matrix.trace_mul_comm]
  have hmod : bareArcSpin rp (r + (rp.perim - r)) r = bareArcSpin rp 0 r := by
    rw [bareArcSpin_shift rp (r + (rp.perim - r)) r,
      show (r + (rp.perim - r)) % rp.perim = 0 by rw [show r + (rp.perim - r) = rp.perim by omega, Nat.mod_self]]
  rw [hmod, show a % rp.perim = 0 + r by simp [r], ← bareArcSpin_add,
    show r + (rp.perim - r) = rp.perim by omega, trace_bareArcSpin_full]

lemma bareArcSpin_ne_zero (rp : RectParams L) (a : ℕ) {len : ℕ} (hlen : len ≤ rp.perim) :
    bareArcSpin rp a len ≠ 0 := fun h => by
  have htr := trace_bareArcSpin_full_shift rp a
  rw [show rp.perim = len + (rp.perim - len) by omega, bareArcSpin_add, h, Matrix.mul_zero, Matrix.trace_zero] at htr
  exact neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero) htr.symm

lemma commSpin12_mul' {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : CommSpin12 A) (hB : CommSpin12 B) :
    CommSpin12 (A * B) :=
  ⟨by rw [← Matrix.mul_assoc, hA.1, Matrix.mul_assoc, hB.1, Matrix.mul_assoc],
   by rw [← Matrix.mul_assoc, hA.2, Matrix.mul_assoc, hB.2, Matrix.mul_assoc]⟩

lemma commSpin12_bareArcSpin (rp : RectParams L) (a len : ℕ) : CommSpin12 (bareArcSpin rp a len) := by
  induction len with
  | zero => exact commSpin12_one
  | succ k ih => exact commSpin12_mul' (commSpin12_stepSpinMat_03 (rectDirAt_dir03 rp _)) ih

lemma bareArcSpin_sandwich (rp : RectParams L) {a b : ℕ} (hab : a ≤ b) :
    bareArcSpin rp (a + rp.perim - 1) (b - a + 2) =
      stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) *
        bareArcSpin rp a (b - a) *
        stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))) := by
  have hP := rp.perim_pos
  have h1 : (a + rp.perim - 1) + 1 = a + rp.perim := by omega
  have h2 : (a + rp.perim - 1) + (b - a + 1) = b + rp.perim := by omega
  rw [show b - a + 2 = (1 + (b - a)) + 1 by omega, bareArcSpin, bareArcSpin_add]
  have hidx_b : rectIdx rp ((a + rp.perim - 1) + (1 + (b - a))) = rectIdx rp b :=
    Fin.ext (by simp [rectIdx, show (a + rp.perim - 1) + (1 + (b - a)) = b + rp.perim by omega])
  have hsh : bareArcSpin rp ((a + rp.perim - 1) + 1) (b - a) = bareArcSpin rp a (b - a) := by
    rw [h1, bareArcSpin_shift rp (a + rp.perim), Nat.add_mod_right, ← bareArcSpin_shift rp]
  rw [hidx_b, hsh, bareArcSpin, bareArcSpin, Matrix.mul_one, add_zero, Matrix.mul_assoc]

/-! ### 2. Innermost Block Operator & Symmetry-Reduced Kernel `blockMat` -/

/-- Boundary vertices `{v_j | a ≤ j ≤ b}` in the span of an innermost block. -/
def innerVerts (rp : RectParams L) (a b : ℕ) : Finset (Site4D L) :=
  (Finset.Icc a b).image fun j => rectVertAt rp (rectIdx rp j)

/-- Bare boundary links strictly inside `[a, b)` that are not in `polymerLinks S₀`. -/
def innerBareE (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (U : Config4D N L) (κ : ℝ) :
    EvenGrassmann (2 * nQ L Nf N) :=
  ∏ j ∈ (Finset.Ico a b).filter (fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀),
    bareOppE (Nf := Nf) rp (rectIdx rp j) (U (rectLinkAt rp (rectIdx rp j))) κ

lemma supportedOn_innerBareE (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (U : Config4D N L) (κ : ℝ) :
    SupportedOn (innerVerts rp a b) (innerBareE (Nf := Nf) rp S₀ a b U κ).1 := by
  have hstep : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Ico a b) →
      SupportedOn (innerVerts rp a b) (∏ j ∈ s, bareOppE (Nf := Nf) rp (rectIdx rp j) (U (rectLinkAt rp (rectIdx rp j))) κ).1 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp; exact supportedOn_one _
    | insert j s hj ih =>
      intro hs; rw [Finset.prod_insert hj, EvenGrassmann.val_mul]
      refine supportedOn_mul (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp (rectIdx rp j) _ κ))
        (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      have hjI := Finset.mem_Ico.mp (hs j (Finset.mem_insert_self j s))
      rcases rectLinkAt_geom rp (rectIdx rp j) with ⟨ht, hf⟩
      cases hb : (rectOrientedLinkAt rp (rectIdx rp j)).2
      · simp only [linkSites4D, (hf hb).2.1, (hf hb).2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjI.1, by omega⟩, rfl⟩
      · simp only [linkSites4D, (ht hb).2.1, (ht hb).2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjI.1, by omega⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  exact hstep _ fun j hj => (Finset.mem_filter.mp hj).1

lemma continuous_innerBareE (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (κ : ℝ)
    (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (innerBareE (Nf := Nf) rp S₀ a b U κ).1 S := by
  unfold innerBareE
  induction ((Finset.Ico a b).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀) using Finset.induction_on generalizing S with
  | empty => exact continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.prod_insert hj, EvenGrassmann.val_mul]
    exact continuous_mul_cfg (continuous_bareOppG_cfg rp (rectIdx rp j) κ) ih S

/-- Innermost block Grassmann operator obtained after integrating flanking bare links `e_{a-1}, e_b`
and internal sites `V_in = polymerSites S₀ ∪ innerVerts rp a b`. -/
def blockOpG (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ)
    (c₁ c₂ : Fin N) (β κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  ∑ c_a : Fin N, ∑ c_b : Fin N,
    berezinOn (polymerSites S₀ ∪ innerVerts rp a b)
      (gIntCfg N fun U : Config4D N L =>
        gExp (massOn (Nf := Nf) (N := N) (polymerSites S₀ ∪ innerVerts rp a b)) *
          (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
            (rectArcMat rp U a (b - a) c_a c_b •
              (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
            bareStepG (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) c₁ c_a κ))

/-- Color-independent spin–flavor kernel `blockMat rp S₀ a b β κ f' f` (`4 × 4` matrix). -/
def blockMat (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) (a b : ℕ) (β κ : ℝ)
    (f' f : Fin Nf) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun γ δ =>
    (((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2) *
      ∑ c_a : Fin N, ∑ c_b : Fin N,
        berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) *
            (qPsi (rectVertAt rp (rectIdx rp b)) f' γ c_b *
              (rectArcMat rp U a (b - a) c_a c_b •
                (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
              qBar (rectVertAt rp (rectIdx rp a)) f δ c_a))

private lemma sum2_sum6_comm {G : Type*} [AddCommMonoid G] [Module ℂ G]
    (M_b M_a : Matrix (Fin 4) (Fin 4) ℂ) (K : Fin N → Fin N → Fin Nf → Fin 4 → Fin Nf → Fin 4 → ℂ)
    (X : Fin Nf → Fin Nf → Matrix (Fin 4) (Fin 4) ℂ)
    (hX : ∀ f' f γ δ, X f' f γ δ = ∑ c_a : Fin N, ∑ c_b : Fin N, K c_a c_b f' γ f δ)
    (B : Fin Nf → Fin Nf → Fin 4 → Fin 4 → G) :
    (∑ c_a : Fin N, ∑ c_b : Fin N, ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
      (M_b α' γ * M_a δ β' * K c_a c_b f' γ f δ) • B f' f α' β') =
    ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
      (M_b α' γ * M_a δ β' * X f' f γ δ) • B f' f α' β' := by
  have h1 : ∀ c_a : Fin N,
      (∑ c_b : Fin N, ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
        (M_b α' γ * M_a δ β' * K c_a c_b f' γ f δ) • B f' f α' β') =
      ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
        ∑ c_b : Fin N, (M_b α' γ * M_a δ β' * K c_a c_b f' γ f δ) • B f' f α' β' := fun c_a => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ => ?_
  simp only [hX, Finset.mul_sum, Finset.sum_smul]

private lemma block_sandwich_reord {G : Type*} [AddCommMonoid G] [Module ℂ G]
    (M_b M_a : Matrix (Fin 4) (Fin 4) ℂ) (X : Fin Nf → Fin Nf → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Fin Nf → Fin Nf → Fin 4 → Fin 4 → G) :
    (∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
      (M_b α' γ * M_a δ β' * X f' f γ δ) • B f' f α' β') =
    ∑ f' : Fin Nf, ∑ f : Fin Nf, ∑ α' : Fin 4, ∑ β' : Fin 4,
      (M_b * X f' f * M_a) α' β' • B f' f α' β' := by
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext γ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext α'; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α' _ => ?_
  conv_lhs => arg 2; ext δ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by congr 1; ring

/-- Expresses `blockOpG` as a color-independent spin–flavor sandwich around `blockMat`. -/
theorem blockOpG_eq_sandwich (rp : RectParams L) (S₀ : Finset (OrbitAtom L)) {a b : ℕ}
    (hv_prev : rectVertAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerSites S₀ ∪ innerVerts rp a b)
    (hv_next : rectVertAt rp (rectNextIdx rp (rectIdx rp b)) ∉ polymerSites S₀ ∪ innerVerts rp a b)
    (hab : a ≤ b) (c₁ c₂ : Fin N) (β κ : ℝ) :
    blockOpG (Nf := Nf) rp S₀ a b c₁ c₂ β κ =
      ∑ f' : Fin Nf, ∑ f : Fin Nf, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) *
          blockMat (N := N) rp S₀ a b β κ f' f *
          stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1))))) α' β' •
          (qBar (rectVertAt rp (rectNextIdx rp (rectIdx rp b))) f' α' c₂ *
           qPsi (rectVertAt rp (rectIdx rp (a + rp.perim - 1))) f β' c₁) := by
  set V_in := polymerSites S₀ ∪ innerVerts rp a b
  set v_prev := rectVertAt rp (rectIdx rp (a + rp.perim - 1))
  set v_next := rectVertAt rp (rectNextIdx rp (rectIdx rp b))
  set v_a := rectVertAt rp (rectIdx rp a)
  set v_b := rectVertAt rp (rectIdx rp b)
  have hnext_a : rectNextIdx rp (rectIdx rp (a + rp.perim - 1)) = rectIdx rp a := by
    have hP := rp.perim_pos; rw [rectNextIdx_rectIdx]
    exact Fin.ext (by simp [rectIdx, show a + rp.perim - 1 + 1 = a + rp.perim by omega])
  have hmid_supp : ∀ (c_a c_b : Fin N) (U : Config4D N L),
      SupportedOn V_in (rectArcMat rp U a (b - a) c_a c_b •
        (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) := fun c_a c_b U =>
    supportedOn_smul _ (by
      rw [EvenGrassmann.val_mul]
      exact supportedOn_mul (supportedOn_mono Finset.subset_union_left (supportedOn_numWeightE rp S₀ U β κ))
        (supportedOn_mono Finset.subset_union_right (supportedOn_innerBareE rp S₀ a b U κ)))
  have hmid_cont : ∀ (c_a c_b : Fin N) (S : Finset (Fin (2 * nQ L Nf N))),
      Continuous fun U : Config4D N L => (rectArcMat rp U a (b - a) c_a c_b •
        (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) S := fun c_a c_b S => by
    simp only [Grassmann.smul_apply]
    exact (continuous_rectArcMat_entry rp a (b - a) c_a c_b).mul
      (continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp S₀ β κ) (continuous_innerBareE (Nf := Nf) rp S₀ a b κ) S)
  have hva_in : v_a ∈ V_in := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, rfl⟩)
  have hvb_in : v_b ∈ V_in := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, rfl⟩)
  have hoff_next : ∀ f' α', SupportedOff V_in (qBar (Nf := Nf) (N := N) v_next f' α' c₂) := fun f' α' =>
    supportedOff_of_supportedOn_disjoint (supportedOn_qBar (Finset.mem_singleton_self _) _ _ _)
      (Finset.disjoint_singleton_left.mpr hv_next)
  have hoff_prev : ∀ f β', SupportedOff V_in (qPsi (Nf := Nf) (N := N) v_prev f β' c₁) := fun f β' =>
    supportedOff_of_supportedOn_disjoint (supportedOn_qPsi (Finset.mem_singleton_self _) _ _ _)
      (Finset.disjoint_singleton_left.mpr hv_prev)
  have hterm : ∀ c_a c_b : Fin N,
      berezinOn V_in (gIntCfg N fun U : Config4D N L =>
        gExp (massOn (Nf := Nf) (N := N) V_in) *
          (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
            (rectArcMat rp U a (b - a) c_a c_b •
              (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
            bareStepG (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) c₁ c_a κ)) =
      ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) α' γ *
          stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))) δ β' *
          (((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 *
            berezinInt (gIntCfg N fun U : Config4D N L =>
              gExp (massAll L Nf N) *
                (qPsi v_b f' γ c_b *
                  (rectArcMat rp U a (b - a) c_a c_b •
                    (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
                  qBar v_a f δ c_a)))) •
          (qBar v_next f' α' c₂ * qPsi v_prev f β' c₁) := fun c_a c_b => by
    set M_int := gIntCfg N fun U : Config4D N L =>
      rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1
    have hM_supp : SupportedOn V_in M_int := gIntCfg_supportedOn V_in (hmid_supp c_a c_b)
    have hcommR : ∀ F : Config4D N L → Grassmann (2 * nQ L Nf N), (∀ S, Continuous fun U => F U S) →
        ∀ d : Grassmann (2 * nQ L Nf N), gIntCfg N (fun U => F U * d) = gIntCfg N F * d := fun F hF d =>
      grassmann_ext fun T => by
        simp only [gIntCfg, mul_apply]
        have hint : ∀ S ∈ T.powerset, Integrable (fun U : Config4D N L => wedgeSign S (T \ S) * F U S * d (T \ S)) (μConfig4D N L) :=
          fun S _ => ((continuous_const.mul (hF S)).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun S _ => by rw [integral_mul_const, integral_const_mul]
    have hpull_int : gIntCfg N (fun U : Config4D N L =>
        gExp (massOn (Nf := Nf) (N := N) V_in) *
          (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
            (rectArcMat rp U a (b - a) c_a c_b •
              (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
            bareStepG (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) c₁ c_a κ)) =
        gExp (massOn (Nf := Nf) (N := N) V_in) *
          (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ * M_int *
            bareStepG (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) c₁ c_a κ) := by
      rw [gIntCfg_const_mul _ _ (continuous_mul_cfg (G := fun _ => bareStepG (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) c₁ c_a κ)
            (continuous_const_mul_cfg _ (hmid_cont c_a c_b)) (fun _ => continuous_const)),
        hcommR _ (continuous_const_mul_cfg _ (hmid_cont c_a c_b)), gIntCfg_const_mul _ _ (hmid_cont c_a c_b)]
    rw [hpull_int]
    have hscalar_eq : ∀ f' γ f δ,
        berezinOn V_in (gExp (massOn (Nf := Nf) (N := N) V_in) * (qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a)) =
        berezinInt (gIntCfg N fun U : Config4D N L => gExp (massAll L Nf N) *
          (qPsi v_b f' γ c_b * (rectArcMat rp U a (b - a) c_a c_b •
            (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) * qBar v_a f δ c_a)) • 1 := fun f' γ f δ => by
      have hcomm3 : gIntCfg N (fun U : Config4D N L => qPsi v_b f' γ c_b *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
          qBar v_a f δ c_a) = qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a := by
        rw [hcommR _ (continuous_const_mul_cfg _ (hmid_cont c_a c_b)), gIntCfg_const_mul _ _ (hmid_cont c_a c_b)]
      have hsupp3 : SupportedOn V_in (qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a) :=
        supportedOn_mul (supportedOn_mul (supportedOn_qPsi hvb_in _ _ _) hM_supp) (supportedOn_qBar hva_in _ _ _)
      rw [gIntCfg_const_mul _ _ (continuous_mul_cfg (G := fun _ => qBar v_a f δ c_a)
            (continuous_const_mul_cfg _ (hmid_cont c_a c_b)) (fun _ => continuous_const)),
        hcomm3, berezinInt_massAll_eq_berezinOn V_in hsupp3]
    have hpull_one : ∀ f' α' γ f δ β',
        berezinOn V_in (gExp (massOn (Nf := Nf) (N := N) V_in) *
          ((qBar v_next f' α' c₂ * qPsi v_b f' γ c_b) * M_int * (qBar v_a f δ c_a * qPsi v_prev f β' c₁))) =
        berezinInt (gIntCfg N fun U : Config4D N L => gExp (massAll L Nf N) *
          (qPsi v_b f' γ c_b * (rectArcMat rp U a (b - a) c_a c_b •
            (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) * qBar v_a f δ c_a)) •
          (qBar v_next f' α' c₂ * qPsi v_prev f β' c₁) := fun f' α' γ f δ β' => by
      have hassoc : gExp (massOn (Nf := Nf) (N := N) V_in) *
          ((qBar v_next f' α' c₂ * qPsi v_b f' γ c_b) * M_int * (qBar v_a f δ c_a * qPsi v_prev f β' c₁)) =
          qBar v_next f' α' c₂ * (gExp (massOn V_in) * (qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a)) * qPsi v_prev f β' c₁ := by
        have hcm := (isEven_gExp (isEven_massOn (Nf := Nf) (N := N) V_in)).mul_comm (qBar v_next f' α' c₂)
        calc gExp (massOn V_in) * ((qBar v_next f' α' c₂ * qPsi v_b f' γ c_b) * M_int * (qBar v_a f δ c_a * qPsi v_prev f β' c₁))
            = (gExp (massOn V_in) * qBar v_next f' α' c₂) * ((qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a) * qPsi v_prev f β' c₁) := by simp only [mul_assoc]
          _ = (qBar v_next f' α' c₂ * gExp (massOn V_in)) * ((qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a) * qPsi v_prev f β' c₁) := by rw [hcm]
          _ = qBar v_next f' α' c₂ * (gExp (massOn V_in) * (qPsi v_b f' γ c_b * M_int * qBar v_a f δ c_a)) * qPsi v_prev f β' c₁ := by simp only [mul_assoc]
      rw [hassoc, berezinOn_supportedOff_mul_right (hoff_prev f β'),
        berezinOn_supportedOff_mul_left (hoff_next f' α'), hscalar_eq,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    conv_lhs =>
      unfold bareStepG
      simp only [hnext_a, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, berezinOn_smul, smul_smul]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, berezinOn_sum, berezinOn_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [hpull_one, smul_smul]; congr 1; ring
  unfold blockOpG
  trans ∑ c_a : Fin N, ∑ c_b : Fin N,
      ∑ f' : Fin Nf, ∑ α' : Fin 4, ∑ γ : Fin 4, ∑ f : Fin Nf, ∑ δ : Fin 4, ∑ β' : Fin 4,
        (stepSpinMat (revDir (rectDirAt rp (rectIdx rp b))) α' γ *
          stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + rp.perim - 1)))) δ β' *
          (((1 : ℂ) / (N : ℂ)) ^ 2 * (κ : ℂ) ^ 2 *
            berezinInt (gIntCfg N fun U : Config4D N L =>
              gExp (massAll L Nf N) *
                (qPsi v_b f' γ c_b *
                  (rectArcMat rp U a (b - a) c_a c_b •
                    (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
                  qBar v_a f δ c_a)))) •
          (qBar v_next f' α' c₂ * qPsi v_prev f β' c₁)
  · exact Finset.sum_congr rfl fun c_a _ => Finset.sum_congr rfl fun c_b _ => hterm c_a c_b
  rw [sum2_sum6_comm _ _ _ (blockMat (N := N) rp S₀ a b β κ) (fun f' f γ δ => by
    unfold blockMat; rw [Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _) (fun f' f α' β' => qBar v_next f' α' c₂ * qPsi v_prev f β' c₁)]
  exact block_sandwich_reord _ _ _ (fun f' f α' β' => qBar v_next f' α' c₂ * qPsi v_prev f β' c₁)


end InnermostBlockPullout

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
