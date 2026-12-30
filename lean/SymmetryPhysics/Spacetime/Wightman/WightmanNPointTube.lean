/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointLocalCov

/-!
# `n`-Point Extended-Tube Identity, Bargmann–Hall–Wightman Gluing, and Dynamical CPT Bridge

1. **Multivariable Identity Theorems on `ForwardTube m` and `ExtendedTube m`:** Path-connectedness
   of `SL(2, ℂ) × SL(2, ℂ)` and `ExtendedTube m` (`isPathConnected_extendedTube`), openness and
   connectedness (`isOpen_and_isConnected_extendedTube`), and unique holomorphic continuation from
   any nonempty open subset of `ForwardTube m` or from real Jost points.
2. **Single-Valuedness & Holomorphy Gluing (`bhw_extend_of_path_connected`):** Given a forward-tube
   holomorphic spinor function `W`, local complex covariance, and path-connectedness of the fibers
   `sl2cForwardFiber m z`, constructs the unique globally holomorphic `SL(2, ℂ) × SL(2, ℂ)`-covariant
   extension `bhwExtendSpinor ρ W` on `ExtendedTube m` agreeing with `W` on `ForwardTube m` (plus
   the real-`SL(2, ℂ)` and scalar specializations).
3. **Direct Dynamical CPT Assembly (`forwardTube_bhw_cpt_spinor_equiv`,
   `forwardTube_bhw_cpt_wightman_equiv`):** Discharges the extended-tube holomorphy and `PT`
   hypotheses of `jost_cpt_spinor_equiv` / `jost_cpt_wightman_equiv` directly from forward-tube
   holomorphy, boundary continuity on `ClosedForwardTube m`, real `SL(2, ℂ)` covariance, and
   fiber path-connectedness.
4. **Concrete Non-Vacuous Witnesses:** Non-constant Lorentz-invariant polynomial `twoPointPolyW`
   on `ForwardTube 2` / `ExtendedTube 2` and unconditional `m = 0` BHW + CPT witness.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Multivariable Identity Theorems on `ForwardTube m` and `ExtendedTube m` -/

/-- `SL(2, ℂ) × SL(2, ℂ)` is path-connected. -/
theorem isPathConnected_sl2c_prod : IsPathConnected (Set.univ : Set (SL2C × SL2C)) := by
  rw [← Set.univ_prod_univ]
  exact isPathConnected_sl2c.prod isPathConnected_sl2c

private lemma continuous_sl2cPairActConfig_left {m : ℕ} (w : Fin m → (Fin 4 → ℂ)) :
    Continuous (fun g : SL2C × SL2C => sl2cPairActConfig g w) := by
  refine continuous_pi fun k => continuous_pi fun μ => ?_
  change Continuous fun g : SL2C × SL2C =>
    (Spacetime.WightmanTube.complexLorentzMat g.1 (sl2cTransInv g.2) *ᵥ w k) μ
  simp only [Matrix.mulVec, dotProduct, Spacetime.WightmanTube.complexLorentzMat]
  refine continuous_finsetSum _ fun ν _ => Continuous.mul ?_ continuous_const
  have hmul : Continuous fun g : SL2C × SL2C => g.1.1 * pauliSigma ν * (sl2cTransInv g.2).1ᵀ :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      ((continuous_subtype_val.comp (continuous_sl2cTransInv.comp continuous_snd)).matrix_transpose)
  unfold uncomplexMat; fin_cases μ
  · exact (((continuous_apply_apply 0 0).comp hmul).add ((continuous_apply_apply 1 1).comp hmul)).div_const 2
  · exact (((continuous_apply_apply 0 1).comp hmul).add ((continuous_apply_apply 1 0).comp hmul)).div_const 2
  · exact (continuous_const.mul (((continuous_apply_apply 0 1).comp hmul).sub
      ((continuous_apply_apply 1 0).comp hmul))).div_const 2
  · exact (((continuous_apply_apply 0 0).comp hmul).sub ((continuous_apply_apply 1 1).comp hmul)).div_const 2

/-- The `m`-point extended tube `ExtendedTube m` is path-connected. -/
theorem isPathConnected_extendedTube (m : ℕ) :
    IsPathConnected (Spacetime.WightmanTube.ExtendedTube m) := by
  rcases nonempty_forwardTube m with ⟨z₀, hz₀⟩
  refine ⟨z₀, Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz₀, fun z hz => ?_⟩
  rcases (mem_extendedTube_iff_sl2cPairAct z).mp hz with ⟨g, hw⟩
  have h1 : JoinedIn (Spacetime.WightmanTube.ExtendedTube m) z₀ (sl2cPairActConfig g z) :=
    (((convex_forwardTube m).isPathConnected (nonempty_forwardTube m)).joinedIn z₀ hz₀ _ hw).mono
      (Spacetime.WightmanTube.forwardTube_subset_extendedTube m)
  have h2 : JoinedIn (Spacetime.WightmanTube.ExtendedTube m) (sl2cPairActConfig g z) z :=
    ((isPathConnected_sl2c_prod.image (continuous_sl2cPairActConfig_left (sl2cPairActConfig g z))).joinedIn
      (sl2cPairActConfig g z) ⟨1, trivial, sl2cPairActConfig_one _⟩
      z ⟨g⁻¹, trivial, by
        dsimp only; rw [← sl2cPairActConfig_mul, inv_mul_cancel, sl2cPairActConfig_one]⟩).mono
      (by rintro _ ⟨h, _, rfl⟩
          exact extendedTube_sl2cPairAct_invariant h
            (Spacetime.WightmanTube.forwardTube_subset_extendedTube m hw))
  exact h1.trans h2

/-- `ExtendedTube m` is open and connected for every `m : ℕ`. -/
theorem isOpen_and_isConnected_extendedTube (m : ℕ) :
    IsOpen (Spacetime.WightmanTube.ExtendedTube m) ∧
    IsConnected (Spacetime.WightmanTube.ExtendedTube m) :=
  ⟨isOpen_extendedTube m, isConnected_extendedTube m⟩

/-- **Multivariable Identity Theorem on `ForwardTube m`:** Two holomorphic functions agreeing on
a nonempty open subset of `ForwardTube m` agree on all of `ForwardTube m`. -/
theorem forwardTube_eqOn_of_open_subset {m : ℕ} {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ForwardTube m))
    (hG : DifferentiableOn ℂ G (Spacetime.WightmanTube.ForwardTube m))
    {U : Set (Fin m → (Fin 4 → ℂ))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ Spacetime.WightmanTube.ForwardTube m)
    (heq : ∀ z ∈ U, F z = G z) :
    ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, F z = G z := by
  rcases hU_ne with ⟨z₀, hz₀⟩
  intro z hz
  exact sub_eq_zero.mp (eqOn_zero_of_differentiableOn_convex_open (isOpen_forwardTube m)
    (convex_forwardTube m) (hF.sub hG) (hU_sub hz₀)
    (Filter.eventually_of_mem (hU_open.mem_nhds hz₀) fun w hw => sub_eq_zero.mpr (heq w hw)) z hz)

/-- **Multivariable Identity Theorem on `ExtendedTube m` (Open Subset):** Two holomorphic functions
on `ExtendedTube m` agreeing on any nonempty open subset `U ⊆ ExtendedTube m` agree everywhere on
`ExtendedTube m`. -/
theorem extendedTube_eqOn_of_open_subset {m : ℕ} {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ExtendedTube m))
    (hG : DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube m))
    {U : Set (Fin m → (Fin 4 → ℂ))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ Spacetime.WightmanTube.ExtendedTube m)
    (heq : ∀ z ∈ U, F z = G z) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, F z = G z := by
  rcases hU_ne with ⟨z₀, hz₀⟩
  intro z hz
  exact sub_eq_zero.mp (eqOn_zero_of_differentiableOn_connected_open (isOpen_extendedTube m)
    (isConnected_extendedTube m).isPreconnected (hF.sub hG) (hU_sub hz₀)
    (Filter.eventually_of_mem (hU_open.mem_nhds hz₀) fun w hw => sub_eq_zero.mpr (heq w hw)) z hz)

/-- **Unique Continuation from a Forward-Tube Open Set to `ExtendedTube m`.** -/
theorem extendedTube_eqOn_of_forwardTube_open {m : ℕ} {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ExtendedTube m))
    (hG : DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube m))
    {U : Set (Fin m → (Fin 4 → ℂ))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ Spacetime.WightmanTube.ForwardTube m)
    (heq : ∀ z ∈ U, F z = G z) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, F z = G z :=
  extendedTube_eqOn_of_open_subset hF hG hU_open hU_ne
    (hU_sub.trans (Spacetime.WightmanTube.forwardTube_subset_extendedTube m)) heq

/-- **Unique Continuation from `ForwardTube m` to `ExtendedTube m`.** -/
theorem extendedTube_eqOn_of_forwardTube {m : ℕ} {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ExtendedTube m))
    (hG : DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube m))
    (heq : ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, F z = G z) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, F z = G z :=
  extendedTube_eqOn_of_forwardTube_open hF hG (isOpen_forwardTube m) (nonempty_forwardTube m)
    subset_rfl heq

/-- **Unique Continuation from Real Jost Points to `ExtendedTube m`.** -/
theorem extendedTube_eqOn_of_jost {m : ℕ} {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F (Spacetime.WightmanTube.ExtendedTube m))
    (hG : DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube m))
    (heq : ∀ ξ : Fin m → (Fin 4 → ℝ), IsJostPoint m ξ → F (ofRealConfig ξ) = G (ofRealConfig ξ)) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, F z = G z := fun z hz =>
  sub_eq_zero.mp (extendedTube_identity_of_jost_zero (hF.sub hG)
    (fun ξ hξ => sub_eq_zero.mpr (heq ξ hξ)) z hz)

/-! ### Section 2: Single-Valuedness & Holomorphy Gluing (`bhw_extend_of_path_connected`) -/

open Classical in
/-- Canonical `SL(2, ℂ) × SL(2, ℂ)`-covariant extension of a forward-tube spinor function `W`
to `ExtendedTube m` (agreeing with `W` outside `ExtendedTube m`). -/
def bhwExtendSpinor {d m : ℕ} (ρ : SpinorRep d)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  if hz : z ∈ Spacetime.WightmanTube.ExtendedTube m then
    let g := Classical.choose ((mem_extendedTube_iff_sl2cPairAct z).mp hz)
    spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)
  else
    W α z

private lemma continuous_sl2c_mul_inv (g : SL2C × SL2C) :
    Continuous (fun g' : SL2C × SL2C => g' * g⁻¹) :=
  (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _).prodMk
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul continuous_const) _)

private lemma continuous_sl2c_mul_right (g : SL2C × SL2C) :
    Continuous (fun g' : SL2C × SL2C => g' * g) :=
  (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _).prodMk
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul continuous_const) _)

/-- Converts forward-tube overlap path-connectedness (joining `(1, 1)` to `(A, B)` whenever both `z`
and `(A, B) · z` lie in `ForwardTube m`) directly into `IsPathConnected (sl2cForwardFiber m z)` for
every `z ∈ ExtendedTube m`. -/
theorem isPathConnected_sl2cForwardFiber_of_overlap {m : ℕ}
    (hoverlap : ∀ {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      ∀ {A B : SL2C},
        complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z ∈
          Spacetime.WightmanTube.ForwardTube m →
        ∃ γ : Path ((1 : SL2C), (1 : SL2C)) (A, B),
          ∀ t : unitInterval,
            complexLorentzActConfig (sl2cPairToComplexLorentz (γ t)) z ∈
              Spacetime.WightmanTube.ForwardTube m) :
    ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z) := by
  intro z hz
  rw [isPathConnected_sl2cForwardFiber_iff]
  rcases hz with ⟨A₀, B₀, h₀⟩
  refine ⟨(A₀, B₀), h₀, fun g₁ hg₁ => ?_⟩
  set g₀ : SL2C × SL2C := (A₀, B₀)
  set w := complexLorentzActConfig (sl2cPairToComplexLorentz g₀) z
  have hrel : complexLorentzActConfig (sl2cPairToComplexLorentz (g₁ * g₀⁻¹)) w ∈
      Spacetime.WightmanTube.ForwardTube m := by
    have heq : complexLorentzActConfig (sl2cPairToComplexLorentz (g₁ * g₀⁻¹)) w =
        complexLorentzActConfig (sl2cPairToComplexLorentz g₁) z := by
      simp only [w, ← complexLorentzActConfig_mul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [heq]; exact hg₁
  obtain ⟨γ, hγ⟩ := hoverlap h₀ (A := (g₁ * g₀⁻¹).1) (B := (g₁ * g₀⁻¹).2) hrel
  refine ⟨{ toFun := fun t => γ t * g₀
            continuous_toFun := (continuous_sl2c_mul_right g₀).comp γ.continuous
            source' := by rw [γ.source]; exact one_mul g₀
            target' := by rw [γ.target, Prod.mk.eta]; simp }, fun t => ?_⟩
  change complexLorentzActConfig (sl2cPairToComplexLorentz (γ t * g₀)) z ∈
    Spacetime.WightmanTube.ForwardTube m
  rw [map_mul, complexLorentzActConfig_mul]
  exact hγ t

/-- **Bargmann–Hall–Wightman `n`-Point Gluing Theorem (Conditional on Fiber Path-Connectedness):**
Given a forward-tube holomorphic spinor function `W` with local complex covariance and
path-connected forward-tube fibers `sl2cForwardFiber m z`, `bhwExtendSpinor ρ W` is single-valued,
globally holomorphic on `ExtendedTube m`, agrees with `W` on `ForwardTube m`, transforms covariantly
under all of `SL(2, ℂ) × SL(2, ℂ)`, and is the unique holomorphic extension from `ForwardTube m`. -/
theorem bhw_extend_of_path_connected {d m : ℕ} {ρ : SpinorRep d}
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hloc : HasLocalComplexCovariance ρ W)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) := by
  intro W_ext
  have hsingle : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
      ∀ g₀ ∈ sl2cForwardFiber m z, ∀ g₁ ∈ sl2cForwardFiber m z,
      (fun α => spinorProdAction ρ g₀⁻¹ W α (sl2cPairActConfig g₀ z)) =
      (fun α => spinorProdAction ρ g₁⁻¹ W α (sl2cPairActConfig g₁ z)) := by
    intro z hz g₀ hg₀ g₁ hg₁
    let Φ : (SL2C × SL2C) → (Fin (m + 1) → Fin d) → ℂ :=
      fun g α => spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)
    have hloc_const : ∀ g ∈ sl2cForwardFiber m z, ∃ V : Set (SL2C × SL2C),
        IsOpen V ∧ g ∈ V ∧ ∀ g' ∈ V, Φ g' = Φ g := by
      intro g hg
      obtain ⟨U, hU_open, h1_U, hU⟩ := hloc (sl2cPairActConfig g z) hg
      refine ⟨(fun g' => g' * g⁻¹) ⁻¹' U, hU_open.preimage (continuous_sl2c_mul_inv g),
        by simpa using h1_U, fun g' hg' => funext fun α => ?_⟩
      set h := g' * g⁻¹
      have hg'_eq : g' = h * g := by simp [h, mul_assoc]
      have hact : sl2cPairActConfig g' z = sl2cPairActConfig h (sl2cPairActConfig g z) := by
        rw [hg'_eq, sl2cPairActConfig_mul]
      have hcov : ∀ β, W β (sl2cPairActConfig g' z) =
          spinorProdAction ρ h W β (sl2cPairActConfig g z) := fun β => by
        rw [hact]; exact (hU h hg').2 β
      change spinorProdAction ρ g'⁻¹ W α (sl2cPairActConfig g' z) =
        spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)
      have hsub : spinorProdAction ρ g'⁻¹ W α (sl2cPairActConfig g' z) =
          spinorProdAction ρ g'⁻¹ (fun β w => spinorProdAction ρ h W β w) α (sl2cPairActConfig g z) :=
        spinorProdAction_congr ρ g'⁻¹ hcov α
      rw [hsub, spinorProdAction_mul, hg'_eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨γ, hγ_mem⟩ := (hconn z hz).joinedIn g₀ hg₀ g₁ hg₁
    let A : Set unitInterval := { t | Φ (γ t) = Φ g₀ }
    let B : Set unitInterval := { t | Φ (γ t) ≠ Φ g₀ }
    have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => by
      obtain ⟨V, hV_open, hγt_V, hV_eq⟩ := hloc_const (γ t) (hγ_mem t)
      exact Filter.mem_of_superset ((hV_open.preimage γ.continuous).mem_nhds hγt_V)
        fun s hs => (hV_eq (γ s) hs).trans ht
    have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun t ht => by
      obtain ⟨V, hV_open, hγt_V, hV_eq⟩ := hloc_const (γ t) (hγ_mem t)
      exact Filter.mem_of_superset ((hV_open.preimage γ.continuous).mem_nhds hγt_V)
        fun s hs hEq => ht ((hV_eq (γ s) hs).symm.trans hEq)
    have hB_empty : ¬ (Set.univ ∩ B).Nonempty := fun hne => by
      obtain ⟨_, _, h1, h2⟩ := isPreconnected_univ A B hA_open hB_open
        (fun t _ => by by_cases h : Φ (γ t) = Φ g₀; exact Or.inl h; exact Or.inr h)
        ⟨0, trivial, by simp [A]⟩ hne
      exact h2 h1
    have h1_A : (1 : unitInterval) ∈ A := by
      by_contra hnot; exact hB_empty ⟨1, trivial, hnot⟩
    simpa [A, Φ] using h1_A.symm
  have hformula : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z) := by
    intro z hz g hg α
    simp only [W_ext, bhwExtendSpinor, dif_pos hz]
    exact congr_fun (hsingle z hz _ (Classical.choose_spec ((mem_extendedTube_iff_sl2cPairAct z).mp hz)) g hg) α
  have hExt_holo : ∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m) := by
    intro α z₀ hz₀
    obtain ⟨g₀, hg₀⟩ := (mem_extendedTube_iff_sl2cPairAct z₀).mp hz₀
    let V : Set (Fin m → (Fin 4 → ℂ)) := (sl2cPairActConfig g₀) ⁻¹' Spacetime.WightmanTube.ForwardTube m
    have hV_open : IsOpen V := (isOpen_forwardTube m).preimage (differentiable_sl2cPairActConfig g₀).continuous
    have hV_nhds : V ∈ 𝓝 z₀ := hV_open.mem_nhds hg₀
    have hloc_diff : DifferentiableOn ℂ (fun z => spinorProdAction ρ g₀⁻¹ W α (sl2cPairActConfig g₀ z)) V := by
      simp only [spinorProdAction]
      exact DifferentiableOn.fun_sum fun β _ =>
        ((hholo β).comp (differentiable_sl2cPairActConfig g₀).differentiableOn fun _ hz => hz).const_mul _
    have hAt : DifferentiableAt ℂ (fun z => spinorProdAction ρ g₀⁻¹ W α (sl2cPairActConfig g₀ z)) z₀ :=
      hloc_diff.differentiableAt hV_nhds
    refine (hAt.congr_of_eventuallyEq (Filter.eventually_of_mem hV_nhds fun z hz => ?_)).differentiableWithinAt
    exact hformula z ((mem_extendedTube_iff_sl2cPairAct z).mpr ⟨g₀, hz⟩) g₀ hz α
  have hExt_FT : ∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z := by
    intro α z hz
    have h1_fib : (1 : SL2C × SL2C) ∈ sl2cForwardFiber m z := by
      simpa [sl2cForwardFiber, sl2cPairActConfig_one] using hz
    rw [hformula z (Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz) 1 h1_fib α,
      inv_one, sl2cPairActConfig_one, spinorProdAction_one]
  have hExt_cov : ∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)),
      z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z := by
    intro g z hz α
    have hgz : sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ExtendedTube m :=
      extendedTube_sl2cPairAct_invariant g hz
    obtain ⟨h, hh⟩ := (mem_extendedTube_iff_sl2cPairAct (sl2cPairActConfig g z)).mp hgz
    have hhg : h * g ∈ sl2cForwardFiber m z := by
      simpa [sl2cForwardFiber, sl2cPairActConfig_mul] using hh
    rw [hformula _ hgz h hh α]
    have hrhs : spinorProdAction ρ g W_ext α z =
        spinorProdAction ρ g (fun β w => spinorProdAction ρ (h * g)⁻¹ W β w) α
          (sl2cPairActConfig (h * g) z) :=
      spinorProdAction_congr ρ g (fun β => hformula z hz (h * g) hhg β) α
    rw [hrhs, spinorProdAction_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      sl2cPairActConfig_mul]
  refine ⟨hformula, hExt_holo, hExt_FT, hExt_cov, fun W' hW'_holo hW'_FT α z hz => ?_⟩
  exact extendedTube_eqOn_of_forwardTube (hW'_holo α) (hExt_holo α)
    (fun w hw => (hW'_FT α w hw).trans (hExt_FT α w hw).symm) z hz

/-- **BHW `n`-Point Gluing from Real `SL(2, ℂ)` Covariance:** Discharges `HasLocalComplexCovariance`
via `hasLocalComplexCovariance_of_real_sl2c`. -/
theorem bhw_extend_of_real_sl2c_and_path_connected {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = spinorProdAction ρ (realSL2CEmbed A) W α z)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) :=
  bhw_extend_of_path_connected hholo (hasLocalComplexCovariance_of_real_sl2c hρ hholo hreal) hconn

/-- Scalar specialization of `bhwExtendSpinor`. -/
def bhwExtendScalar {m : ℕ} (W : (Fin m → (Fin 4 → ℂ)) → ℂ) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  bhwExtendSpinor scalarSpinorRep (fun _ => W) (fun _ => 0) z

/-- **Scalar `n`-Point BHW Gluing Theorem.** -/
theorem bhw_extend_scalar_of_path_connected {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    let W_ext := bhwExtendScalar W
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = W z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W_ext (sl2cPairActConfig g z) = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ,
      DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' z = W z) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) := by
  have hreal_sp : ∀ (A : SL2C) (α : Fin (m + 1) → Fin 1) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      (fun _ => W) α (sl2cPairActConfig (realSL2CEmbed A) z) =
        spinorProdAction scalarSpinorRep (realSL2CEmbed A) (fun _ => W) α z := fun A α z hz => by
    rw [sl2cPairActConfig_real, spinorProdAction_scalar]; exact hreal A hz
  obtain ⟨_, hdh, hft, hcov, huniq⟩ :=
    bhw_extend_of_real_sl2c_and_path_connected isHolomorphicSpinorRep_scalar (fun _ => hholo) hreal_sp hconn
  refine ⟨hdh (fun _ => 0), hft (fun _ => 0), fun g z hz => ?_, fun W' hW' hW'_ft z hz => ?_⟩
  · have h := hcov g z hz (fun _ => 0)
    simpa [bhwExtendScalar, spinorProdAction_scalar] using h
  · exact huniq (fun _ => W') (fun _ => hW') (fun _ w hw => hW'_ft w hw) (fun _ => 0) z hz

/-! ### Section 3: Direct Connection to `DynamicalCPT4D` (Forward-Tube BHW → Dynamical CPT) -/

private lemma bhwExtendSpinor_eq_on_closedForwardTube {d m : ℕ} {ρ : SpinorRep d}
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hcont : ∀ α, ContinuousOn (W α) (ClosedForwardTube m))
    (hExt_holo : ∀ α, DifferentiableOn ℂ (bhwExtendSpinor ρ W α) (Spacetime.WightmanTube.ExtendedTube m))
    (hExt_FT : ∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, bhwExtendSpinor ρ W α z = W α z) :
    (∀ α, ∀ z ∈ ClosedForwardTube m, bhwExtendSpinor ρ W α z = W α z) ∧
    (∀ α, ContinuousOn (bhwExtendSpinor ρ W α) (ClosedForwardTube m)) := by
  have heq : ∀ α, ∀ z ∈ ClosedForwardTube m, bhwExtendSpinor ρ W α z = W α z := by
    intro α z hz
    by_cases hzE : z ∈ Spacetime.WightmanTube.ExtendedTube m
    · let e₀ : Fin m → (Fin 4 → ℝ) := fun _ => ![1, 0, 0, 0]
      let γ : ℝ → (Fin m → (Fin 4 → ℂ)) := fun t => z + ((t : ℂ) * I) • ofRealConfig e₀
      have hγ_FT (t : ℝ) (ht : 0 < t) : γ t ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
        have him : imVec (γ t k) = imVec (z k) + t • ![1, 0, 0, 0] := by
          ext μ; fin_cases μ <;> simp [γ, imVec, ofRealConfig, ofRealVec, e₀]
        rw [him]
        have hzk := hz k
        refine ⟨by simp; linarith [hzk.1], ?_⟩
        have hq : minkowskiQuad (imVec (z k) + t • ![1, 0, 0, 0]) =
            minkowskiQuad (imVec (z k)) + 2 * imVec (z k) 0 * t + t ^ 2 := by
          simp [minkowskiQuad]; ring
        rw [hq]; nlinarith [hzk.1, hzk.2]
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        simpa [γ] using ((show Continuous γ by fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hγ_tendC : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[ClosedForwardTube m] z) :=
        tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, Filter.eventually_of_mem self_mem_nhdsWithin
          fun t (ht : 0 < t) => forwardTube_subset_closedForwardTube m (hγ_FT t ht)⟩
      have hlim_ext : Tendsto (fun t => bhwExtendSpinor ρ W α (γ t)) (𝓝[>] (0 : ℝ))
          (𝓝 (bhwExtendSpinor ρ W α z)) :=
        ((hExt_holo α).continuousOn.continuousAt ((isOpen_extendedTube m).mem_nhds hzE)).tendsto.comp hγ_tend
      have hlim_W : Tendsto (fun t => W α (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (W α z)) :=
        (hcont α z hz).tendsto.comp hγ_tendC
      exact tendsto_nhds_unique hlim_ext (hlim_W.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun t (ht : 0 < t) => (hExt_FT α (γ t) (hγ_FT t ht)).symm))
    · simp only [bhwExtendSpinor, dif_neg hzE]
  exact ⟨heq, fun α => (hcont α).congr (fun z hz => heq α z hz)⟩

/-- **Forward-Tube BHW → Spinor Dynamical CPT Theorem:** Discharges the extended-tube holomorphy
and `PT`-covariance hypotheses of `jost_cpt_spinor_equiv` directly from forward-tube holomorphy,
boundary continuity on `ClosedForwardTube m`, real `SL(2, ℂ)` covariance, and fiber path-connectedness. -/
theorem forwardTube_bhw_cpt_spinor_equiv {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hcont : ∀ α, ContinuousOn (W α) (ClosedForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = spinorProdAction ρ (realSL2CEmbed A) W α z)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    SatisfiesSpinorWLC W η ↔
      ∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
        W α (ofRealConfig (diffConfig x)) =
          η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k))
            (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) := by
  obtain ⟨_, hExt_holo, hExt_FT, hExt_cov, _⟩ :=
    bhw_extend_of_real_sl2c_and_path_connected hρ hholo hreal hconn
  obtain ⟨hExt_CFT, hExt_cont⟩ := bhwExtendSpinor_eq_on_closedForwardTube hcont hExt_holo hExt_FT
  have hpt : ∀ (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)),
      z ∈ Spacetime.WightmanTube.ExtendedTube m →
      bhwExtendSpinor ρ W α (-z) = spinorProdAction ρ (-1, 1) (bhwExtendSpinor ρ W) α z := by
    intro α z hz
    rw [← sl2cPairActConfig_neg_one_one z]
    exact hExt_cov (-1, 1) z hz α
  have hequiv := jost_cpt_spinor_equiv (W := bhwExtendSpinor ρ W) (η := η) hExt_holo hExt_cont hpt
  have hreal_eq (α : Fin (m + 1) → Fin d) (ξ : Fin m → Momentum) :
      bhwExtendSpinor ρ W α (ofRealConfig ξ) = W α (ofRealConfig ξ) :=
    hExt_CFT α (ofRealConfig ξ) (ofRealConfig_mem_closedForwardTube ξ)
  have hwlc_iff : SatisfiesSpinorWLC (bhwExtendSpinor ρ W) η ↔ SatisfiesSpinorWLC W η := by
    simp only [SatisfiesSpinorWLC, hreal_eq]
  have hcpt_iff :
      (∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
        bhwExtendSpinor ρ W α (ofRealConfig (diffConfig x)) =
          η * spinorProdAction ρ (-1, 1) (bhwExtendSpinor ρ W) (fun k => α (Fin.rev k))
            (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) ↔
      (∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
        W α (ofRealConfig (diffConfig x)) =
          η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k))
            (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) := by
    simp only [spinorProdAction, hreal_eq]
  exact hwlc_iff.symm.trans (hequiv.trans hcpt_iff)

/-- **Forward-Tube BHW → Scalar Dynamical CPT Theorem:** Discharges the extended-tube holomorphy
and extended-tube Lorentz-invariance hypotheses of `jost_cpt_wightman_equiv` directly from
forward-tube holomorphy, boundary continuity, real `SO⁺(1, 3)` invariance, and fiber path-connectedness. -/
theorem forwardTube_bhw_cpt_wightman_equiv {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ForwardTube m))
    (hcont : ContinuousOn W (ClosedForwardTube m))
    (hreal : ∀ (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    SatisfiesWLC m W η ↔
      ∀ x : Fin (m + 1) → Momentum,
        W (ofRealConfig (diffConfig x)) = η * W (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) := by
  have hreal_sp : ∀ (A : SL2C) (α : Fin (m + 1) → Fin 1) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      (fun _ => W) α (sl2cPairActConfig (realSL2CEmbed A) z) =
        spinorProdAction scalarSpinorRep (realSL2CEmbed A) (fun _ => W) α z := fun A α z hz => by
    rw [sl2cPairActConfig_real, spinorProdAction_scalar]; exact hreal A hz
  have hsp := forwardTube_bhw_cpt_spinor_equiv (ρ := scalarSpinorRep) (W := fun _ => W) (η := η)
    isHolomorphicSpinorRep_scalar (fun _ => hholo) (fun _ => hcont) hreal_sp hconn
  simp only [SatisfiesSpinorWLC, SatisfiesWLC, spinorProdAction_scalar] at hsp ⊢
  constructor
  · intro hwlc x; exact hsp.mp (fun _ ξ hξ => hwlc ξ hξ) (fun _ => 0) x
  · intro hcpt ξ hξ; exact hsp.mpr (fun _ x => hcpt x) (fun _ => 0) ξ hξ

/-! ### Section 4: Concrete Non-Vacuous Witnesses (`m = 2` Polynomial & `m = 0` Unconditional BHW) -/

/-- Non-constant complex Lorentz-invariant polynomial `W(z₀, z₁) = z₀ · z₁` on `(ℂ⁴)²`. -/
def twoPointPolyW (z : Fin 2 → (Fin 4 → ℂ)) : ℂ := minkowskiBilinC (z 0) (z 1)

/-- Concrete non-vacuous `m = 2` witness: `twoPointPolyW` is non-constant, globally holomorphic on
`ExtendedTube 2`, continuous on `ClosedForwardTube 2`, satisfies real `SL(2, ℂ)` invariance and
unconditional local complex covariance on `ForwardTube 2`, obeys unique holomorphic continuation
from `ForwardTube 2` and from real Jost points, and satisfies both WLC and global CPT symmetry. -/
theorem twoPointPolyW_witness :
    (twoPointPolyW (fun _ => ![I, 0, 0, 0]) ≠ twoPointPolyW 0) ∧
    DifferentiableOn ℂ twoPointPolyW (Spacetime.WightmanTube.ExtendedTube 2) ∧
    ContinuousOn twoPointPolyW (ClosedForwardTube 2) ∧
    HasLocalComplexCovariance scalarSpinorRep (fun (_ : Fin 3 → Fin 1) => twoPointPolyW) ∧
    (∀ G : (Fin 2 → (Fin 4 → ℂ)) → ℂ,
      DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube 2) →
      (∀ ξ : Fin 2 → (Fin 4 → ℝ), IsJostPoint 2 ξ → G (ofRealConfig ξ) = twoPointPolyW (ofRealConfig ξ)) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2, G z = twoPointPolyW z) ∧
    SatisfiesWLC 2 twoPointPolyW 1 ∧
    (∀ x : Fin 3 → Momentum,
      twoPointPolyW (ofRealConfig (diffConfig x)) =
        1 * twoPointPolyW (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) := by
  have hcoord (k : Fin 2) (μ : Fin 4) : Differentiable ℂ (fun z : Fin 2 → (Fin 4 → ℂ) => z k μ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) k)).differentiable
  have hdiff : Differentiable ℂ twoPointPolyW := by
    unfold twoPointPolyW minkowskiBilinC
    exact ((((hcoord 0 0).mul (hcoord 1 0)).sub ((hcoord 0 1).mul (hcoord 1 1))).sub
      ((hcoord 0 2).mul (hcoord 1 2))).sub ((hcoord 0 3).mul (hcoord 1 3))
  have hinv (Λ : ComplexLorentzGroup) (z : Fin 2 → (Fin 4 → ℂ)) :
      twoPointPolyW (complexLorentzActConfig Λ z) = twoPointPolyW z :=
    complexLorentz_preserves_bilin Λ (z 0) (z 1)
  have hloc : HasLocalComplexCovariance scalarSpinorRep (fun (_ : Fin 3 → Fin 1) => twoPointPolyW) :=
    hasLocalComplexCovariance_of_real_sl2c isHolomorphicSpinorRep_scalar
      (fun _ => hdiff.differentiableOn)
      (fun A _ z _ => by rw [sl2cPairActConfig_real, spinorProdAction_scalar]; exact hinv _ z)
  have hwlc : SatisfiesWLC 2 twoPointPolyW 1 := fun ξ _ => by
    simp only [one_mul, twoPointPolyW, ofRealConfig, ofRealVec, revRealConfig, Pi.neg_apply,
      minkowskiBilinC]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
    rw [h0, h1]; push_cast; ring
  have hcpt := (jost_cpt_wightman_equiv hdiff.differentiableOn hdiff.continuous.continuousOn
    (fun A z _ => hinv _ z)).mp hwlc
  refine ⟨by simp [twoPointPolyW, minkowskiBilinC], hdiff.differentiableOn,
    hdiff.continuous.continuousOn, hloc,
    fun G hG hG_jost z hz => extendedTube_eqOn_of_jost hG hdiff.differentiableOn hG_jost z hz,
    hwlc, hcpt⟩

/-- Unconditional end-to-end witness for `bhw_extend_scalar_of_path_connected` and
`forwardTube_bhw_cpt_wightman_equiv` at `m = 0` (where every fiber equals `SL(2, ℂ)²`). -/
theorem bhw_extend_m0_witness :
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 0,
      bhwExtendScalar (fun _ : Fin 0 → (Fin 4 → ℂ) => (1 : ℂ)) z = 1) ∧
    (SatisfiesWLC 0 (fun _ => (1 : ℂ)) 1 ↔
      ∀ _ : Fin 1 → Momentum, (1 : ℂ) = 1 * (1 : ℂ)) := by
  have hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 0, IsPathConnected (sl2cForwardFiber 0 z) := by
    intro z _
    have huniv : sl2cForwardFiber 0 z = Set.univ := Set.eq_univ_iff_forall.mpr fun _ k => Fin.elim0 k
    rw [huniv]; exact isPathConnected_sl2c_prod
  have hbhw := bhw_extend_scalar_of_path_connected (W := fun _ : Fin 0 → (Fin 4 → ℂ) => (1 : ℂ))
    (differentiableOn_const 1) (fun _ _ _ => rfl) hconn
  have hcpt := forwardTube_bhw_cpt_wightman_equiv (W := fun _ : Fin 0 → (Fin 4 → ℂ) => (1 : ℂ)) (η := 1)
    (differentiableOn_const 1) continuousOn_const (fun _ _ _ => rfl) hconn
  exact ⟨fun z hz => (hbhw.2.2.2 (fun _ => 1) (differentiableOn_const 1) (fun _ _ => rfl) z hz).symm, hcpt⟩

end
end SymmetryPhysics.Spacetime.Wightman
