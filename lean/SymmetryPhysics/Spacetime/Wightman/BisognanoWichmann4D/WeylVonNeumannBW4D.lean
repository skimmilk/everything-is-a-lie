/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.WeylVonNeumannAlg4D

/-!
# 4D Bisognano–Wichmann Theorem for `𝒜_W(W_R)` and `ℛ(W_R)`, Triple Closure Equality, and 4D Haag Wedge Duality

Proves the full Fock-space Bisognano–Wichmann theorem for the **bounded Weyl *-algebra
`𝒜_W(W_R)`** (`weylAlgR hm`) and its **von Neumann bicommutant `ℛ(W_R) = 𝒜_W(W_R)''`**
(`wedgeVNAlgR hm`), establishes exact graph-closure equality across all three wedge algebras
(`𝒫(W_R)`, `𝒜_W(W_R)`, and `ℛ(W_R)`), and proves full 4D Haag wedge duality `ℛ(W_R)' = ℛ(W_L)`.

Main results:
1. **Universal `J · Δ^{1/2}` Inclusion (`commutant_weylAlgL_mem_deltaHalfDomain`):**
   Every `A ∈ (𝒜_W(W_L))'` (in particular every `A ∈ ℛ(W_R)`) satisfies `A Ω ∈ dom(Δ^{1/2})`
   and `J Δ^{1/2} (A Ω) = A† Ω`.
2. **Exact Triple Closure Equality (`triple_tomita_closure_eq`):**
   `closure (polyTomitaGraph hm) = closure (weylTomitaGraph hm) = closure (vnTomitaGraph hm) = graph (J · Δ^{1/2})`.
3. **Full 4D Haag Wedge Duality (`haag_wedge_duality_4d`):**
   `opCommutant (wedgeVNAlgR hm) = wedgeVNAlgL hm` and `opCommutant (wedgeVNAlgL hm) = wedgeVNAlgR hm`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma inner_eq_of_closure_graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set (E × E)} {a b : E} (hS : ∀ p ∈ S, ⟪p.2, a⟫_ℂ = ⟪p.1, b⟫_ℂ)
    {p : E × E} (hp : p ∈ closure S) : ⟪p.2, a⟫_ℂ = ⟪p.1, b⟫_ℂ :=
  (isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)).closure_subset_iff.mpr hS hp

private lemma op_eq_zero_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set E} (hS : Dense S) {A : E →L[ℂ] E} (h0 : ∀ x ∈ S, A x = 0) : A = 0 :=
  ContinuousLinearMap.ext fun x =>
    (isClosed_eq A.continuous continuous_const).closure_subset_iff.mpr h0 (hS x)

private lemma clmAdj_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x y : E) : ⟪clmAdj A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left A y x

private lemma clmAdj_inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x y : E) : ⟪x, clmAdj A y⟫_ℂ = ⟪A x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right A x y

private lemma eq_of_dense_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set E} (hS : Dense S) {a b : E} (h : ∀ x ∈ S, ⟪x, a⟫_ℂ = ⟪x, b⟫_ℂ) : a = b :=
  sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℂ)).mp <|
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
      (fun x hx => by change ⟪x, a - b⟫_ℂ = 0; rw [inner_sub_right, h x hx, sub_self]) (hS (a - b))

private lemma clm_comm_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set E} (hS : Dense S) {A B : E →L[ℂ] E} (h : ∀ x ∈ S, A (B x) = B (A x)) :
    A.comp B = B.comp A :=
  ContinuousLinearMap.ext fun x =>
    (isClosed_eq (A.continuous.comp B.continuous) (B.continuous.comp A.continuous)).closure_subset_iff.mpr h (hS x)

private lemma inner_op_closure_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set (E × E)} {A D : E →L[ℂ] E} {v : E}
    (hS : ∀ p ∈ S, ⟪D v, A p.1⟫_ℂ = ⟪D p.2, A v⟫_ℂ)
    {p : E × E} (hp : p ∈ closure S) : ⟪D v, A p.1⟫_ℂ = ⟪D p.2, A v⟫_ℂ :=
  (isClosed_eq (continuous_const.inner (A.continuous.comp continuous_fst))
    ((D.continuous.comp continuous_snd).inner continuous_const)).closure_subset_iff.mpr hS hp

private lemma commutant_weylAlgL_core_inner {m : ℝ} (hm : 0 < m)
    {A : FockOp m} (hA : A ∈ opCommutant (weylAlgL hm))
    {B : FockOp m} (hB : B ∈ weylAlgR hm) (hBd : B (bosonicFockVac m) ∈ fockDeltaHalfDomain hm) :
    ⟪fockDeltaHalf hm ⟨B (bosonicFockVac m), hBd⟩, A (bosonicFockVac m)⟫_ℂ =
      ⟪B (bosonicFockVac m), wedgeConjFock hm (clmAdj A (bosonicFockVac m))⟫_ℂ :=
  (weylAlgR_mem_deltaHalfDomain hm hB).elim fun hBd' hBeq =>
    let hδB : fockDeltaHalf hm ⟨B (bosonicFockVac m), hBd⟩ = (conjByJ hm (clmAdj B)) (bosonicFockVac m) :=
      ((congr_arg (fockDeltaHalf hm) (Subtype.ext rfl)).trans
        ((wedgeConjFock_involutive hm (fockDeltaHalf hm ⟨B (bosonicFockVac m), hBd'⟩)).symm.trans
          (congr_arg (wedgeConjFock hm) hBeq))).trans
        (congr_arg (wedgeConjFock hm) (congr_arg (clmAdj B) (wedgeConjFock_vac hm).symm))
    let hJB_L : conjByJ hm B ∈ weylAlgL hm := conjByJ_maps_weylAlgR hm hB
    let hcommB : A ((conjByJ hm B) (bosonicFockVac m)) = (conjByJ hm B) (A (bosonicFockVac m)) :=
      congr_arg (fun T : FockOp m => T (bosonicFockVac m)) (hA (conjByJ hm B) hJB_L)
    let hJBB : wedgeConjFock hm ((conjByJ hm B) (bosonicFockVac m)) = B (bosonicFockVac m) :=
      (wedgeConjFock_involutive hm _).trans (congr_arg B (wedgeConjFock_vac hm))
    let hadj : clmAdj (conjByJ hm (clmAdj B)) = conjByJ hm B :=
      (conjByJ_adjoint hm (clmAdj B)).trans (congr_arg (conjByJ hm) (clmAdj_adj B))
    let h1 : ⟪(conjByJ hm (clmAdj B)) (bosonicFockVac m), A (bosonicFockVac m)⟫_ℂ =
        ⟪bosonicFockVac m, (conjByJ hm B) (A (bosonicFockVac m))⟫_ℂ :=
      (clmAdj_inner_right (conjByJ hm (clmAdj B)) _ _).symm.trans
        (congr_arg (fun T : FockOp m => ⟪bosonicFockVac m, T (A (bosonicFockVac m))⟫_ℂ) hadj)
    (congr_arg (fun v => ⟪v, A (bosonicFockVac m)⟫_ℂ) hδB).trans <|
      h1.trans <|
      (congr_arg (fun v => ⟪bosonicFockVac m, v⟫_ℂ) hcommB.symm).trans <|
      (clmAdj_inner_left A _ _).symm.trans <|
      (wedgeConjFock_inner hm _ _).symm.trans <|
      congr_arg (fun v => ⟪v, wedgeConjFock hm (clmAdj A (bosonicFockVac m))⟫_ℂ) hJBB

/-- **Universal `J · Δ^{1/2}` Inclusion on `(𝒜_W(W_L))'` (hence on `ℛ(W_R)`):**
Every bounded operator `A ∈ (𝒜_W(W_L))'` satisfies `A Ω ∈ dom(Δ^{1/2})` and `J Δ^{1/2} (A Ω) = A† Ω`. -/
theorem commutant_weylAlgL_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m)
    {A : FockOp m} (hA : A ∈ opCommutant (weylAlgL hm)) :
    ∃ hdom : A (bosonicFockVac m) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨A (bosonicFockVac m), hdom⟩) = clmAdj A (bosonicFockVac m) := by
  have hsubR : weylVacSubmoduleR hm ≤ fockDeltaHalfDomain hm := fun _ hΦ =>
    ((mem_weylVacSubmoduleR hm).mp hΦ).elim fun B hB =>
      Eq.mp (congr_arg (· ∈ fockDeltaHalfDomain hm) hB.2) (weylAlgR_mem_deltaHalfDomain hm hB.1).1
  have hcore_eq : ∀ Φ : BosonicFockHilbert m, (hΦ : Φ ∈ weylVacSubmoduleR hm) →
      ⟪fockDeltaHalf hm ⟨Φ, hsubR hΦ⟩, A (bosonicFockVac m)⟫_ℂ = ⟪Φ, wedgeConjFock hm (clmAdj A (bosonicFockVac m))⟫_ℂ :=
    fun Φ hΦ => ((mem_weylVacSubmoduleR hm).mp hΦ).elim fun B hB =>
      let hBd : B (bosonicFockVac m) ∈ fockDeltaHalfDomain hm := (weylAlgR_mem_deltaHalfDomain hm hB.1).1
      (congr_arg (fun u : fockDeltaHalfDomain hm => ⟪fockDeltaHalf hm u, A (bosonicFockVac m)⟫_ℂ)
        (Subtype.ext hB.2.symm)).trans <|
      (commutant_weylAlgL_core_inner hm hA hB.1 hBd).trans <|
      congr_arg (fun v => ⟪v, wedgeConjFock hm (clmAdj A (bosonicFockVac m))⟫_ℂ) hB.2
  have hcore := fockDeltaHalf_core_of_dense_invariant hm (weylVacSubmoduleR hm) hsubR
    (weylVacSubmoduleR_dense hm) (fun t _ hΦ =>
      ((mem_weylVacSubmoduleR hm).mp hΦ).elim fun B hB =>
        (mem_weylVacSubmoduleR hm).mpr ⟨boostAut hm (-2 * Real.pi * t) B, boostAut_preserves_weylAlgR hm _ hB.1,
          (congr_arg (boostFock hm (-2 * Real.pi * t)) (congr_arg B (boostFock_vac hm _))).trans
            (congr_arg (boostFock hm (-2 * Real.pi * t)) hB.2)⟩)
  have hadj_all : ∀ u : fockDeltaHalfDomain hm,
      ⟪fockDeltaHalf hm u, A (bosonicFockVac m)⟫_ℂ = ⟪u.1, wedgeConjFock hm (clmAdj A (bosonicFockVac m))⟫_ℂ := fun u =>
    inner_eq_of_closure_graph
      (fun p hp => hp.elim fun hx hy => (congr_arg (fun v => ⟪v, A (bosonicFockVac m)⟫_ℂ) hy.symm).trans (hcore_eq p.1 hx))
      ((Set.ext_iff.mp hcore (u.1, fockDeltaHalf hm u)).mpr ⟨u.2, rfl⟩)
  exact (fockDeltaHalf_selfAdjoint hm hadj_all).elim fun hdom hδeq =>
    ⟨hdom, (congr_arg (wedgeConjFock hm) hδeq).trans (wedgeConjFock_involutive hm _)⟩

private lemma fock_deltaInvHalf_transport {m : ℝ} (hm : 0 < m) {x x' y y' : BosonicFockHilbert m}
    (hx : x = x') (hy : y = y')
    (h : ∃ hd : x' ∈ fockDeltaInvHalfDomain hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨x', hd⟩) = y') :
    ∃ hd : x ∈ fockDeltaInvHalfDomain hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨x, hd⟩) = y := by
  subst hx; subst hy; exact h

private lemma fock_deltaInvHalf_of_conjByJ {m : ℝ} (hm : 0 < m) (X : FockOp m)
    (h : ∃ hx : (conjByJ hm X) (bosonicFockVac m) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨(conjByJ hm X) (bosonicFockVac m), hx⟩) =
        clmAdj (conjByJ hm X) (bosonicFockVac m)) :
    ∃ hdom : X (bosonicFockVac m) ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨X (bosonicFockVac m), hdom⟩) = clmAdj X (bosonicFockVac m) :=
  let hJx : X (bosonicFockVac m) = wedgeConjFock hm ((conjByJ hm X) (bosonicFockVac m)) :=
    ((wedgeConjFock_involutive hm _).trans (congr_arg X (wedgeConjFock_vac hm))).symm
  let hJy : clmAdj X (bosonicFockVac m) = wedgeConjFock hm (clmAdj (conjByJ hm X) (bosonicFockVac m)) :=
    ((congr_arg (fun T : FockOp m => wedgeConjFock hm (T (bosonicFockVac m))) (conjByJ_adjoint hm X)).trans
      ((wedgeConjFock_involutive hm _).trans (congr_arg (clmAdj X) (wedgeConjFock_vac hm)))).symm
  h.elim fun hx heq =>
    fock_deltaInvHalf_transport hm hJx hJy
      ⟨wedgeConjFock_mem_deltaInvHalfDomain hm hx,
        (congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaHalf_eq hm ⟨_, hx⟩).symm).trans
          (congr_arg (wedgeConjFock hm) heq)⟩

theorem commutant_weylAlgR_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m)
    {X : FockOp m} (hX : X ∈ opCommutant (weylAlgR hm)) :
    ∃ hdom : X (bosonicFockVac m) ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨X (bosonicFockVac m), hdom⟩) = clmAdj X (bosonicFockVac m) := by
  have hJX : conjByJ hm X ∈ opCommutant (weylAlgL hm) := fun B hB =>
    let h1 := congr_arg (conjByJ hm) (hX (conjByJ hm B) (conjByJ_maps_weylAlgL hm hB))
    ((conjByJ_comp hm X (conjByJ hm B)).symm.trans (h1.trans (conjByJ_comp hm (conjByJ hm B) X))).trans
      (congr_arg (fun T => T.comp (conjByJ hm X)) (conjByJ_involutive hm B))
      |> fun h2 => (congr_arg (fun T => (conjByJ hm X).comp T) (conjByJ_involutive hm B)).symm.trans h2
  exact fock_deltaInvHalf_of_conjByJ hm X (commutant_weylAlgL_mem_deltaHalfDomain hm hJX)

/-- **Genuine Tomita Operator Graphs for `𝒜_W(W_R)` and `ℛ(W_R)`:**
`S_{𝒜_W}(A Ω) := A† Ω` and `S_ℛ(A Ω) := A† Ω`. -/
def weylTomitaGraph {m : ℝ} (hm : 0 < m) : Set (BosonicFockHilbert m × BosonicFockHilbert m) :=
  { p | ∃ A ∈ weylAlgR hm, A (bosonicFockVac m) = p.1 ∧ A.adjoint (bosonicFockVac m) = p.2 }

def vnTomitaGraph {m : ℝ} (hm : 0 < m) : Set (BosonicFockHilbert m × BosonicFockHilbert m) :=
  { p | ∃ A ∈ wedgeVNAlgR hm, A (bosonicFockVac m) = p.1 ∧ A.adjoint (bosonicFockVac m) = p.2 }

theorem vn_separating_rightWedge {m : ℝ} (hm : 0 < m) {A : FockOp m}
    (hA : A ∈ opCommutant (weylAlgL hm)) (hvac : A (bosonicFockVac m) = 0) : A = 0 :=
  op_eq_zero_of_dense (weylVacSubmoduleL_dense hm) fun _ hΦ => by
    rcases (mem_weylVacSubmoduleL hm).mp hΦ with ⟨B, hB, rfl⟩
    have hc := congr_arg (fun T : FockOp m => T (bosonicFockVac m)) (hA B hB)
    exact hc.trans ((congr_arg B hvac).trans B.map_zero)

theorem vnTomitaGraph_singleValued {m : ℝ} (hm : 0 < m)
    {Φ Ψ₁ Ψ₂ : BosonicFockHilbert m}
    (h1 : (Φ, Ψ₁) ∈ vnTomitaGraph hm) (h2 : (Φ, Ψ₂) ∈ vnTomitaGraph hm) : Ψ₁ = Ψ₂ := by
  rcases h1 with ⟨A₁, hA₁, h1v, h1a⟩; rcases h2 with ⟨A₂, hA₂, h2v, h2a⟩
  have hcommL : wedgeVNAlgR hm ⊆ opCommutant (weylAlgL hm) :=
    opCommutant_anti (weylAlgL_subset_commutant_weylAlgR hm)
  have hsub_comm : clmSub A₁ A₂ ∈ opCommutant (weylAlgL hm) := fun B hB =>
    ContinuousLinearMap.ext fun Ψ => by
      change A₁ (B Ψ) - A₂ (B Ψ) = B (A₁ Ψ - A₂ Ψ)
      have hc1 : A₁ (B Ψ) = B (A₁ Ψ) := congr_arg (fun T : FockOp m => T Ψ) (hcommL hA₁ B hB)
      have hc2 : A₂ (B Ψ) = B (A₂ Ψ) := congr_arg (fun T : FockOp m => T Ψ) (hcommL hA₂ B hB)
      exact (congr_arg₂ (· - ·) hc1 hc2).trans (B.map_sub (A₁ Ψ) (A₂ Ψ)).symm
  have hvac0 : clmSub A₁ A₂ (bosonicFockVac m) = 0 := (congr_arg₂ (· - ·) h1v h2v).trans (sub_self Φ)
  have h0 : A₁ = A₂ := clmSub_eq_zero (vn_separating_rightWedge hm hsub_comm hvac0)
  subst h0; exact h1a.symm.trans h2a

/-- **Exact Triple Closure Equality (`\overline{S_𝒫} = \overline{S_{𝒜_W}} = \overline{S_ℛ} = J · Δ^{1/2}`):**
The genuine Tomita operators for the unbounded polynomial wedge algebra `𝒫(W_R)`, the bounded
Weyl *-algebra `𝒜_W(W_R)`, and the von Neumann bicommutant `ℛ(W_R) = 𝒜_W(W_R)''` all have the
exact same graph closure in `BosonicFockHilbert m × BosonicFockHilbert m`, equal to the graph of
`J · Δ^{1/2}`. -/
theorem triple_tomita_closure_eq {m : ℝ} (hm : 0 < m) :
    closure (polyTomitaGraph hm) =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 } ∧
    closure (weylTomitaGraph hm) =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 } ∧
    closure (vnTomitaGraph hm) =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 } := by
  set G := { p : BosonicFockHilbert m × BosonicFockHilbert m |
    ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 }
  have hsubR : weylVacSubmoduleR hm ≤ fockDeltaHalfDomain hm := fun _ hΦ =>
    ((mem_weylVacSubmoduleR hm).mp hΦ).elim fun B hB => hB.2 ▸ (weylAlgR_mem_deltaHalfDomain hm hB.1).1
  have hweyl_eq : weylTomitaGraph hm =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ weylVacSubmoduleR hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, hsubR h⟩) = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨A, hA, hAx, hAy⟩; dsimp only at hAx hAy
      exact ⟨(mem_weylVacSubmoduleR hm).mpr ⟨A, hA, hAx⟩,
        (congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaHalf hm) (Subtype.ext hAx.symm))).trans
          ((weylAlgR_mem_deltaHalfDomain hm hA).2.trans hAy)⟩
    · rintro ⟨hmem, hy⟩; dsimp only at hy
      rcases (mem_weylVacSubmoduleR hm).mp hmem with ⟨A, hA, hAx⟩
      exact ⟨A, hA, hAx, (weylAlgR_mem_deltaHalfDomain hm hA).2.symm.trans
        ((congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaHalf hm) (Subtype.ext hAx))).trans hy)⟩
  have hweyl_cl : closure (weylTomitaGraph hm) = G := by
    rw [hweyl_eq]
    exact fockWedgeConjDeltaHalf_core_of_dense_invariant hm (weylVacSubmoduleR hm) hsubR
      (weylVacSubmoduleR_dense hm) (fun t _ hΦ => by
        rcases (mem_weylVacSubmoduleR hm).mp hΦ with ⟨B, hB, rfl⟩
        refine (mem_weylVacSubmoduleR hm).mpr ⟨boostAut hm (-2 * Real.pi * t) B, boostAut_preserves_weylAlgR hm _ hB, ?_⟩
        exact congr_arg (boostFock hm (-2 * Real.pi * t)) (congr_arg B (boostFock_vac hm _)))
  have hvn_sub_G : vnTomitaGraph hm ⊆ G := by
    rintro ⟨x, y⟩ ⟨A, hA, hAx, hAy⟩; dsimp only at hAx hAy; subst hAx; subst hAy
    exact commutant_weylAlgL_mem_deltaHalfDomain hm (opCommutant_anti (weylAlgL_subset_commutant_weylAlgR hm) hA)
  have hweyl_sub_vn : weylTomitaGraph hm ⊆ vnTomitaGraph hm := by
    rintro ⟨x, y⟩ ⟨A, hA, h1, h2⟩; exact ⟨A, subset_bicommutant (weylAlgR hm) hA, h1, h2⟩
  have hvn_cl : closure (vnTomitaGraph hm) = G :=
    Set.Subset.antisymm ((wedgeConjFock_deltaHalf_closed hm).closure_subset_iff.mpr hvn_sub_G)
      (hweyl_cl ▸ closure_mono hweyl_sub_vn)
  exact ⟨poly_bisognano_wichmann hm, hweyl_cl, hvn_cl⟩

private lemma leftWeylTomita_core {m : ℝ} (hm : 0 < m) :
    closure { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ B ∈ weylAlgL hm, B (bosonicFockVac m) = p.1 ∧ clmAdj B (bosonicFockVac m) = p.2 } =
    { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockDeltaInvHalfDomain hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨p.1, h⟩) = p.2 } := by
  have hsubL : weylVacSubmoduleL hm ≤ fockDeltaInvHalfDomain hm := fun _ hΦ =>
    ((mem_weylVacSubmoduleL hm).mp hΦ).elim fun B hB =>
      Eq.mp (congr_arg (· ∈ fockDeltaInvHalfDomain hm) hB.2)
        (commutant_weylAlgR_mem_deltaInvHalfDomain hm (weylAlgL_subset_commutant_weylAlgR hm hB.1)).1
  have heqL : { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ B ∈ weylAlgL hm, B (bosonicFockVac m) = p.1 ∧ clmAdj B (bosonicFockVac m) = p.2 } =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ weylVacSubmoduleL hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨p.1, hsubL h⟩) = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨B, hB, hBx, hBy⟩; dsimp only at hBx hBy
      exact ⟨(mem_weylVacSubmoduleL hm).mpr ⟨B, hB, hBx⟩,
        (congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaInvHalf hm) (Subtype.ext hBx.symm))).trans
          ((commutant_weylAlgR_mem_deltaInvHalfDomain hm (weylAlgL_subset_commutant_weylAlgR hm hB)).2.trans hBy)⟩
    · rintro ⟨hmem, hy⟩; dsimp only at hy
      rcases (mem_weylVacSubmoduleL hm).mp hmem with ⟨B, hB, hBx⟩
      exact ⟨B, hB, hBx, (commutant_weylAlgR_mem_deltaInvHalfDomain hm (weylAlgL_subset_commutant_weylAlgR hm hB)).2.symm.trans
        ((congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaInvHalf hm) (Subtype.ext hBx))).trans hy)⟩
  rw [heqL]
  refine fockWedgeConjDeltaInvHalf_core_of_dense_invariant hm (weylVacSubmoduleL hm) hsubL
    (weylVacSubmoduleL_dense hm) fun t _ hΦ =>
      ((mem_weylVacSubmoduleL hm).mp hΦ).elim fun B hB =>
        let hboost_L : conjByJ hm (boostAut hm (-2 * Real.pi * t) (conjByJ hm B)) ∈ weylAlgL hm :=
          conjByJ_maps_weylAlgR hm (boostAut_preserves_weylAlgR hm _ (conjByJ_maps_weylAlgL hm hB.1))
        let hstep1 : boostFock hm (-(-2 * Real.pi * t)) (wedgeConjFock hm (bosonicFockVac m)) = bosonicFockVac m :=
          (congr_arg (boostFock hm _) (wedgeConjFock_vac hm)).trans (boostFock_vac hm _)
        let hstep2 : wedgeConjFock hm (boostFock hm (-2 * Real.pi * t)
            (wedgeConjFock hm (B (wedgeConjFock hm (boostFock hm (-(-2 * Real.pi * t)) (wedgeConjFock hm (bosonicFockVac m))))))) =
            boostFock hm (-2 * Real.pi * t) (B (bosonicFockVac m)) :=
          (congr_arg (wedgeConjFock hm) (congr_arg (boostFock hm (-2 * Real.pi * t))
            (congr_arg (wedgeConjFock hm) (congr_arg B ((congr_arg (wedgeConjFock hm) hstep1).trans (wedgeConjFock_vac hm)))))).trans <|
          (wedgeConjFock_comm_boost hm (-2 * Real.pi * t) _).trans <|
          congr_arg (boostFock hm (-2 * Real.pi * t)) (wedgeConjFock_involutive hm (B (bosonicFockVac m)))
        (mem_weylVacSubmoduleL hm).mpr ⟨conjByJ hm (boostAut hm (-2 * Real.pi * t) (conjByJ hm B)), hboost_L,
          hstep2.trans (congr_arg (boostFock hm (-2 * Real.pi * t)) hB.2)⟩

/-- **Full 4D Haag Wedge Duality (`ℛ(W_R)' = ℛ(W_L)` and `ℛ(W_L)' = ℛ(W_R)`):**
For the 4D free massive Klein–Gordon scalar field (`m > 0`), the commutant of the right-wedge
von Neumann algebra `ℛ(W_R) = 𝒜_W(W_R)''` equals the left-wedge von Neumann algebra `ℛ(W_L)`. -/
theorem haag_wedge_duality_4d {m : ℝ} (hm : 0 < m) :
    opCommutant (wedgeVNAlgR hm) = wedgeVNAlgL hm ∧
    opCommutant (wedgeVNAlgL hm) = wedgeVNAlgR hm := by
  have hsub_RL : wedgeVNAlgR hm ⊆ opCommutant (wedgeVNAlgL hm) :=
    opCommutant_anti (Eq.mp (congr_arg (wedgeVNAlgL hm ⊆ ·) (opCommutant_tricomm (weylAlgR hm)))
      (opCommutant_anti (opCommutant_anti (weylAlgL_subset_commutant_weylAlgR hm))))
  have hRL : opCommutant (wedgeVNAlgL hm) = wedgeVNAlgR hm := by
    refine Set.Subset.antisymm (fun A hA => ?_) hsub_RL
    have hA_comm_L : A ∈ opCommutant (weylAlgL hm) := opCommutant_anti (subset_bicommutant (weylAlgL hm)) hA
    have hcomm_vac : ∀ X ∈ opCommutant (wedgeVNAlgR hm), A (X (bosonicFockVac m)) = X (A (bosonicFockVac m)) := fun X hX => by
      have hX_commR : X ∈ opCommutant (weylAlgR hm) := opCommutant_anti (subset_bicommutant (weylAlgR hm)) hX
      have hX_cl : (X (bosonicFockVac m), clmAdj X (bosonicFockVac m)) ∈
          closure { p : BosonicFockHilbert m × BosonicFockHilbert m |
            ∃ B ∈ weylAlgL hm, B (bosonicFockVac m) = p.1 ∧ clmAdj B (bosonicFockVac m) = p.2 } :=
        (Set.ext_iff.mp (leftWeylTomita_core hm) (X (bosonicFockVac m), clmAdj X (bosonicFockVac m))).mpr
          (commutant_weylAlgR_mem_deltaInvHalfDomain hm hX_commR)
      have hinner_D (D : FockOp m) (hD : D ∈ wedgeVNAlgR hm) :
          ⟪D (bosonicFockVac m), A (X (bosonicFockVac m))⟫_ℂ = ⟪D (bosonicFockVac m), X (A (bosonicFockVac m))⟫_ℂ := by
        have hEq_on_L : ∀ p ∈ { p : BosonicFockHilbert m × BosonicFockHilbert m |
            ∃ B ∈ weylAlgL hm, B (bosonicFockVac m) = p.1 ∧ clmAdj B (bosonicFockVac m) = p.2 },
            ⟪D (bosonicFockVac m), A p.1⟫_ℂ = ⟪D p.2, A (bosonicFockVac m)⟫_ℂ := by
          rintro ⟨x, y⟩ ⟨B, hB, rfl, rfl⟩
          have hAB : A (B (bosonicFockVac m)) = B (A (bosonicFockVac m)) :=
            congr_arg (fun T : FockOp m => T (bosonicFockVac m)) (hA_comm_L B hB)
          have hDB : D (clmAdj B (bosonicFockVac m)) = clmAdj B (D (bosonicFockVac m)) :=
            congr_arg (fun T : FockOp m => T (bosonicFockVac m))
              (hD (clmAdj B) (weylAlgL_subset_commutant_weylAlgR hm (isWeylAlg_adjoint hm hB)))
          exact (congr_arg (fun v => ⟪D (bosonicFockVac m), v⟫_ℂ) hAB).trans <|
            (clmAdj_inner_left B _ _).symm.trans <|
            congr_arg (fun v => ⟪v, A (bosonicFockVac m)⟫_ℂ) hDB.symm
        have hlim := inner_op_closure_pair hEq_on_L hX_cl
        have hXadj_comm : clmAdj X ∈ opCommutant (wedgeVNAlgR hm) :=
          opCommutant_adjoint (fun _ hC => wedgeVNAlgR_adjoint hm hC) hX
        have hDX : clmAdj X (D (bosonicFockVac m)) = D (clmAdj X (bosonicFockVac m)) :=
          congr_arg (fun T : FockOp m => T (bosonicFockVac m)) (hXadj_comm D hD)
        exact hlim.trans <|
          (congr_arg (fun v => ⟪v, A (bosonicFockVac m)⟫_ℂ) hDX.symm).trans
            (clmAdj_inner_left X _ _)
      exact eq_of_dense_inner_left (weylVacSubmoduleR_dense hm) fun _ hΦ =>
        ((mem_weylVacSubmoduleR hm).mp hΦ).elim fun D hD =>
          (congr_arg (fun v => ⟪v, A (X (bosonicFockVac m))⟫_ℂ) hD.2.symm).trans <|
          (hinner_D D (subset_bicommutant (weylAlgR hm) hD.1)).trans <|
          congr_arg (fun v => ⟪v, X (A (bosonicFockVac m))⟫_ℂ) hD.2
    intro X₁ hX₁
    have hX₁' : X₁ ∈ opCommutant (wedgeVNAlgR hm) :=
      Eq.mpr (congr_arg (X₁ ∈ ·) (opCommutant_tricomm (weylAlgR hm))) hX₁
    have hX1_comm_vac (X₂ : FockOp m) (hX₂ : X₂ ∈ opCommutant (wedgeVNAlgR hm)) :
        A (X₁ (X₂ (bosonicFockVac m))) = X₁ (A (X₂ (bosonicFockVac m))) := by
      have hcomp : X₁.comp X₂ ∈ opCommutant (wedgeVNAlgR hm) := fun D hD =>
        ContinuousLinearMap.ext fun Ψ =>
          (congr_arg X₁ (congr_arg (fun T : FockOp m => T Ψ) (hX₂ D hD))).trans
            (congr_arg (fun T : FockOp m => T (X₂ Ψ)) (hX₁' D hD))
      exact (hcomm_vac (X₁.comp X₂) hcomp).trans (congr_arg X₁ (hcomm_vac X₂ hX₂)).symm
    exact clm_comm_of_dense (weylVacSubmoduleL_dense hm) fun _ hΦ =>
      ((mem_weylVacSubmoduleL hm).mp hΦ).elim fun B hB =>
        (congr_arg A (congr_arg X₁ hB.2.symm)).trans <|
        (hX1_comm_vac B (fun D hD => (hD B (weylAlgL_subset_commutant_weylAlgR hm hB.1)).symm)).trans <|
        congr_arg X₁ (congr_arg A hB.2)
  exact ⟨(congr_arg opCommutant hRL).symm.trans (opCommutant_tricomm (opCommutant (weylAlgL hm))), hRL⟩

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
