/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2BulkState
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkProperties

/-!
# Discrete 4-Coordinate Prism Homotopy on `ℤ⁴` (`CommRing R`)

Constructs the 4-coordinate discrete prism chain homotopy on `ℤ⁴` uniformly for any commutative
ring `R` (specialized to `R = ℤ` for compact `U(1)` 1-currents and `R = ZMod 2` for `ℤ₂` mod-2
1-chains), establishing box-preserving existence of finite spanning surfaces:

1. **Polymorphic Boundary & Divergence (`plaqChainR`, `boundary2R`, `divChainR`):**
   `divChainR R (boundary2R R S) = 0`, matching `divCurrentZ4` / `plaqCurrentRaw` for `R = ℤ`
   and `divChainZ2` / `boundaryZ4` for `R = ZMod 2`.
2. **Single-Coordinate Prism Homotopy (`coordPrismR_homotopy`):**
   For any `J : LinkZ4 →₀ R` with `divChainR R J = 0` supported in `{v | b ≤ v ρ}`,
   `J + boundary2R R (coordPrismR R ρ b J) = coordProjR R ρ b J`.
3. **Box-Preserving Spanning-Surface Existence (`exists_spanning_current2_in_box`,
   `exists_spanning_surface_Z2_in_box`, `exists_spanning_current2_Z4`,
   `exists_spanning_surface_Z2`):**
   Every closed integer 1-current in `[lo, lo + L)` bounds a finite integer 2-current in
   `[lo, lo + L)`, and every closed mod-2 1-chain in `[lo, lo + L]` bounds a finite plaquette set
   `S ⊆ shiftedBoxPlaqs lo L`.
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Polymorphic 1-Chains, 2-Chains, Boundary, and Divergence on `ℤ⁴` -/

section PolymorphicChains
variable (R : Type*) [CommRing R]

/-- Elementary oriented plaquette boundary 1-chain over `R`. -/
def plaqChainR (p : PlaqZ4) : LinkZ4 →₀ R :=
  Finsupp.single (p.1.1.1, p.2) 1 +
  Finsupp.single (p.1.1.2, stepZ4 p.2 p.1.1.1) 1 -
  Finsupp.single (p.1.1.1, stepZ4 p.2 p.1.1.2) 1 -
  Finsupp.single (p.1.1.2, p.2) 1

/-- Discrete divergence `(∂₀ J)(v) = ∑_μ (J(μ, v - e_μ) - J(μ, v))` over `R`. -/
def divChainR (J : LinkZ4 →₀ R) (v : SiteZ4) : R :=
  ∑ μ : Fin 4, (J (μ, unstepZ4 v μ) - J (μ, v))

lemma divChainR_zero (v : SiteZ4) : divChainR R 0 v = 0 := by simp [divChainR]

lemma divChainR_add (J₁ J₂ : LinkZ4 →₀ R) (v : SiteZ4) :
    divChainR R (J₁ + J₂) v = divChainR R J₁ v + divChainR R J₂ v := by
  simp only [divChainR, Finsupp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma divChainR_neg (J : LinkZ4 →₀ R) (v : SiteZ4) :
    divChainR R (-J) v = -divChainR R J v := by
  simp only [divChainR, Finsupp.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma divChainR_smul (c : R) (J : LinkZ4 →₀ R) (v : SiteZ4) :
    divChainR R (c • J) v = c * divChainR R J v := by
  simp only [divChainR, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma divChainR_single (e : LinkZ4) (c : R) (v : SiteZ4) :
    divChainR R (Finsupp.single e c) v =
      (if v = stepZ4 e.2 e.1 then c else 0) - (if v = e.2 then c else 0) := by
  rcases e with ⟨μ₀, x₀⟩
  unfold divChainR
  rw [Finset.sum_eq_single μ₀]
  · have h1 : ((μ₀, x₀) = (μ₀, unstepZ4 v μ₀)) ↔ v = stepZ4 x₀ μ₀ := by
      simp only [Prod.mk.injEq, true_and]
      exact ⟨fun h => by rw [h, stepZ4_unstepZ4], fun h => by rw [h, unstepZ4_stepZ4]⟩
    have h2 : ((μ₀, x₀) = (μ₀, v)) ↔ v = x₀ := by simp [eq_comm]
    simp [Finsupp.single_apply, h1, h2]
  · intro μ _ hne
    have h1 : (μ₀, x₀) ≠ (μ, unstepZ4 v μ) := fun h => hne (congrArg Prod.fst h).symm
    have h2 : (μ₀, x₀) ≠ (μ, v) := fun h => hne (congrArg Prod.fst h).symm
    simp [h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma divChainR_plaqChainR (p : PlaqZ4) (v : SiteZ4) : divChainR R (plaqChainR R p) v = 0 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
  have hComm : stepZ4 (stepZ4 x μ) ν = stepZ4 (stepZ4 x ν) μ := by
    funext ρ; by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
    · subst h1; exact absurd h2 (ne_of_lt hlt)
    · subst h1; simp [stepZ4, h2]
    · subst h2; simp [stepZ4, h1]
    · simp [stepZ4, h1, h2]
  unfold plaqChainR
  simp only [sub_eq_add_neg, divChainR_add, divChainR_neg, divChainR_single, hComm]
  ring

/-- Boundary map `∂₁ : (PlaqZ4 →₀ R) →+ (LinkZ4 →₀ R)` sending `S` to `∑_p S(p) • ∂p`. -/
def boundary2R : (PlaqZ4 →₀ R) →+ (LinkZ4 →₀ R) where
  toFun S := S.sum fun p c => c • plaqChainR R p
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)

@[simp] lemma boundary2R_single (p : PlaqZ4) (c : R) :
    boundary2R R (Finsupp.single p c) = c • plaqChainR R p := by
  change (Finsupp.single p c).sum (fun q a => a • plaqChainR R q) = _
  exact Finsupp.sum_single_index (zero_smul R _)

lemma boundary2R_smul (c : R) (S : PlaqZ4 →₀ R) :
    boundary2R R (c • S) = c • boundary2R R S := by
  induction S using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [smul_add, map_add, map_add, smul_add, iha, ihb]
  | single p a => rw [Finsupp.smul_single, boundary2R_single, boundary2R_single, smul_assoc]

lemma boundary2R_apply (S : PlaqZ4 →₀ R) (e : LinkZ4) :
    boundary2R R S e = ∑ p ∈ S.support, S p * plaqChainR R p e := by
  change (S.sum fun p c => c • plaqChainR R p) e = _
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma divChainR_boundary2R (S : PlaqZ4 →₀ R) (v : SiteZ4) :
    divChainR R (boundary2R R S) v = 0 := by
  induction S using Finsupp.induction_linear with
  | zero => simp [divChainR_zero]
  | add a b iha ihb => rw [map_add, divChainR_add, iha, ihb, add_zero]
  | single p c => rw [boundary2R_single, divChainR_smul, divChainR_plaqChainR, mul_zero]

/-! ### 2. Single-Coordinate Discrete Prism Homotopy over `CommRing R` -/

/-- Oriented elementary plaquette 2-chain over `R` in directions `(μ, ρ)` (`μ ≠ ρ`). -/
def orientedPlaqR (μ ρ : Fin 4) (h : μ ≠ ρ) (v : SiteZ4) : PlaqZ4 →₀ R :=
  if hlt : μ < ρ then Finsupp.single (⟨(μ, ρ), hlt⟩, v) 1
  else Finsupp.single (⟨(ρ, μ), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩, v) (-1)

lemma boundary2R_orientedPlaqR {μ ρ : Fin 4} (h : μ ≠ ρ) (v : SiteZ4) :
    boundary2R R (orientedPlaqR R μ ρ h v) =
      Finsupp.single (μ, v) 1 + Finsupp.single (ρ, stepZ4 v μ) 1 -
      Finsupp.single (μ, stepZ4 v ρ) 1 - Finsupp.single (ρ, v) 1 := by
  unfold orientedPlaqR
  split_ifs with hlt
  · simp [plaqChainR]
  · simp only [boundary2R_single, neg_smul, one_smul, plaqChainR]; abel

/-- Prism 2-chain sweeping link `e` along axis `ρ` down from `e.2 ρ` to `b`. -/
def linkPrismR (ρ : Fin 4) (b : ℤ) (e : LinkZ4) : PlaqZ4 →₀ R :=
  if h : e.1 ≠ ρ then
    ∑ k ∈ Finset.range (e.2 ρ - b).toNat,
      orientedPlaqR R e.1 ρ h (Function.update e.2 ρ (b + (k : ℤ)))
  else 0

lemma boundary2R_linkPrismR {ρ : Fin 4} {b : ℤ} {e : LinkZ4}
    (hne : e.1 ≠ ρ) (hb : b ≤ e.2 ρ) :
    boundary2R R (linkPrismR R ρ b e) =
      Finsupp.single (e.1, Function.update e.2 ρ b) 1 - Finsupp.single e 1 +
      ∑ k ∈ Finset.range (e.2 ρ - b).toNat,
        (Finsupp.single (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) 1 -
         Finsupp.single (ρ, Function.update e.2 ρ (b + (k : ℤ))) 1) := by
  unfold linkPrismR; rw [dif_pos hne, map_sum]
  simp_rw [boundary2R_orientedPlaqR R hne]
  have hSplit : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
        (Finsupp.single (e.1, Function.update e.2 ρ (b + (k : ℤ))) (1 : R) +
         Finsupp.single (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) 1 -
         Finsupp.single (e.1, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) ρ) 1 -
         Finsupp.single (ρ, Function.update e.2 ρ (b + (k : ℤ))) 1)) =
      (Finsupp.single (e.1, Function.update e.2 ρ b) 1 -
       Finsupp.single (e.1, Function.update e.2 ρ (b + (n : ℤ))) 1) +
      ∑ k ∈ Finset.range n,
        (Finsupp.single (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) 1 -
         Finsupp.single (ρ, Function.update e.2 ρ (b + (k : ℤ))) 1) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hStep : stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) ρ =
          Function.update e.2 ρ (b + ((k + 1 : ℕ) : ℤ)) := by
        funext σ; by_cases hσ : σ = ρ
        · subst hσ; simp [stepZ4]; omega
        · simp [stepZ4, hσ]
      rw [hStep]; abel
  rw [hSplit (e.2 ρ - b).toNat]
  have hEnd : Function.update e.2 ρ (b + ((e.2 ρ - b).toNat : ℤ)) = e.2 := by
    funext σ; by_cases hσ : σ = ρ
    · subst hσ; simp only [Function.update_self]; omega
    · simp [hσ]
  rw [hEnd]

/-- Single-coordinate prism contraction `P_ρ(b, J)` sweeping `J` to `x_ρ = b`. -/
def coordPrismR (ρ : Fin 4) (b : ℤ) (J : LinkZ4 →₀ R) : PlaqZ4 →₀ R :=
  ∑ e ∈ J.support, J e • linkPrismR R ρ b e

/-- Projection of `J` onto `x_ρ = b`, dropping `ρ`-directed links. -/
def coordProjR (ρ : Fin 4) (b : ℤ) (J : LinkZ4 →₀ R) : LinkZ4 →₀ R :=
  ∑ e ∈ J.support, if e.1 ≠ ρ then Finsupp.single (e.1, Function.update e.2 ρ b) (J e) else 0

/-- **Single-Coordinate Chain Homotopy over any `CommRing R`:**
If `divChainR R J = 0` and `∀ e ∈ J.support, b ≤ e.2 ρ`, then
`J + boundary2R R (coordPrismR R ρ b J) = coordProjR R ρ b J`. -/
theorem coordPrismR_homotopy (ρ : Fin 4) (b : ℤ) {J : LinkZ4 →₀ R}
    (hClosed : ∀ v : SiteZ4, divChainR R J v = 0)
    (hGe : ∀ e ∈ J.support, b ≤ e.2 ρ) :
    J + boundary2R R (coordPrismR R ρ b J) = coordProjR R ρ b J := by
  let V : LinkZ4 → (LinkZ4 →₀ R) := fun e =>
    if e.1 ≠ ρ then J e • ∑ k ∈ Finset.range (e.2 ρ - b).toNat,
      (Finsupp.single (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) (1 : R) -
       Finsupp.single (ρ, Function.update e.2 ρ (b + (k : ℤ))) 1) else 0
  have hBound : boundary2R R (coordPrismR R ρ b J) =
      coordProjR R ρ b J - (∑ e ∈ J.support, if e.1 ≠ ρ then Finsupp.single e (J e) else 0) +
      ∑ e ∈ J.support, V e := by
    unfold coordPrismR coordProjR; rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_; rw [boundary2R_smul]; dsimp only [V]
    by_cases hne : e.1 ≠ ρ
    · rw [if_pos hne, if_pos hne, if_pos hne, boundary2R_linkPrismR R hne (hGe e he),
        smul_add, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    · push Not at hne; subst hne; simp [linkPrismR]
  ext f; have hEval := congrArg (fun K : LinkZ4 →₀ R => K f) hBound
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply] at hEval ⊢; rw [hEval]
  by_cases hf : f.1 = ρ
  · have hProj0 : coordProjR R ρ b J f = 0 := by
      unfold coordProjR; rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun e _ => by
        split_ifs with hne; exact Finsupp.single_eq_of_ne (fun h => hne ((congrArg Prod.fst h).symm.trans hf)); rfl
    have hNon0 : (∑ e ∈ J.support, (if e.1 ≠ ρ then Finsupp.single e (J e) else 0) f) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        split_ifs with hne; exact Finsupp.single_eq_of_ne (fun h => hne ((congrArg Prod.fst h).symm.trans hf)); rfl
    rw [hProj0, hNon0, sub_zero, zero_add]
    rcases f with ⟨σ, w⟩; dsimp only at hf; subst σ
    by_cases hwb : w ρ < b
    · have hJw : J (ρ, w) = 0 := by
        by_contra hne; exact absurd (hGe _ (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr hwb)
      have hVert0 : (∑ e ∈ J.support, V e (ρ, w)) = 0 := Finset.sum_eq_zero fun e _ => by
        dsimp only [V]; split_ifs with hne
        · rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
          simp only [Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]
          have h1 : stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1 ≠ w := fun h => by
            have hρ := congrFun h ρ; simp [stepZ4, hne.symm] at hρ; omega
          have h2 : Function.update e.2 ρ (b + (k : ℤ)) ≠ w := fun h => by
            have hρ := congrFun h ρ; simp at hρ; omega
          simp [h1, h2]
        · rfl
      rw [hJw, hVert0, add_zero]
    · push Not at hwb
      let M : ℤ := max (w ρ + 1) ((J.support.sup fun e => (e.2 ρ - b).toNat) + b + 1)
      have hMgt : ∀ e ∈ J.support, e.2 ρ < M := fun e he => by
        have hSup : (e.2 ρ - b).toNat ≤ J.support.sup (fun e => (e.2 ρ - b).toNat) :=
          Finset.le_sup (f := fun e : LinkZ4 => (e.2 ρ - b).toNat) he
        have := hGe e he; dsimp only [M]; omega
      let N : ℕ := (M - w ρ).toNat
      have hDivSum : (∑ j ∈ Finset.range N, divChainR R J (Function.update w ρ (w ρ + 1 + (j : ℤ)))) = 0 :=
        Finset.sum_eq_zero fun _ _ => hClosed _
      have hTelRho : (∑ j ∈ Finset.range N,
          (J (ρ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) ρ) -
           J (ρ, Function.update w ρ (w ρ + 1 + (j : ℤ))))) = J (ρ, w) := by
        have hGen : ∀ n : ℕ, (∑ j ∈ Finset.range n,
            (J (ρ, Function.update w ρ (w ρ + (j : ℤ))) -
             J (ρ, Function.update w ρ (w ρ + 1 + (j : ℤ))))) =
            J (ρ, Function.update w ρ (w ρ)) - J (ρ, Function.update w ρ (w ρ + (n : ℤ))) := fun n => by
          induction n with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, show w ρ + ((m + 1 : ℕ) : ℤ) = w ρ + 1 + (m : ℤ) by omega]; ring
        have hRe : ∀ j : ℕ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) ρ =
            Function.update w ρ (w ρ + (j : ℤ)) := fun j => by
          funext τ; by_cases hτ : τ = ρ; (subst hτ; simp [unstepZ4]; omega); simp [unstepZ4, hτ]
        simp_rw [hRe]; rw [hGen N, Function.update_eq_self]
        have hEnd0 : J (ρ, Function.update w ρ (w ρ + (N : ℤ))) = 0 := by
          by_contra hne; have hLt := hMgt _ (Finsupp.mem_support_iff.mpr hne)
          simp only [Function.update_self] at hLt; dsimp only [N, M] at hLt; omega
        rw [hEnd0, sub_zero]
      have hVertEq : (∑ e ∈ J.support, V e (ρ, w)) =
          ∑ j ∈ Finset.range N, ∑ μ ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
            (J (μ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) μ) -
             J (μ, Function.update w ρ (w ρ + 1 + (j : ℤ)))) := by
        have hTerm : ∀ e ∈ J.support, V e (ρ, w) =
            ∑ j ∈ Finset.range N, ∑ μ ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
              ((if e = (μ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) μ) then J e else 0) -
               (if e = (μ, Function.update w ρ (w ρ + 1 + (j : ℤ))) then J e else 0)) := by
          intro e he; have hge := hGe e he; have hltM := hMgt e he; dsimp only [V]
          by_cases hne : e.1 ≠ ρ
          · rw [if_pos hne, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
            have hLHS : J e * (∑ k ∈ Finset.range (e.2 ρ - b).toNat,
                (((Finsupp.single (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) (1 : R) -
                   Finsupp.single (ρ, Function.update e.2 ρ (b + (k : ℤ))) 1) : LinkZ4 →₀ R) (ρ, w))) =
                if w ρ < e.2 ρ then
                  (if stepZ4 (Function.update e.2 ρ (w ρ)) e.1 = w then J e else 0) -
                  (if Function.update e.2 ρ (w ρ) = w then J e else 0) else 0 := by
              by_cases hwe : w ρ < e.2 ρ
              · rw [if_pos hwe, Finset.sum_eq_single (w ρ - b).toNat]
                · have hUpd : b + ((w ρ - b).toNat : ℤ) = w ρ := by omega
                  simp only [hUpd, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]; split_ifs <;> ring
                · intro k _ hk; simp only [Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]
                  have h1 : stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1 ≠ w := fun h => by
                    have hρ := congrFun h ρ; simp [stepZ4, hne.symm] at hρ; omega
                  have h2 : Function.update e.2 ρ (b + (k : ℤ)) ≠ w := fun h => by
                    have hρ := congrFun h ρ; simp at hρ; omega
                  simp [h1, h2]
                · intro hNot; exact absurd (Finset.mem_range.mpr (by omega)) hNot
              · rw [if_neg hwe]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk => ?_)
                have hkLt := Finset.mem_range.mp hk
                simp only [Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]
                have h1 : stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1 ≠ w := fun h => by
                  have hρ := congrFun h ρ; simp [stepZ4, hne.symm] at hρ; omega
                have h2 : Function.update e.2 ρ (b + (k : ℤ)) ≠ w := fun h => by
                  have hρ := congrFun h ρ; simp at hρ; omega
                simp [h1, h2]
            rw [hLHS]
            have hInner : ∀ j : ℕ, (∑ μ ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
                ((if e = (μ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) μ) then J e else 0) -
                 (if e = (μ, Function.update w ρ (w ρ + 1 + (j : ℤ))) then J e else 0))) =
                (if e.2 = unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) e.1 then J e else 0) -
                (if e.2 = Function.update w ρ (w ρ + 1 + (j : ℤ)) then J e else 0) := fun j => by
              rw [Finset.sum_eq_single e.1]; (simp [Prod.ext_iff]); (intro μ _ hμ; simp [Prod.ext_iff, Ne.symm hμ])
              intro hNot; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hNot
            simp_rw [hInner]; symm
            by_cases hwe : w ρ < e.2 ρ
            · rw [if_pos hwe, Finset.sum_eq_single (e.2 ρ - (w ρ + 1)).toNat]
              · have hEqT : w ρ + 1 + ((e.2 ρ - (w ρ + 1)).toNat : ℤ) = e.2 ρ := by omega
                rw [hEqT]
                have hIff1 : (e.2 = unstepZ4 (Function.update w ρ (e.2 ρ)) e.1) ↔ stepZ4 (Function.update e.2 ρ (w ρ)) e.1 = w := by
                  constructor <;> (intro h; funext τ; have hτ := congrFun h τ; by_cases h1 : τ = ρ)
                  · subst h1; simp [stepZ4, hne.symm]
                  · by_cases h2 : τ = e.1; (subst h2; simp [stepZ4, unstepZ4, h1] at hτ ⊢; omega); simp [stepZ4, unstepZ4, h1, h2] at hτ ⊢; exact hτ
                  · subst h1; simp [unstepZ4, hne.symm]
                  · by_cases h2 : τ = e.1; (subst h2; simp [stepZ4, unstepZ4, h1] at hτ ⊢; omega); simp [stepZ4, unstepZ4, h1, h2] at hτ ⊢; exact hτ
                have hIff2 : (e.2 = Function.update w ρ (e.2 ρ)) ↔ Function.update e.2 ρ (w ρ) = w := by
                  constructor <;> (intro h; funext τ; have hτ := congrFun h τ; by_cases h1 : τ = ρ)
                  · subst h1; simp
                  · simp [h1] at hτ ⊢; exact hτ
                  · subst h1; simp
                  · simp [h1] at hτ ⊢; exact hτ
                simp only [hIff1, hIff2]
              · intro j _ hj
                have h1 : e.2 ≠ unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) e.1 := fun h => by
                  have hρ := congrFun h ρ; simp [unstepZ4, hne.symm] at hρ; omega
                have h2 : e.2 ≠ Function.update w ρ (w ρ + 1 + (j : ℤ)) := fun h => by
                  have hρ := congrFun h ρ; simp at hρ; omega
                simp [h1, h2]
              · intro hNot; exact absurd (Finset.mem_range.mpr (by dsimp only [N]; omega)) hNot
            · rw [if_neg hwe]; refine Finset.sum_eq_zero fun j _ => ?_
              have h1 : e.2 ≠ unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) e.1 := fun h => by
                have hρ := congrFun h ρ; simp [unstepZ4, hne.symm] at hρ; omega
              have h2 : e.2 ≠ Function.update w ρ (w ρ + 1 + (j : ℤ)) := fun h => by
                have hρ := congrFun h ρ; simp at hρ; omega
              simp [h1, h2]
          · push Not at hne; rw [if_neg (not_not.mpr hne)]; simp only [Finsupp.coe_zero, Pi.zero_apply]; symm
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun μ hμ => ?_
            have hμne : μ ≠ ρ := (Finset.mem_erase.mp hμ).1
            have h1 : e ≠ (μ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) μ) :=
              fun h => hμne (hne.symm.trans (congrArg Prod.fst h)).symm
            have h2 : e ≠ (μ, Function.update w ρ (w ρ + 1 + (j : ℤ))) :=
              fun h => hμne (hne.symm.trans (congrArg Prod.fst h)).symm
            simp [h1, h2]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_sub_distrib]
        have hPick : ∀ f₀ : LinkZ4, (∑ e ∈ J.support, if e = f₀ then J e else 0) = J f₀ := fun f₀ => by
          by_cases hf₀ : f₀ ∈ J.support
          · rw [Finset.sum_eq_single f₀ (fun e _ he => if_neg he) (fun h => absurd hf₀ h), if_pos rfl]
          · rw [Finsupp.notMem_support_iff.mp hf₀]
            exact Finset.sum_eq_zero fun e he => if_neg (by rintro rfl; exact hf₀ he)
        rw [hPick, hPick]
      rw [hVertEq]
      have hSplitDiv : (∑ j ∈ Finset.range N, divChainR R J (Function.update w ρ (w ρ + 1 + (j : ℤ)))) =
          (∑ j ∈ Finset.range N, (J (ρ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) ρ) -
            J (ρ, Function.update w ρ (w ρ + 1 + (j : ℤ))))) +
          ∑ j ∈ Finset.range N, ∑ μ ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
            (J (μ, unstepZ4 (Function.update w ρ (w ρ + 1 + (j : ℤ))) μ) -
             J (μ, Function.update w ρ (w ρ + 1 + (j : ℤ)))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold divChainR; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
      rw [hSplitDiv, hTelRho] at hDivSum; exact hDivSum
  · have hVert0 : (∑ e ∈ J.support, V e f) = 0 := Finset.sum_eq_zero fun e _ => by
      dsimp only [V]; split_ifs with hne
      · rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        simp only [Finsupp.sub_apply, Finsupp.single_apply]
        have h1 : (ρ, stepZ4 (Function.update e.2 ρ (b + (k : ℤ))) e.1) ≠ f := fun h => hf (congrArg Prod.fst h).symm
        have h2 : (ρ, Function.update e.2 ρ (b + (k : ℤ))) ≠ f := fun h => hf (congrArg Prod.fst h).symm
        simp [h1, h2]
      · rfl
    have hNon : (∑ e ∈ J.support, (if e.1 ≠ ρ then Finsupp.single e (J e) else 0) f) = J f := by
      by_cases hMem : f ∈ J.support
      · rw [Finset.sum_eq_single f]; (simp [hf]); (intro e _ he; split_ifs; (exact Finsupp.single_eq_of_ne he.symm); rfl)
        intro h; exact absurd hMem h
      · rw [Finsupp.notMem_support_iff.mp hMem]; refine Finset.sum_eq_zero fun e he => ?_
        split_ifs; (exact Finsupp.single_eq_of_ne (by rintro rfl; exact hMem he)); rfl
    rw [hVert0, hNon, add_zero]; ring

/-! ### 3. Generic 4-Coordinate Contraction inside Any Axis-Aligned Box `[lo, hi]` -/

/-- Support of `J : LinkZ4 →₀ R` lies in the box `[lo, hi]` (with link endpoints `≤ hi`). -/
def ChainInBounds (lo hi : SiteZ4) (J : LinkZ4 →₀ R) : Prop :=
  ∀ e ∈ J.support, ∀ σ : Fin 4, lo σ ≤ e.2 σ ∧ e.2 σ + (if σ = e.1 then 1 else 0) ≤ hi σ

/-- Plaquette `p` lies in the box `[lo, hi]` (all 4 vertices in `[lo, hi]`). -/
def PlaqInBounds (lo hi : SiteZ4) (p : PlaqZ4) : Prop :=
  ∀ σ : Fin 4, lo σ ≤ p.2 σ ∧ p.2 σ + (if σ = p.1.1.1 ∨ σ = p.1.1.2 then 1 else 0) ≤ hi σ

private lemma coordPrismR_support_in_bounds {lo hi : SiteZ4} {ρ : Fin 4} {J : LinkZ4 →₀ R}
    (hIn : ChainInBounds R lo hi J) :
    ∀ p ∈ (coordPrismR R ρ (lo ρ) J).support, PlaqInBounds lo hi p := by
  intro p hp
  have hne : coordPrismR R ρ (lo ρ) J p ≠ 0 := Finsupp.mem_support_iff.mp hp
  unfold coordPrismR at hne; rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨e, he, hneE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply, smul_eq_mul] at hneE
  have hneP : linkPrismR R ρ (lo ρ) e p ≠ 0 := right_ne_zero_of_mul hneE
  unfold linkPrismR at hneP
  by_cases hDir : e.1 ≠ ρ
  · rw [dif_pos hDir, Finsupp.finsetSum_apply] at hneP
    obtain ⟨k, hk, hneK⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneP
    have hkLt : k < (e.2 ρ - lo ρ).toNat := Finset.mem_range.mp hk
    have heIn := hIn e he
    unfold orientedPlaqR at hneK
    split_ifs at hneK with hlt
    · rw [Finsupp.single_apply] at hneK
      have hpEq : (⟨(e.1, ρ), hlt⟩, Function.update e.2 ρ (lo ρ + (k : ℤ))) = p := by
        by_contra h; exact hneK (if_neg h)
      subst hpEq; intro σ
      have hσ := heIn σ; have hρ := heIn ρ
      simp only [hDir.symm, ↓reduceIte] at hρ
      by_cases h1 : σ = ρ
      · subst h1; simp only [Function.update_self, or_true, ↓reduceIte]; omega
      · simp only [Function.update_of_ne h1]
        by_cases h2 : σ = e.1
        · subst h2; simp only [true_or, ↓reduceIte] at hσ ⊢; exact hσ
        · simp only [h2, h1, or_self, ↓reduceIte] at hσ ⊢; exact hσ
    · rw [Finsupp.single_apply] at hneK
      have hpEq : (⟨(ρ, e.1), lt_of_le_of_ne (le_of_not_gt hlt) hDir.symm⟩, Function.update e.2 ρ (lo ρ + (k : ℤ))) = p := by
        by_contra h; exact hneK (if_neg h)
      subst hpEq; intro σ
      have hσ := heIn σ; have hρ := heIn ρ
      simp only [hDir.symm, ↓reduceIte] at hρ
      by_cases h1 : σ = ρ
      · subst h1; simp only [Function.update_self, true_or, ↓reduceIte]; omega
      · simp only [Function.update_of_ne h1]
        by_cases h2 : σ = e.1
        · subst h2; simp only [or_true, ↓reduceIte] at hσ ⊢; exact hσ
        · simp only [h1, h2, or_self, ↓reduceIte] at hσ ⊢; exact hσ
  · rw [dif_neg hDir] at hneP; exact absurd rfl hneP

private lemma coordProjR_in_bounds {lo hi : SiteZ4} {ρ : Fin 4} {J : LinkZ4 →₀ R}
    (hIn : ChainInBounds R lo hi J) : ChainInBounds R lo hi (coordProjR R ρ (lo ρ) J) := by
  intro f hf
  have hne : coordProjR R ρ (lo ρ) J f ≠ 0 := Finsupp.mem_support_iff.mp hf
  unfold coordProjR at hne; rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨e, he, hneE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hneE with hDir
  · rw [Finsupp.single_apply] at hneE
    have hfEq : (e.1, Function.update e.2 ρ (lo ρ)) = f := by by_contra h; exact hneE (if_neg h)
    subst hfEq; intro σ
    have hσ := hIn e he σ; have hρ := hIn e he ρ
    by_cases h1 : σ = ρ
    · subst h1; simp only [Function.update_self, hDir.symm, ↓reduceIte] at hρ ⊢; omega
    · simp only [Function.update_of_ne h1]; exact hσ
  · exact absurd rfl hneE

private lemma coordProjR_kills_dir (ρ : Fin 4) (b : ℤ) (J : LinkZ4 →₀ R)
    {σ : Fin 4} (hKill : σ = ρ ∨ ∀ e ∈ J.support, e.1 ≠ σ) :
    ∀ f ∈ (coordProjR R ρ b J).support, f.1 ≠ σ := by
  intro f hf
  have hne : coordProjR R ρ b J f ≠ 0 := Finsupp.mem_support_iff.mp hf
  unfold coordProjR at hne; rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨e, he, hneE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hneE with hDir
  · rw [Finsupp.single_apply] at hneE
    have hfEq : (e.1, Function.update e.2 ρ b) = f := by by_contra h; exact hneE (if_neg h)
    subst hfEq
    rcases hKill with rfl | hOld
    · exact hDir
    · exact hOld e he
  · exact absurd rfl hneE

/-- **Box-Preserving Spanning 2-Chain Existence over ANY `CommRing R`:**
Every closed 1-chain `J : LinkZ4 →₀ R` supported in `[lo, hi]` is the exact boundary
`boundary2R R S = J` of a finite 2-chain `S : PlaqZ4 →₀ R` supported in `[lo, hi]`. -/
theorem exists_spanning_2chain_in_bounds {lo hi : SiteZ4} {J : LinkZ4 →₀ R}
    (hClosed : ∀ v : SiteZ4, divChainR R J v = 0)
    (hIn : ChainInBounds R lo hi J) :
    ∃ S : PlaqZ4 →₀ R, boundary2R R S = J ∧ ∀ p ∈ S.support, PlaqInBounds lo hi p := by
  let P0 := coordPrismR R 0 (lo 0) J; let J1 := coordProjR R 0 (lo 0) J
  let P1 := coordPrismR R 1 (lo 1) J1; let J2 := coordProjR R 1 (lo 1) J1
  let P2 := coordPrismR R 2 (lo 2) J2; let J3 := coordProjR R 2 (lo 2) J2
  let P3 := coordPrismR R 3 (lo 3) J3; let J4 := coordProjR R 3 (lo 3) J3
  have hIn1 := coordProjR_in_bounds R (ρ := 0) hIn; have hIn2 := coordProjR_in_bounds R (ρ := 1) hIn1; have hIn3 := coordProjR_in_bounds R (ρ := 2) hIn2
  have h0 : J + boundary2R R P0 = J1 := coordPrismR_homotopy R 0 (lo 0) hClosed (fun e he => (hIn e he 0).1)
  have hCl1 : ∀ v, divChainR R J1 v = 0 := fun v => by rw [← h0, divChainR_add, hClosed v, divChainR_boundary2R, add_zero]
  have h1 : J1 + boundary2R R P1 = J2 := coordPrismR_homotopy R 1 (lo 1) hCl1 (fun e he => (hIn1 e he 1).1)
  have hCl2 : ∀ v, divChainR R J2 v = 0 := fun v => by rw [← h1, divChainR_add, hCl1 v, divChainR_boundary2R, add_zero]
  have h2 : J2 + boundary2R R P2 = J3 := coordPrismR_homotopy R 2 (lo 2) hCl2 (fun e he => (hIn2 e he 2).1)
  have hCl3 : ∀ v, divChainR R J3 v = 0 := fun v => by rw [← h2, divChainR_add, hCl2 v, divChainR_boundary2R, add_zero]
  have h3 : J3 + boundary2R R P3 = J4 := coordPrismR_homotopy R 3 (lo 3) hCl3 (fun e he => (hIn3 e he 3).1)
  have hK0 := coordProjR_kills_dir R 0 (lo 0) J (Or.inl rfl)
  have hK1_0 := coordProjR_kills_dir R 1 (lo 1) J1 (Or.inr hK0); have hK1_1 := coordProjR_kills_dir R 1 (lo 1) J1 (Or.inl rfl)
  have hK2_0 := coordProjR_kills_dir R 2 (lo 2) J2 (Or.inr hK1_0); have hK2_1 := coordProjR_kills_dir R 2 (lo 2) J2 (Or.inr hK1_1); have hK2_2 := coordProjR_kills_dir R 2 (lo 2) J2 (Or.inl rfl)
  have hK3_0 := coordProjR_kills_dir R 3 (lo 3) J3 (Or.inr hK2_0); have hK3_1 := coordProjR_kills_dir R 3 (lo 3) J3 (Or.inr hK2_1)
  have hK3_2 := coordProjR_kills_dir R 3 (lo 3) J3 (Or.inr hK2_2); have hK3_3 := coordProjR_kills_dir R 3 (lo 3) J3 (Or.inl rfl)
  have hJ4zero : J4 = 0 := by
    ext e; by_contra hne; have hm := Finsupp.mem_support_iff.mpr hne; rcases e with ⟨μ, v⟩
    have := hK3_0 (μ, v) hm; have := hK3_1 (μ, v) hm; have := hK3_2 (μ, v) hm; have := hK3_3 (μ, v) hm
    fin_cases μ <;> contradiction
  refine ⟨-(P0 + P1 + P2 + P3), ?_, ?_⟩
  · rw [map_neg, map_add, map_add, map_add]; rw [hJ4zero] at h3
    have hTot : J + (boundary2R R P0 + boundary2R R P1 + boundary2R R P2 + boundary2R R P3) = 0 := by
      calc J + (boundary2R R P0 + boundary2R R P1 + boundary2R R P2 + boundary2R R P3)
          = ((J + boundary2R R P0) + boundary2R R P1) + boundary2R R P2 + boundary2R R P3 := by abel
        _ = (J1 + boundary2R R P1) + boundary2R R P2 + boundary2R R P3 := by rw [h0]
        _ = J2 + boundary2R R P2 + boundary2R R P3 := by rw [h1]
        _ = J3 + boundary2R R P3 := by rw [h2]
        _ = 0 := h3
    exact neg_eq_of_add_eq_zero_right (add_comm J _ ▸ hTot)
  · intro p hp; rw [Finsupp.support_neg] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h012 | h3p
    · rcases Finset.mem_union.mp (Finsupp.support_add h012) with h01 | h2p
      · rcases Finset.mem_union.mp (Finsupp.support_add h01) with h0p | h1p
        · exact coordPrismR_support_in_bounds R hIn p h0p
        · exact coordPrismR_support_in_bounds R hIn1 p h1p
      · exact coordPrismR_support_in_bounds R hIn2 p h2p
    · exact coordPrismR_support_in_bounds R hIn3 p h3p

end PolymorphicChains

/-! ### 4. Specializations to `ℤ` (`Current2Z4`) and `ZMod 2` (`Finset PlaqZ4`) -/

/-- Finitely supported integer 2-currents (multiplicity-weighted plaquette surfaces) on `ℤ⁴`. -/
abbrev Current2Z4 := PlaqZ4 →₀ ℤ

/-- Boundary 1-current `∂S` of a finitely supported integer 2-current `S`. -/
def boundaryCurrent2Z4 : Current2Z4 →+ CurrentZ4 := boundary2R ℤ

@[simp] lemma boundaryCurrent2Z4_single (p : PlaqZ4) (c : ℤ) :
    boundaryCurrent2Z4 (Finsupp.single p c) = c • plaqCurrentRaw p := boundary2R_single ℤ p c

lemma boundaryCurrent2Z4_apply (S : Current2Z4) (e : LinkZ4) :
    boundaryCurrent2Z4 S e = ∑ p ∈ S.support, S p * plaqCurrentRaw p e := boundary2R_apply ℤ S e

/-- Plaquette `p` lies inside the half-open `U(1)` box `[lo, lo + L)`. -/
def PlaqInBoxU1 (lo : SiteZ4) (L : Fin 4 → ℕ) (p : PlaqZ4) : Prop :=
  ∀ σ : Fin 4, lo σ ≤ p.2 σ ∧ p.2 σ + (if σ = p.1.1.1 ∨ σ = p.1.1.2 then 1 else 0) < lo σ + (L σ : ℤ)

/-- **Box-Preserving Integer Spanning-Surface Existence:** Every closed integer 1-current `J`
supported in `[lo, lo + L)` bounds a finite integer 2-current `S` supported in `[lo, lo + L)`. -/
theorem exists_spanning_current2_in_box {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedCurrentZ4}
    (hIn : CurrentInBoxU1 lo L J.1) :
    ∃ S : Current2Z4, boundaryCurrent2Z4 S = J.1 ∧ ∀ p ∈ S.support, PlaqInBoxU1 lo L p := by
  let hi : SiteZ4 := fun σ => lo σ + (L σ : ℤ) - 1
  have hBounds : ChainInBounds ℤ lo hi J.1 := fun e he σ => by
    have := hIn e he σ; dsimp only [hi]; split_ifs at this ⊢ <;> omega
  obtain ⟨S, hS, hSup⟩ := exists_spanning_2chain_in_bounds ℤ J.2 hBounds
  exact ⟨S, hS, fun p hp σ => by have := hSup p hp σ; dsimp only [hi] at this; split_ifs at this ⊢ <;> omega⟩

/-- Every closed integer 1-current on `ℤ⁴` bounds a finite integer 2-current. -/
theorem exists_spanning_current2_Z4 (J : ClosedCurrentZ4) :
    ∃ S : Current2Z4, boundaryCurrent2Z4 S = J.1 := by
  obtain ⟨lo, L, hIn⟩ := exists_box_containing_current J.1
  obtain ⟨S, hS, _⟩ := exists_spanning_current2_in_box hIn
  exact ⟨S, hS⟩

lemma plaqChainR_zmod2_eq (p : PlaqZ4) : plaqChainR (ZMod 2) p = plaqChainZ2Raw p := by
  ext e; unfold plaqChainR plaqChainZ2Raw
  simp only [sub_eq_add_neg, Finsupp.add_apply, Finsupp.neg_apply, zmod2_neg_eq]

lemma boundary2R_zmod2_eq_boundaryZ4 (S : PlaqZ4 →₀ ZMod 2) (e : LinkZ4) :
    boundary2R (ZMod 2) S e = boundaryZ4 S.support e := by
  rw [boundary2R_apply]; unfold boundaryZ4
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 : S p = 1 := (z2_cases (S p)).resolve_left (Finsupp.mem_support_iff.mp hp)
  rw [h1, one_mul, plaqChainR_zmod2_eq, plaqChainZ2Raw_apply]

/-- **Box-Preserving Mod-2 Spanning-Surface Existence:** Every closed mod-2 1-chain `J`
supported in `[lo, lo + L]` bounds a finite plaquette set `S ⊆ shiftedBoxPlaqs lo L`. -/
theorem exists_spanning_surface_Z2_in_box {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedChainZ2}
    (hIn : ChainInBoxZ2 lo L J.1) :
    ∃ S : Finset PlaqZ4, S ⊆ shiftedBoxPlaqs lo L ∧ ∀ e : LinkZ4, boundaryZ4 S e = J.1 e := by
  have hClosed : ∀ v : SiteZ4, divChainR (ZMod 2) J.1 v = 0 := fun v => by
    have h := J.2 v; unfold divChainR divChainZ2 at *
    simpa only [sub_eq_add_neg, zmod2_neg_eq] using h
  let hi : SiteZ4 := fun σ => lo σ + (L σ : ℤ)
  have hBounds : ChainInBounds (ZMod 2) lo hi J.1 := hIn
  obtain ⟨S, hS, hSup⟩ := exists_spanning_2chain_in_bounds (ZMod 2) hClosed hBounds
  refine ⟨S.support, fun p hp => ?_, fun e => ?_⟩
  · rw [mem_shiftedBoxPlaqs_iff]; intro σ; exact hSup p hp σ
  · rw [← boundary2R_zmod2_eq_boundaryZ4, hS]

/-- Every closed mod-2 1-chain on `ℤ⁴` bounds a finite plaquette set. -/
theorem exists_spanning_surface_Z2 (J : ClosedChainZ2) :
    ∃ S : Finset PlaqZ4, ∀ e : LinkZ4, boundaryZ4 S e = J.1 e := by
  obtain ⟨lo, L, hIn⟩ := exists_box_containing_chain J.1
  obtain ⟨S, _, hS⟩ := exists_spanning_surface_Z2_in_box hIn
  exact ⟨S, hS⟩

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
