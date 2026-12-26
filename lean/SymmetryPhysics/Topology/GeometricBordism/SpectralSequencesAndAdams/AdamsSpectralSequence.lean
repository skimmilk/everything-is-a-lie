/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsVanishingLine

/-!
# 2-Primary Adams Spectral Sequence Convergence

Proves `adams_spectral_sequence_convergence` for every connective finite-type sequential spectrum:

1. **Iterated tower projections (`towerIterSpace`, `adamsTowerIterProj`,
   `adamsTowerIterProj_comm_iterSpace`):** identifies the `L`-step stable Adams tower transition
   map with the space-level composite `towerIterSpace T s r L` in the stable range.
2. **Postnikov `2^R`-divisibility (`adamsTower_two_pow_divisible`,
   `adamsTower_iIter_intersection_oddTorsion`):** combines `buildAdamsTower_space_conn`,
   `postnikovStage_coh_zero_step`, `exists_two_factor_of_fg`, and `kanPi_two_dvd_of_coh_zero` to
   show every element of `⋂_r im(i^r)` at any filtration `s : ℕ` is `2^R`-divisible for all `R`,
   hence odd-order torsion by Noetherian–Nakayama (`isOddTorsion_iff_forall_two_pow_dvd`).
3. **Main convergence theorem (`adams_spectral_sequence_convergence`) and sanity check
   (`adamsSpectralSequence_sanity`):** assembles half-plane, abutment, `E₂ ≃ Ext_𝒜`,
   `F^s / F^{s+1} ≃ E_∞`, and `⋂_s F^s = odd torsion`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open StableHomotopy SingSpectrum KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop
  KanLoop KanLoopPi Mod2CapProduct SingleGroupKan SimplicialPostnikov KanSpectrumHofib KanSpectra
  KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology GenEMCohomology
  KanSpectrumPairing ExactCouple TowerConvergence AdamsTwoTorsion SerreExact
  KanSpectrumCohomologyLES PostnikovFiniteCohomology AdamsTowerCore AdamsTowerSpectrum
  AdamsPostnikovDivisibility AdamsVanishingLine Mod2Whitehead

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsSpectralSequence

/-! ### 1. Space-Level Iterated Adams Tower Projections -/

section TowerIterMaps

private lemma kanStableCast_trans' {X Y Z : KanSpectrum} (h1 : X = Y) (h2 : Y = Z) {k₁ k₂ k₃ : ℤ}
    (hk1 : k₁ = k₂) (hk2 : k₂ = k₃) (x : kanStableHomotopyGroup X k₁) :
    kanStableCast h2 hk2 (kanStableCast h1 hk1 x) = kanStableCast (h1.trans h2) (hk1.trans hk2) x := by
  subst h1; subst h2; subst hk1; subst hk2; rfl
private lemma kanStableCast_refl' {X : KanSpectrum} {k : ℤ} (x : kanStableHomotopyGroup X k) :
    kanStableCast (rfl : X = X) (rfl : k = k) x = x := rfl
private def kanSpecSpaceCast {X Y : KanSpectrum} (h : X = Y) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    X.space r₁ ⟶ Y.space r₂ := by subst h; subst hr; exact 𝟙 (X.space r₁)
private lemma kanSpecSpaceCast_base {X Y : KanSpectrum} (h : X = Y) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    (kanSpecSpaceCast h hr).app (op ⦋0⦌) (X.base r₁) = Y.base r₂ := by subst h; subst hr; rfl
private lemma kanSpecSpaceCast_comp {X Y Z : KanSpectrum} (h1 : X = Y) (h2 : Y = Z) {r₁ r₂ r₃ : ℕ}
    (hr1 : r₁ = r₂) (hr2 : r₂ = r₃) :
    kanSpecSpaceCast h1 hr1 ≫ kanSpecSpaceCast h2 hr2 = kanSpecSpaceCast (h1.trans h2) (hr1.trans hr2) := by
  subst h1; subst h2; subst hr1; subst hr2; simp [kanSpecSpaceCast]
private def towerStepSpace {E : Spectrum} (T : AdamsTower E) (s r : ℕ) :
    (T.stage (s + 1)).space r ⟶ (T.stage s).space (r + 1) :=
  kanSpecSpaceCast (T.stage_succ s) rfl ≫ (kanSpectrumHofibProj (T.map s)).level (r + 1)
private lemma towerStepSpace_base {E : Spectrum} (T : AdamsTower E) (s r : ℕ) :
    (towerStepSpace T s r).app (op ⦋0⦌) ((T.stage (s + 1)).base r) = (T.stage s).base (r + 1) := by
  change ((kanSpectrumHofibProj (T.map s)).level (r + 1)).app (op ⦋0⦌)
    ((kanSpecSpaceCast (T.stage_succ s) rfl).app (op ⦋0⦌) ((T.stage (s + 1)).base r)) = _
  rw [kanSpecSpaceCast_base]; exact (kanSpectrumHofibProj (T.map s)).level_base (r + 1)
private def towerIterSpace {E : Spectrum} (T : AdamsTower E) (s r L : ℕ) :
    (T.stage (s + L)).space r ⟶ (T.stage s).space (r + L) :=
  (Nat.rec (motive := fun L => ∀ r, (T.stage (s + L)).space r ⟶ (T.stage s).space (r + L))
    (fun r => 𝟙 ((T.stage s).space r))
    (fun L ih r => towerStepSpace T (s + L) r ≫ ih (r + 1) ≫ kanSpecSpaceCast rfl (by omega)) L) r
private lemma towerIterSpace_zero {E : Spectrum} (T : AdamsTower E) (s r : ℕ) :
    towerIterSpace T s r 0 = 𝟙 ((T.stage s).space r) := rfl
private lemma towerIterSpace_succ {E : Spectrum} (T : AdamsTower E) (s r L : ℕ) :
    towerIterSpace T s r (L + 1) =
      towerStepSpace T (s + L) r ≫ towerIterSpace T s (r + 1) L ≫ kanSpecSpaceCast rfl (by omega) := rfl
private lemma towerIterSpace_base {E : Spectrum} (T : AdamsTower E) (s r L : ℕ) :
    (towerIterSpace T s r L).app (op ⦋0⦌) ((T.stage (s + L)).base r) = (T.stage s).base (r + L) := by
  induction L generalizing r with
  | zero => rfl
  | succ L ih =>
    rw [towerIterSpace_succ]
    change (kanSpecSpaceCast (rfl : T.stage s = T.stage s) _).app (op ⦋0⦌) ((towerIterSpace T s (r + 1) L).app (op ⦋0⦌)
      ((towerStepSpace T (s + L) r).app (op ⦋0⦌) ((T.stage (s + L + 1)).base r))) = _
    rw [towerStepSpace_base, ih (r + 1), kanSpecSpaceCast_base]
private lemma towerIterSpace_add {E : Spectrum} (T : AdamsTower E) (s r L₁ L₂ : ℕ) :
    towerIterSpace T (s + L₁) r L₂ ≫ towerIterSpace T s (r + L₂) L₁ =
      kanSpecSpaceCast (congrArg T.stage (Nat.add_assoc s L₁ L₂)) rfl ≫
        towerIterSpace T s r (L₁ + L₂) ≫ kanSpecSpaceCast rfl (by omega : r + (L₁ + L₂) = r + L₂ + L₁) := by
  induction L₂ generalizing r with
  | zero => simp [towerIterSpace_zero, kanSpecSpaceCast]
  | succ L₂ ih =>
    have hstep : ∀ {a b : ℕ} (hab : a = b) (r : ℕ), towerStepSpace T a r ≫ kanSpecSpaceCast (congrArg T.stage hab) rfl =
        kanSpecSpaceCast (congrArg T.stage (congrArg (· + 1) hab)) rfl ≫ towerStepSpace T b r := by rintro _ _ rfl _; simp [kanSpecSpaceCast]
    have hshift : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂), kanSpecSpaceCast (X := T.stage (s + L₁)) rfl hr ≫ towerIterSpace T s r₂ L₁ =
        towerIterSpace T s r₁ L₁ ≫ kanSpecSpaceCast rfl (congrArg (· + L₁) hr) := by rintro _ _ rfl; simp [kanSpecSpaceCast]
    rw [towerIterSpace_succ]
    change (towerStepSpace T (s + L₁ + L₂) r ≫ towerIterSpace T (s + L₁) (r + 1) L₂ ≫ kanSpecSpaceCast rfl _) ≫
        towerIterSpace T s (r + (L₂ + 1)) L₁ =
      kanSpecSpaceCast (congrArg T.stage (Nat.add_assoc s L₁ (L₂ + 1))) rfl ≫
        (towerStepSpace T (s + (L₁ + L₂)) r ≫ towerIterSpace T s (r + 1) (L₁ + L₂) ≫ kanSpecSpaceCast rfl _) ≫ kanSpecSpaceCast rfl _
    rw [Category.assoc, Category.assoc, hshift (by omega : r + 1 + L₂ = r + (L₂ + 1)),
      ← Category.assoc (towerIterSpace T (s + L₁) (r + 1) L₂), ih (r + 1)]
    simp only [Category.assoc]; rw [← Category.assoc (towerStepSpace T (s + L₁ + L₂) r), hstep (Nat.add_assoc s L₁ L₂) r]
    simp only [Category.assoc, kanSpecSpaceCast_comp]
private def adamsTowerIterProj {E : Spectrum} (T : AdamsTower E) (s : ℕ) (k : ℤ) (L : ℕ) :
    kanStableHomotopyGroup (T.stage (s + L)) (k + L) →+ kanStableHomotopyGroup (T.stage s) k :=
  Nat.rec (motive := fun L => kanStableHomotopyGroup (T.stage (s + L)) (k + L) →+ kanStableHomotopyGroup (T.stage s) k)
    (kanStableCast rfl (add_zero k)).toAddMonoidHom
    (fun L ih => ih.comp ((adamsTowerProj T (s + L) (k + L)).comp (kanStableCast rfl (by omega)).toAddMonoidHom)) L
private lemma adamsTowerIterProj_add {E : Spectrum} (T : AdamsTower E) (s : ℕ) (k : ℤ) (L₁ L₂ : ℕ)
    (y : kanStableHomotopyGroup (T.stage (s + L₁ + L₂)) (k + L₁ + L₂)) :
    adamsTowerIterProj T s k L₁ (adamsTowerIterProj T (s + L₁) (k + L₁) L₂ y) =
      adamsTowerIterProj T s k (L₁ + L₂) (kanStableCast (congrArg T.stage (Nat.add_assoc s L₁ L₂)) (by omega) y) := by
  induction L₂ with
  | zero => rfl
  | succ L₂ ih =>
    change adamsTowerIterProj T s k L₁ (adamsTowerIterProj T (s + L₁) (k + L₁) L₂
      (adamsTowerProj T (s + L₁ + L₂) (k + L₁ + L₂) (kanStableCast rfl _ y))) = _
    rw [ih]
    have hstep : ∀ {s₁ s₂ : ℕ} (hs : s₁ = s₂) {k₁ k₂ : ℤ} (hk : k₁ = k₂) (u : kanStableHomotopyGroup (T.stage (s₁ + 1)) (k₁ + 1)),
        kanStableCast (congrArg T.stage hs) hk (adamsTowerProj T s₁ k₁ u) =
          adamsTowerProj T s₂ k₂ (kanStableCast (congrArg T.stage (congrArg (· + 1) hs)) (congrArg (· + 1) hk) u) := by
      rintro _ _ rfl _ _ rfl _; rfl
    rw [hstep (Nat.add_assoc s L₁ L₂) (by omega : k + L₁ + L₂ = k + (L₁ + L₂ : ℕ))]
    change adamsTowerIterProj T s k (L₁ + L₂) (adamsTowerProj T (s + (L₁ + L₂)) (k + (L₁ + L₂ : ℕ)) _) =
      adamsTowerIterProj T s k (L₁ + L₂) (adamsTowerProj T (s + (L₁ + L₂)) (k + (L₁ + L₂ : ℕ)) _)
    congr 2; change kanStableCast _ _ (kanStableCast _ _ y) = kanStableCast _ _ (kanStableCast _ _ y)
    rw [kanStableCast_trans', kanStableCast_trans']

private lemma adamsTowerProj_comm_stepSpace {E : Spectrum} (T : AdamsTower E)
    (hS : ∀ s, IsAdamsStage (T.stage s)) (s : ℕ) (k : ℤ) (hk : 0 ≤ k) (r : ℕ) (hr : 2 ≤ r)
    (a : kanPiAddGroup ((T.stage (s + 1)).space r) ((T.stage (s + 1)).base r)
      (kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)))) :
    adamsTowerProj T s k
        (adamsStageLevelEquiv (hS (s + 1)) (k + 1) r hr (by unfold kanStableShift; omega) a) =
      adamsStageLevelEquiv (hS s) k (r + 1) (by omega) (by unfold kanStableShift; omega)
        (kanPiAddGroupCongr (T.stage s) rfl
          (m₁ := kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)))
          (m₂ := kanStableDeg k - 2 + (r + 1 - kanStableShift k))
          (by unfold kanStableDeg kanStableShift; omega)
          ((kanPiMonoidHom (towerStepSpace T s r) (towerStepSpace_base T s r)
            (kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)) + 1)).toAdditive a)) := by
  let H := kanSpectrumHofib (T.map s)
  have h1 : ∀ {X : KanSpectrum} (hX : X = shiftSpectrum H) (hS1 : IsAdamsStage X)
      (a : kanPiAddGroup (X.space r) (X.base r) (kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)))),
      hofibShiftProj (T.map s) k (kanStableCast hX rfl
        (adamsStageLevelEquiv hS1 (k + 1) r hr (by unfold kanStableShift; omega) a)) =
      adamsStageLevelEquiv (hS s) k (r + 1) (by omega) (by unfold kanStableShift; omega)
        (kanPiAddGroupCongr (T.stage s) rfl
          (m₁ := kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)))
          (m₂ := kanStableDeg k - 2 + (r + 1 - kanStableShift k))
          (by unfold kanStableDeg kanStableShift; omega)
          ((kanPiMonoidHom (kanSpecSpaceCast hX rfl ≫ (kanSpectrumHofibProj (T.map s)).level (r + 1))
            (by change ((kanSpectrumHofibProj (T.map s)).level (r + 1)).app (op ⦋0⦌)
                  ((kanSpecSpaceCast hX rfl).app (op ⦋0⦌) (X.base r)) = _
                rw [kanSpecSpaceCast_base]; exact (kanSpectrumHofibProj (T.map s)).level_base (r + 1))
            (kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)) + 1)).toAdditive a)) := by
    rintro _ rfl hS1 a
    have hj : (1 - shiftOffset k) + (r - kanStableShift (k + 1)) = r + 1 - kanStableShift k := by
      unfold shiftOffset kanStableShift; omega
    have hof : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂) (u₁ : kanLevelGroup (T.stage s) k j₁) (u₂ : kanLevelGroup (T.stage s) k j₂)
        (hn1 : kanStableShift k + j₁ = r + 1) (hn2 : kanStableShift k + j₂ = r + 1)
        (hd1 : kanStableDeg k - 2 + j₁ = kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)))
        (hd2 : kanStableDeg k - 2 + j₂ = kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1))),
        kanPiAddGroupCongr (T.stage s) hn1 hd1 u₁ = kanPiAddGroupCongr (T.stage s) hn2 hd2 u₂ →
        KanSeqColimit.of (kanStepHom (T.stage s) k) j₁ u₁ = KanSeqColimit.of (kanStepHom (T.stage s) k) j₂ u₂ := by
      rintro _ _ rfl u₁ u₂ hn1 _ hd1 _ heq; exact congrArg (KanSeqColimit.of (kanStepHom (T.stage s) k) _) ((kanPiAddGroupCongr (T.stage s) hn1 hd1).injective heq)
    apply hof hj _ _ (by unfold shiftOffset kanStableShift; omega) (by unfold kanStableShift; omega)
      (by unfold shiftOffset kanStableDeg kanStableShift; omega) (by unfold kanStableDeg kanStableShift; omega)
    have hnat : ∀ {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (u : kanPiAddGroup (H.space n₁) (H.base n₁) m₁),
        kanPiAddGroupCongr (T.stage s) hn hm (kanSpectrumLevelMap (kanSpectrumHofibProj (T.map s)) n₁ m₁ u) =
          kanSpectrumLevelMap (kanSpectrumHofibProj (T.map s)) n₂ m₂ (kanPiAddGroupCongr H hn hm u) := by rintro _ _ _ _ rfl rfl _; rfl
    have htr : ∀ {X : KanSpectrum} {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ} (hn1 : n₁ = n₂) (hn2 : n₂ = n₃) (hm1 : m₁ = m₂) (hm2 : m₂ = m₃)
        (u : kanPiAddGroup (X.space n₁) (X.base n₁) m₁),
        kanPiAddGroupCongr X hn2 hm2 (kanPiAddGroupCongr X hn1 hm1 u) = kanPiAddGroupCongr X (hn1.trans hn2) (hm1.trans hm2) u := by
      rintro _ _ _ _ _ _ _ rfl rfl rfl rfl _; rfl
    change kanPiAddGroupCongr (T.stage s) _ _ (kanSpectrumLevelMap (kanSpectrumHofibProj (T.map s)) _ _
      (kanPiAddGroupCongr H _ _ (kanPiAddGroupCongr (shiftSpectrum H) _ _ a))) =
      kanPiAddGroupCongr (T.stage s) _ _ (kanPiAddGroupCongr (T.stage s) _ _ (kanPiAddGroupCongr (T.stage s) _ _ _))
    rw [hnat, htr, htr]
    have hcomp_id : (kanSpecSpaceCast (rfl : shiftSpectrum H = shiftSpectrum H) rfl ≫
        (kanSpectrumHofibProj (T.map s)).level (r + 1)) = (kanSpectrumHofibProj (T.map s)).level (r + 1) := Category.id_comp _
    have hcongr_self : ∀ {X : KanSpectrum} {n m : ℕ} (u : kanPiAddGroup (X.space n) (X.base n) m), kanPiAddGroupCongr X rfl rfl u = u := fun _ => rfl
    have htrH : ∀ {n₁ n₂ m₁ m₂ : ℕ} (hn0 : r = n₁) (hn1 : n₁ + 1 = n₂) (hn2 : n₂ = r + 1) (hm1 : m₁ = m₂)
        (hm2 : m₂ = kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1))) (hm0 : kanStableDeg (k + 1) - 2 + (r - kanStableShift (k + 1)) = m₁),
        kanPiAddGroupCongr H hn2 hm2 (kanPiAddGroupCongr H hn1 hm1 (kanPiAddGroupCongr (shiftSpectrum H) hn0 hm0 a)) = a := by
      rintro _ _ _ _ rfl rfl _ rfl rfl _; rfl
    rw [hcongr_self]; simp only [hcomp_id]
    exact congrArg (kanSpectrumLevelMap (kanSpectrumHofibProj (T.map s)) (r + 1) _) (htrH _ _ _ _ _ _)
  exact h1 (T.stage_succ s) (hS (s + 1)) a

private lemma adamsTowerIterProj_comm_iterSpace {E : Spectrum} (T : AdamsTower E)
    (hS : ∀ s, IsAdamsStage (T.stage s)) (s : ℕ) (k : ℤ) (hk : 0 ≤ k) (r L : ℕ) (hr : 2 ≤ r)
    (a : kanPiAddGroup ((T.stage (s + L)).space r) ((T.stage (s + L)).base r)
      (kanStableDeg (k + L) - 2 + (r - kanStableShift (k + L)))) :
    adamsTowerIterProj T s k L
        (adamsStageLevelEquiv (hS (s + L)) (k + L) r hr (by unfold kanStableShift; omega) a) =
      adamsStageLevelEquiv (hS s) k (r + L) (by omega) (by unfold kanStableShift; omega)
        (kanPiAddGroupCongr (T.stage s) rfl
          (m₁ := kanStableDeg (k + L) - 2 + (r - kanStableShift (k + L)))
          (m₂ := kanStableDeg k - 2 + (r + L - kanStableShift k))
          (by unfold kanStableDeg kanStableShift; omega)
          ((kanPiMonoidHom (towerIterSpace T s r L) (towerIterSpace_base T s r L)
            (kanStableDeg (k + L) - 2 + (r - kanStableShift (k + L)) + 1)).toAdditive a)) := by
  induction L generalizing r with
  | zero =>
    have h0 : ∀ {k₁ k₂ : ℤ} (hk12 : k₁ = k₂) (h1 : kanStableShift k₁ ≤ r) (h2 : kanStableShift k₂ ≤ r)
        (hd : kanStableDeg k₁ - 2 + (r - kanStableShift k₁) = kanStableDeg k₂ - 2 + (r - kanStableShift k₂))
        (u : kanPiAddGroup ((T.stage s).space r) ((T.stage s).base r) (kanStableDeg k₁ - 2 + (r - kanStableShift k₁))),
        kanStableCast rfl hk12 (adamsStageLevelEquiv (hS s) k₁ r hr h1 u) =
          adamsStageLevelEquiv (hS s) k₂ r hr h2 (kanPiAddGroupCongr (T.stage s) rfl hd
            ((kanPiMonoidHom (𝟙 ((T.stage s).space r)) rfl _).toAdditive u)) := by
      rintro _ _ rfl h1 h2 _ u
      change adamsStageLevelEquiv (hS s) _ r hr h1 u = adamsStageLevelEquiv (hS s) _ r hr h2 _
      congr 1; exact Additive.toMul.injective (kanPiMap_id ((T.stage s).base r) _ (Additive.toMul u)).symm
    exact h0 (add_zero k) _ _ _ a
  | succ L ih =>
    let dL1 := kanStableDeg (k + ((L + 1 : ℕ) : ℤ)) - 2 + (r - kanStableShift (k + ((L + 1 : ℕ) : ℤ)))
    let dL' := kanStableDeg (k + (L : ℤ) + 1) - 2 + (r - kanStableShift (k + (L : ℤ) + 1))
    have hstep := adamsTowerProj_comm_stepSpace T hS (s + L) (k + L) (by omega) r hr
      (kanPiAddGroupCongr (T.stage (s + L + 1)) rfl (m₁ := dL1) (m₂ := dL') (by dsimp only [dL1, dL', kanStableDeg, kanStableShift]; omega) a)
    have hcast_eq : ∀ {k₁ k₂ : ℤ} (hk12 : k₁ = k₂) (h1 : kanStableShift k₁ ≤ r) (h2 : kanStableShift k₂ ≤ r)
        (hd : kanStableDeg k₁ - 2 + (r - kanStableShift k₁) = kanStableDeg k₂ - 2 + (r - kanStableShift k₂))
        (u : kanPiAddGroup ((T.stage (s + L + 1)).space r) ((T.stage (s + L + 1)).base r) (kanStableDeg k₁ - 2 + (r - kanStableShift k₁))),
        kanStableCast rfl hk12 (adamsStageLevelEquiv (hS (s + L + 1)) k₁ r hr h1 u) =
          adamsStageLevelEquiv (hS (s + L + 1)) k₂ r hr h2 (kanPiAddGroupCongr (T.stage (s + L + 1)) rfl hd u) := by rintro _ _ rfl _ _ _ _; rfl
    change adamsTowerIterProj T s k L (adamsTowerProj T (s + L) (k + L) (kanStableCast rfl _ _)) = _
    rw [hcast_eq (by omega : k + ((L + 1 : ℕ) : ℤ) = k + L + 1) (by unfold kanStableShift; omega)
      (by unfold kanStableShift; omega) (by unfold kanStableDeg kanStableShift; omega) a, hstep, ih (r + 1) (by omega)]
    have hshift_c : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : kanPiAddGroup ((T.stage (s + L)).space (r + 1)) ((T.stage (s + L)).base (r + 1)) m₁),
        (kanPiMonoidHom (towerIterSpace T s (r + 1) L) (towerIterSpace_base T s (r + 1) L) (m₂ + 1)).toAdditive (kanPiAddGroupCongr (T.stage (s + L)) rfl hm u) =
        kanPiAddGroupCongr (T.stage s) rfl hm ((kanPiMonoidHom (towerIterSpace T s (r + 1) L) (towerIterSpace_base T s (r + 1) L) (m₁ + 1)).toAdditive u) := by
      rintro _ _ rfl _; rfl
    rw [hshift_c]
    have hfin : ∀ {r₁ r₂ d₁ d₂ d₃ : ℕ} (hr12 : r₁ = r₂) (h2r1 : 2 ≤ r₁) (h2r2 : 2 ≤ r₂) (hkr1 : kanStableShift k ≤ r₁) (hkr2 : kanStableShift k ≤ r₂)
        (hd12 : d₁ = d₂) (hd23 : d₂ = d₃) (hd3 : d₃ = kanStableDeg k - 2 + (r₁ - kanStableShift k)) (hd1' : d₁ = kanStableDeg k - 2 + (r₂ - kanStableShift k))
        (u : kanPiAddGroup ((T.stage (s + L + 1)).space r) ((T.stage (s + L + 1)).base r) d₁)
        (f1 : (T.stage (s + L + 1)).space r ⟶ (T.stage (s + L)).space (r + 1)) (hf1 : f1.app (op ⦋0⦌) _ = (T.stage (s + L)).base (r + 1))
        (f2 : (T.stage (s + L)).space (r + 1) ⟶ (T.stage s).space r₁) (hf2 : f2.app (op ⦋0⦌) _ = (T.stage s).base r₁)
        (f3 : (T.stage (s + L + 1)).space r ⟶ (T.stage s).space r₂) (hf3 : f3.app (op ⦋0⦌) _ = (T.stage s).base r₂)
        (hfeq : f1 ≫ f2 ≫ kanSpecSpaceCast rfl hr12 = f3),
        adamsStageLevelEquiv (hS s) k r₁ h2r1 hkr1 (kanPiAddGroupCongr (T.stage s) rfl hd3 (kanPiAddGroupCongr (T.stage s) rfl hd23
            ((kanPiMonoidHom f2 hf2 (d₂ + 1)).toAdditive ((kanPiMonoidHom f1 hf1 (d₂ + 1)).toAdditive (kanPiAddGroupCongr (T.stage (s + L + 1)) rfl hd12 u))))) =
        adamsStageLevelEquiv (hS s) k r₂ h2r2 hkr2 (kanPiAddGroupCongr (T.stage s) rfl hd1' ((kanPiMonoidHom f3 hf3 (d₁ + 1)).toAdditive u)) := by
      rintro _ _ _ _ _ rfl _ _ _ _ rfl rfl hd3 _ u f1 hf1 f2 hf2 f3 hf3 hfeq
      have hff : f1 ≫ f2 = f3 := by simpa [kanSpecSpaceCast] using hfeq
      subst hff; congr 1; congr 1; exact Additive.toMul.injective (kanPiMap_comp f1 hf1 f2 hf2 _ (Additive.toMul u)).symm
    exact hfin (by omega : r + 1 + L = r + (L + 1)) (by omega) (by omega) (by unfold kanStableShift; omega)
      (by unfold kanStableShift; omega) (by dsimp only [dL1, dL', kanStableDeg, kanStableShift]; omega)
      (by dsimp only [dL', kanStableDeg, kanStableShift]; omega) (by unfold kanStableDeg kanStableShift; omega)
      (by dsimp only [dL1, kanStableDeg, kanStableShift]; omega) a (towerStepSpace T (s + L) r)
      (towerStepSpace_base T (s + L) r) (towerIterSpace T s (r + 1) L) (towerIterSpace_base T s (r + 1) L)
      (towerIterSpace T s r (L + 1)) (towerIterSpace_base T s r (L + 1)) rfl

private lemma adamsStep2_transport {E : Spectrum} (T : AdamsTower E) (hS : ∀ s, IsAdamsStage (T.stage s))
    (s' n L₀ r : ℕ) (hr : 2 ≤ r)
    (y : kanStableHomotopyGroup (T.stage (s' + (L₀ + 1))) ((s' + n : ℕ) + ((L₀ + 1 : ℕ) : ℤ)))
    (hdvd : ∀ u : Additive (kanPi ((T.stage (s' + (L₀ + 1))).space r) ((T.stage (s' + (L₀ + 1))).base r)
        (r + s' + (L₀ + 1) + n - 1 + 1)),
      ∃ w : Additive (kanPi ((T.stage s').space (r + 1 + L₀)) ((T.stage s').base (r + 1 + L₀))
        (r + s' + (L₀ + 1) + n - 1 + 1)),
        (2 : ℤ) • w = (kanPiMonoidHom (towerStepSpace T (s' + L₀) r ≫ towerIterSpace T s' (r + 1) L₀)
          (by change (towerIterSpace T s' (r + 1) L₀).app (op ⦋0⦌) ((towerStepSpace T (s' + L₀) r).app (op ⦋0⦌) ((T.stage (s' + L₀ + 1)).base r)) = _; rw [towerStepSpace_base]; exact towerIterSpace_base T s' (r + 1) L₀)
          (r + s' + (L₀ + 1) + n - 1)).toAdditive u) :
    ∃ w : kanStableHomotopyGroup (T.stage s') ((s' + n : ℕ) : ℤ),
      (2 : ℤ) • w = adamsTowerIterProj T s' ((s' + n : ℕ) : ℤ) (L₀ + 1) y := by
  let m := r + s' + (L₀ + 1)
  let degZ := kanStableDeg ((s' + n : ℕ) + ((L₀ + 1 : ℕ) : ℤ)) - 2 + (r - kanStableShift ((s' + n : ℕ) + ((L₀ + 1 : ℕ) : ℤ)))
  let degX := kanStableDeg ((s' + n : ℕ) : ℤ) - 2 + ((r + (L₀ + 1)) - kanStableShift ((s' + n : ℕ) : ℤ))
  let eZ := adamsStageLevelEquiv (hS (s' + (L₀ + 1))) ((s' + n : ℕ) + ((L₀ + 1 : ℕ) : ℤ)) r hr (by unfold kanStableShift; omega)
  let eX := adamsStageLevelEquiv (hS s') ((s' + n : ℕ) : ℤ) (r + (L₀ + 1)) (by omega) (by unfold kanStableShift; omega)
  have hdegZ : degZ = m + n - 2 := by dsimp only [degZ, m, kanStableDeg, kanStableShift]; omega
  have hdegX : degX = m + n - 2 := by dsimp only [degX, m, kanStableDeg, kanStableShift]; omega
  have haux : ∀ {r' d' : ℕ} (hr' : r' = r + (L₀ + 1)) (hd' : d' + 1 = (m + n - 2) + 2)
      (f : (T.stage (s' + (L₀ + 1))).space r ⟶ (T.stage s').space r') (hf : f.app (op ⦋0⦌) _ = (T.stage s').base r')
      (hfeq : f ≫ kanSpecSpaceCast rfl hr' = towerIterSpace T s' r (L₀ + 1)),
      (∀ u : Additive (kanPi ((T.stage (s' + (L₀ + 1))).space r) ((T.stage (s' + (L₀ + 1))).base r) (d' + 1)),
        ∃ w : Additive (kanPi ((T.stage s').space r') ((T.stage s').base r') (d' + 1)),
          (2 : ℤ) • w = (kanPiMonoidHom f hf d').toAdditive u) →
      ∀ u : kanPiAddGroup ((T.stage (s' + (L₀ + 1))).space r) ((T.stage (s' + (L₀ + 1))).base r) (m + n - 2),
        ∃ w : kanPiAddGroup ((T.stage s').space (r + (L₀ + 1))) ((T.stage s').base (r + (L₀ + 1))) (m + n - 2),
          (2 : ℤ) • w = (kanPiMonoidHom (towerIterSpace T s' r (L₀ + 1)) (towerIterSpace_base T s' r (L₀ + 1)) (m + n - 2 + 1)).toAdditive u := by
    rintro r' d' rfl hd' f hf hfeq h u
    have hd'' : d' = m + n - 2 + 1 := by omega
    subst hd''
    have hff : f = towerIterSpace T s' r (L₀ + 1) := by simpa [kanSpecSpaceCast] using hfeq
    subst hff; exact h u
  have hdvd' := haux (by omega : r + 1 + L₀ = r + (L₀ + 1)) (by dsimp only [m]; omega)
    (towerStepSpace T (s' + L₀) r ≫ towerIterSpace T s' (r + 1) L₀) _ (by rw [towerIterSpace_succ, Category.assoc]) hdvd
  obtain ⟨w0, hw0⟩ := hdvd' (kanPiAddGroupCongr (T.stage (s' + (L₀ + 1))) rfl hdegZ (eZ.symm y))
  refine ⟨eX (kanPiAddGroupCongr (T.stage s') rfl hdegX.symm w0), ?_⟩
  have hcomm := adamsTowerIterProj_comm_iterSpace T hS s' ((s' + n : ℕ) : ℤ) (by omega) r (L₀ + 1) hr (eZ.symm y)
  rw [eZ.apply_symm_apply] at hcomm
  rw [hcomm, ← map_zsmul]; congr 1; rw [← map_zsmul, hw0]
  have hnat : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (hd' : d₁ = degX) (hd'' : d₂ = degX)
      (u : kanPiAddGroup ((T.stage (s' + (L₀ + 1))).space r) ((T.stage (s' + (L₀ + 1))).base r) d₁),
      kanPiAddGroupCongr (T.stage s') rfl hd'' ((kanPiMonoidHom (towerIterSpace T s' r (L₀ + 1)) (towerIterSpace_base T s' r (L₀ + 1)) (d₂ + 1)).toAdditive
        (kanPiAddGroupCongr (T.stage (s' + (L₀ + 1))) rfl hd u)) =
      kanPiAddGroupCongr (T.stage s') rfl hd' ((kanPiMonoidHom (towerIterSpace T s' r (L₀ + 1)) (towerIterSpace_base T s' r (L₀ + 1)) (d₁ + 1)).toAdditive u) := by
    rintro _ _ rfl rfl _ _; rfl
  exact hnat hdegZ _ hdegX.symm (eZ.symm y)

end TowerIterMaps

/-! ### 2. Postnikov `2^R`-Divisibility and Odd-Torsion Intersection -/

section DivisibilityAndIntersection

private theorem adamsTower_two_pow_divisible_aux {E : Spectrum} (T : AdamsTower E)
    (hS : ∀ s, IsAdamsStage (T.stage s))
    (hConnS : ∀ s r, 2 ≤ r → ∀ j < r + s, Subsingleton (kanPi ((T.stage s).space r) ((T.stage s).base r) j))
    (hProj0 : ∀ s d r, d + 5 ≤ r → Mod2CapProduct.cohomologyMap ((kanSpectrumHofibProj (T.map s)).level r) (d + r) = 0)
    (n : ℕ) :
    ∀ (s R : ℕ), ∃ L : ℕ, ∀ (d : ℕ), d < n →
      ∀ (y : kanStableHomotopyGroup (T.stage (s + L)) ((s + d : ℕ) + (L : ℤ))),
        ∃ w : kanStableHomotopyGroup (T.stage s) ((s + d : ℕ) : ℤ),
          (2 ^ R : ℤ) • w = adamsTowerIterProj T s ((s + d : ℕ) : ℤ) L y := by
  induction n with
  | zero => intro s R; exact ⟨0, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hinner : ∀ (j : ℕ), j ≤ n → ∀ (s' : ℕ), ∃ L : ℕ, ∀ (r : ℕ), 2 ≤ r →
        ∀ (q : ℕ), 1 ≤ q → q < 2 * (r + s' + L) →
          Mod2CapProduct.cohomologyMap (postnikovMap (towerIterSpace T s' r L) (r + s' + L - 1 + j)) q = 0 := by
      intro j; induction j with
      | zero =>
        intro _ s'; refine ⟨0, fun r hr q hq1 _ => ?_⟩
        apply LinearMap.ext; intro u
        have hPpi : ∀ t, Subsingleton (kanPi (postnikovStage ((T.stage s').space r) (r + s' - 1))
            (postnikovBase ((T.stage s').space r) (r + s' - 1) ((T.stage s').base r)) t) := fun t => by
          by_cases ht : t ≤ r + s' - 1
          · exact (Equiv.ofBijective _ (postnikovProj_kanPi_bijective ((T.stage s').base r) ht)).subsingleton_congr.mp
              (hConnS s' r hr t (by omega))
          · exact postnikovStage_kanPi_subsingleton ((T.stage s').base r) (by omega)
        have hPcoh : Subsingleton (Mod2CapProduct.Cohomology (postnikovStage ((T.stage s').space r) (r + s' - 1)) q) :=
          (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
            (hurewicz_cohomology_vanish (ZMod 2) (postnikovBase _ _ ((T.stage s').base r)) (by omega) (Nat.lt_succ_self q) (fun t _ => hPpi t))
        exact hPcoh.elim _ 0
      | succ j ihj =>
        intro hj s'
        have hfg : AddGroup.FG (kanStableHomotopyGroup (T.stage s') ((s' + j : ℕ) : ℤ)) := by
          let e0 := adamsStageLevelEquiv (hS s') ((s' + j : ℕ) : ℤ) 2 le_rfl (by unfold kanStableShift; omega)
          have : AddGroup.FG (kanPiAddGroup ((T.stage s').space 2) ((T.stage s').base 2)
              (kanStableDeg ((s' + j : ℕ) : ℤ) - 2 + (2 - kanStableShift ((s' + j : ℕ) : ℤ)))) := (hS s').fg 0 _
          exact AddGroup.fg_of_surjective (f := e0.toAddMonoidHom) e0.surjective
        obtain ⟨e, he⟩ := exists_two_factor_of_fg (kanStableHomotopyGroup (T.stage s') ((s' + j : ℕ) : ℤ))
        obtain ⟨Lf, hLf⟩ := ih s' (e + 1)
        obtain ⟨ψ_st, hψ_st⟩ := he (adamsTowerIterProj T s' ((s' + j : ℕ) : ℤ) Lf) (hLf j (by omega))
        obtain ⟨Lg, hLg⟩ := ihj (by omega) (s' + Lf)
        refine ⟨Lf + Lg, fun r hr q hq1 hqm => ?_⟩
        let g := towerIterSpace T (s' + Lf) r Lg; let f := towerIterSpace T s' (r + Lg) Lf
        let m := r + s' + (Lf + Lg); let degY := m + j - 2
        have hfac_space : ∃ ψ : Additive (kanPi ((T.stage (s' + Lf)).space (r + Lg)) ((T.stage (s' + Lf)).base (r + Lg)) (degY + 2)) →+
            Additive (kanPi ((T.stage s').space (r + Lg + Lf)) ((T.stage s').base (r + Lg + Lf)) (degY + 2)),
            ∀ a, (2 : ℤ) • ψ a = (kanPiMonoidHom f (towerIterSpace_base T s' (r + Lg) Lf) (degY + 1)).toAdditive a := by
          let d1 := kanStableDeg ((s' + j : ℕ) + (Lf : ℤ)) - 2 + ((r + Lg) - kanStableShift ((s' + j : ℕ) + (Lf : ℤ)))
          let d2 := kanStableDeg ((s' + j : ℕ) : ℤ) - 2 + ((r + Lg + Lf) - kanStableShift ((s' + j : ℕ) : ℤ))
          let eY := (kanPiAddGroupCongr (T.stage (s' + Lf)) rfl (m₁ := degY) (m₂ := d1) (by dsimp only [degY, m, d1, kanStableDeg, kanStableShift]; omega)).trans
            (adamsStageLevelEquiv (hS (s' + Lf)) ((s' + j : ℕ) + (Lf : ℤ)) (r + Lg) (by omega) (by unfold kanStableShift; omega))
          let eX := (kanPiAddGroupCongr (T.stage s') rfl (m₁ := degY) (m₂ := d2) (by dsimp only [degY, m, d2, kanStableDeg, kanStableShift]; omega)).trans
            (adamsStageLevelEquiv (hS s') ((s' + j : ℕ) : ℤ) (r + Lg + Lf) (by omega) (by unfold kanStableShift; omega))
          refine ⟨eX.symm.toAddMonoidHom.comp (ψ_st.comp eY.toAddMonoidHom), fun a => ?_⟩
          apply eX.injective; rw [map_zsmul]
          change (2 : ℤ) • eX (eX.symm (ψ_st (eY a))) = eX ((kanPiMonoidHom f _ _).toAdditive a)
          rw [eX.apply_symm_apply, hψ_st (eY a)]
          have hcomm := adamsTowerIterProj_comm_iterSpace T hS s' ((s' + j : ℕ) : ℤ) (by omega) (r + Lg) Lf (by omega)
            (kanPiAddGroupCongr (T.stage (s' + Lf)) rfl (m₁ := degY) (m₂ := d1) (by dsimp only [degY, m, d1, kanStableDeg, kanStableShift]; omega) a)
          have hnat : ∀ {a1 a2 : ℕ} (ha : a1 = a2) (ha2 : a1 = d2) (ha3 : a2 = d2)
              (u : kanPiAddGroup ((T.stage (s' + Lf)).space (r + Lg)) ((T.stage (s' + Lf)).base (r + Lg)) a1),
              kanPiAddGroupCongr (T.stage s') rfl ha3 ((kanPiMonoidHom f (towerIterSpace_base T s' (r + Lg) Lf) (a2 + 1)).toAdditive
                (kanPiAddGroupCongr (T.stage (s' + Lf)) rfl ha u)) =
              kanPiAddGroupCongr (T.stage s') rfl ha2 ((kanPiMonoidHom f (towerIterSpace_base T s' (r + Lg) Lf) (a1 + 1)).toAdditive u) := by
            rintro _ _ rfl rfl _ _; rfl
          exact hcomm.trans (congrArg (adamsStageLevelEquiv (hS s') ((s' + j : ℕ) : ℤ) (r + Lg + Lf) (by omega) _) (hnat _ _ _ a))
        have hstep := postnikovStage_coh_zero_step g f (towerIterSpace_base T (s' + Lf) r Lg)
          (towerIterSpace_base T s' (r + Lg) Lf) (m := m) (n := degY) (by dsimp only [m]; omega) (by dsimp only [m, degY]; omega) hq1 hqm
          (fun t ht => hConnS (s' + Lf) (r + Lg) (by omega) t (by dsimp only [m] at ht; omega))
          (by rw [show degY + 1 = r + (s' + Lf) + Lg - 1 + j by dsimp only [degY, m]; omega]; exact hLg r hr q hq1 (by omega))
          hfac_space
        have hadd := towerIterSpace_add T s' r Lf Lg
        have hdeg_eq : degY + 2 = m - 1 + (j + 1) := by dsimp only [degY, m]; omega
        rw [hdeg_eq, hadd] at hstep
        have hcast_iso : ∀ {X Y : KanSpectrum} (hX : X = Y) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (p : ℕ),
            Function.Bijective (Mod2CapProduct.cohomologyMap (postnikovMap (kanSpecSpaceCast hX hr) p) q) := by
          rintro X _ rfl r₁ _ rfl p
          have hid : postnikovMap (kanSpecSpaceCast (rfl : X = X) (rfl : r₁ = r₁)) p = 𝟙 _ := by
            ext _ x; exact Quotient.inductionOn x fun _ => rfl
          have hid_coh : ∀ u, Mod2CapProduct.cohomologyMap (𝟙 (postnikovStage (X.space r₁) p)) q u = u :=
            fun u => Submodule.Quotient.induction_on _ u fun _ => rfl
          rw [hid]; exact ⟨fun a b h => by rwa [hid_coh, hid_coh] at h, fun y => ⟨y, hid_coh y⟩⟩
        have hcomp_pm : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (p : ℕ),
            postnikovMap (a ≫ b) p = postnikovMap a p ≫ postnikovMap b p := by
          intro _ _ _ _ _ _; ext _ x; exact Quotient.inductionOn x fun _ => rfl
        have hcomp_coh : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (z : Mod2CapProduct.Cohomology C q),
            Mod2CapProduct.cohomologyMap (a ≫ b) q z = Mod2CapProduct.cohomologyMap a q (Mod2CapProduct.cohomologyMap b q z) :=
          fun {A B C} a b z => Submodule.Quotient.induction_on _ z fun _ => rfl
        apply LinearMap.ext; intro u
        obtain ⟨u', hu'⟩ := (hcast_iso (X := T.stage s') rfl (by omega : r + (Lf + Lg) = r + Lg + Lf) (m - 1 + (j + 1))).2 u
        apply (hcast_iso (congrArg T.stage (Nat.add_assoc s' Lf Lg)) rfl (m - 1 + (j + 1))).1
        rw [LinearMap.zero_apply, map_zero]; have h0 := LinearMap.congr_fun hstep u'
        rw [hcomp_pm, hcomp_pm, hcomp_coh, hcomp_coh, hu'] at h0; exact h0
    have hstep2 : ∀ s' : ℕ, ∃ L₁ : ℕ, ∀ y : kanStableHomotopyGroup (T.stage (s' + L₁)) ((s' + n : ℕ) + (L₁ : ℤ)),
        ∃ w : kanStableHomotopyGroup (T.stage s') ((s' + n : ℕ) : ℤ),
          (2 : ℤ) • w = adamsTowerIterProj T s' ((s' + n : ℕ) : ℤ) L₁ y := fun s' => by
      obtain ⟨L₀, hL₀⟩ := hinner n le_rfl s'
      refine ⟨L₀ + 1, fun y => ?_⟩
      let r := s' + L₀ + n + 8; let m := r + s' + (L₀ + 1)
      let g := towerStepSpace T (s' + L₀) r; let f := towerIterSpace T s' (r + 1) L₀
      have hg0 : Mod2CapProduct.cohomologyMap g (m + n) = 0 := by
        have hcomp_c : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (u : Mod2CapProduct.Cohomology C (m + n)),
            Mod2CapProduct.cohomologyMap (a ≫ b) (m + n) u = Mod2CapProduct.cohomologyMap a (m + n) (Mod2CapProduct.cohomologyMap b (m + n) u) :=
          fun {A B C} a b u => Submodule.Quotient.induction_on _ u fun _ => rfl
        apply LinearMap.ext; intro u
        have h0 := hProj0 (s' + L₀) (s' + L₀ + n) (r + 1) (by dsimp only [r]; omega)
        rw [show (s' + L₀ + n) + (r + 1) = m + n by dsimp only [m]; omega] at h0
        have h0u : Mod2CapProduct.cohomologyMap ((kanSpectrumHofibProj (T.map (s' + L₀))).level (r + 1)) (m + n) u = 0 :=
          LinearMap.congr_fun h0 u
        refine (hcomp_c (kanSpecSpaceCast (T.stage_succ (s' + L₀)) rfl)
          ((kanSpectrumHofibProj (T.map (s' + L₀))).level (r + 1)) u).trans ?_
        exact (congrArg (Mod2CapProduct.cohomologyMap (kanSpecSpaceCast (T.stage_succ (s' + L₀)) rfl) (m + n)) h0u).trans (map_zero _)
      have hdvd := kanPi_two_dvd_of_coh_zero g f (towerStepSpace_base T (s' + L₀) r) (towerIterSpace_base T s' (r + 1) L₀)
        (m := m) (k := m + n - 1) (by dsimp only [m, r]; omega) (by dsimp only [m, r]; omega) (by dsimp only [m, r]; omega)
        (fun t ht => hConnS (s' + (L₀ + 1)) r (by dsimp only [r]; omega) t (by dsimp only [m] at ht; omega))
        (fun t ht => hConnS (s' + L₀) (r + 1) (by dsimp only [r]; omega) t (by dsimp only [m] at ht; omega))
        (fun t ht => hConnS s' (r + 1 + L₀) (by dsimp only [r]; omega) t (by dsimp only [m] at ht; omega))
        (by rw [show m + n - 1 + 2 = m + n + 1 by dsimp only [m, r]; omega,
                show m + n - 1 = (r + 1) + s' + L₀ - 1 + n by dsimp only [m, r]; omega]
            exact hL₀ (r + 1) (by dsimp only [r]; omega) (m + n + 1) (by omega) (by dsimp only [m, r]; omega))
        (by rw [show m + n - 1 + 1 = m + n by dsimp only [m, r]; omega]; exact hg0)
      exact adamsStep2_transport T hS s' n L₀ r (by dsimp only [r]; omega) y hdvd
    have hcast_iter : ∀ {s₀ L₁ L₂ : ℕ} {k₀ k₁ : ℤ} (hk : k₁ = k₀ + L₁)
        (u : kanStableHomotopyGroup (T.stage (s₀ + L₁ + L₂)) (k₁ + L₂)),
        adamsTowerIterProj T s₀ k₀ L₁ (kanStableCast rfl hk (adamsTowerIterProj T (s₀ + L₁) k₁ L₂ u)) =
        adamsTowerIterProj T s₀ k₀ (L₁ + L₂)
          (kanStableCast (congrArg T.stage (Nat.add_assoc s₀ L₁ L₂)) (by omega)
            (kanStableCast rfl (congrArg (· + (L₂ : ℤ)) hk) u)) := by
      rintro s₀ L₁ L₂ k₀ _ rfl u; exact adamsTowerIterProj_add T s₀ k₀ L₁ L₂ u
    have hpow_top : ∀ (R s' : ℕ), ∃ L : ℕ, ∀ y : kanStableHomotopyGroup (T.stage (s' + L)) ((s' + n : ℕ) + (L : ℤ)),
        ∃ w : kanStableHomotopyGroup (T.stage s') ((s' + n : ℕ) : ℤ),
          (2 ^ R : ℤ) • w = adamsTowerIterProj T s' ((s' + n : ℕ) : ℤ) L y := by
      intro R; induction R with
      | zero => intro s'; exact ⟨0, fun y => ⟨kanStableCast rfl (add_zero _) y, by simp [adamsTowerIterProj]⟩⟩
      | succ R ihR =>
        intro s'; obtain ⟨L₁, hL₁⟩ := hstep2 s'; obtain ⟨L₂, hL₂⟩ := ihR (s' + L₁)
        refine ⟨L₁ + L₂, fun y => ?_⟩
        let y' : kanStableHomotopyGroup (T.stage (s' + L₁ + L₂)) (((s' + L₁ + n : ℕ) : ℤ) + (L₂ : ℤ)) :=
          kanStableCast (congrArg T.stage (Nat.add_assoc s' L₁ L₂).symm) (by omega) y
        obtain ⟨w₂, hw₂⟩ := hL₂ y'; obtain ⟨w₁, hw₁⟩ := hL₁ (kanStableCast rfl (by omega) w₂)
        refine ⟨w₁, ?_⟩
        rw [pow_succ, mul_smul, hw₁, ← map_zsmul, show (2 ^ R : ℤ) • kanStableCast rfl (by omega) w₂ =
          kanStableCast rfl (by omega) ((2 ^ R : ℤ) • w₂) from (map_zsmul _ _ _).symm, hw₂,
          hcast_iter (by omega : ((s' + L₁ + n : ℕ) : ℤ) = ((s' + n : ℕ) : ℤ) + L₁) y']
        congr 1; simp [y', kanStableCast_trans', kanStableCast_refl']
    intro s R; obtain ⟨Ltop, hLtop⟩ := hpow_top R s; obtain ⟨Lbot, hLbot⟩ := ih (s + Ltop) R
    refine ⟨Ltop + Lbot, fun d hd y => ?_⟩
    by_cases hdn : d < n
    · let y' : kanStableHomotopyGroup (T.stage (s + Ltop + Lbot)) (((s + Ltop + d : ℕ) : ℤ) + (Lbot : ℤ)) :=
        kanStableCast (congrArg T.stage (Nat.add_assoc s Ltop Lbot).symm) (by omega) y
      obtain ⟨w', hw'⟩ := hLbot d hdn y'
      refine ⟨adamsTowerIterProj T s ((s + d : ℕ) : ℤ) Ltop (kanStableCast rfl (by omega) w'), ?_⟩
      rw [← map_zsmul, ← map_zsmul, hw', hcast_iter (by omega : ((s + Ltop + d : ℕ) : ℤ) = ((s + d : ℕ) : ℤ) + Ltop) y']
      congr 1; simp [y', kanStableCast_trans', kanStableCast_refl']
    · have hdeq : d = n := by omega
      subst hdeq
      let y' : kanStableHomotopyGroup (T.stage (s + Ltop + Lbot)) (((s + d : ℕ) : ℤ) + Ltop + Lbot) :=
        kanStableCast (congrArg T.stage (Nat.add_assoc s Ltop Lbot).symm) (by omega) y
      obtain ⟨w, hw⟩ := hLtop (adamsTowerIterProj T (s + Ltop) (((s + d : ℕ) : ℤ) + Ltop) Lbot y')
      refine ⟨w, hw.trans ?_⟩
      rw [adamsTowerIterProj_add]; congr 1; simp [y', kanStableCast_trans', kanStableCast_refl']

private lemma adamsExactCouple_iIter_eq_iterProj {E : Spectrum} (T : AdamsTower E)
    (s : ℕ) (t : ℤ) (L : ℕ) (z : (adamsExactCouple T).D ((s : ℤ) + (L : ℕ)) (t + (L : ℕ))) :
    (adamsExactCouple T).iIter L (s : ℤ) t z = adamsTowerIterProj T s t L
      ((adamsExactCouple T).dCast (s₁ := (s : ℤ) + (L : ℕ)) (s₂ := ((s + L : ℕ) : ℤ)) (by omega) rfl z) := by
  induction L with
  | zero =>
    have h0 : ∀ {s₁ t₁ : ℤ} (hs : s₁ = (s : ℤ)) (ht : t₁ = t) (u : (adamsExactCouple T).D s₁ t₁),
        (adamsExactCouple T).dCast hs ht u = kanStableCast rfl ht ((adamsExactCouple T).dCast hs rfl u) := by rintro _ _ rfl rfl _; rfl
    exact h0 (by omega) (add_zero t) z
  | succ L ih =>
    rw [(adamsExactCouple T).iIter_succ_right, ih]
    change adamsTowerIterProj T s t L _ = adamsTowerIterProj T s t L (adamsTowerProj T (s + L) (t + L) _)
    congr 1
    have hstep : ∀ {s₁ t₁ : ℤ} (hs1 : s₁ = ((s + L : ℕ) : ℤ) + 1) (ht1 : t₁ = (t + (L : ℕ)) + 1)
        (hs2 : s₁ = ((s + L + 1 : ℕ) : ℤ)) (u : (adamsExactCouple T).D s₁ t₁),
        (adamsExactCouple T).i ((s + L : ℕ) : ℤ) (t + (L : ℕ)) ((adamsExactCouple T).dCast hs1 ht1 u) =
          adamsTowerProj T (s + L) (t + L) (kanStableCast rfl ht1 ((adamsExactCouple T).dCast hs2 rfl u)) := by rintro _ _ rfl rfl _ _; rfl
    exact hstep (by omega) (by omega) (by omega) z

/-- Every element of `⋂_r im(i^r)` at any nonnegative Adams filtration `s` is odd-order torsion. -/
theorem adamsTower_iIter_intersection_oddTorsion (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s : ℕ) (t : ℤ)
    (y : (adamsExactCouple (buildAdamsTower E hConn hFin)).D (s : ℤ) t)
    (hdiv : ∀ r : ℕ, ∃ z : (adamsExactCouple (buildAdamsTower E hConn hFin)).D ((s : ℤ) + r) (t + r),
      (adamsExactCouple (buildAdamsTower E hConn hFin)).iIter r (s : ℤ) t z = y) :
    IsOddTorsion y := by
  let T := buildAdamsTower E hConn hFin; let hS := buildAdamsTower_isAdamsStage E hConn hFin
  by_cases hts : t < (s : ℤ)
  · rw [(buildAdamsTower_vanishing E hConn hFin s t hts).elim y 0]; exact isOddTorsion_zero
  · have hfg : AddGroup.FG (kanStableHomotopyGroup (T.stage s) t) := by
      let e0 := adamsStageLevelEquiv (hS s) t 2 le_rfl (by unfold kanStableShift; omega)
      have : AddGroup.FG (kanPiAddGroup ((T.stage s).space 2) ((T.stage s).base 2) (kanStableDeg t - 2 + (2 - kanStableShift t))) := (hS s).fg 0 _
      exact AddGroup.fg_of_surjective (f := e0.toAddMonoidHom) e0.surjective
    have hfinM : Module.Finite ℤ (kanStableHomotopyGroup (T.stage s) t) := by
      obtain ⟨S, hSgen, hSfin⟩ := (AddGroup.fg_iff (G := kanStableHomotopyGroup (T.stage s) t)).mp hfg
      refine Module.finite_def.mpr ⟨hSfin.toFinset, eq_top_iff.mpr fun x _ => ?_⟩
      exact (AddSubgroup.closure_le (K := (Submodule.span ℤ (hSfin.toFinset : Set (kanStableHomotopyGroup (T.stage s) t))).toAddSubgroup)).mpr
        Submodule.subset_span (by rw [Set.Finite.coe_toFinset, hSgen]; exact AddSubgroup.mem_top x)
    have : Module.Finite ℤ ((adamsExactCouple T).D (s : ℤ) t) := hfinM
    rw [← isOddTorsion_iff_forall_two_pow_dvd]; intro R
    let d := (t - s).toNat; have ht_eq : t = ((s + d : ℕ) : ℤ) := by omega
    obtain ⟨L, hL⟩ := adamsTower_two_pow_divisible_aux T hS (buildAdamsTower_space_conn E hConn hFin)
      (adamsStage_proj_space_coh_zero E hConn hFin) (d + 1) s R
    obtain ⟨z, hz⟩ := hdiv L; rw [adamsExactCouple_iIter_eq_iterProj T s t L z] at hz
    let z' : kanStableHomotopyGroup (T.stage (s + L)) (t + L) :=
      (adamsExactCouple T).dCast (s₁ := (s : ℤ) + (L : ℕ)) (s₂ := ((s + L : ℕ) : ℤ)) (by omega) rfl z
    have htr : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (u : kanStableHomotopyGroup (T.stage (s + L)) (k₁ + L)) (x : kanStableHomotopyGroup (T.stage s) k₁),
        adamsTowerIterProj T s k₁ L u = x →
        (∃ w : kanStableHomotopyGroup (T.stage s) k₂, (2 ^ R : ℤ) • w = adamsTowerIterProj T s k₂ L (kanStableCast rfl (congrArg (· + (L : ℤ)) hk) u)) →
        ∃ w : kanStableHomotopyGroup (T.stage s) k₁, (2 ^ R : ℤ) • w = x := by rintro _ _ rfl _ _ rfl h; exact h
    exact htr ht_eq z' y hz (hL d (Nat.lt_succ_self d) (kanStableCast rfl (congrArg (· + (L : ℤ)) ht_eq) z'))

end DivisibilityAndIntersection

/-! ### 3. Main Convergence Theorem and Concrete Sanity Check -/

section MainTheorem

/-- For any connective finite-type sequential spectrum `E`, an `H𝔽₂`-Adams tower `T` over `E`
produces a half-plane `BigradedExactCouple ℤ 0` (`adamsExactCouple T`) whose `s = 0` abutment is
`stableHomotopyGroup E n`, whose `E_2`-page is canonically isomorphic to
`Ext_𝒜^{s, t}(H^*(E; 𝔽₂), 𝔽₂)`, whose associated graded of the Adams filtration satisfies
`F^s π_n^s(E) / F^{s+1} π_n^s(E) ≃ₗ[ℤ] E_∞^{s, n+s}`, and whose infinite intersection
`⋂_s F^s π_n^s(E)` is the odd-order torsion subgroup of `π_n^s(E)`. -/
theorem adams_spectral_sequence_convergence
    (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E) :
    ∃ (T : AdamsTower E),
      let C : BigradedExactCouple ℤ 0 := adamsExactCouple T
      IsHalfPlane C ∧
      (∀ n : ℤ, Function.Bijective (adamsAbutmentMap T n : C.D 0 n →+ stableHomotopyGroup E n)) ∧
      (∀ s t : ℕ, Function.Bijective (adamsE2Map T hConn hFin s t :
        C.pageE 2 s t →+ globalResExt (adamsCohomologyRes E hConn hFin) trivialAModule s t)) ∧
      (∀ (n : ℤ) (s : ℕ),
        Function.Bijective (adamsFiltrationMap T n s :
          filtrationGraded C n s →ₗ[ℤ] pageEInfty C (s : ℤ) (n + s))) ∧
      (∀ (n : ℤ) (x : stableHomotopyGroup E n),
        (∀ s : ℕ, x ∈ adamsFiltration T n s) ↔ ∃ m : ℕ, Odd m ∧ (m : ℤ) • x = 0) := by
  let T := buildAdamsTower E hConn hFin
  let C : BigradedExactCouple ℤ 0 := adamsExactCouple T
  refine ⟨T, adamsExactCouple_isHalfPlane T, adamsAbutmentMap_bijective T,
    adamsE2Map_bijective T hConn hFin, ?_, ?_⟩
  · intro n s
    exact filtrationToEInfty_bijective_of_twoTorsion C (adamsExactCouple_isHalfPlane T)
      (adamsExactCouple_isTwoTorsionE1 T) n s fun y hdiv =>
        adamsTower_iIter_intersection_oddTorsion E hConn hFin (s + 1) (n + s) y hdiv
  · intro n x
    let e := adamsAbutmentEquiv T n
    have hmem : ∀ s : ℕ, x ∈ adamsFiltration T n s ↔ e.symm x ∈ filtration C n s := fun s =>
      ⟨fun ⟨a, ha, hax⟩ => by
        have h1 : a = e.symm x := e.injective (hax.trans (e.apply_symm_apply x).symm)
        rwa [← h1],
       fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    constructor
    · intro hall
      have hodd : IsOddTorsion (e.symm x) :=
        adamsTower_iIter_intersection_oddTorsion E hConn hFin 0 n (e.symm x) fun r => (hmem r).mp (hall r)
      rcases hodd with ⟨m, hm, hmx⟩
      exact ⟨m, hm, by rw [← e.apply_symm_apply x, ← map_zsmul, hmx, map_zero]⟩
    · rintro ⟨m, hm, hmx⟩ s
      refine (hmem s).mpr (oddTorsion_mem_filtration C (adamsExactCouple_isTwoTorsionE1 T) n
        ⟨m, hm, by rw [← map_zsmul, hmx, map_zero]⟩ s)

/-- Sanity check: `adams_spectral_sequence_convergence` instantiates on the constant one-point
spectrum (all homotopy and Ext groups trivial), verifying both hypotheses and conclusion types. -/
theorem adamsSpectralSequence_sanity :
    ∃ (E : Spectrum) (hConn : IsConnectiveSpectrum E) (hFin : IsFiniteTypeSpectrum E),
      ∃ (T : AdamsTower E),
        IsHalfPlane (adamsExactCouple T) ∧
        (∀ n : ℤ, Function.Bijective (adamsAbutmentMap T n)) ∧
        (∀ s t : ℕ, Function.Bijective (adamsE2Map T hConn hFin s t)) ∧
        (∀ (n : ℤ) (s : ℕ), Function.Bijective (adamsFiltrationMap T n s)) := by
  let ptSpec : Spectrum :=
    { space := fun _ => PUnit
      base := fun _ => PUnit.unit
      structMap := fun _ => ContinuousMap.const _ PUnit.unit
      structMap_base := fun _ => rfl }
  have hsub : ∀ n : ℤ, Subsingleton (stableHomotopyGroup ptSpec n) := fun n => ⟨fun a b =>
    Quotient.inductionOn₂ a b fun ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ => by
      have hpi : ∀ r (u v : spectrumLevelGroup ptSpec n r), u = v := fun _ u v =>
        Quotient.inductionOn₂ u v fun p q => congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))
      exact Quotient.sound ⟨r₁ + r₂, Nat.le_add_right r₁ r₂, Nat.le_add_left r₂ r₁, hpi (r₁ + r₂) _ _⟩⟩
  have hConn : IsConnectiveSpectrum ptSpec := fun n _ => hsub n
  have hFin : IsFiniteTypeSpectrum ptSpec := fun n =>
    Module.finite_def.mpr ⟨∅, eq_top_iff.mpr fun x _ => by rw [(hsub n).elim x 0]; exact Submodule.zero_mem _⟩
  obtain ⟨T, hHP, hAb, hE2, hFil, _⟩ := adams_spectral_sequence_convergence ptSpec hConn hFin
  exact ⟨ptSpec, hConn, hFin, T, hHP, hAb, hE2, hFil⟩

end MainTheorem

end SymmetryPhysics.Topology.GeometricBordism.AdamsSpectralSequence
