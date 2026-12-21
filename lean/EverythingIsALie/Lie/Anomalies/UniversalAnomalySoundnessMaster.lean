/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.CartanWeylExistence
import EverythingIsALie.Lie.Algebras.SplitTriangularizability
import EverythingIsALie.Lie.Anomalies.UniversalDynkinIndexBridge
import EverythingIsALie.Lie.Anomalies.UniversalSUNCubicAnomalyBridge
import EverythingIsALie.Lie.Anomalies.MathlibClassicalAndG2AnomalyMaster
import EverythingIsALie.Lie.Algebras.ExceptionalF4
import EverythingIsALie.Lie.Algebras.ExceptionalE8E7E6

/-!
# Universal Real-Module Soundness Master Across the Killing–Cartan Classification

Connects `HighestWeightAnomalyIndices` directly to concrete finite-dimensional irreducible
representations (`SimpleHighestWeight`) across every simple Killing–Cartan family:
1. **`SU(N)` Soundness (`§1`):** `universal_sun_dynkin_trace` (`N ≥ 2`) and
   `suN_arbitrary_weight_real_module_soundness` (`N ≥ 3`, matching `suWeylDim`, `2 * suDynkinIndex`, `suCubicAnomaly`).
2. **`SU(N)` Spectrum Soundness (`§2`):** `suN_spectrum_anomaly_cancellation_iff_real_modules`.
3. **Non-`SU(N ≥ 3)` Families (`§3`):** `non_suN_all_simple_real_modules_anomaly_free`
   (`SU(2)`, `B_n`, `C_n`, `D_{≥4}`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`).
4. **Master Theorem & Witnesses (`§4`):** `universal_anomaly_soundness_master`,
   `su5_georgi_glashow_real_modules_anomaly_free`, and `su2_spin_real_module_soundness`.
-/

namespace EverythingIsALie.Lie.UniversalAnomalySoundnessMaster
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule RootPairing EverythingIsALie.Lie
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence EverythingIsALie.Lie.HighestWeightAnomaly
open EverythingIsALie.Lie.WeylDimension (weylRho weylDim mem_posRoots weylRho_pairing_simple)
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.SplitTriangularizability
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
local instance slNRoot_decEq' (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

/-! ### 1. All-`N` `SU(N)` Dominant Weight Construction, Quadratic Dynkin Trace, and Full Soundness -/
section SUNRealModuleSoundness

private lemma slN_trace_zero {N : ℕ} (X : SL N) : ∑ i : Fin N, X.val i i = 0 := by
  simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp X.2
private lemma sum_rhoWeight_eq_zero_C (N : ℕ) : ∑ i : Fin N, (rhoWeight N i : ℂ) = 0 := by
  have hrev : ∀ i : Fin N, rhoWeight N (Fin.rev i) = -rhoWeight N i := fun i => by
    have hq : ((Fin.rev i : ℕ) : ℚ) + (i : ℚ) + 1 = (N : ℚ) := by
      exact_mod_cast (show (Fin.rev i : ℕ) + i.1 + 1 = N by simp [Fin.val_rev]; omega)
    simp only [rhoWeight]; linarith
  exact_mod_cast (show ∑ i : Fin N, rhoWeight N i = 0 by
    have h := (Equiv.sum_comp Fin.revPerm (rhoWeight N)).symm
    simp only [Fin.revPerm_apply, hrev, Finset.sum_neg_distrib] at h; linarith)

/-- Diagonal Cartan functional `h ↦ ∑ i, f i · h_{ii}` on `slNCartanLie N`. -/
def slNDiagWeight (N : ℕ) (f : Fin N → ℂ) : Module.Dual ℂ (slNCartanLie N) where
  toFun h := ∑ i : Fin N, f i * h.1.val i i
  map_add' x y := by change ∑ i, f i * (x.1.val i i + y.1.val i i) = _; simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change ∑ i, f i * (c * x.1.val i i) = c * ∑ i, f i * x.1.val i i
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Complex Cartan weight `μ_λ(h) = ∑ i, λ_i · h_{ii}` associated to a partition `λ : Fin N → ℕ`. -/
abbrev slNWeightOfPartition (N : ℕ) (lam : Fin N → ℕ) : Module.Dual ℂ (slNCartanLie N) :=
  slNDiagWeight N (fun i => (lam i : ℂ))

private lemma slNDiagWeight_simpleCoroot {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℂ) (k : Fin (N - 1)) :
    slNDiagWeight N f (slNSimpleCoroot N hN k) = f ⟨k.1, by omega⟩ - f ⟨k.1 + 1, by omega⟩ := by
  change ∑ i : Fin N, f i * (slNHij N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩).1.val i i = _
  simp_rw [slNHij_val_diag, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
/-- On every simple coroot `H_{k,k+1}`, `slNWeightOfPartition N lam` evaluates to `λ_k - λ_{k+1}`. -/
theorem slNWeightOfPartition_simpleCoroot {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) (k : Fin (N - 1)) :
    slNWeightOfPartition N lam (slNSimpleCoroot N hN k) =
      (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ) :=
  slNDiagWeight_simpleCoroot hN (fun i => (lam i : ℂ)) k
/-- Every antitone partition `lam : Fin N → ℕ` defines a dominant integral weight on `slNPosBase N`. -/
theorem slNWeightOfPartition_isDominantIntegral {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam) : IsDominantIntegral (slNPosBase N hN) (slNWeightOfPartition N lam) := by
  intro α hα; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
  refine ⟨lam ⟨k.1, by omega⟩ - lam ⟨k.1 + 1, by omega⟩, ?_⟩
  change slNWeightOfPartition N lam (IsKilling.coroot (slNSimpleRoot N hN k).1) = _
  rw [slNSimpleRoot, slNRoot_coroot]
  exact (slNWeightOfPartition_simpleCoroot hN lam k).trans
    (Nat.cast_sub (hlam (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))).symm

/-- Exact Killing form of `sl_N(ℂ)` (`N ≥ 2`): `κ(X, Y) = 2 N · Tr(X Y)`. -/
theorem slN_killingForm_eq {N : ℕ} (hN : 2 ≤ N) (X Y : SL N) :
    killingForm ℂ (SL N) X Y = 2 * (N : ℂ) * Matrix.trace (X.val * Y.val) :=
  (slAdjointRep_quadTrace hN X Y).1
private lemma slN_cartan_traceForm_eq {N : ℕ} (hN : 2 ≤ N) (h₁ h₂ : slNCartanLie N) :
    traceForm ℂ (slNCartanLie N) (SL N) h₁ h₂ = 2 * (N : ℂ) * ∑ i : Fin N, h₁.1.val i i * h₂.1.val i i := by
  change killingForm ℂ (SL N) h₁.1 h₂.1 = _; rw [slN_killingForm_eq hN, Matrix.trace]; congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki => by rw [h₁.2 i k (Ne.symm hki), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
private lemma slN_killingDualForm_of_diag {N : ℕ} (hN : 2 ≤ N) (c : Fin N → ℂ)
    (hc : ∑ i : Fin N, c i = 0) (ν : Module.Dual ℂ (slNCartanLie N))
    (hν : ∀ h : slNCartanLie N, ν h = ∑ i : Fin N, c i * h.1.val i i) :
    killingDualForm (slNCartanLie N) ν ν = (2 * (N : ℂ))⁻¹ * ∑ i : Fin N, (c i) ^ 2 := by
  have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  let Hc : slNCartanLie N :=
    ⟨⟨Matrix.diagonal fun i => (2 * (N : ℂ))⁻¹ * c i, LinearMap.mem_ker.mpr <| by
        change Matrix.trace (Matrix.diagonal fun i => (2 * (N : ℂ))⁻¹ * c i) = 0
        rw [Matrix.trace_diagonal, ← Finset.mul_sum, hc, mul_zero]⟩, fun i j hij => by simp [Matrix.diagonal, hij]⟩
  have hHc : ∀ i : Fin N, Hc.1.val i i = (2 * (N : ℂ))⁻¹ * c i := fun i => by simp [Hc]
  have heq : IsKilling.cartanEquivDual (slNCartanLie N) Hc = ν := by
    ext h; change traceForm ℂ (slNCartanLie N) (SL N) Hc h = ν h; rw [slN_cartan_traceForm_eq hN, hν h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hHc i, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2N, one_mul]
  rw [killingDualForm_apply, show (IsKilling.cartanEquivDual (slNCartanLie N)).symm ν = Hc by
    rw [← heq, LinearEquiv.symm_apply_apply], hν Hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hHc i]; ring

/-- Exact diagonal formula for `weylRho (slNPosBase N hN)`. -/
theorem slN_weylRho_apply {N : ℕ} (hN : 2 ≤ N) (h : slNCartanLie N) :
    weylRho (slNPosBase N hN) h = ∑ i : Fin N, (rhoWeight N i : ℂ) * h.1.val i i := by
  have hψ : weylRho (slNPosBase N hN) = slNDiagWeight N (fun i => (rhoWeight N i : ℂ)) :=
    (slNPosBase N hN).flip.toWeightBasis.ext fun α => by
      rw [RootPairing.Base.toWeightBasis_apply]
      have hL : weylRho (slNPosBase N hN) ((IsKilling.rootSystem (slNCartanLie N)).coroot α.1) = 1 :=
        weylRho_pairing_simple (b := slNPosBase N hN) α.2
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp α.2
      change weylRho (slNPosBase N hN) ((IsKilling.rootSystem (slNCartanLie N)).coroot α.1) =
        slNDiagWeight N (fun i => (rhoWeight N i : ℂ)) ((IsKilling.rootSystem (slNCartanLie N)).coroot α.1)
      rw [hL, ← hk]
      change (1 : ℂ) = slNDiagWeight N (fun i => (rhoWeight N i : ℂ)) (IsKilling.coroot (slNSimpleRoot N hN k).1)
      rw [slNSimpleRoot, slNRoot_coroot, show slNHij N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = slNSimpleCoroot N hN k from rfl,
        slNDiagWeight_simpleCoroot hN]
      simp only [rhoWeight, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]; push_cast; ring
  exact LinearMap.congr_fun hψ h

/-- Exact Killing-normalized Casimir eigenvalue: `⟨μ_λ + ρ, μ_λ + ρ⟩_K - ⟨ρ, ρ⟩_K = suCasimir N λ / N`. -/
theorem slN_casimir_eigenvalue_eq_suCasimir_div {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) :
    let b := slNPosBase N hN
    killingDualForm (slNCartanLie N) (slNWeightOfPartition N lam + weylRho b)
        (slNWeightOfPartition N lam + weylRho b) -
      killingDualForm (slNCartanLie N) (weylRho b) (weylRho b) = (suCasimir N lam : ℂ) / (N : ℂ) := by
  intro b; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcent_sum : ∑ i : Fin N, (centeredWeight N lam i : ℂ) = 0 := by
    simp only [centeredWeight, Rat.cast_sub, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN0, sub_self]
  have hμρ : ∀ h : slNCartanLie N, (slNWeightOfPartition N lam + weylRho b) h =
      ∑ i : Fin N, (centeredWeight N lam i : ℂ) * h.1.val i i := fun h => by
    rw [LinearMap.add_apply, slN_weylRho_apply hN h]
    change (∑ i, (lam i : ℂ) * h.1.val i i) + (∑ i, (rhoWeight N i : ℂ) * h.1.val i i) = _
    rw [← Finset.sum_add_distrib]
    set s : ℂ := ((∑ j : Fin N, (shiftedWeight N lam j : ℂ)) / (N : ℂ)) - ((N : ℂ) - 1) / 2
    rw [← sub_zero (∑ i, ((lam i : ℂ) * h.1.val i i + (rhoWeight N i : ℂ) * h.1.val i i)),
      ← show ∑ i : Fin N, s * h.1.val i i = 0 by rw [← Finset.mul_sum, slN_trace_zero h.1, mul_zero],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [s, centeredWeight, shiftedWeight, rhoWeight, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
        Rat.cast_sum, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]; ring
  rw [slN_killingDualForm_of_diag hN (fun i => (centeredWeight N lam i : ℂ)) hcent_sum _ hμρ,
    slN_killingDualForm_of_diag hN (fun i => (rhoWeight N i : ℂ)) (sum_rhoWeight_eq_zero_C N) _ (slN_weylRho_apply hN)]
  simp only [suCasimir, Rat.cast_div, Rat.cast_sub, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat]; field_simp [hN0]

/-- **Universal All-`N` (`N ≥ 2`), Arbitrary-Irreducible Quadratic Dynkin Trace Formula for `SU(N)`:**
`Tr_M(ρ(X) ρ(Y)) = 2 · suDynkinIndex N λ · Tr(X Y)`. -/
theorem universal_sun_dynkin_trace {N : ℕ} (hN : 2 ≤ N) {M : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule (SL N) M] [LieModule ℂ (SL N) M] [LieModule.IsIrreducible ℂ (SL N) M]
    {v : M} {μ : Module.Dual ℂ (slNCartanLie N)}
    (hv : IsHighestWeightVector (slNPosBase N hN) v μ) (lam : Fin N → ℕ)
    (hlam : ∀ k : Fin (N - 1), μ (slNSimpleCoroot N hN k) =
      (lam ⟨k.1, by omega⟩ : ℂ) - (lam ⟨k.1 + 1, by omega⟩ : ℂ)) (X Y : SL N) :
    LinearMap.trace ℂ M (LieModule.toEnd ℂ (SL N) M X * LieModule.toEnd ℂ (SL N) M Y) =
      2 * (suDynkinIndex N lam : ℂ) * Matrix.trace (X.val * Y.val) := by
  have : LieAlgebra.IsSimple ℂ (SL N) := sl_isSimple N hN
  have hμeq : μ = slNWeightOfPartition N lam := (slNPosBase N hN).flip.toWeightBasis.ext fun α => by
    rw [RootPairing.Base.toWeightBasis_apply]; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp α.2
    change μ ((IsKilling.rootSystem (slNCartanLie N)).coroot α.1) =
      slNWeightOfPartition N lam ((IsKilling.rootSystem (slNCartanLie N)).coroot α.1)
    rw [← hk]; change μ (IsKilling.coroot (slNSimpleRoot N hN k).1) =
      slNWeightOfPartition N lam (IsKilling.coroot (slNSimpleRoot N hN k).1)
    rw [slNSimpleRoot, slNRoot_coroot]; exact (hlam k).trans (slNWeightOfPartition_simpleCoroot hN lam k).symm
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (show ((N : ℚ) ^ 2 - 1 : ℚ) ≠ 0 by nlinarith [show (2 : ℚ) ≤ N by exact_mod_cast hN])
  have hdimL : (Module.finrank ℂ (SL N) : ℂ) = (N : ℂ) ^ 2 - 1 := by
    rw [(slAdjointRep_finrank hN).1, Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2)]; push_cast; rfl
  have hdimM : (Module.finrank ℂ M : ℂ) = (suWeylDim N lam : ℂ) := by
    rw [complex_weyl_dimension_formula (slNPosBase N hN) hv, slN_weylDim_eq_suWeylDim hN μ lam hlam]
  rw [universal_dynkin_trace_formula (slNCartanLie N) (slNPosBase N hN) μ hv X Y, hμeq,
    slN_casimir_eigenvalue_eq_suCasimir_div hN lam, hdimM, hdimL, slN_killingForm_eq hN X Y, suDynkinIndex]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one]; field_simp [hN0, hN1]

/-- **Headline Theorem 1 (`SU(N)` Arbitrary-Weight Real-Module Soundness, ALL `N ≥ 3`, ALL Dominant
Partitions `lam`):** `M := SimpleHighestWeight (slNPosBase N _) (slNWeightOfPartition N lam)` is the
unique finite-dimensional irreducible `sl_N(ℂ)`-module of highest weight `μ_λ`, simultaneously
realizing `suWeylDim N lam`, `2 * suDynkinIndex N lam`, and `suCubicAnomaly N lam` for all `X, Y, Z`. -/
theorem suN_arbitrary_weight_real_module_soundness {N : ℕ} (hN : 3 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam) :
    let b := slNPosBase N (by omega); let μ := slNWeightOfPartition N lam; let M := SimpleHighestWeight b μ
    IsDominantIntegral b μ ∧ FiniteDimensional ℂ M ∧ LieModule.IsIrreducible ℂ (SL N) M ∧
    IsHighestWeightVector b (simpleGen b μ) μ ∧ (Module.finrank ℂ M : ℂ) = (suWeylDim N lam : ℂ) ∧
    (∀ X Y : SL N, LinearMap.trace ℂ M (LieModule.toEnd ℂ (SL N) M X * LieModule.toEnd ℂ (SL N) M Y) =
      2 * (suDynkinIndex N lam : ℂ) * Matrix.trace (X.val * Y.val)) ∧
    (∀ X Y Z : SL N, repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) M) X Y Z =
      (suCubicAnomaly N lam : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z) ∧
    (∀ {M' : Type} [AddCommGroup M'] [Module ℂ M'] [LieRingModule (SL N) M'] [LieModule ℂ (SL N) M']
      [LieModule.IsIrreducible ℂ (SL N) M'] {v' : M'},
      IsHighestWeightVector b v' μ → Nonempty (M' ≃ₗ⁅ℂ, SL N⁆ M)) := by
  intro b μ M; have h2 : 2 ≤ N := by omega
  have hdom := slNWeightOfPartition_isDominantIntegral h2 hlam
  have hfd := simpleHighestWeight_finiteDimensional b hdom; have hirr := simpleHighestWeight_isIrreducible b μ
  have hv := simpleGen_isHighestWeightVector b μ; have hcor := slNWeightOfPartition_simpleCoroot h2 lam
  exact ⟨hdom, hfd, hirr, hv,
    by rw [complex_weyl_dimension_formula b hv, slN_weylDim_eq_suWeylDim h2 μ lam hcor],
    fun X Y => universal_sun_dynkin_trace h2 hv lam hcor X Y,
    fun X Y Z => universal_sun_cubic_anomaly_trace hN hv lam hcor X Y Z,
    fun hv' => ⟨equivOfIsHighestWeightVector b hv' hv⟩⟩
end SUNRealModuleSoundness

/-! ### 2. `SU(N)` Spectrum-Level Anomaly Cancellation Iff Real-Module Trace Vanishing -/
section SUNSpectrumSoundness

/-- Explicit traceless diagonal anomaly witness `diag(1, …, 1, -(N - 1)) ∈ SL N` (`N ≥ 3`). -/
def slNAnomalyGenC (N : ℕ) (hN : 3 ≤ N) : SL N :=
  ⟨Matrix.diagonal fun i : Fin N => if i.1 < N - 1 then (1 : ℂ) else -((N - 1 : ℕ) : ℂ),
    LinearMap.mem_ker.mpr <| by
      change Matrix.trace (Matrix.diagonal fun i : Fin N => if i.1 < N - 1 then (1 : ℂ) else -((N - 1 : ℕ) : ℂ)) = 0
      rw [Matrix.trace_diagonal]; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Fin.sum_univ_castSucc]; simp⟩

/-- On `slNAnomalyGenC N hN` (`N ≥ 3`), the fundamental cubic trace is `-2 (N - 1) N (N - 2) ≠ 0`. -/
theorem slFundRep_anomalyGenC_cubic_ne_zero {N : ℕ} (hN : 3 ≤ N) :
    let T := slNAnomalyGenC N hN
    repSymCubicTraceK ℂ (slFundRep N) T T T = -2 * ((N : ℂ) - 1) * (N : ℂ) * ((N : ℂ) - 2) ∧
    repSymCubicTraceK ℂ (slFundRep N) T T T ≠ 0 := by
  intro T
  have hval : repSymCubicTraceK ℂ (slFundRep N) T T T = -2 * ((N : ℂ) - 1) * (N : ℂ) * ((N : ℂ) - 2) := by
    rw [slFundRep_cubicTrace_eq, show Matrix.trace (T.val * T.val * T.val) =
      ∑ i : Fin N, (if i.1 < N - 1 then (1 : ℂ) else -((N - 1 : ℕ) : ℂ)) ^ 3 by
      change Matrix.trace ((Matrix.diagonal _ * Matrix.diagonal _) * Matrix.diagonal _) = _
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Fin.sum_univ_castSucc]; simp [Fin.is_lt]; ring
  refine ⟨hval, by rw [hval]; have hN3 : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
                   exact_mod_cast (show (-2 * ((N : ℚ) - 1) * (N : ℚ) * ((N : ℚ) - 2) : ℚ) ≠ 0 by
                     exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)) (by linarith))⟩

/-- **Headline Theorem 2 (`SU(N)` Spectrum-Level Soundness):** for any finite list of dominant
weights of `SU(N)` (`N ≥ 3`), `(weights.map (suCubicAnomaly N)).sum = 0` holds iff the sum of actual
full off-Cartan cubic traces on `SimpleHighestWeight (slNPosBase N _) (slNWeightOfPartition N lam)`
vanishes identically for all `X, Y, Z : SL N`. -/
theorem suN_spectrum_anomaly_cancellation_iff_real_modules {N : ℕ} (hN : 3 ≤ N)
    (weights : List (Fin N → ℕ)) (hdom : ∀ lam ∈ weights, Antitone lam) :
    (weights.map (suCubicAnomaly N)).sum = 0 ↔
      ∀ X Y Z : SL N, (weights.map fun lam => repSymCubicTraceK ℂ
        (LieModule.toEnd ℂ (SL N)
          (SimpleHighestWeight (slNPosBase N (by omega)) (slNWeightOfPartition N lam))) X Y Z).sum = 0 := by
  have hsum : ∀ X Y Z : SL N, (weights.map fun lam => repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N)
        (SimpleHighestWeight (slNPosBase N (by omega)) (slNWeightOfPartition N lam))) X Y Z).sum =
      ((weights.map (suCubicAnomaly N)).sum : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z := by
    intro X Y Z; induction weights with
    | nil => simp
    | cons lam tl ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul]
      rw [(suN_arbitrary_weight_real_module_soundness hN lam (hdom lam (List.mem_cons_self ..))).2.2.2.2.2.2.1 X Y Z,
        ih fun μ hμ => hdom μ (List.mem_cons_of_mem lam hμ)]
  refine ⟨fun h0 X Y Z => by rw [hsum X Y Z, h0, Rat.cast_zero, zero_mul], fun hall => ?_⟩
  have hT := hall (slNAnomalyGenC N hN) (slNAnomalyGenC N hN) (slNAnomalyGenC N hN); rw [hsum] at hT
  exact Rat.cast_injective (α := ℂ) (by
    simpa using (mul_eq_zero.mp hT).resolve_right (slFundRep_anomalyGenC_cubic_ne_zero hN).2)
end SUNSpectrumSoundness

/-! ### 3. Non-`SU(N ≥ 3)` Simple Killing–Cartan Families: Real Modules & Anomaly Freedom -/
section NonSUNSimpleFamilies

private lemma geck_isSimple {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} [P.IsReduced] [P.IsCrystallographic] [P.IsIrreducible] [P.IsRootSystem]
    (b : P.Base) : LieAlgebra.IsSimple ℂ (RootPairing.GeckConstruction.lieAlgebra b) := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' b
  let e := RootPairing.GeckConstruction.equivRootSystem b; let Q := IsKilling.rootSystem H
  refine (IsKilling.isSimple_iff_isIrreducible (H := H)).mp ?_
  obtain ⟨x₁, x₂, hxne⟩ := (RootPairing.IsIrreducible.nontrivial P).exists_pair_ne
  have : Nontrivial (Module.Dual ℂ H) := ⟨⟨e.weightMap x₁, e.weightMap x₂, fun h => hxne (e.weightEquiv.injective h)⟩⟩
  refine RootPairing.IsIrreducible.mk' Q fun q hq hne => ?_; let q' : Submodule ℂ M := q.comap e.weightMap
  have hrefl : ∀ i x, e.weightMap (P.reflection i x) = Q.reflection (e.indexEquiv i) (e.weightMap x) := fun i x => by
    have hcor : Q.coroot' (e.indexEquiv i) (e.weightMap x) = P.coroot' i x := by
      have ht := LinearMap.congr_fun (e.toHom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv i))) x
      have hc := e.toHom.coroot_coweightMap_apply P Q (e.indexEquiv i); rw [Equiv.symm_apply_apply] at hc; simpa [hc] using ht
    simp only [RootPairing.reflection_apply, map_sub, map_smul, hcor, e.toHom.root_weightMap_apply P Q i]
  have hq' : ∀ i, q' ∈ Module.End.invtSubmodule (P.reflection i) := fun i => by
    rw [Module.End.mem_invtSubmodule]; intro x hx; change e.weightMap (P.reflection i x) ∈ q; rw [hrefl]; exact hq (e.indexEquiv i) hx
  have hne' : q' ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; intro hbot
    have hmem : e.weightEquiv.symm y ∈ q' := by change e.weightMap (e.weightEquiv.symm y) ∈ q; simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem; exact hy0 (by simpa [hmem] using (e.weightEquiv.apply_symm_apply y).symm)
  rw [eq_top_iff]; intro y _
  have hmem : e.weightEquiv.symm y ∈ q' := (RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q' hq' hne') ▸ Submodule.mem_top
  simpa [q'] using hmem

noncomputable abbrev e6Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (e6Base ℂ)
noncomputable abbrev e7Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (e7Base ℂ)
noncomputable abbrev e8Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (e8Base ℂ)
instance sl2_isSimple_C : LieAlgebra.IsSimple ℂ (SL 2) := sl_isSimple 2 (by decide)
instance e6LieAlgebra_isKilling : LieAlgebra.IsKilling ℂ e6LieAlgebra := LieAlgebra.HasTrivialRadical.instIsKilling ℂ _
instance e7LieAlgebra_isKilling : LieAlgebra.IsKilling ℂ e7LieAlgebra := LieAlgebra.HasTrivialRadical.instIsKilling ℂ _
instance e8LieAlgebra_isKilling : LieAlgebra.IsKilling ℂ e8LieAlgebra := LieAlgebra.HasTrivialRadical.instIsKilling ℂ _
instance e6LieAlgebra_isSimple : LieAlgebra.IsSimple ℂ e6LieAlgebra := geck_isSimple (e6Base ℂ)
instance e7LieAlgebra_isSimple : LieAlgebra.IsSimple ℂ e7LieAlgebra := geck_isSimple (e7Base ℂ)
instance e8LieAlgebra_isSimple : LieAlgebra.IsSimple ℂ e8LieAlgebra := geck_isSimple (e8Base ℂ)

/-- Real-module existence, uniqueness, `weylDim`, and `universal_dynkin_trace_formula` for a complex simple Killing algebra. -/
def ComplexSimpleRealModuleSound (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] [LieAlgebra.IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] : Prop :=
  ∀ (b : (IsKilling.rootSystem H).Base) (μ : Module.Dual ℂ H), IsDominantIntegral b μ →
    let M := SimpleHighestWeight b μ
    FiniteDimensional ℂ M ∧ LieModule.IsIrreducible ℂ L M ∧ IsHighestWeightVector b (simpleGen b μ) μ ∧
    (Module.finrank ℂ M : ℂ) = weylDim b μ ∧
    (∀ X Y : L, LinearMap.trace ℂ M (LieModule.toEnd ℂ L M X * LieModule.toEnd ℂ L M Y) =
      ((Module.finrank ℂ M : ℂ) * (killingDualForm H (μ + weylRho b) (μ + weylRho b) -
        killingDualForm H (weylRho b) (weylRho b)) / (Module.finrank ℂ L : ℂ)) * killingForm ℂ L X Y) ∧
    (∀ {M' : Type} [AddCommGroup M'] [Module ℂ M'] [LieRingModule L M'] [LieModule ℂ L M']
      [LieModule.IsIrreducible ℂ L M'] {v' : M'}, IsHighestWeightVector b v' μ → Nonempty (M' ≃ₗ⁅ℂ, L⁆ M))

/-- Real-module existence, uniqueness, `weylDim`, and Casimir/Killing-contraction Dynkin identity for a split rational Killing algebra. -/
def SplitRatRealModuleSound (L : Type) [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [IsTriangularizable ℚ H L] : Prop :=
  ∀ (b : (IsKilling.rootSystem H).Base) (μ : Module.Dual ℚ H), IsDominantIntegral b μ →
    let M := SimpleHighestWeight b μ
    FiniteDimensional ℚ M ∧ LieModule.IsIrreducible ℚ L M ∧ IsHighestWeightVector b (simpleGen b μ) μ ∧
    (Module.finrank ℚ M : ℚ) = weylDim b μ ∧
    casimirEnd ℚ L M = (killingDualForm H (μ + weylRho b) (μ + weylRho b) - killingDualForm H (weylRho b) (weylRho b)) • LinearMap.id ∧
    (∑ i, repTraceForm ℚ L M (Module.finBasis ℚ L i) (killingDualBasis (Module.finBasis ℚ L) i) =
      weylDim b μ * (killingDualForm H (μ + weylRho b) (μ + weylRho b) - killingDualForm H (weylRho b) (weylRho b))) ∧
    (∀ {M' : Type} [AddCommGroup M'] [Module ℚ M'] [LieRingModule L M'] [LieModule ℚ L M']
      [LieModule.IsIrreducible ℚ L M'] {v' : M'}, IsHighestWeightVector b v' μ → Nonempty (M' ≃ₗ⁅ℚ, L⁆ M))

/-- Every finite-dimensional representation of `L` over `K` has vanishing off-Cartan cubic anomaly. -/
def AllFinDimRepsAnomalyFree (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V),
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0)

theorem complexSimpleRealModuleSound_of_isSimple (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [LieAlgebra.IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] : ComplexSimpleRealModuleSound L H := by
  intro b μ hdom; have hfd := simpleHighestWeight_finiteDimensional b hdom
  have hirr := simpleHighestWeight_isIrreducible b μ; have hv := simpleGen_isHighestWeightVector b μ
  exact ⟨hfd, hirr, hv, complex_weyl_dimension_formula b hv,
    fun X Y => universal_dynkin_trace_formula H b μ hv X Y, fun hv' => ⟨equivOfIsHighestWeightVector b hv' hv⟩⟩

theorem splitRatRealModuleSound_of_isKilling (L : Type) [LieRing L] [LieAlgebra ℚ L]
    [FiniteDimensional ℚ L] [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L)
    [H.IsCartanSubalgebra] [IsTriangularizable ℚ H L] : SplitRatRealModuleSound L H := by
  intro b μ hdom; have hfd := simpleHighestWeight_finiteDimensional b hdom
  have hirr := simpleHighestWeight_isIrreducible b μ; have hv := simpleGen_isHighestWeightVector b μ
  have hdim := unconditional_charZero_weyl_dimension_formula b hv
  have hcas : casimirEnd ℚ L (SimpleHighestWeight b μ) = (killingDualForm H (μ + weylRho b) (μ + weylRho b) -
      killingDualForm H (weylRho b) (weylRho b)) • LinearMap.id := by
    ext w; rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact casimirEnd_eq_eigenvalue_on_irred H b μ hv.ne_zero hv.lie_cartan
      (fun α hα x hx => hv.lie_pos_root α (mem_posRoots.mp hα) x hx) w
  refine ⟨hfd, hirr, hv, hdim, hcas, ?_, fun hv' => ⟨equivOfIsHighestWeightVector b hv' hv⟩⟩
  rw [sum_repTraceForm_dualBasis_eq_trace_casimirEnd (Module.finBasis ℚ L)
    (killingDualBasis (Module.finBasis ℚ L)) (killingForm_basis_dual _),
    hcas, map_smul, LinearMap.trace_id, hdim, smul_eq_mul, mul_comm]

/-- Combined real-module soundness and all-representation anomaly freedom across all nine simple
Killing–Cartan families outside `SU(N ≥ 3)`. -/
def NonSUNSimpleRealModulesAnomalyFree : Prop :=
  (ComplexSimpleRealModuleSound (SL 2) (slNCartanLie 2) ∧ AllFinDimRepsAnomalyFree ℂ (SL 2)) ∧
  (∀ (n : ℕ) (hn : 1 ≤ n), letI : LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ) := typeB_isKilling n hn;
    SplitRatRealModuleSound (Orthogonal.typeB (Fin n) ℚ) (typeBCartanLie n) ∧ AllFinDimRepsAnomalyFree ℚ (Orthogonal.typeB (Fin n) ℚ)) ∧
  (∀ (n : ℕ) (hn : 1 ≤ n), letI : LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ) := sp_isKilling n hn;
    SplitRatRealModuleSound (Symplectic.sp (Fin n) ℚ) (spCartanLie n) ∧ AllFinDimRepsAnomalyFree ℚ (Symplectic.sp (Fin n) ℚ)) ∧
  (∀ (n : ℕ) (hn : 4 ≤ n), letI : LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ) := typeD_isKilling n (by omega);
    SplitRatRealModuleSound (Orthogonal.typeD (Fin n) ℚ) (typeDCartanLie n) ∧ AllFinDimRepsAnomalyFree ℚ (Orthogonal.typeD (Fin n) ℚ)) ∧
  (SplitRatRealModuleSound g2InsideD4 g2CartanLie ∧ AllFinDimRepsAnomalyFree ℚ g2InsideD4) ∧
  (ComplexSimpleRealModuleSound F4LieAlgebra F4Cartan ∧ AllFinDimRepsAnomalyFree ℂ F4LieAlgebra) ∧
  (ComplexSimpleRealModuleSound e6LieAlgebra e6Cartan ∧ AllFinDimRepsAnomalyFree ℂ e6LieAlgebra) ∧
  (ComplexSimpleRealModuleSound e7LieAlgebra e7Cartan ∧ AllFinDimRepsAnomalyFree ℂ e7LieAlgebra) ∧
  (ComplexSimpleRealModuleSound e8LieAlgebra e8Cartan ∧ AllFinDimRepsAnomalyFree ℂ e8LieAlgebra)

/-- **Headline Theorem 3 (Non-`SU(N ≥ 3)` Simple Killing–Cartan Families Soundness).** -/
theorem non_suN_all_simple_real_modules_anomaly_free : NonSUNSimpleRealModulesAnomalyFree :=
  ⟨⟨complexSimpleRealModuleSound_of_isSimple (SL 2) (slNCartanLie 2), fun _ _ _ _ ρ => sl2_all_fin_dim_reps_anomaly_free ρ⟩,
   fun n hn => letI := typeB_isKilling n hn; ⟨splitRatRealModuleSound_of_isKilling _ (typeBCartanLie n), fun _ _ _ _ ρ => so_odd_all_fin_dim_reps_anomaly_free n hn ρ⟩,
   fun n hn => letI := sp_isKilling n hn; ⟨splitRatRealModuleSound_of_isKilling _ (spCartanLie n), fun _ _ _ _ ρ => sp_all_fin_dim_reps_anomaly_free n hn ρ⟩,
   fun n hn => letI := typeD_isKilling n (by omega); ⟨splitRatRealModuleSound_of_isKilling _ (typeDCartanLie n), fun _ _ _ _ ρ => so_even_ge_eight_all_fin_dim_reps_anomaly_free n hn ρ⟩,
   ⟨splitRatRealModuleSound_of_isKilling g2InsideD4 g2CartanLie, fun _ _ _ _ ρ => g2_all_fin_dim_reps_anomaly_free ρ⟩,
   ⟨complexSimpleRealModuleSound_of_isSimple F4LieAlgebra F4Cartan, fun _ _ _ _ ρ => f4_all_fin_dim_reps_anomaly_free_hom ρ⟩,
   ⟨complexSimpleRealModuleSound_of_isSimple e6LieAlgebra e6Cartan, fun _ _ _ _ ρ => e6_all_fin_dim_reps_anomaly_free ρ⟩,
   ⟨complexSimpleRealModuleSound_of_isSimple e7LieAlgebra e7Cartan, fun _ _ _ _ ρ => e7_all_fin_dim_reps_anomaly_free ρ⟩,
   ⟨complexSimpleRealModuleSound_of_isSimple e8LieAlgebra e8Cartan, fun _ _ _ _ ρ => e8_all_fin_dim_reps_anomaly_free ρ⟩⟩
end NonSUNSimpleFamilies

/-! ### 4. Unified Killing–Cartan Master Theorem and Concrete Non-Vacuity Witnesses -/
section MasterAndWitnesses

/-- **Unified Killing–Cartan Representation & Anomaly Soundness Master Theorem.** -/
theorem universal_anomaly_soundness_master :
    (∀ {N : ℕ} (hN : 3 ≤ N) (lam : Fin N → ℕ), Antitone lam →
      let b := slNPosBase N (by omega); let μ := slNWeightOfPartition N lam; let M := SimpleHighestWeight b μ
      FiniteDimensional ℂ M ∧ LieModule.IsIrreducible ℂ (SL N) M ∧ (Module.finrank ℂ M : ℂ) = (suWeylDim N lam : ℂ) ∧
      (∀ X Y : SL N, LinearMap.trace ℂ M (LieModule.toEnd ℂ (SL N) M X * LieModule.toEnd ℂ (SL N) M Y) =
        2 * (suDynkinIndex N lam : ℂ) * Matrix.trace (X.val * Y.val)) ∧
      (∀ X Y Z : SL N, repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL N) M) X Y Z =
        (suCubicAnomaly N lam : ℂ) * repSymCubicTraceK ℂ (slFundRep N) X Y Z)) ∧
    (∀ {N : ℕ} (hN : 3 ≤ N) (weights : List (Fin N → ℕ)), (∀ lam ∈ weights, Antitone lam) →
      ((weights.map (suCubicAnomaly N)).sum = 0 ↔
        ∀ X Y Z : SL N, (weights.map fun lam => repSymCubicTraceK ℂ
          (LieModule.toEnd ℂ (SL N)
            (SimpleHighestWeight (slNPosBase N (by omega)) (slNWeightOfPartition N lam))) X Y Z).sum = 0)) ∧
    NonSUNSimpleRealModulesAnomalyFree := by
  refine ⟨fun hN lam hlam => ?_, fun hN weights hdom => suN_spectrum_anomaly_cancellation_iff_real_modules hN weights hdom,
    non_suN_all_simple_real_modules_anomaly_free⟩
  obtain ⟨_, hfd, hirr, _, hdim, hdyn, hcub, _⟩ := suN_arbitrary_weight_real_module_soundness hN lam hlam
  exact ⟨hfd, hirr, hdim, hdyn, hcub⟩

/-- Concrete witness 1: `SU(5)` Georgi–Glashow `5̄ ⊕ 10` cancels its off-Cartan cubic trace on `SimpleHighestWeight`. -/
theorem su5_georgi_glashow_real_modules_anomaly_free (X Y Z : SL 5) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL 5)
        (SimpleHighestWeight (slNPosBase 5 (by decide)) (slNWeightOfPartition 5 (antifundWeight 5)))) X Y Z +
      repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL 5)
        (SimpleHighestWeight (slNPosBase 5 (by decide)) (slNWeightOfPartition 5 (antisym2Weight 5)))) X Y Z = 0 := by
  have hdom : ∀ lam ∈ [antifundWeight 5, antisym2Weight 5], Antitone lam := by
    intro lam hlam; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
    rcases hlam with rfl | rfl
    · exact conjWeight_antitone (fundWeight_antitone 5)
    · exact fun _ _ hij => by simp only [antisym2Weight]; split_ifs <;> omega
  have h0 : ([antifundWeight 5, antisym2Weight 5].map (suCubicAnomaly 5)).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact su5_georgi_glashow_anomaly_free
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    (suN_spectrum_anomaly_cancellation_iff_real_modules (by decide : 3 ≤ 5) [antifundWeight 5, antisym2Weight 5] hdom).mp h0 X Y Z

/-- Concrete witness 2: for every `n : ℕ`, `SimpleHighestWeight (slNPosBase 2 _) (slNWeightOfPartition 2 (su2Weight n))`
has dimension `n + 1`, quadratic Dynkin trace `2 · su2DynkinIndex n · Tr(X Y)`, and zero cubic anomaly. -/
theorem su2_spin_real_module_soundness (n : ℕ) :
    let b := slNPosBase 2 (le_refl 2); let μ := slNWeightOfPartition 2 (su2Weight n); let M := SimpleHighestWeight b μ
    FiniteDimensional ℂ M ∧ (Module.finrank ℂ M : ℂ) = (n : ℂ) + 1 ∧
    (∀ X Y : SL 2, LinearMap.trace ℂ M (LieModule.toEnd ℂ (SL 2) M X * LieModule.toEnd ℂ (SL 2) M Y) =
      2 * (su2DynkinIndex n : ℂ) * Matrix.trace (X.val * Y.val)) ∧
    (∀ X Y Z : SL 2, repSymCubicTraceK ℂ (LieModule.toEnd ℂ (SL 2) M) X Y Z = 0) := by
  intro b μ M
  have hanti : Antitone (su2Weight n) := fun _ _ hij => by simp only [su2Weight, singleRowWeight]; split_ifs <;> omega
  have hfd := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral (le_refl 2) hanti)
  have hirr := simpleHighestWeight_isIrreducible b μ; have hv := simpleGen_isHighestWeightVector b μ
  have hcor := slNWeightOfPartition_simpleCoroot (le_refl 2) (su2Weight n)
  exact ⟨hfd,
    by rw [complex_weyl_dimension_formula b hv, slN_weylDim_eq_suWeylDim (le_refl 2) μ (su2Weight n) hcor, suWeylDim_su2]; push_cast; rfl,
    fun X Y => by rw [universal_sun_dynkin_trace (le_refl 2) hv (su2Weight n) hcor X Y, suDynkinIndex_su2],
    fun X Y Z => (sl2_all_fin_dim_reps_anomaly_free (LieModule.toEnd ℂ (SL 2) M)).1 X Y Z⟩

end MasterAndWitnesses
end
end EverythingIsALie.Lie.UniversalAnomalySoundnessMaster
