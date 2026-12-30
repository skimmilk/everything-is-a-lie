/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975Axioms

/-!
# Analytic Tube-Continuation Bridge for `OS1975SchwingerSystem4D`

Defines `OS1975TubeContinuation E` packaging Minkowski tempered Wightman distributions
`W n : SchwartzConfig n →L[ℂ] ℂ` on ALL of Minkowski `𝒮(ℝ^{4n})` (including coinciding points)
coupled to an exact 1975 Osterwalder–Schrader system `E : OS1975SchwingerSystem4D`:
- Vacuum (`n = 0`): `W 0 (prodSchwartz Fin.elim0) = E.S 0 ⟨prodSchwartz Fin.elim0, _⟩`.
- All-`n` strictly time-separated Euclidean test tuples (`n = m + 1`, `IsTimeSeparated f`):
  `E.S (m + 1) ⟨prodSchwartz f, _⟩ = ∫ x, (∏ k, f k (x k)) * tubeLaplace m W_diff (euclidWickDiff m x)`.
- Positive-time 2-point pairs (`n = 2`, `f g : PosTestFn4D`):
  `E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], _⟩ = ∫ p, thetaTestFn f.1 p.1 * g.1 p.2 * tubeLaplace 1 W_diff (euclidWickDiff1 p.1 p.2)`.

Proves `os1975_tube_bridge_master` reconstructing `StandardWightmanField4D scalarSpinorRep` with
`PureStarOpSpacelikeComm`, Reeh–Schlieder local cyclicity, operator-level Dynamical CPT (`Θ² = 1`),
and `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Forgetful Functor `OSSchwingerSystem4D → OS1975SchwingerSystem4D` and `prodSchwartz` Continuity -/

/-- **Forgetful Functor `OSSchwingerSystem4D → OS1975SchwingerSystem4D`:**
Restricts each `E.S n : SchwartzConfig n →L[ℂ] ℂ` to `S0Config n`, converts the per-factor
seminorm order `s` into total Schwartz seminorm order `s · n` via
`prod_sum_seminorm_le_sum_seminorm_prodSchwartz` (with explicit constant `((s + 1)²)^n`), and
restricts reflection positivity to strictly time-ordered words `OrderedOSWord`.
This forgetful functor is NOT injective because contact terms supported on diagonals `x_i = x_j`
are forgotten. -/
def _root_.SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OSSchwingerSystem4D.toOS1975
    (E : OSSchwingerSystem4D) : OS1975SchwingerSystem4D where
  S n := (E.S n).comp (s0Incl n)
  norm_zero := E.norm_zero
  linear_growth := by
    obtain ⟨C₁, C₂, β, s, hC₁, hC₂, hβ, hE0'⟩ := E.linear_growth
    refine ⟨C₁, C₂ * (((s + 1) ^ 2 : ℕ) : ℝ), β, s, hC₁, by positivity, hβ, fun n f hf => ?_⟩
    change ‖E.S n (prodSchwartz f)‖ ≤ _
    refine (hE0' n f).trans ?_
    have hconv := prod_sum_seminorm_le_sum_seminorm_prodSchwartz s n f
    rw [mul_pow]
    calc C₁ * C₂ ^ n * (Nat.factorial n : ℝ) ^ β *
          ∏ i : Fin n, ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ p.1 p.2 (f i)
        ≤ C₁ * C₂ ^ n * (Nat.factorial n : ℝ) ^ β *
          ((((s + 1) ^ 2 : ℕ) : ℝ) ^ n *
            ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
              SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = C₁ * (C₂ ^ n * (((s + 1) ^ 2 : ℕ) : ℝ) ^ n) * (Nat.factorial n : ℝ) ^ β *
          ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by ring
  trans_inv n a Φ := E.trans_inv n a Φ.1
  so4_inv n R Φ := E.so4_inv n R Φ.1
  reflection_positive N w c := E.reflection_positive N (fun i => (w i).1) c
  perm_inv n σ Φ := E.perm_inv n σ Φ.1

lemma _root_.SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.SatisfiesEuclideanCluster.toOS1975
    {E : OSSchwingerSystem4D} (h : SatisfiesEuclideanCluster E) :
    SatisfiesEuclideanCluster1975 E.toOS1975 :=
  fun f₁ f₂ _ _ v hv _ => h f₁ f₂ v hv

lemma prodSchwartz_mem_zeroAtCoincidences_of_len_eq {n m : ℕ} (h : n = m)
    {f₁ : Fin n → TestFn4D} {f₂ : Fin m → TestFn4D}
    (hf₁ : prodSchwartz f₁ ∈ ZeroAtCoincidences n)
    (heq : ∀ i : Fin n, f₁ i = f₂ (i.cast h)) :
    prodSchwartz f₂ ∈ ZeroAtCoincidences m := by
  subst h
  have hfeq : f₁ = f₂ := funext fun i => by simpa using heq i
  rwa [← hfeq]

private lemma prodSchwartz_sub_telescope {n : ℕ} (f g : Fin n → TestFn4D) :
    prodSchwartz f - prodSchwartz g =
      ∑ k : Fin n, prodSchwartz fun i : Fin n =>
        if i.1 < k.1 then f i else if i = k then f k - g k else g i := by
  ext x
  have hval : (prodSchwartz f - prodSchwartz g) x =
      (∏ i : Fin n, f i (x i)) - ∏ i : Fin n, g i (x i) := rfl
  rw [hval, sum_apply]
  have hstep (m : ℕ) (hm : m ≤ n) :
      (∏ i : Fin n, if i.1 < m then f i (x i) else g i (x i)) - (∏ i : Fin n, g i (x i)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < m),
          ∏ i : Fin n, (if i.1 < k.1 then f i else if i = k then f k - g k else g i) (x i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin n := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun k : Fin n => k.1 < m + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin n => k.1 < m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
        omega
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin n => k.1 < m) := by simp [k₀]
      rw [hfilt, Finset.sum_insert hk₀_not, ← hprev]
      have hdiff : (∏ i : Fin n, if i.1 < m + 1 then f i (x i) else g i (x i)) -
            (∏ i : Fin n, if i.1 < m then f i (x i) else g i (x i)) =
          ∏ i : Fin n, (if i.1 < k₀.1 then f i else if i = k₀ then f k₀ - g k₀ else g i) (x i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
        have hrest1 : (∏ i ∈ Finset.univ.erase k₀, if i.1 < m + 1 then f i (x i) else g i (x i)) =
            ∏ i ∈ Finset.univ.erase k₀, if i.1 < m then f i (x i) else g i (x i) :=
          Finset.prod_congr rfl fun i hi => by
            have hne : i.1 ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
            simp [hiff]
        have hrest2 : (∏ i ∈ Finset.univ.erase k₀,
              (if i.1 < k₀.1 then f i else if i = k₀ then f k₀ - g k₀ else g i) (x i)) =
            ∏ i ∈ Finset.univ.erase k₀, if i.1 < m then f i (x i) else g i (x i) :=
          Finset.prod_congr rfl fun i hi => by
            have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
            simp only [hne, ↓reduceIte, k₀]; split_ifs <;> rfl
        rw [hrest1, hrest2]
        have hk₀_lt : k₀.1 < m + 1 := Nat.lt_succ_self m
        have hk₀_nlt : ¬ k₀.1 < m := Nat.lt_irrefl m
        simp only [hk₀_lt, hk₀_nlt, ↓reduceIte, k₀, sub_apply]
        ring
      linear_combination hdiff
  have hfull := hstep n le_rfl
  have hf1 : (∏ i : Fin n, if i.1 < n then f i (x i) else g i (x i)) = ∏ i : Fin n, f i (x i) :=
    Finset.prod_congr rfl fun i _ => if_pos i.2
  have hf2 : Finset.univ.filter (fun k : Fin n => k.1 < n) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ => k.2
  rw [hf1, hf2] at hfull
  exact hfull

/-- Joint continuity of `prodSchwartz : (Fin n → TestFn4D) → SchwartzConfig n`. -/
theorem continuous_prodSchwartz {n : ℕ} :
    Continuous (prodSchwartz : (Fin n → TestFn4D) → SchwartzConfig n) := by
  cases n with
  | zero =>
    have hconst : (prodSchwartz : (Fin 0 → TestFn4D) → SchwartzConfig 0) =
        fun _ => prodSchwartz Fin.elim0 := funext fun f => by
      congr 1; funext i; exact Fin.elim0 i
    rw [hconst]; exact continuous_const
  | succ m =>
    rw [continuous_iff_continuousAt]
    intro f₀
    rw [ContinuousAt, (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ).tendsto_nhds _ _]
    intro ⟨K, L⟩ ε hε
    let h_k (k : Fin (m + 1)) (f : Fin (m + 1) → TestFn4D) : Fin (m + 1) → TestFn4D :=
      fun i => if i.1 < k.1 then f i else if i = k then f k - f₀ k else f₀ i
    let bound (f : Fin (m + 1) → TestFn4D) : ℝ :=
      ∑ k : Fin (m + 1), ∑ j₀ : Fin (m + 1), ∑ μ : Fin L → Fin (m + 1),
        ∏ i : Fin (m + 1), SchwartzMap.seminorm ℂ (if i = j₀ then K else 0)
          (Finset.univ.filter (fun r => μ r = i)).card (h_k k f i)
    have hcont_b : Continuous bound := by
      refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j₀ _ =>
        continuous_finsetSum _ fun μ _ => continuous_finsetProd _ fun i _ => ?_
      have hsn := (schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm
        (if i = j₀ then K else 0, (Finset.univ.filter (fun r => μ r = i)).card)
      refine hsn.comp ?_
      dsimp only [h_k]
      split_ifs
      · exact continuous_apply i
      · exact (continuous_apply k).sub continuous_const
      · exact continuous_const
    have hb0 : bound f₀ = 0 := by
      dsimp only [bound]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j₀ _ =>
        Finset.sum_eq_zero fun μ _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have hkk : h_k k f₀ k = 0 := by simp [h_k]
      rw [hkk, map_zero]
    have hlim : Tendsto bound (𝓝 f₀) (𝓝 0) := by
      simpa only [hb0] using hcont_b.tendsto f₀
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with f hf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => apply_nonneg _ _)] at hf
    have hle : SchwartzMap.seminorm ℂ K L (prodSchwartz f - prodSchwartz f₀) ≤ bound f := by
      rw [prodSchwartz_sub_telescope]
      have hsum_le : ∀ (s : Finset (Fin (m + 1))) (φ : Fin (m + 1) → SchwartzConfig (m + 1)),
          SchwartzMap.seminorm ℂ K L (∑ k ∈ s, φ k) ≤ ∑ k ∈ s, SchwartzMap.seminorm ℂ K L (φ k) := by
        intro s φ
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
      refine (hsum_le _ _).trans ?_
      exact Finset.sum_le_sum fun k _ => seminorm_prodSchwartz_le_sum (Nat.succ_pos m) K L (h_k k f)
    exact lt_of_le_of_lt hle hf

/-- **Analytic Tube-Continuation Interface for `OS1975SchwingerSystem4D`:**
Packages Minkowski tempered Wightman distributions `W n : SchwartzConfig n →L[ℂ] ℂ` on ALL of
`𝒮(ℝ^{4n})` (including coinciding Minkowski points) coupled to `E : OS1975SchwingerSystem4D`
at vacuum (`n = 0`), on all strictly time-separated Euclidean test tuples (`n = m + 1`), and on
all positive-time pairs (`n = 2`). -/
structure OS1975TubeContinuation (E : OS1975SchwingerSystem4D) where
  W : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ
  norm_zero : W 0 (prodSchwartz Fin.elim0) = E.S 0 ⟨prodSchwartz Fin.elim0, mem_zeroAtCoincidences_zero _⟩
  poincare_inv : ∀ {n : ℕ} (g : PoincareCover) (Φ : SchwartzConfig n),
    W n (poincareConfigSchwartz n g Φ) = W n Φ
  hermitian : ∀ {n : ℕ} (f : Fin n → TestFn4D),
    star (W n (prodSchwartz f)) = W n (prodSchwartz fun k => conjTestFn (f (Fin.rev k)))
  positivity : ∀ (N : ℕ) (w : Fin N → ScalarWord) (c : Fin N → ℂ),
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalSchwingerList W (scalarWordAdj (w i) ++ w j)
    Q.im = 0 ∧ 0 ≤ Q.re
  spectral_support : ∀ m : ℕ,
    HasForwardConeFourierSupport m ((W (m + 1)).comp (diffLiftCLM m unitGauss4D))
  spacelike_comm : ∀ {n : ℕ} (k : Fin (n + 1)) (f : Fin (n + 2) → TestFn4D),
    SpacelikeSeparated (f k.castSucc) (f k.succ) →
    W (n + 2) (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) = W (n + 2) (prodSchwartz f)
  euclid_match_all : ∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D) (hf : IsTimeSeparated f),
    E.S (m + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
      ∫ x : Fin (m + 1) → Momentum,
        (∏ k : Fin (m + 1), f k (x k)) *
          tubeLaplace m ((W (m + 1)).comp (diffLiftCLM m unitGauss4D)) (euclidWickDiff m x)
  euclid_match_two : ∀ (f g : PosTestFn4D),
    E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
      ∫ p : Momentum × Momentum,
        thetaTestFn f.1 p.1 * g.1 p.2 *
          tubeLaplace 1 ((W 2).comp (diffLiftCLM 1 unitGauss4D)) (euclidWickDiff1 p.1 p.2)

namespace OS1975TubeContinuation

variable {E : OS1975SchwingerSystem4D} (C : OS1975TubeContinuation E)

private lemma evalWordDist_scalar_eq (W : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ) (w : ReconWord 1) :
    evalWordDist (fun {n} _ _ => W n) w = evalSchwingerList W (w.map fun p => p.2.2) := by
  unfold evalWordDist evalSchwingerList
  refine evalSchwingerList_eq_of_len_eq W (List.length_map _).symm _ _ fun i => by simp

private lemma map_wordAdj_scalar (w : ReconWord 1) :
    (wordAdj w).map (fun p => p.2.2) = scalarWordAdj (w.map fun p => p.2.2) := by
  simp [wordAdj, scalarWordAdj, List.map_reverse]

/-- Convert `OS1975TubeContinuation E` into a `WightmanDistSystem scalarSpinorRep`. -/
def toWightmanDistSystem : WightmanDistSystem scalarSpinorRep where
  W := fun {n} _ _ => C.W n
  norm_zero := C.norm_zero.trans E.norm_zero
  poincare_cov := fun {n} b α g Φ => by
    rw [C.poincare_inv g Φ]
    have huniq : ∀ β : Fin n → Fin 1, β = α := fun β => funext fun k => Subsingleton.elim _ _
    have hent (k : Fin n) (β : Fin n → Fin 1) :
        spinorOrConjEntry scalarSpinorRep (b k) g.rot (α k) (β k) = 1 := by
      have h0 : α k = 0 := Subsingleton.elim _ _
      have h1 : β k = 0 := Subsingleton.elim _ _
      rw [h0, h1]
      cases b k <;> simp [spinorOrConjEntry, scalarSpinorRep, SpinorRep.toRealRep]
    simp_rw [hent, Finset.prod_const_one, one_mul]
    rw [Finset.sum_eq_single α (fun β _ hne => absurd (huniq β) hne) (fun h => absurd (Finset.mem_univ α) h)]
  hermitian := fun _ _ f => C.hermitian f
  positivity := fun N w c => by
    have hpos := C.positivity N (fun i => (w i).map fun p => p.2.2) c
    have hsum : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalWordDist (fun {n} _ _ => C.W n) (wordAdj (w i) ++ w j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList C.W
          (scalarWordAdj ((w i).map fun p => p.2.2) ++ (w j).map fun p => p.2.2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evalWordDist_scalar_eq C.W, List.map_append, map_wordAdj_scalar]
    dsimp only at hpos ⊢
    rwa [hsum]
  spectral_support := fun {m} _ _ => C.spectral_support m

theorem distSpacelikeComm : DistSpacelikeComm C.toWightmanDistSystem :=
  fun k _ _ f hsep => C.spacelike_comm k f hsep

def reconstructField :
    StandardWightmanField4D scalarSpinorRep (ReconstructedHilbert C.toWightmanDistSystem) :=
  reconstructStandardWightmanField C.toWightmanDistSystem

theorem wightmanDist_reconstructField {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1) :
    wightmanDist C.reconstructField b α = C.W n :=
  wightmanDist_reconstructStandardWightmanField C.toWightmanDistSystem b α

theorem reconstructField_comm :
    PureStarOpSpacelikeComm C.reconstructField.toPureWightmanField4D :=
  reconstructStandardWightmanField_comm C.toWightmanDistSystem C.distSpacelikeComm

/-- **Downstream 4D OS 1975-to-Wightman Bridge:**
Produces `StandardWightmanField4D scalarSpinorRep` with exact `n`-point distributions on ALL of
Minkowski `𝒮(ℝ^{4n})`, exact Euclidean–Minkowski agreement on all strictly time-separated
Euclidean test tuples and all positive-time pairs, `PureStarOpSpacelikeComm`, Reeh–Schlieder local
cyclicity, operator-level Dynamical CPT (`Θ² = 1`), and `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`. -/
theorem os1975_tube_bridge_master :
    let F := C.reconstructField
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1), wightmanDist F b α = C.W n) ∧
    (∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D) (hf : IsTimeSeparated f),
      E.S (m + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
        ∫ x : Fin (m + 1) → Momentum,
          (∏ k : Fin (m + 1), f k (x k)) *
            tubeLaplace m (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff m x)) ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F) := by
  intro F
  have hloc : (Even scalarSpinorRep.parity → DistSpacelikeComm C.toWightmanDistSystem) ∧
      (Odd scalarSpinorRep.parity → DistSpacelikeAnticomm C.toWightmanDistSystem) :=
    ⟨fun _ => C.distSpacelikeComm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
  obtain ⟨Θ, hanti, hΩ, hpoinc, heven, _⟩ :=
    reconstructStandardWightmanField_dynamical_cpt C.toWightmanDistSystem
      isHolomorphicSpinorRep_scalar hloc
  refine ⟨fun b α => C.wightmanDist_reconstructField b α, fun m f hf => ?_, fun f g => ?_,
    C.reconstructField_comm, fun hopen hne =>
      (reconstructStandardWightmanField_reeh_schlieder C.toWightmanDistSystem hopen hne).1,
    ⟨Θ, hanti, hΩ, hpoinc, heven ⟨0, rfl⟩⟩,
    wightman_reconstruction_with_cluster C.toWightmanDistSystem continuous_const⟩
  · have hdiff : wightmanDiffDist F (fun _ => false) (fun _ => 0) =
        (C.W (m + 1)).comp (diffLiftCLM m unitGauss4D) := by
      unfold wightmanDiffDist; rw [C.wightmanDist_reconstructField (fun _ => false) (fun _ => 0)]
    rw [hdiff]; exact C.euclid_match_all m f hf
  · have hdiff : wightmanDiffDist F ![false, false] ![0, 0] =
        (C.W 2).comp (diffLiftCLM 1 unitGauss4D) := by
      unfold wightmanDiffDist; rw [C.wightmanDist_reconstructField ![false, false] ![0, 0]]
    rw [hdiff]; exact C.euclid_match_two f g

/-- Recover an `OS4DTubeContinuation E` from an `OS1975TubeContinuation E.toOS1975`. -/
def toOS4DTubeContinuation {E : OSSchwingerSystem4D} (C : OS1975TubeContinuation E.toOS1975) :
    OS4DTubeContinuation E where
  W := C.W
  norm_zero := C.norm_zero
  poincare_inv := C.poincare_inv
  hermitian := C.hermitian
  positivity := C.positivity
  spectral_support := C.spectral_support
  spacelike_comm := C.spacelike_comm
  euclid_match_all m f hf := C.euclid_match_all m f hf
  euclid_match_two f g := C.euclid_match_two f g

end OS1975TubeContinuation

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
