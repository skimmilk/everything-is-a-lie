/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.StableHomotopyCore
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalSOEquivariance
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinEmbeddingAndLocalSections
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.QuatProjCohomology

/-!
# The `MSpin` and `(ℍℙ^n)_+ ∧ MSpin` Sequential Spectra, Connectivity, and `ℍℙ¹ ↪ ℍℙ^n`

Constructs `mspinSpectrum` (from `spinStructure k (2 * k + 10) (k + 8)` via `spinStabHom`),
`halfSmashSpectrum` and `hpSmashMSpinSpectrum n` (`(ℍℙ^n)_+ ∧ MSpin`), proves connectiveness
(`∀ r < 0, Subsingleton (stableHomotopyGroup E r)`) for both via zero-section transversality, and
proves that `hpOneIncl : ℍℙ¹ ↪ ℍℙ^n` (`n ≥ 1`) induces a mod-2 cohomology bijection in degrees `< 8`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators unitInterval Classical Quaternion
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Theta SymmetryPhysics.Topology.GeometricBordism.QuatProj
  SymmetryPhysics.Topology.GeometricBordism.ThomCohomology SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

namespace SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

/-! ### 1. Spinor and Stiefel Stabilization, and `mspinSpectrum` -/

private lemma fin_sum_pad {N M : ℕ} (hNM : N ≤ M) (f : Fin M → ℝ)
    (hzero : ∀ r : Fin M, ¬ r.1 < N → f r = 0) :
    (∑ r : Fin M, f r) = ∑ r : Fin N, f ⟨r.1, lt_of_lt_of_le r.2 hNM⟩ := by
  let e : Fin (N + (M - N)) ≃ Fin M := finCongr (Nat.add_sub_of_le hNM)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h2 : (∑ r : Fin (M - N), f (e (Fin.natAdd N r))) = 0 :=
    Finset.sum_eq_zero fun r _ => hzero _ (by simp [e])
  rw [h2, add_zero]; exact Finset.sum_congr rfl fun r _ => congrArg f (Fin.ext rfl)

/-- Ambient Euclidean dimension `N_k = 2k + 10` for the `k`-th level of `mspinSpectrum`. -/
def mspinAmbientDim (k : ℕ) : ℕ := 2 * k + 10

/-- Spinor multiplicity parameter `m_k = k + 8` for the `k`-th level of `mspinSpectrum`. -/
def mspinSpinorMult (k : ℕ) : ℕ := k + 8

/-- Embed `SpinorSpace k` into the `Fin.last k ∉ S` summand of `SpinorSpace (k + 1)`. -/
def spinorStepLin (k : ℕ) : SpinorSpace k →ₗ[ℝ] SpinorSpace (k + 1) where
  toFun u := (EuclideanSpace.equiv (Finset (Fin (k + 1))) ℝ).symm fun S =>
    if Fin.last k ∉ S then u (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) else 0
  map_add' u v := PiLp.ext fun S => by
    change (if Fin.last k ∉ S then (u + v) _ else 0) = (if Fin.last k ∉ S then u _ else 0) + (if Fin.last k ∉ S then v _ else 0)
    split_ifs <;> simp
  map_smul' c u := PiLp.ext fun S => by
    change (if Fin.last k ∉ S then (c • u) _ else 0) = c * (if Fin.last k ∉ S then u _ else 0)
    split_ifs <;> simp

lemma norm_spinorStepLin (k : ℕ) (u : SpinorSpace k) : ‖spinorStepLin k u‖ = ‖u‖ := by
  have hsq : ‖spinorStepLin k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (k + 1)) => Fin.last k ∉ S)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (k + 1)) => ¬ Fin.last k ∉ S),
        ‖spinorStepLin k u S‖ ^ 2 = 0 := Finset.sum_eq_zero fun S hS => by
      change ‖if Fin.last k ∉ S then _ else (0 : ℝ)‖ ^ 2 = 0; rw [if_neg (Finset.mem_filter.mp hS).2]; simp
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun S _ => S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h))
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ hS₁ S₂ hS₂ heq => by
        ext x; refine Fin.lastCases ?_ (fun i => by simpa [Finset.mem_preimage] using Finset.ext_iff.mp heq i) x
        exact iff_of_false (Finset.mem_filter.mp hS₁).2 (Finset.mem_filter.mp hS₂).2)
      (fun T _ => ⟨T.map Fin.castSuccEmb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Finset.mem_map, Fin.castSucc_ne_last]⟩, by ext i; simp [Finset.mem_preimage, Finset.mem_map]⟩)
      (fun S hS => by change ‖if Fin.last k ∉ S then _ else (0 : ℝ)‖ ^ 2 = _; rw [if_pos (Finset.mem_filter.mp hS).2])
  nlinarith [norm_nonneg (spinorStepLin k u), norm_nonneg u]

private lemma flipSign_preimage_castSucc {k : ℕ} (S : Finset (Fin (k + 1))) (i : Fin k) :
    flipSign S (Fin.castSuccEmb i) =
      flipSign (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) i := by
  simp only [flipSign]; congr 1
  refine Finset.card_bij (fun x hx => (⟨x.1, lt_trans (Finset.mem_filter.mp hx).2 i.2⟩ : Fin k))
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (by
      have hlt : x.1 < i.1 := (Finset.mem_filter.mp hx).2
      have heq : Fin.castSuccEmb (⟨x.1, lt_trans hlt i.2⟩ : Fin k) = x := Fin.ext rfl
      rw [heq]; exact (Finset.mem_filter.mp hx).1), (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun a : Fin k => a.1) h))
    (fun j hj => ⟨j.castSucc, Finset.mem_filter.mpr
      ⟨Finset.mem_preimage.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)

lemma cliffordRep_cliffordEmbed_step (k : ℕ) (a : RealClifford false k) (u : SpinorSpace k) :
    cliffordRep false (k + 1) (cliffordEmbed Fin.castSuccEmb a) (spinorStepLin k u) =
      spinorStepLin k (cliffordRep false k a u) := by
  revert u
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    intro u; simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
  | ι v =>
    intro u
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
    apply PiLp.ext; intro S
    change flipSign S (Fin.castSuccEmb i) * _ = if Fin.last k ∉ S then flipSign _ i * _ else 0
    have hne : Fin.last k ≠ Fin.castSuccEmb i := Fin.ne_of_gt i.castSucc_lt_last
    by_cases hL : Fin.last k ∉ S
    · rw [if_pos hL, flipSign_preimage_castSucc S i]
      have hmem : Fin.castSuccEmb i ∈ S ↔ i ∈ S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) := by
        simp [Finset.mem_preimage]
      by_cases hi : Fin.castSuccEmb i ∈ S
      · rw [if_pos hi, if_pos (hmem.mp hi)]
        change flipSign _ i * (if Fin.last k ∉ S.erase (Fin.castSuccEmb i) then _ else 0) = _
        rw [if_pos (fun h => hL (Finset.mem_of_mem_erase h))]
        exact congrArg (flipSign _ i * u ·) (by ext j; simp [Finset.mem_preimage, Finset.mem_erase])
      · rw [if_neg hi, if_neg (mt hmem.mpr hi)]
        change flipSign _ i * (pinSign false * (if Fin.last k ∉ insert (Fin.castSuccEmb i) S then _ else 0)) = _
        rw [if_pos (fun h => (Finset.mem_insert.mp h).elim hne hL)]
        exact congrArg (fun T => flipSign _ i * (pinSign false * u T)) (by ext j; simp [Finset.mem_preimage, Finset.mem_insert])
    · rw [if_neg hL]
      have hL' : Fin.last k ∈ S := not_not.mp hL
      split_ifs with hi
      · change flipSign S (Fin.castSuccEmb i) * (if Fin.last k ∉ S.erase (Fin.castSuccEmb i) then _ else 0) = 0
        rw [if_neg (not_not.mpr (Finset.mem_erase.mpr ⟨hne, hL'⟩)), mul_zero]
      · change flipSign S (Fin.castSuccEmb i) * (pinSign false * (if Fin.last k ∉ insert (Fin.castSuccEmb i) S then _ else 0)) = 0
        rw [if_neg (not_not.mpr (Finset.mem_insert_of_mem hL')), mul_zero, mul_zero]
  | mul x y ihx ihy => intro u; simp only [map_mul, Module.End.mul_apply, ihy, ihx]
  | add x y ihx ihy => intro u; simp only [map_add, LinearMap.add_apply, ihx, ihy]

/-- Continuous `Spin(k)`-equivariant embedding of real spinor spheres `S_k^{m+1} → S_{k+1}^{m'+1}`. -/
def spinorStepEmbed {k m m' : ℕ} (hmm' : m ≤ m') :
    C(RealSpinorSphere k (m + 1), RealSpinorSphere (k + 1) (m' + 1)) where
  toFun s :=
    let v : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin (k + 1))) :=
      (EuclideanSpace.equiv (Fin (m' + 1) × Finset (Fin (k + 1))) ℝ).symm fun ⟨j, S⟩ =>
        if hj : j.1 < m + 1 then spinorStepLin k ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (⟨j.1, hj⟩, T)) S else 0
    ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = ‖s.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
          fin_sum_pad (by omega : m + 1 ≤ m' + 1) _ fun j hj =>
            Finset.sum_eq_zero fun S _ => by change ‖if hj' : j.1 < m + 1 then _ else (0 : ℝ)‖ ^ 2 = 0; rw [dif_neg hj]; simp]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnorm := congrArg (· ^ 2) (norm_spinorStepLin k ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (j, T)))
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
        exact (Finset.sum_congr rfl fun S _ => by change ‖if hj' : j.1 < m + 1 then _ else (0 : ℝ)‖ ^ 2 = _; rw [dif_pos j.2]).trans hnorm
      have hs1 : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2; nlinarith [norm_nonneg v]⟩
  continuous_toFun := Continuous.subtype_mk ((EuclideanSpace.equiv (Fin (m' + 1) × Finset (Fin (k + 1))) ℝ).symm.continuous.comp <|
    continuous_pi fun ⟨j, S⟩ => by
      by_cases hj : j.1 < m + 1
      · simp only [dif_pos hj]
        exact ((EuclideanSpace.proj S).continuous.comp (spinorStepLin k).continuous_of_finiteDimensional).comp <|
          (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm.continuous.comp <|
            continuous_pi fun T => (EuclideanSpace.proj ((⟨j.1, hj⟩ : Fin (m + 1)), T)).continuous.comp continuous_subtype_val
      · simp only [dif_neg hj]; exact continuous_const) _

lemma spinorStepEmbed_smul {k m m' : ℕ} (hmm' : m ≤ m') (g : SpinGroup k)
    (s : RealSpinorSphere k (m + 1)) :
    spinorStepEmbed hmm' (g • s) = spinEmbed Fin.castSuccEmb g • spinorStepEmbed hmm' s := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change (if hj : j.1 < m + 1 then spinorStepLin k _ S else 0) =
    cliffordRep false (k + 1) (cliffordEmbed Fin.castSuccEmb g.1.1) _ S
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj, show ((EuclideanSpace.equiv (Finset (Fin (k + 1))) ℝ).symm fun T => (spinorStepEmbed hmm' s).1 (j, T)) =
        spinorStepLin k ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (⟨j.1, hj⟩, T)) from PiLp.ext fun _ => dif_pos hj,
      cliffordRep_cliffordEmbed_step]; rfl
  · rw [dif_neg hj, show ((EuclideanSpace.equiv (Finset (Fin (k + 1))) ℝ).symm fun T => (spinorStepEmbed hmm' s).1 (j, T)) = 0
        from PiLp.ext fun _ => dif_neg hj, map_zero]; rfl

private def stabilizeStiefelMat {k N N' : ℕ} (F : Stiefel k N) : Matrix (Fin N') (Fin (k + 1)) ℝ :=
  fun i a => Fin.lastCases (if i.1 = N then 1 else 0)
    (fun a' => if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0) a

private lemma stabilizeStiefelMat_last {k N N' : ℕ} (F : Stiefel k N) (i : Fin N') :
    stabilizeStiefelMat (N' := N') F i (Fin.last k) = if i.1 = N then 1 else 0 := by
  simp [stabilizeStiefelMat]

private lemma stabilizeStiefelMat_castSucc {k N N' : ℕ} (F : Stiefel k N) (i : Fin N') (a' : Fin k) :
    stabilizeStiefelMat (N' := N') F i a'.castSucc = if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0 := by
  simp [stabilizeStiefelMat]

/-- Stabilize an orthonormal `k`-frame in `ℝ^N` to a `(k + 1)`-frame in `ℝ^{N'}` (`N + 1 ≤ N'`)
by appending the basis vector `e_N` in the last column. -/
def stabilizeStiefel {k N N' : ℕ} (hNN' : N + 1 ≤ N') : C(Stiefel k N, Stiefel (k + 1) N') where
  toFun F := ⟨stabilizeStiefelMat F, by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply]
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · rw [Finset.sum_eq_single (⟨N, by omega⟩ : Fin N')]
      · simp [stabilizeStiefelMat_last]
      · intro r _ hne; have : r.1 ≠ N := fun h => hne (Fin.ext h); simp [stabilizeStiefelMat_last, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (Fin.castSucc_ne_last b').symm]
      exact Finset.sum_eq_zero fun r _ => by
        rw [stabilizeStiefelMat_last, stabilizeStiefelMat_castSucc]
        by_cases hr : r.1 < N <;> [rw [dif_pos hr, if_neg (Nat.ne_of_lt hr), zero_mul]; rw [dif_neg hr, mul_zero]]
    · rw [if_neg (Fin.castSucc_ne_last a')]
      exact Finset.sum_eq_zero fun r _ => by
        rw [stabilizeStiefelMat_castSucc, stabilizeStiefelMat_last]
        by_cases hr : r.1 < N <;> [rw [dif_pos hr, if_neg (Nat.ne_of_lt hr), mul_zero]; rw [dif_neg hr, zero_mul]]
    · have hsum : (∑ r : Fin N', stabilizeStiefelMat F r a'.castSucc * stabilizeStiefelMat F r b'.castSucc) =
          (F.1ᵀ * F.1) a' b' := by
        rw [fin_sum_pad (by omega : N ≤ N') _ fun r hr => by rw [stabilizeStiefelMat_castSucc, dif_neg hr, zero_mul]]
        exact Finset.sum_congr rfl fun r _ => by rw [stabilizeStiefelMat_castSucc, stabilizeStiefelMat_castSucc, dif_pos r.2, dif_pos r.2]; rfl
      have h1 := congrFun (congrFun F.2 a') b'
      rw [Matrix.one_apply] at h1; rw [hsum, h1]; simp [Fin.castSucc_inj]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => by
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · exact continuous_const.congr fun F => (stabilizeStiefelMat_last F i).symm
    · by_cases hi : i.1 < N
      · exact ((continuous_apply a').comp ((continuous_apply (⟨i.1, hi⟩ : Fin N)).comp
          (continuous_subtype_val : Continuous (fun F : Stiefel k N => F.1)))).congr
          fun F => by rw [stabilizeStiefelMat_castSucc, dif_pos hi]; rfl
      · exact continuous_const.congr fun F => by rw [stabilizeStiefelMat_castSucc, dif_neg hi]) _

private lemma last_notMem_range_castSucc (k : ℕ) : Fin.last k ∉ Set.range Fin.castSuccEmb := by
  rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj

lemma stabilizeStiefel_smul {k N N' : ℕ} (hNN' : N + 1 ≤ N') (g : SpinGroup k) (F : Stiefel k N) :
    stabilizeStiefel hNN' (soToOrthogonal k (spinToSO k g) • F) =
      soToOrthogonal (k + 1) (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb g)) •
        stabilizeStiefel hNN' F := by
  apply Subtype.ext; ext i a
  change stabilizeStiefelMat (soToOrthogonal k (spinToSO k g) • F) i a =
    (stabilizeStiefelMat F * (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb g)).1ᵀ) i a
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp_rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · have hll : (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb g)).1 (Fin.last k) (Fin.last k) = 1 := by
      simpa using spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb g (Fin.last k) (last_notMem_range_castSucc k)
    have hlc : ∀ r : Fin k, (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb g)).1 (Fin.last k) r.castSucc = 0 := fun r =>
      spinToSO_spinEmbed_apply_notMem_left Fin.castSuccEmb g (last_notMem_range_castSucc k) r
    simp only [hlc, mul_zero, Finset.sum_const_zero, zero_add, hll, mul_one, stabilizeStiefelMat_last]
  · have hcl : (spinToSO (k + 1) (spinEmbed Fin.castSuccEmb g)).1 a'.castSucc (Fin.last k) = 0 := by
      simpa [Fin.castSucc_ne_last a'] using spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb g
        a'.castSucc (last_notMem_range_castSucc k)
    rw [hcl, mul_zero, add_zero, stabilizeStiefelMat_castSucc]
    by_cases hi : i.1 < N
    · rw [dif_pos hi]; change (F.1 * (spinToSO k g).1ᵀ) ⟨i.1, hi⟩ a' = _; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [stabilizeStiefelMat_castSucc, dif_pos hi, Matrix.transpose_apply]
        exact congrArg (F.1 ⟨i.1, hi⟩ r * ·)
          (spinToSO_spinEmbed_apply_mem Fin.castSuccEmb g a' r).symm
    · rw [dif_neg hi]
      exact (Finset.sum_eq_zero fun r _ => by rw [stabilizeStiefelMat_castSucc, dif_neg hi, zero_mul]).symm

lemma stiefelToGr_stabilizeStiefel {k N N' : ℕ} (hNN' : N + 1 ≤ N') (F : Stiefel k N) :
    stiefelToGr (stabilizeStiefel hNN' F) = padGr hNN' (stabilizeGr (stiefelToGr F)) := by
  apply Subtype.ext; ext i j
  change (stabilizeStiefelMat F * (stabilizeStiefelMat F)ᵀ) i j =
    (padGr hNN' (stabilizeGr (stiefelToGr F))).1 i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, padGr_apply]
  simp_rw [Matrix.transpose_apply, stabilizeStiefelMat_castSucc, stabilizeStiefelMat_last]
  by_cases hi : i.1 < N <;> by_cases hj : j.1 < N
  · rw [dif_pos (by omega : i.1 < N + 1), dif_pos (by omega : j.1 < N + 1),
      if_neg (Nat.ne_of_lt hi), zero_mul, add_zero]
    simp_rw [dif_pos hi, dif_pos hj]
    rw [show (⟨i.1, by omega⟩ : Fin (N + 1)) = (⟨i.1, hi⟩ : Fin N).castSucc from rfl,
        show (⟨j.1, by omega⟩ : Fin (N + 1)) = (⟨j.1, hj⟩ : Fin N).castSucc from rfl]
    simp only [stabilizeGr, Fin.lastCases_castSucc]
    change (∑ a : Fin k, F.1 ⟨i.1, hi⟩ a * F.1 ⟨j.1, hj⟩ a) = (F.1 * F.1ᵀ) ⟨i.1, hi⟩ ⟨j.1, hj⟩
    rw [Matrix.mul_apply]; rfl
  · simp only [dif_neg hj, mul_zero, Finset.sum_const_zero, zero_add, if_neg (Nat.ne_of_lt hi), zero_mul]
    split_ifs with hi' hj'
    · simp only [stabilizeGr]
      rw [show (⟨j.1, hj'⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega)]
      simp only [Fin.lastCases_last]
      change (0 : ℝ) = Fin.lastCases 1 (fun _ => 0) (⟨i.1, hi⟩ : Fin N).castSucc; rw [Fin.lastCases_castSucc]
    all_goals rfl
  · simp only [dif_neg hi, zero_mul, Finset.sum_const_zero, zero_add, if_neg (Nat.ne_of_lt hj), mul_zero]
    split_ifs with hi' hj'
    · simp only [stabilizeGr]
      rw [show (⟨i.1, hi'⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp; omega)]
      simp only [Fin.lastCases_last]
      change (0 : ℝ) = Fin.lastCases 1 (fun _ => 0) (⟨j.1, hj⟩ : Fin N).castSucc; rw [Fin.lastCases_castSucc]
    all_goals rfl
  · simp only [dif_neg hi, zero_mul, Finset.sum_const_zero, zero_add]
    by_cases hiN : i.1 = N <;> by_cases hjN : j.1 = N
    · rw [if_pos hiN, if_pos hjN, mul_one, dif_pos (by omega), dif_pos (by omega),
          show (⟨i.1, by omega⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp [hiN]),
          show (⟨j.1, by omega⟩ : Fin (N + 1)) = Fin.last N from Fin.ext (by simp [hjN])]
      simp [stabilizeGr]
    · rw [if_neg hjN, mul_zero, dif_pos (by omega), dif_neg (by omega)]
    · rw [if_neg hiN, zero_mul, dif_neg (by omega)]
    · rw [if_neg hiN, zero_mul, dif_neg (by omega)]

/-- Stabilization morphism `padStructure (spinStructure k N m).stabilize hNN' → spinStructure (k + 1) N' m'`. -/
def spinStabHom (k N N' m m' : ℕ) (hNN' : N + 1 ≤ N') (hmm' : m ≤ m') :
    TangentialHom (padStructure (spinStructure k N m).stabilize hNN') (spinStructure (k + 1) N' m') where
  toFun :=
    { toFun := Quotient.lift (fun p => Quotient.mk _
        (PrincipalTotal.mk (stabilizeStiefel hNN' p.frame) (spinorStepEmbed hmm' p.fiber)))
        fun _ p₂ ⟨g, hg⟩ => Quotient.sound ⟨spinEmbed Fin.castSuccEmb g, by
          dsimp only at hg ⊢; rw [← hg]; change PrincipalTotal.mk _ _ = PrincipalTotal.mk _ _
          congr 1; exact (stabilizeStiefel_smul hNN' g p₂.frame).symm; exact (spinorStepEmbed_smul hmm' g p₂.fiber).symm⟩
      continuous_toFun := (continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        ((stabilizeStiefel hNN').continuous.comp (continuous_fst.comp principalTotalHomeoProd.continuous)).prodMk
          ((spinorStepEmbed hmm').continuous.comp (continuous_snd.comp principalTotalHomeoProd.continuous))).quotient_lift _ }
  map_comp b := by induction b using Quotient.inductionOn with | h p => exact stiefelToGr_stabilizeStiefel hNN' p.frame

/-- Stabilized tangential spectrum data for `MSpin` (`N_k = 2k + 10`, `m_k = k + 8`). -/
def mspinSpectrumData : TangentialSpectrumData where
  ambientDim := mspinAmbientDim
  theta k := spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)
  ambientDim_step k := by simp [mspinAmbientDim]
  stabHom k := spinStabHom k (mspinAmbientDim k) (mspinAmbientDim (k + 1))
    (mspinSpinorMult k) (mspinSpinorMult (k + 1)) (by simp [mspinAmbientDim]) (by simp [mspinSpinorMult])

/-- **The sequential Spin Thom spectrum `MSpin`.** -/
def mspinSpectrum : Spectrum := mthetaSpectrum mspinSpectrumData

/-! ### 2. Half-Smash Spectra `X_+ ∧ E` and `(ℍℙ^n)_+ ∧ MSpin` -/

private lemma isQuotientMap_prodMap_unitInterval {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q (id : I → I)) :=
  ⟨⟨TopologicalSpace.ext_iff.mpr fun U => by
      simp only [isOpen_coinduced]
      refine ⟨fun hU => hU.preimage (hq.continuous.prodMap continuous_id), fun hpre =>
        isOpen_iff_mem_nhds.mpr fun ⟨b, s⟩ hbs => ?_⟩
      obtain ⟨a₀, rfl⟩ := hq.surjective b
      have hUb : IsOpen { t : I | (q a₀, t) ∈ U } :=
        hpre.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ := exists_mem_nhds_isClosed_subset (hUb.mem_nhds hbs)
      let V : Set B := { b' | ∀ t ∈ K, (b', t) ∈ U }
      have hV_open : IsOpen V := hq.isOpen_preimage.mp <| isOpen_iff_mem_nhds.mpr fun a ha => by
        obtain ⟨W, T, hW_open, _, haW, hKsub, hWK⟩ :=
          generalized_tube_lemma (isCompact_singleton (x := a)) hK_closed.isCompact hpre
            (by rintro ⟨a', t⟩ ⟨h1, ht⟩; obtain rfl : a' = a := h1; exact ha t ht)
        exact Filter.mem_of_superset (hW_open.mem_nhds (haW rfl)) fun a' ha' t ht =>
          hWK (⟨ha', hKsub ht⟩ : (a', t) ∈ W ×ˢ T)
      exact Filter.mem_of_superset (prod_mem_nhds (hV_open.mem_nhds fun t ht => hK_sub ht) hK_nhds)
        fun ⟨b', t⟩ ⟨hb', ht⟩ => hb' t ht⟩,
    hq.surjective.prodMap Function.surjective_id⟩

/-- Canonical pointed map `Σ(X_+ ∧ Y) → X_+ ∧ ΣY` commuting suspension past a half-smash factor. -/
def suspHalfSmashToHalfSmashSusp (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    C(ReducedSuspension (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀),
      HalfSmash X (ReducedSuspension Y y₀) (suspBasepoint y₀)) where
  toFun := Quotient.lift (fun p : HalfSmash X Y y₀ × I =>
      halfSmashLift (halfSmashBasepoint X (ReducedSuspension Y y₀) (suspBasepoint y₀))
        (fun xy => halfSmashMk xy.1 (suspMk y₀ xy.2 p.2))
        (fun x => by rw [suspMk_eq_basepoint (x₀ := y₀) (Or.inl rfl), halfSmashMk_base]) p.1)
    fun p q h => by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · have hbd : ∀ r : HalfSmash X Y y₀ × I, isSuspBoundary (halfSmashBasepoint X Y y₀) r →
            halfSmashLift (halfSmashBasepoint X (ReducedSuspension Y y₀) (suspBasepoint y₀))
              (fun xy => halfSmashMk xy.1 (suspMk y₀ xy.2 r.2))
              (fun x => by rw [suspMk_eq_basepoint (x₀ := y₀) (Or.inl rfl), halfSmashMk_base]) r.1 =
            halfSmashBasepoint X (ReducedSuspension Y y₀) (suspBasepoint y₀) := fun r hr => by
          rcases hr with h1 | h2
          · rw [h1, halfSmashLift_basepoint]
          · induction r.1 using Quotient.inductionOn with | h o => cases o with
              | inr _ => exact halfSmashLift_basepoint _ _ _
              | inl xy =>
                change halfSmashMk xy.1 (suspMk y₀ xy.2 r.2) = _
                rw [suspMk_eq_basepoint (x₀ := y₀) (Or.inr h2), halfSmashMk_base]
        rw [hbd p hp, hbd q hq]
  continuous_toFun := by
    refine Continuous.quotient_lift (s := suspSetoid (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀)) ?_ _
    have hq : IsQuotientMap (Prod.map (fun o => (Quotient.mk (halfSmashSetoid X Y y₀) o : HalfSmash X Y y₀))
        (id : I → I)) :=
      isQuotientMap_prodMap_unitInterval (isQuotientMap_quotient_mk' (s := halfSmashSetoid X Y y₀))
    have hsm : Continuous (fun q : Y × I => suspMk y₀ q.1 q.2) :=
      continuous_quotient_mk' (s := suspSetoid Y y₀)
    have hbase : Continuous (fun _ : PUnit × I =>
        halfSmashBasepoint X (ReducedSuspension Y y₀) (suspBasepoint y₀)) := continuous_const
    exact hq.continuous_iff.mpr <| ((Continuous.sumElim
        (continuous_halfSmashMk.comp <| (continuous_fst.comp continuous_fst).prodMk
          (hsm.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
        hbase).comp (@Homeomorph.sumProdDistrib (X × Y) PUnit I _ _ _).continuous).congr
      fun ⟨o, s⟩ => by cases o <;> rfl

/-- Half-smash spectrum `X_+ ∧ E` of a space `X` with a sequential spectrum `E`. -/
def halfSmashSpectrum (X : Type) [TopologicalSpace X] (E : Spectrum) : Spectrum where
  space k := HalfSmash X (E.space k) (E.base k)
  base k := halfSmashBasepoint X (E.space k) (E.base k)
  structMap k := (halfSmashMap (ContinuousMap.id X) (E.structMap k) (E.structMap_base k)).comp
    (suspHalfSmashToHalfSmashSusp X (E.space k) (E.base k))
  structMap_base k := by
    change halfSmashMap (ContinuousMap.id X) (E.structMap k) (E.structMap_base k)
      (halfSmashBasepoint X _ _) = halfSmashBasepoint X _ _
    exact halfSmashMap_basepoint _ _ _

/-- **The sequential spectrum `(ℍℙ^n)_+ ∧ MSpin`.** -/
def hpSmashMSpinSpectrum (n : ℕ) : Spectrum := halfSmashSpectrum (QuatProjManifold n) mspinSpectrum

/-! ### 3. Connectiveness of `mspinSpectrum` and `hpSmashMSpinSpectrum n` -/

/-- For `0 < m < k`, `π_m(X_+ ∧ Mθ) = 0` for any `SO`-equivariant tangential structure `θ` and any `X`. -/
theorem halfSmash_pointedHomotopyGroup_subsingleton_of_lt {m k N : ℕ}
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type) [TopologicalSpace X]
    (hm0 : 0 < m) (hmk : m < k) :
    Subsingleton (PointedHomotopyGroup m (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  refine ⟨fun α β => ?_⟩
  suffices hzero : ∀ γ : PointedHomotopyGroup m (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)), γ = 0 from (hzero α).trans (hzero β).symm
  intro γ
  obtain ⟨f, hf_eq⟩ := exists_ballSupportedTheta_of_homotopyClass m k N θ X γ
  obtain ⟨h, hh_eq, ⟨T_h⟩⟩ := exists_theta_transverse_approx f
  have hEmpty : IsEmpty (ZeroPreimage h.toMO) := ⟨fun x => by
    have hxD := T_h.zero_subset ⟨Set.mem_univ _, x.2⟩
    obtain ⟨e, he⟩ := grChart_exists_mem (T_h.baseProj x.1 hxD)
    have hle := LinearMap.finrank_le_finrank_of_surjective ((T_h.transverse x.1 (Set.mem_univ _) x.2).2 ((T_h.mem_zeroSection_iff hxD).mp x.2) e he)
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle; omega⟩
  rw [← hf_eq, ← hh_eq]; exact homotopyClass_eq_zero_of_isEmpty_zeroPreimage_theta h hEmpty

/-- For `2 ≤ m < k`, `π_m(Mθ) = 0` for any `SO`-equivariant tangential structure `θ` of rank `k`. -/
theorem mtheta_pointedHomotopyGroup_subsingleton_of_lt {m k N : ℕ}
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (hm2 : 2 ≤ m) (hmk : m < k) :
    Subsingleton (PointedHomotopyGroup m (Mθ θ) (mthetaBase θ)) := by
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have := halfSmash_pointedHomotopyGroup_subsingleton_of_lt θ PUnit (by omega) hmk
  exact (halfSmashPUnitPiEquiv m θ).symm.toEquiv.subsingleton

private lemma seqColimit_subsingleton_of_forall {G : ℕ → Type} [∀ r, AddCommGroup (G r)]
    (step : ∀ r, G r →+ G (r + 1)) (h : ∀ r, Subsingleton (G r)) : Subsingleton (SeqColimit step) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun ⟨r₁, _⟩ ⟨r₂, _⟩ =>
    SeqColimit.sound step (le_max_left r₁ r₂) (le_max_right r₁ r₂) (@Subsingleton.elim _ (h (max r₁ r₂)) _ _)⟩

/-- **`mspinSpectrum` is connective:** `π_r^s(MSpin) = 0` for every `r < 0`. -/
theorem mspinSpectrum_connective :
    ∀ r : ℤ, r < 0 → Subsingleton (stableHomotopyGroup mspinSpectrum r) := fun r hr =>
  seqColimit_subsingleton_of_forall (spectrumStepHom mspinSpectrum r) fun n => by
    have : SOEquivariantStructure (mspinSpectrumData.theta (stableShift r + n)) :=
      inferInstanceAs (SOEquivariantStructure (spinStructure _ _ _))
    exact mtheta_pointedHomotopyGroup_subsingleton_of_lt _
      (by have := two_le_stableDeg r; omega) (by have := stableDeg_sub_stableShift r; omega)

/-- **`hpSmashMSpinSpectrum n` is connective:** `π_r^s((ℍℙ^n)_+ ∧ MSpin) = 0` for every `r < 0`. -/
theorem hpSmashMSpinSpectrum_connective (n : ℕ) :
    ∀ r : ℤ, r < 0 → Subsingleton (stableHomotopyGroup (hpSmashMSpinSpectrum n) r) := fun r hr =>
  seqColimit_subsingleton_of_forall (spectrumStepHom (hpSmashMSpinSpectrum n) r) fun k => by
    have : SOEquivariantStructure (mspinSpectrumData.theta (stableShift r + k)) :=
      inferInstanceAs (SOEquivariantStructure (spinStructure _ _ _))
    exact halfSmash_pointedHomotopyGroup_subsingleton_of_lt (m := stableDeg r + k) _ (QuatProjManifold n)
      (by have := two_le_stableDeg r; omega) (by have := stableDeg_sub_stableShift r; omega)

/-! ### 4. Inclusion `ℍℙ¹ ↪ ℍℙ^n` and Cohomology Isomorphism in Degrees `< 8` -/

/-- Zero-padding of quaternionic vectors `ℍ² → ℍ^{n+1}` (`1 ≤ n`). -/
def padQuatSpace {n : ℕ} (_hn : 1 ≤ n) (v : QuatSpace 2) : QuatSpace (n + 1) :=
  WithLp.toLp 2 fun i => if hi : i.1 < 2 then v ⟨i.1, hi⟩ else 0

lemma norm_padQuatSpace {n : ℕ} (hn : 1 ≤ n) (v : QuatSpace 2) : ‖padQuatSpace hn v‖ = ‖v‖ := by
  have hsq : ‖padQuatSpace hn v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      fin_sum_pad (by omega : 2 ≤ n + 1) _ fun r hr => by
        change ‖if h : r.1 < 2 then _ else (0 : ℍ)‖ ^ 2 = 0; rw [dif_neg hr]; simp]
    exact Finset.sum_congr rfl fun r _ => by
      change ‖if h : r.1 < 2 then _ else (0 : ℍ)‖ ^ 2 = _; rw [dif_pos r.2]
  nlinarith [norm_nonneg (padQuatSpace hn v), norm_nonneg v]

lemma padQuatSpace_rightMul {n : ℕ} (hn : 1 ≤ n) (v : QuatSpace 2) (c : ℍ) :
    padQuatSpace hn (quatRightMul v c) = quatRightMul (padQuatSpace hn v) c :=
  PiLp.ext fun i => by
    change (if hi : i.1 < 2 then v ⟨i.1, hi⟩ * c else 0) = (if hi : i.1 < 2 then v ⟨i.1, hi⟩ else 0) * c
    split_ifs <;> simp

/-- Zero-padding inclusion of unit spheres `S(ℍ²) → S(ℍ^{n+1})` (`1 ≤ n`). -/
def hpOneSphereIncl (n : ℕ) (hn : 1 ≤ n) : C(QuatSphere 1, QuatSphere n) where
  toFun z := ⟨padQuatSpace hn z.1, by
    rw [mem_sphere_zero_iff_norm, norm_padQuatSpace]; exact mem_sphere_zero_iff_norm.mp z.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((piToQuatSpace (n + 1)).continuous.comp <| continuous_pi fun i => by
      by_cases hi : i.1 < 2
      · simp only [dif_pos hi]; exact (quatProjCLM ⟨i.1, hi⟩).continuous.comp continuous_subtype_val
      · simp only [dif_neg hi]; exact continuous_const) _

/-- Natural inclusion `ℍℙ¹ ↪ ℍℙ^n` (`1 ≤ n`) sending `[z₀ : z₁] ↦ [z₀ : z₁ : 0 : ⋯ : 0]`. -/
def hpOneIncl (n : ℕ) (hn : 1 ≤ n) : C(QuatProjManifold 1, QuatProjManifold n) where
  toFun := Quotient.lift (fun z => hpProj n (hpOneSphereIncl n hn z)) fun z w ⟨q, hq⟩ =>
    Quotient.sound ⟨q, by
      change quatRightMul (padQuatSpace hn z.1) q.1 = padQuatSpace hn w.1
      rw [← padQuatSpace_rightMul, hq]⟩
  continuous_toFun := ((continuous_hpProj n).comp (hpOneSphereIncl n hn).continuous).quotient_lift _

@[simp] lemma hpOneIncl_mk (n : ℕ) (hn : 1 ≤ n) (z : QuatSphere 1) :
    hpOneIncl n hn (hpProj 1 z) = hpProj n (hpOneSphereIncl n hn z) := rfl

/-- The inclusion `hpOneIncl n hn : ℍℙ¹ ↪ ℍℙ^n` pulls back the degree-4 generator `hpGen n` to `hpGen 1`. -/
theorem hpOneIncl_pullback_hpGen (n : ℕ) (hn : 1 ≤ n) :
    Mod2CapProduct.cohomologyMap (topSSetMap (hpOneIncl n hn)) 4 (hpGen n) = hpGen 1 := by
  symm
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber 1),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n)) :=
    { toFun := fun ⟨b, v⟩ => Bundle.TotalSpace.mk (hpOneIncl n hn b) ⟨padQuatSpace hn v.1, by
        obtain ⟨z, rfl⟩ : ∃ z, hpProj 1 z = b := Quotient.mk_surjective b
        obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff 1 z v.1).mp v.2
        have hmem : padQuatSpace hn v.1 = quatRightMul (hpOneSphereIncl n hn z).1 c := by
          rw [hc, padQuatSpace_rightMul]; rfl
        rw [hmem]; exact rightMul_mem_tautQuatSubmodule n (hpOneSphereIncl n hn z) c⟩
      continuous_toFun := by
        rw [(isInducing_hpTautEmbed n).continuous_iff]
        refine ((hpOneIncl n hn).continuous.comp (continuous_fst.comp (isInducing_hpTautEmbed 1).continuous)).prodMk ?_
        refine (piToQuatSpace (n + 1)).continuous.comp (continuous_pi fun i => ?_)
        by_cases hi : i.1 < 2
        · simp only [dif_pos hi]
          exact (quatProjCLM ⟨i.1, hi⟩).continuous.comp (continuous_snd.comp (isInducing_hpTautEmbed 1).continuous)
        · simp only [dif_neg hi]; exact continuous_const }
  have hfib : ∀ b : QuatProjManifold 1,
      ∃ e : TautQuatLineFiber 1 b ≃ₜ TautQuatLineFiber n (hpOneIncl n hn b),
        (∀ v, φ (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) b v) =
          Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (hpOneIncl n hn b) (e v)) ∧
        (∀ v, v ≠ 0 ↔ e v ≠ 0) := fun b => by
    obtain ⟨z, rfl⟩ : ∃ z, hpProj 1 z = b := Quotient.mk_surjective b
    let fwd : TautQuatLineFiber 1 (hpProj 1 z) → TautQuatLineFiber n (hpOneIncl n hn (hpProj 1 z)) :=
      fun v => (φ (Bundle.TotalSpace.mk (hpProj 1 z) v)).2
    let inv : TautQuatLineFiber n (hpOneIncl n hn (hpProj 1 z)) → TautQuatLineFiber 1 (hpProj 1 z) :=
      fun w => ⟨WithLp.toLp 2 fun i : Fin 2 => w.1 ⟨i.1, by omega⟩, by
        obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n (hpOneSphereIncl n hn z) w.1).mp w.2
        rw [show (WithLp.toLp 2 fun i : Fin 2 => w.1 ⟨i.1, by omega⟩) = quatRightMul z.1 c from
          PiLp.ext fun i => by
            have hci := congrArg (fun u : QuatSpace (n + 1) => u ⟨i.1, by omega⟩) hc
            change w.1 ⟨i.1, by omega⟩ = z.1 i * c; rw [hci]
            change (if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else 0) * c = _; rw [dif_pos i.2]]
        exact rightMul_mem_tautQuatSubmodule 1 z c⟩
    let e : TautQuatLineFiber 1 (hpProj 1 z) ≃ₜ TautQuatLineFiber n (hpOneIncl n hn (hpProj 1 z)) :=
      { toFun := fwd, invFun := inv
        left_inv := fun v => Subtype.ext <| PiLp.ext fun i => by
          change (if h : i.1 < 2 then v.1 ⟨i.1, h⟩ else 0) = v.1 i; rw [dif_pos i.2]
        right_inv := fun w => Subtype.ext <| PiLp.ext fun i => by
          obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n (hpOneSphereIncl n hn z) w.1).mp w.2
          change (if hi : i.1 < 2 then w.1 ⟨i.1, by omega⟩ else 0) = w.1 i
          by_cases hi : i.1 < 2
          · rw [dif_pos hi]
          · rw [dif_neg hi, congrArg (fun u : QuatSpace (n + 1) => u i) hc]
            change 0 = (if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else 0) * c; rw [dif_neg hi, zero_mul]
        continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr <|
          (piToQuatSpace (n + 1)).continuous.comp <| continuous_pi fun i => by
            by_cases hi : i.1 < 2
            · exact ((quatProjCLM ⟨i.1, hi⟩).continuous.comp continuous_subtype_val).congr
                fun v => by change v.1 ⟨i.1, hi⟩ = if h : i.1 < 2 then v.1 ⟨i.1, h⟩ else 0; rw [dif_pos hi]
            · exact continuous_const.congr fun v => by
                change (0 : ℍ) = if h : i.1 < 2 then v.1 ⟨i.1, h⟩ else 0; rw [dif_neg hi]
        continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr <|
          (piToQuatSpace 2).continuous.comp <| continuous_pi fun i =>
            (quatProjCLM ⟨i.1, by omega⟩).continuous.comp continuous_subtype_val }
    have hzero : e 0 = 0 := Subtype.ext <| PiLp.ext fun i => by
      change (if h : i.1 < 2 then (0 : QuatSpace 2) ⟨i.1, h⟩ else 0) = (0 : QuatSpace (n + 1)) i; split_ifs <;> rfl
    exact ⟨e, fun _ => rfl, fun v => ⟨fun hv h0 => hv (e.injective (h0.trans hzero.symm)), fun hv h0 => hv (h0 ▸ hzero)⟩⟩
  exact bundleSWClassGen_pullback (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph (fun v => by simp)
    (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph (fun v => by simp)
    (hpOneIncl n hn) φ (fun _ => rfl) hfib 4

/-- **`hpOneIncl^* : H^d(ℍℙ^n; 𝔽₂) → H^d(ℍℙ¹; 𝔽₂)` is bijective for all `d < 8` (`n ≥ 1`).** -/
theorem hpOneIncl_cohomology_bijective_below_eight (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (hd : d < 8) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap (hpOneIncl n hn)) d) := by
  have h1 : ∀ {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
      (f : V →ₗ[ZMod 2] W) (eV : V ≃ₗ[ZMod 2] ZMod 2) (eW : W ≃ₗ[ZMod 2] ZMod 2) (x : V),
      f x ≠ 0 → Function.Bijective f := fun {V W} _ _ _ _ f eV eW x hfx => by
    have hV : Module.finrank (ZMod 2) V = 1 := by rw [eV.finrank_eq]; exact Module.finrank_self _
    have hW : Module.finrank (ZMod 2) W = 1 := by rw [eW.finrank_eq]; exact Module.finrank_self _
    have : Module.Finite (ZMod 2) V := Module.Finite.equiv eV.symm
    have : Module.Finite (ZMod 2) W := Module.Finite.equiv eW.symm
    have hsurj : Function.Surjective f := fun w => by
      have hne : eW (f x) ≠ 0 := fun h0 => hfx (eW.injective (h0.trans (map_zero eW).symm))
      have h1' : eW (f x) = 1 := by revert hne; generalize eW (f x) = a; fin_cases a; exact fun h => absurd rfl h; exact fun _ => rfl
      refine ⟨eW w • x, eW.injective ?_⟩; rw [map_smul, map_smul, h1', smul_eq_mul, mul_one]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).mpr hsurj, hsurj⟩
  by_cases h0 : d = 0
  · subst h0
    refine h1 _ (hpCohomologyZeroEquiv n) (hpCohomologyZeroEquiv 1)
      (Mod2CapProduct.cohomologyOne (topSSet (QuatProjManifold n))) fun hzero => ?_
    have h := congrArg (hpCohomologyZeroEquiv 1) hzero; rw [map_zero] at h; exact one_ne_zero (show (1 : ZMod 2) = 0 from h)
  · by_cases h4 : d = 4
    · subst h4
      refine h1 _ (hpCohomologyEquivZMod2 n 1 hn) (hpCohomologyEquivZMod2 1 1 le_rfl) (hpGen n) ?_
      rw [hpOneIncl_pullback_hpGen n hn]; exact hpGen_succ_ne_zero 0
    · have := hpCohomology_subsingleton_of_not_mod4_or_gt n d (Or.inl (by omega))
      have := hpCohomology_subsingleton_of_not_mod4_or_gt 1 d (Or.inl (by omega))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Sanity check: `mspinSpectrum` and `hpSmashMSpinSpectrum 2` are connective at `r = -1`,
and `hpOneIncl 2` induces a bijection on `H^4(ℍℙ²; 𝔽₂) → H^4(ℍℙ¹; 𝔽₂)`. -/
theorem mspinSpectrum_sanity :
    Subsingleton (stableHomotopyGroup mspinSpectrum (-1)) ∧
    Subsingleton (stableHomotopyGroup (hpSmashMSpinSpectrum 2) (-1)) ∧
    Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap (hpOneIncl 2 (by omega))) 4) :=
  ⟨mspinSpectrum_connective (-1) (by omega),
   hpSmashMSpinSpectrum_connective 2 (-1) (by omega),
   hpOneIncl_cohomology_bijective_below_eight 2 (by omega) 4 (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
