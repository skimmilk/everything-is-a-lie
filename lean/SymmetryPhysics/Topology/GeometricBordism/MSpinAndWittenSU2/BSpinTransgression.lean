/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.BSpinFibration
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEM2Cohomology

/-!
# Fiber Nullhomotopy, `w₂ = 0`, and Universal `K(ℤ/2, 2)` Classifying Morphism for `BSpin`

Establishes the fundamental degree-1 and degree-2 Serre spectral sequence facts for
`ℝℙ^{D-1} → BSpin(k, N, m) → Gr̃_k(ℝ^N)`:

1. **Fiber nullhomotopy (`bSpin_fiberIncl_pullback_one_eq_zero`):** an explicit polynomial and
   trigonometric homotopy on `I × ℝℙ¹` contracts `ℝℙ¹ ↪ ℝℙ^{D-1} ↪ BSpin(k, N, m)` to a point
   for `k ≥ 2`, `N ≥ k + 2`, forcing `fiberIncl^* = 0` on `H¹(BSpin; 𝔽₂)`.
2. **Vanishing of `H¹`, `w₁`, `w₂` and `d₂(1 ⊗ x) = w₂ ⊗ 1`:** deduces
   `bSpin_H1_subsingleton`, `bSpin_w1_eq_zero`, `bSpin_w2_eq_zero`, and
   `bSpin_d2_x_eq_w2_and_w2_zero` from the five-term Serre exact sequence.
3. **Classifying morphism (`exists_bSpinClassifyingMorph`):** produces a
   `SimplexTrivialFibrationMorph` from `bSpinTrivialFibration` to
   `pathEM1TrivialFibration : W K(ℤ/2, 1) → K(ℤ/2, 2)` pulling `em2FundClass` (`ι₂`) back to `w₂`.
-/

noncomputable section

open CategoryTheory Limits Matrix Opposite Simplicial FiberBundle Topology Metric Set
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators RealInnerProductSpace unitInterval Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology

open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM2
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Explicit Nullhomotopy of `ℝℙ¹ ↪ ℝℙ^{D-1} ↪ BSpin(k, N, m)` -/

private lemma rpOneToFiber_pullback_gen {k m : ℕ} (hk : 2 ≤ k) :
    Mod2CapProduct.cohomologyMap (topSSetMap (rpOneToFiber (m := m) hk)) 1 (rpGen (bSpinFiberDim k m)) = rpGen 1 := by
  let D := bSpinFiberDim k m
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  let p0 : Fin (m + 1) × Finset (Fin k) := (0, ∅)
  let p1 : Fin (m + 1) × Finset (Fin k) := (0, {i0, i1})
  have hp01 : p0 ≠ p1 := fun h => by
    have h2 : (∅ : Finset (Fin k)) = {i0, i1} := congrArg Prod.snd h
    exact Finset.notMem_empty i0 (h2.symm ▸ Finset.mem_insert_self i0 {i1})
  let q0 : Fin (D + 1) := spinorIdxEquiv k m p0; let q1 : Fin (D + 1) := spinorIdxEquiv k m p1
  have hq01 : q0 ≠ q1 := fun h => hp01 ((spinorIdxEquiv k m).injective h)
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin (D + 1)) :=
    { toFun := fun v => v 0 • EuclideanSpace.single q0 1 + v 1 • EuclideanSpace.single q1 1
      map_add' := fun u v => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c u => by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hL_q0 : ∀ v, L v q0 = v 0 := fun v => by simp [L, hq01]
  have hL_q1 : ∀ v, L v q1 = v 1 := fun v => by simp [L, hq01.symm]
  have hL_oth : ∀ v j, j ≠ q0 → j ≠ q1 → L v j = 0 := fun v j h0 h1 => by simp [L, h0, h1]
  have hL_norm : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Finset.sum_eq_add q0 q1 hq01 (fun j _ hj => by simp [hL_oth v j hj.1 hj.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hL_q0, hL_q1]
    nlinarith [norm_nonneg (L v), norm_nonneg v]
  let f := rpOneToFiber (m := m) hk
  have hL_map : ∀ u : SmoothSphere 1, f (rpProj 1 u) =
      rpProj D ⟨L u.1, by rw [mem_sphere_zero_iff_norm, hL_norm]; exact mem_sphere_zero_iff_norm.mp u.2⟩ := fun u => by
    change rpProj D (spinorSphereHomeoSmoothSphere k m (spinLoopGen hk u • spinorVac k m)) = _
    congr 1; apply Subtype.ext; refine PiLp.ext fun j => ?_
    change (spinLoopGen hk u • spinorVac k m).1 ((spinorIdxEquiv k m).symm j) = L u.1 j
    rw [spinLoopGen_smul_vac]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, L]
    have h0 : ((spinorIdxEquiv k m).symm j = p0) ↔ (j = q0) := (spinorIdxEquiv k m).symm_apply_eq
    have h1 : ((spinorIdxEquiv k m).symm j = p1) ↔ (j = q1) := (spinorIdxEquiv k m).symm_apply_eq
    change u.1 0 * (EuclideanSpace.single p0 (1 : ℝ)) ((spinorIdxEquiv k m).symm j) +
        u.1 1 * (EuclideanSpace.single p1 (1 : ℝ)) ((spinorIdxEquiv k m).symm j) =
      u.1 0 * (EuclideanSpace.single q0 (1 : ℝ)) j + u.1 1 * (EuclideanSpace.single q1 (1 : ℝ)) j
    simp only [PiLp.single_apply, h0, h1]
  have hmem : ∀ (p : RealProjManifold 1) (v : TautLineFiber 1 p),
      (realProjHomeomorphGrassmannian D (f p)).1 *ᵥ (L v.1) = L v.1 := fun p v => by
    have hp : ∃ u : SmoothSphere 1, rpProj 1 u = p := Quotient.mk_surjective p
    obtain ⟨u, rfl⟩ := hp
    have hv : (realProjHomeomorphGrassmannian 1 (rpProj 1 u)).1 *ᵥ v.1 = v.1 := v.2
    have hvc : ∃ c : ℝ, v.1 = c • u.1 := ⟨u.1 0 * v.1 0 + u.1 1 * v.1 1, PiLp.ext fun a => by
      have ha := congrFun hv a; change (∑ b : Fin 2, (u.1 a * u.1 b) * v.1 b) = v.1 a at ha
      rw [← ha, Fin.sum_univ_two]; simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
    rcases hvc with ⟨c, hvc⟩; rw [hL_map u, hvc, map_smul]; ext j
    have hu : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [sq] using h
    change ∑ l : Fin (D + 1), (L u.1 j * L u.1 l) * (c * L u.1 l) = c * L u.1 j
    rw [Finset.sum_eq_add q0 q1 hq01 (fun l _ hl => by simp [hL_oth u.1 l hl.1 hl.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hL_q0, hL_q1]
    calc L u.1 j * u.1 0 * (c * u.1 0) + L u.1 j * u.1 1 * (c * u.1 1)
        = c * L u.1 j * (u.1 0 ^ 2 + u.1 1 ^ 2) := by ring
      _ = c * L u.1 j := by rw [hu, mul_one]
  have hinv_mem : ∀ (p : RealProjManifold 1) (w : TautLineFiber D (f p)),
      (realProjHomeomorphGrassmannian 1 p).1 *ᵥ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![w.1 q0, w.1 q1]) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w.1 q0, w.1 q1] := fun p w => by
    have hp : ∃ u : SmoothSphere 1, rpProj 1 u = p := Quotient.mk_surjective p
    obtain ⟨u, rfl⟩ := hp
    let wv : EuclideanSpace ℝ (Fin (D + 1)) := w.1
    have hw : (realProjHomeomorphGrassmannian D (f (rpProj 1 u))).1 *ᵥ wv = wv := w.2
    rw [hL_map u] at hw
    ext a
    fin_cases a
    · have hwa : ∑ l : Fin (D + 1), (L u.1 q0 * L u.1 l) * wv l = wv q0 := congrFun hw q0
      rw [Finset.sum_eq_add q0 q1 hq01 (fun l _ hl => by simp [hL_oth u.1 l hl.1 hl.2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hL_q0, hL_q1] at hwa
      change ∑ b : Fin 2, (u.1 0 * u.1 b) * ![wv q0, wv q1] b = wv q0
      rw [Fin.sum_univ_two]; exact hwa
    · have hwa : ∑ l : Fin (D + 1), (L u.1 q1 * L u.1 l) * wv l = wv q1 := congrFun hw q1
      rw [Finset.sum_eq_add q0 q1 hq01 (fun l _ hl => by simp [hL_oth u.1 l hl.1 hl.2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hL_q0, hL_q1] at hwa
      change ∑ b : Fin 2, (u.1 1 * u.1 b) * ![wv q0, wv q1] b = wv q1
      rw [Fin.sum_univ_two]; exact hwa
  let fibHomeo (p : RealProjManifold 1) : TautLineFiber 1 p ≃ₜ TautLineFiber D (f p) :=
    { toFun := fun v => ⟨L v.1, hmem p v⟩
      invFun := fun w => ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![w.1 q0, w.1 q1], hinv_mem p w⟩
      left_inv := fun v => Subtype.ext (PiLp.ext fun a => by fin_cases a <;> simp [hL_q0, hL_q1])
      right_inv := fun w => Subtype.ext (PiLp.ext fun j => by
        by_cases hj0 : j = q0; · subst hj0; simp [hL_q0]
        by_cases hj1 : j = q1; · subst hj1; simp [hL_q1]
        rw [hL_oth _ j hj0 hj1]
        have hp : ∃ u : SmoothSphere 1, rpProj 1 u = p := Quotient.mk_surjective p
        obtain ⟨u, rfl⟩ := hp; let wv : EuclideanSpace ℝ (Fin (D + 1)) := w.1
        have hw : (realProjHomeomorphGrassmannian D (f (rpProj 1 u))).1 *ᵥ wv = wv := w.2
        rw [hL_map u] at hw; have hwj := congrFun hw j
        change ∑ l : Fin (D + 1), (L u.1 j * L u.1 l) * wv l = wv j at hwj; simpa [hL_oth u.1 j hj0 hj1] using hwj)
      continuous_toFun := (L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun a => by fin_cases a <;> exact (EuclideanSpace.proj _).continuous.comp continuous_subtype_val)).subtype_mk _ }
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 1),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber D)) :=
    ⟨fun q => Bundle.TotalSpace.mk (f q.1) (fibHomeo q.1 q.2), by
      have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 1)
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (D + 1)) (realProjHomeomorphGrassmannian D)).continuous_iff]
      refine (f.continuous.comp hproj).prodMk ?_; rw [(isInducing_tautEmbed 1 (D + 1)).continuous_iff]
      exact ((realProjHomeomorphGrassmannian D).continuous.comp (f.continuous.comp hproj)).prodMk
        (L.continuous_of_finiteDimensional.comp (continuous_snd.comp ((isInducing_tautEmbed 1 2).continuous.comp
          (Pullback.continuous_lift (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 2) (realProjHomeomorphGrassmannian 1)))))⟩
  exact (bundleSWClassGen_pullback (E₁ := TautLineFiber 1) (E₂ := TautLineFiber D)
    (eucEquivFin 1) (eucEquivFin_nonzero 1) (eucEquivFin 1) (eucEquivFin_nonzero 1)
    f φ (fun _ => rfl) (fun p => ⟨fibHomeo p, fun _ => rfl, fun v =>
      ⟨fun hv h0 => hv (Subtype.ext (norm_eq_zero.mp (by
          rw [← hL_norm]; exact (congrArg (fun z : TautLineFiber D (f p) => ‖z.1‖) h0).trans norm_zero))),
       fun h0 hv => h0 (by rw [hv]; exact Subtype.ext (map_zero L))⟩⟩) 1).symm

private lemma bSpinFiberMap_pullback_one_eq_zero {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 2 ≤ N) :
    ∃ F₁ : Stiefel k N, ∀ z : topCohomology (spinStructure k N m).B 1,
      Mod2CapProduct.cohomologyMap (topSSetMap (bSpinFiberMap k N m F₁)) 1 z = 0 := by
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin0_ne_fin1 hk
  let F₀ := famFrame hk hN 0 (smoothSphereBasepoint 1); let F₁ := famFrame hk hN 1 (smoothSphereBasepoint 1)
  have hfam_cont : Continuous (fun p : unitInterval × SmoothSphere 1 => famFrame hk hN p.1 p.2) := by
    refine Continuous.subtype_mk (continuous_matrix fun r j => ?_) _
    have hcos : Continuous (fun p : unitInterval × SmoothSphere 1 => Real.cos ((p.1 : ℝ) * Real.pi / 2)) :=
      Real.continuous_cos.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div_const 2)
    have hsin : Continuous (fun p : unitInterval × SmoothSphere 1 => Real.sin ((p.1 : ℝ) * Real.pi / 2)) :=
      Real.continuous_sin.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div_const 2)
    have hu0 : Continuous (fun p : unitInterval × SmoothSphere 1 => p.2.1 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hu1 : Continuous (fun p : unitInterval × SmoothSphere 1 => p.2.1 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    dsimp only [famFrame]; split_ifs <;> fun_prop
  have hfam_zero : ∀ u, famFrame hk hN 0 u = ((soToOrthogonal k).comp (spinToSO k)) (spinLoopGen hk u) • F₀ := fun u => Subtype.ext <| by
    let g2 := circleToSpinTwo (sphere1ToCircle u)
    have hg2 : (spinToSO 2 g2).1 = !![u.1 0 ^ 2 - u.1 1 ^ 2, -(2 * u.1 0 * u.1 1); 2 * u.1 0 * u.1 1, u.1 0 ^ 2 - u.1 1 ^ 2] :=
      spinToSO_circleToSpinTwo (sphere1ToCircle u)
    have hrng : Set.range (fin2Embed i0 i1 h01) = {i0, i1} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨c, hc⟩ => by fin_cases c <;> [exact Or.inl hc.symm; exact Or.inr hc.symm], fun h => h.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
    have hm := fun x y => spinToSO_spinEmbed_apply_mem (fin2Embed i0 i1 h01) g2 x y
    ext r j; change (famFrame hk hN 0 u).1 r j = (F₀.1 * (spinToSO k (spinLoopGen hk u)).1ᵀ) r j
    rw [Matrix.mul_apply]
    have hF0 : ∀ a : Fin k, F₀.1 r a = if r.1 = a.1 then 1 else 0 := fun a => by
      have hs0 : (smoothSphereBasepoint 1).1 0 = 1 := by simp [smoothSphereBasepoint]
      have hs1 : (smoothSphereBasepoint 1).1 1 = 0 := by simp [smoothSphereBasepoint]
      simp only [F₀, famFrame, Set.Icc.coe_zero, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, one_mul, hs0, hs1]
      split_ifs <;> first | omega | norm_num
    simp_rw [hF0, Matrix.transpose_apply]
    by_cases hrk : r.1 < k
    · rw [Finset.sum_eq_single ⟨r.1, hrk⟩ (fun a _ ha => by rw [if_neg (fun h => ha (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
      change (famFrame hk hN 0 u).1 r j = (spinToSO k (spinEmbed (fin2Embed i0 i1 h01) g2)).1 j ⟨r.1, hrk⟩
      by_cases hj0 : j.1 = 0
      · have hj : j = i0 := Fin.ext hj0; subst hj
        by_cases hr0 : r.1 = 0
        · rw [show (⟨r.1, hrk⟩ : Fin k) = i0 from Fin.ext hr0, show (spinToSO k _).1 i0 i0 = (spinToSO 2 g2).1 0 0 from hm 0 0, hg2]; simp [famFrame, hr0, i0]
        · by_cases hr1 : r.1 = 1
          · rw [show (⟨r.1, hrk⟩ : Fin k) = i1 from Fin.ext hr1, show (spinToSO k _).1 i0 i1 = (spinToSO 2 g2).1 0 1 from hm 0 1, hg2]; simp [famFrame, hr1, i0]
          · rw [spinToSO_spinEmbed_apply_notMem_right _ g2 i0 (by rw [hrng]; simp [Fin.ext_iff, i0, i1, hr0, hr1])]
            simp [famFrame, hr0, hr1, i0, show i0 ≠ ⟨r.1, hrk⟩ from fun h => hr0 (congrArg Fin.val h).symm]
      · by_cases hj1 : j.1 = 1
        · have hj : j = i1 := Fin.ext hj1; subst hj
          by_cases hr0 : r.1 = 0
          · rw [show (⟨r.1, hrk⟩ : Fin k) = i0 from Fin.ext hr0, show (spinToSO k _).1 i1 i0 = (spinToSO 2 g2).1 1 0 from hm 1 0, hg2]; simp [famFrame, hr0, i1]
          · by_cases hr1 : r.1 = 1
            · rw [show (⟨r.1, hrk⟩ : Fin k) = i1 from Fin.ext hr1, show (spinToSO k _).1 i1 i1 = (spinToSO 2 g2).1 1 1 from hm 1 1, hg2]; simp [famFrame, hr1, i1]
            · rw [spinToSO_spinEmbed_apply_notMem_right _ g2 i1 (by rw [hrng]; simp [Fin.ext_iff, i0, i1, hr0, hr1])]
              simp [famFrame, hr0, hr1, i1, show i1 ≠ ⟨r.1, hrk⟩ from fun h => hr1 (congrArg Fin.val h).symm]
        · by_cases hr0 : r.1 = 0
          · rw [show (⟨r.1, hrk⟩ : Fin k) = i0 from Fin.ext hr0]
            have h0 := spinToSO_spinEmbed_apply_notMem_left (fin2Embed i0 i1 h01) g2 (r := j) (by rw [hrng]; simp [Fin.ext_iff, i0, i1, hj0, hj1]) 0
            rw [fin2Embed_zero] at h0; rw [h0]; simp [famFrame, hj0, hj1, hr0, show (0 : ℕ) ≠ j.1 by omega]
          · by_cases hr1 : r.1 = 1
            · rw [show (⟨r.1, hrk⟩ : Fin k) = i1 from Fin.ext hr1]
              have h1 := spinToSO_spinEmbed_apply_notMem_left (fin2Embed i0 i1 h01) g2 (r := j) (by rw [hrng]; simp [Fin.ext_iff, i0, i1, hj0, hj1]) 1
              rw [fin2Embed_one] at h1; rw [h1]; simp [famFrame, hj0, hj1, hr1, show (1 : ℕ) ≠ j.1 by omega]
            · rw [spinToSO_spinEmbed_apply_notMem_right _ g2 j (by rw [hrng]; simp [Fin.ext_iff, i0, i1, hr0, hr1])]
              simp [famFrame, hj0, hj1, Fin.ext_iff, eq_comm]
    · rw [Finset.sum_eq_zero (fun a _ => by rw [if_neg (by omega), zero_mul])]
      simp only [famFrame, Set.Icc.coe_zero, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, one_mul]; split_ifs <;> first | rfl | omega
  let p₀ : (spinStructure k N m).B := Quotient.mk _ ⟨F₀, spinorVac k m⟩
  let Hfun : unitInterval × RealProjManifold 1 → (spinStructure k N m).B := fun p =>
    Quotient.lift (fun u : SmoothSphere 1 => (Quotient.mk _ (⟨famFrame hk hN p.1 u, spinLoopGen hk u • spinorVac k m⟩ :
      PrincipalTotal (SpinGroup k) _ _ N) : (spinStructure k N m).B))
      (fun u₁ u₂ h => by
        rcases rpProj_eq_iff.mp (Quotient.sound h) with rfl | hneg
        · rfl
        · have hFn : famFrame hk hN p.1 u₁ = famFrame hk hN p.1 u₂ := Subtype.ext <| by
            ext r j; rw [hneg]; simp only [famFrame]; have h0 : (-u₂).1 0 = -u₂.1 0 := rfl; have h1 : (-u₂).1 1 = -u₂.1 1 := rfl
            rw [h0, h1]; split_ifs <;> ring
          rw [hFn, hneg, spinLoopGen_neg_smul_vac]
          refine Quotient.sound ⟨-1, principalTotalEquivProd.injective (Prod.ext ?_ rfl)⟩
          change ((soToOrthogonal k).comp (spinToSO k)) (-1) • famFrame hk hN p.1 u₂ = famFrame hk hN p.1 u₂
          rw [MonoidHom.comp_apply, (spinToSO_eq_one_iff (-1 : SpinGroup k)).mpr (Or.inr rfl), map_one, one_smul]) p.2
  have hH_cont : Continuous Hfun := by
    have hq : IsQuotientMap (Prod.map (id : unitInterval → _) (rpProj 1)) :=
      (continuous_id.prodMap (continuous_rpProj 1)).isClosedMap.isQuotientMap
        (continuous_id.prodMap (continuous_rpProj 1)) (Function.Surjective.prodMap Function.surjective_id Quotient.mk_surjective)
    rw [hq.continuous_iff]
    let gH : unitInterval × SmoothSphere 1 → PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N :=
      fun p => ⟨famFrame hk hN p.1 p.2, spinLoopGen hk p.2 • spinorVac k m⟩
    exact continuous_quotient_mk'.comp (principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
      hfam_cont.prodMk (continuous_smul.comp (((continuous_spinLoopGen hk).comp continuous_snd).prodMk continuous_const)))
  let H : ContinuousMap.Homotopy (ContinuousMap.const (RealProjManifold 1) p₀) ((bSpinFiberMap k N m F₁).comp (rpOneToFiber hk)) :=
    { toFun := Hfun, continuous_toFun := hH_cont
      map_zero_left := fun q => by
        obtain ⟨u, rfl⟩ := Quotient.mk_surjective q
        change (Quotient.mk _ ⟨famFrame hk hN 0 u, spinLoopGen hk u • spinorVac k m⟩ : (spinStructure k N m).B) = p₀
        rw [hfam_zero u]; exact Quotient.sound ⟨spinLoopGen hk u, rfl⟩
      map_one_left := fun q => by
        obtain ⟨u, rfl⟩ := Quotient.mk_surjective q
        have hF1 : famFrame hk hN 1 u = F₁ := Subtype.ext <| by
          ext r j; simp only [F₁, famFrame, Set.Icc.coe_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul]
        change (Quotient.mk _ ⟨famFrame hk hN 1 u, spinLoopGen hk u • spinorVac k m⟩ : (spinStructure k N m).B) =
          Quotient.mk _ ⟨F₁, (spinorSphereHomeoSmoothSphere k m).symm (spinorSphereHomeoSmoothSphere k m (spinLoopGen hk u • spinorVac k m))⟩
        rw [hF1, Homeomorph.symm_apply_apply] }
  refine ⟨F₁, fun z => ?_⟩
  have hhom := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) z
  have hconst : Mod2CapProduct.cohomologyMap (topSSetMap (ContinuousMap.const (RealProjManifold 1) p₀)) 1 z = 0 := by
    have hfac := topCohomologyMap_comp_eq_t (f := ⟨fun _ => PUnit.unit, continuous_const⟩) (g := ⟨fun _ => p₀, continuous_const⟩)
      (h := ContinuousMap.const (RealProjManifold 1) p₀) (fun _ => rfl) 1 z
    have hsub : Subsingleton (topCohomology PUnit.{1} 1) := punit_cohomology_pos_subsingleton 0
    rw [← hfac, @Subsingleton.elim _ hsub (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun _ => p₀, continuous_const⟩) 1 z) 0, map_zero]
  have hcomp : Mod2CapProduct.cohomologyMap (topSSetMap (rpOneToFiber (m := m) hk)) 1
      (Mod2CapProduct.cohomologyMap (topSSetMap (bSpinFiberMap k N m F₁)) 1 z) = 0 := by
    rw [topCohomologyMap_comp_eq_t (h := (bSpinFiberMap k N m F₁).comp (rpOneToFiber hk)) (fun _ => rfl) 1 z, ← hhom, hconst]
  have hD1 : 1 ≤ bSpinFiberDim k m := by
    have h4 : 4 ≤ (m + 1) * 2 ^ k := by
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk); nlinarith
    unfold bSpinFiberDim; omega
  let eD := rpCohomologyEquivZMod2 (bSpinFiberDim k m) 1 hD1
  have hz : Mod2CapProduct.cohomologyMap (topSSetMap (bSpinFiberMap k N m F₁)) 1 z =
      eD (Mod2CapProduct.cohomologyMap (topSSetMap (bSpinFiberMap k N m F₁)) 1 z) • rpGen (bSpinFiberDim k m) := by
    have h1 := (eD.symm_apply_apply (Mod2CapProduct.cohomologyMap (topSSetMap (bSpinFiberMap k N m F₁)) 1 z)).symm
    rwa [rpCohomologyEquivZMod2_symm_apply, rpGenPow_one] at h1
  rw [hz, map_smul, rpOneToFiber_pullback_gen hk] at hcomp
  have hgen1 : rpGen 1 ≠ 0 := by rw [← rpGenPow_one]; exact rpGenPow_ne_zero 1 1 le_rfl
  exact eD.injective (((smul_eq_zero.mp hcomp).resolve_right hgen1).trans (map_zero eD).symm)

/-! ### 2. Vanishing of `H¹`, `w₁`, `w₂`, `d₂(x) = w₂`, and Classifying Morphism -/

/-- Oriented Stiefel–Whitney class `w_n(γ_k) ∈ H^n(Gr̃_k(ℝ^N); 𝔽₂)`. -/
def orientedSWClass (k N n : ℕ) : topCohomology (OrientedGrassmannian k N) n :=
  Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) n (bundleSWClass k (TautFiber k N) n)

lemma bSpin_swClass_eq_pullback_oriented (k N m n : ℕ) :
    letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
    bundleSWClass k (spinStructure k N m).tautBundle n =
      Mod2CapProduct.cohomologyMap (topSSetMap (spinToOriented k N m).toFun) n (orientedSWClass k N n) := by
  let _ : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  have h1 : bundleSWClass k (spinStructure k N m).tautBundle n =
      Mod2CapProduct.cohomologyMap (topSSetMap (spinStructure k N m).map) n (bundleSWClass k (TautFiber k N) n) :=
    bundleSWClassGen_pullback (E₁ := (spinStructure k N m).tautBundle) (E₂ := TautFiber k N)
      (eucEquivFin k) (eucEquivFin_nonzero k) (eucEquivFin k) (eucEquivFin_nonzero k)
      (spinStructure k N m).map
      ⟨Bundle.Pullback.lift (spinStructure k N m).map,
        Pullback.continuous_lift (EuclideanSpace ℝ (Fin k)) (TautFiber k N) (spinStructure k N m).map⟩
      (fun _ => rfl) (fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩) n
  rw [h1]
  exact (topCohomologyMap_comp_eq_t (f := (spinToOriented k N m).toFun) (g := orientedGrProj k N)
    (h := (spinStructure k N m).map) (spinToOriented k N m).map_comp n (bundleSWClass k (TautFiber k N) n)).symm

/-- On `BSpin(k, N, m)`, `w₁(γ_Spin) = 0` (`1 ≤ k`, `1 < N - k`). -/
theorem bSpin_w1_eq_zero {k N m : ℕ} (hk : 1 ≤ k) (hN : 1 < N - k) :
    letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
    bundleSWClass k (spinStructure k N m).tautBundle 1 = 0 := by
  let _ : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  rw [bSpin_swClass_eq_pullback_oriented]
  have hw1 : (orientedSWClass k N 1 : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 1) = 0 :=
    orientedGrassmannian_w1_eq_zero hk hN
  rw [hw1]; exact map_zero _

lemma rp_cohomology_finrank_le_one (D q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (topSSet (RealProjManifold D)) q) ∧
      Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology (topSSet (RealProjManifold D)) q) ≤ 1 := by
  by_cases hq : q ≤ D
  · let e := rpCohomologyEquivZMod2 D q hq
    exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self]⟩
  · have : Subsingleton (topCohomology (RealProjManifold D) q) := rpCohomology_subsingleton_of_gt D q (by omega)
    exact ⟨Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) (fun v => ⟨0, Subsingleton.elim _ v⟩),
      by rw [Module.finrank_zero_of_subsingleton]; omega⟩

private lemma bSpin_fiberIncl_pullback_one_eq_zero {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 2 ≤ N) :
    ∃ b₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌,
      ∀ z : topCohomology (spinStructure k N m).B 1,
        Mod2CapProduct.cohomologyMap (fiberIncl (bSpinTrivialFibration k N m (by omega)) b₀) 1 z = 0 := by
  obtain ⟨F₁, hF₁⟩ := bSpinFiberMap_pullback_one_eq_zero (m := m) hk hN
  let b₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ :=
    ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => Quotient.mk _ F₁, continuous_const⟩
  let hLift := exists_stiefelLift_of_stdSimplex (by omega : 1 ≤ k) ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌) b₀)
  let pt0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let F₁' : Stiefel k N := Classical.choose hLift pt0
  have hF₁'_eq : (Quotient.mk _ F₁' : OrientedGrassmannian k N) = Quotient.mk _ F₁ :=
    (Classical.choose_spec hLift pt0).trans (by
      change (((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌)) b₀) pt0 = Quotient.mk _ F₁
      dsimp only [b₀]; rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨A, hA⟩ := Quotient.exact hF₁'_eq; obtain ⟨h, hh⟩ := surjective_spinToSO k A
  let rotRP : C(RealProjManifold (bSpinFiberDim k m), RealProjManifold (bSpinFiberDim k m)) :=
    ⟨Quotient.lift (fun y => rpProj (bSpinFiberDim k m) (spinorSphereHomeoSmoothSphere k m (h⁻¹ • (spinorSphereHomeoSmoothSphere k m).symm y)))
      (fun y₁ y₂ hrel => by
        rcases rpProj_eq_iff.mp (Quotient.sound hrel) with rfl | hneg
        · rfl
        · have hcomm : h⁻¹ • ((-1 : SpinGroup k) • (spinorSphereHomeoSmoothSphere k m).symm y₂) =
              (-1 : SpinGroup k) • (h⁻¹ • (spinorSphereHomeoSmoothSphere k m).symm y₂) := by
            rw [← mul_smul, ← mul_smul]; congr 1
            exact Subtype.ext (Subtype.ext (by change h⁻¹.1.1 * (-1) = (-1) * h⁻¹.1.1; simp))
          rw [hneg, spinorSphereHomeoSmoothSphere_symm_neg, hcomm, spinorSphereHomeoSmoothSphere_neg_smul, rpProj_neg]),
     ((continuous_rpProj _).comp ((spinorSphereHomeoSmoothSphere k m).continuous.comp
       (continuous_smul.comp (continuous_const.prodMk (spinorSphereHomeoSmoothSphere k m).symm.continuous)))).quotient_lift _⟩
  have hfac : fiberIncl (bSpinTrivialFibration k N m (by omega)) b₀ =
      topSSetMap ((bSpinFiberMap k N m F₁).comp rotRP) := by
    refine CategoryTheory.NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun s => ?_)
    apply ((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q).injective; ext u
    let yq := ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q s) u
    obtain ⟨y, hy⟩ := Quotient.mk_surjective yq
    have hF1_eq : ∀ w : stdSimplex ℝ (Fin 1), (Classical.choose hLift) w = F₁' := fun w =>
      congrArg (fun t : stdSimplex ℝ (Fin 1) => (Classical.choose hLift) t)
        (Subtype.ext (funext fun i : Fin 1 => by fin_cases i; simpa [pt0, Fin.sum_univ_one] using w.2.2))
    change bSpinFiberMap k N m ((Classical.choose hLift) _) yq = bSpinFiberMap k N m F₁ (rotRP yq)
    rw [hF1_eq, ← hy]
    change (Quotient.mk _ (⟨F₁', (spinorSphereHomeoSmoothSphere k m).symm y⟩ : PrincipalTotal (SpinGroup k) _ _ N) : (spinStructure k N m).B) =
      Quotient.mk _ ⟨F₁, (spinorSphereHomeoSmoothSphere k m).symm (spinorSphereHomeoSmoothSphere k m (h⁻¹ • (spinorSphereHomeoSmoothSphere k m).symm y))⟩
    rw [Homeomorph.symm_apply_apply]
    refine Quotient.sound ⟨h, principalTotalEquivProd.injective (Prod.ext ?_ (by
      change h • (h⁻¹ • (spinorSphereHomeoSmoothSphere k m).symm y) = (spinorSphereHomeoSmoothSphere k m).symm y
      exact smul_inv_smul h _))⟩
    change soToOrthogonal k (spinToSO k h) • F₁ = F₁'; rw [hh]; exact hA
  exact ⟨b₀, fun z => by
    rw [hfac, ← topCohomologyMap_comp_eq_t (f := rotRP) (g := bSpinFiberMap k N m F₁)
      (h := (bSpinFiberMap k N m F₁).comp rotRP) (fun _ => rfl) 1 z, hF₁ z, map_zero]⟩

private lemma evalBasepointTensor_inj_of_connected {B F : SSet.{0}} (b₀ : B _⦋0⦌) (q : ℕ)
    (hB0 : ∀ x : Mod2CapProduct.Cohomology B 0, ∃ c : ZMod 2, x = c • SimplicialSerre.cohomologyOne B) :
    Function.Injective (evalBasepointTensor (F := F) b₀ q) := by
  have hrep : ∀ t : Mod2CapProduct.Cohomology B 0 ⊗[ZMod 2] Mod2CapProduct.Cohomology F q,
      ∃ v : Mod2CapProduct.Cohomology F q, t = SimplicialSerre.cohomologyOne B ⊗ₜ v := fun t =>
    TensorProduct.induction_on t ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
      (fun x v => by rcases hB0 x with ⟨c, rfl⟩; exact ⟨c • v, by rw [TensorProduct.smul_tmul]⟩)
      (fun _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ + v₂, by rw [TensorProduct.tmul_add, h₁, h₂]⟩)
  have hev1 : evalAtBasepoint b₀ (SimplicialSerre.cohomologyOne B) = 1 := rfl
  rw [injective_iff_map_eq_zero]; intro t ht; obtain ⟨v, rfl⟩ := hrep t
  have hv : v = 0 := by simpa [evalBasepointTensor, hev1] using ht
  rw [hv, TensorProduct.tmul_zero]

/-- `H^1(BSpin(k, N, m); 𝔽₂) = 0` for `2 ≤ k`, `k + 3 ≤ N`. -/
theorem bSpin_H1_subsingleton {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 3 ≤ N) :
    Subsingleton (topCohomology (spinStructure k N m).B 1) := by
  let T := bSpinTrivialFibration k N m (by omega : 1 ≤ k)
  let p := topSSetMap (spinToOriented k N m).toFun
  have hF0 := rp_cohomology_finrank_le_one (bSpinFiberDim k m) 0; have := hF0.1
  have hF1 := rp_cohomology_finrank_le_one (bSpinFiberDim k m) 1; have := hF1.1
  obtain ⟨b₀, hb₀⟩ := bSpin_fiberIncl_pullback_one_eq_zero (m := m) hk (by omega : k + 2 ≤ N)
  have hB0 : ∀ x : topCohomology (OrientedGrassmannian k N) 0, ∃ c : ZMod 2, x = c • SimplicialSerre.cohomologyOne _ := fun x => by
    obtain ⟨c, hc⟩ := (orientedGrassmannian_cohomology_zero_bijective k N (by omega)).2 x; exact ⟨c, hc.symm⟩
  have hfib0 : ∀ y : (serreDGA p).Cohomology 1, (serreDGA p).fiberEdge 1 y = 0 := fun y => by
    have h1 := serreFiberEdge_eq_cohomologyMap T b₀ 1 hF1.2 (serreDGACohomologyEquiv p 1 y)
    rw [LinearEquiv.symm_apply_apply, hb₀] at h1
    exact ((serreDGA p).pageCast 2 rfl (Nat.zero_add 1).symm).injective
      ((serreE2Equiv T 0 1 hF1.2).injective (evalBasepointTensor_inj_of_connected b₀ 1 hB0 (h1.trans (map_zero _).symm) |>.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  have hB1 : Subsingleton (topCohomology (OrientedGrassmannian k N) 1) := by
    have hsubP : Subsingleton (orientedSWPolyDeg k 1) := ⟨fun P Q => Subtype.ext (by
      ext d; have hd0 : ∀ R : orientedSWPolyDeg k 1, MvPolynomial.coeff d R.1 = 0 := fun R => by
        by_contra hc; have hdeg : ∑ j : Fin (k - 1), (j.1 + 2) * d j = 1 := R.2 d (MvPolynomial.mem_support_iff.mpr hc)
        have hpos : d ≠ 0 := fun h0 => by subst h0; simp at hdeg
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hpos
        have hle := Finset.single_le_sum (f := fun i : Fin (k - 1) => (i.1 + 2) * d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h1 : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj); nlinarith
      rw [hd0 P, hd0 Q])⟩
    exact @Equiv.subsingleton _ _ (LinearEquiv.ofBijective _ (orientedGrassmannian_swPoly_bijective (by omega : 1 ≤ k) (by omega : 1 < N - k - 1))).symm.toEquiv hsubP
  have hE10 : Subsingleton ((serreDGA p).Page 2 1 1) := by
    have hTsub : Subsingleton (topCohomology (OrientedGrassmannian k N) 1 ⊗[ZMod 2] topCohomology (RealProjManifold (bSpinFiberDim k m)) 0) :=
      ⟨fun a b => by
        have hz : ∀ t : topCohomology (OrientedGrassmannian k N) 1 ⊗[ZMod 2] topCohomology (RealProjManifold (bSpinFiberDim k m)) 0, t = 0 :=
          fun t => TensorProduct.induction_on t rfl (fun x _ => by rw [@Subsingleton.elim _ hB1 x 0, TensorProduct.zero_tmul]) (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [hz a, hz b]⟩
    exact @Equiv.subsingleton _ _ (serreE2Equiv T 1 0 hF0.2).toEquiv hTsub
  refine (serreDGACohomologyEquiv p 1).toEquiv.subsingleton_congr.mp ⟨fun y₁ y₂ => ?_⟩
  have hz : ∀ y : (serreDGA p).Cohomology 1, y = 0 := fun y => by
    rcases ((serreDGA p).range_baseEdge_one_eq_ker_fiberEdge_one.symm ▸ LinearMap.mem_ker.mpr (hfib0 y)) with ⟨w, hw⟩
    rw [← hw, @Subsingleton.elim _ hE10 w 0, map_zero]
  rw [hz y₁, hz y₂]

/-- **`d₂(1 ⊗ x) = w₂ ⊗ 1` and `π^*(w₂) = 0`** for `2 ≤ k`, `k + 4 ≤ N`. -/
theorem bSpin_d2_x_eq_w2_and_w2_zero {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    let T := bSpinTrivialFibration k N m (by omega : 1 ≤ k)
    let p := topSSetMap (spinToOriented k N m).toFun
    letI := (rp_cohomology_finrank_le_one (bSpinFiberDim k m) 0).1
    letI := (rp_cohomology_finrank_le_one (bSpinFiberDim k m) 1).1
    (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one _ 1).2).symm
      (SimplicialSerre.cohomologyOne _ ⊗ₜ[ZMod 2] rpGen (bSpinFiberDim k m))) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one _ 0).2).symm
        (orientedSWClass k N 2 ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _) ∧
    Mod2CapProduct.cohomologyMap p 2 (orientedSWClass k N 2) = 0 := by
  let T := bSpinTrivialFibration k N m (by omega : 1 ≤ k)
  let p := topSSetMap (spinToOriented k N m).toFun
  have hF0 := rp_cohomology_finrank_le_one (bSpinFiberDim k m) 0; have := hF0.1
  have hF1 := rp_cohomology_finrank_le_one (bSpinFiberDim k m) 1; have := hF1.1
  have : Subsingleton (topCohomology (spinStructure k N m).B 1) := bSpin_H1_subsingleton hk (by omega)
  obtain ⟨hd2_inj, hd2_kill⟩ := serre_d2_injective_kills_H2 T hF0.2
  have hD1 : 1 ≤ bSpinFiberDim k m := by
    have h4 : 4 ≤ (m + 1) * 2 ^ k := by
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk); nlinarith
    unfold bSpinFiberDim; omega
  have hx_ne : (SimplicialSerre.cohomologyOne (topSSet (OrientedGrassmannian k N)) ⊗ₜ[ZMod 2] rpGen (bSpinFiberDim k m)) ≠ 0 := fun h0 => by
    let b₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ :=
      ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌)).symm
        ⟨fun _ => Quotient.mk _ (famFrame hk (by omega) 0 (smoothSphereBasepoint 1)), continuous_const⟩
    have h1 := congrArg (evalBasepointTensor b₀ 1) h0
    have hev1 : evalAtBasepoint b₀ (SimplicialSerre.cohomologyOne (topSSet (OrientedGrassmannian k N))) = 1 := rfl
    have hgen : rpGen (bSpinFiberDim k m) ≠ 0 := by rw [← rpGenPow_one]; exact rpGenPow_ne_zero (bSpinFiberDim k m) 1 hD1
    exact hgen (by simpa [evalBasepointTensor, hev1] using h1)
  have hd2_ne : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 hF1.2).symm (SimplicialSerre.cohomologyOne _ ⊗ₜ rpGen (bSpinFiberDim k m))) ≠ 0 :=
    fun h0 => hx_ne ((serreE2Equiv T 0 1 hF1.2).symm.injective (hd2_inj (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  let w2B : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 2 := orientedSWClass k N 2
  have hB2_span : ∀ y : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 2, ∃ c : ZMod 2, y = c • w2B := fun y => by
    obtain ⟨P, rfl⟩ := (orientedGrassmannian_swPoly_bijective (by omega : 1 ≤ k) (by omega : 2 < N - k - 1)).2 y
    let e0 : Fin (k - 1) := ⟨0, by omega⟩; let c0 : ZMod 2 := MvPolynomial.coeff (Finsupp.single e0 1) P.1
    have hP : P.1 = c0 • MvPolynomial.X e0 := by
      ext d; rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X]
      by_cases hd : d = Finsupp.single e0 1
      · subst hd; simp [c0]
      · rw [if_neg (Ne.symm hd), mul_zero]; by_contra hc
        have hdeg : ∑ i : Fin (k - 1), (i.1 + 2) * d i = 2 := P.2 d (MvPolynomial.mem_support_iff.mpr hc)
        have hne0 : d ≠ 0 := fun h0 => by subst h0; simp at hdeg
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
        have hj1 : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hle := Finset.single_le_sum (f := fun i : Fin (k - 1) => (i.1 + 2) * d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hj0 : j = e0 := Fin.ext (by change j.1 = 0; nlinarith)
        have hdj : d e0 = 1 := by subst hj0; nlinarith
        have hoth : ∀ i : Fin (k - 1), i ≠ e0 → d i = 0 := fun i hi => by
          by_contra hi0; have hi1 : 1 ≤ d i := Nat.pos_of_ne_zero hi0
          have hsum2 : (e0.1 + 2) * d e0 + (i.1 + 2) * d i ≤ ∑ j : Fin (k - 1), (j.1 + 2) * d j :=
            Finset.add_le_sum (f := fun j : Fin (k - 1) => (j.1 + 2) * d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _) (Finset.mem_univ _) hi.symm
          have : 1 ≤ i.1 := by by_contra h; exact hi (Fin.ext (by change i.1 = 0; omega))
          nlinarith
        exact hd (Finsupp.ext fun i => by
          by_cases hi : i = e0
          · subst hi; simp [hdj]
          · rw [hoth i hi, Finsupp.single_eq_of_ne hi])
    refine ⟨c0, ?_⟩
    have hX2 : orientedSWPolyMapDeg k N 2 ⟨MvPolynomial.X e0, fun d hd => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hd; subst hd
        rw [Finset.sum_eq_single e0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp [e0]⟩ =
        w2B := by
      have hring : orientedSWRingMap k N (MvPolynomial.X e0) =
          topToRing (OrientedGrassmannian k N) 2 (orientedSWClass k N 2) := by
        simp only [orientedSWRingMap, MvPolynomial.aeval_X, e0, orientedSWClass, topToRing_pullback]
      change (topCohomologyEquivSingular (OrientedGrassmannian k N) 2).symm (orientedSWRingMap k N (MvPolynomial.X e0) 2) =
        orientedSWClass k N 2
      rw [hring, topToRing_apply, DirectSum.of_eq_same, LinearEquiv.symm_apply_apply]
    rw [← hX2]; change orientedSWPolyMapDeg k N 2 P = c0 • orientedSWPolyMapDeg k N 2 ⟨MvPolynomial.X e0, _⟩
    rw [← map_smul]; congr 1; exact Subtype.ext hP
  have hE20_span : ∀ z : (serreDGA p).Page 2 2 2, ∃ c : ZMod 2,
      z = c • (serreE2Equiv T 2 0 hF0.2).symm (w2B ⊗ₜ SimplicialSerre.cohomologyOne _) := fun z => by
    obtain ⟨t, rfl⟩ := (serreE2Equiv T 2 0 hF0.2).symm.surjective z
    have hF0_span : ∀ u : Mod2CapProduct.Cohomology (topSSet (RealProjManifold (bSpinFiberDim k m))) 0,
        ∃ c : ZMod 2, u = c • SimplicialSerre.cohomologyOne _ := fun u =>
      ⟨rpCohomologyEquivZMod2 (bSpinFiberDim k m) 0 (Nat.zero_le _) u,
        ((rpCohomologyEquivZMod2 (bSpinFiberDim k m) 0 (Nat.zero_le _)).symm_apply_apply u).symm⟩
    let gen20 : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 2 ⊗[ZMod 2]
        Mod2CapProduct.Cohomology (topSSet (RealProjManifold (bSpinFiberDim k m))) 0 :=
      w2B ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne (topSSet (RealProjManifold (bSpinFiberDim k m)))
    have ht : ∃ c : ZMod 2, t = c • gen20 :=
      TensorProduct.induction_on t ⟨0, (zero_smul (ZMod 2) gen20).symm⟩
        (fun x u => by rcases hB2_span x with ⟨cx, rfl⟩; rcases hF0_span u with ⟨cu, rfl⟩
                       exact ⟨cx * cu, by show (cx • w2B) ⊗ₜ[ZMod 2] (cu • SimplicialSerre.cohomologyOne _) = (cx * cu) • gen20
                                          rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]⟩)
        (fun _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [add_smul, h₁, h₂]⟩)
    rcases ht with ⟨c, rfl⟩; exact ⟨c, map_smul _ c _⟩
  rcases hE20_span ((serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 hF1.2).symm (SimplicialSerre.cohomologyOne _ ⊗ₜ rpGen (bSpinFiberDim k m)))) with ⟨c, hc⟩
  have hc1 : c = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) c |>.resolve_left fun h0 => hd2_ne (by rw [hc, h0, zero_smul])
  rw [hc1, one_smul] at hc; exact ⟨hc, hd2_kill _ _ hc⟩

/-- On `BSpin(k, N, m)`, `w₂(γ_Spin) = 0` (`2 ≤ k`, `k + 4 ≤ N`). -/
theorem bSpin_w2_eq_zero {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
    bundleSWClass k (spinStructure k N m).tautBundle 2 = 0 := by
  let _ : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  rw [bSpin_swClass_eq_pullback_oriented]; exact (bSpin_d2_x_eq_w2_and_w2_zero hk hN).2

/-- Universal classifying fibration morphism `(BSpin → Gr̃_k(ℝ^N)) ⟶ (W K(ℤ/2, 1) → K(ℤ/2, 2))`
pulling `em2FundClass` (`ι₂`) back to `w₂` (`2 ≤ k`, `k + 4 ≤ N`). -/
theorem exists_bSpinClassifyingMorph {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    ∃ M : SimplexTrivialFibrationMorph (bSpinTrivialFibration k N m (by omega : 1 ≤ k)) pathEM1TrivialFibration,
      Mod2CapProduct.cohomologyMap M.fB 2 em2FundClass = orientedSWClass k N 2 := by
  let w2B : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 2 := orientedSWClass k N 2
  obtain ⟨α₂, hα₂⟩ := Quotient.exists_rep w2B
  have hα₂' : Mod2CapProduct.cohomologyMk (topSSet (orientedStructure k N).B) 2 α₂ = w2B := hα₂
  have hp0 : Mod2CapProduct.cohomologyMap (topSSetMap (spinToOriented k N m).toFun) 2
      (Mod2CapProduct.cohomologyMk (topSSet (orientedStructure k N).B) 2 α₂) = 0 := by
    rw [hα₂']; exact (bSpin_d2_x_eq_w2_and_w2_zero hk hN).2
  rw [Mod2CapProduct.cohomologyMap_mk] at hp0
  rcases (Submodule.Quotient.mk_eq_zero _).mp hp0 with ⟨β, hβ⟩
  have hβ' : Mod2CapProduct.coboundary (topSSet (spinStructure k N m).B) 1 β =
      Mod2CapProduct.cochainMap (topSSetMap (spinToOriented k N m).toFun) 2 α₂.1 := congrArg Subtype.val hβ
  exact ⟨fibrationMorphOfCoboundary (bSpinTrivialFibration k N m (by omega)) α₂ β hβ',
    (fibrationMorphOfCoboundary_pullback_em2FundClass _ α₂ β hβ').trans hα₂'⟩

/-- Concrete non-vacuous sanity check: on `BSpin(2, 6, 0)`, `H¹ = 0`, `w₁ = 0`, and `w₂ = 0`. -/
theorem bSpinTransgression_sanity :
    Subsingleton (topCohomology (spinStructure 2 6 0).B 1) ∧
    (letI : CompactSpace (spinStructure 2 6 0).B := instCompactSpacePrincipalClassifyingSpace;
      bundleSWClass 2 (spinStructure 2 6 0).tautBundle 1 = 0 ∧
      bundleSWClass 2 (spinStructure 2 6 0).tautBundle 2 = 0) :=
  ⟨bSpin_H1_subsingleton le_rfl (by omega),
   bSpin_w1_eq_zero (by omega) (by omega),
   bSpin_w2_eq_zero le_rfl (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
