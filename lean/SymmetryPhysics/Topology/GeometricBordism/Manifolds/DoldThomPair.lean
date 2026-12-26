/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DoldBundlePullbacks

/-!
# Relative Thom-Pair Isomorphism for Dold Manifolds

Proves that the disk-bundle collapse map
`doldDiskMap : (D(DoldTautFiber m n), S(DoldTautFiber m n)) → (P(m, n + 1), doldBaseSet m (n + 1))`
induces an `𝔽₂`-linear isomorphism in relative mod-2 cohomology:

1. `doldDiskMap_bijOn_lt_one`: `doldDiskMap` maps `{‖w‖ < 1}` bijectively onto `{|w_0| < 1}`.
2. `doldDiskCollar_bij` and `doldBaseCollar_bij`: radial collar deformation retractions on
   `(D(E_{m, n}), S(E_{m, n}))` and `(P(m, n + 1), doldBaseSet m (n + 1))`.
3. `doldQuotRelEquiv` and `doldPairRelEquiv`: excision yields
   `H^k(P(m, n + 1), doldBaseSet; 𝔽₂) ≃ₗ H^k(E_{m, n}, E_{m, n} \ 0; 𝔽₂)`,
   commuting with relative Steenrod squares (`doldPairRelEquiv_relSq`).
-/

noncomputable section

open Metric Set Function Topology FiberBundle CategoryTheory Opposite Simplicial
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.Dold

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Open Disk Bijection and Radial Collar Equivalences -/

lemma doldDiskMap_bijOn_lt_one (m n : ℕ) :
    Set.BijOn (doldDiskMap m n)
      ({d | ‖d.1.2‖ < 1} : Set (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)))
      ({p | doldNorm0 m n p < 1} : Set (DoldManifold m (n + 1))) := by
  refine ⟨fun d hd => by change doldNorm0 m n (doldDiskMap m n d) < 1; rwa [doldDiskMap_norm0], ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    obtain ⟨⟨p₁, w₁⟩, hle₁⟩ := d₁; obtain ⟨⟨p₂, w₂⟩, hle₂⟩ := d₂
    obtain ⟨⟨x₁, q₁⟩, rfl⟩ : ∃ xp, doldProj m n xp = p₁ := Quotient.mk_surjective p₁
    obtain ⟨⟨x₂, q₂⟩, rfl⟩ : ∃ xp, doldProj m n xp = p₂ := Quotient.mk_surjective p₂
    obtain ⟨z₁, rfl⟩ : ∃ z, cpProj n z = q₁ := Quotient.mk_surjective q₁
    obtain ⟨z₂, rfl⟩ : ∃ z, cpProj n z = q₂ := Quotient.mk_surjective q₂
    obtain ⟨v₁, hv₁, hvw₁⟩ := w₁.2; obtain ⟨c₁, hc₁⟩ := (mem_tautComplexSubmodule_iff n z₁ v₁).mp hv₁
    obtain ⟨v₂, hv₂, hvw₂⟩ := w₂.2; obtain ⟨c₂, hc₂⟩ := (mem_tautComplexSubmodule_iff n z₂ v₂).mp hv₂
    have hw₁ : w₁.1 = doldTautVecLin m n x₁ (c₁ • z₁.1) := by rw [← hc₁]; exact hvw₁.symm
    have hw₂ : w₂.1 = doldTautVecLin m n x₂ (c₂ • z₂.1) := by rw [← hc₂]; exact hvw₂.symm
    have hn₁ : ‖c₁‖ < 1 := by
      have : ‖w₁.1‖ < 1 := hd₁
      rwa [hw₁, (doldTautVecLin m n x₁).norm_map, norm_smul, norm_eq_of_mem_sphere z₁, mul_one] at this
    have hn₂ : ‖c₂‖ < 1 := by
      have : ‖w₂.1‖ < 1 := hd₂
      rwa [hw₂, (doldTautVecLin m n x₂).norm_map, norm_smul, norm_eq_of_mem_sphere z₂, mul_one] at this
    rw [doldDiskMap_apply_eq m n x₁ z₁ c₁ hn₁.le _ rfl hw₁,
      doldDiskMap_apply_eq m n x₂ z₂ c₂ hn₂.le _ rfl hw₂] at heq
    have hsq_ne : ((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg c₁])).ne'
    rcases doldProj_eq_iff.mp heq with hpos | hneg
    · have hx : x₁ = x₂ := congrArg Prod.fst hpos; subst hx
      obtain ⟨u, hu⟩ := cpProj_eq_iff.mp (congrArg Prod.snd hpos)
      have h0 : (u : ℂ) * star c₁ = star c₂ := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) hu
      have hcn : ‖c₁‖ = ‖c₂‖ := by have := congrArg norm h0; rwa [norm_mul, Circle.norm_coe, one_mul, norm_star, norm_star] at this
      have hz_eq : (u : ℂ) • z₁.1 = z₂.1 := PiLp.ext fun j => by
        have hj := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v j.succ) hu
        change (u : ℂ) * (((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
          ((Real.sqrt (1 - ‖c₂‖ ^ 2) : ℝ) : ℂ) * z₂.1 j at hj
        rw [← hcn, show (u : ℂ) * (((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
          ((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * ((u : ℂ) * z₁.1 j) by ring] at hj
        exact mul_left_cancel₀ hsq_ne hj
      have hpq : doldProj m n (x₁, cpProj n z₁) = doldProj m n (x₁, cpProj n z₂) :=
        congrArg (fun r => doldProj m n (x₁, r)) (cpProj_eq_iff.mpr ⟨u, hz_eq⟩)
      have hweq : w₁.1 = w₂.1 := by
        rw [hw₁, hw₂]; congr 1
        have hc2 : c₂ = star (u : ℂ) * c₁ := by have := congrArg star h0; simpa [star_mul, mul_comm] using this.symm
        rw [hc2, ← hz_eq, smul_smul, show star (u : ℂ) * c₁ * (u : ℂ) = (star (u : ℂ) * (u : ℂ)) * c₁ by ring,
          circle_star_mul, one_mul]
      exact Subtype.ext (Bundle.TotalSpace.ext hpq ((Subtype.heq_iff_coe_eq fun _ => by dsimp only; rw [hpq]).mpr hweq))
    · have hx : x₁ = -x₂ := congrArg Prod.fst hneg; subst hx
      obtain ⟨u, hu⟩ := cpProj_eq_iff.mp (congrArg Prod.snd hneg)
      have h0 : (u : ℂ) * star c₁ = c₂ := by
        have h := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) hu
        simpa [complexSphereConj, complexConsDold] using h
      have hcn : ‖c₁‖ = ‖c₂‖ := by have := congrArg norm h0; rwa [norm_mul, Circle.norm_coe, one_mul, norm_star] at this
      have hz_eq : (u : ℂ) • z₁.1 = (complexSphereConj n z₂).1 := PiLp.ext fun j => by
        have hj := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v j.succ) hu
        change (u : ℂ) * (((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
          star (((Real.sqrt (1 - ‖c₂‖ ^ 2) : ℝ) : ℂ) * z₂.1 j) at hj
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def, mul_comm (star (z₂.1 j)), ← hcn,
          show (u : ℂ) * (((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
            ((Real.sqrt (1 - ‖c₁‖ ^ 2) : ℝ) : ℂ) * ((u : ℂ) * z₁.1 j) by ring] at hj
        exact mul_left_cancel₀ hsq_ne hj
      have hpq : doldProj m n (-x₂, cpProj n z₁) = doldProj m n (x₂, cpProj n z₂) :=
        doldProj_eq_iff.mpr (Or.inr (Prod.ext rfl (cpProj_eq_iff.mpr ⟨u, hz_eq⟩)))
      have hweq : w₁.1 = w₂.1 := by
        rw [hw₁, hw₂, ← doldTautVecLin_neg_conj m n x₂]; congr 1
        have hc2 : star c₂ = star (u : ℂ) * c₁ := by have := congrArg star h0; simpa [star_mul, mul_comm] using this.symm
        apply PiLp.ext; intro b; simp only [complexVecConj_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
        have hzb : star (z₂.1 b) = (u : ℂ) * z₁.1 b :=
          (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v b) hz_eq).symm
        rw [hc2, hzb]
        calc c₁ * z₁.1 b = (star (u : ℂ) * (u : ℂ)) * (c₁ * z₁.1 b) := by rw [circle_star_mul, one_mul]
          _ = (u : ℂ) * z₁.1 b * (star (u : ℂ) * c₁) := by ring
      exact Subtype.ext (Bundle.TotalSpace.ext hpq ((Subtype.heq_iff_coe_eq fun _ => by dsimp only; rw [hpq]).mpr hweq))
  · intro p hp
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m (n + 1) xp = p := Quotient.mk_surjective p
    obtain ⟨w, rfl⟩ : ∃ w, cpProj (n + 1) w = q := Quotient.mk_surjective q
    let w' : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 fun j => w.1 j.succ
    have hsplit : ‖w.1 0‖ ^ 2 + ‖w'‖ ^ 2 = 1 := by
      have h1 := norm_sq_complexConsDold (w.1 0) w'
      have hcons : complexConsDold (w.1 0) w' = w.1 := PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k
      rw [hcons, norm_eq_of_mem_sphere w] at h1; linarith
    have hw0_lt : ‖w.1 0‖ < 1 := hp
    have hw'_pos : 0 < ‖w'‖ := by
      by_contra hle; push Not at hle
      have hw'0 : ‖w'‖ = 0 := le_antisymm hle (norm_nonneg w')
      rw [hw'0, zero_pow two_ne_zero, add_zero] at hsplit; nlinarith [norm_nonneg (w.1 0)]
    let z : ComplexSphere n := ⟨((‖w'‖⁻¹ : ℝ) : ℂ) • w', by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hw'_pos.le), inv_mul_cancel₀ hw'_pos.ne']⟩
    let c : ℂ := star (w.1 0)
    have hc_lt : ‖c‖ < 1 := by rwa [norm_star]
    let d : DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) :=
      ⟨Bundle.TotalSpace.mk (doldProj m n (x, cpProj n z))
        ⟨doldTautVecLin m n x (c • z.1), ⟨c • z.1, smul_mem_tautComplexSubmodule n z c, rfl⟩⟩, by
        change ‖doldTautVecLin m n x (c • z.1)‖ ≤ 1
        rw [(doldTautVecLin m n x).norm_map, norm_smul, norm_eq_of_mem_sphere z, mul_one]; exact hc_lt.le⟩
    refine ⟨d, by change ‖doldTautVecLin m n x (c • z.1)‖ < 1
                  rwa [(doldTautVecLin m n x).norm_map, norm_smul, norm_eq_of_mem_sphere z, mul_one], ?_⟩
    rw [doldDiskMap_apply_eq m n x z c hc_lt.le d rfl rfl]
    refine congrArg (fun r => doldProj m (n + 1) (x, r)) ?_
    refine cpProj_eq_iff.mpr ⟨1, PiLp.ext fun k => ?_⟩
    rw [Circle.coe_one, one_smul]
    refine Fin.cases (by change star (star (w.1 0)) = w.1 0; exact star_star _) (fun j => ?_) k
    have hsqrt : Real.sqrt (1 - ‖c‖ ^ 2) = ‖w'‖ := by
      rw [norm_star, show 1 - ‖w.1 0‖ ^ 2 = ‖w'‖ ^ 2 by linarith, Real.sqrt_sq hw'_pos.le]
    change ((Real.sqrt (1 - ‖c‖ ^ 2) : ℝ) : ℂ) * (((‖w'‖⁻¹ : ℝ) : ℂ) * w' j) = w.1 j.succ
    rw [hsqrt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hw'_pos.ne', Complex.ofReal_one, one_mul]

private lemma doldDiskCollar_bij (m n k : ℕ) :
    Function.Bijective (topRelCohomologyMap (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)))
      (A := diskSphereSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))
      (B := ({d | (1 / 2 : ℝ) < ‖d.1.2‖} : Set (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))))
      (fun d hd => by change (1 / 2 : ℝ) < ‖d.1.2‖; change ‖d.1.2‖ = 1 at hd; linarith) k) := by
  let F := EuclideanSpace ℝ (Fin 2); let E := DoldTautFiber m n
  let UD : Set (DiskBundle F E) := {d | (1 / 2 : ℝ) < ‖d.1.2‖}
  have hSph_UD : Set.MapsTo (ContinuousMap.id (DiskBundle F E)) (diskSphereSet F E) UD := fun d hd => by
    change (1 / 2 : ℝ) < ‖d.1.2‖; change ‖d.1.2‖ = 1 at hd; linarith
  let hD_fn : unitInterval × DiskBundle F E → DiskBundle F E := fun sd =>
    ⟨Bundle.TotalSpace.mk' F sd.2.1.1 (((1 - (sd.1 : ℝ)) + (sd.1 : ℝ) * (1 / max (1 / 2) ‖sd.2.1.2‖)) • sd.2.1.2), by
      change ‖((1 - (sd.1 : ℝ)) + (sd.1 : ℝ) * (1 / max (1 / 2) ‖sd.2.1.2‖)) • sd.2.1.2‖ ≤ 1
      have hm : 0 < max (1 / 2 : ℝ) ‖sd.2.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hpos : 0 < (1 - (sd.1 : ℝ)) + (sd.1 : ℝ) * (1 / max (1 / 2) ‖sd.2.1.2‖) := by
        rcases eq_or_lt_of_le sd.1.2.1 with h0 | h0
        · rw [← h0]; norm_num
        · linarith [sub_nonneg.mpr sd.1.2.2, mul_pos h0 (one_div_pos.mpr hm)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]
      have hdiv : ‖sd.2.1.2‖ / max (1 / 2) ‖sd.2.1.2‖ ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
      nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2]⟩
  have hD_cont : Continuous hD_fn := (continuous_bundle_smul E
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.div (continuous_const.max ((continuous_doldTautFiber_norm m n).comp (continuous_subtype_val.comp continuous_snd)))
          (fun sd => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))))
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hD_norm : ∀ s d, ‖(hD_fn (s, d)).1.2‖ = (1 - (s : ℝ)) * ‖d.1.2‖ + (s : ℝ) * (‖d.1.2‖ / max (1 / 2) ‖d.1.2‖) := fun s d => by
    have hm : 0 < max (1 / 2 : ℝ) ‖d.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hpos : 0 < (1 - (s : ℝ)) + (s : ℝ) * (1 / max (1 / 2) ‖d.1.2‖) := by
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · rw [← h0]; norm_num
      · linarith [sub_nonneg.mpr s.2.2, mul_pos h0 (one_div_pos.mpr hm)]
    change ‖((1 - (s : ℝ)) + (s : ℝ) * (1 / max (1 / 2) ‖d.1.2‖)) • d.1.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]
  have hD_sph : ∀ s d, d ∈ diskSphereSet F E → hD_fn (s, d) ∈ diskSphereSet F E := fun s d hd => by
    change ‖(hD_fn (s, d)).1.2‖ = 1; change ‖d.1.2‖ = 1 at hd
    rw [hD_norm, hd, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]; ring
  have hD_UD : ∀ s d, d ∈ UD → hD_fn (s, d) ∈ UD := fun s d hd => by
    change (1 / 2 : ℝ) < ‖(hD_fn (s, d)).1.2‖; change (1 / 2 : ℝ) < ‖d.1.2‖ at hd
    rw [hD_norm, max_eq_right hd.le, div_self (by linarith)]
    have hdiff : (1 - (s : ℝ)) * ‖d.1.2‖ + (s : ℝ) * 1 - 1 / 2 =
        (1 - (s : ℝ)) * (‖d.1.2‖ - 1 / 2) + (s : ℝ) * (1 / 2) := by ring
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · rw [← h0] at hdiff ⊢; linarith
    · linarith [mul_nonneg (sub_nonneg.mpr s.2.2) (show 0 ≤ ‖d.1.2‖ - 1 / 2 by linarith)]
  have hD_one : Set.MapsTo (fun d => hD_fn (1, d)) UD (diskSphereSet F E) := fun d hd => by
    change ‖(hD_fn (1, d)).1.2‖ = 1; change (1 / 2 : ℝ) < ‖d.1.2‖ at hd
    rw [hD_norm, max_eq_right hd.le, div_self (by linarith)]; simp
  let fD : C(DiskBundle F E, DiskBundle F E) := ⟨fun d => hD_fn (1, d), hD_cont.comp (continuous_const.prodMk continuous_id)⟩
  let HD1 : Mod2RelativeHomology.PairHomotopy
      (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ UD _ UD) ⟨fD, fun d hd => hSph_UD (hD_one hd)⟩ :=
    { toHomotopy := ⟨⟨hD_fn, hD_cont⟩, fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD_fn]))), fun _ => rfl⟩
      mapsTo := hD_UD }
  let HD2 : Mod2RelativeHomology.PairHomotopy
      (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ (diskSphereSet F E) _ (diskSphereSet F E)) ⟨fD, hD_sph 1⟩ :=
    { toHomotopy := ⟨⟨hD_fn, hD_cont⟩, fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD_fn]))), fun _ => rfl⟩
      mapsTo := hD_sph }
  refine Function.bijective_iff_has_inverse.mpr ⟨topRelCohomologyMap fD hD_one k, fun z => ?_, fun z => ?_⟩
  · have h1 := topRelCohomologyMap_comp_eq_t (f := fD) (g := ContinuousMap.id _) (h := fD)
      (hf := hD_one) (hg := hSph_UD) (hh := fun d hd => hSph_UD (hD_one hd)) (fun _ => rfl) k z
    rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HD1 k) z]; exact Quotient.inductionOn' z fun _ => rfl
  · have h1 := topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := fD) (h := fD)
      (hf := hSph_UD) (hg := hD_one) (hh := hD_sph 1) (fun _ => rfl) k z
    rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HD2 k) z]; exact Quotient.inductionOn' z fun _ => rfl

private def doldCollarLam (r : ℝ) : ℝ := min 1 (max 0 (4 * r - 1))

private def doldCollarRawV (n : ℕ) (sw : unitInterval × ComplexSphere (n + 1)) :
    EuclideanSpace ℂ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons (sw.2.1 0) fun j =>
    (((1 - (sw.1 : ℝ) * doldCollarLam ‖sw.2.1 0‖ : ℝ) : ℂ) * sw.2.1 j.succ))

private lemma doldCollarRawV_ne (n : ℕ) (sw : unitInterval × ComplexSphere (n + 1)) :
    doldCollarRawV n sw ≠ 0 := fun h0 => by
  by_cases hw0 : sw.2.1 0 = 0
  · have hlam0 : doldCollarLam ‖sw.2.1 0‖ = 0 := by rw [hw0, norm_zero]; norm_num [doldCollarLam]
    have hweq : doldCollarRawV n sw = sw.2.1 := PiLp.ext fun k => Fin.cases rfl (fun j => by simp [doldCollarRawV, hlam0]) k
    exact ne_zero_of_mem_unit_sphere sw.2 (hweq ▸ h0)
  · exact hw0 (by simpa [doldCollarRawV] using congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) h0)

private lemma doldCollarRawV_norm_le (n : ℕ) (sw : unitInterval × ComplexSphere (n + 1)) :
    ‖doldCollarRawV n sw‖ ≤ 1 := by
  have hl0 : 0 ≤ doldCollarLam ‖sw.2.1 0‖ := le_min zero_le_one (le_max_left _ _)
  have hl1 : doldCollarLam ‖sw.2.1 0‖ ≤ 1 := min_le_left _ _
  have hc0 : 0 ≤ 1 - (sw.1 : ℝ) * doldCollarLam ‖sw.2.1 0‖ := by nlinarith [sw.1.2.1, sw.1.2.2]
  have hc1 : 1 - (sw.1 : ℝ) * doldCollarLam ‖sw.2.1 0‖ ≤ 1 := by nlinarith [sw.1.2.1, sw.1.2.2]
  have hsq : ‖doldCollarRawV n sw‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have hw1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere sw.2); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hw1
    have hle : ∑ j : Fin (n + 1), ‖(doldCollarRawV n sw) j.succ‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖sw.2.1 j.succ‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ‖((1 - (sw.1 : ℝ) * doldCollarLam ‖sw.2.1 0‖ : ℝ) : ℂ) * sw.2.1 j.succ‖ ^ 2 ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow]
      have hcsq : (1 - (sw.1 : ℝ) * doldCollarLam ‖sw.2.1 0‖) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖sw.2.1 j.succ‖]
    change ‖sw.2.1 0‖ ^ 2 + ∑ j : Fin (n + 1), ‖(doldCollarRawV n sw) j.succ‖ ^ 2 ≤ 1; linarith
  nlinarith [norm_nonneg (doldCollarRawV n sw)]

private def doldCollarRawS (n : ℕ) (sw : unitInterval × ComplexSphere (n + 1)) : ComplexSphere (n + 1) :=
  ⟨((‖doldCollarRawV n sw‖⁻¹ : ℝ) : ℂ) • doldCollarRawV n sw, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (doldCollarRawV_ne n sw))]⟩

private lemma doldBaseCollar_bij (m n k : ℕ) :
    Function.Bijective (topRelCohomologyMap (ContinuousMap.id (DoldManifold m (n + 1)))
      (A := doldBaseSet m (n + 1))
      (B := ({p | (1 / 2 : ℝ) < doldNorm0 m n p} : Set (DoldManifold m (n + 1))))
      (fun p hp => by change (1 / 2 : ℝ) < doldNorm0 m n p; rw [(mem_doldBaseSet_iff m n p).mp hp]; norm_num) k) := by
  let UP : Set (DoldManifold m (n + 1)) := {p | (1 / 2 : ℝ) < doldNorm0 m n p}
  have hBase_UP : Set.MapsTo (ContinuousMap.id (DoldManifold m (n + 1))) (doldBaseSet m (n + 1)) UP := fun p hp => by
    change (1 / 2 : ℝ) < doldNorm0 m n p; rw [(mem_doldBaseSet_iff m n p).mp hp]; norm_num
  have hlam_cont : Continuous doldCollarLam :=
    continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
  have hrawV_cont : Continuous (doldCollarRawV n) := (piToComplexEuclid (n + 2)).continuous.comp <| continuous_pi fun i =>
    Fin.cases ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 2))).continuous.comp (continuous_subtype_val.comp continuous_snd))
      (fun j => (Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
        (hlam_cont.comp (continuous_norm.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 2))).continuous.comp
          (continuous_subtype_val.comp continuous_snd))))))).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) j.succ).continuous.comp (continuous_subtype_val.comp continuous_snd))) i
  have hrawS_cont : Continuous (doldCollarRawS n) :=
    ((Complex.continuous_ofReal.comp ((continuous_norm.comp hrawV_cont).inv₀ fun sw =>
      norm_ne_zero_iff.mpr (doldCollarRawV_ne n sw))).smul hrawV_cont).subtype_mk _
  have hrawS_circle : ∀ s (u : Circle) w, cpProj (n + 1) (doldCollarRawS n (s, circleActSphere (n + 1) u w)) =
      cpProj (n + 1) (doldCollarRawS n (s, w)) := fun s u w => by
    have hscale : doldCollarRawV n (s, circleActSphere (n + 1) u w) = (u : ℂ) • doldCollarRawV n (s, w) := by
      apply PiLp.ext; intro i
      refine Fin.cases (by simp [doldCollarRawV, circleActSphere]) (fun j => by
        simp [doldCollarRawV, circleActSphere, Circle.norm_coe]; ring) i
    refine cpProj_eq_iff.mpr ⟨u⁻¹, ?_⟩
    change ((u⁻¹ : Circle) : ℂ) • (((‖doldCollarRawV n (s, circleActSphere (n + 1) u w)‖⁻¹ : ℝ) : ℂ) •
      doldCollarRawV n (s, circleActSphere (n + 1) u w)) = _
    rw [hscale, norm_smul, Circle.norm_coe, one_mul, smul_smul, smul_smul, Circle.coe_inv_eq_conj, ← RCLike.star_def]
    congr 1; rw [show star (u : ℂ) * ((‖doldCollarRawV n (s, w)‖⁻¹ : ℝ) : ℂ) * (u : ℂ) =
      (star (u : ℂ) * (u : ℂ)) * ((‖doldCollarRawV n (s, w)‖⁻¹ : ℝ) : ℂ) by ring, circle_star_mul, one_mul]
  let hCP : ComplexProjManifold (n + 1) × unitInterval → ComplexProjManifold (n + 1) := fun qs =>
    Quotient.liftOn qs.1 (fun w => cpProj (n + 1) (doldCollarRawS n (qs.2, w))) fun z w ⟨u, hu⟩ => by
      have hact : circleActSphere (n + 1) u z = w := Subtype.ext hu
      rw [← hact]; exact (hrawS_circle qs.2 u z).symm
  have hCP_cont : Continuous hCP :=
    (isQuotientMap_cpProj (n + 1)).continuous_lift_prod_left ((continuous_cpProj (n + 1)).comp (hrawS_cont.comp continuous_swap))
  have hCP_conj : ∀ s q, hCP (cpConj (n + 1) q, s) = cpConj (n + 1) (hCP (q, s)) := fun s q =>
    Quotient.inductionOn q fun w => by
      have hvc : doldCollarRawV n (s, complexSphereConj (n + 1) w) = complexVecConj (n + 2) (doldCollarRawV n (s, w)) := by
        apply PiLp.ext; intro i
        refine Fin.cases (by simp [doldCollarRawV, complexSphereConj]) (fun j => by
          simp only [doldCollarRawV, complexSphereConj, complexVecConj_apply, Fin.cons_succ, star_mul, Complex.star_def,
            Complex.conj_ofReal, Complex.norm_conj]
          exact mul_comm _ _) i
      apply congrArg (cpProj (n + 1)); apply Subtype.ext
      change ((‖doldCollarRawV n (s, complexSphereConj (n + 1) w)‖⁻¹ : ℝ) : ℂ) • doldCollarRawV n (s, complexSphereConj (n + 1) w) =
        complexVecConj (n + 2) (((‖doldCollarRawV n (s, w)‖⁻¹ : ℝ) : ℂ) • doldCollarRawV n (s, w))
      rw [hvc, (complexVecConj (n + 2)).norm_map]
      apply PiLp.ext; intro i; simp only [complexVecConj_apply, PiLp.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal]; exact mul_comm _ _
  let hP_swap : DoldManifold m (n + 1) × unitInterval → DoldManifold m (n + 1) := fun ps =>
    Quotient.liftOn ps.1 (fun xp => doldProj m (n + 1) (xp.1, hCP (xp.2, ps.2))) fun _ b h => by
      rcases h with rfl | rfl; · rfl
      change doldProj m (n + 1) (-b.1, hCP (cpConj (n + 1) b.2, ps.2)) = _
      rw [hCP_conj]; exact doldProj_inv m (n + 1) (b.1, hCP (b.2, ps.2))
  have hP_swap_cont : Continuous hP_swap :=
    (isQuotientMap_doldProj m (n + 1)).continuous_lift_prod_left ((continuous_doldProj m (n + 1)).comp
      ((continuous_fst.comp continuous_fst).prodMk (hCP_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have hP_cont : Continuous (fun sp : unitInterval × DoldManifold m (n + 1) => hP_swap (sp.2, sp.1)) :=
    hP_swap_cont.comp continuous_swap
  let hP_fn : unitInterval × DoldManifold m (n + 1) → DoldManifold m (n + 1) := fun sp => hP_swap (sp.2, sp.1)
  have hP_zero : ∀ p, hP_fn (0, p) = p := fun p => Quotient.inductionOn p fun ⟨x, q⟩ =>
    Quotient.inductionOn q fun w => by
      refine congrArg (fun r => doldProj m (n + 1) (x, r)) (congrArg (cpProj (n + 1)) (Subtype.ext ?_))
      have h0 : doldCollarRawV n (0, w) = w.1 := PiLp.ext fun i => Fin.cases rfl (fun j => by simp [doldCollarRawV]) i
      change ((‖doldCollarRawV n (0, w)‖⁻¹ : ℝ) : ℂ) • doldCollarRawV n (0, w) = w.1
      rw [h0, norm_eq_of_mem_sphere w, inv_one, Complex.ofReal_one, one_smul]
  have hP_norm_ge : ∀ s p, doldNorm0 m n p ≤ doldNorm0 m n (hP_fn (s, p)) := fun s p =>
    Quotient.inductionOn p fun ⟨x, q⟩ => Quotient.inductionOn q fun w => by
      change ‖w.1 0‖ ≤ ‖((‖doldCollarRawV n (s, w)‖⁻¹ : ℝ) : ℂ) * w.1 0‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
      exact (le_div_iff₀ (norm_pos_iff.mpr (doldCollarRawV_ne n (s, w)))).mpr
        (by nlinarith [norm_nonneg (w.1 0), doldCollarRawV_norm_le n (s, w)])
  have hP_base : ∀ s p, p ∈ doldBaseSet m (n + 1) → hP_fn (s, p) ∈ doldBaseSet m (n + 1) := fun s p hp => by
    rw [mem_doldBaseSet_iff] at hp ⊢
    have hge := hP_norm_ge s p; rw [hp] at hge
    have hle : doldNorm0 m n (hP_fn (s, p)) ≤ 1 := by
      obtain ⟨⟨x, q⟩, hxq⟩ : ∃ xp, doldProj m (n + 1) xp = hP_fn (s, p) := Quotient.mk_surjective _
      obtain ⟨w, hw⟩ : ∃ w, cpProj (n + 1) w = q := Quotient.mk_surjective q
      rw [← hxq, ← hw]; change ‖w.1 0‖ ≤ 1
      have hs := congrArg (· ^ 2) (norm_eq_of_mem_sphere w); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hs
      have htail_nn : (0 : ℝ) ≤ ∑ j : Fin (n + 1), ‖w.1 j.succ‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg ‖w.1 j.succ‖
      nlinarith [norm_nonneg (w.1 0)]
    linarith
  have hP_UP : ∀ s p, p ∈ UP → hP_fn (s, p) ∈ UP := fun s p hp => lt_of_lt_of_le hp (hP_norm_ge s p)
  have hP_one : Set.MapsTo (fun p => hP_fn (1, p)) UP (doldBaseSet m (n + 1)) := fun p hp => by
    rw [mem_doldBaseSet_iff]
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m (n + 1) xp = p := Quotient.mk_surjective p
    obtain ⟨w, rfl⟩ : ∃ w, cpProj (n + 1) w = q := Quotient.mk_surjective q
    have hw0 : (1 / 2 : ℝ) < ‖w.1 0‖ := hp
    have hlam1 : doldCollarLam ‖w.1 0‖ = 1 := by
      dsimp only [doldCollarLam]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hrv : ‖doldCollarRawV n (1, w)‖ = ‖w.1 0‖ := by
      have hsq : ‖doldCollarRawV n (1, w)‖ ^ 2 = ‖w.1 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [doldCollarRawV, hlam1]
      nlinarith [norm_nonneg (doldCollarRawV n (1, w)), norm_nonneg (w.1 0)]
    change ‖((‖doldCollarRawV n (1, w)‖⁻¹ : ℝ) : ℂ) * w.1 0‖ = 1
    rw [hrv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  let fP : C(DoldManifold m (n + 1), DoldManifold m (n + 1)) :=
    ⟨fun p => hP_fn (1, p), hP_cont.comp (continuous_const.prodMk continuous_id)⟩
  let HP1 : Mod2RelativeHomology.PairHomotopy
      (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ UP _ UP) ⟨fP, fun p hp => hBase_UP (hP_one hp)⟩ :=
    { toHomotopy := ⟨⟨hP_fn, hP_cont⟩, hP_zero, fun _ => rfl⟩, mapsTo := hP_UP }
  let HP2 : Mod2RelativeHomology.PairHomotopy
      (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ (doldBaseSet m (n + 1)) _ (doldBaseSet m (n + 1)))
      ⟨fP, hP_base 1⟩ :=
    { toHomotopy := ⟨⟨hP_fn, hP_cont⟩, hP_zero, fun _ => rfl⟩, mapsTo := hP_base }
  refine Function.bijective_iff_has_inverse.mpr ⟨topRelCohomologyMap fP hP_one k, fun z => ?_, fun z => ?_⟩
  · have h1 := topRelCohomologyMap_comp_eq_t (f := fP) (g := ContinuousMap.id _) (h := fP)
      (hf := hP_one) (hg := hBase_UP) (hh := fun p hp => hBase_UP (hP_one hp)) (fun _ => rfl) k z
    rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HP1 k) z]; exact Quotient.inductionOn' z fun _ => rfl
  · have h1 := topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := fP) (h := fP)
      (hf := hBase_UP) (hg := hP_one) (hh := hP_base 1) (fun _ => rfl) k z
    rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HP2 k) z]; exact Quotient.inductionOn' z fun _ => rfl

/-! ### 2. Excision and Relative Thom-Pair Isomorphism -/

private def doldExcHomeo (m n : ℕ) :
    ↥(({d | (3 / 4 : ℝ) ≤ ‖d.1.2‖} : Set (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)))ᶜ) ≃ₜ
      ↥(({p | (3 / 4 : ℝ) ≤ doldNorm0 m n p} : Set (DoldManifold m (n + 1)))ᶜ) := by
  let F := EuclideanSpace ℝ (Fin 2); let E := DoldTautFiber m n
  haveI : T2Space (DiskBundle F E) := (diskBundleDold_compact_t2 m n).1
  haveI : CompactSpace (DiskBundle F E) := (diskBundleDold_compact_t2 m n).2
  let K_D : Set (DiskBundle F E) := {d | ‖d.1.2‖ ≤ 3 / 4}
  let K_P : Set (DoldManifold m (n + 1)) := {p | doldNorm0 m n p ≤ 3 / 4}
  haveI : CompactSpace ↥K_D := isCompact_iff_compactSpace.mp
    (isClosed_le ((continuous_doldTautFiber_norm m n).comp continuous_subtype_val) continuous_const).isCompact
  have hbijK : Function.Bijective (fun d : ↥K_D => (⟨doldDiskMap m n d.1, by
      change doldNorm0 m n (doldDiskMap m n d.1) ≤ 3 / 4; rw [doldDiskMap_norm0]; exact d.2⟩ : ↥K_P)) := by
    have hbij := doldDiskMap_bijOn_lt_one m n
    refine ⟨fun d₁ d₂ h => Subtype.ext (hbij.injOn
      (show ‖d₁.1.1.2‖ < 1 from lt_of_le_of_lt d₁.2 (by norm_num))
      (show ‖d₂.1.1.2‖ < 1 from lt_of_le_of_lt d₂.2 (by norm_num)) (congrArg Subtype.val h)), fun ⟨p, hp⟩ => ?_⟩
    obtain ⟨d, _, hd_eq⟩ := hbij.surjOn (show doldNorm0 m n p < 1 from lt_of_le_of_lt hp (by norm_num))
    refine ⟨⟨d, by have := doldDiskMap_norm0 m n d; rw [hd_eq] at this; change ‖d.1.2‖ ≤ 3 / 4; change doldNorm0 m n p ≤ 3 / 4 at hp; linarith⟩, Subtype.ext hd_eq⟩
  let eK : ↥K_D ≃ₜ ↥K_P :=
    (((doldDiskMap m n).continuous.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbijK)
  have hltP : ∀ p : ↥(({p | (3 / 4 : ℝ) ≤ doldNorm0 m n p} : Set (DoldManifold m (n + 1)))ᶜ),
      doldNorm0 m n p.1 < 3 / 4 := fun p => not_le.mp p.2
  have hltD : ∀ d : ↥(({d | (3 / 4 : ℝ) ≤ ‖d.1.2‖} : Set (DiskBundle F E))ᶜ),
      ‖d.1.1.2‖ < 3 / 4 := fun d => not_le.mp d.2
  exact
    { toFun := fun d => ⟨doldDiskMap m n d.1, by
        change ¬ (3 / 4 : ℝ) ≤ doldNorm0 m n (doldDiskMap m n d.1); rw [doldDiskMap_norm0]; exact d.2⟩
      invFun := fun p => ⟨(eK.symm ⟨p.1, (hltP p).le⟩).1, by
        have heq := congrArg Subtype.val (eK.apply_symm_apply ⟨p.1, (hltP p).le⟩)
        change doldDiskMap m n (eK.symm ⟨p.1, (hltP p).le⟩).1 = p.1 at heq
        change ¬ (3 / 4 : ℝ) ≤ ‖(eK.symm ⟨p.1, (hltP p).le⟩).1.1.2‖
        rw [← doldDiskMap_norm0, heq]; exact not_le.mpr (hltP p)⟩
      left_inv := fun d => Subtype.ext (by
        change (eK.symm (eK ⟨d.1, (hltD d).le⟩)).1 = d.1
        exact congrArg Subtype.val (eK.symm_apply_apply ⟨d.1, (hltD d).le⟩))
      right_inv := fun p => Subtype.ext (by
        change (eK (eK.symm ⟨p.1, (hltP p).le⟩)).1 = p.1
        exact congrArg Subtype.val (eK.apply_symm_apply ⟨p.1, (hltP p).le⟩))
      continuous_toFun := by exact ((doldDiskMap m n).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.comp (eK.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _ }

private lemma doldExcHomeo_val (m n : ℕ)
    (d : ↥(({d | (3 / 4 : ℝ) ≤ ‖d.1.2‖} : Set (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)))ᶜ)) :
    (doldExcHomeo m n d).1 = doldDiskMap m n d.1 := rfl

/-- `doldDiskMap : (D(E_{m, n}), S(E_{m, n})) → (P(m, n + 1), doldBaseSet m (n + 1))` induces an
`𝔽₂`-linear isomorphism in relative cohomology. -/
def doldQuotRelEquiv (m n k : ℕ) :
    topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) k ≃ₗ[ZMod 2]
      topRelCohomology (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))
        (diskSphereSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) k := by
  let F := EuclideanSpace ℝ (Fin 2); let E := DoldTautFiber m n
  let hnorm := continuous_doldTautFiber_norm m n
  let UD : Set (DiskBundle F E) := {d | (1 / 2 : ℝ) < ‖d.1.2‖}
  let UP : Set (DoldManifold m (n + 1)) := {p | (1 / 2 : ℝ) < doldNorm0 m n p}
  let ZD : Set (DiskBundle F E) := {d | (3 / 4 : ℝ) ≤ ‖d.1.2‖}
  let ZP : Set (DoldManifold m (n + 1)) := {p | (3 / 4 : ℝ) ≤ doldNorm0 m n p}
  have hZD_closed : IsClosed ZD := isClosed_le continuous_const (hnorm.comp continuous_subtype_val)
  have hUD_open : IsOpen UD := isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
  have hZP_closed : IsClosed ZP := isClosed_le continuous_const (continuous_doldNorm0 m n)
  have hUP_open : IsOpen UP := isOpen_lt continuous_const (continuous_doldNorm0 m n)
  have hZD_sub : closure ZD ⊆ interior UD := by
    rw [hZD_closed.closure_eq, hUD_open.interior_eq]
    intro d hd; change (1 / 2 : ℝ) < ‖d.1.2‖; change (3 / 4 : ℝ) ≤ ‖d.1.2‖ at hd; linarith
  have hZP_sub : closure ZP ⊆ interior UP := by
    rw [hZP_closed.closure_eq, hUP_open.interior_eq]
    intro p hp; change (1 / 2 : ℝ) < doldNorm0 m n p; change (3 / 4 : ℝ) ≤ doldNorm0 m n p at hp; linarith
  have hSph_UD : Set.MapsTo (ContinuousMap.id (DiskBundle F E)) (diskSphereSet F E) UD := fun d hd => by
    change (1 / 2 : ℝ) < ‖d.1.2‖; change ‖d.1.2‖ = 1 at hd; linarith
  have hBase_UP : Set.MapsTo (ContinuousMap.id (DoldManifold m (n + 1))) (doldBaseSet m (n + 1)) UP := fun p hp => by
    change (1 / 2 : ℝ) < doldNorm0 m n p; rw [(mem_doldBaseSet_iff m n p).mp hp]; norm_num
  have hq_U : Set.MapsTo (doldDiskMap m n) UD UP := fun d hd => by
    change (1 / 2 : ℝ) < doldNorm0 m n (doldDiskMap m n d); rw [doldDiskMap_norm0]; exact hd
  have heExc_iff : ∀ d : ↥(ZDᶜ : Set (DiskBundle F E)),
      d ∈ (Subtype.val ⁻¹' UD : Set ↥(ZDᶜ : Set (DiskBundle F E))) ↔
      doldExcHomeo m n d ∈ (Subtype.val ⁻¹' UP : Set ↥(ZPᶜ : Set (DoldManifold m (n + 1)))) := fun d => by
    change (1 / 2 : ℝ) < ‖d.1.1.2‖ ↔ (1 / 2 : ℝ) < doldNorm0 m n (doldExcHomeo m n d).1
    rw [doldExcHomeo_val, doldDiskMap_norm0]
  have hqU_bij : Function.Bijective (topRelCohomologyMap (doldDiskMap m n) hq_U k) := by
    have hcomm : (topRelCohomology_excision hZD_sub k).toLinearMap.comp (topRelCohomologyMap (doldDiskMap m n) hq_U k) =
        (topPairHomeomorphEquiv (doldExcHomeo m n) heExc_iff k).toLinearMap.comp
          (topRelCohomology_excision hZP_sub k).toLinearMap := by
      refine LinearMap.ext fun z => ?_
      have hL := topRelCohomologyMap_comp_eq_t (f := ⟨Subtype.val, continuous_subtype_val⟩)
        (g := doldDiskMap m n) (h := ⟨fun d : ↥(ZDᶜ : Set (DiskBundle F E)) => doldDiskMap m n d.1,
          (doldDiskMap m n).continuous.comp continuous_subtype_val⟩)
        (hf := fun _ h => h) (hg := hq_U) (hh := fun d hd => hq_U hd) (fun _ => rfl) k z
      have hR := topRelCohomologyMap_comp_eq_t (f := ⟨doldExcHomeo m n, (doldExcHomeo m n).continuous⟩)
        (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := ⟨fun d : ↥(ZDᶜ : Set (DiskBundle F E)) => doldDiskMap m n d.1,
          (doldDiskMap m n).continuous.comp continuous_subtype_val⟩)
        (hf := fun d hd => (heExc_iff d).mp hd) (hg := fun _ h => h) (hh := fun d hd => hq_U hd)
        (fun d => doldExcHomeo_val m n d) k z
      exact hL.trans hR.symm
    have hcomp_bij : Function.Bijective ((topRelCohomology_excision hZD_sub k).toLinearMap.comp
        (topRelCohomologyMap (doldDiskMap m n) hq_U k)) := by
      rw [hcomm]; exact (topPairHomeomorphEquiv (doldExcHomeo m n) heExc_iff k).bijective.comp
        (topRelCohomology_excision hZP_sub k).bijective
    exact (Function.Bijective.of_comp_iff' (topRelCohomology_excision hZD_sub k).bijective _).mp hcomp_bij
  have hcomm_main : (topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) hSph_UD k).comp
        (topRelCohomologyMap (doldDiskMap m n) hq_U k) =
      (topRelCohomologyMap (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) k).comp
        (topRelCohomologyMap (ContinuousMap.id (DoldManifold m (n + 1))) hBase_UP k) := by
    refine LinearMap.ext fun z => ?_
    have hL := topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := doldDiskMap m n)
      (h := doldDiskMap m n) (hf := hSph_UD) (hg := hq_U) (hh := fun d hd => hq_U (hSph_UD hd)) (fun _ => rfl) k z
    have hR := topRelCohomologyMap_comp_eq_t (f := doldDiskMap m n) (g := ContinuousMap.id _)
      (h := doldDiskMap m n) (hf := doldDiskMap_mapsTo_sphere m n) (hg := hBase_UP)
      (hh := fun d hd => hBase_UP (doldDiskMap_mapsTo_sphere m n hd)) (fun _ => rfl) k z
    exact hL.trans hR.symm
  have hbij_q : Function.Bijective (topRelCohomologyMap (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) k) := by
    have hL : Function.Bijective ((topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) hSph_UD k).comp
        (topRelCohomologyMap (doldDiskMap m n) hq_U k)) := (doldDiskCollar_bij m n k).comp hqU_bij
    rw [hcomm_main] at hL
    exact (Function.Bijective.of_comp_iff _ (doldBaseCollar_bij m n k)).mp hL
  exact LinearEquiv.ofBijective (topRelCohomologyMap (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) k) hbij_q

lemma doldQuotRelEquiv_apply (m n k : ℕ)
    (x : topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) k) :
    doldQuotRelEquiv m n k x =
      topRelCohomologyMap (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) k x := rfl

/-- Full relative Thom-pair equivalence `H^k(P(m, n + 1), P(m, 0); 𝔽₂) ≃ₗ H^k(E_{m, n}, E_{m, n} \ 0; 𝔽₂)`. -/
def doldPairRelEquiv (m n k : ℕ) :
    topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) k ≃ₗ[ZMod 2]
      topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))
        (nonzeroSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) k :=
  (doldQuotRelEquiv m n k).trans
    ((diskSphereRelEquiv (DoldTautFiber m n) (continuous_doldTautFiber_norm m n) k).symm.trans
      (diskBundleRelEquiv (DoldTautFiber m n) (continuous_doldTautFiber_norm m n) k).symm)

/-- `doldPairRelEquiv` commutes with relative Steenrod squares `relSq`. -/
theorem doldPairRelEquiv_relSq (m n k d : ℕ)
    (x : topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) k) :
    doldPairRelEquiv m n (k + d) (relSq (topSSet _) (subspaceSubcomplex _ (doldBaseSet m (n + 1))) k d x) =
      relSq (topSSet _) (subspaceSubcomplex _ (nonzeroSet _ (DoldTautFiber m n))) k d
        (doldPairRelEquiv m n k x) := by
  let hnorm := continuous_doldTautFiber_norm m n
  have hq : doldQuotRelEquiv m n (k + d) (relSq _ _ k d x) = relSq _ _ k d (doldQuotRelEquiv m n k x) :=
    topRelCohomologyMap_relSq (doldDiskMap m n) (doldDiskMap_mapsTo_sphere m n) k d x
  have hs : diskSphereRelEquiv (DoldTautFiber m n) hnorm (k + d) (relSq _ _ k d
        (diskBundleRelEquiv (DoldTautFiber m n) hnorm k (doldPairRelEquiv m n k x))) =
      relSq _ _ k d (diskSphereRelEquiv (DoldTautFiber m n) hnorm k
        (diskBundleRelEquiv (DoldTautFiber m n) hnorm k (doldPairRelEquiv m n k x))) :=
    topRelCohomologyMap_relSq (A := diskSphereSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))
      (B := diskNonzeroSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) (ContinuousMap.id _)
      (fun p hp hv => by change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp) k d _
  have hd : diskBundleRelEquiv (DoldTautFiber m n) hnorm (k + d) (relSq _ _ k d (doldPairRelEquiv m n k x)) =
      relSq _ _ k d (diskBundleRelEquiv (DoldTautFiber m n) hnorm k (doldPairRelEquiv m n k x)) :=
    topRelCohomologyMap_relSq ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k d _
  apply (diskBundleRelEquiv (DoldTautFiber m n) hnorm (k + d)).injective
  apply (diskSphereRelEquiv (DoldTautFiber m n) hnorm (k + d)).injective
  have hlhs : ∀ (r : ℕ) (y : topRelCohomology (DoldManifold m (n + 1)) (doldBaseSet m (n + 1)) r),
      diskSphereRelEquiv (DoldTautFiber m n) hnorm r
        (diskBundleRelEquiv (DoldTautFiber m n) hnorm r (doldPairRelEquiv m n r y)) =
      doldQuotRelEquiv m n r y := fun r y => by
    change diskSphereRelEquiv (DoldTautFiber m n) hnorm r (diskBundleRelEquiv (DoldTautFiber m n) hnorm r
      ((diskBundleRelEquiv (DoldTautFiber m n) hnorm r).symm
        ((diskSphereRelEquiv (DoldTautFiber m n) hnorm r).symm (doldQuotRelEquiv m n r y)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hlhs (k + d), hq, hd, hs, hlhs k]

end SymmetryPhysics.Topology.GeometricBordism.Dold
