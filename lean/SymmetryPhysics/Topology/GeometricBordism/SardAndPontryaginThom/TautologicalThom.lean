/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.TautologicalBundles
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaces

/-!
# Tautological Thom Spaces `MO(k, N)` and `Th(γ₁ over ℝℙⁿ) ≃ₜ ℝℙⁿ⁺¹`

This module defines the finite-dimensional Thom spaces `MO k N` of the tautological `k`-plane
bundles `TautFiber k N` over `Grassmannian k N`, establishes the pullback identification
`MO 1 (n + 1) ≃ₜ Th(TautLineFiber n)`, and proves the classical homeomorphisms:
- `thomTautLineHomeomorphRealProj : Th(TautLineFiber n) ≃ₜ RealProjManifold (n + 1)`
- `moOneHomeomorphRealProj : MO 1 (n + 1) ≃ₜ RealProjManifold (n + 1)`
-/

noncomputable section

open Set Metric FiberBundle Topology
open scoped Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.Thom

open SymmetryPhysics.Topology.GeometricBordism.Generators

/-- The finite-dimensional Thom space `MO(k, N) = Th(γ_k over Gr_k(ℝ^N))`. -/
abbrev MO (k N : ℕ) : Type := ThomSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N)

/-- Canonical homeomorphism `MO(1, n + 1) ≃ₜ Th(TautLineFiber n)` via `ℝℙⁿ ≃ₜ Gr_1(ℝ^{n+1})`. -/
def moOneHomeomorphThomTautLine (n : ℕ) :
    MO 1 (n + 1) ≃ₜ ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) :=
  let h := realProjHomeomorphGrassmannian n
  let invTot : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (n + 1)) →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) :=
    fun p => Bundle.TotalSpace.mk (h.symm p.1)
      (cast (congrArg (TautFiber 1 (n + 1)) (h.apply_symm_apply p.1).symm) p.2)
  let eTot : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) ≃ₜ
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (n + 1)) :=
    { toFun := Bundle.Pullback.lift h
      invFun := invTot
      left_inv := fun ⟨b, v⟩ => by
        refine Bundle.TotalSpace.ext (h.symm_apply_apply b) ?_
        exact (cast_heq _ _).trans HEq.rfl
      right_inv := fun ⟨P, v⟩ => by
        refine Bundle.TotalSpace.ext (h.apply_symm_apply P) ?_
        exact (cast_heq _ _).trans HEq.rfl
      continuous_toFun := Pullback.continuous_lift _ _ h
      continuous_invFun := by
        rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1))
          (TautFiber 1 (n + 1)) h).continuous_iff]
        have hcomp : (fun p => Bundle.Pullback.lift h (invTot p)) = id := by
          funext ⟨P, v⟩
          exact Bundle.TotalSpace.ext (h.apply_symm_apply P) ((cast_heq _ _).trans HEq.rfl)
        exact (h.symm.continuous.comp
          (continuous_fst.comp (isInducing_tautEmbed 1 (n + 1)).continuous)).prodMk
          (by change Continuous (fun p => Bundle.Pullback.lift h (invTot p)); rw [hcomp]; exact continuous_id) }
  (thomHomeomorphOfTotalHomeo eTot (fun _ => rfl)).symm

/-- The Thom space of the tautological line bundle over `ℝℙⁿ` is homeomorphic to `ℝℙⁿ⁺¹`. -/
def thomTautLineHomeomorphRealProj (n : ℕ) :
    ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) ≃ₜ RealProjManifold (n + 1) := by
  let h := realProjHomeomorphGrassmannian n
  let q : SmoothSphere n × Set.Icc (-1 : ℝ) 1 →
      DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) := fun ⟨x, t⟩ =>
    let v : TautFiber 1 (n + 1) (h (rpProj n x)) :=
      ⟨(t : ℝ) • x.1, by
        have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
        have hsq : ∑ l : Fin (n + 1), (x.1 l) ^ 2 = 1 := by
          have := congrArg (· ^ 2) hnorm; rw [EuclideanSpace.norm_sq_eq] at this; simpa using this
        funext i
        change ∑ l : Fin (n + 1), (x.1 i * x.1 l) * ((t : ℝ) * x.1 l) = (t : ℝ) * x.1 i
        calc ∑ l : Fin (n + 1), (x.1 i * x.1 l) * ((t : ℝ) * x.1 l)
            = (t : ℝ) * x.1 i * ∑ l : Fin (n + 1), (x.1 l) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = (t : ℝ) * x.1 i := by rw [hsq, mul_one]⟩
    ⟨Bundle.TotalSpace.mk (rpProj n x) v, by
      have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      change ‖(t : ℝ) • x.1‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, hnorm, mul_one]
      exact abs_le.mpr t.2⟩
  have hq_cont : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1))
      (TautFiber 1 (n + 1)) h).continuous_iff]
    refine ((continuous_rpProj n).comp continuous_fst).prodMk ?_
    rw [(isInducing_tautEmbed 1 (n + 1)).continuous_iff]
    exact ((h.continuous.comp (continuous_rpProj n)).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst))
  have hq_surj : Function.Surjective q := by
    rintro ⟨⟨p, v⟩, hv_le⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    let t : ℝ := dotProduct x.1 v.1
    have hv_eq : v.1 = t • x.1 := by
      apply PiLp.ext; intro i
      have hPv := congrFun v.2 i
      change ∑ l : Fin (n + 1), (x.1 i * x.1 l) * v.1 l = v.1 i at hPv
      rw [← hPv]
      change ∑ l : Fin (n + 1), (x.1 i * x.1 l) * v.1 l =
        (∑ l : Fin (n + 1), x.1 l * v.1 l) * x.1 i
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have ht_abs : |t| ≤ 1 := by
      have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      have hv_norm : ‖v.1‖ ≤ 1 := hv_le
      rw [hv_eq, norm_smul, Real.norm_eq_abs, hnorm, mul_one] at hv_norm
      exact hv_norm
    refine ⟨(x, ⟨t, abs_le.mp ht_abs⟩), Subtype.ext <| Bundle.TotalSpace.ext rfl ?_⟩
    exact heq_of_eq (Subtype.ext hv_eq.symm)
  haveI : T2Space (DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n)) := by
    refine T2Space.of_injective_continuous
      (f := fun p : DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) =>
        (p.1.1, Bundle.Pullback.lift h p.1))
      (fun a b hab => by
        rcases a with ⟨⟨pa, va⟩, ha⟩; rcases b with ⟨⟨pb, vb⟩, hb⟩
        have h1 : pa = pb := congrArg Prod.fst hab
        subst h1
        have h2 : Bundle.TotalSpace.mk (h pa) va = Bundle.TotalSpace.mk (h pa) vb :=
          congrArg Prod.snd hab
        exact Subtype.ext (Bundle.TotalSpace.ext rfl (Bundle.TotalSpace.mk.inj h2).2))
      (((Pullback.continuous_proj _ _ h).comp continuous_subtype_val).prodMk
        ((Pullback.continuous_lift _ _ h).comp continuous_subtype_val))
  have hq_quot : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  haveI : CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n)) :=
    isCompact_univ_iff.mp (by rw [← Set.range_eq_univ.mpr hq_surj]; exact isCompact_range hq_cont)
  let ψ : SmoothSphere n × Set.Icc (-1 : ℝ) 1 → RealProjManifold (n + 1) := fun ⟨x, t⟩ =>
    rpProj (n + 1) ⟨sphereCons (t : ℝ) (Real.sqrt (1 - (t : ℝ) ^ 2) • x.1), by
      have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      have ht_sq : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖sphereCons (t : ℝ) (Real.sqrt (1 - (t : ℝ) ^ 2) • x.1)‖ ^ 2 = 1 := by
        rw [norm_sq_sphereCons, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht_sq), hnorm]; ring
      nlinarith [norm_nonneg (sphereCons (t : ℝ) (Real.sqrt (1 - (t : ℝ) ^ 2) • x.1))]⟩
  have hψ_cont : Continuous ψ :=
    (continuous_rpProj (n + 1)).comp <|
      (continuous_sphereCons.comp <|
        (continuous_subtype_val.comp continuous_snd).prodMk <|
          (Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_subtype_val.comp continuous_snd).pow 2))).smul
            (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hψ_desc : ∀ a b, q a = q b → ψ a = ψ b := by
    rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ hq_eq
    have hp : rpProj n x₁ = rpProj n x₂ := congrArg (fun d => d.1.1) hq_eq
    have hv : (t₁ : ℝ) • x₁.1 = (t₂ : ℝ) • x₂.1 :=
      congrArg (fun d : DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) =>
        (tautEmbed 1 (n + 1) (Bundle.Pullback.lift h d.1)).2) hq_eq
    have hx1_ne : x₁.1 ≠ 0 := ne_zero_of_mem_unit_sphere x₁
    rcases rpProj_eq_iff.mp hp with rfl | hneg
    · have ht : (t₁ : ℝ) = (t₂ : ℝ) := smul_left_injective ℝ hx1_ne hv
      rw [Subtype.ext ht]
    · have hv' : (-(t₁ : ℝ)) • x₂.1 = (t₂ : ℝ) • x₂.1 := by
        have hx : x₁.1 = -x₂.1 := congrArg Subtype.val hneg
        rw [hx, smul_neg, ← neg_smul] at hv; exact hv
      have ht : (t₁ : ℝ) = -(t₂ : ℝ) := by
        have := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere x₂) hv'
        linarith
      apply rpProj_eq_iff.mpr; right
      apply Subtype.ext; apply PiLp.ext; intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (t₁ : ℝ) = -(t₂ : ℝ); exact ht
      · change Real.sqrt (1 - (t₁ : ℝ) ^ 2) * x₁.1 j = -(Real.sqrt (1 - (t₂ : ℝ) ^ 2) * x₂.1 j)
        have hx : x₁.1 j = -x₂.1 j := congrArg (fun u : SmoothSphere n => u.1 j) hneg
        rw [hx, ht]; ring_nf
  let fDisk : DiskBundle (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) → RealProjManifold (n + 1) :=
    fun d => ψ (Classical.choose (hq_surj d))
  have hfDisk_q : ∀ a, fDisk (q a) = ψ a := fun a =>
    hψ_desc _ _ (Classical.choose_spec (hq_surj (q a)))
  have hfDisk_cont : Continuous fDisk :=
    hq_quot.continuous_iff.mpr (by convert hψ_cont using 1; ext a; exact hfDisk_q a)
  let np : SmoothSphere (n + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfDisk_bdry : ∀ d, ‖d.1.2‖ = 1 → fDisk d = rpProj (n + 1) np := fun d hd => by
    obtain ⟨⟨x, t⟩, rfl⟩ := hq_surj d
    rw [hfDisk_q (x, t)]
    have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
    have ht_abs : |(t : ℝ)| = 1 := by
      change ‖(t : ℝ) • x.1‖ = 1 at hd
      rwa [norm_smul, Real.norm_eq_abs, hnorm, mul_one] at hd
    have htsq : (t : ℝ) ^ 2 = 1 := by rw [← sq_abs, ht_abs, one_pow]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht_abs with hpos | hneg
    · apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
      refine Fin.cases (by change (t : ℝ) = 1; exact hpos) (fun j => ?_) i
      change Real.sqrt (1 - (t : ℝ) ^ 2) * x.1 j = (EuclideanSpace.single 0 (1 : ℝ)) j.succ
      rw [htsq]; simp
    · apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i
      refine Fin.cases (by change (t : ℝ) = -1; exact hneg) (fun j => ?_) i
      change Real.sqrt (1 - (t : ℝ) ^ 2) * x.1 j = -((EuclideanSpace.single 0 (1 : ℝ)) j.succ)
      rw [htsq]; simp
  let f : ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) → RealProjManifold (n + 1) :=
    thomLift (rpProj (n + 1) np) fDisk hfDisk_bdry
  have hf_cont : Continuous f := continuous_thomLift hfDisk_cont hfDisk_bdry
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hnp_iff : ∀ d, fDisk d = rpProj (n + 1) np ↔ ‖d.1.2‖ = 1 := fun d => by
      refine ⟨fun h => ?_, hfDisk_bdry d⟩
      obtain ⟨⟨x, t⟩, rfl⟩ := hq_surj d
      rw [hfDisk_q (x, t)] at h
      have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      change ‖(t : ℝ) • x.1‖ = 1
      rw [norm_smul, Real.norm_eq_abs, hnorm, mul_one]
      rcases rpProj_eq_iff.mp h with h1 | h2
      · have h0 := congrArg (fun z : SmoothSphere (n + 1) => z.1 0) h1
        change (t : ℝ) = 1 at h0; rw [h0]; simp
      · have h0 := congrArg (fun z : SmoothSphere (n + 1) => z.1 0) h2
        change (t : ℝ) = -1 at h0; rw [h0]; simp
    induction a using Quotient.inductionOn with
    | h oa =>
      induction b using Quotient.inductionOn with
      | h ob =>
        cases oa with
        | inr _ => cases ob with
          | inr _ => rfl
          | inl d => exact (thomMk_eq_basepoint_of_norm_eq_one d ((hnp_iff d).mp hab.symm)).symm
        | inl d₁ => cases ob with
          | inr _ => exact thomMk_eq_basepoint_of_norm_eq_one d₁ ((hnp_iff d₁).mp hab)
          | inl d₂ =>
            by_cases h1 : ‖d₁.1.2‖ = 1
            · exact (thomMk_eq_thomMk_iff d₁ d₂).mpr
                (Or.inr ⟨h1, (hnp_iff d₂).mp (hab.symm.trans (hfDisk_bdry d₁ h1))⟩)
            · obtain ⟨⟨x₁, t₁⟩, rfl⟩ := hq_surj d₁
              obtain ⟨⟨x₂, t₂⟩, rfl⟩ := hq_surj d₂
              have hab' : ψ (x₁, t₁) = ψ (x₂, t₂) := by
                have h1' : fDisk (q (x₁, t₁)) = fDisk (q (x₂, t₂)) := hab
                rwa [hfDisk_q (x₁, t₁), hfDisk_q (x₂, t₂)] at h1'
              have hnorm1 : ‖x₁.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x₁.2
              have ht1_lt : (t₁ : ℝ) ^ 2 < 1 := by
                have hne : |(t₁ : ℝ)| ≠ 1 := fun ha => h1 (by
                  change ‖(t₁ : ℝ) • x₁.1‖ = 1; rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one, ha])
                have habs : |(t₁ : ℝ)| ≤ 1 := abs_le.mpr t₁.2
                have hlt : |(t₁ : ℝ)| < 1 := lt_of_le_of_ne habs hne
                nlinarith [sq_abs (t₁ : ℝ), abs_nonneg (t₁ : ℝ)]
              have hsq_pos : 0 < Real.sqrt (1 - (t₁ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by linarith)
              rcases rpProj_eq_iff.mp hab' with heq | hneg
              · have ht : (t₁ : ℝ) = (t₂ : ℝ) := congrArg (fun z : SmoothSphere (n + 1) => z.1 0) heq
                have hx : x₁ = x₂ := by
                  apply Subtype.ext; apply PiLp.ext; intro j
                  have hj := congrArg (fun z : SmoothSphere (n + 1) => z.1 j.succ) heq
                  change Real.sqrt (1 - (t₁ : ℝ) ^ 2) * x₁.1 j =
                    Real.sqrt (1 - (t₂ : ℝ) ^ 2) * x₂.1 j at hj
                  rw [← ht] at hj; exact mul_left_cancel₀ hsq_pos.ne' hj
                rw [hx, show t₁ = t₂ from Subtype.ext ht]
              · have ht : (t₁ : ℝ) = -(t₂ : ℝ) := congrArg (fun z : SmoothSphere (n + 1) => z.1 0) hneg
                have hx : x₁ = -x₂ := by
                  apply Subtype.ext; apply PiLp.ext; intro j
                  have hj := congrArg (fun z : SmoothSphere (n + 1) => z.1 j.succ) hneg
                  change Real.sqrt (1 - (t₁ : ℝ) ^ 2) * x₁.1 j =
                    -(Real.sqrt (1 - (t₂ : ℝ) ^ 2) * x₂.1 j) at hj
                  have hsq2 : (t₂ : ℝ) ^ 2 = (t₁ : ℝ) ^ 2 := by rw [ht]; ring
                  rw [hsq2, ← mul_neg] at hj; exact mul_left_cancel₀ hsq_pos.ne' hj
                have hpq : (q (x₁, t₁)).1.1 = (q (x₂, t₂)).1.1 := by
                  change rpProj n x₁ = rpProj n x₂; rw [hx, rpProj_neg]
                have hq_eq : q (x₁, t₁) = q (x₂, t₂) := by
                  apply Subtype.ext; refine Bundle.TotalSpace.ext hpq ?_
                  refine (Subtype.heq_iff_coe_eq (fun _ => by rw [hpq])).mpr ?_
                  change (t₁ : ℝ) • x₁.1 = (t₂ : ℝ) • x₂.1
                  have hx' : x₁.1 = -x₂.1 := congrArg Subtype.val hx
                  rw [hx', ht]; simp
                rw [hq_eq]
  have hf_surj : Function.Surjective f := by
    intro p
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective p
    by_cases hz : rpProj (n + 1) z = rpProj (n + 1) np
    · exact ⟨thomBasepoint _ _, hz.symm⟩
    · have hnorm : ‖z.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp z.2
      let w : EuclideanSpace ℝ (Fin (n + 1)) :=
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j => z.1 j.succ
      have hsplit : (z.1 0) ^ 2 + ‖w‖ ^ 2 = 1 := by
        have := norm_sq_sphereCons (z.1 0) w
        have heta : sphereCons (z.1 0) w = z.1 := by
          apply PiLp.ext; intro i; refine Fin.cases rfl (fun _ => rfl) i
        rw [heta, hnorm] at this; linarith
      have hw_ne : ‖w‖ ≠ 0 := fun hw0 => hz <| by
        have hwz : w = 0 := norm_eq_zero.mp hw0
        have hz0sq : (z.1 0) ^ 2 = 1 := by rw [hw0] at hsplit; linarith
        rcases sq_eq_one_iff.mp hz0sq with h1 | hneg1
        · apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
          refine Fin.cases (by simp [np, h1]) (fun j => ?_) i
          simpa [np, w] using congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u j) hwz
        · apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i
          refine Fin.cases (by simp [np, hneg1]) (fun j => ?_) i
          simpa [np, w] using congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u j) hwz
      have ht_icc : z.1 0 ∈ Set.Icc (-1 : ℝ) 1 := by
        have : (z.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
        exact ⟨by nlinarith, by nlinarith⟩
      let x : SmoothSphere n := ⟨‖w‖⁻¹ • w, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg w) hw_ne.symm)),
          inv_mul_cancel₀ hw_ne]⟩
      refine ⟨thomMk (q (x, ⟨z.1 0, ht_icc⟩)), ?_⟩
      change fDisk (q (x, ⟨z.1 0, ht_icc⟩)) = rpProj (n + 1) z
      rw [hfDisk_q (x, ⟨z.1 0, ht_icc⟩)]
      apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
      refine Fin.cases rfl (fun j => ?_) i
      have hsqrt : Real.sqrt (1 - (z.1 0) ^ 2) = ‖w‖ := by
        rw [show 1 - (z.1 0) ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
      change Real.sqrt (1 - (z.1 0) ^ 2) * (‖w‖⁻¹ * w j) = z.1 j.succ
      rw [hsqrt, ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]; rfl
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- Canonical homeomorphism `MO(1, n + 1) ≃ₜ ℝℙⁿ⁺¹`. -/
def moOneHomeomorphRealProj (n : ℕ) : MO 1 (n + 1) ≃ₜ RealProjManifold (n + 1) :=
  (moOneHomeomorphThomTautLine n).trans (thomTautLineHomeomorphRealProj n)

/-! ### Sanity Checks -/

/-- `MO(1, 2) ≃ₜ ℝℙ²`. -/
example : MO 1 2 ≃ₜ RealProjManifold 2 := moOneHomeomorphRealProj 1

/-- `Th(γ₁ over ℝℙ⁰) ≃ₜ ℝℙ¹`. -/
example : ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 0) ≃ₜ RealProjManifold 1 :=
  thomTautLineHomeomorphRealProj 0

end SymmetryPhysics.Topology.GeometricBordism.Thom
