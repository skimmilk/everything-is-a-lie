/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ConeSuspCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2Kunneth
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum

/-!
# Half-Smash Collars, Suspension Homeomorphism, and Mod-2 Künneth Isomorphism

Builds on `ConeSuspCohomology` and `Mod2Kunneth` to establish:

1. **Collars and Hausdorff quotients (`t2Space_of_collapseClosed`, `thomPointedCollar`,
   `halfSmashPointedCollar`):** constructs `PointedCollar` witnesses on Thom spaces and
   half-smash products and proves Hausdorffness of compact closed-set collapses.
2. **Half-smash suspension homeomorphism (`suspHalfSmashHomeo`):** proves
   `Σ(X_+ ∧ Y) ≃ₜ X_+ ∧ ΣY` for every compact Hausdorff space `X`.
3. **Half-smash relative cohomology (`halfSmashRelCohEquiv`):** identifies
   `H̃^m(X_+ ∧ Y, *; 𝔽₂) ≃ₗ H^m(X × Y, X × {y₀}; 𝔽₂)` for any `(Y, y₀)` with a `PointedCollar`.
4. **Relative cross product and Künneth (`relToAbs_prod_base_injective`, `relCrossProd`,
   `relCrossProd_sq_cartan`, `halfSmashKunnethEquiv`):** establishes the mod-2 Künneth
   isomorphism `⨁_{i+j=m} H^i(M; 𝔽₂) ⊗ H̃^j(Y, y₀; 𝔽₂) ≃ₗ H̃^m(M_+ ∧ Y, *; 𝔽₂)` with Cartan
   formula for every compact Hausdorff `d`-manifold `M` and compact Hausdorff `Y` with a collar.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Function Filter Topology Metric
open scoped BigOperators TensorProduct unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
  SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
  SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
  SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
  SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
  SymmetryPhysics.Topology.GeometricBordism.KanLoop
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
  SymmetryPhysics.Topology.GeometricBordism.Kunneth
  SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
  SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology

namespace SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth

/-! ### 1. Hausdorff Collapse Criterion and Pointed Collars on `ThomSpace` and `HalfSmash` -/

section CollarsAndHausdorff

private lemma pos_comb_one {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 < t) :
    0 < (1 - u) + u * t := by
  by_cases h : u = 0
  · rw [h]; norm_num
  · have hu : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h); nlinarith

/-- Radial collar on any Thom space `ThomSpace F E` with continuous fiber norm. -/
def thomPointedCollar {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    PointedCollar (ThomSpace F E) (thomBasepoint F E) := by
  let hD : I × DiskBundle F E → DiskBundle F E := fun sp =>
    ⟨Bundle.TotalSpace.mk' F sp.2.1.1 (((1 - sp.1.1) + sp.1.1 * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2), by
      have hm : (0 : ℝ) < max (1 / 2) ‖sp.2.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hc : 0 < (1 - sp.1.1) + sp.1.1 * (1 / max (1 / 2) ‖sp.2.1.2‖) :=
        pos_comb_one sp.1.2.1 sp.1.2.2 (one_div_pos.mpr hm)
      change ‖((1 - sp.1.1) + sp.1.1 * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, add_mul, mul_assoc, one_div_mul_eq_div]
      have h1 : ‖sp.2.1.2‖ / max (1 / 2) ‖sp.2.1.2‖ ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
      nlinarith [sp.1.2.1, sp.1.2.2, sp.2.2]⟩
  have hD_cont : Continuous hD :=
    (continuous_bundle_smul E
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add <|
        (continuous_subtype_val.comp continuous_fst).mul <| continuous_const.div
          (continuous_const.max (hnorm.comp (continuous_subtype_val.comp continuous_snd)))
          fun sp => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hD_norm : ∀ (u : I) (p : DiskBundle F E),
      ‖(hD (u, p)).1.2‖ = (1 - u.1) * ‖p.1.2‖ + u.1 * (‖p.1.2‖ / max (1 / 2) ‖p.1.2‖) := fun u p => by
    have hm : (0 : ℝ) < max (1 / 2) ‖p.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc : 0 < (1 - u.1) + u.1 * (1 / max (1 / 2) ‖p.1.2‖) := pos_comb_one u.2.1 u.2.2 (one_div_pos.mpr hm)
    change ‖((1 - u.1) + u.1 * (1 / max (1 / 2) ‖p.1.2‖)) • p.1.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, add_mul, mul_assoc, one_div_mul_eq_div]
  have hD_sph : ∀ u p, ‖p.1.2‖ = 1 → ‖(hD (u, p)).1.2‖ = 1 := fun u p hp => by
    rw [hD_norm, hp, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]; ring
  let hT_raw : (DiskBundle F E ⊕ PUnit.{1}) × I → ThomSpace F E := fun ps =>
    match ps.1 with
    | Sum.inl p => thomMk (hD (ps.2, p))
    | Sum.inr _ => thomBasepoint F E
  have hT_raw_cont : Continuous hT_raw :=
    ((Continuous.sumElim (continuous_thomMk.comp (hD_cont.comp continuous_swap)) continuous_const).comp
      (@Homeomorph.sumProdDistrib (DiskBundle F E) PUnit.{1} I _ _ _).continuous).congr fun ⟨a, _⟩ => by cases a <;> rfl
  let hT_swap : ThomSpace F E × I → ThomSpace F E := fun xs =>
    Quotient.liftOn xs.1 (fun a => hT_raw (a, xs.2)) fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩; · rfl
      cases a with
      | inl p => cases b with
        | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph _ p ha)).trans (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph _ p' hb)).symm
        | inr _ => exact thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph _ p ha)
      | inr _ => cases b with
        | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph _ p' hb)).symm
        | inr _ => rfl
  have hT_swap_cont : Continuous hT_swap := (isQuotientMap_quotient_mk' (s := thomSetoid F E)).continuous_lift_prod_left hT_raw_cont
  let UT : Set (ThomSpace F E) := Set.ofPred fun x => ∀ p : DiskBundle F E, thomMk p = x → (1 / 2 : ℝ) < ‖p.1.2‖
  let ZT : Set (ThomSpace F E) := Set.ofPred fun x => ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖
  refine
    { U := UT, Z := ZT, H := ⟨fun ux => hT_swap (ux.2, ux.1), hT_swap_cont.comp continuous_swap⟩
      isOpen_U := by
        change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' UT); rw [isOpen_sum_iff]
        refine ⟨?_, by convert isOpen_univ; ext _; exact iff_of_true (fun p hp => by rw [(thomMk_eq_basepoint_iff p).mp hp]; norm_num) trivial⟩
        have hpre : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' UT) = Set.ofPred (fun p : DiskBundle F E => (1 / 2 : ℝ) < ‖p.1.2‖) :=
          Set.ext fun p => ⟨fun h => h p rfl, fun hp q hq => ((thomMk_eq_thomMk_iff q p).mp hq).elim (fun h => h ▸ hp) fun h => by linarith⟩
        rw [hpre]; exact isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
      isClosed_Z := by
        rw [← isOpen_compl_iff]; change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' (ZTᶜ : Set (ThomSpace F E)))
        have hcomp : Quotient.mk (thomSetoid F E) ⁻¹' (ZTᶜ : Set (ThomSpace F E)) = (Quotient.mk (thomSetoid F E) ⁻¹' ZT)ᶜ := rfl
        rw [hcomp, isOpen_compl_iff, isClosed_sum_iff]
        refine ⟨?_, by convert isClosed_univ; ext _; exact iff_of_true (fun p hp => by rw [(thomMk_eq_basepoint_iff p).mp hp]; norm_num) trivial⟩
        have hpre : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' ZT) = Set.ofPred (fun p : DiskBundle F E => (3 / 4 : ℝ) ≤ ‖p.1.2‖) :=
          Set.ext fun p => ⟨fun h => h p rfl, fun hp q hq => ((thomMk_eq_thomMk_iff q p).mp hq).elim (fun h => h ▸ hp) fun h => by linarith⟩
        rw [hpre]; exact isClosed_le continuous_const (hnorm.comp continuous_subtype_val)
      base_mem_Z := fun p hp => by rw [(thomMk_eq_basepoint_iff p).mp hp]; norm_num
      Z_sub_U := fun x hx p hp => lt_of_lt_of_le (by norm_num) (hx p hp)
      H_zero := fun x => Quotient.inductionOn x fun a => match a with
        | Sum.inl ⟨⟨b, v⟩, _⟩ => congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD]))))
        | Sum.inr _ => rfl
      H_base := fun _ => rfl
      H_maps_U := fun u x => Quotient.inductionOn x fun a ha => match a with
        | Sum.inr _ => fun p hp => by rw [(thomMk_eq_basepoint_iff p).mp hp]; norm_num
        | Sum.inl p => fun q hq => by
          have hp : (1 / 2 : ℝ) < ‖p.1.2‖ := ha p rfl
          rcases (thomMk_eq_thomMk_iff q (hD (u, p))).mp hq with rfl | ⟨h1, _⟩
          · rw [hD_norm, max_eq_right hp.le, div_self (by linarith)]
            by_cases hu1 : u.1 = 1
            · rw [hu1]; norm_num
            · have : 0 < 1 - u.1 := sub_pos.mpr (lt_of_le_of_ne u.2.2 hu1); nlinarith [u.2.1]
          · linarith
      H_one_U := fun x => Quotient.inductionOn x fun a ha => match a with
        | Sum.inr _ => rfl
        | Sum.inl p => thomMk_eq_basepoint_of_norm_eq_one _ (by
          have hp : (1 / 2 : ℝ) < ‖p.1.2‖ := ha p rfl; rw [hD_norm, max_eq_right hp.le, div_self (by linarith)]; simp) }

/-- A `PointedCollar` on `(Y, y₀)` induces one on `HalfSmash X Y y₀` for any space `X`. -/
def halfSmashPointedCollar (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀) :
    PointedCollar (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀) := by
  let hRaw : ((X × Y) ⊕ PUnit.{1}) × I → HalfSmash X Y y₀ := fun ps =>
    match ps.1 with
    | Sum.inl xy => halfSmashMk xy.1 (c.H (ps.2, xy.2))
    | Sum.inr _ => halfSmashBasepoint X Y y₀
  have hRaw_cont : Continuous hRaw :=
    ((Continuous.sumElim (continuous_halfSmashMk.comp <| (continuous_fst.comp continuous_fst).prodMk
      (c.H.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) continuous_const).comp
      (@Homeomorph.sumProdDistrib (X × Y) PUnit.{1} I _ _ _).continuous).congr fun ⟨a, _⟩ => by cases a <;> rfl
  let hSwap : HalfSmash X Y y₀ × I → HalfSmash X Y y₀ := fun xs =>
    Quotient.liftOn xs.1 (fun a => hRaw (a, xs.2)) fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩; · rfl
      cases a with
      | inl xy => cases b with
        | inl xy' => change halfSmashMk xy.1 (c.H (xs.2, xy.2)) = halfSmashMk xy'.1 (c.H (xs.2, xy'.2))
                     rw [show xy.2 = y₀ from ha, show xy'.2 = y₀ from hb, c.H_base, halfSmashMk_base, halfSmashMk_base]
        | inr _ => change halfSmashMk xy.1 (c.H (xs.2, xy.2)) = halfSmashBasepoint X Y y₀
                   rw [show xy.2 = y₀ from ha, c.H_base, halfSmashMk_base]
      | inr _ => cases b with
        | inl xy' => change halfSmashBasepoint X Y y₀ = halfSmashMk xy'.1 (c.H (xs.2, xy'.2))
                     rw [show xy'.2 = y₀ from hb, c.H_base, halfSmashMk_base]
        | inr _ => rfl
  have hSwap_cont : Continuous hSwap := (isQuotientMap_quotient_mk' (s := halfSmashSetoid X Y y₀)).continuous_lift_prod_left hRaw_cont
  let UH : Set (HalfSmash X Y y₀) := Set.ofPred fun q => ∀ x y, halfSmashMk x y = q → y ∈ c.U
  let ZH : Set (HalfSmash X Y y₀) := Set.ofPred fun q => ∀ x y, halfSmashMk x y = q → y ∈ c.Z
  refine ⟨UH, ZH, ⟨fun uq => hSwap (uq.2, uq.1), hSwap_cont.comp continuous_swap⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsOpen (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' UH); rw [isOpen_sum_iff]
    refine ⟨?_, by convert isOpen_univ; ext _; exact iff_of_true (fun x y h => by rw [(halfSmashMk_eq_basepoint_iff x y).mp h]; exact c.Z_sub_U c.base_mem_Z) trivial⟩
    have hpre : Sum.inl ⁻¹' (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' UH) = Prod.snd ⁻¹' c.U := Set.ext fun ⟨x, y⟩ =>
      ⟨fun h => h x y rfl, fun hy x' y' h' => (Quotient.exact h').elim (fun heq => by cases heq; exact hy)
        fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.Z_sub_U c.base_mem_Z⟩
    rw [hpre]; exact c.isOpen_U.preimage continuous_snd
  · rw [← isOpen_compl_iff]; change IsOpen (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' (ZHᶜ : Set (HalfSmash X Y y₀)))
    have hcomp : Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' (ZHᶜ : Set (HalfSmash X Y y₀)) =
        (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' ZH)ᶜ := rfl
    rw [hcomp, isOpen_compl_iff, isClosed_sum_iff]
    refine ⟨?_, by convert isClosed_univ; ext _; exact iff_of_true (fun x y h => by rw [(halfSmashMk_eq_basepoint_iff x y).mp h]; exact c.base_mem_Z) trivial⟩
    have hpre : Sum.inl ⁻¹' (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' ZH) = Prod.snd ⁻¹' c.Z := Set.ext fun ⟨x, y⟩ =>
      ⟨fun h => h x y rfl, fun hy x' y' h' => (Quotient.exact h').elim (fun heq => by cases heq; exact hy)
        fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.base_mem_Z⟩
    rw [hpre]; exact c.isClosed_Z.preimage continuous_snd
  · exact fun x y h => by rw [(halfSmashMk_eq_basepoint_iff x y).mp h]; exact c.base_mem_Z
  · exact fun q hq x y h => c.Z_sub_U (hq x y h)
  · exact fun q => Quotient.inductionOn q fun a => match a with
      | Sum.inl ⟨x, y⟩ => congrArg (halfSmashMk x) (c.H_zero y)
      | Sum.inr _ => rfl
  · exact fun _ => rfl
  · exact fun u q => Quotient.inductionOn q fun a ha => match a with
      | Sum.inr _ => fun x y h => by rw [(halfSmashMk_eq_basepoint_iff x y).mp h]; exact c.Z_sub_U c.base_mem_Z
      | Sum.inl ⟨x, y⟩ => fun x' y' h' => (Quotient.exact h').elim (fun heq => by cases heq; exact c.H_maps_U u y (ha x y rfl))
          fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.Z_sub_U c.base_mem_Z
  · exact fun q => Quotient.inductionOn q fun a ha => match a with
      | Sum.inr _ => rfl
      | Sum.inl ⟨x, y⟩ => by change halfSmashMk x (c.H (1, y)) = _; rw [c.H_one_U y (ha x y rfl), halfSmashMk_base]

end CollarsAndHausdorff

/-! ### 2. Half-Smash Suspension Homeomorphism and Relative Cohomology -/

section HalfSmashTopology

/-- Whitehead's quotient-product lemma for a compact Hausdorff left factor `X`. -/
lemma isQuotientMap_prodMap_left_compact {X A B : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace A] [TopologicalSpace B] {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map (id : X → X) q) :=
  ⟨⟨TopologicalSpace.ext_iff.mpr fun U => by
      simp only [isOpen_coinduced]
      refine ⟨fun hU => hU.preimage (continuous_id.prodMap hq.continuous), fun hpre =>
        isOpen_iff_mem_nhds.mpr fun ⟨x, b⟩ hxb => ?_⟩
      obtain ⟨a₀, rfl⟩ := hq.surjective b
      have hUx : IsOpen (Set.ofPred fun x' : X => (x', q a₀) ∈ U) := hpre.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ := exists_mem_nhds_isClosed_subset (hUx.mem_nhds hxb)
      let V : Set B := Set.ofPred fun b' => ∀ x' ∈ K, (x', b') ∈ U
      have hV_open : IsOpen V := hq.isOpen_preimage.mp <| isOpen_iff_mem_nhds.mpr fun a ha => by
        obtain ⟨U₁, W, _, hW_open, hKsub, haW, hKW⟩ :=
          generalized_tube_lemma hK_closed.isCompact (isCompact_singleton (x := a)) hpre
            (by rintro ⟨x', a'⟩ ⟨hx', h1⟩; obtain rfl : a' = a := h1; exact ha x' hx')
        exact Filter.mem_of_superset (hW_open.mem_nhds (haW rfl)) fun a' ha' x' hx' =>
          hKW (Set.mk_mem_prod (hKsub hx') ha')
      exact Filter.mem_of_superset (prod_mem_nhds hK_nhds (hV_open.mem_nhds fun x' hx' => hK_sub hx'))
        fun ⟨x', b'⟩ ⟨hx', hb'⟩ => hb' x' hx'⟩,
    Function.surjective_id.prodMap hq.surjective⟩

/-- For compact Hausdorff `X`, `suspHalfSmashToHalfSmashSusp : Σ(X_+ ∧ Y) → X_+ ∧ ΣY` is a homeomorphism. -/
def suspHalfSmashHomeo (X Y : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] (y₀ : Y) :
    ReducedSuspension (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀) ≃ₜ
      HalfSmash X (ReducedSuspension Y y₀) (suspBasepoint y₀) := by
  let invFun : HalfSmash X (ReducedSuspension Y y₀) (suspBasepoint y₀) →
      ReducedSuspension (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀) :=
    halfSmashLift (suspBasepoint (halfSmashBasepoint X Y y₀))
      (fun p => Quotient.liftOn p.2 (fun ys => suspMk (halfSmashBasepoint X Y y₀) (halfSmashMk p.1 ys.1) ys.2)
        fun a b h => h.elim (fun heq => by subst heq; rfl) fun ⟨ha, hb⟩ => by
          have hbd : ∀ r : Y × I, isSuspBoundary y₀ r →
              suspMk (halfSmashBasepoint X Y y₀) (halfSmashMk p.1 r.1) r.2 = suspBasepoint (halfSmashBasepoint X Y y₀) :=
            fun r hr => suspMk_eq_basepoint (x₀ := halfSmashBasepoint X Y y₀)
              (hr.imp (fun h1 => by rw [h1, halfSmashMk_base]) id)
          rw [hbd a ha, hbd b hb])
      (fun _ => suspMk_eq_basepoint (x₀ := halfSmashBasepoint X Y y₀) (Or.inl (halfSmashMk_base _)))
  have hinv_cont : Continuous invFun := by
    refine Continuous.quotient_lift (s := halfSmashSetoid X (ReducedSuspension Y y₀) (suspBasepoint y₀)) ?_ _
    refine Continuous.sumElim ?_ continuous_const
    have hq : IsQuotientMap (Prod.map (id : X → X) (fun p => (Quotient.mk (suspSetoid Y y₀) p : ReducedSuspension Y y₀))) :=
      isQuotientMap_prodMap_left_compact (isQuotientMap_quotient_mk' (s := suspSetoid Y y₀))
    exact hq.continuous_iff.mpr <| (continuous_quotient_mk' (s := suspSetoid (HalfSmash X Y y₀) (halfSmashBasepoint X Y y₀))).comp <|
      (continuous_halfSmashMk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  exact
    { toFun := suspHalfSmashToHalfSmashSusp X Y y₀, invFun := invFun
      left_inv := fun z => Quotient.inductionOn z fun ⟨q, s⟩ => Quotient.inductionOn q fun o => by
        cases o with | inl p => rfl | inr _ => exact (suspMk_eq_basepoint (x₀ := halfSmashBasepoint X Y y₀) (Or.inl rfl)).symm
      right_inv := fun z => Quotient.inductionOn z fun o => by
        cases o with | inr _ => rfl | inl p => rcases p with ⟨x, w⟩; exact Quotient.inductionOn w fun ⟨_, _⟩ => rfl
      continuous_toFun := (suspHalfSmashToHalfSmashSusp X Y y₀).continuous, continuous_invFun := hinv_cont }

/-- Relative cohomology comparison `H̃^m(HalfSmash X Y y₀, *; 𝔽₂) ≃ₗ H^m(X × Y, X × {y₀}; 𝔽₂)`
for any space `X` and any `(Y, y₀)` with a `PointedCollar`. -/
def halfSmashRelCohEquiv (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
    (c : PointedCollar Y y₀) (m : ℕ) :
    topRelCohomology (HalfSmash X Y y₀) {halfSmashBasepoint X Y y₀} m ≃ₗ[ZMod 2]
      topRelCohomology (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m := by
  let cH := halfSmashPointedCollar X c
  let q : C(X × Y, HalfSmash X Y y₀) := ⟨fun p => halfSmashMk p.1 p.2, continuous_halfSmashMk⟩
  have hq_base : Set.MapsTo q (Set.univ ×ˢ ({y₀} : Set Y)) {halfSmashBasepoint X Y y₀} := by
    rintro ⟨x, y⟩ ⟨_, hy⟩; change halfSmashMk x y = halfSmashBasepoint X Y y₀
    have hy' : y = y₀ := Set.mem_singleton_iff.mp hy; rw [hy']; exact halfSmashMk_base x
  have hq_U : Set.MapsTo q (Set.univ ×ˢ c.U) cH.U := fun ⟨x, y⟩ ⟨_, hy⟩ x' y' h' =>
    (Quotient.exact h').elim (fun heq => by cases heq; exact hy) fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.Z_sub_U c.base_mem_Z
  have hBaseP_sub : ((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) ⊆ (Set.univ : Set X) ×ˢ c.U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩; have hy' : y = y₀ := Set.mem_singleton_iff.mp hy
    exact ⟨trivial, by change y ∈ c.U; rw [hy']; exact c.Z_sub_U c.base_mem_Z⟩
  have hBaseH_sub : ({halfSmashBasepoint X Y y₀} : Set (HalfSmash X Y y₀)) ⊆ cH.U := by rintro _ rfl; exact cH.Z_sub_U cH.base_mem_Z
  let HP : C(I × (X × Y), X × Y) := ⟨fun p => (p.2.1, c.H (p.1, p.2.2)),
    (continuous_fst.comp continuous_snd).prodMk (c.H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  let qExc : ↥((Set.univ ×ˢ c.Z : Set (X × Y))ᶜ) → ↥(cH.Zᶜ : Set (HalfSmash X Y y₀)) :=
    fun p => ⟨q p.1, fun h => p.2 ⟨trivial, h p.1.1 p.1.2 rfl⟩⟩
  have hqExc_bij : Function.Bijective qExc :=
    ⟨fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, _⟩ hab => Subtype.ext <|
      (Quotient.exact (congrArg Subtype.val hab)).elim (fun heq => by cases heq; rfl)
        fun ⟨h1, _⟩ => False.elim (h₁ ⟨trivial, (show y₁ = y₀ from h1) ▸ c.base_mem_Z⟩),
     fun ⟨w, hw⟩ => Quotient.inductionOn w (fun a ha => match a with
       | Sum.inr _ => False.elim (ha cH.base_mem_Z)
       | Sum.inl ⟨x, y⟩ => ⟨⟨(x, y), fun ⟨_, hy⟩ => ha fun x' y' h' =>
           (Quotient.exact h').elim (fun heq => by cases heq; exact hy) fun ⟨h1, _⟩ => (show y' = y₀ from h1) ▸ c.base_mem_Z⟩, rfl⟩) hw⟩
  have hqExc_open : IsOpenMap qExc := fun V hV => by
    obtain ⟨W, hW_open, hWV⟩ := isOpen_induced_iff.mp hV
    have hH_open : IsOpen (q '' (W ∩ (Set.univ ×ˢ c.Z)ᶜ)) := by
      change IsOpen (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' _); rw [isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have hpre : Sum.inl ⁻¹' (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' (q '' (W ∩ (Set.univ ×ˢ c.Z)ᶜ))) =
            W ∩ (Set.univ ×ˢ c.Z)ᶜ := Set.ext fun ⟨x, y⟩ =>
          ⟨fun ⟨⟨x', y'⟩, ⟨hW', hZ'⟩, h'⟩ => (Quotient.exact h').elim (fun heq => by cases heq; exact ⟨hW', hZ'⟩)
              fun ⟨h1, _⟩ => False.elim (hZ' ⟨trivial, (show y' = y₀ from h1) ▸ c.base_mem_Z⟩), fun h => ⟨(x, y), h, rfl⟩⟩
        convert hW_open.inter (isClosed_univ.prod c.isClosed_Z).isOpen_compl; exact hpre
      · convert isOpen_empty; ext _
        exact iff_of_false (fun ⟨⟨x, y⟩, ⟨_, hZ⟩, h⟩ => hZ ⟨trivial, ((halfSmashMk_eq_basepoint_iff x y).mp h) ▸ c.base_mem_Z⟩) id
    refine isOpen_induced_iff.mpr ⟨q '' (W ∩ (Set.univ ×ˢ c.Z)ᶜ), hH_open, Set.ext fun ⟨w, hw⟩ =>
      ⟨fun ⟨p, ⟨hpW, hpZ⟩, hp⟩ => ⟨⟨p, hpZ⟩, by rw [← hWV]; exact hpW, Subtype.ext hp⟩,
       fun ⟨⟨p, hpZ⟩, hpV, hp⟩ => ⟨p, ⟨by rw [← hWV] at hpV; exact hpV, hpZ⟩, congrArg Subtype.val hp⟩⟩⟩
  let eExc := (Equiv.ofBijective qExc hqExc_bij).toHomeomorphOfContinuousOpen (q.continuous.comp continuous_subtype_val |>.subtype_mk _) hqExc_open
  exact LinearEquiv.ofBijective (topRelCohomologyMap q hq_base m) <|
    relCoh_bijective_of_excision_collar q hq_base hq_U hBaseP_sub hBaseH_sub
      (by rw [(isClosed_univ.prod c.isClosed_Z).closure_eq, (isOpen_univ.prod c.isOpen_U).interior_eq]; exact fun _ ⟨_, hy⟩ => ⟨trivial, c.Z_sub_U hy⟩)
      (by rw [cH.isClosed_Z.closure_eq, cH.isOpen_U.interior_eq]; exact cH.Z_sub_U)
      (pairDeform_relCoh_bijective hBaseP_sub HP (fun ⟨_, y⟩ => Prod.ext rfl (c.H_zero y))
        (fun u _ ⟨_, hy⟩ => ⟨trivial, c.H_maps_U u _ hy⟩)
        (fun u p ⟨_, hy⟩ => ⟨trivial, by change c.H (u, p.2) = y₀; rw [Set.mem_singleton_iff.mp hy, c.H_base]⟩)
        (fun _ ⟨_, hy⟩ => ⟨trivial, c.H_one_U _ hy⟩) m)
      (pairDeform_relCoh_bijective hBaseH_sub cH.H cH.H_zero cH.H_maps_U
        (fun u _ hx => by rw [Set.mem_singleton_iff.mp hx, cH.H_base]; rfl) (fun x hx => cH.H_one_U x hx) m)
      eExc (fun _ => rfl) (fun p => ⟨fun hp => hq_U hp, fun hp => ⟨trivial, hp p.1.1 p.1.2 rfl⟩⟩)

end HalfSmashTopology

/-! ### 3. Relative Cross Product, Cartan Formula, and Half-Smash Mod-2 Künneth -/

section RelativeCrossProductKunneth

/-- `relToAbs : H^m(X × Y, X × {y₀}; 𝔽₂) →ₗ H^m(X × Y; 𝔽₂)` is injective for every `X, Y, y₀`. -/
theorem relToAbs_prod_base_injective (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) (m : ℕ) :
    Function.Injective (relToAbs (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) m) := by
  let rS := topSSetMap (⟨fun p : X × Y => (p.1, y₀), continuous_fst.prodMk continuous_const⟩ : C(X × Y, X × Y))
  rw [← LinearMap.ker_eq_bot]; ext z; refine Quotient.inductionOn' z fun α => ?_
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero]⟩
  change Mod2CapProduct.cohomologyMk (topSSet (X × Y)) m ⟨α.1, α.2.2⟩ = 0 at h0
  rw [Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  change Mod2CapProduct.relCohomologyMk _ _ m α = 0
  rw [Mod2CapProduct.relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  cases m with
  | zero =>
    rw [coboundaries, Submodule.mem_bot] at h0; rw [relCoboundaries, Submodule.mem_bot]
    exact Subtype.ext (show α.1 = 0 from congrArg Subtype.val h0)
  | succ k =>
    rw [coboundaries, LinearMap.mem_range] at h0; rcases h0 with ⟨β, hβ⟩
    rw [relCoboundaries, LinearMap.mem_range]
    refine ⟨⟨β + cochainMap rS k β, (relCochains_mem_iff _ _ _).mpr fun s hs => ?_⟩, Subtype.ext ?_⟩
    · have hrs : rS.app (op ⦋k⦌) s = s := by
        apply ((TopCat.of (X × Y)).toSSetObjEquiv (op ⦋k⦌)).injective; apply ContinuousMap.ext; intro t
        exact Prod.ext rfl (Set.mem_singleton_iff.mp (hs ⟨t, rfl⟩).2).symm
      change β s + β (rS.app (op ⦋k⦌) s) = 0; rw [hrs, CharTwo.add_self_eq_zero]
    · change Mod2CapProduct.coboundary _ k (β + cochainMap rS k β) = α.1
      rw [map_add, ← cochainMap_coboundary, show Mod2CapProduct.coboundary _ k β = α.1 from congrArg Subtype.val hβ]
      funext s; change α.1 s + α.1 (rS.app (op ⦋k + 1⦌) s) = α.1 s
      have hr : rS.app (op ⦋k + 1⦌) s ∈ (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))).obj (op ⦋k + 1⦌) :=
        fun _ ⟨t, ht⟩ => ht ▸ ⟨trivial, rfl⟩
      rw [(relCochains_mem_iff _ _ α.1).mp α.2.1 _ hr, add_zero]

/-- Relative cross product `H^p(X; 𝔽₂) →ₗ H̃^q(Y, topPt y₀; 𝔽₂) →ₗ H^{p+q}(X × Y, X × {y₀}; 𝔽₂)`. -/
def relCrossProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) {p q : ℕ} :
    topCohomology X p →ₗ[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) q →ₗ[ZMod 2]
      topRelCohomology (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) (p + q) :=
  (((cupRelRight (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) (p := p) (q := q)).comp
    (Mod2CapProduct.cohomologyMap (topSSetMap (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))) p)).flip.comp
    ((topRelCohomologyMap (A := Set.univ ×ˢ ({y₀} : Set Y)) (B := {y₀})
      (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (fun _ h => h.2) q).comp
      (reducedCohomologyEquivTopRel Y y₀ q).toLinearMap)).flip

lemma relToAbs_relCrossProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) {p q : ℕ}
    (a : topCohomology X p) (b : ReducedCohomology (topSSet Y) (topPt y₀) q) :
    relToAbs (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) (p + q) (relCrossProd y₀ a b) =
      crossProd a ((ssetCohomologyEquiv (topSSet Y) q).symm (reducedToAbs (topSSet Y) (topPt y₀) q b)) :=
  Quotient.inductionOn' a fun _ => Submodule.Quotient.induction_on _ b fun _ => rfl

/-- Cartan formula for `relCrossProd`. -/
theorem relCrossProd_sq_cartan {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y)
    (p q k : ℕ) (a : topCohomology X p) (b : ReducedCohomology (topSSet Y) (topPt y₀) q) :
    relSq (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) (p + q) k (relCrossProd y₀ a b) =
      ∑ r : Fin (k + 1), relCohomologyCast (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)))
        (by have := r.isLt; omega : (p + r.1) + (q + (k - r.1)) = (p + q) + k)
        (relCrossProd y₀ (ssetSq (topSSet X) p r.1 a) (reducedSq (topSSet Y) (topPt y₀) q (k - r.1) b)) := by
  apply relToAbs_prod_base_injective X Y y₀ ((p + q) + k)
  have hrelSq : ∀ z, relToAbs (topSSet (X × Y)) (subspaceSubcomplex (X × Y) (Set.univ ×ˢ ({y₀} : Set Y))) ((p + q) + k)
      (relSq _ _ (p + q) k z) = ssetSq (topSSet (X × Y)) (p + q) k (relToAbs _ _ (p + q) z) := fun z =>
    Quotient.inductionOn' z fun α => by
      change relToAbs _ _ ((p + q) + k) (relSq _ _ (p + q) k (Mod2CapProduct.relCohomologyMk _ _ (p + q) α)) = _
      by_cases hk : k ≤ p + q
      · rw [relSq_mk_of_le _ _ hk]; exact (ssetSq_mk_of_le (topSSet (X × Y)) hk ⟨α.1, α.2.2⟩).symm
      · rw [relSq_of_gt _ _ (Nat.lt_of_not_ge hk), map_zero]; exact (ssetSq_of_gt _ (Nat.lt_of_not_ge hk) _).symm
  rw [hrelSq, relToAbs_relCrossProd, ssetSq_crossProd_cartan, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : topRelCohomology (X × Y) (Set.univ ×ˢ ({y₀} : Set Y)) a₁),
      relToAbs _ _ a₂ (relCohomologyCast _ _ h z) = Mod2CapProduct.cohomologyCast _ h (relToAbs _ _ a₁ z) := by
    rintro _ _ rfl _; rfl
  rw [hcast, relToAbs_relCrossProd, reducedToAbs_reducedSq]
  simp only [ssetSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

private lemma tensorMap_id_injective {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    (g : B →ₗ[ZMod 2] C) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map (LinearMap.id (R := ZMod 2) (M := A)) g) := by
  obtain ⟨r, hr⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  intro x y hxy
  have := congrArg (TensorProduct.map (LinearMap.id (R := ZMod 2) (M := A)) r) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hr, TensorProduct.map_id] at this
  exact this

private lemma tensorMap_id_surjective {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    (g : B →ₗ[ZMod 2] C) (hg : Function.Surjective g) :
    Function.Surjective (TensorProduct.map (LinearMap.id (R := ZMod 2) (M := A)) g) := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a c => obtain ⟨b, rfl⟩ := hg c; exact ⟨a ⊗ₜ[ZMod 2] b, rfl⟩
  | add x y hx hy => obtain ⟨ux, rfl⟩ := hx; obtain ⟨uy, rfl⟩ := hy; exact ⟨ux + uy, map_add _ _ _⟩

private def redToAbsCoh (Y : Type) [TopologicalSpace Y] (y₀ : Y) (q : ℕ) :
    ReducedCohomology (topSSet Y) (topPt y₀) q →ₗ[ZMod 2] topCohomology Y q :=
  (ssetCohomologyEquiv (topSSet Y) q).symm.toLinearMap.comp (reducedToAbs (topSSet Y) (topPt y₀) q)

private lemma redToAbsCoh_injective (Y : Type) [TopologicalSpace Y] (y₀ : Y) (q : ℕ) :
    Function.Injective (redToAbsCoh Y y₀ q) :=
  (ssetCohomologyEquiv (topSSet Y) q).symm.injective.comp (reducedToAbs_injective (topSSet Y) (topPt y₀) q)

private lemma redToAbsCoh_surj_pos (Y : Type) [TopologicalSpace Y] (y₀ : Y) (q : ℕ) (hq : 0 < q) :
    Function.Surjective (redToAbsCoh Y y₀ q) := fun y => by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  refine Quotient.inductionOn' y fun α => ?_
  have hodd : ∀ t : ℕ, ((2 * t + 1 : ℕ) : ZMod 2) = 1 := fun t => by
    push_cast; rw [show (2 : ZMod 2) = 0 by decide]; ring
  by_cases hpar : Even k
  · rcases hpar with ⟨t, rfl⟩
    have h0 : α.1 (constSimplex (topSSet Y) (topPt y₀) ⦋t + t + 1⦌) = 0 := by
      have hd := congrFun α.2 (constSimplex (topSSet Y) (topPt y₀) ⦋t + t + 2⦌)
      change (∑ i : Fin (t + t + 3), α.1 ((topSSet Y).map (SimplexCategory.δ i).op (constSimplex _ _ ⦋t + t + 2⦌))) = 0 at hd
      simp_rw [constSimplex_map] at hd; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
      rw [show t + t + 3 = 2 * (t + 1) + 1 by omega, hodd, one_mul] at hd; exact hd
    exact ⟨reducedCohomologyMk _ _ (t + t + 1) ⟨α.1, h0, α.2⟩, rfl⟩
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hpar
    let c0 := α.1 (constSimplex (topSSet Y) (topPt y₀) ⦋k + 1⦌)
    let α' := α.1 + Mod2CapProduct.coboundary (topSSet Y) k (fun _ => c0)
    have hα'0 : α' (constSimplex (topSSet Y) (topPt y₀) ⦋k + 1⦌) = 0 := by
      change c0 + ∑ _ : Fin (k + 2), c0 = 0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show k + 2 = 2 * (t + 1) + 1 by omega, hodd, one_mul, CharTwo.add_self_eq_zero]
    refine ⟨reducedCohomologyMk _ _ (k + 1) ⟨α', hα'0, by
      change Mod2CapProduct.coboundary _ (k + 1) (α.1 + _) = 0; rw [map_add, α.2, coboundary_coboundary, add_zero]⟩, ?_⟩
    change Mod2CapProduct.cohomologyMk _ (k + 1) ⟨α.1 + Mod2CapProduct.coboundary _ k (fun _ => c0), _⟩ = Mod2CapProduct.cohomologyMk _ (k + 1) α
    rw [← sub_eq_zero, ← map_sub]; change Mod2CapProduct.cohomologyMk _ (k + 1) _ = 0
    rw [Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, coboundaries, LinearMap.mem_range]
    exact ⟨fun _ => c0, Subtype.ext (funext fun s => by change _ = α.1 s + _ - α.1 s; rw [add_sub_cancel_left]; rfl)⟩

private def evalPt0 (Y : Type) [TopologicalSpace Y] (y₀ : Y) : topCohomology Y 0 →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ _ ⟨⟨fun α => α.1 (topPt y₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    fun α hα => by rw [LinearMap.mem_ker]; rw [coboundaries, Submodule.mem_bot] at hα; rw [hα]; rfl

private def projRed0 (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    topCohomology Y 0 →ₗ[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) 0 :=
  have hconst0 : constSimplex (topSSet Y) (topPt y₀) ⦋0⦌ = topPt y₀ := by
    apply ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
    rw [topSSetObjEquiv_constSimplex, show t = default from Subsingleton.elim _ _]
    exact ((TopCat.toSSetObj₀Equiv (X := TopCat.of Y)).apply_symm_apply y₀).symm
  Submodule.liftQ _ ⟨⟨fun α => reducedCohomologyMk _ _ 0 ⟨α.1 + (α.1 (topPt y₀)) • cochainOne (topSSet Y),
      by change α.1 (constSimplex _ _ ⦋0⦌) + α.1 (topPt y₀) * 1 = 0; rw [hconst0, mul_one, CharTwo.add_self_eq_zero],
      by change Mod2CapProduct.coboundary _ 0 (α.1 + _) = 0; rw [map_add, α.2, map_smul, coboundary_cochainOne, smul_zero, add_zero]⟩,
    fun _ _ => congrArg (reducedCohomologyMk _ _ 0) (Subtype.ext (funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]; ring))⟩,
    fun _ _ => congrArg (reducedCohomologyMk _ _ 0) (Subtype.ext (funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, RingHom.id_apply]; ring))⟩
    fun α hα => by rw [LinearMap.mem_ker]; rw [coboundaries, Submodule.mem_bot] at hα; rw [hα]; exact congrArg (reducedCohomologyMk _ _ 0) (Subtype.ext (funext fun _ => by simp))

private lemma split_topCohomology_zero (Y : Type) [TopologicalSpace Y] (y₀ : Y) (y : topCohomology Y 0) :
    y = redToAbsCoh Y y₀ 0 (projRed0 Y y₀ y) + evalPt0 Y y₀ y • cohomologyOne (topSSet Y) :=
  Quotient.inductionOn' y fun α => congrArg (Mod2CapProduct.cohomologyMk _ 0) (Subtype.ext (funext fun s => by
    change α.1 s = (α.1 s + α.1 (topPt y₀) * 1) + α.1 (topPt y₀) * 1; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]))

def relKunnethMap (M Y : Type) [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y) (m : ℕ) :
    (∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (m - i.1)) →ₗ[ZMod 2]
      topRelCohomology (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m :=
  ∑ i : Fin (m + 1), (relCohomologyCast (topSSet (M × Y)) (subspaceSubcomplex (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)))
    (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))).toLinearMap.comp
    ((TensorProduct.lift (relCrossProd y₀)).comp (LinearMap.proj i))

lemma relToAbs_relKunnethMap (M Y : Type) [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y) (m : ℕ)
    (v : ∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (m - i.1)) :
    relToAbs (topSSet (M × Y)) (subspaceSubcomplex (M × Y) (Set.univ ×ˢ ({y₀} : Set Y))) m (relKunnethMap M Y y₀ m v) =
      kunnethMap M Y m (fun i => TensorProduct.map LinearMap.id (redToAbsCoh Y y₀ (m - i.1)) (v i)) := by
  simp only [relKunnethMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, kunnethMap_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : topRelCohomology (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)) a₁),
      relToAbs _ _ a₂ (relCohomologyCast _ _ h z) = Mod2CapProduct.cohomologyCast _ h (relToAbs _ _ a₁ z) := by rintro _ _ rfl _; rfl
  rw [LinearEquiv.coe_toLinearMap, hcast]; congr 1
  induction v i using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [relToAbs_relCrossProd, redToAbsCoh]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma prod_fst_comp_const_eq {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y) (m : ℕ)
    (a : topCohomology M m) :
    Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x : M => (x, y₀), continuous_id.prodMk continuous_const⟩) m
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m a) = a :=
  Quotient.inductionOn' a fun _ => rfl

private lemma split_last_tensor {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y)
    (m : ℕ) {q : ℕ} (hq : q = 0) (hsum : m + q = m)
    (vLast : topCohomology M m ⊗[ZMod 2] topCohomology Y q) :
    ∃ (wLast : topCohomology M m ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) q)
      (aLast : topCohomology M m),
      Mod2CapProduct.cohomologyCast (topSSet (M × Y)) hsum
        (TensorProduct.lift (crossProd (X := M) (Y := Y)) vLast) =
      Mod2CapProduct.cohomologyCast (topSSet (M × Y)) hsum
        (TensorProduct.lift (crossProd (X := M) (Y := Y))
          (TensorProduct.map LinearMap.id (redToAbsCoh Y y₀ q) wLast)) +
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m aLast := by
  subst hq
  refine ⟨TensorProduct.map LinearMap.id (projRed0 Y y₀) vLast,
    TensorProduct.rid (ZMod 2) (topCohomology M m) (TensorProduct.map LinearMap.id (evalPt0 Y y₀) vLast), ?_⟩
  rw [cohomologyCast_rfl_sset, cohomologyCast_rfl_sset]
  have heq : vLast = TensorProduct.map LinearMap.id (redToAbsCoh Y y₀ 0)
        (TensorProduct.map LinearMap.id (projRed0 Y y₀) vLast) +
      TensorProduct.rid (ZMod 2) (topCohomology M m)
        (TensorProduct.map LinearMap.id (evalPt0 Y y₀) vLast) ⊗ₜ[ZMod 2] cohomologyOne (topSSet Y) := by
    induction vLast using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      conv_lhs => rw [split_topCohomology_zero Y y₀ b]
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
          TensorProduct.rid_tmul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, TensorProduct.add_tmul]
      conv_lhs => rw [hx, hy]
      rw [add_add_add_comm]
  conv_lhs => rw [heq]
  rw [map_add, TensorProduct.lift.tmul, crossProd_one_right]

theorem relKunnethMap_bijective (d : ℕ) (M Y : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (m : ℕ) :
    Function.Bijective (relKunnethMap M Y y₀ m) := by
  have hkbij := kunnethMap_bijective d M Y m
  refine ⟨fun u₁ u₂ hu => ?_, fun z => ?_⟩
  · have h1 := (relToAbs_relKunnethMap M Y y₀ m u₁).symm.trans ((congrArg _ hu).trans (relToAbs_relKunnethMap M Y y₀ m u₂))
    have h2 := hkbij.1 h1; funext i
    exact tensorMap_id_injective (redToAbsCoh Y y₀ (m - i.1)) (redToAbsCoh_injective Y y₀ (m - i.1)) (congrFun h2 i)
  · obtain ⟨v, hv⟩ := hkbij.2 (relToAbs _ _ m z)
    have hw_lt : ∀ j : Fin m, ∃ w' : topCohomology M j.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (m - j.1),
        TensorProduct.map LinearMap.id (redToAbsCoh Y y₀ (m - j.1)) w' = v j.castSucc := fun j =>
      tensorMap_id_surjective (redToAbsCoh Y y₀ (m - j.1)) (redToAbsCoh_surj_pos Y y₀ (m - j.1) (by omega)) (v j.castSucc)
    choose wLt hwLt using hw_lt
    obtain ⟨wLast, aLast, hlast_eq⟩ := split_last_tensor y₀ m (Nat.sub_self m)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last m).2)) (v (Fin.last m))
    obtain ⟨w, hw_cs, hw_last⟩ : ∃ w : ∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (m - i.1),
        (∀ j : Fin m, w j.castSucc = wLt j) ∧ w (Fin.last m) = wLast :=
      ⟨fun i => if h : i = Fin.last m then h ▸ wLast
        else wLt ⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun heq => h (Fin.ext heq))⟩,
       fun j => dif_neg (Fin.castSucc_ne_last j), dif_pos rfl⟩
    have hdiff : relToAbs _ _ m z = relToAbs _ _ m (relKunnethMap M Y y₀ m w) +
        Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m aLast := by
      let Δ : Fin (m + 1) → topCohomology (M × Y) m := fun i =>
        if i = Fin.last m then Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m aLast else 0
      have hsumΔ : ∑ i : Fin (m + 1), Δ i = Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m aLast := by
        rw [Finset.sum_eq_single (Fin.last m) (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_univ _) h)]; exact if_pos rfl
      rw [← hv, relToAbs_relKunnethMap, ← hsumΔ, kunnethMap_apply, kunnethMap_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Δ, if_neg (Fin.castSucc_ne_last j), add_zero, hw_cs j]
        exact congrArg _ (congrArg _ (hwLt j).symm)
      · simp only [Δ, if_pos rfl, hw_last]; exact hlast_eq
    have herr0 : aLast = 0 := by
      let ιM : C(M, M × Y) := ⟨fun x => (x, y₀), continuous_id.prodMk continuous_const⟩
      have hι_rel : ∀ z' : topRelCohomology (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)) m,
          Mod2CapProduct.cohomologyMap (topSSetMap ιM) m (relToAbs _ _ m z') = 0 := fun z' =>
        Quotient.inductionOn' z' fun α => congrArg (Mod2CapProduct.cohomologyMk _ m) (Subtype.ext (funext fun _ =>
          (relCochains_mem_iff _ _ α.1).mp α.2.1 _ (fun _ ⟨_, ht⟩ => ht ▸ ⟨trivial, rfl⟩)))
      have hpull := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap ιM) m) hdiff
      rw [hι_rel, map_add, hι_rel, zero_add, prod_fst_comp_const_eq] at hpull
      exact hpull.symm
    exact ⟨w, relToAbs_prod_base_injective M Y y₀ m (hdiff.trans (by rw [herr0, map_zero, add_zero])).symm⟩

/-- **Half-Smash Mod-2 Künneth Isomorphism:** for any compact Hausdorff `d`-manifold `M` and
compact Hausdorff space `Y` with a `PointedCollar` at `y₀`, the external cross product yields
`⨁_{i=0}^m H^i(M; 𝔽₂) ⊗ H̃^{m-i}(Y, topPt y₀; 𝔽₂) ≃ₗ H̃^m(M_+ ∧ Y, *; 𝔽₂)`. -/
def halfSmashKunnethEquiv (d : ℕ) (M Y : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {y₀ : Y} (c : PointedCollar Y y₀) (m : ℕ) :
    (∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (m - i.1)) ≃ₗ[ZMod 2]
      ReducedCohomology (topSSet (HalfSmash M Y y₀)) (topPt (halfSmashBasepoint M Y y₀)) m :=
  (LinearEquiv.ofBijective (relKunnethMap M Y y₀ m) (relKunnethMap_bijective d M Y y₀ m)).trans
    ((halfSmashRelCohEquiv M c m).symm.trans (reducedCohomologyEquivTopRel (HalfSmash M Y y₀) (halfSmashBasepoint M Y y₀) m).symm)

end RelativeCrossProductKunneth

end SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth
