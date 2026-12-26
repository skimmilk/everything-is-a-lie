/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalGysin
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralManifoldFiniteness

/-!
# Integral Thom Space Isomorphism and Finite-Type Homology of Sphere & Thom Bundles

General vector-bundle results over compact bases:
1. **Integral Thom space isomorphism:** `intThomQuotRelEquiv`, `intThomSpaceAbsEquiv`,
   `intThomSpaceIso` (`H^k(B; ℤ) ≃ₗ[ℤ] H^{k+r}(Th(E); ℤ)` for `k + r ≥ 1`), and
   `intThomSpace_lt_subsingleton` (`H^m(Th(E); ℤ) = 0` for `1 ≤ m < r`).
2. **Finite-type integral homology of Thom spaces:** `thomSpace_intHomology_finite`, via
   Mayer–Vietoris on the radial open cover `{‖v‖ < 3/4} ∪ ({‖v‖ > 1/2} ∪ {∞})`.
3. **Topological manifold structure on unit sphere bundles:** `sphereBundleChartedSpace` and
   `sphereBundle_intHomology_finite` for any rank-`(r + 1)` Euclidean vector bundle over a
   compact Hausdorff `ChartedSpace`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Radial Collar Deformation and Integral Thom Space Isomorphism -/

section IntegralThomSpace

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

private lemma pos_comb_ts {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < a) : 0 < (1 - s) + s * a := by
  rcases eq_or_lt_of_le hs0 with rfl | h; · linarith
  · linarith [mul_pos h ha]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma isOpen_thomCollar_ts (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (c : ℝ) (hc : c < 1) :
    IsOpen ({x | ∀ p : DiskBundle F E, thomMk p = x → c < ‖p.1.2‖} : Set (ThomSpace F E)) := by
  change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' ({x | ∀ p : DiskBundle F E, thomMk p = x → c < ‖p.1.2‖} : Set (ThomSpace F E))) = ({p | c < ‖p.1.2‖} : Set (DiskBundle F E)) := by
      ext p; refine ⟨fun h => h p rfl, fun hp q hq => ?_⟩; rcases (thomMk_eq_thomMk_iff q p).mp hq with rfl | ⟨hq1, _⟩ <;> [exact hp; linarith]
    rw [heq]; exact isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
  · convert isOpen_univ; ext _; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; intro p hp; linarith [(thomMk_eq_basepoint_iff p).mp hp]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma isClosed_thomOuter_ts (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (c : ℝ) (hc : c < 1) :
    IsClosed ({x | ∀ p : DiskBundle F E, thomMk p = x → c ≤ ‖p.1.2‖} : Set (ThomSpace F E)) := by
  rw [← isOpen_compl_iff]; change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' ({x | ∀ p : DiskBundle F E, thomMk p = x → c ≤ ‖p.1.2‖} : Set (ThomSpace F E))ᶜ) = ({p | ‖p.1.2‖ < c} : Set (DiskBundle F E)) := by
      ext p; change (¬ ∀ q, thomMk q = thomMk p → c ≤ ‖q.1.2‖) ↔ ‖p.1.2‖ < c; push Not
      refine ⟨fun ⟨q, hq, hqc⟩ => ?_, fun hp => ⟨p, rfl, hp⟩⟩; rcases (thomMk_eq_thomMk_iff q p).mp hq with rfl | ⟨hq1, _⟩ <;> [exact hqc; linarith]
    exact heq ▸ isOpen_lt (hnorm.comp continuous_subtype_val) continuous_const
  · convert isOpen_empty; ext _; change (¬ ∀ p, thomMk p = thomBasepoint F E → c ≤ ‖p.1.2‖) ↔ False
    exact ⟨fun h => h fun p hp => by linarith [(thomMk_eq_basepoint_iff p).mp hp], False.elim⟩

private def thomCollarD (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    (sp : unitInterval × DiskBundle F E) : DiskBundle F E :=
  ⟨Bundle.TotalSpace.mk' F sp.2.1.1 (((1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2), by
    have hm : 0 < max (1 / 2 : ℝ) ‖sp.2.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hpos := pos_comb_ts sp.1.2.1 sp.1.2.2 (one_div_pos.mpr hm)
    change ‖((1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]
    have hdiv : ‖sp.2.1.2‖ / max (1 / 2) ‖sp.2.1.2‖ ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
    nlinarith [sp.1.2.1, sp.1.2.2, sp.2.2]⟩

private lemma continuous_thomCollarD (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    Continuous (thomCollarD F E) :=
  (continuous_bundle_smul E ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
      (continuous_const.max (hnorm.comp (continuous_subtype_val.comp continuous_snd)))
      (fun _ => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))))
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

omit [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma thomCollarD_norm (s : unitInterval) (p : DiskBundle F E) :
    ‖(thomCollarD F E (s, p)).1.2‖ = (1 - (s : ℝ)) * ‖p.1.2‖ + (s : ℝ) * (‖p.1.2‖ / max (1 / 2) ‖p.1.2‖) := by
  have hm : 0 < max (1 / 2 : ℝ) ‖p.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hpos := pos_comb_ts s.2.1 s.2.2 (one_div_pos.mpr hm)
  change ‖((1 - (s : ℝ)) + (s : ℝ) * (1 / max (1 / 2) ‖p.1.2‖)) • p.1.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]

omit [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma thomCollarD_sph (s : unitInterval) (p : DiskBundle F E) (hp : ‖p.1.2‖ = 1) : ‖(thomCollarD F E (s, p)).1.2‖ = 1 := by
  rw [thomCollarD_norm, hp, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]; ring

omit [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma thomCollarD_half (s : unitInterval) (p : DiskBundle F E) (hp : (1 / 2 : ℝ) < ‖p.1.2‖) :
    (1 / 2 : ℝ) < ‖(thomCollarD F E (s, p)).1.2‖ := by
  rw [thomCollarD_norm, max_eq_right (le_of_lt hp), div_self (by linarith)]
  by_cases hs : (s : ℝ) = 0
  · rw [hs]; linarith
  · have h1 : 0 ≤ (1 - (s : ℝ)) * (‖p.1.2‖ - 1 / 2) := mul_nonneg (sub_nonneg.mpr s.2.2) (by linarith)
    nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm hs)]

omit [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma thomCollarD_one (p : DiskBundle F E) (hp : (1 / 2 : ℝ) < ‖p.1.2‖) : ‖(thomCollarD F E (1, p)).1.2‖ = 1 := by
  rw [thomCollarD_norm, max_eq_right (le_of_lt hp), div_self (by linarith)]; simp

private def thomCollarT (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    (sx : unitInterval × ThomSpace F E) : ThomSpace F E :=
  Quotient.liftOn sx.2 (fun a => Sum.elim (fun p => thomMk (thomCollarD F E (sx.1, p))) (fun _ => thomBasepoint F E) a)
    fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩; · rfl
      cases a with
      | inl p => cases b with
        | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_sph (F := F) E sx.1 p ha)).trans (thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_sph (F := F) E sx.1 p' hb)).symm
        | inr _ => exact thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_sph (F := F) E sx.1 p ha)
      | inr _ => cases b with
        | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_sph (F := F) E sx.1 p' hb)).symm
        | inr _ => rfl

private lemma continuous_thomCollarT (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    Continuous (thomCollarT F E) := by
  let hSwap : ThomSpace F E × unitInterval → ThomSpace F E := fun xs => thomCollarT F E (xs.2, xs.1)
  have hRawC : Continuous (fun ps : (DiskBundle F E ⊕ PUnit.{1}) × unitInterval => hSwap (Quotient.mk (thomSetoid F E) ps.1, ps.2)) := by
    have heq : (fun ps : (DiskBundle F E ⊕ PUnit.{1}) × unitInterval => hSwap (Quotient.mk (thomSetoid F E) ps.1, ps.2)) =
        Sum.elim (fun ps : DiskBundle F E × unitInterval => thomMk (thomCollarD F E (ps.2, ps.1))) (fun _ => thomBasepoint F E) ∘ Homeomorph.sumProdDistrib := by
      ext ⟨p | _, _⟩ <;> rfl
    rw [heq]; exact (Continuous.sumElim (continuous_thomMk.comp ((continuous_thomCollarD (F := F) E hnorm).comp continuous_swap)) continuous_const).comp
      Homeomorph.sumProdDistrib.continuous
  exact (isQuotientMap_quotient_mk'.continuous_lift_prod_left hRawC).comp continuous_swap

private def thomExcHomeo (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    ↥(({p | (3 / 4 : ℝ) ≤ ‖p.1.2‖}ᶜ : Set (DiskBundle F E))) ≃ₜ
    ↥(({x | ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖}ᶜ : Set (ThomSpace F E))) := by
  let ZD : Set (DiskBundle F E) := {p | (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  let ZT : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  have hmem : ∀ p : DiskBundle F E, p ∈ ZDᶜ → thomMk p ∈ ZTᶜ := fun p hp h => hp (h p rfl)
  have hbij : Function.Bijective (fun p : ↥(ZDᶜ) => (⟨thomMk p.1, hmem p.1 p.2⟩ : ↥(ZTᶜ))) := by
    refine ⟨fun p₁ p₂ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have h1 : ‖p₁.1.1.2‖ < 3 / 4 := not_le.mp p₁.2
      rcases (thomMk_eq_thomMk_iff p₁.1 p₂.1).mp (congrArg Subtype.val h) with he | ⟨h2, _⟩ <;> [exact Subtype.ext he; linarith]
    · have hex : ∃ p : DiskBundle F E, thomMk p = x ∧ ‖p.1.2‖ < 3 / 4 := by
        refine Quotient.inductionOn x (fun a ha => ?_) hx
        cases a with
        | inr _ => exact absurd (fun p hp => by linarith [(thomMk_eq_basepoint_iff p).mp hp]) ha
        | inl p => exact ⟨p, rfl, not_le.mp fun hle => ha fun p' hp' => by
            rcases (thomMk_eq_thomMk_iff p' p).mp hp' with rfl | ⟨h1, _⟩ <;> [exact hle; linarith]⟩
      rcases hex with ⟨p, rfl, hlt⟩; exact ⟨⟨p, not_le.mpr hlt⟩, rfl⟩
  have hopen : IsOpenMap (fun p : ↥(ZDᶜ) => (⟨thomMk p.1, hmem p.1 p.2⟩ : ↥(ZTᶜ))) := by
    intro W hW; rcases isOpen_induced_iff.mp hW with ⟨V, hV, rfl⟩
    let W0 := V ∩ ZDᶜ
    have hW0 : IsOpen W0 := hV.inter (isClosed_le continuous_const (hnorm.comp continuous_subtype_val)).isOpen_compl
    have hT : IsOpen (thomMk '' W0) := by
      change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' (thomMk '' W0)) = W0 := by
          ext p; refine ⟨fun ⟨p', hp', h⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
          have hlt' : ‖p'.1.2‖ < 3 / 4 := not_le.mp (show ¬(3 / 4 : ℝ) ≤ ‖p'.1.2‖ from hp'.2)
          rcases (thomMk_eq_thomMk_iff p' p).mp h with rfl | ⟨h1, _⟩ <;> [exact hp'; linarith]
        exact heq.symm ▸ hW0
      · convert isOpen_empty; ext _; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, h⟩; linarith [not_le.mp (show ¬(3 / 4 : ℝ) ≤ ‖p.1.2‖ from hp.2), (thomMk_eq_basepoint_iff p).mp h]
    refine isOpen_induced_iff.mpr ⟨thomMk '' W0, hT, ?_⟩
    ext ⟨x, hx⟩; refine ⟨fun ⟨p, ⟨hV, hZ⟩, h⟩ => ⟨⟨p, hZ⟩, hV, Subtype.ext h⟩, fun ⟨⟨p, hZ⟩, hV, h⟩ => ⟨p, ⟨hV, hZ⟩, congrArg Subtype.val h⟩⟩
  exact (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen ((continuous_thomMk.comp continuous_subtype_val).subtype_mk _) hopen

/-- Integral Thom quotient comparison `H^m(Th(E), {∞}; ℤ) ≃ₗ[ℤ] H^m(D(E), S(E); ℤ)`. -/
def intThomQuotRelEquiv (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    IntTopRelCohomology (ThomSpace F E) {thomBasepoint F E} m ≃ₗ[ℤ]
      IntTopRelCohomology (DiskBundle F E) (diskSphereSet F E) m := by
  let q : C(DiskBundle F E, ThomSpace F E) := ⟨thomMk, continuous_thomMk⟩
  have hq_sph : Set.MapsTo q (diskSphereSet F E) {thomBasepoint F E} := fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp
  let UD : Set (DiskBundle F E) := {p | (1 / 2 : ℝ) < ‖p.1.2‖}
  let UT : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (1 / 2 : ℝ) < ‖p.1.2‖}
  let ZD : Set (DiskBundle F E) := {p | (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  let ZT : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  have hZD_cl : IsClosed ZD := isClosed_le continuous_const (hnorm.comp continuous_subtype_val)
  have hUD_op : IsOpen UD := isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
  have hZD_sub : closure ZD ⊆ interior UD := by
    rw [hZD_cl.closure_eq, hUD_op.interior_eq]; intro p hp; change (1 / 2 : ℝ) < ‖p.1.2‖; change (3 / 4 : ℝ) ≤ ‖p.1.2‖ at hp; linarith
  have hZT_sub : closure ZT ⊆ interior UT := by
    rw [(isClosed_thomOuter_ts E hnorm (3 / 4) (by norm_num)).closure_eq, (isOpen_thomCollar_ts E hnorm (1 / 2) (by norm_num)).interior_eq]
    intro x hx p hp; linarith [hx p hp]
  have hq_U : Set.MapsTo q UD UT := fun p hp p' hp' => by
    rcases (thomMk_eq_thomMk_iff p' p).mp hp' with rfl | ⟨h1, _⟩ <;> [exact hp; linarith]
  have hSph_U : Set.MapsTo (ContinuousMap.id _) (diskSphereSet F E) UD := fun p hp => by change (1 / 2 : ℝ) < ‖p.1.2‖; change ‖p.1.2‖ = 1 at hp; linarith
  have hBase_U : Set.MapsTo (ContinuousMap.id _) {thomBasepoint F E} UT := fun x hx p hp => by
    rw [Set.mem_singleton_iff.mp hx] at hp; linarith [(thomMk_eq_basepoint_iff p).mp hp]
  let fD : C(DiskBundle F E, DiskBundle F E) := ⟨fun p => thomCollarD F E (1, p), (continuous_thomCollarD (F := F) E hnorm).comp (continuous_const.prodMk continuous_id)⟩
  have hfD_one : Set.MapsTo fD UD (diskSphereSet F E) := fun p hp => thomCollarD_one (F := F) E p hp
  have hinclD_bij : Function.Bijective (intTopRelCohomologyMap (ContinuousMap.id _) hSph_U m) := by
    let h0 : ∀ p : DiskBundle F E, thomCollarD F E (0, p) = p := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [thomCollarD])))
    refine Function.bijective_iff_has_inverse.mpr ⟨intTopRelCohomologyMap fD hfD_one m, fun z => ?_, fun z => ?_⟩
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := fD) (g := ContinuousMap.id _) (h := fD) (hf := hfD_one) (hg := hSph_U) (hh := fun p hp => hSph_U (hfD_one hp)) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := UD) (B := UD) (f := ContinuousMap.id _) (g := fD)
        (hf := fun _ h => h) (hg := fun p hp => hSph_U (hfD_one hp)) ⟨⟨⟨thomCollarD F E, continuous_thomCollarD (F := F) E hnorm⟩, h0, fun _ => rfl⟩, fun s p hp => thomCollarD_half (F := F) E s p hp⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := fD) (h := fD) (hf := hSph_U) (hg := hfD_one) (hh := fun p hp => thomCollarD_sph (F := F) E 1 p hp) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := diskSphereSet F E) (B := diskSphereSet F E) (f := ContinuousMap.id _) (g := fD)
        (hf := fun _ h => h) (hg := fun p hp => thomCollarD_sph (F := F) E 1 p hp) ⟨⟨⟨thomCollarD F E, continuous_thomCollarD (F := F) E hnorm⟩, h0, fun _ => rfl⟩, fun s p hp => thomCollarD_sph (F := F) E s p hp⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
  let fT : C(ThomSpace F E, ThomSpace F E) := ⟨fun x => thomCollarT F E (1, x), (continuous_thomCollarT (F := F) E hnorm).comp (continuous_const.prodMk continuous_id)⟩
  have hT0 : ∀ x, thomCollarT F E (0, x) = x := fun x => Quotient.inductionOn x fun a =>
    Sum.casesOn a (fun ⟨⟨_, _⟩, _⟩ => congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [thomCollarD]))))) (fun _ => rfl)
  have hT_UT : ∀ s x, x ∈ UT → thomCollarT F E (s, x) ∈ UT := fun s x hx => Quotient.inductionOn x (fun a ha => by
    cases a with
    | inr _ => exact hBase_U rfl
    | inl p => exact hq_U (thomCollarD_half (F := F) E s p (ha p rfl))) hx
  have hT_one : Set.MapsTo fT UT {thomBasepoint F E} := fun x hx => Quotient.inductionOn x (fun a ha => by
    cases a with
    | inr _ => rfl
    | inl p => exact thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_one (F := F) E p (ha p rfl))) hx
  have hinclT_bij : Function.Bijective (intTopRelCohomologyMap (ContinuousMap.id _) hBase_U m) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨intTopRelCohomologyMap fT hT_one m, fun z => ?_, fun z => ?_⟩
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := fT) (g := ContinuousMap.id _) (h := fT) (hf := hT_one) (hg := hBase_U) (hh := fun x hx => hBase_U (hT_one hx)) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := UT) (B := UT) (f := ContinuousMap.id _) (g := fT)
        (hf := fun _ h => h) (hg := fun x hx => hBase_U (hT_one hx)) ⟨⟨⟨thomCollarT F E, continuous_thomCollarT (F := F) E hnorm⟩, hT0, fun _ => rfl⟩, hT_UT⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
    · have h1 := intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := fT) (h := fT) (hf := hBase_U) (hg := hT_one) (hh := fun x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl) (fun _ => rfl) m z
      have h2 := LinearMap.congr_fun (intTopRelCohomologyMap_eq_of_pairHomotopy (A := {thomBasepoint F E}) (B := {thomBasepoint F E}) (f := ContinuousMap.id _) (g := fT)
        (hf := fun _ h => h) (hg := fun x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl) ⟨⟨⟨thomCollarT F E, continuous_thomCollarT (F := F) E hnorm⟩, hT0, fun _ => rfl⟩, fun _ x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl⟩ m) z
      rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
  let eExc := thomExcHomeo E hnorm
  have heExc : ∀ p : ↥(ZDᶜ), p ∈ Subtype.val ⁻¹' UD ↔ eExc p ∈ Subtype.val ⁻¹' UT := fun p => ⟨fun hp => hq_U hp, fun hp => hp p.1 rfl⟩
  have hqU_bij : Function.Bijective (intTopRelCohomologyMap q hq_U m) := by
    have hexc_apply : ∀ {X : Type} [TopologicalSpace X] {A Z : Set X} (hZA : closure Z ⊆ interior A) (z : IntTopRelCohomology X A m),
        intTopRelCohomology_excision hZA m z =
          intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m z :=
      fun _ z => Quotient.inductionOn' z fun _ => rfl
    have hsq : ∀ z, intTopRelCohomology_excision hZD_sub m (intTopRelCohomologyMap q hq_U m z) =
        intTopPairHomeomorphEquiv eExc heExc m (intTopRelCohomology_excision hZT_sub m z) := fun z => by
      rw [hexc_apply, hexc_apply]
      change intTopRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m (intTopRelCohomologyMap q hq_U m z) =
        intTopRelCohomologyMap ⟨eExc, eExc.continuous⟩ (fun p hp => (heExc p).mp hp) m (intTopRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m z)
      exact (intTopRelCohomologyMap_comp_eq_rg (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => hq_U h) (fun _ => rfl) m z).trans
        (intTopRelCohomologyMap_comp_eq_rg (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h => hq_U h) (fun _ => rfl) m z).symm
    have hcomp : (intTopRelCohomologyMap q hq_U m : _ → _) =
        (intTopRelCohomology_excision hZD_sub m).symm ∘ intTopPairHomeomorphEquiv eExc heExc m ∘ intTopRelCohomology_excision hZT_sub m :=
      funext fun z => (intTopRelCohomology_excision hZD_sub m).injective (by simp [hsq z])
    rw [hcomp]; exact (intTopRelCohomology_excision hZD_sub m).symm.bijective.comp
      ((intTopPairHomeomorphEquiv eExc heExc m).bijective.comp (intTopRelCohomology_excision hZT_sub m).bijective)
  let eT := LinearEquiv.ofBijective (intTopRelCohomologyMap (ContinuousMap.id _) hBase_U m) hinclT_bij
  have hq_bij : Function.Bijective (intTopRelCohomologyMap q hq_sph m) := by
    have hsq : ∀ z, intTopRelCohomologyMap q hq_sph m (eT z) = intTopRelCohomologyMap (ContinuousMap.id _) hSph_U m (intTopRelCohomologyMap q hq_U m z) := fun z =>
      (intTopRelCohomologyMap_comp_eq_rg (f := q) (g := ContinuousMap.id _) (h := q) (hf := hq_sph) (hg := hBase_U) (hh := fun _ h => hBase_U (hq_sph h)) (fun _ => rfl) m z).trans
        (intTopRelCohomologyMap_comp_eq_rg (f := ContinuousMap.id _) (g := q) (h := q) (hf := hSph_U) (hg := hq_U) (hh := fun _ h => hBase_U (hq_sph h)) (fun _ => rfl) m z).symm
    have hcomp : (intTopRelCohomologyMap q hq_sph m : _ → _) = intTopRelCohomologyMap (ContinuousMap.id _) hSph_U m ∘ intTopRelCohomologyMap q hq_U m ∘ eT.symm :=
      funext fun z => by simpa using hsq (eT.symm z)
    rw [hcomp]; exact hinclD_bij.comp (hqU_bij.comp eT.symm.bijective)
  exact LinearEquiv.ofBijective (intTopRelCohomologyMap q hq_sph m) hq_bij

/-- In positive degrees `m ≥ 1`, `H^m(Th(E), {∞}; ℤ) ≃ₗ[ℤ] H^m(Th(E); ℤ)`. -/
def intThomSpaceAbsEquiv {m : ℕ} (hm : 1 ≤ m) :
    IntTopRelCohomology (ThomSpace F E) {thomBasepoint F E} m ≃ₗ[ℤ] IntTopCohomology (ThomSpace F E) m := by
  let A := subspaceSubcomplex (ThomSpace F E) {thomBasepoint F E}
  let ePt : (A : SSet.{0}) ≅ topSSet PUnit.{1} :=
    { hom := { app := fun k => TypeCat.ofHom fun _ => ((TopCat.of PUnit.{1}).toSSetObjEquiv k).symm ⟨fun _ => PUnit.unit, continuous_const⟩
               naturality := fun _ _ _ => by ext _; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective; ext _ }
      inv := { app := fun k => TypeCat.ofHom fun _ => ⟨((TopCat.of _).toSSetObjEquiv k).symm ⟨fun _ => thomBasepoint F E, continuous_const⟩, by rintro _ ⟨t, rfl⟩; rfl⟩
               naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext k σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv k).injective; exact ContinuousMap.ext fun t => (σ.2 ⟨t, rfl⟩).symm
      inv_hom_id := by ext k τ; apply ((TopCat.of PUnit.{1}).toSSetObjEquiv k).injective; ext _ }
  have hSubA : ∀ n, 0 < n → Subsingleton (IntCohomology (A : SSet.{0}) n) := fun n hn => by
    have hbij : Function.Bijective (intCohomologyMap ePt.hom n) := Function.bijective_iff_has_inverse.mpr ⟨intCohomologyMap ePt.inv n,
      fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)))),
      fun y => Quotient.inductionOn' y fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun σ =>
        congrArg α.1 (Subtype.ext (((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => (σ.2 ⟨t, rfl⟩).symm)))))⟩
    have := intPUnitCohomology_pos_subsingleton n hn
    exact (Equiv.ofBijective _ hbij).subsingleton_congr.mp inferInstance
  have hSurj0 : Function.Surjective (intCohomologyMap A.ι 0) := fun z => by
    refine Quotient.inductionOn' z fun α => ?_
    let c : ℤ := α.1 ((ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩))
    have hc : (fun _ => c : IntCochain (topSSet (ThomSpace F E)) 0) ∈ intCocycles _ 0 := by
      change intCoboundary _ 0 (fun _ => c) = 0; funext _; simp [intCoboundary, Fin.sum_univ_two]
    refine ⟨intCohomologyMk _ 0 ⟨fun _ => c, hc⟩, congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun σ => ?_))⟩
    have hσ : σ = (ePt.inv.app (op ⦋0⦌)) (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩) := by
      apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective; exact ContinuousMap.ext fun t => σ.2 ⟨t, rfl⟩
    change c = α.1 σ; rw [hσ]
  refine LinearEquiv.ofBijective (intRelToAbs (topSSet (ThomSpace F E)) A m) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hmem : u ∈ LinearMap.range (intCoboundaryConnect _ A m') := (intPairLES_exact_rel _ A m').symm ▸ hu
    rcases hmem with ⟨v, rfl⟩
    cases m' with
    | zero => obtain ⟨w, rfl⟩ := hSurj0 v; exact LinearMap.mem_ker.mp ((intPairLES_exact_sub _ A 0).symm ▸ ⟨w, rfl⟩)
    | succ k' => have := hSubA (k' + 1) (by omega); rw [Subsingleton.elim v 0, map_zero]
  · intro y; have := hSubA m (by omega)
    have hmem : y ∈ LinearMap.ker (intCohomologyMap A.ι m) := Subsingleton.elim _ 0
    rw [intPairLES_exact_abs] at hmem; exact hmem

/-- **Integral Thom Space Isomorphism:** `H^k(B; ℤ) ≃ₗ[ℤ] H^{k+r}(Th(E); ℤ)` for `k + r ≥ 1`. -/
def intThomSpaceIso [CompactSpace B] {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)] [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) {k : ℕ} (hkr : 1 ≤ k + r) :
    IntTopCohomology B k ≃ₗ[ℤ] IntTopCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E) (k + r) :=
  (intDiskSphereThomEquiv r E O hnorm k).trans ((intThomQuotRelEquiv E hnorm (k + r)).symm.trans (intThomSpaceAbsEquiv E hkr))

theorem intThomSpace_lt_subsingleton [CompactSpace B] {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)] [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) {m : ℕ} (h1 : 1 ≤ m) (hm : m < r) :
    Subsingleton (IntTopCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E) m) :=
  (((intDiskBundleRelEquiv E hnorm m).trans (intDiskSphereRelEquiv E hnorm m)).trans
    ((intThomQuotRelEquiv E hnorm m).symm.trans (intThomSpaceAbsEquiv E h1))).toEquiv.subsingleton_congr.mp (intThom_relCohomology_lt_subsingleton O hm)

/-! ### 2. Finite-Type Integral Homology of Thom Spaces and Unit Sphere Bundles -/

private lemma intTopHomologyMap_comp_ts {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (n : ℕ) (z : IntTopHomology X n) :
    intTopHomologyMap g n (intTopHomologyMap f n z) = intTopHomologyMap h n z :=
  Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ n) (Subtype.ext (by
    change intChainMap (topSSetMap g) n (intChainMap (topSSetMap f) n c.1) = intChainMap (topSSetMap h) n c.1
    rw [← intChainMap_comp, show topSSetMap f ≫ topSSetMap g = topSSetMap h from by
      ext _ _; apply ((TopCat.of Z).toSSetObjEquiv _).injective; ext _; exact hfg _]))

private lemma intTopHomology_finite_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (g.comp f))
    (n : ℕ) [Module.Finite ℤ (IntTopHomology Y n)] : Module.Finite ℤ (IntTopHomology X n) :=
  Module.Finite.of_surjective (intTopHomologyMap g n) fun z => ⟨intTopHomologyMap f n z, by
    rw [intTopHomologyMap_comp_ts (h := g.comp f) (fun _ => rfl), ← LinearMap.congr_fun (intTopHomologyMap_eq_of_homotopy H n) z]
    exact Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ n) (Subtype.ext (by
      change intChainMap (topSSetMap (ContinuousMap.id X)) n c.1 = c.1
      rw [show topSSetMap (ContinuousMap.id X) = 𝟙 _ from by ext _ _; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl, intChainMap_id]))⟩

/-- **Finite-type integral homology of Thom spaces:** if `B` and `S(E)` have finitely generated
integral homology in all degrees, then so does `Th(E)`. -/
theorem thomSpace_intHomology_finite (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (hB : ∀ n, Module.Finite ℤ (IntTopHomology B n))
    (hS : ∀ n, Module.Finite ℤ (IntTopHomology (SphereBundle F E) n)) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (ThomSpace F E) m) := by
  let U₁ : Set (ThomSpace F E) := ({x | ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖})ᶜ
  let U₂ : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (1 / 2 : ℝ) < ‖p.1.2‖}
  have hU₁ : IsOpen U₁ := (isClosed_thomOuter_ts E hnorm (3 / 4) (by norm_num)).isOpen_compl
  have hU₂ : IsOpen U₂ := isOpen_thomCollar_ts E hnorm (1 / 2) (by norm_num)
  have hCov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases h : x ∈ U₁; · exact Or.inl h
    · right; intro p hp; linarith [not_not.mp h p hp]
  let e1 := thomExcHomeo E hnorm
  let ZD : Set (DiskBundle F E) := {p | (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  have hFinU₁ : ∀ n, Module.Finite ℤ (IntTopHomology ↥U₁ n) := fun n => by
    have := hB n
    let f1 : C(↥U₁, B) := ⟨fun x => (e1.symm x).1.1.1, (FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp (continuous_subtype_val.comp e1.symm.continuous))⟩
    let g1 : C(B, ↥U₁) := ⟨fun b => e1 ⟨⟨Bundle.TotalSpace.mk' F b 0, by change ‖(0 : E b)‖ ≤ 1; simp⟩, by change ¬((3 / 4 : ℝ) ≤ ‖(0 : E b)‖); norm_num⟩,
      by refine e1.continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk (zeroSectionMap F E).continuous _) _)⟩
    have hH1 : ∀ (s : unitInterval) (p : ↥(ZDᶜ)), ‖(Bundle.TotalSpace.mk' F p.1.1.1 ((1 - (s : ℝ)) • p.1.1.2)).2‖ < 3 / 4 := fun s p => by
      change ‖(1 - (s : ℝ)) • p.1.1.2‖ < 3 / 4; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      nlinarith [s.2.1, s.2.2, not_le.mp (show ¬(3 / 4 : ℝ) ≤ ‖p.1.1.2‖ from p.2), norm_nonneg p.1.1.2]
    let H1 : ContinuousMap.Homotopy (ContinuousMap.id ↥U₁) (g1.comp f1) :=
      { toFun := fun sx => e1 ⟨⟨Bundle.TotalSpace.mk' F (e1.symm sx.2).1.1.1 ((1 - (sx.1 : ℝ)) • (e1.symm sx.2).1.1.2), le_trans (le_of_lt (hH1 sx.1 (e1.symm sx.2))) (by norm_num)⟩,
          not_le.mpr (hH1 sx.1 (e1.symm sx.2))⟩
        continuous_toFun := by
          refine e1.continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk
            (continuous_bundle_smul E (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
              (continuous_subtype_val.comp (continuous_subtype_val.comp (e1.symm.continuous.comp continuous_snd)))) _) _)
        map_zero_left := fun x => by
          dsimp only
          have hsub : (⟨⟨Bundle.TotalSpace.mk' F (e1.symm x).1.1.1 ((1 - (0 : ℝ)) • (e1.symm x).1.1.2),
              le_trans (le_of_lt (hH1 0 (e1.symm x))) (by norm_num)⟩, not_le.mpr (hH1 0 (e1.symm x))⟩ : ↥(ZDᶜ)) = e1.symm x :=
            Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
          exact (congrArg e1 hsub).trans (e1.apply_symm_apply x)
        map_one_left := fun x => congrArg e1 (Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))) }
    exact intTopHomology_finite_of_retract f1 g1 H1 n
  have hFinU₂ : ∀ n, Module.Finite ℤ (IntTopHomology ↥U₂ n) := fun n => by
    have : Module.Finite ℤ (IntTopHomology PUnit.{1} n) := by
      cases n with
      | zero => exact Module.Finite.equiv intTopHomologyPUnitZeroEquiv.symm
      | succ k =>
        have := intTopHomology_punit_pos_subsingleton (k + 1) (by omega)
        exact ⟨⟨∅, by ext z; simp [Subsingleton.elim z 0]⟩⟩
    let f2 : C(↥U₂, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
    let g2 : C(PUnit.{1}, ↥U₂) := ⟨fun _ => ⟨thomBasepoint F E, fun p hp => by linarith [(thomMk_eq_basepoint_iff p).mp hp]⟩, continuous_const⟩
    have hT_U₂ : ∀ (s : unitInterval) (x : ↥U₂), thomCollarT F E (s, x.1) ∈ U₂ := fun s x =>
      Quotient.inductionOn x.1 (fun a ha => by
        cases a with
        | inr _ => intro p hp; linarith [(thomMk_eq_basepoint_iff p).mp hp]
        | inl p => intro p' hp'; rcases (thomMk_eq_thomMk_iff p' _).mp hp' with rfl | ⟨h1, _⟩ <;> [exact thomCollarD_half (F := F) E s p (ha p rfl); linarith]) x.2
    let H2 : ContinuousMap.Homotopy (ContinuousMap.id ↥U₂) (g2.comp f2) :=
      { toFun := fun sx => ⟨thomCollarT F E (sx.1, sx.2.1), hT_U₂ sx.1 sx.2⟩
        continuous_toFun := ((continuous_thomCollarT (F := F) E hnorm).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by
          dsimp only; exact Quotient.inductionOn x.1 fun a =>
            Sum.casesOn a (fun ⟨⟨_, _⟩, _⟩ => congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [thomCollarD]))))) (fun _ => rfl))
        map_one_left := fun x => Subtype.ext (by
          dsimp only; exact Quotient.inductionOn x.1 (fun a ha => by
            cases a with | inr _ => rfl | inl p => exact thomMk_eq_basepoint_of_norm_eq_one _ (thomCollarD_one (F := F) E p (ha p rfl))) x.2) }
    exact intTopHomology_finite_of_retract f2 g2 H2 n
  have hFinInter : ∀ n, Module.Finite ℤ (IntTopHomology ↥(U₁ ∩ U₂) n) := fun n => by
    have := hS n
    have hnorm_pos : ∀ x : ↥(U₁ ∩ U₂), 0 < ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ := fun x => by
      linarith [x.2.2 _ (congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, x.2.1⟩))]
    let fI : C(↥(U₁ ∩ U₂), SphereBundle F E) :=
      ⟨fun x => ⟨Bundle.TotalSpace.mk' F (e1.symm ⟨x.1, x.2.1⟩).1.1.1 ((1 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖) • (e1.symm ⟨x.1, x.2.1⟩).1.1.2), by
        have hp := hnorm_pos x; change ‖(1 / ‖_‖) • _‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp), one_div_mul_cancel hp.ne']⟩,
        by refine Continuous.subtype_mk (continuous_bundle_smul E (continuous_const.div (hnorm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
            (e1.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.1))))) (fun x => (hnorm_pos x).ne'))
            (continuous_subtype_val.comp (continuous_subtype_val.comp (e1.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.1))))) _⟩
    let gI : C(SphereBundle F E, ↥(U₁ ∩ U₂)) :=
      ⟨fun s => ⟨(e1 ⟨⟨Bundle.TotalSpace.mk' F s.1.1 ((5 / 8 : ℝ) • s.1.2), by change ‖(5 / 8 : ℝ) • s.1.2‖ ≤ 1; rw [norm_smul, s.2]; norm_num⟩,
          by change ¬((3 / 4 : ℝ) ≤ ‖(5 / 8 : ℝ) • s.1.2‖); rw [norm_smul, s.2]; norm_num⟩).1,
        ⟨(e1 _).2, fun p hp => by
          rcases (thomMk_eq_thomMk_iff p _).mp hp with rfl | ⟨h1, _⟩
          · change (1 / 2 : ℝ) < ‖(5 / 8 : ℝ) • s.1.2‖; rw [norm_smul, s.2]; norm_num
          · linarith⟩⟩,
        by refine Continuous.subtype_mk (continuous_subtype_val.comp (e1.continuous.comp ?_)) _
           exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_bundle_smul E continuous_const continuous_subtype_val) _) _⟩
    have hcoeff : ∀ (s : unitInterval) (x : ↥(U₁ ∩ U₂)), (1 / 2 : ℝ) < ((1 - (s : ℝ)) + (s : ℝ) * (5 / 8 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖)) * ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ ∧
        ((1 - (s : ℝ)) + (s : ℝ) * (5 / 8 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖)) * ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ < 3 / 4 := fun s x => by
      have hp := hnorm_pos x
      have hgt : (1 / 2 : ℝ) < ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ := x.2.2 _ (congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, x.2.1⟩))
      have hlt : ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ < 3 / 4 := not_le.mp (show ¬(3 / 4 : ℝ) ≤ ‖_‖ from (e1.symm ⟨x.1, x.2.1⟩).2)
      have heq : ((1 - (s : ℝ)) + (s : ℝ) * (5 / 8 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖)) * ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ =
          (1 - (s : ℝ)) * ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖ + (s : ℝ) * (5 / 8) := by field_simp [hp.ne']
      rw [heq]; constructor <;> nlinarith [s.2.1, s.2.2]
    let HI : ContinuousMap.Homotopy (ContinuousMap.id ↥(U₁ ∩ U₂)) (gI.comp fI) :=
      { toFun := fun sx =>
          let p := (e1.symm ⟨sx.2.1, sx.2.2.1⟩).1.1
          let c := (1 - (sx.1 : ℝ)) + (sx.1 : ℝ) * (5 / 8 / ‖p.2‖)
          have hc : 0 < c := pos_comb_ts sx.1.2.1 sx.1.2.2 (div_pos (by norm_num) (hnorm_pos sx.2))
          have hnm : ‖c • p.2‖ = c * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
          let q : ↥(ZDᶜ) := ⟨⟨Bundle.TotalSpace.mk' F p.1 (c • p.2), le_trans (le_of_lt (hnm ▸ (hcoeff sx.1 sx.2).2)) (by norm_num)⟩,
            show ¬(3 / 4 : ℝ) ≤ ‖c • p.2‖ from not_le.mpr (hnm ▸ (hcoeff sx.1 sx.2).2)⟩
          ⟨(e1 q).1, ⟨(e1 q).2, fun r hr => by rcases (thomMk_eq_thomMk_iff r q.1).mp hr with rfl | ⟨h1, _⟩ <;> [exact hnm ▸ (hcoeff sx.1 sx.2).1; linarith]⟩⟩
        continuous_toFun := by
          let pFn : unitInterval × ↥(U₁ ∩ U₂) → Bundle.TotalSpace F E := fun sx => (e1.symm ⟨sx.2.1, sx.2.2.1⟩).1.1
          have hpC : Continuous pFn := continuous_subtype_val.comp (continuous_subtype_val.comp (e1.symm.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
          refine Continuous.subtype_mk (continuous_subtype_val.comp (e1.continuous.comp ?_)) _
          exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_bundle_smul E ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul ((continuous_const (y := (5 / 8 : ℝ))).div (hnorm.comp hpC) (fun sx => (hnorm_pos sx.2).ne')))) hpC) _) _
        map_zero_left := fun x => Subtype.ext (by
          refine Eq.trans (b := (e1 (e1.symm ⟨x.1, x.2.1⟩)).1) ?_ (congrArg Subtype.val (e1.apply_symm_apply ⟨x.1, x.2.1⟩))
          exact congrArg (fun z => (e1 z).1) (Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))))
        map_one_left := fun x => Subtype.ext (congrArg (fun z => (e1 z).1) (Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
          change ((1 - (1 : ℝ)) + (1 : ℝ) * (5 / 8 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖)) • (e1.symm ⟨x.1, x.2.1⟩).1.1.2 =
            (5 / 8 : ℝ) • ((1 / ‖(e1.symm ⟨x.1, x.2.1⟩).1.1.2‖) • (e1.symm ⟨x.1, x.2.1⟩).1.1.2)
          rw [smul_smul]; congr 1; ring)))))) }
    exact intTopHomology_finite_of_retract fI gI HI n
  have hUnivFin : Module.Finite ℤ (IntTopHomology ↥(U₁ ∪ U₂) m) := by
    have := hFinU₁ m; have := hFinU₂ m
    cases m with
    | zero => exact Module.Finite.of_surjective (intAbsMVSum U₁ U₂ 0) (intAbsMVSum_zero_surjective hU₁ hU₂)
    | succ k =>
      have := hFinInter k
      have : Module.Finite ℤ (LinearMap.range (intAbsMVConnecting hU₁ hU₂ k)) :=
        Module.Finite.of_fg_top ((Submodule.fg_top _).mpr (IsNoetherian.noetherian _))
      have : Module.Finite ℤ (LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k)) := by
        rw [intAbsMV_exact_at_union hU₁ hU₂ k]; exact Module.Finite.range (intAbsMVSum U₁ U₂ (k + 1))
      have : Module.Finite ℤ (IntTopHomology ↥(U₁ ∪ U₂) (k + 1) ⧸ LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k)) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange (intAbsMVConnecting hU₁ hU₂ k)).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k))
  let eU : ↥(U₁ ∪ U₂) ≃ₜ ThomSpace F E :=
    { toFun := Subtype.val, invFun := fun x => ⟨x, hCov ▸ trivial⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph eU m)

end IntegralThomSpace

section SphereBundleManifold

private def eucProdHomeo (d r : ℕ) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r) ≃ₜ EuclideanSpace ℝ (Fin (d + r)) where
  toFun p := (EuclideanSpace.equiv (Fin (d + r)) ℝ).symm (fun k => Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm k))
  invFun v := ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => v.ofLp (finSumFinEquiv (Sum.inl i))),
               (EuclideanSpace.equiv (Fin r) ℝ).symm (fun j => v.ofLp (finSumFinEquiv (Sum.inr j))))
  left_inv p := Prod.ext (PiLp.ext fun i => by simp) (PiLp.ext fun j => by simp)
  right_inv v := PiLp.ext fun k => by
    have h := (finSumFinEquiv.apply_symm_apply k).symm
    cases h2 : finSumFinEquiv.symm k <;> simp [h2] at h ⊢ <;> rw [h]
  continuous_toFun := (EuclideanSpace.equiv (Fin (d + r)) ℝ).symm.continuous.comp <|
    continuous_pi fun k => by
      cases h : finSumFinEquiv.symm k with
      | inl i => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
      | inr j => exact (EuclideanSpace.proj j).continuous.comp continuous_snd
  continuous_invFun := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => (EuclideanSpace.proj _).continuous)).prodMk
    ((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp (continuous_pi fun j => (EuclideanSpace.proj _).continuous))

private def sphereLocalTriv {B : Type} [TopologicalSpace B] {r : ℕ} (E : B → Type)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin (r + 1))) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r + 1))) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E => ‖p.2‖))
    (p₀ : SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E)
    (t : Bundle.Trivialization (EuclideanSpace ℝ (Fin (r + 1))) (Bundle.TotalSpace.proj : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E → B))
    [t.IsLinear ℝ] :
    OpenPartialHomeomorph (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E) (B × SmoothSphere r) := by
  let F := EuclideanSpace ℝ (Fin (r + 1))
  have ht_nz : ∀ p : SphereBundle F E, p.1.1 ∈ t.baseSet → (t p.1).2 ≠ 0 := fun p hp => by
    have hv : p.1.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [p.2]; norm_num)
    rw [← t.linearEquivAt_apply (R := ℝ) p.1.1 hp p.1.2]; exact (t.linearEquivAt ℝ p.1.1 hp).map_ne_zero_iff.mpr hv
  have hs_nz : ∀ q : B × SmoothSphere r, q.1 ∈ t.baseSet → (t.invFun (q.1, q.2.1)).2 ≠ 0 := fun q hq h0 => by
    have hu : q.2.1 ≠ 0 := ne_zero_of_mem_unit_sphere q.2
    have hpr : (t.invFun (q.1, q.2.1)).1 = q.1 := t.proj_symm_apply' hq
    have hr : t (t.invFun (q.1, q.2.1)) = (q.1, q.2.1) := t.right_inv (by rw [t.mem_target]; exact hq)
    have ht0 : (t (t.invFun (q.1, q.2.1))).2 = 0 := by
      have hsrc : (t.invFun (q.1, q.2.1)).1 ∈ t.baseSet := hpr.symm ▸ hq
      rw [← t.linearEquivAt_apply (R := ℝ) (t.invFun (q.1, q.2.1)).1 hsrc (t.invFun (q.1, q.2.1)).2, h0, map_zero]
    exact hu ((Prod.mk.inj hr).2.symm.trans ht0)
  let toFn : SphereBundle F E → B × SmoothSphere r := fun p =>
    if hp : p.1.1 ∈ t.baseSet then
      (p.1.1, ⟨(1 / ‖(t p.1).2‖) • (t p.1).2, by
        have hpos : 0 < ‖(t p.1).2‖ := norm_pos_iff.mpr (ht_nz p hp)
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']⟩)
    else (p.1.1, smoothSphereBasepoint r)
  let invFn : B × SmoothSphere r → SphereBundle F E := fun q =>
    if hq : q.1 ∈ t.baseSet then
      ⟨Bundle.TotalSpace.mk' F (t.invFun (q.1, q.2.1)).1 ((1 / ‖(t.invFun (q.1, q.2.1)).2‖) • (t.invFun (q.1, q.2.1)).2), by
        have hpos : 0 < ‖(t.invFun (q.1, q.2.1)).2‖ := norm_pos_iff.mpr (hs_nz q hq)
        change ‖(1 / ‖_‖) • _‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne']⟩
    else p₀
  let src : Set (SphereBundle F E) := (fun p => p.1.1) ⁻¹' t.baseSet
  let tgt : Set (B × SmoothSphere r) := t.baseSet ×ˢ Set.univ
  have hto_cont : ContinuousOn toFn src := by
    have hfst : ContinuousOn (fun p : SphereBundle F E => (toFn p).1) src :=
      ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).continuousOn.congr fun p hp => by have hp' : p.1.1 ∈ t.baseSet := hp; simp [toFn, hp']
    have hsnd : ContinuousOn (fun p : SphereBundle F E => ((toFn p).2 : F)) src := by
      have ht2 : ContinuousOn (fun p : SphereBundle F E => (t p.1).2) src :=
        (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp continuous_subtype_val.continuousOn (fun p hp => by rw [t.mem_source]; exact hp)
      exact (((continuousOn_const (c := (1 : ℝ))).div (continuous_norm.comp_continuousOn ht2) fun p hp => norm_ne_zero_iff.mpr (ht_nz p hp)).smul ht2).congr
        fun p hp => by have hp' : p.1.1 ∈ t.baseSet := hp; simp [toFn, hp']
    exact hfst.prodMk (continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp hsnd).subtype_mk _))
  have hinv_cont : ContinuousOn invFn tgt := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hraw : ContinuousOn (fun q : B × SmoothSphere r => t.invFun (q.1, q.2.1)) tgt :=
      t.continuousOn_invFun.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn (fun q hq => by rw [t.mem_target]; exact hq.1)
    have hsc : ContinuousOn (fun q : B × SmoothSphere r => (1 : ℝ) / ‖(t.invFun (q.1, q.2.1)).2‖) tgt :=
      continuousOn_const.div (hnorm.comp_continuousOn hraw) fun q hq => norm_ne_zero_iff.mpr (hs_nz q hq.1)
    have htot : ContinuousOn (fun q : B × SmoothSphere r => Bundle.TotalSpace.mk' F (t.invFun (q.1, q.2.1)).1 ((1 / ‖(t.invFun (q.1, q.2.1)).2‖) • (t.invFun (q.1, q.2.1)).2)) tgt :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_bundle_smul E (continuousOn_iff_continuous_domRestrict.mp hsc) (continuousOn_iff_continuous_domRestrict.mp hraw))
    have hval : ContinuousOn (fun q : B × SmoothSphere r => (invFn q).1) tgt := htot.congr fun q hq => by simp only [invFn, hq.1, ↓reduceDIte]
    exact (continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk _
  exact { toFun := toFn, invFun := invFn, source := src, target := tgt
          map_source' := fun p hp => ⟨by have hp' : p.1.1 ∈ t.baseSet := hp; simp [toFn, hp'], trivial⟩
          map_target' := fun q hq => by simp only [invFn, src, hq.1, ↓reduceDIte, Set.mem_preimage]; exact (t.proj_symm_apply' hq.1).symm ▸ hq.1
          left_inv' := fun p hp => by
            have hp' : p.1.1 ∈ t.baseSet := hp; simp only [toFn, invFn, hp', ↓reduceDIte]
            have hpos : 0 < ‖(t p.1).2‖ := norm_pos_iff.mpr (ht_nz p hp')
            have hinv : t.invFun (p.1.1, (1 / ‖(t p.1).2‖) • (t p.1).2) = Bundle.TotalSpace.mk' F p.1.1 ((1 / ‖(t p.1).2‖) • p.1.2) := by
              apply t.injOn (t.map_target (by rw [t.mem_target]; exact hp')) (by rw [t.mem_source]; exact hp')
              rw [t.right_inv (by rw [t.mem_target]; exact hp')]
              refine Prod.ext (t.proj_toFun (Bundle.TotalSpace.mk' F p.1.1 ((1 / ‖(t p.1).2‖) • p.1.2)) (by rw [t.mem_source]; exact hp')).symm ?_
              change (1 / ‖(t p.1).2‖) • (t p.1).2 = (t (Bundle.TotalSpace.mk' F p.1.1 ((1 / ‖(t p.1).2‖) • p.1.2))).2
              exact ((t.linearEquivAt_apply (R := ℝ) p.1.1 hp' _).symm.trans ((map_smul (t.linearEquivAt ℝ p.1.1 hp') _ _).trans (congrArg _ (t.linearEquivAt_apply (R := ℝ) p.1.1 hp' p.1.2)))).symm
            refine Subtype.ext (by
              change Bundle.TotalSpace.mk' F (t.invFun (p.1.1, (1 / ‖(t p.1).2‖) • (t p.1).2)).1 ((1 / ‖(t.invFun (p.1.1, (1 / ‖(t p.1).2‖) • (t p.1).2)).2‖) • (t.invFun (p.1.1, (1 / ‖(t p.1).2‖) • (t p.1).2)).2) = p.1
              rw [hinv]; refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
              change (1 / ‖(1 / ‖(t p.1).2‖) • p.1.2‖) • ((1 / ‖(t p.1).2‖) • p.1.2) = p.1.2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), p.2, mul_one, smul_smul, one_div_div, div_one, mul_one_div_cancel hpos.ne', one_smul])
          right_inv' := fun q hq => by
            have hpr : (t.invFun (q.1, q.2.1)).1 = q.1 := t.proj_symm_apply' hq.1
            have hpos : 0 < ‖(t.invFun (q.1, q.2.1)).2‖ := norm_pos_iff.mpr (hs_nz q hq.1)
            simp only [toFn, invFn, hq.1, ↓reduceDIte, hpr]; refine Prod.ext rfl (Subtype.ext ?_)
            have htu : (t (Bundle.TotalSpace.mk' F (t.invFun (q.1, q.2.1)).1 ((1 / ‖(t.invFun (q.1, q.2.1)).2‖) • (t.invFun (q.1, q.2.1)).2))).2 = (1 / ‖(t.invFun (q.1, q.2.1)).2‖) • q.2.1 := by
              have hmem : (t.invFun (q.1, q.2.1)).1 ∈ t.baseSet := hpr.symm ▸ hq.1
              rw [← t.linearEquivAt_apply (R := ℝ) _ hmem, map_smul, t.linearEquivAt_apply (R := ℝ) _ hmem]
              congr 1; exact (Prod.mk.inj (t.right_inv (by rw [t.mem_target]; exact hq.1))).2
            have hqnorm : ‖q.2.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp q.2.2
            change (1 / ‖(t _).2‖) • (t _).2 = q.2.1
            rw [htu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), hqnorm, mul_one, smul_smul, one_div_div, div_one, mul_one_div_cancel hpos.ne', one_smul]
          open_source := t.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp continuous_subtype_val)
          open_target := t.open_baseSet.prod isOpen_univ, continuousOn_toFun := hto_cont, continuousOn_invFun := hinv_cont }

/-- Topological manifold `ChartedSpace` on any unit sphere bundle over a `ChartedSpace` base. -/
@[instance_reducible]
def sphereBundleChartedSpace {B : Type} [TopologicalSpace B] {d r : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] (E : B → Type)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin (r + 1))) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r + 1))) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E => ‖p.2‖)) :
    ChartedSpace (EuclideanSpace ℝ (Fin (d + r))) (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r + 1))) = r + 1) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let ch : SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E → OpenPartialHomeomorph (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E) (EuclideanSpace ℝ (Fin (d + r))) := fun p₀ =>
    let t := trivializationAt (EuclideanSpace ℝ (Fin (r + 1))) E p₀.1.1; let tr := sphereLocalTriv E hnorm p₀ t
    (tr.trans ((chartAt (EuclideanSpace ℝ (Fin d)) p₀.1.1).prod (chartAt (EuclideanSpace ℝ (Fin r)) (tr p₀).2))).transHomeomorph (eucProdHomeo d r)
  exact { atlas := Set.range ch, chartAt := ch, chart_mem_atlas := fun p => ⟨p, rfl⟩
          mem_chart_source := fun p₀ => by
            let t := trivializationAt (EuclideanSpace ℝ (Fin (r + 1))) E p₀.1.1
            have hp₀ : p₀ ∈ (sphereLocalTriv E hnorm p₀ t).source := mem_baseSet_trivializationAt _ E p₀.1.1
            have hfst : (sphereLocalTriv E hnorm p₀ t p₀).1 = p₀.1.1 := by have hmem : p₀.1.1 ∈ t.baseSet := hp₀; simp [sphereLocalTriv, hmem]
            refine ⟨hp₀, ⟨?_, mem_chart_source _ _⟩⟩
            change (sphereLocalTriv E hnorm p₀ t p₀).1 ∈ _; rw [hfst]; exact mem_chart_source _ p₀.1.1 }

/-- Every unit sphere bundle over a compact Hausdorff `ChartedSpace` has finitely generated integral homology. -/
theorem sphereBundle_intHomology_finite {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] {d r : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) B]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E)]
    [T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E)] [FiberBundle (EuclideanSpace ℝ (Fin (r + 1))) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r + 1))) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) E => ‖p.2‖)) [CompactSpace (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E)] (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E) m) := by
  let _ := sphereBundleChartedSpace (d := d) (r := r) E hnorm
  exact intManifold_homology_finite (d + r) (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) E) m

/-- Concrete non-vacuous sanity check: `H^1(Th(ℝ^2 → pt); ℤ)` is subsingleton. -/
theorem integralThomSpaceAndFiniteness_sanity :
    Subsingleton (IntTopCohomology (ThomSpace (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))) 1) :=
  intThomSpace_lt_subsingleton _ (trivialBundleOrientation 2)
    (continuous_iff_continuousAt.mpr fun _ => continuous_norm.continuousAt.comp ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 2)) (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) id).mp continuousAt_id).2) le_rfl (by omega)

end SphereBundleManifold

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
