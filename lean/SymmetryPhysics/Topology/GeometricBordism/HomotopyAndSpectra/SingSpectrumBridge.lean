/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingPiEquiv
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.StableHomotopyCore
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumGenEM

/-!
# Singular Functor Bridge From Topological Spectra to Simplicial Kan Spectra

Bridges sequential topological spectra (`StableHomotopy.Spectrum`) to simplicial Kan spectra
(`KanSpectra.KanSpectrum`) via the singular simplicial set functor `TopCat.toSSet`:

1. `coneSuspMap`: canonical conical suspension map `C(Δ^q, X) → C(Δ^{q+1}, Σ X)` collapsing
   vertex `0` and face `0` to the suspension basepoint, natural in `SimplexCategory` along
   `shiftMap`, and strictly compatible with `stickBreak` and `suspGenLoop` pointwise.
2. `singSpectrum : Spectrum → KanSpectrum`: sends a topological spectrum `E` to the Kan
   spectrum `(Sing E_n, *, σ_n : Sing E_n ⟶ Ω_L(Sing E_{n+1}))`.
3. `singSpectrumStableHomotopyEquiv`: canonical additive group isomorphism
   `kanStableHomotopyGroup (singSpectrum E) k ≃+ stableHomotopyGroup E k` for every `k : ℤ`.
4. `spectrumMod2Cohomology : Spectrum → GradedAModule`: genuine mod-2 Steenrod module
   `kanSpectrumMod2Cohomology (singSpectrum E)` for every sequential topological spectrum.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Filter Topology
open scoped unitInterval Topology Topology.Homotopy BigOperators
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
open SymmetryPhysics.Topology.GeometricBordism.KanSpectra
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumGenEM
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SingKan

namespace SymmetryPhysics.Topology.GeometricBordism.SingSpectrum

/-! ### 1. Conical Suspension Map `C(Δ^q, X) → C(Δ^{q+1}, Σ X)` -/

section ConeSuspension

private lemma stdSimplex_coord_le_one {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    t.1 j ≤ 1 := by
  have hsum := t.2.2
  have hle := Finset.single_le_sum (fun r _ => t.2.1 r) (Finset.mem_univ j)
  linarith

private def coneTail {q : ℕ} (t : stdSimplex ℝ (Fin (q + 2))) (ht : t.1 0 < 1) :
    stdSimplex ℝ (Fin (q + 1)) :=
  have hpos : 0 < 1 - t.1 0 := sub_pos.mpr ht
  ⟨fun a => t.1 a.succ / (1 - t.1 0), fun a => div_nonneg (t.2.1 a.succ) (le_of_lt hpos), by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
    rw [show (∑ a : Fin (q + 1), t.1 a.succ) = 1 - t.1 0 by linarith, mul_inv_cancel₀ (ne_of_gt hpos)]⟩

/-- Canonical conical suspension `C(Δ^q, X) → C(Δ^{q+1}, Σ X)`: sends `t` with `t₀ < 1` to
`suspMk x₀ (g (tail t)) t₀` and `t` with `t₀ = 1` to `suspBasepoint x₀`. -/
def coneSuspMap {X : Type} [TopologicalSpace X] (x₀ : X) {q : ℕ}
    (g : C(stdSimplex ℝ (Fin (q + 1)), X)) :
    C(stdSimplex ℝ (Fin (q + 2)), ReducedSuspension X x₀) := by
  classical
  let f : stdSimplex ℝ (Fin (q + 2)) → ReducedSuspension X x₀ := fun t =>
    if ht : t.1 0 < 1 then
      suspMk x₀ (g (coneTail t ht)) ⟨t.1 0, t.2.1 0, stdSimplex_coord_le_one t 0⟩
    else suspBasepoint x₀
  refine ⟨f, ?_⟩
  rw [continuous_iff_continuousAt]; intro t; rw [ContinuousAt]; intro U hU; show f ⁻¹' U ∈ 𝓝 t
  by_cases ht : t.1 0 < 1
  · let openSet : Set (stdSimplex ℝ (Fin (q + 2))) := Set.ofPred fun t' => t'.1 0 < 1
    have htail_cont : Continuous (fun t' : openSet => coneTail t'.1 t'.2) :=
      Continuous.subtype_mk (continuous_pi fun a => by
        have ha : Continuous (fun t' : openSet => t'.1.1 a.succ) :=
          ((continuous_apply a.succ).comp continuous_subtype_val).comp continuous_subtype_val
        have h0 : Continuous (fun t' : openSet => 1 - t'.1.1 0) :=
          continuous_const.sub (((continuous_apply (0 : Fin (q + 2))).comp continuous_subtype_val).comp continuous_subtype_val)
        exact ha.div h0 fun t' => sub_ne_zero.mpr (ne_of_gt t'.2)) _
    have h0_cont : Continuous (fun t' : openSet => (⟨t'.1.1 0, t'.1.2.1 0, stdSimplex_coord_le_one t'.1 0⟩ : I)) :=
      Continuous.subtype_mk (((continuous_apply (0 : Fin (q + 2))).comp continuous_subtype_val).comp continuous_subtype_val) _
    let gOpen : C(openSet, ReducedSuspension X x₀) :=
      ⟨fun t' => suspMk x₀ (g (coneTail t'.1 t'.2)) ⟨t'.1.1 0, t'.1.2.1 0, stdSimplex_coord_le_one t'.1 0⟩,
       continuous_quotient_mk'.comp ((g.continuous.comp htail_cont).prodMk h0_cont)⟩
    have hgU : gOpen ⁻¹' U ∈ 𝓝 (⟨t, ht⟩ : openSet) :=
      gOpen.continuous.continuousAt (by
        change U ∈ 𝓝 (suspMk x₀ (g (coneTail t ht)) ⟨t.1 0, t.2.1 0, stdSimplex_coord_le_one t 0⟩)
        simpa only [f, dif_pos ht] using hU)
    rw [nhds_induced] at hgU; rcases hgU with ⟨A, hA, hAsub⟩
    refine Filter.mem_of_superset
      (Filter.inter_mem hA ((isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const).mem_nhds ht)) ?_
    rintro t' ⟨ht'A, ht'lt⟩
    have hlt' : t'.1 0 < 1 := ht'lt
    have hmem : gOpen ⟨t', hlt'⟩ ∈ U := hAsub ht'A
    show f t' ∈ U; dsimp only [f]; rw [dif_pos hlt']; exact hmem
  · obtain ⟨U₀, hU₀sub, hU₀open, hx0U₀⟩ := mem_nhds_iff.mp hU
    have hx0U₀' : suspBasepoint x₀ ∈ U₀ := by simpa [f, dif_neg ht] using hx0U₀
    let p : C(stdSimplex ℝ (Fin (q + 1)) × I, ReducedSuspension X x₀) :=
      ⟨fun r => suspMk x₀ (g r.1) r.2,
       continuous_quotient_mk'.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨V, W, _, hWopen, hUV, h1W, hVW⟩ :=
      generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (1 : I)))
        (hU₀open.preimage p.continuous) (by
          rintro ⟨z, u⟩ ⟨_, hu⟩
          change suspMk x₀ (g z) u ∈ U₀
          rw [show u = 1 from mem_singleton_iff.mp hu, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]
          exact hx0U₀')
    let coord0 : C(stdSimplex ℝ (Fin (q + 2)), I) :=
      ⟨fun t' => ⟨t'.1 0, t'.2.1 0, stdSimplex_coord_le_one t' 0⟩,
       Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _⟩
    have ht1 : coord0 t = 1 := Subtype.ext (le_antisymm (stdSimplex_coord_le_one t 0) (not_lt.mp ht))
    refine Filter.mem_of_superset ((hWopen.preimage coord0.continuous).mem_nhds (show coord0 t ∈ W by rw [ht1]; exact h1W rfl)) ?_
    intro t' ht'W; show f t' ∈ U; apply hU₀sub; dsimp only [f]
    split_ifs with ht'lt
    · exact hVW (show (coneTail t' ht'lt, coord0 t') ∈ V ×ˢ W from ⟨hUV (mem_univ _), ht'W⟩)
    · exact hx0U₀'

lemma coneSuspMap_const {X : Type} [TopologicalSpace X] (x₀ : X) (q : ℕ) (t : stdSimplex ℝ (Fin (q + 2))) :
    coneSuspMap x₀ (ContinuousMap.const (stdSimplex ℝ (Fin (q + 1))) x₀) t = suspBasepoint x₀ := by
  dsimp only [coneSuspMap, ContinuousMap.coe_mk]
  split_ifs with ht
  · exact suspMk_eq_basepoint (Or.inl rfl)
  · rfl

lemma coneSuspMap_vertexZero {X : Type} [TopologicalSpace X] (x₀ : X) {q : ℕ}
    (g : C(stdSimplex ℝ (Fin (q + 1)), X)) :
    coneSuspMap x₀ g (stdSimplex.vertex (0 : Fin (q + 2))) = suspBasepoint x₀ := by
  dsimp only [coneSuspMap, ContinuousMap.coe_mk]
  rw [dif_neg (by simp)]

lemma coneSuspMap_faceZero {X : Type} [TopologicalSpace X] (x₀ : X) {q : ℕ}
    (g : C(stdSimplex ℝ (Fin (q + 1)), X)) (z : stdSimplex ℝ (Fin (q + 1))) :
    coneSuspMap x₀ g (stdSimplex.map (0 : Fin (q + 2)).succAbove z) = suspBasepoint x₀ := by
  dsimp only [coneSuspMap, ContinuousMap.coe_mk]
  have h0 : (stdSimplex.map (0 : Fin (q + 2)).succAbove z).1 0 = 0 := stdSimplex_map_succAbove_self 0 z
  rw [dif_pos (by linarith)]
  exact suspMk_eq_basepoint (Or.inr (Or.inl (Subtype.ext h0)))

private lemma shiftMap_hom_zero {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) :
    (⇑(ConcreteCategory.hom (shiftMap φ))) (0 : Fin (q₁.len + 2)) = 0 := rfl

private lemma shiftMap_hom_succ {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂) (a : Fin (q₁.len + 1)) :
    (⇑(ConcreteCategory.hom (shiftMap φ))) a.succ = ((⇑(ConcreteCategory.hom φ)) a).succ := rfl

private lemma stdSimplex_map_shiftMap_zero {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂)
    (t : stdSimplex ℝ (Fin (q₁.len + 2))) :
    (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t).1 0 = t.1 0 := by
  change FunOnFinite.linearMap ℝ ℝ (⇑(ConcreteCategory.hom (shiftMap φ))) t.1 0 = t.1 0
  rw [FunOnFinite.linearMap_apply_apply]
  have hfilt : Finset.univ.filter (fun x : Fin (q₁.len + 2) => (⇑(ConcreteCategory.hom (shiftMap φ))) x = 0) = {0} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.cases (by simp [shiftMap_hom_zero]) (fun a => ?_) x
    simp [shiftMap_hom_succ, Fin.succ_ne_zero]
  rw [hfilt, Finset.sum_singleton]

private lemma stdSimplex_map_shiftMap_succ {q₁ q₂ : SimplexCategory} (φ : q₁ ⟶ q₂)
    (t : stdSimplex ℝ (Fin (q₁.len + 2))) (b : Fin (q₂.len + 1)) :
    (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t).1 b.succ =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (q₁.len + 1) => (⇑(ConcreteCategory.hom φ)) a = b), t.1 a.succ := by
  change FunOnFinite.linearMap ℝ ℝ (⇑(ConcreteCategory.hom (shiftMap φ))) t.1 b.succ = _
  rw [FunOnFinite.linearMap_apply_apply]
  have hne : ∀ x ∈ Finset.univ.filter (fun x : Fin (q₁.len + 2) => (⇑(ConcreteCategory.hom (shiftMap φ))) x = b.succ),
      x ≠ 0 := fun x hx h0 => by
    have h2 := (Finset.mem_filter.mp hx).2
    rw [h0, shiftMap_hom_zero] at h2; exact Fin.succ_ne_zero b h2.symm
  refine Finset.sum_bij (fun x hx => x.pred (hne x hx)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr (hne x hx)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.pred_succ] at hx ⊢
    exact Fin.succ_injective _ (by simpa [shiftMap_hom_succ] using hx)
  · intro x₁ hx₁ x₂ hx₂ h
    rw [← Fin.succ_pred x₁ (hne x₁ hx₁), ← Fin.succ_pred x₂ (hne x₂ hx₂), h]
  · intro a ha
    refine ⟨a.succ, ?_, Fin.pred_succ a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [shiftMap_hom_succ, ha]
  · intro x hx; rw [Fin.succ_pred x (hne x hx)]

lemma coneSuspMap_natural {X : Type} [TopologicalSpace X] (x₀ : X) {q₁ q₂ : SimplexCategory}
    (φ : q₁ ⟶ q₂) (g : C(stdSimplex ℝ (Fin (q₂.len + 1)), X))
    (t : stdSimplex ℝ (Fin (q₁.len + 2))) :
    coneSuspMap x₀ (g.comp ⟨stdSimplex.map (⇑(ConcreteCategory.hom φ)), stdSimplex.continuous_map _⟩) t =
      coneSuspMap x₀ g (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t) := by
  dsimp only [coneSuspMap, ContinuousMap.coe_mk]
  have h0 := stdSimplex_map_shiftMap_zero φ t
  by_cases ht : t.1 0 < 1
  · have ht' : (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t).1 0 < 1 := by rwa [h0]
    rw [dif_pos ht, dif_pos ht']
    have htail : stdSimplex.map (⇑(ConcreteCategory.hom φ)) (coneTail t ht) =
        coneTail (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t) ht' := by
      apply Subtype.ext; funext b
      change FunOnFinite.linearMap ℝ ℝ (⇑(ConcreteCategory.hom φ)) (coneTail t ht).1 b = _
      rw [FunOnFinite.linearMap_apply_apply]
      dsimp only [coneTail]
      rw [stdSimplex_map_shiftMap_succ, h0, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => div_eq_mul_inv _ _
    change suspMk x₀ (g (stdSimplex.map (⇑(ConcreteCategory.hom φ)) (coneTail t ht))) _ = _
    rw [htail]
    exact congrArg (suspMk x₀ _) (Subtype.ext h0.symm)
  · have ht' : ¬ (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ))) t).1 0 < 1 := by rwa [h0]
    rw [dif_neg ht, dif_neg ht']

/-- Strict pointwise compatibility of `coneSuspMap` with `stickBreak` and `suspMk`. -/
lemma coneSuspMap_stickBreak {X : Type} [TopologicalSpace X] (x₀ : X) {m : ℕ}
    (g : C(stdSimplex ℝ (Fin (m + 1)), X)) (s : I^(Fin (m + 1))) :
    coneSuspMap x₀ g (stickBreak (m + 1) s) =
      suspMk x₀ (g (stickBreak m (fun i : Fin m => s i.castSucc))) (s (Fin.last m)) := by
  dsimp only [coneSuspMap, ContinuousMap.coe_mk]
  by_cases ht : (stickBreak (m + 1) s).1 0 < 1
  · rw [dif_pos ht]
    have hne : 1 - (s (Fin.last m) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by simpa [stickBreak_succ_zero] using ht))
    have htail : coneTail (stickBreak (m + 1) s) ht = stickBreak m (fun i => s i.castSucc) := by
      apply Subtype.ext; funext a; dsimp only [coneTail]
      rw [stickBreak_succ_zero, stickBreak_succ_succ, mul_div_cancel_left₀ _ hne]
    rw [htail]
    exact congrArg (suspMk x₀ _) (Subtype.ext (stickBreak_succ_zero s))
  · rw [dif_neg ht]
    have h1 : s (Fin.last m) = 1 :=
      Subtype.ext (le_antisymm (s (Fin.last m)).2.2 (not_lt.mp (by simpa [stickBreak_succ_zero] using ht)))
    rw [h1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]

end ConeSuspension

/-! ### 2. Singular Kan Spectrum `singSpectrum E` -/

section SingSpectrumDef

private def singSpectrumStructApp (E : Spectrum) (n : ℕ) (q : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (TopCat.of (E.space n))).obj q) :
    (kanLoopSpace (TopCat.toSSet.obj (TopCat.of (E.space (n + 1))))
      (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1)))).obj q :=
  let fTop : C(stdSimplex ℝ (Fin (q.unop.len + 1)), E.space n) :=
    TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q x
  let gTop : C(stdSimplex ℝ (Fin (q.unop.len + 2)), E.space (n + 1)) :=
    (E.structMap n).comp (coneSuspMap (E.base n) fTop)
  let gSimp : (TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).obj (op (shiftObj q.unop)) :=
    (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op (shiftObj q.unop))).symm gTop
  ⟨gSimp,
   by
     apply (TopCat.toSSetObj₀Equiv (X := TopCat.of (E.space (n + 1)))).injective
     rw [Equiv.apply_symm_apply]
     change (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋0⦌)
       ((TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).map (fromZero q.unop).op gSimp))
       (default : stdSimplex ℝ (Fin 1)) = E.base (n + 1)
     rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
     have hdef : (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
     rw [hdef, stdSimplex.map_vertex]
     change E.structMap n (coneSuspMap (E.base n) fTop (stdSimplex.vertex 0)) = E.base (n + 1)
     rw [coneSuspMap_vertexZero, E.structMap_base],
   by
     apply (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) q).injective
     apply ContinuousMap.ext; intro z
     change (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) q
       ((TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).δ (0 : Fin (q.unop.len + 2)) gSimp)) z =
       (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) q
         ((TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).map (toZero q.unop).op
           (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1))))) z
     rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply]
     have hv : stdSimplex.map (⇑(ConcreteCategory.hom (toZero q.unop))) z = default := Subsingleton.elim _ _
     rw [hv]
     have hbase : (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋0⦌)
         (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1)))) default = E.base (n + 1) :=
       (TopCat.toSSetObj₀Equiv (X := TopCat.of (E.space (n + 1)))).apply_symm_apply (E.base (n + 1))
     rw [hbase]
     change E.structMap n (coneSuspMap (E.base n) fTop (stdSimplex.map (0 : Fin (q.unop.len + 2)).succAbove z)) =
       E.base (n + 1)
     rw [coneSuspMap_faceZero, E.structMap_base]⟩

private lemma singSpectrumStructApp_val (E : Spectrum) (n : ℕ) (q : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (TopCat.of (E.space n))).obj q) :
    (singSpectrumStructApp E n q x).1 =
      (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op (shiftObj q.unop))).symm
        ((E.structMap n).comp (coneSuspMap (E.base n) (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q x))) := rfl

private def singSpectrumStructMap (E : Spectrum) (n : ℕ) :
    TopCat.toSSet.obj (TopCat.of (E.space n)) ⟶
      kanLoopSpace (TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))) (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1))) where
  app q := TypeCat.ofHom (singSpectrumStructApp E n q)
  naturality q₁ q₂ φ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    change (singSpectrumStructApp E n q₂ ((TopCat.toSSet.obj (TopCat.of (E.space n))).map φ x)).1 =
      (TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).map (shiftMap φ.unop).op (singSpectrumStructApp E n q₁ x).1
    rw [singSpectrumStructApp_val, singSpectrumStructApp_val]
    apply (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op (shiftObj q₂.unop))).injective
    apply ContinuousMap.ext; intro t
    rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
    have hnat : TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q₂
          ((TopCat.toSSet.obj (TopCat.of (E.space n))).map φ x) =
        (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q₁ x).comp
          ⟨stdSimplex.map (⇑(ConcreteCategory.hom φ.unop)), stdSimplex.continuous_map _⟩ :=
      ContinuousMap.ext fun z => TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of (E.space n)) φ.unop x z
    change E.structMap n (coneSuspMap (E.base n)
        (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q₂
          ((TopCat.toSSet.obj (TopCat.of (E.space n))).map φ x)) t) =
      E.structMap n (coneSuspMap (E.base n) (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) q₁ x)
        (stdSimplex.map (⇑(ConcreteCategory.hom (shiftMap φ.unop))) t))
    rw [hnat, coneSuspMap_natural]

/-- Singular Kan spectrum `singSpectrum E` associated to any sequential topological spectrum `E`. -/
def singSpectrum (E : Spectrum) : KanSpectrum where
  space n := TopCat.toSSet.obj (TopCat.of (E.space n))
  kan n := topCat_toSSet_kanComplex (TopCat.of (E.space n))
  base n := TopCat.toSSetObj₀Equiv.symm (E.base n)
  structMap n := singSpectrumStructMap E n
  structMap_base n := by
    apply Subtype.ext
    change (singSpectrumStructApp E n (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (E.base n))).1 =
      (TopCat.toSSet.obj (TopCat.of (E.space (n + 1)))).map (toZero ⦋1⦌).op
        (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1)))
    rw [singSpectrumStructApp_val]
    apply (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋1⦌)).injective
    apply ContinuousMap.ext; intro t
    rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply]
    have hv : stdSimplex.map (⇑(ConcreteCategory.hom (toZero ⦋1⦌))) t = default := Subsingleton.elim _ _
    rw [hv]
    have hbase : (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (E.base (n + 1)))) default = E.base (n + 1) :=
      (TopCat.toSSetObj₀Equiv (X := TopCat.of (E.space (n + 1)))).apply_symm_apply (E.base (n + 1))
    rw [hbase]
    have hconst : TopCat.toSSetObjEquiv (TopCat.of (E.space n)) (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (E.base n)) = ContinuousMap.const _ (E.base n) :=
      ContinuousMap.ext fun z => by
        rw [Subsingleton.elim z default]
        exact (TopCat.toSSetObj₀Equiv (X := TopCat.of (E.space n))).apply_symm_apply (E.base n)
    change E.structMap n (coneSuspMap (E.base n) (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (E.base n))) t) = E.base (n + 1)
    rw [hconst, coneSuspMap_const, E.structMap_base]

end SingSpectrumDef

/-! ### 3. Stable Homotopy Group Isomorphism `π_k^s(singSpectrum E) ≃+ π_k^s(E)` -/

section StableHomotopyBridge

private lemma singPiAddEquiv_step_comm (E : Spectrum) (n m : ℕ)
    (x : kanPiAddGroup ((singSpectrum E).space n) ((singSpectrum E).base n) m) :
    singPiAddEquiv (m + 2) (E.space (n + 1)) (E.base (n + 1)) (kanSpectrumLevelStep (singSpectrum E) n m x) =
      haveI : Nonempty (Fin (m + 2)) := ⟨0⟩
      inducedAddHom (m + 3) (E.structMap n) (E.structMap_base n)
        (suspHomotopyHom (m + 2) (E.base n) (singPiAddEquiv (m + 1) (E.space n) (E.base n) x)) := by
  rcases x with x
  refine Quot.inductionOn x fun s => ?_
  let s' : (TopCat.toSSet.obj (TopCat.of (E.space n))).PtSimplex (m + 2)
      (TopCat.toSSetObj₀Equiv.symm (E.base n)) := s
  let sLoop := ptSimplexMap (singSpectrumStructMap E n) ((singSpectrum E).structMap_base n) s'
  let sStep := kanLoopPtSimplexEquiv ((singSpectrum E).space (n + 1)) ((singSpectrum E).base (n + 1)) (m + 2) sLoop
  change Additive.ofMul (⟦singPtSimplexToGenLoop sStep⟧ : π_ (m + 3) (E.space (n + 1)) (E.base (n + 1))) =
    Additive.ofMul (inducedMap (m + 3) (E.structMap n) (E.structMap_base n)
      ⟦suspGenLoop (singPtSimplexToGenLoop s')⟧)
  apply congrArg Additive.ofMul; apply congrArg (Quotient.mk _)
  ext u
  have hsStep : SSet.yonedaEquiv sStep.map = (SSet.yonedaEquiv (s'.map ≫ singSpectrumStructMap E n)).1 :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  have hy : SSet.yonedaEquiv (s'.map ≫ singSpectrumStructMap E n) =
      singSpectrumStructApp E n (op ⦋m + 2⦌) (SSet.yonedaEquiv s'.map) := rfl
  have htop : ptSimplexTop sStep = (E.structMap n).comp (coneSuspMap (E.base n) (ptSimplexTop s')) :=
    (congrArg (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋m + 3⦌))
      ((hsStep.trans (congrArg Subtype.val hy)).trans (singSpectrumStructApp_val E n (op ⦋m + 2⦌) _))).trans
      (Equiv.apply_symm_apply (TopCat.toSSetObjEquiv (TopCat.of (E.space (n + 1))) (op ⦋m + 3⦌)) _)
  change ptSimplexTop sStep (stickBreak (m + 3) u) =
    E.structMap n (suspGenLoop (singPtSimplexToGenLoop s') u)
  rw [htop, ContinuousMap.comp_apply, coneSuspMap_stickBreak]; rfl

private def pointedPiCast {m₁ m₂ : ℕ} [Nonempty (Fin m₁)] [Nonempty (Fin m₂)]
    (h : m₁ = m₂) (X : Type) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyGroup m₁ X x₀ ≃+ PointedHomotopyGroup m₂ X x₀ := by
  subst h; exact AddEquiv.refl _

private lemma kanStableDeg_sub_add (k : ℤ) (r : ℕ) : (kanStableDeg k - 2 + r) + 2 = stableDeg k + r := by
  have h1 : kanStableDeg k = stableDeg k := rfl
  have h2 := two_le_stableDeg k; omega

/-- Levelwise additive isomorphism `kanLevelGroup (singSpectrum E) k r ≃+ spectrumLevelGroup E k r`. -/
private def singLevelEquiv (E : Spectrum) (k : ℤ) (r : ℕ) :
    kanLevelGroup (singSpectrum E) k r ≃+ spectrumLevelGroup E k r :=
  haveI : Nonempty (Fin (stableDeg k + r)) := fin_nonempty_of_one_le (by have := two_le_stableDeg k; omega)
  (singPiAddEquiv (kanStableDeg k - 2 + r + 1) (E.space (kanStableShift k + r))
      (E.base (kanStableShift k + r))).trans
    (pointedPiCast (kanStableDeg_sub_add k r) (E.space (kanStableShift k + r))
      (E.base (kanStableShift k + r)))

private lemma singLevelEquiv_step (E : Spectrum) (k : ℤ) (r : ℕ)
    (x : kanLevelGroup (singSpectrum E) k r) :
    singLevelEquiv E k (r + 1) (kanStepHom (singSpectrum E) k r x) =
      spectrumStepHom E k r (singLevelEquiv E k r x) := by
  have hdeg := kanStableDeg_sub_add k r
  have : Nonempty (Fin (stableDeg k + r)) := fin_nonempty_of_one_le (by have := two_le_stableDeg k; omega)
  have hcast : ∀ (d₁ d₂ : ℕ) [Nonempty (Fin d₁)] [Nonempty (Fin d₂)] (hd : d₁ = d₂)
      (a : PointedHomotopyGroup d₁ (E.space (kanStableShift k + r)) (E.base (kanStableShift k + r))),
      pointedPiCast (congrArg (· + 1) hd) (E.space (kanStableShift k + r + 1))
          (E.base (kanStableShift k + r + 1))
        (inducedAddHom (d₁ + 1) (E.structMap (kanStableShift k + r)) (E.structMap_base (kanStableShift k + r))
          (suspHomotopyHom d₁ (E.base (kanStableShift k + r)) a)) =
        inducedAddHom (d₂ + 1) (E.structMap (kanStableShift k + r)) (E.structMap_base (kanStableShift k + r))
          (suspHomotopyHom d₂ (E.base (kanStableShift k + r))
            (pointedPiCast hd (E.space (kanStableShift k + r)) (E.base (kanStableShift k + r)) a)) := by
    rintro d₁ _ _ _ rfl _; rfl
  change pointedPiCast (congrArg (· + 1) hdeg) (E.space (kanStableShift k + r + 1)) (E.base (kanStableShift k + r + 1))
      (singPiAddEquiv (kanStableDeg k - 2 + r + 2) (E.space (kanStableShift k + r + 1))
        (E.base (kanStableShift k + r + 1))
        (kanSpectrumLevelStep (singSpectrum E) (kanStableShift k + r) (kanStableDeg k - 2 + r) x)) =
    inducedAddHom (stableDeg k + r + 1) (E.structMap (kanStableShift k + r)) (E.structMap_base (kanStableShift k + r))
      (suspHomotopyHom (stableDeg k + r) (E.base (kanStableShift k + r))
        (pointedPiCast hdeg (E.space (kanStableShift k + r)) (E.base (kanStableShift k + r))
          (singPiAddEquiv (kanStableDeg k - 2 + r + 1) (E.space (kanStableShift k + r))
            (E.base (kanStableShift k + r)) x)))
  rw [singPiAddEquiv_step_comm E (kanStableShift k + r) (kanStableDeg k - 2 + r) x]
  exact hcast ((kanStableDeg k - 2 + r) + 2) (stableDeg k + r) hdeg _

/-- **Canonical stable homotopy group isomorphism:** for every sequential topological spectrum `E`
and integer degree `k : ℤ`, `kanStableHomotopyGroup (singSpectrum E) k ≃+ stableHomotopyGroup E k`. -/
def singSpectrumStableHomotopyEquiv (E : Spectrum) (k : ℤ) :
    kanStableHomotopyGroup (singSpectrum E) k ≃+ stableHomotopyGroup E k :=
  let toHom : kanStableHomotopyGroup (singSpectrum E) k →+ stableHomotopyGroup E k :=
    KanSeqColimit.lift (kanStepHom (singSpectrum E) k)
      (fun r => (stableHomotopyGroupOf E k r).comp (singLevelEquiv E k r).toAddMonoidHom)
      fun r x => by
        change stableHomotopyGroupOf E k (r + 1) (singLevelEquiv E k (r + 1) (kanStepHom (singSpectrum E) k r x)) =
          stableHomotopyGroupOf E k r (singLevelEquiv E k r x)
        rw [singLevelEquiv_step, stableHomotopyGroupOf_step]
  let invHom : stableHomotopyGroup E k →+ kanStableHomotopyGroup (singSpectrum E) k :=
    SeqColimit.lift (spectrumStepHom E k)
      (fun r => (KanSeqColimit.of (kanStepHom (singSpectrum E) k) r).comp (singLevelEquiv E k r).symm.toAddMonoidHom)
      fun r y => by
        change KanSeqColimit.of (kanStepHom (singSpectrum E) k) (r + 1)
            ((singLevelEquiv E k (r + 1)).symm (spectrumStepHom E k r y)) =
          KanSeqColimit.of (kanStepHom (singSpectrum E) k) r ((singLevelEquiv E k r).symm y)
        have hstep : (singLevelEquiv E k (r + 1)).symm (spectrumStepHom E k r y) =
            kanStepHom (singSpectrum E) k r ((singLevelEquiv E k r).symm y) := by
          apply (singLevelEquiv E k (r + 1)).injective
          rw [AddEquiv.apply_symm_apply, singLevelEquiv_step, AddEquiv.apply_symm_apply]
        rw [hstep, KanSeqColimit.of_step]
  { toFun := toHom
    invFun := invHom
    left_inv := fun x => Quotient.inductionOn x fun ⟨r, a⟩ => by
      change KanSeqColimit.of (kanStepHom (singSpectrum E) k) r
          ((singLevelEquiv E k r).symm (singLevelEquiv E k r a)) =
        KanSeqColimit.of (kanStepHom (singSpectrum E) k) r a
      rw [AddEquiv.symm_apply_apply]
    right_inv := fun y => Quotient.inductionOn y fun ⟨r, b⟩ => by
      change stableHomotopyGroupOf E k r (singLevelEquiv E k r ((singLevelEquiv E k r).symm b)) =
        stableHomotopyGroupOf E k r b
      rw [AddEquiv.apply_symm_apply]
    map_add' := map_add toHom }

end StableHomotopyBridge

/-! ### 4. Mod-2 Cohomology of a Topological Spectrum and Sanity Check -/

section CohomologyAndSanity

/-- Genuine mod-2 Steenrod cohomology module `H^*(E; 𝔽₂)` of any sequential topological spectrum `E`,
defined via the singular Kan spectrum `singSpectrum E`. For every finite-type spectrum (where each
cohomology group is finite, hence `lim¹ = 0`), this inverse limit computes the genuine spectrum
mod-2 cohomology with its `𝒜`-module action. -/
def spectrumMod2Cohomology (E : Spectrum) : GradedAModule :=
  kanSpectrumMod2Cohomology (singSpectrum E)

/-- Concrete non-vacuous sanity check on the sphere spectrum `𝕊`:
1. `singSpectrumStableHomotopyEquiv sphereSpectrum 0` is a genuine `AddEquiv` sending `0 ↦ 0`;
2. `Sq^0` (the unit `1 ∈ 𝒜_0`) acts as the identity on `spectrumMod2Cohomology sphereSpectrum`. -/
theorem singSpectrumBridge_sanity :
    singSpectrumStableHomotopyEquiv sphereSpectrum 0 0 = 0 ∧
    ∀ (d : ℕ) (x : (spectrumMod2Cohomology sphereSpectrum).carrier d),
      (spectrumMod2Cohomology sphereSpectrum).actA 0 d ⟨1, one_mem_steenrodDeg⟩ x = x :=
  ⟨map_zero (singSpectrumStableHomotopyEquiv sphereSpectrum 0),
   fun d x => (spectrumMod2Cohomology sphereSpectrum).actA_one d x⟩

end CohomologyAndSanity

end SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
