/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.BSpinSerreE3

/-!
# Low-Degree Mod-2 Cohomology of `BSpin(k, N, m)` (`t < 8`)

Completes the mod-2 simplicial Serre spectral sequence for
`ℝℙ^{D-1} → BSpin(k, N, m) → Gr̃_k(ℝ^N)` from `E_3` through `E_9 = E_∞` (`8 ≤ k`, `k + 10 ≤ N`),
proving `bSpin_low_cohomology`: `H^0 = 𝔽₂·1`, `H^1 = H^2 = H^3 = H^5 = 0`, `H^4 = 𝔽₂·w₄`,
`H^6 = 𝔽₂·w₆`, `H^7 = 𝔽₂·w₇` (`1, w₄, w₆, w₇ ≠ 0`). Transgressions `d_3, d_5` are pulled back
from `SimplicialEM2Cohomology` along `exists_bSpinClassifyingMorph` using the Wu formulas
`Sq¹ w₂ = w₃` and `Sq² w₃ = w₅ + w₂ w₃`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology

open SymmetryPhysics.Topology.GeometricBordism FilteredDGASS Generators GrassmannianCohomology
  GrassmannianFull Mod2CapProduct Mod2CohomologyRing NormalizedCochains
  OrientedGrassmannianCohomology PoincareDuality SimplicialEM2 SimplicialSerre
  SteenrodCupI SteenrodSquares SteenrodSSetBridge Tangential ThomCohomology

/-! ### 1. Generic Page-Transition and Bottom-Row Convergence Helpers -/

private lemma dga_subsingleton_succ (C : FilteredMod2DGA.{0}) {r p q : ℕ}
    (h : Subsingleton (C.E r p q)) : Subsingleton (C.E (r + 1) p q) := by
  let _ : Subsingleton (LinearMap.ker (C.diff r p (p + q))) := ⟨fun a b => Subtype.ext (@Subsingleton.elim _ h a.1 b.1)⟩
  exact (C.pageSuccEquiv r p (p + q)).toEquiv.subsingleton

private lemma dga_subsingleton_le (C : FilteredMod2DGA.{0}) {r₁ r₂ p q : ℕ}
    (h : Subsingleton (C.E r₁ p q)) (hr : r₁ ≤ r₂) : Subsingleton (C.E r₂ p q) :=
  Nat.le.rec h (fun _ ih => dga_subsingleton_succ C ih) hr

private lemma dga_subsingleton_succ_of_span_diff_ne (C : FilteredMod2DGA.{0}) {r p q : ℕ}
    {g : C.E r p q} (hspan : ∀ x : C.E r p q, ∃ c : ZMod 2, x = c • g) (hne : C.diff r p (p + q) g ≠ 0) :
    Subsingleton (C.E (r + 1) p q) := by
  have hinj : Function.Injective (C.diff r p (p + q)) := fun x₁ x₂ h => by
    rcases hspan x₁ with ⟨c₁, rfl⟩; rcases hspan x₂ with ⟨c₂, rfl⟩
    have hc : (c₁ - c₂) • C.diff r p (p + q) g = 0 := by rw [sub_smul, ← LinearMap.map_smul, ← LinearMap.map_smul, h, sub_self]
    rw [sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hne)]
  let _ : Subsingleton (LinearMap.ker (C.diff r p (p + q))) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (hinj (ha.trans hb.symm))⟩
  exact (C.pageSuccEquiv r p (p + q)).toEquiv.subsingleton

private lemma dga_subsingleton_succ_of_span_diff_hit (C : FilteredMod2DGA.{0}) {r p q : ℕ}
    (hp : r ≤ p) (hn : 1 ≤ p + q) {g : C.E r p q} (hspan : ∀ x : C.E r p q, ∃ c : ZMod 2, x = c • g)
    {y : C.Page r (p - r) (p + q - 1)}
    (hy : C.pageCast r (Nat.sub_add_cancel hp) (Nat.sub_add_cancel hn) (C.diff r (p - r) (p + q - 1) y) = g) :
    Subsingleton (C.E (r + 1) p q) := by
  refine (C.pageSuccEquiv r p (p + q)).toEquiv.subsingleton_congr.mpr ⟨fun a b => ?_⟩
  have hz : ∀ z : LinearMap.ker (C.diff r p (p + q)) ⧸
      Submodule.comap (LinearMap.ker (C.diff r p (p + q))).subtype (C.incomingRange r p (p + q)), z = 0 :=
    fun z => Quotient.inductionOn' z fun ⟨x, _⟩ => (Submodule.Quotient.mk_eq_zero _).mpr <| by
      change x ∈ C.incomingRange r p (p + q); unfold FilteredMod2DGA.incomingRange
      rw [dif_pos ⟨hp, hn⟩]; rcases hspan x with ⟨c, rfl⟩
      exact ⟨c • y, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, hy]⟩
  rw [hz a, hz b]

private lemma dga_pageSucc_lift (C : FilteredMod2DGA.{0}) {r p q : ℕ} (x : C.E (r + 1) p q) :
    ∃ (y : C.E r p q) (hy : C.diff r p (p + q) y = 0),
      C.pageSuccEquiv r p (p + q) x =
        (Submodule.comap (LinearMap.ker (C.diff r p (p + q))).subtype (C.incomingRange r p (p + q))).mkQ ⟨y, hy⟩ := by
  obtain ⟨⟨y, hy⟩, h⟩ := Quotient.exists_rep (C.pageSuccEquiv r p (p + q) x); exact ⟨y, hy, h.symm⟩

private lemma dga_lift_ne_zero (C : FilteredMod2DGA.{0}) {r p q : ℕ} {x : C.E (r + 1) p q}
    {y : C.E r p q} {hy : C.diff r p (p + q) y = 0}
    (h : C.pageSuccEquiv r p (p + q) x =
      (Submodule.comap (LinearMap.ker (C.diff r p (p + q))).subtype (C.incomingRange r p (p + q))).mkQ ⟨y, hy⟩)
    (hx : x ≠ 0) : y ≠ 0 := fun hy0 => hx <| (C.pageSuccEquiv r p (p + q)).injective <| by rw [h, map_zero]; subst hy0; exact map_zero _

private lemma dga_page_span_succ_of_span (C : FilteredMod2DGA.{0}) {r p q : ℕ} {g : C.E r p q}
    (hspan : ∀ x : C.E r p q, ∃ c : ZMod 2, x = c • g) :
    ∃ g' : C.E (r + 1) p q, ∀ x : C.E (r + 1) p q, ∃ c : ZMod 2, x = c • g' := by
  let Q := Submodule.comap (LinearMap.ker (C.diff r p (p + q))).subtype (C.incomingRange r p (p + q))
  by_cases h0 : C.diff r p (p + q) g = 0
  · refine ⟨(C.pageSuccEquiv r p (p + q)).symm (Q.mkQ ⟨g, h0⟩), fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := dga_pageSucc_lift C x; rcases hspan y with ⟨c, rfl⟩
    refine ⟨c, (C.pageSuccEquiv r p (p + q)).injective ?_⟩
    rw [hxy, map_smul, LinearEquiv.apply_symm_apply]; change Q.mkQ ⟨c • g, hy⟩ = Q.mkQ (c • ⟨g, h0⟩); rfl
  · refine ⟨0, fun x => ⟨0, ?_⟩⟩
    obtain ⟨y, hy, hxy⟩ := dga_pageSucc_lift C x; rcases hspan y with ⟨c, rfl⟩
    have hc0 : c = 0 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c |>.resolve_right fun h1 => h0 (by simpa [h1] using hy)
    rw [zero_smul]; exact (C.pageSuccEquiv r p (p + q)).injective (by rw [hxy, map_zero]; subst hc0; simp [zero_smul])

private lemma baseClassEr_eq_zero_succ {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (hr : 2 ≤ r)
    {b : Mod2CapProduct.Cohomology B n} (h0 : baseClassEr p r n hr b = 0) : baseClassEr p (r + 1) n (by omega) b = 0 :=
  ((serreDGA p).pageSuccEquiv r n n).injective <| by rw [pageSuccEquiv_baseClassEr p r n hr b, map_zero]; exact (congrArg _ (Subtype.ext h0)).trans (map_zero _)

private lemma baseClassEr_ne_zero_succ {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (hr : 2 ≤ r)
    {b : Mod2CapProduct.Cohomology B n} (hne : baseClassEr p r n hr b ≠ 0)
    (hin : n < r ∨ ∃ (h : r ≤ n ∧ 1 ≤ n), Subsingleton ((serreDGA p).Page r (n - r) (n - 1))) :
    baseClassEr p (r + 1) n (by omega) b ≠ 0 := fun h0 => hne <| by
  have hq := congrArg ((serreDGA p).pageSuccEquiv r n n) h0
  rw [pageSuccEquiv_baseClassEr p r n hr b, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  change baseClassEr p r n hr b ∈ (serreDGA p).incomingRange r n n at hq; unfold FilteredMod2DGA.incomingRange at hq
  rcases hin with hlt | ⟨hge, hsub⟩
  · rw [dif_neg (fun h => by omega), Submodule.mem_bot] at hq; exact hq
  · rw [dif_pos hge] at hq; rcases hq with ⟨y, hy⟩; rw [@Subsingleton.elim _ hsub y 0, map_zero] at hy; exact hy.symm

private lemma baseClassEr_span_succ {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (hr : 2 ≤ r)
    {b : Mod2CapProduct.Cohomology B n} (hspan : ∀ x : (serreDGA p).Page r n n, ∃ c : ZMod 2, x = c • baseClassEr p r n hr b) :
    ∀ x : (serreDGA p).Page (r + 1) n n, ∃ c : ZMod 2, x = c • baseClassEr p (r + 1) n (by omega) b := fun x => by
  let Q := Submodule.comap (LinearMap.ker ((serreDGA p).diff r n n)).subtype ((serreDGA p).incomingRange r n n)
  obtain ⟨⟨y, hy⟩, hxy⟩ := Quotient.exists_rep ((serreDGA p).pageSuccEquiv r n n x); rcases hspan y with ⟨c, rfl⟩
  refine ⟨c, ((serreDGA p).pageSuccEquiv r n n).injective ?_⟩
  rw [← hxy, map_smul, pageSuccEquiv_baseClassEr p r n hr b]
  change Q.mkQ ⟨c • baseClassEr p r n hr b, hy⟩ = Q.mkQ (c • ⟨baseClassEr p r n hr b, baseClassEr_diff_zero p r n hr b⟩); rfl

private lemma baseClassEr_span_le {E B : SSet.{0}} (p : E ⟶ B) {r₁ r₂ n : ℕ} {hr₁ : 2 ≤ r₁}
    {b : Mod2CapProduct.Cohomology B n}
    (hspan : ∀ x : (serreDGA p).Page r₁ n n, ∃ c : ZMod 2, x = c • baseClassEr p r₁ n hr₁ b) (hle : r₁ ≤ r₂) :
    ∀ x : (serreDGA p).Page r₂ n n, ∃ c : ZMod 2, x = c • baseClassEr p r₂ n (le_trans hr₁ hle) b :=
  Nat.le.rec hspan (fun hle' ih => baseClassEr_span_succ p (le_trans hr₁ hle') ih) hle

private lemma baseClassEr_ne_zero_of_lt {E B : SSet.{0}} (p : E ⟶ B) {r₁ r₂ n : ℕ} {hr₁ : 2 ≤ r₁}
    {b : Mod2CapProduct.Cohomology B n} (hne : baseClassEr p r₁ n hr₁ b ≠ 0) (hlt : n < r₁) (hle : r₁ ≤ r₂) :
    baseClassEr p r₂ n (le_trans hr₁ hle) b ≠ 0 :=
  Nat.le.rec hne (fun hle' ih => baseClassEr_ne_zero_succ p (le_trans hr₁ hle') ih (Or.inl (lt_of_lt_of_le hlt hle'))) hle

private lemma baseClassEr_span_two_kill {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (hr : 2 ≤ r)
    {b₁ b₂ : Mod2CapProduct.Cohomology B n}
    (hspan : ∀ x : (serreDGA p).Page r n n, ∃ c₁ c₂ : ZMod 2, x = c₁ • baseClassEr p r n hr b₁ + c₂ • baseClassEr p r n hr b₂)
    (hkill : baseClassEr p r n hr b₁ ∈ (serreDGA p).incomingRange r n n) :
    ∀ x : (serreDGA p).Page (r + 1) n n, ∃ c : ZMod 2, x = c • baseClassEr p (r + 1) n (by omega) b₂ := fun x => by
  let Q := Submodule.comap (LinearMap.ker ((serreDGA p).diff r n n)).subtype ((serreDGA p).incomingRange r n n)
  obtain ⟨⟨y, hy⟩, hxy⟩ := Quotient.exists_rep ((serreDGA p).pageSuccEquiv r n n x); rcases hspan y with ⟨c₁, c₂, rfl⟩
  refine ⟨c₂, ((serreDGA p).pageSuccEquiv r n n).injective ?_⟩
  rw [← hxy, map_smul, pageSuccEquiv_baseClassEr p r n hr b₂]
  change Q.mkQ ⟨c₁ • baseClassEr p r n hr b₁ + c₂ • baseClassEr p r n hr b₂, hy⟩ = Q.mkQ (c₂ • ⟨baseClassEr p r n hr b₂, baseClassEr_diff_zero p r n hr b₂⟩)
  refine (Submodule.Quotient.eq _).mpr ?_
  change (c₁ • baseClassEr p r n hr b₁ + c₂ • baseClassEr p r n hr b₂) - c₂ • baseClassEr p r n hr b₂ ∈ (serreDGA p).incomingRange r n n
  rw [add_sub_cancel_right]; exact ((serreDGA p).incomingRange r n n).smul_mem c₁ hkill

/-- Bottom-row convergence: if all `E_9^{p, q}` with `p + q = t` and `q ≥ 1` vanish (`t ≤ 7`), then
total cohomology `H^t(E; 𝔽₂)` is controlled entirely by `E_9^{t, 0}` via `baseClassEr p 9 t`. -/
private lemma serre_bottom_row_abutment {E B : SSet.{0}} (p : E ⟶ B) {t : ℕ} (ht : t ≤ 7)
    (hpos : ∀ p' q', p' + q' = t → 1 ≤ q' → Subsingleton ((serreDGA p).E 9 p' q')) :
    (Subsingleton ((serreDGA p).E 9 t 0) → Subsingleton (Mod2CapProduct.Cohomology E t)) ∧
    (∀ b : Mod2CapProduct.Cohomology B t,
      (∀ x : (serreDGA p).E 9 t 0, ∃ c : ZMod 2, x = c • baseClassEr p 9 t (by omega) b) →
      baseClassEr p 9 t (by omega) b ≠ 0 →
      (∀ z : Mod2CapProduct.Cohomology E t, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyMap p t b) ∧
      Mod2CapProduct.cohomologyMap p t b ≠ 0) := by
  let C := serreDGA p
  have hstep : ∀ {m q : ℕ}, Subsingleton (C.AssocGraded m q) →
      C.filtCohomology m (m + q) = ⊤ → C.filtCohomology (m + 1) (m + q) = ⊤ := fun {m q} hsub htop => by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ C.filtCohomology m (m + q) := by rw [htop]; trivial
    have h0 : (Submodule.comap (C.filtCohomology m (m + q)).subtype (C.filtCohomology (m + 1) (m + q))).mkQ ⟨x, hx⟩ = 0 :=
      @Subsingleton.elim _ hsub _ 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0; exact h0
  have hFtop : C.filtCohomology t t = ⊤ := by
    have hind : ∀ m ≤ t, C.filtCohomology m t = ⊤ := fun m => by
      induction m with
      | zero => intro _; rw [eq_top_iff]; intro x _; refine Quotient.inductionOn' x fun z => ⟨z, by simp [C.F_zero], rfl⟩
      | succ m ih =>
        intro hm; have hmq : m + (t - m) = t := Nat.add_sub_cancel' (by omega)
        rw [← hmq]; exact hstep ((C.convergenceEquiv (r := 9) (p := m) (q := t - m) (by omega) (by omega)).toEquiv.subsingleton_congr.mp (hpos m (t - m) (by omega) (by omega))) (by rw [hmq]; exact ih (by omega))
    exact hind t (le_refl t)
  have hFbot : C.filtCohomology (t + 1) t = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨z, hzF, rfl⟩
    rw [Submodule.mem_bot, show z = 0 from Subtype.ext (C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self t) hzF), map_zero]
  let eTop : C.Cohomology t ≃ₗ[ZMod 2] C.AssocGraded t 0 :=
    (LinearEquiv.ofTop (C.filtCohomology t t) hFtop).symm.trans <|
      (Submodule.quotEquivOfEqBot _ (by rw [eq_bot_iff]; rintro ⟨x, hx⟩ hx'; change x ∈ C.filtCohomology (t + 1) t at hx'; rw [hFbot, Submodule.mem_bot] at hx'; exact Subtype.ext hx')).symm
  have hconv_base : ∀ b : Mod2CapProduct.Cohomology B t,
      C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega) (baseClassEr p 9 t (by omega) b) =
        eTop ((serreDGACohomologyEquiv p t).symm (Mod2CapProduct.cohomologyMap p t b)) := fun b => by
    obtain ⟨y, rfl⟩ := (normCohomologyEquiv B t).surjective b; refine Quotient.inductionOn' y fun α => ?_
    have hcoc : normCoboundary E t (normCochainMap p t α.1) = 0 := by rw [← normCochainMap_coboundary, show normCoboundary B t α.1 = 0 from α.2, map_zero]
    have hZ : normCochainMap p t α.1 ∈ C.Z 9 t t :=
      ⟨fun σ ⟨k, hk, φ, τ, hτ⟩ => by change α.1.1 (p.app (op ⦋t⦌) σ) = 0; rw [hτ]; exact α.1.2 _ ⟨k, hk, φ, τ, rfl⟩,
       by change normCoboundary E t (normCochainMap p t α.1) ∈ C.F (t + 9) (t + 1); rw [hcoc]; exact (C.F _ _).zero_mem⟩
    have hbc : baseClassEr p 9 t (by omega) (normCohomologyEquiv B t (normCohomologyMk B t α)) = C.pageMk 9 t t ⟨normCochainMap p t α.1, hZ⟩ := by
      simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
    have hce : (serreDGACohomologyEquiv p t).symm (normCohomologyEquiv E t (normCohomologyMk E t ⟨normCochainMap p t α.1, hcoc⟩)) = C.cohomologyMk t ⟨normCochainMap p t α.1, hcoc⟩ :=
      LinearEquiv.symm_apply_apply (serreDGACohomologyEquiv p t) _
    change C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega) (baseClassEr p 9 t (by omega) (normCohomologyEquiv B t (normCohomologyMk B t α))) =
      eTop ((serreDGACohomologyEquiv p t).symm (Mod2CapProduct.cohomologyMap p t (normCohomologyEquiv B t (normCohomologyMk B t α))))
    rw [normCohomologyEquiv_map, hce, hbc]; rfl
  refine ⟨fun hsub => (serreDGACohomologyEquiv p t).toEquiv.subsingleton_congr.mp <|
      eTop.toEquiv.subsingleton_congr.mpr ((C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega)).toEquiv.subsingleton_congr.mp hsub),
    fun b hspan hne => ⟨fun z => ?_, fun h0 => hne <| (C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega)).injective <| by rw [hconv_base, h0, map_zero, map_zero, map_zero]⟩⟩
  obtain ⟨c, hc⟩ := hspan ((C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega)).symm (eTop ((serreDGACohomologyEquiv p t).symm z)))
  refine ⟨c, (serreDGACohomologyEquiv p t).symm.injective (eTop.injective ?_)⟩
  have h1 := congrArg (C.convergenceEquiv (r := 9) (p := t) (q := 0) (by omega) (by omega)) hc
  rw [LinearEquiv.apply_symm_apply, map_smul, hconv_base] at h1; simpa only [map_smul] using h1

/-! ### 2. Abstract `E_3 → E_9` Spectral Sequence Computation (`p + q ≤ 7`) -/

private lemma cohomologyCast_rfl {S : SSet.{0}} {n : ℕ} (x : Mod2CapProduct.Cohomology S n) : cohomologyCast S rfl x = x :=
  Quotient.inductionOn' x fun α => by
    change cohomologyCast S rfl (Mod2CapProduct.cohomologyMk S _ α) = Mod2CapProduct.cohomologyMk S _ α
    rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCast_refl S _ α.1)

private lemma cohomology_cup_one {S : SSet.{0}} {n : ℕ} (x : Mod2CapProduct.Cohomology S n) :
    Mod2CapProduct.cup S x (SimplicialSerre.cohomologyOne S) = x := Quotient.inductionOn' x fun α => by
  change Mod2CapProduct.cohomologyMk S (n + 0) ⟨cochainCup S α.1 (fun _ => 1), _⟩ = Mod2CapProduct.cohomologyMk S n α
  congr 1; apply Subtype.ext; funext σ; change α.1 (S.map (frontFace n 0).op σ) * 1 = α.1 σ
  rw [mul_one, show frontFace n 0 = 𝟙 _ from by ext k; rfl, op_id]; exact congrArg α.1 (ConcreteCategory.congr_hom (S.map_id _) σ)

private lemma rpSerreE3EvenMap_pageCast {E B : SSet.{0}} {p : E ⟶ B} {D : ℕ}
    (T : SimplexTrivialFibration p (topSSet (RealProjManifold D))) {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    {r₁ r₂ q₁ q₂ : ℕ} (hr : r₁ = r₂) (hq : q₁ = q₂) (h1 : q₁ ≤ D) (h2 : q₂ ≤ D) (he1 : q₁ % 2 = 0)
    (he2 : q₂ % 2 = 0) (x : Mod2CapProduct.Cohomology B r₁) :
    (serreDGA p).pageCast 3 hr (by omega : r₁ + q₁ = r₂ + q₂) (rpSerreE3EvenMap T hd2 r₁ q₁ h1 he1 x) =
      rpSerreE3EvenMap T hd2 r₂ q₂ h2 he2 (cohomologyCast B hr x) := by
  subst hr; subst hq; exact (dga_pageCast_rfl (serreDGA p) _).trans (congrArg _ (cohomologyCast_rfl x).symm)

private lemma rpSerre_d3_row2 {E B : SSet.{0}} {p : E ⟶ B} {D : ℕ} (hD2 : 2 ≤ D)
    (T : SimplexTrivialFibration p (topSSet (RealProjManifold D)))
    {w₂ : Mod2CapProduct.Cohomology B 2} {w₃ : Mod2CapProduct.Cohomology B 3}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (hd3_g2 : (serreDGA p).diff 3 0 2 (rpSerreE3EvenMap T hd2 0 2 hD2 rfl (SimplicialSerre.cohomologyOne B)) =
      baseClassEr p 3 3 (by decide) w₃)
    (r : ℕ) (b : Mod2CapProduct.Cohomology B r) :
    (serreDGA p).diff 3 r (r + 2) (rpSerreE3EvenMap T hd2 r 2 hD2 rfl b) =
      baseClassEr p 3 (r + 3) (by decide) (Mod2CapProduct.cup B b w₃) := by
  let C := serreDGA p; let g₂ : C.E 3 0 2 := rpSerreE3EvenMap T hd2 0 2 hD2 rfl (SimplicialSerre.cohomologyOne B)
  have hm := rpSerreE3EvenMap_mul T hd2 (r₁ := r) (q₁ := 0) (r₂ := 0) (q₂ := 2) (Nat.zero_le D) rfl hD2 rfl hD2 b (SimplicialSerre.cohomologyOne B)
  rw [rpSerreE3EvenMap_zero, cohomology_cup_one] at hm
  have hfac : rpSerreE3EvenMap T hd2 r 2 hD2 rfl b =
      C.pageCast 3 (Nat.add_zero r) (by omega : r + (0 + 2) = r + 2) (C.pageMul 3 (baseClassEr p 3 r (by decide) b) g₂) := by
    have h1 := congrArg (C.pageCast 3 (Nat.add_zero r) (by omega : r + 0 + (0 + 2) = r + 2)) hm.symm
    rw [rpSerreE3EvenMap_pageCast T hd2 (Nat.add_zero r) (Nat.zero_add 2) _ _ _ _ b, cohomologyCast_rfl] at h1
    refine h1.trans ?_
    change C.pageCast 3 (Nat.add_zero r) (by omega : r + 0 + (0 + 2) = r + 2)
      (C.pageCast 3 rfl (by omega : r + (0 + 2) = r + 0 + (0 + 2)) (C.pageMul 3 (baseClassEr p 3 r (by decide) b) g₂)) = _
    exact dga_pageCast_trans C rfl (Nat.add_zero r) (by omega) (by omega) _
  have hd3_g2' : C.diff 3 0 (0 + 2) g₂ =
      C.pageCast 3 (by decide : 3 = 0 + 3) (by decide : 3 = 0 + 2 + 1) (baseClassEr p 3 3 (by decide) w₃) :=
    hd3_g2.trans (dga_pageCast_rfl C _).symm
  have h0add : ∀ x : C.Page 3 (r + 0 + 3) (r + (0 + 2) + 1), 0 + x = x := zero_add
  rw [hfac, dga_pageCast_diff, FilteredMod2DGA.diff_pageMul, baseClassEr_diff_zero p 3 r (by decide) b,
    map_zero (C.pageMul 3), LinearMap.zero_apply, LinearEquiv.map_zero, h0add, hd3_g2',
    dga_pageMul_pageCast_right, dga_pageCast_trans, dga_pageCast_trans, baseClassEr_mul, dga_pageCast_rfl]

section RPSerreLow

variable {E B : SSet.{0}} {p : E ⟶ B} {D : ℕ} (hD7 : 7 ≤ D)
  (T : SimplexTrivialFibration p (topSSet (RealProjManifold D)))
  (w₂ : Mod2CapProduct.Cohomology B 2) (w₃ : Mod2CapProduct.Cohomology B 3) (w₄ : Mod2CapProduct.Cohomology B 4)
  (w₅ : Mod2CapProduct.Cohomology B 5) (w₆ : Mod2CapProduct.Cohomology B 6) (w₇ : Mod2CapProduct.Cohomology B 7)
  (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
      (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
    (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
  (hd3 : ∃ v₂ : (serreDGA p).Page 3 0 2, (serreDGA p).diff 3 0 2 v₂ = baseClassEr p 3 3 (by decide) w₃)
  (hd5 : ∃ v₄ : (serreDGA p).Page 5 0 4, (serreDGA p).diff 5 0 4 v₄ = baseClassEr p 5 5 (by decide) w₅)
  (hB0 : (∀ b : Mod2CapProduct.Cohomology B 0, ∃ c : ZMod 2, b = c • SimplicialSerre.cohomologyOne B) ∧
    SimplicialSerre.cohomologyOne B ≠ 0)
  (hB_inj : ∀ r ≤ 6, Function.Injective (fun b : Mod2CapProduct.Cohomology B r => Mod2CapProduct.cup B b w₂))
  (hB_cl : (∀ b : Mod2CapProduct.Cohomology B 1, b = 0) ∧
    (∀ b : Mod2CapProduct.Cohomology B 2, ∃ a : Mod2CapProduct.Cohomology B 0, Mod2CapProduct.cup B a w₂ = b) ∧
    (∀ b : Mod2CapProduct.Cohomology B 3, ∃ (c : ZMod 2) (a : Mod2CapProduct.Cohomology B 1), b = c • w₃ + Mod2CapProduct.cup B a w₂) ∧
    (∀ b : Mod2CapProduct.Cohomology B 4, ∃ (c : ZMod 2) (a : Mod2CapProduct.Cohomology B 2), b = c • w₄ + Mod2CapProduct.cup B a w₂) ∧
    (∀ b : Mod2CapProduct.Cohomology B 5, ∃ (c : ZMod 2) (a : Mod2CapProduct.Cohomology B 3), b = c • w₅ + Mod2CapProduct.cup B a w₂) ∧
    (∀ b : Mod2CapProduct.Cohomology B 6, ∃ (c₁ c₂ : ZMod 2) (a : Mod2CapProduct.Cohomology B 4), b = c₁ • Mod2CapProduct.cup B w₃ w₃ + c₂ • w₆ + Mod2CapProduct.cup B a w₂) ∧
    (∀ b : Mod2CapProduct.Cohomology B 7, ∃ (c₁ c₂ : ZMod 2) (a : Mod2CapProduct.Cohomology B 5), b = c₁ • Mod2CapProduct.cup B w₃ w₄ + c₂ • w₇ + Mod2CapProduct.cup B a w₂))
  (hB_ndiv : (∀ a : Mod2CapProduct.Cohomology B 1, Mod2CapProduct.cup B a w₂ ≠ w₃) ∧
    (∀ a : Mod2CapProduct.Cohomology B 2, Mod2CapProduct.cup B a w₂ ≠ w₄) ∧ (∀ a : Mod2CapProduct.Cohomology B 3, Mod2CapProduct.cup B a w₂ ≠ w₅) ∧
    (∀ (c₁ c₂ : ZMod 2), (c₁ ≠ 0 ∨ c₂ ≠ 0) → ∀ a : Mod2CapProduct.Cohomology B 4, Mod2CapProduct.cup B a w₂ ≠ c₁ • Mod2CapProduct.cup B w₃ w₃ + c₂ • w₆) ∧
    (∀ (c₁ c₂ : ZMod 2), (c₁ ≠ 0 ∨ c₂ ≠ 0) → ∀ a : Mod2CapProduct.Cohomology B 5, Mod2CapProduct.cup B a w₂ ≠ c₁ • Mod2CapProduct.cup B w₃ w₄ + c₂ • w₇) ∧
    (∀ a : Mod2CapProduct.Cohomology B 6, Mod2CapProduct.cup B a w₂ ≠ Mod2CapProduct.cup B w₃ w₅))
  (hcomm43 : Mod2CapProduct.cup B w₄ w₃ = Mod2CapProduct.cup B w₃ w₄) (hcomm53 : Mod2CapProduct.cup B w₅ w₃ = Mod2CapProduct.cup B w₃ w₅)

private lemma rpSerre_E4_kill_w3
    (hd3_g2 : (serreDGA p).diff 3 0 2 (rpSerreE3EvenMap T hd2 0 2 (by omega) rfl (SimplicialSerre.cohomologyOne B)) =
      baseClassEr p 3 3 (by decide) w₃)
    {r : ℕ} (hr : 3 ≤ r) (u : Mod2CapProduct.Cohomology B r) (w : Mod2CapProduct.Cohomology B (r + 3))
    (hsp : ∀ b : Mod2CapProduct.Cohomology B (r + 3), ∃ (c₁ c₂ : ZMod 2) (a : Mod2CapProduct.Cohomology B (r + 1)),
      b = c₁ • Mod2CapProduct.cup B u w₃ + c₂ • w + cohomologyCast B (by omega : r + 1 + 2 = r + 3) (Mod2CapProduct.cup B a w₂))
    (hgen : ∀ x : (serreDGA p).E 3 r 2, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 r 2 (by omega) rfl u)
    (hnd : ∀ c : ZMod 2, ∀ a : Mod2CapProduct.Cohomology B (r + 1),
      cohomologyCast B (by omega : r + 1 + 2 = r + 3) (Mod2CapProduct.cup B a w₂) ≠ c • Mod2CapProduct.cup B u w₃ + w) :
    (∀ x : (serreDGA p).Page 4 (r + 3) (r + 3), ∃ c : ZMod 2, x = c • baseClassEr p 4 (r + 3) (by decide) w) ∧
    baseClassEr p 4 (r + 3) (by decide) w ≠ 0 := by
  let C := serreDGA p; have hd3_row2 := rpSerre_d3_row2 (by omega : 2 ≤ D) T hd2 hd3_g2
  have hsp3 : ∀ x : C.Page 3 (r + 3) (r + 3), ∃ c₁ c₂ : ZMod 2,
      x = c₁ • baseClassEr p 3 (r + 3) (by decide) (Mod2CapProduct.cup B u w₃) + c₂ • baseClassEr p 3 (r + 3) (by decide) w := fun x => by
    obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 (r + 3) 0 (Nat.zero_le D) rfl x; rcases hsp b with ⟨c₁, c₂, a, rfl⟩
    have ha0 : rpSerreE3EvenMap T hd2 (r + 3) 0 (Nat.zero_le D) rfl (cohomologyCast B (by omega : r + 1 + 2 = r + 3) (Mod2CapProduct.cup B a w₂)) = 0 := by
      rw [rpSerreE3EvenMap_eq_zero_iff T hd2 (r + 3) 0 (by omega) rfl, dif_pos (by omega)]; exact ⟨a, rfl⟩
    exact ⟨c₁, c₂, by rw [map_add, map_add, map_smul, map_smul, ha0, add_zero, rpSerreE3EvenMap_zero, rpSerreE3EvenMap_zero]⟩
  have hkill : baseClassEr p 3 (r + 3) (by decide) (Mod2CapProduct.cup B u w₃) ∈ C.incomingRange 3 (r + 3) (r + 3) := by
    unfold FilteredMod2DGA.incomingRange; rw [dif_pos ⟨by omega, by omega⟩]
    refine ⟨C.pageCast 3 (by omega : r = r + 3 - 3) (by omega : r + 2 = r + 3 - 1) (rpSerreE3EvenMap T hd2 r 2 (by omega) rfl u), ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [dga_pageCast_diff, dga_pageCast_trans, hd3_row2 r u, dga_pageCast_rfl]
  refine ⟨baseClassEr_span_two_kill p (by decide) hsp3 hkill, fun h0 => ?_⟩
  have hq := congrArg (C.pageSuccEquiv 3 (r + 3) (r + 3)) h0
  rw [pageSuccEquiv_baseClassEr p 3 (r + 3) (by decide) w, LinearEquiv.map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  change baseClassEr p 3 (r + 3) (by decide) w ∈ C.incomingRange 3 (r + 3) (r + 3) at hq
  unfold FilteredMod2DGA.incomingRange at hq; rw [dif_pos ⟨by omega, by omega⟩] at hq; rcases hq with ⟨y, hy⟩
  rcases hgen (C.pageCast 3 (by omega : r + 3 - 3 = r) (by omega : r + 3 - 1 = r + 2) y) with ⟨c, hc⟩
  have hy' : y = C.pageCast 3 (by omega : r = r + 3 - 3) (by omega : r + 2 = r + 3 - 1) (c • rpSerreE3EvenMap T hd2 r 2 (by omega) rfl u) := by
    rw [← hc, dga_pageCast_trans, dga_pageCast_rfl]
  rw [hy'] at hy; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul] at hy
  rw [dga_pageCast_diff, dga_pageCast_trans, hd3_row2 r u, dga_pageCast_rfl] at hy
  have hdiff0 : rpSerreE3EvenMap T hd2 (r + 3) 0 (Nat.zero_le D) rfl (c • Mod2CapProduct.cup B u w₃ + w) = 0 := by
    rw [map_add, map_smul, rpSerreE3EvenMap_zero, rpSerreE3EvenMap_zero, hy, ← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
  rw [rpSerreE3EvenMap_eq_zero_iff T hd2 (r + 3) 0 (by omega) rfl, dif_pos (by omega)] at hdiff0; rcases hdiff0 with ⟨a, ha⟩; exact hnd c a ha

include hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hB0 hB_inj hB_cl hB_ndiv in
private lemma rpSerre_E3_summary :
    (∀ r q, r + q ≤ 7 → q % 2 = 1 → Subsingleton ((serreDGA p).E 3 r q)) ∧
    (∀ r q, (r = 1 ∨ r = 2) → q ≤ 6 → q % 2 = 0 → Subsingleton ((serreDGA p).E 3 r q)) ∧
    (∀ (q : ℕ) (hq : q ≤ 6) (hev : q % 2 = 0),
      (∀ x : (serreDGA p).E 3 0 q, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 0 q (by omega) hev (SimplicialSerre.cohomologyOne B)) ∧
      (∀ x : (serreDGA p).E 3 3 q, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 3 q (by omega) hev w₃) ∧
      (∀ x : (serreDGA p).E 3 4 q, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 4 q (by omega) hev w₄) ∧
      (∀ x : (serreDGA p).E 3 5 q, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 5 q (by omega) hev w₅)) ∧
    (∀ (q : ℕ) (hq : q ≤ 6) (hev : q % 2 = 0),
      rpSerreE3EvenMap T hd2 0 q (by omega) hev (SimplicialSerre.cohomologyOne B) ≠ 0 ∧
      rpSerreE3EvenMap T hd2 3 q (by omega) hev w₃ ≠ 0 ∧
      rpSerreE3EvenMap T hd2 4 q (by omega) hev w₄ ≠ 0 ∧
      rpSerreE3EvenMap T hd2 5 q (by omega) hev w₅ ≠ 0) := by
  have hE3_w2 : ∀ (r q : ℕ) (hq : q ≤ 6) (hev : q % 2 = 0) (hr : 2 ≤ r) (a : Mod2CapProduct.Cohomology B (r - 2)),
      rpSerreE3EvenMap T hd2 r q (by omega) hev (cohomologyCast B (Nat.sub_add_cancel hr) (Mod2CapProduct.cup B a w₂)) = 0 :=
    fun r q hq hev hr a => by rw [rpSerreE3EvenMap_eq_zero_iff T hd2 r q (by omega) hev, dif_pos hr]; exact ⟨a, rfl⟩
  have hsp : ∀ {r q : ℕ} (hq : q ≤ 6) (hev : q % 2 = 0) (hr : 2 ≤ r) (w : Mod2CapProduct.Cohomology B r)
      (h : ∀ b : Mod2CapProduct.Cohomology B r, ∃ (c : ZMod 2) (a : Mod2CapProduct.Cohomology B (r - 2)),
        b = c • w + cohomologyCast B (Nat.sub_add_cancel hr) (Mod2CapProduct.cup B a w₂)),
      ∀ x : (serreDGA p).E 3 r q, ∃ c : ZMod 2, x = c • rpSerreE3EvenMap T hd2 r q (by omega) hev w := fun hq hev hr w h x => by
    obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 _ _ (by omega) hev x; rcases h b with ⟨c, a, rfl⟩
    exact ⟨c, by rw [map_add, map_smul, hE3_w2 _ _ hq hev hr a, add_zero]⟩
  refine ⟨fun r q hrq hodd => ?_, fun r q hr hq hev => ?_, fun q hq hev => ?_, fun q hq hev => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    exact rpSerre_E3_odd_subsingleton T hd2 r j (by omega) (hB_inj r (by omega))
  · rcases hr with rfl | rfl
    · refine ⟨fun x y => ?_⟩
      have hz : ∀ z : (serreDGA p).E 3 1 q, z = 0 := fun z => by
        obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 1 q (by omega) hev z; rw [hB_cl.1 b, map_zero]
      rw [hz x, hz y]
    · refine ⟨fun x y => ?_⟩
      have hz : ∀ z : (serreDGA p).E 3 2 q, z = 0 := fun z => by
        obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 2 q (by omega) hev z
        rw [rpSerreE3EvenMap_eq_zero_iff T hd2 2 q (by omega) hev b, dif_pos (le_refl 2)]
        obtain ⟨a, ha⟩ := hB_cl.2.1 b; exact ⟨a, (cohomologyCast_rfl _).trans ha⟩
      rw [hz x, hz y]
  · exact ⟨fun x => by obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 0 q (by omega) hev x; rcases hB0.1 b with ⟨c, rfl⟩; exact ⟨c, map_smul _ c _⟩,
      hsp hq hev (by decide) w₃ (fun b => by rcases hB_cl.2.2.1 b with ⟨c, a, rfl⟩; exact ⟨c, a, by rw [cohomologyCast_rfl]⟩),
      hsp hq hev (by decide) w₄ (fun b => by rcases hB_cl.2.2.2.1 b with ⟨c, a, rfl⟩; exact ⟨c, a, by rw [cohomologyCast_rfl]⟩),
      hsp hq hev (by decide) w₅ (fun b => by rcases hB_cl.2.2.2.2.1 b with ⟨c, a, rfl⟩; exact ⟨c, a, by rw [cohomologyCast_rfl]⟩)⟩
  · exact ⟨fun h0 => hB0.2 (by rw [rpSerreE3EvenMap_eq_zero_iff T hd2 0 q (by omega) hev, dif_neg (by decide)] at h0; exact h0),
      fun h0 => by rw [rpSerreE3EvenMap_eq_zero_iff T hd2 3 q (by omega) hev, dif_pos (by decide)] at h0; rcases h0 with ⟨a, ha⟩; exact hB_ndiv.1 a ((cohomologyCast_rfl _).symm.trans ha),
      fun h0 => by rw [rpSerreE3EvenMap_eq_zero_iff T hd2 4 q (by omega) hev, dif_pos (by decide)] at h0; rcases h0 with ⟨a, ha⟩; exact hB_ndiv.2.1 a ((cohomologyCast_rfl _).symm.trans ha),
      fun h0 => by rw [rpSerreE3EvenMap_eq_zero_iff T hd2 5 q (by omega) hev, dif_pos (by decide)] at h0; rcases h0 with ⟨a, ha⟩; exact hB_ndiv.2.2.1 a ((cohomologyCast_rfl _).symm.trans ha)⟩

include hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hd3 hd5 hB0 hB_inj hB_cl hB_ndiv hcomm43 hcomm53 in
private lemma rpSerre_E4_E6_vanish :
    ((serreDGA p).diff 3 0 2 (rpSerreE3EvenMap T hd2 0 2 (by omega) rfl (SimplicialSerre.cohomologyOne B)) =
      baseClassEr p 3 3 (by decide) w₃) ∧
    Subsingleton ((serreDGA p).E 4 0 2) ∧ Subsingleton ((serreDGA p).E 4 3 0) ∧
    Subsingleton ((serreDGA p).E 4 3 2) ∧ Subsingleton ((serreDGA p).E 4 4 2) ∧ Subsingleton ((serreDGA p).E 4 5 2) ∧
    Subsingleton ((serreDGA p).E 4 0 6) ∧ Subsingleton ((serreDGA p).E 4 3 4) ∧
    Subsingleton ((serreDGA p).E 6 0 4) ∧ Subsingleton ((serreDGA p).E 6 5 0) := by
  let C := serreDGA p; let oneB := SimplicialSerre.cohomologyOne B
  obtain ⟨hE3_odd, hE3_c12, hE3_gen, hE3_ne⟩ := rpSerre_E3_summary hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hB0 hB_inj hB_cl hB_ndiv
  let g₂ : C.E 3 0 2 := rpSerreE3EvenMap T hd2 0 2 (by omega) rfl oneB
  let g₄ : C.E 3 0 4 := rpSerreE3EvenMap T hd2 0 4 (by omega) rfl oneB
  let g₆ : C.E 3 0 6 := rpSerreE3EvenMap T hd2 0 6 (by omega) rfl oneB
  have hw3_E3_ne : baseClassEr p 3 3 (by decide) w₃ ≠ 0 := by rw [← rpSerreE3EvenMap_zero T hd2 3 w₃]; exact (hE3_ne 0 (by decide) rfl).2.1
  have hd3_g2 : C.diff 3 0 2 g₂ = baseClassEr p 3 3 (by decide) w₃ := by
    rcases hd3 with ⟨v₂, hv₂⟩; rcases (hE3_gen 2 (by decide) rfl).1 v₂ with ⟨c, rfl⟩
    have hc1 : c = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c |>.resolve_left fun h0 => hw3_E3_ne (by rw [← hv₂, h0, zero_smul, map_zero])
    rwa [hc1, one_smul] at hv₂
  have hd3_row2 := rpSerre_d3_row2 (by omega : 2 ≤ D) T hd2 hd3_g2
  have hw33_ne : baseClassEr p 3 6 (by decide) (Mod2CapProduct.cup B w₃ w₃) ≠ 0 := fun h0 => by
    rw [← rpSerreE3EvenMap_zero T hd2 6, rpSerreE3EvenMap_eq_zero_iff T hd2 6 0 (by omega) rfl, dif_pos (by decide)] at h0
    rcases h0 with ⟨a, ha⟩; exact hB_ndiv.2.2.2.1 1 0 (Or.inl one_ne_zero) a (by simpa [cohomologyCast_rfl] using ha)
  have hw34_ne : baseClassEr p 3 7 (by decide) (Mod2CapProduct.cup B w₃ w₄) ≠ 0 := fun h0 => by
    rw [← rpSerreE3EvenMap_zero T hd2 7, rpSerreE3EvenMap_eq_zero_iff T hd2 7 0 (by omega) rfl, dif_pos (by decide)] at h0
    rcases h0 with ⟨a, ha⟩; exact hB_ndiv.2.2.2.2.1 1 0 (Or.inl one_ne_zero) a (by simpa [cohomologyCast_rfl] using ha)
  have hw35_ne : baseClassEr p 3 8 (by decide) (Mod2CapProduct.cup B w₃ w₅) ≠ 0 := fun h0 => by
    rw [← rpSerreE3EvenMap_zero T hd2 8, rpSerreE3EvenMap_eq_zero_iff T hd2 8 0 (by omega) rfl, dif_pos (by decide)] at h0
    rcases h0 with ⟨a, ha⟩; exact hB_ndiv.2.2.2.2.2 a ((cohomologyCast_rfl _).symm.trans ha)
  have hw5_E5_ne : baseClassEr p 5 5 (by decide) w₅ ≠ 0 := by
    have h3 : baseClassEr p 3 5 (by decide) w₅ ≠ 0 := by rw [← rpSerreE3EvenMap_zero T hd2 5 w₅]; exact (hE3_ne 0 (by decide) rfl).2.2.2
    have h4 := baseClassEr_ne_zero_succ p (by decide) h3 (Or.inr ⟨⟨by decide, by decide⟩, hE3_c12 2 2 (Or.inr rfl) (by decide) rfl⟩)
    exact baseClassEr_ne_zero_succ p (by decide) h4 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_succ C (hE3_odd 1 3 (by decide) rfl)⟩)
  obtain ⟨v₄, hv₄⟩ := hd5
  have hv₄_ne : v₄ ≠ 0 := fun h0 => hw5_E5_ne (by rw [← hv₄, h0, map_zero])
  obtain ⟨v₄_4, hv₄_4_ker, hv₄_4_eq⟩ := dga_pageSucc_lift C (r := 4) (p := 0) (q := 4) v₄
  obtain ⟨v₄_3, hv₄_3_ker, hv₄_3_eq⟩ := dga_pageSucc_lift C (r := 3) (p := 0) (q := 4) v₄_4
  have hd3_g4 : C.diff 3 0 (0 + 4) g₄ = 0 := by
    have hne3 := dga_lift_ne_zero C hv₄_3_eq (dga_lift_ne_zero C hv₄_4_eq hv₄_ne)
    rcases (hE3_gen 4 (by decide) rfl).1 v₄_3 with ⟨c, rfl⟩
    have hc1 : c = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c |>.resolve_left fun h0 => hne3 (by rw [h0, zero_smul])
    rwa [hc1, one_smul] at hv₄_3_ker
  have hd3_g6 : C.diff 3 0 6 g₆ = rpSerreE3EvenMap T hd2 3 4 (by omega) rfl w₃ := by
    have hm24 := rpSerreE3EvenMap_mul T hd2 (r₁ := 0) (q₁ := 2) (r₂ := 0) (q₂ := 4) (by omega) rfl (by omega) rfl (by omega) oneB oneB
    rw [cohomology_cup_one] at hm24
    have hfac6 : g₆ = C.pageCast 3 rfl (by decide : 0 + 2 + (0 + 4) = 0 + 6) (C.pageMul 3 g₂ g₄) := by
      have h1 := congrArg (C.pageCast 3 (by decide : 0 + 0 = 0) (by decide : 0 + 0 + (2 + 4) = 0 + 6)) hm24.symm
      rw [rpSerreE3EvenMap_pageCast T hd2 (by decide : 0 + 0 = 0) (by decide : 2 + 4 = 6) (by omega) (by omega) rfl rfl oneB, cohomologyCast_rfl] at h1
      refine h1.trans ?_
      change C.pageCast 3 _ _ (C.pageCast 3 rfl (by decide : 0 + 2 + (0 + 4) = 0 + 0 + (2 + 4)) (C.pageMul 3 g₂ g₄)) = _
      exact dga_pageCast_trans C rfl _ _ _ _
    have hd3_g2' : C.diff 3 0 (0 + 2) g₂ =
        C.pageCast 3 (by decide : 3 = 0 + 3) (by decide : 3 = 0 + 2 + 1) (baseClassEr p 3 3 (by decide) w₃) :=
      hd3_g2.trans (dga_pageCast_rfl C _).symm
    have hadd0 : ∀ x : C.Page 3 (0 + 3 + 0) (0 + 2 + (0 + 4) + 1), x + 0 = x := add_zero
    rw [hfac6, dga_pageCast_diff, FilteredMod2DGA.diff_pageMul, hd3_g4, map_zero (C.pageMul 3 g₂),
      LinearEquiv.map_zero, hadd0, hd3_g2', dga_pageMul_pageCast_left, dga_pageCast_trans, dga_pageCast_trans]
    have hm34 := rpSerreE3EvenMap_mul T hd2 (r₁ := 3) (q₁ := 0) (r₂ := 0) (q₂ := 4) (Nat.zero_le D) rfl (by omega) rfl (by omega) w₃ oneB
    rw [rpSerreE3EvenMap_zero, cohomology_cup_one] at hm34
    have h1 := congrArg (C.pageCast 3 (by decide : 3 + 0 = 3) (by decide : 3 + 0 + (0 + 4) = 3 + 4)) hm34
    rw [rpSerreE3EvenMap_pageCast T hd2 (by decide : 3 + 0 = 3) (by decide : 0 + 4 = 4) (by omega) (by omega) rfl rfl w₃, cohomologyCast_rfl] at h1
    refine Eq.trans ?_ h1
    change C.pageCast 3 _ _ (C.pageMul 3 (baseClassEr p 3 3 (by decide) w₃) g₄) =
      C.pageCast 3 _ _ (C.pageCast 3 rfl (by decide : 3 + (0 + 4) = 3 + 0 + (0 + 4)) (C.pageMul 3 (baseClassEr p 3 3 (by decide) w₃) g₄))
    exact (dga_pageCast_trans C rfl _ _ _ _).symm
  have hE5_04_span : ∀ x : C.E 5 0 4, ∃ c : ZMod 2, x = c • v₄ := by
    obtain ⟨g4', hg4'⟩ := dga_page_span_succ_of_span C (hE3_gen 4 (by decide) rfl).1
    obtain ⟨g4'', hg4''⟩ := dga_page_span_succ_of_span C hg4'
    rcases hg4'' v₄ with ⟨c0, hc0⟩
    have hc01 : c0 = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c0 |>.resolve_left fun h0 => hv₄_ne (by rw [hc0, h0, zero_smul])
    rw [hc01, one_smul] at hc0; intro x; rcases hg4'' x with ⟨c, rfl⟩; exact ⟨c, by rw [hc0]⟩
  exact ⟨hd3_g2,
    dga_subsingleton_succ_of_span_diff_ne C (hE3_gen 2 (by decide) rfl).1 (by rw [hd3_g2]; exact hw3_E3_ne),
    dga_subsingleton_succ_of_span_diff_hit C (by decide) (by decide)
      (fun x => by rcases (hE3_gen 0 (by decide) rfl).2.1 x with ⟨c, rfl⟩; exact ⟨c, by rw [rpSerreE3EvenMap_zero]⟩) (y := g₂) (by rw [hd3_g2, dga_pageCast_rfl]),
    dga_subsingleton_succ_of_span_diff_ne C (hE3_gen 2 (by decide) rfl).2.1 (by rw [hd3_row2 3 w₃]; exact hw33_ne),
    dga_subsingleton_succ_of_span_diff_ne C (hE3_gen 2 (by decide) rfl).2.2.1 (by rw [hd3_row2 4 w₄, hcomm43]; exact hw34_ne),
    dga_subsingleton_succ_of_span_diff_ne C (hE3_gen 2 (by decide) rfl).2.2.2 (by rw [hd3_row2 5 w₅, hcomm53]; exact hw35_ne),
    dga_subsingleton_succ_of_span_diff_ne C (hE3_gen 6 (by decide) rfl).1 (by rw [hd3_g6]; exact (hE3_ne 4 (by decide) rfl).2.1),
    dga_subsingleton_succ_of_span_diff_hit C (by decide) (by decide) (hE3_gen 4 (by decide) rfl).2.1 (y := g₆) (by rw [hd3_g6, dga_pageCast_rfl]),
    dga_subsingleton_succ_of_span_diff_ne C hE5_04_span (by rw [hv₄]; exact hw5_E5_ne),
    dga_subsingleton_succ_of_span_diff_hit C (by decide) (by decide)
      (baseClassEr_span_le p (r₁ := 3) (hr₁ := by decide) (fun x => by rcases (hE3_gen 0 (by decide) rfl).2.2.2 x with ⟨c, rfl⟩; exact ⟨c, by rw [rpSerreE3EvenMap_zero]⟩) (by decide))
      (y := v₄) (by rw [hv₄, dga_pageCast_rfl])⟩

include hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hd3 hd5 hB0 hB_inj hB_cl hB_ndiv hcomm43 hcomm53 in
private theorem rpSerre_spin_low_cohomology :
    ((∀ z : Mod2CapProduct.Cohomology E 0, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyMap p 0 (SimplicialSerre.cohomologyOne B)) ∧
      Mod2CapProduct.cohomologyMap p 0 (SimplicialSerre.cohomologyOne B) ≠ 0) ∧
    Subsingleton (Mod2CapProduct.Cohomology E 1) ∧ Subsingleton (Mod2CapProduct.Cohomology E 2) ∧ Subsingleton (Mod2CapProduct.Cohomology E 3) ∧
    ((∀ z : Mod2CapProduct.Cohomology E 4, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyMap p 4 w₄) ∧ Mod2CapProduct.cohomologyMap p 4 w₄ ≠ 0) ∧
    Subsingleton (Mod2CapProduct.Cohomology E 5) ∧
    ((∀ z : Mod2CapProduct.Cohomology E 6, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyMap p 6 w₆) ∧ Mod2CapProduct.cohomologyMap p 6 w₆ ≠ 0) ∧
    ((∀ z : Mod2CapProduct.Cohomology E 7, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyMap p 7 w₇) ∧ Mod2CapProduct.cohomologyMap p 7 w₇ ≠ 0) := by
  let C := serreDGA p; let oneB := SimplicialSerre.cohomologyOne B
  obtain ⟨hE3_odd, hE3_c12, hE3_gen, hE3_ne⟩ := rpSerre_E3_summary hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hB0 hB_inj hB_cl hB_ndiv
  obtain ⟨hd3_g2, hE4_02, hE4_30, hE4_32, hE4_42, hE4_52, hE4_06, hE4_34, hE6_04, hE6_50⟩ :=
    rpSerre_E4_E6_vanish hD7 T w₂ w₃ w₄ w₅ w₆ w₇ hd2 hd3 hd5 hB0 hB_inj hB_cl hB_ndiv hcomm43 hcomm53
  have hE9_pos : ∀ p' q', p' + q' ≤ 7 → 1 ≤ q' → Subsingleton (C.E 9 p' q') := fun p' q' hpq hq1 => by
    by_cases hodd : q' % 2 = 1
    · exact dga_subsingleton_le C (hE3_odd p' q' hpq hodd) (by decide)
    · rcases (show (q' = 2 ∧ (p' = 0 ∨ p' = 1 ∨ p' = 2 ∨ p' = 3 ∨ p' = 4 ∨ p' = 5)) ∨
          (q' = 4 ∧ (p' = 0 ∨ p' = 1 ∨ p' = 2 ∨ p' = 3)) ∨ (q' = 6 ∧ (p' = 0 ∨ p' = 1)) by omega) with
        ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact dga_subsingleton_le C hE4_02 (by decide)
      · exact dga_subsingleton_le C (hE3_c12 1 2 (Or.inl rfl) (by decide) rfl) (by decide)
      · exact dga_subsingleton_le C (hE3_c12 2 2 (Or.inr rfl) (by decide) rfl) (by decide)
      · exact dga_subsingleton_le C hE4_32 (by decide)
      · exact dga_subsingleton_le C hE4_42 (by decide)
      · exact dga_subsingleton_le C hE4_52 (by decide)
      · exact dga_subsingleton_le C hE6_04 (by decide)
      · exact dga_subsingleton_le C (hE3_c12 1 4 (Or.inl rfl) (by decide) rfl) (by decide)
      · exact dga_subsingleton_le C (hE3_c12 2 4 (Or.inr rfl) (by decide) rfl) (by decide)
      · exact dga_subsingleton_le C hE4_34 (by decide)
      · exact dga_subsingleton_le C hE4_06 (by decide)
      · exact dga_subsingleton_le C (hE3_c12 1 6 (Or.inl rfl) (by decide) rfl) (by decide)
  have hab := fun t (ht : t ≤ 7) => serre_bottom_row_abutment p ht (fun p' q' hpq hq1 => hE9_pos p' q' (by omega) hq1)
  have hE9_0 : (∀ x : C.E 9 0 0, ∃ c : ZMod 2, x = c • baseClassEr p 9 0 (by decide) oneB) ∧ baseClassEr p 9 0 (by decide) oneB ≠ 0 :=
    ⟨baseClassEr_span_le p (r₁ := 3) (hr₁ := by decide) (fun x => by rcases (hE3_gen 0 (by decide) rfl).1 x with ⟨c, rfl⟩; exact ⟨c, by rw [rpSerreE3EvenMap_zero]⟩) (by decide),
     baseClassEr_ne_zero_of_lt p (r₁ := 3) (hr₁ := by decide) (by rw [← rpSerreE3EvenMap_zero T hd2 0]; exact (hE3_ne 0 (by decide) rfl).1) (by decide) (by decide)⟩
  have hE9_4 : (∀ x : C.E 9 4 0, ∃ c : ZMod 2, x = c • baseClassEr p 9 4 (by decide) w₄) ∧ baseClassEr p 9 4 (by decide) w₄ ≠ 0 := by
    have hne3 : baseClassEr p 3 4 (by decide) w₄ ≠ 0 := by rw [← rpSerreE3EvenMap_zero T hd2 4]; exact (hE3_ne 0 (by decide) rfl).2.2.1
    have hne4 := baseClassEr_ne_zero_succ p (by decide) hne3 (Or.inr ⟨⟨by decide, by decide⟩, hE3_c12 1 2 (Or.inl rfl) (by decide) rfl⟩)
    have hne5 := baseClassEr_ne_zero_succ p (by decide) hne4 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_succ C (hE3_odd 0 3 (by decide) rfl)⟩)
    exact ⟨baseClassEr_span_le p (r₁ := 3) (hr₁ := by decide) (fun x => by rcases (hE3_gen 0 (by decide) rfl).2.2.1 x with ⟨c, rfl⟩; exact ⟨c, by rw [rpSerreE3EvenMap_zero]⟩) (by decide),
      baseClassEr_ne_zero_of_lt p hne5 (by decide) (by decide)⟩
  have hE9_6 : (∀ x : C.E 9 6 0, ∃ c : ZMod 2, x = c • baseClassEr p 9 6 (by decide) w₆) ∧ baseClassEr p 9 6 (by decide) w₆ ≠ 0 := by
    have ⟨hsp4, hne4⟩ := rpSerre_E4_kill_w3 hD7 T w₂ w₃ hd2 hd3_g2 (r := 3) (by decide) w₃ w₆
      (fun b => by rcases hB_cl.2.2.2.2.2.1 b with ⟨c₁, c₂, a, rfl⟩; exact ⟨c₁, c₂, a, by rw [cohomologyCast_rfl]⟩) (hE3_gen 2 (by decide) rfl).2.1
      (fun c a ha => hB_ndiv.2.2.2.1 c 1 (Or.inr one_ne_zero) a (by simpa [cohomologyCast_rfl] using ha))
    have hne5 := baseClassEr_ne_zero_succ p (by decide) hne4 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_succ C (hE3_odd 2 3 (by decide) rfl)⟩)
    have hne6 := baseClassEr_ne_zero_succ p (by decide) hne5 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_le C (hE3_c12 1 4 (Or.inl rfl) (by decide) rfl) (by decide)⟩)
    have hne7 := baseClassEr_ne_zero_succ p (by decide) hne6 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_le C (hE3_odd 0 5 (by decide) rfl) (by decide)⟩)
    exact ⟨baseClassEr_span_le p hsp4 (by decide), baseClassEr_ne_zero_of_lt p hne7 (by decide) (by decide)⟩
  have hE9_7 : (∀ x : C.E 9 7 0, ∃ c : ZMod 2, x = c • baseClassEr p 9 7 (by decide) w₇) ∧ baseClassEr p 9 7 (by decide) w₇ ≠ 0 := by
    have ⟨hsp4, hne4⟩ := rpSerre_E4_kill_w3 hD7 T w₂ w₃ hd2 hd3_g2 (r := 4) (by decide) w₄ w₇
      (fun b => by rcases hB_cl.2.2.2.2.2.2 b with ⟨c₁, c₂, a, rfl⟩; exact ⟨c₁, c₂, a, by rw [cohomologyCast_rfl, hcomm43]⟩) (hE3_gen 2 (by decide) rfl).2.2.1
      (fun c a ha => hB_ndiv.2.2.2.2.1 c 1 (Or.inr one_ne_zero) a (by simpa [cohomologyCast_rfl, hcomm43] using ha))
    have hne5 := baseClassEr_ne_zero_succ p (by decide) hne4 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_succ C (hE3_odd 3 3 (by decide) rfl)⟩)
    have hne6 := baseClassEr_ne_zero_succ p (by decide) hne5 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_le C (hE3_c12 2 4 (Or.inr rfl) (by decide) rfl) (by decide)⟩)
    have hne7 := baseClassEr_ne_zero_succ p (by decide) hne6 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_le C (hE3_odd 1 5 (by decide) rfl) (by decide)⟩)
    have hne8 := baseClassEr_ne_zero_succ p (by decide) hne7 (Or.inr ⟨⟨by decide, by decide⟩, dga_subsingleton_le C hE4_06 (by decide)⟩)
    exact ⟨baseClassEr_span_le p hsp4 (by decide), baseClassEr_ne_zero_of_lt p hne8 (by decide) (by decide)⟩
  exact ⟨(hab 0 (by decide)).2 oneB hE9_0.1 hE9_0.2,
    (hab 1 (by decide)).1 (dga_subsingleton_le C (hE3_c12 1 0 (Or.inl rfl) (by decide) rfl) (by decide)),
    (hab 2 (by decide)).1 (dga_subsingleton_le C (hE3_c12 2 0 (Or.inr rfl) (by decide) rfl) (by decide)),
    (hab 3 (by decide)).1 (dga_subsingleton_le C hE4_30 (by decide)),
    (hab 4 (by decide)).2 w₄ hE9_4.1 hE9_4.2, (hab 5 (by decide)).1 (dga_subsingleton_le C hE6_50 (by decide)),
    (hab 6 (by decide)).2 w₆ hE9_6.1 hE9_6.2, (hab 7 (by decide)).2 w₇ hE9_7.1 hE9_7.2⟩

end RPSerreLow

/-! ### 3. Specialization to `BSpin(k, N, m)` via Oriented Grassmannian Wu Formulas -/

private lemma oriented_ssetSq_w2_w3 {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    ssetSq (topSSet (OrientedGrassmannian k N)) 2 1 (orientedSWClass k N 2) = orientedSWClass k N 3 ∧
    ssetSq (topSSet (OrientedGrassmannian k N)) 3 2 (orientedSWClass k N 3) =
      orientedSWClass k N 5 + Mod2CapProduct.cup (topSSet (OrientedGrassmannian k N)) (orientedSWClass k N 2) (orientedSWClass k N 3) := by
  have hwu := orientedGrassmannian_wu_sq1_w2_sq2_w3 (k := k) (N := N) (by omega) (by omega)
  have hsq_eq : ∀ (n : ℕ) (z : topCohomology (OrientedGrassmannian k N) n),
      topCohomologyEquivSingular (OrientedGrassmannian k N) n z = singularCohomologyEquiv (TopCat.of (OrientedGrassmannian k N)) n (ssetCohomologyEquiv (topSSet (OrientedGrassmannian k N)) n z) := fun n z => Quotient.inductionOn' z fun _ => rfl
  have hring_sq : ∀ (d i : ℕ) (x : topCohomology (OrientedGrassmannian k N) d),
      topToRing (OrientedGrassmannian k N) (d + i) (ssetSq (topSSet (OrientedGrassmannian k N)) d i x) = ringSq (TopCat.of (OrientedGrassmannian k N)) i (topToRing (OrientedGrassmannian k N) d x) := fun d i x => by
    rw [topToRing_apply, topToRing_apply, ringSq_of, hsq_eq, hsq_eq]; simp only [ssetSq, topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact ⟨topToRing_injective _ 3 (by rw [hring_sq 2 1]; simpa [orientedSWClass, topToRing_pullback] using hwu.1),
    topToRing_injective _ 5 (by rw [hring_sq 3 2, map_add, ← topToRing_mul (OrientedGrassmannian k N) (p := 2) (q := 3)]; simpa [orientedSWClass, topToRing_pullback] using hwu.2)⟩

private lemma top_cup_comm {X : Type} [TopologicalSpace X] {a b : ℕ} (hab : a + b = b + a) (x : topCohomology X a) (y : topCohomology X b) :
    Mod2CapProduct.cup (topSSet X) x y = topCohomologyCast hab.symm (Mod2CapProduct.cup (topSSet X) y x) := by
  apply topToRing_injective _ (a + b); rw [← topToRing_mul X (p := a) (q := b), mul_comm, topToRing_mul X (p := b) (q := a)]
  exact (show ∀ {m n : ℕ} (h : m = n) (z : topCohomology X m), topToRing X n (topCohomologyCast h z) = topToRing X m z by rintro m _ rfl z; rfl) hab.symm _ |>.symm

/-- **Low-degree mod-2 cohomology of `BSpin(k, N, m)` (`8 ≤ k`, `k + 10 ≤ N`, `m : ℕ`):**
`H^t(BSpin(k, N, m); 𝔽₂)` has exact `𝔽₂`-bases `{1}, ∅, ∅, ∅, {w₄}, ∅, {w₆}, {w₇}` for `t = 0..7`. -/
theorem bSpin_low_cohomology {k N m : ℕ} (hk : 8 ≤ k) (hN : k + 10 ≤ N) :
    letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
    ((∀ z : topCohomology (spinStructure k N m).B 0, ∃ c : ZMod 2, z = c • Mod2CapProduct.cohomologyOne (topSSet (spinStructure k N m).B)) ∧
      Mod2CapProduct.cohomologyOne (topSSet (spinStructure k N m).B) ≠ 0) ∧
    Subsingleton (topCohomology (spinStructure k N m).B 1) ∧ Subsingleton (topCohomology (spinStructure k N m).B 2) ∧ Subsingleton (topCohomology (spinStructure k N m).B 3) ∧
    ((∀ z : topCohomology (spinStructure k N m).B 4, ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 4) ∧ bundleSWClass k (spinStructure k N m).tautBundle 4 ≠ 0) ∧
    Subsingleton (topCohomology (spinStructure k N m).B 5) ∧
    ((∀ z : topCohomology (spinStructure k N m).B 6, ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 6) ∧ bundleSWClass k (spinStructure k N m).tautBundle 6 ≠ 0) ∧
    ((∀ z : topCohomology (spinStructure k N m).B 7, ∃ c : ZMod 2, z = c • bundleSWClass k (spinStructure k N m).tautBundle 7) ∧ bundleSWClass k (spinStructure k N m).tautBundle 7 ≠ 0) := by
  let _ : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  let T := bSpinTrivialFibration k N m (by omega : 1 ≤ k); let p := topSSetMap (spinToOriented k N m).toFun
  have hd2 := (bSpin_d2_x_eq_w2_and_w2_zero (k := k) (N := N) (m := m) (by omega) (by omega)).1
  obtain ⟨M, hM⟩ := exists_bSpinClassifyingMorph (k := k) (N := N) (m := m) (by omega) (by omega)
  have hwu := oriented_ssetSq_w2_w3 (k := k) (N := N) (by omega) (by omega)
  have hM3 : Mod2CapProduct.cohomologyMap M.fB 3 (ssetSq K2 2 1 em2FundClass) = orientedSWClass k N 3 := by
    have h1 := cohomologyMap_ssetSq M.fB 2 1 em2FundClass
    change Mod2CapProduct.cohomologyMap M.fB 3 _ = ssetSq (topSSet (OrientedGrassmannian k N)) 2 1 (Mod2CapProduct.cohomologyMap M.fB 2 em2FundClass) at h1
    rw [h1, hM, hwu.1]
  have hM5 : Mod2CapProduct.cohomologyMap M.fB 5 (ssetSq K2 3 2 (ssetSq K2 2 1 em2FundClass)) =
      orientedSWClass k N 5 + Mod2CapProduct.cup (topSSet (OrientedGrassmannian k N)) (orientedSWClass k N 2) (orientedSWClass k N 3) := by
    have h1 := cohomologyMap_ssetSq M.fB 3 2 (ssetSq K2 2 1 em2FundClass)
    change Mod2CapProduct.cohomologyMap M.fB 5 _ = ssetSq (topSSet (OrientedGrassmannian k N)) 3 2 (Mod2CapProduct.cohomologyMap M.fB 3 _) at h1
    rw [h1, hM3, hwu.2]
  have hd3 : ∃ v₂ : (serreDGA p).Page 3 0 2, (serreDGA p).diff 3 0 2 v₂ = baseClassEr p 3 3 (by decide) (orientedSWClass k N 3) := by
    obtain ⟨u₂, hu₂, _, _⟩ := em2_d3_u2; exact ⟨M.toDGAMorph.mapPage 3 0 2 u₂, by rw [← M.toDGAMorph.mapPage_diff 3 0 2 u₂, hu₂, M.mapPage_baseClassEr 3 3 (by decide), hM3]⟩
  have hd5 : ∃ v₄ : (serreDGA p).Page 5 0 4, (serreDGA p).diff 5 0 4 v₄ = baseClassEr p 5 5 (by decide) (orientedSWClass k N 5) := by
    obtain ⟨u₄, hu₄, _, _⟩ := em2_d5_u4; refine ⟨M.toDGAMorph.mapPage 5 0 4 u₄, ?_⟩
    rw [← M.toDGAMorph.mapPage_diff 5 0 4 u₄, hu₄, M.mapPage_baseClassEr 5 5 (by decide), hM5]
    let b5 : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 5 := orientedSWClass k N 5
    let b23 : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 5 := Mod2CapProduct.cup (topSSet (OrientedGrassmannian k N)) (orientedSWClass k N 2) (orientedSWClass k N 3)
    let b32 : Mod2CapProduct.Cohomology (topSSet (orientedStructure k N).B) 5 := Mod2CapProduct.cup (topSSet (OrientedGrassmannian k N)) (orientedSWClass k N 3) (orientedSWClass k N 2)
    change baseClassEr p 5 5 (by decide) (b5 + b23) = baseClassEr p 5 5 (by decide) b5; rw [map_add]
    have h23_comm : b23 = b32 := top_cup_comm (by decide : 2 + 3 = 3 + 2) (orientedSWClass k N 2) (orientedSWClass k N 3)
    have h32_E3 : baseClassEr p 3 5 (by decide) b32 = 0 := by
      rw [← rpSerreE3EvenMap_zero T hd2 5 b32, rpSerreE3EvenMap_eq_zero_iff T hd2 5 0 (le_trans (by decide) (bSpinFiberDim_ge_seven hk)) rfl, dif_pos (by decide)]
      exact ⟨orientedSWClass k N 3, cohomologyCast_rfl b32⟩
    rw [h23_comm, baseClassEr_eq_zero_succ p (by decide) (baseClassEr_eq_zero_succ p (by decide) h32_E3), add_zero]
  have hB0 : (∀ b : topCohomology (OrientedGrassmannian k N) 0, ∃ c : ZMod 2, b = c • SimplicialSerre.cohomologyOne _) ∧
      SimplicialSerre.cohomologyOne (topSSet (OrientedGrassmannian k N)) ≠ 0 := by
    have hbij := orientedGrassmannian_cohomology_zero_bijective k N (by omega)
    refine ⟨fun b => by obtain ⟨c, hc⟩ := hbij.2 b; exact ⟨c, hc.symm⟩, fun h0 => one_ne_zero <| hbij.1 <| by
      change (1 : ZMod 2) • Mod2CapProduct.cohomologyOne _ = (0 : ZMod 2) • Mod2CapProduct.cohomologyOne _; rw [one_smul, zero_smul]; exact h0⟩
  have hres := rpSerre_spin_low_cohomology (bSpinFiberDim_ge_seven hk) T (orientedSWClass k N 2) (orientedSWClass k N 3)
    (orientedSWClass k N 4) (orientedSWClass k N 5) (orientedSWClass k N 6) (orientedSWClass k N 7) hd2 hd3 hd5 hB0
    (fun r hr => oriented_cup_w2_injective (by omega) (by omega)) (oriented_mod_w2_classif hk hN) (oriented_not_mem_w2_mul hk hN)
    (top_cup_comm (by decide : 4 + 3 = 3 + 4) (orientedSWClass k N 4) (orientedSWClass k N 3))
    (top_cup_comm (by decide : 5 + 3 = 3 + 5) (orientedSWClass k N 5) (orientedSWClass k N 3))
  simp only [bSpin_swClass_eq_pullback_oriented]; exact hres

/-- Concrete non-vacuous sanity check: on `BSpin(8, 18, 8)`, `H³ = H⁵ = 0` and `w₄, w₆, w₇ ≠ 0`. -/
theorem bSpinLowCohomology_sanity :
    letI : CompactSpace (spinStructure 8 18 8).B := instCompactSpacePrincipalClassifyingSpace
    Subsingleton (topCohomology (spinStructure 8 18 8).B 3) ∧ Subsingleton (topCohomology (spinStructure 8 18 8).B 5) ∧
    bundleSWClass 8 (spinStructure 8 18 8).tautBundle 4 ≠ 0 ∧ bundleSWClass 8 (spinStructure 8 18 8).tautBundle 6 ≠ 0 ∧
    bundleSWClass 8 (spinStructure 8 18 8).tautBundle 7 ≠ 0 := by
  let _ : CompactSpace (spinStructure 8 18 8).B := instCompactSpacePrincipalClassifyingSpace
  have h := bSpin_low_cohomology (k := 8) (N := 18) (m := 8) (by decide) (by decide)
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1.2, h.2.2.2.2.2.2.1.2, h.2.2.2.2.2.2.2.2⟩

end SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
