/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterUntouched

/-!
# Innermost Touching Super-Polymer Block Pullout

Proves `superIntegral_insert_innermost`: pulling an innermost touching super-polymer `S₀`
(spanning boundary vertices `[a, b]` with `¬ (a = 0 ∧ b = P - 1)`) out of
`superIntegral (insert S₀ Γ')` multiplies `superIntegral Γ'` by `blockPulloutScalar`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section SuperFactorization
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

private lemma rectWilsonLoopAt_split_block (rp : RectParams L) {a b : ℕ} (hab : a ≤ b)
    (hlen_le : b - a + 2 ≤ rp.perim) (U : Config4D N L) :
    let aPrev := a + rp.perim - 1; let len := b - a + 2; let lenOut := rp.perim - len
    rectWilsonLoopAt N rp U =
      ((1 : ℂ) / (N : ℂ)) * ∑ c₁ : Fin N, ∑ c₂ : Fin N, ∑ c_a : Fin N, ∑ c_b : Fin N,
        (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ *
         rectArcMat rp U a (b - a) c_a c_b *
         orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) c₁ c_a) *
        rectArcMat rp U (aPrev + len) lenOut c₂ c₁ := by
  intro aPrev len lenOut; have hP := rp.perim_pos
  have hsh' : ∀ k, rectArcMat rp U (aPrev + 1) k = rectArcMat rp U a k := fun k => by
    induction k with
    | zero => rfl
    | succ m ihm =>
      have hidx : rectIdx rp (aPrev + 1 + m) = rectIdx rp (a + m) :=
        Fin.ext (by simp [rectIdx, show aPrev + 1 + m = (a + m) + rp.perim by omega])
      rw [rectArcMat, rectArcMat, ihm, hidx]
  have hlen_mat : rectArcMat rp U aPrev len =
      orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) *
      rectArcMat rp U a (b - a) *
      orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) := by
    rw [show len = (1 + (b - a)) + 1 by omega, rectArcMat, rectArcMat_add, rectArcMat, rectArcMat, Matrix.one_mul, add_zero]
    have hidx_b : rectIdx rp (aPrev + (1 + (b - a))) = rectIdx rp b :=
      Fin.ext (by simp [rectIdx, show aPrev + (1 + (b - a)) = b + rp.perim by omega])
    rw [hidx_b, hsh']
  unfold rectWilsonLoopAt
  rw [← trace_rectArcMat_full rp U aPrev, show rp.perim = len + lenOut by omega, rectArcMat_add, hlen_mat]
  congr 1; simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c_a _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c_b _ => by ring

private lemma supportedOn_bareArcE (rp : RectParams L) (a : ℕ) :
    ∀ (len : ℕ) (U : Config4D N L) (κ : ℝ),
      SupportedOn (rectVertSet rp) (bareArcE (Nf := Nf) rp a len U κ).1 := fun len U κ => by
  unfold bareArcE
  induction len with
  | zero => simp; exact supportedOn_one _
  | succ k ih =>
    rw [Finset.prod_range_succ, EvenGrassmann.val_mul]
    refine supportedOn_mul ih (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp _ _ κ))
    rcases rectLinkAt_geom rp (rectIdx rp (a + k)) with ⟨ht, hf⟩
    cases hb' : (rectOrientedLinkAt rp (rectIdx rp (a + k))).2
    · simp only [linkSites4D, (hf hb').2.1, (hf hb').2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · simp only [linkSites4D, (ht hb').2.1, (ht hb').2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private def outerArcG (rp : RectParams L) (A' : Finset (OrbitAtom L)) (a b : ℕ) (β κ : ℝ)
    (c₂ c₁ : Fin N) (U : Config4D N L) : Grassmann (2 * nQ L Nf N) :=
  let aPrev := a + rp.perim - 1; let len := b - a + 2; let lenOut := rp.perim - len
  rectArcMat rp U (aPrev + len) lenOut c₂ c₁ •
    (numWeightE (Nf := Nf) rp A' U β κ * outerBareE (Nf := Nf) rp A' a b U κ).1

private lemma continuous_outerArcG (rp : RectParams L) (A' : Finset (OrbitAtom L)) (a b : ℕ)
    (β κ : ℝ) (c₂ c₁ : Fin N) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ U S := by
  simp only [outerArcG, Grassmann.smul_apply]
  exact (continuous_rectArcMat_entry rp _ _ c₂ c₁).mul
    (continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp A' β κ) (continuous_outerBareE (Nf := Nf) rp A' a b κ) S)

private lemma supportedOn_outerArcG (rp : RectParams L) (A' : Finset (OrbitAtom L)) {a b : ℕ}
    (hab : a ≤ b) (hbP : b < rp.perim) (hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (β κ : ℝ) (c₂ c₁ : Fin N) (U : Config4D N L) :
    SupportedOn (polymerSites A' ∪ (rectVertSet rp \ innerVerts rp a b))
      (outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ U) :=
  supportedOn_smul _ (by
    rw [EvenGrassmann.val_mul]
    exact supportedOn_mul (supportedOn_mono Finset.subset_union_left (supportedOn_numWeightE rp A' U β κ))
      (supportedOn_mono Finset.subset_union_right (supportedOn_outerBareE rp A' hab hbP hNotFull U κ)))

private lemma outerArcG_linkDep (rp : RectParams L) (A' : Finset (OrbitAtom L)) {a b : ℕ}
    (hab : a ≤ b) (_hbP : b < rp.perim) (_hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (β κ : ℝ) (c₂ c₁ : Fin N) (E : Finset (Link4D L))
    (hEA' : ∀ e ∈ E, e ∉ polymerLinks A')
    (hEout : ∀ j ∈ Finset.Ico (b + 1) (a + rp.perim - 1), rectLinkAt rp (rectIdx rp j) ∉ E)
    {U V : Config4D N L} (h : ∀ e ∉ E, U e = V e) :
    outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ U = outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ V := by
  have hP := rp.perim_pos
  have hM : rectArcMat rp U ((a + rp.perim - 1) + (b - a + 2)) (rp.perim - (b - a + 2)) =
      rectArcMat rp V ((a + rp.perim - 1) + (b - a + 2)) (rp.perim - (b - a + 2)) :=
    rectArcMat_linkDep rp _ _ fun j hj => by
      have hidx : rectIdx rp ((a + rp.perim - 1) + (b - a + 2) + j) = rectIdx rp (b + 1 + j) :=
        Fin.ext (by simp [rectIdx, show (a + rp.perim - 1) + (b - a + 2) + j = (b + 1 + j) + rp.perim by omega])
      rw [hidx]; exact h _ fun hm => hEout (b + 1 + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hm
  have hN := numWeightE_linkDep (Nf := Nf) rp A' β κ fun e he => h e fun hm => hEA' e hm he
  have hB : outerBareE (Nf := Nf) rp A' a b U κ = outerBareE (Nf := Nf) rp A' a b V κ :=
    Finset.prod_congr rfl fun j hj => by rw [h _ fun hm => hEout j (Finset.mem_filter.mp hj).1 hm]
  simp only [outerArcG, hM, hN, hB]

private lemma innermost_outer_eval (hN : 2 ≤ N) (rp : RectParams L) (Γ' : Finset (Finset (OrbitAtom L)))
    {a b : ℕ} (hab : a ≤ b) (hbP : b < rp.perim) (hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (hA'_noIn : Disjoint (innerVerts rp a b) (polymerSites (Γ'.biUnion id)))
    (hlink_not_A' : ∀ j, a ≤ j → j ≤ b → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks (Γ'.biUnion id))
    (hlink_aPrev_not_A' : rectLinkAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerLinks (Γ'.biUnion id))
    (β κ : ℝ) :
    let A' := Γ'.biUnion id; let V_out := polymerSites A' ∪ (rectVertSet rp \ innerVerts rp a b)
    let aPrev := a + rp.perim - 1; let len := b - a + 2
    superIntegral rp N Nf β κ Γ' • (1 : Grassmann (2 * nQ L Nf N)) =
      ((1 : ℂ) / (N : ℂ)) • ∑ c₁ : Fin N, ∑ c₂ : Fin N,
        berezinOn V_out (gExp (massOn (Nf := Nf) (N := N) V_out) *
          (bareArcG (Nf := Nf) rp aPrev len c₁ c₂ κ * gIntCfg N (outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁))) := by
  intro A' V_out aPrev len; set lenOut := rp.perim - len; have hP := rp.perim_pos
  have hlen_le : len ≤ rp.perim := by omega
  have hMid_eq : bareArcMidSites rp aPrev len = innerVerts rp a b := by
    ext v; simp only [bareArcMidSites, innerVerts, Finset.mem_image, Finset.mem_Ioo, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hj0, hjL⟩, rfl⟩
      refine ⟨a + j - 1, ⟨by omega, by omega⟩, ?_⟩
      congr 1; exact Fin.ext (by simp [rectIdx, show aPrev + j = (a + j - 1) + rp.perim by omega])
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      refine ⟨t - a + 1, ⟨by omega, by omega⟩, ?_⟩
      congr 1; exact Fin.ext (by simp [rectIdx, show aPrev + (t - a + 1) = t + rp.perim by omega])
  have hdjI : Disjoint V_out (innerVerts rp a b) :=
    (Finset.disjoint_union_right.mpr ⟨hA'_noIn, Finset.disjoint_sdiff⟩).symm
  have hme0 : ∀ V : Finset (Site4D L), massOn (Nf := Nf) (N := N) V ∅ = 0 := fun V => by
    unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
  have hbare_A' : ∀ U : Config4D N L, bareLinksWeightE (Nf := Nf) rp A' U κ =
      bareArcE (Nf := Nf) rp aPrev len U κ * outerBareE (Nf := Nf) rp A' a b U κ := fun U =>
    bareLinksWeightE_split_outer rp A' hab hbP hNotFull hlink_not_A' hlink_aPrev_not_A' U κ
  have hsplit_tr : ∀ U : Config4D N L, rectWilsonLoopAt N rp U =
      ((1 : ℂ) / (N : ℂ)) * ∑ c₁ : Fin N, ∑ c₂ : Fin N,
        rectArcMat rp U aPrev len c₁ c₂ * rectArcMat rp U (aPrev + len) lenOut c₂ c₁ := fun U => by
    unfold rectWilsonLoopAt; rw [← trace_rectArcMat_full rp U aPrev,
      show rp.perim = len + lenOut by omega, rectArcMat_add]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h1 : superIntegral rp N Nf β κ Γ' =
      ((1 : ℂ) / (N : ℂ)) * ∑ c₁ : Fin N, ∑ c₂ : Fin N,
        berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) *
            ((rectArcMat rp U aPrev len c₁ c₂ • (bareArcE (Nf := Nf) rp aPrev len U κ).1) *
              outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ U)) := by
    unfold superIntegral; simp_rw [hsplit_tr, mul_assoc, Finset.sum_mul]
    rw [integral_const_mul]; congr 1
    have hc2 : ∀ c₁ c₂, Continuous fun U : Config4D N L =>
        (rectArcMat rp U aPrev len c₁ c₂ * rectArcMat rp U (aPrev + len) lenOut c₂ c₁) *
          berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1) :=
      fun c₁ c₂ => ((continuous_rectArcMat_entry rp aPrev len c₁ c₂).mul
        (continuous_rectArcMat_entry rp (aPrev + len) lenOut c₂ c₁)).mul
        (continuous_berezinInt_const_mul _ (continuous_even_mul_cfg (continuous_numWeightE (Nf := Nf) rp A' β κ)
          (continuous_bareLinksWeightE (Nf := Nf) rp A' κ)))
    rw [integral_finsetSum Finset.univ fun c₁ _ => (continuous_finsetSum _ fun c₂ _ => hc2 c₁ c₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun c₂ _ => (hc2 c₁ c₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    change _ = ∫ U : Config4D N L, berezinInt _ ∂(μConfig4D N L)
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [hbare_A' U, show numWeightE (Nf := Nf) rp A' U β κ * (bareArcE (Nf := Nf) rp aPrev len U κ * outerBareE (Nf := Nf) rp A' a b U κ) =
        bareArcE (Nf := Nf) rp aPrev len U κ * (numWeightE (Nf := Nf) rp A' U β κ * outerBareE (Nf := Nf) rp A' a b U κ) by ring,
      EvenGrassmann.val_mul, ← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm]
    refine congrArg (fun x => berezinInt (gExp (massAll L Nf N) * x)) ?_
    simp only [outerArcG, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    exact congrArg (· • _) (by ring)
  set E_arc := (Finset.range len).image fun j => rectLinkAt rp (rectIdx rp (aPrev + j))
  have hEarc_disj : (∀ e ∈ E_arc, e ∉ polymerLinks A') ∧ (∀ j ∈ Finset.Ico (b + 1) aPrev, rectLinkAt rp (rectIdx rp j) ∉ E_arc) := by
    refine ⟨fun e he => ?_, fun j hj hm => ?_⟩
    · rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩; have hmL := Finset.mem_range.mp hm
      by_cases hm0 : m = 0; (subst hm0; simpa using hlink_aPrev_not_A')
      have hidx : rectIdx rp (aPrev + m) = rectIdx rp (a + m - 1) := Fin.ext (by simp [rectIdx, show aPrev + m = (a + m - 1) + rp.perim by omega])
      rw [hidx]; exact hlink_not_A' (a + m - 1) (by omega) (by omega)
    · rcases Finset.mem_image.mp hm with ⟨m, hm, heq⟩
      have hmL := Finset.mem_range.mp hm; have hjI := Finset.mem_Ico.mp hj
      have hidx := rectLinkAt_injective rp heq
      by_cases h1 : j < aPrev + m
      · exact rectIdx_add_ne_of_lt rp (a := 0) h1 (by omega) (by simpa using hidx.symm)
      · exact rectIdx_add_ne_of_lt rp (a := 0) (i := aPrev + m) (j := j) (by omega) (by omega) (by simpa using hidx)
  rw [h1, mul_smul, Finset.sum_smul]; refine congrArg (((1 : ℂ) / (N : ℂ)) • ·) (Finset.sum_congr rfl fun c₁ _ => ?_)
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun c₂ _ => ?_
  have hcontA : ∀ S, Continuous fun U : Config4D N L => (rectArcMat rp U aPrev len c₁ c₂ • (bareArcE (Nf := Nf) rp aPrev len U κ).1) S := fun S => by
    simp only [Grassmann.smul_apply]
    exact (continuous_rectArcMat_entry rp aPrev len c₁ c₂).mul (continuous_bareArcE rp aPrev len κ S)
  have hsuppA : ∀ U : Config4D N L, SupportedOn (innerVerts rp a b ∪ V_out)
      (rectArcMat rp U aPrev len c₁ c₂ • (bareArcE (Nf := Nf) rp aPrev len U κ).1) := fun U =>
    supportedOn_smul _ (supportedOn_mono (fun v hv => by
      by_cases hI : v ∈ innerVerts rp a b; (exact Finset.mem_union_left _ hI)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hI⟩)))
      (supportedOn_bareArcE rp aPrev len U κ))
  rw [gIntCfg_const_mul _ _ (continuous_mul_cfg hcontA (continuous_outerArcG rp A' a b β κ c₂ c₁)),
    berezinInt_massAll_eq_berezinOn (V_out ∪ innerVerts rp a b)
      (gIntCfg_supportedOn _ fun U => supportedOn_mul
        (supportedOn_mono (by rw [Finset.union_comm]) (hsuppA U))
        (supportedOn_mono Finset.subset_union_left (supportedOn_outerArcG rp A' hab hbP hNotFull β κ c₂ c₁ U))),
    gIntCfg_mul_of_disjoint_linkDeps (N := N) E_arc
      (fun U V h => by
        have hM := rectArcMat_linkDep rp aPrev len fun j hj => h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
        have hE : bareArcE (Nf := Nf) rp aPrev len U κ = bareArcE (Nf := Nf) rp aPrev len V κ :=
          Finset.prod_congr rfl fun j hj => by rw [h _ (Finset.mem_image_of_mem _ hj)]
        rw [hM, hE])
      (fun U V h => outerArcG_linkDep rp A' hab hbP hNotFull β κ c₂ c₁ E_arc hEarc_disj.1 hEarc_disj.2 h)
      hcontA (continuous_outerArcG rp A' a b β κ c₂ c₁),
    berezinOn_union hdjI, massOn, Finset.sum_union hdjI, ← massOn, ← massOn,
    gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _), mul_assoc,
    berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massOn _)) hdjI),
    ← mul_assoc (gExp (massOn (innerVerts rp a b))),
    berezinOn_supportedOff_mul_right (supportedOff_of_supportedOn_disjoint
      (gIntCfg_supportedOn _ (supportedOn_outerArcG rp A' hab hbP hNotFull β κ c₂ c₁)) hdjI),
    ← gIntCfg_const_mul _ _ hcontA, ← hMid_eq,
    bareArc_contraction_eq hN rp aPrev len (by omega) hlen_le c₁ c₂ κ]

private lemma innermost_insert_eval (hN : 2 ≤ N) (rp : RectParams L)
    (S₀ : Finset (OrbitAtom L)) (Γ' : Finset (Finset (OrbitAtom L)))
    (hS₀all : S₀ ⊆ allOrbitAtoms L) (hA'all : Γ'.biUnion id ⊆ allOrbitAtoms L)
    {a b : ℕ} (hab : a ≤ b) (hbP : b < rp.perim) (hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (hDisjVA' : Disjoint (polymerSites S₀) (polymerSites (Γ'.biUnion id)))
    (hDisjV : Disjoint (polymerSites S₀ ∪ innerVerts rp a b) (polymerSites (Γ'.biUnion id) ∪ (rectVertSet rp \ innerVerts rp a b)))
    (hlink_not_S₀ : ∀ j, b ≤ j → j ≤ a + rp.perim - 1 → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀)
    (hlink_not_A' : ∀ j, a ≤ j → j ≤ b → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks (Γ'.biUnion id))
    (hlink_aPrev_not_A' : rectLinkAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerLinks (Γ'.biUnion id))
    (β κ : ℝ) :
    let A' := Γ'.biUnion id; let V_out := polymerSites A' ∪ (rectVertSet rp \ innerVerts rp a b)
    superIntegral rp N Nf β κ (insert S₀ Γ') • (1 : Grassmann (2 * nQ L Nf N)) =
      ((1 : ℂ) / (N : ℂ)) • ∑ c₁ : Fin N, ∑ c₂ : Fin N,
        berezinOn V_out (gExp (massOn (Nf := Nf) (N := N) V_out) *
          (blockOpG (Nf := Nf) rp S₀ a b c₁ c₂ β κ * gIntCfg N (outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁))) := by
  intro A' V_out; set aPrev := a + rp.perim - 1; set len := b - a + 2; set lenOut := rp.perim - len
  set V_in := polymerSites S₀ ∪ innerVerts rp a b; have hP := rp.perim_pos; have hlen_le : len ≤ rp.perim := by omega
  have hme0 : ∀ V : Finset (Site4D L), massOn (Nf := Nf) (N := N) V ∅ = 0 := fun V => by
    unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
  have hbare_A : ∀ U : Config4D N L, bareLinksWeightE (Nf := Nf) rp (S₀ ∪ A') U κ =
      bareOppE (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ *
      bareOppE (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ *
      innerBareE (Nf := Nf) rp S₀ a b U κ * outerBareE (Nf := Nf) rp A' a b U κ := fun U =>
    bareLinksWeightE_split_insert rp S₀ A' hab hbP hNotFull hlink_not_S₀ hlink_not_A' hlink_aPrev_not_A' U κ
  let inG : Fin N → Fin N → Fin N → Fin N → Config4D N L → Grassmann (2 * nQ L Nf N) := fun c₁ c₂ c_a c_b U =>
    (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ • bareOppG (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ) *
    (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
    (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) c₁ c_a • bareOppG (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ)
  have hcont_b : ∀ c_b c₂ S, Continuous fun U : Config4D N L =>
      (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ • bareOppG (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ) S := fun c_b c₂ S => by
    simp only [Grassmann.smul_apply]; exact (continuous_orientedLinkMat_entry _ c_b c₂).mul (continuous_bareOppG_cfg rp _ κ S)
  have hcont_a : ∀ c₁ c_a S, Continuous fun U : Config4D N L =>
      (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) c₁ c_a • bareOppG (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ) S := fun c₁ c_a S => by
    simp only [Grassmann.smul_apply]; exact (continuous_orientedLinkMat_entry _ c₁ c_a).mul (continuous_bareOppG_cfg rp _ κ S)
  have hcont_m : ∀ c_a c_b S, Continuous fun U : Config4D N L =>
      (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) S := fun c_a c_b S => by
    simp only [Grassmann.smul_apply]
    exact (continuous_rectArcMat_entry rp a (b - a) c_a c_b).mul
      (continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp S₀ β κ) (continuous_innerBareE (Nf := Nf) rp S₀ a b κ) S)
  have h1 : superIntegral rp N Nf β κ (insert S₀ Γ') =
      ((1 : ℂ) / (N : ℂ)) * ∑ c₁ : Fin N, ∑ c₂ : Fin N, ∑ c_a : Fin N, ∑ c_b : Fin N,
        berezinInt (gIntCfg N fun U : Config4D N L => gExp (massAll L Nf N) * (inG c₁ c₂ c_a c_b U * outerArcG (Nf := Nf) rp A' a b β κ c₂ c₁ U)) := by
    unfold superIntegral; rw [Finset.biUnion_insert]; simp only [id_eq]
    simp_rw [rectWilsonLoopAt_split_block rp hab hlen_le, mul_assoc ((1 : ℂ) / (N : ℂ)), Finset.sum_mul]
    rw [integral_const_mul]; congr 1
    have hbi_cont : Continuous fun U : Config4D N L =>
        berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp (S₀ ∪ A') U β κ * bareLinksWeightE (Nf := Nf) rp (S₀ ∪ A') U κ).1) :=
      continuous_berezinInt_const_mul _ (continuous_even_mul_cfg (continuous_numWeightE (Nf := Nf) rp (S₀ ∪ A') β κ)
        (continuous_bareLinksWeightE (Nf := Nf) rp (S₀ ∪ A') κ))
    have hc4 : ∀ c₁ c₂ c_a c_b, Continuous fun U : Config4D N L =>
        (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ * rectArcMat rp U a (b - a) c_a c_b *
          orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) c₁ c_a) *
          rectArcMat rp U (aPrev + len) lenOut c₂ c₁ *
          berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp (S₀ ∪ A') U β κ * bareLinksWeightE (Nf := Nf) rp (S₀ ∪ A') U κ).1) :=
      fun c₁ c₂ c_a c_b => (((((continuous_orientedLinkMat_entry _ c_b c₂).mul (continuous_rectArcMat_entry rp a (b - a) c_a c_b)).mul
        (continuous_orientedLinkMat_entry _ c₁ c_a)).mul (continuous_rectArcMat_entry rp (aPrev + len) lenOut c₂ c₁)).mul hbi_cont)
    rw [integral_finsetSum Finset.univ fun c₁ _ => (continuous_finsetSum _ fun c₂ _ => continuous_finsetSum _ fun c_a _ => continuous_finsetSum _ fun c_b _ => hc4 c₁ c₂ c_a c_b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun c₂ _ => (continuous_finsetSum _ fun c_a _ => continuous_finsetSum _ fun c_b _ => hc4 c₁ c₂ c_a c_b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun c_a _ => (continuous_finsetSum _ fun c_b _ => hc4 c₁ c₂ c_a c_b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c_a _ => ?_
    rw [integral_finsetSum Finset.univ fun c_b _ => (hc4 c₁ c₂ c_a c_b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c_b _ => ?_
    change _ = ∫ U : Config4D N L, berezinInt _ ∂(μConfig4D N L)
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [numWeightE_union_of_disjoint rp hS₀all hA'all hDisjVA', hbare_A U]
    have hre : (numWeightE (Nf := Nf) rp S₀ U β κ * numWeightE (Nf := Nf) rp A' U β κ) *
        (bareOppE (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ *
          bareOppE (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ *
          innerBareE (Nf := Nf) rp S₀ a b U κ * outerBareE (Nf := Nf) rp A' a b U κ) =
        (bareOppE (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ *
          (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ) *
          bareOppE (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ) *
        (numWeightE (Nf := Nf) rp A' U β κ * outerBareE (Nf := Nf) rp A' a b U κ) := by ring
    rw [hre, EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul,
      ← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm]
    refine congrArg (fun x => berezinInt (gExp (massAll L Nf N) * x)) ?_
    simp only [inG, outerArcG, bareOppE, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    exact congrArg (· • _) (by ring)
  set E_in := polymerLinks S₀ ∪ (Finset.Ico a b).image fun j => rectLinkAt rp (rectIdx rp j)
  have hEin_disj : (∀ e ∈ E_in ∪ {rectLinkAt rp (rectIdx rp b), rectLinkAt rp (rectIdx rp aPrev)}, e ∉ polymerLinks A') ∧
      (∀ j ∈ Finset.Ico (b + 1) aPrev, rectLinkAt rp (rectIdx rp j) ∉ E_in ∪ {rectLinkAt rp (rectIdx rp b), rectLinkAt rp (rectIdx rp aPrev)}) := by
    have hdjL := disjoint_polymerLinks_of_disjoint_polymerSites hDisjVA'
    refine ⟨fun e he => ?_, fun j hj hm => ?_⟩
    · rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_union.mp h1 with hS | hI
        · exact Finset.disjoint_left.mp hdjL hS
        · rcases Finset.mem_image.mp hI with ⟨m, hm, rfl⟩; have hmI := Finset.mem_Ico.mp hm
          exact hlink_not_A' m hmI.1 (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl; exact hlink_not_A' b hab le_rfl; exact hlink_aPrev_not_A'
    · have hjI := Finset.mem_Ico.mp hj
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with hS | hI
        · exact hlink_not_S₀ j (by omega) (by omega) hS
        · rcases Finset.mem_image.mp hI with ⟨m, hm, heq⟩; have hmI := Finset.mem_Ico.mp hm
          exact rectIdx_add_ne_of_lt rp (a := 0) (i := m) (j := j) (by omega) (by omega) (by simpa using rectLinkAt_injective rp heq)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with heq | heq
        · exact rectIdx_add_ne_of_lt rp (a := 0) (i := b) (j := j) (by omega) (by omega) (by simpa using rectLinkAt_injective rp heq.symm)
        · exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := aPrev) hjI.2 (by omega) (by simpa using rectLinkAt_injective rp heq)
  rw [h1, mul_smul, Finset.sum_smul]; refine congrArg (((1 : ℂ) / (N : ℂ)) • ·) (Finset.sum_congr rfl fun c₁ _ => ?_)
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun c₂ _ => ?_
  unfold blockOpG; simp_rw [Finset.sum_mul, Finset.mul_sum, berezinOn_sum]
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun c_a _ => ?_
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun c_b _ => ?_
  have hgin_eq : gIntCfg N (inG c₁ c₂ c_a c_b) =
      bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
        (gIntCfg N fun U : Config4D N L => rectArcMat rp U a (b - a) c_a c_b •
          (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
      bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ := by
    have hne_ba : rectLinkAt rp (rectIdx rp b) ≠ rectLinkAt rp (rectIdx rp aPrev) := fun h =>
      rectIdx_add_ne_of_lt rp (a := 0) (i := b) (j := aPrev) (by omega) (by omega) (by simpa using rectLinkAt_injective rp h)
    have hnotin_in : ∀ e, e = rectLinkAt rp (rectIdx rp b) ∨ e = rectLinkAt rp (rectIdx rp aPrev) → e ∉ E_in := fun e he hm => by
      rcases Finset.mem_union.mp hm with hS | hI
      · rcases he with rfl | rfl; exact hlink_not_S₀ b le_rfl (by omega) hS; exact hlink_not_S₀ aPrev (by omega) le_rfl hS
      · rcases Finset.mem_image.mp hI with ⟨j, hj, heq⟩; have hjI := Finset.mem_Ico.mp hj
        rcases he with rfl | rfl
        · exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := b) hjI.2 (by omega) (by simpa using rectLinkAt_injective rp heq)
        · exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := aPrev) (by omega) (by omega) (by simpa using rectLinkAt_injective rp heq)
    have hfac1 := gIntCfg_mul_of_disjoint_linkDeps (N := N) (insert (rectLinkAt rp (rectIdx rp b)) E_in)
      (F := fun U => (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ • bareOppG (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ) *
        (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1))
      (G := fun U => orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) c₁ c_a • bareOppG (Nf := Nf) rp (rectIdx rp aPrev) (U (rectLinkAt rp (rectIdx rp aPrev))) κ)
      (fun U V h => by
        have hb1 := h _ (Finset.mem_insert_self _ _)
        have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) = orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp b)) := by
          unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at hb1; rw [hb1])
        have hM := rectArcMat_linkDep rp a (b - a) fun j hj => h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)))
        have hN := numWeightE_linkDep (Nf := Nf) rp S₀ β κ fun e he => h e (Finset.mem_insert_of_mem (Finset.mem_union_left _ he))
        have hI : innerBareE (Nf := Nf) rp S₀ a b U κ = innerBareE (Nf := Nf) rp S₀ a b V κ :=
          Finset.prod_congr rfl fun j hj => by rw [h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1)))]
        rw [ho, hb1, hM, hN, hI])
      (fun U V h => by
        have ha1 := h _ fun hm => by
          rcases Finset.mem_insert.mp hm with heq | hIn; exact hne_ba heq.symm; exact hnotin_in _ (Or.inr rfl) hIn
        have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) = orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp aPrev)) := by
          unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at ha1; rw [ha1])
        rw [ho, ha1])
      (continuous_mul_cfg (hcont_b c_b c₂) (hcont_m c_a c_b)) (hcont_a c₁ c_a)
    have hfac2 := gIntCfg_mul_of_disjoint_linkDeps (N := N) {rectLinkAt rp (rectIdx rp b)}
      (F := fun U => orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) c_b c₂ • bareOppG (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ)
      (G := fun U => rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1)
      (fun U V h => by
        have hb1 := h _ (Finset.mem_singleton_self _)
        have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) = orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp b)) := by
          unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at hb1; rw [hb1])
        rw [ho, hb1])
      (fun U V h => by
        have hM := rectArcMat_linkDep rp a (b - a) fun j hj => h _ fun hm =>
          hnotin_in _ (Or.inl (Finset.mem_singleton.mp hm)) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩))
        have hN := numWeightE_linkDep (Nf := Nf) rp S₀ β κ fun e he => h e fun hm =>
          hnotin_in _ (Or.inl (Finset.mem_singleton.mp hm)) (Finset.mem_union_left _ he)
        have hI : innerBareE (Nf := Nf) rp S₀ a b U κ = innerBareE (Nf := Nf) rp S₀ a b V κ :=
          Finset.prod_congr rfl fun j hj => by
            rw [h _ fun hm => hnotin_in _ (Or.inl (Finset.mem_singleton.mp hm)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1))]
        rw [hM, hN, hI])
      (hcont_b c_b c₂) (hcont_m c_a c_b)
    change gIntCfg N (fun U => _ * _) = _; rw [hfac1, hfac2, gIntCfg_bareLink_eq hN, gIntCfg_bareLink_eq hN]
  have hsupp_in : ∀ U : Config4D N L, SupportedOn (V_out ∪ V_in) (inG c₁ c₂ c_a c_b U) := fun U => by
    have hlink_sub : ∀ k : Fin rp.perim, SupportedOn (V_out ∪ V_in) (bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) := fun k =>
      supportedOn_mono (fun v hv => by
        by_cases hI : v ∈ innerVerts rp a b; (exact Finset.mem_union_right _ (Finset.mem_union_right _ hI))
        rcases rectLinkAt_geom rp k with ⟨ht, hf⟩
        cases hb' : (rectOrientedLinkAt rp k).2
        · simp only [linkSites4D, (hf hb').2.1, (hf hb').2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hI⟩))
        · simp only [linkSites4D, (ht hb').2.1, (ht hb').2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hI⟩)))
        (supportedOn_bareOppG rp k _ κ)
    refine supportedOn_mul (supportedOn_mul (supportedOn_smul _ (hlink_sub _))
      (supportedOn_smul _ (supportedOn_mono Finset.subset_union_right (by
        rw [EvenGrassmann.val_mul]
        exact supportedOn_mul (supportedOn_mono Finset.subset_union_left (supportedOn_numWeightE rp S₀ U β κ))
          (supportedOn_mono Finset.subset_union_right (supportedOn_innerBareE rp S₀ a b U κ))))))
      (supportedOn_smul _ (hlink_sub _))
  have hcont_in : ∀ S, Continuous fun U : Config4D N L => inG c₁ c₂ c_a c_b U S :=
    continuous_mul_cfg (continuous_mul_cfg (hcont_b c_b c₂) (hcont_m c_a c_b)) (hcont_a c₁ c_a)
  have hgin_dep : ∀ U V : Config4D N L, (∀ e ∈ E_in ∪ {rectLinkAt rp (rectIdx rp b), rectLinkAt rp (rectIdx rp aPrev)}, U e = V e) →
      inG c₁ c₂ c_a c_b U = inG c₁ c₂ c_a c_b V := fun U V h => by
    have hb1 := h _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have ha1 := h _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hob : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp b)) = orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp b)) := by
      unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at hb1; rw [hb1])
    have hoa : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp aPrev)) = orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp aPrev)) := by
      unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at ha1; rw [ha1])
    have hM := rectArcMat_linkDep rp a (b - a) fun j hj =>
      h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)))
    have hN := numWeightE_linkDep (Nf := Nf) rp S₀ β κ fun e he => h e (Finset.mem_union_left _ (Finset.mem_union_left _ he))
    have hI : innerBareE (Nf := Nf) rp S₀ a b U κ = innerBareE (Nf := Nf) rp S₀ a b V κ :=
      Finset.prod_congr rfl fun j hj => by rw [h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1)))]
    simp only [inG, hob, hoa, hb1, ha1, hM, hN, hI]
  have hpull_block : gIntCfg N (fun U : Config4D N L =>
      gExp (massOn (Nf := Nf) (N := N) V_in) *
        (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1) *
          bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ)) =
      gExp (massOn (Nf := Nf) (N := N) V_in) * gIntCfg N (inG c₁ c₂ c_a c_b) := by
    have hR : gIntCfg N (fun U : Config4D N L =>
        (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1)) *
        bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ) =
        (gIntCfg N fun U => bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1)) *
        bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ := grassmann_ext fun T => by
      let F1 : Config4D N L → Grassmann (2 * nQ L Nf N) := fun U =>
        bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ *
          (rectArcMat rp U a (b - a) c_a c_b • (numWeightE (Nf := Nf) rp S₀ U β κ * innerBareE (Nf := Nf) rp S₀ a b U κ).1)
      have h1' : ∀ S, Continuous fun U => F1 U S := continuous_const_mul_cfg (bareStepG (Nf := Nf) rp (rectIdx rp b) c_b c₂ κ) (hcont_m c_a c_b)
      change ∫ U, (F1 U * bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ) T ∂(μConfig4D N L) =
        (gIntCfg N F1 * bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ) T
      simp_rw [mul_apply]
      rw [integral_finsetSum (f := fun S U => wedgeSign S (T \ S) * F1 U S * bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ (T \ S)) T.powerset
        fun S _ => ((continuous_const.mul (h1' S)).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun S _ => by rw [integral_mul_const, integral_const_mul]; rfl
    rw [gIntCfg_const_mul _ _ (continuous_mul_cfg (G := fun _ => bareStepG (Nf := Nf) rp (rectIdx rp aPrev) c₁ c_a κ)
          (continuous_const_mul_cfg _ (hcont_m c_a c_b)) (fun _ => continuous_const)),
      hR, gIntCfg_const_mul _ _ (hcont_m c_a c_b), hgin_eq]
  rw [gIntCfg_const_mul _ _ (continuous_mul_cfg hcont_in (continuous_outerArcG rp A' a b β κ c₂ c₁)),
    berezinInt_massAll_eq_berezinOn (V_out ∪ V_in)
      (gIntCfg_supportedOn _ fun U => supportedOn_mul (hsupp_in U)
        (supportedOn_mono Finset.subset_union_left (supportedOn_outerArcG rp A' hab hbP hNotFull β κ c₂ c₁ U))),
    gIntCfg_mul_of_disjoint_linkDeps (N := N) (E_in ∪ {rectLinkAt rp (rectIdx rp b), rectLinkAt rp (rectIdx rp aPrev)})
      hgin_dep (fun U V h => outerArcG_linkDep rp A' hab hbP hNotFull β κ c₂ c₁ _ hEin_disj.1 hEin_disj.2 h)
      hcont_in (continuous_outerArcG rp A' a b β κ c₂ c₁),
    berezinOn_union hDisjV.symm, massOn, Finset.sum_union hDisjV.symm, ← massOn, ← massOn,
    gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _), mul_assoc,
    berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massOn _)) hDisjV.symm),
    ← mul_assoc (gExp (massOn V_in)),
    berezinOn_supportedOff_mul_right (supportedOff_of_supportedOn_disjoint
      (gIntCfg_supportedOn _ (supportedOn_outerArcG rp A' hab hbP hNotFull β κ c₂ c₁)) hDisjV.symm),
    ← hpull_block]

theorem superIntegral_insert_innermost (hN : 2 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : 0 < κ)
    (rp : RectParams L) {S₀ : Finset (OrbitAtom L)} {Γ' : Finset (Finset (OrbitAtom L))}
    (hS₀ : S₀ ∈ SuperTouchC rp) (hΓ' : Γ' ⊆ SuperTouchC rp) (hNotIn : S₀ ∉ Γ')
    (hComp : IsCompatible (superIncompat rp) (insert S₀ Γ'))
    (h₀ : (touchIdx rp S₀).Nonempty)
    (hNotFull : ¬ ((touchIdx rp S₀).min' h₀ = 0 ∧ (touchIdx rp S₀).max' h₀ = rp.perim - 1))
    (hOut : ∀ S' ∈ Γ', ∀ r ∈ touchIdx rp S', r < (touchIdx rp S₀).min' h₀ ∨ (touchIdx rp S₀).max' h₀ < r)
    (β : ℝ) :
    superIntegral rp N Nf β κ (insert S₀ Γ') =
      blockPulloutScalar (N := N) hNf rp S₀ ((touchIdx rp S₀).min' h₀) ((touchIdx rp S₀).max' h₀) β κ *
        superIntegral rp N Nf β κ Γ' := by
  set a := (touchIdx rp S₀).min' h₀; set b := (touchIdx rp S₀).max' h₀
  set aPrev := a + rp.perim - 1; set len := b - a + 2
  set A' := Γ'.biUnion id; set V_in := polymerSites S₀ ∪ innerVerts rp a b
  have hS₀all : S₀ ⊆ allOrbitAtoms L := (mem_SuperBox.mp (Finset.mem_filter.mp hS₀).1).1
  have hA'all : A' ⊆ allOrbitAtoms L := Finset.biUnion_subset.mpr fun S' hS' => (mem_SuperBox.mp (Finset.mem_filter.mp (hΓ' hS')).1).1
  have ha_mem : a ∈ touchIdx rp S₀ := Finset.min'_mem _ h₀
  have hb_mem : b ∈ touchIdx rp S₀ := Finset.max'_mem _ h₀
  have hab : a ≤ b := Finset.min'_le _ b hb_mem
  have hbP : b < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  have hP := rp.perim_pos; have hlen_le : len ≤ rp.perim := by omega
  have hDisjVA' : Disjoint (polymerSites S₀) (polymerSites A') :=
    Finset.disjoint_right.mpr fun v hvA' hvS => by
      rcases Finset.mem_biUnion.mp hvA' with ⟨x, hx, hvx⟩; rcases Finset.mem_biUnion.mp hx with ⟨S', hS', hxS'⟩
      exact hComp S₀ (Finset.mem_insert_self _ _) S' (Finset.mem_insert_of_mem hS') (fun h => hNotIn (h ▸ hS'))
        (Or.inl (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hvS, Finset.mem_biUnion.mpr ⟨x, hxS', hvx⟩⟩)))
  have hS₀_noOut : Disjoint (polymerSites S₀) (rectVertSet rp \ innerVerts rp a b) :=
    Finset.disjoint_right.mpr fun v hv hvS => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvR, hvNotI⟩; rcases Finset.mem_image.mp hvR with ⟨k, _, rfl⟩
      have hkT : k.1 ∈ touchIdx rp S₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, hvS⟩
      exact hvNotI (Finset.mem_image.mpr ⟨k.1, Finset.mem_Icc.mpr ⟨Finset.min'_le _ k.1 hkT, Finset.le_max' _ k.1 hkT⟩,
        by congr 1; exact Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩)
  have hA'_noIn : Disjoint (innerVerts rp a b) (polymerSites A') :=
    Finset.disjoint_left.mpr fun v hvI hvA' => by
      rcases Finset.mem_image.mp hvI with ⟨j, hj, rfl⟩; have hjI := Finset.mem_Icc.mp hj
      rcases Finset.mem_biUnion.mp hvA' with ⟨x, hx, hvx⟩; rcases Finset.mem_biUnion.mp hx with ⟨S', hS', hxS'⟩
      have hjP : j < rp.perim := by omega
      have hjT : j ∈ touchIdx rp S' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjP, hjP, by
        have heq : rectIdx rp j = ⟨j, hjP⟩ := Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt hjP])
        rw [heq] at hvx; exact Finset.mem_biUnion.mpr ⟨x, hxS', hvx⟩⟩
      have := hOut S' hS' j hjT; omega
  have hDisjV : Disjoint V_in (polymerSites A' ∪ (rectVertSet rp \ innerVerts rp a b)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hDisjVA', hS₀_noOut⟩,
      Finset.disjoint_union_right.mpr ⟨hA'_noIn, Finset.disjoint_sdiff⟩⟩
  have hv_notin : ∀ m : ℕ, b + 1 ≤ m → m ≤ aPrev → rectVertAt rp (rectIdx rp m) ∉ V_in := fun m hm1 hm2 hm => by
    have hnotI : rectVertAt rp (rectIdx rp m) ∉ innerVerts rp a b := fun hI => by
      rcases Finset.mem_image.mp hI with ⟨t, ht, heq⟩; have htI := Finset.mem_Icc.mp ht
      have hne := rectIdx_add_ne_of_lt rp (a := 0) (i := t) (j := m) (by omega) (by omega)
      simp only [zero_add] at hne; exact hne (rectVertAt_injective rp heq)
    rcases Finset.mem_union.mp hm with hS | hI
    · exact Finset.disjoint_left.mp hS₀_noOut hS (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotI⟩)
    · exact hnotI hI
  have hv_prev : rectVertAt rp (rectIdx rp aPrev) ∉ V_in := hv_notin aPrev (by omega) le_rfl
  have hv_next : rectVertAt rp (rectNextIdx rp (rectIdx rp b)) ∉ V_in := by
    rw [rectNextIdx_rectIdx]; exact hv_notin (b + 1) le_rfl (by omega)
  have hlink_not_S₀ : ∀ j, b ≤ j → j ≤ aPrev → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀ := fun j hj1 hj2 hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨x, hx, hex⟩
    by_cases hjb : j = b
    · subst hjb; exact hv_next (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_biUnion.mpr ⟨_, hex, rectVertAt_next_mem_linkSites_rectLinkAt rp _⟩⟩))
    · exact hv_notin j (by omega) hj2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_biUnion.mpr ⟨_, hex, rectVertAt_mem_linkSites_rectLinkAt rp _⟩⟩))
  have hlink_not_A' : ∀ j, a ≤ j → j ≤ b → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A' := fun j hj1 hj2 hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨x, hx, hex⟩
    exact Finset.disjoint_left.mp hA'_noIn (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, rfl⟩)
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨_, hex, rectVertAt_mem_linkSites_rectLinkAt rp _⟩⟩)
  have hlink_aPrev_not_A' : rectLinkAt rp (rectIdx rp aPrev) ∉ polymerLinks A' := fun hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨x, hx, hex⟩
    have hnext : rectNextIdx rp (rectIdx rp aPrev) = rectIdx rp a := by
      rw [rectNextIdx_rectIdx]; exact Fin.ext (by simp [rectIdx, show aPrev + 1 = a + rp.perim by omega])
    exact Finset.disjoint_left.mp hA'_noIn (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, rfl⟩)
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨_, hex, hnext ▸ rectVertAt_next_mem_linkSites_rectLinkAt rp _⟩⟩)
  have hΓ'_eq := innermost_outer_eval (Nf := Nf) hN rp Γ' hab hbP hNotFull hA'_noIn hlink_not_A' hlink_aPrev_not_A' β κ
  have hins_eq := innermost_insert_eval (Nf := Nf) hN rp S₀ Γ' hS₀all hA'all hab hbP hNotFull hDisjVA' hDisjV hlink_not_S₀ hlink_not_A' hlink_aPrev_not_A' β κ
  have hfinal : superIntegral rp N Nf β κ (insert S₀ Γ') • (1 : Grassmann (2 * nQ L Nf N)) =
      (blockPulloutScalar (N := N) hNf rp S₀ a b β κ * superIntegral rp N Nf β κ Γ') • 1 := by
    have hstep : superIntegral rp N Nf β κ (insert S₀ Γ') • (1 : Grassmann (2 * nQ L Nf N)) =
        blockPulloutScalar (N := N) hNf rp S₀ a b β κ • (superIntegral rp N Nf β κ Γ' • (1 : Grassmann (2 * nQ L Nf N))) := by
      rw [hins_eq, hΓ'_eq, smul_smul, mul_comm (blockPulloutScalar (N := N) hNf rp S₀ a b β κ), ← smul_smul]
      refine congrArg (((1 : ℂ) / (N : ℂ)) • ·) ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [blockOpG_eq_pullout (by omega) hNf hκ.ne' rp hS₀all hab hlen_le hv_prev hv_next,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, berezinOn_smul]
    rwa [smul_smul] at hstep
  simpa [one_apply] using congrArg (fun x : Grassmann (2 * nQ L Nf N) => x ∅) hfinal

end SuperFactorization

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
