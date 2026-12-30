/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.Chessboard1D

/-!
# 2D Subset Chessboard Inequality and Lipschitz Smeared-Field Localization

Iterates the heterogeneous 1D chessboard inequality along both torus axes to establish the
2D subset chessboard inequality for continuum double-well `φ⁴₂`:

1. **2D Subset Chessboard Inequality (`dw_chessboard_2d_subset`):** for any even
   `N₁ = 2 * h₁`, `N₂ = 2 * h₂` (`h₁, h₂ ≥ 1`), any `[0, 1]`-valued localized tile observable
   `F`, and any subset `S : Finset (Fin N₁ × Fin N₂)`,
   `(∫ ∏_{p ∈ S} F (tileMap p ω) dμ)^(N₁ * N₂) ≤ (∫ ∏_p F (tileMap p ω) dμ)^S.card`.
2. **Lipschitz Smeared-Field Localization (`dw_chessboard_2d_subset_lip_field`):** applies
   `dw_chessboard_2d_subset` directly to any `[0, 1]`-valued globally Lipschitz function `ψ`
   of a continuum smeared field `φ(g)` supported in `[0, 1/N₁] × [0, 1/N₂]`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. 2D Subset Chessboard Inequality -/

/-- **2D Subset Chessboard Inequality for Continuum Double-Well `φ⁴₂`:**
for any even `N₁ = 2 * h₁`, `N₂ = 2 * h₂` (`h₁, h₂ ≥ 1`), any `[0, 1]`-valued localized tile
observable `F`, and any subset `S : Finset (Fin N₁ × Fin N₂)`,
`(∫ ∏_{p ∈ S} F (tileMap p ω) dμ)^(N₁ * N₂) ≤ (∫ ∏_p F (tileMap p ω) dμ)^S.card`. -/
theorem dw_chessboard_2d_subset (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂)
    (F : GFFSample → ℝ) (hF_m : Measurable F)
    (hF_nn : ∀ ω, 0 ≤ F ω) (hF_le1 : ∀ ω, F ω ≤ 1)
    (hF_posX : ∀ (i : Fin h₁) (j : Fin (2 * h₂)),
      InPosTimeL2Closure m hm (fun ω => F (tileMap (2 * h₁) (2 * h₂) i.1 j.1 ω)))
    (hF_posXR : ∀ (i : Fin h₁) (j : Fin (2 * h₂)),
      InPosTimeL2Closure m hm (fun ω => F (tileMap (2 * h₁) (2 * h₂) 0 j.1 (stripReflect0 (2 * h₁) (stripMap (2 * h₁) i.1 ω)))))
    (hF_posY : ∀ (i : Fin (2 * h₁)) (j : Fin h₂),
      InPosTimeL2Closure m hm (fun ω => F (gffSwap (tileMap (2 * h₂) (2 * h₁) j.1 i.1 ω))))
    (hF_posYR : ∀ (i : Fin (2 * h₁)) (j : Fin h₂),
      InPosTimeL2Closure m hm (fun ω => F (gffSwap (tileMap (2 * h₂) (2 * h₁) 0 i.1 (stripReflect0 (2 * h₂) (stripMap (2 * h₂) j.1 ω))))))
    (S : Finset (Fin (2 * h₁) × Fin (2 * h₂))) :
    (∫ ω, ∏ p ∈ S, F (tileMap (2 * h₁) (2 * h₂) p.1.1 p.2.1 ω) ∂dwMeasure m hm lam hlam b c) ^ ((2 * h₁) * (2 * h₂)) ≤
      (∫ ω, ∏ p : Fin (2 * h₁) × Fin (2 * h₂), F (tileMap (2 * h₁) (2 * h₂) p.1.1 p.2.1 ω) ∂dwMeasure m hm lam hlam b c) ^ S.card := by
  let N₁ := 2 * h₁; let N₂ := 2 * h₂
  let μ := dwMeasure m hm lam hlam b c
  let colSet : Fin N₁ → Finset (Fin N₂) := fun i => Finset.univ.filter fun j => (i, j) ∈ S
  let H : Fin N₁ → GFFSample → ℝ := fun i ω => ∏ j ∈ colSet i, F (tileMap N₁ N₂ 0 j.1 ω)
  have h1dX := dw_chessboard_1d_hetero m hm hlam b c hh₁ H zero_le_one
    (fun i => Finset.measurable_prod _ fun j _ => hF_m.comp (measurable_tileMap N₁ N₂ 0 j.1))
    (fun i ω => Finset.prod_nonneg fun j _ => hF_nn _)
    (fun i ω => (Finset.prod_le_prod (fun j _ => hF_nn _) (fun j _ => hF_le1 _)).trans_eq (by simp))
    (fun i r => by
      refine inPosTimeL2Closure_finset_prod_bdd m hm (colSet i) _ (fun _ => 1)
        (fun j _ => inPosTimeL2Closure_of_ae_eq m hm
          (Eventually.of_forall fun ω => by dsimp only; rw [← tileMap_stripMapX]) (hF_posX r j))
        (fun j _ ω => by rw [abs_of_nonneg (hF_nn _)]; exact hF_le1 _))
    (fun i r => by
      refine inPosTimeL2Closure_finset_prod_bdd m hm (colSet i) _ (fun _ => 1)
        (fun j _ => hF_posXR r j)
        (fun j _ ω => by rw [abs_of_nonneg (hF_nn _)]; exact hF_le1 _))
  have hLHS : ∀ ω, (∏ i : Fin N₁, H i (stripMap N₁ i.1 ω)) = ∏ p ∈ S, F (tileMap N₁ N₂ p.1.1 p.2.1 ω) := fun ω => by
    dsimp only [H]; simp_rw [← tileMap_stripMapX]
    have hsig : (∏ i : Fin N₁, ∏ j ∈ colSet i, F (tileMap N₁ N₂ i.1 j.1 ω)) =
        ∏ q ∈ (Finset.univ : Finset (Fin N₁)).sigma colSet, F (tileMap N₁ N₂ q.1.1 q.2.1 ω) :=
      (Finset.prod_sigma (s := Finset.univ) (t := colSet) (f := fun q => F (tileMap N₁ N₂ q.1.1 q.2.1 ω))).symm
    rw [hsig]
    refine Finset.prod_nbij (fun q : Σ _i : Fin N₁, Fin N₂ => (q.1, q.2))
      (fun q hq => by
        rw [Finset.mem_sigma] at hq
        exact (Finset.mem_filter.mp hq.2).2)
      (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
      (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩), rfl⟩)
      (fun _ _ => rfl)
  have hLHS' : ∀ ω, (∏ i : Fin (2 * h₁), H i (stripMap (2 * h₁) i.1 ω)) =
      ∏ p ∈ S, F (tileMap (2 * h₁) (2 * h₂) p.1.1 p.2.1 ω) := hLHS
  simp_rw [hLHS'] at h1dX
  let E_all : ℝ := ∫ ω, ∏ p : Fin N₁ × Fin N₂, F (tileMap N₁ N₂ p.1.1 p.2.1 ω) ∂μ
  have hcol_bd : ∀ a : Fin N₁,
      (∫ ω, ∏ i : Fin N₁, H a (stripMap N₁ i.1 ω) ∂μ) ^ N₂ ≤ E_all ^ (colSet a).card := fun a => by
    let K : Fin N₂ → GFFSample → ℝ := fun j ω =>
      if j ∈ colSet a then ∏ i : Fin N₁, F (gffSwap (tileMap N₂ N₁ 0 i.1 ω)) else 1
    have h1dY := dw_chessboard_1d_hetero m hm hlam b c hh₂ K zero_le_one
      (fun j => by dsimp only [K]; split_ifs; exact Finset.measurable_prod _ fun i _ => hF_m.comp (measurable_gffSwap.comp (measurable_tileMap N₂ N₁ 0 i.1)); exact measurable_const)
      (fun j ω => by dsimp only [K]; split_ifs; exact Finset.prod_nonneg fun _ _ => hF_nn _; norm_num)
      (fun j ω => by dsimp only [K]; split_ifs; exact (Finset.prod_le_prod (fun _ _ => hF_nn _) (fun _ _ => hF_le1 _)).trans_eq (by simp); norm_num)
      (fun j r => by
        dsimp only [K]; split_ifs
        · refine inPosTimeL2Closure_finset_prod_bdd m hm Finset.univ _ (fun _ => 1)
            (fun i _ => inPosTimeL2Closure_of_ae_eq m hm
              (Eventually.of_forall fun ω => by dsimp only; rw [← tileMap_stripMapX]) (hF_posY i r))
            (fun i _ ω => by rw [abs_of_nonneg (hF_nn _)]; exact hF_le1 _)
        · exact inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1))
      (fun j r => by
        dsimp only [K]; split_ifs
        · refine inPosTimeL2Closure_finset_prod_bdd m hm Finset.univ _ (fun _ => 1)
            (fun i _ => hF_posYR i r)
            (fun i _ ω => by rw [abs_of_nonneg (hF_nn _)]; exact hF_le1 _)
        · exact inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1))
    have hsw_coe : ∀ ω : GFFSample, gffSwapEquiv ω = gffSwap ω := fun _ => rfl
    have hLHS_Y : ∫ ω, ∏ j : Fin N₂, K j (stripMap N₂ j.1 ω) ∂μ = ∫ ω, ∏ i : Fin N₁, H a (stripMap N₁ i.1 ω) ∂μ := by
      rw [← (measurePreserving_gffSwap_dw m hm hlam b c).integral_comp' (f := gffSwapEquiv)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only [K, H]; simp_rw [hsw_coe]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hfilt : Finset.univ.filter (fun j : Fin N₂ => j ∈ colSet a) = colSet a := by ext j; simp
      rw [hfilt, Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [← tileMap_stripMapX, ← tileMap_stripMapX, tileMap_swap_comm, gffSwap_involutive]
    have hRHS_Y : (∏ j : Fin N₂, ∫ ω, ∏ r : Fin N₂, K j (stripMap N₂ r.1 ω) ∂μ) = E_all ^ (colSet a).card := by
      have hterm : ∀ j : Fin N₂, ∫ ω, ∏ r : Fin N₂, K j (stripMap N₂ r.1 ω) ∂μ =
          if j ∈ colSet a then E_all else 1 := fun j => by
        dsimp only [K]; split_ifs
        · rw [← (measurePreserving_gffSwap_dw m hm hlam b c).integral_comp' (f := gffSwapEquiv)]
          dsimp only [E_all]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          dsimp only; simp_rw [hsw_coe]
          rw [Fintype.prod_prod_type, Finset.prod_comm]
          refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
          rw [← tileMap_stripMapX, tileMap_swap_comm, gffSwap_involutive]
        · simp
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; congr 1; ext j; simp
    rw [hLHS_Y, hRHS_Y] at h1dY; exact h1dY
  have hcard_sum : ∑ a : Fin N₁, (colSet a).card = S.card := by
    have heq : ((Finset.univ : Finset (Fin N₁)).sigma colSet).card = S.card := by
      refine Finset.card_bij (fun q _ => (q.1, q.2))
        (fun q hq => by simp only [Finset.mem_sigma, Finset.mem_univ, true_and, colSet, Finset.mem_filter] at hq; exact hq)
        (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        (fun p hp => ⟨⟨p.1, p.2⟩, by simp only [Finset.mem_sigma, Finset.mem_univ, true_and, colSet, Finset.mem_filter]; exact hp, rfl⟩)
    rw [← heq, Finset.card_sigma]
  have h1dX_nn : 0 ≤ (∫ ω, ∏ p ∈ S, F (tileMap N₁ N₂ p.1.1 p.2.1 ω) ∂μ) ^ N₁ :=
    pow_nonneg (integral_nonneg fun ω => Finset.prod_nonneg fun p _ => hF_nn _) N₁
  calc (∫ ω, ∏ p ∈ S, F (tileMap N₁ N₂ p.1.1 p.2.1 ω) ∂μ) ^ (N₁ * N₂)
      = ((∫ ω, ∏ p ∈ S, F (tileMap N₁ N₂ p.1.1 p.2.1 ω) ∂μ) ^ N₁) ^ N₂ := pow_mul _ _ _
    _ ≤ (∏ a : Fin N₁, ∫ ω, ∏ i : Fin N₁, H a (stripMap N₁ i.1 ω) ∂μ) ^ N₂ := pow_le_pow_left₀ h1dX_nn h1dX N₂
    _ = ∏ a : Fin N₁, (∫ ω, ∏ i : Fin N₁, H a (stripMap N₁ i.1 ω) ∂μ) ^ N₂ := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ a : Fin N₁, E_all ^ (colSet a).card :=
        Finset.prod_le_prod (fun a _ => pow_nonneg (integral_nonneg fun ω =>
          Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hF_nn _) N₂) (fun a _ => hcol_bd a)
    _ = E_all ^ (∑ a : Fin N₁, (colSet a).card) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = E_all ^ S.card := by rw [hcard_sum]

/-! ### 2. Measure-Preserving Tile Helpers and Lipschitz Smeared-Field Localization -/

def stripMapEquiv (N i : ℕ) : GFFSample ≃ᵐ GFFSample :=
  if i % 2 = 0 then gffTranslateEquiv ((i : ℝ) / (N : ℝ), 0)
  else (gffTranslateEquiv (((i : ℝ) + 1) / (N : ℝ), 0)).trans gffTimeReflectEquiv

lemma stripMapEquiv_apply (N i : ℕ) (ω : GFFSample) :
    stripMapEquiv N i ω = stripMap N i ω := by
  unfold stripMapEquiv stripMap; split_ifs <;> rfl

lemma measurePreserving_stripMap (m : ℝ) (hm : 0 < m) (N i : ℕ) :
    MeasurePreserving (stripMap N i) (gffMeasure m hm) (gffMeasure m hm) := by
  have heq : stripMap N i = (stripMapEquiv N i : GFFSample → GFFSample) :=
    funext fun ω => (stripMapEquiv_apply N i ω).symm
  rw [heq]; unfold stripMapEquiv; split_ifs
  · exact measurePreserving_gffTranslate m hm _
  · exact (measurePreserving_gffTimeReflect m hm).comp (measurePreserving_gffTranslate m hm _)

private lemma measurePreserving_stripReflect0 (m : ℝ) (hm : 0 < m) (N : ℕ) :
    MeasurePreserving (stripReflect0 N) (gffMeasure m hm) (gffMeasure m hm) :=
  (measurePreserving_gffTimeReflect m hm).comp (measurePreserving_gffTranslate m hm _)

lemma measurePreserving_tileMap (m : ℝ) (hm : 0 < m) (N₁ N₂ i j : ℕ) :
    MeasurePreserving (tileMap N₁ N₂ i j) (gffMeasure m hm) (gffMeasure m hm) :=
  (measurePreserving_stripMap m hm N₁ i).comp
    ((measurePreserving_gffSwap m hm).comp ((measurePreserving_stripMap m hm N₂ j).comp (measurePreserving_gffSwap m hm)))

lemma integral_Icc_affine (s : Bool) (a b : ℝ) (F1 : ℝ → ℝ) :
    ∫ t in Set.Icc 0 (b - a), F1 (if s then b - t else a + t) = ∫ u in Set.Icc a b, F1 u := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_add_left_eq_self (fun u => (Set.Icc a b).indicator F1 u) a]
    congr 1; ext t; by_cases h : t ∈ Set.Icc 0 (b - a)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show a + t ∈ Set.Icc a b from ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]; intro h'; exact h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · simp only [↓reduceIte]
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_sub_left_eq_self (fun u => (Set.Icc a b).indicator F1 u) volume b]
    congr 1; ext t; by_cases h : t ∈ Set.Icc 0 (b - a)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show b - t ∈ Set.Icc a b from ⟨by linarith [h.2], by linarith [h.1]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]; intro h'; exact h ⟨by linarith [h'.2], by linarith [h'.1]⟩

private lemma wickLimitRep_comp_strip_inPosTime {m : ℝ} (hm : 0 < m)
    {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_s1 : ∀ y ∈ unitSquare, ((2 * h₁ : ℕ) : ℝ)⁻¹ < y.1 → g y = 0)
    (hg_s2 : ∀ y ∈ unitSquare, ((2 * h₂ : ℕ) : ℝ)⁻¹ < y.2 → g y = 0)
    {ψ : ℝ → ℝ} {Lψ : ℝ} (hLψ : 0 ≤ Lψ) (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le1 : ∀ x, ψ x ≤ 1)
    (i : Fin h₁) (j : Fin (2 * h₂)) (refl0 : Bool) :
    InPosTimeL2Closure m hm (fun ω =>
      ψ (wickLimitRep m hm le_rfl hg_m hM hg_bd
        (if refl0 then tileMap (2 * h₁) (2 * h₂) 0 j.1 (stripReflect0 (2 * h₁) (stripMap (2 * h₁) i.1 ω))
         else tileMap (2 * h₁) (2 * h₂) i.1 j.1 ω))) := by
  let N₁ := 2 * h₁; let N₂ := 2 * h₂
  have hN1pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hN2pos : (0 : ℝ) < (N₂ : ℝ) := by positivity
  let e : GFFSample ≃ᵐ GFFSample :=
    if refl0 then
      ((stripMapEquiv N₁ i.1).trans ((gffTranslateEquiv ((N₁ : ℝ)⁻¹, 0)).trans gffTimeReflectEquiv)).trans
        ((gffSwapEquiv.trans (stripMapEquiv N₂ j.1)).trans gffSwapEquiv)
    else
      ((gffSwapEquiv.trans (stripMapEquiv N₂ j.1)).trans gffSwapEquiv).trans (stripMapEquiv N₁ i.1)
  have he_eq : ∀ ω, e ω =
      (if refl0 then tileMap N₁ N₂ 0 j.1 (stripReflect0 N₁ (stripMap N₁ i.1 ω))
       else tileMap N₁ N₂ i.1 j.1 ω) := fun ω => by
    have htile0 : ∀ z, tileMap N₁ N₂ 0 j.1 z = gffSwap (stripMap N₂ j.1 (gffSwap z)) := fun z => by
      unfold tileMap stripMap; simp [gffTranslate_zero]
    by_cases hr : refl0
    · simp only [e, hr, ↓reduceIte, MeasurableEquiv.trans_apply, stripMapEquiv_apply, htile0]; rfl
    · simp only [e, hr, Bool.false_eq_true, ↓reduceIte, MeasurableEquiv.trans_apply, stripMapEquiv_apply]
      unfold tileMap; rfl
  have he_mp : MeasurePreserving e (gffMeasure m hm) (gffMeasure m hm) := by
    have hfn : (e : GFFSample → GFFSample) =
        if refl0 then fun ω => tileMap N₁ N₂ 0 j.1 (stripReflect0 N₁ (stripMap N₁ i.1 ω))
        else tileMap N₁ N₂ i.1 j.1 := funext fun ω => by rw [he_eq ω]; split_ifs <;> rfl
    rw [hfn]; split_ifs
    · exact (measurePreserving_tileMap m hm N₁ N₂ 0 j.1).comp
        ((measurePreserving_stripReflect0 m hm N₁).comp (measurePreserving_stripMap m hm N₁ i.1))
    · exact measurePreserving_tileMap m hm N₁ N₂ i.1 j.1
  let w₁ : ℝ := (N₁ : ℝ)⁻¹; let w₂ : ℝ := (N₂ : ℝ)⁻¹
  let g_tile : ℝ × ℝ → ℝ := fun y =>
    if (i.1 : ℝ) * w₁ ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) * w₁ ∧
       (j.1 : ℝ) * w₂ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * w₂ then
      g (if refl0 then w₁ - chessCoord w₁ i.1 y.1 else chessCoord w₁ i.1 y.1, chessCoord w₂ j.1 y.2)
    else 0
  have hgt_m : Measurable g_tile := by
    have hcond : MeasurableSet {y : ℝ × ℝ | (i.1 : ℝ) * w₁ ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) * w₁ ∧
        (j.1 : ℝ) * w₂ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * w₂} :=
      (measurableSet_Ici.preimage measurable_fst).inter
        ((measurableSet_Iic.preimage measurable_fst).inter
          ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd)))
    have hx_m : Measurable fun y : ℝ × ℝ => if refl0 then w₁ - chessCoord w₁ i.1 y.1 else chessCoord w₁ i.1 y.1 := by
      cases refl0
      · exact (measurable_chessCoord w₁ i.1).comp measurable_fst
      · exact measurable_const.sub ((measurable_chessCoord w₁ i.1).comp measurable_fst)
    exact Measurable.ite hcond
      (hg_m.comp (hx_m.prodMk ((measurable_chessCoord w₂ j.1).comp measurable_snd)))
      measurable_const
  have hgt_bd : ∀ y ∈ unitSquare, |g_tile y| ≤ M := fun y _ => by
    dsimp only [g_tile]
    by_cases hc : (i.1 : ℝ) * w₁ ≤ y.1 ∧ y.1 ≤ ((i.1 : ℝ) + 1) * w₁ ∧
        (j.1 : ℝ) * w₂ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * w₂
    · rw [if_pos hc]
      have hw1 : w₁ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N₁))
      have hw2 : w₂ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N₂))
      have h1 := chessCoord_mem_Icc w₁ i.1 hc.1 hc.2.1
      have h2 := chessCoord_mem_Icc w₂ j.1 hc.2.2.1 hc.2.2.2
      have h1' : 0 ≤ (if refl0 then w₁ - chessCoord w₁ i.1 y.1 else chessCoord w₁ i.1 y.1) ∧
          (if refl0 then w₁ - chessCoord w₁ i.1 y.1 else chessCoord w₁ i.1 y.1) ≤ w₁ := by
        split_ifs <;> constructor <;> linarith
      exact hg_bd _ ⟨⟨h1'.1, h1'.2.trans hw1⟩, ⟨h2.1, h2.2.trans hw2⟩⟩
    · rw [if_neg hc]; simpa using hM
  have hgt_supp : ∀ y ∈ unitSquare, 1 / 2 < y.1 → g_tile y = 0 := fun y _ hy => by
    dsimp only [g_tile]; rw [if_neg]; intro hc
    have hle : ((i.1 : ℝ) + 1) * w₁ ≤ 1 / 2 := by
      dsimp only [w₁]; rw [← div_eq_mul_inv, div_le_div_iff₀ hN1pos (by norm_num)]
      have : 2 * (i.1 + 1) ≤ N₁ := by omega
      have : (2 : ℝ) * ((i.1 : ℝ) + 1) ≤ (N₁ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hN_eq : ∀ K ω, wickSmeared m K 1 g (e ω) = wickSmeared m K 1 g_tile ω := fun K ω => by
    let s1 : Bool := if refl0 then decide (i.1 % 2 = 0) else decide (i.1 % 2 ≠ 0)
    let s2 : Bool := decide (j.1 % 2 ≠ 0)
    let φ1 : ℝ → ℝ := fun t => if s1 then ((i.1 : ℝ) + 1) * w₁ - t else (i.1 : ℝ) * w₁ + t
    let φ2 : ℝ → ℝ := fun t => if s2 then ((j.1 : ℝ) + 1) * w₂ - t else (j.1 : ℝ) * w₂ + t
    have hcov : ∀ x, gffCutoff K (e ω) x = gffCutoff K ω (φ1 x.1, φ2 x.2) := fun x => by
      rw [he_eq]
      have hmod1 : ∀ (a b : ℝ), gffCutoff K ω (a + 1, b) = gffCutoff K ω (a, b) := fun a b => by
        simpa using gffCutoff_add_int K ω (a, b) 1 0
      have hmod2 : ∀ (a b : ℝ), gffCutoff K ω (a, b + 1) = gffCutoff K ω (a, b) := fun a b => by
        simpa using gffCutoff_add_int K ω (a, b) 0 1
      cases refl0 <;> by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · simp only [Bool.false_eq_true, ↓reduceIte, tileMap, gffCutoff_stripMap, gffCutoff_swap,
          hi, hj, φ1, φ2, s1, s2, ne_eq, not_true_eq_false, decide_false]
        congr 1; refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring
      · simp only [Bool.false_eq_true, ↓reduceIte, tileMap, gffCutoff_stripMap, gffCutoff_swap,
          hi, hj, φ1, φ2, s1, s2, ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true]
        rw [show (x.1 + (i.1 : ℝ) / (N₁ : ℝ), 1 - x.2 + ((j.1 : ℝ) + 1) / (N₂ : ℝ)) =
            ((i.1 : ℝ) * w₁ + x.1, (((j.1 : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod2]
      · simp only [Bool.false_eq_true, ↓reduceIte, tileMap, gffCutoff_stripMap, gffCutoff_swap,
          hi, hj, φ1, φ2, s1, s2, ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true]
        rw [show (1 - x.1 + ((i.1 : ℝ) + 1) / (N₁ : ℝ), x.2 + (j.1 : ℝ) / (N₂ : ℝ)) =
            ((((i.1 : ℝ) + 1) * w₁ - x.1) + 1, (j.1 : ℝ) * w₂ + x.2) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1]
      · simp only [Bool.false_eq_true, ↓reduceIte, tileMap, gffCutoff_stripMap, gffCutoff_swap,
          hi, hj, φ1, φ2, s1, s2, ne_eq, not_false_eq_true, decide_true]
        rw [show (1 - x.1 + ((i.1 : ℝ) + 1) / (N₁ : ℝ), 1 - x.2 + ((j.1 : ℝ) + 1) / (N₂ : ℝ)) =
            ((((i.1 : ℝ) + 1) * w₁ - x.1) + 1, (((j.1 : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1, hmod2]
      · simp only [↓reduceIte, tileMap, stripReflect0, gffCutoff_stripMap, gffCutoff_swap,
          gffCutoff_timeReflect, gffCutoff_translate, timeReflect, Nat.zero_mod, Nat.cast_zero,
          zero_div, add_zero, hi, hj, φ1, φ2, s1, s2, ne_eq, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true]
        rw [show (1 - x.1 + (N₁ : ℝ)⁻¹ + (i.1 : ℝ) / (N₁ : ℝ), x.2 + (j.1 : ℝ) / (N₂ : ℝ)) =
            ((((i.1 : ℝ) + 1) * w₁ - x.1) + 1, (j.1 : ℝ) * w₂ + x.2) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1]
      · simp only [↓reduceIte, tileMap, stripReflect0, gffCutoff_stripMap, gffCutoff_swap,
          gffCutoff_timeReflect, gffCutoff_translate, timeReflect, Nat.zero_mod, Nat.cast_zero,
          zero_div, add_zero, hi, hj, φ1, φ2, s1, s2, ne_eq, not_false_eq_true, decide_true]
        rw [show (1 - x.1 + (N₁ : ℝ)⁻¹ + (i.1 : ℝ) / (N₁ : ℝ), 1 - x.2 + ((j.1 : ℝ) + 1) / (N₂ : ℝ)) =
            ((((i.1 : ℝ) + 1) * w₁ - x.1) + 1, (((j.1 : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1, hmod2]
      · simp only [↓reduceIte, tileMap, stripReflect0, gffCutoff_stripMap, gffCutoff_swap,
          gffCutoff_timeReflect, gffCutoff_translate, timeReflect, Nat.zero_mod, Nat.cast_zero,
          zero_div, add_zero, hi, hj, φ1, φ2, s1, s2, ne_eq, decide_false, not_true_eq_false, Bool.false_eq_true]
        congr 1; refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring
      · simp only [↓reduceIte, tileMap, stripReflect0, gffCutoff_stripMap, gffCutoff_swap,
          gffCutoff_timeReflect, gffCutoff_translate, timeReflect, Nat.zero_mod, Nat.cast_zero,
          zero_div, add_zero, hi, hj, φ1, φ2, s1, s2, ne_eq, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true]
        rw [show (1 - (1 - x.1 + (N₁ : ℝ)⁻¹) + ((i.1 : ℝ) + 1) / (N₁ : ℝ), 1 - x.2 + ((j.1 : ℝ) + 1) / (N₂ : ℝ)) =
            ((i.1 : ℝ) * w₁ + x.1, (((j.1 : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod2]
    unfold wickSmeared; simp_rw [wickPoly_one, hcov]
    let rect0 : Set (ℝ × ℝ) := Set.Icc 0 w₁ ×ˢ Set.Icc 0 w₂
    let rectIJ : Set (ℝ × ℝ) := Set.Icc ((i.1 : ℝ) * w₁) (((i.1 : ℝ) + 1) * w₁) ×ˢ
      Set.Icc ((j.1 : ℝ) * w₂) (((j.1 : ℝ) + 1) * w₂)
    have hsub0 : rect0 ⊆ unitSquare := fun x hx =>
      ⟨⟨hx.1.1, hx.1.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N₁)))⟩,
       ⟨hx.2.1, hx.2.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N₂)))⟩⟩
    have hsubij : rectIJ ⊆ unitSquare := fun y hy => by
      have hi1 : ((i.1 : ℝ) + 1) * w₁ ≤ 1 := by
        dsimp [w₁]; rw [← div_eq_mul_inv, div_le_one hN1pos]; exact_mod_cast (by omega : i.1 + 1 ≤ N₁)
      have hj1 : ((j.1 : ℝ) + 1) * w₂ ≤ 1 := by
        dsimp [w₂]; rw [← div_eq_mul_inv, div_le_one hN2pos]; exact_mod_cast (by omega : j.1 + 1 ≤ N₂)
      exact ⟨⟨le_trans (by positivity) hy.1.1, hy.1.2.trans hi1⟩,
        ⟨le_trans (by positivity) hy.2.1, hy.2.2.trans hj1⟩⟩
    have hL_eq : ∫ x in unitSquare, gffCutoff K ω (φ1 x.1, φ2 x.2) * g x =
        ∫ x in rect0, gffCutoff K ω (φ1 x.1, φ2 x.2) * g x := by
      rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1; ext x; by_cases hx0 : x ∈ rect0
      · rw [Set.indicator_of_mem (hsub0 hx0), Set.indicator_of_mem hx0]
      · by_cases hxu : x ∈ unitSquare
        · rw [Set.indicator_of_mem hxu, Set.indicator_of_notMem hx0]
          have : g x = 0 := by
            by_cases h1 : w₁ < x.1
            · exact hg_s1 x hxu h1
            · exact hg_s2 x hxu (by by_contra h2; push Not at h1 h2; exact hx0 ⟨⟨hxu.1.1, h1⟩, ⟨hxu.2.1, h2⟩⟩)
          simp [this]
        · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hx0]
    have hR_eq : ∫ y in unitSquare, gffCutoff K ω y * g_tile y =
        ∫ y in rectIJ, gffCutoff K ω y * g_tile y := by
      rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1; ext y; by_cases hy : y ∈ rectIJ
      · rw [Set.indicator_of_mem (hsubij hy), Set.indicator_of_mem hy]
      · by_cases hyu : y ∈ unitSquare
        · rw [Set.indicator_of_mem hyu, Set.indicator_of_notMem hy]
          have : g_tile y = 0 := by dsimp [g_tile]; rw [if_neg]; intro hc; exact hy ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩
          simp [this]
        · rw [Set.indicator_of_notMem hyu, Set.indicator_of_notMem hy]
    rw [hL_eq, hR_eq]
    have hsub1 : ((i.1 : ℝ) + 1) * w₁ - (i.1 : ℝ) * w₁ = w₁ := by ring
    have hsub2 : ((j.1 : ℝ) + 1) * w₂ - (j.1 : ℝ) * w₂ = w₂ := by ring
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    have hint_L : Integrable (fun x : ℝ × ℝ => gffCutoff K ω (φ1 x.1, φ2 x.2) * g x)
        ((volume.restrict (Set.Icc 0 w₁)).prod (volume.restrict (Set.Icc 0 w₂))) := by
      have hcont : Continuous fun x : ℝ × ℝ => gffCutoff K ω (φ1 x.1, φ2 x.2) := by
        have h1 : Continuous φ1 := by dsimp [φ1]; split_ifs <;> fun_prop
        have h2 : Continuous φ2 := by dsimp [φ2]; split_ifs <;> fun_prop
        exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)).comp
          ((h1.comp continuous_fst).prodMk (h2.comp continuous_snd))
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rect0).exists_bound_of_continuousOn hcont.continuousOn
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (integrableOn_const (C := max C 0 * M) (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
        (hcont.measurable.mul hg_m).aestronglyMeasurable ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
            (hg_bd x (hsub0 hx)) (abs_nonneg _) (le_max_right _ _))
    have hint_R : Integrable (fun y : ℝ × ℝ => gffCutoff K ω y * g_tile y)
        ((volume.restrict (Set.Icc ((i.1 : ℝ) * w₁) (((i.1 : ℝ) + 1) * w₁))).prod
         (volume.restrict (Set.Icc ((j.1 : ℝ) * w₂) (((j.1 : ℝ) + 1) * w₂)))) := by
      have hcont : Continuous fun y : ℝ × ℝ => gffCutoff K ω y :=
        continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rectIJ).exists_bound_of_continuousOn hcont.continuousOn
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (integrableOn_const (C := max C 0 * M) (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
        (hcont.measurable.mul hgt_m).aestronglyMeasurable ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
            (hgt_bd y (hsubij hy)) (abs_nonneg _) (le_max_right _ _))
    rw [integral_prod _ hint_L, integral_prod _ hint_R]
    have hinv1 : ∀ u, (if refl0 then w₁ - chessCoord w₁ i.1 u else chessCoord w₁ i.1 u) =
        if s1 then ((i.1 : ℝ) + 1) * w₁ - u else u - (i.1 : ℝ) * w₁ := fun u => by
      dsimp only [chessCoord, s1]; cases refl0 <;> by_cases hi : i.1 % 2 = 0 <;> simp [hi] <;> ring
    have hinv2 : ∀ v, chessCoord w₂ j.1 v = if s2 then ((j.1 : ℝ) + 1) * w₂ - v else v - (j.1 : ℝ) * w₂ := fun v => by
      dsimp only [chessCoord, s2]; by_cases hj : j.1 % 2 = 0 <;> simp [hj]
    have hinner : ∀ t₁ ∈ Set.Icc 0 w₁,
        ∫ t₂ in Set.Icc 0 w₂, gffCutoff K ω (φ1 t₁, φ2 t₂) * g (t₁, t₂) =
        ∫ v in Set.Icc ((j.1 : ℝ) * w₂) (((j.1 : ℝ) + 1) * w₂),
          gffCutoff K ω (φ1 t₁, v) * g (t₁, chessCoord w₂ j.1 v) := fun t₁ _ => by
      have haff := integral_Icc_affine s2 ((j.1 : ℝ) * w₂) (((j.1 : ℝ) + 1) * w₂)
        (fun v => gffCutoff K ω (φ1 t₁, v) * g (t₁, chessCoord w₂ j.1 v))
      rw [hsub2] at haff
      rw [← haff]
      refine setIntegral_congr_fun measurableSet_Icc fun t₂ _ => ?_
      dsimp only [φ2]; rw [hinv2]; cases s2 <;> simp
    have houter := integral_Icc_affine s1 ((i.1 : ℝ) * w₁) (((i.1 : ℝ) + 1) * w₁)
      (fun u => ∫ v in Set.Icc ((j.1 : ℝ) * w₂) (((j.1 : ℝ) + 1) * w₂), gffCutoff K ω (u, v) * g_tile (u, v))
    rw [hsub1] at houter
    rw [setIntegral_congr_fun measurableSet_Icc hinner, ← houter]
    refine setIntegral_congr_fun measurableSet_Icc fun t₁ ht₁ => ?_
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have hu_mem : (if s1 then ((i.1 : ℝ) + 1) * w₁ - t₁ else (i.1 : ℝ) * w₁ + t₁) ∈
        Set.Icc ((i.1 : ℝ) * w₁) (((i.1 : ℝ) + 1) * w₁) := by
      cases s1 <;> simp <;> constructor <;> linarith [ht₁.1, ht₁.2]
    have hinv_t1 : (if refl0 then w₁ - chessCoord w₁ i.1 (if s1 then ((i.1 : ℝ) + 1) * w₁ - t₁ else (i.1 : ℝ) * w₁ + t₁)
        else chessCoord w₁ i.1 (if s1 then ((i.1 : ℝ) + 1) * w₁ - t₁ else (i.1 : ℝ) * w₁ + t₁)) = t₁ := by
      rw [hinv1]; cases s1 <;> simp
    dsimp only [g_tile, φ1]
    cases hs1 : s1 <;> simp only [hs1, ↓reduceIte, Bool.false_eq_true] at hu_mem hinv_t1 ⊢ <;>
      rw [if_pos ⟨hu_mem.1, hu_mem.2, hv.1, hv.2⟩, hinv_t1]
  have hae_comp := wickSmearedLimit_comp_mp hm le_rfl e he_mp hg_m hgt_m hM hM hg_bd hgt_bd hN_eq
  have hae_rep : (fun ω => wickLimitRep m hm le_rfl hg_m hM hg_bd (e ω)) =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm le_rfl hgt_m hM hgt_bd : GFFSample → ℝ) :=
    (he_mp.quasiMeasurePreserving.ae_eq_comp (wickLimitRep_ae_eq m hm le_rfl hg_m hM hg_bd)).trans hae_comp
  have hin_w := wickSmeared_posTime_inPosTimeL2Closure m hm le_rfl (by omega) hgt_m hM hgt_bd hgt_supp hae_rep
  have hin_ψ := inPosTimeL2Closure_comp_lipschitz_bdd m hm hin_w hLψ hψ_lip (M := 1)
    fun x => by rw [abs_of_nonneg (hψ_nn x)]; exact hψ_le1 x
  exact inPosTimeL2Closure_of_ae_eq m hm (Eventually.of_forall fun ω => by dsimp only; rw [he_eq ω]) hin_ψ

/-- **2D Subset Chessboard Inequality for `[0, 1]`-Valued Lipschitz Smeared-Field Observables:**
for any even `N₁ = 2 * h₁`, `N₂ = 2 * h₂` (`h₁, h₂ ≥ 1`), any bounded measurable `g` supported
in `[0, 1/N₁] × [0, 1/N₂]`, any `[0, 1]`-valued globally Lipschitz `ψ`, and any subset
`S : Finset (Fin N₁ × Fin N₂)`,
`(∫ ∏_{p ∈ S} ψ (φ(g) ∘ tileMap p) dμ)^(N₁ * N₂) ≤ (∫ ∏_p ψ (φ(g) ∘ tileMap p) dμ)^S.card`. -/
theorem dw_chessboard_2d_subset_lip_field (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_s1 : ∀ y ∈ unitSquare, ((2 * h₁ : ℕ) : ℝ)⁻¹ < y.1 → g y = 0)
    (hg_s2 : ∀ y ∈ unitSquare, ((2 * h₂ : ℕ) : ℝ)⁻¹ < y.2 → g y = 0)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) {Lψ : ℝ} (hLψ : 0 ≤ Lψ) (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le1 : ∀ x, ψ x ≤ 1)
    (S : Finset (Fin (2 * h₁) × Fin (2 * h₂))) :
    let F : GFFSample → ℝ := fun ω => ψ (wickLimitRep m hm le_rfl hg_m hM hg_bd ω)
    (∫ ω, ∏ p ∈ S, F (tileMap (2 * h₁) (2 * h₂) p.1.1 p.2.1 ω) ∂dwMeasure m hm lam hlam b c) ^ ((2 * h₁) * (2 * h₂)) ≤
      (∫ ω, ∏ p : Fin (2 * h₁) × Fin (2 * h₂), F (tileMap (2 * h₁) (2 * h₂) p.1.1 p.2.1 ω)
        ∂dwMeasure m hm lam hlam b c) ^ S.card := by
  intro F
  let g_sw : ℝ × ℝ → ℝ := fun y => g (y.2, y.1)
  have hgsw_m : Measurable g_sw := hg_m.comp (measurable_snd.prodMk measurable_fst)
  have hgsw_bd : ∀ y ∈ unitSquare, |g_sw y| ≤ M := fun y hy => hg_bd _ ⟨hy.2, hy.1⟩
  have hgsw_s1 : ∀ y ∈ unitSquare, ((2 * h₂ : ℕ) : ℝ)⁻¹ < y.1 → g_sw y = 0 := fun y hy h => hg_s2 _ ⟨hy.2, hy.1⟩ h
  have hgsw_s2 : ∀ y ∈ unitSquare, ((2 * h₁ : ℕ) : ℝ)⁻¹ < y.2 → g_sw y = 0 := fun y hy h => hg_s1 _ ⟨hy.2, hy.1⟩ h
  have hswap_ae : (fun ω => wickLimitRep m hm le_rfl hg_m hM hg_bd (gffSwap ω)) =ᵐ[gffMeasure m hm]
      wickLimitRep m hm le_rfl hgsw_m hM hgsw_bd := by
    have hN : ∀ K ω, wickSmeared m K 1 g (gffSwap ω) = wickSmeared m K 1 g_sw ω := fun K ω => by
      unfold wickSmeared; simp_rw [wickPoly_one, gffCutoff_swap]
      rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
      let ν1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      have hsw : Measure.map Prod.swap (ν1.prod ν1) = ν1.prod ν1 := Measure.prod_swap
      have hf_m : Measurable fun p : ℝ × ℝ => gffCutoff K ω p * g_sw p :=
        (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)).measurable.mul hgsw_m
      have h1 := integral_map (μ := ν1.prod ν1) measurable_swap.aemeasurable hf_m.aestronglyMeasurable
      rw [hsw] at h1
      exact h1.symm
    exact ((measurePreserving_gffSwap m hm).quasiMeasurePreserving.ae_eq_comp
      (wickLimitRep_ae_eq m hm le_rfl hg_m hM hg_bd)).trans
      ((wickSmearedLimit_comp_mp hm le_rfl gffSwapEquiv (measurePreserving_gffSwap m hm)
        hg_m hgsw_m hM hM hg_bd hgsw_bd hN).trans (wickLimitRep_ae_eq m hm le_rfl hgsw_m hM hgsw_bd).symm)
  refine dw_chessboard_2d_subset m hm hlam b c hh₁ hh₂ F
    (hψ_m.comp (measurable_wickLimitRep m hm le_rfl hg_m hM hg_bd))
    (fun ω => hψ_nn _) (fun ω => hψ_le1 _)
    (fun i j => by simpa only [Bool.false_eq_true, ↓reduceIte] using
      wickLimitRep_comp_strip_inPosTime hm hh₁ hh₂ hg_m hM hg_bd hg_s1 hg_s2 hLψ hψ_lip hψ_nn hψ_le1 i j false)
    (fun i j => by simpa only [↓reduceIte] using
      wickLimitRep_comp_strip_inPosTime hm hh₁ hh₂ hg_m hM hg_bd hg_s1 hg_s2 hLψ hψ_lip hψ_nn hψ_le1 i j true)
    (fun i j => by
      have hin := wickLimitRep_comp_strip_inPosTime hm hh₂ hh₁ hgsw_m hM hgsw_bd hgsw_s1 hgsw_s2 hLψ hψ_lip hψ_nn hψ_le1 j i false
      simp only [Bool.false_eq_true, ↓reduceIte] at hin
      have hmp := measurePreserving_tileMap m hm (2 * h₂) (2 * h₁) j.1 i.1
      exact inPosTimeL2Closure_of_ae_eq m hm ((hmp.quasiMeasurePreserving.ae_eq_comp hswap_ae).symm.mono fun ω hω => congrArg ψ hω) hin)
    (fun i j => by
      have hin := wickLimitRep_comp_strip_inPosTime hm hh₂ hh₁ hgsw_m hM hgsw_bd hgsw_s1 hgsw_s2 hLψ hψ_lip hψ_nn hψ_le1 j i true
      simp only [↓reduceIte] at hin
      have hmp := (measurePreserving_tileMap m hm (2 * h₂) (2 * h₁) 0 i.1).comp
        ((measurePreserving_stripReflect0 m hm (2 * h₂)).comp (measurePreserving_stripMap m hm (2 * h₂) j.1))
      exact inPosTimeL2Closure_of_ae_eq m hm ((hmp.quasiMeasurePreserving.ae_eq_comp hswap_ae).symm.mono fun ω hω => congrArg ψ hω) hin)
    S

end

end SymmetryPhysics.QFT2D.Phi42D
