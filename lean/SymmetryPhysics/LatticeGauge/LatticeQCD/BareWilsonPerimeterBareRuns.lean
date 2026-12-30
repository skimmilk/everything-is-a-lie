/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterPartial

/-!
# Grassmann Haar Integration, Bare-Arc Contraction & Exact Bare-Ring Evaluation

Builds on `BareWilsonPerimeterPartial` to provide:

1. **Componentwise `SU(N)` Grassmann Integration (`gIntCfg`, `gIntCfg_mul_of_disjoint_linkDeps`):**
   Factorizes `μConfig4D` integrals of products of Grassmann observables depending on
   disjoint link subsets.
2. **Bare-Link & Bare-Arc Contraction (`bareStepG`, `bareArcSpin`, `bareArcG`, `bareArcG_step`):**
   Integrates out any open bare arc `[a, a+len)` (`1 ≤ len ≤ P`) around `rp : RectParams L`
   uniformly across all 4 rectangle sides.
3. **Exact Bare-Ring Leading Value (`trace_bareArcSpin_full`, `bareRingVal`, `bareRing_close_eq`):**
   Proves that closing the full bare boundary ring yields the strictly positive leading value
   `bareRingVal = (Nf / (2 * N)) * (2 * κ) ^ (2 * (R + T))` for all `N ≥ 2, Nf ≥ 1, κ > 0, R, T ≥ 1`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Uniform `ℓ¹` Partial-Berezin Contraction & Componentwise `SU(N)` Haar Integration -/

section GrassmannHaarInt
variable {L : Fin 4 → ℕ} {Nf N m : ℕ}

lemma supportedOn_linkHoppingG (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    SupportedOn (linkSites4D e) (linkHoppingG (Nf := Nf) e u κ) := by
  have h1 : e.2.1 ∈ linkSites4D e := by simp [linkSites4D]
  have h2 : stepSite e.2.1 e.1 e.2.2 ∈ linkSites4D e := by simp [linkSites4D]
  exact supportedOn_add
    (supportedOn_sum _ _ fun f _ => supportedOn_sum _ _ fun α _ => supportedOn_sum _ _ fun β _ =>
      supportedOn_sum _ _ fun a _ => supportedOn_sum _ _ fun b _ =>
        supportedOn_smul _ (supportedOn_mul (supportedOn_qBar h1 f α a) (supportedOn_qPsi h2 f β b)))
    (supportedOn_sum _ _ fun f _ => supportedOn_sum _ _ fun α _ => supportedOn_sum _ _ fun β _ =>
      supportedOn_sum _ _ fun a _ => supportedOn_sum _ _ fun b _ =>
        supportedOn_smul _ (supportedOn_mul (supportedOn_qBar h2 f α a) (supportedOn_qPsi h1 f β b)))

lemma berezinOn_massAt_qPsi_qBar (v : Site4D L) (f₁ f₂ : Fin Nf) (α₁ α₂ : Fin 4) (c₁ c₂ : Fin N) :
    berezinOn {v} (gExp (massAt (Nf := Nf) (N := N) v) * (qPsi v f₁ α₁ c₁ * qBar v f₂ α₂ c₂)) =
      -(if f₁ = f₂ ∧ α₁ = α₂ ∧ c₁ = c₂ then (1 : ℂ) else 0) • 1 := by
  have hanti : qPsi (L := L) v f₁ α₁ c₁ * qBar v f₂ α₂ c₂ = -(qBar v f₂ α₂ c₂ * qPsi v f₁ α₁ c₁) := by
    rw [qPsi, qBar, psi, psiBar, gen_mul_comm]
  rw [hanti, mul_neg, show berezinOn {v} (-(gExp (massAt (Nf := Nf) (N := N) v) * (qBar v f₂ α₂ c₂ * qPsi v f₁ α₁ c₁))) =
      (-1 : ℂ) • berezinOn {v} (gExp (massAt v) * (qBar v f₂ α₂ c₂ * qPsi v f₁ α₁ c₁)) by
        rw [← berezinOn_smul, neg_one_smul],
    berezinOn_massAt_qBar_qPsi, smul_smul, neg_one_mul]
  congr 1; by_cases h : f₁ = f₂ ∧ α₁ = α₂ ∧ c₁ = c₂
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have h' : ¬ (f₂ = f₁ ∧ α₂ = α₁ ∧ c₂ = c₁) := fun ⟨a, b, c⟩ => h ⟨a.symm, b.symm, c.symm⟩
    simp [h, h']

/-- Uniform `ℓ¹` contraction for partial Berezin integration against `gExp (massOn V)`. -/
theorem grassmannL1Norm_berezinOn_mul_gExp_massOn_le (V : Finset (Site4D L)) (a : Grassmann (2 * nQ L Nf N)) :
    grassmannL1Norm (berezinOn V (gExp (massOn (Nf := Nf) (N := N) V) * a)) ≤ grassmannL1Norm a := by
  have hcoeff : ∀ A : Finset (Fin (2 * nQ L Nf N)), ‖gExp (massOn (Nf := Nf) (N := N) V) A‖ ≤ 1 := fun A => by
    rw [gExp_massOn_eq_prod, prod_oneAddPairE_apply]; split_ifs <;> simp
  unfold grassmannL1Norm berezinOn
  have hsum : ∑ T : Finset (Fin (2 * nQ L Nf N)),
      ‖if Disjoint T (siteVars (Nf := Nf) (N := N) V) then (gExp (massOn (Nf := Nf) (N := N) V) * a) (siteVars V ∪ T) else 0‖ ≤
      ∑ T ∈ Finset.univ.filter (fun T => Disjoint T (siteVars (Nf := Nf) (N := N) V)),
        ∑ A ∈ (siteVars (Nf := Nf) (N := N) V).powerset, ‖a ((siteVars V \ A) ∪ T)‖ := by
    have hite : ∀ T : Finset (Fin (2 * nQ L Nf N)),
        ‖if Disjoint T (siteVars (Nf := Nf) (N := N) V) then (gExp (massOn (Nf := Nf) (N := N) V) * a) (siteVars V ∪ T) else 0‖ =
        if Disjoint T (siteVars (Nf := Nf) (N := N) V) then ‖(gExp (massOn (Nf := Nf) (N := N) V) * a) (siteVars V ∪ T)‖ else 0 := fun T => by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_le_sum fun T hT => ?_
    have hd := (Finset.mem_filter.mp hT).2
    rw [mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have hsupp := supportedOn_gExp (supportedOn_massOn (Nf := Nf) (N := N) V)
    rw [← Finset.sum_filter_of_ne (p := fun A => A ⊆ siteVars (Nf := Nf) (N := N) V) (fun A _ hne => by
      by_contra hnot; apply hne
      have h0 : gExp (massOn (Nf := Nf) (N := N) V) A = 0 := by by_contra h; exact hnot (hsupp A h)
      rw [h0, mul_zero, zero_mul, norm_zero])]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2)
      (fun _ _ _ => norm_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun A hA => ?_
    have hAV := Finset.mem_powerset.mp hA
    have hcomp : (siteVars (Nf := Nf) (N := N) V ∪ T) \ A = (siteVars V \ A) ∪ T := by
      ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hr, hrA⟩ => hr.imp (fun h => ⟨h, hrA⟩) id,
        fun h => h.elim (fun ⟨hV, hA⟩ => ⟨Or.inl hV, hA⟩) (fun hrT => ⟨Or.inr hrT, fun hrA => Finset.disjoint_left.mp hd hrT (hAV hrA)⟩)⟩
    rw [hcomp, norm_mul, norm_mul, show ‖wedgeSign A ((siteVars V \ A) ∪ T)‖ = 1 by unfold wedgeSign; rw [norm_pow]; simp, one_mul]
    exact (mul_le_mul_of_nonneg_right (hcoeff A) (norm_nonneg _)).trans_eq (one_mul _)
  refine hsum.trans ?_
  rw [← Finset.sum_product']
  refine le_of_eq (Finset.sum_bij (fun p _ => (siteVars (Nf := Nf) (N := N) V \ p.2) ∪ p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl))
  · intro ⟨T₁, A₁⟩ hp₁ ⟨T₂, A₂⟩ hp₂ heq
    have hT₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hA₁ := Finset.mem_powerset.mp (Finset.mem_product.mp hp₁).2
    have hT₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hA₂ := Finset.mem_powerset.mp (Finset.mem_product.mp hp₂).2
    have hTeq : T₁ = T₂ := by
      ext r; constructor <;> intro hr
      · exact (Finset.mem_union.mp (heq ▸ Finset.mem_union_right _ hr)).resolve_left fun h =>
          Finset.disjoint_left.mp hT₁ hr (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right _ hr)).resolve_left fun h =>
          Finset.disjoint_left.mp hT₂ hr (Finset.mem_sdiff.mp h).1
    have hAeq : A₁ = A₂ := by
      ext r; constructor <;> intro hr
      · by_contra hr2
        rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA₁ hr, hr2⟩)) with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 hr
        · exact Finset.disjoint_left.mp hT₁ h2 (hA₁ hr)
      · by_contra hr1
        rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA₂ hr, hr1⟩)) with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 hr
        · exact Finset.disjoint_left.mp hT₂ h2 (hA₂ hr)
    exact Prod.ext hTeq hAeq
  · intro S _
    refine ⟨(S \ siteVars (Nf := Nf) (N := N) V, siteVars V \ S),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩,
        Finset.mem_powerset.mpr Finset.sdiff_subset⟩, ?_⟩
    ext r; simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hV : r ∈ siteVars (Nf := Nf) (N := N) V <;> simp [hV]

/-- Componentwise `μConfig4D` Haar integral of a `Grassmann m`-valued function. -/
def gIntCfg (N : ℕ) (F : Config4D N L → Grassmann m) : Grassmann m :=
  fun S => ∫ U, F U S ∂(μConfig4D N L)

lemma berezinInt_gIntCfg (F : Config4D N L → Grassmann m) : berezinInt (gIntCfg N F) = ∫ U, berezinInt (F U) ∂(μConfig4D N L) := rfl
lemma berezinOn_gIntCfg (V : Finset (Site4D L)) (F : Config4D N L → Grassmann (2 * nQ L Nf N)) :
    berezinOn V (gIntCfg N F) = gIntCfg N (fun U => berezinOn V (F U)) :=
  grassmann_ext fun T => by unfold berezinOn gIntCfg; split_ifs with h <;> simp [h]
lemma gIntCfg_const (a : Grassmann m) : gIntCfg N (fun _ : Config4D N L => a) = a := grassmann_ext fun _ => by simp [gIntCfg]
lemma gIntCfg_smul (c : ℂ) (F : Config4D N L → Grassmann m) : gIntCfg N (fun U => c • F U) = c • gIntCfg N F :=
  grassmann_ext fun _ => by simp [gIntCfg, integral_const_mul]

lemma gIntCfg_sum {ι : Type*} (s : Finset ι) (F : ι → Config4D N L → Grassmann m)
    (hcont : ∀ i ∈ s, ∀ S, Continuous fun U => F i U S) :
    gIntCfg N (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, gIntCfg N (F i) :=
  grassmann_ext fun S => by
    simp only [gIntCfg, Grassmann.sum_apply]
    exact integral_finsetSum _ fun i hi =>
      (hcont i hi S).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Product Haar factorization for `gIntCfg` on disjoint link subsets. -/
theorem gIntCfg_mul_of_disjoint_linkDeps (E : Finset (Link4D L))
    {F G : Config4D N L → Grassmann m}
    (hFE : ∀ U V : Config4D N L, (∀ e ∈ E, U e = V e) → F U = F V)
    (hGE : ∀ U V : Config4D N L, (∀ e ∉ E, U e = V e) → G U = G V)
    (hFc : ∀ S, Continuous fun U => F U S) (hGc : ∀ S, Continuous fun U => G U S) :
    gIntCfg N (fun U => F U * G U) = gIntCfg N F * gIntCfg N G :=
  grassmann_ext fun T => by
    simp only [gIntCfg, mul_apply]
    have hint : ∀ S ∈ T.powerset, Integrable (fun U : Config4D N L => wedgeSign S (T \ S) * F U S * G U (T \ S)) (μConfig4D N L) :=
      fun S _ => ((continuous_const.mul (hFc S)).mul (hGc (T \ S))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp_rw [mul_assoc, integral_const_mul]
    congr 1
    exact integral_mul_of_disjoint_linkDeps_rclike E
      (fun U V h => congrFun (hFE U V h) S) (fun U V h => congrFun (hGE U V h) (T \ S))

/-- Single-link `μConfig4D` integral reduces to `suNHaarMeasure N`. -/
lemma gIntCfg_single_link (e₀ : Link4D L) (f : CompactSU N → Grassmann m)
    (hf : ∀ S, Continuous fun u => f u S) :
    gIntCfg N (fun U => f (U e₀)) = fun S => ∫ u : CompactSU N, f u S ∂(suNHaarMeasure N) :=
  grassmann_ext fun S => by
    have hmp : MeasurePreserving (fun U : Config4D N L => U e₀) (μConfig4D N L) (suNHaarMeasure N) :=
      measurePreserving_eval (fun _ : Link4D L => suNHaarMeasure N) e₀
    exact mp_integral_comp hmp (hf S)

end GrassmannHaarInt

/-! ### 2. Bare-Link & Bare-Arc Contraction and Exact Bare-Ring Leading Integral -/

section BareArcAndRing
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-- Modular perimeter index `(n mod P) : Fin rp.perim`. -/
def rectIdx (rp : RectParams L) (n : ℕ) : Fin rp.perim := ⟨n % rp.perim, Nat.mod_lt _ rp.perim_pos⟩

lemma rectNextIdx_rectIdx (rp : RectParams L) (n : ℕ) :
    rectNextIdx rp (rectIdx rp n) = rectIdx rp (n + 1) :=
  Fin.ext (by simp [rectNextIdx, rectIdx, Nat.add_mod])

lemma rectLinkAt_geom (rp : RectParams L) (k : Fin rp.perim) :
    ((rectOrientedLinkAt rp k).2 = true →
      (rectLinkAt rp k).1 = (rectDirAt rp k).1 ∧
      (rectLinkAt rp k).2.1 = rectVertAt rp k ∧
      stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2 = rectVertAt rp (rectNextIdx rp k) ∧
      revDir (rectDirAt rp k) = ((rectLinkAt rp k).1, true)) ∧
    ((rectOrientedLinkAt rp k).2 = false →
      (rectLinkAt rp k).1 = (rectDirAt rp k).1 ∧
      (rectLinkAt rp k).2.1 = rectVertAt rp (rectNextIdx rp k) ∧
      stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2 = rectVertAt rp k ∧
      revDir (rectDirAt rp k) = ((rectLinkAt rp k).1, false)) := by
  have hk := k.2; have hR := rp.hR1; have hT := rp.hT1; unfold RectParams.perim at hk
  have hnext : ∀ h : k.1 + 1 < rp.perim, (rectNextIdx rp k).1 = k.1 + 1 := fun h => Nat.mod_eq_of_lt h
  unfold rectLinkAt rectOrientedLinkAt rectDirAt
  by_cases c1 : k.1 < rp.R
  · rw [dif_pos c1, if_pos c1]; refine ⟨fun _ => ⟨rfl, rfl, funext fun ρ => ?_, rfl⟩, fun h => by simp at h⟩
    have hm := hnext (by unfold RectParams.perim; omega)
    fin_cases ρ <;> (apply Fin.ext; simp [stepSite, rectVertAt, c1, hm]; try (split_ifs <;> (first | rfl | (try dsimp; omega))))
  · by_cases c2 : k.1 < rp.R + rp.T
    · rw [dif_neg c1, dif_pos c2, if_neg c1, if_pos c2]
      refine ⟨fun _ => ⟨rfl, rfl, funext fun ρ => ?_, rfl⟩, fun h => by simp at h⟩
      have hm := hnext (by unfold RectParams.perim; omega)
      fin_cases ρ <;> (apply Fin.ext; simp [stepSite, rectVertAt, c1, c2, hm]; try (split_ifs <;> (first | rfl | (try dsimp; omega))))
    · by_cases c3 : k.1 < 2 * rp.R + rp.T
      · rw [dif_neg c1, dif_neg c2, dif_pos c3, if_neg c1, if_neg c2, if_pos c3]
        refine ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, funext fun ρ => ?_, rfl⟩⟩
        have hm := hnext (by unfold RectParams.perim; omega)
        fin_cases ρ <;> (apply Fin.ext; simp [stepSite, rectVertAt, c1, c2, c3, hm]; try (split_ifs <;> (first | rfl | (try dsimp; omega))))
      · rw [dif_neg c1, dif_neg c2, dif_neg c3, if_neg c1, if_neg c2, if_neg c3]
        refine ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, funext fun ρ => ?_, rfl⟩⟩
        by_cases hlast : k.1 + 1 < rp.perim
        · have hm := hnext hlast
          fin_cases ρ <;> (apply Fin.ext; simp [stepSite, rectVertAt, c1, c2, c3, hm]; try (split_ifs <;> (first | rfl | (try dsimp; unfold RectParams.perim at hlast; omega))))
        · have hm : (rectNextIdx rp k).1 = 0 := by
            change (k.1 + 1) % rp.perim = 0; rw [show k.1 + 1 = rp.perim by unfold RectParams.perim at *; omega, Nat.mod_self]
          fin_cases ρ <;> (apply Fin.ext; simp [stepSite, rectVertAt, c1, c2, c3, hm, show 0 < rp.R from hR]; try (unfold RectParams.perim at hlast; omega))

/-- Exact Grassmann operator after Haar-integrating one bare boundary link `k`. -/
def bareStepG (rp : RectParams L) (k : Fin rp.perim) (c₁ c₂ : Fin N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  ((1 : ℂ) / (N : ℂ)) • (-(κ : ℂ)) •
    ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
      stepSpinMat (revDir (rectDirAt rp k)) α β •
        (qBar (rectVertAt rp (rectNextIdx rp k)) f α c₂ * qPsi (rectVertAt rp k) f β c₁)

lemma isEven_bareStepG (rp : RectParams L) (k : Fin rp.perim) (c₁ c₂ : Fin N) (κ : ℝ) :
    IsEven (bareStepG (Nf := Nf) rp k c₁ c₂ κ) :=
  ((IsEven.sum fun _ _ => IsEven.sum fun _ _ => IsEven.sum fun _ _ =>
    (isEven_psiBar_mul_psi _ _).smul _).smul _).smul _

private lemma integral_finsetSum_suN {ι : Type*} (s : Finset ι) (F : ι → CompactSU N → ℂ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    (∫ u : CompactSU N, ∑ i ∈ s, F i u ∂(suNHaarMeasure N)) =
      ∑ i ∈ s, ∫ u : CompactSU N, F i u ∂(suNHaarMeasure N) :=
  integral_finsetSum s fun i hi => (hF i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact single-link Haar integration of `(orientedLinkMat u ori_k) c₁ c₂ * bareOppG rp k u κ`. -/
theorem bareLinkInt_eq (hN : 2 ≤ N) (rp : RectParams L) (k : Fin rp.perim) (c₁ c₂ : Fin N) (κ : ℝ) :
    (fun S => ∫ u : CompactSU N,
      (if (rectOrientedLinkAt rp k).2 then u.1 c₁ c₂ else u⁻¹.1 c₁ c₂) * bareOppG (Nf := Nf) rp k u κ S
      ∂(suNHaarMeasure N)) = bareStepG (Nf := Nf) rp k c₁ c₂ κ := by
  have hgeom := rectLinkAt_geom rp k
  ext S; unfold bareOppG bareStepG
  cases hori : (rectOrientedLinkAt rp k).2
  · rcases hgeom.2 hori with ⟨_, hv1, hv2, hrev⟩
    simp only [Bool.false_eq_true, ↓reduceIte, fwdHopG, Grassmann.sum_apply, Grassmann.smul_apply]
    simp_rw [Finset.mul_sum]
    have hc : ∀ f α β a b, Continuous fun u : CompactSU N => u⁻¹.1 c₁ c₂ *
        (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β * u.1 a b *
          (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S) :=
      fun _ _ _ a b => ((continuous_suN_entry N c₁ c₂).comp continuous_inv).mul
        ((continuous_const.mul (continuous_suN_entry N a b)).mul continuous_const)
    rw [integral_finsetSum_suN _ _ fun f _ => continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum_suN _ _ fun α _ => continuous_finsetSum _ fun β _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum_suN _ _ fun β _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_finsetSum_suN _ _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    have hterm : ∀ a : Fin N, (∫ u : CompactSU N, ∑ b : Fin N, u⁻¹.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β * u.1 a b *
        (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S) ∂(suNHaarMeasure N)) =
        if a = c₂ then ((1 : ℂ) / (N : ℂ)) * (-(κ : ℂ) * (stepSpinMat (revDir (rectDirAt rp k)) α β *
          (qBar (rectVertAt rp (rectNextIdx rp k)) f α c₂ * qPsi (rectVertAt rp k) f β c₁) S)) else 0 := fun a => by
      rw [integral_finsetSum_suN _ _ fun b _ => hc f α β a b]
      have hb : ∀ b : Fin N, (∫ u : CompactSU N, u⁻¹.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β * u.1 a b *
          (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S) ∂(suNHaarMeasure N)) =
          (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β *
            (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S) *
            (if a = c₂ ∧ b = c₁ then (1 : ℂ) / (N : ℂ) else 0) := fun b => by
        rw [show (fun u : CompactSU N => u⁻¹.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β * u.1 a b *
            (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S)) =
            fun u => (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, false) α β *
              (qBar (rectLinkAt rp k).2.1 f α a * qPsi (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f β b) S) *
              (u.1 a b * u⁻¹.1 c₁ c₂) from funext fun _ => by ring,
          integral_const_mul, suNHaar_entry_mul_inv_entry hN a b c₁ c₂]
      simp_rw [hb]
      by_cases ha : a = c₂
      · subst ha; rw [if_pos rfl, Finset.sum_eq_single c₁ (fun b _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos ⟨rfl, rfl⟩, hv2, hv1, hrev]; ring
      · rw [if_neg ha]; exact Finset.sum_eq_zero fun b _ => by simp [ha]
    simp_rw [hterm]; simp
  · rcases hgeom.1 hori with ⟨_, hv1, hv2, hrev⟩
    simp only [↓reduceIte, bwdHopG, Grassmann.sum_apply, Grassmann.smul_apply]
    simp_rw [Finset.mul_sum]
    have hc : ∀ f α β a b, Continuous fun u : CompactSU N => u.1 c₁ c₂ *
        (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β * (star u.1) a b *
          (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S) :=
      fun _ _ _ a b => (continuous_suN_entry N c₁ c₂).mul
        ((continuous_const.mul (continuous_suN_entry N b a).star).mul continuous_const)
    rw [integral_finsetSum_suN _ _ fun f _ => continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum_suN _ _ fun α _ => continuous_finsetSum _ fun β _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum_suN _ _ fun β _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_finsetSum_suN _ _ fun a _ => continuous_finsetSum _ fun b _ => hc f α β a b]
    have hterm : ∀ a : Fin N, (∫ u : CompactSU N, ∑ b : Fin N, u.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β * (star u.1) a b *
        (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S) ∂(suNHaarMeasure N)) =
        if a = c₂ then ((1 : ℂ) / (N : ℂ)) * (-(κ : ℂ) * (stepSpinMat (revDir (rectDirAt rp k)) α β *
          (qBar (rectVertAt rp (rectNextIdx rp k)) f α c₂ * qPsi (rectVertAt rp k) f β c₁) S)) else 0 := fun a => by
      rw [integral_finsetSum_suN _ _ fun b _ => hc f α β a b]
      have hb : ∀ b : Fin N, (∫ u : CompactSU N, u.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β * (star u.1) a b *
          (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S) ∂(suNHaarMeasure N)) =
          (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β *
            (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S) *
            (if c₁ = b ∧ c₂ = a then (1 : ℂ) / (N : ℂ) else 0) := fun b => by
        rw [show (fun u : CompactSU N => u.1 c₁ c₂ * (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β * (star u.1) a b *
            (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S)) =
            fun u => (-(κ : ℂ) * stepSpinMat ((rectLinkAt rp k).1, true) α β *
              (qBar (stepSite (rectLinkAt rp k).2.1 (rectLinkAt rp k).1 (rectLinkAt rp k).2.2) f α a * qPsi (rectLinkAt rp k).2.1 f β b) S) *
              (u.1 c₁ c₂ * u⁻¹.1 a b) from funext fun u => by
                have hst : (star u.1) a b = u⁻¹.1 a b := rfl
                rw [hst]; ring,
          integral_const_mul, suNHaar_entry_mul_inv_entry hN c₁ c₂ a b]
      simp_rw [hb]
      by_cases ha : a = c₂
      · subst ha; rw [if_pos rfl, Finset.sum_eq_single c₁ (fun b _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos ⟨rfl, rfl⟩, hv2, hv1, hrev]; ring
      · rw [if_neg ha]; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    simp_rw [hterm]; simp

/-- Reverse-ordered spinor matrix product along bare arc `[a, a+len)`. -/
def bareArcSpin (rp : RectParams L) (a : ℕ) : ℕ → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => 1
  | len + 1 => stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + len)))) * bareArcSpin rp a len

/-- Grassmann operator of a bare arc `[a, a+len)` (`1 ≤ len ≤ rp.perim`). -/
def bareArcG (rp : RectParams L) (a len : ℕ) (c₁ c₂ : Fin N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  ((1 : ℂ) / (N : ℂ)) • (-(κ : ℂ) ^ len) •
    ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
      bareArcSpin rp a len α β •
        (qBar (rectVertAt rp (rectIdx rp (a + len))) f α c₂ * qPsi (rectVertAt rp (rectIdx rp a)) f β c₁)

lemma bareArcG_one (rp : RectParams L) (a : ℕ) (c₁ c₂ : Fin N) (κ : ℝ) :
    bareArcG (Nf := Nf) rp a 1 c₁ c₂ κ = bareStepG rp (rectIdx rp a) c₁ c₂ κ := by
  simp [bareArcG, bareStepG, bareArcSpin, rectNextIdx_rectIdx]

private lemma spin_bilinear_contract_gen {G : Type*} [AddCommMonoid G] [Module ℂ G]
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ) (B : Fin Nf → Fin 4 → Fin 4 → G) :
    (∑ f₁ : Fin Nf, ∑ α₁ : Fin 4, ∑ γ : Fin 4, ∑ f₂ : Fin Nf, ∑ δ : Fin 4, ∑ β₂ : Fin 4,
      (M₁ α₁ γ * M₂ δ β₂ * -(if f₁ = f₂ ∧ γ = δ then (1 : ℂ) else 0)) • B f₁ α₁ β₂) =
    (-1 : ℂ) • ∑ f₁ : Fin Nf, ∑ α₁ : Fin 4, ∑ β₂ : Fin 4, (M₁ * M₂) α₁ β₂ • B f₁ α₁ β₂ := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α₁ _ => ?_
  have hcoll : ∀ γ : Fin 4,
      (∑ f₂ : Fin Nf, ∑ δ : Fin 4, ∑ β₂ : Fin 4, (M₁ α₁ γ * M₂ δ β₂ * -(if f₁ = f₂ ∧ γ = δ then (1 : ℂ) else 0)) • B f₁ α₁ β₂) =
      ∑ β₂ : Fin 4, (-(M₁ α₁ γ * M₂ γ β₂)) • B f₁ α₁ β₂ := fun γ => by
    rw [Finset.sum_eq_single f₁ (fun f₂ _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
        (fun hm => absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single γ (fun δ _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
        (fun hm => absurd (Finset.mem_univ _) hm)]
    exact Finset.sum_congr rfl fun _ _ => by simp
  trans ∑ γ : Fin 4, ∑ β₂ : Fin 4, (-(M₁ α₁ γ * M₂ γ β₂)) • B f₁ α₁ β₂
  · exact Finset.sum_congr rfl fun γ _ => hcoll γ
  · rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β₂ _ => ?_
    rw [← Finset.sum_smul, smul_smul]; congr 1
    simp [Matrix.mul_apply]

/-- **Exact Bare-Arc Concatenation Step:**
Contracting vertex `v_{a+len}` and summing over internal color `c_mid` extends `bareArcG rp a len`
by one bare step `bareStepG rp (a + len)` into `bareArcG rp a (len + 1)`. -/
theorem bareArcG_step (hN : 1 ≤ N) (rp : RectParams L) {a len : ℕ} (h1 : 1 ≤ len) (h2 : len + 1 ≤ rp.perim)
    (c₁ c₂ : Fin N) (κ : ℝ) :
    ∑ c_mid : Fin N, berezinOn {rectVertAt rp (rectIdx rp (a + len))}
      (gExp (massAt (Nf := Nf) (N := N) (rectVertAt rp (rectIdx rp (a + len)))) *
        (bareStepG (Nf := Nf) rp (rectIdx rp (a + len)) c_mid c₂ κ *
         bareArcG (Nf := Nf) rp a len c₁ c_mid κ)) =
      bareArcG (Nf := Nf) rp a (len + 1) c₁ c₂ κ := by
  let vm := rectVertAt rp (rectIdx rp (a + len))
  let vstart := rectVertAt rp (rectIdx rp a)
  let vend := rectVertAt rp (rectIdx rp (a + len + 1))
  have hne_start : vstart ≠ vm := fun h => by
    have hinj := congrArg Fin.val (rectVertAt_injective rp h)
    simp only [rectIdx] at hinj
    have hlt := Nat.mod_lt a rp.perim_pos
    have hmod : (a + len) % rp.perim = (a % rp.perim + len) % rp.perim := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : len < rp.perim)]
    rw [hmod] at hinj
    by_cases hw : a % rp.perim + len < rp.perim
    · rw [Nat.mod_eq_of_lt hw] at hinj; omega
    · rw [Nat.mod_eq_sub_mod (show rp.perim ≤ a % rp.perim + len by omega),
        Nat.mod_eq_of_lt (show a % rp.perim + len - rp.perim < rp.perim by omega)] at hinj; omega
  have hne_end : vend ≠ vm := fun h => by
    have hinj := congrArg Fin.val (rectVertAt_injective rp h)
    simp only [rectIdx] at hinj
    have hP4 : 4 ≤ rp.perim := by have := rp.hR1; have := rp.hT1; unfold RectParams.perim; omega
    have hlt := Nat.mod_lt (a + len) rp.perim_pos
    have hmod : (a + len + 1) % rp.perim = ((a + len) % rp.perim + 1) % rp.perim := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < rp.perim)]
    rw [hmod] at hinj
    by_cases hw : (a + len) % rp.perim + 1 < rp.perim
    · rw [Nat.mod_eq_of_lt hw] at hinj; omega
    · rw [Nat.mod_eq_sub_mod (show rp.perim ≤ (a + len) % rp.perim + 1 by omega),
        Nat.mod_eq_of_lt (show (a + len) % rp.perim + 1 - rp.perim < rp.perim by omega)] at hinj; omega
  have hterm : ∀ c_mid : Fin N,
      berezinOn {vm} (gExp (massAt (Nf := Nf) (N := N) vm) *
        (bareStepG (Nf := Nf) rp (rectIdx rp (a + len)) c_mid c₂ κ *
         bareArcG (Nf := Nf) rp a len c₁ c_mid κ)) =
      (((1 : ℂ) / (N : ℂ)) ^ 2 * (-(κ : ℂ) ^ (len + 1))) •
        ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
          bareArcSpin rp a (len + 1) α β • (qBar vend f α c₂ * qPsi vstart f β c₁) := fun c_mid => by
    have hpull : ∀ f₁ α₁ γ f₂ δ β₂,
        berezinOn {vm} (gExp (massAt (Nf := Nf) (N := N) vm) *
          ((qBar vend f₁ α₁ c₂ * qPsi vm f₁ γ c_mid) * (qBar vm f₂ δ c_mid * qPsi vstart f₂ β₂ c₁))) =
        -(if f₁ = f₂ ∧ γ = δ then (1 : ℂ) else 0) • (qBar vend f₁ α₁ c₂ * qPsi vstart f₁ β₂ c₁) := fun f₁ α₁ γ f₂ δ β₂ => by
      have hoff1 : SupportedOff {vm} (qBar (Nf := Nf) (N := N) vend f₁ α₁ c₂) :=
        supportedOff_of_supportedOn_disjoint (supportedOn_qBar (Finset.mem_singleton_self _) _ _ _)
          (Finset.disjoint_singleton.mpr hne_end)
      have hoff2 : SupportedOff {vm} (qPsi (Nf := Nf) (N := N) vstart f₂ β₂ c₁) :=
        supportedOff_of_supportedOn_disjoint (supportedOn_qPsi (Finset.mem_singleton_self _) _ _ _)
          (Finset.disjoint_singleton.mpr hne_start)
      have hassoc : gExp (massAt (Nf := Nf) (N := N) vm) *
          ((qBar vend f₁ α₁ c₂ * qPsi vm f₁ γ c_mid) * (qBar vm f₂ δ c_mid * qPsi vstart f₂ β₂ c₁)) =
          qBar vend f₁ α₁ c₂ * (gExp (massAt vm) * (qPsi vm f₁ γ c_mid * qBar vm f₂ δ c_mid)) * qPsi vstart f₂ β₂ c₁ := by
        have hcm := (isEven_gExp (isEven_massAt (Nf := Nf) (N := N) vm)).mul_comm (qBar vend f₁ α₁ c₂)
        calc gExp (massAt vm) * ((qBar vend f₁ α₁ c₂ * qPsi vm f₁ γ c_mid) * (qBar vm f₂ δ c_mid * qPsi vstart f₂ β₂ c₁))
            = (gExp (massAt vm) * qBar vend f₁ α₁ c₂) * ((qPsi vm f₁ γ c_mid * qBar vm f₂ δ c_mid) * qPsi vstart f₂ β₂ c₁) := by simp only [mul_assoc]
          _ = (qBar vend f₁ α₁ c₂ * gExp (massAt vm)) * ((qPsi vm f₁ γ c_mid * qBar vm f₂ δ c_mid) * qPsi vstart f₂ β₂ c₁) := by rw [hcm]
          _ = qBar vend f₁ α₁ c₂ * (gExp (massAt vm) * (qPsi vm f₁ γ c_mid * qBar vm f₂ δ c_mid)) * qPsi vstart f₂ β₂ c₁ := by simp only [mul_assoc]
      rw [hassoc, berezinOn_supportedOff_mul_right hoff2, berezinOn_supportedOff_mul_left hoff1,
        berezinOn_massAt_qPsi_qBar]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, and_true]
      by_cases hf : f₁ = f₂
      · subst hf; rfl
      · simp [hf]
    unfold bareStepG bareArcG
    simp only [rectNextIdx_rectIdx, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, berezinOn_smul, smul_smul]
    rw [show ((1 : ℂ) / (N : ℂ) * -(κ : ℂ) ^ len * ((1 : ℂ) / (N : ℂ) * -(κ : ℂ))) =
        ((1 : ℂ) / (N : ℂ)) ^ 2 * ((κ : ℂ) ^ (len + 1)) by rw [pow_succ]; ring]
    have hinner : berezinOn {vm} (gExp (massAt (Nf := Nf) (N := N) vm) *
        ((∑ f₁ : Fin Nf, ∑ α₁ : Fin 4, ∑ γ : Fin 4,
            stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + len)))) α₁ γ • (qBar vend f₁ α₁ c₂ * qPsi vm f₁ γ c_mid)) *
         (∑ f₂ : Fin Nf, ∑ δ : Fin 4, ∑ β₂ : Fin 4,
            bareArcSpin rp a len δ β₂ • (qBar vm f₂ δ c_mid * qPsi vstart f₂ β₂ c₁)))) =
        (-1 : ℂ) • ∑ f₁ : Fin Nf, ∑ α₁ : Fin 4, ∑ β₂ : Fin 4,
          bareArcSpin rp a (len + 1) α₁ β₂ • (qBar vend f₁ α₁ c₂ * qPsi vstart f₁ β₂ c₁) := by
      simp only [Finset.sum_mul]; simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        berezinOn_sum, berezinOn_smul, Finset.smul_sum, smul_smul]
      trans ∑ f₁ : Fin Nf, ∑ α₁ : Fin 4, ∑ γ : Fin 4, ∑ f₂ : Fin Nf, ∑ δ : Fin 4, ∑ β₂ : Fin 4,
          (stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + len)))) α₁ γ * bareArcSpin rp a len δ β₂ *
            -(if f₁ = f₂ ∧ γ = δ then (1 : ℂ) else 0)) • (qBar vend f₁ α₁ c₂ * qPsi vstart f₁ β₂ c₁)
      · refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun α₁ _ =>
          Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun f₂ _ =>
          Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun β₂ _ => ?_
        rw [hpull, smul_smul]; congr 1; ring
      · simpa only [Finset.smul_sum, smul_smul, bareArcSpin] using spin_bilinear_contract_gen (stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + len)))))
          (bareArcSpin rp a len) (fun f₁ α₁ β₂ => qBar vend f₁ α₁ c₂ * qPsi vstart f₁ β₂ c₁)
    rw [hinner, smul_smul]; congr 1; ring
  trans ∑ _c_mid : Fin N, (((1 : ℂ) / (N : ℂ)) ^ 2 * (-(κ : ℂ) ^ (len + 1))) •
      ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, bareArcSpin rp a (len + 1) α β • (qBar vend f α c₂ * qPsi vstart f β c₁)
  · exact Finset.sum_congr rfl fun c_mid _ => hterm c_mid
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    unfold bareArcG; rw [smul_smul]
    congr 1; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]

/-- Exact trace of the full closed rectangular spin product `bareArcSpin rp 0 rp.perim = - 2 ^ (P - 1)`. -/
theorem trace_bareArcSpin_full (rp : RectParams L) :
    (bareArcSpin rp 0 rp.perim).trace = -((2 : ℂ) ^ (rp.perim - 1)) := by
  have hR := rp.hR1; have hT := rp.hT1
  have hseg : ∀ (start len : ℕ) (d : DirStep),
      (∀ j < len, revDir (rectDirAt rp (rectIdx rp (start + j))) = d) →
      bareArcSpin rp 0 (start + len) = stepSpinMat d ^ len * bareArcSpin rp 0 start := fun start len d hd => by
    induction len with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, bareArcSpin, zero_add, hd k (Nat.lt_succ_self k),
        ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)), pow_succ', Matrix.mul_assoc]
  have hside0 : bareArcSpin rp 0 rp.R = stepSpinMat (0, true) ^ rp.R := by
    have h := hseg 0 rp.R (0, true) fun j hj => by
      simp [rectIdx, Nat.mod_eq_of_lt (show j < rp.perim by unfold RectParams.perim; omega), rectDirAt, hj, revDir]
    simpa [bareArcSpin] using h
  have hside1 : bareArcSpin rp 0 (rp.R + rp.T) = stepSpinMat (3, true) ^ rp.T * bareArcSpin rp 0 rp.R :=
    hseg rp.R rp.T (3, true) fun j hj => by
      have hlt : rp.R + j < rp.perim := by unfold RectParams.perim; omega
      simp [rectIdx, Nat.mod_eq_of_lt hlt, rectDirAt, show ¬ (rp.R + j < rp.R) by omega, show rp.R + j < rp.R + rp.T by omega, revDir]
  have hside2 : bareArcSpin rp 0 (2 * rp.R + rp.T) = stepSpinMat (0, false) ^ rp.R * bareArcSpin rp 0 (rp.R + rp.T) := by
    have h := hseg (rp.R + rp.T) rp.R (0, false) fun j hj => by
      have hlt : rp.R + rp.T + j < rp.perim := by unfold RectParams.perim; omega
      simp [rectIdx, Nat.mod_eq_of_lt hlt, rectDirAt, show ¬ (rp.R + rp.T + j < rp.R) by omega,
        show ¬ (rp.R + rp.T + j < rp.R + rp.T) by omega, show rp.R + rp.T + j < 2 * rp.R + rp.T by omega, revDir]
    rwa [show rp.R + rp.T + rp.R = 2 * rp.R + rp.T by omega] at h
  have hside3 : bareArcSpin rp 0 rp.perim = stepSpinMat (3, false) ^ rp.T * bareArcSpin rp 0 (2 * rp.R + rp.T) := by
    have h := hseg (2 * rp.R + rp.T) rp.T (3, false) fun j hj => by
      have hlt : 2 * rp.R + rp.T + j < rp.perim := by unfold RectParams.perim; omega
      simp [rectIdx, Nat.mod_eq_of_lt hlt, rectDirAt, show ¬ (2 * rp.R + rp.T + j < rp.R) by omega,
        show ¬ (2 * rp.R + rp.T + j < rp.R + rp.T) by omega, show ¬ (2 * rp.R + rp.T + j < 2 * rp.R + rp.T) by omega, revDir]
    rwa [show 2 * rp.R + rp.T + rp.T = rp.perim by unfold RectParams.perim; omega] at h
  rw [hside3, hside2, hside1, hside0]
  rw [show rp.R = (rp.R - 1) + 1 by omega, show rp.T = (rp.T - 1) + 1 by omega]
  rw [stepSpinMat_pow_dir 3 false (rp.T - 1), stepSpinMat_pow_dir 0 false (rp.R - 1),
    stepSpinMat_pow_dir 3 true (rp.T - 1), stepSpinMat_pow_dir 0 true (rp.R - 1)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr : (stepSpinMat (3, false) * (stepSpinMat (0, false) * (stepSpinMat (3, true) * stepSpinMat (0, true)))).trace = -8 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, stepSpinMat, γE, Fin.sum_univ_four]
    ring_nf; simp [Complex.I_sq]
  rw [htr]
  have hexp : (rp.T - 1) + (rp.R - 1) + (rp.T - 1) + (rp.R - 1) + 3 = rp.perim - 1 := by
    unfold RectParams.perim; omega
  have hpow : (2 : ℂ) ^ (rp.R - 1) * (2 : ℂ) ^ (rp.T - 1) * (2 : ℂ) ^ (rp.R - 1) * (2 : ℂ) ^ (rp.T - 1) * -8 =
      -((2 : ℂ) ^ ((rp.T - 1) + (rp.R - 1) + (rp.T - 1) + (rp.R - 1) + 3)) := by
    simp only [pow_add]; ring
  rw [hpow, hexp]

/-- Exact leading bare-ring value `I₀ = (Nf / (2 * N)) * (2 * κ) ^ P`. -/
def bareRingVal (N Nf : ℕ) (P : ℕ) (κ : ℝ) : ℝ :=
  ((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ P

lemma bareRingVal_pos {N Nf P : ℕ} {κ : ℝ} (hN : 1 ≤ N) (hNf : 1 ≤ Nf) (hκ : 0 < κ) :
    0 < bareRingVal N Nf P κ := by
  unfold bareRingVal; positivity

/-- Closing `bareArcG rp 0 rp.perim c₀ c₀ κ` at `v₀` yields the exact positive leading value `bareRingVal`. -/
theorem bareRing_close_eq (hN : 1 ≤ N) (rp : RectParams L) (κ : ℝ) :
    ((1 : ℂ) / (N : ℂ)) • ∑ c₀ : Fin N,
      berezinOn {rectVertAt rp (rectIdx rp 0)}
        (gExp (massAt (Nf := Nf) (N := N) (rectVertAt rp (rectIdx rp 0))) *
          bareArcG (Nf := Nf) rp 0 rp.perim c₀ c₀ κ) =
      ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) • 1 := by
  have hvP : rectIdx rp (0 + rp.perim) = rectIdx rp 0 := Fin.ext (by simp [rectIdx])
  have hterm : ∀ c₀ : Fin N,
      berezinOn {rectVertAt rp (rectIdx rp 0)}
        (gExp (massAt (Nf := Nf) (N := N) (rectVertAt rp (rectIdx rp 0))) *
          bareArcG (Nf := Nf) rp 0 rp.perim c₀ c₀ κ) =
      (((1 : ℂ) / (N : ℂ)) * (-(κ : ℂ) ^ rp.perim) * (Nf : ℂ) * (bareArcSpin rp 0 rp.perim).trace) • 1 := fun c₀ => by
    unfold bareArcG
    simp only [hvP, Algebra.mul_smul_comm, berezinOn_smul, Finset.mul_sum, berezinOn_sum, smul_smul]
    have hpull : (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
        bareArcSpin rp 0 rp.perim α β • berezinOn {rectVertAt rp (rectIdx rp 0)}
          (gExp (massAt (Nf := Nf) (N := N) (rectVertAt rp (rectIdx rp 0))) *
            (qBar (rectVertAt rp (rectIdx rp 0)) f α c₀ * qPsi (rectVertAt rp (rectIdx rp 0)) f β c₀))) =
        ((Nf : ℂ) * (bareArcSpin rp 0 rp.perim).trace) • 1 := by
      simp_rw [berezinOn_massAt_qBar_qPsi, smul_smul]
      trans (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
          bareArcSpin rp 0 rp.perim α β * if True ∧ α = β ∧ True then (1 : ℂ) else 0) • (1 : Grassmann (2 * nQ L Nf N))
      · rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_smul]
      · congr 1; simp only [Matrix.trace, Matrix.diag, true_and, and_true]
        trans ∑ _f : Fin Nf, ∑ α : Fin 4, bareArcSpin rp 0 rp.perim α α
        · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single α (fun β _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        · simp [Finset.sum_const]
    rw [hpull, smul_smul]; congr 1; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    trace_bareArcSpin_full]
  congr 1; unfold bareRingVal
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP1 : 1 ≤ rp.perim := rp.perim_pos
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (rp.perim - 1) = (2 : ℂ) ^ rp.perim := by
    rw [← pow_succ', Nat.sub_add_cancel hP1]
  push_cast; rw [mul_pow, ← h2pow]; field_simp [hN0]

end BareArcAndRing

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
