/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterFactor

/-!
# Uniform Bulk & Super-Polymer Activity Bounds (`N ≥ 3`, All `N_f ≥ 1`)

Establishes volume-uniform and loop-size-uniform (`∀ L, R, T`) exponential activity bounds for
both the denominator bulk polymers `zBulk` and the numerator non-crossing super-polymers `zSuper`:

1. **Bulk Activity Bound (`bulkEps`, `abs_zBulk_le`):**
   `|zBulk N Nf β κ γ| ≤ (bulkEps N Nf β κ)^|γ|` for `e^{2β} - 1 ≤ 1/4`, `4 h ≤ 1/2`.
2. **Bare-Arc, Haar-Integral & `G_refl`-Orbit Incidence Bounds (`grassmannL1Norm_bareArcG_le`,
   `gIntCfg_remLink_norm_le`, `card_touchIdx_le`, `card_plaqAtomLinks_rect_le`):**
   Proves `‖bareArcG rp a len‖_1 ≤ (16 Nf / N) (2 κ)^len`, `O(κ²)` Haar remainder bound for
   `N ≥ 3`, and `G_refl`-invariance incidence counts `≤ 4` per plaquette orbit and `≤ 2` per
   link orbit.
3. **Super-Polymer Activity Bound (`superEps`, `abs_zSuper_le`):**
   Splits the rectangle cycle at `touchIdx rp S`, contracting every untouched bare segment via
   `bareArc_contraction_eq` and every `K_rem` link via `gIntCfg_remLink_norm_le`, yielding
   `|zSuper rp N Nf β κ S| ≤ (superEps N Nf β κ)^|S|` uniformly for all `S ∈ SuperBox rp`.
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

section UniformActivityBounds
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-! ### 1. Bulk Polymer Activity Bound -/

/-- Atomic bulk decay parameter `max (8 (e^{2β} - 1)) (8 * hopL1Bound N Nf κ)`. -/
def bulkEps (N Nf : ℕ) (β κ : ℝ) : ℝ :=
  max (8 * (Real.exp (2 * β) - 1)) (8 * hopL1Bound N Nf κ)

lemma bulkEps_nonneg {β : ℝ} (_hβ : 0 ≤ β) (N Nf : ℕ) (κ : ℝ) : 0 ≤ bulkEps N Nf β κ :=
  le_trans (mul_nonneg (by norm_num) (hopL1Bound_nonneg N Nf κ)) (le_max_right _ _)

lemma grassmannL1Norm_bulkAtomWeightE_le {β κ : ℝ} (hβ : 0 ≤ β) (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4)
    (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2) {a : OrbitAtom L} (ha : a ∈ allOrbitAtoms L) (U : Config4D N L) :
    grassmannL1Norm (bulkAtomWeightE (Nf := Nf) a U β κ).1 ≤ bulkEps N Nf β κ := by
  cases a with
  | inl o_p =>
    have ho : o_p ∈ allPlaqOrbits L := by
      rcases Finset.mem_union.mp ha with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨o', ho', h'⟩; exact Sum.inl.inj h' ▸ ho'
      · rcases Finset.mem_map.mp h2 with ⟨_, _, h'⟩; cases h'
    rcases Finset.mem_image.mp ho with ⟨p, _, rfl⟩
    rw [bulkAtomWeightE_inl_val, grassmannL1Norm_smul, grassmannL1Norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_plaqOrbitWeight_le hβ hβs (card_plaqOrbit_le_four p) U).trans (le_max_left _ _)
  | inr o_l =>
    have ho : o_l ∈ allLinkOrbits L := by
      rcases Finset.mem_union.mp ha with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
      · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
    rcases Finset.mem_image.mp ho with ⟨e, _, rfl⟩
    rw [bulkAtomWeightE_inr_val]
    exact (grassmannL1Norm_linkOrbitWeight_le (card_linkOrbit_le_four e) U hH).trans (le_max_right _ _)

lemma grassmannL1Norm_bulkWeightE_le {β κ : ℝ} (hβ : 0 ≤ β) (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4)
    (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2) {γ : Finset (OrbitAtom L)} (hγ : γ ⊆ allOrbitAtoms L) (U : Config4D N L) :
    grassmannL1Norm (bulkWeightE (Nf := Nf) γ U β κ).1 ≤ (bulkEps N Nf β κ) ^ γ.card := by
  classical
  induction γ using Finset.induction_on with
  | empty => simp [bulkWeightE, grassmannL1Norm_one]
  | insert a s ha ih =>
    rw [bulkWeightE, Finset.prod_insert ha, EvenGrassmann.val_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (grassmannL1Norm_mul_le _ _).trans
      (mul_le_mul (grassmannL1Norm_bulkAtomWeightE_le hβ hβs hH (hγ (Finset.mem_insert_self a s)) U)
        (ih fun x hx => hγ (Finset.mem_insert_of_mem hx)) (grassmannL1Norm_nonneg _) (bulkEps_nonneg hβ N Nf κ))

lemma grassmannL1Norm_gIntCfg_le {m : ℕ} {F : Config4D N L → Grassmann m}
    (hcont : ∀ S, Continuous fun U => F U S) {B : ℝ} (hB : ∀ U, grassmannL1Norm (F U) ≤ B) :
    grassmannL1Norm (gIntCfg N F) ≤ B := by
  unfold grassmannL1Norm gIntCfg
  have h1 : (∑ S : Finset (Fin m), ‖∫ U, F U S ∂(μConfig4D N L)‖) ≤
      ∑ S : Finset (Fin m), ∫ U, ‖F U S‖ ∂(μConfig4D N L) :=
    Finset.sum_le_sum fun S _ => norm_integral_le_integral_norm _
  have hint : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))), Integrable (fun U : Config4D N L => ‖F U S‖) (μConfig4D N L) :=
    fun S _ => (hcont S).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ hint] at h1
  exact h1.trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (integrable_const B) (Filter.Eventually.of_forall hB)).trans_eq (by simp))

lemma massAll_eq_sum_psiBar_mul_psi (L : Fin 4 → ℕ) (Nf N : ℕ) :
    massAll L Nf N = ∑ i : Fin (nQ L Nf N), psiBar i * psi i := by
  have h1 : (∑ q : QIdx L Nf N, psiBar (qcdEquiv L Nf N q) * psi (qcdEquiv L Nf N q)) =
      ∑ i : Fin (nQ L Nf N), psiBar i * psi i :=
    Fintype.sum_equiv (qcdEquiv L Nf N) _ _ fun _ => rfl
  rw [← h1]; unfold massAll massOn massAt qBar qPsi
  simp only [Fintype.sum_prod_type]

lemma norm_berezinInt_gExp_massAll_mul_le (a : Grassmann (2 * nQ L Nf N)) :
    ‖berezinInt (gExp (massAll L Nf N) * a)‖ ≤ grassmannL1Norm a := by
  rw [massAll_eq_sum_psiBar_mul_psi,
    (isEven_gExp (IsEven.sum fun _ _ => isEven_psiBar_mul_psi _ _)).mul_comm]
  exact norm_berezinInt_mul_gExp_mass_le a

/-- **Volume-Uniform Bulk Polymer Activity Bound:** `|zBulk γ| ≤ (bulkEps)^|γ|`. -/
theorem abs_zBulk_le {β κ : ℝ} (hβ : 0 ≤ β) (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4)
    (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2) {γ : Finset (OrbitAtom L)} (hγ : γ ⊆ allOrbitAtoms L) :
    |zBulk N Nf β κ γ| ≤ (bulkEps N Nf β κ) ^ γ.card := by
  refine (Complex.abs_re_le_norm (zBulkC N Nf β κ γ)).trans ?_
  rw [zBulkC, gIntCfg_const_mul _ _ (continuous_bulkWeightE γ β κ)]
  refine (norm_berezinInt_gExp_massAll_mul_le _).trans ?_
  have h1 : ∀ S, Continuous fun U : Config4D N L => (bulkWeightE (Nf := Nf) γ U β κ).1 S :=
    continuous_bulkWeightE γ β κ
  have h2 : ∀ U : Config4D N L, grassmannL1Norm (bulkWeightE (Nf := Nf) γ U β κ).1 ≤ (bulkEps N Nf β κ) ^ γ.card :=
    fun U => grassmannL1Norm_bulkWeightE_le hβ hβs hH hγ U
  exact (grassmannL1Norm_gIntCfg_le h1 h2)

/-! ### 2. Bare-Arc, Haar-Integral & `G_refl`-Orbit Incidence Bounds -/

lemma norm_bareArcSpin_entry_le (rp : RectParams L) (a : ℕ) :
    ∀ (len : ℕ) (α β : Fin 4), ‖bareArcSpin rp a len α β‖ ≤ (2 : ℝ) ^ len := by
  have hrow : ∀ (len : ℕ) (α : Fin 4), ∑ β : Fin 4, ‖bareArcSpin rp a len α β‖ ≤ (2 : ℝ) ^ len := by
    intro len; induction len with
    | zero => intro α; simp only [bareArcSpin, pow_zero]; rw [Finset.sum_eq_single α] <;> simp [Matrix.one_apply, eq_comm]
    | succ k ih =>
      intro α
      have h1 : ∑ γ : Fin 4, ‖stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) α γ‖ ≤ 2 := by
        rcases revDir (rectDirAt rp (rectIdx rp (a + k))) with ⟨μ, b⟩
        fin_cases μ <;> cases b <;> fin_cases α <;> simp [stepSpinMat, γE, Fin.sum_univ_four] <;> norm_num
      change ∑ β : Fin 4, ‖(stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) * bareArcSpin rp a k) α β‖ ≤ _
      calc ∑ β : Fin 4, ‖∑ γ : Fin 4, stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) α γ * bareArcSpin rp a k γ β‖
          ≤ ∑ β : Fin 4, ∑ γ : Fin 4, ‖stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) α γ‖ * ‖bareArcSpin rp a k γ β‖ :=
            Finset.sum_le_sum fun β _ => (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
        _ = ∑ γ : Fin 4, ‖stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) α γ‖ * ∑ β : Fin 4, ‖bareArcSpin rp a k γ β‖ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ γ : Fin 4, ‖stepSpinMat (revDir (rectDirAt rp (rectIdx rp (a + k)))) α γ‖ * (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (ih γ) (norm_nonneg _)
        _ ≤ 2 * (2 : ℝ) ^ k := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (k + 1) := by ring
  intro len α β
  exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ β)).trans (hrow len α)

lemma grassmannL1Norm_bareArcG_le (hN : 1 ≤ N) (rp : RectParams L) (a len : ℕ) (c₁ c₂ : Fin N)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    grassmannL1Norm (bareArcG (Nf := Nf) rp a len c₁ c₂ κ) ≤ (16 * (Nf : ℝ) / (N : ℝ)) * (2 * κ) ^ len := by
  unfold bareArcG
  rw [grassmannL1Norm_smul, grassmannL1Norm_smul, norm_div, norm_one, Complex.norm_natCast,
    norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
  have hsum : grassmannL1Norm (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
      bareArcSpin rp a len α β • (qBar (rectVertAt rp (rectIdx rp (a + len))) f α c₂ *
        qPsi (rectVertAt rp (rectIdx rp a)) f β c₁)) ≤ 16 * (Nf : ℝ) * (2 : ℝ) ^ len := by
    refine (grassmannL1Norm_sum_le _ _).trans ?_
    calc ∑ _f : Fin Nf, grassmannL1Norm _
        ≤ ∑ _f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, (2 : ℝ) ^ len := Finset.sum_le_sum fun f _ =>
          (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
            (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => by
              rw [grassmannL1Norm_smul]
              have hg : grassmannL1Norm (qBar (rectVertAt rp (rectIdx rp (a + len))) f α c₂ *
                  qPsi (rectVertAt rp (rectIdx rp a)) f β c₁) ≤ 1 := by
                refine (grassmannL1Norm_mul_le _ _).trans ?_
                have h1 : grassmannL1Norm (qBar (rectVertAt rp (rectIdx rp (a + len))) f α c₂) = 1 := by
                  unfold qBar psiBar; exact grassmannL1Norm_gen _
                have h2 : grassmannL1Norm (qPsi (rectVertAt rp (rectIdx rp a)) f β c₁) = 1 := by
                  unfold qPsi psi; exact grassmannL1Norm_gen _
                rw [h1, h2, mul_one]
              exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (by rw [mul_one]; exact norm_bareArcSpin_entry_le rp a len α β)))
      _ = 16 * (Nf : ℝ) * (2 : ℝ) ^ len := by simp [Finset.sum_const]; ring
  calc (1 / (N : ℝ)) * (κ ^ len * grassmannL1Norm _)
      ≤ (1 / (N : ℝ)) * (κ ^ len * (16 * (Nf : ℝ) * (2 : ℝ) ^ len)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (pow_nonneg hκ _)) (by positivity)
    _ = (16 * (Nf : ℝ) / (N : ℝ)) * (2 * κ) ^ len := by rw [mul_pow]; ring

lemma gIntCfg_remLink_norm_le (hN : 3 ≤ N) {κ : ℝ} (hH : hopL1Bound N Nf κ ≤ 1 / 2)
    (rp : RectParams L) (k : Fin rp.perim) (c₁ c₂ : Fin N) :
    grassmannL1Norm (gIntCfg N fun U : Config4D N L =>
      orientedLinkMat U (rectOrientedLinkAt rp k) c₁ c₂ • remLoopG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) ≤
    2 * (hopL1Bound N Nf κ) ^ 2 := by
  have hcont : ∀ S, Continuous fun u : CompactSU N =>
      ((if (rectOrientedLinkAt rp k).2 then u.1 c₁ c₂ else u⁻¹.1 c₁ c₂) • remLoopG (Nf := Nf) rp k u κ) S := fun S => by
    simp only [Grassmann.smul_apply]
    refine Continuous.mul ?_ ?_
    · split_ifs
      · exact continuous_suN_entry N c₁ c₂
      · change Continuous fun u : CompactSU N => star (u.1 c₂ c₁); exact (continuous_suN_entry N c₂ c₁).star
    unfold remLoopG
    have hlink : ∀ A, Continuous fun u : CompactSU N => linkHoppingG (Nf := Nf) (rectLinkAt rp k) u κ A := fun A => by
      refine Continuous.add ?_ ?_
      · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
            (continuous_const.mul (continuous_suN_entry N a b)).mul continuous_const
      · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
            (continuous_const.mul (continuous_suN_entry N b a).star).mul continuous_const
    have hpow : ∀ n A, Continuous fun u : CompactSU N => (linkHoppingG (Nf := Nf) (rectLinkAt rp k) u κ ^ n) A := fun n => by
      induction n with
      | zero => intro _; exact continuous_const
      | succ m ih => intro A; simp only [pow_succ, mul_apply]; exact continuous_finsetSum _ fun B _ => (continuous_const.mul (ih B)).mul (hlink _)
    have hgexp : Continuous fun u : CompactSU N => gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) u κ) S := by
      unfold gExp; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun m _ => continuous_const.mul (hpow m S)
    have hbare : Continuous fun u : CompactSU N => bareOppG (Nf := Nf) rp k u κ S := by
      unfold bareOppG; split_ifs
      · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
            (continuous_const.mul (continuous_suN_entry N b a).star).mul continuous_const
      · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
            (continuous_const.mul (continuous_suN_entry N a b)).mul continuous_const
    exact hgexp.sub hbare
  have heq : (fun U : Config4D N L => orientedLinkMat U (rectOrientedLinkAt rp k) c₁ c₂ • remLoopG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
      fun U => (if (rectOrientedLinkAt rp k).2 then (U (rectLinkAt rp k)).1 c₁ c₂ else (U (rectLinkAt rp k))⁻¹.1 c₁ c₂) •
        remLoopG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ := funext fun U => by unfold orientedLinkMat rectLinkAt; split_ifs <;> rfl
  rw [heq, gIntCfg_single_link (N := N) (rectLinkAt rp k) _ hcont]
  exact grassmannL1Norm_integral_remLoopG_le hN rp k hH c₁ c₂

lemma card_plaqOrbit_rectLinks_le_four (rp : RectParams L) (p : Plaq4DZ L) :
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ atomLinks (Sum.inl (plaqOrbit p))).card ≤ 4 := by
  have hsub : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ atomLinks (Sum.inl (plaqOrbit p))).image (rectLinkAt rp) ⊆
      plaq4DEdges p := fun e he => by
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hk).2 with ⟨q, hq, heq⟩
    rcases Finset.mem_image.mp hq with ⟨g, _, rfl⟩
    rw [gActPlaq_edges, Finset.mem_image] at heq
    rcases heq with ⟨e₀, he₀, hg⟩
    have hfix := gActLink_rectLinkAt rp g k
    have hinv : e₀ = rectLinkAt rp k := by
      have := congrArg (gActLink g) hg; rw [← gActLink_mul] at this
      have hid : gActLink (Bool.xor g.1 g.1, Bool.xor g.2 g.2) e₀ = e₀ := by simp [gActLink]
      rw [hid, hfix] at this; exact this
    exact hinv ▸ he₀
  have hcard : (plaq4DEdges p).card ≤ 4 := by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    rw [SU2D4Coupled.plaq4DEdges_eq_four]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  rw [← Finset.card_image_of_injective _ (rectLinkAt_injective rp)]
  exact (Finset.card_le_card hsub).trans hcard

lemma card_plaqOrbit_rectVerts_le_four (rp : RectParams L) (p : Plaq4DZ L) :
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites (Sum.inl (plaqOrbit p))).card ≤ 4 := by
  have hsub : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites (Sum.inl (plaqOrbit p))).image (rectVertAt rp) ⊆
      (plaq4DEdges p).biUnion linkSites4D := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hk).2 with ⟨e, he, hve⟩
    rcases Finset.mem_biUnion.mp he with ⟨q, hq, heq⟩
    rcases Finset.mem_image.mp hq with ⟨g, _, rfl⟩
    rw [gActPlaq_edges, Finset.mem_image] at heq; rcases heq with ⟨e₀, he₀, rfl⟩
    rw [gActLink_linkSites4D, Finset.mem_image] at hve; rcases hve with ⟨v₀, hv₀, hg⟩
    have hinv : v₀ = rectVertAt rp k := by
      have := congrArg (gActSite g) hg; rw [← gActSite_mul] at this
      have hid : gActSite (Bool.xor g.1 g.1, Bool.xor g.2 g.2) v₀ = v₀ := by simp [gActSite]
      rw [hid, gActSite_rectVertAt rp g k] at this; exact this
    exact Finset.mem_biUnion.mpr ⟨e₀, he₀, hinv ▸ hv₀⟩
  rcases p with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
  have h4 : ((plaq4DEdges ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩).biUnion linkSites4D).card ≤ 4 := by
    let v4 : Finset (Site4D L) := {w, stepSite w μ hμ, stepSite w ν hν,
      stepSite (stepSite w μ hμ) ν (by simpa [stepSite, ne_of_gt hlt] using hν)}
    have hs : (plaq4DEdges ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩).biUnion linkSites4D ⊆ v4 := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        (simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hve; rcases hve with rfl | rfl)
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (funext fun ρ => ?_))))
        by_cases h1 : ρ = ν; (subst h1; apply Fin.ext; simp [stepSite, ne_of_gt hlt])
        by_cases h2 : ρ = μ; (subst h2; apply Fin.ext; simp [stepSite, ne_of_lt hlt])
        simp [stepSite, h1, h2]
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))))
  rw [← Finset.card_image_of_injective _ (rectVertAt_injective rp)]
  exact (Finset.card_le_card hsub).trans h4

lemma card_linkOrbit_rectVerts_le_two (rp : RectParams L) (e : Link4D L) :
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites (Sum.inr (linkOrbit e))).card ≤ 2 := by
  have hsub : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites (Sum.inr (linkOrbit e))).image (rectVertAt rp) ⊆
      linkSites4D e := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hk).2 with ⟨e', he', hve'⟩
    rcases Finset.mem_image.mp he' with ⟨g, _, rfl⟩
    rw [gActLink_linkSites4D, Finset.mem_image] at hve'; rcases hve' with ⟨v₀, hv₀, hg⟩
    have hinv : v₀ = rectVertAt rp k := by
      have := congrArg (gActSite g) hg; rw [← gActSite_mul] at this
      have hid : gActSite (Bool.xor g.1 g.1, Bool.xor g.2 g.2) v₀ = v₀ := by simp [gActSite]
      rw [hid, gActSite_rectVertAt rp g k] at this; exact this
    exact hinv ▸ hv₀
  rw [← Finset.card_image_of_injective _ (rectVertAt_injective rp)]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma card_plaqAtomLinks_rect_le (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ⊆ allOrbitAtoms L) :
    ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S).card ≤
      4 * (S.filter fun a => a.isLeft = true).card := by
  have hsub : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S) ⊆
      (S.filter fun a => a.isLeft = true).biUnion fun a =>
        (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ atomLinks a := fun k hk => by
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hk).2 with ⟨a, ha, hea⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea⟩⟩
  calc _ ≤ ((S.filter fun a => a.isLeft = true).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ S.filter (fun a => a.isLeft = true), ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ atomLinks a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S.filter (fun a => a.isLeft = true), 4 := Finset.sum_le_sum fun a ha => by
        cases a with
        | inl o_p =>
          have ho : o_p ∈ allPlaqOrbits L := by
            rcases Finset.mem_union.mp (hS (Finset.mem_filter.mp ha).1) with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨o', ho', h'⟩; exact Sum.inl.inj h' ▸ ho'
            · rcases Finset.mem_map.mp h2 with ⟨_, _, h'⟩; cases h'
          rcases Finset.mem_image.mp ho with ⟨p, _, rfl⟩
          exact card_plaqOrbit_rectLinks_le_four rp p
        | inr o_l => simp at ha
    _ = 4 * (S.filter fun a => a.isLeft = true).card := by simp [mul_comm]

lemma card_touchIdx_le (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ⊆ allOrbitAtoms L) :
    (touchIdx rp S).card ≤
      4 * (S.filter fun a => a.isLeft = true).card + 2 * (S.filter fun a => a.isLeft = false).card := by
  have heq_card : (touchIdx rp S).card =
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ polymerSites S).card := by
    refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h) (fun k hk => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  rw [heq_card]
  have hsub : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ polymerSites S) ⊆
      S.biUnion fun a => (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites a := fun k hk => by
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hk).2 with ⟨a, ha, hva⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩⟩
  have hpart : S = S.filter (fun a => a.isLeft = true) ∪ S.filter (fun a => a.isLeft = false) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]; cases a <;> simp
  have hdj : Disjoint (S.filter fun a => a.isLeft = true) (S.filter fun a => a.isLeft = false) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  calc _ ≤ (S.biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ S, ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ S.filter (fun a => a.isLeft = true), ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites a).card +
        ∑ a ∈ S.filter (fun a => a.isLeft = false), ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectVertAt rp k ∈ atomSites a).card := by
        conv_lhs => rw [hpart, Finset.sum_union hdj]
    _ ≤ (∑ _a ∈ S.filter (fun a => a.isLeft = true), 4) + (∑ _a ∈ S.filter (fun a => a.isLeft = false), 2) :=
        add_le_add
          (Finset.sum_le_sum fun a ha => by
            cases a with
            | inl o_p =>
              have ho : o_p ∈ allPlaqOrbits L := by
                rcases Finset.mem_union.mp (hS (Finset.mem_filter.mp ha).1) with h1 | h2
                · rcases Finset.mem_map.mp h1 with ⟨o', ho', h'⟩; exact Sum.inl.inj h' ▸ ho'
                · rcases Finset.mem_map.mp h2 with ⟨_, _, h'⟩; cases h'
              rcases Finset.mem_image.mp ho with ⟨p, _, rfl⟩
              exact card_plaqOrbit_rectVerts_le_four rp p
            | inr _ => simp at ha)
          (Finset.sum_le_sum fun a ha => by
            cases a with
            | inl _ => simp at ha
            | inr o_l =>
              have ho : o_l ∈ allLinkOrbits L := by
                rcases Finset.mem_union.mp (hS (Finset.mem_filter.mp ha).1) with h1 | h2
                · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
                · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
              rcases Finset.mem_image.mp ho with ⟨e, _, rfl⟩
              exact card_linkOrbit_rectVerts_le_two rp e)
    _ = 4 * (S.filter fun a => a.isLeft = true).card + 2 * (S.filter fun a => a.isLeft = false).card := by simp [mul_comm]

/-! ### 3. Uniform Super-Polymer Activity Bound -/

/-- Uniform super-polymer decay base for `N ≥ 3`, `N_f ≥ 1`. -/
def superEps (N Nf : ℕ) (β κ : ℝ) : ℝ :=
  2 * max (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4)
          (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ)

lemma superEps_nonneg (N Nf : ℕ) {β κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ superEps N Nf β κ := by
  unfold superEps; exact mul_nonneg (by norm_num) (le_trans (by positivity) (le_max_right _ _))

lemma bulkEps_le_superEps (hN : 3 ≤ N) (hNf : 1 ≤ Nf) {β κ : ℝ} (hβ : 0 ≤ β)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) : bulkEps N Nf β κ ≤ superEps N Nf β κ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNf1 : (1 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
  have he : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hrat : (1 : ℝ) ≤ 16 * (Nf : ℝ) * (N : ℝ) / κ := by
    rw [one_le_div hκ0]; nlinarith
  have h1 : 8 * (Real.exp (2 * β) - 1) ≤ 8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hrat)
  have h2 : 8 * hopL1Bound N Nf κ ≤ 8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ := by
    unfold hopL1Bound; rw [abs_of_pos hκ0]
    have hNf2 : (1 : ℝ) ≤ (16 * (Nf : ℝ)) ^ 2 := by nlinarith
    have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    have hmul : (1 : ℝ) ≤ (16 * (Nf : ℝ)) ^ 2 * (N : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hNf2 hN3
    calc 8 * (16 * (Nf : ℝ) * (N : ℝ) ^ 2 * κ)
        = (8 * (16 * (Nf : ℝ)) * (N : ℝ) ^ 2 * κ) * 1 := by ring
      _ ≤ (8 * (16 * (Nf : ℝ)) * (N : ℝ) ^ 2 * κ) * ((16 * (Nf : ℝ)) ^ 2 * (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ := by ring
  unfold bulkEps superEps
  have hmax : max (8 * (Real.exp (2 * β) - 1)) (8 * hopL1Bound N Nf κ) ≤
      max (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4)
          (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ) := max_le_max h1 h2
  have h0 : 0 ≤ max (8 * (Real.exp (2 * β) - 1) * (16 * (Nf : ℝ) * (N : ℝ) / κ) ^ 4)
      (8 * (16 * (Nf : ℝ)) ^ 3 * (N : ℝ) ^ 5 * κ) := le_trans (by positivity) (le_max_right _ _)
  linarith

end UniformActivityBounds

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
