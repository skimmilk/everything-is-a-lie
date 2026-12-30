/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterNumExpand

/-!
# Bare-Arc Contraction, Bare-Ring Evaluation & Exact Super-Polymer Reality

Proves the inductive bare-arc Haar + Berezin contraction `bareArc_contraction_eq`, evaluates the
empty super-polymer configuration `superIntegral rp N Nf β κ ∅ = bareRingVal N Nf rp.perim κ`,
and proves exact reality `(superIntegral rp N Nf β κ Γ).im = 0` via `conjK + gConj + suNConj`.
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

section SuperBareAndReality
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-! ### 3. Bare-Arc Contraction, Bare-Ring Evaluation (`superIntegral ∅`) & Exact Reality -/

/-- Matrix product of oriented Wilson links along the arc `[a, a + len)` around `rp`. -/
def rectArcMat (rp : RectParams L) (U : Config4D N L) (a : ℕ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | len + 1 => rectArcMat rp U a len * orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + len)))

lemma rectArcMat_add (rp : RectParams L) (U : Config4D N L) (a len₁ len₂ : ℕ) :
    rectArcMat rp U a (len₁ + len₂) = rectArcMat rp U a len₁ * rectArcMat rp U (a + len₁) len₂ := by
  induction len₂ with
  | zero => simp [rectArcMat]
  | succ k ih => rw [← Nat.add_assoc, rectArcMat, rectArcMat, ih, Matrix.mul_assoc, Nat.add_assoc]

lemma rectArcMat_zero_full (rp : RectParams L) (U : Config4D N L) :
    rectArcMat rp U 0 rp.perim = orientedListProd U (rectLoopListAt rp) := by
  have hprefix : ∀ k ≤ rp.perim, rectArcMat rp U 0 k =
      orientedListProd U ((List.range k).map fun j => rectOrientedLinkAt rp (rectIdx rp j)) := fun k => by
    induction k with
    | zero => intro _; simp [rectArcMat, orientedListProd]
    | succ k ih =>
      intro hk
      rw [rectArcMat, zero_add, ih (by omega), List.range_succ, List.map_append, List.map_singleton,
        orientedListProd_append, orientedListProd, orientedListProd, Matrix.mul_one]
  rw [hprefix rp.perim le_rfl]; congr 1
  unfold rectLoopListAt
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by simpa using h1))

lemma trace_rectArcMat_full (rp : RectParams L) (U : Config4D N L) (a : ℕ) :
    (rectArcMat rp U a rp.perim).trace = (orientedListProd U (rectLoopListAt rp)).trace := by
  set r := a % rp.perim
  have hr : r < rp.perim := Nat.mod_lt a rp.perim_pos
  have hshift : ∀ s len : ℕ, rectArcMat rp U s len = rectArcMat rp U (s % rp.perim) len := fun s len => by
    induction len with
    | zero => rfl
    | succ k ih =>
      rw [rectArcMat, rectArcMat, ih]; congr 3; exact Fin.ext (by simp [rectIdx, Nat.add_mod])
  conv_lhs => rw [hshift a rp.perim]
  have hsplit : rp.perim = (rp.perim - r) + r := by omega
  conv_lhs => arg 1; arg 4; rw [hsplit]
  rw [rectArcMat_add, Matrix.trace_mul_comm]
  have hmod : rectArcMat rp U (r + (rp.perim - r)) r = rectArcMat rp U 0 r := by
    rw [hshift (r + (rp.perim - r)) r, show (r + (rp.perim - r)) % rp.perim = 0 by
      rw [show r + (rp.perim - r) = rp.perim by omega, Nat.mod_self]]
  rw [hmod, show a % rp.perim = 0 + r by simp [r], ← rectArcMat_add,
    show r + (rp.perim - r) = rp.perim by omega, rectArcMat_zero_full]

lemma rectIdx_add_ne_of_lt (rp : RectParams L) {a i j : ℕ} (hij : i < j) (hj : j - i < rp.perim) :
    rectIdx rp (a + i) ≠ rectIdx rp (a + j) := fun h => by
  have hmod : (a + i) % rp.perim = (a + j) % rp.perim := congrArg Fin.val h
  have hdiv : rp.perim ∣ j - i := by
    have h1 : (a + i) ≡ (a + j) [MOD rp.perim] := hmod
    have h2 : (a + i) + 0 ≡ (a + i) + (j - i) [MOD rp.perim] := by
      simpa only [add_zero, show a + i + (j - i) = a + j by omega] using h1
    have h3 : (j - i) % rp.perim = 0 % rp.perim := (Nat.ModEq.add_left_cancel' (a + i) h2).symm
    exact Nat.dvd_of_mod_eq_zero (h3.trans (Nat.zero_mod _))
  have hle := Nat.le_of_dvd (by omega) hdiv
  omega

lemma rectArcMat_linkDep (rp : RectParams L) (a len : ℕ) {U V : Config4D N L}
    (h : ∀ j < len, U (rectLinkAt rp (rectIdx rp (a + j))) = V (rectLinkAt rp (rectIdx rp (a + j)))) :
    rectArcMat rp U a len = rectArcMat rp V a len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [rectArcMat, rectArcMat, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    congr 1; unfold orientedLinkMat; split_ifs <;>
      (have hk := h k (Nat.lt_succ_self k); unfold rectLinkAt at hk; rw [hk])

lemma continuous_orientedLinkMat_entry (ol : Link4D L × Bool) (i j : Fin N) :
    Continuous fun U : Config4D N L => orientedLinkMat U ol i j := by
  unfold orientedLinkMat; split_ifs
  · exact (continuous_suN_entry N i j).comp (continuous_apply ol.1)
  · change Continuous fun U : Config4D N L => star ((U ol.1).1 j i)
    exact ((continuous_suN_entry N j i).comp (continuous_apply ol.1)).star

lemma continuous_rectArcMat_entry (rp : RectParams L) (a len : ℕ) (i j : Fin N) :
    Continuous fun U : Config4D N L => rectArcMat rp U a len i j := by
  induction len generalizing j with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [rectArcMat, Matrix.mul_apply]
    exact continuous_finsetSum _ fun m _ => (ih m).mul (continuous_orientedLinkMat_entry _ m j)

/-- Product of `bareOppE` along `[a, a + len)`. -/
def bareArcE (rp : RectParams L) (a len : ℕ) (U : Config4D N L) (κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  ∏ j ∈ Finset.range len, bareOppE (Nf := Nf) rp (rectIdx rp (a + j)) (U (rectLinkAt rp (rectIdx rp (a + j)))) κ

/-- Strictly internal vertices `{v_{a+1}, ..., v_{a+len-1}}` of arc `[a, a + len)`. -/
def bareArcMidSites (rp : RectParams L) (a len : ℕ) : Finset (Site4D L) :=
  (Finset.Ioo 0 len).image fun j => rectVertAt rp (rectIdx rp (a + j))

lemma continuous_bareArcE (rp : RectParams L) (a len : ℕ) (κ : ℝ) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (bareArcE (Nf := Nf) rp a len U κ).1 S := by
  induction len generalizing S with
  | zero => simp [bareArcE]; exact continuous_const
  | succ k ih =>
    simp_rw [bareArcE, Finset.prod_range_succ, EvenGrassmann.val_mul]
    exact continuous_mul_cfg ih (continuous_bareOppG_cfg rp _ κ) S

lemma gIntCfg_bareLink_eq (hN : 2 ≤ N) (rp : RectParams L) (k : Fin rp.perim) (c₁ c₂ : Fin N) (κ : ℝ) :
    gIntCfg N (fun U : Config4D N L =>
      orientedLinkMat U (rectOrientedLinkAt rp k) c₁ c₂ • bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
    bareStepG (Nf := Nf) rp k c₁ c₂ κ := by
  have hcont : ∀ S, Continuous fun u : CompactSU N =>
      ((if (rectOrientedLinkAt rp k).2 then u.1 c₁ c₂ else u⁻¹.1 c₁ c₂) • bareOppG (Nf := Nf) rp k u κ) S := fun S => by
    simp only [Grassmann.smul_apply]
    refine Continuous.mul ?_ ?_
    · split_ifs
      · exact continuous_suN_entry N c₁ c₂
      · change Continuous fun u : CompactSU N => star (u.1 c₂ c₁)
        exact (continuous_suN_entry N c₂ c₁).star
    · unfold bareOppG; split_ifs
      · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a' _ => continuous_finsetSum _ fun b' _ =>
            (continuous_const.mul (continuous_suN_entry N b' a').star).mul continuous_const
      · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
        exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun a' _ => continuous_finsetSum _ fun b' _ =>
            (continuous_const.mul (continuous_suN_entry N a' b')).mul continuous_const
  have hsingle := gIntCfg_single_link (N := N) (rectLinkAt rp k)
    (fun u => (if (rectOrientedLinkAt rp k).2 then u.1 c₁ c₂ else u⁻¹.1 c₁ c₂) • bareOppG (Nf := Nf) rp k u κ) hcont
  have heq : (fun U : Config4D N L => orientedLinkMat U (rectOrientedLinkAt rp k) c₁ c₂ •
      bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) =
      fun U => (if (rectOrientedLinkAt rp k).2 then (U (rectLinkAt rp k)).1 c₁ c₂ else (U (rectLinkAt rp k))⁻¹.1 c₁ c₂) •
        bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ := funext fun U => by
    unfold orientedLinkMat rectLinkAt; split_ifs <;> rfl
  rw [heq, hsingle]
  exact bareLinkInt_eq hN rp k c₁ c₂ κ

/-- **Exact Bare-Arc Haar + Berezin Contraction** for any arc `[a, a + len)` (`1 ≤ len ≤ rp.perim`). -/
theorem bareArc_contraction_eq (hN : 2 ≤ N) (rp : RectParams L) (a : ℕ) :
    ∀ len : ℕ, 1 ≤ len → len ≤ rp.perim → ∀ (c₁ c₂ : Fin N) (κ : ℝ),
      berezinOn (bareArcMidSites rp a len)
        (gIntCfg N fun U : Config4D N L =>
          gExp (massOn (Nf := Nf) (N := N) (bareArcMidSites rp a len)) *
            (rectArcMat rp U a len c₁ c₂ • (bareArcE (Nf := Nf) rp a len U κ).1)) =
      bareArcG (Nf := Nf) rp a len c₁ c₂ κ := by
  intro len; induction len with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hkP c₁ c₂ κ
    by_cases hk0 : k = 0
    · subst hk0
      have hmid : bareArcMidSites rp a 1 = ∅ := by ext v; simp [bareArcMidSites]
      rw [hmid, berezinOn_empty, massOn, Finset.sum_empty, gExp_zero]; simp_rw [one_mul]
      have hpt : (fun U : Config4D N L => rectArcMat rp U a 1 c₁ c₂ • (bareArcE (Nf := Nf) rp a 1 U κ).1) =
          fun U => orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp a)) c₁ c₂ •
            bareOppG (Nf := Nf) rp (rectIdx rp a) (U (rectLinkAt rp (rectIdx rp a))) κ := funext fun U => by
        rw [rectArcMat, rectArcMat, Matrix.one_mul, add_zero, bareArcE, Finset.prod_range_one, add_zero]; rfl
      rw [hpt, gIntCfg_bareLink_eq hN rp (rectIdx rp a) c₁ c₂ κ, bareArcG_one]
    · have hk1 : 1 ≤ k := by omega
      set vm := rectVertAt rp (rectIdx rp (a + k))
      have hmid_split : bareArcMidSites rp a (k + 1) = insert vm (bareArcMidSites rp a k) := by
        ext v; simp only [bareArcMidSites, Finset.mem_image, Finset.mem_Ioo, Finset.mem_insert, vm]
        constructor
        · rintro ⟨j, ⟨hj0, hjk⟩, rfl⟩
          by_cases hjeq : j = k; (exact Or.inl (by rw [hjeq]))
          exact Or.inr ⟨j, ⟨hj0, by omega⟩, rfl⟩
        · rintro (rfl | ⟨j, ⟨hj0, hjk⟩, rfl⟩)
          · exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
          · exact ⟨j, ⟨hj0, by omega⟩, rfl⟩
      have hvm_notin : vm ∉ bareArcMidSites rp a k := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
        have h1 := Finset.mem_Ioo.mp hj
        exact rectIdx_add_ne_of_lt rp h1.2 (by omega) (rectVertAt_injective rp heq)
      have hdj_mid : Disjoint ({vm} : Finset (Site4D L)) (bareArcMidSites rp a k) :=
        Finset.disjoint_singleton_left.mpr hvm_notin
      have hU_mid : bareArcMidSites rp a (k + 1) = {vm} ∪ bareArcMidSites rp a k := by
        rw [hmid_split, Finset.singleton_union]
      have hme0 : ∀ V : Finset (Site4D L), massOn (Nf := Nf) (N := N) V ∅ = 0 := fun V => by
        unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
      have hdecomp : (fun U : Config4D N L => gExp (massOn (Nf := Nf) (N := N) (bareArcMidSites rp a (k + 1))) *
            (rectArcMat rp U a (k + 1) c₁ c₂ • (bareArcE (Nf := Nf) rp a (k + 1) U κ).1)) =
          fun U => ∑ c_mid : Fin N,
            (gExp (massAt (Nf := Nf) (N := N) vm) *
              (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + k))) c_mid c₂ •
                bareOppG (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ)) *
            (gExp (massOn (Nf := Nf) (N := N) (bareArcMidSites rp a k)) *
              (rectArcMat rp U a k c₁ c_mid • (bareArcE (Nf := Nf) rp a k U κ).1)) := funext fun U => by
        rw [hU_mid, massOn, Finset.sum_union hdj_mid, Finset.sum_singleton, ← massOn,
          gExp_add (by unfold massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]) (hme0 _) ((isEven_massAt _).mul_comm _),
          rectArcMat, Matrix.mul_apply, Finset.sum_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c_mid _ => ?_
        have hbare_step : (bareArcE (Nf := Nf) rp a (k + 1) U κ).1 =
            bareOppG (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ * (bareArcE (Nf := Nf) rp a k U κ).1 := by
          have h1 : bareArcE (Nf := Nf) rp a (k + 1) U κ =
              bareOppE (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ * bareArcE (Nf := Nf) rp a k U κ := by
            unfold bareArcE; rw [Finset.prod_range_succ]; exact mul_comm _ _
          exact congrArg Subtype.val h1
        rw [hbare_step]
        have hcm1 := (isEven_gExp (isEven_massOn (Nf := Nf) (N := N) (bareArcMidSites rp a k))).mul_comm
          (bareOppG (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ)
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (rectArcMat rp U a k c₁ c_mid)]
        refine congrArg ((orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + k))) c_mid c₂ * rectArcMat rp U a k c₁ c_mid) • ·) ?_
        rw [mul_assoc, ← mul_assoc (gExp (massOn (bareArcMidSites rp a k))), hcm1]; simp only [mul_assoc]
      rw [hdecomp, gIntCfg_sum _ _ fun c_mid _ S => ?_, berezinOn_sum]
      · trans ∑ c_mid : Fin N, berezinOn {vm}
            (gExp (massAt (Nf := Nf) (N := N) vm) *
              (bareStepG (Nf := Nf) rp (rectIdx rp (a + k)) c_mid c₂ κ * bareArcG (Nf := Nf) rp a k c₁ c_mid κ))
        · refine Finset.sum_congr rfl fun c_mid _ => ?_
          have hlink_disj : ∀ j < k, rectLinkAt rp (rectIdx rp (a + j)) ≠ rectLinkAt rp (rectIdx rp (a + k)) := fun j hj h =>
            rectIdx_add_ne_of_lt rp hj (by omega) (rectLinkAt_injective rp h)
          have hfac := gIntCfg_mul_of_disjoint_linkDeps (N := N) {rectLinkAt rp (rectIdx rp (a + k))}
            (F := fun U => gExp (massAt (Nf := Nf) (N := N) vm) *
              (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + k))) c_mid c₂ •
                bareOppG (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ))
            (G := fun U => gExp (massOn (Nf := Nf) (N := N) (bareArcMidSites rp a k)) *
              (rectArcMat rp U a k c₁ c_mid • (bareArcE (Nf := Nf) rp a k U κ).1))
            (fun U V h => by
              have he := h _ (Finset.mem_singleton_self _)
              have ho : orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + k))) =
                  orientedLinkMat V (rectOrientedLinkAt rp (rectIdx rp (a + k))) := by
                unfold orientedLinkMat; split_ifs <;> (unfold rectLinkAt at he; rw [he])
              rw [ho, he])
            (fun U V h => by
              have hM : rectArcMat rp U a k = rectArcMat rp V a k := rectArcMat_linkDep rp a k fun j hj =>
                h _ (fun hm => hlink_disj j hj (Finset.mem_singleton.mp hm))
              have hE : bareArcE (Nf := Nf) rp a k U κ = bareArcE (Nf := Nf) rp a k V κ :=
                Finset.prod_congr rfl fun j hj => by
                  rw [h _ (fun hm => hlink_disj j (Finset.mem_range.mp hj) (Finset.mem_singleton.mp hm))]
              rw [hM, hE])
            (continuous_const_mul_cfg _ fun S => by
              simp only [Grassmann.smul_apply]
              exact (continuous_orientedLinkMat_entry _ c_mid c₂).mul (continuous_bareOppG_cfg rp _ κ S))
            (continuous_const_mul_cfg _ fun S => by
              simp only [Grassmann.smul_apply]
              exact (continuous_rectArcMat_entry rp a k c₁ c_mid).mul (continuous_bareArcE rp a k κ S))
          have hstep1 : gIntCfg N (fun U : Config4D N L => gExp (massAt (Nf := Nf) (N := N) vm) *
              (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (a + k))) c_mid c₂ •
                bareOppG (Nf := Nf) rp (rectIdx rp (a + k)) (U (rectLinkAt rp (rectIdx rp (a + k)))) κ)) =
              gExp (massAt (Nf := Nf) (N := N) vm) * bareStepG (Nf := Nf) rp (rectIdx rp (a + k)) c_mid c₂ κ := by
            rw [gIntCfg_const_mul _ _ fun S => by
              simp only [Grassmann.smul_apply]
              exact (continuous_orientedLinkMat_entry _ c_mid c₂).mul (continuous_bareOppG_cfg rp _ κ S)]
            congr 1; exact gIntCfg_bareLink_eq hN rp (rectIdx rp (a + k)) c_mid c₂ κ
          have hsupp_step : SupportedOn {vm, rectVertAt rp (rectNextIdx rp (rectIdx rp (a + k)))}
              (gExp (massAt (Nf := Nf) (N := N) vm) * bareStepG (Nf := Nf) rp (rectIdx rp (a + k)) c_mid c₂ κ) := by
            refine supportedOn_mul (supportedOn_mono (by simp) (supportedOn_gExp (supportedOn_massAt vm))) ?_
            unfold bareStepG; simp only [rectNextIdx_rectIdx]
            refine supportedOn_smul _ (supportedOn_smul _ (supportedOn_sum _ _ fun _ _ =>
              supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_smul _
                (supportedOn_mul (supportedOn_qBar (by simp) _ _ _)
                  (supportedOn_qPsi (by simp [vm]) _ _ _))))
          have hdj_step : Disjoint ({vm, rectVertAt rp (rectNextIdx rp (rectIdx rp (a + k)))} : Finset (Site4D L)) (bareArcMidSites rp a k) := by
            rw [Finset.disjoint_insert_left]; refine ⟨hvm_notin, Finset.disjoint_singleton_left.mpr fun hm => ?_⟩
            rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩; have h1 := Finset.mem_Ioo.mp hj
            rw [rectNextIdx_rectIdx, Nat.add_assoc] at heq
            exact rectIdx_add_ne_of_lt rp (by omega : j < k + 1) (by omega) (rectVertAt_injective rp heq)
          rw [hU_mid, berezinOn_union hdj_mid, hfac, hstep1,
            berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint hsupp_step hdj_step),
            ih hk1 (by omega) c₁ c_mid κ, mul_assoc]
        · exact bareArcG_step (by omega) rp hk1 hkP c₁ c₂ κ
      · refine continuous_mul_cfg (continuous_const_mul_cfg _ fun T => by
          simp only [Grassmann.smul_apply]
          exact (continuous_orientedLinkMat_entry _ c_mid c₂).mul (continuous_bareOppG_cfg rp _ κ T))
          (continuous_const_mul_cfg _ fun T => by
            simp only [Grassmann.smul_apply]
            exact (continuous_rectArcMat_entry rp a k c₁ c_mid).mul (continuous_bareArcE rp a k κ T)) S

/-- **Exact Bare-Ring Value:** `superIntegral rp N Nf β κ ∅ = bareRingVal N Nf rp.perim κ`. -/
theorem superIntegral_empty (hN : 2 ≤ N) (rp : RectParams L) (β κ : ℝ) :
    superIntegral rp N Nf β κ ∅ = ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) := by
  have hbare_eq : ∀ U : Config4D N L, bareLinksWeightE (Nf := Nf) rp ∅ U κ = bareArcE (Nf := Nf) rp 0 rp.perim U κ := fun U => by
    unfold bareLinksWeightE bareArcE
    have hfilt : (Finset.univ : Finset (Fin rp.perim)).filter (fun k => rectLinkAt rp k ∉ polymerLinks (∅ : Finset (OrbitAtom L))) = Finset.univ := by
      ext k; simp [polymerLinks]
    rw [hfilt]
    refine Finset.prod_bij (fun k _ => k.1) (fun k _ => Finset.mem_range.mpr k.2) (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) fun k _ => ?_
    have hk : rectIdx rp (0 + k.1) = k := Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])
    rw [hk]
  have h1 : superIntegral rp N Nf β κ ∅ =
      ((1 : ℂ) / (N : ℂ)) * ∑ c₀ : Fin N,
        berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) * (rectArcMat rp U 0 rp.perim c₀ c₀ • (bareArcE (Nf := Nf) rp 0 rp.perim U κ).1)) := by
    unfold superIntegral
    simp_rw [Finset.biUnion_empty, numWeightE_empty, one_mul, hbare_eq, rectWilsonLoopAt, ← rectArcMat_zero_full rp,
      Matrix.trace, Matrix.diag, mul_assoc, Finset.sum_mul]
    rw [integral_const_mul]; congr 1
    have hint : ∀ c₀ ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun U : Config4D N L => rectArcMat rp U 0 rp.perim c₀ c₀ *
          berezinInt (gExp (massAll L Nf N) * (bareArcE (Nf := Nf) rp 0 rp.perim U κ).1)) (μConfig4D N L) := fun c₀ _ =>
      ((continuous_rectArcMat_entry rp 0 rp.perim c₀ c₀).mul
        (continuous_berezinInt_const_mul (gExp (massAll L Nf N)) (continuous_bareArcE (Nf := Nf) rp 0 rp.perim κ))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [berezinInt_gIntCfg]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm]
  have hsupp_full : ∀ (c₀ : Fin N) (U : Config4D N L),
      SupportedOn (rectVertSet rp) (rectArcMat rp U 0 rp.perim c₀ c₀ • (bareArcE (Nf := Nf) rp 0 rp.perim U κ).1) := fun c₀ U => by
    refine supportedOn_smul _ ?_
    have hstep : ∀ len ≤ rp.perim, SupportedOn (rectVertSet rp) (bareArcE (Nf := Nf) rp 0 len U κ).1 := fun len => by
      induction len with
      | zero => intro _; simp [bareArcE]; exact supportedOn_one _
      | succ k ih =>
        intro hk; rw [bareArcE, Finset.prod_range_succ, EvenGrassmann.val_mul]
        refine supportedOn_mul (ih (by omega)) (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp _ _ κ))
        rcases rectLinkAt_geom rp (rectIdx rp (0 + k)) with ⟨ht, hf⟩
        cases hb : (rectOrientedLinkAt rp (rectIdx rp (0 + k))).2
        · simp only [linkSites4D, (hf hb).2.1, (hf hb).2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp only [linkSites4D, (ht hb).2.1, (ht hb).2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact hstep rp.perim le_rfl
  have hv_split : rectVertSet rp = {rectVertAt rp (rectIdx rp 0)} ∪ bareArcMidSites rp 0 rp.perim := by
    ext v; simp only [rectVertSet, bareArcMidSites, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.1 = 0
      · left; congr 1; exact Fin.ext (by simp [rectIdx, hk0])
      · right; exact ⟨k.1, ⟨by omega, k.2⟩, by congr 1; exact Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
    · rintro (rfl | ⟨j, _, rfl⟩) <;> exact ⟨_, rfl⟩
  have hdj_v0 : Disjoint ({rectVertAt rp (rectIdx rp 0)} : Finset (Site4D L)) (bareArcMidSites rp 0 rp.perim) := by
    rw [Finset.disjoint_singleton_left]; intro hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩; have h1 := Finset.mem_Ioo.mp hj
    have hinj := congrArg Fin.val (rectVertAt_injective rp heq)
    simp only [rectIdx, zero_add, Nat.zero_mod, Nat.mod_eq_of_lt h1.2] at hinj; omega
  have hterm : ∀ c₀ : Fin N,
      berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) * (rectArcMat rp U 0 rp.perim c₀ c₀ • (bareArcE (Nf := Nf) rp 0 rp.perim U κ).1)) •
        (1 : Grassmann (2 * nQ L Nf N)) =
      berezinOn {rectVertAt rp (rectIdx rp 0)}
        (gExp (massAt (Nf := Nf) (N := N) (rectVertAt rp (rectIdx rp 0))) *
          bareArcG (Nf := Nf) rp 0 rp.perim c₀ c₀ κ) := fun c₀ => by
    have hcont : ∀ S, Continuous fun U : Config4D N L =>
        (rectArcMat rp U 0 rp.perim c₀ c₀ • (bareArcE (Nf := Nf) rp 0 rp.perim U κ).1) S := fun S => by
      simp only [Grassmann.smul_apply]
      exact (continuous_rectArcMat_entry rp 0 rp.perim c₀ c₀).mul (continuous_bareArcE rp 0 rp.perim κ S)
    rw [gIntCfg_const_mul _ _ hcont,
      berezinInt_massAll_eq_berezinOn (rectVertSet rp) (gIntCfg_supportedOn _ (hsupp_full c₀)),
      hv_split, berezinOn_union hdj_v0, massOn, Finset.sum_union hdj_v0, Finset.sum_singleton, ← massOn,
      gExp_add (by unfold massAt; simp [qBar, qPsi, psiBar_mul_psi_empty])
        (by unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]) ((isEven_massAt _).mul_comm _),
      mul_assoc, berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massAt _)) hdj_v0),
      ← gIntCfg_const_mul (gExp (massOn (Nf := Nf) (N := N) (bareArcMidSites rp 0 rp.perim))) _ hcont,
      bareArc_contraction_eq hN rp 0 rp.perim rp.perim_pos le_rfl c₀ c₀ κ]
  have hfull : superIntegral rp N Nf β κ ∅ • (1 : Grassmann (2 * nQ L Nf N)) =
      ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) • 1 := by
    rw [h1, mul_smul, Finset.sum_smul]
    simp_rw [hterm]
    exact bareRing_close_eq (by omega) rp κ
  simpa [one_apply] using congrArg (fun x : Grassmann (2 * nQ L Nf N) => x ∅) hfull

lemma conjK_gConj_bareOppG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    conjKGrassAut (gConj (bareOppG (Nf := Nf) rp k u κ)) = bareOppG (Nf := Nf) rp k (suNConj u) κ := by
  unfold bareOppG; split_ifs
  · exact conjKGrassAut_gConj_bwdHopG _ u κ
  · exact conjKGrassAut_gConj_fwdHopG _ u κ

lemma rectWilsonLoopAt_suNConj (rp : RectParams L) (U : Config4D N L) :
    rectWilsonLoopAt N rp (suNConjConfig U) = (starRingEnd ℂ) (rectWilsonLoopAt N rp U) := by
  have hmat : ∀ len, rectArcMat rp (suNConjConfig U) 0 len = (rectArcMat rp U 0 len).map (starRingEnd ℂ) := fun len => by
    induction len with
    | zero => ext i j; simp only [rectArcMat, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      rw [rectArcMat, rectArcMat, ih]
      have h1 : orientedLinkMat (suNConjConfig U) (rectOrientedLinkAt rp (rectIdx rp (0 + k))) =
          (orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (0 + k)))).map (starRingEnd ℂ) := by
        unfold orientedLinkMat suNConjConfig; split_ifs; (rfl); rw [← suNConj_inv]; rfl
      rw [h1]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  unfold rectWilsonLoopAt; rw [← rectArcMat_zero_full, ← rectArcMat_zero_full, hmat rp.perim]
  simp [Matrix.trace, Matrix.diag, map_mul, map_sum]

private lemma conjK_gConj_prod_even {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F G : ι → EvenGrassmann (2 * nQ L Nf N))
    (h : ∀ i ∈ s, conjKGrassAut (gConj (F i).1) = (G i).1) :
    conjKGrassAut (gConj (∏ i ∈ s, F i).1) = (∏ i ∈ s, G i).1 := by
  induction s using Finset.induction_on with
  | empty => simp [gConj_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, EvenGrassmann.val_mul, EvenGrassmann.val_mul,
      gConj_mul, map_mul, h i (Finset.mem_insert_self i s), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

lemma berezinInt_conjK_gConj (x : Grassmann (2 * nQ L Nf N)) :
    (starRingEnd ℂ) (berezinInt x) = berezinInt (conjKGrassAut (gConj x)) := by
  change star (berezinInt x) = _
  rw [← berezinInt_gConj, ← berezinInt_siteSpinAut (Equiv.refl _) spinSwap0123 spinConjKPhase spinConjKPhase_unit]; rfl

/-- **Exact Reality of Every Super-Polymer Integral:** `(superIntegral rp N Nf β κ Γ).im = 0`. -/
theorem superIntegral_im_eq_zero (rp : RectParams L) (β κ : ℝ) (Γ : Finset (Finset (OrbitAtom L))) :
    (superIntegral rp N Nf β κ Γ).im = 0 := by
  set A := Γ.biUnion id
  have hconj_num : ∀ U : Config4D N L,
      conjKGrassAut (gConj (numWeightE (Nf := Nf) rp A U β κ).1) = (numWeightE (Nf := Nf) rp A (suNConjConfig U) β κ).1 := fun U => by
    have h1 := conjK_gConj_prod_even (A \ onLoopAtoms rp)
      (fun a => bulkAtomWeightE (Nf := Nf) a U β κ) (fun a => bulkAtomWeightE (Nf := Nf) a (suNConjConfig U) β κ)
      (fun a _ => conjK_gConj_bulkAtomWeightE a U β κ)
    have h2 := conjK_gConj_prod_even
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A)
      (fun k => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ))
      (fun k => EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (suNConjConfig U (rectLinkAt rp k)) κ))
      (fun k _ => by
        change conjKGrassAut (gConj (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ))) =
          gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (suNConj (U (rectLinkAt rp k))) κ)
        rw [gConj_gExp, conjKGrassAut_gExp, conjKGrassAut_gConj_linkHoppingG])
    have h3 := conjK_gConj_prod_even
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A)
      (fun k => remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ)
      (fun k => remLoopE (Nf := Nf) rp k (suNConjConfig U (rectLinkAt rp k)) κ)
      (fun k _ => by
        change conjKGrassAut (gConj (gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ) -
            bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ)) =
          gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) (suNConj (U (rectLinkAt rp k))) κ) -
            bareOppG (Nf := Nf) rp k (suNConj (U (rectLinkAt rp k))) κ
        rw [gConj_sub, map_sub, gConj_gExp, conjKGrassAut_gExp, conjKGrassAut_gConj_linkHoppingG, conjK_gConj_bareOppG])
    unfold numWeightE; rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul, EvenGrassmann.val_mul,
      gConj_mul, gConj_mul, map_mul, map_mul, h1, h2, h3]
  have hconj_bare : ∀ U : Config4D N L,
      conjKGrassAut (gConj (bareLinksWeightE (Nf := Nf) rp A U κ).1) = (bareLinksWeightE (Nf := Nf) rp A (suNConjConfig U) κ).1 := fun U =>
    conjK_gConj_prod_even
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks A)
      (fun k => bareOppE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ)
      (fun k => bareOppE (Nf := Nf) rp k (suNConjConfig U (rectLinkAt rp k)) κ)
      (fun k _ => conjK_gConj_bareOppG rp k (U (rectLinkAt rp k)) κ)
  have hstar : star (superIntegral rp N Nf β κ Γ) = superIntegral rp N Nf β κ Γ := by
    unfold superIntegral; rw [Complex.star_def, ← integral_conj]
    have hpt : ∀ U : Config4D N L,
        (starRingEnd ℂ) (rectWilsonLoopAt N rp U *
          berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1)) =
        rectWilsonLoopAt N rp (suNConjConfig U) *
          berezinInt (gExp (massAll L Nf N) *
            (numWeightE (Nf := Nf) rp A (suNConjConfig U) β κ * bareLinksWeightE (Nf := Nf) rp A (suNConjConfig U) κ).1) := fun U => by
      rw [map_mul, ← rectWilsonLoopAt_suNConj]
      refine congrArg (rectWilsonLoopAt N rp (suNConjConfig U) * ·) ?_
      have hval : ∀ V : Config4D N L, (numWeightE (Nf := Nf) rp A V β κ * bareLinksWeightE (Nf := Nf) rp A V κ).1 =
          (numWeightE (Nf := Nf) rp A V β κ).1 * (bareLinksWeightE (Nf := Nf) rp A V κ).1 := fun _ => rfl
      rw [hval U, hval (suNConjConfig U), berezinInt_conjK_gConj, gConj_mul, gConj_mul,
        map_mul conjKGrassAut, map_mul conjKGrassAut,
        gConj_gExp, conjKGrassAut_gExp, conjKGrassAut_gConj_massAll, hconj_num U, hconj_bare U]
    have hcont_W : Continuous fun U : Config4D N L => rectWilsonLoopAt N rp U := by
      unfold rectWilsonLoopAt; simp_rw [← rectArcMat_zero_full rp, Matrix.trace, Matrix.diag]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_rectArcMat_entry rp 0 rp.perim i i)
    exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
      (mp_integral_comp measurePreserving_suNConjConfig
        (hcont_W.mul (continuous_berezinInt_const_mul (gExp (massAll L Nf N))
          (fun S => continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp A β κ)
            (continuous_bareLinksWeightE (Nf := Nf) rp A κ) S))))
  have him := congrArg Complex.im hstar; simp at him; linarith

end SuperBareAndReality

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
