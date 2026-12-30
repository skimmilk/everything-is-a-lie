/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftPlaqPolymer

/-!
# Small-`β` Monopole-Screening Perimeter Bound for 4D Compact `U(1)` Villain 't Hooft Loops

Establishes the volume-uniform small-`β` (`0 < β ≤ 1 / 70`) magnetic-screening perimeter bound
for the **free-boundary** 4D compact `U(1)` Villain 't Hooft magnetic loop `u1ThooftExpect L β α f`
via the Kotecký–Preiss polymer expansion of its **cold-boundary** dual closed 2-form ensemble:

1. **Polymer Bounding-Box Diameter & Locality (`polyMax2_le_polyMin2_add_card`,
   `plaqPolyActCos_eq_act0_of_avoids_suppBd2`):**
   Every connected plaquette polymer `γ` satisfies `polyMax2 γ μ ≤ polyMin2 γ μ + |γ|`, and
   `plaqPolyActCos L β α f γ = plaqPolyAct0 L β γ` whenever its bounding box avoids
   `suppBd2 L f := { c : BoxCell L 3 | bd ℝ L 2 f c ≠ 0 }`.
2. **Volume-Uniform Small-`β` Screening Bound (`u1ThooftExpect_smallBeta_perimeter_bound`):**
   With `smallBetaPerimeterCoeff β := 96000 * Real.exp (28 - 1 / (2 * β))`, for EVERY
   `L : Fin 4 → ℕ`, EVERY `0 < β ≤ 1 / 70`, EVERY `α : ℝ`, and EVERY `f : BCochain ℝ L 2`:
   `exp(-(smallBetaPerimeterCoeff β * (suppBd2 L f).card)) ≤ u1ThooftExpect L β α f ≤ 1`,
   where `smallBetaPerimeterCoeff β → 0` as `β → 0⁺` (`tendsto_smallBetaPerimeterCoeff_zero`).

## Physical Scope Note
At small `β` (`0 < β ≤ 1 / 70`), what is proved here is the **lower** perimeter bound
`exp(-C(β) |supp(d₂ f)|) ≤ ⟨V_{α, f}⟩ ≤ 1` with `C(β) → 0` as `β → 0⁺` (which implies
`⟨V_{α, f}⟩ → 1` as `β → 0⁺` for every fixed finite loop, reflecting total magnetic screening
by condensed monopoles); no nontrivial small-`β` exponential upper bound `< 1` is claimed.
A perimeter-type bound holds for 't Hooft loops at BOTH small `β` and large `β`; it is the
**decay-rate scaling / potential law**—monopole screening with `C(β) → 0` as `β → 0⁺` at small
`β` versus the `2π² ‖α‖² β E_dual(Γ*)` Coulomb law growing linearly in `β` at large `β`—that
distinguishes the confining (monopole-condensed) and Coulomb phases.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

section SmallBetaScreening

/-- Support finset of the dual magnetic loop `Γ* = d₂ f` on `Λ_L`. -/
def suppBd2 (L : Fin 4 → ℕ) (f : BCochain ℝ L 2) : Finset (BoxCell L 3) :=
  by classical exact Finset.univ.filter fun c => bd ℝ L 2 f c ≠ 0

/-- Tight bounding-box lower corner of a plaquette polymer `γ`. -/
def polyMin2 {L : Fin 4 → ℕ} (γ : PlaqPolymer L) (μ : Fin 4) : ℕ :=
  γ.1.inf' γ.2.1 fun p => (p.1.2 μ).val

/-- Tight bounding-box upper corner of a plaquette polymer `γ`. -/
def polyMax2 {L : Fin 4 → ℕ} (γ : PlaqPolymer L) (μ : Fin 4) : ℕ :=
  γ.1.sup' γ.2.1 fun p => if μ ∈ p.1.1.1 then (p.1.2 μ).val + 1 else (p.1.2 μ).val

lemma polyMin2_le_polyMax2 {L : Fin 4 → ℕ} (γ : PlaqPolymer L) (μ : Fin 4) :
    polyMin2 γ μ ≤ polyMax2 γ μ ∧ polyMax2 γ μ < L μ := by
  obtain ⟨p₀, hp₀⟩ := γ.2.1
  have h1 : polyMin2 γ μ ≤ (p₀.1.2 μ).val := Finset.inf'_le _ hp₀
  have h2 : (p₀.1.2 μ).val ≤ polyMax2 γ μ :=
    le_trans (by split_ifs <;> omega) (Finset.le_sup' (fun p : BoxCell L 2 =>
      if μ ∈ p.1.1.1 then (p.1.2 μ).val + 1 else (p.1.2 μ).val) hp₀)
  have h3 : polyMax2 γ μ < L μ := by
    rw [polyMax2, Finset.sup'_lt_iff]; intro p _
    by_cases hμ : μ ∈ p.1.1.1
    · rw [if_pos hμ]; exact p.2 μ hμ
    · rw [if_neg hμ]; exact (p.1.2 μ).isLt
  exact ⟨h1.trans h2, h3⟩

lemma mem_inSubBox_of_mem_plaqPolymer {L : Fin 4 → ℕ} (γ : PlaqPolymer L) {p : BoxCell L 2}
    (hp : p ∈ γ.1) : inSubBox (polyMin2 γ) (polyMax2 γ) p := fun μ => by
  have hSup := Finset.le_sup' (fun q : BoxCell L 2 =>
    if μ ∈ q.1.1.1 then (q.1.2 μ).val + 1 else (q.1.2 μ).val) hp
  refine ⟨Finset.inf'_le _ hp, ?_⟩
  split_ifs at hSup ⊢ <;> exact hSup

lemma plaqPolyActCos_eq_act0_of_avoids_suppBd2 (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2)
    (γ : PlaqPolymer L)
    (hAvoid : ∀ c : BoxCell L 3, inSubBox (polyMin2 γ) (polyMax2 γ) c → bd ℝ L 2 f c = 0) :
    plaqPolyActCos L β α f γ = plaqPolyAct0 L β γ := by
  unfold plaqPolyActCos plaqPolyAct0
  refine tsum_congr fun m => ?_
  have hZero := bDot_eq_zero_of_bd2_zero_on_subbox (polyMin2_le_polyMax2 γ) m.2.1
    (fun p hne => mem_inSubBox_of_mem_plaqPolymer γ ((m.2.2 p).mp hne)) hAvoid
  rw [hZero, mul_zero, Real.cos_zero, mul_one]

lemma boxPlaqAdj_coord_diff_le_one {L : Fin 4 → ℕ} {p q : BoxCell L 2} (h : boxPlaqAdj p q)
    (μ : Fin 4) : (p.1.2 μ).val ≤ (q.1.2 μ).val + 1 ∧ (q.1.2 μ).val ≤ (p.1.2 μ).val + 1 := by
  rcases h with ⟨e, hep, heq⟩
  have hEdge : ∀ (r : BoxCell L 2), e ∈ boxPlaqEdges r →
      (r.1.2 μ).val ≤ (e.1.2 μ).val ∧ (e.1.2 μ).val ≤ (r.1.2 μ).val + 1 := fun r her => by
    unfold boxPlaqEdges at her; rcases Finset.mem_biUnion.mp her with ⟨ν, _, hν⟩
    by_cases hIn : ν ∈ r.1.1.1
    · rw [dif_pos hIn, Finset.mem_insert, Finset.mem_singleton] at hν
      rcases hν with rfl | rfl
      · by_cases hEq : μ = ν
        · subst hEq; simp [boxFacePlus, boxStep]
        · simp [boxFacePlus, boxStep, hEq]
      · simp [boxFaceMinus]
    · rw [dif_neg hIn] at hν; exact absurd hν (Finset.notMem_empty _)
  have hp := hEdge p hep; have hq := hEdge q heq
  omega

lemma polyMax2_le_polyMin2_add_card {L : Fin 4 → ℕ} (γ : PlaqPolymer L) (μ : Fin 4) :
    polyMax2 γ μ ≤ polyMin2 γ μ + γ.1.card := by
  obtain ⟨pMin, hpMin, hMinEq⟩ := Finset.exists_mem_eq_inf' γ.2.1 (fun p => (p.1.2 μ).val)
  obtain ⟨pMax, hpMax, hMaxEq⟩ := Finset.exists_mem_eq_sup' γ.2.1
    (fun p => if μ ∈ p.1.1.1 then (p.1.2 μ).val + 1 else (p.1.2 μ).val)
  have hDiff : ∀ u ∈ γ.1, (u.1.2 μ).val ≤ (pMin.1.2 μ).val + (γ.1.card - 1) := by
    intro u hu
    have hPath : ∃ l : List (BoxCell L 2), l.Nodup ∧ (∀ x ∈ l, x ∈ γ.1) ∧
        ∃ hne : l ≠ [], l.head hne = pMin ∧ l.getLast hne = u ∧ l.IsChain boxPlaqAdj := by
      have hRel := γ.2.2 pMin hpMin u hu
      induction hRel with
      | refl =>
        exact ⟨[pMin], List.nodup_singleton _, fun x hx => by simp at hx; exact hx ▸ hpMin,
          List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩
      | @tail a b _ hstep ih =>
        obtain ⟨l, hNodup, hSub, hne, hHead, hLast, hChain⟩ := ih hstep.1
        by_cases hbIn : b ∈ l
        · let l' := l.take (l.idxOf b + 1)
          have hIdxLt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hbIn
          have hl'Ne : l' ≠ [] := by
            intro h0; have := congrArg List.length h0
            rw [List.length_take_of_le (Nat.succ_le_of_lt hIdxLt)] at this; simp at this
          refine ⟨l', hNodup.sublist (List.take_sublist _ _),
            fun x hx => hSub x (List.mem_of_mem_take hx), hl'Ne, ?_, ?_, hChain.take _⟩
          · rw [List.head_take]; exact hHead
          · rw [List.getLast_eq_getElem]
            have hLen : l'.length = l.idxOf b + 1 := List.length_take_of_le (Nat.succ_le_of_lt hIdxLt)
            simp only [l', hLen, Nat.add_sub_cancel, List.getElem_take, List.getElem_idxOf]
        · refine ⟨l ++ [b], List.nodup_append.mpr ⟨hNodup, List.nodup_singleton _,
              fun x hx y hy => by simp at hy; subst hy; exact fun h => hbIn (h ▸ hx)⟩,
            fun x hx => (List.mem_append.mp hx).elim (hSub x) (fun h => by simp at h; exact h ▸ hstep.2.1),
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
            by rw [List.head_append_of_ne_nil hne]; exact hHead,
            by simp, List.isChain_append.mpr ⟨hChain, List.isChain_singleton _, fun x hx y hy => by
              rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx
              simp at hy; subst hx; subst hy; rw [hLast]; exact hstep.2.2⟩⟩
    obtain ⟨l, hNodup, hSub, hne, hHead, hLast, hChain⟩ := hPath
    have hLen : l.length ≤ γ.1.card := by
      have hSub' : l.toFinset ⊆ γ.1 := fun x hx => hSub x (List.mem_toFinset.mp hx)
      calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
        _ ≤ γ.1.card := Finset.card_le_card hSub'
    have hBound : ∀ (l : List (BoxCell L 2)) (hne : l ≠ []), l.IsChain boxPlaqAdj →
        ((l.getLast hne).1.2 μ).val ≤ ((l.head hne).1.2 μ).val + (l.length - 1) := fun l => by
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a t ih =>
        intro _ hCh
        cases t with
        | nil => simp
        | cons b t' =>
          have h1 := (boxPlaqAdj_coord_diff_le_one (List.isChain_cons_cons.mp hCh).1 μ).2
          have h2 := ih (List.cons_ne_nil b t') (List.isChain_cons_cons.mp hCh).2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t'), List.length_cons] at h2 ⊢
          omega
    have hB := hBound l hne hChain
    rw [hHead, hLast] at hB; omega
  have hPm := hDiff pMax hpMax
  rw [polyMax2, hMaxEq, polyMin2, hMinEq]
  have hPos : 1 ≤ γ.1.card := Finset.card_pos.mpr γ.2.1
  split_ifs <;> omega

/-- Explicit small-`β` screening perimeter coefficient `96000 * exp(28 - 1 / (2β))`. -/
def smallBetaPerimeterCoeff (β : ℝ) : ℝ :=
  96000 * Real.exp (28 - 1 / (2 * β))

lemma smallBetaPerimeterCoeff_pos (β : ℝ) : 0 < smallBetaPerimeterCoeff β := by
  unfold smallBetaPerimeterCoeff; positivity

/-- As `β → 0⁺`, `smallBetaPerimeterCoeff β → 0` exponentially fast. -/
theorem tendsto_smallBetaPerimeterCoeff_zero :
    Tendsto smallBetaPerimeterCoeff (𝓝[>] 0) (𝓝 0) := by
  have hInv : Tendsto (fun β : ℝ => 1 / (2 * β)) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun β : ℝ => 2 * β) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h0 : Tendsto (fun β : ℝ => 2 * β) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (2 : ℝ)
          exact h0.mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with β hβ
          exact Set.mem_Ioi.mpr (mul_pos two_pos (Set.mem_Ioi.mp hβ)))
    exact (tendsto_inv_nhdsGT_zero.comp h2).congr fun β => by simp [one_div]
  have hNeg : Tendsto (fun β : ℝ => 28 - 1 / (2 * β)) (𝓝[>] 0) atBot :=
    (tendsto_const_nhds (x := (28 : ℝ)).add_atBot (tendsto_neg_atTop_atBot.comp hInv)).congr
      fun β => by simp [sub_eq_add_neg]
  have hExp : Tendsto (fun β : ℝ => 96000 * Real.exp (28 - 1 / (2 * β))) (𝓝[>] 0) (𝓝 (96000 * 0)) :=
    (Real.tendsto_exp_atBot.comp hNeg).const_mul (96000 : ℝ)
  rw [mul_zero] at hExp
  exact hExp

private lemma tsum_comp_le_of_inj' {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {g : β → ℝ} (hg0 : ∀ b, 0 ≤ g b) (hg : Summable g) :
    (∑' a, g (f a)) ≤ ∑' b, g b := by
  classical
  have hInd : Summable ((Set.range f).indicator g) :=
    hg.of_nonneg_of_le (fun b => Set.indicator_nonneg (fun _ _ => hg0 _) b)
      (fun b => Set.indicator_le_self' (fun _ _ => hg0 _) b)
  have hEq : (∑' a, g (f a)) = ∑' b, (Set.range f).indicator g b := by
    rw [← tsum_subtype (Set.range f) g]
    exact (Equiv.ofInjective f hf).tsum_eq (fun x : Set.range f => g x.1)
  rw [hEq]; exact hInd.tsum_le_tsum (fun b => Set.indicator_le_self' (fun _ _ => hg0 _) b) hg

private lemma plaqPolyAct0_le (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    (γ : PlaqPolymer L) :
    plaqPolyAct0 L β γ ≤ (4 * Real.exp (-(1 / (2 * β)))) ^ γ.1.card := by
  have hc : (2 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1d := tsum_exp_neg_mul_sq_ne_zero_le hc
  let g : { r : ℤ // r ≠ 0 } → ℝ := fun r => Real.exp (-((1 / (2 * β)) * (r.1 : ℝ) ^ 2))
  have hgSum : Summable g :=
    (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * β))).comp_injective Subtype.val_injective
  obtain ⟨hProdSum, hProdEq⟩ := tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hgSum γ.1
  let emb : Supp2 γ → (γ.1 → { r : ℤ // r ≠ 0 }) :=
    fun m p => ⟨m.1 p.1, (m.2.2 p.1).mpr p.2⟩
  have hEmbInj : Function.Injective emb := fun m₁ m₂ h => Subtype.ext (funext fun p => by
    by_cases hp : p ∈ γ.1
    · exact congrArg Subtype.val (congrFun h ⟨p, hp⟩)
    · have h1 : m₁.1 p = 0 := by by_contra hne; exact hp ((m₁.2.2 p).mp hne)
      have h2 : m₂.1 p = 0 := by by_contra hne; exact hp ((m₂.2.2 p).mp hne)
      rw [h1, h2])
  have hTermEq : ∀ m : Supp2 γ, Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) = ∏ p : γ.1, g (emb m p) := fun m => by
    dsimp only [g, emb]; rw [← Real.exp_sum]; congr 1
    unfold bDot; rw [← Finset.sum_subset (Finset.subset_univ γ.1)]
    · rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort γ.1]
      exact Finset.sum_congr rfl fun p _ => by push_cast; ring
    · intro p _ hp; have h0 : m.1 p = 0 := by by_contra hne; exact hp ((m.2.2 p).mp hne)
      simp [h0]
  calc plaqPolyAct0 L β γ
      = ∑' m : Supp2 γ, ∏ p : γ.1, g (emb m p) := tsum_congr hTermEq
    _ ≤ ∑' f : γ.1 → { r : ℤ // r ≠ 0 }, ∏ p : γ.1, g (f p) :=
        tsum_comp_le_of_inj' hEmbInj (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hProdSum
    _ = (∑' r : { r : ℤ // r ≠ 0 }, g r) ^ γ.1.card := hProdEq
    _ ≤ (4 * Real.exp (-(1 / (2 * β)))) ^ γ.1.card :=
        pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le) h1d _

private lemma card_plaqPolymer_rooted_le (L : Fin 4 → ℕ) (p₀ : BoxCell L 2) (k : ℕ) :
    ((Finset.univ : Finset (PlaqPolymer L)).filter fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k).card ≤
      2 * (2 ^ 24) ^ k := by
  let S := (Finset.univ : Finset (PlaqPolymer L)).filter fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k
  have hSub : S.image Subtype.val ⊆ frontierSets (@boxPlaqAdj L) {p₀} k := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨γ, hγ, rfl⟩
    have hγ' := (Finset.mem_filter.mp hγ).2
    simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hγ'.2, fun x hx => ⟨p₀, Finset.mem_singleton_self _, hγ'.1, γ.2.2 p₀ hγ'.1 x hx⟩⟩
  calc S.card = (S.image Subtype.val).card := (Finset.card_image_of_injective S Subtype.val_injective).symm
    _ ≤ (frontierSets (@boxPlaqAdj L) {p₀} k).card := Finset.card_le_card hSub
    _ ≤ 2 ^ ({p₀} : Finset (BoxCell L 2)).card * (2 ^ 24) ^ k :=
        card_frontierSets_le (@boxPlaqAdj L) (fun p => card_boxPlaqAdj_le p) k {p₀}
    _ = 2 * (2 ^ 24) ^ k := by simp

private lemma sum_plaqPolyAct0_rooted_le (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    (p₀ : BoxCell L 2) :
    ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) ≤
      4 * Real.exp (27 - 1 / (2 * β)) := by
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow24 : ((2 ^ 24 : ℕ) : ℝ) ≤ Real.exp 24 := by
    calc ((2 ^ 24 : ℕ) : ℝ) = (2 : ℝ) ^ 24 := by norm_cast
      _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h2le 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
  have h4le : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2le 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  set r : ℝ := Real.exp (27 - 1 / (2 * β))
  have hrLe : r ≤ 1 / 2 := by
    have hInv : (35 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hExp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2le
    exact (Real.exp_le_exp.mpr (by linarith)).trans hExp1
  let M := Fintype.card (BoxCell L 2)
  have hPart : (∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M, ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun hp => ⟨γ.1.card, ⟨Finset.card_pos.mpr γ.2.1, Finset.card_le_univ _⟩, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro k₁ _ k₂ _ hne; exact Finset.disjoint_left.mpr fun γ h₁ h₂ =>
        hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
  rw [hPart]
  have hEachK : ∀ k ∈ Finset.Icc 1 M,
      (∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) ≤ 2 * r ^ k := fun k _ => by
    have hBase : ((2 ^ 24 : ℕ) : ℝ) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ≤ r := by
      have hProd : Real.exp 24 * (Real.exp 2 * Real.exp (-(1 / (2 * β))) * Real.exp 1) = r := by
        dsimp only [r]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp 24 * (Real.exp 2 * Real.exp (-(1 / (2 * β))) * Real.exp 1) :=
            mul_le_mul hPow24 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4le (Real.exp_pos _).le) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = r := hProd
    calc _ ≤ ∑ _γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k),
            (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ^ k :=
          Finset.sum_le_sum fun γ hγ => by
            have hk := (Finset.mem_filter.mp hγ).2.2
            rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← hk]
            exact mul_le_mul_of_nonneg_right (plaqPolyAct0_le L hβ0 hβ γ) (Real.exp_pos _).le
      _ = (((Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p₀ ∈ γ.1 ∧ γ.1.card = k)).card : ℝ) *
            (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ^ k := by simp
      _ ≤ (2 * ((2 ^ 24 : ℕ) : ℝ) ^ k) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_plaqPolymer_rooted_le L p₀ k) (by positivity)
      _ = 2 * (((2 ^ 24 : ℕ) : ℝ) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1)) ^ k := by
          rw [mul_assoc, ← mul_pow]
      _ ≤ 2 * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase k) (by norm_num)
  have hGeom : ∑ k ∈ Finset.Icc 1 M, r ^ k ≤ 2 * r := by
    have hId : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.Icc 1 m, r ^ k = r - r ^ (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext k; simp; omega,
          Finset.sum_insert (by simp), mul_add, ih]; ring
    have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 M, r ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg (Real.exp_pos _).le k
    nlinarith [hId M, hrLe, hS0, pow_nonneg (Real.exp_pos (27 - 1 / (2 * β))).le (M + 1)]
  calc _ ≤ ∑ k ∈ Finset.Icc 1 M, 2 * r ^ k := Finset.sum_le_sum hEachK
    _ = 2 * ∑ k ∈ Finset.Icc 1 M, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (2 * r) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
    _ = 4 * r := by ring

private lemma sum_biUnion_le_sum' {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hU : (∑ x ∈ t i ∪ s.biUnion t, f x) ≤ (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun x _ => hf x]
    exact hU.trans (add_le_add le_rfl ih)

private lemma koteckyPreiss_plaqPolyAct0 (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70) :
    KoteckyPreissCond (@incompat2 L) (fun γ => (plaqPolyAct0 L β γ : ℂ))
      (fun γ => (γ.1.card : ℝ)) Finset.univ := by
  refine ⟨fun γ _ => Nat.cast_nonneg _, fun γ₀ _ => ?_⟩
  have hInv : (35 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hExp8 : Real.exp (27 - 1 / (2 * β)) ≤ 1 / 256 := by
    calc Real.exp (27 - 1 / (2 * β)) ≤ Real.exp (-8 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ ^ 8 := by rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) h2le) 8
      _ = 1 / 256 := by norm_num
  let nbhdP (p : BoxCell L 2) : Finset (BoxCell L 2) := Finset.univ.filter (boxPlaqAdj p)
  have hCover : closedNbhd (@incompat2 L) Finset.univ γ₀ ⊆
      γ₀.1.biUnion fun p => (nbhdP p).biUnion fun q =>
        (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => q ∈ γ.1) := fun γ hγ => by
    rcases (Finset.mem_filter.mp hγ).2 with ⟨p, hp, q, hq, hadj⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩⟩
  have hNonneg : ∀ γ : PlaqPolymer L, 0 ≤ plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
    fun γ => mul_nonneg (plaqPolyAct0_nonneg L β γ) (Real.exp_pos _).le
  calc ∑ γ ∈ closedNbhd (@incompat2 L) Finset.univ γ₀, ‖(plaqPolyAct0 L β γ : ℂ)‖ * Real.exp (γ.1.card : ℝ)
      = ∑ γ ∈ closedNbhd (@incompat2 L) Finset.univ γ₀, plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
        Finset.sum_congr rfl fun γ _ => by rw [Complex.norm_real, Real.norm_of_nonneg (plaqPolyAct0_nonneg L β γ)]
    _ ≤ ∑ γ ∈ γ₀.1.biUnion (fun p => (nbhdP p).biUnion fun q =>
            (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => q ∈ γ.1)),
          plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hNonneg γ
    _ ≤ ∑ p ∈ γ₀.1, ∑ q ∈ nbhdP p, ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => q ∈ γ.1),
          plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
        (sum_biUnion_le_sum' hNonneg).trans (Finset.sum_le_sum fun _ _ => sum_biUnion_le_sum' hNonneg)
    _ ≤ ∑ p ∈ γ₀.1, ∑ _q ∈ nbhdP p, (4 * Real.exp (27 - 1 / (2 * β))) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun q _ => sum_plaqPolyAct0_rooted_le L hβ0 hβ q
    _ ≤ ∑ _p ∈ γ₀.1, (24 : ℝ) * (4 * (1 / 256 : ℝ)) := Finset.sum_le_sum fun p _ => by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast card_boxPlaqAdj_le p) (by linarith) (by positivity) (by norm_num)
    _ ≤ (γ₀.1.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) γ₀.1.card]

private lemma card_plaqBall_le (L : Fin 4 → ℕ) (c : BoxCell L 3) (k : ℕ) :
    ((Finset.univ : Finset (BoxCell L 2)).filter fun p =>
      ∀ μ : Fin 4, (p.1.2 μ).val ≤ (c.1.2 μ).val + k ∧ (c.1.2 μ).val ≤ (p.1.2 μ).val + k).card ≤
      6 * (2 * k + 1) ^ 4 := by
  let S := (Finset.univ : Finset (BoxCell L 2)).filter fun p =>
    ∀ μ : Fin 4, (p.1.2 μ).val ≤ (c.1.2 μ).val + k ∧ (c.1.2 μ).val ≤ (p.1.2 μ).val + k
  let f : BoxCell L 2 → Dir 2 × (Fin 4 → Fin (2 * k + 1)) := fun p =>
    (p.1.1, fun μ => if h : (p.1.2 μ).val + k - (c.1.2 μ).val < 2 * k + 1 then
      ⟨(p.1.2 μ).val + k - (c.1.2 μ).val, h⟩ else ⟨0, by omega⟩)
  have hInj : Set.InjOn f S := fun p₁ hp₁ p₂ hp₂ hEq => by
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    refine boxCell_ext (congrArg (fun x : Dir 2 × (Fin 4 → Fin (2 * k + 1)) => x.1.1) hEq) fun μ => ?_
    have hμ := congrArg (fun x : Dir 2 × (Fin 4 → Fin (2 * k + 1)) => (x.2 μ).val) hEq
    have hb1 := h1 μ; have hb2 := h2 μ
    dsimp only [f] at hμ
    rw [dif_pos (by omega), dif_pos (by omega)] at hμ; dsimp only at hμ; omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ Fintype.card (Dir 2 × (Fin 4 → Fin (2 * k + 1))) := Finset.card_le_univ _
    _ = 6 * (2 * k + 1) ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        have hDir2 : Fintype.card (Dir 2) = 6 := by decide
        rw [hDir2]

private instance instDecidableInSubBox {L : Fin 4 → ℕ} {k : ℕ}
    (lo hi : Fin 4 → ℕ) (c : BoxCell L k) : Decidable (inSubBox lo hi c) := by
  unfold inSubBox; infer_instance

private lemma sum_plaqPolyAct0_hitting_le (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    (f : BCochain ℝ L 2) :
    (∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ =>
          ∃ c ∈ suppBd2 L f, inSubBox (polyMin2 γ) (polyMax2 γ) c),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) ≤
      (smallBetaPerimeterCoeff β / 2) * ((suppBd2 L f).card : ℝ) := by
  let T : Finset (PlaqPolymer L) := Finset.univ.filter fun γ =>
    ∃ c ∈ suppBd2 L f, inSubBox (polyMin2 γ) (polyMax2 γ) c
  let M := Fintype.card (BoxCell L 2)
  let ball (c : BoxCell L 3) (k : ℕ) : Finset (BoxCell L 2) :=
    Finset.univ.filter fun p => ∀ μ : Fin 4, (p.1.2 μ).val ≤ (c.1.2 μ).val + k ∧ (c.1.2 μ).val ≤ (p.1.2 μ).val + k
  have hCoverT : T ⊆ (suppBd2 L f).biUnion fun c => (Finset.Icc 1 M).biUnion fun k =>
      (ball c k).biUnion fun p => (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k) := by
    intro γ hγ
    rcases (Finset.mem_filter.mp hγ).2 with ⟨c, hcS, hcIn⟩
    obtain ⟨p, hp⟩ := γ.2.1
    have hpIn := mem_inSubBox_of_mem_plaqPolymer γ hp
    have hBall : p ∈ ball c γ.1.card := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun μ => by
      have hd := polyMax2_le_polyMin2_add_card γ μ
      have h1 := hpIn μ; have h2 := hcIn μ
      split_ifs at h1 h2 <;> omega⟩
    exact Finset.mem_biUnion.mpr ⟨c, hcS, Finset.mem_biUnion.mpr
      ⟨γ.1.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.2.1, Finset.card_le_univ _⟩,
       Finset.mem_biUnion.mpr ⟨p, hBall, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, rfl⟩⟩⟩⟩
  have hNonneg : ∀ γ : PlaqPolymer L, 0 ≤ plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
    fun γ => mul_nonneg (plaqPolyAct0_nonneg L β γ) (Real.exp_pos _).le
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow24 : ((2 ^ 24 : ℕ) : ℝ) ≤ Real.exp 24 := by
    calc ((2 ^ 24 : ℕ) : ℝ) = (2 : ℝ) ^ 24 := by norm_cast
      _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h2le 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
  have h4le : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2le 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  set r1 : ℝ := Real.exp (28 - 1 / (2 * β))
  have hr1Le : r1 ≤ 1 / 2 := by
    have hInv : (35 : ℝ) ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hLe : 28 - 1 / (2 * β) ≤ -1 := by linarith
    exact (Real.exp_le_exp.mpr hLe).trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2le)
  have hBase : ((2 ^ 24 : ℕ) : ℝ) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ≤ Real.exp (27 - 1 / (2 * β)) := by
    calc _ ≤ Real.exp 24 * (Real.exp 2 * Real.exp (-(1 / (2 * β))) * Real.exp 1) :=
          mul_le_mul hPow24 (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4le (Real.exp_pos _).le) (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (27 - 1 / (2 * β)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hEachP : ∀ (k : ℕ) (p : BoxCell L 2),
      (∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k),
        plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) ≤ 2 * (Real.exp (27 - 1 / (2 * β))) ^ k := fun k p => by
    calc _ ≤ ∑ _γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k),
            (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ^ k :=
          Finset.sum_le_sum fun γ hγ => by
            rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← (Finset.mem_filter.mp hγ).2.2]
            exact mul_le_mul_of_nonneg_right (plaqPolyAct0_le L hβ0 hβ γ) (Real.exp_pos _).le
      _ ≤ (2 * ((2 ^ 24 : ℕ) : ℝ) ^ k) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_plaqPolymer_rooted_le L p k) (by positivity)
      _ = 2 * (((2 ^ 24 : ℕ) : ℝ) * (4 * Real.exp (-(1 / (2 * β))) * Real.exp 1)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ ≤ 2 * (Real.exp (27 - 1 / (2 * β))) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase k) (by norm_num)
  have hEachC : ∀ c ∈ suppBd2 L f,
      (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ ball c k,
        ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k),
          plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) ≤ 48000 * r1 := fun c _ => by
    have hK : ∀ k ∈ Finset.Icc 1 M,
        (∑ p ∈ ball c k, ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k),
          plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)) ≤ 24000 * r1 ^ k := fun k hk => by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hPow4 : ((6 * (2 * k + 1) ^ 4 : ℕ) : ℝ) ≤ 12000 * Real.exp (k : ℝ) := by
        have hk4 : (k : ℝ) ^ 4 ≤ 24 * Real.exp (k : ℝ) := by
          have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) 4
          have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
          rw [hfac] at h; linarith
        have h2k : (2 * (k : ℝ) + 1) ^ 4 ≤ 81 * (k : ℝ) ^ 4 := by
          have h1 : (2 * (k : ℝ) + 1) ^ 4 ≤ (3 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          linarith [show (3 * (k : ℝ)) ^ 4 = 81 * (k : ℝ) ^ 4 by ring]
        push_cast; linarith [Real.exp_pos (k : ℝ)]
      calc _ ≤ ∑ _p ∈ ball c k, 2 * (Real.exp (27 - 1 / (2 * β))) ^ k :=
            Finset.sum_le_sum fun p _ => hEachP k p
        _ = ((ball c k).card : ℝ) * (2 * (Real.exp (27 - 1 / (2 * β))) ^ k) := by simp
        _ ≤ (12000 * Real.exp (k : ℝ)) * (2 * (Real.exp (27 - 1 / (2 * β))) ^ k) :=
            mul_le_mul_of_nonneg_right ((by exact_mod_cast card_plaqBall_le L c k : ((ball c k).card : ℝ) ≤ _).trans hPow4)
              (by positivity)
        _ = 24000 * (Real.exp 1 * Real.exp (27 - 1 / (2 * β))) ^ k := by
            rw [mul_pow, ← Real.exp_nat_mul (1 : ℝ) k, mul_one]; ring
        _ = 24000 * r1 ^ k := by
            dsimp only [r1]; rw [← Real.exp_add]; congr 3; ring
    have hGeom : ∑ k ∈ Finset.Icc 1 M, r1 ^ k ≤ 2 * r1 := by
      have hId : ∀ m : ℕ, (1 - r1) * ∑ k ∈ Finset.Icc 1 m, r1 ^ k = r1 - r1 ^ (m + 1) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext k; simp; omega,
            Finset.sum_insert (by simp), mul_add, ih]; ring
      have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 M, r1 ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg (Real.exp_pos _).le k
      nlinarith [hId M, hr1Le, hS0, pow_nonneg (Real.exp_pos (28 - 1 / (2 * β))).le (M + 1)]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 M, 24000 * r1 ^ k := Finset.sum_le_sum hK
      _ = 24000 * ∑ k ∈ Finset.Icc 1 M, r1 ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 24000 * (2 * r1) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
      _ = 48000 * r1 := by ring
  calc ∑ γ ∈ T, plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)
      ≤ ∑ c ∈ suppBd2 L f, ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ ball c k,
          ∑ γ ∈ (Finset.univ : Finset (PlaqPolymer L)).filter (fun γ => p ∈ γ.1 ∧ γ.1.card = k),
            plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hCoverT fun γ _ _ => hNonneg γ).trans
          ((sum_biUnion_le_sum' hNonneg).trans
            (Finset.sum_le_sum fun _ _ => (sum_biUnion_le_sum' hNonneg).trans
              (Finset.sum_le_sum fun _ _ => sum_biUnion_le_sum' hNonneg)))
    _ ≤ ∑ _c ∈ suppBd2 L f, (48000 * r1) := Finset.sum_le_sum hEachC
    _ = (smallBetaPerimeterCoeff β / 2) * ((suppBd2 L f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; unfold smallBetaPerimeterCoeff; dsimp only [r1]; ring

/-- **Volume-Uniform Small-`β` Monopole-Screening Lower Perimeter Bound (`0 < β ≤ 1 / 70`):**
For EVERY finite free-boundary box `Λ_L`, EVERY `0 < β ≤ 1 / 70`, EVERY `α : ℝ`, and EVERY
`f : BCochain ℝ L 2`:
`exp(-(smallBetaPerimeterCoeff β * |supp(d₂ f)|)) ≤ ⟨V_{α, f}⟩_{Λ_L, β} ≤ 1`,
with `smallBetaPerimeterCoeff β = 96000 * exp(28 - 1 / (2β)) → 0` as `β → 0⁺`.

Note: At small `β` only this lower perimeter bound and the exact upper bound `≤ 1` are proved
(implying `⟨V_{α, f}⟩ → 1` as `β → 0⁺` for fixed loops); no nontrivial `< 1` upper bound is claimed. -/
theorem u1ThooftExpect_smallBeta_perimeter_bound (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 70) (α : ℝ) (f : BCochain ℝ L 2) :
    Real.exp (-(smallBetaPerimeterCoeff β * ((suppBd2 L f).card : ℝ))) ≤
      u1ThooftExpect L β α f ∧ u1ThooftExpect L β α f ≤ 1 := by
  refine ⟨?_, u1ThooftExpect_le_one L hβ0 α f⟩
  let T : Finset (PlaqPolymer L) := Finset.univ.filter fun γ =>
    ∃ c ∈ suppBd2 L f, inSubBox (polyMin2 γ) (polyMax2 γ) c
  have hKP0 := koteckyPreiss_plaqPolyAct0 L hβ0 hβ
  have hKPCos : KoteckyPreissCond (@incompat2 L) (fun γ => (plaqPolyActCos L β α f γ : ℂ))
      (fun γ => (γ.1.card : ℝ)) Finset.univ :=
    ⟨hKP0.1, fun γ hγ => (Finset.sum_le_sum fun γ' _ => mul_le_mul_of_nonneg_right (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (plaqPolyAct0_nonneg L β γ')]
      exact abs_plaqPolyActCos_le L hβ0 α f γ') (Real.exp_nonneg _)).trans (hKP0.2 γ hγ)⟩
  have hAgree : polymerZR incompat2 (plaqPolyActCos L β α f) (Finset.univ \ T) =
      polymerZR incompat2 (plaqPolyAct0 L β) (Finset.univ \ T) := by
    unfold polymerZR; refine Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ => ?_
    have hNotT : γ ∉ T := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)).2
    refine plaqPolyActCos_eq_act0_of_avoids_suppBd2 L β α f γ fun c hc => ?_
    by_contra hne
    exact hNotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hc⟩)
  set Zcos := polymerZR incompat2 (plaqPolyActCos L β α f) Finset.univ
  set Zcos' := polymerZR incompat2 (plaqPolyActCos L β α f) (Finset.univ \ T)
  set Z0 := polymerZR incompat2 (plaqPolyAct0 L β) Finset.univ
  set Z0' := polymerZR incompat2 (plaqPolyAct0 L β) (Finset.univ \ T)
  set ST := ∑ γ ∈ T, plaqPolyAct0 L β γ * Real.exp (γ.1.card : ℝ)
  have hB0 := polymerZR_sdiff_ratio_bounds (@incompat2_refl L) (@incompat2_symm L) hKP0 (Finset.subset_univ T)
  have hBCos := polymerZR_sdiff_ratio_bounds (@incompat2_refl L) (@incompat2_symm L) hKPCos (Finset.subset_univ T)
  have hPosCos : 0 < Zcos :=
    (polymerZR_pos_and_erase_bounds (@incompat2_refl L) (@incompat2_symm L) hKPCos Finset.univ Finset.Subset.rfl).1
  have hPos0 : 0 < Z0 :=
    (polymerZR_pos_and_erase_bounds (@incompat2_refl L) (@incompat2_symm L) hKP0 Finset.univ Finset.Subset.rfl).1
  have hPosSdiff : 0 < Z0' :=
    (polymerZR_pos_and_erase_bounds (@incompat2_refl L) (@incompat2_symm L) hKP0 (Finset.univ \ T) Finset.sdiff_subset).1
  have hSumCosLe : (∑ γ ∈ T, |plaqPolyActCos L β α f γ| * Real.exp (γ.1.card : ℝ)) ≤ ST :=
    Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right (abs_plaqPolyActCos_le L hβ0 α f γ) (Real.exp_pos _).le
  have hSum0Eq : (∑ γ ∈ T, |plaqPolyAct0 L β γ| * Real.exp (γ.1.card : ℝ)) = ST :=
    Finset.sum_congr rfl fun γ _ => by rw [abs_of_nonneg (plaqPolyAct0_nonneg L β γ)]
  have hTSum : ST ≤ (smallBetaPerimeterCoeff β / 2) * ((suppBd2 L f).card : ℝ) :=
    sum_plaqPolyAct0_hitting_le L hβ0 hβ f
  rw [u1ThooftExpect_eq_polymerZR_ratio L hβ0 α f]
  change Real.exp (-(smallBetaPerimeterCoeff β * ((suppBd2 L f).card : ℝ))) ≤ Zcos / Z0
  have hEq' : Zcos' = Z0' := hAgree
  have hPosCos' : 0 < Zcos' := hEq' ▸ hPosSdiff
  have hSplit : Zcos / Z0 = (Zcos / Zcos') * (Z0' / Z0) := by
    rw [hEq']; field_simp [hPosSdiff.ne', hPos0.ne']
  have hF1 : Real.exp (-ST) ≤ Zcos / Zcos' := by
    rw [← inv_div, Real.exp_neg]
    exact inv_anti₀ (div_pos hPosCos' hPosCos) (hBCos.2.trans (Real.exp_le_exp.mpr hSumCosLe))
  have hF2 : Real.exp (-ST) ≤ Z0' / Z0 := by
    rw [hSum0Eq] at hB0; exact hB0.1
  rw [hSplit]
  calc Real.exp (-(smallBetaPerimeterCoeff β * ((suppBd2 L f).card : ℝ)))
      ≤ Real.exp (-(2 * ST)) := Real.exp_le_exp.mpr (by linarith only [hTSum])
    _ = Real.exp (-ST) * Real.exp (-ST) := by rw [← Real.exp_add, show -(2 * ST) = -ST + -ST by ring]
    _ ≤ (Zcos / Zcos') * (Z0' / Z0) :=
        mul_le_mul hF1 hF2 (Real.exp_pos _).le (div_nonneg hPosCos.le hPosCos'.le)

end SmallBetaScreening

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
