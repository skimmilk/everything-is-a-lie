/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPolymerFactor

/-!
# Kotecký–Preiss Decay & Master Small-`β` Exponential Decay Bound

Verifies the Kotecký–Preiss decay condition (`PolymerCluster.KoteckyPreissDecayCond`) for closed
`ℤ_N` surface polymers at `0 ≤ β ≤ betaConf N` and derives the volume-uniform exponential decay
bound for any Gauss-law-constrained character ratio:
1. `sum_closedPolys_touching_plaq_le`: single-plaquette pinned sum `≤ 1 / 50`.
2. `sum_closedPolys_touching_plaq_card_ge_le`: pinned tail sum for `M ≤ |γ|` bounded by `4 * (9 / 1024)^M`.
3. `closedPolys_koteckyPreissDecay`: `KoteckyPreissDecayCond` with `a γ = |γ| / 2`, `b γ = |γ|` (strict margin `δ = 1 / 2`).
4. `polymerZ_excl_ratio_le`: `‖Z(Λ \ exclPolys) / Z(Λ)‖ ≤ 2^{|P_J|} · exp(|κ₀|)`.
5. `charRatio_norm_le_of_area_bound`: `‖charNum / charDen‖ ≤ 2^{2|P_J| + 1} · (qConf N β)^{A_min}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

section PolymerBounds

variable {Plaq Link : Type*} [DecidableEq Plaq]

/-- Number of valid charged surfaces in `Pset` with a given plaquette support `S` is at most
`(N - 1)^|S|`. -/
lemma card_validSurfs_with_supp_le {N : ℕ} [NeZero N] (Pset S : Finset Plaq) :
    ((Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.filter
      (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card ≤ (N - 1) ^ S.card := by
  classical
  let NZ := { a : ZMod N // a ≠ 0 }
  have hCardNZ : Fintype.card NZ = N - 1 := by
    have hF : (Finset.univ.filter (fun a : ZMod N => a ≠ 0)).card = N - 1 := by
      have : Finset.univ.filter (fun a : ZMod N => a ≠ 0) = (Finset.univ : Finset (ZMod N)).erase 0 := by
        ext a; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simpa [NZ, Fintype.card_subtype] using hF
  let F := (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.filter
    (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)
  let mkG (v : { p // p ∈ S } → NZ) : SurfPoly Plaq N :=
    S.attach.image fun p => (p.1, (v p).1)
  have hSurj : ∀ γ ∈ F, ∃ v : { p // p ∈ S } → NZ, mkG v = γ := by
    intro γ hγ
    rcases (Finset.mem_filter.mp hγ).2 with ⟨hV, hS⟩
    have hEx : ∀ p : { p // p ∈ S }, ∃ a : NZ, (p.1, a.1) ∈ γ := fun ⟨p, hp⟩ => by
      rw [← hS] at hp
      rcases Finset.mem_image.mp hp with ⟨⟨q, a⟩, hqa, hqp⟩
      dsimp only at hqp; subst hqp
      exact ⟨⟨a, (hV.1 _ hqa).2⟩, hqa⟩
    choose v hv using hEx
    refine ⟨v, ?_⟩
    ext ⟨p, a⟩; simp only [mkG, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩; exact hv ⟨q, hq⟩
    · intro hpa
      have hpS : p ∈ S := hS ▸ Finset.mem_image.mpr ⟨(p, a), hpa, rfl⟩
      exact ⟨p, hpS, rfl, hV.2 _ (hv ⟨p, hpS⟩) _ hpa rfl⟩
  have hSub : F ⊆ Finset.univ.image mkG := fun γ hγ => by
    rcases hSurj γ hγ with ⟨v, rfl⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  calc F.card ≤ (Finset.univ.image mkG).card := Finset.card_le_card hSub
    _ ≤ (Finset.univ : Finset ({ p // p ∈ S } → NZ)).card := Finset.card_image_le
    _ = (N - 1) ^ S.card := by simp [hCardNZ]

private lemma geom_tail_le_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hqLt : q < 1) (A B : ℕ) :
    ∑ m ∈ Finset.Icc A B, q ^ m ≤ q ^ A / (1 - q) := by
  by_cases hAB : A ≤ B
  · have hEq : ∑ m ∈ Finset.Icc A B, q ^ m = q ^ A * ∑ k ∈ Finset.range (B - A + 1), q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - A)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨A + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by
          have h1 : A ≤ m := (Finset.mem_Icc.mp hm).1
          rw [← pow_add, Nat.add_sub_of_le h1])
    rw [hEq, geom_sum_eq (by linarith : q ≠ 1)]
    have h1q : 0 < 1 - q := by linarith
    have hLe : (q ^ (B - A + 1) - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ (B - A + 1) - 1) / (q - 1) = (1 - q ^ (B - A + 1)) / (1 - q) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (B - A + 1)]) h1q.le
    calc q ^ A * ((q ^ (B - A + 1) - 1) / (q - 1)) ≤ q ^ A * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hLe (pow_nonneg hq0 A)
      _ = q ^ A / (1 - q) := by ring
  · have hEmp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 A) (by linarith)

lemma geom_tail_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hqHalf : q ≤ 1 / 2) (A B : ℕ) :
    ∑ m ∈ Finset.Icc A B, q ^ m ≤ 2 * q ^ A := by
  have h1 := geom_tail_le_div_one_sub hq0 (by linarith) A B
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  calc ∑ m ∈ Finset.Icc A B, q ^ m ≤ q ^ A / (1 - q) := h1
    _ ≤ q ^ A / (1 / 2) := div_le_div_of_nonneg_left (pow_nonneg hq0 A) (by norm_num) h1q
    _ = 2 * q ^ A := by ring

/-- Single-plaquette pinned closed-polymer tail sum bound for polymers of size `M ≤ |γ|`:
`∑_{γ ∈ Λ, q ∈ surfSupp γ, M ≤ |γ|} ‖z(γ)‖ · exp(2 |γ|) ≤ 2 · (9 / 1024)^M / (1 - 9 / 1024)`. -/
lemma sum_closedPolys_touching_plaq_card_ge_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ) (q : Plaq) (M : ℕ) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ ∧ M ≤ γ.card),
      ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) ≤
      2 * (9 / 1024 : ℝ) ^ M / (1 - 9 / 1024) := by
  classical
  intro Λ
  let U := (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset
  set r : ℝ := (2 ^ 24 : ℝ) * Real.exp 2 * ((N - 1 : ℕ) : ℝ) * (Real.exp β - 1)
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hr0 : 0 ≤ r := by
    have : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ0]
    positivity
  have hExp2 : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hE := exp_one_le_three
    have hE0 := (Real.exp_pos 1).le
    nlinarith
  have hrLe : r ≤ 9 / 1024 := by
    have hSub := exp_sub_one_le_of_le_betaConf hN hβ1
    calc r ≤ (2 ^ 24 : ℝ) * 9 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) := by
          have hA : (2 ^ 24 : ℝ) * Real.exp 2 * ((N - 1 : ℕ) : ℝ) ≤ (2 ^ 24 : ℝ) * 9 * ((N - 1 : ℕ) : ℝ) := by
            gcongr
          calc r ≤ (2 ^ 24 : ℝ) * Real.exp 2 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hSub (by positivity)
            _ ≤ (2 ^ 24 : ℝ) * 9 * ((N - 1 : ℕ) : ℝ) * (1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 9 / 1024 := by field_simp [hNm1.ne']; norm_num
  let bySize (m : ℕ) := (Λ.filter (fun γ => q ∈ surfSupp γ ∧ M ≤ γ.card)).filter (fun γ => γ.card = m)
  have hPart : Λ.filter (fun γ => q ∈ surfSupp γ ∧ M ≤ γ.card) = (Finset.Icc M Pset.card).biUnion bySize := by
    ext γ; simp only [bySize, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hγΛ, hqγ, hMγ⟩
      rcases Finset.mem_filter.mp hγΛ with ⟨_, _, hV, _, _⟩
      have hSub : surfSupp γ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV.1 x hx).1
      exact ⟨γ.card, ⟨hMγ, (card_surfSupp_eq hV) ▸ Finset.card_le_card hSub⟩, ⟨hγΛ, hqγ, hMγ⟩, rfl⟩
    · rintro ⟨_, _, h1, _⟩; exact h1
  have hDisj : (Finset.Icc M Pset.card : Set ℕ).PairwiseDisjoint bySize := fun m₁ _ m₂ _ hne =>
    Finset.disjoint_left.mpr fun γ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hPart, Finset.sum_biUnion hDisj]
  have hEachM : ∀ m ∈ Finset.Icc M Pset.card,
      (∑ γ ∈ bySize m, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))) ≤ 2 * r ^ m := by
    intro m _
    let FC := frontierClusters nbrs Pset {q} m
    have hSubFC : bySize m ⊆ FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨h1, hCard⟩
      rcases Finset.mem_filter.mp h1 with ⟨hγΛ, hqγ, _⟩
      rcases Finset.mem_filter.mp hγΛ with ⟨hγU, _, hV, hConn, _⟩
      have hSubP : surfSupp γ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV.1 x hx).1
      have hMemFC : surfSupp γ ∈ FC := mem_frontierClusters_iff.mpr
        ⟨hSubP, (card_surfSupp_eq hV).trans hCard, fun p hp => ⟨q, hqγ, Finset.mem_singleton_self q, hConn q hqγ p hp⟩⟩
      exact Finset.mem_biUnion.mpr ⟨surfSupp γ, hMemFC, Finset.mem_filter.mpr ⟨hγU, hV, rfl⟩⟩
    have hTermLe : ∀ γ ∈ bySize m,
        ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) ≤ ((Real.exp β - 1) * Real.exp 2) ^ m := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨h1, hCard⟩
      have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.1
      rw [hCard, mul_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ) 2]
      exact mul_le_mul_of_nonneg_right (hCard ▸ norm_surfActivity_le hN hβ0 hV) (Real.exp_nonneg _)
    have hCardBySize : (bySize m).card ≤ 2 * (2 ^ 24) ^ m * (N - 1) ^ m := by
      calc (bySize m).card
          ≤ (FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_le_card hSubFC
        _ ≤ ∑ S ∈ FC, (U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ FC, (N - 1) ^ m := Finset.sum_le_sum fun S hS => by
              rw [← (mem_frontierClusters_iff.mp hS).2.1]
              exact card_validSurfs_with_supp_le Pset S
        _ = FC.card * (N - 1) ^ m := by simp
        _ ≤ (2 ^ ({q} : Finset Plaq).card * (2 ^ 24) ^ m) * (N - 1) ^ m :=
              Nat.mul_le_mul_right _ (card_frontierClusters_le hDeg Pset m {q})
        _ = 2 * (2 ^ 24) ^ m * (N - 1) ^ m := by simp
    calc (∑ γ ∈ bySize m, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)))
        ≤ ∑ _γ ∈ bySize m, ((Real.exp β - 1) * Real.exp 2) ^ m := Finset.sum_le_sum hTermLe
      _ = ((bySize m).card : ℝ) * ((Real.exp β - 1) * Real.exp 2) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (2 ^ 24) ^ m * (N - 1) ^ m : ℕ) : ℝ) * ((Real.exp β - 1) * Real.exp 2) ^ m := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hCardBySize) ?_
            have : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ0]
            positivity
      _ = 2 * r ^ m := by simp only [r]; push_cast; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  calc (∑ m ∈ Finset.Icc M Pset.card, ∑ γ ∈ bySize m, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)))
      ≤ ∑ m ∈ Finset.Icc M Pset.card, 2 * r ^ m := Finset.sum_le_sum hEachM
    _ = 2 * ∑ m ∈ Finset.Icc M Pset.card, r ^ m := by rw [Finset.mul_sum]
    _ ≤ 2 * (r ^ M / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_tail_le_div_one_sub hr0 (by linarith) M Pset.card) (by norm_num)
    _ ≤ 2 * ((9 / 1024 : ℝ) ^ M / (1 - 9 / 1024)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hr0 hrLe M) (by norm_num) (by linarith)
    _ = 2 * (9 / 1024 : ℝ) ^ M / (1 - 9 / 1024) := by ring

/-- Single-plaquette pinned closed-polymer sum bound:
for `2 ≤ N`, `0 ≤ β ≤ betaConf N`, and `∀ p, (nbrs p).card ≤ 24`,
`∑_{γ ∈ Λ, q ∈ surfSupp γ} ‖z(γ)‖ · exp(2 |γ|) ≤ 1 / 50`. -/
lemma sum_closedPolys_touching_plaq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ) (q : Plaq) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ),
      ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) ≤ 1 / 50 := by
  classical
  intro Λ
  have hEq : Λ.filter (fun γ => q ∈ surfSupp γ) = Λ.filter (fun γ => q ∈ surfSupp γ ∧ 1 ≤ γ.card) := by
    ext γ; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hΛ, hq⟩; exact ⟨hΛ, hq, Finset.card_pos.mpr (Finset.mem_filter.mp hΛ).2.1⟩
    · rintro ⟨hΛ, hq, _⟩; exact ⟨hΛ, hq⟩
  rw [hEq]
  calc _ ≤ 2 * (9 / 1024 : ℝ) ^ 1 / (1 - 9 / 1024) :=
        sum_closedPolys_touching_plaq_card_ge_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q 1
    _ ≤ 1 / 50 := by norm_num

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [Finset.sum_nonneg (s := s ∩ t) fun x _ => hf x]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s : Finset α) (g : α → Finset β) :
    ∑ y ∈ s.biUnion g, f y ≤ ∑ x ∈ s, ∑ y ∈ g x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf _ _).trans (add_le_add le_rfl ih)

/-- **Kotecký–Preiss Decay Condition for Closed `ℤ_N` Surface Polymers (`0 ≤ β ≤ betaConf N`):**
holds with `a γ = |γ| / 2`, `b γ = |γ|` (strict margin `δ = 1 / 2` on every polymer). -/
theorem closedPolys_koteckyPreissDecay {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ) :
    KoteckyPreissDecayCond (surfIncompat nbrs) (surfActivity N β)
      (fun γ => (γ.card : ℝ) / 2) (fun γ => (γ.card : ℝ)) (closedPolys nbrs Pset Lfree inc N) := by
  classical
  set Λ := closedPolys nbrs Pset Lfree inc N
  refine ⟨fun _ _ => by positivity, fun _ _ => Nat.cast_nonneg _, fun γ hγ => ?_⟩
  have hNe : γ.Nonempty := (Finset.mem_filter.mp hγ).2.1
  have hV : IsValidSurf Pset γ := (Finset.mem_filter.mp hγ).2.2.1
  have hSub : closedNbhd (surfIncompat nbrs) Λ γ ⊆
      (surfSupp γ).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ' => q ∈ surfSupp γ') := by
    intro γ' hγ'
    rcases Finset.mem_filter.mp hγ' with ⟨hγ'Λ, hInc⟩
    rcases hInc with rfl | ⟨p, hp, q, hq, hEq | hAdj⟩
    · rcases hNe with ⟨x, hx⟩
      have hxS : x.1 ∈ surfSupp γ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, hxS, Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_insert_self _ _,
        Finset.mem_filter.mpr ⟨hγ'Λ, hxS⟩⟩⟩
    · subst hEq
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_insert_self _ _,
        Finset.mem_filter.mpr ⟨hγ'Λ, hq⟩⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_of_mem hAdj,
        Finset.mem_filter.mpr ⟨hγ'Λ, hq⟩⟩⟩
  have hNonneg : ∀ γ' : SurfPoly Plaq N,
      0 ≤ ‖surfActivity N β γ'‖ * Real.exp ((γ'.card : ℝ) / 2 + (γ'.card : ℝ)) := fun _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hLe2 : ∀ γ' : SurfPoly Plaq N,
      ‖surfActivity N β γ'‖ * Real.exp ((γ'.card : ℝ) / 2 + (γ'.card : ℝ)) ≤
      ‖surfActivity N β γ'‖ * Real.exp (2 * (γ'.card : ℝ)) := fun γ' =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ'.card])) (norm_nonneg _)
  calc ∑ γ' ∈ closedNbhd (surfIncompat nbrs) Λ γ, ‖surfActivity N β γ'‖ * Real.exp ((γ'.card : ℝ) / 2 + (γ'.card : ℝ))
      ≤ ∑ γ' ∈ (surfSupp γ).biUnion (fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ' => q ∈ surfSupp γ')),
          ‖surfActivity N β γ'‖ * Real.exp ((γ'.card : ℝ) / 2 + (γ'.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hNonneg _
    _ ≤ ∑ p ∈ surfSupp γ, ∑ q ∈ insert p (nbrs p),
          ∑ γ' ∈ Λ.filter (fun γ' => q ∈ surfSupp γ'), ‖surfActivity N β γ'‖ * Real.exp (2 * (γ'.card : ℝ)) := by
        refine (sum_biUnion_le_of_nonneg hNonneg _ _).trans
          (Finset.sum_le_sum fun p _ => (sum_biUnion_le_of_nonneg hNonneg _ _).trans ?_)
        exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun γ' _ => hLe2 γ'
    _ ≤ ∑ p ∈ surfSupp γ, ∑ _q ∈ insert p (nbrs p), (1 / 50 : ℝ) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          sum_closedPolys_touching_plaq_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q
    _ ≤ ∑ _p ∈ surfSupp γ, (25 : ℝ) * (1 / 50) := Finset.sum_le_sum fun p _ => by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have : (insert p (nbrs p)).card ≤ 25 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hDeg p))
        exact_mod_cast this
    _ = ((surfSupp γ).card : ℝ) * (25 * (1 / 50)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (γ.card : ℝ) / 2 := by rw [card_surfSupp_eq hV]; ring

/-- Volume-uniform deletion ratio bound for `exclPolys nbrs Λ P_J κ₀`. -/
lemma polymerZ_excl_ratio_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Pset : Finset Plaq) (Lfree : Finset Link) (inc : Plaq → Link → ℤ)
    (P_J : Finset Plaq) {κ₀ : SurfPoly Plaq N} (hV0 : IsValidSurf Pset κ₀) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
      polymerZ (surfIncompat nbrs) (surfActivity N β) Λ‖ ≤
      (2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ) := by
  classical
  intro Λ
  have hKP := (closedPolys_koteckyPreissDecay hN hβ0 hβ1 nbrs hDeg Pset Lfree inc).toKoteckyPreissCond
  have hExclSub : exclPolys nbrs Λ P_J κ₀ ⊆ Λ := fun γ hγ => (Finset.mem_filter.mp hγ).1
  have hRatio := polymerZ_sdiff_ratio_le (surfIncompat_refl nbrs) (surfIncompat_symm hSymm) hKP hExclSub
  have hSub : exclPolys nbrs Λ P_J κ₀ ⊆
      (P_J.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) ∪
      ((surfSupp κ₀).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγΛ, ⟨q, hq, hqPJ⟩ | ⟨p, hp, q, hq, hEq | hAdj⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hqPJ, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩)
    · subst hEq
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_of_mem hAdj, Finset.mem_filter.mpr ⟨hγΛ, hq⟩⟩⟩)
  have hLe2 : ∀ γ : SurfPoly Plaq N, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) := fun γ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (norm_nonneg _)
  have hNonneg : ∀ γ : SurfPoly Plaq N, 0 ≤ ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) := fun _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hSumLe : ∑ γ ∈ exclPolys nbrs Λ P_J κ₀, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2) ≤
      (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) := by
    calc ∑ γ ∈ exclPolys nbrs Λ P_J κ₀, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2)
        ≤ ∑ γ ∈ exclPolys nbrs Λ P_J κ₀, ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum fun γ _ => hLe2 γ
      _ ≤ ∑ γ ∈ (P_J.biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)) ∪
            ((surfSupp κ₀).biUnion fun p => (insert p (nbrs p)).biUnion fun q => Λ.filter (fun γ => q ∈ surfSupp γ)),
            ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => hNonneg _
      _ ≤ (∑ q ∈ P_J, ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ), ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))) +
          (∑ p ∈ surfSupp κ₀, ∑ q ∈ insert p (nbrs p),
            ∑ γ ∈ Λ.filter (fun γ => q ∈ surfSupp γ), ‖surfActivity N β γ‖ * Real.exp (2 * (γ.card : ℝ))) :=
          (sum_union_le_of_nonneg hNonneg _ _).trans (add_le_add
            (sum_biUnion_le_of_nonneg hNonneg _ _)
            ((sum_biUnion_le_of_nonneg hNonneg _ _).trans
              (Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg hNonneg _ _)))
      _ ≤ (∑ _q ∈ P_J, (1 / 50 : ℝ)) + (∑ p ∈ surfSupp κ₀, ∑ _q ∈ insert p (nbrs p), (1 / 50 : ℝ)) :=
          add_le_add
            (Finset.sum_le_sum fun q _ => sum_closedPolys_touching_plaq_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q)
            (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
              sum_closedPolys_touching_plaq_le hN hβ0 hβ1 nbrs hDeg Pset Lfree inc q)
      _ ≤ (P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ) := by
          have h1 : (∑ _q ∈ P_J, (1 / 50 : ℝ)) ≤ (P_J.card : ℝ) * (1 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; linarith [Nat.cast_nonneg (α := ℝ) P_J.card]
          have h2 : (∑ p ∈ surfSupp κ₀, ∑ _q ∈ insert p (nbrs p), (1 / 50 : ℝ)) ≤ (κ₀.card : ℝ) := by
            calc _ ≤ ∑ _p ∈ surfSupp κ₀, (25 : ℝ) * (1 / 50) := Finset.sum_le_sum fun p _ => by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                    have : (insert p (nbrs p)).card ≤ 25 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hDeg p))
                    exact_mod_cast this
              _ = ((surfSupp κ₀).card : ℝ) * (25 * (1 / 50)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (κ₀.card : ℝ) := by rw [card_surfSupp_eq hV0]; linarith [Nat.cast_nonneg (α := ℝ) κ₀.card]
          linarith
  have hExpHalf : Real.exp (1 / 2) ≤ 2 := by
    have hSq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 2 * 2 := by
      rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [exp_one_le_three]
    nlinarith [Real.exp_pos (1 / 2)]
  calc ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) Λ‖
      ≤ Real.exp (∑ γ ∈ exclPolys nbrs Λ P_J κ₀, ‖surfActivity N β γ‖ * Real.exp ((γ.card : ℝ) / 2)) := hRatio
    _ ≤ Real.exp ((P_J.card : ℝ) * (1 / 2) + (κ₀.card : ℝ)) := Real.exp_le_exp.mpr hSumLe
    _ = (Real.exp (1 / 2)) ^ P_J.card * Real.exp (κ₀.card : ℝ) := by
        rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ (2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hExpHalf _) (Real.exp_nonneg _)

/-- **Master Small-`β` Exponential Decay Theorem (Volume-Uniform across All BCs):**
if every open source cluster `κ₀` satisfying `∂κ₀ + J = 0` on `Lfree` has `A_min ≤ κ₀.card`, then
for `2 ≤ N`, `0 ≤ β ≤ betaConf N`:
`‖charNum / charDen‖ ≤ 2^{2|P_J| + 1} · (qConf N β)^{A_min}`. -/
theorem charRatio_norm_le_of_area_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (Lfree : Finset Link) (Pset : Finset Plaq) (inc : Plaq → Link → ℤ)
    (hAdj : ∀ p ∈ Pset, ∀ q ∈ Pset, q ≠ p → (∃ e ∈ Lfree, inc p e ≠ 0 ∧ inc q e ≠ 0) → q ∈ nbrs p)
    (P_J : Finset Plaq) (J : Link → ZMod N)
    (hPJ : ∀ e ∈ Lfree, J e ≠ 0 → ∀ p ∈ Pset, inc p e ≠ 0 → p ∈ P_J)
    (A_min : ℕ) (hMin : ∀ κ₀ ∈ openClusters nbrs Pset Lfree inc P_J N J, A_min ≤ κ₀.card) :
    ‖(∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J e = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) /
      (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ))‖ ≤
    (2 : ℝ) ^ (2 * P_J.card + 1) * (qConf N β) ^ A_min := by
  classical
  set Λ := closedPolys nbrs Pset Lfree inc N
  set O := openClusters nbrs Pset Lfree inc P_J N J
  let U := (Pset ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset
  rw [charSum_eq_open_mul_polymerZ hN β nbrs hSymm Lfree Pset inc hAdj P_J J hPJ,
    charDen_eq_polymerZ hN β nbrs hSymm Lfree Pset inc hAdj, Finset.sum_div]
  have hTri : ‖∑ κ₀ ∈ O, surfActivity N β κ₀ *
        polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
        polymerZ (surfIncompat nbrs) (surfActivity N β) Λ‖ ≤
      ∑ κ₀ ∈ O, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ₀ hκ₀ => ?_)
    have hV0 := (Finset.mem_filter.mp hκ₀).2.1
    rw [mul_div_assoc, norm_mul]
    calc ‖surfActivity N β κ₀‖ *
          ‖polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) /
            polymerZ (surfIncompat nbrs) (surfActivity N β) Λ‖
        ≤ (Real.exp β - 1) ^ κ₀.card * ((2 : ℝ) ^ P_J.card * Real.exp (κ₀.card : ℝ)) :=
          mul_le_mul (norm_surfActivity_le hN hβ0 hV0)
            (polymerZ_excl_ratio_le hN hβ0 hβ1 nbrs hSymm hDeg Pset Lfree inc P_J hV0)
            (norm_nonneg _) (pow_nonneg (by linarith [Real.one_le_exp hβ0]) _)
      _ = (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
  let bySize (m : ℕ) := O.filter (fun κ₀ => κ₀.card = m)
  have hPart : O = (Finset.Icc A_min Pset.card).biUnion bySize := by
    ext κ₀; simp only [bySize, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hκ₀
      have hV0 := (Finset.mem_filter.mp hκ₀).2.1
      have hSub : surfSupp κ₀ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV0.1 x hx).1
      exact ⟨κ₀.card, ⟨hMin κ₀ hκ₀, (card_surfSupp_eq hV0) ▸ Finset.card_le_card hSub⟩, hκ₀, rfl⟩
    · rintro ⟨_, _, h1, _⟩; exact h1
  have hDisj : (Finset.Icc A_min Pset.card : Set ℕ).PairwiseDisjoint bySize := fun m₁ _ m₂ _ hne =>
    Finset.disjoint_left.mpr fun κ₀ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hEachM : ∀ m ∈ Finset.Icc A_min Pset.card,
      (∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card) ≤
      (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m := by
    intro m _
    let FC := frontierClusters nbrs Pset P_J m
    have hSubFC : bySize m ⊆ FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S) := by
      intro κ₀ hκ₀
      rcases Finset.mem_filter.mp hκ₀ with ⟨hO, hCard⟩
      rcases Finset.mem_filter.mp hO with ⟨hU, hV0, hReach, _⟩
      have hSubP : surfSupp κ₀ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV0.1 x hx).1
      have hMemFC : surfSupp κ₀ ∈ FC := mem_frontierClusters_iff.mpr
        ⟨hSubP, (card_surfSupp_eq hV0).trans hCard, hReach⟩
      exact Finset.mem_biUnion.mpr ⟨surfSupp κ₀, hMemFC, Finset.mem_filter.mpr ⟨hU, hV0, rfl⟩⟩
    have hCardBySize : (bySize m).card ≤ 2 ^ P_J.card * (2 ^ 24) ^ m * (N - 1) ^ m := by
      calc (bySize m).card
          ≤ (FC.biUnion fun S => U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_le_card hSubFC
        _ ≤ ∑ S ∈ FC, (U.filter (fun γ => IsValidSurf Pset γ ∧ surfSupp γ = S)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ FC, (N - 1) ^ m := Finset.sum_le_sum fun S hS => by
              rw [← (mem_frontierClusters_iff.mp hS).2.1]
              exact card_validSurfs_with_supp_le Pset S
        _ = FC.card * (N - 1) ^ m := by simp
        _ ≤ (2 ^ P_J.card * (2 ^ 24) ^ m) * (N - 1) ^ m :=
              Nat.mul_le_mul_right _ (card_frontierClusters_le hDeg Pset m P_J)
    have hEqSum : ∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card =
        ((bySize m).card : ℝ) * ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun κ₀ hκ₀ => by rw [(Finset.mem_filter.mp hκ₀).2]
    rw [hEqSum]
    calc ((bySize m).card : ℝ) * ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m)
        ≤ ((2 ^ P_J.card * (2 ^ 24) ^ m * (N - 1) ^ m : ℕ) : ℝ) *
            ((2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ m) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hCardBySize) ?_
          have : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ0]
          positivity
      _ = (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m := by
          unfold qConf; push_cast
          rw [two_mul, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
  calc ‖_‖ ≤ ∑ κ₀ ∈ O, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := hTri
    _ = ∑ m ∈ Finset.Icc A_min Pset.card,
          ∑ κ₀ ∈ bySize m, (2 : ℝ) ^ P_J.card * ((Real.exp β - 1) * Real.exp 1) ^ κ₀.card := by
        rw [hPart, Finset.sum_biUnion hDisj]
    _ ≤ ∑ m ∈ Finset.Icc A_min Pset.card, (2 : ℝ) ^ (2 * P_J.card) * (qConf N β) ^ m :=
        Finset.sum_le_sum hEachM
    _ = (2 : ℝ) ^ (2 * P_J.card) * ∑ m ∈ Finset.Icc A_min Pset.card, (qConf N β) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (2 * P_J.card) * (2 * (qConf N β) ^ A_min) :=
        mul_le_mul_of_nonneg_left (geom_tail_le_two_mul (qConf_nonneg N hβ0) (qConf_le_half hN hβ1) _ _) (by positivity)
    _ = (2 : ℝ) ^ (2 * P_J.card + 1) * (qConf N β) ^ A_min := by rw [pow_succ]; ring

end PolymerBounds

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
