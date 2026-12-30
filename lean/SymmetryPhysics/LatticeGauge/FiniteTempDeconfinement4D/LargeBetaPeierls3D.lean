/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.Box3Contours

/-!
# Large-`β` 3D Peierls Order for the Effective `ℤ_N` Spin Model on `[0, M)^3`

Establishes the uniform-in-`M` Peierls ordering theorems for the 3D effective `ℤ_N` spin model
(`N ≥ 2`, `N_τ ≥ 1`) with explicit threshold
`betaDeconf Nτ N = log(11059200 · N_τ · (N - 1)²) / (1 - cos(2π / N))`:
1. `peierls_q_le_of_ge_betaDeconf`: for `β ≥ betaDeconf Nτ N`,
   `110592 · (N - 1) · etaEff Nτ N β ≤ 1 / 50`.
2. `spin3D_ne_prob_le_quarter`: unified 3D Peierls contour-erasure bound `ℙ_Ω(σ x ≠ σ y) ≤ 1/4`.
3. `spinFreeExpect3D_cos_diff_ge_half` and `spinColdExpect3D_cos_ge_half`: uniform `≥ 1/2`
   ordering for free and cold boundary conditions on `[0, M)^3`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

/-! ### 1. Explicit Large-`β` Threshold `betaDeconf(N_τ, N)` & Frustration Bound -/

/-- Explicit large-`β` deconfinement coupling threshold for 4D finite-temperature `ℤ_N` LGT at
fixed `N_τ ≥ 1`, `N ≥ 2`: grows as `O(log N_τ)` in `N_τ` and `O(N² log N)` in `N`. -/
def betaDeconf (Nτ N : ℕ) : ℝ :=
  Real.log (11059200 * (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2) /
    (1 - Real.cos (2 * Real.pi / (N : ℝ)))

lemma betaDeconf_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) : 0 < betaDeconf Nτ N := by
  unfold betaDeconf
  have hNτ : (1 : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hNm1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  have hArg : (1 : ℝ) < 11059200 * (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact div_pos (Real.log_pos hArg) (one_sub_cos_two_pi_div_pos hN)

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - t := by linarith
  have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) hpos]; exact h1
  have hInv : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hpos]; nlinarith
  linarith

/-- For every `β ≥ betaDeconf Nτ N`, the Peierls contraction factor satisfies
`110592 * (N - 1) * etaEff Nτ N β ≤ 1 / 50`. -/
lemma peierls_q_le_of_ge_betaDeconf {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) :
    110592 * ((N - 1 : ℕ) : ℝ) * etaEff Nτ N β ≤ 1 / 50 := by
  set Δ : ℝ := 1 - Real.cos (2 * Real.pi / (N : ℝ))
  have hΔ : 0 < Δ := one_sub_cos_two_pi_div_pos hN
  have hNτ : (1 : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hNm1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  set A : ℝ := 11059200 * (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2
  have hApos : 0 < A := by positivity
  have hMul : Real.log A ≤ β * Δ := by
    unfold betaDeconf at hβ; exact (div_le_iff₀ hΔ).mp hβ
  have hExpGe : A ≤ Real.exp (β * Δ) := by
    calc A = Real.exp (Real.log A) := (Real.exp_log hApos).symm
      _ ≤ Real.exp (β * Δ) := Real.exp_le_exp.mpr hMul
  have hExpNeg : Real.exp (-β * Δ) ≤ A⁻¹ := by
    rw [show -β * Δ = -(β * Δ) by ring, Real.exp_neg]
    exact inv_anti₀ hApos hExpGe
  set x : ℝ := ((N - 1 : ℕ) : ℝ) * Real.exp (-β * Δ)
  set t : ℝ := (Nτ : ℝ) * x
  have ht0 : 0 ≤ t := by positivity
  have htLe : t ≤ 1 / (11059200 * ((N - 1 : ℕ) : ℝ)) := by
    calc t = (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.exp (-β * Δ) := by ring
      _ ≤ (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) * A⁻¹ :=
          mul_le_mul_of_nonneg_left hExpNeg (by positivity)
      _ = 1 / (11059200 * ((N - 1 : ℕ) : ℝ)) := by
          have hNτ0 : (Nτ : ℝ) ≠ 0 := by positivity
          have hNm10 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp only [A]; field_simp
  have htHalf : t ≤ 1 / 2 := by
    have : 1 / (11059200 * ((N - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact htLe.trans this
  have hEtaLe : etaEff Nτ N β ≤ 2 * t := by
    unfold etaEff
    have hPow : (1 + x) ^ Nτ ≤ Real.exp t := by
      calc (1 + x) ^ Nτ ≤ (Real.exp x) ^ Nτ :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) Nτ
        _ = Real.exp t := by rw [← Real.exp_nat_mul]
    linarith [exp_sub_one_le_two_mul ht0 htHalf]
  calc 110592 * ((N - 1 : ℕ) : ℝ) * etaEff Nτ N β
      ≤ 110592 * ((N - 1 : ℕ) : ℝ) * (2 * t) :=
        mul_le_mul_of_nonneg_left hEtaLe (by positivity)
    _ ≤ 110592 * ((N - 1 : ℕ) : ℝ) * (2 * (1 / (11059200 * ((N - 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htLe (by norm_num)) (by positivity)
    _ = 1 / 50 := by
        have hNm10 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; norm_num

/-! ### 2. Near-Edge Volume Bound & Unified 3D Peierls Erasure Inequality -/

/-- Edges in `[0, M)^3` whose source lies within `ℓ_∞`-distance `≤ m` of `x` or `y`. -/
def nearBox3Edges {M : ℕ} (x y : Box3Site M) (m : ℕ) : Finset (Box3Edge M) :=
  Finset.univ.filter fun e => box3Dist x e.src ≤ m ∨ box3Dist y e.src ≤ m

private lemma two_mul_add_one_le_three_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have := ih (by omega)
      rw [pow_succ]; omega

private lemma card_sites_within_dist_le {M : ℕ} (x : Box3Site M) (m : ℕ) :
    (Finset.univ.filter (fun s : Box3Site M => box3Dist x s ≤ m)).card ≤ (2 * m + 1) ^ 3 := by
  let enc : { s : Box3Site M // box3Dist x s ≤ m } → (Fin 3 → Fin (2 * m + 1)) :=
    fun ⟨s, hs⟩ i =>
      ⟨((s i).val + m) - (x i).val, by
        have hle := le_trans (box3Dist_coord_le x s i) hs
        unfold natDist at hle; omega⟩
  have hInj : Function.Injective enc := fun ⟨s₁, hs1⟩ ⟨s₂, hs2⟩ hEq => by
    apply Subtype.ext; funext i
    have h1 : ((s₁ i).val + m) - (x i).val = ((s₂ i).val + m) - (x i).val :=
      congrArg Fin.val (congrFun hEq i)
    have hd1 : natDist (x i).val (s₁ i).val ≤ m := le_trans (box3Dist_coord_le x s₁ i) hs1
    have hd2 : natDist (x i).val (s₂ i).val ≤ m := le_trans (box3Dist_coord_le x s₂ i) hs2
    unfold natDist at hd1 hd2
    have hValEq : (s₁ i).val = (s₂ i).val := by omega
    exact Fin.ext hValEq
  calc (Finset.univ.filter (fun s : Box3Site M => box3Dist x s ≤ m)).card
      = Fintype.card { s : Box3Site M // box3Dist x s ≤ m } := by rw [Fintype.card_subtype]
    _ ≤ Fintype.card (Fin 3 → Fin (2 * m + 1)) := Fintype.card_le_of_injective enc hInj
    _ = (2 * m + 1) ^ 3 := by simp [Fintype.card_pi, Finset.prod_const]

lemma card_nearBox3Edges_le {M : ℕ} (x y : Box3Site M) {m : ℕ} (hm : 1 ≤ m) :
    (nearBox3Edges x y m).card ≤ 6 * 27 ^ m := by
  have hOne : ∀ c : Box3Site M,
      (Finset.univ.filter (fun e : Box3Edge M => box3Dist c e.src ≤ m)).card ≤ 3 * (2 * m + 1) ^ 3 := by
    intro c
    let F := Finset.univ.filter (fun e : Box3Edge M => box3Dist c e.src ≤ m)
    let S := Finset.univ.filter (fun s : Box3Site M => box3Dist c s ≤ m)
    have hInj : Set.InjOn (fun e : Box3Edge M => (e.src, e.1.2)) F :=
      fun e₁ _ e₂ _ h => Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hMaps : ∀ e ∈ F, (e.src, e.1.2) ∈ S ×ˢ (Finset.univ : Finset (Fin 3)) := fun e he =>
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
        Finset.mem_univ _⟩
    calc F.card ≤ (S ×ˢ (Finset.univ : Finset (Fin 3))).card :=
          Finset.card_le_card_of_injOn _ hMaps hInj
      _ = S.card * 3 := by simp
      _ ≤ (2 * m + 1) ^ 3 * 3 := Nat.mul_le_mul_right 3 (card_sites_within_dist_le c m)
      _ = 3 * (2 * m + 1) ^ 3 := by ring
  have hSub : nearBox3Edges x y m ⊆
      (Finset.univ.filter (fun e : Box3Edge M => box3Dist x e.src ≤ m)) ∪
      (Finset.univ.filter (fun e : Box3Edge M => box3Dist y e.src ≤ m)) := fun e he => by
    rcases (Finset.mem_filter.mp he).2 with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  calc (nearBox3Edges x y m).card
      ≤ (Finset.univ.filter (fun e : Box3Edge M => box3Dist x e.src ≤ m)).card +
        (Finset.univ.filter (fun e : Box3Edge M => box3Dist y e.src ≤ m)).card :=
          (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    _ ≤ 3 * (2 * m + 1) ^ 3 + 3 * (2 * m + 1) ^ 3 := Nat.add_le_add (hOne x) (hOne y)
    _ = 6 * (2 * m + 1) ^ 3 := by ring
    _ ≤ 6 * (3 ^ m) ^ 3 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (two_mul_add_one_le_three_pow hm) 3)
    _ = 6 * 27 ^ m := by rw [← pow_mul, mul_comm m 3, pow_mul]; norm_num

/-- Single-contour erasure bound: for any cocycle `c` with exact support `Γ` whose erasure
`σ ↦ σ - box3Integrate c` preserves `Ω`, the `spinWeight3D` probability of `{σ ∈ Ω | dσ|_Γ = c|_Γ}`
is at most `(etaEff Nτ N β)^|Γ|`. -/
private lemma single_contour_erasure_le {Nτ N M : ℕ} [NeZero Nτ] [NeZero N] [NeZero M]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Ω : Finset (Box3Site M → ZMod N))
    (Γ : Finset (Box3Edge M)) (c : Box3Edge M → ZMod N)
    (hcCoc : IsBox3Cocycle c) (hcSupp : ∀ e, c e ≠ 0 ↔ e ∈ Γ)
    (hClosed : ∀ σ ∈ Ω, (fun s => σ s - box3Integrate c s) ∈ Ω) :
    ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e), spinWeight3D Nτ N M β σ ≤
      (etaEff Nτ N β) ^ Γ.card * ∑ σ ∈ Ω, spinWeight3D Nτ N M β σ := by
  let erase : (Box3Site M → ZMod N) → (Box3Site M → ZMod N) := fun σ s => σ s - box3Integrate c s
  have hInj : Function.Injective erase := fun σ₁ σ₂ h => funext fun s => by
    have hs := congrFun h s; dsimp only [erase] at hs; exact sub_left_inj.mp hs
  have hW : ∀ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e),
      spinWeight3D Nτ N M β σ ≤ (etaEff Nτ N β) ^ Γ.card * spinWeight3D Nτ N M β (erase σ) := by
    intro σ hσ
    have hMatch := (Finset.mem_filter.mp hσ).2
    unfold spinWeight3D
    rw [← Finset.prod_sdiff (Finset.subset_univ Γ), ← Finset.prod_sdiff (Finset.subset_univ Γ)]
    have hOut : ∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ,
          effEdgeWeight Nτ N β (σ e.src - σ e.dst) =
        ∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ,
          effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst) := by
      refine Finset.prod_congr rfl fun e he => ?_
      have heNot : e ∉ Γ := (Finset.mem_sdiff.mp he).2
      have hc0 : c e = 0 := by by_contra hnz; exact heNot ((hcSupp e).mp hnz)
      have hG : box3Grad (erase σ) e = box3Grad σ e := by
        rw [box3Grad_sub, box3Grad_box3Integrate hcCoc, hc0, sub_zero]
      have hDiff : erase σ e.src - erase σ e.dst = σ e.src - σ e.dst := by
        have := congrArg Neg.neg hG; simp only [box3Grad, neg_sub] at this; exact this
      rw [hDiff]
    have hIn : ∏ e ∈ Γ, effEdgeWeight Nτ N β (σ e.src - σ e.dst) ≤
        (etaEff Nτ N β) ^ Γ.card * ∏ e ∈ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun e _ => (effEdgeWeight_pos _ _ _ _).le) fun e he => ?_
      have hne : σ e.src - σ e.dst ≠ 0 := by
        intro h0
        have : box3Grad σ e = 0 := by unfold box3Grad; exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
        rw [hMatch e he] at this; exact (hcSupp e).mpr he this
      have hZero : erase σ e.src - erase σ e.dst = 0 := by
        have hG : box3Grad (erase σ) e = 0 := by
          rw [box3Grad_sub, box3Grad_box3Integrate hcCoc, hMatch e he, sub_self]
        have := congrArg Neg.neg hG; simp only [box3Grad, neg_sub, neg_zero] at this; exact this
      rw [hZero]
      exact (div_le_iff₀ (effEdgeWeight_pos Nτ N β 0)).mp (effEdgeWeight_div_zero_le hN hβ hne)
    rw [hOut]
    have hOutNonneg : 0 ≤ ∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ,
        effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst) :=
      Finset.prod_nonneg fun _ _ => (effEdgeWeight_pos _ _ _ _).le
    calc (∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst)) *
            (∏ e ∈ Γ, effEdgeWeight Nτ N β (σ e.src - σ e.dst))
        ≤ (∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst)) *
            ((etaEff Nτ N β) ^ Γ.card * ∏ e ∈ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst)) :=
          mul_le_mul_of_nonneg_left hIn hOutNonneg
      _ = (etaEff Nτ N β) ^ Γ.card *
            ((∏ e ∈ (Finset.univ : Finset (Box3Edge M)) \ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst)) *
              (∏ e ∈ Γ, effEdgeWeight Nτ N β (erase σ e.src - erase σ e.dst))) := by ring
  calc ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e), spinWeight3D Nτ N M β σ
      ≤ ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e),
          (etaEff Nτ N β) ^ Γ.card * spinWeight3D Nτ N M β (erase σ) := Finset.sum_le_sum hW
    _ = (etaEff Nτ N β) ^ Γ.card *
          ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e), spinWeight3D Nτ N M β (erase σ) := by
          rw [Finset.mul_sum]
    _ = (etaEff Nτ N β) ^ Γ.card *
          ∑ τ ∈ (Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = c e)).image erase,
            spinWeight3D Nτ N M β τ := by
          rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
    _ ≤ (etaEff Nτ N β) ^ Γ.card * ∑ τ ∈ Ω, spinWeight3D Nτ N M β τ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (etaEff_nonneg _ _ _) _)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_)
            (fun _ _ _ => (spinWeight3D_pos _ _ _ _ _).le)
          rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
          exact hClosed σ (Finset.mem_filter.mp hσ).1

/-- Path inside `box3Comp S e₀` stays inside `box3Comp S e₀`. -/
private lemma box3Comp_mem_frontierClusters {M : ℕ} {S : Finset (Box3Edge M)}
    {e₀ r : Box3Edge M} (hr : r ∈ box3Comp S e₀) :
    box3Comp S e₀ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} (box3Comp S e₀).card := by
  set Γ := box3Comp S e₀
  refine mem_frontierClusters_iff.mpr ⟨Finset.subset_univ _, rfl, fun q hq => ?_⟩
  refine ⟨r, hr, Finset.mem_singleton_self r, ?_⟩
  have h1 := (mem_box3Comp_iff.mp hr).2
  have h2 := (mem_box3Comp_iff.mp hq).2
  have hPath : Relation.ReflTransGen (adjIn box3EdgeNbrs S) r q :=
    (reflTransGen_box3_symm h1).trans h2
  have hLift : ∀ {b}, Relation.ReflTransGen (adjIn box3EdgeNbrs S) r b →
      Relation.ReflTransGen (adjIn box3EdgeNbrs Γ) r b := by
    intro b hp; induction hp with
    | refl => exact .refl
    | @tail a c hpa hac ih =>
      have haΓ : a ∈ Γ := mem_box3Comp_iff.mpr ⟨hac.1, h1.trans hpa⟩
      have hcΓ : c ∈ Γ := mem_box3Comp_iff.mpr ⟨hac.2.1, (h1.trans hpa).tail hac⟩
      exact ih.tail ⟨haΓ, hcΓ, hac.2.2⟩
  exact hLift hPath

/-- **Unified 3D Peierls Inequality (`∀ M ≥ 1, N ≥ 2, β ≥ betaDeconf Nτ N`):**
for any contour-erasure-closed configuration set `Ω` (free BC or cold BC),
`ℙ_Ω(σ x ≠ σ y) ≤ 1/4` uniformly in `M`, `x`, and `y`. -/
theorem spin3D_ne_prob_le_quarter {Nτ N M : ℕ} [NeZero Nτ] [NeZero N] [NeZero M]
    (hN : 2 ≤ N) {β : ℝ} (hβ : betaDeconf Nτ N ≤ β)
    (Ω : Finset (Box3Site M → ZMod N)) (hΩ : Ω.Nonempty)
    (P : (Box3Edge M → ZMod N) → Prop)
    (hCompP : ∀ σ ∈ Ω, ∀ e₀ ∈ box3GradSupp σ,
      P (fun e => if e ∈ box3Comp (box3GradSupp σ) e₀ then box3Grad σ e else 0))
    (hClosed : ∀ c : Box3Edge M → ZMod N, IsBox3Cocycle c → P c →
      ∀ σ ∈ Ω, (fun s => σ s - box3Integrate c s) ∈ Ω)
    (x y : Box3Site M) :
    (∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ) /
      (∑ σ ∈ Ω, spinWeight3D Nτ N M β σ) ≤ 1 / 4 := by
  classical
  have hβ0 : 0 ≤ β := (betaDeconf_pos hN).le.trans hβ
  set Z : ℝ := ∑ σ ∈ Ω, spinWeight3D Nτ N M β σ
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => spinWeight3D_pos _ _ _ _ _) hΩ
  rw [div_le_iff₀ hZpos]
  set Emax : ℕ := Fintype.card (Box3Edge M)
  let NZ := { a : ZMod N // a ≠ 0 }
  have hCardNZ : Fintype.card NZ = N - 1 := by
    have hF : (Finset.univ.filter (fun a : ZMod N => a ≠ 0)).card = N - 1 := by
      have : Finset.univ.filter (fun a : ZMod N => a ≠ 0) = (Finset.univ : Finset (ZMod N)).erase 0 := by
        ext a; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simpa [NZ, Fintype.card_subtype] using hF
  let extVal (Γ : Finset (Box3Edge M)) (v : { e // e ∈ Γ } → NZ) : Box3Edge M → ZMod N :=
    fun e => if h : e ∈ Γ then (v ⟨e, h⟩).1 else 0
  let validColorings (Γ : Finset (Box3Edge M)) : Finset ({ e // e ∈ Γ } → NZ) :=
    Finset.univ.filter fun v => IsBox3Cocycle (extVal Γ v) ∧ P (extVal Γ v)
  have hCardVal : ∀ Γ : Finset (Box3Edge M), (validColorings Γ).card ≤ (N - 1) ^ Γ.card := fun Γ =>
    calc (validColorings Γ).card ≤ (Finset.univ : Finset ({ e // e ∈ Γ } → NZ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = (N - 1) ^ Γ.card := by simp [hCardNZ]
  have hCover : ∀ σ ∈ Ω.filter (fun σ => σ x ≠ σ y),
      ∃ m ∈ Finset.Icc 1 Emax,
      ∃ r ∈ nearBox3Edges x y m,
      ∃ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
      ∃ v ∈ validColorings Γ,
        ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσΩ, hxy⟩
    rcases exists_separating_comp σ hxy with ⟨e₀, he₀, hSep⟩
    set Γ := box3Comp (box3GradSupp σ) e₀
    set cΓ : Box3Edge M → ZMod N := fun e => if e ∈ Γ then box3Grad σ e else 0
    have hCoc : IsBox3Cocycle cΓ := isBox3Cocycle_restrict_comp σ he₀
    have hP : P cΓ := hCompP σ hσΩ e₀ he₀
    have he₀Γ : e₀ ∈ Γ := mem_box3Comp_iff.mpr ⟨he₀, .refl⟩
    have hm1 : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨e₀, he₀Γ⟩
    have hmMax : Γ.card ≤ Emax := Finset.card_le_univ Γ
    have hSuppInt : box3GradSupp (box3Integrate cΓ) = Γ := by
      ext e
      simp only [box3GradSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        box3Grad_box3Integrate hCoc, cΓ]
      constructor
      · intro hnz; by_contra hnot; exact hnz (if_neg hnot)
      · intro heΓ; rw [if_pos heΓ]
        exact (Finset.mem_filter.mp (mem_box3Comp_iff.mp heΓ).1).2
    rcases exists_edge_near_of_spin_ne (box3Integrate cΓ) hSep with ⟨r, hrSupp, hrDist⟩
    rw [hSuppInt] at hrSupp hrDist
    have hrNear : r ∈ nearBox3Edges x y Γ.card :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrDist⟩
    have hFC : Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} Γ.card :=
      box3Comp_mem_frontierClusters hrSupp
    let v : { e // e ∈ Γ } → NZ := fun ⟨e, he⟩ =>
      ⟨box3Grad σ e, (Finset.mem_filter.mp (mem_box3Comp_iff.mp he).1).2⟩
    have hExtEq : extVal Γ v = cΓ := funext fun e => by
      by_cases he : e ∈ Γ <;> simp [extVal, cΓ, v, he]
    refine ⟨Γ.card, Finset.mem_Icc.mpr ⟨hm1, hmMax⟩, r, hrNear, Γ, hFC, v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hExtEq ▸ hCoc, hExtEq ▸ hP⟩, fun e he => ?_⟩
    simp [extVal, v, he]
  have hUnion : ∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ ≤
      ∑ m ∈ Finset.Icc 1 Emax,
      ∑ r ∈ nearBox3Edges x y m,
      ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
      ∑ v ∈ validColorings Γ,
      ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e), spinWeight3D Nτ N M β σ := by
    let matchSet (Γ : Finset (Box3Edge M)) (v : { e // e ∈ Γ } → NZ) :
        Finset (Box3Site M → ZMod N) :=
      Ω.filter fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e
    let term (m : ℕ) (r : Box3Edge M) (Γ : Finset (Box3Edge M)) (v : { e // e ∈ Γ } → NZ)
        (σ : Box3Site M → ZMod N) : ℝ :=
      if σ ∈ matchSet Γ v then spinWeight3D Nτ N M β σ else 0
    have hSwap : ∑ m ∈ Finset.Icc 1 Emax,
        ∑ r ∈ nearBox3Edges x y m,
        ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
        ∑ v ∈ validColorings Γ,
        ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ =
      ∑ σ ∈ Ω, ∑ m ∈ Finset.Icc 1 Emax,
        ∑ r ∈ nearBox3Edges x y m,
        ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
        ∑ v ∈ validColorings Γ, term m r Γ v σ := by
      have hStep1 : ∀ m r Γ, (∑ v ∈ validColorings Γ,
          ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ) =
          ∑ σ ∈ Ω, ∑ v ∈ validColorings Γ, term m r Γ v σ := fun m r Γ => by
        calc (∑ v ∈ validColorings Γ, ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ)
            = ∑ v ∈ validColorings Γ, ∑ σ ∈ Ω, term m r Γ v σ :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter (p := fun σ => σ ∈ matchSet Γ v)]
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext σ; simp [matchSet]
          _ = ∑ σ ∈ Ω, ∑ v ∈ validColorings Γ, term m r Γ v σ := Finset.sum_comm
      have hStep2 : ∀ m r, (∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
          ∑ v ∈ validColorings Γ, ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ) =
          ∑ σ ∈ Ω, ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
            ∑ v ∈ validColorings Γ, term m r Γ v σ := fun m r =>
        (Finset.sum_congr rfl fun Γ _ => hStep1 m r Γ).trans Finset.sum_comm
      have hStep3 : ∀ m, (∑ r ∈ nearBox3Edges x y m,
          ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
          ∑ v ∈ validColorings Γ, ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ) =
          ∑ σ ∈ Ω, ∑ r ∈ nearBox3Edges x y m,
            ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
            ∑ v ∈ validColorings Γ, term m r Γ v σ := fun m =>
        (Finset.sum_congr rfl fun r _ => hStep2 m r).trans Finset.sum_comm
      exact (Finset.sum_congr rfl fun m _ => hStep3 m).trans Finset.sum_comm
    change _ ≤ ∑ m ∈ Finset.Icc 1 Emax,
        ∑ r ∈ nearBox3Edges x y m,
        ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
        ∑ v ∈ validColorings Γ,
        ∑ σ ∈ matchSet Γ v, spinWeight3D Nτ N M β σ
    rw [hSwap, Finset.sum_filter]
    refine Finset.sum_le_sum fun σ hσΩ => ?_
    by_cases hxy : σ x ≠ σ y
    · rw [if_pos hxy]
      rcases hCover σ (Finset.mem_filter.mpr ⟨hσΩ, hxy⟩) with ⟨m, hm, r, hr, Γ, hΓ, v, hv, hMatch⟩
      have hNonneg : ∀ m' r' Γ' v', 0 ≤ term m' r' Γ' v' σ := fun _ _ _ _ => by
        unfold term; split_ifs <;> [exact (spinWeight3D_pos _ _ _ _ _).le; exact le_refl 0]
      have h1 : spinWeight3D Nτ N M β σ ≤ ∑ v' ∈ validColorings Γ, term m r Γ v' σ := by
        have hMemM : σ ∈ matchSet Γ v := Finset.mem_filter.mpr ⟨hσΩ, hMatch⟩
        have hEqT : term m r Γ v σ = spinWeight3D Nτ N M β σ := if_pos hMemM
        rw [← hEqT]
        exact Finset.single_le_sum (fun v' _ => hNonneg m r Γ v') hv
      have h2 := Finset.single_le_sum (f := fun Γ' => ∑ v' ∈ validColorings Γ', term m r Γ' v' σ)
          (fun Γ' _ => Finset.sum_nonneg fun v' _ => hNonneg m r Γ' v') hΓ
      have h3 := Finset.single_le_sum (f := fun r' =>
          ∑ Γ' ∈ frontierClusters box3EdgeNbrs Finset.univ {r'} m,
            ∑ v' ∈ validColorings Γ', term m r' Γ' v' σ)
          (fun r' _ => Finset.sum_nonneg fun Γ' _ => Finset.sum_nonneg fun v' _ => hNonneg m r' Γ' v') hr
      have h4 := Finset.single_le_sum (f := fun m' =>
          ∑ r' ∈ nearBox3Edges x y m',
            ∑ Γ' ∈ frontierClusters box3EdgeNbrs Finset.univ {r'} m',
              ∑ v' ∈ validColorings Γ', term m' r' Γ' v' σ)
          (fun m' _ => Finset.sum_nonneg fun r' _ =>
            Finset.sum_nonneg fun Γ' _ => Finset.sum_nonneg fun v' _ => hNonneg m' r' Γ' v') hm
      exact h1.trans (h2.trans (h3.trans h4))
    · rw [if_neg hxy]
      refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun r _ =>
        Finset.sum_nonneg fun Γ _ => Finset.sum_nonneg fun v _ => by
          unfold term; split_ifs <;> [exact (spinWeight3D_pos _ _ _ _ _).le; exact le_refl 0]
  set q : ℝ := 110592 * ((N - 1 : ℕ) : ℝ) * etaEff Nτ N β
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (etaEff_nonneg _ _ _)
  have hqLe : q ≤ 1 / 50 := peierls_q_le_of_ge_betaDeconf hN hβ
  have hEachM : ∀ m ∈ Finset.Icc 1 Emax,
      (∑ r ∈ nearBox3Edges x y m,
       ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
       ∑ v ∈ validColorings Γ,
       ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e), spinWeight3D Nτ N M β σ) ≤
      12 * q ^ m * Z := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hStep1 : ∀ r ∈ nearBox3Edges x y m,
        (∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
         ∑ v ∈ validColorings Γ,
         ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e), spinWeight3D Nτ N M β σ) ≤
        2 * (4096 : ℝ) ^ m * (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := by
      intro r _
      have hEachΓ : ∀ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
          (∑ v ∈ validColorings Γ,
           ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e), spinWeight3D Nτ N M β σ) ≤
          (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := by
        intro Γ hΓ
        have hCardΓ : Γ.card = m := (mem_frontierClusters_iff.mp hΓ).2.1
        calc ∑ v ∈ validColorings Γ,
              ∑ σ ∈ Ω.filter (fun σ => ∀ e ∈ Γ, box3Grad σ e = extVal Γ v e), spinWeight3D Nτ N M β σ
            ≤ ∑ _v ∈ validColorings Γ, (etaEff Nτ N β) ^ m * Z := by
                refine Finset.sum_le_sum fun v hv => ?_
                rcases (Finset.mem_filter.mp hv).2 with ⟨hCoc, hP⟩
                have hSupp : ∀ e, extVal Γ v e ≠ 0 ↔ e ∈ Γ := fun e => by
                  by_cases he : e ∈ Γ
                  · simp [extVal, he, (v ⟨e, he⟩).2]
                  · simp [extVal, he]
                rw [← hCardΓ]
                exact single_contour_erasure_le hN hβ0 Ω Γ (extVal Γ v) hCoc hSupp
                  (hClosed _ hCoc hP)
          _ = ((validColorings Γ).card : ℝ) * ((etaEff Nτ N β) ^ m * Z) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((N - 1 : ℕ) ^ m : ℕ) : ℝ) * ((etaEff Nτ N β) ^ m * Z) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (etaEff_nonneg _ _ _) _) hZpos.le)
                exact_mod_cast (hCardΓ ▸ hCardVal Γ)
          _ = (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := by
                rw [Nat.cast_pow, mul_pow]; ring
      have hFCcard : (frontierClusters box3EdgeNbrs Finset.univ {r} m).card ≤ 2 * 4096 ^ m := by
        have := card_frontierClusters_le (D := 12) (fun e => card_box3EdgeNbrs_le_12 e)
          (Finset.univ : Finset (Box3Edge M)) m {r}
        simpa [Finset.card_singleton] using this
      calc (∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m, _)
          ≤ ∑ _Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
              (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := Finset.sum_le_sum hEachΓ
        _ = ((frontierClusters box3EdgeNbrs Finset.univ {r} m).card : ℝ) *
              ((((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * 4096 ^ m : ℕ) : ℝ) * ((((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hFCcard) ?_
              exact mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (etaEff_nonneg _ _ _)) _) hZpos.le
        _ = 2 * (4096 : ℝ) ^ m * (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := by
              push_cast; ring
    calc (∑ r ∈ nearBox3Edges x y m, _)
        ≤ ∑ _r ∈ nearBox3Edges x y m,
            2 * (4096 : ℝ) ^ m * (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z := Finset.sum_le_sum hStep1
      _ = ((nearBox3Edges x y m).card : ℝ) *
            (2 * (4096 : ℝ) ^ m * (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((6 * 27 ^ m : ℕ) : ℝ) *
            (2 * (4096 : ℝ) ^ m * (((N - 1 : ℕ) : ℝ) * etaEff Nτ N β) ^ m * Z) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_nearBox3Edges_le x y hm1) ?_
            have := etaEff_nonneg Nτ N β; positivity
      _ = 12 * q ^ m * Z := by
            simp only [q]; push_cast
            rw [mul_pow, mul_pow, mul_pow, show (110592 : ℝ) ^ m = 27 ^ m * 4096 ^ m by
              rw [← mul_pow]; norm_num]
            ring
  have hGeom : ∑ m ∈ Finset.Icc 1 Emax, q ^ m ≤ q / (1 - q) := by
    have h1q : 0 < 1 - q := by linarith
    have hEq : ∑ m ∈ Finset.Icc 1 Emax, q ^ m = q * ∑ k ∈ Finset.range Emax, q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by
          have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [← pow_succ', Nat.sub_add_cancel h1])
    rw [hEq, geom_sum_eq (by linarith : q ≠ 1)]
    have hNum : (q ^ Emax - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ Emax - 1) / (q - 1) = (1 - q ^ Emax) / (1 - q) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 Emax]) h1q.le
    calc q * ((q ^ Emax - 1) / (q - 1)) ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hNum hq0
      _ = q / (1 - q) := by ring
  have h12q : 12 * (q / (1 - q)) ≤ 1 / 4 := by
    have h1q : 0 < 1 - q := by linarith
    rw [show 12 * (q / (1 - q)) = (12 * q) / (1 - q) by ring, div_le_iff₀ h1q]
    linarith
  calc ∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ
      ≤ ∑ m ∈ Finset.Icc 1 Emax, 12 * q ^ m * Z := hUnion.trans (Finset.sum_le_sum hEachM)
    _ = 12 * (∑ m ∈ Finset.Icc 1 Emax, q ^ m) * Z := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 12 * (q / (1 - q)) * Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGeom (by norm_num)) hZpos.le
    _ ≤ 1 / 4 * Z := mul_le_mul_of_nonneg_right h12q hZpos.le

/-- Convert `ℙ_Ω(σ x ≠ σ y) ≤ 1/4` into `𝔼_Ω[znCos N (σ x - σ y)] ≥ 1/2`. -/
private lemma expect_cos_ge_half_of_ne_prob {Nτ N M : ℕ} [NeZero Nτ] [NeZero N] [NeZero M]
    (β : ℝ) (Ω : Finset (Box3Site M → ZMod N)) (hΩ : Ω.Nonempty) (x y : Box3Site M)
    (hProb : (∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ) /
      (∑ σ ∈ Ω, spinWeight3D Nτ N M β σ) ≤ 1 / 4) :
    1 / 2 ≤ (∑ σ ∈ Ω, znCos N (σ x - σ y) * spinWeight3D Nτ N M β σ) /
      (∑ σ ∈ Ω, spinWeight3D Nτ N M β σ) := by
  classical
  set Z : ℝ := ∑ σ ∈ Ω, spinWeight3D Nτ N M β σ
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => spinWeight3D_pos _ _ _ _ _) hΩ
  have hNe : ∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ ≤ (1 / 4) * Z :=
    (div_le_iff₀ hZpos).mp hProb
  rw [le_div_iff₀ hZpos]
  have hSplit : ∀ f : (Box3Site M → ZMod N) → ℝ,
      ∑ σ ∈ Ω, f σ =
        (∑ σ ∈ Ω.filter (fun σ => σ x = σ y), f σ) +
        (∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), f σ) := fun f => by
    simpa [not_not] using (Finset.sum_filter_add_sum_filter_not Ω (fun σ => σ x = σ y) f).symm
  have hEqPart : ∑ σ ∈ Ω.filter (fun σ => σ x = σ y), znCos N (σ x - σ y) * spinWeight3D Nτ N M β σ =
      ∑ σ ∈ Ω.filter (fun σ => σ x = σ y), spinWeight3D Nτ N M β σ :=
    Finset.sum_congr rfl fun σ hσ => by
      rw [(Finset.mem_filter.mp hσ).2, sub_self, znCos_zero, one_mul]
  have hNePart : -(∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), spinWeight3D Nτ N M β σ) ≤
      ∑ σ ∈ Ω.filter (fun σ => σ x ≠ σ y), znCos N (σ x - σ y) * spinWeight3D Nτ N M β σ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h1 : -1 ≤ znCos N (σ x - σ y) := (abs_le.mp (Real.abs_cos_le_one _)).1
    have hW := (spinWeight3D_pos Nτ N M β σ).le
    nlinarith
  have hZsplit := hSplit (fun σ => spinWeight3D Nτ N M β σ)
  rw [hSplit]
  linarith

/-- Free-BC 3D effective spin long-range order (`≥ 1/2`) uniformly in `M ≥ 1` and `x, y`. -/
theorem spinFreeExpect3D_cos_diff_ge_half {Nτ N M : ℕ} [NeZero Nτ] [NeZero N] [NeZero M]
    (hN : 2 ≤ N) {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) (x y : Box3Site M) :
    1 / 2 ≤ spinFreeExpect3D Nτ N M β (fun σ => znCos N (σ x - σ y)) :=
  expect_cos_ge_half_of_ne_prob β Finset.univ Finset.univ_nonempty x y
    (spin3D_ne_prob_le_quarter hN hβ Finset.univ Finset.univ_nonempty (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => Finset.mem_univ _) x y)

/-- Cold-BC 3D effective spin magnetization (`≥ 1/2`) uniformly in `M ≥ 1` and `x`. -/
theorem spinColdExpect3D_cos_ge_half {Nτ N M : ℕ} [NeZero Nτ] [NeZero N] [NeZero M]
    (hN : 2 ≤ N) {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) (x : Box3Site M) :
    1 / 2 ≤ spinColdExpect3D Nτ N M β (fun σ => znCos N (σ x)) := by
  let Ω : Finset (Box3Site M → ZMod N) :=
    Finset.univ.filter fun σ => ∀ s, isBox3Boundary M s → σ s = 0
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have hEqSub : spinColdExpect3D Nτ N M β (fun σ => znCos N (σ x)) =
      (∑ σ ∈ Ω, znCos N (σ x - σ (box3Origin M)) * spinWeight3D Nτ N M β σ) /
        (∑ σ ∈ Ω, spinWeight3D Nτ N M β σ) := by
    unfold spinColdExpect3D
    congr 1; refine Finset.sum_congr rfl fun σ hσ => ?_
    have h0 : σ (box3Origin M) = 0 := (Finset.mem_filter.mp hσ).2 _ (isBox3Boundary_origin M)
    rw [h0, sub_zero]
  rw [hEqSub]
  refine expect_cos_ge_half_of_ne_prob β Ω hΩne x (box3Origin M) ?_
  refine spin3D_ne_prob_le_quarter hN hβ Ω hΩne
    (fun c => ∀ e : Box3Edge M, isBox3Boundary M e.src → isBox3Boundary M e.dst → c e = 0)
    (fun σ hσ e₀ _ e hSrc hDst => ?_)
    (fun c hcCoc hcBdry σ hσ => ?_)
    x (box3Origin M)
  · have hB := (Finset.mem_filter.mp hσ).2
    have hG0 : box3Grad σ e = 0 := by unfold box3Grad; rw [hB _ hSrc, hB _ hDst, sub_self]
    dsimp only; split_ifs <;> simp [hG0]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩
    have hσ0 : σ s = 0 := (Finset.mem_filter.mp hσ).2 s hs
    have hInt0 : box3Integrate c s = 0 := by
      have hConst := box3_boundary_const_of_grad_zero
        (fun e h1 h2 => by rw [box3Grad_box3Integrate hcCoc]; exact hcBdry e h1 h2) hs
      rw [box3Integrate_origin] at hConst; exact hConst
    simp [hσ0, hInt0]

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
