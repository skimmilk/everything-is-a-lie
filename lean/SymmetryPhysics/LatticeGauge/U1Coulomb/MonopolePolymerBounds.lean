/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopolePolymerDecomp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Monopole Polymer Activity Bounds, Kotecký–Preiss Condition & Curvature Budget on `Λ_N`

Establishes the quantitative volume-uniform polymer bounds on the contractible free-boundary 4D
box `Λ_N = [0, N - 1]^4` (`N ≥ 2`, `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`) needed for the large-`β`
Kotecký–Preiss log-Hessian estimate:

1. `supp3_tsum_exp_le`: for `α ≥ 2`, `∑'_{ρ ∈ Supp3 γ} e^{-α ‖ρ‖₂²} ≤ e^{-(α - 2) |γ|}`.
2. `koteckyPreiss_monopole`: for `α ≥ 25`, the doubled activity majorant `2 u(γ)` satisfies the
   Kotecký–Preiss condition with size weight `a(γ) = |γ|` uniformly in `N`.
3. `sum_exp_mul_polyCurv_le`: for `α ≥ 62`, the total curvature budget satisfies
   `∑_γ e^{|γ|} polyCurv hN α q B γ ≤ q² ‖B‖₂²` uniformly in `N, q, B`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

section ElementaryBounds

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ); linarith

private lemma two_pow_le_exp (n : ℕ) : ((2 : ℝ) ^ n) ≤ Real.exp (n : ℝ) := by
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) two_le_exp_one n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma exp_neg_le_inv_two_pow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_le_exp n)

private lemma sum_geom_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, r ^ k) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hId : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.Icc 1 m, r ^ k = r - r ^ (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring
  rw [le_div_iff₀ h1r, mul_comm, hId M]
  linarith [pow_nonneg hr0 (M + 1)]

private lemma tsum_comp_le_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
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

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hU : (∑ a ∈ t i ∪ s.biUnion t, f a) ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]
    exact hU.trans (add_le_add le_rfl ih)

end ElementaryBounds

section PolymerEstimates

/-- Fiber exponential sum bound: for `α ≥ 2`, `∑'_{ρ : Supp3 γ} e^{-α ‖ρ‖₂²} ≤ e^{-(α - 2) |γ|}`. -/
lemma supp3_tsum_exp_le {N : ℕ} {α : ℝ} (hα : 2 ≤ α) (γ : Polymer3 N) :
    (∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) ≤
      Real.exp (-(α - 2) * (γ.1.card : ℝ)) := by
  have hαPos : 0 < α := by linarith
  let NZ := { m : ℤ // m ≠ 0 }
  let g : NZ → ℝ := fun m => Real.exp (-(α * (m.1 : ℝ) ^ 2))
  have hg0 : ∀ m : NZ, 0 ≤ g m := fun _ => (Real.exp_pos _).le
  have hgSum : Summable g := (summable_exp_neg_mul_sq hαPos).comp_injective Subtype.val_injective
  have hProd := tsum_finset_pi_prod hg0 hgSum γ.1
  let emb : Supp3 γ → (γ.1 → NZ) := fun ρ c => ⟨ρ.1 c.1, ((ρ.2.2 c.1).mpr c.2)⟩
  have hInj : Function.Injective emb := fun ρ₁ ρ₂ hEq => Subtype.ext (funext fun c => by
    by_cases hc : c ∈ γ.1
    · exact congrArg Subtype.val (congrFun hEq ⟨c, hc⟩)
    · have h1 : ρ₁.1 c = 0 := by by_contra hne; exact hc ((ρ₁.2.2 c).mp hne)
      have h2 : ρ₂.1 c = 0 := by by_contra hne; exact hc ((ρ₂.2.2 c).mp hne)
      rw [h1, h2])
  have hTerm : ∀ ρ : Supp3 γ,
      Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) = ∏ c : γ.1, g (emb ρ c) := fun ρ => by
    simp only [g, emb, ← Real.exp_sum]; congr 1
    have hDot : bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) =
        ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 := by
      unfold bDot; symm
      refine (Finset.sum_subset (Finset.subset_univ γ.1) fun c _ hc => ?_).trans
        (Finset.sum_congr rfl fun c _ => by ring)
      have h0 : ρ.1 c = 0 := by by_contra hne; exact hc ((ρ.2.2 c).mp hne)
      simp [h0]
    rw [hDot, Finset.mul_sum, ← Finset.sum_attach γ.1]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hLe1 : (∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) ≤
      (∑' m : NZ, g m) ^ γ.1.card := by
    simp_rw [hTerm]; rw [← hProd.2]
    exact tsum_comp_le_of_inj (g := fun f : γ.1 → NZ => ∏ c : γ.1, g (f c)) hInj
      (fun _ => Finset.prod_nonneg fun _ _ => hg0 _) hProd.1
  have h1d : (∑' m : NZ, g m) ≤ Real.exp (-(α - 2)) := by
    have hNZ := tsum_exp_neg_mul_sq_ne_zero_le hα
    have h4 : (4 : ℝ) * Real.exp (-α) ≤ Real.exp (-(α - 2)) := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have h := two_pow_le_exp 2; norm_num at h; exact h
      calc (4 : ℝ) * Real.exp (-α) ≤ Real.exp 2 * Real.exp (-α) := mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le
        _ = Real.exp (-(α - 2)) := by rw [← Real.exp_add]; congr 1; ring
    exact hNZ.trans h4
  calc (∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))))
      ≤ (∑' m : NZ, g m) ^ γ.1.card := hLe1
    _ ≤ (Real.exp (-(α - 2))) ^ γ.1.card := pow_le_pow_left₀ (tsum_nonneg hg0) h1d γ.1.card
    _ = Real.exp (-(α - 2) * (γ.1.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Lattice-animal counting bound for connected monopole polymers containing a given root 3-cell. -/
lemma card_polymers_containing_le {N : ℕ} (r : BoxCell (isoL N) 3) (k : ℕ) :
    ((Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k).card ≤
      2 * (2 ^ 16) ^ k := by
  have hSub : ((Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k).image Subtype.val ⊆
      frontierSets box3Adj {r} k := fun S hS => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hS
    have hP := (Finset.mem_filter.mp hγ).2
    simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP.2, fun x hx => ⟨r, Finset.mem_singleton_self r, hP.1, γ.2.2 r hP.1 x hx⟩⟩
  calc ((Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k).card
      = (((Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (frontierSets box3Adj {r} k).card := Finset.card_le_card hSub
    _ ≤ 2 ^ ({r} : Finset _).card * (2 ^ 16) ^ k := card_frontierSets_le box3Adj card_box3Adj_le k {r}
    _ = 2 * (2 ^ 16) ^ k := by simp

/-- **Volume-Uniform Kotecký–Preiss Condition for the Doubled Monopole Activity Majorant:**
for every `N ≥ 2` and every `α ≥ 26`, `2 u(γ)` satisfies `KoteckyPreissCond` with `a(γ) = |γ|`. -/
theorem koteckyPreiss_monopole {N : ℕ} {α : ℝ} (hα : 26 ≤ α) :
    KoteckyPreissCond (@incompat3 N)
      (fun γ => ((2 * ∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℝ) : ℂ))
      (fun γ => (γ.1.card : ℝ)) Finset.univ := by
  let u : Polymer3 N → ℝ := fun γ =>
    ∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))
  have hu0 : ∀ γ : Polymer3 N, 0 ≤ u γ := fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨fun γ _ => Nat.cast_nonneg _, fun γ₀ _ => ?_⟩
  let rootNbhd : Finset (BoxCell (isoL N) 3) := γ₀.1.biUnion fun c => Finset.univ.filter (box3Adj c)
  have hRootCard : rootNbhd.card ≤ 16 * γ₀.1.card := by
    calc rootNbhd.card ≤ ∑ c ∈ γ₀.1, (Finset.univ.filter (box3Adj c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ γ₀.1, 16 := Finset.sum_le_sum fun c _ => card_box3Adj_le c
      _ = 16 * γ₀.1.card := by simp [mul_comm]
  have hSubNbhd : closedNbhd incompat3 Finset.univ γ₀ ⊆
      rootNbhd.biUnion fun r => (Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 := fun γ hγ => by
    obtain ⟨c₀, hc₀, r, hr, hadj⟩ := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_biUnion.mpr ⟨c₀, hc₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hPerRoot : ∀ r : BoxCell (isoL N) 3,
      (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1),
        ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ)) ≤ 1 / 16 := fun r => by
    let M := Fintype.card (BoxCell (isoL N) 3)
    have hPart : (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1) ⊆
        (Finset.Icc 1 M).biUnion fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k := fun γ hγ => by
      have hr := (Finset.mem_filter.mp hγ).2
      refine Finset.mem_biUnion.mpr ⟨γ.1.card, Finset.mem_Icc.mpr ⟨Finset.Nonempty.card_pos γ.2.1, Finset.card_le_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, rfl⟩⟩
    calc ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1),
          ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ)
        ≤ ∑ γ ∈ (Finset.Icc 1 M).biUnion (fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1 ∧ γ.1.card = k),
            ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPart fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1 ∧ γ.1.card = k),
            ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ) :=
          sum_biUnion_le_sum fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ ∑ k ∈ Finset.Icc 1 M, 4 * (1 / 128 : ℝ) ^ k := Finset.sum_le_sum fun k _ => by
          calc ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1 ∧ γ.1.card = k),
                ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ)
              ≤ ∑ _γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1 ∧ γ.1.card = k),
                  (2 * Real.exp (-(α - 2) * (k : ℝ))) * Real.exp (k : ℝ) := Finset.sum_le_sum fun γ hγ => by
                have hck := (Finset.mem_filter.mp hγ).2.2
                have huB : u γ ≤ Real.exp (-(α - 2) * (k : ℝ)) := by
                  have hS := supp3_tsum_exp_le (by linarith : 2 ≤ α) γ
                  rw [hck] at hS; exact hS
                rw [Complex.norm_real, Real.norm_of_nonneg (by have := hu0 γ; positivity), hck]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huB (by norm_num)) (Real.exp_pos _).le
            _ = (((Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1 ∧ γ.1.card = k)).card : ℝ) *
                  ((2 * Real.exp (-(α - 2) * (k : ℝ))) * Real.exp (k : ℝ)) := by simp
            _ ≤ ((2 * (2 ^ 16) ^ k : ℕ) : ℝ) * ((2 * Real.exp (-(α - 2) * (k : ℝ))) * Real.exp (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_polymers_containing_le r k) (by positivity)
            _ = 4 * ((2 : ℝ) ^ (16 * k) * Real.exp ((3 - α) * (k : ℝ))) := by
                rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; push_cast
                rw [← pow_mul, mul_assoc (2 : ℝ) (Real.exp _), ← Real.exp_add]
                have hE : -(α - 2) * (k : ℝ) + (k : ℝ) = (3 - α) * (k : ℝ) := by ring
                rw [hE]; ring
            _ ≤ 4 * (Real.exp ((16 : ℝ) * (k : ℝ)) * Real.exp ((3 - α) * (k : ℝ))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by norm_num)
                simpa [Nat.cast_mul] using two_pow_le_exp (16 * k)
            _ = 4 * (Real.exp ((19 - α) : ℝ)) ^ k := by
                rw [← Real.exp_add, ← Real.exp_nat_mul]
                exact congrArg (4 * Real.exp ·) (by ring)
            _ ≤ 4 * (1 / 128 : ℝ) ^ k := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ k) (by norm_num)
                calc Real.exp (19 - α) ≤ Real.exp (-(7 : ℕ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
                  _ ≤ (1 / 2 : ℝ) ^ 7 := exp_neg_le_inv_two_pow 7
                  _ = 1 / 128 := by norm_num
      _ = 4 * ∑ k ∈ Finset.Icc 1 M, (1 / 128 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ((1 / 128 : ℝ) / (1 - 1 / 128)) := mul_le_mul_of_nonneg_left (sum_geom_Icc_le (by norm_num) (by norm_num) M) (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  calc ∑ γ ∈ closedNbhd incompat3 Finset.univ γ₀, ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ)
      ≤ ∑ γ ∈ rootNbhd.biUnion (fun r => (Finset.univ : Finset (Polymer3 N)).filter fun γ => r ∈ γ.1),
          ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ ∑ r ∈ rootNbhd, ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => r ∈ γ.1),
          ‖((2 * u γ : ℝ) : ℂ)‖ * Real.exp (γ.1.card : ℝ) :=
        sum_biUnion_le_sum fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ ∑ _r ∈ rootNbhd, (1 / 16 : ℝ) := Finset.sum_le_sum fun r _ => hPerRoot r
    _ = (rootNbhd.card : ℝ) * (1 / 16 : ℝ) := by simp
    _ ≤ ((16 * γ₀.1.card : ℕ) : ℝ) * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hRootCard) (by norm_num)
    _ = (γ₀.1.card : ℝ) := by push_cast; ring

/-- Curvature majorant `v(γ)` for a single monopole polymer `γ`. -/
def polyCurv {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ) (q : ℤ) (B : BCochain ℝ (isoL N) 2)
    (γ : Polymer3 N) : ℝ :=
  ∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
    (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B) ^ 2

private lemma polyCurv_term_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (q : ℤ) (B : BCochain ℝ (isoL N) 2)
    (γ : Polymer3 N) (ρ : Supp3 γ) :
    (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B) ^ 2 ≤
      40 * (q : ℝ) ^ 2 * (96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ)) *
        (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
  let n := localSpanningSurface hN γ ρ.1
  have hDotEq : bDot ℝ (fun p => (n p : ℝ)) B = ∑ p ∈ localPlaqBox hN γ, (n p : ℝ) * B p := by
    unfold bDot; symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have h0 := localSpanningSurface_support hN γ (fun c hne => (ρ.2.2 c).mp hne) hp
    simp [n, h0]
  have hCS1 : (bDot ℝ (fun p => (n p : ℝ)) B) ^ 2 ≤
      (∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2) := by
    rw [hDotEq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hNsq : ∀ p : BoxCell (isoL N) 2, (n p : ℝ) ^ 2 ≤
      16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := fun p => by
    have hAbs := abs_localSpanningSurface_le hN γ (fun c hne => (ρ.2.2 c).mp hne) p
    have hCS2 : (∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 ≤ (γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq γ.1 (fun _ => (1 : ℝ)) (fun c => |(ρ.1 c : ℝ)|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h; exact h
    have hDotG : ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 = bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
      unfold bDot; refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).trans
        (Finset.sum_congr rfl fun c _ => by ring)
      have h0 : ρ.1 c = 0 := by by_contra hne; exact hc ((ρ.2.2 c).mp hne)
      simp [h0]
    rw [← sq_abs (n p : ℝ), ← hDotG]
    calc |(n p : ℝ)| ^ 2 ≤ (4 * ∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = 16 * (∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 := by ring
      _ ≤ 16 * ((γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hCS2 (by norm_num)
      _ = 16 * (γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 := by ring
  have hSumN : (∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) ≤
      96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
    calc ∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2
        ≤ ∑ _p ∈ localPlaqBox hN γ, 16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) :=
          Finset.sum_le_sum fun p _ => hNsq p
      _ = ((localPlaqBox hN γ).card : ℝ) * (16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by simp
      _ ≤ ((6 * (γ.1.card + 2) ^ 4 : ℕ) : ℝ) * (16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_localPlaqBox_le hN γ) (mul_nonneg (by positivity) (bDot_nonneg _))
      _ = 96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
          push_cast; ring
  have h4pi : (2 * Real.pi) ^ 2 ≤ 40 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
  calc (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (n p : ℝ)) B) ^ 2
      = (2 * Real.pi) ^ 2 * (q : ℝ) ^ 2 * (bDot ℝ (fun p => (n p : ℝ)) B) ^ 2 := by ring
    _ ≤ 40 * (q : ℝ) ^ 2 * ((∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h4pi (sq_nonneg _)) hCS1 (sq_nonneg _) (by positivity)
    _ ≤ 40 * (q : ℝ) ^ 2 * ((96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) *
          bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSumN (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

lemma summable_polyCurv {N : ℕ} [NeZero N] (hN : 2 ≤ N) {α : ℝ} (hα : 3 ≤ α)
    (q : ℤ) (B : BCochain ℝ (isoL N) 2) (γ : Polymer3 N) :
    Summable (fun ρ : Supp3 γ =>
      Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
        (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B) ^ 2) := by
  let C := 40 * (q : ℝ) ^ 2 * (96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ)) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)
  refine ((summable_supp3_weight (by linarith : 0 < α - 1) γ).mul_left C).of_nonneg_of_le
    (fun _ => by positivity) fun ρ => ?_
  have h1 := polyCurv_term_le hN q B γ ρ
  have h2 : bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) ≤
      Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
    linarith [Real.add_one_le_exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))]
  calc Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
        (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B) ^ 2
      ≤ Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
          (C * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
          (C * Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (Real.exp_pos _).le
    _ = C * Real.exp (-(α - 1) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Volume-Uniform Curvature Budget Bound:** for every `N ≥ 2`, `α ≥ 62`, `q : ℤ`, and
`B : BCochain ℝ (isoL N) 2`, `∑ γ, e^{|γ|} polyCurv hN α q B γ ≤ q² ‖B‖₂²`. -/
theorem sum_exp_mul_polyCurv_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {α : ℝ} (hα : 62 ≤ α)
    (q : ℤ) (B : BCochain ℝ (isoL N) 2) :
    (∑ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ) ≤
      (q : ℝ) ^ 2 * bDot ℝ B B := by
  have hEach : ∀ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ ≤
      (q : ℝ) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
        ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 := fun γ => by
    let C := 40 * (q : ℝ) ^ 2 * (96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ)) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)
    have hV : polyCurv hN α q B γ ≤ C * Real.exp (-(α - 3) * (γ.1.card : ℝ)) := by
      have h1 : polyCurv hN α q B γ ≤ C * ∑' ρ : Supp3 γ,
          Real.exp (-(α - 1) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
        rw [← tsum_mul_left]
        refine (summable_polyCurv hN (by linarith) q B γ).tsum_le_tsum (fun ρ => ?_)
          ((summable_supp3_weight (by linarith : 0 < α - 1) γ).mul_left C)
        have hT := polyCurv_term_le hN q B γ ρ
        have hE : bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) ≤
            Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
          linarith [Real.add_one_le_exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))]
        calc _ ≤ Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
              (C * Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (Real.exp_pos _).le
          _ = C * Real.exp (-(α - 1) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have h2 := supp3_tsum_exp_le (α := α - 1) (by linarith) γ
      have hSub : -((α - 1) - 2) * (γ.1.card : ℝ) = -(α - 3) * (γ.1.card : ℝ) := by ring
      rw [hSub] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ
        ≤ Real.exp (γ.1.card : ℝ) * (C * Real.exp (-(α - 3) * (γ.1.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le
      _ = _ := by
          dsimp only [C]; rw [mul_left_comm, ← Real.exp_add]
          have hE : (γ.1.card : ℝ) + -(α - 3) * (γ.1.card : ℝ) = -(α - 4) * (γ.1.card : ℝ) := by ring
          rw [hE]; ring
  have hCountPlaq : ∀ (p : BoxCell (isoL N) 2) (k : ℕ),
      ((Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k).card ≤
        8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k := fun p k => by
    let near3 : Finset (BoxCell (isoL N) 3) := Finset.univ.filter fun c =>
      ∀ ν : Fin 4, (c.1.2 ν).val ≤ (p.1.2 ν).val + (k + 1) ∧ (p.1.2 ν).val ≤ (c.1.2 ν).val + (k + 1)
    have hNearCard : near3.card ≤ 4 * (2 * k + 3) ^ 4 := by
      have hDir3 : Fintype.card (Dir 3) = 4 := by decide
      let emb : BoxCell (isoL N) 3 → Dir 3 × (Fin 4 → ℕ) := fun c => (c.1.1, fun ν => (c.1.2 ν).val)
      have hInj : Function.Injective emb := fun c₁ c₂ hEq =>
        boxCell_ext (congrArg (fun x => x.1.1) hEq) fun ν => congrFun (congrArg Prod.snd hEq) ν
      let target : Finset (Dir 3 × (Fin 4 → ℕ)) :=
        Finset.univ ×ˢ Fintype.piFinset fun ν : Fin 4 =>
          Finset.Icc ((p.1.2 ν).val - (k + 1)) ((p.1.2 ν).val + (k + 1))
      have hSub : near3.image emb ⊆ target := fun x hx => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        have hC := (Finset.mem_filter.mp hc).2
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun ν =>
          Finset.mem_Icc.mpr ⟨by have := (hC ν).2; dsimp only [emb]; omega, (hC ν).1⟩⟩
      calc near3.card = (near3.image emb).card := (Finset.card_image_of_injective _ hInj).symm
        _ ≤ target.card := Finset.card_le_card hSub
        _ = 4 * ∏ ν : Fin 4, ((p.1.2 ν).val + (k + 1) + 1 - ((p.1.2 ν).val - (k + 1))) := by
            simp [target, Finset.card_product, Fintype.card_piFinset, hDir3, Nat.card_Icc]
        _ ≤ 4 * ∏ _ν : Fin 4, (2 * k + 3) := Nat.mul_le_mul_left 4 (Finset.prod_le_prod' fun ν _ => by omega)
        _ = 4 * (2 * k + 3) ^ 4 := by simp
    have hSub : (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k) ⊆
        near3.biUnion fun c => (Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k := fun γ hγ => by
      have hP := (Finset.mem_filter.mp hγ).2
      obtain ⟨c, hc⟩ := γ.2.1
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ν => by
        simpa [hP.2] using localPlaqBox_coord_diff_le hN γ hP.1 hc ν⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hP.2⟩⟩
    calc ((Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k).card
        ≤ (near3.biUnion fun c => (Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k).card :=
          Finset.card_le_card hSub
      _ ≤ ∑ c ∈ near3, ((Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ near3, (2 * (2 ^ 16) ^ k) := Finset.sum_le_sum fun c _ => card_polymers_containing_le c k
      _ = near3.card * (2 * (2 ^ 16) ^ k) := by simp
      _ ≤ (4 * (2 * k + 3) ^ 4) * (2 * (2 ^ 16) ^ k) := Nat.mul_le_mul_right _ hNearCard
      _ = 8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k := by ring
  have hPerPlaq : ∀ p : BoxCell (isoL N) 2,
      (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
        3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) ≤ 1 := fun p => by
    let M := Fintype.card (BoxCell (isoL N) 3)
    have hPart : (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ) ⊆
        (Finset.Icc 1 M).biUnion fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k :=
      fun γ hγ => Finset.mem_biUnion.mpr ⟨γ.1.card, Finset.mem_Icc.mpr ⟨Finset.Nonempty.card_pos γ.2.1, Finset.card_le_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2, rfl⟩⟩
    calc ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
          3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))
        ≤ ∑ γ ∈ (Finset.Icc 1 M).biUnion (fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPart fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) :=
          sum_biUnion_le_sum fun _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ k := Finset.sum_le_sum fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hSumK : (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
              3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) =
              (((Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k)).card : ℝ) *
                (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) := by
            calc (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
                    3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)))
                = ∑ _γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
                    (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) :=
                  Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2.2]
              _ = _ := by simp
          rw [hSumK]
          have hPoly1 : ((k : ℝ) + 2) ^ 4 ≤ 81 * (k : ℝ) ^ 4 := by
            have : (k : ℝ) + 2 ≤ 3 * (k : ℝ) := by linarith
            calc ((k : ℝ) + 2) ^ 4 ≤ (3 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
              _ = 81 * (k : ℝ) ^ 4 := by ring
          have hPoly2 : (2 * (k : ℝ) + 3) ^ 4 ≤ 625 * (k : ℝ) ^ 4 := by
            have : 2 * (k : ℝ) + 3 ≤ 5 * (k : ℝ) := by linarith
            calc (2 * (k : ℝ) + 3) ^ 4 ≤ (5 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
              _ = 625 * (k : ℝ) ^ 4 := by ring
          have hConst : (1555200000 : ℝ) ≤ Real.exp (31 * (k : ℝ)) := by
            calc (1555200000 : ℝ) ≤ (2 : ℝ) ^ 31 := by norm_num
              _ ≤ Real.exp (31 : ℝ) := by simpa using two_pow_le_exp 31
              _ ≤ Real.exp (31 * (k : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          have hK9 : (k : ℝ) ^ 9 ≤ Real.exp (9 * (k : ℝ)) := by
            have hkE : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
            calc (k : ℝ) ^ 9 ≤ (Real.exp (k : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hkE 9
              _ = Real.exp (9 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1
          have h2_16 : ((2 : ℝ) ^ 16) ^ k ≤ Real.exp (16 * (k : ℝ)) := by
            rw [← pow_mul]; simpa [Nat.cast_mul] using two_pow_le_exp (16 * k)
          calc (((Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k)).card : ℝ) *
                (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ)))
              ≤ ((8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k : ℕ) : ℝ) *
                  (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hCountPlaq p k) (by positivity)
            _ = (30720 * (2 * (k : ℝ) + 3) ^ 4 * ((k : ℝ) + 2) ^ 4 * (k : ℝ)) *
                  (((2 : ℝ) ^ 16) ^ k * Real.exp (-(α - 4) * (k : ℝ))) := by push_cast; ring
            _ ≤ (30720 * (625 * (k : ℝ) ^ 4) * (81 * (k : ℝ) ^ 4) * (k : ℝ)) *
                  (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) := by
                refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h2_16 (Real.exp_pos _).le) (by positivity) (by positivity)
                have h1 := mul_le_mul_of_nonneg_left hPoly2 (by norm_num : (0 : ℝ) ≤ 30720)
                have h2 := mul_le_mul h1 hPoly1 (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = ((1555200000 : ℝ) * (k : ℝ) ^ 9) * (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) := by ring
            _ ≤ (Real.exp (31 * (k : ℝ)) * Real.exp (9 * (k : ℝ))) *
                  (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hConst hK9 (by positivity) (Real.exp_pos _).le) (by positivity)
            _ = (Real.exp (60 - α)) ^ k := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
                exact congrArg Real.exp (by ring)
            _ ≤ (1 / 4 : ℝ) ^ k := by
                refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
                calc Real.exp (60 - α) ≤ Real.exp (-(2 : ℕ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
                  _ ≤ (1 / 2 : ℝ) ^ 2 := exp_neg_le_inv_two_pow 2
                  _ = 1 / 4 := by norm_num
      _ ≤ (1 / 4 : ℝ) / (1 - 1 / 4) := sum_geom_Icc_le (by norm_num) (by norm_num) M
      _ ≤ 1 := by norm_num
  calc ∑ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ
      ≤ ∑ γ : Polymer3 N, (q : ℝ) ^ 2 *
          (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
          ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 := Finset.sum_le_sum fun γ _ => hEach γ
    _ = (q : ℝ) ^ 2 * ∑ p : BoxCell (isoL N) 2, (B p) ^ 2 *
          ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) := by
        rw [Finset.mul_sum]
        have hSwap : ∀ γ : Polymer3 N,
            (q : ℝ) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
              ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 =
            ∑ p : BoxCell (isoL N) 2, if p ∈ localPlaqBox hN γ then
              (q : ℝ) ^ 2 * (B p) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)))
            else 0 := fun γ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [Finset.sum_congr rfl fun γ _ => hSwap γ, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
    _ ≤ (q : ℝ) ^ 2 * ∑ p : BoxCell (isoL N) 2, (B p) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hPerPlaq p) (sq_nonneg _)) (sq_nonneg _)
    _ = (q : ℝ) ^ 2 * bDot ℝ B B := by
        congr 1; unfold bDot; exact Finset.sum_congr rfl fun p _ => by ring

end PolymerEstimates

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
