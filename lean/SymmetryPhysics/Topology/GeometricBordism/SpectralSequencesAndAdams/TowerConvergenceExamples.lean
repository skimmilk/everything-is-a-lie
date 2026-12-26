/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.TowerConvergence

/-!
# Concrete Convergence Sanity Checks: 2-Adic Tower and Non-Convergent Counterexample

Instantiates `TowerConvergence` on two concrete bigraded exact couples:
1. **2-adic filtration tower (`twoAdicCouple` over `ℤ`):**
   `⋯ → 2^s ℤ → ⋯ → ℤ`, with `F^s ℤ = 2^s ℤ`, `⋂_s F^s ℤ = ⊥`, `E_1^{s, t} = ZMod 2` (`s ≥ 0`),
   `d_1 = 0`, `lim_r D = 0`, finite `E_2`, and strong convergence yielding
   `F^s ℤ / F^{s+1} ℤ ≃ₗ[ℤ] E_∞ s (n + s) ≃ₗ[ℤ] ZMod 2`.
2. **Non-convergent counterexample (`nonConvergentCouple` over `ZMod 2`):**
   A half-plane exact couple with finite `E_2` (`D_s = ZMod 2` for `s ≥ 1` with `i = id`,
   `D_0 = 0`, `E_0 = ZMod 2`) where `lim D ≠ 0` and `F^0 A_0 / F^1 A_0 →ₗ E_∞ 0 0` is NOT
   surjective, demonstrating that conditional convergence `lim D = 0` is essential.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.TowerConvergence

open SymmetryPhysics.Topology.GeometricBordism.ExactCouple
open BigradedExactCouple

/-! ### Sanity Check 1: 2-Adic Filtration Tower `⋯ → 2^s ℤ → ⋯ → ℤ` -/

section TwoAdicSanityCheck

private abbrev TwoAdicE (s : ℤ) : Type := PLift (0 ≤ s) → ZMod 2
private def twoAdicI (s : ℤ) : ℤ →ₗ[ℤ] ℤ := if 0 ≤ s then (2 : ℤ) • LinearMap.id else LinearMap.id
private def twoAdicJ (s : ℤ) : ℤ →ₗ[ℤ] TwoAdicE s where
  toFun x _ := (x : ZMod 2)
  map_add' x y := funext fun _ => Int.cast_add x y
  map_smul' r x := funext fun _ => by simp

/-- The 2-adic filtration exact couple over `ℤ`: `D s t = ℤ`, `E s t = ZMod 2` for `s ≥ 0`
(and `0` for `s < 0`), `i = × 2` for `s ≥ 0` (and `id` for `s < 0`), `j = mod 2`, `k = 0`. -/
def twoAdicCouple : BigradedExactCouple.{0, 0} ℤ 0 where
  D _ _ := ℤ
  E s _ := TwoAdicE s
  i s _ := twoAdicI s
  j s _ := twoAdicJ (s + (0 : ℕ))
  k _ _ := 0
  exact_ij s _ := by
    ext x
    by_cases hs : 0 ≤ s
    · simp only [twoAdicI, if_pos hs, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, LinearMap.mem_ker, twoAdicJ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
        Pi.zero_apply]
      refine ⟨fun ⟨y, hy⟩ _ => by
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [← hy, Int.cast_mul, Int.cast_ofNat, h2, zero_mul], fun h => ?_⟩
      have h0 : (x : ZMod 2) = 0 := h ⟨by omega⟩
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      rcases h0 with ⟨y, hy⟩; exact ⟨y, by simpa using hy.symm⟩
    · simp only [twoAdicI, if_neg hs, LinearMap.range_id, Submodule.mem_top, true_iff,
        LinearMap.mem_ker]
      funext ⟨h⟩; omega
  exact_jk s _ := by
    ext e; simp only [LinearMap.mem_range, LinearMap.ker_zero, Submodule.mem_top, iff_true]
    by_cases hs : 0 ≤ s + (0 : ℕ)
    · exact ⟨((e ⟨hs⟩).val : ℤ), funext fun ⟨_⟩ => by simp [twoAdicJ]⟩
    · exact ⟨0, funext fun ⟨h⟩ => absurd h hs⟩
  exact_ki s _ := by
    ext x; simp only [LinearMap.range_zero, Submodule.mem_bot, LinearMap.mem_ker, twoAdicI]
    split_ifs <;> simp

lemma twoAdicCouple_isHalfPlane : IsHalfPlane twoAdicCouple := fun s hs _ =>
  ⟨fun _ _ => funext fun ⟨h⟩ => absurd h (by omega)⟩

lemma twoAdicCouple_d1_eq_zero (s t : ℤ) : twoAdicCouple.dOut s t = 0 := by
  ext e; change twoAdicJ _ 0 = 0; exact map_zero _

private abbrev twoAdicVal {s t : ℤ} (x : twoAdicCouple.D s t) : ℤ := x

private lemma twoAdicCouple_dCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (x : twoAdicCouple.D s₁ t₁) : twoAdicVal (twoAdicCouple.dCast hs ht x) = twoAdicVal x := by
  subst hs; subst ht; rfl

lemma twoAdicCouple_iIter_apply (m : ℕ) (s t : ℤ) (hs : 0 ≤ s)
    (x : twoAdicCouple.D (s + m) (t + m)) :
    twoAdicVal (twoAdicCouple.iIter m s t x) = (2 : ℤ) ^ m * twoAdicVal x := by
  induction m generalizing s t with
  | zero =>
    change twoAdicVal (twoAdicCouple.dCast (by omega) (by omega) x) = (2 : ℤ) ^ 0 * twoAdicVal x
    rw [twoAdicCouple_dCast, pow_zero, one_mul]
  | succ m ih =>
    rw [BigradedExactCouple.iIter_succ_left]
    change twoAdicI s (twoAdicVal (twoAdicCouple.iIter m (s + 1) (t + 1)
      (twoAdicCouple.dCast (by omega) (by omega) x))) = _
    rw [ih (s + 1) (t + 1) (by omega), twoAdicCouple_dCast]
    simp only [twoAdicI, if_pos hs, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      pow_succ', mul_assoc]

lemma twoAdicCouple_filtration_iff (n : ℤ) (s : ℕ) (x : twoAdicCouple.D 0 n) :
    x ∈ filtration twoAdicCouple n s ↔ (2 : ℤ) ^ s ∣ twoAdicVal x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨twoAdicVal y, twoAdicCouple_iIter_apply s 0 n (by omega) y⟩
  · rintro ⟨y, hy⟩
    let y' : twoAdicCouple.D (0 + s) (n + s) := y
    exact ⟨y', (twoAdicCouple_iIter_apply s 0 n (by omega) y').trans hy.symm⟩

private lemma int_eq_zero_of_two_pow_dvd {x : ℤ} (h : ∀ k : ℕ, (2 : ℤ) ^ k ∣ x) : x = 0 := by
  by_contra hne
  have hdvd : 2 ^ x.natAbs ∣ x.natAbs := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd) (not_le_of_gt Nat.lt_two_pow_self)

lemma twoAdicCouple_iInf_filtration_eq_bot (n : ℤ) :
    ⨅ s : ℕ, filtration twoAdicCouple n s = ⊥ := by
  ext x; simp only [Submodule.mem_iInf, twoAdicCouple_filtration_iff, Submodule.mem_bot]
  exact ⟨int_eq_zero_of_two_pow_dvd, fun h => by subst h; exact fun _ => dvd_zero _⟩

lemma twoAdicCouple_lim_subsingleton (s₀ : ℕ) (t₀ : ℤ) :
    Subsingleton (stemTower twoAdicCouple (s₀ + 1) t₀).lim := by
  refine ⟨fun a b => ?_⟩
  suffices h0 : ∀ c : (stemTower twoAdicCouple (s₀ + 1) t₀).lim, c = 0 by rw [h0 a, h0 b]
  intro c; apply Subtype.ext; funext r
  have hstep : ∀ j : ℕ, twoAdicVal (s := (s₀ + 1 : ℤ) + j) (t := t₀ + j) (c.1 j) =
      2 * twoAdicVal (s := (s₀ + 1 : ℤ) + (j + 1 : ℕ)) (t := t₀ + (j + 1 : ℕ)) (c.1 (j + 1)) := fun j => by
    have hm := ((stemTower twoAdicCouple (s₀ + 1) t₀).mem_lim_iff c.1).mp c.2 j
    let cj1 : twoAdicCouple.D ((s₀ + 1 : ℤ) + (j + 1 : ℕ)) (t₀ + (j + 1 : ℕ)) := c.1 (j + 1)
    let cj : twoAdicCouple.D ((s₀ + 1 : ℤ) + j) (t₀ + j) := c.1 j
    change twoAdicI ((s₀ + 1 : ℤ) + j)
      (twoAdicVal (twoAdicCouple.dCast (by omega) (by omega) cj1)) = twoAdicVal cj at hm
    rw [twoAdicCouple_dCast, twoAdicI, if_pos (by omega)] at hm
    simpa [smul_eq_mul] using hm.symm
  have hpow : ∀ (m j : ℕ), twoAdicVal (s := (s₀ + 1 : ℤ) + j) (t := t₀ + j) (c.1 j) =
      (2 : ℤ) ^ m * twoAdicVal (s := (s₀ + 1 : ℤ) + (j + m : ℕ)) (t := t₀ + (j + m : ℕ))
        (c.1 (j + m)) := fun m => by
    induction m with
    | zero => intro j; simp
    | succ m ih => intro j; rw [ih j, hstep (j + m), pow_succ, mul_assoc, Nat.add_assoc]
  exact int_eq_zero_of_two_pow_dvd fun k =>
    ⟨twoAdicVal (s := (s₀ + 1 : ℤ) + (r + k : ℕ)) (t := t₀ + (r + k : ℕ)) (c.1 (r + k)), hpow k r⟩

lemma twoAdicCouple_pageE2_finite (u v : ℤ) : Finite (twoAdicCouple.pageE 2 u v) := by
  have : Finite (twoAdicCouple.E u v) := Pi.finite
  have : Finite (twoAdicCouple.cycles 1 u v) := Subtype.finite
  have : Finite (twoAdicCouple.subquot 1 u v) :=
    Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  exact Finite.of_equiv _ (twoAdicCouple.pageE_equiv_subquot 2 u v).symm.toEquiv

/-- Via Boardman–Adams convergence, every associated graded piece of the 2-adic filtration
satisfies `2^s ℤ / 2^{s+1} ℤ ≃ₗ[ℤ] E_∞ s (n + s) ≃ₗ[ℤ] ZMod 2`. -/
def twoAdicCouple_graded_equiv_ZMod2 (n : ℤ) (s : ℕ) :
    filtrationGraded twoAdicCouple n s ≃ₗ[ℤ] ZMod 2 :=
  have hb0 : boundariesInfty twoAdicCouple s (n + s) = ⊥ := by
    rw [twoAdicCouple_isHalfPlane.boundariesInfty_eq s (n + s)]
    ext e; simp only [BigradedExactCouple.boundaries, Submodule.mem_map, LinearMap.mem_ker,
      Submodule.mem_bot]
    refine ⟨fun ⟨x, hx, hxe⟩ => ?_, fun h => ⟨0, map_zero _, by rw [map_zero, h]⟩⟩
    have h1 : (2 : ℤ) ^ s * twoAdicVal x = 0 := by
      have h2 := twoAdicCouple_iIter_apply s ((s : ℤ) - s) (n + s - s) (by omega)
        (twoAdicCouple.dCast (by omega) (by omega) x)
      rw [twoAdicCouple_dCast] at h2
      exact h2.symm.trans hx
    have hx0 : twoAdicVal x = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero s (by decide : (2 : ℤ) ≠ 0))
    have hx0' : x = 0 := hx0
    rw [hx0', map_zero] at hxe; exact hxe.symm
  (strong_convergence_filtration_equiv_EInfty twoAdicCouple twoAdicCouple_isHalfPlane n s
    (twoAdicCouple_lim_subsingleton s (n + s)) twoAdicCouple_pageE2_finite).trans <|
    (LinearEquiv.ofBijective
      (Submodule.liftQ _ (cyclesInfty twoAdicCouple s (n + s)).subtype (by
        rintro ⟨e, _⟩ he
        rw [Submodule.mem_comap, Submodule.coe_subtype, hb0, Submodule.mem_bot] at he; exact he))
      ⟨by
        rw [← LinearMap.ker_eq_bot]; ext q
        refine Submodule.Quotient.induction_on _ q fun ⟨e, _⟩ => ?_; simp [hb0],
       fun e => ⟨Submodule.Quotient.mk ⟨e, by
         rw [cyclesInfty, Submodule.mem_iInf]; intro _; exact ⟨0, by rw [map_zero]; rfl⟩⟩, rfl⟩⟩).trans
      { toFun := fun f => f ⟨by omega⟩, invFun := fun x _ => x
        left_inv := fun _ => funext fun ⟨_⟩ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

end TwoAdicSanityCheck

/-! ### Sanity Check 2: Necessity of `lim D = 0` (Finite-`E₂` Non-Convergent Counterexample) -/

section NonConvergentCounterexample

private abbrev NCE (s : ℤ) : Type := PLift (s = 0) → ZMod 2
private abbrev NCD (s : ℤ) : Type := PLift (1 ≤ s) → ZMod 2
private def ncI (s : ℤ) : NCD (s + 1) →ₗ[ZMod 2] NCD s where
  toFun f h := f ⟨by have := h.down; omega⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
private def ncK (s : ℤ) : NCE s →ₗ[ZMod 2] NCD (s + 1) where
  toFun f _ := if h : s = 0 then f ⟨h⟩ else 0
  map_add' _ _ := funext fun _ => by split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by split_ifs <;> simp

/-- Half-plane finite-`E₂` exact couple with `D s t = ZMod 2` (`s ≥ 1`, `i = id`), `D 0 t = 0`,
`E 0 t = ZMod 2`, showing that `F^0 A_0 / F^1 A_0 → E_∞ 0 0` is NOT surjective when `lim D ≠ 0`. -/
def nonConvergentCouple : BigradedExactCouple.{0, 0} (ZMod 2) 0 where
  D s _ := NCD s; E s _ := NCE s; i s _ := ncI s; j _ _ := 0; k s _ := ncK s
  exact_ij s _ := by
    ext x; simp only [LinearMap.mem_range, LinearMap.ker_zero, Submodule.mem_top, iff_true]
    exact ⟨fun _ => if h : 1 ≤ s then x ⟨h⟩ else 0, funext fun ⟨h⟩ => by simp [ncI, h]⟩
  exact_jk s _ := by
    ext e; simp only [LinearMap.range_zero, Submodule.mem_bot, LinearMap.mem_ker]
    by_cases hs : s = 0
    · subst hs
      exact ⟨fun h => by rw [h, map_zero], fun h => funext fun ⟨_⟩ => by
        simpa [ncK] using congrFun h ⟨by omega⟩⟩
    · exact ⟨fun h => by rw [h, map_zero], fun _ => funext fun ⟨h⟩ => by omega⟩
  exact_ki s _ := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    by_cases hs : s = 0
    · subst hs
      exact ⟨fun _ => funext fun ⟨h⟩ => by omega,
        fun _ => ⟨fun _ => x ⟨by omega⟩, funext fun ⟨_⟩ => by simp [ncK]⟩⟩
    · refine ⟨fun ⟨e, he⟩ => by rw [← he]; funext ⟨h⟩; simp [ncI, ncK, hs],
        fun hx => ⟨0, funext fun ⟨h⟩ => ?_⟩⟩
      simpa [ncI] using (congrFun hx ⟨by omega⟩).symm

lemma nonConvergentCouple_isHalfPlane : IsHalfPlane nonConvergentCouple := fun s hs _ =>
  ⟨fun _ _ => funext fun ⟨h⟩ => absurd h (by omega)⟩

lemma nonConvergentCouple_pageE2_finite (u v : ℤ) : Finite (nonConvergentCouple.pageE 2 u v) := by
  have : Finite (nonConvergentCouple.E u v) := Pi.finite
  have : Finite (nonConvergentCouple.cycles 1 u v) := Subtype.finite
  have : Finite (nonConvergentCouple.subquot 1 u v) :=
    Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  exact Finite.of_equiv _ (nonConvergentCouple.pageE_equiv_subquot 2 u v).symm.toEquiv

lemma nonConvergentCouple_not_surjective :
    ¬ Function.Surjective (filtrationToEInfty nonConvergentCouple 0 0) := by
  intro hsurj
  let e1 : nonConvergentCouple.E 0 0 := fun _ => 1
  have hdcast : ∀ {a b c d : ℤ} (ha : a = c) (hb : b = d) (y : nonConvergentCouple.D a b) (h),
      (nonConvergentCouple.dCast ha hb y : NCD c) h = (y : NCD a) ⟨by have := h.down; omega⟩ := by
    intro _ _ _ _ ha hb y h; subst ha; subst hb; rfl
  have hiter : ∀ (k : ℕ) (s t : ℤ) (hs : 1 ≤ s) (x : nonConvergentCouple.D (s + k) (t + k)),
      (nonConvergentCouple.iIter k s t x : NCD s) ⟨hs⟩ = (x : NCD (s + k)) ⟨by omega⟩ := by
    intro k; induction k with
    | zero => intro s t hs x; exact hdcast (by omega) (by omega) x ⟨hs⟩
    | succ k ih =>
      intro s t hs x; rw [BigradedExactCouple.iIter_succ_left]
      change (nonConvergentCouple.iIter k (s + 1) (t + 1) _ : NCD (s + 1)) ⟨by omega⟩ = _
      rw [ih (s + 1) (t + 1) (by omega)]
      exact hdcast (by omega) (by omega) x _
  have he1 : e1 ∈ cyclesInfty nonConvergentCouple 0 0 := by
    rw [cyclesInfty, Submodule.mem_iInf]; intro m
    refine ⟨fun _ => 1, funext fun ⟨h⟩ => ?_⟩
    exact hiter m 1 0 h (fun _ => 1)
  rcases hsurj (Submodule.Quotient.mk ⟨e1, he1⟩) with ⟨q, hq⟩
  have hsub : Subsingleton (filtrationGraded nonConvergentCouple 0 0) :=
    ⟨fun a b => Submodule.Quotient.induction_on _ a fun ⟨x, _⟩ =>
      Submodule.Quotient.induction_on _ b fun ⟨y, _⟩ => by
        have hxy : x = y := funext fun ⟨h⟩ => by omega
        subst hxy; rfl⟩
  rw [Subsingleton.elim q 0, map_zero] at hq
  have h0' : (⟨e1, he1⟩ : cyclesInfty nonConvergentCouple 0 0) ∈
      Submodule.comap (cyclesInfty nonConvergentCouple 0 0).subtype
        (boundariesInfty nonConvergentCouple 0 0) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq.symm
  have h0 : e1 ∈ boundariesInfty nonConvergentCouple ((0 : ℕ) : ℤ) 0 := h0'
  rw [nonConvergentCouple_isHalfPlane.boundariesInfty_eq 0 0,
    nonConvergentCouple.boundaries_zero, Submodule.mem_bot] at h0
  exact one_ne_zero (congrFun h0 ⟨rfl⟩)

end NonConvergentCounterexample

end SymmetryPhysics.Topology.GeometricBordism.TowerConvergence
