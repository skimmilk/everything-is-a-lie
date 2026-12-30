/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Sum
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.CombinatorialPlanarMap

/-!
# Transposition-Orbit Counting Lemmas for Finite Permutations

Proves the pure finite-permutation orbit-counting identities used in Euler induction on planar
straight-line graphs:

1. `card_permOrbit_mul_swap_of_reach`: multiplying `π` by `Equiv.swap u v` with `u ≠ v` in the
   same orbit increases the orbit count by `1`.
2. `card_permOrbit_mul_swap_of_not_reach`: multiplying `π` by `Equiv.swap u v` with `u, v` in
   different orbits decreases the orbit count by `1`.
3. `card_permOrbit_restrict_twoCycle`: restricting a permutation fixing a 2-cycle `{a, b}` to its
   complement decreases the orbit count by `1`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section

section PermOrbits

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Power helper: if `u ≠ v` and `v = (π ^ m) u` with `0 < m < permPeriod π u`, then under
`π' = π * Equiv.swap u v`, the orbit of `u` splits cleanly into `{ (π^k) u | 0 < k ≤ m }` (orbit of
`v`) and `{ (π^k) u | m < k ≤ permPeriod π u }` (orbit of `u`). -/
theorem card_permOrbit_mul_swap_of_reach (π : Equiv.Perm D) {u v : D} (hne : u ≠ v)
    (hreach : permReach π u v) :
    Nat.card (PermOrbit (π * Equiv.swap u v)) = Nat.card (PermOrbit π) + 1 := by
  classical
  set π' := π * Equiv.swap u v
  set p := permPeriod π u
  have hp_pos : 0 < p := permPeriod_pos π u
  -- Find the unique `0 < m < p` with `(π ^ m) u = v`
  obtain ⟨n₀, hn₀⟩ := hreach
  let m := n₀ % p
  have hm_lt : m < p := Nat.mod_lt _ hp_pos
  have hm_eq : (π ^ m) u = v := by rw [pow_mod_permPeriod]; exact hn₀
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm_eq; exact hne hm_eq
  -- Orbit A (starting at `v` under `π'`): `(π' ^ k) v = (π ^ k) u` for `1 ≤ k ≤ m`, and `(π' ^ m) v = v`
  have hpow_v : ∀ k : ℕ, 1 ≤ k → k ≤ m → (π' ^ k) v = (π ^ k) u := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [π', Equiv.Perm.mul_apply]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        have hne_u : (π ^ k) u ≠ u := by
          intro h; exact pow_ne_of_lt_permPeriod π u (by omega : 0 < k) (by omega) h.symm
        have hne_v : (π ^ k) u ≠ v := by
          rw [← hm_eq]; exact pow_ne_of_lt_permPeriod π u (by omega : k < m) hm_lt
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
        rw [pow_succ', Equiv.Perm.mul_apply]
  -- Orbit B (starting at `u` under `π'`): `(π' ^ k) u = (π ^ (m + k)) u` for `1 ≤ k ≤ p - m`
  have hpow_u : ∀ k : ℕ, 1 ≤ k → k ≤ p - m → (π' ^ k) u = (π ^ (m + k)) u := by
    intro k hk1 hkpm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [π', ← hm_eq, pow_succ']
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        have hne_u : (π ^ (m + k)) u ≠ u := by
          intro h; exact pow_ne_of_lt_permPeriod π u (by omega : 0 < m + k) (by omega) h.symm
        have hne_v : (π ^ (m + k)) u ≠ v := by
          rw [← hm_eq]; exact (pow_ne_of_lt_permPeriod π u (by omega : m < m + k) (by omega)).symm
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
        rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  have hA_closed : ∀ k : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (π' ^ k) v = (π ^ j) u := by
    intro k
    have hmod : (π' ^ m) v = v := by rw [hpow_v m hm_pos le_rfl, hm_eq]
    have hmul : ∀ q : ℕ, (π' ^ (m * q)) v = v := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmod, ih]
    have hr : (π' ^ k) v = (π' ^ (k % m)) v := by
      conv_lhs => rw [← Nat.div_add_mod k m]
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    rw [hr]
    by_cases h0 : k % m = 0
    · rw [h0, pow_zero]; exact ⟨m, hm_pos, le_rfl, hm_eq.symm⟩
    · exact ⟨k % m, by omega, (Nat.mod_lt k hm_pos).le, hpow_v _ (by omega) (Nat.mod_lt k hm_pos).le⟩
  have hB_closed : ∀ k : ℕ, ∃ j : ℕ, m < j ∧ j ≤ p ∧ (π' ^ k) u = (π ^ j) u := by
    intro k
    have hpm : 0 < p - m := by omega
    have hmod : (π' ^ (p - m)) u = u := by
      rw [hpow_u (p - m) hpm le_rfl, Nat.add_sub_of_le hm_lt.le, pow_permPeriod]
    have hmul : ∀ q : ℕ, (π' ^ ((p - m) * q)) u = u := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmod, ih]
    have hr : (π' ^ k) u = (π' ^ (k % (p - m))) u := by
      conv_lhs => rw [← Nat.div_add_mod k (p - m)]
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    rw [hr]
    by_cases h0 : k % (p - m) = 0
    · rw [h0, pow_zero]; exact ⟨p, hm_lt, le_rfl, (pow_permPeriod π u).symm⟩
    · exact ⟨m + k % (p - m), by omega, by have := Nat.mod_lt k hpm; omega,
        hpow_u _ (by omega) (Nat.mod_lt k hpm).le⟩
  have huv_disj : ¬ permReach π' u v := by
    rintro ⟨k, hk⟩
    obtain ⟨j, hjm, hjp, hj⟩ := hB_closed k
    rw [hk, ← hm_eq] at hj
    by_cases hjeq : j = p
    · rw [hjeq, pow_permPeriod] at hj; exact hne (hj.symm.trans hm_eq)
    · exact pow_ne_of_lt_permPeriod π u hjm (by omega) hj
  -- Every `x` outside the `π`-orbit of `u` has `π' x = π x`
  have houtside : ∀ x : D, ¬ permReach π u x → π' x = π x := by
    intro x hx
    have hxu : x ≠ u := fun h => hx (h ▸ permReach_refl π u)
    have hxv : x ≠ v := fun h => hx (h ▸ ⟨m, hm_eq⟩)
    simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have houtside_pow : ∀ x : D, ¬ permReach π u x → ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, houtside _ (fun h => hx (permReach_trans π h (permReach_symm π ⟨k, rfl⟩)))]
      rw [pow_succ', Equiv.Perm.mul_apply]
  -- Construct explicit bijection `PermOrbit π' ≃ Option (PermOrbit π)`? Better: label `D` by
  -- `{ o : PermOrbit π // o ≠ permOrbitMk π u } ⊕ Bool`!
  let label : D → { o : PermOrbit π // o ≠ permOrbitMk π u } ⊕ Bool := fun x =>
    if h : permReach π u x then
      Sum.inr (decide (permReach π' v x))
    else
      Sum.inl ⟨permOrbitMk π x, fun heq => h ((permOrbitMk_eq_iff π).mp heq.symm)⟩
  have hmem_split : ∀ x : D, permReach π u x → permReach π' v x ∨ permReach π' u x := by
    intro x ⟨k, hk⟩
    have hmod : (π ^ (k % p)) u = x := by rw [pow_mod_permPeriod]; exact hk
    by_cases h0 : k % p = 0
    · rw [h0, pow_zero] at hmod; right; exact hmod ▸ permReach_refl π' u
    · by_cases hle : k % p ≤ m
      · left; exact ⟨k % p, by rw [hpow_v _ (by omega) hle, hmod]⟩
      · right; exact ⟨k % p - m, by
          rw [hpow_u _ (by omega) (by have := Nat.mod_lt k hp_pos; omega),
            Nat.add_sub_of_le (by omega), hmod]⟩
  have hsurj : Function.Surjective label := by
    rintro (⟨o, ho⟩ | b)
    · obtain ⟨x, rfl⟩ := permOrbitMk_surjective π o
      have hx : ¬ permReach π u x := fun h => ho ((permOrbitMk_eq_iff π).mpr h).symm
      exact ⟨x, by dsimp only [label]; rw [dif_neg hx]⟩
    · cases b
      · refine ⟨u, ?_⟩
        dsimp only [label]; rw [dif_pos (permReach_refl π u)]
        have hnv : ¬ permReach π' v u := fun h => huv_disj (permReach_symm π' h)
        simp [hnv]
      · refine ⟨v, ?_⟩
        dsimp only [label]; rw [dif_pos ⟨m, hm_eq⟩]
        simp [permReach_refl]
  have hinv : ∀ x : D, label (π' x) = label x := by
    intro x
    by_cases hx : permReach π u x
    · have hx' : permReach π u (π' x) := by
        rcases hmem_split x hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · obtain ⟨j, _, _, hj⟩ := hA_closed (k + 1)
          rw [pow_succ', Equiv.Perm.mul_apply] at hj; exact ⟨j, hj.symm⟩
        · obtain ⟨j, _, _, hj⟩ := hB_closed (k + 1)
          rw [pow_succ', Equiv.Perm.mul_apply] at hj; exact ⟨j, hj.symm⟩
      dsimp only [label]; rw [dif_pos hx', dif_pos hx]
      congr 1; apply decide_eq_decide.mpr
      exact ⟨fun h => permReach_trans π' h (permReach_symm π' ⟨1, by simp⟩),
        fun h => permReach_trans π' h ⟨1, by simp⟩⟩
    · have hx' : ¬ permReach π u (π' x) := by
        rw [houtside x hx]
        intro h; exact hx (permReach_trans π h (permReach_symm π ⟨1, by simp⟩))
      dsimp only [label]; rw [dif_neg hx', dif_neg hx]
      congr 1; apply Subtype.ext
      change permOrbitMk π (π' x) = permOrbitMk π x
      rw [houtside x hx, permOrbitMk_apply]
  have hreach_lbl : ∀ x y : D, label x = label y → permReach π' x y := by
    intro x y hxy
    by_cases hx : permReach π u x <;> by_cases hy : permReach π u y
    · dsimp only [label] at hxy; rw [dif_pos hx, dif_pos hy] at hxy
      have hiff : permReach π' v x ↔ permReach π' v y :=
        decide_eq_decide.mp (Sum.inr.inj hxy)
      rcases hmem_split x hx with hvx | hux
      · exact permReach_trans π' (permReach_symm π' hvx) (hiff.mp hvx)
      · have hny : ¬ permReach π' v y := fun hvy =>
          huv_disj (permReach_trans π' hux (permReach_symm π' (hiff.mpr hvy)))
        rcases hmem_split y hy with hvy | huy
        · exact absurd hvy hny
        · exact permReach_trans π' (permReach_symm π' hux) huy
    · dsimp only [label] at hxy; rw [dif_pos hx, dif_neg hy] at hxy; exact absurd hxy (by simp)
    · dsimp only [label] at hxy; rw [dif_neg hx, dif_pos hy] at hxy; exact absurd hxy (by simp)
    · dsimp only [label] at hxy; rw [dif_neg hx, dif_neg hy] at hxy
      have hmk : permOrbitMk π x = permOrbitMk π y := congrArg Subtype.val (Sum.inl.inj hxy)
      obtain ⟨k, hk⟩ := (permOrbitMk_eq_iff π).mp hmk
      exact ⟨k, by rw [houtside_pow x hx k, hk]⟩
  let : Fintype (PermOrbit π) := Fintype.ofFinite _
  have hcard := natCard_permOrbit_of_label π' label hsurj hinv hreach_lbl
  rw [hcard, Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
  have hpos_card : 1 ≤ Fintype.card (PermOrbit π) :=
    Fintype.card_pos_iff.mpr ⟨permOrbitMk π u⟩
  omega

/-- Second direction (5-line corollary): when `u` and `v` lie in DIFFERENT `π`-orbits, multiplying
by `Equiv.swap u v` merges them, decreasing the orbit count by `1`. -/
theorem card_permOrbit_mul_swap_of_not_reach (π : Equiv.Perm D) {u v : D}
    (hnot : ¬ permReach π u v) :
    Nat.card (PermOrbit (π * Equiv.swap u v)) + 1 = Nat.card (PermOrbit π) := by
  have hne : u ≠ v := fun h => hnot (h ▸ permReach_refl π u)
  set π' := π * Equiv.swap u v
  have hmul : π' * Equiv.swap u v = π := by
    ext x; simp [π']
  have hreach' : permReach π' u v := by
    have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ permPeriod π v → (π' ^ k) u = (π ^ k) v := by
      intro k hk1 hkp
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [π']
        · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          have hne_u : (π ^ k) v ≠ u := fun h => hnot (permReach_symm π ⟨k, h⟩)
          have hne_v : (π ^ k) v ≠ v := fun h =>
            pow_ne_of_lt_permPeriod π v (by omega : 0 < k) (by omega) h.symm
          simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
          rw [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨permPeriod π v, by rw [hpow _ (permPeriod_pos π v) le_rfl, pow_permPeriod]⟩
  have h := card_permOrbit_mul_swap_of_reach π' hne hreach'
  rw [hmul] at h; exact h.symm

/-- Restricting a permutation `φ₂` on `D` that swaps `a ↔ b` (`a ≠ b`) to `D' = { x // x ≠ a ∧ x ≠ b }`
decreases the orbit count by exactly `1` (the single 2-cycle `{a, b}`). -/
lemma card_permOrbit_restrict_twoCycle (φ₂ : Equiv.Perm D) {a b : D} (hab : a ≠ b)
    (hfa : φ₂ a = b) (hfb : φ₂ b = a)
    {D' : Type*} [Fintype D'] (e : D' ≃ { x : D // x ≠ a ∧ x ≠ b })
    (φ' : Equiv.Perm D') (hφ' : ∀ x : D', (e (φ' x)).1 = φ₂ (e x).1) :
    Nat.card (PermOrbit φ₂) = Nat.card (PermOrbit φ') + 1 := by
  classical
  have hφ'_pow : ∀ (k : ℕ) (x : D'), (e ((φ' ^ k) x)).1 = (φ₂ ^ k) (e x).1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply, hφ', ih, pow_succ', Equiv.Perm.mul_apply]
  have hmem_ab : ∀ x : D, x = a ∨ x = b → ∀ k : ℕ, (φ₂ ^ k) x = a ∨ (φ₂ ^ k) x = b := by
    intro x hx k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · right; rw [h, hfa]
      · left; rw [h, hfb]
  let label : D → Option (PermOrbit φ') := fun x =>
    if h : x ≠ a ∧ x ≠ b then some (permOrbitMk φ' (e.symm ⟨x, h⟩)) else none
  have hsurj : Function.Surjective label := by
    rintro (none | o)
    · exact ⟨a, by dsimp only [label]; rw [dif_neg (fun h => h.1 rfl)]⟩
    · obtain ⟨x, rfl⟩ := permOrbitMk_surjective φ' o
      refine ⟨(e x).1, ?_⟩
      dsimp only [label]; rw [dif_pos (e x).2]
      have hsym : e.symm ⟨(e x).1, (e x).2⟩ = x := by
        have : (⟨(e x).1, (e x).2⟩ : { y : D // y ≠ a ∧ y ≠ b }) = e x := rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hsym]
  have hinv : ∀ x : D, label (φ₂ x) = label x := by
    intro x
    by_cases h : x ≠ a ∧ x ≠ b
    · have h2 : φ₂ x ≠ a ∧ φ₂ x ≠ b :=
        ⟨fun heq => h.2 (φ₂.injective (heq.trans hfb.symm)),
         fun heq => h.1 (φ₂.injective (heq.trans hfa.symm))⟩
      dsimp only [label]; rw [dif_pos h2, dif_pos h]; congr 1
      have hstep : e.symm ⟨φ₂ x, h2⟩ = φ' (e.symm ⟨x, h⟩) := by
        apply e.injective; rw [Equiv.apply_symm_apply]
        apply Subtype.ext; rw [hφ']; simp [Equiv.apply_symm_apply]
      rw [hstep, permOrbitMk_apply]
    · have hxab : x = a ∨ x = b := by
        by_contra hn; push Not at hn; exact h hn
      have h2 : ¬ (φ₂ x ≠ a ∧ φ₂ x ≠ b) := by
        rcases hxab with rfl | rfl
        · rw [hfa]; intro h'; exact h'.2 rfl
        · rw [hfb]; intro h'; exact h'.1 rfl
      dsimp only [label]; rw [dif_neg h2, dif_neg h]
  have hreach_lbl : ∀ x y : D, label x = label y → permReach φ₂ x y := by
    intro x y hxy
    by_cases hx : x ≠ a ∧ x ≠ b <;> by_cases hy : y ≠ a ∧ y ≠ b
    · dsimp only [label] at hxy; rw [dif_pos hx, dif_pos hy] at hxy
      obtain ⟨k, hk⟩ := (permOrbitMk_eq_iff φ').mp (Option.some.inj hxy)
      refine ⟨k, ?_⟩
      have h1 := hφ'_pow k (e.symm ⟨x, hx⟩)
      rw [hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      exact h1.symm
    · dsimp only [label] at hxy; rw [dif_pos hx, dif_neg hy] at hxy; exact absurd hxy (by simp)
    · dsimp only [label] at hxy; rw [dif_neg hx, dif_pos hy] at hxy; exact absurd hxy (by simp)
    · have hxab : x = a ∨ x = b := by by_contra hn; push Not at hn; exact hx hn
      have hyab : y = a ∨ y = b := by by_contra hn; push Not at hn; exact hy hn
      rcases hxab with rfl | rfl <;> rcases hyab with hy1 | hy2
      · rw [hy1]; exact permReach_refl φ₂ x
      · rw [hy2]; exact ⟨1, by simp [hfa]⟩
      · rw [hy1]; exact ⟨1, by simp [hfb]⟩
      · rw [hy2]; exact permReach_refl φ₂ x
  let : Fintype (PermOrbit φ') := Fintype.ofFinite _
  have hcard := natCard_permOrbit_of_label φ₂ label hsurj hinv hreach_lbl
  rw [hcard, Fintype.card_option, Nat.card_eq_fintype_card]

end PermOrbits

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
