/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.ProjectiveSteenrodManifolds

/-!
# General Product Poincaré–Steenrod Manifolds `M × ℝℙ^n` and Whitney Product Formula

Constructs the concrete `PoincareSteenrodManifold (d + n)` instance `prodRPManifold M n` for any
`M : PoincareSteenrodManifold d` and `n : ℕ` over the truncated polynomial algebra
`TruncPoly M.A n ≅ H^*(M; 𝔽₂)[b] / (b^{n+1})`:
- Cartan-tensor Steenrod squares `Sq^r = ∑_{p+q=r} rpSqOp p ∘ TruncPoly.map (M.Sq q)`,
- Full Cartan formula and low-degree Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`,
  `Sq² Sq² = Sq³ Sq¹`),
- Product Wu classes `v_k(M × ℝℙ^n) = ∑_{i+j=k} rpWu n i • M.v j b^i` satisfying Wu duality,
- Whitney product formula `prodRPManifold_w`: `((prodRPManifold M n).w r).coeff j = rpSW n j • M.w (r - j)`,
- Stiefel–Whitney number reductions for `M⁴ × ℝℙ²` (`prodRP2_dim4_sw`) and `M⁵ × ℝℙ²` (`prodRP2_dim5_w2w5`).
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open EverythingIsALie.Topology.BordismHomology
open scoped BigOperators

private def prodRPS {d : ℕ} (M : PoincareSteenrodManifold d) (n p : ℕ) :
    TruncPoly M.A n →ₗ[ZMod 2] TruncPoly M.A n := rpSqOp M.A n p

private def prodRPT {d : ℕ} (M : PoincareSteenrodManifold d) (n q : ℕ) :
    TruncPoly M.A n →ₗ[ZMod 2] TruncPoly M.A n := TruncPoly.map (M.Sq q)

private def prodRPSq {d : ℕ} (M : PoincareSteenrodManifold d) (n r : ℕ) :
    TruncPoly M.A n →ₗ[ZMod 2] TruncPoly M.A n :=
  ∑ p ∈ Finset.range (r + 1), (prodRPS M n p).comp (prodRPT M n (r - p))

private lemma prodRPSq_apply {d : ℕ} (M : PoincareSteenrodManifold d) (n r : ℕ)
    (f : TruncPoly M.A n) :
    prodRPSq M n r f = ∑ p ∈ Finset.range (r + 1), prodRPS M n p (prodRPT M n (r - p) f) := by
  simp [prodRPSq]

private lemma prodRP_add_self {d : ℕ} (M : PoincareSteenrodManifold d) (n : ℕ)
    (x : TruncPoly M.A n) : x + x = 0 := by ext i; exact M.add_self_eq_zero _

private lemma prodRPS_comm_T {d : ℕ} (M : PoincareSteenrodManifold d) (n p q : ℕ)
    (f : TruncPoly M.A n) : prodRPS M n p (prodRPT M n q f) = prodRPT M n q (prodRPS M n p f) := by
  ext i
  change (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) • M.Sq q (f.coeff ⟨i.1 - p, by omega⟩) else 0) =
    M.Sq q (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) • f.coeff ⟨i.1 - p, by omega⟩ else 0)
  split_ifs; exact (map_smul _ _ _).symm; exact (map_zero _).symm

private lemma prodRPT_zero {d : ℕ} (M : PoincareSteenrodManifold d) (n : ℕ)
    (f : TruncPoly M.A n) : prodRPT M n 0 f = f := by ext i; exact M.sq_zero _

private lemma prodRPT_cartan {d : ℕ} (M : PoincareSteenrodManifold d) (n q : ℕ)
    (f g : TruncPoly M.A n) :
    prodRPT M n q (f * g) = ∑ a ∈ Finset.range (q + 1), prodRPT M n a f * prodRPT M n (q - a) g := by
  ext i
  rw [TruncPoly.sum_coeff]
  change M.Sq q (∑ x ∈ Finset.antidiagonal i.1, f.coeffNat x.1 * g.coeffNat x.2) =
    ∑ a ∈ Finset.range (q + 1), ∑ x ∈ Finset.antidiagonal i.1,
      (prodRPT M n a f).coeffNat x.1 * (prodRPT M n (q - a) g).coeffNat x.2
  rw [map_sum]; simp_rw [M.cartan]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = i.1 := Finset.mem_antidiagonal.mp hx
  rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
    TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
  rfl

private lemma prodRPSq_cartan {d : ℕ} (M : PoincareSteenrodManifold d) (n r : ℕ)
    (f g : TruncPoly M.A n) :
    prodRPSq M n r (f * g) =
      ∑ k ∈ Finset.range (r + 1), prodRPSq M n k f * prodRPSq M n (r - k) g := by
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ
      (Finset.range (r + 1) ×ˢ Finset.range (r + 1))).filter
      (fun q => q.1.1 + q.1.2 + q.2.1 + q.2.2 = r)
  let F : ((ℕ × ℕ) × (ℕ × ℕ)) → TruncPoly M.A n :=
    fun q => prodRPS M n q.1.1 (prodRPT M n q.1.2 f) * prodRPS M n q.2.1 (prodRPT M n q.2.2 g)
  have hL : prodRPSq M n r (f * g) = ∑ q ∈ Q, F q := by
    rw [prodRPSq_apply]
    have h1 : ∀ p ∈ Finset.range (r + 1),
        prodRPS M n p (prodRPT M n (r - p) (f * g)) =
        ∑ a ∈ Finset.range (r - p + 1), ∑ u ∈ Finset.range (p + 1),
          F ((u, a), (p - u, r - p - a)) := fun p _ => by
      rw [prodRPT_cartan, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [prodRPS, rpSqOp_cartan]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun s => ((s.2, s.1.2), (s.1.1 - s.2, r - s.1.1 - s.1.2)))
      (fun q => ⟨⟨q.1.1 + q.2.1, q.1.2⟩, q.1.1⟩)
      (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hs ⊢; omega)
      (fun q hq => by simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢; omega)
      (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_range] at hs; exact Sigma.ext (Sigma.ext (by dsimp only; omega) (by simp)) (by simp))
      (fun q hq => by simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      (fun _ _ => rfl)
  have hR : (∑ k ∈ Finset.range (r + 1), prodRPSq M n k f * prodRPSq M n (r - k) g) = ∑ q ∈ Q, F q := by
    have h1 : ∀ k ∈ Finset.range (r + 1),
        prodRPSq M n k f * prodRPSq M n (r - k) g =
        ∑ u ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (r - k + 1),
          F ((u, k - u), (v, r - k - v)) := fun k _ => by
      simp_rw [prodRPSq_apply, Finset.sum_mul, Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun s => ((s.1.2, s.1.1 - s.1.2), (s.2, r - s.1.1 - s.2)))
      (fun q => ⟨⟨q.1.1 + q.1.2, q.1.1⟩, q.2.1⟩)
      (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hs ⊢; omega)
      (fun q hq => by simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢; omega)
      (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_range] at hs; exact Sigma.ext (Sigma.ext (by dsimp only; omega) (by simp)) (by simp))
      (fun q hq => by simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext rfl (by dsimp only; omega)))
      (fun _ _ => rfl)
  rw [hL, hR]

private lemma prodRPSq_adem {d : ℕ} (M : PoincareSteenrodManifold d) (n : ℕ) (f : TruncPoly M.A n) :
    prodRPSq M n 1 (prodRPSq M n 1 f) = 0 ∧
    prodRPSq M n 1 (prodRPSq M n 2 f) = prodRPSq M n 3 f ∧
    prodRPSq M n 2 (prodRPSq M n 2 f) = prodRPSq M n 3 (prodRPSq M n 1 f) := by
  have h1 : ∀ g, prodRPSq M n 1 g = prodRPT M n 1 g + prodRPS M n 1 g := fun g => by
    rw [prodRPSq_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [prodRPS, rpSqOp_zero, prodRPT_zero]
  have h2 : ∀ g, prodRPSq M n 2 g = prodRPT M n 2 g + prodRPS M n 1 (prodRPT M n 1 g) + prodRPS M n 2 g := fun g => by
    rw [prodRPSq_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [prodRPS, rpSqOp_zero, prodRPT_zero]
  have h3 : ∀ g, prodRPSq M n 3 g = prodRPT M n 3 g + prodRPS M n 1 (prodRPT M n 2 g) +
      prodRPS M n 2 (prodRPT M n 1 g) + prodRPS M n 3 g := fun g => by
    rw [prodRPSq_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [prodRPS, rpSqOp_zero, prodRPT_zero]
  have hS11 : ∀ g, prodRPS M n 1 (prodRPS M n 1 g) = 0 := rpSqOp_adem_1_1 _ _
  have hS12 : ∀ g, prodRPS M n 1 (prodRPS M n 2 g) = prodRPS M n 3 g := rpSqOp_adem_1_2 _ _
  have hS22 : ∀ g, prodRPS M n 2 (prodRPS M n 2 g) = prodRPS M n 3 (prodRPS M n 1 g) := rpSqOp_adem_2_2 _ _
  have hT11 : ∀ g, prodRPT M n 1 (prodRPT M n 1 g) = 0 := fun g => by ext i; exact M.adem_1_1 _
  have hT12 : ∀ g, prodRPT M n 1 (prodRPT M n 2 g) = prodRPT M n 3 g := fun g => by ext i; exact M.adem_1_2 _
  have hT22 : ∀ g, prodRPT M n 2 (prodRPT M n 2 g) = prodRPT M n 3 (prodRPT M n 1 g) := fun g => by ext i; exact M.adem_2_2 _
  have hST : ∀ p q g, prodRPT M n q (prodRPS M n p g) = prodRPS M n p (prodRPT M n q g) :=
    fun p q g => (prodRPS_comm_T M n p q g).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h1, map_add, map_add, hT11, hS11, hST, zero_add, add_zero, prodRP_add_self]
  · rw [h1, h2, h3]; simp only [map_add, hST, hT12, hT11, hS11, hS12, map_zero, add_zero]; ring
  · rw [h2, h2, h3, h1]
    simp only [map_add, hST, hT22, hT12, hT11, hS11, hS12, hS22, map_zero, add_zero, zero_add]
    have hdup : prodRPS M n 2 (prodRPT M n 2 f) + prodRPS M n 2 (prodRPT M n 2 f) = 0 := prodRP_add_self M n _
    calc _ = prodRPT M n 3 (prodRPT M n 1 f) + prodRPS M n 3 (prodRPT M n 1 f) +
          prodRPS M n 1 (prodRPT M n 3 f) + prodRPS M n 1 (prodRPT M n 2 (prodRPT M n 1 f)) +
          prodRPS M n 2 (prodRPS M n 1 (prodRPT M n 1 f)) + prodRPS M n 3 (prodRPS M n 1 f) +
          (prodRPS M n 2 (prodRPT M n 2 f) + prodRPS M n 2 (prodRPT M n 2 f)) := by ring
      _ = _ := by rw [hdup, add_zero]; ring

private lemma prodRP_sq_coeff {d : ℕ} (M : PoincareSteenrodManifold d) (n : ℕ)
    (x : TruncPoly M.A n) (j : Fin (n + 1)) :
    (x ^ 2).coeff j = ∑ a : Fin (n + 1), if j.1 = 2 * a.1 then x.coeff a ^ 2 else 0 := by
  have hdecomp : x = ∑ a : Fin (n + 1), TruncPoly.mono a.1 (x.coeff a) := by
    ext i; rw [TruncPoly.sum_coeff, Finset.sum_eq_single i]
    · simp [TruncPoly.mono_coeff]
    · intro a _ ha; simp [TruncPoly.mono_coeff, show i.1 ≠ a.1 from fun h => ha (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsumSq : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → TruncPoly M.A n),
      (∑ a ∈ s, F a) ^ 2 = ∑ a ∈ s, (F a) ^ 2 := fun s F => by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      calc (F a + ∑ b ∈ t, F b) ^ 2
          = F a ^ 2 + (∑ b ∈ t, F b) ^ 2 + (F a * ∑ b ∈ t, F b + F a * ∑ b ∈ t, F b) := by ring
        _ = F a ^ 2 + (∑ b ∈ t, F b) ^ 2 := by rw [prodRP_add_self, add_zero]
  conv_lhs => rw [hdecomp, hsumSq]
  rw [TruncPoly.sum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, TruncPoly.mono_mul_mono, TruncPoly.mono_coeff, sq, show a.1 + a.1 = 2 * a.1 by omega]

/-- Product Poincaré–Steenrod manifold `M × ℝℙ^n` over `TruncPoly M.A n`. -/
def prodRPManifold {d : ℕ} (M : PoincareSteenrodManifold d) (n : ℕ) :
    PoincareSteenrodManifold (d + n) where
  A := TruncPoly M.A n
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ i : Fin (n + 1), (i.1 ≤ k → f.coeff i ∈ M.homog (k - i.1)) ∧ (k < i.1 → f.coeff i = 0)}
      zero_mem' := fun _ => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
      add_mem' := fun {a b} ha hb i =>
        ⟨fun h => Submodule.add_mem _ ((ha i).1 h) ((hb i).1 h), fun h => by simp [(ha i).2 h, (hb i).2 h]⟩
      smul_mem' := fun c {x} hx i =>
        ⟨fun h => Submodule.smul_mem _ c ((hx i).1 h), fun h => by simp [(hx i).2 h]⟩ }
  one_mem_homog := fun i =>
    ⟨fun h => by simp only [TruncPoly.one_coeff, show i.1 = 0 by omega, ↓reduceIte]; exact M.one_mem_homog,
     fun h => by simp [show i.1 ≠ 0 by omega]⟩
  mul_mem_homog := fun {a b x y} hx hy i => by
    refine ⟨fun hik => ?_, fun hik => ?_⟩
    · rw [TruncPoly.mul_coeff]; refine Submodule.sum_mem _ fun p hp => ?_
      have hsum : p.1 + p.2 = i.1 := Finset.mem_antidiagonal.mp hp
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
      by_cases h1 : p.1 ≤ a
      · by_cases h2 : p.2 ≤ b
        · have hm := M.mul_mem_homog ((hx ⟨p.1, by omega⟩).1 h1) ((hy ⟨p.2, by omega⟩).1 h2)
          rwa [show a - p.1 + (b - p.2) = a + b - i.1 by omega] at hm
        · rw [(hy ⟨p.2, by omega⟩).2 (by dsimp only; omega), mul_zero]; exact Submodule.zero_mem _
      · rw [(hx ⟨p.1, by omega⟩).2 (by dsimp only; omega), zero_mul]; exact Submodule.zero_mem _
    · rw [TruncPoly.mul_coeff]; refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = i.1 := Finset.mem_antidiagonal.mp hp
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
      by_cases h1 : a < p.1
      · rw [(hx ⟨p.1, by omega⟩).2 h1, zero_mul]
      · rw [(hy ⟨p.2, by omega⟩).2 (by dsimp only; omega), mul_zero]
  homog_eq_zero_of_gt := fun {k x} hk hx => by
    ext i
    by_cases h : i.1 ≤ k
    · exact M.homog_eq_zero_of_gt (by omega) ((hx i).1 h)
    · exact (hx i).2 (by omega)
  evalTop :=
    ⟨⟨fun f => M.evalTop (f.coeff ⟨n, Nat.lt_succ_self n⟩), fun _ _ => map_add M.evalTop _ _⟩,
     fun c f => map_smul M.evalTop c _⟩
  evalTop_eq_zero_of_ne := fun {k x} hk hx => by
    by_cases h : n ≤ k
    · have hne : k - n ≠ d := by omega
      exact M.evalTop_eq_zero_of_ne hne ((hx ⟨n, Nat.lt_succ_self n⟩).1 h)
    · change M.evalTop (x.coeff ⟨n, Nat.lt_succ_self n⟩) = 0
      rw [(hx ⟨n, Nat.lt_succ_self n⟩).2 (by dsimp only; omega), map_zero]
  poincare_nondeg := fun {k x} hx hpair => by
    ext i
    by_cases hik : i.1 ≤ k
    · by_cases hkd : d < k - i.1
      · exact M.homog_eq_zero_of_gt hkd ((hx i).1 hik)
      · refine M.poincare_nondeg ((hx i).1 hik) fun u hu => ?_
        let y : TruncPoly M.A n := TruncPoly.mono (n - i.1) u
        have hy : ∀ j : Fin (n + 1),
            (j.1 ≤ d + n - k → y.coeff j ∈ M.homog (d + n - k - j.1)) ∧
            (d + n - k < j.1 → y.coeff j = 0) := fun j => by
          simp only [y, TruncPoly.mono_coeff]
          refine ⟨fun hj => ?_, fun hj => if_neg (by omega)⟩
          split_ifs with heq
          · rwa [show d + n - k - j.1 = d - (k - i.1) by omega]
          · exact Submodule.zero_mem _
        have h : M.evalTop ((x * y).coeff ⟨n, Nat.lt_succ_self n⟩) = 0 := hpair y hy
        rw [TruncPoly.mul_coeff, Finset.sum_eq_single (i.1, n - i.1)] at h
        · simpa [y, TruncPoly.coeffNat_of_lt _ i.2,
            TruncPoly.coeffNat_of_lt _ (show n - i.1 < n + 1 by omega), TruncPoly.mono_coeff] using h
        · intro p hp hne
          have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
          simp only [y, TruncPoly.mono_coeff]
          rw [if_neg (fun h2 => hne (Prod.ext (by omega) h2)), mul_zero]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem
    · exact (hx i).2 (by omega)
  Sq := prodRPSq M n
  sq_mem_homog := fun {r k x} hx i => by
    rw [prodRPSq_apply, TruncPoly.sum_coeff]
    refine ⟨fun hik => Submodule.sum_mem _ fun p hp => ?_, fun hik => Finset.sum_eq_zero fun p hp => ?_⟩
    · have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      change (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
        M.Sq (r - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0) ∈ M.homog (k + r - i.1)
      split_ifs with h
      · by_cases hle : i.1 - p ≤ k
        · have hm := M.sq_mem_homog (i := r - p) ((hx ⟨i.1 - p, by omega⟩).1 hle)
          rw [show k - (i.1 - p) + (r - p) = k + r - i.1 by omega] at hm
          exact Submodule.smul_mem _ _ hm
        · rw [(hx ⟨i.1 - p, by omega⟩).2 (by dsimp only; omega), map_zero, smul_zero]
          exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
    · have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      change (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
        M.Sq (r - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0) = 0
      split_ifs with h
      · rw [(hx ⟨i.1 - p, by omega⟩).2 (by dsimp only; omega), map_zero, smul_zero]
      · rfl
  sq_zero := fun x => by
    rw [prodRPSq_apply, Finset.range_one, Finset.sum_singleton, prodRPS, rpSqOp_zero, prodRPT_zero]
  sq_self := fun {k x} hx => by
    ext j
    rw [prodRPSq_apply, TruncPoly.sum_coeff, prodRP_sq_coeff]
    by_cases hev : j.1 % 2 = 0 ∧ j.1 / 2 ≤ k
    · rw [Finset.sum_eq_single (j.1 / 2), Finset.sum_eq_single ⟨j.1 / 2, by omega⟩]
      · rw [if_pos (by dsimp only; omega)]
        change (if h : j.1 / 2 ≤ j.1 then ((j.1 - j.1 / 2).choose (j.1 / 2) : ZMod 2) •
          M.Sq (k - j.1 / 2) (x.coeff ⟨j.1 - j.1 / 2, by omega⟩) else 0) = _
        have hfin : (⟨j.1 - j.1 / 2, by omega⟩ : Fin (n + 1)) = ⟨j.1 / 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hc : (((j.1 - j.1 / 2).choose (j.1 / 2) : ℕ) : ZMod 2) = 1 := by
          rw [show j.1 - j.1 / 2 = j.1 / 2 by omega, Nat.choose_self, Nat.cast_one]
        rw [dif_pos (by omega), hfin, hc, one_smul, M.sq_self ((hx ⟨j.1 / 2, by omega⟩).1 hev.2)]
      · intro a _ ha; exact if_neg (fun h => ha (Fin.ext (by dsimp only; omega)))
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro p hp hne
        have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        change (if h : p ≤ j.1 then ((j.1 - p).choose p : ZMod 2) •
          M.Sq (k - p) (x.coeff ⟨j.1 - p, by omega⟩) else 0) = 0
        split_ifs with h
        · by_cases hle : j.1 - p ≤ k
          · by_cases hlt : j.1 - p < p
            · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
            · have hlt2 : k - (⟨j.1 - p, by omega⟩ : Fin (n + 1)).1 < k - p := by dsimp only; omega
              rw [M.sq_gt hlt2 ((hx ⟨j.1 - p, by omega⟩).1 hle), smul_zero]
          · rw [(hx ⟨j.1 - p, by omega⟩).2 (by dsimp only; omega), map_zero, smul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hL : (∑ p ∈ Finset.range (k + 1), (prodRPS M n p (prodRPT M n (k - p) x)).coeff j) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        change (if h : p ≤ j.1 then ((j.1 - p).choose p : ZMod 2) •
          M.Sq (k - p) (x.coeff ⟨j.1 - p, by omega⟩) else 0) = 0
        split_ifs with h
        · by_cases hle : j.1 - p ≤ k
          · by_cases hlt : j.1 - p < p
            · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
            · have hne : p ≠ j.1 - p := fun heq => hev ⟨by omega, by omega⟩
              have hlt2 : k - (⟨j.1 - p, by omega⟩ : Fin (n + 1)).1 < k - p := by dsimp only; omega
              rw [M.sq_gt hlt2 ((hx ⟨j.1 - p, by omega⟩).1 hle), smul_zero]
          · rw [(hx ⟨j.1 - p, by omega⟩).2 (by dsimp only; omega), map_zero, smul_zero]
        · rfl
      rw [hL]; symm; refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · rw [(hx a).2 (by omega), zero_pow (by decide : 2 ≠ 0)]
      · rfl
  sq_gt := fun {r k x} hkr hx => by
    ext j
    rw [prodRPSq_apply, TruncPoly.sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    change (if h : p ≤ j.1 then ((j.1 - p).choose p : ZMod 2) •
      M.Sq (r - p) (x.coeff ⟨j.1 - p, by omega⟩) else 0) = 0
    split_ifs with h
    · by_cases hle : j.1 - p ≤ k
      · by_cases hlt : j.1 - p < p
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
        · have hlt2 : k - (⟨j.1 - p, by omega⟩ : Fin (n + 1)).1 < r - p := by dsimp only; omega
          rw [M.sq_gt hlt2 ((hx ⟨j.1 - p, by omega⟩).1 hle), smul_zero]
      · rw [(hx ⟨j.1 - p, by omega⟩).2 (by dsimp only; omega), map_zero, smul_zero]
    · rfl
  cartan := prodRPSq_cartan M n
  adem_1_1 := fun f => (prodRPSq_adem M n f).1
  adem_1_2 := fun f => (prodRPSq_adem M n f).2.1
  adem_2_2 := fun f => (prodRPSq_adem M n f).2.2
  v := fun k => ⟨fun i => if i.1 ≤ k then rpWu n i.1 • M.v (k - i.1) else 0⟩
  v_zero := by
    ext i; change (if i.1 ≤ 0 then rpWu n i.1 • M.v (0 - i.1) else 0) = if i.1 = 0 then 1 else 0
    by_cases h : i.1 = 0 <;> simp [h, rpWu, M.v_zero]
  v_mem_homog := fun k i =>
    ⟨fun h => by simp only [h, ↓reduceIte]; exact Submodule.smul_mem _ _ (M.v_mem_homog _),
     fun h => by simp [show ¬ i.1 ≤ k by omega]⟩
  wu_duality := fun {k x} hk hx => by
    change M.evalTop ((prodRPSq M n k x).coeff ⟨n, Nat.lt_succ_self n⟩) =
      M.evalTop (((⟨fun i => if i.1 ≤ k then rpWu n i.1 • M.v (k - i.1) else 0⟩ :
        TruncPoly M.A n) * x).coeff ⟨n, Nat.lt_succ_self n⟩)
    rw [prodRPSq_apply, TruncPoly.sum_coeff, TruncPoly.mul_coeff, map_sum, map_sum]
    rw [← Finset.sum_filter_of_ne (p := fun p => p ≤ n)]
    · symm; rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => q.1 ≤ k)]
      · refine Finset.sum_nbij' (fun q => q.1) (fun p => (p, n - p))
          (fun q hq => by simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hq ⊢; omega)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hp ⊢; omega)
          (fun q hq => by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq; exact Prod.ext rfl (by omega))
          (fun _ _ => rfl)
          (fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
            rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
            change M.evalTop ((if q.1 ≤ k then rpWu n q.1 • M.v (k - q.1) else 0) * x.coeff ⟨q.2, _⟩) =
              M.evalTop (if h : q.1 ≤ n then ((n - q.1).choose q.1 : ZMod 2) •
                M.Sq (k - q.1) (x.coeff ⟨n - q.1, by omega⟩) else 0)
            rw [if_pos hq.2, dif_pos (by omega), smul_mul_assoc, map_smul, map_smul]
            have hfin : (⟨q.2, by omega⟩ : Fin (n + 1)) = ⟨n - q.1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hfin]; congr 1
            by_cases hkd : k - q.1 ≤ d
            · exact (M.wu_duality hkd (by
                have h := (hx ⟨n - q.1, by omega⟩).1 (by dsimp only; omega)
                rwa [show d + n - k - (n - q.1) = d - (k - q.1) by omega] at h)).symm
            · rw [(hx ⟨n - q.1, by omega⟩).2 (by dsimp only; omega), mul_zero, map_zero, map_zero, map_zero])
      · intro q hq hne
        have hsum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
        rw [TruncPoly.coeffNat_of_lt _ (by omega)] at hne
        by_contra hnot; exact hne (by change M.evalTop ((if q.1 ≤ k then _ else 0) * _) = 0; simp [hnot])
    · intro p _ hne; by_contra hnot
      exact hne (by change M.evalTop (if h : p ≤ n then _ else 0) = 0; simp [hnot])

/-- Whitney product formula for `M × ℝℙ^n`: `((prodRPManifold M n).w r).coeff j = rpSW n j · M.w (r - j)`. -/
theorem prodRPManifold_w {d : ℕ} (M : PoincareSteenrodManifold d) (n r : ℕ) (j : Fin (n + 1)) :
    ((prodRPManifold M n).w r).coeff j = if j.1 ≤ r then rpSW n j.1 • M.w (r - j.1) else 0 := by
  by_cases hjr : j.1 ≤ r
  · rw [if_pos hjr]
    have hrpSW : ∑ p ∈ Finset.range (j.1 + 1), (((j.1 - p).choose p : ℕ) : ZMod 2) * rpWu n (j.1 - p) =
        rpSW n j.1 := by
      have h := congrArg (fun f : TruncPoly (ZMod 2) n => f.coeff j) (rpManifold_w_eq_rpSW n j.1)
      rw [TruncPoly.mono_coeff, if_pos rfl] at h; rw [← h, PoincareSteenrodManifold.w]
      change _ = (∑ p ∈ Finset.range (j.1 + 1),
        rpSqOp (ZMod 2) n p (TruncPoly.mono (j.1 - p) (rpWu n (j.1 - p)))).coeff j
      rw [TruncPoly.sum_coeff]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpj : p ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      change _ = (if h : p ≤ j.1 then ((j.1 - p).choose p : ZMod 2) •
        (TruncPoly.mono (n := n) (j.1 - p) (rpWu n (j.1 - p))).coeff ⟨j.1 - p, by omega⟩ else 0)
      rw [dif_pos hpj, TruncPoly.mono_coeff, if_pos rfl, smul_eq_mul]
    rw [PoincareSteenrodManifold.w]
    change (∑ a ∈ Finset.range (r + 1),
      prodRPSq M n a ⟨fun i => if i.1 ≤ r - a then rpWu n i.1 • M.v (r - a - i.1) else 0⟩).coeff j = _
    simp_rw [prodRPSq_apply, TruncPoly.sum_coeff]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun s : Σ _ : ℕ, ℕ => s.2 ≤ j.1 ∧ j.1 - s.2 ≤ r - s.1)]
    · rw [← hrpSW, Finset.sum_smul, PoincareSteenrodManifold.w]
      simp_rw [Finset.smul_sum]; rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun s => ⟨s.2, s.1 - s.2⟩) (fun t => ⟨t.1 + t.2, t.1⟩)
        (fun s hs => by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega)
        (fun t ht => by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at ht ⊢; omega)
        (fun s hs => by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs; exact Sigma.ext (by dsimp only; omega) (by simp))
        (fun t _ => Sigma.ext rfl (by simp))
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
          change (if h : s.2 ≤ j.1 then ((j.1 - s.2).choose s.2 : ZMod 2) •
            M.Sq (s.1 - s.2) (if j.1 - s.2 ≤ r - s.1 then rpWu n (j.1 - s.2) • M.v (r - s.1 - (j.1 - s.2)) else 0)
            else 0) = _
          rw [dif_pos hs.2.1, if_pos hs.2.2, map_smul, smul_smul,
            show r - s.1 - (j.1 - s.2) = r - j.1 - (s.1 - s.2) by omega])
    · intro s _ hne; by_contra hnot
      apply hne
      change (if h : s.2 ≤ j.1 then ((j.1 - s.2).choose s.2 : ZMod 2) •
        M.Sq (s.1 - s.2) (if j.1 - s.2 ≤ r - s.1 then rpWu n (j.1 - s.2) • M.v (r - s.1 - (j.1 - s.2)) else 0)
        else 0) = 0
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnot
      · simp
      · rfl
  · rw [if_neg hjr]; exact ((prodRPManifold M n).w_mem_homog r j).2 (by omega)

private lemma trunc2_mul_coeff2 {R : Type} [CommRing R] (f g : TruncPoly R 2) :
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  rw [TruncPoly.mul_coeff]
  change ∑ p ∈ Finset.antidiagonal 2, f.coeffNat p.1 * g.coeffNat p.2 = _
  rw [show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [TruncPoly.coeffNat]; ring

private lemma rpSW2_vals : rpSW 2 0 = 1 ∧ rpSW 2 1 = 1 ∧ rpSW 2 2 = 1 :=
  ⟨rpSW_zero 2, by rw [rpSW_one 2 (by decide)]; decide, by rw [rpSW_two 2 (by decide)]; decide⟩

/-- Stiefel–Whitney reduction for `M⁴ × ℝℙ²`: `w₆`, `w₁⁶`, `w₃²` equal `w₄`, `w₁⁴`, `w₂²` of `M⁴`. -/
theorem prodRP2_dim4_sw (M : PoincareSteenrodManifold 4) :
    (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 6) = M.evalTop (M.w 4) ∧
    (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 1 ^ 6) = M.evalTop (M.w 1 ^ 4) ∧
    (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 3 ^ 2) = M.evalTop (M.w 2 ^ 2) := by
  have hsw := rpSW2_vals
  have hw6 : (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 6) = M.evalTop (M.w 4) := by
    change M.evalTop (((prodRPManifold M 2).w 6).coeff 2) = _
    rw [prodRPManifold_w]; simp [hsw.2.2]
  have hw3sq : (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 3 ^ 2) = M.evalTop (M.w 2 ^ 2) := by
    rw [sq]
    let f : TruncPoly M.A 2 := (prodRPManifold M 2).w 3
    change M.evalTop ((f * f).coeff 2) = _
    rw [trunc2_mul_coeff2]
    have h0 : f.coeff 0 = M.w 3 := by simp [f, prodRPManifold_w, hsw.1]
    have h1 : f.coeff 1 = M.w 2 := by simp [f, prodRPManifold_w, hsw.2.1]
    have h2 : f.coeff 2 = M.w 1 := by simp [f, prodRPManifold_w, hsw.2.2]
    rw [h0, h1, h2, ← sq, mul_comm (M.w 1) (M.w 3), add_right_comm, M.add_self_eq_zero, zero_add]
  have hw1_6 : (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 1 ^ 6) = M.evalTop (M.w 1 ^ 4) := by
    let x : TruncPoly M.A 2 := (prodRPManifold M 2).w 1
    have hx2 : x ^ 2 = TruncPoly.mono 0 (M.w 1 ^ 2) + TruncPoly.mono 2 1 := by
      ext j; rw [prodRP_sq_coeff, Fin.sum_univ_three]
      fin_cases j
      · simp [x, prodRPManifold_w, hsw.1, TruncPoly.mono_coeff]
      · simp [TruncPoly.mono_coeff]
      · simp [x, prodRPManifold_w, hsw.2.1, M.w_zero, TruncPoly.mono_coeff]
    have h4 : (TruncPoly.mono (n := 2) 0 (M.w 1 ^ 2) + TruncPoly.mono 2 1) *
        (TruncPoly.mono 0 (M.w 1 ^ 2) + TruncPoly.mono 2 1) = TruncPoly.mono 0 (M.w 1 ^ 4) := by
      rw [add_mul, mul_add, mul_add, TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono,
        TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono]
      have h40 : TruncPoly.mono (n := 2) (2 + 2) ((1 : M.A) * 1) = 0 := by
        ext j; fin_cases j <;> simp [TruncPoly.mono_coeff]
      rw [h40, add_zero, show M.w 1 ^ 2 * M.w 1 ^ 2 = M.w 1 ^ 4 by ring, one_mul, mul_one,
        show (0 : ℕ) + 2 = 2 by rfl, add_zero, add_assoc, prodRP_add_self, add_zero]
    have hx6 : (x : TruncPoly M.A 2) ^ 6 = (x ^ 2 * x ^ 2) * x ^ 2 := by ring
    have hgoal : (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 1 ^ 6) =
        M.evalTop (((x : TruncPoly M.A 2) ^ 6).coeff 2) := rfl
    rw [hgoal, hx6, hx2, h4, mul_add, TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono]
    simp [TruncPoly.mono_coeff]
  exact ⟨hw6, hw1_6, hw3sq⟩

/-- Stiefel–Whitney reduction for `M⁵ × ℝℙ²`: `w₂ w₅[M⁵ × ℝℙ²] = w₂ w₃[M⁵]`. -/
theorem prodRP2_dim5_w2w5 (M : PoincareSteenrodManifold 5) :
    (prodRPManifold M 2).evalTop ((prodRPManifold M 2).w 2 * (prodRPManifold M 2).w 5) =
      M.evalTop (M.w 2 * M.w 3) := by
  have hsw := rpSW2_vals
  let f : TruncPoly M.A 2 := (prodRPManifold M 2).w 2
  let g : TruncPoly M.A 2 := (prodRPManifold M 2).w 5
  change M.evalTop ((f * g).coeff 2) = _
  rw [trunc2_mul_coeff2]
  have hf0 : f.coeff 0 = M.w 2 := by simp [f, prodRPManifold_w, hsw.1]
  have hf1 : f.coeff 1 = M.w 1 := by simp [f, prodRPManifold_w, hsw.2.1]
  have hf2 : f.coeff 2 = 1 := by simp [f, prodRPManifold_w, hsw.2.2, M.w_zero]
  have hg0 : g.coeff 0 = M.w 5 := by simp [g, prodRPManifold_w, hsw.1]
  have hg1 : g.coeff 1 = M.w 4 := by simp [g, prodRPManifold_w, hsw.2.1]
  have hg2 : g.coeff 2 = M.w 3 := by simp [g, prodRPManifold_w, hsw.2.2]
  have h5 := M.sw_relations_dim5
  rw [hf0, hf1, hf2, hg0, hg1, hg2, one_mul, map_add, map_add, h5.1, h5.2.1, add_zero, add_zero]

end EverythingIsALie.Topology.WuAdemCobordism
