/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.ProjectiveSteenrodManifolds

/-!
# Product Poincaré–Steenrod Manifolds `ℝℙ^m × ℝℙ^n` and `[ℂℙ²] = [ℝℙ² × ℝℙ²]` in `𝔑₄`

Constructs the concrete `PoincareSteenrodManifold (m + n)` instance `rpProdManifold m n` over the
bivariate truncated polynomial algebra `BiPoly m n := TruncPoly (TruncPoly (ZMod 2) n) m`
(`≅ 𝔽₂[a, b] / (a^{m+1}, b^{n+1})`) with:
- Cartan-tensor Steenrod squares `Sq^r = ∑_{p+q=r} S^p ∘ T^q`,
- Full Cartan formula and low-degree Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`,
  `Sq² Sq² = Sq³ Sq¹`) proved algebraically from commuting factor operators `S` and `T`,
- Product Wu classes `v_k = ∑_{i+j=k} v_i(ℝℙ^m) v_j(ℝℙ^n)` satisfying Wu duality,
- Concrete 4D evaluation `swVector4 (rpProdManifold 2 2) = ![1, 0, 1, 0, 0]`, proving exact
  Stiefel–Whitney equivalence `swVector4 (rpProdManifold 2 2) = swVector4 (cpManifold 2)`
  (`[ℂℙ²] = [ℝℙ² × ℝℙ²]` in `𝔑₄`).
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open EverythingIsALie.Topology.BordismHomology
open scoped BigOperators

/-- Bivariate truncated polynomial algebra `𝔽₂[a, b] / (a^{m+1}, b^{n+1})`. -/
abbrev BiPoly (m n : ℕ) : Type := TruncPoly (TruncPoly (ZMod 2) n) m

private def rpS (m n p : ℕ) : BiPoly m n →ₗ[ZMod 2] BiPoly m n :=
  rpSqOp (TruncPoly (ZMod 2) n) m p

private def rpT (m n q : ℕ) : BiPoly m n →ₗ[ZMod 2] BiPoly m n :=
  TruncPoly.map (rpSqOp (ZMod 2) n q)

private lemma biPoly_add_self (m n : ℕ) (x : BiPoly m n) : x + x = 0 := by
  ext i j
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  exact hz _

private lemma rpS_comm_rpT (m n p q : ℕ) (f : BiPoly m n) :
    rpS m n p (rpT m n q f) = rpT m n q (rpS m n p f) := by
  ext i j
  change (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
    rpSqOp (ZMod 2) n q (f.coeff ⟨i.1 - p, by omega⟩) else 0).coeff j =
    (rpSqOp (ZMod 2) n q (if h : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
      f.coeff ⟨i.1 - p, by omega⟩ else 0)).coeff j
  split_ifs with h
  · rw [map_smul]
  · rw [map_zero]

private lemma rpT_zero (m n : ℕ) (f : BiPoly m n) : rpT m n 0 f = f := by
  ext i j; exact congrArg (fun g : TruncPoly (ZMod 2) n => g.coeff j) (rpSqOp_zero (ZMod 2) n (f.coeff i))

private lemma rpT_cartan (m n q : ℕ) (f g : BiPoly m n) :
    rpT m n q (f * g) = ∑ a ∈ Finset.range (q + 1), rpT m n a f * rpT m n (q - a) g := by
  ext i j
  rw [TruncPoly.sum_coeff, TruncPoly.sum_coeff]
  change (rpSqOp (ZMod 2) n q (∑ x ∈ Finset.antidiagonal i.1, f.coeffNat x.1 * g.coeffNat x.2)).coeff j =
    ∑ a ∈ Finset.range (q + 1),
      (∑ x ∈ Finset.antidiagonal i.1, (rpT m n a f).coeffNat x.1 * (rpT m n (q - a) g).coeffNat x.2).coeff j
  rw [map_sum, TruncPoly.sum_coeff]
  simp_rw [rpSqOp_cartan, TruncPoly.sum_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = i.1 := Finset.mem_antidiagonal.mp hx
  rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
    TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
  rfl

private def rpProdSq (m n r : ℕ) : BiPoly m n →ₗ[ZMod 2] BiPoly m n :=
  ∑ p ∈ Finset.range (r + 1), (rpS m n p).comp (rpT m n (r - p))

private lemma rpProdSq_apply (m n r : ℕ) (f : BiPoly m n) :
    rpProdSq m n r f = ∑ p ∈ Finset.range (r + 1), rpS m n p (rpT m n (r - p) f) := by
  simp [rpProdSq]

private lemma rpProdSq_cartan (m n r : ℕ) (f g : BiPoly m n) :
    rpProdSq m n r (f * g) =
      ∑ k ∈ Finset.range (r + 1), rpProdSq m n k f * rpProdSq m n (r - k) g := by
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ
      (Finset.range (r + 1) ×ˢ Finset.range (r + 1))).filter
      (fun q => q.1.1 + q.1.2 + q.2.1 + q.2.2 = r)
  let F : ((ℕ × ℕ) × (ℕ × ℕ)) → BiPoly m n :=
    fun q => rpS m n q.1.1 (rpT m n q.1.2 f) * rpS m n q.2.1 (rpT m n q.2.2 g)
  have hL : rpProdSq m n r (f * g) = ∑ q ∈ Q, F q := by
    rw [rpProdSq_apply]
    have h1 : ∀ p ∈ Finset.range (r + 1),
        rpS m n p (rpT m n (r - p) (f * g)) =
        ∑ a ∈ Finset.range (r - p + 1), ∑ u ∈ Finset.range (p + 1),
          F ((u, a), (p - u, r - p - a)) := by
      intro p _
      rw [rpT_cartan, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rpS, rpSqOp_cartan]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun s => ((s.2, s.1.2), (s.1.1 - s.2, r - s.1.1 - s.1.2)))
      (fun q => ⟨⟨q.1.1 + q.2.1, q.1.2⟩, q.1.1⟩)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hs ⊢
        omega)
      (fun q hq => by
        simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        omega)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        exact Sigma.ext (Sigma.ext (by dsimp only; omega) (by simp)) (by simp))
      (fun q hq => by
        simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      (fun _ _ => rfl)
  have hR : (∑ k ∈ Finset.range (r + 1), rpProdSq m n k f * rpProdSq m n (r - k) g) =
      ∑ q ∈ Q, F q := by
    have h1 : ∀ k ∈ Finset.range (r + 1),
        rpProdSq m n k f * rpProdSq m n (r - k) g =
        ∑ u ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (r - k + 1),
          F ((u, k - u), (v, r - k - v)) := by
      intro k _
      simp_rw [rpProdSq_apply, Finset.sum_mul, Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun s => ((s.1.2, s.1.1 - s.1.2), (s.2, r - s.1.1 - s.2)))
      (fun q => ⟨⟨q.1.1 + q.1.2, q.1.1⟩, q.2.1⟩)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hs ⊢
        omega)
      (fun q hq => by
        simp only [Finset.mem_sigma, Finset.mem_range, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        omega)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        exact Sigma.ext (Sigma.ext (by dsimp only; omega) (by simp)) (by simp))
      (fun q hq => by
        simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext rfl (by dsimp only; omega)))
      (fun _ _ => rfl)
  rw [hL, hR]

private lemma rpT_adem_1_1 (m n : ℕ) (f : BiPoly m n) : rpT m n 1 (rpT m n 1 f) = 0 := by
  ext i j; exact congrArg (fun g : TruncPoly (ZMod 2) n => g.coeff j) (rpSqOp_adem_1_1 (ZMod 2) n (f.coeff i))

private lemma rpT_adem_1_2 (m n : ℕ) (f : BiPoly m n) : rpT m n 1 (rpT m n 2 f) = rpT m n 3 f := by
  ext i j; exact congrArg (fun g : TruncPoly (ZMod 2) n => g.coeff j) (rpSqOp_adem_1_2 (ZMod 2) n (f.coeff i))

private lemma rpT_adem_2_2 (m n : ℕ) (f : BiPoly m n) :
    rpT m n 2 (rpT m n 2 f) = rpT m n 3 (rpT m n 1 f) := by
  ext i j; exact congrArg (fun g : TruncPoly (ZMod 2) n => g.coeff j) (rpSqOp_adem_2_2 (ZMod 2) n (f.coeff i))

private lemma rpProdSq_one (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 1 f = rpT m n 1 f + rpS m n 1 f := by
  rw [rpProdSq_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [rpS, rpSqOp_zero, rpT_zero]

private lemma rpProdSq_two (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 2 f = rpT m n 2 f + rpS m n 1 (rpT m n 1 f) + rpS m n 2 f := by
  rw [rpProdSq_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [rpS, rpSqOp_zero, rpT_zero]

private lemma rpProdSq_three (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 3 f =
      rpT m n 3 f + rpS m n 1 (rpT m n 2 f) + rpS m n 2 (rpT m n 1 f) + rpS m n 3 f := by
  rw [rpProdSq_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [rpS, rpSqOp_zero, rpT_zero]

private lemma rpProdSq_adem_1_1 (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 1 (rpProdSq m n 1 f) = 0 := by
  have hS11 : ∀ g, rpS m n 1 (rpS m n 1 g) = 0 := rpSqOp_adem_1_1 _ _
  have hST : ∀ p q g, rpT m n q (rpS m n p g) = rpS m n p (rpT m n q g) :=
    fun p q g => (rpS_comm_rpT m n p q g).symm
  rw [rpProdSq_one, rpProdSq_one, map_add, map_add, rpT_adem_1_1, hS11, hST,
    zero_add, add_zero, biPoly_add_self]

private lemma rpProdSq_adem_1_2 (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 1 (rpProdSq m n 2 f) = rpProdSq m n 3 f := by
  have hS11 : ∀ g, rpS m n 1 (rpS m n 1 g) = 0 := rpSqOp_adem_1_1 _ _
  have hS12 : ∀ g, rpS m n 1 (rpS m n 2 g) = rpS m n 3 g := rpSqOp_adem_1_2 _ _
  have hST : ∀ p q g, rpT m n q (rpS m n p g) = rpS m n p (rpT m n q g) :=
    fun p q g => (rpS_comm_rpT m n p q g).symm
  rw [rpProdSq_one, rpProdSq_two, rpProdSq_three]
  simp only [map_add, hST, rpT_adem_1_2, rpT_adem_1_1, hS11, hS12, map_zero, add_zero]
  ring

private lemma rpProdSq_adem_2_2 (m n : ℕ) (f : BiPoly m n) :
    rpProdSq m n 2 (rpProdSq m n 2 f) = rpProdSq m n 3 (rpProdSq m n 1 f) := by
  have hS11 : ∀ g, rpS m n 1 (rpS m n 1 g) = 0 := rpSqOp_adem_1_1 _ _
  have hS12 : ∀ g, rpS m n 1 (rpS m n 2 g) = rpS m n 3 g := rpSqOp_adem_1_2 _ _
  have hS22 : ∀ g, rpS m n 2 (rpS m n 2 g) = rpS m n 3 (rpS m n 1 g) := rpSqOp_adem_2_2 _ _
  have hST : ∀ p q g, rpT m n q (rpS m n p g) = rpS m n p (rpT m n q g) :=
    fun p q g => (rpS_comm_rpT m n p q g).symm
  rw [rpProdSq_two, rpProdSq_two, rpProdSq_three, rpProdSq_one]
  simp only [map_add, hST, rpT_adem_2_2, rpT_adem_1_2, rpT_adem_1_1, hS11, hS12, hS22,
    map_zero, add_zero, zero_add]
  have h2 : rpS m n 2 (rpT m n 2 f) + rpS m n 2 (rpT m n 2 f) = 0 := biPoly_add_self m n _
  calc rpT m n 3 (rpT m n 1 f) + rpS m n 1 (rpT m n 2 (rpT m n 1 f)) + rpS m n 2 (rpT m n 2 f) +
        (rpS m n 1 (rpT m n 3 f) + rpS m n 3 (rpT m n 1 f)) +
        (rpS m n 2 (rpT m n 2 f) + rpS m n 2 (rpS m n 1 (rpT m n 1 f)) + rpS m n 3 (rpS m n 1 f))
      = rpT m n 3 (rpT m n 1 f) + rpS m n 3 (rpT m n 1 f) + rpS m n 1 (rpT m n 3 f) +
        rpS m n 1 (rpT m n 2 (rpT m n 1 f)) + rpS m n 2 (rpS m n 1 (rpT m n 1 f)) +
        rpS m n 3 (rpS m n 1 f) + (rpS m n 2 (rpT m n 2 f) + rpS m n 2 (rpT m n 2 f)) := by ring
    _ = rpT m n 3 (rpT m n 1 f) + rpS m n 3 (rpT m n 1 f) + rpS m n 1 (rpT m n 3 f) +
        rpS m n 1 (rpT m n 2 (rpT m n 1 f)) + rpS m n 2 (rpS m n 1 (rpT m n 1 f)) +
        rpS m n 3 (rpS m n 1 f) := by rw [h2, add_zero]
    _ = _ := by ring

private lemma biPoly_sq_coeff (m n : ℕ) (x : BiPoly m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ((x ^ 2).coeff i).coeff j =
      ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
        if i.1 = 2 * a.1 ∧ j.1 = 2 * b.1 then (x.coeff a).coeff b else 0 := by
  have hdecomp : x = ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
      TruncPoly.mono (n := m) a.1 (TruncPoly.mono (n := n) b.1 ((x.coeff a).coeff b)) := by
    ext a b
    rw [TruncPoly.sum_coeff, TruncPoly.sum_coeff]
    simp_rw [TruncPoly.sum_coeff]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [TruncPoly.mono_coeff]
      · intro b' _ hb'
        simp [TruncPoly.mono_coeff, show b.1 ≠ b'.1 from fun h => hb' (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by
        simp [TruncPoly.mono_coeff, show a.1 ≠ a'.1 from fun h => ha' (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsumSq : ∀ {ι : Type} (s : Finset ι) (F : ι → BiPoly m n),
      (∑ a ∈ s, F a) ^ 2 = ∑ a ∈ s, (F a) ^ 2 := by
    intro ι s F; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      calc (F a + ∑ b ∈ t, F b) ^ 2
          = F a ^ 2 + (∑ b ∈ t, F b) ^ 2 + (F a * ∑ b ∈ t, F b + F a * ∑ b ∈ t, F b) := by ring
        _ = F a ^ 2 + (∑ b ∈ t, F b) ^ 2 := by rw [biPoly_add_self, add_zero]
  have hsq1 : x ^ 2 = ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
      (TruncPoly.mono (n := m) a.1 (TruncPoly.mono (n := n) b.1 ((x.coeff a).coeff b))) ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [hsumSq (ι := Fin (m + 1)) Finset.univ]
    exact Finset.sum_congr rfl fun a _ => hsumSq (ι := Fin (n + 1)) Finset.univ _
  rw [hsq1, TruncPoly.sum_coeff, TruncPoly.sum_coeff]
  simp_rw [TruncPoly.sum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sq, TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono]
  have hz : ∀ c : ZMod 2, c * c = c := by decide
  rw [hz, TruncPoly.mono_coeff]
  by_cases ha : i.1 = 2 * a.1
  · rw [if_pos (by omega), TruncPoly.mono_coeff]
    by_cases hb : j.1 = 2 * b.1
    · rw [if_pos (by omega), if_pos ⟨ha, hb⟩]
    · rw [if_neg (by omega), if_neg (fun h => hb h.2)]
  · rw [if_neg (by omega), TruncPoly.zero_coeff, if_neg (fun h => ha h.1)]

/-- Mod-2 cohomology algebra `H^*(ℝℙ^m × ℝℙ^n; 𝔽₂) ≅ 𝔽₂[a, b]/(a^{m+1}, b^{n+1})`. -/
def rpProdManifold (m n : ℕ) : PoincareSteenrodManifold (m + n) where
  A := BiPoly m n
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), i.1 + j.1 ≠ k → (f.coeff i).coeff j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a b} ha hb i j hij => by simp [ha i j hij, hb i j hij]
      smul_mem' := fun c {x} hx i j hij => by simp [hx i j hij] }
  one_mem_homog := fun i j hij => by
    change (if i.1 = 0 then (1 : TruncPoly (ZMod 2) n) else 0).coeff j = 0
    by_cases hi : i.1 = 0
    · simp [hi, show j.1 ≠ 0 by omega]
    · simp [hi]
  mul_mem_homog := fun {a b x y} hx hy i j hij => by
    rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_sum : p.1 + p.2 = i.1 := Finset.mem_antidiagonal.mp hp
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
      TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_sum : q.1 + q.2 = j.1 := Finset.mem_antidiagonal.mp hq
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
    by_cases h1 : p.1 + q.1 = a
    · rw [hy ⟨p.2, by omega⟩ ⟨q.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i j; exact hx i j (by omega)
  evalTop :=
    ⟨⟨fun f => (f.coeff ⟨m, Nat.lt_succ_self m⟩).coeff ⟨n, Nat.lt_succ_self n⟩, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx =>
    hx ⟨m, Nat.lt_succ_self m⟩ ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hk)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i j
    by_cases hijk : i.1 + j.1 = k
    · let y : BiPoly m n := TruncPoly.mono (m - i.1) (TruncPoly.mono (n - j.1) (1 : ZMod 2))
      have hy : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)), a.1 + b.1 ≠ m + n - k → (y.coeff a).coeff b = 0 := by
        intro a b hab
        simp only [y, TruncPoly.mono_coeff]
        by_cases ha : a.1 = m - i.1
        · rw [if_pos ha, TruncPoly.mono_coeff, if_neg (by omega)]
        · rw [if_neg ha, TruncPoly.zero_coeff]
      have h := hpair y hy
      change ((x * y).coeff ⟨m, Nat.lt_succ_self m⟩).coeff ⟨n, Nat.lt_succ_self n⟩ = 0 at h
      rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff, Finset.sum_eq_single (i.1, m - i.1)] at h
      · rw [TruncPoly.coeffNat_of_lt _ i.2, TruncPoly.coeffNat_of_lt _ (show m - i.1 < m + 1 by omega),
          TruncPoly.mul_coeff, Finset.sum_eq_single (j.1, n - j.1)] at h
        · simpa [y, TruncPoly.coeffNat_of_lt _ j.2,
            TruncPoly.coeffNat_of_lt _ (show n - j.1 < n + 1 by omega), TruncPoly.mono_coeff] using h
        · intro q hq hne
          have hq_sum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
          rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
          simp only [y, TruncPoly.mono_coeff, ↓reduceIte]
          rw [if_neg (fun h2 => hne (Prod.ext (by omega) h2)), mul_zero]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem
      · intro p hp hne
        have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
        simp only [y, TruncPoly.mono_coeff]
        rw [if_neg (fun h2 => hne (Prod.ext (by omega) h2)), mul_zero, TruncPoly.zero_coeff]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem
    · exact hx i j hijk
  Sq := rpProdSq m n
  sq_mem_homog := fun {r k x} hx i j hij => by
    rw [rpProdSq_apply, TruncPoly.sum_coeff, TruncPoly.sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    change ((if h1 : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
      rpSqOp (ZMod 2) n (r - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0)).coeff j = 0
    split_ifs with h1
    · change ((i.1 - p).choose p : ZMod 2) •
        (if h2 : r - p ≤ j.1 then ((j.1 - (r - p)).choose (r - p) : ZMod 2) •
          (x.coeff ⟨i.1 - p, by omega⟩).coeff ⟨j.1 - (r - p), by omega⟩ else 0) = 0
      split_ifs with h2
      · rw [hx ⟨i.1 - p, by omega⟩ ⟨j.1 - (r - p), by omega⟩ (by dsimp only; omega), smul_zero, smul_zero]
      · simp
    · rfl
  sq_zero := fun x => by
    rw [rpProdSq_apply, Finset.range_one, Finset.sum_singleton, rpS, rpSqOp_zero, rpT_zero]
  sq_self := fun {k x} hx => by
    ext i j
    rw [rpProdSq_apply, TruncPoly.sum_coeff, TruncPoly.sum_coeff, biPoly_sq_coeff]
    have hL : (∑ p ∈ Finset.range (k + 1), ((rpS m n p (rpT m n (k - p) x)).coeff i).coeff j) =
        if i.1 % 2 = 0 ∧ j.1 % 2 = 0 ∧ i.1 / 2 + j.1 / 2 = k then
          (x.coeff ⟨i.1 / 2, by omega⟩).coeff ⟨j.1 / 2, by omega⟩
        else 0 := by
      by_cases hcond : i.1 % 2 = 0 ∧ j.1 % 2 = 0 ∧ i.1 / 2 + j.1 / 2 = k
      · rw [if_pos hcond, Finset.sum_eq_single (i.1 / 2)]
        · change ((if h1 : i.1 / 2 ≤ i.1 then ((i.1 - i.1 / 2).choose (i.1 / 2) : ZMod 2) •
            rpSqOp (ZMod 2) n (k - i.1 / 2) (x.coeff ⟨i.1 - i.1 / 2, by omega⟩) else 0)).coeff j = _
          rw [dif_pos (by omega)]
          have hc1 : (((i.1 - i.1 / 2).choose (i.1 / 2) : ℕ) : ZMod 2) = 1 := by
            rw [show i.1 - i.1 / 2 = i.1 / 2 by omega, Nat.choose_self, Nat.cast_one]
          rw [hc1, one_smul]
          change (if h2 : k - i.1 / 2 ≤ j.1 then
            ((j.1 - (k - i.1 / 2)).choose (k - i.1 / 2) : ZMod 2) •
              (x.coeff ⟨i.1 - i.1 / 2, by omega⟩).coeff ⟨j.1 - (k - i.1 / 2), by omega⟩ else 0) = _
          rw [dif_pos (by omega)]
          have hc2 : (((j.1 - (k - i.1 / 2)).choose (k - i.1 / 2) : ℕ) : ZMod 2) = 1 := by
            rw [show k - i.1 / 2 = j.1 / 2 by omega, show j.1 - j.1 / 2 = j.1 / 2 by omega,
              Nat.choose_self, Nat.cast_one]
          rw [hc2, one_smul]
          have hfin1 : (⟨i.1 - i.1 / 2, by omega⟩ : Fin (m + 1)) = ⟨i.1 / 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hfin2 : (⟨j.1 - (k - i.1 / 2), by omega⟩ : Fin (n + 1)) = ⟨j.1 / 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin1, hfin2]
        · intro p hp hne
          have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          change ((if h1 : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
            rpSqOp (ZMod 2) n (k - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0)).coeff j = 0
          split_ifs with h1
          · change ((i.1 - p).choose p : ZMod 2) •
              (if h2 : k - p ≤ j.1 then ((j.1 - (k - p)).choose (k - p) : ZMod 2) •
                (x.coeff ⟨i.1 - p, by omega⟩).coeff ⟨j.1 - (k - p), by omega⟩ else 0) = 0
            split_ifs with h2
            · by_cases hlt : i.1 - p < p
              · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
              · have hlt2 : j.1 - (k - p) < k - p := by omega
                rw [Nat.choose_eq_zero_of_lt hlt2, Nat.cast_zero, zero_smul, smul_zero]
            · simp
          · rfl
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        change ((if h1 : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
          rpSqOp (ZMod 2) n (k - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0)).coeff j = 0
        split_ifs with h1
        · change ((i.1 - p).choose p : ZMod 2) •
            (if h2 : k - p ≤ j.1 then ((j.1 - (k - p)).choose (k - p) : ZMod 2) •
              (x.coeff ⟨i.1 - p, by omega⟩).coeff ⟨j.1 - (k - p), by omega⟩ else 0) = 0
          split_ifs with h2
          · by_cases hdeg : (i.1 - p) + (j.1 - (k - p)) = k
            · by_cases hlt1 : i.1 - p < p
              · rw [Nat.choose_eq_zero_of_lt hlt1, Nat.cast_zero, zero_smul]
              · by_cases hlt2 : j.1 - (k - p) < k - p
                · rw [Nat.choose_eq_zero_of_lt hlt2, Nat.cast_zero, zero_smul, smul_zero]
                · exact absurd ⟨by omega, by omega, by omega⟩ hcond
            · rw [hx ⟨i.1 - p, by omega⟩ ⟨j.1 - (k - p), by omega⟩ (by dsimp only; omega),
                smul_zero, smul_zero]
          · simp
        · rfl
    rw [hL]; symm
    by_cases hcond : i.1 % 2 = 0 ∧ j.1 % 2 = 0 ∧ i.1 / 2 + j.1 / 2 = k
    · rw [if_pos hcond, Finset.sum_eq_single ⟨i.1 / 2, by omega⟩]
      · rw [Finset.sum_eq_single ⟨j.1 / 2, by omega⟩]
        · exact if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩
        · intro b _ hb; exact if_neg (fun h => hb (Fin.ext (by dsimp only; omega)))
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => ha (Fin.ext (by dsimp only; omega)))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · exact hx a b (fun h => hcond ⟨by omega, by omega, by omega⟩)
      · rfl
  sq_gt := fun {r k x} hkr hx => by
    ext i j
    rw [rpProdSq_apply, TruncPoly.sum_coeff, TruncPoly.sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    change ((if h1 : p ≤ i.1 then ((i.1 - p).choose p : ZMod 2) •
      rpSqOp (ZMod 2) n (r - p) (x.coeff ⟨i.1 - p, by omega⟩) else 0)).coeff j = 0
    split_ifs with h1
    · change ((i.1 - p).choose p : ZMod 2) •
        (if h2 : r - p ≤ j.1 then ((j.1 - (r - p)).choose (r - p) : ZMod 2) •
          (x.coeff ⟨i.1 - p, by omega⟩).coeff ⟨j.1 - (r - p), by omega⟩ else 0) = 0
      split_ifs with h2
      · by_cases hdeg : (i.1 - p) + (j.1 - (r - p)) = k
        · by_cases hlt1 : i.1 - p < p
          · rw [Nat.choose_eq_zero_of_lt hlt1, Nat.cast_zero, zero_smul]
          · have hlt2 : j.1 - (r - p) < r - p := by omega
            rw [Nat.choose_eq_zero_of_lt hlt2, Nat.cast_zero, zero_smul, smul_zero]
        · rw [hx ⟨i.1 - p, by omega⟩ ⟨j.1 - (r - p), by omega⟩ (by dsimp only; omega),
            smul_zero, smul_zero]
      · simp
    · rfl
  cartan := rpProdSq_cartan m n
  adem_1_1 := rpProdSq_adem_1_1 m n
  adem_1_2 := rpProdSq_adem_1_2 m n
  adem_2_2 := rpProdSq_adem_2_2 m n
  v := fun k =>
    ⟨fun i => ⟨fun j => if i.1 + j.1 = k then rpWu m i.1 * rpWu n j.1 else 0⟩⟩
  v_zero := by
    ext i j
    change (if i.1 + j.1 = 0 then rpWu m i.1 * rpWu n j.1 else 0) =
      (if i.1 = 0 then (1 : TruncPoly (ZMod 2) n) else 0).coeff j
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · simp [hi, hj, rpWu]
      · simp [hi, hj]
    · simp [hi]
  v_mem_homog := fun k i j hij => by simp [hij]
  wu_duality := fun {k x} hkm hx => by
    change ((rpProdSq m n k x).coeff ⟨m, Nat.lt_succ_self m⟩).coeff ⟨n, Nat.lt_succ_self n⟩ =
      ((((⟨fun i => ⟨fun j => if i.1 + j.1 = k then rpWu m i.1 * rpWu n j.1 else 0⟩⟩ :
        BiPoly m n) * x).coeff ⟨m, Nat.lt_succ_self m⟩).coeff ⟨n, Nat.lt_succ_self n⟩)
    rw [rpProdSq_apply, TruncPoly.sum_coeff, TruncPoly.sum_coeff, TruncPoly.mul_coeff,
      TruncPoly.sum_coeff]
    have hL : (∑ p ∈ Finset.range (k + 1),
        ((rpS m n p (rpT m n (k - p) x)).coeff ⟨m, Nat.lt_succ_self m⟩).coeff
          ⟨n, Nat.lt_succ_self n⟩) =
        ∑ p ∈ Finset.range (k + 1),
          if h1 : p ≤ m ∧ k - p ≤ n then
            rpWu m p * rpWu n (k - p) * (x.coeff ⟨m - p, by omega⟩).coeff ⟨n - (k - p), by omega⟩
          else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      change ((if h1 : p ≤ m then ((m - p).choose p : ZMod 2) •
        rpSqOp (ZMod 2) n (k - p) (x.coeff ⟨m - p, by omega⟩) else 0)).coeff ⟨n, _⟩ = _
      by_cases h1 : p ≤ m
      · rw [dif_pos h1]
        change ((m - p).choose p : ZMod 2) •
          (if h3 : k - p ≤ n then ((n - (k - p)).choose (k - p) : ZMod 2) •
            (x.coeff ⟨m - p, by omega⟩).coeff ⟨n - (k - p), by omega⟩ else 0) = _
        by_cases h2 : k - p ≤ n
        · rw [dif_pos h2, dif_pos ⟨h1, h2⟩]; simp [rpWu, mul_assoc]
        · rw [dif_neg h2, dif_neg (fun h => h2 h.2), smul_zero]
      · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]; rfl
    rw [hL]; symm
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 ≤ k ∧ k - p.1 ≤ n)]
    · symm
      rw [← Finset.sum_filter_of_ne (p := fun p => p ≤ m ∧ k - p ≤ n)]
      · refine Finset.sum_nbij' (fun p => (p, m - p)) (fun q => q.1)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢; omega)
          (fun q hq => by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_antidiagonal] at hq ⊢; omega)
          (fun _ _ => rfl)
          (fun q hq => by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq; exact Prod.ext rfl (by omega))
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            rw [dif_pos hp.2, TruncPoly.coeffNat_of_lt _ (by omega),
              TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.mul_coeff,
              Finset.sum_eq_single (k - p, n - (k - p))]
            · rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
              simp [show p + (k - p) = k by omega]
            · intro q hq hne
              have hq_sum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
              rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
              change (if p + q.1 = k then rpWu m p * rpWu n q.1 else 0) * _ = 0
              rw [if_neg (fun h => hne (Prod.ext (by omega) (by omega))), zero_mul]
            · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem)
      · intro p _ hne; by_contra hnot; exact hne (dif_neg hnot)
    · intro p hp hne
      have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
        TruncPoly.mul_coeff] at hne
      by_contra hnot
      refine hne (Finset.sum_eq_zero fun q hq => ?_)
      have hq_sum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
      change (if p.1 + q.1 = k then rpWu m p.1 * rpWu n q.1 else 0) * _ = 0
      rw [if_neg (by omega), zero_mul]

/-- Exact 4D Stiefel–Whitney numbers of `ℝℙ² × ℝℙ²`: `(w₄, w₁w₃, w₂², w₁²w₂, w₁⁴) = (1, 0, 1, 0, 0)`,
matching `ℂℙ²` identically (`[ℂℙ²] = [ℝℙ² × ℝℙ²]` in `𝔑₄`). -/
theorem rpProdManifold22_sw4 :
    swVector4 (rpProdManifold 2 2) = ![1, 0, 1, 0, 0] ∧
    swVector4 (rpProdManifold 2 2) = swVector4 (cpManifold 2) := by
  have hrel := (rpProdManifold 2 2).sw_relations_dim4
  let a1 : BiPoly 2 2 := TruncPoly.mono 1 (TruncPoly.mono 0 1)
  let b1 : BiPoly 2 2 := TruncPoly.mono 0 (TruncPoly.mono 1 1)
  let a2 : BiPoly 2 2 := TruncPoly.mono 2 (TruncPoly.mono 0 1)
  let b2 : BiPoly 2 2 := TruncPoly.mono 0 (TruncPoly.mono 2 1)
  let ab : BiPoly 2 2 := TruncPoly.mono 1 (TruncPoly.mono 1 1)
  have hv1 : (rpProdManifold 2 2).v 1 = a1 + b1 := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hv2 : (rpProdManifold 2 2).v 2 = ab := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw1 : (rpProdManifold 2 2).w 1 = a1 + b1 := by rw [(rpProdManifold 2 2).w_one, hv1]
  have h1sq : (a1 + b1) ^ 2 = a2 + b2 := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    rw [biPoly_sq_coeff]
    fin_cases i <;> fin_cases j <;> decide
  have h2sq0 : (a2 + b2) ^ 2 = 0 := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    rw [biPoly_sq_coeff]
    fin_cases i <;> fin_cases j <;> decide
  have hw1sq : ((rpProdManifold 2 2).w 1 ^ 2 : (rpProdManifold 2 2).A) = a2 + b2 := by
    rw [hw1]; exact h1sq
  have hw14 : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 1 ^ 4) = 0 := by
    rw [show (rpProdManifold 2 2).w 1 ^ 4 = ((rpProdManifold 2 2).w 1 ^ 2) ^ 2 by ring, hw1sq]
    change (((a2 + b2) ^ 2).coeff ⟨2, by decide⟩).coeff ⟨2, by decide⟩ = 0
    rw [h2sq0]; rfl
  have hw2 : (rpProdManifold 2 2).w 2 = (ab + (a2 + b2) : BiPoly 2 2) := by
    rw [(rpProdManifold 2 2).w_two, ← (rpProdManifold 2 2).w_one, hv2, hw1sq]; rfl
  have hw2sq : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 2 ^ 2) = 1 := by
    rw [hw2]
    change (((ab + (a2 + b2)) ^ 2).coeff ⟨2, by decide⟩).coeff ⟨2, by decide⟩ = 1
    rw [biPoly_sq_coeff]; decide
  have hw4 : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 4) = 1 := by
    have hsum := hrel.2.2
    rw [map_add, map_add, hw2sq, hw14, add_zero] at hsum
    have hz : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
    exact hz _ hsum
  have hvec : swVector4 (rpProdManifold 2 2) = ![1, 0, 1, 0, 0] := by
    ext i; fin_cases i
    · exact hw4
    · exact hrel.1
    · exact hw2sq
    · exact hrel.2.1
    · exact hw14
  exact ⟨hvec, hvec.trans cpManifold2_sw4.symm⟩

end EverythingIsALie.Topology.WuAdemCobordism
