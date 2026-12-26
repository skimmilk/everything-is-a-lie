/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.KoszulSpectralSequence
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdmissibleBasis

/-!
# Binary-Power Simple Systems and the Serre–Cartan Excess Bijection

Purely algebraic and combinatorial foundations for Serre's computation of `H^*(K(ℤ/2, n); 𝔽₂)`:

1. **Binary-power simple systems (`natBits`, `pow2Deg`, `pow2Gen`,
   `simpleSystemOfGenerators_of_polyEval`):** for any graded polynomial `𝔽₂`-algebra `𝔽₂[g_i]`
   with `deg g_i > 0`, the binary-power family `{g_i^{2^k} : i : I, k : ℕ}` forms a
   `BorelSS.SimpleSystemOfGenerators`.
2. **Serre–Cartan excess bijection (`AdmissibleExcessLT`, `iterDouble`, `excessStepEquiv`,
   `excessStepEquiv_deg`):** bijects `AdmissibleExcessLT n × ℕ ≃ AdmissibleExcessLT (n + 1)` via
   `(L, k) ↦ iterDouble k (n + L.sum) ++ L`, satisfying
   `(n + 1) + (excessStepEquiv n hn (L, k)).1.sum = 2^k · (n + L.1.sum) + 1`.
3. **Finite-dimensionality of admissible polynomial pieces (`polyDeg_admissible_finite`):**
   every weighted polynomial space `PolyDeg (AdmissibleExcessLT n) (n + ·.sum) p` (`n ≥ 1`)
   is finite-dimensional over `𝔽₂`.
-/

noncomputable section

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.BorelSS
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SerreKZ2

/-! ### 1. Binary-Power Simple Systems for Polynomial `𝔽₂`-Algebras -/

/-- Set of binary bit positions `k` where `m` has a `1` bit (`∑ k ∈ natBits m, 2^k = m`). -/
def natBits (m : ℕ) : Finset ℕ :=
  if hm : m = 0 then ∅
  else
    let rest := (natBits (m / 2)).image (· + 1)
    if m % 2 = 1 then insert 0 rest else rest
termination_by m
decreasing_by omega

lemma natBits_zero : natBits 0 = ∅ := by rw [natBits]; simp

lemma sum_pow2_natBits (m : ℕ) : ∑ k ∈ natBits m, 2 ^ k = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [natBits]; by_cases hm : m = 0
    · rw [dif_pos hm, Finset.sum_empty, hm]
    · rw [dif_neg hm]
      have h0 : 0 ∉ (natBits (m / 2)).image (· + 1) := by simp
      have hsum : ∑ k ∈ (natBits (m / 2)).image (· + 1), 2 ^ k = 2 * (m / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ_inj.mp h)]
        calc ∑ k ∈ natBits (m / 2), 2 ^ (k + 1) = ∑ k ∈ natBits (m / 2), 2 * 2 ^ k :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = 2 * ∑ k ∈ natBits (m / 2), 2 ^ k := (Finset.mul_sum _ _ _).symm
          _ = 2 * (m / 2) := by rw [ih (m / 2) (by omega)]
      split_ifs with hmod
      · rw [Finset.sum_insert h0, hsum]; omega
      · rw [hsum]; omega

lemma natBits_sum_pow2 (T : Finset ℕ) : natBits (∑ k ∈ T, 2 ^ k) = T := by
  suffices ∀ N (T : Finset ℕ), ∑ k ∈ T, 2 ^ k = N → natBits N = T from this _ T rfl
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro T hT; rw [natBits]; by_cases hN : N = 0
    · rw [dif_pos hN]; ext k; simp only [Finset.notMem_empty, false_iff]; intro hk
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hle := Finset.single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _) hk; omega
    · rw [dif_neg hN]
      let T' : Finset ℕ := (T.erase 0).image (· - 1)
      have hdecomp : T = if 0 ∈ T then insert 0 (T'.image (· + 1)) else T'.image (· + 1) := by
        ext k; by_cases h0 : 0 ∈ T
        · rw [if_pos h0, Finset.mem_insert, Finset.mem_image]
          cases k with
          | zero => simp [h0]
          | succ k' =>
            simp only [Nat.succ_ne_zero, false_or, Nat.succ_inj, exists_eq_right, T', Finset.mem_image, Finset.mem_erase]
            exact ⟨fun hk => ⟨k' + 1, ⟨Nat.succ_ne_zero k', hk⟩, rfl⟩,
              fun ⟨a, ⟨ha0, haT⟩, ha⟩ => (show a = k' + 1 by omega) ▸ haT⟩
        · rw [if_neg h0, Finset.mem_image]
          cases k with
          | zero => simp [h0]
          | succ k' =>
            simp only [Nat.succ_inj, exists_eq_right, T', Finset.mem_image, Finset.mem_erase]
            exact ⟨fun hk => ⟨k' + 1, ⟨Nat.succ_ne_zero k', hk⟩, rfl⟩,
              fun ⟨a, ⟨ha0, haT⟩, ha⟩ => (show a = k' + 1 by omega) ▸ haT⟩
      have h0not : 0 ∉ T'.image (· + 1) := by simp
      have hsumT' : ∑ k ∈ T'.image (· + 1), 2 ^ k = 2 * ∑ k ∈ T', 2 ^ k := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ_inj.mp h), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_comm]
      by_cases h0 : 0 ∈ T
      · have hN' : N = 1 + 2 * ∑ k ∈ T', 2 ^ k := by
          rw [← hT]; conv_lhs => rw [hdecomp, if_pos h0, Finset.sum_insert h0not, hsumT']; simp
        have hdiv : N / 2 = ∑ k ∈ T', 2 ^ k := by omega
        have hmod : N % 2 = 1 := by omega
        rw [if_pos hmod, ih (N / 2) (by omega) T' hdiv.symm]; rw [hdecomp, if_pos h0]
      · have hN' : N = 2 * ∑ k ∈ T', 2 ^ k := by
          rw [← hT]; conv_lhs => rw [hdecomp, if_neg h0, hsumT']
        have hdiv : N / 2 = ∑ k ∈ T', 2 ^ k := by omega
        have hmod : ¬ N % 2 = 1 := by omega
        rw [if_neg hmod, ih (N / 2) (by omega) T' hdiv.symm]; rw [hdecomp, if_neg h0]

/-- Binary-power degrees `2^k · d i` and generators `g_i^{2^k}` for a polynomial algebra. -/
def pow2Deg {I : Type} (d : I → ℕ) : I × ℕ → ℕ := fun p => 2 ^ p.2 * d p.1

def pow2Gen {I : Type} (F : GradedCommMod2Alg.{0}) (d : I → ℕ) (g : ∀ i, F.A (d i)) :
    ∀ p : I × ℕ, F.A (pow2Deg d p) :=
  fun p => degCast (F.homog_pow_fst ⟨d p.1, g p.1⟩ (2 ^ p.2)) ((⟨d p.1, g p.1⟩ : F.Homog) ^ (2 ^ p.2)).2

private def binaryFinset {I : Type} (α : I →₀ ℕ) : Finset (I × ℕ) :=
  α.support.biUnion fun i => (natBits (α i)).image fun k => (i, k)

private def fromBinaryFinset {I : Type} (S : Finset (I × ℕ)) : I →₀ ℕ :=
  Finsupp.onFinset (S.image Prod.fst)
    (fun i => ∑ k ∈ (S.filter (fun p => p.1 = i)).image Prod.snd, 2 ^ k)
    (fun i hi => by
      by_contra hnot; apply hi; apply Finset.sum_eq_zero; intro k hk
      rw [Finset.mem_image] at hk; rcases hk with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_filter] at hab; exact absurd (Finset.mem_image.mpr ⟨(a, b), hab.1, hab.2⟩) hnot)

private lemma mem_binaryFinset {I : Type} (α : I →₀ ℕ) (p : I × ℕ) :
    p ∈ binaryFinset α ↔ p.2 ∈ natBits (α p.1) := by
  simp only [binaryFinset, Finset.mem_biUnion, Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨i, _, k, hk, hEq⟩; cases hEq; exact hk
  · intro hp; refine ⟨p.1, fun h0 => ?_, p.2, hp, rfl⟩; rw [h0, natBits_zero] at hp; exact Finset.notMem_empty _ hp

private lemma fromBinaryFinset_binaryFinset {I : Type} (α : I →₀ ℕ) :
    fromBinaryFinset (binaryFinset α) = α := by
  ext i; change ∑ k ∈ ((binaryFinset α).filter (fun p => p.1 = i)).image Prod.snd, 2 ^ k = α i
  have him : ((binaryFinset α).filter (fun p => p.1 = i)).image Prod.snd = natBits (α i) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, mem_binaryFinset]
    exact ⟨fun ⟨⟨a, b⟩, ⟨hb, ha⟩, hbk⟩ => by subst ha; subst hbk; exact hb,
      fun hk => ⟨(i, k), ⟨hk, rfl⟩, rfl⟩⟩
  rw [him, sum_pow2_natBits]

private lemma binaryFinset_fromBinaryFinset {I : Type} (S : Finset (I × ℕ)) :
    binaryFinset (fromBinaryFinset S) = S := by
  ext ⟨i, k⟩; rw [mem_binaryFinset]
  change k ∈ natBits (∑ j ∈ (S.filter (fun p => p.1 = i)).image Prod.snd, 2 ^ j) ↔ (i, k) ∈ S
  rw [natBits_sum_pow2, Finset.mem_image]
  exact ⟨fun ⟨⟨a, b⟩, hab, hb⟩ => by rw [Finset.mem_filter] at hab; cases hab.2; cases hb; exact hab.1,
    fun h => ⟨(i, k), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩⟩

private lemma binaryFinset_weight {I : Type} (d : I → ℕ) (α : I →₀ ℕ) :
    ∑ p ∈ binaryFinset α, pow2Deg d p = α.sum (fun i m => m * d i) := by
  unfold binaryFinset Finsupp.sum
  rw [Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun p hpi hpj => by
    rw [Finset.mem_image] at hpi hpj; rcases hpi with ⟨_, _, rfl⟩; rcases hpj with ⟨_, _, hEq⟩
    exact hij (congrArg Prod.fst hEq).symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  change ∑ k ∈ natBits (α i), 2 ^ k * d i = α i * d i
  rw [← Finset.sum_mul, sum_pow2_natBits]

private lemma extEval_binaryFinset {I : Type} (F : GradedCommMod2Alg.{0}) (d : I → ℕ) (g : ∀ i, F.A (d i))
    (α : I →₀ ℕ) : F.extEval (pow2Deg d) (pow2Gen F d g) (binaryFinset α) = F.monoEval d g α := by
  unfold GradedCommMod2Alg.extEval GradedCommMod2Alg.monoEval Finsupp.prod binaryFinset
  rw [Finset.prod_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun p hpi hpj => by
    rw [Finset.mem_image] at hpi hpj; rcases hpi with ⟨_, _, rfl⟩; rcases hpj with ⟨_, _, hEq⟩
    exact hij (congrArg Prod.fst hEq).symm)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  have hterm : ∀ k : ℕ, (⟨pow2Deg d (i, k), pow2Gen F d g (i, k)⟩ : F.Homog) = (⟨d i, g i⟩ : F.Homog) ^ (2 ^ k) :=
    fun k => Sigma.ext (F.homog_pow_fst ⟨d i, g i⟩ (2 ^ k)).symm (by
      have h : ∀ {a b : ℕ} (hab : a = b) (u : F.A a), HEq (degCast hab u) u := by rintro _ _ rfl _; exact HEq.rfl
      exact h _ _)
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum, sum_pow2_natBits]

/-- **Binary-power simple system:** any polynomial `𝔽₂`-algebra `𝔽₂[g_i]` (`deg g_i > 0`) admits
`{g_i^{2^k} : i : I, k : ℕ}` as a `SimpleSystemOfGenerators`. -/
theorem simpleSystemOfGenerators_of_polyEval {I : Type} (F : GradedCommMod2Alg.{0}) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (g : ∀ i, F.A (d i))
    (hpoly : ∀ q, Function.Bijective (polyEval F d g q)) :
    SimpleSystemOfGenerators F (pow2Deg d) (pow2Gen F d g) where
  deg_pos := fun p => Nat.mul_pos (Nat.two_pow_pos p.2) (hd p.1)
  eval_bijective := fun q => by
    let eMono : ExtMono (I × ℕ) (pow2Deg d) q ≃ PolyMono I d q :=
      { toFun := fun S => ⟨fromBinaryFinset S.1, by rw [← binaryFinset_weight d, binaryFinset_fromBinaryFinset, S.2]⟩
        invFun := fun α => ⟨binaryFinset α.1, (binaryFinset_weight d α.1).trans α.2⟩
        left_inv := fun S => Subtype.ext (binaryFinset_fromBinaryFinset S.1)
        right_inv := fun α => Subtype.ext (fromBinaryFinset_binaryFinset α.1) }
    let eFinsupp : ExtDeg (I × ℕ) (pow2Deg d) q ≃ₗ[ZMod 2] PolyDeg I d q := Finsupp.domLCongr eMono
    have hcomp : extEvalLin F (pow2Deg d) (pow2Gen F d g) q = (polyEval F d g q).comp eFinsupp.toLinearMap := by
      refine Finsupp.lhom_ext' fun S => LinearMap.ext fun c => ?_
      change extEvalLin F (pow2Deg d) (pow2Gen F d g) q (Finsupp.single S c) =
        polyEval F d g q (eFinsupp (Finsupp.single S c))
      rw [show Finsupp.single S c = c • Finsupp.single S (1 : ZMod 2) by simp, map_smul, map_smul, map_smul]
      congr 1; rw [show eFinsupp (Finsupp.single S 1) = Finsupp.single (eMono S) 1 from Finsupp.domLCongr_single _ _ _]
      rw [extEvalLin_single, polyEval_single]
      have h2 : ∀ (u v : F.Homog) (hu : u.1 = q) (hv : v.1 = q), u = v → degCast hu u.2 = degCast hv v.2 := by
        intro _ _ _ _ h; subst h; rfl
      exact h2 _ _ _ _ (by rw [← binaryFinset_fromBinaryFinset S.1, extEval_binaryFinset]; rfl)
    rw [hcomp]; exact (hpoly q).comp eFinsupp.bijective

/-! ### 2. Serre–Cartan Excess Bijection and Finite-Dimensionality of Polynomial Pieces -/

/-- Admissible sequences of excess strictly less than `n`. -/
abbrev AdmissibleExcessLT (n : ℕ) : Type := { I : List ℕ // IsAdmissible I ∧ excess I < n }

/-- Iterated doubling prefix `[2^{k-1} d, …, 2 d, d]` of length `k`. -/
def iterDouble (k d : ℕ) : List ℕ :=
  match k with
  | 0 => []
  | k' + 1 => (2 ^ k' * d) :: iterDouble k' d

lemma iterDouble_sum (k d : ℕ) : (iterDouble k d).sum + d = 2 ^ k * d := by
  induction k with
  | zero => simp [iterDouble]
  | succ k ih =>
    simp only [iterDouble, List.sum_cons, pow_succ]
    calc 2 ^ k * d + (iterDouble k d).sum + d = 2 ^ k * d + ((iterDouble k d).sum + d) := by ring
      _ = 2 ^ k * d + 2 ^ k * d := by rw [ih]
      _ = 2 ^ k * 2 * d := by ring

lemma iterDouble_append_admissible {n : ℕ} (hn : 1 ≤ n) {L : List ℕ} (hL : IsAdmissible L)
    (hex : excess L < n) (k : ℕ) :
    IsAdmissible (iterDouble k (n + L.sum) ++ L) ∧
      excess (iterDouble k (n + L.sum) ++ L) = if k = 0 then excess L else n := by
  induction k with
  | zero => exact ⟨hL, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hadm, _⟩
    have hadm' : IsAdmissible ((2 ^ k * (n + L.sum)) :: (iterDouble k (n + L.sum) ++ L)) := by
      cases k with
      | zero =>
        simp only [iterDouble, pow_zero, one_mul, List.nil_append]
        cases L with
        | nil => exact hn
        | cons b L' =>
          refine ⟨?_, hL⟩
          have hb := admissible_sum_le_two_mul_head hL
          simp only [excess, List.sum_cons] at hex ⊢; omega
      | succ k' =>
        refine ⟨?_, hadm⟩
        rw [pow_succ]; linarith
    refine ⟨hadm', ?_⟩
    rw [if_neg (Nat.succ_ne_zero k)]
    simp only [iterDouble, List.cons_append, excess]
    have := iterDouble_sum k (n + L.sum); rw [List.sum_append]; omega

/-- Recursive inverse of `excessStepEquiv`: strips leading terms of excess `n`. -/
def excessStepInv (n : ℕ) (hn : 1 ≤ n) : ∀ (J : List ℕ), IsAdmissible J → excess J < n + 1 → AdmissibleExcessLT n × ℕ
  | [], _, _ => (⟨[], trivial, by simp [excess]; omega⟩, 0)
  | a :: tail, hJ, hex =>
    if hlt : excess (a :: tail) < n then (⟨a :: tail, hJ, hlt⟩, 0)
    else
      let r := excessStepInv n hn tail (isAdmissible_tail hJ) (by have := excess_cons_ge hJ; omega)
      (r.1, r.2 + 1)

/-- **Serre–Cartan excess bijection** `AdmissibleExcessLT n × ℕ ≃ AdmissibleExcessLT (n + 1)`. -/
def excessStepEquiv (n : ℕ) (hn : 1 ≤ n) : AdmissibleExcessLT n × ℕ ≃ AdmissibleExcessLT (n + 1) where
  toFun p := ⟨iterDouble p.2 (n + p.1.1.sum) ++ p.1.1,
    (iterDouble_append_admissible hn p.1.2.1 p.1.2.2 p.2).1,
    by rw [(iterDouble_append_admissible hn p.1.2.1 p.1.2.2 p.2).2]; split_ifs <;> have := p.1.2.2 <;> omega⟩
  invFun J := excessStepInv n hn J.1 J.2.1 J.2.2
  left_inv p := by
    rcases p with ⟨⟨L, hL, hex⟩, k⟩
    induction k with
    | zero =>
      cases L with
      | nil => rfl
      | cons a tail => dsimp only [iterDouble, List.nil_append]; rw [excessStepInv, dif_pos hex]
    | succ k ih =>
      have hsub := iterDouble_append_admissible hn hL hex (k + 1)
      have hnot : ¬ excess ((2 ^ k * (n + L.sum)) :: (iterDouble k (n + L.sum) ++ L)) < n := by
        have := hsub.2; simp only [iterDouble, List.cons_append, Nat.succ_ne_zero, ↓reduceIte] at this; omega
      dsimp only [iterDouble, List.cons_append]; rw [excessStepInv, dif_neg hnot]; dsimp only at ih ⊢; rw [ih]
  right_inv J := by
    rcases J with ⟨J, hJ, hex⟩
    induction J with
    | nil => rfl
    | cons a tail ih =>
      apply Subtype.ext
      change (iterDouble (excessStepInv n hn (a :: tail) hJ hex).2
        (n + (excessStepInv n hn (a :: tail) hJ hex).1.1.sum) ++ (excessStepInv n hn (a :: tail) hJ hex).1.1) = a :: tail
      by_cases hlt : excess (a :: tail) < n
      · rw [excessStepInv, dif_pos hlt]; rfl
      · rw [excessStepInv, dif_neg hlt]; dsimp only
        have htail_eq := congrArg Subtype.val (ih (isAdmissible_tail hJ) (by have := excess_cons_ge hJ; omega))
        dsimp only at htail_eq
        set r := excessStepInv n hn tail (isAdmissible_tail hJ) (by have := excess_cons_ge hJ; omega)
        change (2 ^ r.2 * (n + r.1.1.sum)) :: (iterDouble r.2 (n + r.1.1.sum) ++ r.1.1) = a :: tail
        rw [htail_eq]; congr 1
        have hsum_tail : tail.sum + n = 2 ^ r.2 * (n + r.1.1.sum) := by
          rw [← htail_eq, List.sum_append]; have := iterDouble_sum r.2 (n + r.1.1.sum); omega
        have ha_ex : excess (a :: tail) = n := by omega
        have hadm_sum := admissible_sum_le_two_mul_head hJ
        simp only [excess] at ha_ex hadm_sum ⊢; omega

lemma excessStepEquiv_deg {n : ℕ} (hn : 1 ≤ n) (p : AdmissibleExcessLT n × ℕ) :
    (n + 1) + (excessStepEquiv n hn p).1.sum = 2 ^ p.2 * (n + p.1.1.sum) + 1 := by
  change (n + 1) + (iterDouble p.2 (n + p.1.1.sum) ++ p.1.1).sum = _
  rw [List.sum_append]; have := iterDouble_sum p.2 (n + p.1.1.sum); omega

/-- `PolyDeg (AdmissibleExcessLT n) (fun I => n + I.1.sum) p` is finite-dimensional for `n ≥ 1`. -/
lemma polyDeg_admissible_finite (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    Module.Finite (ZMod 2) (PolyDeg (AdmissibleExcessLT n) (fun I => n + I.1.sum) p) := by
  let idx := Σ k : Fin (p + 1), AdmissibleSeqOfDeg k.1
  let emb : PolyMono (AdmissibleExcessLT n) (fun I => n + I.1.sum) p → (idx → Fin (p + 1)) :=
    fun α ⟨k, J⟩ => if h : excess J.1 < n then ⟨α.1 ⟨J.1, J.2.1, h⟩, by
      have hle : α.1 ⟨J.1, J.2.1, h⟩ * (n + J.1.sum) ≤ p := by
        have hsum : ∑ x ∈ α.1.support, α.1 x * (n + x.1.sum) = p := α.2
        calc α.1 ⟨J.1, J.2.1, h⟩ * (n + J.1.sum)
            ≤ ∑ x ∈ α.1.support, α.1 x * (n + x.1.sum) := by
              by_cases hmem : (⟨J.1, J.2.1, h⟩ : AdmissibleExcessLT n) ∈ α.1.support
              · exact Finset.single_le_sum (f := fun i => α.1 i * (n + i.1.sum)) (fun _ _ => Nat.zero_le _) hmem
              · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]; exact Nat.zero_le _
          _ = p := hsum
      have hge : 1 ≤ n + J.1.sum := by omega
      have := Nat.le_mul_of_pos_right (α.1 ⟨J.1, J.2.1, h⟩) hge; omega⟩ else ⟨0, Nat.succ_pos p⟩
  have hemb_inj : Function.Injective emb := fun α β hab => Subtype.ext <| Finsupp.ext fun I => by
    by_cases hI : I.1.sum ≤ p
    · have h1 := congrArg Fin.val (congrFun hab ⟨⟨I.1.sum, Nat.lt_succ_of_le hI⟩, ⟨I.1, I.2.1, rfl⟩⟩)
      simpa [emb, I.2.2] using h1
    · have h0 : ∀ γ : PolyMono (AdmissibleExcessLT n) (fun J => n + J.1.sum) p, γ.1 I = 0 := fun γ => by
        by_contra hnz
        have hmem : I ∈ γ.1.support := Finsupp.mem_support_iff.mpr hnz
        have hle := Finset.single_le_sum (f := fun J => γ.1 J * (n + J.1.sum)) (fun _ _ => Nat.zero_le _) hmem
        have hsum : ∑ x ∈ γ.1.support, γ.1 x * (n + x.1.sum) = p := γ.2
        rw [hsum] at hle; have h1 : 1 ≤ γ.1 I := Nat.pos_of_ne_zero hnz
        have := Nat.mul_le_mul_right (n + I.1.sum) h1; omega
      rw [h0 α, h0 β]
  have : Finite (PolyMono (AdmissibleExcessLT n) (fun I => n + I.1.sum) p) := Finite.of_injective emb hemb_inj
  let _ : Fintype (PolyMono (AdmissibleExcessLT n) (fun I => n + I.1.sum) p) := Fintype.ofFinite _
  exact Module.Finite.equiv (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).symm

/-- Concrete non-vacuous sanity check: `excessStepEquiv 1` sends `([], 2)` to `[2, 1]` of excess `1`
and degree `5`, and `natBits 13 = {0, 2, 3}` sums back to `13`. -/
theorem serreExcessCombinatorics_sanity :
    (excessStepEquiv 1 (le_refl 1) (⟨[], trivial, by decide⟩, 2)).1 = [2, 1] ∧
    ∑ k ∈ natBits 13, 2 ^ k = 13 :=
  ⟨rfl, sum_pow2_natBits 13⟩

end SymmetryPhysics.Topology.GeometricBordism.SerreKZ2
