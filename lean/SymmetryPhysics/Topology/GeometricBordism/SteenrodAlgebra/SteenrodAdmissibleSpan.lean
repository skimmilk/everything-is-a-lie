/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodPolyAction

/-!
# Admissible Spanning and Leading Exponent Combinatorics for the Steenrod Algebra

Establishes the spanning half of the Serre–Cartan admissible basis theorem and the
combinatorial tools needed for linear independence:

1. Admissible sequences `IsAdmissible`, moment `moment`, and spanning by well-founded Adem
   reduction (`sqMonomial_mem_admissibleSpan`, `admissibleMonomials_span_deg`,
   `admissibleMonomials_span`).
2. Excess `excess`, leading exponent vector `leadExp`, and injectivity `leadExp_injective`.
3. Action of `Sq^k` on power-of-2 monomials `sqPolyOp_monomial_of_isPow2`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators

/-! ### Part 1: Admissible Sequences and Spanning by Adem Reduction -/

/-- A list `[i₁, …, iₖ]` is admissible if every entry is positive and `iⱼ ≥ 2 * iⱼ₊₁`. -/
def IsAdmissible : List ℕ → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: L => 2 * b ≤ a ∧ IsAdmissible (b :: L)

instance decidableIsAdmissible : DecidablePred IsAdmissible
  | [] => isTrue trivial
  | [a] => inferInstanceAs (Decidable (0 < a))
  | a :: b :: L =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (2 * b ≤ a))) (decidableIsAdmissible (b :: L))

lemma isAdmissible_head_pos {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) : 0 < a := by
  cases L with
  | nil => exact h
  | cons b L' =>
    have hb : 0 < b := isAdmissible_head_pos h.2
    have hab : 2 * b ≤ a := h.1
    omega

lemma isAdmissible_tail {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) : IsAdmissible L := by
  cases L with
  | nil => trivial
  | cons b L' => exact h.2

/-- Subtype of all admissible sequences. -/
abbrev AdmissibleSeq := { I : List ℕ // IsAdmissible I }

/-- Moment `M([i₁,…,iₖ]) = ∑ r · iᵣ`, strictly decreasing under every Adem reduction. -/
def moment : List ℕ → ℕ
  | [] => 0
  | a :: L => a + L.sum + moment L

lemma moment_append (L R : List ℕ) :
    moment (L ++ R) = moment L + L.length * R.sum + moment R := by
  induction L with
  | nil => simp [moment]
  | cons a L ih =>
    simp only [List.cons_append, moment, List.sum_append, List.length_cons, ih]
    ring

private lemma classifyList (I : List ℕ) :
    IsAdmissible I ∨ (∃ L R, I = L ++ 0 :: R) ∨
      (∃ L a b R, I = L ++ a :: b :: R ∧ 0 < a ∧ a < 2 * b) := by
  match I with
  | [] => exact Or.inl trivial
  | [a] =>
    by_cases ha : a = 0
    · subst ha; exact Or.inr (Or.inl ⟨[], [], rfl⟩)
    · exact Or.inl (Nat.pos_of_ne_zero ha)
  | a :: b :: L =>
    by_cases ha : a = 0
    · subst ha; exact Or.inr (Or.inl ⟨[], b :: L, rfl⟩)
    · by_cases hab : a < 2 * b
      · exact Or.inr (Or.inr ⟨[], a, b, L, rfl, Nat.pos_of_ne_zero ha, hab⟩)
      · rcases classifyList (b :: L) with h | ⟨L', R', h⟩ | ⟨L', x, y, R', h, hx, hxy⟩
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr (Or.inl ⟨a :: L', R', by simp [h]⟩)
        · exact Or.inr (Or.inr ⟨a :: L', x, y, R', by simp [h], hx, hxy⟩)

/-- Every monomial `sqMonomial I` lies in the `𝔽₂`-span of admissible monomials of degree `I.sum`. -/
theorem sqMonomial_mem_admissibleSpan (I : List ℕ) :
    sqMonomial I ∈ Submodule.span (ZMod 2)
      {x | ∃ J : List ℕ, IsAdmissible J ∧ J.sum = I.sum ∧ sqMonomial J = x} := by
  let r : List ℕ → List ℕ → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·)) (fun L => (moment L, L.length))
  have hwf : WellFounded r :=
    InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine hwf.induction (C := fun I =>
      sqMonomial I ∈ Submodule.span (ZMod 2)
        {x | ∃ J : List ℕ, IsAdmissible J ∧ J.sum = I.sum ∧ sqMonomial J = x}) I fun I ih => ?_
  rcases classifyList I with hAdm | ⟨L, R, rfl⟩ | ⟨L, a, b, R, rfl, ha, hab⟩
  · exact Submodule.subset_span ⟨I, hAdm, rfl, rfl⟩
  · have hsum : (L ++ R).sum = (L ++ 0 :: R).sum := by simp
    have hmon : sqMonomial (L ++ 0 :: R) = sqMonomial (L ++ R) := by
      simp [sqMonomial_append, sqGen_zero]
    rw [hmon, ← hsum]
    apply ih (L ++ R)
    show Prod.Lex (· < ·) (· < ·) (moment (L ++ R), (L ++ R).length)
      (moment (L ++ 0 :: R), (L ++ 0 :: R).length)
    have hmom : moment (L ++ 0 :: R) = moment (L ++ R) + R.sum := by
      simp only [moment_append, moment, List.sum_cons, zero_add]; ring
    by_cases hR : R.sum = 0
    · rw [hmom, hR, add_zero]
      exact Prod.Lex.right _ (by simp)
    · exact Prod.Lex.left _ _ (by omega)
  · have hadem : sqMonomial (L ++ a :: b :: R) =
        ∑ c ∈ Finset.range (a / 2 + 1),
          (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
            sqMonomial (L ++ (a + b - c) :: c :: R) := by
      simp only [sqMonomial_append, sqMonomial_cons, ← mul_assoc]
      rw [mul_assoc (sqMonomial L) (sqGen a) (sqGen b), steenrodAlgebra_adem_relation a b ha hab,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      simp only [mul_assoc]
    rw [hadem]
    refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_range] at hc
    have hsum : (L ++ (a + b - c) :: c :: R).sum = (L ++ a :: b :: R).sum := by
      simp only [List.sum_append, List.sum_cons]; omega
    rw [← hsum]
    apply ih (L ++ (a + b - c) :: c :: R)
    show Prod.Lex (· < ·) (· < ·) (moment (L ++ (a + b - c) :: c :: R), _)
      (moment (L ++ a :: b :: R), _)
    refine Prod.Lex.left _ _ ?_
    simp only [moment_append, moment, List.sum_cons]
    have h1 : a + b - c + (c + R.sum) = a + (b + R.sum) := by omega
    rw [h1]
    omega

/-- Admissible monomials of degree `d` span `steenrodDeg d`. -/
theorem admissibleMonomials_span_deg (d : ℕ) :
    Submodule.span (ZMod 2) {x | ∃ J : List ℕ, IsAdmissible J ∧ J.sum = d ∧ sqMonomial J = x} =
      steenrodDeg d := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨J, _, rfl, rfl⟩; exact sqMonomial_mem_steenrodDeg J
  · rw [steenrodDeg, Submodule.span_le]; rintro _ ⟨I, rfl, rfl⟩; exact sqMonomial_mem_admissibleSpan I

/-- All admissible monomials span `SteenrodAlgebra` over `𝔽₂`. -/
theorem admissibleMonomials_span :
    Submodule.span (ZMod 2) (Set.range (fun I : AdmissibleSeq => sqMonomial I.1)) = ⊤ := by
  rw [eq_top_iff, ← iSup_steenrodDeg_eq_top, iSup_le_iff]
  intro d
  rw [← admissibleMonomials_span_deg d, Submodule.span_le]
  rintro _ ⟨J, hJ, _, rfl⟩
  exact Submodule.subset_span ⟨⟨J, hJ⟩, rfl⟩

/-! ### Part 2: Excess and Leading Exponent Injectivity -/

/-- Excess `e([i₁,…,iₖ]) = 2 i₁ - ∑ iⱼ` of an admissible sequence (`e([]) = 0`). -/
def excess : List ℕ → ℕ
  | [] => 0
  | a :: L => 2 * a - (a + L.sum)

lemma admissible_sum_le_two_mul_head {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) :
    a + L.sum ≤ 2 * a := by
  induction L generalizing a with
  | nil => simp only [List.sum_nil, add_zero]; omega
  | cons b L' ih =>
    have hb := ih h.2
    have hab : 2 * b ≤ a := h.1
    simp only [List.sum_cons] at hb ⊢
    omega

lemma excess_cons_ge {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) :
    excess L ≤ excess (a :: L) := by
  cases L with
  | nil => simp [excess]
  | cons b L' =>
    have hb := admissible_sum_le_two_mul_head h.2
    have hab : 2 * b ≤ a := h.1
    simp only [excess, List.sum_cons] at hb ⊢
    omega

lemma excess_pos_of_cons {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) :
    1 ≤ excess (a :: L) := by
  induction L generalizing a with
  | nil =>
    have ha : 0 < a := isAdmissible_head_pos h
    simp only [excess, List.sum_nil, add_zero]; omega
  | cons b L' ih =>
    exact le_trans (ih h.2) (excess_cons_ge h)

lemma excess_cons_sub {a : ℕ} {L : List ℕ} (h : IsAdmissible (a :: L)) :
    excess (a :: L) - excess L = a - 2 * L.headD 0 := by
  cases L with
  | nil => simp only [excess, List.sum_nil, add_zero, List.headD_nil]; omega
  | cons b L' =>
    have hb := admissible_sum_le_two_mul_head h.2
    have hab : 2 * b ≤ a := h.1
    simp only [excess, List.sum_cons, List.headD_cons] at hb ⊢
    omega

lemma excess_le_sum (I : List ℕ) : excess I ≤ I.sum := by
  cases I with
  | nil => simp [excess]
  | cons a L => simp only [excess, List.sum_cons]; omega

/-- Leading exponent function `E(I) : Fin m → ℕ` for `Sq^I(x₀ ⋯ x_{m-1})`. -/
def leadExpFun (m : ℕ) : List ℕ → (Fin m → ℕ)
  | [] => fun _ => 1
  | a :: L => fun r => if r.val < excess (a :: L) then 2 * leadExpFun m L r else leadExpFun m L r

lemma leadExpFun_nil (m : ℕ) (r : Fin m) : leadExpFun m [] r = 1 := rfl

lemma leadExpFun_cons (m a : ℕ) (L : List ℕ) (r : Fin m) :
    leadExpFun m (a :: L) r =
      if r.val < excess (a :: L) then 2 * leadExpFun m L r else leadExpFun m L r := rfl

/-- Leading exponent `Finsupp` corresponding to `leadExpFun m I`. -/
noncomputable def leadExp (m : ℕ) (I : List ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (leadExpFun m I)

lemma leadExp_apply (m : ℕ) (I : List ℕ) (r : Fin m) :
    leadExp m I r = leadExpFun m I r := rfl

lemma leadExpFun_eq_one_of_ge (m : ℕ) :
    ∀ (I : List ℕ), IsAdmissible I → ∀ r : Fin m, excess I ≤ r.val → leadExpFun m I r = 1
  | [], _, _, _ => rfl
  | a :: L, h, r, hr => by
    rw [leadExpFun_cons, if_neg (by omega)]
    exact leadExpFun_eq_one_of_ge m L (isAdmissible_tail h) r
      (le_trans (excess_cons_ge h) hr)

lemma leadExpFun_pos (m : ℕ) : ∀ (I : List ℕ) (r : Fin m), 1 ≤ leadExpFun m I r
  | [], _ => le_rfl
  | a :: L, r => by
    rw [leadExpFun_cons]
    have h := leadExpFun_pos m L r
    split_ifs <;> omega

lemma leadExpFun_ge_two_iff (m : ℕ) {I : List ℕ} (hI : IsAdmissible I) (r : Fin m) :
    2 ≤ leadExpFun m I r ↔ r.val < excess I := by
  constructor
  · intro h2; by_contra hge; push Not at hge
    have h1 := leadExpFun_eq_one_of_ge m I hI r hge; omega
  · intro hlt
    cases I with
    | nil => simp [excess] at hlt
    | cons a L =>
      rw [leadExpFun_cons, if_pos hlt]
      have hp := leadExpFun_pos m L r; omega

lemma sum_leadExpFun_lt_excess (m : ℕ) :
    ∀ (I : List ℕ), IsAdmissible I → excess I ≤ m →
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess I), leadExpFun m I r =
        2 * I.headD 0
  | [], _, _ => by simp [excess]
  | a :: L, h, hm => by
    have hL : IsAdmissible L := isAdmissible_tail h
    have hex : excess L ≤ excess (a :: L) := excess_cons_ge h
    have ih := sum_leadExpFun_lt_excess m L hL (le_trans hex hm)
    have hsplit : Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L)) =
        Finset.univ.filter (fun r : Fin m => r.val < excess L) ∪
          Finset.univ.filter (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : Fin m => r.val < excess L))
        (Finset.univ.filter (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L))) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess L),
        leadExpFun m (a :: L) r = 4 * L.headD 0 := by
      calc ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess L), leadExpFun m (a :: L) r
          = ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess L), 2 * leadExpFun m L r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            rw [leadExpFun_cons, if_pos (by omega)]
        _ = 2 * ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess L), leadExpFun m L r := by
            rw [← Finset.mul_sum]
        _ = 4 * L.headD 0 := by rw [ih]; ring
    have hcard : (Finset.univ.filter
        (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L))).card =
        excess (a :: L) - excess L := by
      have hbij : (Finset.univ.filter
          (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L))).card =
          (Finset.Ico (excess L) (excess (a :: L))).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_Ico.mpr hr
        · intro r₁ _ r₂ _ heq; exact Fin.ext heq
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩
      rw [hbij, Nat.card_Ico]
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L)),
        leadExpFun m (a :: L) r = 2 * (a - 2 * L.headD 0) := by
      have hval : ∀ r ∈ Finset.univ.filter
          (fun r : Fin m => excess L ≤ r.val ∧ r.val < excess (a :: L)),
          leadExpFun m (a :: L) r = 2 := by
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [leadExpFun_cons, if_pos hr.2, leadExpFun_eq_one_of_ge m L hL r hr.1]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, hcard, excess_cons_sub h,
        mul_comm]
    rw [h1, h2, List.headD_cons]
    cases L with
    | nil => simp
    | cons b L' => have hab : 2 * b ≤ a := h.1; simp only [List.headD_cons]; omega

lemma sum_leadExpFun_tail (m a : ℕ) {L : List ℕ} (h : IsAdmissible (a :: L))
    (hm : excess (a :: L) ≤ m) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L)), leadExpFun m L r = a := by
  have h2 := sum_leadExpFun_lt_excess m (a :: L) h hm
  have hdouble : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L)),
      leadExpFun m (a :: L) r =
      2 * ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L)),
        leadExpFun m L r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [leadExpFun_cons, if_pos hr]
  rw [hdouble, List.headD_cons] at h2
  omega

lemma leadExp_injective (m : ℕ) {I J : List ℕ} (hI : IsAdmissible I) (hJ : IsAdmissible J)
    (hmI : excess I ≤ m) (hmJ : excess J ≤ m) (heq : leadExp m I = leadExp m J) : I = J := by
  have hfun : leadExpFun m I = leadExpFun m J := funext fun r => congrArg (fun e => e r) heq
  clear heq
  induction I generalizing J with
  | nil =>
    cases J with
    | nil => rfl
    | cons b L' =>
      have hex : 1 ≤ excess (b :: L') := excess_pos_of_cons hJ
      let r0 : Fin m := ⟨0, by omega⟩
      have hr0 := congrFun hfun r0
      have hge := (leadExpFun_ge_two_iff m hJ r0).mpr (show r0.val < excess (b :: L') by simp [r0]; omega)
      rw [leadExpFun_nil] at hr0; omega
  | cons a L ih =>
    cases J with
    | nil =>
      have hex : 1 ≤ excess (a :: L) := excess_pos_of_cons hI
      let r0 : Fin m := ⟨0, by omega⟩
      have hr0 := congrFun hfun r0
      have hge := (leadExpFun_ge_two_iff m hI r0).mpr (show r0.val < excess (a :: L) by simp [r0]; omega)
      rw [leadExpFun_nil] at hr0; omega
    | cons b L' =>
      have hex_eq : excess (a :: L) = excess (b :: L') := by
        have hfilt : Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L)) =
            Finset.univ.filter (fun r : Fin m => r.val < excess (b :: L')) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← leadExpFun_ge_two_iff m hI, ← leadExpFun_ge_two_iff m hJ, hfun]
        have hcard : ∀ k ≤ m, (Finset.univ.filter (fun r : Fin m => r.val < k)).card = k := by
          intro k hk
          have hbij : (Finset.univ.filter (fun r : Fin m => r.val < k)).card =
              (Finset.range k).card := by
            refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_range.mpr hr
            · intro r₁ _ r₂ _ h; exact Fin.ext h
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
          rw [hbij, Finset.card_range]
        rw [← hcard _ hmI, ← hcard _ hmJ, hfilt]
      have htail : leadExpFun m L = leadExpFun m L' := by
        funext r
        have hr := congrFun hfun r
        rw [leadExpFun_cons, leadExpFun_cons, hex_eq] at hr
        split_ifs at hr <;> omega
      have ha_eq : a = b := by
        rw [← sum_leadExpFun_tail m a hI hmI, ← sum_leadExpFun_tail m b hJ hmJ, hex_eq, htail]
      have hL_eq : L = L' := ih (isAdmissible_tail hI) (isAdmissible_tail hJ)
        (le_trans (excess_cons_ge hI) hmI) (le_trans (excess_cons_ge hJ) hmJ) htail
      rw [ha_eq, hL_eq]

/-! ### Part 3: Action of `Sq^k` on Power-of-2 Monomials -/

/-- A monomial exponent `e` whose entries are all powers of 2. -/
def IsPow2Mono {m : ℕ} (e : Fin m →₀ ℕ) : Prop := ∀ r : Fin m, ∃ k : ℕ, e r = 2 ^ k

/-- Doubling exponents on a subset `S ⊆ Fin m`. -/
noncomputable def doubleOn {m : ℕ} (S : Finset (Fin m)) (e : Fin m →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r => if r ∈ S then 2 * e r else e r

lemma doubleOn_apply {m : ℕ} (S : Finset (Fin m)) (e : Fin m →₀ ℕ) (r : Fin m) :
    doubleOn S e r = if r ∈ S then 2 * e r else e r := rfl

lemma isPow2Mono_doubleOn {m : ℕ} {S : Finset (Fin m)} {e : Fin m →₀ ℕ} (he : IsPow2Mono e) :
    IsPow2Mono (doubleOn S e) := fun r => by
  rcases he r with ⟨k, hk⟩
  rw [doubleOn_apply]; split_ifs
  · exact ⟨k + 1, by rw [hk, pow_succ']⟩
  · exact ⟨k, hk⟩

private lemma char2_add_pow_two_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, char2_add_pow_two_pow x y k]
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (x ^ 2 ^ k + y ^ 2 ^ k) ^ 2
        = (x ^ 2 ^ k) ^ 2 + 2 * (x ^ 2 ^ k * y ^ 2 ^ k) + (y ^ 2 ^ k) ^ 2 := by ring
      _ = (x ^ 2 ^ k) ^ 2 + 0 * (x ^ 2 ^ k * y ^ 2 ^ k) + (y ^ 2 ^ k) ^ 2 := by rw [h2]
      _ = x ^ (2 ^ k * 2) + y ^ (2 ^ k * 2) := by rw [zero_mul, add_zero, ← pow_mul, ← pow_mul]

lemma monomial_one_eq_prod {m : ℕ} (e : Fin m →₀ ℕ) :
    MvPolynomial.monomial e (1 : ZMod 2) = ∏ r : Fin m, MvPolynomial.X r ^ e r := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  exact Finsupp.prod_of_support_subset e (Finset.subset_univ _)
    (fun r k => (MvPolynomial.X r : PolyMod2 m) ^ k) (fun _ _ => pow_zero _)

/-- Action of `Sq^k` on a monomial with power-of-2 exponents: sum over subsets `S` with
`∑_{r ∈ S} e r = k` of the doubled monomial `doubleOn S e`. -/
lemma sqPolyOp_monomial_of_isPow2 {m : ℕ} (k : ℕ) {e : Fin m →₀ ℕ} (he : IsPow2Mono e) :
    sqPolyOp m k (MvPolynomial.monomial e 1) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ∑ r ∈ S, e r = k),
        MvPolynomial.monomial (doubleOn S e) 1 := by
  rw [sqPolyOp_apply, monomial_one_eq_prod e, map_prod]
  have hfac : ∀ r : Fin m, totalSqPoly m (MvPolynomial.X r ^ e r) =
      Polynomial.C (MvPolynomial.X r ^ e r) +
        Polynomial.X ^ e r * Polynomial.C (MvPolynomial.X r ^ (2 * e r)) := by
    intro r
    rcases he r with ⟨a, ha⟩
    rw [map_pow, totalSqPoly, MvPolynomial.aeval_X, ha, char2_add_pow_two_pow, mul_pow,
      ← map_pow, ← map_pow, ← pow_mul]
  simp_rw [hfac]
  rw [Finset.prod_add, Finset.powerset_univ]
  have hterm : ∀ S : Finset (Fin m),
      (∏ r ∈ S, Polynomial.C (MvPolynomial.X r ^ e r)) *
        (∏ r ∈ Finset.univ \ S, Polynomial.X ^ e r * Polynomial.C (MvPolynomial.X r ^ (2 * e r))) =
      Polynomial.X ^ (∑ r ∈ Finset.univ \ S, e r) *
        Polynomial.C (MvPolynomial.monomial (doubleOn (Finset.univ \ S) e) (1 : ZMod 2)) := by
    intro S
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← map_prod,
      ← map_prod, ← map_mul]
    congr 1; congr 1
    rw [monomial_one_eq_prod, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm (∏ x ∈ S, _)]
    congr 1
    · exact Finset.prod_congr rfl fun r hr => by rw [doubleOn_apply, if_pos hr]
    · exact Finset.prod_congr rfl fun r hr => by rw [doubleOn_apply, if_neg (by simp [hr])]
  rw [Finset.sum_congr rfl fun S _ => hterm S, Polynomial.finsetSum_coeff]
  have hcoeff : ∀ S : Finset (Fin m),
      (Polynomial.X ^ (∑ r ∈ Finset.univ \ S, e r) *
        Polynomial.C (MvPolynomial.monomial (doubleOn (Finset.univ \ S) e) (1 : ZMod 2))).coeff k =
      if ∑ r ∈ Finset.univ \ S, e r = k then MvPolynomial.monomial (doubleOn (Finset.univ \ S) e) 1
      else 0 := by
    intro S
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases h : ∑ r ∈ Finset.univ \ S, e r = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [Finset.sum_congr rfl fun S _ => hcoeff S, ← Finset.sum_filter]
  have hcomp : ∀ T : Finset (Fin m), Finset.univ \ (Finset.univ \ T) = T := fun T => by ext r; simp
  refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS
  · intro S₁ _ S₂ _ heq
    have := congrArg (fun T => Finset.univ \ T) heq
    simpa [hcomp] using this
  · intro T hT
    refine ⟨Finset.univ \ T, ?_, hcomp T⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp] at hT ⊢
    exact hT
  · intro _ _; rfl

end SymmetryPhysics.Topology.GeometricBordism
