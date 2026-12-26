/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdmissibleSpan
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Serre–Cartan Admissible Basis and Graded Dimensions of `𝒜`

Completes the Serre–Cartan theorem on top of `SteenrodAdmissibleSpan`:

1. **Lexicographic Leading Monomial (`sqPolyAction_prodX_lead`):** for every admissible `I`
   with `excess I ≤ m`, `Sq^I(x₀ ⋯ x_{m-1})` has `leadExp m I` as its unique lex-maximal
   monomial with coefficient `1`.
2. **Linear Independence (`admissibleMonomials_linearIndependent`):** all admissible monomials
   are `𝔽₂`-linearly independent in `SteenrodAlgebra`.
3. **Homogeneous Basis & Dimensions:** `admissibleBasis d` of `steenrodDeg d`, structurally
   recursive enumeration `admissibleList d`, and exact dimensions `dim 𝒜_0 = 1, dim 𝒜_1 = 1,
   dim 𝒜_2 = 1, dim 𝒜_3 = 2, dim 𝒜_4 = 2, dim 𝒜_5 = 2, dim 𝒜_6 = 3`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators

/-! ### Part 1: Lexicographic Order and Leading Monomial Theorem -/

/-- Strict lexicographic order on exponent vectors `Fin m →₀ ℕ`. -/
def lexLt {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) : Prop :=
  ∃ r : Fin m, (∀ j : Fin m, j < r → e₁ j = e₂ j) ∧ e₁ r < e₂ r

/-- Weak lexicographic order on exponent vectors `Fin m →₀ ℕ`. -/
def lexLe {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) : Prop := e₁ = e₂ ∨ lexLt e₁ e₂

lemma lexLt_irrefl {m : ℕ} (e : Fin m →₀ ℕ) : ¬lexLt e e := by
  rintro ⟨r, _, hlt⟩; exact Nat.lt_irrefl _ hlt

lemma lexLt_trans {m : ℕ} {a b c : Fin m →₀ ℕ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with ⟨r₁, heq₁, hlt₁⟩
  rcases h2 with ⟨r₂, heq₂, hlt₂⟩
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ⟨r₁, fun j hj => (heq₁ j hj).trans (heq₂ j (lt_trans hj hlt)),
      by rw [← heq₂ r₁ hlt]; exact hlt₁⟩
  · exact ⟨r₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
  · exact ⟨r₂, fun j hj => (heq₁ j (lt_trans hj hgt)).trans (heq₂ j hj),
      by rw [heq₁ r₂ hgt]; exact hlt₂⟩

lemma lexLt_total {m : ℕ} {a b : Fin m →₀ ℕ} (hne : a ≠ b) : lexLt a b ∨ lexLt b a := by
  have hex : ∃ r : Fin m, a r ≠ b r := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  classical
  let s := Finset.univ.filter (fun r : Fin m => a r ≠ b r)
  have hs : s.Nonempty := by rcases hex with ⟨r, hr⟩; exact ⟨r, by simp [s, hr]⟩
  let r₀ := s.min' hs
  have hr₀_mem : a r₀ ≠ b r₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hmin : ∀ j : Fin m, j < r₀ → a j = b j := fun j hj => by
    by_contra hne'
    exact absurd (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)) (not_le.mpr hj)
  rcases Nat.lt_or_gt_of_ne hr₀_mem with hlt | hgt
  · exact Or.inl ⟨r₀, hmin, hlt⟩
  · exact Or.inr ⟨r₀, fun j hj => (hmin j hj).symm, hgt⟩

lemma lexLe_trans_lt {m : ℕ} {a b c : Fin m →₀ ℕ} (h1 : lexLe a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with rfl | hlt
  · exact h2
  · exact lexLt_trans hlt h2

/-- Product of all `m` polynomial variables `x₀ ⋯ x_{m-1}`. -/
noncomputable def prodX (m : ℕ) : PolyMod2 m := ∏ r : Fin m, MvPolynomial.X r

/-- Leading monomial theorem: for admissible `I` with `excess I ≤ m`, `Sq^I(x₀⋯x_{m-1})` has
`leadExp m I` as its unique lexicographically largest monomial (with coefficient `1`), and
all monomials in its support have power-of-2 exponents. -/
theorem sqPolyAction_prodX_lead (m : ℕ) :
    ∀ (I : List ℕ), IsAdmissible I → excess I ≤ m →
      MvPolynomial.coeff (leadExp m I) (sqPolyAction m (sqMonomial I) (prodX m)) = 1 ∧
      ∀ e ∈ (sqPolyAction m (sqMonomial I) (prodX m)).support,
        IsPow2Mono e ∧ lexLe e (leadExp m I)
  | [], _, _ => by
    have hprod : prodX m = MvPolynomial.monomial (leadExp m []) 1 := by
      rw [prodX, monomial_one_eq_prod]
      exact Finset.prod_congr rfl fun r _ => by rw [leadExp_apply, leadExpFun_nil, pow_one]
    rw [sqMonomial_nil, map_one, Module.End.one_apply, hprod]
    constructor
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro e he
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h; exact ⟨fun _ => ⟨0, rfl⟩, Or.inl rfl⟩
      · exact absurd rfl he
  | a :: L, h, hm => by
    have hL : IsAdmissible L := isAdmissible_tail h
    have hex : excess L ≤ excess (a :: L) := excess_cons_ge h
    rcases sqPolyAction_prodX_lead m L hL (le_trans hex hm) with ⟨hcoeffL, hsuppL⟩
    set f := sqPolyAction m (sqMonomial L) (prodX m)
    have hf_sum : f = ∑ e ∈ f.support, MvPolynomial.monomial e 1 := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun e he => ?_
      have hne : MvPolynomial.coeff e f ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have h1 : MvPolynomial.coeff e f = 1 := by
        generalize MvPolynomial.coeff e f = c at hne ⊢; fin_cases c
        · exact absurd rfl hne
        · rfl
      rw [h1]
    have hstep : sqPolyAction m (sqMonomial (a :: L)) (prodX m) =
        ∑ e ∈ f.support, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ∑ r ∈ S, e r = a),
          MvPolynomial.monomial (doubleOn S e) 1 := by
      rw [sqMonomial_cons, map_mul, Module.End.mul_apply, sqPolyAction_sqGen]
      change sqPolyOp m a f = _
      conv_lhs => rw [hf_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun e he => sqPolyOp_monomial_of_isPow2 a (hsuppL e he).1
    set S₀ : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => r.val < excess (a :: L))
    have hS₀_sum : ∑ r ∈ S₀, leadExp m L r = a := sum_leadExpFun_tail m a h hm
    have hS₀_double : doubleOn S₀ (leadExp m L) = leadExp m (a :: L) := by
      ext r; simp [doubleOn_apply, leadExp_apply, leadExpFun_cons, S₀]
    have hkey : ∀ e ∈ f.support, ∀ S : Finset (Fin m), ∑ r ∈ S, e r = a →
        (doubleOn S e = leadExp m (a :: L) ↔ e = leadExp m L ∧ S = S₀) ∧
        lexLe (doubleOn S e) (leadExp m (a :: L)) := by
      intro e he S hS
      rcases hsuppL e he with ⟨hpow, hle⟩
      have he_pos : ∀ r : Fin m, 1 ≤ e r := fun r => by
        rcases hpow r with ⟨k, hk⟩; rw [hk]; exact Nat.one_le_two_pow
      rcases hle with rfl | ⟨r₀, heq₀, hlt₀⟩
      · by_cases hSS : S = S₀
        · subst hSS; exact ⟨⟨fun _ => ⟨rfl, rfl⟩, fun _ => hS₀_double⟩, Or.inl hS₀_double⟩
        · have hnot_sub : ¬(S₀ ⊆ S) := by
            intro hsub
            have hdiff : ∑ r ∈ S \ S₀, leadExp m L r = 0 := by
              have hu := Finset.sum_sdiff hsub (f := fun r => leadExp m L r)
              rw [hS₀_sum, hS] at hu; omega
            have hempty : S \ S₀ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              have hle' := Finset.single_le_sum (f := fun j => leadExp m L j)
                (fun _ _ => Nat.zero_le _) hr
              have hp := he_pos r; omega
            exact hSS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hsub)
          have hne_sdiff : (S₀ \ S).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
          let r₁ := (S₀ \ S).min' hne_sdiff
          have hr₁_mem := Finset.mem_sdiff.mp (Finset.min'_mem _ hne_sdiff)
          have hlt_lex : lexLt (doubleOn S (leadExp m L)) (leadExp m (a :: L)) := by
            refine ⟨r₁, fun j hj => ?_, ?_⟩
            · have hj₀ : j ∈ S₀ := by
                simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁_mem ⊢
                exact lt_trans hj hr₁_mem.1
              have hjS : j ∈ S := by
                by_contra hnotS
                exact absurd (Finset.min'_le _ j (Finset.mem_sdiff.mpr ⟨hj₀, hnotS⟩)) (not_le.mpr hj)
              rw [doubleOn_apply, if_pos hjS, leadExp_apply, leadExp_apply, leadExpFun_cons,
                if_pos (Finset.mem_filter.mp hj₀).2]
            · rw [doubleOn_apply, if_neg hr₁_mem.2, leadExp_apply, leadExp_apply, leadExpFun_cons,
                if_pos (Finset.mem_filter.mp hr₁_mem.1).2]
              have hp := he_pos r₁; rw [leadExp_apply] at hp; omega
          exact ⟨⟨fun heq => absurd (heq ▸ hlt_lex) (lexLt_irrefl _), fun h' => absurd h'.2 hSS⟩,
            Or.inr hlt_lex⟩
      · have hr₀_lt : r₀.val < excess L := by
          by_contra hge; push Not at hge
          have h1 := leadExpFun_eq_one_of_ge m L hL r₀ hge
          have hp := he_pos r₀; rw [leadExp_apply, h1] at hlt₀; omega
        have hlt_r0 : doubleOn S e r₀ < leadExp m (a :: L) r₀ := by
          rw [leadExp_apply, leadExpFun_cons, if_pos (by omega), doubleOn_apply]
          rw [leadExp_apply] at hlt₀
          split_ifs <;> omega
        have hlt_lex : lexLt (doubleOn S e) (leadExp m (a :: L)) := by
          classical
          let T := Finset.univ.filter (fun r : Fin m => doubleOn S e r ≠ leadExp m (a :: L) r)
          have hT : T.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hlt_r0⟩⟩
          let r₁ := T.min' hT
          have hr₁_le : r₁ ≤ r₀ :=
            Finset.min'_le T r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hlt_r0⟩)
          have hne : doubleOn S e r₁ ≠ leadExp m (a :: L) r₁ :=
            (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
          have hle' : doubleOn S e r₁ ≤ leadExp m (a :: L) r₁ := by
            have hr₁_val : r₁.val ≤ r₀.val := hr₁_le
            rw [leadExp_apply, leadExpFun_cons, if_pos (by omega), doubleOn_apply]
            rcases lt_or_eq_of_le hr₁_le with hlt' | rfl
            · have heq' := heq₀ r₁ hlt'
              rw [leadExp_apply] at heq'; rw [heq']; split_ifs <;> omega
            · rw [leadExp_apply] at hlt₀; split_ifs <;> omega
          refine ⟨r₁, fun j hj => ?_, lt_of_le_of_ne hle' hne⟩
          by_contra hne'
          exact absurd (Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
            (not_le.mpr hj)
        have hlt_e : lexLt e (leadExp m L) := ⟨r₀, heq₀, hlt₀⟩
        exact ⟨⟨fun heq => absurd (heq ▸ hlt_lex) (lexLt_irrefl _),
          fun h' => absurd (h'.1 ▸ hlt_e) (lexLt_irrefl _)⟩, Or.inr hlt_lex⟩
    constructor
    · rw [hstep, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (leadExp m L)]
      · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single S₀]
        · rw [hS₀_double, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro S hS hne
          rw [Finset.mem_filter] at hS
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hne (((hkey (leadExp m L) (MvPolynomial.mem_support_iff.mpr (by rw [hcoeffL]; decide))
            S hS.2).1.mp heq).2)
        · intro hnot
          have hmem : S₀ ∈ Finset.univ.filter (fun S : Finset (Fin m) => ∑ r ∈ S, leadExp m L r = a) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀_sum⟩
          exact absurd hmem hnot
      · intro e he hne
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [Finset.mem_filter] at hS
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq; exact hne (((hkey e he S hS.2).1.mp heq).1)
      · intro hnot
        exact absurd (MvPolynomial.mem_support_iff.mpr (by rw [hcoeffL]; decide)) hnot
    · intro e' he'
      rw [hstep, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he'
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
      rw [MvPolynomial.coeff_sum] at hne
      obtain ⟨S, hS, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_filter] at hS
      rw [MvPolynomial.coeff_monomial] at hne'
      split_ifs at hne' with h
      · subst h
        exact ⟨isPow2Mono_doubleOn (hsuppL e he).1, (hkey e he S hS.2).2⟩
      · exact absurd rfl hne'

/-! ### Part 2: Serre–Cartan Linear Independence -/

/-- **Serre–Cartan Linear Independence Theorem:** the admissible monomials `Sq^I` are linearly
independent over `𝔽₂` in `SteenrodAlgebra`. -/
theorem admissibleMonomials_linearIndependent :
    LinearIndependent (ZMod 2) (fun I : AdmissibleSeq => sqMonomial I.1) := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let s' := s.filter (fun I => g I ≠ 0)
  have hs' : s'.Nonempty := by
    rcases hne with ⟨I, hI, hgI⟩
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hgI⟩⟩
  let m : ℕ := s'.sup (fun I : AdmissibleSeq => excess I.1)
  have hex_le : ∀ I ∈ s', excess I.1 ≤ m := fun I hI =>
    Finset.le_sup (f := fun J : AdmissibleSeq => excess J.1) hI
  have hex_max_gen : ∀ t : Finset AdmissibleSeq, t.Nonempty → (∀ I ∈ t, excess I.1 ≤ m) →
      ∃ I₀ ∈ t, ∀ I ∈ t, I ≠ I₀ → lexLt (leadExp m I.1) (leadExp m I₀.1) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | insert a t ha ih =>
      intro _ hle
      by_cases ht : t.Nonempty
      · rcases ih ht (fun I hI => hle I (Finset.mem_insert_of_mem hI)) with ⟨b, hb, hmax⟩
        have hne_ab : a ≠ b := fun h => ha (h ▸ hb)
        have hne_exp : leadExp m a.1 ≠ leadExp m b.1 := fun h =>
          hne_ab (Subtype.ext (leadExp_injective m a.2 b.2
            (hle a (Finset.mem_insert_self a t))
            (hle b (Finset.mem_insert_of_mem hb)) h))
        rcases lexLt_total hne_exp with hlt | hgt
        · refine ⟨b, Finset.mem_insert_of_mem hb, fun I hI hIb => ?_⟩
          rcases Finset.mem_insert.mp hI with rfl | hIt
          · exact hlt
          · exact hmax I hIt hIb
        · refine ⟨a, Finset.mem_insert_self a t, fun I hI hIa => ?_⟩
          rcases Finset.mem_insert.mp hI with rfl | hIt
          · exact absurd rfl hIa
          · by_cases hIb : I = b
            · subst hIb; exact hgt
            · exact lexLt_trans (hmax I hIt hIb) hgt
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        exact ⟨a, Finset.mem_singleton_self a, fun I hI hIa =>
          absurd (Finset.mem_singleton.mp hI) hIa⟩
  rcases hex_max_gen s' hs' hex_le with ⟨I₀, hI₀, hmax⟩
  have hact : MvPolynomial.coeff (leadExp m I₀.1)
      (sqPolyAction m (∑ I ∈ s, g I • sqMonomial I.1) (prodX m)) = 0 := by
    rw [hsum, map_zero, LinearMap.zero_apply, MvPolynomial.coeff_zero]
  rw [map_sum, LinearMap.sum_apply, MvPolynomial.coeff_sum] at hact
  have hval : ∑ I ∈ s, MvPolynomial.coeff (leadExp m I₀.1)
      ((sqPolyAction m (g I • sqMonomial I.1)) (prodX m)) = 1 := by
    rw [Finset.sum_eq_single I₀]
    · rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        (sqPolyAction_prodX_lead m I₀.1 I₀.2 (hex_le I₀ hI₀)).1, mul_one]
      have hg0 : g I₀ ≠ 0 := (Finset.mem_filter.mp hI₀).2
      generalize g I₀ = c at hg0 ⊢; fin_cases c
      · exact absurd rfl hg0
      · rfl
    · intro I hI hneI
      by_cases hg0 : g I = 0
      · simp [hg0]
      · have hI' : I ∈ s' := Finset.mem_filter.mpr ⟨hI, hg0⟩
        rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
        have hzero : MvPolynomial.coeff (leadExp m I₀.1)
            (sqPolyAction m (sqMonomial I.1) (prodX m)) = 0 := by
          by_contra hnz
          have hle := ((sqPolyAction_prodX_lead m I.1 I.2 (hex_le I hI')).2 _
            (MvPolynomial.mem_support_iff.mpr hnz)).2
          exact lexLt_irrefl _ (lexLe_trans_lt hle (hmax I hI' hneI))
        rw [hzero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_filter.mp hI₀).1 hnot
  rw [hval] at hact
  exact one_ne_zero hact

/-! ### Part 3: Homogeneous Admissible Basis and Low-Degree Dimensions -/

/-- Admissible sequences of homogeneous degree `d`. -/
abbrev AdmissibleSeqOfDeg (d : ℕ) := { I : List ℕ // IsAdmissible I ∧ I.sum = d }

/-- Homogeneous basis of `𝒜_d = steenrodDeg d` indexed by admissible sequences of degree `d`. -/
noncomputable def admissibleBasis (d : ℕ) :
    Module.Basis (AdmissibleSeqOfDeg d) (ZMod 2) (steenrodDeg d) :=
  Module.Basis.mk
    (v := fun I => ⟨sqMonomial I.1,
      Eq.mp (congrArg (fun k => sqMonomial I.1 ∈ steenrodDeg k) I.2.2)
        (sqMonomial_mem_steenrodDeg I.1)⟩)
    (by
      have hlin := admissibleMonomials_linearIndependent.comp
        (fun I : AdmissibleSeqOfDeg d => (⟨I.1, I.2.1⟩ : AdmissibleSeq))
        (fun I J h => Subtype.ext (congrArg (fun x : AdmissibleSeq => x.1) h))
      rw [linearIndependent_iff'] at hlin ⊢
      intro s g hsum
      apply hlin s g
      have hval := congrArg Subtype.val hsum
      simpa using hval)
    (by
      have hspan : ∀ y, y ∈ steenrodDeg d → ∀ hy : y ∈ steenrodDeg d,
          (⟨y, hy⟩ : steenrodDeg d) ∈ Submodule.span (ZMod 2)
            (Set.range (fun I : AdmissibleSeqOfDeg d =>
              (⟨sqMonomial I.1, Eq.mp (congrArg (fun k => sqMonomial I.1 ∈ steenrodDeg k) I.2.2)
                (sqMonomial_mem_steenrodDeg I.1)⟩ : steenrodDeg d))) := by
        intro y hy
        rw [← admissibleMonomials_span_deg d] at hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          intro hz'
          rcases hz with ⟨J, hJ, hsum, rfl⟩
          exact Submodule.subset_span ⟨⟨J, hJ, hsum⟩, rfl⟩
        | zero => intro _; exact zero_mem _
        | add u v hu hv ihu ihv =>
          intro huv
          have hu' : u ∈ steenrodDeg d := by rwa [← admissibleMonomials_span_deg d]
          have hv' : v ∈ steenrodDeg d := by rwa [← admissibleMonomials_span_deg d]
          exact add_mem (ihu hu') (ihv hv')
        | smul r u hu ihu =>
          intro hru
          have hu' : u ∈ steenrodDeg d := by rwa [← admissibleMonomials_span_deg d]
          exact Submodule.smul_mem _ r (ihu hu')
      intro ⟨x, hx⟩ _
      exact hspan x hx hx)

/-- Structurally recursive generator of all admissible sequences of sum `d` whose head `a`
satisfies `2 * a ≤ bound`, using fuel `fuel ≥ d`. -/
def admissibleAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, d, _ => if d = 0 then [[]] else []
  | _ + 1, 0, _ => [[]]
  | fuel + 1, d + 1, bound =>
    (List.range (min (d + 1) (bound / 2))).flatMap fun k =>
      (admissibleAux fuel (d + 1 - (k + 1)) (k + 1)).map ((k + 1) :: ·)

/-- All admissible sequences of degree `d`. -/
def admissibleList (d : ℕ) : List (List ℕ) := admissibleAux d d (2 * d)

private lemma mem_admissibleAux : ∀ (fuel d bound : ℕ), d ≤ fuel → ∀ (I : List ℕ),
    I ∈ admissibleAux fuel d bound ↔
      IsAdmissible I ∧ I.sum = d ∧ (∀ a ∈ I.head?, 2 * a ≤ bound)
  | 0, d, bound, hle, I => by
    have hd : d = 0 := by omega
    subst hd
    simp only [admissibleAux, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, rfl, by simp⟩
    · rintro ⟨hI, hsum, _⟩
      cases I with
      | nil => rfl
      | cons a L => have := isAdmissible_head_pos hI; simp at hsum; omega
  | fuel + 1, 0, bound, _, I => by
    simp only [admissibleAux, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, rfl, by simp⟩
    · rintro ⟨hI, hsum, _⟩
      cases I with
      | nil => rfl
      | cons a L => have := isAdmissible_head_pos hI; simp at hsum; omega
  | fuel + 1, d + 1, bound, hle, I => by
    simp only [admissibleAux, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨k, hk, L, hL, rfl⟩
      have hsub := (mem_admissibleAux fuel (d + 1 - (k + 1)) (k + 1) (by omega) L).mp hL
      refine ⟨?_, ?_, ?_⟩
      · cases L with
        | nil => exact Nat.succ_pos k
        | cons b L' => exact ⟨hsub.2.2 b (by simp), hsub.1⟩
      · simp only [List.sum_cons, hsub.2.1]; omega
      · intro a ha; simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha; omega
    · rintro ⟨hI, hsum, hbound⟩
      cases I with
      | nil => simp at hsum
      | cons a L =>
        have ha : 0 < a := isAdmissible_head_pos hI
        have hba : 2 * a ≤ bound := hbound a (by simp)
        refine ⟨a - 1, by simp at hsum; omega, L, ?_, by simp [show a - 1 + 1 = a by omega]⟩
        rw [show a - 1 + 1 = a by omega]
        refine (mem_admissibleAux fuel (d + 1 - a) a (by omega) L).mpr ⟨isAdmissible_tail hI, ?_, ?_⟩
        · simp only [List.sum_cons] at hsum; omega
        · intro b hb
          cases L with
          | nil => simp at hb
          | cons c L' => simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb; exact hI.1

private lemma nodup_admissibleAux : ∀ (fuel d bound : ℕ), (admissibleAux fuel d bound).Nodup
  | 0, d, _ => by simp only [admissibleAux]; split_ifs <;> simp
  | _ + 1, 0, _ => by simp [admissibleAux]
  | fuel + 1, d + 1, bound => by
    rw [admissibleAux, List.nodup_flatMap]
    refine ⟨fun k _ => (nodup_admissibleAux fuel (d + 1 - (k + 1)) (k + 1)).map List.cons_injective, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun k₁ _ k₂ _ hne L hL₁ hL₂ => by
      rw [List.mem_map] at hL₁ hL₂
      rcases hL₁ with ⟨_, _, rfl⟩
      rcases hL₂ with ⟨_, _, hcons⟩
      have := List.cons.inj hcons; omega

lemma mem_admissibleList (d : ℕ) (I : List ℕ) :
    I ∈ admissibleList d ↔ IsAdmissible I ∧ I.sum = d := by
  rw [admissibleList, mem_admissibleAux d d (2 * d) le_rfl]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hI, hsum⟩
    refine ⟨hI, hsum, fun a ha => ?_⟩
    cases I with
    | nil => simp at ha
    | cons b L =>
      simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha
      simp only [List.sum_cons] at hsum; omega

noncomputable instance (d : ℕ) : Fintype (AdmissibleSeqOfDeg d) :=
  Fintype.ofList ((admissibleList d).attach.map fun ⟨I, hI⟩ =>
    ⟨I, (mem_admissibleList d I).mp hI⟩)
    (fun ⟨I, hI⟩ => List.mem_map.mpr ⟨⟨I, (mem_admissibleList d I).mpr hI⟩, List.mem_attach _ _, rfl⟩)

theorem card_admissibleSeqOfDeg (d : ℕ) :
    Fintype.card (AdmissibleSeqOfDeg d) = (admissibleList d).length := by
  let f : { I : List ℕ // I ∈ admissibleList d } → AdmissibleSeqOfDeg d :=
    fun x => ⟨x.1, (mem_admissibleList d x.1).mp x.2⟩
  let L := (admissibleList d).attach.map f
  have hnodup : L.Nodup :=
    (nodup_admissibleAux d d (2 * d)).attach.map fun x y h =>
      Subtype.ext (congrArg (fun z : AdmissibleSeqOfDeg d => z.1) h)
  have hcard : Fintype.card (AdmissibleSeqOfDeg d) = L.length := by
    rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnodup]
    refine congrArg Finset.card ?_
    ext ⟨I, hI⟩
    simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
    exact List.mem_map.mpr ⟨⟨I, (mem_admissibleList d I).mpr hI⟩, List.mem_attach _ _, rfl⟩
  simpa [L] using hcard

/-- Exact `𝔽₂`-dimension of `𝒜_d`: the number of admissible sequences of degree `d`. -/
theorem finrank_steenrodDeg (d : ℕ) :
    Module.finrank (ZMod 2) (steenrodDeg d) = (admissibleList d).length := by
  rw [Module.finrank_eq_card_basis (admissibleBasis d), card_admissibleSeqOfDeg]

theorem finrank_steenrodDeg_zero : Module.finrank (ZMod 2) (steenrodDeg 0) = 1 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_one : Module.finrank (ZMod 2) (steenrodDeg 1) = 1 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_two : Module.finrank (ZMod 2) (steenrodDeg 2) = 1 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_three : Module.finrank (ZMod 2) (steenrodDeg 3) = 2 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_four : Module.finrank (ZMod 2) (steenrodDeg 4) = 2 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_five : Module.finrank (ZMod 2) (steenrodDeg 5) = 2 := by
  rw [finrank_steenrodDeg]; rfl
theorem finrank_steenrodDeg_six : Module.finrank (ZMod 2) (steenrodDeg 6) = 3 := by
  rw [finrank_steenrodDeg]; rfl

/-- Sanity check: verified dimensions `dim 𝒜_d` for `d = 0..6`. -/
theorem sanity_steenrod_low_dims :
    Module.finrank (ZMod 2) (steenrodDeg 0) = 1 ∧
    Module.finrank (ZMod 2) (steenrodDeg 1) = 1 ∧
    Module.finrank (ZMod 2) (steenrodDeg 2) = 1 ∧
    Module.finrank (ZMod 2) (steenrodDeg 3) = 2 ∧
    Module.finrank (ZMod 2) (steenrodDeg 4) = 2 ∧
    Module.finrank (ZMod 2) (steenrodDeg 5) = 2 ∧
    Module.finrank (ZMod 2) (steenrodDeg 6) = 3 :=
  ⟨finrank_steenrodDeg_zero, finrank_steenrodDeg_one, finrank_steenrodDeg_two,
   finrank_steenrodDeg_three, finrank_steenrodDeg_four, finrank_steenrodDeg_five,
   finrank_steenrodDeg_six⟩

end SymmetryPhysics.Topology.GeometricBordism
