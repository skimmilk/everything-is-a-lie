/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdmissibleBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Full Mod-2 Steenrod Algebra: Faithfulness and Hopf Algebra Structure

Builds on `SteenrodAlgebraCore`, `SteenrodPolyAction`, `SteenrodAdmissibleSpan`, and
`SteenrodAdmissibleBasis` to establish:

1. **Global Admissible Basis & Faithfulness (`admissibleGlobalBasis`, `sqPolyAction_faithful`):**
   the action of `SteenrodAlgebra` on `{𝔽₂[x₀,…,x_{m-1}]}_{m : ℕ}` is faithful, and every
   homogeneous degree `𝒜_d` is nontrivial (`sqGen_ne_zero`, `finrank_steenrodDeg_pos`).
2. **Hopf Algebra Coproduct (`steenrodCoprod`):** the algebra homomorphism
   `Δ : 𝒜 →ₐ[ZMod 2] 𝒜 ⊗[ZMod 2] 𝒜` sending `Sqⁿ ↦ ∑_{i+j=n} Sqⁱ ⊗ Sqʲ`, verified on all
   Adem relations via faithfulness of the two-block polynomial evaluation and the Cartan formula.
3. **Coassociativity, Cocommutativity, and Counit:** `steenrodCoprod_coassoc`,
   `steenrodCoprod_cocomm`, `steenrodCounit`, `steenrodCounit_left`, `steenrodCounit_right`,
   and grading compatibility.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Global Admissible Basis and Faithfulness -/

/-- Global `𝔽₂`-basis of `SteenrodAlgebra` indexed by all admissible sequences. -/
noncomputable def admissibleGlobalBasis :
    Module.Basis AdmissibleSeq (ZMod 2) SteenrodAlgebra :=
  Module.Basis.mk admissibleMonomials_linearIndependent (by rw [admissibleMonomials_span])

@[simp] lemma admissibleGlobalBasis_apply (I : AdmissibleSeq) :
    admissibleGlobalBasis I = sqMonomial I.1 := by
  simp [admissibleGlobalBasis]

lemma exists_lexMax_finset {α : Type*} {m : ℕ} (s : Finset α) (hs : s.Nonempty)
    (F : α → (Fin m →₀ ℕ)) (hinj : ∀ a ∈ s, ∀ b ∈ s, F a = F b → a = b) :
    ∃ a₀ ∈ s, ∀ a ∈ s, a ≠ a₀ → lexLt (F a) (F a₀) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x t hx ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht (fun a ha b hb h =>
        hinj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) h) with ⟨b, hb, hmax⟩
      have hne_xb : x ≠ b := fun h => hx (h ▸ hb)
      have hne_F : F x ≠ F b := fun h =>
        hne_xb (hinj x (Finset.mem_insert_self x t) b (Finset.mem_insert_of_mem hb) h)
      rcases lexLt_total hne_F with hlt | hgt
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun a ha hab => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact hlt
        · exact hmax a hat hab
      · refine ⟨x, Finset.mem_insert_self x t, fun a ha hax => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact absurd rfl hax
        · by_cases hab : a = b
          · subst hab; exact hgt
          · exact lexLt_trans (hmax a hat hab) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun a ha hax =>
        absurd (Finset.mem_singleton.mp ha) hax⟩

/-- **Faithfulness of the polynomial action:** if `x ∈ 𝒜` annihilates `x₀ ⋯ x_{m-1}` in
`𝔽₂[x₀,…,x_{m-1}]` for all `m`, then `x = 0`. -/
theorem sqPolyAction_faithful (x : SteenrodAlgebra)
    (h : ∀ m : ℕ, sqPolyAction m x (prodX m) = 0) : x = 0 := by
  by_contra hx
  let c := admissibleGlobalBasis.repr x
  have hc_ne : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hc0
    exact hx (admissibleGlobalBasis.repr.injective (by simpa [c] using hc0))
  let m : ℕ := c.support.sup (fun I : AdmissibleSeq => excess I.1)
  have hex_le : ∀ I ∈ c.support, excess I.1 ≤ m := fun I hI =>
    Finset.le_sup (f := fun J : AdmissibleSeq => excess J.1) hI
  rcases exists_lexMax_finset c.support hc_ne (fun I => leadExp m I.1)
    (fun I hI J hJ heq => Subtype.ext (leadExp_injective m I.2 J.2 (hex_le I hI) (hex_le J hJ) heq))
    with ⟨I₀, hI₀, hmax⟩
  have hx_eq : x = ∑ I ∈ c.support, c I • sqMonomial I.1 := by
    have hrep := (admissibleGlobalBasis.linearCombination_repr x).symm
    simpa [c, Finsupp.linearCombination_apply, Finsupp.sum] using hrep
  have hact : MvPolynomial.coeff (leadExp m I₀.1)
      (sqPolyAction m (∑ I ∈ c.support, c I • sqMonomial I.1) (prodX m)) = 0 := by
    rw [← hx_eq, h m, MvPolynomial.coeff_zero]
  rw [map_sum, LinearMap.sum_apply, MvPolynomial.coeff_sum] at hact
  have hval : ∑ I ∈ c.support, MvPolynomial.coeff (leadExp m I₀.1)
      ((sqPolyAction m (c I • sqMonomial I.1)) (prodX m)) = 1 := by
    rw [Finset.sum_eq_single I₀]
    · rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        (sqPolyAction_prodX_lead m I₀.1 I₀.2 (hex_le I₀ hI₀)).1, mul_one]
      have hne0 : c I₀ ≠ 0 := Finsupp.mem_support_iff.mp hI₀
      generalize c I₀ = r at hne0 ⊢; fin_cases r
      · exact absurd rfl hne0
      · rfl
    · intro I hI hneI
      rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
      have h0 : MvPolynomial.coeff (leadExp m I₀.1)
          (sqPolyAction m (sqMonomial I.1) (prodX m)) = 0 := by
        by_contra hnz
        have hle := ((sqPolyAction_prodX_lead m I.1 I.2 (hex_le I hI)).2 _
          (MvPolynomial.mem_support_iff.mpr hnz)).2
        exact lexLt_irrefl _ (lexLe_trans_lt hle (hmax I hI hneI))
      rw [h0, mul_zero]
    · intro hnot; exact absurd hI₀ hnot
  rw [hval] at hact
  exact one_ne_zero hact

theorem sqPolyAction_faithful_end (x : SteenrodAlgebra)
    (h : ∀ m : ℕ, sqPolyAction m x = 0) : x = 0 :=
  sqPolyAction_faithful x fun m => by rw [h m, LinearMap.zero_apply]

/-- Every generator `Sqⁿ` is nonzero in `SteenrodAlgebra`. -/
theorem sqGen_ne_zero (n : ℕ) : sqGen n ≠ 0 := by
  cases n with
  | zero =>
    rw [sqGen_zero]
    have := admissibleGlobalBasis.ne_zero (⟨[], trivial⟩ : AdmissibleSeq)
    simpa using this
  | succ n' =>
    have := admissibleGlobalBasis.ne_zero (⟨[n' + 1], Nat.succ_pos n'⟩ : AdmissibleSeq)
    simpa using this

/-- Every homogeneous component `𝒜_d` has positive dimension (`dim 𝒜_d ≥ 1`). -/
theorem finrank_steenrodDeg_pos (d : ℕ) : 0 < Module.finrank (ZMod 2) (steenrodDeg d) := by
  rw [finrank_steenrodDeg]
  cases d with
  | zero => exact Nat.pos_of_ne_zero (by decide)
  | succ d' =>
    have hmem : [d' + 1] ∈ admissibleList (d' + 1) :=
      (mem_admissibleList (d' + 1) [d' + 1]).mpr ⟨Nat.succ_pos d', by simp⟩
    exact List.length_pos_of_mem hmem

/-! ### Part 2: Two-Block Polynomial Evaluation and Hopf Coproduct -/

private noncomputable def embedLeft (m : ℕ) : PolyMod2 m →ₐ[ZMod 2] PolyMod2 (m + m) :=
  MvPolynomial.rename (Fin.castAdd m)

private noncomputable def embedRight (m : ℕ) : PolyMod2 m →ₐ[ZMod 2] PolyMod2 (m + m) :=
  MvPolynomial.rename (Fin.natAdd m)

private lemma sqPolyOp_rename {m₁ m₂ : ℕ} (σ : Fin m₁ → Fin m₂) (k : ℕ) (f : PolyMod2 m₁) :
    sqPolyOp m₂ k (MvPolynomial.rename σ f) = MvPolynomial.rename σ (sqPolyOp m₁ k f) := by
  have hcomp : (totalSqPoly m₂).comp (MvPolynomial.rename σ) =
      (Polynomial.mapAlgHom (MvPolynomial.rename σ)).comp (totalSqPoly m₁) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [totalSqPoly]
  have hval := AlgHom.congr_fun hcomp f
  simpa [sqPolyOp_apply, Polynomial.coeff_map] using congrArg (fun P => P.coeff k) hval

/-- Concatenation of two exponent vectors `e₁, e₂ : Fin m →₀ ℕ` into `Fin (m + m) →₀ ℕ`. -/
private noncomputable def concatExp {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) : Fin (m + m) →₀ ℕ :=
  e₁.mapDomain (Fin.castAdd m) + e₂.mapDomain (Fin.natAdd m)

private lemma concatExp_castAdd {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) (i : Fin m) :
    concatExp e₁ e₂ (Fin.castAdd m i) = e₁ i := by
  rw [concatExp, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castAdd_injective m m),
    Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega

private lemma concatExp_natAdd {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) (i : Fin m) :
    concatExp e₁ e₂ (Fin.natAdd m i) = e₂ i := by
  rw [concatExp, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.natAdd_injective m m),
    Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega

private lemma embed_mul_monomial {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) :
    embedLeft m (MvPolynomial.monomial e₁ 1) * embedRight m (MvPolynomial.monomial e₂ 1) =
      MvPolynomial.monomial (concatExp e₁ e₂) 1 := by
  simp [embedLeft, embedRight, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, concatExp]

private lemma coeff_concatExp_embed_mul {m : ℕ} (f g : PolyMod2 m) (e₁ e₂ : Fin m →₀ ℕ) :
    MvPolynomial.coeff (concatExp e₁ e₂) (embedLeft m f * embedRight m g) =
      MvPolynomial.coeff e₁ f * MvPolynomial.coeff e₂ g := by
  have hmul : embedLeft m f * embedRight m g =
      ∑ a ∈ f.support, ∑ b ∈ g.support,
        (MvPolynomial.coeff a f * MvPolynomial.coeff b g) •
          MvPolynomial.monomial (concatExp a b) 1 := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show MvPolynomial.monomial a (MvPolynomial.coeff a f) =
        MvPolynomial.coeff a f • MvPolynomial.monomial a 1 by simp [MvPolynomial.smul_monomial],
      show MvPolynomial.monomial b (MvPolynomial.coeff b g) =
        MvPolynomial.coeff b g • MvPolynomial.monomial b 1 by simp [MvPolynomial.smul_monomial],
      map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      embed_mul_monomial]
  rw [hmul, MvPolynomial.coeff_sum]
  have hinj : ∀ a b, concatExp a b = concatExp e₁ e₂ ↔ a = e₁ ∧ b = e₂ := by
    intro a b
    constructor
    · intro h
      refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
      · have := congrArg (fun e => e (Fin.castAdd m i)) h
        rwa [concatExp_castAdd, concatExp_castAdd] at this
      · have := congrArg (fun e => e (Fin.natAdd m i)) h
        rwa [concatExp_natAdd, concatExp_natAdd] at this
    · rintro ⟨rfl, rfl⟩; rfl
  have hinner : ∀ a ∈ f.support, MvPolynomial.coeff (concatExp e₁ e₂)
      (∑ b ∈ g.support, (MvPolynomial.coeff a f * MvPolynomial.coeff b g) •
        MvPolynomial.monomial (concatExp a b) 1) =
      if a = e₁ then MvPolynomial.coeff e₁ f * MvPolynomial.coeff e₂ g else 0 := by
    intro a _
    rw [MvPolynomial.coeff_sum]
    by_cases ha : a = e₁
    · subst ha; rw [if_pos rfl]
      by_cases hb : e₂ ∈ g.support
      · rw [Finset.sum_eq_single e₂]
        · simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        · intro b _ hne
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg (by rw [hinj]; simp [hne]),
            smul_zero]
        · intro hnot; exact absurd hb hnot
      · have h0 : MvPolynomial.coeff e₂ g = 0 := MvPolynomial.notMem_support_iff.mp hb
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun b hb' => ?_
        have hne : b ≠ e₂ := fun h => hb (h ▸ hb')
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg (by rw [hinj]; simp [hne]),
          smul_zero]
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg (by rw [hinj]; simp [ha]),
        smul_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases ha : e₁ ∈ f.support
  · rw [Finset.sum_ite_eq' f.support e₁, if_pos ha]
  · rw [Finset.sum_ite_eq' f.support e₁, if_neg ha, MvPolynomial.notMem_support_iff.mp ha, zero_mul]

/-- Evaluate `z ∈ 𝒜 ⊗ 𝒜` on `(f, g) ∈ PolyMod2 m × PolyMod2 m` inside `PolyMod2 (m + m)`. -/
private noncomputable def evalPair (m : ℕ) (f g : PolyMod2 m) :
    (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] PolyMod2 (m + m) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => embedLeft m (sqPolyAction m a f) * embedRight m (sqPolyAction m b g)
          map_add' := fun b₁ b₂ => by simp [map_add, mul_add]
          map_smul' := fun r b => by simp [map_smul] }
      map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_mul]
      map_smul' := fun r a => by ext b; simp [map_smul] }

private lemma evalPair_tmul (m : ℕ) (f g : PolyMod2 m) (a b : SteenrodAlgebra) :
    evalPair m f g (a ⊗ₜ[ZMod 2] b) =
      embedLeft m (sqPolyAction m a f) * embedRight m (sqPolyAction m b g) := rfl

private lemma concatExp_lexLt {m : ℕ} {a₁ a₂ b₁ b₂ : Fin m →₀ ℕ}
    (h : lexLt a₁ a₂ ∨ (a₁ = a₂ ∧ lexLt b₁ b₂)) :
    lexLt (concatExp a₁ b₁) (concatExp a₂ b₂) := by
  rcases h with ⟨r, heq, hlt⟩ | ⟨rfl, r, heq, hlt⟩
  · refine ⟨Fin.castAdd m r, fun j hj => ?_, by rw [concatExp_castAdd, concatExp_castAdd]; exact hlt⟩
    have hj_lt : j.val < m := lt_trans hj r.isLt
    have hjeq : j = Fin.castAdd m ⟨j.val, hj_lt⟩ := Fin.ext rfl
    rw [hjeq, concatExp_castAdd, concatExp_castAdd]
    exact heq ⟨j.val, hj_lt⟩ hj
  · refine ⟨Fin.natAdd m r, fun j hj => ?_, by rw [concatExp_natAdd, concatExp_natAdd]; exact hlt⟩
    by_cases hjm : j.val < m
    · have hjeq : j = Fin.castAdd m ⟨j.val, hjm⟩ := Fin.ext rfl
      rw [hjeq, concatExp_castAdd, concatExp_castAdd]
    · push Not at hjm
      have hjeq : j = Fin.natAdd m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjeq, concatExp_natAdd, concatExp_natAdd]
      exact heq ⟨j.val - m, by omega⟩ (by show j.val - m < r.val; have : j.val < m + r.val := hj; omega)

private lemma evalPair_faithful (z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra)
    (h : ∀ m : ℕ, evalPair m (prodX m) (prodX m) z = 0) : z = 0 := by
  by_contra hz
  let B2 := admissibleGlobalBasis.tensorProduct admissibleGlobalBasis
  let c := B2.repr z
  have hc_ne : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hc0; exact hz (B2.repr.injective (by simpa [c] using hc0))
  let m : ℕ := c.support.sup (fun p : AdmissibleSeq × AdmissibleSeq =>
    max (excess p.1.1) (excess p.2.1))
  have hex_le : ∀ p ∈ c.support, excess p.1.1 ≤ m ∧ excess p.2.1 ≤ m := fun p hp => by
    have hle : max (excess p.1.1) (excess p.2.1) ≤ m :=
      Finset.le_sup (f := fun q : AdmissibleSeq × AdmissibleSeq =>
        max (excess q.1.1) (excess q.2.1)) hp
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
  let F : AdmissibleSeq × AdmissibleSeq → (Fin (m + m) →₀ ℕ) :=
    fun p => concatExp (leadExp m p.1.1) (leadExp m p.2.1)
  have hFinj : ∀ p ∈ c.support, ∀ q ∈ c.support, F p = F q → p = q := by
    intro p hp q hq heq
    have h1 : leadExp m p.1.1 = leadExp m q.1.1 := Finsupp.ext fun i => by
      have h := congrArg (fun e => e (Fin.castAdd m i)) heq
      dsimp only [F] at h; rwa [concatExp_castAdd, concatExp_castAdd] at h
    have h2 : leadExp m p.2.1 = leadExp m q.2.1 := Finsupp.ext fun i => by
      have h := congrArg (fun e => e (Fin.natAdd m i)) heq
      dsimp only [F] at h; rwa [concatExp_natAdd, concatExp_natAdd] at h
    exact Prod.ext
      (Subtype.ext (leadExp_injective m p.1.2 q.1.2 (hex_le p hp).1 (hex_le q hq).1 h1))
      (Subtype.ext (leadExp_injective m p.2.2 q.2.2 (hex_le p hp).2 (hex_le q hq).2 h2))
  rcases exists_lexMax_finset c.support hc_ne F hFinj with ⟨p₀, hp₀, hmax⟩
  have hz_eq : z = ∑ p ∈ c.support, c p • (sqMonomial p.1.1 ⊗ₜ[ZMod 2] sqMonomial p.2.1) := by
    have hrep := (B2.linearCombination_repr z).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
    rw [hrep]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨I, J⟩
    simp [c, B2, Module.Basis.tensorProduct_apply]
  have hact : MvPolynomial.coeff (F p₀)
      (evalPair m (prodX m) (prodX m)
        (∑ p ∈ c.support, c p • (sqMonomial p.1.1 ⊗ₜ[ZMod 2] sqMonomial p.2.1))) = 0 := by
    rw [← hz_eq, h m, MvPolynomial.coeff_zero]
  rw [map_sum, MvPolynomial.coeff_sum] at hact
  have hval : ∑ p ∈ c.support, MvPolynomial.coeff (F p₀)
      (evalPair m (prodX m) (prodX m)
        (c p • (sqMonomial p.1.1 ⊗ₜ[ZMod 2] sqMonomial p.2.1))) = 1 := by
    rw [Finset.sum_eq_single p₀]
    · rw [map_smul, evalPair_tmul, MvPolynomial.coeff_smul, smul_eq_mul,
        coeff_concatExp_embed_mul,
        (sqPolyAction_prodX_lead m p₀.1.1 p₀.1.2 (hex_le p₀ hp₀).1).1,
        (sqPolyAction_prodX_lead m p₀.2.1 p₀.2.2 (hex_le p₀ hp₀).2).1, mul_one, mul_one]
      have hne0 : c p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
      generalize c p₀ = r at hne0 ⊢; fin_cases r
      · exact absurd rfl hne0
      · rfl
    · intro p hp hnep
      rw [map_smul, evalPair_tmul, MvPolynomial.coeff_smul, smul_eq_mul,
        coeff_concatExp_embed_mul]
      have h0 : MvPolynomial.coeff (leadExp m p₀.1.1) (sqPolyAction m (sqMonomial p.1.1) (prodX m)) *
          MvPolynomial.coeff (leadExp m p₀.2.1) (sqPolyAction m (sqMonomial p.2.1) (prodX m)) = 0 := by
        by_contra hnz
        have hle1 := ((sqPolyAction_prodX_lead m p.1.1 p.1.2 (hex_le p hp).1).2 _
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))).2
        have hle2 := ((sqPolyAction_prodX_lead m p.2.1 p.2.2 (hex_le p hp).2).2 _
          (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz))).2
        have hleF : lexLe (F p₀) (F p) := by
          rcases hle1 with heq1 | hlt1
          · rcases hle2 with heq2 | hlt2
            · exact Or.inl (by simp [F, heq1, heq2])
            · exact Or.inr (concatExp_lexLt (Or.inr ⟨heq1, hlt2⟩))
          · exact Or.inr (concatExp_lexLt (Or.inl hlt1))
        exact lexLt_irrefl _ (lexLe_trans_lt hleF (hmax p hp hnep))
      rw [h0, mul_zero]
    · intro hnot; exact absurd hp₀ hnot
  rw [hval] at hact
  exact one_ne_zero hact

/-- Free-algebra lift of the Cartan coproduct `Sqⁿ ↦ ∑_{i+j=n} Sqⁱ ⊗ Sqʲ`. -/
private noncomputable def freeCoprod :
    FreeSteenrod →ₐ[ZMod 2] (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) :=
  FreeAlgebra.lift (ZMod 2) fun n =>
    ∑ p ∈ Finset.antidiagonal n, sqGen p.1 ⊗ₜ[ZMod 2] sqGen p.2

private lemma evalPair_freeCoprod (m : ℕ) (w : FreeSteenrod) :
    ∀ (f g : PolyMod2 m),
      evalPair m f g (freeCoprod w) =
        sqPolyAction (m + m) (steenrodMk w) (embedLeft m f * embedRight m g) := by
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro f g
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
      Algebra.TensorProduct.one_def, evalPair_tmul, map_one, map_one, Module.End.one_apply,
      Module.End.one_apply, Module.End.one_apply]
  | grade1 n =>
    intro f g
    rw [freeCoprod, FreeAlgebra.lift_ι_apply, map_sum,
      show steenrodMk (FreeAlgebra.ι (ZMod 2) n) = sqGen n from rfl, sqPolyAction_sqGen, sqPolyOp_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [evalPair_tmul, sqPolyAction_sqGen, sqPolyAction_sqGen,
      embedLeft, embedRight, sqPolyOp_rename, sqPolyOp_rename]
  | add w₁ w₂ ih₁ ih₂ =>
    intro f g
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | mul w₁ w₂ ih₁ ih₂ =>
    intro f g
    rw [map_mul freeCoprod, map_mul steenrodMk, map_mul (sqPolyAction (m + m)),
      Module.End.mul_apply, ← ih₂ f g]
    have hmul_eval : ∀ z₁ z₂ : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        (∀ f' g', evalPair m f' g' z₁ =
          sqPolyAction (m + m) (steenrodMk w₁) (embedLeft m f' * embedRight m g')) →
        evalPair m f g (z₁ * z₂) =
          sqPolyAction (m + m) (steenrodMk w₁) (evalPair m f g z₂) := by
      intro z₁ z₂ hz₁
      induction z₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have hstep : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
            evalPair m f g (z * (a ⊗ₜ[ZMod 2] b)) =
              evalPair m (sqPolyAction m a f) (sqPolyAction m b g) z := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul x y =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, evalPair_tmul, evalPair_tmul,
              map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
          | add u v ihu ihv => rw [add_mul, map_add, map_add, ihu, ihv]
        rw [hstep z₁, hz₁, evalPair_tmul]
      | add u v ihu ihv => rw [mul_add, map_add, map_add, map_add, ihu, ihv]
    exact hmul_eval (freeCoprod w₁) (freeCoprod w₂) ih₁

/-- **Hopf Algebra Coproduct** `Δ : 𝒜 →ₐ[ZMod 2] 𝒜 ⊗[ZMod 2] 𝒜` sending
`Sqⁿ ↦ ∑_{i+j=n} Sqⁱ ⊗ Sqʲ`, verified on all Adem relations via faithfulness. -/
noncomputable def steenrodCoprod :
    SteenrodAlgebra →ₐ[ZMod 2] (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) :=
  steenrodLift (fun n => ∑ p ∈ Finset.antidiagonal n, sqGen p.1 ⊗ₜ[ZMod 2] sqGen p.2)
    (by simp [sqGen_zero]; rfl)
    (fun a b ha hab => by
      have hsub : freeCoprod (freeSq a * freeSq b) - freeCoprod (ademRHS a b) = 0 := by
        apply evalPair_faithful
        intro m
        rw [map_sub, evalPair_freeCoprod, evalPair_freeCoprod]
        have hrel : steenrodMk (freeSq a * freeSq b) = steenrodMk (ademRHS a b) :=
          RingQuot.mkAlgHom_rel (ZMod 2) (SteenrodRel.adem a b ha hab)
        rw [hrel, sub_self]
      have heq := sub_eq_zero.mp hsub
      simpa [freeCoprod, freeSq, ademRHS, map_mul, map_sum, map_smul] using heq)

@[simp] theorem steenrodCoprod_sqGen (n : ℕ) :
    steenrodCoprod (sqGen n) = ∑ p ∈ Finset.antidiagonal n, sqGen p.1 ⊗ₜ[ZMod 2] sqGen p.2 :=
  steenrodLift_sqGen _ _ _ n

/-- Coassociativity of the Steenrod coproduct `Δ`. -/
theorem steenrodCoprod_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        SteenrodAlgebra SteenrodAlgebra SteenrodAlgebra).toAlgHom.comp
      ((Algebra.TensorProduct.map steenrodCoprod (AlgHom.id (ZMod 2) SteenrodAlgebra)).comp
        steenrodCoprod) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) SteenrodAlgebra) steenrodCoprod).comp
      steenrodCoprod := by
  apply steenrod_algHom_ext
  intro n
  simp only [AlgHom.comp_apply, steenrodCoprod_sqGen, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  have hassoc : ∀ a b c : SteenrodAlgebra,
      (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
          SteenrodAlgebra SteenrodAlgebra SteenrodAlgebra).toAlgHom
        ((a ⊗ₜ[ZMod 2] b) ⊗ₜ[ZMod 2] c) = a ⊗ₜ[ZMod 2] (b ⊗ₜ[ZMod 2] c) := fun _ _ _ => rfl
  simp_rw [hassoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a₁, c₁⟩, ⟨i₁, j₁⟩⟩ hx₁ ⟨⟨a₂, c₂⟩, ⟨i₂, j₂⟩⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩
    have : a₁ = a₂ := by omega
    subst this; rfl
  · rintro ⟨⟨i, r⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(i + j, k), (i, j)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]; exact ⟨by omega, trivial⟩
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, true_and, and_true]; omega
  · intro _ _; rfl

/-- Cocommutativity of the Steenrod coproduct `Δ`. -/
theorem steenrodCoprod_cocomm :
    (Algebra.TensorProduct.comm (ZMod 2) SteenrodAlgebra SteenrodAlgebra).toAlgHom.comp
      steenrodCoprod = steenrodCoprod := by
  apply steenrod_algHom_ext
  intro n
  simp only [AlgHom.comp_apply, steenrodCoprod_sqGen, map_sum]
  have hcomm : ∀ a b : SteenrodAlgebra,
      (Algebra.TensorProduct.comm (ZMod 2) SteenrodAlgebra SteenrodAlgebra).toAlgHom
        (a ⊗ₜ[ZMod 2] b) = b ⊗ₜ[ZMod 2] a := fun _ _ => rfl
  simp_rw [hcomm]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]

/-! ### Part 3: Counit and Grading Compatibility -/

/-- Augmentation / counit `ε : 𝒜 →ₐ[ZMod 2] 𝔽₂` sending `Sq⁰ ↦ 1` and `Sqⁿ ↦ 0` (`n ≥ 1`). -/
def steenrodCounit : SteenrodAlgebra →ₐ[ZMod 2] ZMod 2 :=
  steenrodLift (fun n => if n = 0 then 1 else 0) rfl fun a b ha hab => by
    rw [if_neg (by omega), zero_mul]
    symm
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [if_neg (by omega), zero_mul, smul_zero]

@[simp] theorem steenrodCounit_sqGen (n : ℕ) :
    steenrodCounit (sqGen n) = if n = 0 then 1 else 0 :=
  steenrodLift_sqGen _ _ _ n

theorem steenrodCounit_left :
    (Algebra.TensorProduct.lid (ZMod 2) SteenrodAlgebra).toAlgHom.comp
      ((Algebra.TensorProduct.map steenrodCounit (AlgHom.id (ZMod 2) SteenrodAlgebra)).comp
        steenrodCoprod) = AlgHom.id (ZMod 2) SteenrodAlgebra := by
  apply steenrod_algHom_ext; intro n
  simp only [AlgHom.comp_apply, steenrodCoprod_sqGen, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, steenrodCounit_sqGen]
  have hlid : ∀ (r : ZMod 2) (a : SteenrodAlgebra),
      (Algebra.TensorProduct.lid (ZMod 2) SteenrodAlgebra).toAlgHom (r ⊗ₜ[ZMod 2] a) = r • a := fun _ _ => rfl
  simp_rw [hlid]
  rw [Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hp hne; rw [Finset.mem_antidiagonal] at hp
    simp [show i ≠ 0 from fun h => hne (Prod.ext h (by omega))]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

theorem steenrodCounit_right :
    (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) SteenrodAlgebra).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) SteenrodAlgebra) steenrodCounit).comp
        steenrodCoprod) = AlgHom.id (ZMod 2) SteenrodAlgebra := by
  apply steenrod_algHom_ext; intro n
  simp only [AlgHom.comp_apply, steenrodCoprod_sqGen, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, steenrodCounit_sqGen]
  have hrid : ∀ (a : SteenrodAlgebra) (r : ZMod 2),
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) SteenrodAlgebra).toAlgHom (a ⊗ₜ[ZMod 2] r) = r • a := fun _ _ => rfl
  simp_rw [hrid]
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hp hne; rw [Finset.mem_antidiagonal] at hp
    simp [show j ≠ 0 from fun h => hne (Prod.ext (by omega) h)]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot

theorem steenrodCounit_of_mem_steenrodDeg_pos {d : ℕ} (hd : 0 < d) {x : SteenrodAlgebra}
    (hx : x ∈ steenrodDeg d) : steenrodCounit x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨I, rfl, rfl⟩
    induction I with
    | nil => simp at hd
    | cons a L ih =>
      rw [sqMonomial_cons, map_mul, steenrodCounit_sqGen]
      by_cases ha : a = 0
      · subst ha; simp only [List.sum_cons, zero_add] at hd
        rw [if_pos rfl, one_mul, ih hd]
      · rw [if_neg ha, zero_mul]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [map_smul, ih, smul_zero]

lemma degProj_zero_eq_counit (y : SteenrodAlgebra) :
    degProj 0 y = steenrodCounit y • (1 : SteenrodAlgebra) := by
  have hy : y ∈ ⨆ d : ℕ, steenrodDeg d := by rw [iSup_steenrodDeg_eq_top]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem d u hu =>
    cases d with
    | zero =>
      rw [← admissibleMonomials_span_deg 0] at hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨J, hJ, hsum, rfl⟩
        cases J with
        | nil => simp [degProj_of_mem_steenrodDeg one_mem_steenrodDeg]
        | cons a L => have := isAdmissible_head_pos hJ; simp at hsum; omega
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, add_smul, ih₁, ih₂]
      | smul _ _ _ ih => rw [map_smul, map_smul, smul_eq_mul, mul_smul, ih]
    | succ d' =>
      rw [degProj_of_mem_steenrodDeg hu, if_neg (Nat.succ_ne_zero d'),
        steenrodCounit_of_mem_steenrodDeg_pos (Nat.succ_pos d') hu, zero_smul]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, add_smul, ih₁, ih₂]

/-- Degree `(d, 0)` projection of `Δ(x)` for `x ∈ 𝒜_d` equals `x ⊗ 1`. -/
theorem coprod_proj_top_zero {d : ℕ} {x : SteenrodAlgebra} (hx : x ∈ steenrodDeg d) :
    TensorProduct.map (degProj d) (degProj 0) (steenrodCoprod x) = x ⊗ₜ[ZMod 2] 1 := by
  have hmid : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
      TensorProduct.map LinearMap.id (degProj 0) z =
        ((Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) SteenrodAlgebra).toAlgHom
          (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) SteenrodAlgebra) steenrodCounit z)) ⊗ₜ[ZMod 2] 1 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, degProj_zero_eq_counit,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change a ⊗ₜ[ZMod 2] (steenrodCounit b • (1 : SteenrodAlgebra)) =
        (steenrodCounit b • a) ⊗ₜ[ZMod 2] 1
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add u v ihu ihv => rw [map_add, map_add, map_add, TensorProduct.add_tmul, ihu, ihv]
  have hstep : TensorProduct.map LinearMap.id (degProj 0) (steenrodCoprod x) = x ⊗ₜ[ZMod 2] 1 := by
    rw [hmid (steenrodCoprod x)]
    have hr := AlgHom.congr_fun steenrodCounit_right x
    simpa [AlgHom.comp_apply] using congrArg (fun a => a ⊗ₜ[ZMod 2] (1 : SteenrodAlgebra)) hr
  have hcomp : TensorProduct.map (degProj d) (degProj 0) (steenrodCoprod x) =
      TensorProduct.map (degProj d) LinearMap.id
        (TensorProduct.map LinearMap.id (degProj 0) (steenrodCoprod x)) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hcomp, hstep, TensorProduct.map_tmul, LinearMap.id_apply, degProj_of_mem_steenrodDeg hx,
    if_pos rfl]

/-- Sanity check: `Δ(Sq¹) = Sq¹ ⊗ 1 + 1 ⊗ Sq¹`, `Δ(Sq²) = Sq² ⊗ 1 + Sq¹ ⊗ Sq¹ + 1 ⊗ Sq²`,
and `Sqⁿ ≠ 0` for all `n`. -/
theorem sanity_steenrod_coprod_low :
    steenrodCoprod (sqGen 1) = sqGen 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] sqGen 1 ∧
    steenrodCoprod (sqGen 2) =
      sqGen 2 ⊗ₜ[ZMod 2] 1 + sqGen 1 ⊗ₜ[ZMod 2] sqGen 1 + 1 ⊗ₜ[ZMod 2] sqGen 2 := by
  constructor
  · rw [steenrodCoprod_sqGen, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, sqGen_zero, add_comm]
  · rw [steenrodCoprod_sqGen, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, sqGen_zero]
    abel

end SymmetryPhysics.Topology.GeometricBordism
