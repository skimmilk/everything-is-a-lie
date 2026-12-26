/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Monomial Symmetric Polynomials `m_I` and Characteristic Polynomials `s_I` over `𝔽₂`

Develops the pure symmetric-polynomial algebra over `ZMod 2` needed for Thom's symmetric
characteristic numbers:

1. **Monomial symmetric polynomials:** `nzExps`, `expFinset`, `monomialSymm σ I`,
   `monomialSymm_zero`, `monomialSymm_singleton`, `monomialSymm_isSymmetric`,
   `multisetSplits`, `monomialSymm_sum`, and `esymm_sum`.
2. **Fundamental-theorem expression `sPoly d I`:**
   - `sPoly d I : MvPolynomial (Fin d) (ZMod 2)` via `MvPolynomial.esymmAlgEquiv`,
   - `sPoly_esymm`, `sPoly_zero`, and `sPoly_weightedHomog`,
   - `sPoly_esymm_any` (stabilization to any finite variable set `σ` when `I.sum ≤ d ∨ card σ ≤ d`),
   - `sPoly_aeval_roots` (evaluation on any root family `t : σ → R` in any `ZMod 2`-algebra `R`),
   - `sPoly_prod_identity` (multiplicative splitting of `sPoly (d₁ + d₂) I` under Whitney sums).
-/

noncomputable section

open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SymmetricChar

/-! ### 1. Monomial Symmetric Polynomials and Splitting Identities -/

/-- Multiset of nonzero exponents of a finitely supported exponent vector `f : σ →₀ ℕ`. -/
def nzExps {σ : Type*} (f : σ →₀ ℕ) : Multiset ℕ := f.support.val.map f

lemma nzExps_sum {σ : Type*} (f : σ →₀ ℕ) : (nzExps f).sum = f.sum (fun _ k => k) := by
  rw [nzExps, Finsupp.sum, Finset.sum_eq_multiset_sum]

lemma nzExps_le_sum {σ : Type*} (f : σ →₀ ℕ) (a : σ) : f a ≤ (nzExps f).sum := by
  by_cases ha : f a = 0
  · rw [ha]; exact Nat.zero_le _
  · exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨a, Finsupp.mem_support_iff.mpr ha, rfl⟩)

/-- Finite set of all exponent vectors `f : σ →₀ ℕ` whose multiset of nonzero exponents is `I`. -/
def expFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (I : Multiset ℕ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : σ => Finset.range (I.sum + 1))).image
    Finsupp.equivFunOnFinite.symm).filter (fun f => nzExps f = I)

lemma mem_expFinset {σ : Type*} [Fintype σ] [DecidableEq σ] (I : Multiset ℕ) (f : σ →₀ ℕ) :
    f ∈ expFinset σ I ↔ nzExps f = I := by
  simp only [expFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hI; refine ⟨fun a => f a, fun a => ?_, by ext a; rfl⟩
  have := nzExps_le_sum f a; rw [hI] at this; dsimp only; omega

/-- Monomial symmetric polynomial `m_I ∈ MvPolynomial σ (ZMod 2)`. -/
def monomialSymm (σ : Type*) [Fintype σ] [DecidableEq σ] (I : Multiset ℕ) :
    MvPolynomial σ (ZMod 2) :=
  ∑ f ∈ expFinset σ I, MvPolynomial.monomial f 1

lemma coeff_monomialSymm {σ : Type*} [Fintype σ] [DecidableEq σ] (I : Multiset ℕ) (f : σ →₀ ℕ) :
    MvPolynomial.coeff f (monomialSymm σ I) = if nzExps f = I then 1 else 0 := by
  rw [monomialSymm, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  by_cases h : nzExps f = I
  · rw [if_pos h, Finset.sum_eq_single f (fun _ _ hgf => if_neg hgf)
      (fun hnot => absurd ((mem_expFinset I f).mpr h) hnot), if_pos rfl]
  · rw [if_neg h, Finset.sum_eq_zero fun g hg => if_neg (fun (hgf : g = f) => h (hgf ▸ (mem_expFinset I g).mp hg))]

lemma monomialSymm_zero (σ : Type*) [Fintype σ] [DecidableEq σ] : monomialSymm σ 0 = 1 := by
  ext f; rw [coeff_monomialSymm, MvPolynomial.coeff_one]
  have hiff : nzExps f = 0 ↔ f = 0 :=
    ⟨fun h => by ext a; by_contra ha
                 exact Multiset.notMem_zero (f a) (h ▸ Multiset.mem_map.mpr ⟨a, Finsupp.mem_support_iff.mpr ha, rfl⟩),
     fun h => h ▸ rfl⟩
  by_cases hf : f = 0
  · rw [if_pos (hiff.mpr hf), if_pos hf.symm]
  · rw [if_neg (mt hiff.mp hf), if_neg (Ne.symm hf)]

lemma monomialSymm_singleton (σ : Type*) [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 0 < k) :
    monomialSymm σ {k} = ∑ a : σ, MvPolynomial.X a ^ k := by
  ext f; rw [coeff_monomialSymm, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have hiff : nzExps f = {k} ↔ ∃ a : σ, Finsupp.single a k = f := by
    constructor
    · intro h
      rcases Multiset.mem_map.mp (h ▸ Multiset.mem_singleton_self k) with ⟨a, ha, hfa⟩
      rcases Finset.card_eq_one.mp (by simpa [nzExps] using congrArg Multiset.card h) with ⟨c, hc⟩
      have hac : a = c := Finset.mem_singleton.mp (hc ▸ ha); subst hac
      refine ⟨a, by ext b; by_cases hba : b = a
                    · subst hba; rw [Finsupp.single_eq_same, hfa]
                    · rw [Finsupp.single_eq_of_ne hba]
                      exact (Finsupp.notMem_support_iff.mp (by rw [hc, Finset.mem_singleton]; exact hba)).symm⟩
    · rintro ⟨a, rfl⟩; rw [nzExps, Finsupp.support_single a hk.ne']; simp
  by_cases hf : ∃ a : σ, Finsupp.single a k = f
  · obtain ⟨a, rfl⟩ := hf
    rw [if_pos (hiff.mpr ⟨a, rfl⟩), Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba
      (by have := congrArg (fun u : σ →₀ ℕ => u b) h; simp [hk.ne', Ne.symm hba] at this))
      (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
  · rw [if_neg (mt hiff.mp hf), Finset.sum_eq_zero fun a _ => if_neg fun h => hf ⟨a, h⟩]

private lemma nzExps_mapDomain_equiv {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (f : σ →₀ ℕ) : nzExps (f.mapDomain e) = nzExps f := by
  have hval : ∀ b, (f.mapDomain e) b = f (e.symm b) := fun b => by
    conv_lhs => rw [← e.apply_symm_apply b]
    exact Finsupp.mapDomain_apply e.injective f (e.symm b)
  have hsupp : (f.mapDomain e).support = f.support.map e.toEmbedding := by
    ext b; simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.coe_toEmbedding, hval]
    exact ⟨fun h => ⟨e.symm b, h, e.apply_symm_apply b⟩, fun ⟨a, ha, hab⟩ => by subst hab; simpa using ha⟩
  rw [nzExps, nzExps, hsupp, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => Finsupp.mapDomain_apply e.injective f a

lemma monomialSymm_isSymmetric (σ : Type*) [Fintype σ] [DecidableEq σ] (I : Multiset ℕ) :
    (monomialSymm σ I).IsSymmetric := fun e => by
  rw [monomialSymm, map_sum]
  refine Finset.sum_bij' (fun f _ => f.mapDomain e) (fun g _ => g.mapDomain e.symm)
    (fun f hf => (mem_expFinset I _).mpr ((nzExps_mapDomain_equiv e f).trans ((mem_expFinset I f).mp hf)))
    (fun g hg => (mem_expFinset I _).mpr ((nzExps_mapDomain_equiv e.symm g).trans ((mem_expFinset I g).mp hg)))
    (fun f _ => by rw [← Finsupp.mapDomain_comp]; simp)
    (fun g _ => by rw [← Finsupp.mapDomain_comp]; simp)
    (fun f _ => MvPolynomial.rename_monomial e f 1)

/-- Finite set of all ordered multiset splittings `(J, K)` with `J + K = I`. -/
def multisetSplits (I : Multiset ℕ) : Finset (Multiset ℕ × Multiset ℕ) :=
  I.powerset.toFinset.image (fun J => (J, I - J))

lemma mem_multisetSplits (I : Multiset ℕ) (p : Multiset ℕ × Multiset ℕ) :
    p ∈ multisetSplits I ↔ p.1 + p.2 = I := by
  rcases p with ⟨J, K⟩
  simp only [multisetSplits, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset, Prod.mk.injEq]
  exact ⟨fun ⟨A, hA, h1, h2⟩ => by rw [← h1, ← h2]; exact add_tsub_cancel_of_le hA,
    fun h => ⟨J, h ▸ Multiset.le_add_right J K, rfl, by rw [← h, add_tsub_cancel_left]⟩⟩

private lemma nzExps_sum_split {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] (f : (σ ⊕ τ) →₀ ℕ) :
    nzExps f = nzExps (f.comapDomain Sum.inl Sum.inl_injective.injOn) +
      nzExps (f.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  let f₁ := f.comapDomain Sum.inl Sum.inl_injective.injOn
  let f₂ := f.comapDomain Sum.inr Sum.inr_injective.injOn
  have hdisj : Disjoint (f₁.support.map ⟨Sum.inl, Sum.inl_injective⟩) (f₂.support.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, h1⟩; rcases Finset.mem_map.mp hx₂ with ⟨_, _, h2⟩
      dsimp at h1 h2; have := h1.trans h2.symm; cases this
  have hsupp : f.support = (f₁.support.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      (f₂.support.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    rw [Finset.disjUnion_eq_union]
    ext x; rcases x with a | b <;> simp [f₁, f₂, Finsupp.mem_support_iff]
  calc nzExps f = ((f₁.support.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
          (f₂.support.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj).val.map f := congrArg (fun s : Finset (σ ⊕ τ) => s.val.map f) hsupp
    _ = nzExps f₁ + nzExps f₂ := by
        rw [Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]; rfl

/-- Splitting identity for monomial symmetric polynomials on `σ ⊕ τ`. -/
theorem monomialSymm_sum (σ τ : Type*) [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (I : Multiset ℕ) :
    monomialSymm (σ ⊕ τ) I =
      ∑ p ∈ multisetSplits I,
        MvPolynomial.rename Sum.inl (monomialSymm σ p.1) * MvPolynomial.rename Sum.inr (monomialSymm τ p.2) := by
  ext f; rw [coeff_monomialSymm, MvPolynomial.coeff_sum]
  let f₁ := f.comapDomain Sum.inl Sum.inl_injective.injOn
  let f₂ := f.comapDomain Sum.inr Sum.inr_injective.injOn
  have hnotL : ∀ (g₂ : τ →₀ ℕ) (a : σ), (g₂.mapDomain Sum.inr) (Sum.inl a) = 0 := fun g₂ a =>
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
  have hnotR : ∀ (g₁ : σ →₀ ℕ) (b : τ), (g₁.mapDomain Sum.inl) (Sum.inr b) = 0 := fun g₁ b =>
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
  have hf_eq : f = f₁.mapDomain Sum.inl + f₂.mapDomain Sum.inr := by
    ext x; rcases x with a | b <;> simp [f₁, f₂, Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inr_injective, hnotL, hnotR]
  have hcoeff_prod : ∀ (J K : Multiset ℕ),
      MvPolynomial.coeff f (MvPolynomial.rename Sum.inl (monomialSymm σ J) * MvPolynomial.rename Sum.inr (monomialSymm τ K)) =
      if nzExps f₁ = J ∧ nzExps f₂ = K then 1 else 0 := fun J K => by
    rw [monomialSymm, monomialSymm, map_sum, map_sum, Finset.sum_mul_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    have hinj : ∀ (g₁ : σ →₀ ℕ) (g₂ : τ →₀ ℕ), g₁.mapDomain Sum.inl + g₂.mapDomain Sum.inr = f ↔ g₁ = f₁ ∧ g₂ = f₂ := fun g₁ g₂ =>
      ⟨fun h => ⟨by ext a; simpa [f₁, Finsupp.mapDomain_apply Sum.inl_injective, hnotL] using congrArg (fun u : (σ ⊕ τ) →₀ ℕ => u (Sum.inl a)) h,
          by ext b; simpa [f₂, Finsupp.mapDomain_apply Sum.inr_injective, hnotR] using congrArg (fun u : (σ ⊕ τ) →₀ ℕ => u (Sum.inr b)) h⟩,
        fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hf_eq.symm⟩
    simp_rw [hinj]
    by_cases h1 : nzExps f₁ = J
    · by_cases h2 : nzExps f₂ = K
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single f₁
          (fun _ _ hg₁ => Finset.sum_eq_zero fun _ _ => if_neg (fun (h : _ ∧ _) => hg₁ h.1))
          (fun hnot => absurd ((mem_expFinset J f₁).mpr h1) hnot),
          Finset.sum_eq_single f₂ (fun _ _ hg₂ => if_neg (fun (h : _ ∧ _) => hg₂ h.2))
          (fun hnot => absurd ((mem_expFinset K f₂).mpr h2) hnot), if_pos ⟨rfl, rfl⟩]
      · rw [if_neg (fun h => h2 h.2), Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun g₂ hg₂ =>
          if_neg (fun h => h2 (by rw [← h.2]; exact (mem_expFinset K g₂).mp hg₂))]
    · rw [if_neg (fun h => h1 h.1), Finset.sum_eq_zero fun g₁ hg₁ => Finset.sum_eq_zero fun _ _ =>
        if_neg (fun h => h1 (by rw [← h.1]; exact (mem_expFinset J g₁).mp hg₁))]
  simp_rw [hcoeff_prod]
  by_cases h : nzExps f = I
  · have hmem : (nzExps f₁, nzExps f₂) ∈ multisetSplits I := (mem_multisetSplits I _).mpr ((nzExps_sum_split f).symm.trans h)
    rw [if_pos h, Finset.sum_eq_single (nzExps f₁, nzExps f₂)
      (fun _ _ hp => if_neg fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)) (fun hn => absurd hmem hn), if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, Finset.sum_eq_zero fun p hp => if_neg fun ⟨h1, h2⟩ =>
      h ((nzExps_sum_split f).trans (by rw [h1, h2]; exact (mem_multisetSplits I p).mp hp))]

private lemma esymm_eq_monomialSymm (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) :
    MvPolynomial.esymm α (ZMod 2) r = monomialSymm α (Multiset.replicate r 1) := by
  rw [MvPolynomial.esymm_eq_sum_monomial, monomialSymm]
  refine Finset.sum_bij' (fun s _ => ∑ a ∈ s, Finsupp.single a 1) (fun f _ => f.support)
    (fun s hs => ?_) (fun f hf => ?_) (fun s _ => ?_) (fun f hf => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_powersetCard] at hs; rw [mem_expFinset, nzExps]
    have hsupp : (∑ a ∈ s, Finsupp.single a (1 : ℕ)).support = s := by
      ext x; simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hval : ∀ x ∈ s, (∑ a ∈ s, Finsupp.single a (1 : ℕ)) x = 1 := fun x hx => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x (fun a _ hax => Finsupp.single_eq_of_ne (Ne.symm hax))
        (fun h => absurd hx h), Finsupp.single_eq_same]
    rw [hsupp, Multiset.map_congr rfl (fun x hx => hval x hx), Multiset.map_const', ← Finset.card_def, hs.2]
  · rw [mem_expFinset] at hf; rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simpa [nzExps] using congrArg Multiset.card hf⟩
  · ext x; simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply]
  · rw [mem_expFinset] at hf; ext x; rw [Finsupp.finsetSum_apply]
    by_cases hx : x ∈ f.support
    · rw [Finset.sum_eq_single x (fun a _ hax => Finsupp.single_eq_of_ne (Ne.symm hax)) (fun h => absurd hx h), Finsupp.single_eq_same]
      have hmem : f x ∈ nzExps f := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hf] at hmem; exact (Multiset.eq_of_mem_replicate hmem).symm
    · rw [Finset.sum_eq_zero fun a ha => Finsupp.single_eq_of_ne (fun (h : x = a) => hx (h ▸ ha))]
      exact (Finsupp.notMem_support_iff.mp hx).symm

/-- Splitting identity for elementary symmetric polynomials on `σ ⊕ τ`. -/
theorem esymm_sum (σ τ : Type*) [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (k : ℕ) :
    MvPolynomial.esymm (σ ⊕ τ) (ZMod 2) k =
      ∑ i ∈ Finset.range (k + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.esymm σ (ZMod 2) i) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm τ (ZMod 2) (k - i)) := by
  rw [esymm_eq_monomialSymm (σ ⊕ τ) k, monomialSymm_sum]
  refine Finset.sum_bij' (fun p _ => p.1.card) (fun i _ => (Multiset.replicate i 1, Multiset.replicate (k - i) 1))
    (fun p hp => Finset.mem_range.mpr (by have := congrArg Multiset.card ((mem_multisetSplits _ p).mp hp); simp at this; omega))
    (fun i hi => by rw [Finset.mem_range] at hi; rw [mem_multisetSplits, ← Multiset.replicate_add, Nat.add_sub_cancel' (by omega)])
    (fun p hp => by
      have h := (mem_multisetSplits _ p).mp hp
      have hc : p.1.card + p.2.card = k := by simpa using congrArg Multiset.card h
      exact Prod.ext (Multiset.eq_replicate.mpr ⟨rfl, fun _ hx => Multiset.eq_of_mem_replicate (h ▸ Multiset.mem_add.mpr (Or.inl hx))⟩).symm
        (by rw [show k - p.1.card = p.2.card by omega]; exact (Multiset.eq_replicate.mpr ⟨rfl, fun _ hx => Multiset.eq_of_mem_replicate (h ▸ Multiset.mem_add.mpr (Or.inr hx))⟩).symm))
    (fun _ _ => by simp)
    (fun p hp => by
      have h := (mem_multisetSplits _ p).mp hp
      have hc : p.1.card + p.2.card = k := by simpa using congrArg Multiset.card h
      have h1' : p.1 = Multiset.replicate p.1.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun _ hx => Multiset.eq_of_mem_replicate (h ▸ Multiset.mem_add.mpr (Or.inl hx))⟩
      have h2' : p.2 = Multiset.replicate p.2.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun _ hx => Multiset.eq_of_mem_replicate (h ▸ Multiset.mem_add.mpr (Or.inr hx))⟩
      rw [esymm_eq_monomialSymm σ p.1.card, esymm_eq_monomialSymm τ (k - p.1.card), show k - p.1.card = p.2.card by omega, ← h1', ← h2'])

/-! ### 2. Fundamental-Theorem Polynomials `sPoly d I` -/

/-- Fundamental-theorem polynomial `sPoly d I ∈ MvPolynomial (Fin d) (ZMod 2)` expressing
`monomialSymm (Fin d) I` in the elementary symmetric polynomials `e_1, …, e_d`. -/
def sPoly (d : ℕ) (I : Multiset ℕ) : MvPolynomial (Fin d) (ZMod 2) :=
  (MvPolynomial.esymmAlgEquiv (Fin d) (ZMod 2) (Fintype.card_fin d)).symm
    ⟨monomialSymm (Fin d) I, monomialSymm_isSymmetric (Fin d) I⟩

theorem sPoly_esymm (d : ℕ) (I : Multiset ℕ) :
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) (ZMod 2) (i.val + 1)) (sPoly d I) =
      monomialSymm (Fin d) I := by
  have h := (MvPolynomial.esymmAlgEquiv (Fin d) (ZMod 2) (Fintype.card_fin d)).apply_symm_apply
    ⟨monomialSymm (Fin d) I, monomialSymm_isSymmetric (Fin d) I⟩
  exact (MvPolynomial.esymmAlgHom_apply (sPoly d I)).symm.trans (congrArg Subtype.val h)

theorem sPoly_zero (d : ℕ) : sPoly d 0 = 1 := by
  apply (MvPolynomial.esymmAlgEquiv (Fin d) (ZMod 2) (Fintype.card_fin d)).injective
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, sPoly_esymm, monomialSymm_zero, map_one]; rfl

private lemma algHom_comp_aeval {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] {σ : Type*} (φ : S →ₐ[R] T) (f : σ → S) (q : MvPolynomial σ R) :
    φ (MvPolynomial.aeval f q) = MvPolynomial.aeval (fun i => φ (f i)) q :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := φ.comp (MvPolynomial.aeval f))
    (g := MvPolynomial.aeval (fun i => φ (f i))) fun i => by simp) q

/-- Weighted degree of `f : Fin d →₀ ℕ` where `X_i` has weight `i + 1`. -/
def weightedDeg {d : ℕ} (f : Fin d →₀ ℕ) : ℕ := ∑ i : Fin d, (i.val + 1) * f i

/-- Weighted homogeneity: every monomial in `sPoly d I` has weighted degree `I.sum`. -/
theorem sPoly_weightedHomog (d : ℕ) (I : Multiset ℕ) (f : Fin d →₀ ℕ)
    (hf : f ∈ (sPoly d I).support) : weightedDeg f = I.sum := by
  let R := Polynomial (ZMod 2)
  let scale : MvPolynomial (Fin d) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin d) R :=
    MvPolynomial.aeval (fun a : Fin d => MvPolynomial.C Polynomial.X * MvPolynomial.X a)
  have hscale_mon : ∀ (g : Fin d →₀ ℕ),
      scale (MvPolynomial.monomial g 1) = MvPolynomial.C (Polynomial.X ^ (nzExps g).sum) * MvPolynomial.monomial g 1 := fun g => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod, nzExps_sum, Finsupp.sum]
    calc ∏ a ∈ g.support, (MvPolynomial.C (Polynomial.X : R) * MvPolynomial.X a) ^ g a
        = (∏ a ∈ g.support, MvPolynomial.C ((Polynomial.X : R) ^ g a)) *
            ∏ a ∈ g.support, MvPolynomial.X a ^ g a := by simp_rw [mul_pow, ← map_pow]; exact Finset.prod_mul_distrib
      _ = MvPolynomial.C (Polynomial.X ^ ∑ a ∈ g.support, g a) * MvPolynomial.monomial g 1 := by
          rw [← map_prod, Finset.prod_pow_eq_pow_sum, MvPolynomial.monomial_eq, map_one, one_mul]; rfl
  have hscale_esymm : ∀ (k : ℕ),
      scale (MvPolynomial.esymm (Fin d) (ZMod 2) k) =
        MvPolynomial.C (Polynomial.X ^ k) * MvPolynomial.esymm (Fin d) R k := fun k => by
    rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.esymm_eq_sum_monomial, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_powersetCard] at hs; rw [hscale_mon]
    have hsum : (nzExps (∑ a ∈ s, Finsupp.single a 1)).sum = k := by
      rw [nzExps_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp_rw [Finsupp.finsetSum_apply]; rw [Finset.sum_comm]
      have : ∀ a ∈ s, ∑ x : Fin d, Finsupp.single a (1 : ℕ) x = 1 := fun a _ => by
        rw [Finset.sum_eq_single a (fun x _ hxa => Finsupp.single_eq_of_ne hxa)
          (fun h => absurd (Finset.mem_univ a) h), Finsupp.single_eq_same]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one, hs.2]
    rw [hsum]
  have hscale_mI : scale (monomialSymm (Fin d) I) =
      MvPolynomial.C (Polynomial.X ^ I.sum) * MvPolynomial.map (algebraMap (ZMod 2) R) (monomialSymm (Fin d) I) := by
    rw [monomialSymm, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => by
      rw [hscale_mon, (mem_expFinset I g).mp hg, MvPolynomial.map_monomial, map_one (algebraMap (ZMod 2) R)]
  let pScaled : MvPolynomial (Fin d) R :=
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.C (Polynomial.X ^ (i.val + 1)) * MvPolynomial.X i) (sPoly d I)
  have hL : MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) R (i.val + 1)) pScaled = scale (monomialSymm (Fin d) I) := by
    dsimp only [pScaled]; rw [← sPoly_esymm d I]; generalize sPoly d I = q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply (ZMod 2) R (MvPolynomial (Fin d) R), MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ => rw [map_mul, map_mul, map_mul, map_mul, hp₁, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, hscale_esymm]
  have hR_inner : MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) R (i.val + 1))
        (MvPolynomial.map (algebraMap (ZMod 2) R) (sPoly d I)) = MvPolynomial.map (algebraMap (ZMod 2) R) (monomialSymm (Fin d) I) := by
    rw [← sPoly_esymm d I]; generalize sPoly d I = q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ => rw [map_mul, map_mul, map_mul, map_mul, hp₁, MvPolynomial.map_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.map_esymm]
  have hp_eq : pScaled = MvPolynomial.C (Polynomial.X ^ I.sum) * MvPolynomial.map (algebraMap (ZMod 2) R) (sPoly d I) :=
    MvPolynomial.esymmAlgHom_fin_injective R (le_refl d) (Subtype.ext (by
      rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply, hL, hscale_mI, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hR_inner]))
  have hcoeff := congrArg (MvPolynomial.coeff f) hp_eq
  have hL_coeff : MvPolynomial.coeff f pScaled = Polynomial.X ^ weightedDeg f * (algebraMap (ZMod 2) R) (MvPolynomial.coeff f (sPoly d I)) := by
    dsimp only [pScaled]; generalize sPoly d I = q
    rw [q.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, MvPolynomial.coeff_monomial]
    have hterm : ∏ i ∈ g.support, (MvPolynomial.C (Polynomial.X ^ (i.val + 1) : R) * MvPolynomial.X i) ^ g i =
        MvPolynomial.C (Polynomial.X ^ weightedDeg g) * MvPolynomial.monomial g 1 := by
      simp_rw [mul_pow, ← map_pow]; rw [Finset.prod_mul_distrib, ← map_prod]
      simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
      have hw : ∑ i ∈ g.support, (i.val + 1) * g i = weightedDeg g := by
        rw [weightedDeg]; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
      rw [hw, MvPolynomial.monomial_eq, map_one, one_mul]; rfl
    rw [hterm, IsScalarTower.algebraMap_apply (ZMod 2) R (MvPolynomial (Fin d) R),
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, mul_comm (algebraMap (ZMod 2) R _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs with hgf <;> [subst hgf; skip] <;> simp
  rw [hL_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
  have hne1 : MvPolynomial.coeff f (sPoly d I) = 1 := by
    have h0 := MvPolynomial.mem_support_iff.mp hf; generalize MvPolynomial.coeff f (sPoly d I) = c at h0 ⊢; revert c h0; decide
  rw [hne1, map_one, mul_one, mul_one] at hcoeff
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hdeg : (Polynomial.X (R := ZMod 2) ^ weightedDeg f).natDegree =
      (Polynomial.X (R := ZMod 2) ^ I.sum).natDegree := congrArg Polynomial.natDegree hcoeff
  rwa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg

open Classical in
private def evalZero {α β : Type*} (ι : α ↪ β) :
    MvPolynomial β (ZMod 2) →ₐ[ZMod 2] MvPolynomial α (ZMod 2) :=
  MvPolynomial.aeval (fun b : β =>
    if h : ∃ a, ι a = b then MvPolynomial.X (Classical.choose h) else 0)

private lemma evalZero_mon {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (g : β →₀ ℕ) :
    evalZero ι (MvPolynomial.monomial g 1) =
    open Classical in
    if ∀ b ∈ g.support, ∃ a, ι a = b then MvPolynomial.monomial (g.comapDomain ι ι.injective.injOn) 1 else 0 := by
  classical
  rw [evalZero, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  by_cases h : ∀ b ∈ g.support, ∃ a, ι a = b
  · rw [if_pos h, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_bij' (fun b hb => Classical.choose (h b hb)) (fun a _ => ι a)
      (fun b hb => by rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, Classical.choose_spec (h b hb)]; exact Finsupp.mem_support_iff.mp hb)
      (fun _ ha => Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha))
      (fun b hb => Classical.choose_spec (h b hb))
      (fun a ha => ι.injective (Classical.choose_spec (h (ι a) (Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha)))))
      (fun b hb => by rw [dif_pos (h b hb), Finsupp.comapDomain_apply, Classical.choose_spec (h b hb)])
  · rw [if_neg h]; push Not at h; obtain ⟨b, hbg, hb⟩ := h
    exact Finset.prod_eq_zero hbg (by rw [dif_neg (fun ⟨a, ha⟩ => hb a ha)]; exact zero_pow (Finsupp.mem_support_iff.mp hbg))

private lemma evalZero_monomialSymm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (I : Multiset ℕ) :
    evalZero ι (monomialSymm β I) = monomialSymm α I := by
  classical
  rw [monomialSymm, monomialSymm, map_sum, Finset.sum_congr rfl fun g _ => evalZero_mon ι g]
  refine Finset.sum_bij_ne_zero (fun g _ _ => g.comapDomain ι ι.injective.injOn)
    (fun g hg hne => ?_) (fun g₁ _ hne₁ g₂ _ hne₂ heq => ?_) (fun f hf _ => ?_) (fun g _ hne => ?_)
  · have h : ∀ b ∈ g.support, ∃ a, ι a = b := by by_contra hc; exact hne (if_neg hc)
    rw [mem_expFinset] at hg ⊢; rw [← hg, nzExps, nzExps]
    have hsupp : g.support = (g.comapDomain ι ι.injective.injOn).support.map ι := by
      ext b; simp only [Finset.mem_map, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
      exact ⟨fun hb => by obtain ⟨a, rfl⟩ := h b (Finsupp.mem_support_iff.mpr hb); exact ⟨a, hb, rfl⟩, fun ⟨_, ha, hab⟩ => hab ▸ ha⟩
    conv_rhs => rw [hsupp]
    rw [Finset.map_val, Multiset.map_map]; rfl
  · have h₁ : ∀ b ∈ g₁.support, ∃ a, ι a = b := by by_contra hc; exact hne₁ (if_neg hc)
    have h₂ : ∀ b ∈ g₂.support, ∃ a, ι a = b := by by_contra hc; exact hne₂ (if_neg hc)
    ext b; by_cases hb : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := hb; exact congrArg (fun u : α →₀ ℕ => u a) heq
    · have h01 : g₁ b = 0 := by by_contra h0; exact hb (h₁ b (Finsupp.mem_support_iff.mpr h0))
      have h02 : g₂ b = 0 := by by_contra h0; exact hb (h₂ b (Finsupp.mem_support_iff.mpr h0))
      rw [h01, h02]
  · refine ⟨f.mapDomain ι, ?_, ?_, by ext a; simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply ι.injective]⟩
    · rw [mem_expFinset] at hf ⊢; rw [← hf, nzExps, nzExps]
      have hsupp : (f.mapDomain ι).support = f.support.map ι := by
        ext b; simp only [Finset.mem_map, Finsupp.mem_support_iff]
        exact ⟨fun hb => by by_contra hnot; exact hb (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, hab⟩ =>
          hnot ⟨a, by rwa [← hab, Finsupp.mapDomain_apply ι.injective] at hb, hab⟩),
          fun ⟨a, ha, hab⟩ => by subst hab; rwa [Finsupp.mapDomain_apply ι.injective]⟩
      rw [hsupp, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun a _ => Finsupp.mapDomain_apply ι.injective f a
    · have hall : ∀ b ∈ (f.mapDomain ι).support, ∃ a, ι a = b := fun b hb => by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hb (Finsupp.mapDomain_of_notMem_range _ _ hnot)
      rw [if_pos hall]; intro h0
      have h1 := congrArg (MvPolynomial.coeff ((f.mapDomain ι).comapDomain ι ι.injective.injOn)) h0
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_zero] at h1
      exact absurd h1 (by decide)
  · have h : ∀ b ∈ g.support, ∃ a, ι a = b := by by_contra hc; exact hne (if_neg hc)
    rw [if_pos h]

private lemma evalZero_esymm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (k : ℕ) :
    evalZero ι (MvPolynomial.esymm β (ZMod 2) k) = MvPolynomial.esymm α (ZMod 2) k := by
  rw [esymm_eq_monomialSymm, esymm_eq_monomialSymm]; exact evalZero_monomialSymm ι _

private lemma esymm_isHomog {σ : Type*} [Fintype σ] [DecidableEq σ] (k : ℕ) :
    (MvPolynomial.esymm σ (ZMod 2) k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => by
    rw [Finset.mem_powersetCard] at hs
    rw [← hs.2, show s.card = ∑ _ ∈ s, (1 : ℕ) by simp]
    exact MvPolynomial.IsHomogeneous.prod s (fun a => MvPolynomial.X a) (fun _ => 1)
      (fun a _ => MvPolynomial.isHomogeneous_X (ZMod 2) a)

private lemma esymm_eq_zero_of_gt {σ : Type*} [Fintype σ] {k : ℕ} (hk : Fintype.card σ < k) :
    MvPolynomial.esymm σ (ZMod 2) k = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- Universal stabilization of `sPoly d I` to any finite variable set `σ`. -/
theorem sPoly_esymm_any (d : ℕ) (I : Multiset ℕ) (σ : Type*) [Fintype σ] [DecidableEq σ]
    (h : I.sum ≤ d ∨ Fintype.card σ ≤ d) :
    MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm σ (ZMod 2) (i.val + 1)) (sPoly d I) =
      monomialSymm σ I := by
  by_cases hle : Fintype.card σ ≤ d
  · let ι : σ ↪ Fin d := (Fintype.equivFin σ).toEmbedding.trans (Fin.castLEEmb hle)
    have hcomp : evalZero ι (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) (ZMod 2) (i.val + 1)) (sPoly d I)) =
        MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm σ (ZMod 2) (i.val + 1)) (sPoly d I) := by
      rw [algHom_comp_aeval]; simp_rw [evalZero_esymm ι]
    rw [← hcomp, sPoly_esymm, evalZero_monomialSymm ι]
  · have hId : I.sum ≤ d := h.resolve_right hle
    let P : MvPolynomial σ (ZMod 2) :=
      MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm σ (ZMod 2) (i.val + 1)) (sPoly d I) - monomialSymm σ I
    suffices hP : P = 0 from sub_eq_zero.mp hP
    ext g; rw [MvPolynomial.coeff_zero]; by_contra hne
    have hdeg_P : g.support.card ≤ I.sum := by
      have htotal_le : g.support.card ≤ g.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        calc g.support.card = ∑ _ ∈ g.support, (1 : ℕ) := by simp
          _ ≤ ∑ a ∈ g.support, g a := Finset.sum_le_sum fun a ha => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      have hdeg_g : g.sum (fun _ k => k) = I.sum := by
        by_cases hm : nzExps g = I
        · rw [← nzExps_sum, hm]
        · have hne1 : MvPolynomial.coeff g (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm σ (ZMod 2) (i.val + 1)) (sPoly d I)) ≠ 0 := by
            intro h0; apply hne; dsimp only [P]; rw [MvPolynomial.coeff_sub, h0, coeff_monomialSymm, if_neg hm, sub_zero]
          rw [(sPoly d I).as_sum, map_sum, MvPolynomial.coeff_sum] at hne1
          obtain ⟨f, hf, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          have hwf : weightedDeg f = I.sum := sPoly_weightedHomog d I f hf
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq] at hfg
          have hhom : (MvPolynomial.C ((sPoly d I).coeff f) * f.prod fun i k => MvPolynomial.esymm σ (ZMod 2) (i.val + 1) ^ k).IsHomogeneous (weightedDeg f) := by
            rw [show weightedDeg f = 0 + weightedDeg f by omega]
            refine (MvPolynomial.isHomogeneous_C σ _).mul ?_
            have hw : weightedDeg f = ∑ i ∈ f.support, (i.val + 1) * f i := by
              rw [weightedDeg]; symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
            rw [hw, Finsupp.prod]
            exact MvPolynomial.IsHomogeneous.prod f.support (fun i => MvPolynomial.esymm σ (ZMod 2) (i.val + 1) ^ f i)
              (fun i => (i.val + 1) * f i) (fun i _ => (esymm_isHomog (i.val + 1)).pow (f i))
          have hw1 : g.sum (fun _ k => k) = weightedDeg f := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using hhom hfg
          exact hw1.trans hwf
      exact htotal_le.trans hdeg_g.le
    have hex_sup : ∃ S : Finset σ, g.support ⊆ S ∧ S.card = d := by
      have hcompl : d - g.support.card ≤ (Finset.univ \ g.support).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
      exact ⟨g.support ∪ T, Finset.subset_union_left, by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff), hTcard]; omega⟩
    obtain ⟨S, hgS, hScard⟩ := hex_sup
    have hScard' : Fintype.card {x // x ∈ S} = d := by simpa using hScard
    let ι : Fin d ↪ σ := (Fintype.equivFinOfCardEq hScard').symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
    have hφP : evalZero ι P = 0 := by
      dsimp only [P]; rw [map_sub, evalZero_monomialSymm ι, algHom_comp_aeval]
      simp_rw [evalZero_esymm ι]; rw [sPoly_esymm, sub_self]
    have hcoeff_φ : MvPolynomial.coeff (g.comapDomain ι ι.injective.injOn) (evalZero ι P) = MvPolynomial.coeff g P := by
      classical
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      have hsupp_g : ∀ b ∈ g.support, ∃ a, ι a = b := fun b hb =>
        ⟨Fintype.equivFinOfCardEq hScard' ⟨b, hgS hb⟩, by simp [ι]⟩
      have hterm : ∀ h' : σ →₀ ℕ,
          MvPolynomial.coeff (g.comapDomain ι ι.injective.injOn) (evalZero ι (MvPolynomial.monomial h' (P.coeff h'))) =
            if h' = g then P.coeff g else 0 := fun h' => by
        rw [show MvPolynomial.monomial h' (P.coeff h') = MvPolynomial.C (P.coeff h') * MvPolynomial.monomial h' 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, evalZero_mon ι h']
        by_cases hall : ∀ b ∈ h'.support, ∃ a, ι a = b
        · rw [if_pos hall, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
          have heq_iff : h'.comapDomain ι ι.injective.injOn = g.comapDomain ι ι.injective.injOn ↔ h' = g :=
            ⟨fun hcom => by
              ext b; by_cases hb : ∃ a, ι a = b
              · obtain ⟨a, rfl⟩ := hb; exact congrArg (fun u : Fin d →₀ ℕ => u a) hcom
              · have h1 : h' b = 0 := by by_contra h0; exact hb (hall b (Finsupp.mem_support_iff.mpr h0))
                have h2 : g b = 0 := by by_contra h0; exact hb (hsupp_g b (Finsupp.mem_support_iff.mpr h0))
                rw [h1, h2],
             fun he => he ▸ rfl⟩
          by_cases he : h' = g
          · rw [if_pos (heq_iff.mpr he), if_pos he, he, mul_one]
          · rw [if_neg (mt heq_iff.mp he), if_neg he, mul_zero]
        · rw [if_neg hall, mul_zero, MvPolynomial.coeff_zero, if_neg (fun (he : h' = g) => hall (he ▸ hsupp_g))]
      rw [Finset.sum_congr rfl fun h' _ => hterm h', Finset.sum_ite_eq' P.support g, if_pos (MvPolynomial.mem_support_iff.mpr hne)]
    rw [hφP, MvPolynomial.coeff_zero] at hcoeff_φ; exact hne hcoeff_φ.symm

/-- Root evaluation of `sPoly d I` in any commutative `ZMod 2`-algebra `R` for any root family
`t : σ → R` whenever `I.sum ≤ d`. -/
theorem sPoly_aeval_roots {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) (I : Multiset ℕ) (hI : I.sum ≤ d) (t : σ → R) :
    MvPolynomial.aeval (fun i : Fin d => (Finset.univ.val.map t).esymm (i.val + 1)) (sPoly d I) =
      MvPolynomial.aeval t (monomialSymm σ I) := by
  rw [← sPoly_esymm_any d I σ (Or.inl hI), algHom_comp_aeval]
  simp_rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- Product-of-total-SW-classes identity for `sPoly (d₁ + d₂) I`. -/
theorem sPoly_prod_identity (d₁ d₂ : ℕ) (I : Multiset ℕ) :
    let wProd : Fin (d₁ + d₂) → MvPolynomial (Fin d₁ ⊕ Fin d₂) (ZMod 2) := fun k =>
      ∑ a ∈ Finset.range (k.val + 2),
        (if a = 0 then 1 else if ha : a - 1 < d₁ then MvPolynomial.X (Sum.inl ⟨a - 1, ha⟩) else 0) *
        (if k.val + 1 - a = 0 then 1 else if hb : k.val + 1 - a - 1 < d₂ then MvPolynomial.X (Sum.inr ⟨k.val + 1 - a - 1, hb⟩) else 0)
    MvPolynomial.aeval wProd (sPoly (d₁ + d₂) I) =
      ∑ p ∈ multisetSplits I, MvPolynomial.rename Sum.inl (sPoly d₁ p.1) * MvPolynomial.rename Sum.inr (sPoly d₂ p.2) := by
  intro wProd
  let Φ : MvPolynomial (Fin d₁ ⊕ Fin d₂) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin d₁ ⊕ Fin d₂) (ZMod 2) :=
    MvPolynomial.aeval (Sum.elim
      (fun i : Fin d₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin d₁) (ZMod 2) (i.val + 1)))
      (fun j : Fin d₂ => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin d₂) (ZMod 2) (j.val + 1))))
  let eSum := MvPolynomial.sumAlgEquiv (ZMod 2) (Fin d₁) (Fin d₂)
  let ψ₂ := (MvPolynomial.symmetricSubalgebra (Fin d₂) (ZMod 2)).val.comp (MvPolynomial.esymmAlgHom (Fin d₂) (ZMod 2) d₂)
  let step1 := (MvPolynomial.mapAlgHom (σ := Fin d₁) ψ₂).restrictScalars (ZMod 2)
  let step2 := ((MvPolynomial.symmetricSubalgebra (Fin d₁) (MvPolynomial (Fin d₂) (ZMod 2))).val.comp
    (MvPolynomial.esymmAlgHom (Fin d₁) (MvPolynomial (Fin d₂) (ZMod 2)) d₁)).restrictScalars (ZMod 2)
  have hΦ_inj : Function.Injective Φ := by
    have hfac : Φ = (eSum.symm.toAlgHom.comp (step2.comp step1)).comp eSum.toAlgHom := MvPolynomial.algHom_ext fun x => by
      rcases x with i | j <;> simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, AlgEquiv.coe_toAlgHom]
      · rw [show step2 (step1 (eSum (MvPolynomial.X (Sum.inl i)))) = MvPolynomial.map MvPolynomial.C (MvPolynomial.esymm (Fin d₁) (ZMod 2) (i.val + 1)) by
          simp [eSum, step1, step2, MvPolynomial.esymmAlgHom_apply, MvPolynomial.map_esymm]]
        exact (AlgHom.congr_fun (MvPolynomial.algHom_ext
          (f := eSum.symm.toAlgHom.comp (MvPolynomial.mapAlgHom (σ := Fin d₁) (Algebra.ofId (ZMod 2) (MvPolynomial (Fin d₂) (ZMod 2)))))
          (g := MvPolynomial.rename Sum.inl) fun a => by simp [eSum]) (MvPolynomial.esymm (Fin d₁) (ZMod 2) (i.val + 1))).symm
      · rw [show step2 (step1 (eSum (MvPolynomial.X (Sum.inr j)))) = MvPolynomial.C (MvPolynomial.esymm (Fin d₂) (ZMod 2) (j.val + 1)) by
          simp [eSum, step1, step2, ψ₂, MvPolynomial.esymmAlgHom_apply]]
        exact (AlgHom.congr_fun (MvPolynomial.algHom_ext
          (f := eSum.symm.toAlgHom.comp (IsScalarTower.toAlgHom (ZMod 2) (MvPolynomial (Fin d₂) (ZMod 2)) (MvPolynomial (Fin d₁) (MvPolynomial (Fin d₂) (ZMod 2)))))
          (g := MvPolynomial.rename Sum.inr) fun b => by simp [eSum, MvPolynomial.algebraMap_eq]) (MvPolynomial.esymm (Fin d₂) (ZMod 2) (j.val + 1))).symm
    rw [hfac]
    exact eSum.symm.injective.comp
      ((Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective (MvPolynomial (Fin d₂) (ZMod 2)) (le_refl d₁))).comp
        ((MvPolynomial.map_injective ψ₂.toRingHom (Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective (ZMod 2) (le_refl d₂)))).comp eSum.injective))
  apply hΦ_inj
  have hΦ_w : ∀ k : Fin (d₁ + d₂), Φ (wProd k) = MvPolynomial.esymm (Fin d₁ ⊕ Fin d₂) (ZMod 2) (k.val + 1) := fun k => by
    rw [esymm_sum (Fin d₁) (Fin d₂) (k.val + 1), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]; congr 1
    · by_cases ha0 : a = 0
      · subst ha0; simp [MvPolynomial.esymm_zero]
      · rw [if_neg ha0]; split_ifs with ha
        · simp [Φ, show a - 1 + 1 = a by omega]
        · rw [map_zero, esymm_eq_zero_of_gt (by simp; omega), map_zero]
    · by_cases hb0 : k.val + 1 - a = 0
      · rw [if_pos hb0, hb0, map_one, MvPolynomial.esymm_zero, map_one]
      · rw [if_neg hb0]; split_ifs with hb
        · simp [Φ, show k.val + 1 - a - 1 + 1 = k.val + 1 - a by omega]
        · rw [map_zero, esymm_eq_zero_of_gt (by simp; omega), map_zero]
  have hL : Φ (MvPolynomial.aeval wProd (sPoly (d₁ + d₂) I)) = monomialSymm (Fin d₁ ⊕ Fin d₂) I := by
    rw [algHom_comp_aeval]; simp_rw [hΦ_w]; exact sPoly_esymm_any (d₁ + d₂) I (Fin d₁ ⊕ Fin d₂) (Or.inr (by simp))
  have hR : Φ (∑ p ∈ multisetSplits I, MvPolynomial.rename Sum.inl (sPoly d₁ p.1) * MvPolynomial.rename Sum.inr (sPoly d₂ p.2)) =
      monomialSymm (Fin d₁ ⊕ Fin d₂) I := by
    rw [monomialSymm_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul]; congr 1
    · rw [← sPoly_esymm d₁ p.1]
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := Φ.comp (MvPolynomial.rename Sum.inl))
        (g := (MvPolynomial.rename Sum.inl).comp (MvPolynomial.aeval fun i : Fin d₁ => MvPolynomial.esymm (Fin d₁) (ZMod 2) (i.val + 1)))
        fun i => by simp [Φ]) (sPoly d₁ p.1)
    · rw [← sPoly_esymm d₂ p.2]
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := Φ.comp (MvPolynomial.rename Sum.inr))
        (g := (MvPolynomial.rename Sum.inr).comp (MvPolynomial.aeval fun j : Fin d₂ => MvPolynomial.esymm (Fin d₂) (ZMod 2) (j.val + 1)))
        fun j => by simp [Φ]) (sPoly d₂ p.2)
  exact hL.trans hR.symm

end SymmetryPhysics.Topology.GeometricBordism.SymmetricChar
