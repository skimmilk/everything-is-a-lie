/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.UNToeplitz

/-!
# Gram Factorization, Cauchy–Binet, and Chamber-Path Minors for U(N)

This module establishes the combinatorial and determinantal core needed for the
all-`N` strong-coupling upper bound on `uNPlaqPartition N β`:

1. **Gram Factorization (`besselIZ_eq_tsum_gram`, `tendsto_det_besselGramMat`):**
   factors `besselToeplitzMatrix N β` as the limit of finite Gram matrices `E_M E_Mᵀ`.
2. **Finite Cauchy–Binet (`det_gram_eq_sum_strictMono`):**
   expresses `(A * Aᵀ).det` as the sum of squared minors over strictly increasing tuples.
3. **Leibniz Recurrence & Chamber Paths (`det_besselGram_submatrix`):**
   identifies each minor of `besselGramMat` with `(β / 2)^k * (chamberPaths N k m / k!)`,
   where `chamberPaths N k m` counts length-`k` strictly increasing paths from
   `(0, 1, ..., N - 1)` to `m`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open scoped BigOperators Matrix Real
open EverythingIsALie.YangMills2D.U1Wilson
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion Filter Topology

noncomputable section

/-! ### Section 1: Gram Factorization of the Bessel Toeplitz Matrix -/

/-- Inverse-factorial kernel `F j m = 1 / (m - j)!` for `j ≤ m` and `0` otherwise. -/
def invFactKernel (j m : ℕ) : ℝ :=
  if j ≤ m then (1 : ℝ) / ((m - j).factorial : ℝ) else 0

/-- Weighted Gram entry `E β j m = (β / 2)^(m - j) / (m - j)!` for `j ≤ m` and `0` otherwise. -/
def besselGramEntry (β : ℝ) (j m : ℕ) : ℝ :=
  if j ≤ m then (β / 2) ^ (m - j) / ((m - j).factorial : ℝ) else 0

lemma besselIZ_eq_tsum_gram (β : ℝ) (j k : ℕ) :
    HasSum (fun m : ℕ => besselGramEntry β j m * besselGramEntry β k m)
      (besselIZ ((j : ℤ) - (k : ℤ)) β) := by
  have hsym : ∀ a b : ℕ, a ≤ b →
      HasSum (fun m : ℕ => besselGramEntry β a m * besselGramEntry β b m)
        (besselI (b - a) β) := by
    intro a b hab
    have hshift : HasSum (fun p : ℕ => besselGramEntry β a (p + b) * besselGramEntry β b (p + b))
        (besselI (b - a) β) := by
      have hbase := (summable_besselI_term (b - a) β).hasSum
      refine hbase.congr_fun fun p => ?_
      have hpa : a ≤ p + b := by omega
      have hpb : b ≤ p + b := by omega
      simp only [besselGramEntry, hpa, hpb, ↓reduceIte, add_tsub_cancel_right]
      have hsub : p + b - a = p + (b - a) := by omega
      rw [hsub, div_mul_div_comm, ← pow_add]
      have hexp : p + (b - a) + p = 2 * p + (b - a) := by omega
      rw [hexp, mul_comm ((p + (b - a)).factorial : ℝ)]
    have hzero : (∑ i ∈ Finset.range b, besselGramEntry β a i * besselGramEntry β b i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : ¬ (b ≤ i) := by rw [Finset.mem_range] at hi; omega
      simp [besselGramEntry, hlt]
    rw [← hasSum_nat_add_iff' b]
    simpa [hzero] using hshift
  rcases le_total j k with hjk | hkj
  · rw [besselIZ, show ((j : ℤ) - (k : ℤ)).natAbs = k - j by omega]; exact hsym j k hjk
  · rw [besselIZ, show ((j : ℤ) - (k : ℤ)).natAbs = j - k by omega]
    simpa [mul_comm] using hsym k j hkj

/-- `N × M` truncated Gram factor of `besselToeplitzMatrix N β`. -/
def besselGramMat (N M : ℕ) (β : ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun j m => besselGramEntry β j.1 m.1

lemma tendsto_det_besselGramMat (N : ℕ) (β : ℝ) :
    Tendsto (fun M : ℕ => (besselGramMat N M β * (besselGramMat N M β).transpose).det) atTop
      (𝓝 (besselToeplitzMatrix N β).det) := by
  have hentry : Tendsto (fun M : ℕ => besselGramMat N M β * (besselGramMat N M β).transpose) atTop
      (𝓝 (besselToeplitzMatrix N β)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    refine ((besselIZ_eq_tsum_gram β j.1 k.1).tendsto_sum_nat).congr fun M => ?_
    simp only [besselGramMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact (Fin.sum_univ_eq_sum_range (fun m => besselGramEntry β j.1 m * besselGramEntry β k.1 m) M).symm
  have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.det) := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => continuous_const.smul ?_
    exact continuous_finsetProd _ fun j _ => (continuous_apply j).comp (continuous_apply (σ j))
  exact (hcont.tendsto _).comp hentry

/-! ### Section 2: Finite Cauchy–Binet for Symmetric Gram Matrices -/

private lemma strictMono_eq_of_range_eq {N M : ℕ} {m₁ m₂ : Fin N → Fin M}
    (h₁ : StrictMono m₁) (h₂ : StrictMono m₂) (hr : Set.range m₁ = Set.range m₂) : m₁ = m₂ := by
  let s : Finset (Fin M) := Finset.univ.image m₁
  have hs2 : Finset.univ.image m₂ = s := by
    ext x; simp [s, ← Set.mem_range, hr]
  have hc1 : s.card = N := by rw [Finset.card_image_of_injective _ h₁.injective, Finset.card_fin]
  have he1 : m₁ = ⇑(s.orderEmbOfFin hc1) :=
    Finset.orderEmbOfFin_unique hc1 (fun k => Finset.mem_image_of_mem m₁ (Finset.mem_univ k)) h₁
  have he2 : m₂ = ⇑(s.orderEmbOfFin hc1) :=
    Finset.orderEmbOfFin_unique hc1
      (fun k => by rw [← hs2]; exact Finset.mem_image_of_mem m₂ (Finset.mem_univ k)) h₂
  exact he1.trans he2.symm

lemma det_gram_eq_sum_strictMono {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    (A * A.transpose).det =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N → Fin M => StrictMono m),
        (A.submatrix id m).det ^ 2 := by
  have hNfact : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h1 : (A * A.transpose).det =
      ∑ f : Fin N → Fin M, (A.submatrix id f).det * ∏ j : Fin N, A j (f j) := by
    rw [Matrix.det_apply]
    have hmul : ∀ σ : Equiv.Perm (Fin N),
        (∏ j : Fin N, (A * A.transpose) (σ j) j) =
          ∑ f : Fin N → Fin M, (∏ j : Fin N, A (σ j) (f j)) * (∏ j : Fin N, A j (f j)) := by
      intro σ; simp only [Matrix.mul_apply, Matrix.transpose_apply]; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    simp_rw [hmul, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, mul_assoc]
  have h2 : ((N.factorial : ℕ) : ℝ) * (A * A.transpose).det =
      ∑ f : Fin N → Fin M, (A.submatrix id f).det ^ 2 := by
    have hsym : ∀ τ : Equiv.Perm (Fin N),
        (A * A.transpose).det =
          ∑ f : Fin N → Fin M, (A.submatrix id f).det *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin N, A j (f (τ j))) := by
      intro τ; rw [h1]
      refine (Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl (Fin M))) _ _ fun f => ?_).symm
      have hfn : (Equiv.arrowCongr τ.symm (Equiv.refl (Fin M))) f = fun x => f (τ x) := rfl
      rw [hfn]
      have hdet : (A.submatrix id (fun x => f (τ x))).det =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * (A.submatrix id f).det := by
        change ((A.submatrix id f).submatrix id τ).det = _
        rw [Matrix.det_permute']
      rw [hdet]; ring
    have hsum_tau : ∑ _τ : Equiv.Perm (Fin N), (A * A.transpose).det =
        ∑ f : Fin N → Fin M, (A.submatrix id f).det *
          ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin N, A j (f (τ j)) := by
      conv_lhs => arg 2; ext τ; rw [hsym τ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    have hdet_t : ∀ f : Fin N → Fin M,
        (∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin N, A j (f (τ j))) =
          (A.submatrix id f).det := fun f => by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      exact Finset.sum_congr rfl fun τ _ => by simp [Units.smul_def, Matrix.submatrix_apply]
    simp_rw [hdet_t, ← pow_two] at hsum_tau
    simpa [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] using hsum_tau
  let S := Finset.univ.filter (fun m : Fin N → Fin M => StrictMono m)
  have hfilter : (∑ f : Fin N → Fin M, (A.submatrix id f).det ^ 2) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin M => Function.Injective f),
        (A.submatrix id f).det ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rfl
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        by_contra h; push Not at h; exact hf fun a b hab => h a b hab
      rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [Matrix.submatrix_apply, hij]),
        zero_pow two_ne_zero]
  have h3 : ((N.factorial : ℕ) : ℝ) * ∑ m ∈ S, (A.submatrix id m).det ^ 2 =
      ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin M => Function.Injective f),
        (A.submatrix id f).det ^ 2 := by
    have hprod_sum : ((N.factorial : ℕ) : ℝ) * ∑ m ∈ S, (A.submatrix id m).det ^ 2 =
        ∑ p ∈ S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin N))), (A.submatrix id (p.1 ∘ p.2)).det ^ 2 := by
      rw [Finset.sum_product]
      have hinv : ∀ m ∈ S, ∀ τ : Equiv.Perm (Fin N),
          (A.submatrix id (m ∘ τ)).det ^ 2 = (A.submatrix id m).det ^ 2 := by
        intro m _ τ; change ((A.submatrix id m).submatrix id τ).det ^ 2 = _
        rw [Matrix.det_permute']
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have hinner : ∀ m ∈ S,
          (∑ τ : Equiv.Perm (Fin N), (A.submatrix id (m ∘ τ)).det ^ 2) =
            ((N.factorial : ℕ) : ℝ) * (A.submatrix id m).det ^ 2 := fun m hm => by
        rw [Finset.sum_congr rfl fun τ _ => hinv m hm τ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hprod_sum]
    refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hm : StrictMono p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.injective.comp p.2.injective⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hm₁ : StrictMono p₁.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have hm₂ : StrictMono p₂.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hr : Set.range p₁.1 = Set.range p₂.1 := by
        ext x; constructor
        · rintro ⟨i, rfl⟩
          exact ⟨p₂.2 (p₁.2.symm i), by
            have := congrFun heq (p₁.2.symm i); simpa [Function.comp_apply] using this.symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨p₁.2 (p₂.2.symm i), by
            have := congrFun heq (p₂.2.symm i); simpa [Function.comp_apply] using this⟩
      have hm_eq : p₁.1 = p₂.1 := strictMono_eq_of_range_eq hm₁ hm₂ hr
      have hτ_eq : p₁.2 = p₂.2 :=
        Equiv.ext fun i => hm₁.injective (by simpa [hm_eq] using congrFun heq i)
      exact Prod.ext hm_eq hτ_eq
    · intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s := Finset.univ.image f
      have hcard : s.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let m : Fin N → Fin M := fun i => s.orderEmbOfFin hcard i
      have hm : StrictMono m := (s.orderEmbOfFin hcard).strictMono
      let e : Fin N ≃ s := Equiv.ofBijective
        (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy; exact ⟨a, Subtype.ext ha⟩⟩
      let em : Fin N ≃ s := Equiv.ofBijective
        (fun i => ⟨m i, Finset.orderEmbOfFin_mem s hcard i⟩)
        ⟨fun a b h => hm.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          have : y ∈ Set.range (s.orderEmbOfFin hcard) := by rw [Finset.range_orderEmbOfFin]; exact hy
          obtain ⟨a, ha⟩ := this; exact ⟨a, Subtype.ext ha⟩⟩
      refine ⟨(m, e.trans em.symm), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, Finset.mem_univ _⟩, ?_⟩
      funext i
      change (em (em.symm (e i))).1 = f i
      rw [Equiv.apply_symm_apply]; rfl
    · intro _ _; rfl
  exact mul_left_cancel₀ hNfact (h2.trans (hfilter.trans h3.symm))

/-! ### Section 3: Leibniz Determinant Recurrence and Chamber Paths -/

/-- Up operator on strictly increasing tuples in `ℕ^N`. -/
def stepUp (N : ℕ) (f : (Fin N → ℕ) → ℕ) (m : Fin N → ℕ) : ℕ :=
  if StrictMono m then ∑ i : Fin N, if 0 < m i then f (Function.update m i (m i - 1)) else 0 else 0

/-- Down operator on strictly increasing tuples in `ℕ^N`. -/
def stepDown (N : ℕ) (f : (Fin N → ℕ) → ℕ) (m : Fin N → ℕ) : ℕ :=
  if StrictMono m then ∑ i : Fin N, f (Function.update m i (m i + 1)) else 0

/-- Number of length-`k` strictly increasing paths from `(0, 1, ..., N - 1)` to `m`. -/
def chamberPaths (N : ℕ) : ℕ → (Fin N → ℕ) → ℕ
  | 0, m => if m = fun i : Fin N => i.1 then 1 else 0
  | k + 1, m => stepUp N (chamberPaths N k) m

lemma strictMono_ge_idx {N : ℕ} {m : Fin N → ℕ} (hm : StrictMono m) :
    ∀ i : Fin N, i.1 ≤ m i := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : m ⟨k, by omega⟩ < m ⟨k + 1, hi⟩ := hm (by simp [Fin.lt_def])
    have hih := ih (by omega)
    dsimp at hih ⊢
    omega

lemma chamberPaths_support {N : ℕ} :
    ∀ k m, chamberPaths N k m ≠ 0 →
      StrictMono m ∧ (∑ i : Fin N, (m i - i.1)) = k ∧ ∀ i : Fin N, m i < N + k
  | 0, m, h => by
    simp only [chamberPaths, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    subst h
    exact ⟨fun a b hab => hab, by simp, fun i => by dsimp; have := i.isLt; omega⟩
  | k + 1, m, h => by
    unfold chamberPaths stepUp at h
    split_ifs at h with hm
    · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at hi with hpos
      · obtain ⟨hm', hsum', hlt'⟩ := chamberPaths_support k _ hi
        have hidx := strictMono_ge_idx hm
        have hsum : ∑ j : Fin N, (m j - j.1) = k + 1 := by
          have hdiff : ∑ j : Fin N, (Function.update m i (m i - 1) j - j.1) + 1 =
              ∑ j : Fin N, (m j - j.1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update m i (m i - 1) j - j.1) =
                ∑ j ∈ Finset.univ.erase i, (m j - j.1) :=
              Finset.sum_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hmi : i.1 < m i := by
              have h1 := strictMono_ge_idx hm' i
              rw [Function.update_self] at h1; omega
            rw [hrest, Function.update_self]; omega
          omega
        refine ⟨hm, hsum, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; have := hlt' j; rw [Function.update_self] at this; omega
        · have := hlt' j; rw [Function.update_of_ne hj] at this; omega
      · exact (hi rfl).elim
    · exact (h rfl).elim

private lemma invFactKernel_step (j k : ℕ) :
    (if k = 0 then (0 : ℝ) else invFactKernel j (k - 1)) = ((k : ℝ) - (j : ℝ)) * invFactKernel j k := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, Nat.cast_zero, zero_sub]
    by_cases hj : j = 0
    · subst hj; simp [invFactKernel]
    · simp [invFactKernel, show ¬ (j ≤ 0) by omega]
  · simp only [hk, ↓reduceIte, invFactKernel]
    by_cases h1 : j ≤ k - 1
    · have h2 : j ≤ k := by omega
      simp only [h1, h2, ↓reduceIte]
      have hfac : k - j = (k - 1 - j) + 1 := by omega
      rw [hfac, Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((k - 1 - j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (((k - 1 - j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : (k : ℝ) - (j : ℝ) = ((k - 1 - j + 1 : ℕ) : ℝ) := by
        have : k = (k - 1 - j + 1) + j := by omega
        have hcast : (k : ℝ) = ((k - 1 - j + 1 : ℕ) : ℝ) + (j : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub]; field_simp [hne1, hne2]
    · by_cases h2 : j ≤ k
      · have hjk : j = k := by omega
        subst hjk; simp [h1]
      · simp [h1, h2]

private lemma det_invFact_recurrence {N : ℕ} (m : Fin N → ℕ) :
    (∑ i : Fin N, if m i = 0 then (0 : ℝ) else
        (Matrix.of fun j r : Fin N => invFactKernel j.1 (Function.update m i (m i - 1) r)).det) =
      ((∑ i : Fin N, (m i : ℝ)) - (∑ j : Fin N, (j.1 : ℝ))) *
        (Matrix.of fun j r : Fin N => invFactKernel j.1 (m r)).det := by
  have hterm : ∀ i : Fin N,
      (if m i = 0 then (0 : ℝ) else
          (Matrix.of fun j r : Fin N => invFactKernel j.1 (Function.update m i (m i - 1) r)).det) =
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((m i : ℝ) - ((σ i).1 : ℝ)) * ∏ r : Fin N, invFactKernel (σ r).1 (m r)) := by
    intro i
    have hdet_eq : ∀ σ : Equiv.Perm (Fin N),
        (if m i = 0 then (0 : ℝ) else ∏ r : Fin N, invFactKernel (σ r).1 (Function.update m i (m i - 1) r)) =
          ((m i : ℝ) - ((σ i).1 : ℝ)) * ∏ r : Fin N, invFactKernel (σ r).1 (m r) := by
      intro σ
      have hrest : ∀ r ∈ Finset.univ.erase i,
          invFactKernel (σ r).1 (Function.update m i (m i - 1) r) = invFactKernel (σ r).1 (m r) :=
        fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      by_cases hmi : m i = 0
      · simp only [hmi, ↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hmi, Nat.cast_zero]
        have hstep := invFactKernel_step (σ i).1 0
        simp only [↓reduceIte, Nat.cast_zero] at hstep
        rw [← mul_assoc, ← hstep, zero_mul]
      · simp only [hmi, ↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ) (fun r => invFactKernel (σ r).1 (m r)) (Finset.mem_univ i),
          Finset.prod_congr rfl hrest, Function.update_self]
        have hstep := invFactKernel_step (σ i).1 (m i)
        simp only [hmi, ↓reduceIte] at hstep
        rw [hstep, mul_assoc]
    by_cases hmi : m i = 0
    · simp only [hmi, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      have h0 := hdet_eq σ; simp only [hmi, ↓reduceIte] at h0; rw [← h0, mul_zero]
    · simp only [hmi, ↓reduceIte, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h0 := hdet_eq σ; simp only [hmi, ↓reduceIte] at h0
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply, h0]
  simp_rw [hterm]
  rw [Finset.sum_comm, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_sub_distrib]
  have hsig : (∑ x : Fin N, ((σ x).1 : ℝ)) = ∑ j : Fin N, (j.1 : ℝ) :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [hsig]; ring

private lemma det_invFact_eq_chamberPaths {N : ℕ} :
    ∀ k (m : Fin N → ℕ), StrictMono m → (∑ i : Fin N, (m i - i.1)) = k →
      (Matrix.of fun j r : Fin N => invFactKernel j.1 (m r)).det =
        (chamberPaths N k m : ℝ) / (k.factorial : ℝ)
  | 0, m, hm, hsum => by
    have hidx := strictMono_ge_idx hm
    have hm_eq : m = fun i : Fin N => i.1 := by
      funext i
      have h0 : m i - i.1 = 0 := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have := hidx i; omega
    subst hm_eq
    simp only [chamberPaths, ↓reduceIte, Nat.cast_one, Nat.factorial_zero, div_one]
    have htri : (Matrix.of fun j r : Fin N => invFactKernel j.1 r.1).BlockTriangular id := by
      intro j r hlt
      simp only [Matrix.of_apply, invFactKernel, if_neg (show ¬ (j.1 ≤ r.1) by exact not_le.mpr hlt)]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => by simp [invFactKernel]
  | k + 1, m, hm, hsum => by
    have hrec := det_invFact_recurrence m
    have hidx := strictMono_ge_idx hm
    have hsumR : (∑ i : Fin N, (m i : ℝ)) - (∑ j : Fin N, (j.1 : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      have hnat : ∑ i : Fin N, (m i - i.1) + ∑ j : Fin N, j.1 = ∑ i : Fin N, m i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hidx i)
      have hcast : ((k + 1 : ℕ) : ℝ) + ∑ j : Fin N, (j.1 : ℝ) = ∑ i : Fin N, (m i : ℝ) := by
        rw [← hsum]; exact_mod_cast hnat
      linarith
    rw [hsumR] at hrec
    have hlhs : (∑ i : Fin N, if m i = 0 then (0 : ℝ) else
        (Matrix.of fun j r : Fin N => invFactKernel j.1 (Function.update m i (m i - 1) r)).det) =
        (chamberPaths N (k + 1) m : ℝ) / (k.factorial : ℝ) := by
      rw [chamberPaths, stepUp, if_pos hm, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpos : 0 < m i
      · have hne0 : m i ≠ 0 := by omega
        simp only [hne0, hpos, ↓reduceIte]
        by_cases hsm : StrictMono (Function.update m i (m i - 1))
        · have hsum' : ∑ j : Fin N, (Function.update m i (m i - 1) j - j.1) = k := by
            have hdiff : ∑ j : Fin N, (Function.update m i (m i - 1) j - j.1) + 1 =
                ∑ j : Fin N, (m j - j.1) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update m i (m i - 1) j - j.1) =
                  ∑ j ∈ Finset.univ.erase i, (m j - j.1) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              have hmi : i.1 < m i := by
                have h1 := strictMono_ge_idx hsm i; rw [Function.update_self] at h1; omega
              rw [hrest, Function.update_self]; omega
            omega
          exact det_invFact_eq_chamberPaths k _ hsm hsum'
        · have hzero_cp : chamberPaths N k (Function.update m i (m i - 1)) = 0 :=
            by_contra fun hne => hsm (chamberPaths_support k _ hne).1
          rw [hzero_cp, Nat.cast_zero, zero_div]
          have heq_col : ∃ a : Fin N, a ≠ i ∧ Function.update m i (m i - 1) a = m i - 1 := by
            by_contra hno; push Not at hno
            refine hsm fun a b hab => ?_
            by_cases ha : a = i
            · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']; have := hm hab; omega
            · by_cases hb : b = i
              · subst hb; rw [Function.update_self, Function.update_of_ne ha]
                have h1 := hm hab
                have h2 := hno a ha
                rw [Function.update_of_ne ha] at h2
                omega
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hm hab
          obtain ⟨a, hne, ha⟩ := heq_col
          exact Matrix.det_zero_of_column_eq hne fun j => by
            simp only [Matrix.of_apply, ha, Function.update_self]
      · have h0 : m i = 0 := by omega
        simp [h0]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hlhs] at hrec
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), ← div_div, eq_div_iff hne]
    linarith

lemma det_besselGram_submatrix {N M : ℕ} (β : ℝ) {m : Fin N → Fin M} (hm : StrictMono m) :
    ((besselGramMat N M β).submatrix id m).det =
      (β / 2) ^ (∑ i : Fin N, ((m i).1 - i.1)) *
        ((chamberPaths N (∑ i : Fin N, ((m i).1 - i.1)) (fun i => (m i).1) : ℝ) /
          ((∑ i : Fin N, ((m i).1 - i.1)).factorial : ℝ)) := by
  have hmN : StrictMono (fun i : Fin N => (m i).1) := fun a b hab => hm hab
  rw [← det_invFact_eq_chamberPaths _ _ hmN rfl]
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, besselGramMat, Matrix.of_apply,
    id_eq]
  by_cases hall : ∀ i : Fin N, (σ i).1 ≤ (m i).1
  · have hprod : (∏ i : Fin N, besselGramEntry β (σ i).1 (m i).1) =
        (β / 2) ^ (∑ i : Fin N, ((m i).1 - i.1)) * ∏ i : Fin N, invFactKernel (σ i).1 (m i).1 := by
      have hpt : ∀ i : Fin N, besselGramEntry β (σ i).1 (m i).1 =
          (β / 2) ^ ((m i).1 - (σ i).1) * invFactKernel (σ i).1 (m i).1 := fun i => by
        simp [besselGramEntry, invFactKernel, hall i, div_eq_mul_inv]
      simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hidx := strictMono_ge_idx hmN
      have h1 : ∑ i : Fin N, ((m i).1 - (σ i).1) + ∑ i : Fin N, (σ i).1 = ∑ i : Fin N, (m i).1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
      have h2 : ∑ i : Fin N, ((m i).1 - i.1) + ∑ i : Fin N, i.1 = ∑ i : Fin N, (m i).1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hidx i)
      have h3 : ∑ i : Fin N, (σ i).1 = ∑ i : Fin N, i.1 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
      omega
    rw [hprod]; ring
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h1 : besselGramEntry β (σ i).1 (m i).1 = 0 := by simp [besselGramEntry, not_le.mpr hi]
    have h2 : invFactKernel (σ i).1 (m i).1 = 0 := by simp [invFactKernel, not_le.mpr hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h1, Finset.prod_eq_zero (Finset.mem_univ i) h2]
    ring

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
