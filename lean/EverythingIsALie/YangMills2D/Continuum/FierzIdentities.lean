/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.GroupCharacters

/-!
# Exact All-`N` `U(N)` and `SU(N)` Orthonormal Hermitian Bases, Fierz Identities, and Large-`N` Planar Limit

Constructs explicit orthonormal Hermitian generator bases of `u(N)` (`N²` generators) and `su(N)`
(`N² - 1` traceless generators) for every `N : ℕ`, normalized by `Tr(T^a T^b) = (1/2) δ_{ab}`, and
proves:

1. Hermiticity, tracelessness of `su(N)`, and exact trace orthonormality (`uNGen_isHermitian`,
   `suNGen_isHermitian`, `suNGen_trace_zero`, `uNGen_orthonormal`, `suNGen_orthonormal`).
2. Exact componentwise and trace Fierz completeness identities (`uN_fierz_completeness`,
   `uN_fierz_trace`, `suN_fierz_completeness`, `suN_fierz_trace`), the fundamental quadratic
   Casimir `∑_a (T^a)² = ((N² - 1) / (2 N)) · I_N` (`suN_fund_casimir`), and the exact `SU(N)` vs.
   `U(N)` non-planar difference (`suN_sub_uN_fierz_trace`).
3. Exact `1 / N²` non-planar suppression and large-`N` planar Makeenko–Migdal factorization limit
   on unitary matrices `U_N, V_N ∈ U(N)` (`unitary_norm_trace_div_le_one`,
   `suN_fierz_largeN_nonplanar_bound`, `tendsto_suN_fierz_largeN_planar`).
-/

namespace EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.CompactLie
open scoped Matrix Real BigOperators
open EverythingIsALie.Lie
noncomputable section

/-! ### 1. Explicit Orthonormal Hermitian Bases of `u(N)` and `su(N)` -/

/-- Ordered off-diagonal index pairs `{(p, q) | p < q}` in `Fin N × Fin N`. -/
abbrev OffDiagPair (N : ℕ) := { pq : Fin N × Fin N // pq.1 < pq.2 }
/-- Index set of the `N²` orthonormal Hermitian generators of `u(N)`. -/
abbrev UNGenIdx (N : ℕ) := Fin N ⊕ OffDiagPair N ⊕ OffDiagPair N
/-- Index set of the `N² - 1` orthonormal Hermitian traceless generators of `su(N)`. -/
abbrev SUNGenIdx (N : ℕ) := Fin (N - 1) ⊕ OffDiagPair N ⊕ OffDiagPair N

/-- Parameterized off-diagonal Hermitian matrix `c e_{pq} + star(c) e_{qp}` for `p < q`. -/
def offDiagGen (c : ℂ) {N : ℕ} (pq : OffDiagPair N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (if i = pq.1.1 ∧ j = pq.1.2 then c else 0) + (if i = pq.1.2 ∧ j = pq.1.1 then star c else 0)
/-- Symmetric off-diagonal Hermitian generator `(e_{pq} + e_{qp}) / 2` for `p < q`. -/
def offDiagSymGen {N : ℕ} (pq : OffDiagPair N) : Matrix (Fin N) (Fin N) ℂ := offDiagGen (1 / 2 : ℂ) pq
/-- Antisymmetric off-diagonal Hermitian generator `(-i e_{pq} + i e_{qp}) / 2` for `p < q`. -/
def offDiagAntiGen {N : ℕ} (pq : OffDiagPair N) : Matrix (Fin N) (Fin N) ℂ := offDiagGen (-(Complex.I / 2)) pq
/-- Diagonal `u(N)` Hermitian generator `(1 / √2) e_{rr}`. -/
def uNDiagGen {N : ℕ} (r : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = r ∧ j = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

private def suNCartanEntry (m r : ℕ) : ℝ :=
  if r ≤ m then 1 / Real.sqrt (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2))
  else if r = m + 1 then -(((m : ℝ) + 1) / Real.sqrt (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2)))
  else 0

/-- Cartan diagonal `su(N)` Hermitian generator `H_m` (`m : Fin (N - 1)`), normalized to `Tr(H_m²) = 1/2`. -/
def suNCartanGen {N : ℕ} (m : Fin (N - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = j then (suNCartanEntry m.1 i.1 : ℂ) else 0

/-- Explicit orthonormal Hermitian basis of `u(N)` normalized by `Tr(T^a T^b) = (1/2) δ_{ab}`. -/
def uNGen (N : ℕ) : UNGenIdx N → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl r => uNDiagGen r
  | Sum.inr (Sum.inl pq) => offDiagSymGen pq
  | Sum.inr (Sum.inr pq) => offDiagAntiGen pq

/-- Explicit orthonormal traceless Hermitian basis of `su(N)` normalized by `Tr(T^a T^b) = (1/2) δ_{ab}`. -/
def suNGen (N : ℕ) : SUNGenIdx N → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl m => suNCartanGen m
  | Sum.inr (Sum.inl pq) => offDiagSymGen pq
  | Sum.inr (Sum.inr pq) => offDiagAntiGen pq

private lemma offDiagGen_conjTranspose (c : ℂ) {N : ℕ} (pq : OffDiagPair N) : (offDiagGen c pq)ᴴ = offDiagGen c pq := by
  ext i j
  simp only [Matrix.conjTranspose_apply, offDiagGen, Matrix.of_apply, star_add, apply_ite star, star_zero, star_star]
  rw [add_comm]; simp [and_comm]

theorem uNGen_isHermitian (N : ℕ) (a : UNGenIdx N) : (uNGen N a)ᴴ = uNGen N a := by
  rcases a with r | pq | pq
  · ext i j
    simp only [Matrix.conjTranspose_apply, uNGen, uNDiagGen, Matrix.of_apply, apply_ite star, star_zero]
    by_cases h : i = r ∧ j = r
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h, show ¬ (j = r ∧ i = r) from fun ⟨a, b⟩ => h ⟨b, a⟩]
  · exact offDiagGen_conjTranspose _ pq
  · exact offDiagGen_conjTranspose _ pq

theorem suNGen_isHermitian (N : ℕ) (a : SUNGenIdx N) : (suNGen N a)ᴴ = suNGen N a := by
  rcases a with m | pq | pq
  · ext i j
    simp only [Matrix.conjTranspose_apply, suNGen, suNCartanGen, Matrix.of_apply, apply_ite star, star_zero]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · exact offDiagGen_conjTranspose _ pq
  · exact offDiagGen_conjTranspose _ pq

private lemma offDiagGen_diag_zero (c : ℂ) {N : ℕ} (pq : OffDiagPair N) (i : Fin N) : offDiagGen c pq i i = 0 := by
  simp only [offDiagGen, Matrix.of_apply]; have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  simp [show ¬ (i = pq.1.1 ∧ i = pq.1.2) from fun ⟨a, b⟩ => hne (a.symm.trans b),
    show ¬ (i = pq.1.2 ∧ i = pq.1.1) from fun ⟨a, b⟩ => hne (b.symm.trans a)]

private lemma sum_suNCartanEntry_zero {N m : ℕ} (hm : m + 1 < N) :
    ∑ r ∈ Finset.range N, suNCartanEntry m r = 0 := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 2 ≤ N)) (fun r _ hr => by
    simp only [Finset.mem_range, not_lt] at hr; simp only [suNCartanEntry]; split_ifs <;> first | rfl | omega),
    Finset.sum_range_succ, show suNCartanEntry m (m + 1) =
      -(((m : ℝ) + 1) / Real.sqrt (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) by simp [suNCartanEntry]]
  rw [Finset.sum_congr rfl (g := fun _ => 1 / Real.sqrt (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) fun r hr => by
    simp only [Finset.mem_range] at hr; simp only [suNCartanEntry, if_pos (Nat.lt_succ_iff.mp hr)]]
  simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_suNCartanEntry_ortho_lt {N m₁ m₂ : ℕ} (hm₁ : m₁ + 1 < N) (hlt : m₁ < m₂) :
    ∑ r ∈ Finset.range N, suNCartanEntry m₁ r * suNCartanEntry m₂ r = 0 := by
  have hconst : ∀ r ∈ Finset.range N, suNCartanEntry m₁ r * suNCartanEntry m₂ r =
      (1 / Real.sqrt (2 * ((m₂ : ℝ) + 1) * ((m₂ : ℝ) + 2))) * suNCartanEntry m₁ r := fun r _ => by
    by_cases hr : r ≤ m₁ + 1
    · simp only [suNCartanEntry, if_pos (by omega : r ≤ m₂)]; ring
    · have h0 : suNCartanEntry m₁ r = 0 := by simp only [suNCartanEntry]; split_ifs <;> first | rfl | omega
      rw [h0, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_suNCartanEntry_zero hm₁, mul_zero]

private lemma sum_suNCartanEntry_ortho {N m₁ m₂ : ℕ} (hm₁ : m₁ + 1 < N) (hm₂ : m₂ + 1 < N) :
    ∑ r ∈ Finset.range N, suNCartanEntry m₁ r * suNCartanEntry m₂ r =
      if m₁ = m₂ then (1 / 2 : ℝ) else 0 := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · rw [if_neg (ne_of_lt hlt)]; exact sum_suNCartanEntry_ortho_lt hm₁ hlt
  · rw [if_pos rfl]
    have hsub : Finset.range (m₁ + 2) ⊆ Finset.range N := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun r _ hr => by
      simp only [Finset.mem_range, not_lt] at hr
      have h0 : suNCartanEntry m₁ r = 0 := by simp only [suNCartanEntry]; split_ifs <;> first | rfl | omega
      rw [h0, zero_mul]), Finset.sum_range_succ]
    have hfirst : ∑ r ∈ Finset.range (m₁ + 1), suNCartanEntry m₁ r * suNCartanEntry m₁ r =
        ((m₁ : ℝ) + 1) * (1 / (2 * ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 2))) := by
      calc ∑ r ∈ Finset.range (m₁ + 1), suNCartanEntry m₁ r * suNCartanEntry m₁ r
          = ∑ _r ∈ Finset.range (m₁ + 1), (1 / (2 * ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 2))) :=
            Finset.sum_congr rfl fun r hr => by
              simp only [Finset.mem_range] at hr
              rw [suNCartanEntry, if_pos (Nat.lt_succ_iff.mp hr), one_div_mul_one_div,
                Real.mul_self_sqrt (by positivity)]
        _ = ((m₁ : ℝ) + 1) * (1 / (2 * ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 2))) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hlast : suNCartanEntry m₁ (m₁ + 1) * suNCartanEntry m₁ (m₁ + 1) =
        ((m₁ : ℝ) + 1) ^ 2 / (2 * ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 2)) := by
      simp only [suNCartanEntry, show ¬ (m₁ + 1 ≤ m₁) by omega, ↓reduceIte]
      rw [neg_mul_neg, div_mul_div_comm, ← sq, Real.mul_self_sqrt (by positivity)]
    rw [hfirst, hlast]; field_simp [(by positivity : (m₁ : ℝ) + 1 ≠ 0), (by positivity : (m₁ : ℝ) + 2 ≠ 0)]; ring
  · rw [if_neg (ne_of_gt hgt), Finset.sum_congr rfl fun r _ => mul_comm (suNCartanEntry m₁ r) _]
    exact sum_suNCartanEntry_ortho_lt hm₂ hgt

/-- Every `su(N)` generator `suNGen N a` is traceless (`Tr(T^a) = 0`). -/
theorem suNGen_trace_zero (N : ℕ) (a : SUNGenIdx N) : (suNGen N a).trace = 0 := by
  rcases a with m | pq | pq
  · have hm : m.1 + 1 < N := by have := m.2; omega
    simp only [suNGen, suNCartanGen, Matrix.trace, Matrix.diag, Matrix.of_apply, ↓reduceIte]
    rw [← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range (fun r => suNCartanEntry m.1 r) N,
      sum_suNCartanEntry_zero hm, Complex.ofReal_zero]
  · exact Finset.sum_eq_zero fun i _ => offDiagGen_diag_zero _ pq i
  · exact Finset.sum_eq_zero fun i _ => offDiagGen_diag_zero _ pq i

private lemma sum_pair_ite_eq {N : ℕ} (a b : Fin N) (v : ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i = a ∧ j = b then v else 0) = v := by
  rw [Finset.sum_eq_single a (fun i _ hia => Finset.sum_eq_zero fun j _ => if_neg fun h => hia h.1)
    (fun h => (h (Finset.mem_univ a)).elim)]
  rw [Finset.sum_eq_single b (fun j _ hjb => if_neg fun h => hjb h.2) (fun h => (h (Finset.mem_univ b)).elim)]
  simp

private lemma trace_mul_offDiagGen (c₁ c₂ : ℂ) {N : ℕ} (pq rs : OffDiagPair N) :
    (offDiagGen c₁ pq * offDiagGen c₂ rs).trace =
      if pq = rs then c₁ * star c₂ + star c₁ * c₂ else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, offDiagGen, Matrix.of_apply]
  have hpq : pq.1.1 < pq.1.2 := pq.2; have hrs : rs.1.1 < rs.1.2 := rs.2
  have hterm : ∀ i j : Fin N,
      ((if i = pq.1.1 ∧ j = pq.1.2 then c₁ else 0) + (if i = pq.1.2 ∧ j = pq.1.1 then star c₁ else 0)) *
      ((if j = rs.1.1 ∧ i = rs.1.2 then c₂ else 0) + (if j = rs.1.2 ∧ i = rs.1.1 then star c₂ else 0)) =
      (if i = pq.1.1 ∧ j = pq.1.2 ∧ pq = rs then c₁ * star c₂ else 0) +
      (if i = pq.1.2 ∧ j = pq.1.1 ∧ pq = rs then star c₁ * c₂ else 0) := fun i j => by
    by_cases h1 : i = pq.1.1 ∧ j = pq.1.2
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬ (pq.1.1 = pq.1.2 ∧ pq.1.2 = pq.1.1) := fun h => (ne_of_lt hpq) h.1
      by_cases heq : pq = rs
      · subst heq; simp [ne_of_lt hpq, ne_of_gt hpq]
      · have h3 : ¬ (pq.1.2 = rs.1.1 ∧ pq.1.1 = rs.1.2) := fun ⟨ha, hb⟩ => by omega
        have h4 : ¬ (pq.1.2 = rs.1.2 ∧ pq.1.1 = rs.1.1) := fun ⟨ha, hb⟩ => heq (Subtype.ext (Prod.ext hb ha))
        simp [h2, h3, h4, heq]
    · by_cases h2 : i = pq.1.2 ∧ j = pq.1.1
      · rcases h2 with ⟨rfl, rfl⟩
        by_cases heq : pq = rs
        · subst heq; simp [ne_of_lt hpq, ne_of_gt hpq]
        · have h3 : ¬ (pq.1.1 = rs.1.1 ∧ pq.1.2 = rs.1.2) := fun ⟨ha, hb⟩ => heq (Subtype.ext (Prod.ext ha hb))
          have h4 : ¬ (pq.1.1 = rs.1.2 ∧ pq.1.2 = rs.1.1) := fun ⟨ha, hb⟩ => by omega
          simp [h1, h3, h4, heq]
      · have h1' : ¬ (i = pq.1.1 ∧ j = pq.1.2 ∧ pq = rs) := fun h => h1 ⟨h.1, h.2.1⟩
        have h2' : ¬ (i = pq.1.2 ∧ j = pq.1.1 ∧ pq = rs) := fun h => h2 ⟨h.1, h.2.1⟩
        simp [h1, h2, h1', h2']
  simp_rw [hterm]
  by_cases heq : pq = rs
  · subst heq; rw [if_pos rfl]; simp_rw [and_true, Finset.sum_add_distrib, sum_pair_ite_eq]
  · simp [heq]

private lemma trace_mul_diag_offDiag {N : ℕ} (D A : Matrix (Fin N) (Fin N) ℂ)
    (hD : ∀ i j, i ≠ j → D i j = 0) (hA : ∀ i, A i i = 0) : (D * A).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [hA i, mul_zero]
  · rw [hD i j hij, zero_mul]

private lemma offDiag_orthonormal {N : ℕ} (a b : OffDiagPair N ⊕ OffDiagPair N) :
    ((match a with | Sum.inl pq => offDiagSymGen pq | Sum.inr pq => offDiagAntiGen pq) *
     (match b with | Sum.inl rs => offDiagSymGen rs | Sum.inr rs => offDiagAntiGen rs)).trace =
      if a = b then (1 / 2 : ℂ) else 0 := by
  rcases a with pq | pq <;> rcases b with rs | rs
  · simp only [offDiagSymGen, trace_mul_offDiagGen, Sum.inl.injEq]; split_ifs <;> norm_num
  · simp only [offDiagSymGen, offDiagAntiGen, trace_mul_offDiagGen, Sum.inl_ne_inr, ↓reduceIte]
    split_ifs <;> simp; ring
  · simp only [offDiagSymGen, offDiagAntiGen, trace_mul_offDiagGen, Sum.inr_ne_inl, ↓reduceIte]
    split_ifs <;> simp; ring
  · simp only [offDiagAntiGen, trace_mul_offDiagGen, Sum.inr.injEq]
    split_ifs
    · simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, star_ofNat]
      ring_nf; rw [Complex.I_sq]; norm_num
    · rfl

/-- Exact orthonormality `Tr(T^a T^b) = (1/2) δ_{ab}` of the `u(N)` basis for all `N`. -/
theorem uNGen_orthonormal (N : ℕ) (a b : UNGenIdx N) :
    (uNGen N a * uNGen N b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  have hD : ∀ r : Fin N, ∀ i j, i ≠ j → uNDiagGen r i j = 0 := fun r i j hij => by
    simp only [uNDiagGen, Matrix.of_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hij rfl).elim
  rcases a with r | oa <;> rcases b with s | ob
  · simp only [uNGen, uNDiagGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Sum.inl.injEq]
    have hterm : ∀ i j : Fin N,
        (if i = r ∧ j = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
        (if j = s ∧ i = s then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
        if i = r ∧ j = r ∧ r = s then (1 / 2 : ℂ) else 0 := fun i j => by
      by_cases h : i = r ∧ j = r ∧ r = s
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, ← Complex.ofReal_mul, one_div_mul_one_div,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      · split_ifs with h1 h2
        · exact (h ⟨h1.1, h1.2, h1.1.symm.trans h2.2⟩).elim
        all_goals simp
    simp_rw [hterm]
    by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl]; simp_rw [and_true]; exact sum_pair_ite_eq r r (1 / 2 : ℂ)
    · simp [hrs]
  · simp only [uNGen, Sum.inl_ne_inr, ↓reduceIte]
    rcases ob with rs | rs <;> exact trace_mul_diag_offDiag _ _ (hD r) (offDiagGen_diag_zero _ rs)
  · simp only [uNGen, Sum.inr_ne_inl, ↓reduceIte]; rw [Matrix.trace_mul_comm]
    rcases oa with pq | pq <;> exact trace_mul_diag_offDiag _ _ (hD s) (offDiagGen_diag_zero _ pq)
  · have h := offDiag_orthonormal oa ob
    rcases oa with pq | pq <;> rcases ob with rs | rs <;> simpa [uNGen] using h

/-- Exact orthonormality `Tr(T^a T^b) = (1/2) δ_{ab}` of the `su(N)` basis for all `N`. -/
theorem suNGen_orthonormal (N : ℕ) (a b : SUNGenIdx N) :
    (suNGen N a * suNGen N b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  have hD : ∀ m : Fin (N - 1), ∀ i j, i ≠ j → suNCartanGen m i j = 0 := fun m i j hij => by
    simp [suNCartanGen, hij]
  rcases a with m₁ | oa <;> rcases b with m₂ | ob
  · have hm₁ : m₁.1 + 1 < N := by have := m₁.2; omega
    have hm₂ : m₂.1 + 1 < N := by have := m₂.2; omega
    simp only [suNGen, suNCartanGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Sum.inl.injEq]
    have hdiag : ∀ i : Fin N, ∑ j : Fin N,
        (if i = j then (suNCartanEntry m₁.1 i.1 : ℂ) else 0) *
        (if j = i then (suNCartanEntry m₂.1 j.1 : ℂ) else 0) =
        ((suNCartanEntry m₁.1 i.1 * suNCartanEntry m₂.1 i.1 : ℝ) : ℂ) := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun h => (h (Finset.mem_univ i)).elim)]; simp
    simp_rw [hdiag, ← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range (fun r => suNCartanEntry m₁.1 r * suNCartanEntry m₂.1 r) N,
      sum_suNCartanEntry_ortho hm₁ hm₂]
    by_cases h : m₁ = m₂
    · subst h; simp
    · have hne : m₁.1 ≠ m₂.1 := fun heq => h (Fin.ext heq)
      simp [h, hne]
  · simp only [suNGen, Sum.inl_ne_inr, ↓reduceIte]
    rcases ob with rs | rs <;> exact trace_mul_diag_offDiag _ _ (hD m₁) (offDiagGen_diag_zero _ rs)
  · simp only [suNGen, Sum.inr_ne_inl, ↓reduceIte]; rw [Matrix.trace_mul_comm]
    rcases oa with pq | pq <;> exact trace_mul_diag_offDiag _ _ (hD m₂) (offDiagGen_diag_zero _ pq)
  · have h := offDiag_orthonormal oa ob
    rcases oa with pq | pq <;> rcases ob with rs | rs <;> simpa [suNGen] using h

/-! ### 2. Exact `U(N)` and `SU(N)` Fierz Completeness and Trace Identities -/

private lemma sum_offDiag_fierz (N : ℕ) (i j k l : Fin N) :
    (∑ pq : OffDiagPair N, offDiagSymGen pq i j * offDiagSymGen pq k l) +
    (∑ pq : OffDiagPair N, offDiagAntiGen pq i j * offDiagAntiGen pq k l) =
      if i ≠ j ∧ i = l ∧ j = k then (1 / 2 : ℂ) else 0 := by
  rw [← Finset.sum_add_distrib]
  have hpair : ∀ pq : OffDiagPair N,
      offDiagSymGen pq i j * offDiagSymGen pq k l + offDiagAntiGen pq i j * offDiagAntiGen pq k l =
      if ((pq.1.1 = i ∧ pq.1.2 = j) ∨ (pq.1.1 = j ∧ pq.1.2 = i)) ∧ i = l ∧ j = k then (1 / 2 : ℂ) else 0 := fun pq => by
    simp only [offDiagSymGen, offDiagAntiGen, offDiagGen, Matrix.of_apply,
      star_neg, star_div₀, Complex.star_def, Complex.conj_I, star_ofNat, star_one]
    have hpq : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    by_cases h1 : i = pq.1.1 ∧ j = pq.1.2
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases h2 : k = pq.1.2 ∧ l = pq.1.1
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [hpq, hpq.symm, ↓reduceIte, add_zero, zero_add, and_self, true_or]
        ring_nf; rw [Complex.I_sq]; norm_num
      · by_cases h3 : k = pq.1.1 ∧ l = pq.1.2
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [hpq, hpq.symm, and_false, ↓reduceIte, add_zero, and_self]
          ring_nf; rw [Complex.I_sq]; norm_num
        · have hne : ¬ (pq.1.1 = l ∧ pq.1.2 = k) := fun ⟨hl, hk⟩ => h2 ⟨hk.symm, hl.symm⟩
          simp [hpq, h2, h3, hne]
    · by_cases h2 : i = pq.1.2 ∧ j = pq.1.1
      · rcases h2 with ⟨rfl, rfl⟩
        by_cases h3 : k = pq.1.1 ∧ l = pq.1.2
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [hpq, hpq.symm, ↓reduceIte, zero_add, add_zero, and_self, or_true]
          ring_nf; rw [Complex.I_sq]; norm_num
        · by_cases h4 : k = pq.1.2 ∧ l = pq.1.1
          · rcases h4 with ⟨rfl, rfl⟩
            simp only [hpq, hpq.symm, and_false, ↓reduceIte, zero_add, and_self]
            ring_nf; rw [Complex.I_sq]; norm_num
          · have hne : ¬ (pq.1.2 = l ∧ pq.1.1 = k) := fun ⟨hl, hk⟩ => h3 ⟨hk.symm, hl.symm⟩
            simp [hpq.symm, h3, h4, hne]
      · have hne : ¬ ((pq.1.1 = i ∧ pq.1.2 = j) ∨ (pq.1.1 = j ∧ pq.1.2 = i)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h1 ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩
        simp [h1, h2, hne]
  simp_rw [hpair]
  by_cases hcond : i ≠ j ∧ i = l ∧ j = k
  · rcases hcond with ⟨hij, rfl, rfl⟩
    rw [if_pos ⟨hij, rfl, rfl⟩]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Finset.sum_eq_single (⟨(i, j), hlt⟩ : OffDiagPair N)
        (fun pq _ hne => if_neg fun ⟨hor, _, _⟩ => hne (Subtype.ext <| hor.elim (fun ⟨h1, h2⟩ => Prod.ext h1 h2)
          fun ⟨h1, h2⟩ => (lt_asymm hlt (h1 ▸ h2 ▸ pq.2)).elim)) (fun h => (h (Finset.mem_univ _)).elim)]; simp
    · rw [Finset.sum_eq_single (⟨(j, i), hgt⟩ : OffDiagPair N)
        (fun pq _ hne => if_neg fun ⟨hor, _, _⟩ => hne (Subtype.ext <| hor.elim
          (fun ⟨h1, h2⟩ => (lt_asymm hgt (h1 ▸ h2 ▸ pq.2)).elim) fun ⟨h1, h2⟩ => Prod.ext h1 h2))
        (fun h => (h (Finset.mem_univ _)).elim)]; simp
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun pq _ => if_neg fun ⟨hor, hil, hjk⟩ =>
      hcond ⟨hor.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ne_of_lt pq.2) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ne_of_gt pq.2), hil, hjk⟩

private lemma sum_suNCartanEntry_mul :
    ∀ (N : ℕ), 1 ≤ N → ∀ (r s : ℕ), r < N → s < N →
      ∑ m ∈ Finset.range (N - 1), suNCartanEntry m r * suNCartanEntry m s =
        (1 / 2 : ℝ) * ((if r = s then 1 else 0) - 1 / (N : ℝ))
  | 0, hN, _, _, _, _ => by omega
  | 1, _, r, s, hr, hs => by have hr0 : r = 0 := by omega
                             have hs0 : s = 0 := by omega
                             subst hr0; subst hs0; simp
  | N + 2, _, r, s, hr, hs => by
    rw [show N + 2 - 1 = N + 1 by omega, Finset.sum_range_succ]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsqrt : Real.sqrt (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) *
        Real.sqrt (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) = 2 * ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) := by
      rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have hzeroN : ∀ m ∈ Finset.range N, suNCartanEntry m (N + 1) = 0 := fun m hm => by
      simp only [Finset.mem_range] at hm; simp only [suNCartanEntry]; split_ifs <;> first | rfl | omega
    have hmix : ∀ k < N + 1, suNCartanEntry N k * suNCartanEntry N (N + 1) = -1 / (2 * ((N + 2 : ℕ) : ℝ)) := fun k hk => by
      simp only [suNCartanEntry, if_pos (Nat.lt_succ_iff.mp hk), show ¬ (N + 1 ≤ N) by omega, ↓reduceIte]
      rw [mul_neg, div_mul_div_comm, one_mul, hsqrt, h1]; field_simp [hN1, hN2]
    by_cases hr' : r < N + 1
    · by_cases hs' : s < N + 1
      · have hprev := sum_suNCartanEntry_mul (N + 1) (by omega) r s hr' hs'
        rw [Nat.add_sub_cancel] at hprev; rw [hprev]
        have hlast : suNCartanEntry N r * suNCartanEntry N s = 1 / (2 * ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by
          simp only [suNCartanEntry, if_pos (Nat.lt_succ_iff.mp hr'), if_pos (Nat.lt_succ_iff.mp hs'),
            one_div_mul_one_div, hsqrt]
        rw [hlast]; split_ifs <;> (field_simp [hN1, hN2]; rw [hcast]; ring)
      · have hsEq : s = N + 1 := by omega
        subst hsEq
        rw [Finset.sum_eq_zero (fun m hm => by rw [hzeroN m hm, mul_zero]), zero_add, hmix r hr', if_neg (by omega)]; ring
    · have hrEq : r = N + 1 := by omega
      subst hrEq
      rw [Finset.sum_eq_zero (fun m hm => by rw [hzeroN m hm, zero_mul]), zero_add]
      by_cases hs' : s < N + 1
      · rw [mul_comm, hmix s hs', if_neg (by omega)]; ring
      · have hsEq : s = N + 1 := by omega
        subst hsEq
        have hlast : suNCartanEntry N (N + 1) * suNCartanEntry N (N + 1) = ((N + 1 : ℕ) : ℝ) / (2 * ((N + 2 : ℕ) : ℝ)) := by
          simp only [suNCartanEntry, show ¬ (N + 1 ≤ N) by omega, ↓reduceIte]
          rw [neg_mul_neg, div_mul_div_comm, hsqrt, h1]; field_simp [hN1, hN2]
        rw [hlast, if_pos rfl]; field_simp [hN2]; rw [hcast]; ring

/-- **Exact `U(N)` Fierz Completeness Identity** (`Tr(T^a T^b) = (1/2) δ_{ab}`):
`∑_a T^a_{ij} T^a_{kl} = (1/2) δ_{il} δ_{jk}` for all `N : ℕ` and `i, j, k, l : Fin N`. -/
theorem uN_fierz_completeness (N : ℕ) (i j k l : Fin N) :
    ∑ a : UNGenIdx N, uNGen N a i j * uNGen N a k l =
      (1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ r : Fin N, uNDiagGen r i j * uNDiagGen r k l) +
      ((∑ pq : OffDiagPair N, offDiagSymGen pq i j * offDiagSymGen pq k l) +
       (∑ pq : OffDiagPair N, offDiagAntiGen pq i j * offDiagAntiGen pq k l)) = _
  rw [sum_offDiag_fierz]
  have hdiag : ∑ r : Fin N, uNDiagGen r i j * uNDiagGen r k l =
      if i = j ∧ i = l ∧ j = k then (1 / 2 : ℂ) else 0 := by
    by_cases h : i = j ∧ i = l ∧ j = k
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single i
        (fun r _ hri => by simp [uNDiagGen, hri.symm]) (fun h => (h (Finset.mem_univ i)).elim)]
      simp only [uNDiagGen, Matrix.of_apply, and_self, ↓reduceIte, ← Complex.ofReal_mul,
        one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    · rw [if_neg h]; refine Finset.sum_eq_zero fun r _ => ?_; simp only [uNDiagGen, Matrix.of_apply]
      split_ifs with h1 h2
      · exact (h ⟨h1.1.trans h1.2.symm, h1.1.trans h2.2.symm, h1.2.trans h2.1.symm⟩).elim
      all_goals simp
  rw [hdiag]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> by_cases h3 : i = j <;> simp_all

/-- **Exact `SU(N)` Fierz Completeness Identity** (`Tr(T^a T^b) = (1/2) δ_{ab}`):
`∑_a T^a_{ij} T^a_{kl} = (1/2) (δ_{il} δ_{jk} - (1/N) δ_{ij} δ_{kl})` for all `N ≥ 1`. -/
theorem suN_fierz_completeness {N : ℕ} (hN : 1 ≤ N) (i j k l : Fin N) :
    ∑ a : SUNGenIdx N, suNGen N a i j * suNGen N a k l =
      (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ m : Fin (N - 1), suNCartanGen m i j * suNCartanGen m k l) +
      ((∑ pq : OffDiagPair N, offDiagSymGen pq i j * offDiagSymGen pq k l) +
       (∑ pq : OffDiagPair N, offDiagAntiGen pq i j * offDiagAntiGen pq k l)) = _
  rw [sum_offDiag_fierz]
  have hcartan : ∑ m : Fin (N - 1), suNCartanGen m i j * suNCartanGen m k l =
      if i = j ∧ k = l then (1 / 2 : ℂ) * ((if i = k then 1 else 0) - 1 / (N : ℂ)) else 0 := by
    by_cases h : i = j ∧ k = l
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [suNCartanGen, Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [Fin.sum_univ_eq_sum_range (fun m => suNCartanEntry m i.1 * suNCartanEntry m k.1) (N - 1),
        sum_suNCartanEntry_mul N hN i.1 k.1 i.2 k.2]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        simp [hik, hne]
    · rw [if_neg h]; refine Finset.sum_eq_zero fun m _ => ?_; simp only [suNCartanGen, Matrix.of_apply]
      split_ifs with h1 h2
      · exact (h ⟨h1, h2⟩).elim
      all_goals simp
  rw [hcartan]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> by_cases h3 : i = j <;> by_cases h4 : k = l <;>
    (try subst_vars) <;> simp_all

private lemma trace_quad_expand {ι : Type*} [Fintype ι] {N : ℕ}
    (T : ι → Matrix (Fin N) (Fin N) ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : ι, (T a * A * T a * B).trace =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (∑ a : ι, T a i j * T a k l) * (A j k * B l i) := by
  have hexpand : ∀ a : ι, (T a * A * T a * B).trace =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (T a i j * T a k l) * (A j k * B l i) := fun a => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ l : Fin N, (∑ k : Fin N, (∑ j : Fin N, T a i j * A j k) * T a k l) * B l i
        = ∑ l : Fin N, ∑ k : Fin N, ∑ j : Fin N, (T a i j * T a k l) * (A j k * B l i) :=
          Finset.sum_congr rfl fun l _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N, (T a i j * T a k l) * (A j k * B l i) := Finset.sum_comm
      _ = ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N, (T a i j * T a k l) * (A j k * B l i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (T a i j * T a k l) * (A j k * B l i) := Finset.sum_comm
  simp_rw [hexpand]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

private lemma fierz_planar_sum {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      ((1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (A j k * B l i) =
      (1 / 2 : ℂ) * (∑ j : Fin N, A j j) * B i i := by
  have h1 : ∀ j k : Fin N,
      ∑ l : Fin N, ((1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (A j k * B l i) =
      if j = k then (1 / 2 : ℂ) * (A j k * B i i) else 0 := fun j k => by
    rw [Finset.sum_eq_single i (fun l _ hli => by simp [Ne.symm hli]) (fun h => (h (Finset.mem_univ i)).elim)]
    by_cases hjk : j = k <;> simp [hjk]
  simp_rw [h1]
  have h2 : ∀ j : Fin N, ∑ k : Fin N, (if j = k then (1 / 2 : ℂ) * (A j k * B i i) else 0) =
      (1 / 2 : ℂ) * (A j j * B i i) := fun j => by
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Ne.symm hkj]) (fun h => (h (Finset.mem_univ j)).elim)]; simp
  simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- **Exact `U(N)` Trace Fierz Identity (Planar Splitting):**
`∑_a Tr(T^a A T^a B) = (1/2) Tr(A) Tr(B)` for all `N : ℕ` and `A, B : Matrix (Fin N) (Fin N) ℂ`. -/
theorem uN_fierz_trace (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : UNGenIdx N, (uNGen N a * A * uNGen N a * B).trace =
      (1 / 2 : ℂ) * A.trace * B.trace := by
  rw [trace_quad_expand]
  simp_rw [uN_fierz_completeness, fierz_planar_sum, ← Finset.mul_sum]
  rfl

/-- **Exact `SU(N)` Trace Fierz Identity (Finite-`N` Makeenko–Migdal Splitting):**
`∑_a Tr(T^a A T^a B) = (1/2) (Tr(A) Tr(B) - (1/N) Tr(A B))` for all `N ≥ 1`. -/
theorem suN_fierz_trace {N : ℕ} (hN : 1 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : SUNGenIdx N, (suNGen N a * A * suNGen N a * B).trace =
      (1 / 2 : ℂ) * (A.trace * B.trace - (1 / (N : ℂ)) * (A * B).trace) := by
  rw [trace_quad_expand]; simp_rw [suN_fierz_completeness hN]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hinner : ∀ i : Fin N,
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j k * B l i) =
      (1 / 2 : ℂ) * ((∑ j : Fin N, A j j) * B i i - (1 / (N : ℂ)) * (∑ k : Fin N, A i k * B k i)) := fun i => by
    simp_rw [show ∀ j k l : Fin N,
        ((1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j k * B l i) =
        ((1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (A j k * B l i) -
        ((1 / 2 : ℂ) * ((1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j k * B l i) from
      fun _ _ _ => by ring, Finset.sum_sub_distrib, fierz_planar_sum]
    have hB : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((1 / 2 : ℂ) * ((1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j k * B l i) =
        (1 / 2 : ℂ) * ((1 / (N : ℂ)) * (∑ k : Fin N, A i k * B k i)) := by
      rw [Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        rw [if_neg (Ne.symm hji)]; ring) (fun h => (h (Finset.mem_univ i)).elim)]
      rw [Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg (Ne.symm hlk)]; ring)
          (fun h => (h (Finset.mem_univ k)).elim), if_pos rfl, if_pos rfl], ← Finset.mul_sum]; ring
    rw [hB]; ring
  rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Fundamental quadratic Casimir of `su(N)` (`Tr(T^a T^b) = (1/2) δ_{ab}`):
`∑_a (T^a)² = ((N² - 1) / (2 N)) · I_N` (matching `C₂(1/2) = 3/4` at `N = 2`). -/
theorem suN_fund_casimir {N : ℕ} (hN : 1 ≤ N) :
    ∑ a : SUNGenIdx N, suNGen N a * suNGen N a =
      (((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [suN_fierz_completeness hN]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hil : i = l
  · subst hil
    have hterm : ∀ j : Fin N, (1 / 2 : ℂ) * ((if i = i then 1 else 0) * (if True then 1 else 0) -
        (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if j = i then 1 else 0)) =
        (1 / 2 : ℂ) * (1 - if j = i then (1 / (N : ℂ)) else 0) := fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq' Finset.univ i (fun _ => (1 / (N : ℂ))), if_pos (Finset.mem_univ i), if_pos rfl, mul_one]
    field_simp [hN0]
  · rw [if_neg hil, mul_zero]; refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hil]
    · simp [hij]

/-- Exact difference between `SU(N)` and `U(N)` Fierz splittings:
`∑_{su(N)} Tr(T^a A T^a B) - ∑_{u(N)} Tr(T^a A T^a B) = -(1 / (2 N)) Tr(A B)`. -/
theorem suN_sub_uN_fierz_trace {N : ℕ} (hN : 1 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∑ a : SUNGenIdx N, (suNGen N a * A * suNGen N a * B).trace) -
    (∑ a : UNGenIdx N, (uNGen N a * A * uNGen N a * B).trace) =
      -(1 / (2 * (N : ℂ))) * (A * B).trace := by
  rw [suN_fierz_trace hN, uN_fierz_trace]; ring

/-! ### 3. Large-`N` Planar Makeenko–Migdal Factorization Limit on `U(N)` -/

/-- Every unitary matrix `U ∈ U(N)` (`N ≥ 1`) has normalized trace bounded by `1`:
`‖(1 / N) Tr(U)‖ ≤ 1`. -/
theorem unitary_norm_trace_div_le_one {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(1 / (N : ℂ)) * U.1.trace‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div, div_le_one hNpos]
  calc ‖U.1.trace‖ = ‖∑ i : Fin N, U.1 i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖U.1 i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2 i i
    _ = (N : ℝ) := by simp

/-- **Exact `1 / N²` Non-Planar Suppression Bound for `SU(N)` Fierz Splitting on `U(N)`:**
`‖(2 / N²) ∑_a Tr(T^a U T^a V) - ((1/N) Tr U)((1/N) Tr V)‖ ≤ 1 / N²` for all `N ≥ 1`. -/
theorem suN_fierz_largeN_nonplanar_bound {N : ℕ} (hN : 1 ≤ N)
    (U V : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(2 / (N : ℂ) ^ 2) * (∑ a : SUNGenIdx N, (suNGen N a * U.1 * suNGen N a * V.1).trace) -
      ((1 / (N : ℂ)) * U.1.trace) * ((1 / (N : ℂ)) * V.1.trace)‖ ≤ 1 / (N : ℝ) ^ 2 := by
  rw [suN_fierz_trace hN]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (2 / (N : ℂ) ^ 2) * ((1 / 2 : ℂ) * (U.1.trace * V.1.trace - (1 / (N : ℂ)) * (U.1 * V.1).trace)) -
      ((1 / (N : ℂ)) * U.1.trace) * ((1 / (N : ℂ)) * V.1.trace) =
      -(1 / (N : ℂ) ^ 2) * ((1 / (N : ℂ)) * (U * V).1.trace) := by
    change _ = -(1 / (N : ℂ) ^ 2) * ((1 / (N : ℂ)) * (U.1 * V.1).trace)
    field_simp [hN0]; ring
  rw [hdiff, norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (unitary_norm_trace_div_le_one hN (U * V))

/-- **Exact Large-`N` Planar Makeenko–Migdal Factorization Limit:**
for any sequence of unitary matrices `U_N, V_N ∈ U(N)` whose normalized Wilson loops converge
`(1/N) Tr(U_N) → wU` and `(1/N) Tr(V_N) → wV`, the normalized `SU(N)` Fierz splitting converges
to the planar factorized product `wU * wV` as `N → ∞`. -/
theorem tendsto_suN_fierz_largeN_planar (U V : ∀ N : ℕ, Matrix.unitaryGroup (Fin N) ℂ) {wU wV : ℂ}
    (hU : Filter.Tendsto (fun N : ℕ => (1 / (N : ℂ)) * (U N).1.trace) Filter.atTop (nhds wU))
    (hV : Filter.Tendsto (fun N : ℕ => (1 / (N : ℂ)) * (V N).1.trace) Filter.atTop (nhds wV)) :
    Filter.Tendsto
      (fun N : ℕ => (2 / (N : ℂ) ^ 2) * ∑ a : SUNGenIdx N, (suNGen N a * (U N).1 * suNGen N a * (V N).1).trace)
      Filter.atTop (nhds (wU * wV)) := by
  have hprod := hU.mul hV
  have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hdiff_lim : Filter.Tendsto
      (fun N : ℕ => (2 / (N : ℂ) ^ 2) * (∑ a : SUNGenIdx N, (suNGen N a * (U N).1 * suNGen N a * (V N).1).trace) -
        ((1 / (N : ℂ)) * (U N).1.trace) * ((1 / (N : ℂ)) * (V N).1.trace))
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => suN_fierz_largeN_nonplanar_bound hN (U N) (V N)⟩)
      (by simpa [one_div_mul_one_div, sq] using h1.mul h1)
  simpa using hdiff_lim.add hprod

end
end EverythingIsALie.YangMills2D.FierzIdentities
