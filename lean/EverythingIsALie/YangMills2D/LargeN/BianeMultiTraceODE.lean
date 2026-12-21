/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.UNHeatEquation
import EverythingIsALie.YangMills2D.LargeN.BianeMoments
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exact All-Degree `U(N)` Multi-Trace Laplacian and Biane Differential Hierarchy

Computes the exact action of the bi-invariant `U(N)` Casimir–Laplacian `uNGroupLaplacian` on all
trace powers `Tr(W^k)` (`k ≥ 1`) and arbitrary multi-trace products indexed by integer partitions
`L : Nat.Partition D`, and establishes both exact finite-dimensional linear ODE systems on `(0, ∞)`:

1. **Exact `U(N)` Fierz Product Identity (`uN_fierz_trace_mul`):**
   `∑_a Tr(T^a A) Tr(T^a B) = (1 / 2) Tr(A B)` for all `N : ℕ` and `N × N` complex matrices `A, B`.
2. **Exact `U(N)` Laplacian on Trace Powers and Multi-Traces (`uNGroupLaplacian_pow_trace`,
   `uNGroupLaplacian_uNMultiTrace`):**
   splits each normalized trace `τ_k = (1 / N) Tr(W^k)` via Biane's generator `bianeGen` and merges
   distinct trace slots via the `O(1 / N²)` operator `mergeOp`.
3. **Exact Multi-Trace ODEs (`hasDerivAt_uNMultiTraceExpect`, `hasDerivAt_bianeMultiTrace`):**
   for every `D : ℕ`, `L : Nat.Partition D`, `N ≥ 1`, and `t > 0`,
   `d/dt E_{U(N)}(L, t) = bianeGen (E_{U(N)}(·, t)) L + (1 / N²) mergeOp (E_{U(N)}(·, t)) L`
   and `d/dt ν_L(t) = bianeGen (ν_·(t)) L`.
-/

namespace EverythingIsALie.YangMills2D.BianeAllK
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.UNHeatEquation
open EverythingIsALie.YangMills2D.BianeMasterField

noncomputable section

/-! ### 1. Exact `U(N)` Fierz Product Identity and Trace-Power Laplacian -/

/-- Exact `U(N)` Fierz product identity: `∑_a Tr(T^a A) Tr(T^a B) = (1 / 2) Tr(A B)`. -/
theorem uN_fierz_trace_mul (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : UNGenIdx N, (uNGen N a * A).trace * (uNGen N a * B).trace = (1 / 2 : ℂ) * (A * B).trace := by
  have hexpand (a : UNGenIdx N) : (uNGen N a * A).trace * (uNGen N a * B).trace =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (uNGen N a i j * uNGen N a k l) * (A j i * B l k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexpand]
  have hswap : ∑ a : UNGenIdx N, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (uNGen N a i j * uNGen N a k l) * (A j i * B l k) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (∑ a : UNGenIdx N, uNGen N a i j * uNGen N a k l) * (A j i * B l k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]; simp_rw [uN_fierz_completeness]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hkj => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single i (fun l _ hli => by simp [Ne.symm hli]) (fun h => absurd (Finset.mem_univ _) h)]; simp

private lemma continuous_uN_pow_mat (N k : ℕ) : Continuous fun W : CompactU N => W.1 ^ k := by
  induction k with
  | zero => simpa using (continuous_const : Continuous fun _ : CompactU N => (1 : Matrix (Fin N) (Fin N) ℂ))
  | succ k ih => simpa only [pow_succ, Function.comp_def] using continuous_mul.comp (ih.prodMk continuous_subtype_val)

private lemma continuous_uN_trace_mul (N k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun W : CompactU N => (M * W.1 ^ k).trace :=
  continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_const.mul (continuous_uN_pow_mat N k)))

private lemma hasDerivAt_uN_mul_entry (N : ℕ) (a : UNGenIdx N) (W : CompactU N) (r c : Fin N) :
    HasDerivAt (fun s : ℝ => (W * uNExp N a s).1 r c) ((W.1 * (Complex.I • uNGen N a)) r c) 0 := by
  change HasDerivAt (fun s : ℝ => ∑ j : Fin N, W.1 r j * (uNExp N a s).1 j c)
    (∑ j : Fin N, W.1 r j * (Complex.I • uNGen N a) j c) 0
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_uNExp_zero N a j c).const_mul (W.1 r j)

private lemma hasDerivAt_uN_pow_entry (N : ℕ) (a : UNGenIdx N) (W : CompactU N) (k : ℕ) :
    ∀ (r c : Fin N), HasDerivAt (fun s : ℝ => ((W * uNExp N a s).1 ^ k) r c)
      ((∑ j ∈ Finset.range k, W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)) r c) 0 := by
  induction k with
  | zero => intro r c; simpa using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin N) (Fin N) ℂ) r c)
  | succ k ih =>
    intro r c
    let T : Matrix (Fin N) (Fin N) ℂ := Complex.I • uNGen N a
    let S : Matrix (Fin N) (Fin N) ℂ := ∑ j ∈ Finset.range k, W.1 ^ (j + 1) * T * W.1 ^ (k - 1 - j)
    have hmul (s : ℝ) : ((W * uNExp N a s).1 ^ (k + 1)) r c =
        ∑ l : Fin N, ((W * uNExp N a s).1 ^ k) r l * (W * uNExp N a s).1 l c := by rw [pow_succ, Matrix.mul_apply]
    simp_rw [hmul]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (ih r l).fun_mul (hasDerivAt_uN_mul_entry N a W l c)
    refine hd.congr_deriv ?_
    have h0 : (W * uNExp N a 0).1 = W.1 := by rw [uNExp_zero, mul_one]
    have h1 : ∑ l : Fin N, (S r l * (W * uNExp N a 0).1 l c + ((W * uNExp N a 0).1 ^ k) r l * (W.1 * T) l c) =
        (S * W.1) r c + (W.1 ^ k * (W.1 * T)) r c := by
      rw [Finset.sum_add_distrib, h0, Matrix.mul_apply, Matrix.mul_apply]
    rw [h1, show k + 1 - 1 = k from Nat.add_sub_cancel k 1, Finset.sum_range_succ, Matrix.add_apply]
    congr 1
    · dsimp only [S]; rw [Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega, ← Matrix.mul_assoc]
    · rw [Nat.sub_self, pow_zero, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]

/-- Exact first directional derivative of `W ↦ Tr(W^k)` along `uNExp N a`. -/
theorem hasDerivAt_uN_pow_trace (N k : ℕ) (a : UNGenIdx N) (W : CompactU N) :
    HasDerivAt (fun s : ℝ => ((W * uNExp N a s).1 ^ k).trace)
      ((k : ℂ) * Complex.I * (uNGen N a * W.1 ^ k).trace) 0 := by
  have hd : HasDerivAt (fun s : ℝ => ∑ i : Fin N, ((W * uNExp N a s).1 ^ k) i i)
      (∑ i : Fin N, (∑ j ∈ Finset.range k, W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)) i i) 0 :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_uN_pow_entry N a W k i i
  refine hd.congr_deriv ?_
  change (∑ j ∈ Finset.range k, W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)).trace = _
  rw [Matrix.trace_sum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      (W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)).trace = Complex.I * (uNGen N a * W.1 ^ k).trace := by
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, show k - 1 - j + (j + 1) = k by omega,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

theorem uNLeftDeriv_pow_trace (N k : ℕ) (a : UNGenIdx N) (W : CompactU N) :
    uNLeftDeriv N a (fun V => (V.1 ^ k).trace) W = (k : ℂ) * Complex.I * (uNGen N a * W.1 ^ k).trace :=
  (hasDerivAt_uN_pow_trace N k a W).deriv

/-- Exact second directional derivative of `W ↦ Tr(W^k)` along `uNExp N a`. -/
theorem hasDerivAt_uN_pow_trace_second (N k : ℕ) (a : UNGenIdx N) (W : CompactU N) :
    HasDerivAt (fun s : ℝ => uNLeftDeriv N a (fun V => (V.1 ^ k).trace) (W * uNExp N a s))
      (-(k : ℂ) * ∑ j ∈ Finset.range k, (uNGen N a * W.1 ^ (j + 1) * uNGen N a * W.1 ^ (k - 1 - j)).trace) 0 := by
  simp_rw [uNLeftDeriv_pow_trace]
  have htr : HasDerivAt (fun s : ℝ => (uNGen N a * (W * uNExp N a s).1 ^ k).trace)
      ((uNGen N a * ∑ j ∈ Finset.range k, W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)).trace) 0 := by
    change HasDerivAt (fun s : ℝ => ∑ i : Fin N, ∑ l : Fin N, uNGen N a i l * ((W * uNExp N a s).1 ^ k) l i)
      (∑ i : Fin N, ∑ l : Fin N, uNGen N a i l *
        (∑ j ∈ Finset.range k, W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j)) l i) 0
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => (hasDerivAt_uN_pow_entry N a W k l i).const_mul (uNGen N a i l)
  refine (htr.const_mul ((k : ℂ) * Complex.I)).congr_deriv ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  have hterm (j : ℕ) : (uNGen N a * (W.1 ^ (j + 1) * (Complex.I • uNGen N a) * W.1 ^ (k - 1 - j))).trace =
      Complex.I * (uNGen N a * W.1 ^ (j + 1) * uNGen N a * W.1 ^ (k - 1 - j)).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  linear_combination (k : ℂ) * (∑ j ∈ Finset.range k, (uNGen N a * W.1 ^ (j + 1) * uNGen N a * W.1 ^ (k - 1 - j)).trace) * Complex.I_sq

/-- **Exact `U(N)` Bi-Invariant Laplacian on Any Trace Power `Tr(W^k)` (`k ≥ 1`):**
`Δ_{U(N)} Tr(W^k) = -(k / 2) N Tr(W^k) - (k / 2) ∑_{m=1}^{k-1} Tr(W^m) Tr(W^{k-m})`. -/
theorem uNGroupLaplacian_pow_trace (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (W : CompactU N) :
    uNGroupLaplacian N (fun V => (V.1 ^ k).trace) W =
      -((k : ℂ) / 2) * (N : ℂ) * (W.1 ^ k).trace -
        ((k : ℂ) / 2) * ∑ m ∈ Finset.Ico 1 k, (W.1 ^ m).trace * (W.1 ^ (k - m)).trace := by
  unfold uNGroupLaplacian
  simp_rw [show ∀ a, uNLeftDeriv N a (uNLeftDeriv N a (fun V => (V.1 ^ k).trace)) W =
      -(k : ℂ) * ∑ j ∈ Finset.range k, (uNGen N a * W.1 ^ (j + 1) * uNGen N a * W.1 ^ (k - 1 - j)).trace from
    fun a => (hasDerivAt_uN_pow_trace_second N k a W).deriv, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [uN_fierz_trace, mul_assoc, ← Finset.mul_sum]
  cases k with
  | zero => omega
  | succ r =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.trace_one, Fintype.card_fin]
    have hshift : ∑ j ∈ Finset.range r, (W.1 ^ (j + 1)).trace * (W.1 ^ (r - j)).trace =
        ∑ m ∈ Finset.Ico 1 (r + 1), (W.1 ^ m).trace * (W.1 ^ (r + 1 - m)).trace :=
      Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega), by have := Finset.mem_Ico.mp hm; omega⟩)
        (fun j _ => by rw [Nat.succ_sub_succ])
    rw [hshift]; ring

/-! ### 2. Normalized Multi-Traces, Partition Operators, and Exact Multi-Trace Laplacian -/

/-- Normalized winding-`k` trace `τ_k(W) = (1 / N) Tr(W^k)` on `CompactU N`. -/
def uNNormTrace (N k : ℕ) (W : CompactU N) : ℂ := (1 / (N : ℂ)) * (W.1 ^ k).trace

/-- Multi-trace product `∏_{k ∈ L.parts} ((1 / N) Tr(W^k))` on `CompactU N`. -/
def uNMultiTrace (N : ℕ) {D : ℕ} (L : Nat.Partition D) (W : CompactU N) : ℂ := (L.parts.map (uNNormTrace N · W)).prod

/-- Multi-trace product `∏_{k ∈ L.parts} ((1 / N) Tr(U^k))` on `CompactSU N`. -/
def suNMultiTrace (N : ℕ) {D : ℕ} (L : Nat.Partition D) (U : CompactSU N) : ℂ :=
  (L.parts.map fun k => (1 / (N : ℂ)) * (U.1 ^ k).trace).prod

/-- `'t Hooft`-scaled (`A = t / N`) finite-`N` `U(N)` multi-trace expectation (`1` for `t ≤ 0`). -/
def uNMultiTraceExpect (N : ℕ) {D : ℕ} (L : Nat.Partition D) (t : ℝ) : ℂ :=
  if t ≤ 0 then 1 else ∫ W : CompactU N, uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N L W) ∂(uNHaarMeasure N)

/-- `'t Hooft`-scaled (`A = t / N`) finite-`N` `SU(N)` multi-trace expectation (`1` for `t ≤ 0`, `N ≥ 2`). -/
def suNMultiTraceExpect (N : ℕ) {D : ℕ} (L : Nat.Partition D) (t : ℝ) : ℂ :=
  if hN : 2 ≤ N then if t ≤ 0 then 1
    else ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (suNMultiTrace N L U) ∂(suNHaarMeasure N)
  else 0

/-- Factorized Biane multi-trace target `∏_{k ∈ L.parts} ν_k(t)`. -/
def bianeMultiTrace {D : ℕ} (L : Nat.Partition D) (t : ℝ) : ℂ := (L.parts.map fun k => (bianeMoment k t : ℂ)).prod

theorem bianeMultiTrace_zero {D : ℕ} (L : Nat.Partition D) : bianeMultiTrace L 0 = 1 := by
  unfold bianeMultiTrace
  have h1 : L.parts.map (fun k => (bianeMoment k 0 : ℂ)) = Multiset.replicate (Multiset.card L.parts) (1 : ℂ) := by
    rw [Multiset.eq_replicate]; refine ⟨by simp, fun z hz => ?_⟩
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp [bianeMoment_at_zero]
  rw [h1, Multiset.prod_replicate, one_pow]

/-- Partition obtained by splitting a part `k ∈ L.parts` into `(m, k - m)` (`1 ≤ m < k`). -/
def splitPart {D : ℕ} (L : Nat.Partition D) {k m : ℕ} (hk : k ∈ L.parts) (hm : 1 ≤ m) (hmk : m < k) : Nat.Partition D where
  parts := m ::ₘ (k - m) ::ₘ (L.parts.erase k)
  parts_pos := by intro i hi; simp only [Multiset.mem_cons] at hi; rcases hi with rfl | rfl | hi; exacts [by omega, by omega, L.parts_pos (Multiset.mem_of_mem_erase hi)]
  parts_sum := by have hcons := congrArg Multiset.sum (Multiset.cons_erase hk); simp only [Multiset.sum_cons, L.parts_sum] at hcons ⊢; omega

/-- Partition obtained by merging two parts `k ∈ L.parts` and `j ∈ L.parts.erase k` into `k + j`. -/
def mergePart {D : ℕ} (L : Nat.Partition D) {k j : ℕ} (hk : k ∈ L.parts) (hj : j ∈ L.parts.erase k) : Nat.Partition D where
  parts := (k + j) ::ₘ ((L.parts.erase k).erase j)
  parts_pos := by
    intro i hi; simp only [Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · have := L.parts_pos hk; omega
    · exact L.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))
  parts_sum := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase hk); have h2 := congrArg Multiset.sum (Multiset.cons_erase hj)
    simp only [Multiset.sum_cons, L.parts_sum] at h1 h2 ⊢; omega

/-- Finite-dimensional linear Biane planar splitting generator on `Nat.Partition D → ℂ`. -/
def bianeGen {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) : ℂ :=
  (L.parts.attach.map fun ⟨k, hk⟩ => -((k : ℂ) / 2) * v L -
    ((k : ℂ) / 2) * ∑ m ∈ (Finset.Ico 1 k).attach, v (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2)).sum

/-- Finite-dimensional linear `O(1 / N²)` non-planar merge operator on `Nat.Partition D → ℂ`. -/
def mergeOp {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) : ℂ :=
  (L.parts.attach.map fun ⟨k, hk⟩ =>
    ((L.parts.erase k).attach.map fun ⟨j, hj⟩ => -((k : ℂ) * (j : ℂ) / 2) * v (mergePart L hk hj)).sum).sum

private lemma multiset_mul_sum (c : ℂ) (s : Multiset ℂ) : c * s.sum = (s.map (c * ·)).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons x s ih => simp only [Multiset.sum_cons, Multiset.map_cons, mul_add, ih]

private lemma star_multiset_sum (s : Multiset ℂ) : star s.sum = (s.map star).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons x s ih => simp only [Multiset.sum_cons, Multiset.map_cons, star_add, ih]

private lemma multiset_map_eq_attach {α β : Type*} (s : Multiset α) (f : α → β) :
    s.map f = s.attach.map (fun x => f x.1) := by
  conv_lhs => rw [← Multiset.attach_map_val s]
  rw [Multiset.map_map]; rfl

private lemma multiset_erase_cons_of_mem {α : Type*} [DecidableEq α] (a : α) {s : Multiset α} {k : α} (hk : k ∈ s) :
    (a ::ₘ s).erase k = a ::ₘ (s.erase k) := by
  by_cases hka : k = a
  · subst hka; rw [Multiset.erase_cons_head, Multiset.cons_erase hk]
  · exact Multiset.erase_cons_tail _ (Ne.symm hka)

private lemma hasDerivAt_multiset_prod {α : Type*} [DecidableEq α] (s : Multiset α) (f f' : α → ℝ → ℂ) {t : ℝ}
    (hd : ∀ a ∈ s, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun x => (s.map fun a => f a x).prod) ((s.map fun a => f' a t * ((s.erase a).map fun b => f b t).prod).sum) t := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    refine ((hd a (Multiset.mem_cons_self a s)).fun_mul (ih fun b hb => hd b (Multiset.mem_cons_of_mem hb))).congr_deriv ?_
    congr 1; rw [multiset_mul_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => ?_)
    simp only [Function.comp_apply, multiset_erase_cons_of_mem a hb, Multiset.map_cons, Multiset.prod_cons]; ring

private lemma hasDerivAt_multiset_sum {α : Type*} (s : Multiset α) (f f' : α → ℝ → ℂ) {t : ℝ}
    (hd : ∀ a ∈ s, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun x => (s.map fun a => f a x).sum) ((s.map fun a => f' a t).sum) t := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hd a (Multiset.mem_cons_self a s)).fun_add (ih fun b hb => hd b (Multiset.mem_cons_of_mem hb))

private lemma continuous_multiset_prod {X α : Type*} [TopologicalSpace X] (s : Multiset α) (f : α → X → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x => (s.map fun a => f a x).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hf a (Multiset.mem_cons_self a s)).mul (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))

private lemma continuous_multiset_sum {X α : Type*} [TopologicalSpace X] (s : Multiset α) (f : α → X → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x => (s.map fun a => f a x).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hf a (Multiset.mem_cons_self a s)).add (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))

theorem continuous_uNNormTrace (N k : ℕ) : Continuous (uNNormTrace N k) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (continuous_uN_pow_mat N k)))

theorem continuous_uNMultiTrace (N : ℕ) {D : ℕ} (L : Nat.Partition D) : Continuous (uNMultiTrace N L) :=
  continuous_multiset_prod L.parts (uNNormTrace N) fun k _ => continuous_uNNormTrace N k

private def uNMultiTraceD1 (N : ℕ) {D : ℕ} (L : Nat.Partition D) (a : UNGenIdx N) (W : CompactU N) : ℂ :=
  (L.parts.map fun k => uNLeftDeriv N a (uNNormTrace N k) W * ((L.parts.erase k).map (uNNormTrace N · W)).prod).sum

private def uNMultiTraceD2 (N : ℕ) {D : ℕ} (L : Nat.Partition D) (a : UNGenIdx N) (W : CompactU N) : ℂ :=
  (L.parts.map fun k => uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k)) W * ((L.parts.erase k).map (uNNormTrace N · W)).prod +
    uNLeftDeriv N a (uNNormTrace N k) W * ((L.parts.erase k).map fun j =>
      uNLeftDeriv N a (uNNormTrace N j) W * (((L.parts.erase k).erase j).map (uNNormTrace N · W)).prod).sum).sum

private lemma uNNormTrace_smooth_derivs (N k : ℕ) (a : UNGenIdx N) :
    Continuous (uNLeftDeriv N a (uNNormTrace N k)) ∧ Continuous (uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k))) ∧
    (∀ W, HasDerivAt (fun s => uNNormTrace N k (W * uNExp N a s)) (uNLeftDeriv N a (uNNormTrace N k) W) 0) ∧
    (∀ W, HasDerivAt (fun s => uNLeftDeriv N a (uNNormTrace N k) (W * uNExp N a s)) (uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k)) W) 0) := by
  have hd1 (W : CompactU N) := (hasDerivAt_uN_pow_trace N k a W).const_mul (1 / (N : ℂ))
  have h1eq : uNLeftDeriv N a (uNNormTrace N k) = fun V => (1 / (N : ℂ)) * ((k : ℂ) * Complex.I * (uNGen N a * V.1 ^ k).trace) :=
    funext fun V => (hd1 V).deriv
  have hd2 (W : CompactU N) : HasDerivAt (fun s => uNLeftDeriv N a (uNNormTrace N k) (W * uNExp N a s))
      ((1 / (N : ℂ)) * (-(k : ℂ) * ∑ j ∈ Finset.range k, (uNGen N a * W.1 ^ (j + 1) * uNGen N a * W.1 ^ (k - 1 - j)).trace)) 0 := by
    rw [h1eq]; simpa only [uNLeftDeriv_pow_trace] using (hasDerivAt_uN_pow_trace_second N k a W).const_mul (1 / (N : ℂ))
  have h2eq : uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k)) = fun V =>
      (1 / (N : ℂ)) * (-(k : ℂ) * ∑ j ∈ Finset.range k, (uNGen N a * V.1 ^ (j + 1) * uNGen N a * V.1 ^ (k - 1 - j)).trace) :=
    funext fun V => (hd2 V).deriv
  refine ⟨by rw [h1eq]; exact continuous_const.mul (continuous_const.mul (continuous_uN_trace_mul N k (uNGen N a))),
    by rw [h2eq]; exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
        (((continuous_const.mul (continuous_uN_pow_mat N (j + 1))).mul continuous_const).mul (continuous_uN_pow_mat N (k - 1 - j)))))),
    fun W => (hd1 W).congr_deriv (hd1 W).deriv.symm, fun W => (hd2 W).congr_deriv (hd2 W).deriv.symm⟩

private lemma uNMultiTrace_smooth_derivs (N : ℕ) {D : ℕ} (L : Nat.Partition D) (a : UNGenIdx N) :
    Continuous (uNMultiTraceD1 N L a) ∧ Continuous (uNMultiTraceD2 N L a) ∧
    (∀ W s, HasDerivAt (fun r => uNMultiTrace N L (W * uNExp N a r)) (uNMultiTraceD1 N L a (W * uNExp N a s)) s) ∧
    (∀ W s, HasDerivAt (fun r => uNMultiTraceD1 N L a (W * uNExp N a r)) (uNMultiTraceD2 N L a (W * uNExp N a s)) s) := by
  have hF1_0 (W : CompactU N) : HasDerivAt (fun r => uNMultiTrace N L (W * uNExp N a r)) (uNMultiTraceD1 N L a W) 0 := by
    simpa [uNMultiTrace, uNMultiTraceD1, uNExp_zero] using hasDerivAt_multiset_prod L.parts
      (fun k r => uNNormTrace N k (W * uNExp N a r)) (fun k _ => uNLeftDeriv N a (uNNormTrace N k) W)
      (fun k _ => (uNNormTrace_smooth_derivs N k a).2.2.1 W)
  have hF2_0 (W : CompactU N) : HasDerivAt (fun r => uNMultiTraceD1 N L a (W * uNExp N a r)) (uNMultiTraceD2 N L a W) 0 :=
    hasDerivAt_multiset_sum L.parts
      (fun k r => uNLeftDeriv N a (uNNormTrace N k) (W * uNExp N a r) * ((L.parts.erase k).map (uNNormTrace N · (W * uNExp N a r))).prod)
      (fun k _ => uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k)) W * ((L.parts.erase k).map (uNNormTrace N · W)).prod +
        uNLeftDeriv N a (uNNormTrace N k) W * ((L.parts.erase k).map fun j =>
          uNLeftDeriv N a (uNNormTrace N j) W * (((L.parts.erase k).erase j).map (uNNormTrace N · W)).prod).sum)
      fun k _ => by
        simpa [uNExp_zero] using ((uNNormTrace_smooth_derivs N k a).2.2.2 W).fun_mul
          (hasDerivAt_multiset_prod (L.parts.erase k) (fun j r => uNNormTrace N j (W * uNExp N a r))
            (fun j _ => uNLeftDeriv N a (uNNormTrace N j) W) (fun j _ => (uNNormTrace_smooth_derivs N j a).2.2.1 W))
  refine ⟨continuous_multiset_sum L.parts _ fun k _ => (uNNormTrace_smooth_derivs N k a).1.mul
      (continuous_multiset_prod (L.parts.erase k) (uNNormTrace N) fun j _ => continuous_uNNormTrace N j),
    continuous_multiset_sum L.parts _ fun k _ => ((uNNormTrace_smooth_derivs N k a).2.1.mul
      (continuous_multiset_prod (L.parts.erase k) (uNNormTrace N) fun j _ => continuous_uNNormTrace N j)).add
      ((uNNormTrace_smooth_derivs N k a).1.mul (continuous_multiset_sum (L.parts.erase k) _ fun j _ =>
        (uNNormTrace_smooth_derivs N j a).1.mul (continuous_multiset_prod ((L.parts.erase k).erase j) (uNNormTrace N) fun r _ => continuous_uNNormTrace N r))),
    hasDerivAt_shift_of_zero (uNExp_add N a) hF1_0, hasDerivAt_shift_of_zero (uNExp_add N a) hF2_0⟩

/-- **Exact `U(N)` Laplacian on Any Multi-Trace Product `uNMultiTrace N L` (`N ≥ 1`):**
`(1 / N) Δ_{U(N)} Φ_L = bianeGen Φ L + (1 / N²) mergeOp Φ L`. -/
theorem uNGroupLaplacian_uNMultiTrace {N : ℕ} (hN : 1 ≤ N) {D : ℕ} (L : Nat.Partition D) (W : CompactU N) :
    (1 / (N : ℂ)) * uNGroupLaplacian N (uNMultiTrace N L) W =
      bianeGen (fun L' => uNMultiTrace N L' W) L + (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => uNMultiTrace N L' W) L := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (a : UNGenIdx N) : uNLeftDeriv N a (uNLeftDeriv N a (uNMultiTrace N L)) W = uNMultiTraceD2 N L a W := by
    have hs := uNMultiTrace_smooth_derivs N L a
    have h1 : uNLeftDeriv N a (uNMultiTrace N L) = uNMultiTraceD1 N L a :=
      funext fun V => by simpa [uNLeftDeriv, uNExp_zero] using (hs.2.2.1 V 0).deriv
    rw [h1, uNLeftDeriv]; simpa [uNExp_zero] using (hs.2.2.2 W 0).deriv
  have hsum_mult (s : Multiset ℕ) (g : UNGenIdx N → ℕ → ℂ) :
      ∑ a : UNGenIdx N, (s.map (g a)).sum = (s.map fun x => ∑ a : UNGenIdx N, g a x).sum := by
    induction s using Multiset.induction_on with | empty => simp | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  have hsum_add (s : Multiset ℕ) (f g : ℕ → ℂ) : (s.map fun k => f k + g k).sum = (s.map f).sum + (s.map g).sum := by
    induction s using Multiset.induction_on with | empty => simp | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  have hlap_eq : uNGroupLaplacian N (uNMultiTrace N L) W =
      (L.parts.map fun k => uNGroupLaplacian N (uNNormTrace N k) W * ((L.parts.erase k).map (uNNormTrace N · W)).prod).sum +
      (L.parts.map fun k => ((L.parts.erase k).map fun j =>
        (∑ a : UNGenIdx N, uNLeftDeriv N a (uNNormTrace N k) W * uNLeftDeriv N a (uNNormTrace N j) W) *
          (((L.parts.erase k).erase j).map (uNNormTrace N · W)).prod).sum).sum := by
    unfold uNGroupLaplacian; simp_rw [hterm, uNMultiTraceD2]
    refine (hsum_mult L.parts _).trans ((congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => ?_)).trans (hsum_add L.parts _ _))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
    simp_rw [multiset_mul_sum, Multiset.map_map]
    refine (hsum_mult (L.parts.erase k) _).trans ?_
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_); simp only [Function.comp_apply, ← Finset.sum_mul, ← mul_assoc]
  rw [hlap_eq, mul_add]; congr 1
  · rw [multiset_mul_sum, Multiset.map_map, multiset_map_eq_attach L.parts]; unfold bianeGen
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_); simp only [Function.comp_apply]
    have hlap_k : (1 / (N : ℂ)) * uNGroupLaplacian N (uNNormTrace N k) W =
        -((k : ℂ) / 2) * uNNormTrace N k W - ((k : ℂ) / 2) * ∑ m ∈ Finset.Ico 1 k, uNNormTrace N m W * uNNormTrace N (k - m) W := by
      have hscale : uNGroupLaplacian N (uNNormTrace N k) W = (1 / (N : ℂ)) * uNGroupLaplacian N (fun V => (V.1 ^ k).trace) W := by
        unfold uNGroupLaplacian
        have h1 (a : UNGenIdx N) : uNLeftDeriv N a (uNNormTrace N k) = fun V => (1 / (N : ℂ)) * uNLeftDeriv N a (fun U => (U.1 ^ k).trace) V :=
          funext fun V => by rw [uNLeftDeriv_pow_trace]; exact ((hasDerivAt_uN_pow_trace N k a V).const_mul (1 / (N : ℂ))).deriv
        have h2 (a : UNGenIdx N) : uNLeftDeriv N a (uNLeftDeriv N a (uNNormTrace N k)) W =
            (1 / (N : ℂ)) * uNLeftDeriv N a (uNLeftDeriv N a (fun U => (U.1 ^ k).trace)) W := by
          rw [h1 a, uNLeftDeriv, ((hasDerivAt_uN_pow_trace_second N k a W).const_mul (1 / (N : ℂ))).deriv,
            uNLeftDeriv, (hasDerivAt_uN_pow_trace_second N k a W).deriv]
        simp_rw [h2, ← Finset.mul_sum]
      rw [hscale, uNGroupLaplacian_pow_trace N (L.parts_pos hk) W]; simp only [uNNormTrace]
      have hsum_eq : ∑ m ∈ Finset.Ico 1 k, (1 / (N : ℂ)) * (W.1 ^ m).trace * ((1 / (N : ℂ)) * (W.1 ^ (k - m)).trace) =
          (1 / (N : ℂ)) ^ 2 * ∑ m ∈ Finset.Ico 1 k, (W.1 ^ m).trace * (W.1 ^ (k - m)).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]; field_simp [hN0]
    rw [← mul_assoc, hlap_k, sub_mul]
    have hL_eq : uNNormTrace N k W * ((L.parts.erase k).map (uNNormTrace N · W)).prod = uNMultiTrace N L W := by
      unfold uNMultiTrace; conv_rhs => rw [← Multiset.cons_erase hk, Multiset.map_cons, Multiset.prod_cons]
    rw [mul_assoc, hL_eq]; congr 1; rw [mul_assoc, Finset.sum_mul, ← Finset.sum_attach (Finset.Ico 1 k)]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; unfold uNMultiTrace splitPart; simp only [Multiset.map_cons, Multiset.prod_cons]; ring
  · rw [multiset_mul_sum, Multiset.map_map, multiset_map_eq_attach L.parts]; unfold mergeOp; rw [multiset_mul_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_)
    simp only [Function.comp_apply, multiset_mul_sum, Multiset.map_map]; rw [multiset_map_eq_attach (L.parts.erase k)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨j, hj⟩ _ => ?_)
    have hcross : ∑ a : UNGenIdx N, uNLeftDeriv N a (uNNormTrace N k) W * uNLeftDeriv N a (uNNormTrace N j) W =
        -((k : ℂ) * (j : ℂ) / (2 * (N : ℂ))) * uNNormTrace N (k + j) W := by
      have h1 (m : ℕ) (a : UNGenIdx N) : uNLeftDeriv N a (uNNormTrace N m) W =
          (1 / (N : ℂ)) * ((m : ℂ) * Complex.I * (uNGen N a * W.1 ^ m).trace) :=
        ((hasDerivAt_uN_pow_trace N m a W).const_mul (1 / (N : ℂ))).deriv
      simp_rw [h1]
      have hfac : ∑ a : UNGenIdx N,
          ((1 / (N : ℂ)) * ((k : ℂ) * Complex.I * (uNGen N a * W.1 ^ k).trace)) *
          ((1 / (N : ℂ)) * ((j : ℂ) * Complex.I * (uNGen N a * W.1 ^ j).trace)) =
          -((k : ℂ) * (j : ℂ) / (N : ℂ) ^ 2) * ∑ a : UNGenIdx N, (uNGen N a * W.1 ^ k).trace * (uNGen N a * W.1 ^ j).trace := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        linear_combination ((1 / (N : ℂ)) ^ 2 * (k : ℂ) * (j : ℂ) * (uNGen N a * W.1 ^ k).trace * (uNGen N a * W.1 ^ j).trace) * Complex.I_sq
      rw [hfac, uN_fierz_trace_mul, ← pow_add]; unfold uNNormTrace; field_simp [hN0]
    rw [hcross]; unfold uNMultiTrace mergePart; simp only [Multiset.map_cons, Multiset.prod_cons]; field_simp [hN0]

/-! ### 3. Exact `U(N)` and Biane Multi-Trace Differential Equations -/

private lemma hasDerivAt_star_comp {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun x => star (f x)) (star d) t := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

private lemma integral_multiset_sum {G α : Type*} [MeasurableSpace G] {μ : Measure G}
    (s : Multiset α) (f : α → G → ℂ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (s.map fun a => f a x).sum ∂μ = (s.map fun a => ∫ x, f a x ∂μ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hs : Integrable (fun x => (s.map fun b => f b x).sum) μ := by
      have hsub : ∀ b ∈ s, Integrable (f b) μ := fun b hb => hf b (Multiset.mem_cons_of_mem hb)
      clear ih hf; induction s using Multiset.induction_on with
      | empty => simp
      | cons b t iht => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hsub b (Multiset.mem_cons_self b t)).add (iht fun c hc => hsub c (Multiset.mem_cons_of_mem hc))
    rw [integral_add (hf a (Multiset.mem_cons_self a s)) hs, ih fun b hb => hf b (Multiset.mem_cons_of_mem hb)]

private lemma star_bianeGen {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) :
    star (bianeGen v L) = bianeGen (fun L' => star (v L')) L := by
  unfold bianeGen; rw [star_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_)
  simp only [Function.comp_apply, star_sub, star_mul', star_neg, star_div₀, star_natCast, star_ofNat, star_sum, mul_comm]

private lemma star_mergeOp {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) :
    star (mergeOp v L) = mergeOp (fun L' => star (v L')) L := by
  unfold mergeOp; rw [star_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_)
  simp only [Function.comp_apply, star_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨j, hj⟩ _ => ?_)
  simp only [star_mul', star_neg, star_div₀, star_natCast, star_ofNat]

/-- **Exact Finite-`N` `U(N)` Multi-Trace ODE (`N ≥ 1`, `t > 0`):**
`d/dt uNMultiTraceExpect N L t = bianeGen (uNMultiTraceExpect N · t) L + (1 / N²) mergeOp (uNMultiTraceExpect N · t) L`. -/
theorem hasDerivAt_uNMultiTraceExpect {N : ℕ} (hN : 1 ≤ N) {D : ℕ} (L : Nat.Partition D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (uNMultiTraceExpect N L)
      (bianeGen (fun L' => uNMultiTraceExpect N L' t) L + (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => uNMultiTraceExpect N L' t) L) t := by
  have : NeZero N := ⟨by omega⟩
  have hA : 0 < t / (N : ℝ) := div_pos ht (by positivity)
  let f : CompactU N → ℂ := fun W => star (uNMultiTrace N L W)
  have hf_cont : Continuous f := continuous_star.comp (continuous_uNMultiTrace N L)
  obtain ⟨M, hM⟩ := uN_heatKernel_laplacian_norm_le hN (half_pos hA)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hd_A : HasDerivAt (fun A => ∫ W : CompactU N, uNHeatKernel N A W * f W ∂(uNHaarMeasure N))
      (∫ W : CompactU N, uNGroupLaplacian N (uNHeatKernel N (t / (N : ℝ))) W * f W ∂(uNHaarMeasure N)) (t / (N : ℝ)) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (t / (N : ℝ)) (half_pos hA))
      (Filter.eventually_of_mem (Ioi_mem_nhds hA) fun s hs => ((continuous_uNHeatKernel hN hs).mul hf_cont).aestronglyMeasurable)
      (((continuous_uNHeatKernel hN hA).mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hA a).2.1).mul hf_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun W s hs => by
        rw [norm_mul]; exact mul_le_mul ((hM s (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) W).trans (le_max_left _ _))
          ((hB W (Set.mem_univ W)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (integrable_const (μ := uNHaarMeasure N) (max M 0 * max B 0))
      (Filter.Eventually.of_forall fun W s hs =>
        (hasDerivAt_uN_heatKernel_eq_laplacian hN (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) W).mul_const (f W))).2
  have hd_t : HasDerivAt (fun s => ∫ W : CompactU N, uNHeatKernel N (s / (N : ℝ)) W * f W ∂(uNHaarMeasure N))
      ((1 / (N : ℂ)) * ∫ W : CompactU N, uNGroupLaplacian N (uNHeatKernel N (t / (N : ℝ))) W * f W ∂(uNHaarMeasure N)) t := by
    change HasDerivAt ((fun A => ∫ W : CompactU N, uNHeatKernel N A W * f W ∂(uNHaarMeasure N)) ∘ (fun s => id s / (N : ℝ))) _ t
    exact (hd_A.scomp t ((hasDerivAt_id t).div_const (N : ℝ))).congr_deriv (by change ((1 / (N : ℝ) : ℝ) : ℂ) * _ = _; push_cast; rfl)
  have hd_exp : HasDerivAt (uNMultiTraceExpect N L)
      ((1 / (N : ℂ)) * ∫ W : CompactU N, uNGroupLaplacian N (uNHeatKernel N (t / (N : ℝ))) W * f W ∂(uNHaarMeasure N)) t :=
    hd_t.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by simp [uNMultiTraceExpect, not_le.mpr (Set.mem_Ioi.mp hs), f])
  have hibp : ∫ W : CompactU N, uNGroupLaplacian N (uNHeatKernel N (t / (N : ℝ))) W * f W ∂(uNHaarMeasure N) =
      ∫ W : CompactU N, uNHeatKernel N (t / (N : ℝ)) W * uNGroupLaplacian N f W ∂(uNHaarMeasure N) :=
    integral_uNGroupLaplacian_mul (continuous_uNHeatKernel hN hA) hf_cont
      (fun a => uNLeftDeriv N a (uNHeatKernel N (t / (N : ℝ)))) (fun a => uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N (t / (N : ℝ)))))
      (fun a W => star (uNMultiTraceD1 N L a W)) (fun a W => star (uNMultiTraceD2 N L a W))
      (fun a => (uN_heatKernel_smooth_derivs hN hA a).1) (fun a => (uN_heatKernel_smooth_derivs hN hA a).2.1)
      (fun a => continuous_star.comp (uNMultiTrace_smooth_derivs N L a).1) (fun a => continuous_star.comp (uNMultiTrace_smooth_derivs N L a).2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA a).2.2.2)
      (fun a W s => hasDerivAt_star_comp ((uNMultiTrace_smooth_derivs N L a).2.2.1 W s))
      (fun a W s => hasDerivAt_star_comp ((uNMultiTrace_smooth_derivs N L a).2.2.2 W s))
  have hlap_star (W : CompactU N) : (1 / (N : ℂ)) * uNGroupLaplacian N f W =
      bianeGen (fun L' => star (uNMultiTrace N L' W)) L + (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => star (uNMultiTrace N L' W)) L := by
    have hLstar : uNGroupLaplacian N f W = star (uNGroupLaplacian N (uNMultiTrace N L) W) := by
      unfold uNGroupLaplacian; rw [star_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      have hs := uNMultiTrace_smooth_derivs N L a
      have h1 : uNLeftDeriv N a f = fun V => star (uNLeftDeriv N a (uNMultiTrace N L) V) := funext fun V => by
        have hd := hasDerivAt_star_comp (hs.2.2.1 V 0); have hd0 := hs.2.2.1 V 0
        simp only [uNExp_zero, mul_one] at hd hd0; rw [uNLeftDeriv, hd.deriv, uNLeftDeriv, hd0.deriv]
      have h1eq : uNLeftDeriv N a (uNMultiTrace N L) = uNMultiTraceD1 N L a :=
        funext fun V => by simpa [uNLeftDeriv, uNExp_zero] using (hs.2.2.1 V 0).deriv
      have hd2 := hasDerivAt_star_comp (hs.2.2.2 W 0); have hd20 := hs.2.2.2 W 0
      simp only [uNExp_zero, mul_one] at hd2 hd20; rw [h1, uNLeftDeriv, h1eq, hd2.deriv, uNLeftDeriv, hd20.deriv]
    have h := congrArg star (uNGroupLaplacian_uNMultiTrace hN L W)
    rw [star_mul', star_div₀, star_one, star_natCast, star_add, star_mul', star_div₀, star_one, star_pow, star_natCast,
      star_bianeGen, star_mergeOp] at h; rw [hLstar]; exact h
  refine hd_exp.congr_deriv ?_; rw [hibp, ← integral_const_mul]
  have hint_pt (L' : Nat.Partition D) : Integrable (fun W : CompactU N => uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N L' W)) (uNHaarMeasure N) :=
    ((continuous_uNHeatKernel hN hA).mul (continuous_star.comp (continuous_uNMultiTrace N L'))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_eq (L' : Nat.Partition D) : ∫ W : CompactU N, uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N L' W) ∂(uNHaarMeasure N) = uNMultiTraceExpect N L' t := by
    simp [uNMultiTraceExpect, not_le.mpr ht]
  have hrew : (fun W : CompactU N => (1 / (N : ℂ)) * (uNHeatKernel N (t / (N : ℝ)) W * uNGroupLaplacian N f W)) =
      fun W => uNHeatKernel N (t / (N : ℝ)) W * bianeGen (fun L' => star (uNMultiTrace N L' W)) L +
        (1 / (N : ℂ) ^ 2) * (uNHeatKernel N (t / (N : ℝ)) W * mergeOp (fun L' => star (uNMultiTrace N L' W)) L) :=
    funext fun W => by rw [mul_left_comm, hlap_star W]; ring
  have hc_biane : Continuous fun W : CompactU N => uNHeatKernel N (t / (N : ℝ)) W * bianeGen (fun L' => star (uNMultiTrace N L' W)) L :=
    (continuous_uNHeatKernel hN hA).mul (continuous_multiset_sum L.parts.attach _ fun ⟨k, hk⟩ _ =>
      (continuous_const.mul (continuous_star.comp (continuous_uNMultiTrace N L))).sub (continuous_const.mul
        (continuous_finsetSum _ fun m _ => continuous_star.comp (continuous_uNMultiTrace N (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2)))))
  have hc_merge : Continuous fun W : CompactU N => (1 / (N : ℂ) ^ 2) * (uNHeatKernel N (t / (N : ℝ)) W * mergeOp (fun L' => star (uNMultiTrace N L' W)) L) :=
    continuous_const.mul ((continuous_uNHeatKernel hN hA).mul (continuous_multiset_sum L.parts.attach _ fun ⟨k, hk⟩ _ =>
      continuous_multiset_sum (L.parts.erase k).attach _ fun ⟨j, hj⟩ _ => continuous_const.mul (continuous_star.comp (continuous_uNMultiTrace N (mergePart L hk hj)))))
  rw [hrew, integral_add (hc_biane.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc_merge.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), integral_const_mul]; congr 1
  · simp_rw [bianeGen, multiset_mul_sum, Multiset.map_map]
    rw [integral_multiset_sum L.parts.attach _ fun ⟨k, hk⟩ _ =>
      ((continuous_uNHeatKernel hN hA).mul ((continuous_const.mul (continuous_star.comp (continuous_uNMultiTrace N L))).sub
        (continuous_const.mul (continuous_finsetSum _ fun m _ =>
          continuous_star.comp (continuous_uNMultiTrace N (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_); simp only [Function.comp_apply, mul_sub]
    have h2int : Integrable (fun W => uNHeatKernel N (t / (N : ℝ)) W * (((k : ℂ) / 2) *
        ∑ m ∈ (Finset.Ico 1 k).attach, star (uNMultiTrace N (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2) W))) (uNHaarMeasure N) :=
      ((integrable_finsetSum (Finset.Ico 1 k).attach fun m _ => hint_pt _).const_mul ((k : ℂ) / 2)).congr
        (Filter.Eventually.of_forall fun W => by dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    rw [integral_sub (((hint_pt L).const_mul (-((k : ℂ) / 2))).congr (Filter.Eventually.of_forall fun _ => by ring)) h2int]; congr 1
    · rw [show (fun W => uNHeatKernel N (t / (N : ℝ)) W * (-((k : ℂ) / 2) * star (uNMultiTrace N L W))) =
          fun W => -((k : ℂ) / 2) * (uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N L W)) from funext fun _ => by ring,
        integral_const_mul, hexp_eq L]
    · rw [show (fun W => uNHeatKernel N (t / (N : ℝ)) W * (((k : ℂ) / 2) *
            ∑ m ∈ (Finset.Ico 1 k).attach, star (uNMultiTrace N (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2) W))) =
          fun W => ((k : ℂ) / 2) * ∑ m ∈ (Finset.Ico 1 k).attach,
            (uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2) W)) from
        funext fun W => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        integral_const_mul, integral_finsetSum (Finset.Ico 1 k).attach fun m _ => hint_pt _]
      congr 1; exact Finset.sum_congr rfl fun m _ => hexp_eq _
  · congr 1; simp_rw [mergeOp, multiset_mul_sum, Multiset.map_map]
    rw [integral_multiset_sum L.parts.attach _ fun ⟨k, hk⟩ _ =>
      ((continuous_uNHeatKernel hN hA).mul (continuous_multiset_sum (L.parts.erase k).attach _ fun ⟨j, hj⟩ _ =>
        continuous_const.mul (continuous_star.comp (continuous_uNMultiTrace N (mergePart L hk hj))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_); simp only [Function.comp_apply, multiset_mul_sum, Multiset.map_map]
    rw [integral_multiset_sum (L.parts.erase k).attach _ fun ⟨j, hj⟩ _ =>
      ((hint_pt (mergePart L hk hj)).const_mul (-((k : ℂ) * (j : ℂ) / 2))).congr (Filter.Eventually.of_forall fun _ => by ring)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨j, hj⟩ _ => ?_)
    rw [show (fun W => uNHeatKernel N (t / (N : ℝ)) W * (-((k : ℂ) * (j : ℂ) / 2) * star (uNMultiTrace N (mergePart L hk hj) W))) =
        fun W => -((k : ℂ) * (j : ℂ) / 2) * (uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N (mergePart L hk hj) W)) from funext fun _ => by ring,
      integral_const_mul, hexp_eq]

/-- **Exact Biane Multi-Trace ODE (for every `D : ℕ`, `L : Nat.Partition D`, and `t : ℝ`):**
`d/dt bianeMultiTrace L t = bianeGen (bianeMultiTrace · t) L`. -/
theorem hasDerivAt_bianeMultiTrace {D : ℕ} (L : Nat.Partition D) (t : ℝ) :
    HasDerivAt (bianeMultiTrace L) (bianeGen (fun L' => bianeMultiTrace L' t) L) t := by
  have hd_k (k : ℕ) (hk : k ∈ L.parts) : HasDerivAt (fun x => (bianeMoment k x : ℂ))
      (-((k : ℂ) / 2) * (bianeMoment k t : ℂ) - ((k : ℂ) / 2) * ∑ m ∈ Finset.Ico 1 k, (bianeMoment m t : ℂ) * (bianeMoment (k - m) t : ℂ)) t := by
    refine ((hasDerivAt_bianeMoment (L.parts_pos hk) t).ofReal_comp).congr_deriv ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_sum]; ring
  have hprod := hasDerivAt_multiset_prod L.parts (fun k x => (bianeMoment k x : ℂ))
    (fun k x => -((k : ℂ) / 2) * (bianeMoment k x : ℂ) - ((k : ℂ) / 2) * ∑ m ∈ Finset.Ico 1 k, (bianeMoment m x : ℂ) * (bianeMoment (k - m) x : ℂ)) hd_k
  refine hprod.congr_deriv ?_; rw [multiset_map_eq_attach L.parts]; unfold bianeGen
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_); simp only [sub_mul]
  have hL : (bianeMoment k t : ℂ) * ((L.parts.erase k).map fun b => (bianeMoment b t : ℂ)).prod = bianeMultiTrace L t := by
    unfold bianeMultiTrace; conv_rhs => rw [← Multiset.cons_erase hk, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_assoc, hL]; congr 1; rw [mul_assoc, Finset.sum_mul, ← Finset.sum_attach (Finset.Ico 1 k)]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_; unfold bianeMultiTrace splitPart; simp only [Multiset.map_cons, Multiset.prod_cons]; ring

end
end EverythingIsALie.YangMills2D.BianeAllK
