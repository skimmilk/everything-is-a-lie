/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.BianeBridgeAndInit

/-!
# All-`k` Biane Free Unitary Brownian Motion Convergence and Multi-Trace Factorization (`U(N)` & `SU(N)`)

Upgrades `YangMills2DBianeMasterField` from `k = 1, 2, 3` to every winding number `k ≥ 1` and every
multi-trace product indexed by `L : Nat.Partition D`, with explicit `O(1 / N²)` convergence rates
for both `U(N)` and `SU(N)` 2D continuum Yang–Mills theory:

1. **Operator Bounds and Smooth `L²` Grönwall Inequality (`uNMultiTraceExpect_biane_rate`,
   `suNMultiTraceExpect_biane_rate`):**
   bounds `bianeGen`, `mergeOp`, and `bianeMultiTrace` uniformly on `[0, t]` and applies a smooth
   `L²` Grönwall inequality on `Nat.Partition D` to obtain explicit `O(1 / N²)` convergence rates
   for both `U(N)` (`N ≥ 1`) and `SU(N)` (`N ≥ 2`).
2. **All-`k` (`k ≥ 1`) Convergence and All-Tuple Multi-Trace Factorization:**
   proves `tendsto_uN_woundLoop_biane_all_k`, `tendsto_suN_woundLoop_biane_all_k`,
   `tendsto_uN_multiTrace_factorization`, `tendsto_suN_multiTrace_factorization`, concrete sanity
   checks (`N = 1`, `k = 4`, `{2, 2}`), and `yang_mills_2d_biane_all_k_master`.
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

/-! ### 1. Operator Bounds, Smooth `L²` Grönwall Lemma, and Uniform `O(1 / N²)` Rates -/

private lemma multiset_norm_sum_le {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).sum‖ ≤ (s.map fun a => ‖f a‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma multiset_sum_le_sum {α : Type*} (s : Multiset α) (f g : α → ℝ) (h : ∀ a ∈ s, f a ≤ g a) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private lemma multiset_sum_mul_const {α : Type*} (s : Multiset α) (f : α → ℝ) (c : ℝ) :
    (s.map fun a => f a * c).sum = (s.map f).sum * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma multiset_sum_natCast (s : Multiset ℕ) : (s.map fun (k : ℕ) => (k : ℝ)).sum = (s.sum : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

private lemma multiset_sum_sq_le_sq_sum (s : Multiset ℕ) :
    (s.map fun (k : ℕ) => (k : ℝ) ^ 2).sum ≤ (s.sum : ℝ) ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons k s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    have hnn : (0 : ℝ) ≤ (k : ℝ) * (s.sum : ℝ) := by positivity
    nlinarith

private lemma norm_bianeGen_le {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ L', ‖v L'‖ ≤ M) : ‖bianeGen v L‖ ≤ ((D : ℝ) ^ 2 / 2) * M := by
  unfold bianeGen
  refine (multiset_norm_sum_le _ _).trans ?_
  have hpt : ∀ x ∈ L.parts.attach,
      ‖-((x.1 : ℂ) / 2) * v L - ((x.1 : ℂ) / 2) * ∑ m ∈ (Finset.Ico 1 x.1).attach,
        v (splitPart L x.2 (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2)‖ ≤ ((x.1 : ℝ) ^ 2 / 2) * M := by
    intro ⟨k, hk⟩ _; have hk1 : 1 ≤ k := L.parts_pos hk
    have h1 : ‖-((k : ℂ) / 2) * v L‖ ≤ ((k : ℝ) / 2) * M := by
      rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_ofNat]; gcongr; exact hv L
    have h2 : ‖((k : ℂ) / 2) * ∑ m ∈ (Finset.Ico 1 k).attach, v (splitPart L hk (Finset.mem_Ico.mp m.2).1 (Finset.mem_Ico.mp m.2).2)‖ ≤
        ((k : ℝ) / 2) * (((k - 1 : ℕ) : ℝ) * M) := by
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      calc ∑ m ∈ (Finset.Ico 1 k).attach, ‖v _‖ ≤ ∑ _m ∈ (Finset.Ico 1 k).attach, M := Finset.sum_le_sum fun _ _ => hv _
        _ = ((k - 1 : ℕ) : ℝ) * M := by simp [Nat.card_Ico]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [Nat.cast_sub hk1, Nat.cast_one]; nlinarith
  refine (multiset_sum_le_sum _ _ _ hpt).trans ?_
  rw [show (L.parts.attach.map fun x => ((x.1 : ℝ) ^ 2 / 2) * M) = L.parts.map fun (k : ℕ) => (k : ℝ) ^ 2 * (M / 2) by
      conv_rhs => rw [← Multiset.attach_map_val L.parts]
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by dsimp only [Function.comp_apply]; ring,
    multiset_sum_mul_const]
  calc (L.parts.map fun (k : ℕ) => (k : ℝ) ^ 2).sum * (M / 2) ≤ (L.parts.sum : ℝ) ^ 2 * (M / 2) := by
        gcongr; exact multiset_sum_sq_le_sq_sum L.parts
    _ = ((D : ℝ) ^ 2 / 2) * M := by rw [L.parts_sum]; ring

private lemma norm_mergeOp_le {D : ℕ} (v : Nat.Partition D → ℂ) (L : Nat.Partition D) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ L', ‖v L'‖ ≤ M) : ‖mergeOp v L‖ ≤ ((D : ℝ) ^ 2 / 2) * M := by
  unfold mergeOp
  refine (multiset_norm_sum_le _ _).trans ?_
  have hpt : ∀ x ∈ L.parts.attach,
      ‖((L.parts.erase x.1).attach.map fun y => -((x.1 : ℂ) * (y.1 : ℂ) / 2) * v (mergePart L x.2 y.2)).sum‖ ≤
        ((x.1 : ℝ) * (D : ℝ) / 2) * M := by
    intro ⟨k, hk⟩ _
    refine (multiset_norm_sum_le _ _).trans ?_
    have hinner : ∀ y ∈ (L.parts.erase k).attach, ‖-((k : ℂ) * (y.1 : ℂ) / 2) * v (mergePart L hk y.2)‖ ≤ (y.1 : ℝ) * (((k : ℝ) / 2) * M) := by
      intro ⟨j, hj⟩ _
      rw [norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_ofNat]
      calc (k : ℝ) * (j : ℝ) / 2 * ‖v _‖ ≤ (k : ℝ) * (j : ℝ) / 2 * M := by gcongr; exact hv _
        _ = (j : ℝ) * (((k : ℝ) / 2) * M) := by ring
    refine (multiset_sum_le_sum _ _ _ hinner).trans ?_
    rw [show ((L.parts.erase k).attach.map fun y => (y.1 : ℝ) * (((k : ℝ) / 2) * M)) =
          (L.parts.erase k).map fun (j : ℕ) => (j : ℝ) * (((k : ℝ) / 2) * M) by
        conv_rhs => rw [← Multiset.attach_map_val (L.parts.erase k)]
        rw [Multiset.map_map]; rfl,
      multiset_sum_mul_const]
    have hsum_er : ((L.parts.erase k).map fun (j : ℕ) => (j : ℝ)).sum ≤ (D : ℝ) := by
      have hsub : (L.parts.erase k).sum ≤ D := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hk); simp only [Multiset.sum_cons, L.parts_sum] at h; omega
      rw [multiset_sum_natCast]; exact_mod_cast hsub
    calc ((L.parts.erase k).map fun (j : ℕ) => (j : ℝ)).sum * (((k : ℝ) / 2) * M) ≤ (D : ℝ) * (((k : ℝ) / 2) * M) := by gcongr
      _ = ((k : ℝ) * (D : ℝ) / 2) * M := by ring
  refine (multiset_sum_le_sum _ _ _ hpt).trans ?_
  rw [show (L.parts.attach.map fun x => ((x.1 : ℝ) * (D : ℝ) / 2) * M) = L.parts.map fun (k : ℕ) => (k : ℝ) * ((D : ℝ) * M / 2) by
      conv_rhs => rw [← Multiset.attach_map_val L.parts]
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ => by dsimp only [Function.comp_apply]; ring,
    multiset_sum_mul_const, multiset_sum_natCast, L.parts_sum]
  exact le_of_eq (by ring)

private lemma abs_bianeMoment_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |bianeMoment k s| ≤ (2 : ℝ) ^ k * Real.exp ((k : ℝ) * s / 2) := by
  unfold bianeMoment; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoly : |bianePoly k s| ≤ (2 : ℝ) ^ k * Real.exp ((k : ℝ) * s) := by
    unfold bianePoly; split_ifs with hk
    · subst hk; simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : ℕ) (_ : j ∈ Finset.range k) :
          |(-s) ^ j / (j.factorial : ℝ) * ((k : ℝ) ^ j / (k : ℝ)) * (Nat.choose k (j + 1) : ℝ)| ≤
            (2 : ℝ) ^ k * (((k : ℝ) * s) ^ j / (j.factorial : ℝ)) := by
        rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hs, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ j / (k : ℝ)), abs_of_nonneg (Nat.cast_nonneg _)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have hdiv : (k : ℝ) ^ j / (k : ℝ) ≤ (k : ℝ) ^ j := div_le_self (by positivity) hk1
        have hch : (Nat.choose k (j + 1) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k (j + 1)
        calc s ^ j / (j.factorial : ℝ) * ((k : ℝ) ^ j / (k : ℝ)) * (Nat.choose k (j + 1) : ℝ)
            ≤ s ^ j / (j.factorial : ℝ) * (k : ℝ) ^ j * (2 : ℝ) ^ k := by gcongr
          _ = (2 : ℝ) ^ k * (((k : ℝ) * s) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]; gcongr; exact Real.sum_le_exp_of_nonneg (by positivity) k
  calc Real.exp (-(k : ℝ) * s / 2) * |bianePoly k s|
      ≤ Real.exp (-(k : ℝ) * s / 2) * ((2 : ℝ) ^ k * Real.exp ((k : ℝ) * s)) := by gcongr
    _ = (2 : ℝ) ^ k * (Real.exp (-(k : ℝ) * s / 2) * Real.exp ((k : ℝ) * s)) := by ring
    _ = (2 : ℝ) ^ k * Real.exp ((k : ℝ) * s / 2) := by rw [← Real.exp_add]; congr 2; ring

private lemma norm_bianeMultiTrace_le {D : ℕ} (L : Nat.Partition D) {s : ℝ} (hs : 0 ≤ s) :
    ‖bianeMultiTrace L s‖ ≤ (2 : ℝ) ^ D * Real.exp ((D : ℝ) * s / 2) := by
  have hraw : ∀ m : Multiset ℕ, ‖(m.map fun k => (bianeMoment k s : ℂ)).prod‖ ≤ (2 : ℝ) ^ m.sum * Real.exp ((m.sum : ℝ) * s / 2) := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons k t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_add, Nat.cast_add]
      calc |bianeMoment k s| * ‖(t.map fun j => (bianeMoment j s : ℂ)).prod‖
          ≤ ((2 : ℝ) ^ k * Real.exp ((k : ℝ) * s / 2)) * ((2 : ℝ) ^ t.sum * Real.exp ((t.sum : ℝ) * s / 2)) :=
            mul_le_mul (abs_bianeMoment_le k hs) ih (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ k * (2 : ℝ) ^ t.sum * (Real.exp ((k : ℝ) * s / 2) * Real.exp ((t.sum : ℝ) * s / 2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  simpa [bianeMultiTrace, L.parts_sum] using hraw L.parts

private lemma multiset_map_sum_add {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map fun x => f x + g x).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma multiset_map_sum_sub {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map fun x => f x - g x).sum = (s.map f).sum - (s.map g).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma bianeGen_sub {D : ℕ} (u v : Nat.Partition D → ℂ) (L : Nat.Partition D) :
    bianeGen (fun L' => u L' - v L') L = bianeGen u L - bianeGen v L := by
  unfold bianeGen; rw [← multiset_map_sum_sub]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_)
  dsimp only; rw [Finset.sum_sub_distrib]; ring

private lemma mergeOp_add {D : ℕ} (u v : Nat.Partition D → ℂ) (L : Nat.Partition D) :
    mergeOp (fun L' => u L' + v L') L = mergeOp u L + mergeOp v L := by
  unfold mergeOp; rw [← multiset_map_sum_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨k, hk⟩ _ => ?_)
  dsimp only; rw [← multiset_map_sum_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨j, hj⟩ _ => ?_); dsimp only; ring

/-- Elementary smooth Grönwall inequality: if `V(0) = 0`, `V` is continuous on `[0, t]`, and
`V'(s) ≤ α V(s) + β` on `(0, t)` with `1 ≤ α` and `0 ≤ β`, then `V(t) ≤ β exp(α t)`. -/
private lemma gronwall_smooth_bound {V V' : ℝ → ℝ} {α β t : ℝ} (ht : 0 < t) (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (hV0 : V 0 = 0) (hVc : ContinuousOn V (Set.Icc 0 t))
    (hVd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt V (V' s) s)
    (hVineq : ∀ s ∈ Set.Ioo 0 t, V' s ≤ α * V s + β) :
    V t ≤ β * Real.exp (α * t) := by
  have hα_pos : 0 < α := by linarith
  let g : ℝ → ℝ := fun s => Real.exp (-α * s) * (V s + β / α)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hVc.add continuousOn_const)
  have hg_deriv {s : ℝ} (hs : s ∈ Set.Ioo 0 t) :
      HasDerivAt g (Real.exp (-α * s) * (V' s - α * V s - β)) s := by
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) s := by simpa using (hasDerivAt_id s).const_mul (-α)
    have he1 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * s) * (-α)) s := hlin.exp
    refine (he1.fun_mul ((hVd s hs).add_const (β / α))).congr_deriv ?_
    have hα0 : α ≠ 0 := hα_pos.ne'
    field_simp [hα0]; ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
    (fun s hs => by rw [interior_Icc] at hs; exact (hg_deriv hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs; rw [(hg_deriv hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hVineq s hs]))
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  dsimp only [g] at hgt; rw [mul_zero, Real.exp_zero, one_mul, hV0, zero_add] at hgt
  have h1 : Real.exp (-α * t) * V t ≤ β / α := by
    have hnn : 0 ≤ Real.exp (-α * t) * (β / α) := by positivity
    linarith
  have h2 : V t ≤ (β / α) * Real.exp (α * t) := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * t)).le
    rw [mul_right_comm, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul] at hm; exact hm
  exact h2.trans (mul_le_mul_of_nonneg_right (div_le_self hβ hα) (Real.exp_pos _).le)

/-- **Explicit Uniform `O(1 / N²)` Rate for `U(N)` Multi-Trace Convergence to Biane's Master Field:**
for every total degree `D : ℕ` and `'t Hooft` time `t > 0`, there is a constant `C ≥ 0`
(independent of `N`) such that `‖uNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / N²`
for every `N ≥ 1` and every `L : Nat.Partition D`. -/
theorem uNMultiTraceExpect_biane_rate (D : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ L : Nat.Partition D,
      ‖uNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / (N : ℝ) ^ 2 := by
  let P : ℝ := (Fintype.card (Nat.Partition D) : ℝ)
  let B_Y : ℝ := (2 : ℝ) ^ D * Real.exp ((D : ℝ) * t / 2)
  let R : ℝ := ((D : ℝ) ^ 2 / 2) * B_Y
  let α : ℝ := 2 * P * (D : ℝ) ^ 2 + 1
  have hα_ge : 1 ≤ α := by dsimp only [α]; nlinarith [show (0 : ℝ) ≤ P * (D : ℝ) ^ 2 by positivity]
  refine ⟨Real.sqrt P * R * Real.exp (α * t / 2), by positivity, fun {N} hN L₀ => ?_⟩
  let e : Nat.Partition D → ℝ → ℂ := fun L s => uNMultiTraceExpect N L s - bianeMultiTrace L s
  let e' : Nat.Partition D → ℝ → ℂ := fun L s =>
    bianeGen (fun L' => e L' s) L + (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => e L' s) L +
      (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => bianeMultiTrace L' s) L
  have hde (L : Nat.Partition D) {s : ℝ} (hs : 0 < s) : HasDerivAt (e L) (e' L s) s := by
    refine ((hasDerivAt_uNMultiTraceExpect hN L hs).sub (hasDerivAt_bianeMultiTrace L s)).congr_deriv ?_
    dsimp only [e', e]; rw [bianeGen_sub]
    have hm : mergeOp (fun L' : Nat.Partition D => uNMultiTraceExpect N L' s) L =
        mergeOp (fun L' : Nat.Partition D => uNMultiTraceExpect N L' s - bianeMultiTrace L' s) L +
          mergeOp (fun L' : Nat.Partition D => bianeMultiTrace L' s) L := by
      rw [← mergeOp_add]; congr 1; funext L'; ring
    rw [hm]; ring
  have he_cont (L : Nat.Partition D) : ContinuousOn (e L) (Set.Icc 0 t) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hu_lim : Tendsto (uNMultiTraceExpect N L) (nhdsWithin 0 (Set.Ioi 0)) (nhds (uNMultiTraceExpect N L 0)) := by
        simpa [uNMultiTraceExpect] using tendsto_uNMultiTraceExpect_zero hN L
      exact ((continuousWithinAt_Ioi_iff_Ici.mp hu_lim).sub
        (hasDerivAt_bianeMultiTrace L 0).continuousAt.continuousWithinAt).mono Set.Icc_subset_Ici_self
    · exact (hde L (lt_of_le_of_ne hs.1 (Ne.symm hs0))).continuousAt.continuousWithinAt
  let V : ℝ → ℝ := fun s => ∑ L : Nat.Partition D, ‖e L s‖ ^ 2
  let V' : ℝ → ℝ := fun s => ∑ L : Nat.Partition D, 2 * ((e L s).re * (e' L s).re + (e L s).im * (e' L s).im)
  have hV_nonneg (s : ℝ) : 0 ≤ V s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_zero : V 0 = 0 := Finset.sum_eq_zero fun L _ => by simp [e, uNMultiTraceExpect, bianeMultiTrace_zero]
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    continuousOn_finsetSum _ fun L _ => (continuous_norm.comp_continuousOn (he_cont L)).pow 2
  have hV_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt V (V' s) s := by
    refine HasDerivAt.fun_sum fun L _ => ?_
    have hre : HasDerivAt (fun x => (e L x).re) (e' L s).re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hde L hs.1)
    have him : HasDerivAt (fun x => (e L x).im) (e' L s).im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hde L hs.1)
    have hsq : HasDerivAt (fun x => ‖e L x‖ ^ 2) ((2 * (e L s).re ^ 1 * (e' L s).re) + (2 * (e L s).im ^ 1 * (e' L s).im)) s :=
      ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [Complex.sq_norm, Complex.normSq_apply]; ring)
    exact hsq.congr_deriv (by ring)
  let β : ℝ := P * R ^ 2 / (N : ℝ) ^ 4
  have hV_ineq (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : V' s ≤ α * V s + β := by
    have hcs (z w : ℂ) : z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
      have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hw : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
        rw [mul_pow, ← hz, ← hw]; nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
      nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg w)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinvN : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hterm (L : Nat.Partition D) : 2 * ((e L s).re * (e' L s).re + (e L s).im * (e' L s).im) ≤
        2 * (D : ℝ) ^ 2 * V s + ‖e L s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4 := by
      have he_le (L' : Nat.Partition D) : ‖e L' s‖ ≤ Real.sqrt (V s) := by
        have hsq : ‖e L' s‖ ^ 2 ≤ V s := Finset.single_le_sum (f := fun M => ‖e M s‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ L')
        nlinarith [Real.sq_sqrt (hV_nonneg s), norm_nonneg (e L' s), Real.sqrt_nonneg (V s)]
      have hb_le (L' : Nat.Partition D) : ‖bianeMultiTrace L' s‖ ≤ B_Y :=
        (norm_bianeMultiTrace_le L' hs.1.le).trans (by dsimp only [B_Y]; gcongr; exact hs.2.le)
      have he'_le : ‖e' L s‖ ≤ (D : ℝ) ^ 2 * Real.sqrt (V s) + R / (N : ℝ) ^ 2 := by
        dsimp only [e']
        have h1 := norm_bianeGen_le (fun L' => e L' s) L (Real.sqrt_nonneg (V s)) he_le
        have h2 : ‖(1 / (N : ℂ) ^ 2) * mergeOp (fun L' => e L' s) L‖ ≤ ((D : ℝ) ^ 2 / 2) * Real.sqrt (V s) := by
          rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
          calc 1 / (N : ℝ) ^ 2 * ‖mergeOp (fun L' => e L' s) L‖ ≤ 1 * (((D : ℝ) ^ 2 / 2) * Real.sqrt (V s)) :=
                mul_le_mul hinvN (norm_mergeOp_le _ L (Real.sqrt_nonneg _) he_le) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have h3 : ‖(1 / (N : ℂ) ^ 2) * mergeOp (fun L' => bianeMultiTrace L' s) L‖ ≤ R / (N : ℝ) ^ 2 := by
          rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (norm_mergeOp_le _ L (by positivity) hb_le) (by positivity)
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        linarith
      have h1 : 2 * ‖e L s‖ * ‖e' L s‖ ≤ 2 * ‖e L s‖ * ((D : ℝ) ^ 2 * Real.sqrt (V s) + R / (N : ℝ) ^ 2) := by gcongr
      have h2 : 2 * ‖e L s‖ * ((D : ℝ) ^ 2 * Real.sqrt (V s)) ≤ 2 * (D : ℝ) ^ 2 * V s := by
        have hsq : ‖e L s‖ * Real.sqrt (V s) ≤ V s :=
          (mul_le_mul_of_nonneg_right (he_le L) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (hV_nonneg s))
        nlinarith [show (0 : ℝ) ≤ (D : ℝ) ^ 2 by positivity]
      have h3 : 2 * ‖e L s‖ * (R / (N : ℝ) ^ 2) ≤ ‖e L s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4 := by
        have hsq : (‖e L s‖ - R / (N : ℝ) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
        have hpow : (R / (N : ℝ) ^ 2) ^ 2 = R ^ 2 / (N : ℝ) ^ 4 := by ring
        nlinarith
      nlinarith [hcs (e L s) (e' L s)]
    have hsum : V' s ≤ ∑ L : Nat.Partition D, (2 * (D : ℝ) ^ 2 * V s + ‖e L s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4) :=
      Finset.sum_le_sum fun L _ => hterm L
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hαβ : P * (2 * (D : ℝ) ^ 2 * V s) + V s + P * (R ^ 2 / (N : ℝ) ^ 4) = α * V s + β := by dsimp only [α, β, P]; ring
    linarith
  have hV_le : V t ≤ β * Real.exp (α * t) := gronwall_smooth_bound ht hα_ge (by positivity) hV_zero hV_cont hV_deriv hV_ineq
  have hsq : ‖e L₀ t‖ ^ 2 ≤ (Real.sqrt P * R * Real.exp (α * t / 2) / (N : ℝ) ^ 2) ^ 2 := by
    have hL : ‖e L₀ t‖ ^ 2 ≤ V t := Finset.single_le_sum (f := fun M => ‖e M t‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ L₀)
    have hrhs : (Real.sqrt P * R * Real.exp (α * t / 2) / (N : ℝ) ^ 2) ^ 2 = β * Real.exp (α * t) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (α * t / 2) = α * t by push_cast; ring]
      dsimp only [β]; ring
    rw [hrhs]; exact hL.trans hV_le
  nlinarith [norm_nonneg (e L₀ t), show (0 : ℝ) ≤ Real.sqrt P * R * Real.exp (α * t / 2) / (N : ℝ) ^ 2 by positivity]

/-- **Explicit Uniform `O(1 / N²)` Rate for `SU(N)` Multi-Trace Convergence to Biane's Master Field:**
for every `D : ℕ` and `t > 0`, there exists `C ≥ 0` (independent of `N`) such that
`‖suNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / N²` for every `N ≥ 2` and `L : Nat.Partition D`. -/
theorem suNMultiTraceExpect_biane_rate (D : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ L : Nat.Partition D,
      ‖suNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨Cu, hCu_nn, hCu⟩ := uNMultiTraceExpect_biane_rate D ht
  let B_Y : ℝ := (2 : ℝ) ^ D * Real.exp ((D : ℝ) * t / 2)
  let E0 : ℝ := Real.exp (t * (D : ℝ) ^ 2 / 2)
  refine ⟨E0 * (Cu + (t * (D : ℝ) ^ 2 / 2) * B_Y), by positivity, fun {N} hN L => ?_⟩
  have hbr := uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect hN L ht
  let x : ℝ := t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)
  have hx_nn : 0 ≤ x := by positivity
  have hsu_eq : suNMultiTraceExpect N L t = (Real.exp x : ℂ) * uNMultiTraceExpect N L t := by
    rw [hbr, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show x + -t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) = 0 by dsimp only [x]; ring,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hdiff : suNMultiTraceExpect N L t - bianeMultiTrace L t =
      (Real.exp x : ℂ) * (uNMultiTraceExpect N L t - bianeMultiTrace L t) + ((Real.exp x - 1 : ℝ) : ℂ) * bianeMultiTrace L t := by
    rw [hsu_eq]; push_cast; ring
  have hexp_le : Real.exp x ≤ E0 := Real.exp_le_exp.mpr (by
    dsimp only [x]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    rw [show t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) = (t * (D : ℝ) ^ 2 / 2) / (N : ℝ) ^ 2 by ring]
    exact div_le_self (by positivity) hN1)
  have hexp_sub : |Real.exp x - 1| ≤ x * Real.exp x := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx_nn))]
    have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3; nlinarith
  rw [hdiff]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have h1 : Real.exp x * ‖uNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ E0 * (Cu / (N : ℝ) ^ 2) :=
    mul_le_mul hexp_le (hCu (by omega) L) (norm_nonneg _) (Real.exp_pos _).le
  have h2 : |Real.exp x - 1| * ‖bianeMultiTrace L t‖ ≤ (x * E0) * B_Y :=
    mul_le_mul (hexp_sub.trans (mul_le_mul_of_nonneg_left hexp_le hx_nn)) (norm_bianeMultiTrace_le L ht.le) (norm_nonneg _) (by positivity)
  calc Real.exp x * ‖uNMultiTraceExpect N L t - bianeMultiTrace L t‖ + |Real.exp x - 1| * ‖bianeMultiTrace L t‖
      ≤ E0 * (Cu / (N : ℝ) ^ 2) + (x * E0) * B_Y := add_le_add h1 h2
    _ = E0 * (Cu + (t * (D : ℝ) ^ 2 / 2) * B_Y) / (N : ℝ) ^ 2 := by dsimp only [x]; ring

/-! ### 2. All-`k` Convergence, All-Tuple Multi-Trace Factorization, and Master Theorem -/

private lemma tendsto_of_rate_inv_sq {f : ℕ → ℂ} {L : ℂ} {C : ℝ} {N₀ : ℕ}
    (h : ∀ N, N₀ ≤ N → ‖f N - L‖ ≤ C / (N : ℝ) ^ 2) : Tendsto f atTop (nhds L) := by
  have h0 : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun N : ℕ => C * ((1 : ℝ) / (N : ℝ) * ((1 : ℝ) / (N : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (h1.mul h1)
    exact h2.congr' (Filter.Eventually.of_forall fun N => by ring)
  have hd : Tendsto (fun N => f N - L) atTop (nhds 0) := squeeze_zero_norm' ((eventually_ge_atTop N₀).mono h) h0
  simpa using hd.add (tendsto_const_nhds (x := L))

/-- **All-Tuple `U(N)` Multi-Trace Factorization (`D : ℕ`, `L : Nat.Partition D`, `t > 0`):**
`uNMultiTraceExpect N L t → ∏_{k ∈ L.parts} ν_k(t)` as `N → ∞`. -/
theorem tendsto_uN_multiTrace_factorization {D : ℕ} (L : Nat.Partition D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => uNMultiTraceExpect N L t) atTop (nhds (bianeMultiTrace L t)) := by
  obtain ⟨C, _, hC⟩ := uNMultiTraceExpect_biane_rate D ht
  exact tendsto_of_rate_inv_sq (N₀ := 1) (fun N hN => hC hN L)

/-- **All-Tuple `SU(N)` Multi-Trace Factorization (`D : ℕ`, `L : Nat.Partition D`, `t > 0`):**
`suNMultiTraceExpect N L t → ∏_{k ∈ L.parts} ν_k(t)` as `N → ∞`. -/
theorem tendsto_suN_multiTrace_factorization {D : ℕ} (L : Nat.Partition D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNMultiTraceExpect N L t) atTop (nhds (bianeMultiTrace L t)) := by
  obtain ⟨C, _, hC⟩ := suNMultiTraceExpect_biane_rate D ht
  exact tendsto_of_rate_inv_sq (N₀ := 2) (fun N hN => hC hN L)

/-- **All-`k` (`k ≥ 1`) `U(N)` Biane Free Unitary Brownian Motion Convergence (`O(1 / N²)` rate).** -/
theorem tendsto_uN_woundLoop_biane_all_k {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => uNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ)) := by
  have h := tendsto_uN_multiTrace_factorization (singlePart hk) ht
  rw [show bianeMultiTrace (singlePart hk) t = (bianeMoment k t : ℂ) by simp [bianeMultiTrace, singlePart]] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun N hN => uNMultiTraceExpect_singlePart hk hN ht)

/-- **All-`k` (`k ≥ 1`) `SU(N)` Biane Free Unitary Brownian Motion Convergence (`O(1 / N²)` rate).** -/
theorem tendsto_suN_woundLoop_biane_all_k {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => suNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ)) := by
  have h := tendsto_suN_multiTrace_factorization (singlePart hk) ht
  rw [show bianeMultiTrace (singlePart hk) t = (bianeMoment k t : ℂ) by simp [bianeMultiTrace, singlePart]] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun N hN => suNMultiTraceExpect_singlePart hk hN ht)

/-- Concrete non-vacuity checks: exact `N = 1` wound loop, `k = 4` `SU(N)` convergence, and `{2, 2}` double-trace factorization. -/
theorem yang_mills_2d_biane_all_k_sanity {t : ℝ} (ht : 0 < t) :
    (∀ (k : ℕ), 1 ≤ k → uNWoundLoopExpect k 1 t = (Real.exp (-t * (k : ℝ) ^ 2 / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => suNWoundLoopExpect 4 N t) atTop (nhds (bianeMoment 4 t : ℂ)) ∧
    Tendsto (fun N : ℕ => suNMultiTraceExpect N (⟨{2, 2}, by intro i hi; simp at hi; omega, by simp⟩ : Nat.Partition 4) t)
      atTop (nhds ((bianeMoment 2 t : ℂ) * (bianeMoment 2 t : ℂ))) := by
  refine ⟨fun k hk => by rw [← uNMultiTraceExpect_singlePart hk le_rfl ht, uNMultiTraceExpect_one _ ht],
    tendsto_suN_woundLoop_biane_all_k (by omega) ht, ?_⟩
  simpa [bianeMultiTrace] using tendsto_suN_multiTrace_factorization
    (⟨{2, 2}, by intro i hi; simp at hi; omega, by simp⟩ : Nat.Partition 4) ht

/-- **Master Theorem for All-`k` (`k ≥ 1`) Biane Convergence and All-Tuple Multi-Trace Factorization (`U(N)` & `SU(N)`):**
bundles the exact finite-`N` `U(N)` and Biane multi-trace ODEs, the exact `U(N)` ↔ `SU(N)` bridge,
explicit uniform `O(1 / N²)` convergence rates for both `U(N)` and `SU(N)`, all-`k` (`k ≥ 1`)
wound Wilson loop convergence, and all-tuple multi-trace large-`N` factorization. -/
theorem yang_mills_2d_biane_all_k_master :
    (∀ (N : ℕ), 1 ≤ N → ∀ (D : ℕ) (L : Nat.Partition D) (t : ℝ), 0 < t →
      HasDerivAt (uNMultiTraceExpect N L)
        (bianeGen (fun L' => uNMultiTraceExpect N L' t) L + (1 / (N : ℂ) ^ 2) * mergeOp (fun L' => uNMultiTraceExpect N L' t) L) t) ∧
    (∀ (D : ℕ) (L : Nat.Partition D) (t : ℝ),
      HasDerivAt (bianeMultiTrace L) (bianeGen (fun L' => bianeMultiTrace L' t) L) t) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (D : ℕ) (L : Nat.Partition D) (t : ℝ), 0 < t →
      uNMultiTraceExpect N L t = (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * suNMultiTraceExpect N L t) ∧
    (∀ (k N : ℕ), 1 ≤ k → 2 ≤ N → ∀ (t : ℝ), 0 < t →
      uNWoundLoopExpect k N t = (Real.exp (-t * (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * suNWoundLoopExpect k N t) ∧
    (∀ (D : ℕ) (t : ℝ), 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ L : Nat.Partition D,
      ‖uNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∀ (D : ℕ) (t : ℝ), 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ L : Nat.Partition D,
      ‖suNMultiTraceExpect N L t - bianeMultiTrace L t‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (t : ℝ), 0 < t →
      Tendsto (fun N : ℕ => uNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ)) ∧
      Tendsto (fun N : ℕ => suNWoundLoopExpect k N t) atTop (nhds (bianeMoment k t : ℂ))) ∧
    (∀ (D : ℕ) (L : Nat.Partition D) (t : ℝ), 0 < t →
      Tendsto (fun N : ℕ => uNMultiTraceExpect N L t) atTop (nhds (bianeMultiTrace L t)) ∧
      Tendsto (fun N : ℕ => suNMultiTraceExpect N L t) atTop (nhds (bianeMultiTrace L t))) :=
  ⟨fun _ hN _ L _ ht => hasDerivAt_uNMultiTraceExpect hN L ht,
   fun _ L t => hasDerivAt_bianeMultiTrace L t,
   fun _ hN _ L _ ht => uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect hN L ht,
   fun _ _ hk hN _ ht => uNWoundLoopExpect_eq_exp_mul_suNWoundLoopExpect hk hN ht,
   fun D _ ht => let ⟨C, hC, hb⟩ := uNMultiTraceExpect_biane_rate D ht; ⟨C, hC, fun _ hN L => hb hN L⟩,
   fun D _ ht => let ⟨C, hC, hb⟩ := suNMultiTraceExpect_biane_rate D ht; ⟨C, hC, fun _ hN L => hb hN L⟩,
   fun _ hk _ ht => ⟨tendsto_uN_woundLoop_biane_all_k hk ht, tendsto_suN_woundLoop_biane_all_k hk ht⟩,
   fun _ L _ ht => ⟨tendsto_uN_multiTrace_factorization L ht, tendsto_suN_multiTrace_factorization L ht⟩⟩

end
end EverythingIsALie.YangMills2D.BianeAllK
